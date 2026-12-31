#!/usr/bin/env python3
"""Serialize and monitor a build or proof check on Linux/WSL.

Example: python3 scripts/limited.py lake build
"""

import fcntl
import argparse
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

MIB = 1024**2


def memory_mib():
    """MemAvailable and system swap use, measured in MiB."""
    fields = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, _, value = line.partition(":")
        if key in {"MemAvailable", "SwapTotal", "SwapFree"}:
            fields[key] = int(value.split()[0])
    return fields["MemAvailable"] // 1024, (fields["SwapTotal"] - fields["SwapFree"]) // 1024


def tree_rss_mib(pid):
    """Sum RSS over the check and its descendants. Shared pages may be counted twice."""
    seen, pending, pages = set(), [pid], 0
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        proc = Path("/proc") / str(current)
        try:
            pages += int((proc / "statm").read_text().split()[1])
            for task in (proc / "task").iterdir():
                try:
                    pending.extend(map(int, (task / "children").read_text().split()))
                except (FileNotFoundError, ProcessLookupError):
                    continue  # A thread exited during sampling.
        except (FileNotFoundError, ProcessLookupError):
            continue  # A process exited during sampling.
    return pages * os.sysconf("SC_PAGE_SIZE") // MIB


def stop_group(proc):
    """Interrupt only the new process group, including any kernel checker."""
    try:
        os.killpg(proc.pid, signal.SIGTERM)
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            pass
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    proc.wait()


def report(message):
    print(message, file=sys.stderr, flush=True)


def monitor(args, check_args):
    reserve, budget = args.reserve_gib * 1024, args.rss_gib * 1024
    lowest, initial_swap = memory_mib()
    if lowest < reserve + budget:
        report(f"Check skipped. Available {lowest} MiB, requested {reserve + budget} MiB")
        return 85
    jobs = args.jobs or min(2, max(1, int(os.environ.get("LEAN_NUM_THREADS", "2"))))
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:jobs])
    env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), MALLOC_ARENA_MAX="2",
               RAYON_NUM_THREADS=str(jobs), OMP_NUM_THREADS=str(jobs), PYTHONUNBUFFERED="1",
               UNIFORMSKODA_GUARDED="1")
    if args.as_gib:
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        limit = args.as_gib * 1024**3
        if soft != resource.RLIM_INFINITY:
            limit = min(limit, soft)
        resource.setrlimit(resource.RLIMIT_AS, (limit, hard))
    started = time.monotonic()
    proc = subprocess.Popen(check_args, env=env, start_new_session=True)
    peak = swap_growth = 0
    try:
        while proc.poll() is None:
            used = tree_rss_mib(proc.pid)
            available, swap = memory_mib()
            peak = max(peak, used)
            lowest = min(lowest, available)
            swap_growth = max(swap_growth, swap - initial_swap)
            if used > budget or available < reserve or swap_growth > 512:
                report("Stopping this check because the memory guard triggered")
                return 86
            try:
                proc.wait(timeout=0.4)
            except subprocess.TimeoutExpired:
                pass
        return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode
    finally:
        if proc.poll() is None:
            stop_group(proc)
        report(f"Peak RSS {peak} MiB, minimum available {lowest} MiB, "
               f"maximum swap increase {swap_growth} MiB, elapsed {time.monotonic() - started:.2f} s")


def terminate(signum, _frame):
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, choices=range(1, 10),
                        help="Override the two-worker default for this check only")
    parser.add_argument("--rss-gib", default=10, type=int, help="Process tree RSS limit in GiB")
    parser.add_argument("--reserve-gib", default=3, type=int, help="System reserve in GiB")
    parser.add_argument("--as-gib", default=64, type=int, help="Virtual address limit per process")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if (not sys.platform.startswith("linux") or
            not Path(f"/proc/self/task/{os.getpid()}/children").is_file()):
        parser.error("This guard uses Linux process information in /proc")
    if not args.command or min(args.rss_gib, args.reserve_gib, args.as_gib) <= 0:
        parser.error("Supply a command and positive limits")
    signal.signal(signal.SIGTERM, terminate)
    signal.signal(signal.SIGINT, terminate)
    lake = Path(__file__).resolve().parents[1] / ".lake"
    lake.mkdir(exist_ok=True)
    with (lake / "proof-check.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        sys.exit(monitor(args, args.command))
