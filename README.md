# Uniform Skoda integrability and Calabi–Yau degeneration

Lean 4 formalization of Yang Li, [*Uniform Skoda integrability and Calabi–Yau degeneration*](https://doi.org/10.2140/apde.2024.17.2247), *Analysis & PDE* **17** (2024), 2247–2256. Numbering follows the published article. See also the [preprint](https://arxiv.org/abs/2006.16961).

[Independent statements](Challenge.lean) · [Proofs](UniformSkoda.lean) · [Solution](Solution.lean) · [Comparator targets](comparator.json) · [Palomar metadata](formalization.yaml) · [Proof audit](proof-audit.json)

[Theorem 2.9](UniformSkoda/OriginalSNC.lean#L121) gives uniform exponential integrability on a semistable family. For a polarized algebraic Calabi–Yau degeneration, [Theorem 1.3](UniformSkoda/Original.lean#L181) proves the uniform Skoda estimate on the original fibres. [Theorem 1.4](UniformSkoda/OriginalMA.lean#L178) gives a uniform bound for the normalized Calabi–Yau potentials.

**Remark on Lemma 2.6.** [Li’s proof](UniformSkoda/Integration/LocalAverage.lean#L101) uses Proposition 2.4 near the barycentre after blowing up the stratum. We developed [a second proof](UniformSkoda/Direct/Scales.lean#L30) on the original model. For $L=-\log |t|$, we move a fraction $1/(2L)$ of the way along a [chord in logarithmic coordinates](UniformSkoda/LogConvex.lean#L175) towards an arbitrary target slice. The strip maximum principle turns an $O(1/L)$ error near a vertex into a uniform lower bound for the supremum on each slice, yielding the same local $L^1$ estimate.

The two proofs are independent of each other. Lean’s default kernel verified both in a single run.

## Build and check

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer on Linux or WSL. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the dependencies. Comparator requires Bubblewrap with user namespaces enabled.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
python3 scripts/check.py --audit
python3 scripts/compare.py
```

The audit checks statements, proof dependencies and axioms. It also confirms that the two proofs give identical statements of Theorems 2.9, 1.3 and 1.4. Comparator uses Lean’s default kernel.

Only `Challenge.lean` contains deliberate proof placeholders. `Solution` imports the proofs independently. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Additional checks

```sh
python3 scripts/check.py
python3 scripts/check-lean-sources.py
python3 scripts/test_checks.py
python3 scripts/sources.py --packages
python3 scripts/paths.py
ruby scripts/validate-formalization.rb formalization.yaml
```

The Python scripts check the source inventory and proof fingerprint, scan the Lean modules, run negative tests, verify package revisions and licenses, and print proof paths. The Ruby script checks the metadata against the pinned sources and Comparator targets.

See [LICENSE](LICENSE), [NOTICE](NOTICE) and the [dependency notices](vendor-licenses/README.md).
