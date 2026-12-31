# Sources and attributions

The [vendor](../vendor) directory contains 2,291 Lean files, including the 68 triangulation modules.
Lake fetches the [locked package revisions](lake/SOURCE.txt) separately.

| Upstream | Local modules | Records |
| --- | --- | --- |
| [Hironaka](https://github.com/resolutionorg/hironaka/tree/044d89c9455859446fc5e986667319f910e15f4b) | 1,033 under `vendor/Hironaka`, including analytic principalization and embedded resolution | [Source](hironaka/SOURCE.txt), [license](hironaka/LICENSE), [originals](hironaka/upstream.json) |
| [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/tree/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e) | 302 under `vendor/StacksCore` and `vendor/StacksFrontier`, including ampleness, exterior powers and projectivity | [Source](stacks/SOURCE.txt), [license](stacks/LICENSE), [originals](stacks/upstream.json) |
| [Anonymous resolution project](https://www.math.ias.edu/~bhatt/resolutions/index.html) | 68 under `vendor/Desingularization` for semistable triangulation | [Source and terms](kmw/SOURCE.txt), [originals](kmw/upstream.json) |
| [Calabi–Yau](https://github.com/wxkj99/calabi-yau/tree/91b1ddf000c7028bc42ae6102eba0e2042eb37ff) | 832 under `vendor/CalabiYau` plus [Comparator.Assembly](../vendor/Comparator/Assembly.lean) | [Source](calabiyau/SOURCE.txt), [license](calabiyau/LICENSE), [notice](calabiyau/NOTICE), [file map](calabiyau/sources.json) |
| [Mingchen Xia, pshd-lean](https://github.com/MingchenXia/pshd-lean/tree/0f659d78f788b34592f4df1d951174ecdc3d88e4) | 37 modules in `vendor/PshLines`, used by local pluripotential theory | [Source](pshd-lean/SOURCE.txt), [license](pshd-lean/LICENSE) |
| [OpenAI, math](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a) | 18 modules in `vendor/OAI`, used in planar analysis | [Source](openai-math/SOURCE.txt), [license](openai-math/LICENSE) |

The [PalomarTemplate source record](palomar-template/SOURCE.txt) and [license](palomar-template/LICENSE) cover the source scanner and metadata validator.

## Modifications

[upstream.json](upstream.json) records the original hashes of the 55 PshLines
and OAI files. [ports.json](ports.json) records the modified versions of those
files, 240 Hironaka modules, 11 Stacks modules and 68 triangulation modules.
The [planar kernel](../UniformSkoda/Skoda/LogKernel.lean) also adapts the radial
integrability and translation arguments in Mingchen Xia's
[EuclideanEnergy](https://github.com/MingchenXia/pshd-lean/blob/0f659d78f788b34592f4df1d951174ecdc3d88e4/PshLines/PSHD/EuclideanEnergy.lean).

The Calabi–Yau file map records 610 unchanged files and 223 adaptations.
Upstream credits include
[differential-geometry](calabiyau/licenses/differential-geometry/SOURCE.txt)
with its [license](calabiyau/licenses/differential-geometry/LICENSE) and
[notice](calabiyau/licenses/differential-geometry/NOTICE), and
[DeGiorgi](calabiyau/licenses/DeGiorgi/SOURCE.txt) with its
[license](calabiyau/licenses/DeGiorgi/LICENSE) and
[modifications](calabiyau/licenses/DeGiorgi/MODIFICATIONS.md).
The namespace `Comparator` in this library supplies a mathematical assembly
file. Its declarations are checked as ordinary Lean proofs.

## Rechecking

```sh
python3 scripts/sources.py
python3 scripts/sources.py --packages
```

The first command checks local inventories and [notice digests](notices.json).
After Lake has fetched the dependencies the second checks their commits,
tracked changes and licenses.

The optional `--kmw` check compares the triangulation files against the public
revision specified in the [KMW source record](kmw/SOURCE.txt).
