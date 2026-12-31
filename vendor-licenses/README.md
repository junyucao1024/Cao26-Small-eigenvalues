# Dependency notices

The [source inventory](sources.json) covers all 2,103 Lean files in [vendor](../vendor). The source root and path identify the original file at a fixed GitHub commit. Each entry records its SHA-256 digest and, where applicable, a second digest for the adapted file. The [Lake manifest](../lake-manifest.json) and [Lake source list](lake/SOURCE.txt) pin ten external packages, including Mathlib and Tau Ceti.

| Library | Attribution and licence |
| --- | --- |
| [Li24-Uniform-Skoda-integrability](https://github.com/junyucao1024/Li24-Uniform-Skoda-integrability/tree/e34be0c84cab85c050371a1969b6d7533286ceda) | [Source and adaptations](li24/SOURCE.txt) · [Licence](li24/LICENSE) · [Notice](li24/NOTICE) · [Upstream hashes](li24/upstream.json) |
| Calabi–Yau | [Source and adaptations](calabiyau/SOURCE.txt) · [Licence](calabiyau/LICENSE) · [Notice](calabiyau/NOTICE) |
| Differential geometry | [Source](calabiyau/licenses/differential-geometry/SOURCE.txt) · [Licence](calabiyau/licenses/differential-geometry/LICENSE) · [Notice](calabiyau/licenses/differential-geometry/NOTICE) |
| DeGiorgi | [Source](calabiyau/licenses/DeGiorgi/SOURCE.txt) · [Licence](calabiyau/licenses/DeGiorgi/LICENSE) · [Modifications](calabiyau/licenses/DeGiorgi/MODIFICATIONS.md) |
| Hironaka | [Source and adaptations](hironaka/SOURCE.txt) · [Licence](hironaka/LICENSE) · [Upstream hashes](hironaka/upstream.json) |
| pshd-lean | [Source and adaptations](pshd-lean/SOURCE.txt) · [Licence](pshd-lean/LICENSE) · [Upstream hashes](upstream.json) |
| OpenAI math | [Source and adaptations](openai-math/SOURCE.txt) · [Licence](openai-math/LICENSE) · [Upstream hashes](upstream.json) |
| PalomarTemplate | [Source and adaptations](palomar-template/SOURCE.txt) · [Licence](palomar-template/LICENSE) |

The [UniformSkoda subset](../vendor/UniformSkoda) includes the local Skoda estimates and the analytic reduction used in this proof. It contains 165 files identical to Li24 and 17 adaptations. The Li24 notice describes the full upstream project. Only the files listed in this repository’s inventory are included here.

Run `python3 scripts/sources.py --packages` to check the inventory, notices and Lake revisions. Add `--li24 /path/to/Li24-Uniform-Skoda-integrability` to compare the original files with a checkout at the recorded commit. See the [project licence](../LICENSE) and [NOTICE](../NOTICE).
