# Small eigenvalues on degenerations of Kähler manifolds

Lean 4 formalization accompanying Junyu Cao, [*Asymptotics of small eigenvalues on degenerations of Kähler manifolds*](https://arxiv.org/abs/2605.08023), arXiv:2605.08023.

[Independent statements](Challenge.lean) · [Proofs](SmallEigenvalues.lean) · [Solution](Solution.lean) · [Comparator targets](comparator.json) · [Palomar metadata](formalization.yaml) · [Proof audit](proof-audit.json)

Let $N$ be the number of irreducible components of the central fibre after base change and normalization. [Theorem 0.4](SmallEigenvalues/Main.lean#L78) gives matching bounds of order $1/\log(1/|s|)$ for the first $N-1$ positive eigenvalues when $N$ is at least two. A [uniform spectral gap](SmallEigenvalues/Applications/Heat.lean#L36) shows that [exactly these positive eigenvalues tend to zero](SmallEigenvalues/Applications/Vanishing.lean#L41).

The rescaled Skoda estimate uses [vendored modules](vendor-licenses/li24/SOURCE.txt) from [Li24-Uniform-Skoda-integrability](https://github.com/junyucao1024/Li24-Uniform-Skoda-integrability/tree/e34be0c84cab85c050371a1969b6d7533286ceda).

## Build and check

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer on Linux or WSL. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the dependencies. Comparator requires Bubblewrap with user namespaces enabled.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
python3 scripts/check.py --audit
python3 scripts/compare.py
```

The audit checks statements, proof dependencies and axioms for 30 targets and 9 supporting results. Comparator uses Lean’s default kernel.

Only `Challenge.lean` contains deliberate proof placeholders. `Solution` imports the proofs independently. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [Riemannian eigenbasis proof](SmallEigenvalues/Spectrum.lean) is an optional target.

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
