# Theorem M — Lean 4 Machine-Checked Proof

[![Build](https://github.com/Garrison20232024/theorem-m-lean/actions/workflows/build.yml/badge.svg)](https://github.com/Garrison20232024/theorem-m-lean/actions/workflows/build.yml)

A fully machine-checked Lean 4 proof of the finite-dimensional **Theorem M**, the
rigorous finite-dimensional anchor of the paper *"The Precise Boundaries of Wedge
Algebra–Geometry Correspondence."* The proof contains **no `sorry`/`admit`**, is
built on a pinned toolchain, and is independently reproducible in CI.

## What is proved

With the reference (normalized trace) state $\omega = I/2$ and perturbation
direction $X = \sigma_z$ on the $2\times2$ real matrix algebra $M_2$:

| Theorem | Statement |
| --- | --- |
| `bkm_Xdir_eq_one` | $\operatorname{BKM}(X,X) = 1$ |
| `hess_eq_four_bkm` | $H(X,X) = 4\,\operatorname{BKM}(X,X)$ (the factor-4 identity) |
| `relEntropy_closed_form` | $S = \tfrac12[(1+r)\log(1+r)+(1-r)\log(1-r)]$ |
| `zeta_form` | $\zeta = S/\log 2$ closed form |

The factor-4 proof first shows $\sigma_z^2 = I_2$, then uses $\operatorname{tr}(1)=2$.
The relative-entropy proof performs the logarithmic cancellation
($\log a = \log(1+r)-\log 2$, $\log b = \log(1-r)-\log 2$,
$\log(1/2)=-\log 2$) so the $\log 2$ terms cancel exactly.

## Axiom audit

`#print axioms` reports that every theorem depends only on the three standard Lean
axioms — `propext`, `Classical.choice`, `Quot.sound`. There is **no `sorryAx`** and
no custom axiom. See [`docs/axioms.txt`](docs/axioms.txt).

## Reproduce

```sh
# 1. Install elan (pinned toolchain is selected automatically)
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"

# 2. Fetch dependencies
lake update

# 3. Fetch the Mathlib precompiled cache (strongly recommended)
lake exe cache get

# 4. Build (zero errors, zero warnings)
lake build
```

The Lean toolchain is pinned in [`lean-toolchain`](lean-toolchain) and the exact
dependency revisions are pinned in [`lake-manifest.json`](lake-manifest.json), so
every checkout builds against the same Lean and Mathlib.

## Continuous verification

The GitHub Actions workflow (`.github/workflows/build.yml`) runs the guardrails
scan (rejects any `sorry`/`admit`), then `lake build` via
[`leanprover/lean-action`](https://github.com/leanprover/lean-action) with
`leanchecker` enabled, which replays the result through an independent kernel.
The build log and the green badge above are public and third-party observable.

## Scope and limitations

The verification is strictly limited to the finite-dimensional $M_2$ setting with
$\omega = I/2$ and a diagonal perturbation along $z$. Here the modular operator is
the identity and the modular flow is trivial, so this result checks finite-dimensional
information geometry but does **not** establish that a non-trivial modular flow
produces spacetime geometry. Generalization to $M_n$, to non-tracial states, and to
type III$_1$ factors is open work and must not be inferred from this result.

## License

Released under the Apache License 2.0. See [`LICENSE`](LICENSE).
