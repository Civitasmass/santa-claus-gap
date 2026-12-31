# A Formally Verified Configuration-LP Integrality Gap Below 3.125 for Restricted Max-Min Fair Allocation

Manuscript source, compiled PDF, complete end-to-end pure-kernel Lean 4.36.0 formalization, and standalone zero-float exact rational / Q(sqrt(205)) verifier by Jing Qian (ORCID: 0009-0009-2961-3648).

| Directory | Contents | Hexagon | Zenodo (Concept DOI) |
|---|---|---|---|
| `paper` | Manuscript (`main.tex`, `main.pdf`, `refs.bib`) and exact-arithmetic verifier (`verify_santaclaus.py`) | [hexagon:2612.12592](https://hexagonmath.org/2612.12592) | [10.5281/zenodo.25808571](https://doi.org/10.5281/zenodo.25808571) |
| `lean4` | End-to-end pure-kernel Lean 4.36.0 + Mathlib formalization (10,306 lines, zero `sorry`) | [hexagon:2612.12592](https://hexagonmath.org/2612.12592) | [10.5281/zenodo.25808571](https://doi.org/10.5281/zenodo.25808571) |

## Main Results (v3.0)

- **Main Theorem (Theorem 1, Lean-verified):** For every finite restricted max-min fair allocation (Santa Claus) instance with nonnegative item values, the optimum $T^*$ of the Bansal--Sviridenko configuration LP and the integral optimum $\mathrm{OPT}$ satisfy
  $$T^* \le \left(3 + \frac{5\sqrt{205}-41}{246}\right)\mathrm{OPT} < 3.124346\,\mathrm{OPT},$$
  where $3 + \frac{5\sqrt{205}-41}{246} \in (3.124345956570,\, 3.124345956571)$. This improves upon the Lean-verified $13/4 = 3.25$ bound of Tomas Correia (December 2026, `doi:10.5281/zenodo.25384559`) by more than $0.12565$, upon the $3.4$ bound of Boehmer and Huang (November 2026, `arXiv:2611.15392`) by more than $0.27565$, and upon versions 1--2 of this work ($3 + (\sqrt{2665}-19)/256 \approx 3.127436$) by more than $0.00309$.
- **Explicit Rational Corollaries (Corollary 1, Lean-verified):** $T^* \le \frac{3124346}{1000000}\,\mathrm{OPT}$ and in particular $T^* \le \frac{25}{8}\,\mathrm{OPT} = 3.125\,\mathrm{OPT}$ (subsuming $319/102 \approx 3.127451$).
- **Dynamic-Capacity Terminal Packing (Theorem 2, Lean-verified):** On every descendant graph $G$ reached from the terminal stop $G_*$ by legal moves, every feasible packing of pairs ($P$), larger bundles of sizes $3$--$6$ ($Z$), and labelled triangles ($A$) under dynamic capacities satisfies
  $\frac{6}{13}(P + Z + 2A) \le \eta(G)$.
- **Multi-Triangle Incidence Analysis Above $B = 6/13$:** Resolves the seven-line Fano-plane numerical obstruction even at $B = 1/2$, resolves the $15$-point circulant $\{0,1,4\}\bmod 15$ up to $B = 9/19$, and resolves all $3$-regular $3$-uniform linear triple systems of girth $\ge 12$ up to $B = 15/32$.

## Verify the Lean 4 Formalization (10,306 lines, zero `sorry`)

Requires Lean `4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `v4.36.0` (pinned in `lean4/lean-toolchain` and `lean4/lake-manifest.json`):

```sh
(cd lean4 && bash verify_lean.sh)
```

`verify_lean.sh` performs:
1. A forbidden-construct scan (zero matches for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, `lcProof`, `sorryAx`, `ofReduceBool`, `trustCompiler`, `opaque`, `partial`, `set_option`).
2. A clean build of `SantaClausGap` (0 warnings, 0 errors).
3. Standalone type & `#print axioms` verification via `lake env lean SantaClausGap/Verify.lean`, confirming all five public theorems (`santa_claus_clp_gap_radical`, `santa_claus_clp_gap_decimal`, `santa_claus_clp_gap_25_8`, `santa_claus_clp_gap_319_102`, `santa_claus_clp_gap_R_bounds`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
4. Independent kernel replay via `lake env leanchecker SantaClausGap.MainTheorem`.

## Run the Exact Rational / Q(sqrt(205)) Verifier

Uses only the Python 3.9+ standard library with zero floating-point arithmetic and zero third-party packages. Keep assertions enabled (do not pass `-O`; the script rejects `-O` / `PYTHONOPTIMIZE` at startup).

```sh
(cd paper && python3 -B verify_santaclaus.py)
```

The script exits with status `0`, empty standard error, and terminal line `PASS` in under one second. The bundled `paper/verify_santaclaus.log` is captured directly from this command.

Released under the MIT License.
