# A Configuration-LP Integrality Gap Below 3.13 for Restricted Max-Min Fair Allocation

Manuscript source, compiled PDF, and standalone zero-float exact rational arithmetic verifier by Jing Qian (ORCID: 0009-0009-2961-3648).

| Directory | Paper | Hexagon | Zenodo |
|---|---|---|---|
| `paper` | A Configuration-LP Integrality Gap Below 3.13 for Restricted Max-Min Fair Allocation | [hexagon:2612.12592](https://hexagonmath.org/2612.12592) | [10.5281/zenodo.25808572](https://doi.org/10.5281/zenodo.25808572) |

## Main Results

- **Explicit Rational Bound (Theorem 1):** For every finite restricted max-min fair allocation (Santa Claus) instance with nonnegative item values, the optimum $T^*$ of the Bansal--Sviridenko configuration LP and the integral optimum $\mathrm{OPT}$ satisfy
  $T^* \le \frac{319}{102}\,\mathrm{OPT} \approx 3.127451\,\mathrm{OPT}$,
  improving upon both the Lean-verified $13/4 = 3.25$ bound of Tomas Correia (December 2026, `doi:10.5281/zenodo.25384559`) by $25/204 \approx 0.12255$ and the $3.4$ bound of Boehmer and Huang (November 2026, `arXiv:2611.15392`) by $139/510 \approx 0.27255$.
- **Sharp Algebraic Bound (Corollary 1):** Optimizing the coupled three-phase pricing envelope at terminal packing rate $B = 6/13$ gives
  $T^* \le \left(3 + \frac{\sqrt{2665}-19}{256}\right)\mathrm{OPT} < 3.127437\,\mathrm{OPT}$.
- **Dynamic-Capacity Terminal Packing (Theorem 2):** On every descendant graph $G$ reached from the terminal stop $G_*$ by legal moves, every feasible packing of pairs ($P$), larger bundles of sizes $3$--$6$ ($Z$), and labelled triangles ($A$) under dynamic capacities satisfies
  $\frac{6}{13}(P + Z + 2A) \le \eta(G)$.
  The proof assigns distinct all-tight bipartite trees simultaneously to all positive triangles and all positive larger columns, pools triangle incidences, and splits each auxiliary-tree surplus across at most two nonunit triangle roots.
- **Self-Contained Foundations and Barriers:** Includes self-contained augmented simplicial chain-homology proofs of the independent-transversal criterion, deletion-or-explosion dichotomy, and Aharoni--Berger--Meshulam spectral bound, together with an analysis of the Fano-plane numerical obstruction at $B = 6/13$ and the sharp nine-item pricing barrier at $d_* = (\sqrt{2665}-19)/256$.

## Run the Exact Rational Verifier

Uses only the Python 3.9+ standard library with zero floating-point arithmetic and zero third-party packages. Keep assertions enabled (do not pass `-O`).

```sh
(cd paper && python3 -B verify_santaclaus.py)
```

The script exits with status `0`, empty standard error, and terminal line `PASS` in under one second. The bundled `paper/verify_santaclaus.log` is captured directly from this command.

## Scope

All universal structural arguments, induction steps, linear-algebraic rank deductions, and chain-homology proofs are established in `paper/main.tex`. The script `paper/verify_santaclaus.py` independently certifies every rational inequality, coupled algebraic identity, barrier polynomial, dynamic-capacity LP batch comparison, simultaneous tree-rank witness, local/configuration receipt, and small-graph augmented homology check cited in the paper.

Released under the MIT License.
