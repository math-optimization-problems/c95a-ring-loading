# RingC95: Upper Bound `C_95 <= 56/45` for the Ring Loading Constant

This package formalizes in Lean 4.36.0 (`Mathlib v4.36.0`) the upper bound $C_{95} \le 56/45$ for the Schrijver–Seymour–Winkler ring loading sequence constant.

## Mathematical Background & Result

In the ring loading problem introduced by A. Schrijver, P. Seymour, and P. Winkler (*The ring loading problem*, SIAM J. Discrete Math. 11, 1998, `doi:10.1137/s0895480195294994`), demands on a cycle are routed unsplittably from a fractional routing. Tracked as constant `95a` in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems/blob/main/constants/95a.md), the sequence constant $C_{95}$ is the infimum of all real $\alpha$ such that for every integer $m \ge 1$ and all reals $u_i, v_i \ge 0$ with $u_i + v_i \le 1$ ($1 \le i \le m$), there exist choices $z_i \in \{v_i, -u_i\}$ satisfying

$$\left| \sum_{i < k} z_i - \sum_{i \ge k} z_i \right| \le \alpha \qquad (0 \le k \le m).$$

Prior upper bounds on $C_{95}$ include $19/14$ by M. Skutella (*A note on the ring loading problem*, SIAM J. Discrete Math. 30, 2016, `doi:10.1137/14099588x`), $13/10$ by K. Däubel (*An improved upper bound for the ring loading problem*, SIAM J. Discrete Math. 36, 2022, `doi:10.1137/20m1319395`), $5/4$ (starred in the catalogue, i.e. limited independent verification) by F. Unda (`arXiv:2612.08877`, December 2026), $19999/16000$ by Jing Qian (`PALOMAR-2026-12-15-000068`, December 2026), $249/200$ (starred) by Jiarui Xu (December 2026), and $229/184$ by Zichao Wei (`PALOMAR-2026-12-19-000227`, December 2026). The known lower bound $C_{95} \ge 9/8$ is realized by a 14-pair sequence by GitHub user Maks23 and a 12-pair sequence by K. Däubel in issue #12 of the AlphaEvolve problem repository (October 2026).

This package proves $C_{95} \le 56/45 = (5Q - 1)/(4Q)$ with $Q = 45$, lowering Zichao Wei's `229/184` ($Q = 46$) by $1/8280$.

## Formalized Statements

`Challenge.lean` imports only Mathlib and declares three theorems in `namespace RingLoading`, each with a placeholder `sorry`. `Solution.lean` and all modules under `C95/` contain zero `sorry`s and prove matching declarations:

| Declaration | Module | Statement |
| :--- | :--- | :--- |
| `RingLoading.discrepancy_bound` | `Solution` | For all `m : ℕ` and `u v : Fin m → ℝ` with `0 ≤ u i`, `0 ≤ v i`, `u i + v i ≤ 1`, there exists `z` with `z i = v i ∨ z i = -u i` and discrepancy `≤ 56 / 45` at every cut `k : Fin (m + 1)`. |
| `RingLoading.round_edges` | `Solution` | For any fractional cycle routing `(u, v)` with `s i < t i`, `0 ≤ D`, and `u i + v i ≤ D`, there exists an integral routing `(a, b)` increasing every edge load by at most `(56 / 45) * D`. |
| `RingLoading.catalogue_interval` | `Solution` | For the catalogue admissible set `A` (`1 ≤ m`), `IsLeast A (sInf A)`, `9 / 8 ≤ sInf A`, `sInf A ≤ 56 / 45`, and `(229 : ℝ) / 184 - 56 / 45 = 1 / 8280`. |

`comparator.json` configures the Comparator target declarations and permitted axioms (`propext`, `Quot.sound`, `Classical.choice`), and `AxiomAudit.lean` prints the axioms used by the three theorems in `Solution`.

## Proof Architecture

This development adapts the MIT-licensed Lean proof of Zichao Wei (`Q = 46`, `229/184`), which itself adapts Jiarui Xu (`Q = 50`, `249/200`) and Jing Qian (`19999/16000`). The two-reference normalization, splice estimates, odd-cycle lifting, physical cycle routing (`C95/Routing.lean`), and finite `9/8` lower-bound certificate (`C95/Interval.lean`) are retained from those upstream works, while the parameter scale and winding-row closure are reworked for `Q = 45`:

1. **Calibration and Two-Reference Base (`C95/Defs.lean`, `C95/Sec1_TwoRefs.lean`, `C95/Sec2_Splices.lean`, `C95/Sec3_4_Lift.lean`, `C95/Sec5_OddCycles.lean`)**:
   Sets `Qval = 45`, `Hval = 90`, `Nval = 180`, `hval = 44`, `qval = 41`, and `hStar = 49 / 2` (row width `W R.row = Hval + k R.row`, winding period `84` on the signed mesh). Assuming a counterexample to `RingLoadingGoal` yields a `TwoRefContext` containing two `StripPath` references.
2. **Exit-Step and Edgewise Separation Bounds (`C95/TurnExitSteps.lean`, `C95/TurnSpan.lean`, `C95/TurnShortEdges.lean`, `C95/TurnAcross.lean`)**:
   Proves `C95.TwoRefContext.BlockContext.exit_steps` bounding consecutive phase jumps by `|R.phase (i + 1) - R.phase i| ≤ 36`. Adds two targeted `≤ 35` strengthenings for the `15 < tau ≤ 18` regime: `exit_wrap_le35_of_largeA` (when `3.5 < C.A (large pos)`, deficit conservation forces `C.A (large (!pos)) < 1` and `2 * C.r < 1`, yielding `R.V 43 + W - R.V (-43) ≤ 35`) and `exit_zero_le35_of_short_side` (when the exit row satisfies `R.row.u < 11` or `R.row.v < 11`, inner-budget separation forces `R.V (-2) - R.V 2 ≤ 35`).
3. **Translated Fold Costs and Input Gap Separation (`C95/TurnTranslate.lean`, `C95/TurnInputs.lean`, `C95/TurnFold*.lean`)**:
   Establishes `neighbor_price9` (`FoldCost 9`) under the tightened `Q = 45` neighbor bounds (`136 < |p - z|`) and forbidden-zone thresholds (`97 < ...`), covering `44 ≤ rho`, `41 ≤ rho ∧ C.A s ≤ 3.5`, and `40 ≤ rho ∧ C.A s ≤ 0.5`. `C95/TurnInputs.lean` adds `turn_gap_zero`, refines `turn_gap_cut`, and adds `bridge_spike_tests_neg` (`M = 10`, `P = 17`).
4. **Row Closure (`C95/TurnMoving.lean`, `C95/TurnTerminal.lean`, `C95/TurnRow.lean`, `C95/TurnFinal.lean`)**:
   `C95/TurnMoving.lean` defines `SafeMesh` (with private helpers `safeMesh_lab`, `safeMesh_middle`) to feed `mixed_forward` and closes `spike_level_inside`. `C95/TurnRow.lean` splits the 84-edge winding cycle into 82 ordinary edges (`R.phase_inner ≤ 35`), the `i % 84 = 41` zero-side edge (`turn_gap_zero`, `neighbor_price9`, `exit_wrap_le35_of_largeA`), and the `i % 84 = 83` cut-side edge (`turn_gap_cut`, `cut_fold_cost9`, `exit_zero_le35_of_short_side`), with `near_center` calling `C.fold_signed` directly and `spike_bridge` switching to an adjacent anchor (`S.mid + 1` or `S.mid - 1`) under `bridge_spike_tests_neg`. `C95/TurnFinal.lean` derives `no_two_ref_context`: `exit_is_final_or_close` permits either a marked-row exit (ruled out by `exclude_row`) or a terminal exit (`B.exitMark = .final`), which `exclude_final` rules out by comparing terminal values (`lastValue`) across a half-period, with a separate bridge across the spike (`S.mid - 1` to `S.mid + 1`) in the spike case.
5. **Top-Level Theorems (`C95/Main.lean`, `C95/Routing.lean`, `C95/Interval.lean`, `Solution.lean`)**:
   `C95.ring_loading_56_45` and `C95.ring_loads_56_45` discharge `RingLoading.discrepancy_bound` and `RingLoading.round_edges`. `C95/Interval.lean` proves `C95.Interval.attained` (infimum attained), `C95.Interval.upper` (`56 / 45 ∈ admissible`), and `C95.Interval.lower` (`9 / 8 ∈ lowerBounds admissible`) via a private `decide +kernel` certificate on Däubel's 12-pair sequence.

## Scope & Limitations

- `RingLoading.discrepancy_bound` covers all finite lengths `m : ℕ` including `m = 0`; `RingLoading.catalogue_interval` restricts the admissible set to `1 ≤ m` to match `constants/95a.md`. Both endpoint cuts (`k = 0` and `k = m`) are included.
- `RingLoading.round_edges` assumes `0 ≤ D` and distinct ordered demand endpoints `s i < t i`, routing each demand along the half-open arc `[s i, t i)` or its complement.
- The proof establishes existence of a rounding without providing a polynomial-time algorithm or runtime bound.
- The `9/8` bound is Däubel's (checked via `decide +kernel` on his 12-pair sequence in `C95/Interval.lean`); optimality of `56/45` is not claimed.
- This formalization is currently unreviewed by independent human referees.

## Building

```bash
lake exe cache get
lake build
lake build AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Portions Copyright (c) 2026 Jing Qian, Jiarui Xu, and Zichao Wei; Q = 45 modifications Copyright (c) 2026 G. Du. Licensed under the [MIT License](../LICENSE). Upstream MIT notices are listed in [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md).
