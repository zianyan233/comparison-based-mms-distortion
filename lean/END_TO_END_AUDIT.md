# End-to-end Lean 4 audit

The standalone formalization in [EndToEnd.lean](EndToEnd.lean) (5,267 lines) starts from raw additive item valuations `CompMMS.Valuation n m` (`Fin n → Fin m → ℝ`), complete labeled allocations `CompMMS.Allocation n m` (`Fin m → Fin n`), bundle sums, maximin shares (`goodsMMS` / `choresMMS`), and full bundle-ranking equivalence classes (`CompatClass R`). The verification record in [end_to_end_verification.log](end_to_end_verification.log) logs the exact Lean toolchain (`Lean 4.36.0`), standalone compiler invocation with `-DwarningAsError=true`, exit status `0`, and `#print axioms` output for every public top-level theorem.

## Domain and endpoints

| Mathematical object | Lean definition | Interpretation |
| --- | --- | --- |
| Agents, items, and additive profiles | `CompMMS.Valuation n m`, `CompMMS.Nonneg` | Nonnegative functions `Fin n → Fin m → ℝ`. |
| Complete $n$-partition | `CompMMS.Allocation n m`, `CompMMS.bundle` | Total assignment `Fin m → Fin n`; conservation proved in `CompMMS.sum_bundles`. |
| Bundle cost / value | `CompMMS.bundleSum`, `CompMMS.bundleValue` | Sum of agent $i$'s item values over `bundle A j`. |
| Maximin shares | `CompMMS.choresMMS`, `CompMMS.goodsMMS` | `sInf` of partition maxima (chores) and `sSup` of partition minima (goods); `exists_choresMMS_partition` and `exists_goodsMMS_partition` show attainment on finite nonempty spaces. |
| Bundle-ranking classes | `CompMMS.sameRanking`, `CompMMS.Ranking`, `CompMMS.CompatClass` | Equivalence on `Fin n → Finset (Fin m) → Finset (Fin m) → Prop` comparing all bundle pairs per agent. |
| Worst-case distortion | `CompMMS.choresLoss`, `CompMMS.choresAlphaOpt`, `CompMMS.goodsLoss`, `CompMMS.goodsAlphaOpt`, `CompMMS.ClassChoresDistortionAtMost`, `CompMMS.ClassChoresDistortionAtLeast` | Ratio of achieved bundle cost/value to individual MMS divided by the cardinal optimum $\alpha^*(v)$ (reciprocal loss for goods). |
| Deterministic comparison trees | `CompMMS.QueryComplexity.CompTree`, `CompTree.eval`, `CompTree.depth` | Adaptive binary trees querying `bundleSum (v i) X ≤ bundleSum (v i) Y` and outputting an allocation at each leaf. |

## Manuscript results mapped to Lean theorems

| Manuscript result | Lean symbols | What is formally verified |
| --- | --- | --- |
| Observation 4.13 & Row-mixing | `CompMMS.observation_4_13_chores`, `observation_4_13_goods`, `row_mixing_chores`, `row_mixing_goods` | Optimal full-ranking distortion on a ranking class reduces to mixing rows from compatible valuations (with positive-MMS restriction where required). |
| Threshold Lemma (`lem:threshold`) | `CompMMS.threshold_lemma_chores`, `threshold_lemma_goods`, `row_mixing_cardinal_consequence_chores` | Deterministic full-ranking distortion at most $\alpha$ holds iff every profile in the class with $\alpha^*(v) \le 1$ (or $\mathrm{MMS}=1$ under mixing) admits an $\alpha$-$\mathrm{MMS}$ allocation. |
| Two-agent exactness (`prop:two`) | `CompMMS.TwoAgents.two_agent_chores_distortion_one`, `two_agent_goods_distortion_one` | For $n = 2$ and every $m \in \mathbb{N}$, deterministic full-ranking distortion is $1$ for both chores and goods (cut-and-choose using agent $0$'s full bundle comparison). |
| Strict refinement (`lem:refine`) | `CompMMS.LowerCerts.refinement_sameRanking`, `refinement_strict_order`, `limit_lower_bound_chores`, `limit_lower_bound_goods` | Binary perturbation `2^e` refines any base matrix into a strict common ranking (`binWeight_inj`) without disturbing non-passing bundles, transferring base gaps to strict full-ranking distortion lower bounds. |
| Concrete lower bounds (`thm:three-nine`, `(4,11)`) | `CompMMS.LowerCerts.three_chores_lower`, `three_goods_lower`, `goods_chores_separation_3_9`, `four_chores_v2_lower`, `four_goods_lower` | Exact strict-ranking lower bounds $44/43$ at $(3,9)$ chores, $40/39$ at $(3,9)$ goods, strict separation $40/39 - 44/43 = 4/1677$, $31/30$ at $(4,11)$ chores (`R_chore4_v2`), and $21/20$ at $(4,11)$ goods via kernel branch-and-bound (`no_three_way_cover_bb`, `no_four_way_cover_bb`, `no_three_way_cover_ge_bb`, `no_four_way_cover_ge_bb`). |
| Tight `(4,11)` v2 bound (`thm:v2-exact`) | `CompMMS.V2Class.v2_mms_transfer`, `v2_upper_bound`, `v2_exact_distortion` | Explicit fixed allocation `v2FixedAlloc` achieves distortion at most $31/30$ on the entire strict ranking class `R_chore4_v2` via the 8-inequality dual certificate, matching `four_chores_v2_lower`. |
| Ordered equal-weight & finite reduction (`sec:nine`, `prop:finite-red`) | `CompMMS.OrderedReduction.*`, `CompMMS.FiniteSizeReduction.global_chores_distortion_mono`, `finite_size_reduction_chores`, `finite_size_reduction_iff` | Zero-padding, row scaling, nonempty partition normalization, uniform block adjustment, nonincreasing sorting (`Tuple.sortDesc`), greedy pullbacks (`chores_pullback`, `goods_pullback`), and $\sup_m D_{n,m} = D_{n, n^{2n}}$ (`finite_size_reduction_iff`). |
| Two-agent EF1 / PROP1 query bounds (`prop:ef1-two`) | `CompMMS.QueryComplexity.twoAgentEF1Tree_depth`, `twoAgentEF1Tree_correct`, `two_agent_ef1_depth_lb`, `two_agent_prop1_depth_lb` | Explicit comparison tree of depth $\le \lceil \log_2 m \rceil + 2$ achieves chore EF1 (hence PROP1 via `ef1_implies_prop1`) for all $m$; matching lower bounds $m \le 2^{\text{depth}} \cdot 2$ (EF1) and $m \le 2^{\text{depth}} \cdot 4$ (PROP1). |
| Variable-$n$ EF1 / PROP1 lower bounds (`thm:var-n`) | `CompMMS.QueryComplexity.central_binom_lower`, `central_binom_even_upper`, `choose_upper_sq`, `var_n_prop1_depth_lb`, `var_n_prop1_depth_lb_t1`, `var_n_prop1_depth_log_lb`, `var_n_ef1_depth_log_lb` | Explicit depth bounds $(n/2)\log_2 t - \log_2(2n\sqrt{nt-1}) \le d$ for $m \ge 2(nt-1)$ ($t \ge 1$) and $2^d \cdot 2n\sqrt{n-1} \ge 2^{n-1}$ at $t=1$, for both PROP1 and EF1. |

## Scope boundaries (Python vs. Lean)

- The exhaustive polyhedral vertex-and-cut loops proving the $44/43$ chores upper bound and $39/40$ goods upper bound across all real inputs at $(3,8)$ and $(3,9)$ (Theorem `thm:three-nine` upper bounds), as well as the $23^4 = 279{,}841$-profile $\pm 1$ four-agent grid search, the $3^{10} = 59{,}049$ five-item ternary verification, and the $K = 10^8$ strict common-ranking simulation remain verified by the standalone exact rational script [verify.py](../scripts/verify.py) (checked against [results.txt](../scripts/results.txt)) rather than Lean kernel reduction.
- Every statement proved in Lean quantifies over unbounded real valuations `Fin n → Fin m → ℝ` (and unbounded `m`, `n`, `t` where stated) without sampling or heuristic shortcuts.

## Kernel dependencies

Compiling `lean/EndToEnd.lean` with `-DwarningAsError=true` exited with code `0` and zero warnings. A static check confirmed zero occurrences of `sorry`, `admit`, custom `axiom`, `Lean.ofReduceBool`, or `Lean.trustCompiler`. Running `#print axioms` on all 96 public top-level theorems gave:

| Exact axiom set | Number of theorems |
| --- | ---: |
| `[propext, Classical.choice, Quot.sound]` | 95 |
| `[propext, Quot.sound]` | 1 |
