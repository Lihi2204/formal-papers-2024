# Formalization of *Annealed Sinkhorn for Optimal Transport: convergence, regularization path and debiasing* (`arXiv:2408.11620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Lénaïc Chizat, *Annealed Sinkhorn for Optimal Transport: convergence, regularization path and debiasing*, `arXiv:2408.11620v1` (2024)
- **Root module**: `Papers.arxiv_2408_11620` ([`Papers/arxiv_2408_11620.lean`](Papers/arxiv_2408_11620/))
- **Namespace**: `Papers.arxiv_2408_11620`
- **Scope**: Complete formalization of all compiled mathematical definitions, algorithms, lemmas, propositions, and theorems in `main.tex` (Sections 1–5 and Appendices B–C; Appendix A describes empirical Julia experiments), under standard Lean axioms only, with explicit counterexamples and sharp repairs for the local source discrepancies documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Annealed Sinkhorn for Optimal Transport: convergence, regularization path and debiasing*
- **Author(s)**: Lénaïc Chizat
- **Copyright**: Copyright © 2024 Lénaïc Chizat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11620 (`arXiv:2408.11620v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2408_11620/Defs.lean) | Simplices, transport polytopes, KL divergences, OT/EOT objectives, rounding projection (`alg:projection`), Annealed / Debiased / Symmetric Sinkhorn recursions, concave schedules, and regularization path objectives |
| [`KLDivergence.lean`](Papers/arxiv_2408_11620/KLDivergence.lean) | Scalar KL Fenchel–Young duality, nonnegativity and zero characterization, bridge to `Matrix.relEntropy`, `KL(π \| π^ref) ≤ log(mn)`, continuity, three-point identities, marginal data processing, and Pinsker's inequality (`lem:pinsker`) |
| [`OnlineMirrorDescent.lean`](Papers/arxiv_2408_11620/OnlineMirrorDescent.lean) | General composite Bregman OMD (`alg:onlineMD`, `prop:OMD`), `1`- and `2`-relative smoothness (`lem:relative-smoothness`), bridge to `Matrix.sinkhornPlan`, OMD equivalence and regret/pointwise bounds (`lem:OMD-sinkhorn`), `t = 1` counterexample and `t ≥ 2` repair, and standard Sinkhorn KL rates (`eq:sinkhorn-mirror`) |
| [`EntropicOT.lean`](Papers/arxiv_2408_11620/EntropicOT.lean) | Bridges to `Convexity.StdSimplex`, `Matrix.transportPolytope`, and `TauCeti.exists_cost_eq_finiteDualValue`; polytope compactness; OT primal/dual attainment; Altschuler–Weed–Rigollet projection lemma (`lem:altschuler`); EOT duality, Schrödinger system, uniqueness, and stability (`lem:gibbs-plan-optimal`) |
| [`Convergence.lean`](Papers/arxiv_2408_11620/Convergence.lean) | Cost-shift invariance, concave schedule limits, cluster-point existence, all three regimes and unified statement of `thm:AS-qualitative`, universal characterization (`thm_AS_qualitative_iff_universal`), fixed-cost converse counterexample, Section 2.3 marginal decomposition (`eq:error-decomp-discussion`), and polynomial schedule rates |
| [`RegularizationPath.lean`](Papers/arxiv_2408_11620/RegularizationPath.lean) | Online path existence (`eq:online-path`), regularization path existence/uniqueness (`eq:Fprox`), Fenchel duality (`lem:duality-proxy`), online vs. regularization path comparison (`prop:onl-vs-reg`), `ℓ₁` marginal bound (`lem:ell1-regpath`), counterexample to literal `eq:reg-path-bound`, and repaired rate (`thm:regularization-path`) |
| [`Debiasing.lean`](Papers/arxiv_2408_11620/Debiasing.lean) | Debiased target marginal (`eq:debiasing`), positivity and polytope feasibility of Debiased Annealed Sinkhorn (`alg:debiased-annealed-sinkhorn`), asymptotic debiasing (`prop:asymptotic-debiasing`) for general potentials and Annealed Sinkhorn potentials, optimal `κ = 2/3` exponent, and `2 × 2` uniqueness/non-vacuity witnesses |
| [`SymmetricSinkhorn.lean`](Papers/arxiv_2408_11620/SymmetricSinkhorn.lean) | Positivity and normalization of Symmetric Annealed Sinkhorn (`alg:symmetric-annealed-sinkhorn`), step-size `1/2` OMD identity and regret bounds, convergence characterization (`symAnnealedSinkhorn_converges_ot`, `symAnnealedSinkhorn_converges_iff_universal`), and symmetric regularization path uniqueness (`eq:Fprox-sym`) |

## Statement Correspondence

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Section 1 (`eq:OT`, `eq:EOT`, `eq:sinkhorn`) | `otVal`, `eotObj`, `eotVal`, `exists_isMinOn_otVal`, `eotVal_exists_unique_min`, `annealedSinkhornPlan_const_eq_sinkhornPlan` |
| `alg:annealed-sinkhorn` (`main.tex:117-131`) | `annealedSinkhornFactors`, `annealedSinkhornPlan`, `annealedSinkhornFactors_pos`, `annealedSinkhornPlan_inRowFreePolytope` |
| `thm:AS-qualitative`, `eq:doubly-regularized` (`main.tex:171-191`) | `annealedSinkhornPlan_exists_subseq`, `thm_AS_qualitative_eot`, `thm_AS_qualitative_ot`, `thm_AS_qualitative_relaxed`, `thm_AS_qualitative`, `thm_AS_qualitative_iff_universal`, `not_only_if_fixed_cost_thm_AS_qualitative` |
| `lem:OMD-sinkhorn`, `eq:OMD-sinkhorn`, `eq:OMD-sinkhorn-pos`, `eq:sinkhorn-mirror` (`main.tex:229-244`) | `annealedSinkhornPlan_isOMDStep`, `omdStepObj_annealedSinkhorn_single_step`, `omdStepObj_annealedSinkhorn_step_le`, `omdStepObj_annealedSinkhorn_t1_counterexample`, `omdStepObj_annealedSinkhorn_avg_le`, `omdStepObj_annealedSinkhorn_le_pos`, `sinkhorn_kl_rate`, `sinkhorn_kl_rate_sInf` |
| `lem:altschuler`, `alg:projection` (`main.tex:308-329`) | `projectTransportPlan`, `projectTransportPlan_inTransportPolytope`, `l1NormMat_projectTransportPlan_sub_le`, `lem_altschuler` |
| Section 2.3 (`eq:error-decomp-discussion`, `main.tex:345-353`) | `annealedSinkhorn_marginal_l1_decomp`, `annealedSinkhorn_poly_schedule_rate`, `annealedSinkhorn_poly_schedule_rate_one_third` |
| `lem:pinsker` (`main.tex:357-359`) | `l1NormVec_sub_le_sqrt_two_mul_klVec`, `l1NormVec_sub_le_sqrt_two_mul_klVec_of_support` |
| `eq:online-path`, `eq:Fprox` (`main.tex:373-381`) | `onlinePathObj`, `onlinePath_exists`, `regPathObj`, `regPathVal`, `regPathObj_exists_unique_min` |
| `prop:onl-vs-reg` (`main.tex:384-389`) | `prop_onl_vs_reg`, `prop_onl_vs_reg_poly` |
| `thm:regularization-path`, `eq:reg-path-bound`, `eq:rate-reg-path` (`main.tex:414-424`) | `thm_regularization_path`, `thm_regularization_path_poly`, `thm_regularization_path_poly_half`, `max_neg_sub_one_ge_neg_half`, `reg_path_bound_missing_oscNorm_counterexample`, `not_forall_reg_path_bound_literal` |
| `lem:ell1-regpath` (`main.tex:463-468`) | `lem_ell1_regpath` |
| `lem:duality-proxy`, `eq:proxy-dual`, `eq:proxy-primal-dual` (`main.tex:501-510`) | `regPathDualObj`, `regPathDualObj_le_regPathObj`, `regPathDualObj_eq_regPathObj_iff`, `lem_duality_proxy` |
| `alg:debiased-annealed-sinkhorn` (`main.tex:544-559`) | `debiasedAnnealedSinkhornFactors`, `debiasedAnnealedSinkhornPlan`, `debiasedAnnealedSinkhornFactors_pos`, `debiasedAnnealedSinkhornPlan_inRowFreePolytope` |
| `prop:asymptotic-debiasing`, `eq:debiasing`, `eq:debiasing-error` (`main.tex:564-575, 600`) | `debiasedMarginal`, `prop_asymptotic_debiasing`, `prop_asymptotic_debiasing_annealedSinkhorn`, `debiased_rate_optimal_exponent` |
| Section 5 (`alg:symmetric-annealed-sinkhorn`, `eq:Fprox-sym`, `main.tex:622-662`) | `symmetricAnnealedSinkhornFactors`, `symmetricAnnealedSinkhornPlan`, `symAnnealedSinkhorn_omd_identity`, `symAnnealedSinkhorn_omd_step_le`, `symAnnealedSinkhorn_omd_le_pos`, `symAnnealedSinkhorn_converges_ot`, `symAnnealedSinkhorn_plan_converges_ot`, `symAnnealedSinkhorn_converges_iff_universal`, `symRegPathObj_exists_unique_min` |
| `lem:gibbs-plan-optimal`, `eq:schrodinger-system` (`main.tex:703-735`) | `schrodinger_system_of_diagScale_gibbs`, `schrodinger_osc_bounds_of_diagScale_gibbs`, `diagScale_gibbs_isMinOn_eotObj`, `eotDualObj_eq_of_diagScale_gibbs`, `gibbs_dual_formula_counterexample`, `gibbs_stability`, `gibbs_stability_dual_unique` |
| `alg:onlineMD`, `prop:OMD`, `eq:onlineMD`, `lem:relative-smoothness` (`main.tex:748-775`) | `bregmanDiv`, `IsRelativelySmoothOn`, `IsOMDStep`, `omd_single_step_le`, `omd_guarantees`, `kl_rowMarginals_relSmooth`, `kl_colMarginals_relSmooth`, `kl_rowColMarginals_relSmooth` |

## Formalization Notes

1. **Step decrease at $t = 1$ in `lem:OMD-sinkhorn` (`main.tex:230`, `arXiv:2408.11620v1`)**:
   The lemma states that $F_t(\pi_t) \le F_t(\pi_{t-1})$ for any $t \ge 1$. At $t = 1$, however, the initial matrix $\pi_0 = e^{-\beta_0 c}$ does not necessarily satisfy the column marginal constraint $\pi_0 \in \Gamma(*, q)$, so the OMD descent step applied with reference point $\pi_0$ need not hold. We prove an explicit $2 \times 2$ counterexample under all standing hypotheses in `Papers.arxiv_2408_11620.omdStepObj_annealedSinkhorn_t1_counterexample` and `Papers.arxiv_2408_11620.not_forall_omdStepObj_annealedSinkhorn_step_le_one`, and formalize the sharp repair $F_t(\pi_t) \le F_t(\pi_{t-1})$ for all $t \ge 2$ in `Papers.arxiv_2408_11620.omdStepObj_annealedSinkhorn_step_le`. Because $F_k(\pi_k)$ is antitone on $k \ge 1$, the averaged regret bound (`omdStepObj_annealedSinkhorn_avg_le`) and pointwise bound (`omdStepObj_annealedSinkhorn_le_pos`) hold for all $t \ge 1$ as stated.
2. **Fixed-cost converse in `thm:AS-qualitative` (`main.tex:177`, `arXiv:2408.11620v1`)**:
   The remark that $\pi_\infty$ is an optimal transport plan if and only if $\beta_\infty = +\infty$ and $\alpha_\infty = 0$ fails if the problem data $(c, p, q)$ are fixed (e.g., for $c = 0$ and constant $\beta_t = 1$, every feasible plan is optimal; proved in `Papers.arxiv_2408_11620.not_only_if_fixed_cost_thm_AS_qualitative`). The equivalence holds universally across all problem instances `(m, n, c, p, q)`, formalized in `Papers.arxiv_2408_11620.thm_AS_qualitative_iff_universal` (and for Symmetric Annealed Sinkhorn in `Papers.arxiv_2408_11620.symAnnealedSinkhorn_converges_iff_universal`).
3. **Missing $\Vert c \Vert_{\mathrm{osc}}$ factor in `thm:regularization-path` / `eq:reg-path-bound` (`main.tex:417, 457`, `arXiv:2408.11620v1`)**:
   The inequality in `eq:reg-path-bound` omits the trailing factor $\Vert c \Vert_{\mathrm{osc}}$ inherited from `lem:altschuler` (`main.tex:311`) on the relaxation error term. We prove an explicit $2 \times 2$ counterexample to the literal inequality in `Papers.arxiv_2408_11620.reg_path_bound_missing_oscNorm_counterexample` and `Papers.arxiv_2408_11620.not_forall_reg_path_bound_literal`, and formalize the repaired bound including `* oscNorm c` in `Papers.arxiv_2408_11620.thm_regularization_path`, preserving the polynomial annealing rates in `thm_regularization_path_poly` and `thm_regularization_path_poly_half`.
4. **Dual potential scaling in `lem:gibbs-plan-optimal` (`main.tex:715, 724`, `arXiv:2408.11620v1`)**:
   The lemma writes $(u_t, v_t) = (\log(a_t / m), \log(b_t / n))$, omitting the $\beta_t^{-1}$ factor and inverting $m, n$ relative to $\pi^{\mathrm{ref}} = (mn)^{-1} \mathbf{1}_m \mathbf{1}_n^\top$. We prove a concrete counterexample showing this literal formula does not maximize `eotDualObj` in `Papers.arxiv_2408_11620.gibbs_dual_formula_counterexample`, and prove primal–dual optimality for $(u_t, v_t) = (\beta_t^{-1} \log(m a_t), \beta_t^{-1} \log(n b_t))$ in `Papers.arxiv_2408_11620.eotDualObj_eq_of_diagScale_gibbs`.
5. **Minor display typos**:
   - `alg:onlineMD` (`main.tex:753`) writes $D_h(x | x_t)$ rather than $D_h(x | x_{t-1})$ inside the proximal step defining $x_t$ (formalized with the previous iterate in `IsOMDStep`).
   - Section 5 (`main.tex:631`) repeats $\log((\pi_t \mathbf{1}) \oslash p)$ instead of $\log((\pi_t^\top \mathbf{1}) \oslash q)$ in the symmetric OMD gradient, and describes the OMD step on the unnormalized scaling iterate $\mathrm{diag}(a_t) e^{-\beta_t c} \mathrm{diag}(b_t)$ prior to the simplex normalization in `alg:symmetric-annealed-sinkhorn` (`symAnnealedSinkhorn_omd_identity`, `symAnnealedSinkhorn_plan_converges_ot`).
   - Section 4 (`main.tex:600`) prints $O(t^{-\kappa} + t^{2(1-\kappa)})$ instead of $O(t^{-\kappa} + t^{2(\kappa-1)})$ for the hypothetical $O(\alpha_t^2)$ debiasing rate (`debiased_rate_optimal_exponent`).
   - Dual variable dimension labels in `main.tex:472, 478, 504, 697` swap $u \in \mathbb{R}^n, v \in \mathbb{R}^m$ for $u \in \mathbb{R}^m, v \in \mathbb{R}^n$ (and `main.tex:91` swaps $p \in \Delta_n^*, q \in \Delta_m^*$ for $c \in \mathbb{R}^{m \times n}$).
