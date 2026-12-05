module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Viet An, Nguyen Van Tuyen, "On
   second-order optimality conditions for $C^{1,1}$ optimization problems via Lagrangian
   functions", arXiv:2412.19557, https://arxiv.org/abs/2412.19557. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19557.NecessaryConditions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Second-Order Sufficient Optimality Conditions for $C^{1,1}$ Constrained Optimization

Formalization of Section 4 of `arXiv:2412.19557`: second-order sufficient optimality conditions
for isolated local solutions of order 2 of `(P1)` via the limiting second-order subdifferential
of the Lagrangian, together with full formalizations of Examples 4.2 and 4.3.

## Main declarations

- `Papers.arxiv_2412_19557.ConstrainedProblem.secondOrder_sufficient`:
  Theorem 4.1 (if $\bar{x} \in X$, $(\bar{\lambda}, \bar{\mu}) \in \Lambda(\bar{x})$, and
  $\langle z, v \rangle > 0$ for all $v \in (T(\bar{x}, X) \cap C(\bar{x})) \setminus \{0\}$ and
  all $z \in \partial^2 \mathcal{L}(\bar{x}, \bar{\lambda}, \bar{\mu})(v)$, then $\bar{x}$ is an
  isolated local solution of order 2).
- `Papers.arxiv_2412_19557.example42Problem`,
  `Papers.arxiv_2412_19557.example42_isolated_local_sol_order2`:
  complete formalization of Example 4.2 on $\mathbb{R}^2$.
- `Papers.arxiv_2412_19557.example43Problem`,
  `Papers.arxiv_2412_19557.example43_isolated_local_sol_order2`:
  complete formalization of Example 4.3 on $\mathbb{R}^2$ (separating Theorem 4.1 from Feng–Li
  2020 Theorem 4.2).

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.19557`, Section 4):
- Theorem 4.1: `ConstrainedProblem.secondOrder_sufficient`.
- Example 4.2: `example42Problem`, `example42Obj_eq_integral`, `example42_unique_stationary`,
  `example42_activeMultiplierSet_eq_singleton`, `example42_criticalCone_eq_singleton`,
  `example42_isolated_local_sol_order2`.
- Example 4.3: `example43Problem`, `example43_unique_multiplier`,
  `example43_secondOrderSubdiff_lagrangian`, `example43_subdiff_pos`,
  `example43_isolated_local_sol_order2`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff NNReal Matrix

namespace Papers.arxiv_2412_19557

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma tendsto_slope_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {xBar v : H}
    (hφ : DifferentiableAt ℝ φ xBar) {t : ℕ → ℝ} {vSeq : ℕ → H}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun k ↦ (φ (xBar + t k • vSeq k) - φ xBar) / t k) atTop
      (𝓝 ⟪gradient φ xBar, v⟫_ℝ) := by
  have hgrad := hφ.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL, hasFDerivAt_iff_tendsto] at hgrad
  have hstep_tendsto : Tendsto (fun k ↦ xBar + t k • vSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht0.smul hv)
  have hcomp := hgrad.comp hstep_tendsto
  rw [tendsto_zero_iff_norm_tendsto_zero] at hcomp
  have hquot_zero : Tendsto (fun k ↦
      (φ (xBar + t k • vSeq k) - φ xBar - ⟪gradient φ xBar, t k • vSeq k⟫_ℝ) / t k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun k ↦ ‖xBar + t k • vSeq k - xBar‖⁻¹ *
        ‖φ (xBar + t k • vSeq k) - φ xBar -
          (innerSL ℝ (gradient φ xBar)) (xBar + t k • vSeq k - xBar)‖ *
        ‖vSeq k‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos k)]
      have hdiff : xBar + t k • vSeq k - xBar = t k • vSeq k := add_sub_cancel_left xBar _
      have h1 : ‖xBar + t k • vSeq k - xBar‖⁻¹ *
          ‖φ (xBar + t k • vSeq k) - φ xBar -
            (innerSL ℝ (gradient φ xBar)) (xBar + t k • vSeq k - xBar)‖ *
          ‖vSeq k‖ =
          |φ (xBar + t k • vSeq k) - φ xBar - ⟪gradient φ xBar, t k • vSeq k⟫_ℝ| / t k := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (ht_pos k).le, innerSL_apply_apply,
          Real.norm_eq_abs]
        by_cases hvk : ‖vSeq k‖ = 0
        · have hvk0 : vSeq k = 0 := norm_eq_zero.mp hvk
          simp [hvk0]
        · rw [mul_inv, mul_comm (t k)⁻¹ (‖vSeq k‖)⁻¹]
          field_simp [hvk, (ht_pos k).ne']
      rw [← h1]
    · simpa using hcomp.mul hv.norm
  have hlin : Tendsto (fun k ↦ ⟪gradient φ xBar, vSeq k⟫_ℝ) atTop (𝓝 ⟪gradient φ xBar, v⟫_ℝ) :=
    tendsto_const_nhds.inner hv
  have hsum := hquot_zero.add hlin
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [inner_smul_right]
  field_simp [(ht_pos k).ne']
  ring

/-! ### 1. Second-Order Sufficient Optimality Condition (Theorem 4.1) -/

namespace ConstrainedProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {m p : ℕ}

/-- **Theorem 4.1**: Let $\bar{x} \in X$ be a feasible point of
`(P1)` with Lagrange multiplier $(\bar{\lambda}, \bar{\mu}) \in \Lambda(\bar{x})$. Assume that
for every $v \in [T(\bar{x}, X) \cap C(\bar{x})] \setminus \{0\}$ and every
$z \in \partial^2 \mathcal{L}(\bar{x}, \bar{\lambda}, \bar{\mu})(v)$, one has
$\langle z, v \rangle > 0$. Then $\bar{x}$ is an isolated local solution of order $2$ of `(P1)`. -/
theorem secondOrder_sufficient (P : ConstrainedProblem H m p) (hP : P.IsC11Problem) {xBar : H}
    (hxBar : xBar ∈ P.feasibleSet) {lam : Fin m → ℝ} {mu : Fin p → ℝ}
    (hmult : (lam, mu) ∈ P.lagrangeMultipliers xBar)
    (hpos : ∀ v ∈ posTangentConeAt P.feasibleSet xBar ∩ P.criticalCone xBar, v ≠ 0 →
      ∀ z ∈ secondOrderSubdiff (fun x ↦ P.lagrangian x lam mu) xBar v, 0 < ⟪z, v⟫_ℝ) :
    P.IsIsolatedLocalSolOrder2 xBar := by
  by_contra hnot
  rw [P.isIsolatedLocalSolOrder2_iff_nonneg xBar] at hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ x ∈ P.feasibleSet ∩ Metric.ball xBar (1 / ((k : ℝ) + 1)),
      P.obj x < P.obj xBar + (1 / ((k : ℝ) + 1)) * ‖x - xBar‖ ^ 2 := by
    intro k
    have hk_pos : (0 : ℝ) < 2 / ((k : ℝ) + 1) := by positivity
    obtain ⟨x, hx_mem, hx_lt⟩ := hnot hxBar (2 / ((k : ℝ) + 1)) hk_pos
      (Metric.ball xBar (1 / ((k : ℝ) + 1))) (Metric.ball_mem_nhds xBar (by positivity))
    refine ⟨x, hx_mem, ?_⟩
    convert hx_lt using 2
    ring
  choose xSeq hxSeq_mem hxSeq_lt using hex
  have hxSeq_ne : ∀ k : ℕ, xSeq k ≠ xBar := fun k hxeq ↦ by
    have hlt := hxSeq_lt k
    rw [hxeq, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  let t : ℕ → ℝ := fun k ↦ ‖xSeq k - xBar‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hxSeq_ne k))
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp only [t]
    rw [Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact (Metric.mem_ball.mp (hxSeq_mem k).2).le
  let vSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (xSeq k - xBar)
  have hv_norm : ∀ k, ‖vSeq k‖ = 1 := fun k ↦ by
    dsimp only [vSeq, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hxSeq_ne k)))]
  have hv_bdd : Bornology.IsBounded (Set.range vSeq) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hv_norm k).le
  obtain ⟨v, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hv_bdd fun k ↦ Set.mem_range_self k
  have hv_ne : v ≠ 0 := by
    have hnorm1 : ‖v‖ = 1 := by
      have hlim : Tendsto (fun k ↦ ‖vSeq (φ k)‖) atTop (𝓝 ‖v‖) := hφ_lim.norm
      simp only [hv_norm] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    exact norm_ne_zero_iff.mp (by rw [hnorm1]; exact one_ne_zero)
  have hv_tan : v ∈ posTangentConeAt P.feasibleSet xBar := by
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun k ↦ t (φ k), fun k ↦ vSeq (φ k), fun k ↦ ht_pos (φ k),
      ht_tendsto.comp hφ_mono.tendsto_atTop, hφ_lim, fun k ↦ ?_⟩
    have hstep : xBar + t (φ k) • vSeq (φ k) = xSeq (φ k) := by
      dsimp only [vSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
    rw [hstep]
    exact (hxSeq_mem (φ k)).1
  have hv_crit : v ∈ P.criticalCone xBar := by
    have hv_lin : v ∈ P.linearizedCone xBar :=
      P.posTangentConeAt_subset_linearizedCone hxBar
        (fun i ↦ (hP.2.1 i).1.differentiable one_ne_zero xBar)
        (fun j ↦ (hP.2.2 j).1.differentiable one_ne_zero xBar) hv_tan
    refine ⟨?_, hv_lin⟩
    have hgrad_obj_le : ⟪gradient P.obj xBar, v⟫_ℝ ≤ 0 := by
      have hslope := tendsto_slope_of_hasGradientAt (hP.1.1.differentiable one_ne_zero xBar)
        (fun k ↦ ht_pos (φ k)) (ht_tendsto.comp hφ_mono.tendsto_atTop) hφ_lim
      have hstep : ∀ k, xBar + t (φ k) • vSeq (φ k) = xSeq (φ k) := fun k ↦ by
        dsimp only [vSeq]
        rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
      have hslope' : Tendsto (fun k ↦ (P.obj (xSeq (φ k)) - P.obj xBar) / t (φ k)) atTop
          (𝓝 ⟪gradient P.obj xBar, v⟫_ℝ) := by
        simpa only [Function.comp_apply, hstep] using hslope
      have hrhs_lim : Tendsto (fun k ↦ (1 / (((φ k : ℝ)) + 1)) * t (φ k)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).mul
          (ht_tendsto.comp hφ_mono.tendsto_atTop)
      refine le_of_tendsto_of_tendsto hslope' hrhs_lim (Eventually.of_forall fun k ↦ ?_)
      rw [div_le_iff₀ (ht_pos (φ k))]
      have hlt := hxSeq_lt (φ k)
      have hsq : ‖xSeq (φ k) - xBar‖ ^ 2 = t (φ k) * t (φ k) := by dsimp only [t]; ring
      rw [hsq] at hlt
      linarith
    have hgrad_obj_ge : 0 ≤ ⟪gradient P.obj xBar, v⟫_ℝ := by
      have hL0 := congrArg (fun u ↦ ⟪u, v⟫_ℝ) hmult.2.1
      rw [P.gradient_lagrangian lam mu
        (hP.1.1.differentiable one_ne_zero xBar)
        (fun i ↦ (hP.2.1 i).1.differentiable one_ne_zero xBar)
        (fun j ↦ (hP.2.2 j).1.differentiable one_ne_zero xBar),
        inner_add_left, inner_add_left, inner_zero_left] at hL0
      simp only [sum_inner, inner_smul_left, RCLike.conj_to_real] at hL0
      have hsum_ineq : ∑ i : Fin m, lam i * ⟪gradient (P.ineqCon i) xBar, v⟫_ℝ ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        by_cases hi : i ∈ P.activeIndexSet xBar
        · exact mul_nonpos_of_nonneg_of_nonpos (hmult.1 i) (hv_lin.1 i hi)
        · have hne : P.ineqCon i xBar ≠ 0 := by simpa [mem_activeIndexSet_iff] using hi
          have hlam0 : lam i = 0 := (mul_eq_zero.mp (hmult.2.2 i)).resolve_right hne
          simp [hlam0]
      have hsum_eq : ∑ j : Fin p, mu j * ⟪gradient (P.eqCon j) xBar, v⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hv_lin.2 j]
      linarith
    exact le_antisymm hgrad_obj_le hgrad_obj_ge
  let L : H → ℝ := fun x ↦ P.lagrangian x lam mu
  have hL_c11 : IsC11 L := hP.lagrangian lam mu
  have hclaim : ∀ k : ℕ, ∃ z' ∈ secondOrderSubdiff L
      (Classical.choose (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2) (vSeq (φ k)),
      (1 / 2 : ℝ) * ⟪z', vSeq (φ k)⟫_ℝ ≤ 1 / (((φ k : ℝ)) + 1) := by
    intro k
    have h2 := (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
      (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2
    set ξk := Classical.choose h2
    obtain ⟨_, z, hz, hineq⟩ := Classical.choose_spec h2
    rw [hmult.2.1, inner_zero_left, sub_zero] at hineq
    have hx_eq : xSeq (φ k) - xBar = t (φ k) • vSeq (φ k) := by
      dsimp only [vSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul]
    have hz_t : z ∈ secondOrderSubdiff L (Classical.choose h2) (t (φ k) • vSeq (φ k)) := by
      simpa only [hx_eq] using hz
    change z ∈ secondOrderSubdiff L ξk (t (φ k) • vSeq (φ k)) at hz_t
    rw [hx_eq] at hineq
    have hz_smul : z ∈ (fun w ↦ t (φ k) • w) '' secondOrderSubdiff L ξk (vSeq (φ k)) := by
      rwa [← secondOrderSubdiff_smul_nonneg isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.mem_univ ξk) (ht_pos (φ k)).le (vSeq (φ k))]
    rcases hz_smul with ⟨z', hz', rfl⟩
    refine ⟨z', hz', ?_⟩
    rw [inner_smul_left, inner_smul_right] at hineq
    simp only [RCLike.conj_to_real] at hineq
    have hL_diff : L (xSeq (φ k)) - L xBar ≤ (1 / (((φ k : ℝ)) + 1)) * (t (φ k)) ^ 2 := by
      have hsum_lam_x : ∑ i : Fin m, lam i * P.ineqCon i (xSeq (φ k)) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hmult.1 i) ((hxSeq_mem (φ k)).1.1 i)
      have hsum_lam_xBar : ∑ i : Fin m, lam i * P.ineqCon i xBar = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hmult.2.2 i
      have hsum_mu_x : ∑ j : Fin p, mu j * P.eqCon j (xSeq (φ k)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [(hxSeq_mem (φ k)).1.2 j]
      have hsum_mu_xBar : ∑ j : Fin p, mu j * P.eqCon j xBar = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hxBar.2 j]
      have hobj := (hxSeq_lt (φ k)).le
      dsimp only [L, lagrangian, t] at hobj ⊢
      linarith
    have htsq : 0 < (t (φ k)) ^ 2 := sq_pos_of_pos (ht_pos (φ k))
    have hcomb : (1 / 2 : ℝ) * (t (φ k)) ^ 2 * ⟪z', vSeq (φ k)⟫_ℝ ≤
        (1 / (((φ k : ℝ)) + 1)) * (t (φ k)) ^ 2 := by linarith
    exact le_of_mul_le_mul_right (by linarith) htsq
  choose z'Seq hz'_mem hz'_le using hclaim
  set ξSeq : ℕ → H := fun k ↦ Classical.choose (secondOrder_taylor_c11 isOpen_univ
    (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (ht_tendsto.comp hφ_mono.tendsto_atTop)
    have hξ_seg := (Classical.choose_spec (secondOrder_taylor_c11 isOpen_univ
      (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2).1
    rcases (segment_eq_image' ℝ xBar (xSeq (φ k))).subset hξ_seg with ⟨s, hs, hs_eq⟩
    have hsub : ξSeq k - xBar = s • (xSeq (φ k) - xBar) := by
      dsimp only [ξSeq]
      rw [← hs_eq, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  obtain ⟨U, hU, K, hK⟩ := secondOrderSubdiff_locally_bounded isOpen_univ (hL_c11.isC11On Set.univ)
    (Set.mem_univ xBar)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hξ_tendsto.eventually hU)
  have hz'_bdd : Bornology.IsBounded (Set.range (fun k ↦ z'Seq (k + M))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(K : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb := hK (ξSeq (k + M)) (hM (k + M) (Nat.le_add_left M k)) (vSeq (φ (k + M)))
      (z'Seq (k + M)) (hz'_mem (k + M))
    rwa [hv_norm, mul_one] at hb
  obtain ⟨zStar, _, ψsub, hψ_mono, hψ_lim⟩ :=
    tendsto_subseq_of_bounded hz'_bdd fun k ↦ Set.mem_range_self k
  have hzStar_mem : zStar ∈ secondOrderSubdiff L xBar v :=
    secondOrderSubdiff_graph_closed isOpen_univ (hL_c11.isC11On Set.univ) (Set.mem_univ xBar)
      ((hξ_tendsto.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop)
      ((hφ_lim.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop)
      hψ_lim fun k ↦ hz'_mem (ψsub k + M)
  have hzStar_le : ⟪zStar, v⟫_ℝ ≤ 0 := by
    have hlim_lhs : Tendsto (fun k ↦ (1 / 2 : ℝ) * ⟪z'Seq (ψsub k + M), vSeq (φ (ψsub k + M))⟫_ℝ)
        atTop (𝓝 ((1 / 2 : ℝ) * ⟪zStar, v⟫_ℝ)) :=
      tendsto_const_nhds.mul
        (hψ_lim.inner ((hφ_lim.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop))
    have hlim_rhs : Tendsto (fun k ↦ 1 / (((φ (ψsub k + M) : ℝ)) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).comp
        ((tendsto_add_atTop_nat M).comp hψ_mono.tendsto_atTop)
    have hhalf := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun k ↦ hz'_le (ψsub k + M))
    linarith
  linarith [hpos v ⟨hv_tan, hv_crit⟩ hv_ne zStar hzStar_mem]

end ConstrainedProblem

/-! ### 2. Concrete Illustrations (Examples 4.2 and 4.3) -/

section Examples

private lemma hasDerivAt_half_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) |t| t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) =ᶠ[𝓝 t] fun s ↦ -(1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      ring
    rw [abs_of_neg ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)))
  · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * ε))] with s hs
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, zero_add, abs_zero, mul_zero,
      smul_eq_mul] at hs ⊢
    by_cases hs0 : s = 0
    · simp [hs0, hε]
    · have habs : |s⁻¹ * ((1 / 2 : ℝ) * s * |s|)| = (1 / 2 : ℝ) * |s| := by
        rw [abs_mul, abs_inv, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_abs]
        field_simp [abs_ne_zero.mpr hs0]
      rw [habs]
      linarith
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
      ring
    rw [abs_of_pos ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))

/-- Closed-form evaluation of $\int_0^x |t|\,dt = \frac{1}{2} x |x|$ used in Examples 4.2 and
5.5. -/
theorem intervalIntegral_abs_zero_left (x : ℝ) :
    (∫ t in (0 : ℝ)..x, |t|) = (1 / 2 : ℝ) * x * |x| := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_half_mul_abs t) (continuous_abs.intervalIntegrable 0 x)
  simpa using h

/-- Objective function $f(x_1, x_2) = -\frac{1}{2} x_1 |x_1| + x_2^2 =
-\int_0^{x_1} |t|\,dt + x_2^2$ from Example 4.2. -/
noncomputable def example42Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -((1 / 2 : ℝ) * x 0 * |x 0|) + (x 1) ^ 2

/-- Integral form $f(x_1, x_2) = -\int_0^{x_1} |t|\,dt + x_2^2$ of `example42Obj`. -/
theorem example42Obj_eq_integral (x : EuclideanSpace ℝ (Fin 2)) :
    example42Obj x = -(∫ t in (0 : ℝ)..x 0, |t|) + (x 1) ^ 2 := by
  rw [example42Obj, intervalIntegral_abs_zero_left]

/-- Constrained optimization problem `(P1)` from Example 4.2 on $\mathbb{R}^2$. -/
noncomputable def example42Problem : ConstrainedProblem (EuclideanSpace ℝ (Fin 2)) 2 1 where
  obj := example42Obj
  ineqCon := ![fun x ↦ -x 0, fun x ↦ -x 1]
  eqCon := ![fun x ↦ x 0 + x 1 - 1]

/-- Candidate minimizer $\bar{x} = (1, 0)$ in Example 4.2. -/
noncomputable def example42XBar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Lagrange multiplier $\bar{\lambda} = (0, 1)$ in Example 4.2. -/
def example42LamBar : Fin 2 → ℝ := ![0, 1]

/-- Equality multiplier $\bar{\mu} = 1$ in Example 4.2. -/
def example42MuBar : Fin 1 → ℝ := ![1]

private lemma example42Obj_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient example42Obj x = !₂[-|x 0|, 2 * x 1] := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((1 / 2 : ℝ) * y 0 * |y 0|))
      (innerSL ℝ (!₂[-|x 0|, 0] : EuclideanSpace ℝ (Fin 2))) x := by
    let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
    have hcomp0 := (hasDerivAt_half_mul_abs (x 0)).neg.comp_hasFDerivAt x (p0.hasFDerivAt (x := x))
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((1 / 2 : ℝ) * y 0 * |y 0|))
        ((-|x 0|) • p0) x :=
      hcomp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hcomp.congr_fderiv ?_
    ext v
    simp [p0, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
    ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
      (innerSL ℝ (!₂[0, 2 * x 1] : EuclideanSpace ℝ (Fin 2))) x := by
    let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
    have hcomp0 := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (p1.hasFDerivAt (x := x))
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
        (((2 : ℕ) * x 1 ^ (2 - 1)) • p1) x :=
      hcomp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hcomp.congr_fderiv ?_
    ext v
    simp [p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
    ring
  have htot : HasGradientAt example42Obj !₂[-|x 0|, 2 * x 1] x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    have hvec : (!₂[-|x 0|, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[0, 2 * x 1] =
        !₂[-|x 0|, 2 * x 1] := by
      ext i; fin_cases i <;> simp
    rw [← hvec, map_add]
    exact h0.fun_add h1
  exact htot.gradient

private lemma example42Problem_isC11 : example42Problem.IsC11Problem := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isC11_iff_isC11On_univ]
    refine isC11On_of_differentiableAt_locallyLipschitzOn isOpen_univ
      (fun x _ ↦ ?_) ?_
    · have h0 := (hasDerivAt_half_mul_abs (x 0)).neg.comp_hasFDerivAt x
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.hasFDerivAt)
      have h1 := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.hasFDerivAt)
      exact (h0.fun_add h1).differentiableAt
    · refine fun x _ ↦ ⟨3, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
      dsimp only [example42Problem]
      rw [example42Obj_gradient, example42Obj_gradient, edist_dist, edist_dist]
      have hcoord : dist (!₂[-|y 0|, 2 * y 1] : EuclideanSpace ℝ (Fin 2)) !₂[-|z 0|, 2 * z 1] ≤
          3 * dist y z := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.dist_eq, neg_sub_neg]
        have hd0 : |(|z 0| - |y 0|)| ≤ dist y z := by
          calc |(|z 0| - |y 0|)| ≤ |z 0 - y 0| := abs_abs_sub_abs_le_abs_sub _ _
            _ = dist (y 0) (z 0) := by rw [Real.dist_eq, abs_sub_comm]
            _ ≤ dist y z := PiLp.norm_apply_le (y - z) 0
        have hd1 : |2 * y 1 - 2 * z 1| ≤ 2 * dist y z := by
          calc |2 * y 1 - 2 * z 1| = 2 * |y 1 - z 1| := by
                rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ = 2 * dist (y 1) (z 1) := by rw [Real.dist_eq]
            _ ≤ 2 * dist y z :=
                mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (y - z) 1) (by norm_num)
        have hsq : |(|z 0| - |y 0|)| ^ 2 + |2 * y 1 - 2 * z 1| ^ 2 ≤ (3 * dist y z) ^ 2 := by
          nlinarith [abs_nonneg (|z 0| - |y 0|), abs_nonneg (2 * y 1 - 2 * z 1),
            dist_nonneg (x := y) (y := z)]
        calc √(|(|z 0| - |y 0|)| ^ 2 + |2 * y 1 - 2 * z 1| ^ 2)
            ≤ √((3 * dist y z) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 3 * dist y z := Real.sqrt_sq (by positivity)
      have h3 : (3 : ℝ≥0) = ⟨3, by norm_num⟩ := rfl
      rw [show ((3 : ℝ≥0) : ENNReal) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hcoord
  · intro i
    fin_cases i
    · refine isC11_of_contDiff_two ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.contDiff).neg
    · refine isC11_of_contDiff_two ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.contDiff).neg
  · intro j
    fin_cases j
    refine isC11_of_contDiff_two ?_
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.contDiff).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.contDiff)).sub
      contDiff_const

private lemma example42_grad_lagrangian (x : EuclideanSpace ℝ (Fin 2))
    (lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ) :
    gradient (fun y ↦ example42Problem.lagrangian y lam mu) x =
      !₂[-|x 0| - lam 0 + mu 0, 2 * x 1 - lam 1 + mu 0] := by
  have hg0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 0) !₂[-1, 0] x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
    refine (p0.hasFDerivAt.neg).congr_fderiv ?_
    ext v; simp [p0, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
  have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1) !₂[0, -1] x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
    refine (p1.hasFDerivAt.neg).congr_fderiv ?_
    ext v; simp [p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
  have hh0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1 - 1) !₂[1, 1] x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
    let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
    refine ((p0.hasFDerivAt.fun_add p1.hasFDerivAt).sub_const 1).congr_fderiv ?_
    ext v; simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
  rw [example42Problem.gradient_lagrangian lam mu
      (example42Problem_isC11.1.1.differentiable one_ne_zero x)
      (fun i ↦ (example42Problem_isC11.2.1 i).1.differentiable one_ne_zero x)
      (fun j ↦ (example42Problem_isC11.2.2 j).1.differentiable one_ne_zero x)]
  dsimp only [example42Problem]
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [example42Obj_gradient, hg0.gradient, hg1.gradient, hh0.gradient]
  ext i
  fin_cases i <;> simp <;> ring

/-- **Example 4.2 (Uniqueness of stationary point and multipliers)**:
$(\bar{x}, \bar{\lambda}, \bar{\mu}) = ((1, 0), (0, 1), 1)$ is the unique stationary point and
multiplier tuple for `example42Problem`. -/
theorem example42_unique_stationary (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 2 → ℝ)
    (mu : Fin 1 → ℝ) (hx : x ∈ example42Problem.feasibleSet)
    (hmult : (lam, mu) ∈ example42Problem.lagrangeMultipliers x) :
    x = example42XBar ∧ lam = example42LamBar ∧ mu = example42MuBar := by
  have hx0 : 0 ≤ x 0 := by
    have h := hx.1 0
    dsimp only [example42Problem] at h
    simp only [Matrix.cons_val_zero, Left.neg_nonpos_iff] at h
    exact h
  have hx1 : 0 ≤ x 1 := by
    have h := hx.1 1
    dsimp only [example42Problem] at h
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Left.neg_nonpos_iff] at h
    exact h
  have hsum : x 0 + x 1 = 1 := by
    have h := hx.2 0
    dsimp only [example42Problem] at h
    simp only [Matrix.cons_val_fin_one] at h
    linarith
  have hgrad := hmult.2.1
  rw [example42_grad_lagrangian] at hgrad
  have heq0 : -|x 0| - lam 0 + mu 0 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp hgrad) 0
    simpa using h
  have heq1 : 2 * x 1 - lam 1 + mu 0 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp hgrad) 1
    simpa using h
  have hcs0 : lam 0 * x 0 = 0 := by
    have h := hmult.2.2 0
    dsimp only [example42Problem] at h
    simpa using h
  have hcs1 : lam 1 * x 1 = 0 := by
    have h := hmult.2.2 1
    dsimp only [example42Problem] at h
    simpa using h
  rw [abs_of_nonneg hx0] at heq0
  have hx1_zero : x 1 = 0 := by
    by_contra hx1_ne
    have hlam1 : lam 1 = 0 := (mul_eq_zero.mp hcs1).resolve_right hx1_ne
    have hmu_neg : mu 0 < 0 := by linarith [lt_of_le_of_ne hx1 (Ne.symm hx1_ne)]
    have hlam0_neg : lam 0 < 0 := by linarith
    linarith [hmult.1 0]
  have hx0_one : x 0 = 1 := by linarith
  have hlam0_zero : lam 0 = 0 := by
    rw [hx0_one, mul_one] at hcs0; exact hcs0
  have hmu_one : mu 0 = 1 := by linarith
  have hlam1_one : lam 1 = 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [example42XBar, hx0_one, hx1_zero]
  · ext i; fin_cases i <;> simp [example42LamBar, hlam0_zero, hlam1_one]
  · ext j; fin_cases j; simp [example42MuBar, hmu_one]

/-- **Example 4.2 (Active-multiplier set $X^0 = \{\bar{x}\}$)**. -/
theorem example42_activeMultiplierSet_eq_singleton :
    example42Problem.activeMultiplierSet example42XBar example42LamBar = {example42XBar} := by
  ext x
  rw [ConstrainedProblem.mem_activeMultiplierSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    have hsum : x 0 + x 1 = 1 := by
      have h := heq 0
      dsimp only [example42Problem] at h
      simp only [Matrix.cons_val_fin_one] at h
      linarith
    have hx1 : x 1 = 0 := by
      have h := hineq 1
      have hact1 : (1 : Fin 2) ∈ example42Problem.activeIndexSet example42XBar := by
        rw [ConstrainedProblem.activeIndexSet_def]
        simp [example42Problem, example42XBar]
      have hlam1 : 0 < example42LamBar 1 := by simp [example42LamBar]
      split_ifs at h with hcond
      · dsimp only [example42Problem] at h
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_eq_zero] at h
        exact h
      · exact False.elim (hcond ⟨hact1, hlam1⟩)
    have hx0 : x 0 = 1 := by linarith
    ext i; fin_cases i <;> simp [example42XBar, hx0, hx1]
  · rintro rfl
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j; simp [example42Problem, example42XBar]
    · fin_cases i <;>
        simp [ConstrainedProblem.activeIndexSet_def, example42Problem, example42XBar,
          example42LamBar]

/-- **Example 4.2 (Critical cone $C(\bar{x}) = \{0\}$)**. -/
theorem example42_criticalCone_eq_singleton :
    example42Problem.criticalCone example42XBar = {0} := by
  ext v
  rw [ConstrainedProblem.mem_criticalCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hobj, hineq, heq⟩
    have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1) !₂[0, -1]
        example42XBar := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
      refine (p1.hasFDerivAt.neg).congr_fderiv ?_
      ext w; simp [p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
    have hh0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1 - 1) !₂[1, 1]
        example42XBar := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
      let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
      refine ((p0.hasFDerivAt.fun_add p1.hasFDerivAt).sub_const 1).congr_fderiv ?_
      ext w; simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
    have hact1 : (1 : Fin 2) ∈ example42Problem.activeIndexSet example42XBar := by
      rw [ConstrainedProblem.activeIndexSet_def]
      simp [example42Problem, example42XBar]
    have hv1_nonneg : 0 ≤ v 1 := by
      have h1 := hineq 1 hact1
      rw [show example42Problem.ineqCon 1 = fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1 from rfl,
        hg1.gradient] at h1
      simp [PiLp.inner_apply, Fin.sum_univ_two] at h1
      linarith
    have hv01_eq : v 0 + v 1 = 0 := by
      have h2 := heq 0
      rw [show example42Problem.eqCon 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1 - 1 from rfl,
        hh0.gradient] at h2
      simp [PiLp.inner_apply, Fin.sum_univ_two] at h2
      linarith
    have hf_zero : -v 0 = 0 := by
      have h0 := hobj
      rw [show example42Problem.obj = example42Obj from rfl, example42Obj_gradient] at h0
      simp [example42XBar, PiLp.inner_apply, Fin.sum_univ_two] at h0
      linarith
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    ext i; fin_cases i <;> simp [hv0, hv1]
  · rintro rfl
    simp

/-- **Example 4.2 (Application of Theorem 4.1)**: $\bar{x} = (1, 0)$ is an isolated local
solution of order $2$ of `example42Problem`. -/
theorem example42_isolated_local_sol_order2 :
    example42Problem.IsIsolatedLocalSolOrder2 example42XBar := by
  have hxBar : example42XBar ∈ example42Problem.feasibleSet := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [example42Problem, example42XBar]
    · fin_cases j; simp [example42Problem, example42XBar]
  have hmult : (example42LamBar, example42MuBar) ∈
      example42Problem.lagrangeMultipliers example42XBar := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [example42LamBar]
    · rw [example42_grad_lagrangian]
      ext i; fin_cases i <;> simp [example42XBar, example42LamBar, example42MuBar]
    · fin_cases i <;> simp [example42Problem, example42XBar, example42LamBar]
  refine example42Problem.secondOrder_sufficient example42Problem_isC11 hxBar hmult ?_
  intro v ⟨_, hcrit⟩ hv_ne z _
  exfalso
  have hv0 : v = 0 := by
    rw [← Set.mem_singleton_iff, ← example42_criticalCone_eq_singleton]
    exact hcrit
  exact hv_ne hv0

/-- Constrained optimization problem `(P1)` from Example 4.3 on $\mathbb{R}^2$. -/
def example43Problem : ConstrainedProblem (EuclideanSpace ℝ (Fin 2)) 2 0 where
  obj := fun x ↦ x 0 + (x 1) ^ 2
  ineqCon := ![fun x ↦ -x 0, fun x ↦ -x 1]
  eqCon := ![]

/-- Candidate minimizer $\bar{x} = (0, 0)$ in Example 4.3. -/
noncomputable def example43XBar : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- Lagrange multiplier $\bar{\lambda} = (1, 0)$ in Example 4.3. -/
def example43LamBar : Fin 2 → ℝ := ![1, 0]

private lemma example43Problem_isC11 : example43Problem.IsC11Problem := by
  refine ⟨isC11_of_contDiff_two ?_, fun i ↦ isC11_of_contDiff_two ?_, fun j ↦ Fin.elim0 j⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.contDiff).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.contDiff).pow 2)
  · fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.contDiff).neg
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.contDiff).neg

private lemma example43_grad_lagrangian (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 2 → ℝ) :
    gradient (fun y ↦ example43Problem.lagrangian y lam ![]) x =
      !₂[1 - lam 0, 2 * x 1 - lam 1] := by
  have hf_grad : HasGradientAt example43Problem.obj !₂[1, 2 * x 1] x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
    let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
    have h0 := p0.hasFDerivAt (x := x)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
        (((2 : ℕ) * x 1 ^ (2 - 1)) • p1) x :=
      ((hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (p1.hasFDerivAt (x := x))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine (h0.fun_add h1).congr_fderiv ?_
    ext w; simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]; ring
  have hg0_grad : HasGradientAt (example43Problem.ineqCon 0) !₂[-1, 0] x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
    refine (p0.hasFDerivAt.neg).congr_fderiv ?_
    ext w; simp [p0, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
  have hg1_grad : HasGradientAt (example43Problem.ineqCon 1) !₂[0, -1] x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
    refine (p1.hasFDerivAt.neg).congr_fderiv ?_
    ext w; simp [p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
  rw [example43Problem.gradient_lagrangian lam ![]
      (example43Problem_isC11.1.1.differentiable one_ne_zero x)
      (fun i ↦ (example43Problem_isC11.2.1 i).1.differentiable one_ne_zero x)
      (fun j ↦ Fin.elim0 j),
    Fin.sum_univ_two, Fin.sum_univ_zero,
    hf_grad.gradient, hg0_grad.gradient, hg1_grad.gradient]
  ext i
  fin_cases i <;> simp <;> ring

/-- **Example 4.3 (Uniqueness of Lagrange multiplier)**: $\bar{\lambda} = (1, 0)$ is the unique
Lagrange multiplier of `example43Problem` at $\bar{x} = (0, 0)$. -/
theorem example43_unique_multiplier (lam : Fin 2 → ℝ) (mu : Fin 0 → ℝ)
    (hmult : (lam, mu) ∈ example43Problem.lagrangeMultipliers example43XBar) :
    lam = example43LamBar ∧ mu = ![] := by
  have hmu : mu = ![] := by ext j; exact Fin.elim0 j
  subst hmu
  have hgrad := hmult.2.1
  rw [example43_grad_lagrangian] at hgrad
  have h0 : 1 - lam 0 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp hgrad) 0
    simpa [example43XBar] using h
  have h1 : -(lam 1) = 0 := by
    have h := congrFun (congrArg WithLp.ofLp hgrad) 1
    simpa [example43XBar] using h
  refine ⟨?_, rfl⟩
  ext i; fin_cases i <;> simp [example43LamBar] <;> linarith

/-- **Example 4.3 (Second-order subdifferential of the Lagrangian)**:
$\partial^2 \mathcal{L}(\bar{x}, \bar{\lambda})(v) = \{(0, 2v_2)\}$. -/
theorem example43_secondOrderSubdiff_lagrangian (v : EuclideanSpace ℝ (Fin 2)) :
    secondOrderSubdiff (fun x ↦ example43Problem.lagrangian x example43LamBar ![])
      example43XBar v = {!₂[0, 2 * v 1]} := by
  have hL_eq : (fun x ↦ example43Problem.lagrangian x example43LamBar ![]) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2 := by
    ext x
    rw [ConstrainedProblem.lagrangian_def]
    simp [example43Problem, example43LamBar, Fin.sum_univ_two]
  have hL_grad : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (fun y ↦ example43Problem.lagrangian y example43LamBar ![]) x =
        !₂[0, 2 * x 1] := by
    intro x
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ example43Problem.lagrangian y
        example43LamBar ![]) !₂[0, 2 * x 1] x := by
      rw [hL_eq, hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
          (((2 : ℕ) * x 1 ^ (2 - 1)) • p1) x :=
        ((hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x
          (p1.hasFDerivAt (x := x))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      refine h1.congr_fderiv ?_
      ext w; simp [p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]; ring
    exact hg.gradient
  have hL_c2 : ContDiff ℝ 2 (fun y ↦ example43Problem.lagrangian y example43LamBar ![]) := by
    rw [hL_eq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.contDiff).pow 2
  rw [secondOrderSubdiff_eq_singleton_hessian (hL_c2.contDiffAt) v]
  congr 1
  have hlin : (gradient fun y ↦ example43Problem.lagrangian y example43LamBar ![]) =
      fun x ↦ !₂[0, 2 * x 1] := funext hL_grad
  have hder : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (!₂[0, 2 * x 1] : EuclideanSpace ℝ (Fin 2)))
      ((2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.smulRight
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))) example43XBar := by
    have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.hasFDerivAt
      (x := example43XBar)).const_mul 2
    have hsm := hp.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
    refine (hsm.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · ext i; fin_cases i <;> simp
    · ext w i; fin_cases i <;> simp
  rw [hlin, hder.fderiv]
  ext i; fin_cases i <;> simp

/-- **Example 4.3 (Positive definiteness on $[T(\bar{x}, X) \cap C(\bar{x})] \setminus \{0\}$)**:
for every $v \in [T(\bar{x}, X) \cap C(\bar{x})] \setminus \{0\}$ and
$z \in \partial^2 \mathcal{L}(\bar{x}, \bar{\lambda})(v)$, $\langle z, v \rangle = 2 v_2^2 > 0$. -/
theorem example43_subdiff_pos :
    ∀ v ∈ posTangentConeAt example43Problem.feasibleSet example43XBar ∩
      example43Problem.criticalCone example43XBar, v ≠ 0 →
      ∀ z ∈ secondOrderSubdiff (fun x ↦ example43Problem.lagrangian x example43LamBar ![])
        example43XBar v, 0 < ⟪z, v⟫_ℝ := by
  intro v ⟨_, hcrit⟩ hv_ne z hz
  have hf_grad : gradient example43Problem.obj example43XBar = !₂[1, 0] := by
    have hg : HasGradientAt example43Problem.obj !₂[1, 0] example43XBar := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
      let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
      have h0 := p0.hasFDerivAt (x := example43XBar)
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
          (((2 : ℕ) * example43XBar 1 ^ (2 - 1)) • p1) example43XBar :=
        ((hasDerivAt_pow 2 (example43XBar 1)).comp_hasFDerivAt example43XBar
          (p1.hasFDerivAt (x := example43XBar))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      refine (h0.fun_add h1).congr_fderiv ?_
      ext w; simp [p0, p1, example43XBar, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
    exact hg.gradient
  have hg1_grad : gradient (example43Problem.ineqCon 1) example43XBar = !₂[0, -1] := by
    have hg : HasGradientAt (example43Problem.ineqCon 1) !₂[0, -1] example43XBar := by
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
      let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
      refine (p1.hasFDerivAt.neg).congr_fderiv ?_
      ext w; simp [p1, PiLp.inner_apply, Fin.sum_univ_two, innerSL_apply_apply]
    exact hg.gradient
  have hact1 : (1 : Fin 2) ∈ example43Problem.activeIndexSet example43XBar := by
    rw [ConstrainedProblem.activeIndexSet_def]
    simp [example43Problem, example43XBar]
  have hv1_nonneg : 0 ≤ v 1 := by
    have h1 := hcrit.2.1 1 hact1
    rw [hg1_grad] at h1
    simp [PiLp.inner_apply, Fin.sum_univ_two] at h1
    linarith
  have hv0_zero : v 0 = 0 := by
    have hf0 := hcrit.1
    rw [hf_grad] at hf0
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using hf0
  have hv1_pos : 0 < v 1 := by
    refine lt_of_le_of_ne hv1_nonneg fun hv1_0 ↦ hv_ne ?_
    ext i; fin_cases i <;> simp [hv0_zero, ← hv1_0]
  rw [example43_secondOrderSubdiff_lagrangian, Set.mem_singleton_iff] at hz
  rw [hz]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
  nlinarith [sq_pos_of_pos hv1_pos]

/-- **Example 4.3 (Application of Theorem 4.1)**: $\bar{x} = (0, 0)$ is an isolated local
solution of order $2$ of `example43Problem` (where Theorem 4.1 applies directly because
$\mathcal{L}(x, \bar{\lambda}) = x_2^2$ has
$\partial^2 \mathcal{L}(\bar{x}, \bar{\lambda})(v) = \{(0, 2v_2)\}$). -/
theorem example43_isolated_local_sol_order2 :
    example43Problem.IsIsolatedLocalSolOrder2 example43XBar := by
  have hxBar : example43XBar ∈ example43Problem.feasibleSet := by
    refine ⟨fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    fin_cases i <;> simp [example43Problem, example43XBar]
  have hmult : (example43LamBar, ![]) ∈
      example43Problem.lagrangeMultipliers example43XBar := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [example43LamBar]
    · rw [example43_grad_lagrangian]
      ext i; fin_cases i <;> simp [example43XBar, example43LamBar]
    · fin_cases i <;> simp [example43Problem, example43XBar, example43LamBar]
  exact example43Problem.secondOrder_sufficient example43Problem_isC11 hxBar hmult
    example43_subdiff_pos

end Examples

end Papers.arxiv_2412_19557
