module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Kerger, Marco Molinaro, Hongyi
   Jiang, Amitabh Basu, "A Universal Transfer Theorem for Convex Optimization Algorithms Using
   Inexact First-order Oracles", arXiv:2406.00576, https://arxiv.org/abs/2406.00576v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00576.Defs
public import Papers.arxiv_2406_00576.LipschitzTransfer
public import Papers.arxiv_2406_00576.SeparationTransfer

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Boundary Counterexamples, Subgradient Application, and Witnesses (`arXiv:2406.00576v1`)

Boundary-hypothesis sharpness counterexamples, Devolder–Glineur–Nesterov `(δ, L)`-oracle comparison
counterexamples, the black-box projected subgradient rate-transfer corollary, and concrete
two-dimensional intended-domain non-vacuity witnesses for Phillip Kerger, Marco Molinaro, Hongyi
Jiang, and Amitabh Basu, *A Universal Transfer Theorem for Convex Optimization Algorithms Using
Inexact First-order Oracles* (`arXiv:2406.00576v1`), formalized under standard Lean axioms.

## Main declarations

- **Nonsmooth transfer boundary counterexamples**: `thm_main_counterexample_queriesOutOfBall`,
  `thm_main_counterexample_notSubsetBall`, `thm_main_counterexample_notClosed`.
- **Separation extensibility and general-`Z` transfer counterexamples**:
  `thm_cvxExt_counterexample_emptyDeepInterior`, `thm_approxSep_general_counterexample_iStarOnly`.
- **Devolder–Glineur–Nesterov `(δ, L)`-oracle counterexamples**:
  `devolder_lipschitz_counterexample_shift_three_halves`,
  `devolder_lipschitz_counterexample_delta_M_sq_div_L`,
  `approxFOO_of_devolder_counterexample_boundary`.
- **Projected subgradient application and `d = 2` witnesses**: `projSubgradAlg`,
  `queriesInBall_projSubgradAlg`, `hasExactGuaranteeF0_projSubgradAlg`,
  `thm_main_projected_subgradient`, `thm_main_intended_domain_witness_d2`,
  `thm_approxSep_intended_domain_witness_d2`, `thm_approxSep_general_intended_domain_witness_d2`.

## Source correspondence

Read against `arXiv:2406.00576v1`:
- `main.tex`: boundary hypotheses of `\label{thm:main}`, subgradient
  application (`main.tex:245`), and `\label{thm:approxSep-general}` counterexample.
- `supplementals_ext.tex`: nonemptiness of `C_{-η}` in `\label{thm:cvxExt}`
  and `(δ, L)`-oracle comparison sharpness (`supplementals_ext.tex:518-524`).

## Formalization Notes

Compiling two-dimensional counterexamples in this module establish the necessity of each repaired
hypothesis recorded in `README.md#formalization-notes`.
-/

public section
noncomputable section

open Metric Set BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2406_00576

local notation "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 0. Two-Dimensional Basis, Hinge Oracles, and Closed-Ball Helpers -/

private def e₀ : Euc 2 := EuclideanSpace.single 0 1
private def e₁ : Euc 2 := EuclideanSpace.single 1 1

private lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
private lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]
private lemma inner_e₀_self : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₀, one_pow]
private lemma inner_e₁_self : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₁, one_pow]
private lemma inner_e₀_e₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
private lemma inner_e₁_e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, inner_e₀_e₁]

private lemma euc2_eq_combo (x : Euc 2) : x = ⟪e₀, x⟫_ℝ • e₀ + ⟪e₁, x⟫_ℝ • e₁ := by
  ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.inner_single_left]

private lemma norm_combo_e₀_e₁ (a b : ℝ) : ‖a • e₀ + b • e₁‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_e₀_self, inner_e₁_self,
      inner_e₀_e₁, inner_e₁_e₀]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma closedBall_subset_zero {d : ℕ} (c₀ : Euc d) {r R : ℝ} (hc : ‖c₀‖ + r ≤ R) :
    Metric.closedBall c₀ r ⊆ Metric.closedBall 0 R := fun y hy ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [norm_le_norm_add_norm_sub' y c₀,
    show ‖y - c₀‖ ≤ r by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy]

private lemma norm_center_le_sub_of_closedBall_subset {K : Set (Euc 2)} {c₀ : Euc 2} {R r : ℝ}
    (hr : 0 ≤ r) (hK_ball : K ⊆ Metric.closedBall 0 R) (hc₀_ball : Metric.closedBall c₀ r ⊆ K) :
    ‖c₀‖ ≤ R - r := by
  classical
  let w : Euc 2 := if c₀ = 0 then e₀ else ‖c₀‖⁻¹ • c₀
  have hw : ‖w‖ = 1 := by
    dsimp only [w]; split_ifs with h0
    · exact norm_e₀
    · have hp : 0 < ‖c₀‖ := norm_pos_iff.mpr h0
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hz_mem : c₀ + r • w ∈ Metric.closedBall c₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, hw, mul_one]
  have hzR : ‖c₀ + r • w‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hK_ball (hc₀_ball hz_mem)
  have hcomb : c₀ + r • w = (‖c₀‖ + r) • w := by
    by_cases h0 : c₀ = 0
    · subst h0; simp [w]
    · have hw_eq : w = ‖c₀‖⁻¹ • c₀ := ite_eq_right h0
      have hc : ‖c₀‖ • w = c₀ := by
        rw [hw_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
      rw [add_smul, hc]
  rw [hcomb, norm_smul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hr), hw, mul_one] at hzR
  linarith

private def hingeFun {d : ℕ} (M : ℝ) (v : Euc d) (c : ℝ) (x : Euc d) : ℝ :=
  M * max 0 (⟪v, x⟫_ℝ - c)
private def hingeSubgrad {d : ℕ} (M : ℝ) (v : Euc d) (c : ℝ) (x : Euc d) : Euc d :=
  if ⟪v, x⟫_ℝ ≤ c then 0 else M • v
private def hingeOverrideOracle {d : ℕ} (M : ℝ) (v : Euc d) (c : ℝ) (x₀ : Euc d)
    (p₀ : FirstOrderPair d) (x : Euc d) : FirstOrderPair d :=
  @ite _ (x = x₀) (Classical.propDecidable _) p₀ (hingeFun M v c x, hingeSubgrad M v c x)
private def hingePerturbOracle {d : ℕ} (M : ℝ) (v : Euc d) (c δ : ℝ) (w : Euc d) (x : Euc d) :
    FirstOrderPair d := (hingeFun M v c x + δ, hingeSubgrad M v c x + w)

private lemma hingeFun_nonneg {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (v : Euc d) (c : ℝ) (x : Euc d) :
    0 ≤ hingeFun M v c x := mul_nonneg hM (le_max_left 0 _)
private lemma hingeFun_eq_zero_of_le {d : ℕ} (M : ℝ) {v : Euc d} {c : ℝ} {x : Euc d}
    (h : ⟪v, x⟫_ℝ ≤ c) : hingeFun M v c x = 0 := by
  dsimp only [hingeFun]; rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
private lemma hingeFun_eq_of_ge {d : ℕ} (M : ℝ) {v : Euc d} {c : ℝ} {x : Euc d}
    (h : c ≤ ⟪v, x⟫_ℝ) : hingeFun M v c x = M * (⟪v, x⟫_ℝ - c) := by
  dsimp only [hingeFun]; rw [max_eq_right (sub_nonneg.mpr h)]

private lemma convexOn_and_lipschitz_hingeFun {d : ℕ} {M : ℝ} (hM : 0 ≤ M) {v : Euc d}
    (hv : ‖v‖ ≤ 1) (c : ℝ) :
    ConvexOn ℝ Set.univ (hingeFun M v c) ∧ IsMLipschitz M (hingeFun M v c) := by
  refine ⟨((convexOn_const (0 : ℝ) convex_univ).sup ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    dsimp only [smul_eq_mul]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [show (a + b) * c = c by rw [hab, one_mul]]⟩).smul hM, ?_⟩
  have heq : hingeFun M v c = fun x ↦ max (0 : ℝ) (⟪M • v, x⟫_ℝ - M * c) := by
    funext x; dsimp only [hingeFun]; rw [mul_max_of_nonneg _ _ hM, mul_zero, real_inner_smul_left]
    ring_nf
  rw [heq]; refine (isMLipschitz_iff.mpr fun _ _ ↦ ?_).max (isMLipschitz_iff.mpr fun x y ↦ ?_)
  · simp only [sub_self, abs_zero]; exact mul_nonneg hM (norm_nonneg _)
  · rw [sub_sub_sub_cancel_right, ← inner_sub_right]
    calc |⟪M • v, x - y⟫_ℝ| ≤ ‖M • v‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ = M * ‖v‖ * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hM]
      _ ≤ M * 1 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hM) (norm_nonneg _)
      _ = M * ‖x - y‖ := by ring

private lemma hingeSubgrad_mem_hilbertSubdiff {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (v : Euc d) (c : ℝ)
    (x : Euc d) : hingeSubgrad M v c x ∈ Optimization.hilbertSubdiff (hingeFun M v c) x := by
  dsimp only [hingeSubgrad]; split_ifs with h <;> rw [Optimization.mem_hilbertSubdiff_iff] <;>
    intro y
  · rw [hingeFun_eq_zero_of_le M h, inner_zero_left, add_zero]; exact hingeFun_nonneg hM v c y
  · rw [hingeFun_eq_of_ge M (le_of_not_ge h), real_inner_smul_left, inner_sub_right]
    dsimp only [hingeFun]; linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (⟪v, y⟫_ℝ - c)) hM]

private lemma inClassF0_hingeFun {d : ℕ} {X : Set (Euc d)} {M R c : ℝ} {v xStar : Euc d}
    (hM : 0 ≤ M) (hv : ‖v‖ ≤ 1) (hxX : xStar ∈ X) (hxR : xStar ∈ Metric.closedBall 0 R)
    (hx_le : ⟪v, xStar⟫_ℝ ≤ c) :
    InClassF0 X M R (hingeFun M v c) ∧ optVal X (hingeFun M v c) = 0 := by
  obtain ⟨hcv, hlip⟩ := convexOn_and_lipschitz_hingeFun hM hv c
  have hf0 : hingeFun M v c xStar = 0 := hingeFun_eq_zero_of_le M hx_le
  have hmin : IsMinOn (hingeFun M v c) X xStar := fun z _ ↦ hf0 ▸ hingeFun_nonneg hM v c z
  exact ⟨inClassF0_iff.mpr ⟨hcv, hlip, xStar, ⟨hxX, hxR⟩, hmin⟩,
    (optVal_eq_of_isMinOn hxX hmin).trans hf0⟩

private lemma isApproxFirstOrderOracle_hingeOverride {d : ℕ} {M R η c : ℝ} {v x₀ : Euc d}
    {p₀ : FirstOrderPair d} (hM : 0 ≤ M) (hR : 0 ≤ R) (hη : 0 ≤ η) (hx₀ : ⟪v, x₀⟫_ℝ ≤ c)
    (hval : |p₀.1| ≤ η) (hgrad : ‖p₀.2‖ ≤ η / (2 * R)) :
    IsApproxFirstOrderOracle (hingeFun M v c) R η (hingeOverrideOracle M v c x₀ p₀) := by
  rw [isApproxFirstOrderOracle_iff]; intro x; dsimp only [hingeOverrideOracle]; split_ifs with hx
  · subst hx
    have hm : (0 : Euc d) ∈ Optimization.hilbertSubdiff (hingeFun M v c) x :=
      Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ by
        rw [hingeFun_eq_zero_of_le M hx₀, inner_zero_left, add_zero]; exact hingeFun_nonneg hM v c y
    exact isApproxFirstOrderPair_iff.mpr
      ⟨by simpa [hingeFun_eq_zero_of_le M hx₀] using hval, 0, hm, by simpa using hgrad⟩
  · exact (isExactFirstOrderPair_iff.mpr
      ⟨rfl, hingeSubgrad_mem_hilbertSubdiff hM v c x⟩).isApproxFirstOrderPair hR hη

private lemma hingePerturbOracle_spec {d : ℕ} (M R η c δ : ℝ) (v w : Euc d) (hM : 0 ≤ M)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ η) (hw : ‖w‖ ≤ η / (2 * R)) :
    IsApproxFirstOrderOracle (hingeFun M v c) R η (hingePerturbOracle M v c δ w) ∧
      ¬ IsExactFirstOrderOracle (hingeFun M v c) (hingePerturbOracle M v c δ w) := by
  refine ⟨isApproxFirstOrderOracle_iff.mpr fun x ↦ isApproxFirstOrderPair_iff.mpr
    ⟨by dsimp only [hingePerturbOracle]; rw [add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_le,
      hingeSubgrad M v c x, hingeSubgrad_mem_hilbertSubdiff hM v c x,
      by dsimp only [hingePerturbOracle]; rwa [add_sub_cancel_left]⟩, fun hex ↦ ?_⟩
  have h0 := (isExactFirstOrderPair_iff.mp (isExactFirstOrderOracle_iff.mp hex 0)).1
  dsimp only [hingePerturbOracle] at h0; linarith

private def ballSep (c₀ : Euc 2) (r : ℝ) (hr : 0 ≤ r) (x : Euc 2) : SepResponse 2 :=
  @dite _ (x ∈ Metric.closedBall c₀ r) (Classical.propDecidable _) (fun _ ↦ (.feasible, 0))
    (fun hx ↦ (.infeasible, (exists_unit_sepHalfspace_of_notMem ⟨c₀, Metric.mem_closedBall_self hr⟩
      Metric.isClosed_closedBall (convex_closedBall c₀ r) hx).choose))

private lemma isApproxSepOracle_ballSep (c₀ : Euc 2) {r R η : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hη : 0 ≤ η) : IsApproxSepOracle (Metric.closedBall c₀ r) R η (ballSep c₀ r hr) := by
  refine isApproxSepOracle_iff.mpr fun x _ ↦ IsExactSepResponse.isApproxSepResponse hR hη
    (isExactSepResponse_iff.mpr ⟨fun hx ↦ by simp [ballSep, hx], fun hx ↦ ?_⟩)
  obtain ⟨hu, hs⟩ := (exists_unit_sepHalfspace_of_notMem ⟨c₀, Metric.mem_closedBall_self hr⟩
    Metric.isClosed_closedBall (convex_closedBall c₀ r) hx).choose_spec
  simp [ballSep, hx, hu, hs]

private lemma inClassIStar_ball_hinge {Z : Set (Euc 2)} {M R ρ r c : ℝ} {c₀ v xStar : Euc 2}
    (hM : 0 ≤ M) (hv : ‖v‖ ≤ 1) (hC_ball : Metric.closedBall c₀ r ⊆ Metric.closedBall 0 R)
    (hc_in : Metric.closedBall c₀ ρ ⊆ Metric.closedBall c₀ r)
    (hx_deep : xStar ∈ deepInterior (Metric.closedBall c₀ r) ρ) (hx_Z : xStar ∈ Z)
    (hx_le : ⟪v, xStar⟫_ℝ ≤ c) :
    InClassIStar Z M R ρ (hingeFun M v c) (Metric.closedBall c₀ r) ∧
      optVal (Metric.closedBall c₀ r ∩ Z) (hingeFun M v c) = 0 := by
  obtain ⟨hcv, hlip⟩ := convexOn_and_lipschitz_hingeFun hM hv c
  have hf0 : hingeFun M v c xStar = 0 := hingeFun_eq_zero_of_le M hx_le
  have hmin : IsMinOn (hingeFun M v c) (Metric.closedBall c₀ r ∩ Z) xStar := fun z _ ↦
    hf0 ▸ hingeFun_nonneg hM v c z
  have hxCZ : xStar ∈ Metric.closedBall c₀ r ∩ Z := ⟨hx_deep.1, hx_Z⟩
  exact ⟨inClassIStar_iff.mpr ⟨inClassI_iff.mpr ⟨hcv, hlip, isCompact_closedBall _ _,
    convex_closedBall _ _, hC_ball, c₀, hc_in⟩, xStar, ⟨hx_deep, hx_Z⟩, hmin⟩,
    (optVal_eq_of_isMinOn hxCZ hmin).trans hf0⟩

/-! ### 1. Boundary-Hypothesis Counterexamples for Nonsmooth Transfer -/

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing `QueriesInBall R alg` is required in
`thm_main`: on `X = {-e₀, e₀} ⊆ closedBall 0 1`, one out-of-ball query breaks transfer. -/
theorem thm_main_counterexample_queriesOutOfBall :
    ∃ (X : Set (Euc 2)) (f : Euc 2 → ℝ) (oracle : Euc 2 → FirstOrderPair 2)
      (alg : FirstOrderAlg 2 3),
      IsClosed X ∧ X ⊆ Metric.closedBall 0 1 ∧ ¬ QueriesInBall 1 alg ∧
      HasExactGuaranteeF0 X (10 + (1 / 10 : ℝ) / (2 * 1)) 1 (1 / 5) alg ∧
      InClassF0 X 10 1 f ∧ IsApproxFirstOrderOracle f 1 (1 / 10) oracle ∧
      (approxToExactAlg alg).runWithOracle oracle ∈ X ∧
      optVal X f + 1 / 5 + 4 * (1 / 10 : ℝ) * 3 <
        f ((approxToExactAlg alg).runWithOracle oracle) := by
  classical
  let X : Set (Euc 2) := {-e₀, e₀}
  let xs₀ : Fin 3 → Euc 2 | ⟨0, _⟩ => (2000 : ℝ) • e₀ | ⟨1, _⟩ => -e₀ | _ => e₀
  let alg : FirstOrderAlg 2 3 :=
    { nextQuery := fun t _ ↦ xs₀ t
      output := fun pairs ↦ if (pairs 1).1 ≤ (pairs 2).1 + 1 / 5 then -e₀ else e₀ }
  let f : Euc 2 → ℝ := hingeFun 10 (-e₀) 0
  let oracle := hingeOverrideOracle 10 (-e₀) 0 ((2000 : ℝ) • e₀) (0, (-1 / 20 : ℝ) • e₀)
  have hX_sub : X ⊆ Metric.closedBall 0 1 := by
    rintro x (rfl | rfl) <;> simp [Metric.mem_closedBall, dist_zero_right, norm_e₀]
  have hnot_q : ¬ QueriesInBall 1 alg := fun hq ↦ by
    have h0 : (2000 : ℝ) • e₀ ∈ Metric.closedBall 0 1 := hq.nextQuery_mem 0 Fin.elim0
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀] at h0; norm_num at h0
  have halg : HasExactGuaranteeF0 X (10 + (1 / 10 : ℝ) / (2 * 1)) 1 (1 / 5) alg := by
    rw [hasExactGuaranteeF0_iff]; intro F hF exOrc hexOrc
    have hrun := alg.runWithOracle_eq_output_of_forall exOrc (fun t ↦ exOrc (xs₀ t)) (fun _ ↦ rfl)
    have hv1 : (exOrc (xs₀ 1)).1 = F (-e₀) := (isExactFirstOrderPair_iff.mp (hexOrc (-e₀))).1
    have hv2 : (exOrc (xs₀ 2)).1 = F e₀ := (isExactFirstOrderPair_iff.mp (hexOrc e₀)).1
    have hmin_le : min (F (-e₀)) (F e₀) ≤ optVal X F :=
      (le_optVal_iff ⟨-e₀, Or.inl rfl⟩ hF.bddBelow_image).mpr fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
    rw [hrun]; dsimp only [alg]; rw [hv1, hv2]; split_ifs with hcmp
    · refine ⟨Or.inl rfl, ?_⟩; rcases min_cases (F (-e₀)) (F e₀) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · exact ⟨Or.inr rfl, by linarith [le_min (show F e₀ ≤ F (-e₀) by linarith) (le_refl (F e₀))]⟩
  obtain ⟨hf_class, hopt_f⟩ := inClassF0_hingeFun (X := X) (M := 10) (R := 1) (c := 0) (v := -e₀)
    (xStar := e₀) (by norm_num) (by rw [norm_neg, norm_e₀]) (Or.inr rfl) (hX_sub (Or.inr rfl))
    (by rw [inner_neg_left, inner_e₀_self]; norm_num)
  have horacle : IsApproxFirstOrderOracle f 1 (1 / 10) oracle :=
    isApproxFirstOrderOracle_hingeOverride (by norm_num) zero_le_one (by norm_num)
      (by rw [inner_neg_left, real_inner_smul_right, inner_e₀_self]; norm_num) (by norm_num)
      (by dsimp only; rw [norm_smul, norm_e₀]; norm_num)
  have hq_eq : (approxToExactAlg alg).queriesWithOracle oracle = xs₀ :=
    funext fun t ↦ by rw [approxToExactAlg_def, alg.queriesWithOracle_wrapOnline]
  let raw : Fin 3 → FirstOrderPair 2 := fun j ↦ oracle (xs₀ j)
  have hraw0 : raw ⟨0, by decide⟩ = (0, (-1 / 20 : ℝ) • e₀) := by
    change oracle ((2000 : ℝ) • e₀) = _; simp [oracle, hingeOverrideOracle]
  have hne_neg : (-e₀ : Euc 2) ≠ (2000 : ℝ) • e₀ := fun h ↦ by
    have hi := congrArg (fun z : Euc 2 ↦ ⟪e₀, z⟫_ℝ) h
    rw [inner_neg_right, real_inner_smul_right, inner_e₀_self] at hi; norm_num at hi
  have hne_pos : (e₀ : Euc 2) ≠ (2000 : ℝ) • e₀ := fun h ↦ by
    have hi := congrArg (fun z : Euc 2 ↦ ⟪e₀, z⟫_ℝ) h
    rw [real_inner_smul_right, inner_e₀_self] at hi; norm_num at hi
  have hf_neg_e₀ : f (-e₀) = 10 := by
    dsimp only [f]; rw [hingeFun_eq_of_ge 10
      (by rw [inner_neg_left, inner_neg_right, inner_e₀_self]; norm_num),
      inner_neg_left, inner_neg_right, inner_e₀_self]; norm_num
  have hfe₀ : f e₀ = 0 :=
    hingeFun_eq_zero_of_le 10 (by rw [inner_neg_left, inner_e₀_self]; norm_num)
  have hraw1 : raw 1 = (10, (10 : ℝ) • (-e₀)) := by
    change oracle (-e₀) = _; dsimp only [oracle, hingeOverrideOracle, hingeSubgrad]
    split_ifs with h1 h2
    · exact (hne_neg h1).elim
    · rw [inner_neg_left, inner_neg_right, inner_e₀_self] at h2; norm_num at h2
    · exact Prod.ext hf_neg_e₀ rfl
  have hraw2 : raw 2 = (0, 0) := by
    change oracle e₀ = _; dsimp only [oracle, hingeOverrideOracle, hingeSubgrad]
    split_ifs with h1 h2
    · exact (hne_pos h1).elim
    · exact Prod.ext hfe₀ rfl
    · rw [inner_neg_left, inner_e₀_self] at h2; norm_num at h2
  have hF0_neg : lipExtFt xs₀ raw 0 (-e₀) = 2001 / 20 := by
    rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, lipExtFt_zero_apply, hraw0]
    change (0 : ℝ) + ⟪(-1 / 20 : ℝ) • e₀, -e₀ - (2000 : ℝ) • e₀⟫_ℝ = _
    rw [show -e₀ - (2000 : ℝ) • e₀ = (-2001 : ℝ) • e₀ by
      rw [show (-e₀ : Euc 2) = (-1 : ℝ) • e₀ by simp, ← sub_smul]; norm_num,
      real_inner_smul_left, real_inner_smul_right, inner_e₀_self]; norm_num
  have hF0_pos : lipExtFt xs₀ raw 0 e₀ = 1999 / 20 := by
    rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, lipExtFt_zero_apply, hraw0]
    change (0 : ℝ) + ⟪(-1 / 20 : ℝ) • e₀, e₀ - (2000 : ℝ) • e₀⟫_ℝ = _
    have hd : e₀ - (2000 : ℝ) • e₀ = (-1999 : ℝ) • e₀ :=
      calc e₀ - (2000 : ℝ) • e₀ = (1 : ℝ) • e₀ - (2000 : ℝ) • e₀ := by rw [one_smul]
        _ = (-1999 : ℝ) • e₀ := by rw [← sub_smul]; norm_num
    rw [hd, real_inner_smul_left, real_inner_smul_right, inner_e₀_self]; norm_num
  have hF1_neg : lipExtFt xs₀ raw 1 (-e₀) = 2001 / 20 := by
    rw [show (1 : Fin 3) = ⟨0 + 1, by decide⟩ from rfl, lipExtFt_succ_apply (hk := by decide)]
    change max (lipExtFt xs₀ raw 0 (-e₀))
      ((raw 1).1 + ⟪(raw 1).2, -e₀ - -e₀⟫_ℝ - lipExtShift xs₀ raw 1) = _
    rw [hF0_neg, hraw1, sub_self, inner_zero_right, add_zero]
    exact max_eq_left (by linarith [lipExtShift_nonneg (xs := xs₀) (raw := raw) 1])
  have hF1_pos : lipExtFt xs₀ raw 1 e₀ = 1999 / 20 := by
    rw [show (1 : Fin 3) = ⟨0 + 1, by decide⟩ from rfl, lipExtFt_succ_apply (hk := by decide)]
    change max (lipExtFt xs₀ raw 0 e₀)
      ((raw 1).1 + ⟪(raw 1).2, e₀ - -e₀⟫_ℝ - lipExtShift xs₀ raw 1) = _
    rw [hF0_pos, hraw1, sub_neg_eq_add, ← two_smul ℝ e₀, real_inner_smul_left,
      real_inner_smul_right, inner_neg_left, inner_e₀_self]
    exact max_eq_left (by linarith [lipExtShift_nonneg (xs := xs₀) (raw := raw) 1])
  have hF2_pos : lipExtFt xs₀ raw 2 e₀ = 1999 / 20 := by
    rw [show (2 : Fin 3) = ⟨1 + 1, by decide⟩ from rfl, lipExtFt_succ_apply (hk := by decide)]
    change max (lipExtFt xs₀ raw 1 e₀)
      ((raw 2).1 + ⟪(raw 2).2, e₀ - e₀⟫_ℝ - lipExtShift xs₀ raw 2) = _
    rw [hF1_pos, hraw2, inner_zero_left, add_zero]
    exact max_eq_left (by linarith [lipExtShift_nonneg (xs := xs₀) (raw := raw) 2])
  have hxBar_eq : (approxToExactAlg alg).runWithOracle oracle = -e₀ := by
    rw [runWithOracle_approxToExactAlg, hq_eq]; change alg.output (lipExtPairs xs₀ raw) = -e₀
    dsimp only [alg]; rw [(lipExtPairs_fst 1).trans hF1_neg, (lipExtPairs_fst 2).trans hF2_pos]
    split_ifs <;> norm_num at *
  exact ⟨X, f, oracle, alg, (Set.toFinite X).isClosed, hX_sub, hnot_q, halg, hf_class, horacle,
    by rw [hxBar_eq]; exact Or.inl rfl, by rw [hxBar_eq, hf_neg_e₀, hopt_f]; norm_num⟩

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing `X ⊆ closedBall 0 R` is required in
`thm_main` even when `IsClosed X`, `QueriesInBall R alg`, and `f ∈ InClassF0 X M R` hold. -/
theorem thm_main_counterexample_notSubsetBall :
    ∃ (X : Set (Euc 2)) (f : Euc 2 → ℝ) (oracle : Euc 2 → FirstOrderPair 2)
      (alg : FirstOrderAlg 2 1),
      IsClosed X ∧ ¬ (X ⊆ Metric.closedBall 0 1) ∧ QueriesInBall 1 alg ∧
      HasExactGuaranteeF0 X (10 + (1 : ℝ) / (2 * 1)) 1 0 alg ∧
      InClassF0 X 10 1 f ∧ IsApproxFirstOrderOracle f 1 1 oracle ∧
      (approxToExactAlg alg).runWithOracle oracle ∈ X ∧
      optVal X f + 0 + 4 * (1 : ℝ) * 1 < f ((approxToExactAlg alg).runWithOracle oracle) := by
  classical
  let X : Set (Euc 2) := {(0 : Euc 2)} ∪ {x : Euc 2 | 1001 / 1000 ≤ ⟪e₀, x⟫_ℝ}
  let alg : FirstOrderAlg 2 1 :=
    { nextQuery := fun _ _ ↦ e₀
      output := fun pairs ↦ if (pairs 0).2 = (-1 / 2 : ℝ) • e₀ then (100 : ℝ) • e₀ else 0 }
  let f : Euc 2 → ℝ := hingeFun 10 e₀ 1
  let oracle := hingeOverrideOracle 10 e₀ 1 e₀ (0, (-1 / 2 : ℝ) • e₀)
  have hX_closed : IsClosed X :=
    isClosed_singleton.union (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have h100_X : (100 : ℝ) • e₀ ∈ X := Or.inr (by
    change 1001 / 1000 ≤ ⟪e₀, (100 : ℝ) • e₀⟫_ℝ; rw [real_inner_smul_right, inner_e₀_self]
    norm_num)
  have hnot_sub : ¬ (X ⊆ Metric.closedBall 0 1) := fun hsub ↦ by
    have h100 := hsub h100_X
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀] at h100; norm_num at h100
  have hq : QueriesInBall 1 alg := queriesInBall_iff.mpr fun _ _ ↦ by
    dsimp only [alg]; rw [Metric.mem_closedBall, dist_zero_right, norm_e₀]
  have halg : HasExactGuaranteeF0 X (10 + (1 : ℝ) / (2 * 1)) 1 0 alg := by
    rw [hasExactGuaranteeF0_iff]; intro F hF exOrc hexOrc
    obtain ⟨_, hF_lip, xStar, ⟨hxStar_X, hxStar_ball⟩, hmin⟩ := inClassF0_iff.mp hF
    have hxStar_zero : xStar = 0 := by
      rcases hxStar_X with rfl | hx_ge
      · rfl
      · have hx_norm : ‖xStar‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hxStar_ball
        have hle : ⟪e₀, xStar⟫_ℝ ≤ 1 := (le_abs_self _).trans
          ((abs_real_inner_le_norm e₀ xStar).trans (by rw [norm_e₀, one_mul]; exact hx_norm))
        change 1001 / 1000 ≤ ⟪e₀, xStar⟫_ℝ at hx_ge; linarith
    subst hxStar_zero
    have hne_grad : (exOrc e₀).2 ≠ (-1 / 2 : ℝ) • e₀ := fun hg_eq ↦ by
      have hsub := (isExactFirstOrderPair_iff.mp (hexOrc e₀)).2; rw [hg_eq] at hsub
      have hstep0 := Optimization.mem_hilbertSubdiff_iff.mp hsub 0
      rw [zero_sub, real_inner_smul_left, inner_neg_right, inner_e₀_self] at hstep0
      let z₁ : Euc 2 := (1001 / 1000 : ℝ) • e₀
      have hz₁_X : z₁ ∈ X := Or.inr (by
        change 1001 / 1000 ≤ ⟪e₀, z₁⟫_ℝ; dsimp only [z₁]
        rw [real_inner_smul_right, inner_e₀_self]; norm_num)
      have hF0_z₁ : F 0 ≤ F z₁ := hmin hz₁_X
      have hlip_z₁ := (le_abs_self _).trans ((isMLipschitz_iff.mp hF_lip) z₁ e₀)
      have hd : z₁ - e₀ = (1 / 1000 : ℝ) • e₀ :=
        calc z₁ - e₀ = (1001 / 1000 : ℝ) • e₀ - (1 : ℝ) • e₀ := by simp [z₁]
          _ = (1 / 1000 : ℝ) • e₀ := by rw [← sub_smul]; norm_num
      rw [hd, norm_smul, norm_e₀] at hlip_z₁; norm_num at hlip_z₁; linarith
    have hrun := alg.runWithOracle_eq_output_of_forall exOrc (fun _ ↦ exOrc e₀) (fun _ ↦ rfl)
    rw [hrun]; dsimp only [alg]; split_ifs with hg
    · exact (hne_grad hg).elim
    · exact ⟨Or.inl rfl, by rw [optVal_eq_of_isMinOn (Or.inl rfl) hmin, add_zero]⟩
  obtain ⟨hf_class, hopt_f⟩ := inClassF0_hingeFun (X := X) (M := 10) (R := 1) (c := 1) (v := e₀)
    (xStar := 0) (by norm_num) (by rw [norm_e₀]) (Or.inl rfl)
    (Metric.mem_closedBall_self zero_le_one) (by rw [inner_zero_right]; norm_num)
  have horacle : IsApproxFirstOrderOracle f 1 1 oracle :=
    isApproxFirstOrderOracle_hingeOverride (by norm_num) zero_le_one zero_le_one
      (by rw [inner_e₀_self]) (by norm_num) (by dsimp only; rw [norm_smul, norm_e₀]; norm_num)
  have hq_eq : (approxToExactAlg alg).queriesWithOracle oracle = fun _ ↦ e₀ :=
    funext fun t ↦ by rw [approxToExactAlg_def, alg.queriesWithOracle_wrapOnline]
  have hxBar_eq : (approxToExactAlg alg).runWithOracle oracle = (100 : ℝ) • e₀ := by
    rw [runWithOracle_approxToExactAlg, hq_eq]; dsimp only [alg]
    rw [show (0 : Fin 1) = ⟨0, by decide⟩ from rfl, lipExtPairs_zero]
    dsimp only [oracle, hingeOverrideOracle]; simp
  have hf100 : f ((100 : ℝ) • e₀) = 990 := by
    dsimp only [f]; rw [hingeFun_eq_of_ge 10
      (by rw [real_inner_smul_right, inner_e₀_self]; norm_num),
      real_inner_smul_right, inner_e₀_self]; norm_num
  exact ⟨X, f, oracle, alg, hX_closed, hnot_sub, hq, halg, hf_class, horacle,
    by rw [hxBar_eq]; exact h100_X, by rw [hxBar_eq, hf100, hopt_f]; norm_num⟩

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing `IsClosed X` is required in `thm_main` on
bounded convex `X ⊆ closedBall 0 1` when exact guarantees quantify over `InClassF0 X M' 1`. -/
theorem thm_main_counterexample_notClosed :
    let M' : ℝ := 10 + (1 / 10 : ℝ) / (2 * 1)
    ∃ (X : Set (Euc 2)) (f : Euc 2 → ℝ) (oracle : Euc 2 → FirstOrderPair 2)
      (alg : FirstOrderAlg 2 3),
      Convex ℝ X ∧ X ⊆ Metric.closedBall 0 1 ∧ ¬ IsClosed X ∧ QueriesInBall 1 alg ∧
      HasExactGuaranteeF0 X M' 1 (M' / 2) alg ∧
      InClassF0 X 10 1 f ∧ IsApproxFirstOrderOracle f 1 (1 / 10) oracle ∧
      (approxToExactAlg alg).runWithOracle oracle ∈ X ∧
      optVal X f + M' / 2 + 4 * (1 / 10 : ℝ) * 3 <
        f ((approxToExactAlg alg).runWithOracle oracle) := by
  classical
  let M' : ℝ := 10 + (1 / 10 : ℝ) / (2 * 1)
  let X : Set (Euc 2) := {x : Euc 2 | ‖x‖ ≤ 1 ∧ ⟪e₁, x⟫_ℝ = 0 ∧ -1 < ⟪e₀, x⟫_ℝ}
  let xs₀ : Fin 3 → Euc 2 | ⟨0, _⟩ => -e₀ | ⟨1, _⟩ => (-1 / 2 : ℝ) • e₀ | _ => (1 / 2 : ℝ) • e₀
  let alg : FirstOrderAlg 2 3 :=
    { nextQuery := fun t _ ↦ xs₀ t
      output := fun pairs ↦ if 0 < ⟪e₀, (pairs 0).2⟫_ℝ then e₀
        else if (pairs 1).1 ≤ (pairs 2).1 then (-1 / 2 : ℝ) • e₀ else (1 / 2 : ℝ) • e₀ }
  let f : Euc 2 → ℝ := hingeFun 10 e₀ 0
  let oracle := hingeOverrideOracle 10 e₀ 0 (-e₀) (0, (1 / 20 : ℝ) • e₀)
  have hsmul_X : ∀ c : ℝ, -1 < c → c ≤ 1 → c • e₀ ∈ X := fun c hc1 hc2 ↦
    ⟨by rw [norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hc2⟩,
      by rw [real_inner_smul_right, inner_e₁_e₀, mul_zero],
      by rw [real_inner_smul_right, inner_e₀_self, mul_one]; exact hc1⟩
  have hX_conv : Convex ℝ X := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨?_, ?_, ?_⟩
    · calc ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
            (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = 1 := by linarith
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2.1, hy.2.1]; ring
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; linarith [hy.2.2]
      · nlinarith [hx.2.2, hy.2.2]
  have hX_sub : X ⊆ Metric.closedBall 0 1 := fun _ hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1
  have hnot_closed : ¬ IsClosed X := fun hcl ↦ by
    have hmem_cl : (-e₀ : Euc 2) ∈ closure X := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      let δ : ℝ := min (ε / 2) 1
      have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
      refine ⟨(-1 + δ) • e₀, hsmul_X (-1 + δ) (by linarith) (by linarith [min_le_right (ε / 2) 1]),
        ?_⟩
      rw [dist_eq_norm, show (-e₀ : Euc 2) - (-1 + δ) • e₀ = (-δ) • e₀ by
        rw [show (-e₀ : Euc 2) = (-1 : ℝ) • e₀ by simp, ← sub_smul]; ring_nf,
        norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    rw [hcl.closure_eq] at hmem_cl
    have hlt := hmem_cl.2.2; rw [inner_neg_right, inner_e₀_self] at hlt; linarith
  have hq : QueriesInBall 1 alg := by
    rw [queriesInBall_iff]; intro _ t; fin_cases t
    · change -e₀ ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_e₀]
    · change (-1 / 2 : ℝ) • e₀ ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀]; norm_num
    · change (1 / 2 : ℝ) • e₀ ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀]; norm_num
  have halg : HasExactGuaranteeF0 X M' 1 (M' / 2) alg := by
    rw [hasExactGuaranteeF0_iff]; intro F hF exOrc hexOrc
    obtain ⟨hF_conv, hF_lip, xStar, ⟨hxStar_X, _⟩, hmin⟩ := inClassF0_iff.mp hF
    let c : ℝ := ⟪e₀, xStar⟫_ℝ
    have hc_gt : -1 < c := hxStar_X.2.2
    have hc_le : c ≤ 1 := (le_abs_self _).trans
      ((abs_real_inner_le_norm e₀ xStar).trans (by rw [norm_e₀, one_mul]; exact hxStar_X.1))
    have hxStar_eq : xStar = c • e₀ := by
      have h := euc2_eq_combo xStar; rw [hxStar_X.2.1, zero_smul, add_zero] at h; exact h
    have hno_pos : ¬ (0 < ⟪e₀, (exOrc (-e₀)).2⟫_ℝ) := fun hpos ↦ by
      have hstep := Optimization.mem_hilbertSubdiff_iff.mp
        (isExactFirstOrderPair_iff.mp (hexOrc (-e₀))).2 xStar
      have hdiff : xStar - -e₀ = (c + 1) • e₀ := by
        rw [hxStar_eq, sub_neg_eq_add]
        calc c • e₀ + e₀ = c • e₀ + (1 : ℝ) • e₀ := by simp
          _ = (c + 1) • e₀ := (add_smul c 1 e₀).symm
      rw [hdiff, real_inner_smul_right, real_inner_comm e₀ (exOrc (-e₀)).2] at hstep
      have hlt_F : F (-e₀) < F xStar := by nlinarith
      let y : Euc 2 := (1 / 2 : ℝ) • (-e₀) + (1 / 2 : ℝ) • xStar
      have hy_X : y ∈ X := by
        rw [show y = ((c - 1) / 2) • e₀ by
          dsimp only [y]; rw [hxStar_eq, smul_neg, ← neg_smul, smul_smul, ← add_smul]; ring_nf]
        exact hsmul_X _ (by linarith) (by linarith)
      have hFy : F xStar ≤ F y := hmin hy_X
      have hconv_y := hF_conv.2 (mem_univ (-e₀)) (mem_univ xStar) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv_y; linarith
    have hrun := alg.runWithOracle_eq_output_of_forall exOrc (fun t ↦ exOrc (xs₀ t)) (fun _ ↦ rfl)
    have hv1 : (exOrc (xs₀ 1)).1 = F ((-1 / 2 : ℝ) • e₀) :=
      (isExactFirstOrderPair_iff.mp (hexOrc ((-1 / 2 : ℝ) • e₀))).1
    have hv2 : (exOrc (xs₀ 2)).1 = F ((1 / 2 : ℝ) • e₀) :=
      (isExactFirstOrderPair_iff.mp (hexOrc ((1 / 2 : ℝ) • e₀))).1
    have hopt : optVal X F = F xStar := optVal_eq_of_isMinOn hxStar_X hmin
    have hbd : ∀ s : ℝ, |s - c| ≤ 1 / 2 → F (s • e₀) ≤ optVal X F + M' / 2 := fun s hs ↦ by
      have hlip := (le_abs_self _).trans ((isMLipschitz_iff.mp hF_lip) (s • e₀) xStar)
      have hdist : ‖s • e₀ - xStar‖ ≤ 1 / 2 := by
        rwa [hxStar_eq, ← sub_smul, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs]
      dsimp only [M'] at hlip ⊢; linarith
    have hmin_bound : min (F ((-1 / 2 : ℝ) • e₀)) (F ((1 / 2 : ℝ) • e₀)) ≤ optVal X F + M' / 2 := by
      rcases le_or_gt c 0 with hc0 | hc0
      · exact (min_le_left _ _).trans (hbd (-1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩))
      · exact (min_le_right _ _).trans (hbd (1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩))
    rw [hrun]; change (if 0 < ⟪e₀, (exOrc (-e₀)).2⟫_ℝ then e₀ else
      if (exOrc (xs₀ 1)).1 ≤ (exOrc (xs₀ 2)).1 then (-1 / 2 : ℝ) • e₀ else (1 / 2 : ℝ) • e₀) ∈ X ∧
      F (if 0 < ⟪e₀, (exOrc (-e₀)).2⟫_ℝ then e₀ else
        if (exOrc (xs₀ 1)).1 ≤ (exOrc (xs₀ 2)).1 then (-1 / 2 : ℝ) • e₀ else (1 / 2 : ℝ) • e₀) ≤ _
    rw [hv1, hv2]; split_ifs with hcmp
    · exact ⟨hsmul_X (-1 / 2) (by norm_num) (by norm_num), by rwa [min_eq_left hcmp] at hmin_bound⟩
    · exact ⟨hsmul_X (1 / 2) (by norm_num) (by norm_num),
        by rwa [min_eq_right (le_of_not_ge hcmp)] at hmin_bound⟩
  obtain ⟨hf_class, hopt_f⟩ := inClassF0_hingeFun (X := X) (M := 10) (R := 1) (c := 0) (v := e₀)
    (xStar := 0) (by norm_num) (by rw [norm_e₀])
    (by simpa using hsmul_X 0 (by norm_num) (by norm_num))
    (Metric.mem_closedBall_self zero_le_one) (by rw [inner_zero_right])
  have horacle : IsApproxFirstOrderOracle f 1 (1 / 10) oracle :=
    isApproxFirstOrderOracle_hingeOverride (by norm_num) zero_le_one (by norm_num)
      (by rw [inner_neg_right, inner_e₀_self]; norm_num) (by norm_num)
      (by dsimp only; rw [norm_smul, norm_e₀]; norm_num)
  have hq_eq : (approxToExactAlg alg).queriesWithOracle oracle = xs₀ :=
    funext fun t ↦ by rw [approxToExactAlg_def, alg.queriesWithOracle_wrapOnline]
  have hxBar_eq : (approxToExactAlg alg).runWithOracle oracle = e₀ := by
    rw [runWithOracle_approxToExactAlg, hq_eq]; dsimp only [alg]
    rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, lipExtPairs_zero]
    have horc0 : (oracle (xs₀ ⟨0, by decide⟩)).2 = (1 / 20 : ℝ) • e₀ := by
      change (oracle (-e₀)).2 = _; simp [oracle, hingeOverrideOracle]
    rw [horc0, real_inner_smul_right, inner_e₀_self]; split_ifs <;> norm_num at *
  have hfe₀ : f e₀ = 10 := by
    dsimp only [f]; rw [hingeFun_eq_of_ge 10 (by rw [inner_e₀_self]; norm_num), inner_e₀_self]
    norm_num
  exact ⟨X, f, oracle, alg, hX_conv, hX_sub, hnot_closed, hq, halg, hf_class, horacle,
    by rw [hxBar_eq]; simpa using hsmul_X 1 (by norm_num) le_rfl,
    by rw [hxBar_eq, hfe₀, hopt_f]; norm_num [M']⟩

/-! ### 2. Counterexamples for Separation Extensibility and General-`Z` Transfer -/

private lemma convExtResps_one_infeasible_origin {d : ℕ} {gTil : Euc d} (hgTil : ‖gTil‖ = 1) :
    (convExtResps (fun _ : Fin 1 ↦ (0 : Euc d)) (fun _ ↦ (.infeasible, gTil)) 0).2 = gTil := by
  let xs : Fin 1 → Euc d := fun _ ↦ 0
  let raw : Fin 1 → SepResponse d := fun _ ↦ (.infeasible, gTil)
  have hpoint_sep : ∀ z : Euc d, ‖z‖ ≤ 1 → ⟪gTil, z⟫_ℝ < 0 →
      ‖(convExtResps xs raw 0).2‖ = 1 ∧ ⟪(convExtResps xs raw 0).2, z⟫_ℝ ≤ 0 := fun z hz hlt ↦ by
    have hz_ne0 : (0 : Euc d) ∉ ({z} : Set (Euc d)) := fun h0 ↦ by
      rw [← mem_singleton_iff.mp h0, inner_zero_right] at hlt; exact lt_irrefl 0 hlt
    have hz_raw : ∀ i : Fin 1, IsApproxSepResponse ({z} : Set (Euc d)) 1 0 (xs i) (raw i) := by
      intro i; fin_cases i; rw [isApproxSepResponse_zero_iff zero_lt_one, isExactSepResponse_iff]
      refine ⟨fun h0 ↦ (hz_ne0 h0).elim, fun _ ↦ ⟨rfl, hgTil, singleton_subset_iff.mpr ?_⟩⟩
      rw [mem_sepHalfspace_iff]; change ⟪gTil, z⟫_ℝ ≤ ⟪gTil, 0⟫_ℝ
      rw [inner_zero_right]; exact hlt.le
    obtain ⟨_, hext⟩ := lemma_KConvExt zero_lt_one le_rfl (convex_singleton z)
      (singleton_subset_iff.mpr (by rwa [Metric.mem_closedBall, dist_zero_right]))
      (by rw [deepInterior_zero]; exact singleton_nonempty z)
      (fun _ ↦ Metric.mem_closedBall_self zero_le_one) hz_raw
    obtain ⟨⟨w, hw⟩, _, hex0⟩ := isConvexSepExtension_iff.mp hext
    obtain ⟨_, hu, hsub⟩ := (isExactSepResponse_iff.mp (hex0 0)).2 fun h ↦ hz_ne0 h.2
    obtain rfl : w = z := mem_singleton_iff.mp hw.2
    have hm := mem_sepHalfspace_iff.mp (hsub hw)
    change ⟪(convExtResps xs raw 0).2, w⟫_ℝ ≤ ⟪(convExtResps xs raw 0).2, 0⟫_ℝ at hm
    rw [inner_zero_right] at hm; exact ⟨hu, hm⟩
  obtain ⟨hu_norm, hu_neg⟩ := hpoint_sep (-gTil) (by rw [norm_neg, hgTil])
    (by rw [inner_neg_right, real_inner_self_eq_norm_sq, hgTil]; norm_num)
  let u : Euc d := (convExtResps xs raw 0).2
  let v : Euc d := u - ⟪gTil, u⟫_ℝ • gTil
  have hg_self : ⟪gTil, gTil⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hgTil, one_pow]
  have hgv : ⟪gTil, v⟫_ℝ = 0 := by
    dsimp only [v]; rw [inner_sub_right, real_inner_smul_right, hg_self, mul_one, sub_self]
  have huv : ⟪u, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [v]
    rw [inner_sub_left, real_inner_smul_left, hgv, mul_zero, sub_zero]
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let ε : ℝ := min (1 / 2) (‖v‖ / 4)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    let w : Euc d := (2 * ‖v‖)⁻¹ • v
    have hw_norm : ‖w‖ = 1 / 2 := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hv_pos.ne']
    let z : Euc d := (-ε) • gTil + w
    have hz_norm : ‖z‖ ≤ 1 := (norm_add_le _ _).trans (by
      rw [norm_smul, hgTil, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, hw_norm]
      linarith [min_le_left (1 / 2 : ℝ) (‖v‖ / 4)])
    have hz_lt : ⟪gTil, z⟫_ℝ < 0 := by
      dsimp only [z, w]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hg_self, hgv]; linarith
    have huz := (hpoint_sep z hz_norm hz_lt).2
    change ⟪u, z⟫_ℝ ≤ 0 at huz; dsimp only [z, w] at huz
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, huv] at huz
    have huw : (2 * ‖v‖)⁻¹ * ‖v‖ ^ 2 = ‖v‖ / 2 := by field_simp [hv_pos.ne']
    have hug : ⟪u, gTil⟫_ℝ ≤ 1 := (le_abs_self _).trans
      ((abs_real_inner_le_norm u gTil).trans (by rw [hu_norm, hgTil, mul_one]))
    linarith [min_le_right (1 / 2 : ℝ) (‖v‖ / 4), mul_le_mul_of_nonneg_left hug hε_pos.le, huw]
  have hu_eq : u = ⟪gTil, u⟫_ℝ • gTil := sub_eq_zero.mp hv_zero
  have hnonneg : 0 ≤ ⟪gTil, u⟫_ℝ := by rw [inner_neg_right, real_inner_comm] at hu_neg; linarith
  have hc1 : ⟪gTil, u⟫_ℝ = 1 := by
    have hn := (congrArg norm hu_eq).symm
    rwa [hu_norm, norm_smul, hgTil, mul_one, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hn
  change u = gTil; rw [hu_eq, hc1, one_smul]

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing `(deepInterior C η).Nonempty` is required
in `thm_cvxExt` even when `C ⊆ closedBall 0 1` is a compact convex ball with inradius `1 / 10`. -/
theorem thm_cvxExt_counterexample_emptyDeepInterior :
    ∃ (C : Set (Euc 2)) (xs : Fin 1 → Euc 2) (raw : Fin 1 → SepResponse 2),
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ Metric.closedBall 0 1 ∧
      (∃ c₀ : Euc 2, Metric.closedBall c₀ (1 / 10) ⊆ C) ∧
      deepInterior C 3 = ∅ ∧ xs 0 ∈ Metric.closedBall 0 1 ∧
      IsApproxSepResponse C 1 3 (xs 0) (raw 0) ∧
      convExtKt xs raw ∩ C = ∅ ∧
      ¬ ∃ K : Set (Euc 2), K ⊆ C ∧ IsConvexSepExtension xs (convExtResps xs raw) K := by
  let c₀ : Euc 2 := (1 / 2 : ℝ) • e₀
  let C : Set (Euc 2) := Metric.closedBall c₀ (1 / 10)
  let g : Euc 2 := (-7 / 25 : ℝ) • e₀ + (24 / 25 : ℝ) • e₁
  let gTil : Euc 2 := (7 / 25 : ℝ) • e₀ + (24 / 25 : ℝ) • e₁
  let xs : Fin 1 → Euc 2 := fun _ ↦ 0
  let raw : Fin 1 → SepResponse 2 := fun _ ↦ (.infeasible, gTil)
  have hC_ball : C ⊆ Metric.closedBall 0 1 :=
    closedBall_subset_zero c₀ (by dsimp only [c₀]; rw [norm_smul, norm_e₀]; norm_num)
  have hdeep_empty : deepInterior C 3 = ∅ := by
    ext x; simp only [mem_deepInterior_iff, mem_empty_iff_false, iff_false]; rintro ⟨hxC, hx_ball⟩
    have hz : x + (3 : ℝ) • e₀ ∈ C := hx_ball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e₀]; norm_num)
    have h1 : ‖x - c₀‖ ≤ 1 / 10 := by simpa only [C, Metric.mem_closedBall, dist_eq_norm] using hxC
    have h2 : ‖x + (3 : ℝ) • e₀ - c₀‖ ≤ 1 / 10 := by
      simpa only [C, Metric.mem_closedBall, dist_eq_norm] using hz
    have h3 : ‖(3 : ℝ) • e₀‖ ≤ ‖x + (3 : ℝ) • e₀ - c₀‖ + ‖x - c₀‖ :=
      calc ‖(3 : ℝ) • e₀‖ = ‖(x + (3 : ℝ) • e₀ - c₀) - (x - c₀)‖ := congrArg norm (by abel)
        _ ≤ ‖x + (3 : ℝ) • e₀ - c₀‖ + ‖x - c₀‖ := norm_sub_le _ _
    rw [norm_smul, norm_e₀] at h3; norm_num at h3; linarith
  have hg_norm : ‖g‖ = 1 := by
    dsimp only [g]; rw [norm_combo_e₀_e₁,
      show ((-7 / 25 : ℝ) ^ 2 + (24 / 25) ^ 2) = (1 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_one]
  have hgTil_norm : ‖gTil‖ = 1 := by
    dsimp only [gTil]; rw [norm_combo_e₀_e₁,
      show ((7 / 25 : ℝ) ^ 2 + (24 / 25) ^ 2) = (1 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_one]
  have h0_notC : (0 : Euc 2) ∉ C := by
    dsimp only [C, c₀]; rw [Metric.mem_closedBall, dist_zero_left, norm_smul, norm_e₀]; norm_num
  have hC_sep_g : C ⊆ sepHalfspace g 0 := fun y hy ↦ by
    rw [mem_sepHalfspace_iff, inner_zero_right]
    have hyc : ‖y - c₀‖ ≤ 1 / 10 := by simpa only [C, Metric.mem_closedBall, dist_eq_norm] using hy
    have hgc₀ : ⟪g, c₀⟫_ℝ = -7 / 50 := by
      dsimp only [g, c₀]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, inner_e₀_self, inner_e₁_e₀]; norm_num
    linarith [(real_inner_le_norm g (y - c₀)).trans_eq (by rw [hg_norm, one_mul]), hyc,
      show ⟪g, y⟫_ℝ = ⟪g, c₀⟫_ℝ + ⟪g, y - c₀⟫_ℝ by rw [← inner_add_right, add_sub_cancel]]
  have hraw_approx : IsApproxSepResponse C 1 3 (xs 0) (raw 0) := by
    rw [isApproxSepResponse_iff]; dsimp only [xs, raw]
    refine ⟨fun h0 ↦ (h0_notC h0).elim, fun _ ↦ ⟨rfl, hgTil_norm, g, hg_norm, hC_sep_g, ?_⟩⟩
    have hdiff : gTil - g = (14 / 25 : ℝ) • e₀ :=
      calc gTil - g = (7 / 25 : ℝ) • e₀ - (-7 / 25 : ℝ) • e₀ := by dsimp only [gTil, g]; abel
        _ = (14 / 25 : ℝ) • e₀ := by rw [← sub_smul]; norm_num
    rw [hdiff, norm_smul, norm_e₀]; norm_num
  have hC_pos_gTil : ∀ y ∈ C, 0 < ⟪gTil, y⟫_ℝ := fun y hy ↦ by
    have hyc : ‖y - c₀‖ ≤ 1 / 10 := by simpa only [C, Metric.mem_closedBall, dist_eq_norm] using hy
    have hgc₀ : ⟪gTil, c₀⟫_ℝ = 7 / 50 := by
      dsimp only [gTil, c₀]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, inner_e₀_self, inner_e₁_e₀]; norm_num
    have habs := (abs_real_inner_le_norm gTil (y - c₀)).trans_eq (by rw [hgTil_norm, one_mul])
    linarith [(abs_le.mp (habs.trans hyc)).1,
      show ⟪gTil, y⟫_ℝ = ⟪gTil, c₀⟫_ℝ + ⟪gTil, y - c₀⟫_ℝ by rw [← inner_add_right, add_sub_cancel]]
  have hKt_inter : convExtKt xs raw ∩ C = ∅ := by
    rw [convExtKt_one_infeasible xs raw rfl hgTil_norm]; ext y
    simp only [mem_inter_iff, mem_sepHalfspace_iff, xs, raw, inner_zero_right,
      mem_empty_iff_false, iff_false]; rintro ⟨hle, hyC⟩; linarith [hC_pos_gTil y hyC]
  have hno_ext : ¬ ∃ K : Set (Euc 2), K ⊆ C ∧ IsConvexSepExtension xs (convExtResps xs raw) K := by
    rintro ⟨K, hKC, hK_ext⟩; obtain ⟨⟨y, hyK⟩, _, hex0⟩ := isConvexSepExtension_iff.mp hK_ext
    obtain ⟨_, _, hK_half⟩ := (isExactSepResponse_iff.mp (hex0 0)).2 fun h0K ↦ h0_notC (hKC h0K)
    have hy_half := mem_sepHalfspace_iff.mp (hK_half hyK)
    rw [convExtResps_one_infeasible_origin hgTil_norm] at hy_half
    dsimp only [xs] at hy_half; rw [inner_zero_right] at hy_half; linarith [hC_pos_gTil y (hKC hyK)]
  exact ⟨C, xs, raw, isCompact_closedBall _ _, convex_closedBall _ _, hC_ball, ⟨c₀, Subset.rfl⟩,
    hdeep_empty, Metric.mem_closedBall_self zero_le_one, hraw_approx, hKt_inter, hno_ext⟩

private def iStarP : Euc 2 := (-3 / 5 : ℝ) • e₀
private def iStarQueries : Fin 2 → Euc 2 | ⟨0, _⟩ => iStarP | _ => 0
private def iStarAlg : ConstrainedFirstOrderAlg 2 2 where
  nextQuery t _ := iStarQueries t
  output pairs := @ite _ ((pairs 0).2.1 = .feasible ∧ (pairs 0).1.1 < (pairs 1).1.1)
    (Classical.propDecidable _) e₀ 0
private def iStarFO : Euc 2 → FirstOrderPair 2 :=
  hingeOverrideOracle 20 e₀ 0 0 (1 / 4, (1 / 2 : ℝ) • e₀)
private def iStarSep : Euc 2 → SepResponse 2 := ballSep 0 1 zero_le_one

private lemma approxToExactConstrAlg_iStarOnly_eval :
    (approxToExactConstrAlg iStarAlg).runWithOracles iStarFO iStarSep = e₀ := by
  classical
  let alg_probe : ConstrainedFirstOrderAlg 2 2 :=
    { nextQuery := fun t _ ↦ iStarQueries t
      output := fun pairs ↦ @ite _ ((pairs 0).2.1 = .feasible ∧ (pairs 0).1.1 < (pairs 1).1.1)
        (Classical.propDecidable _) iStarP 0 }
  let f_aux : Euc 2 → ℝ := hingeFun (1 / 2) e₀ (-1 / 2)
  let fo_aux : Euc 2 → FirstOrderPair 2 := fun x ↦ (f_aux x, hingeSubgrad (1 / 2) e₀ (-1 / 2) x)
  let C_aux : Set (Euc 2) := Metric.closedBall 0 2
  let sep_aux : Euc 2 → SepResponse 2 := ballSep 0 2 (by norm_num)
  let Z_aux : Set (Euc 2) := {iStarP, 0}
  have hp_ball : iStarP ∈ Metric.closedBall (0 : Euc 2) 1 := by
    dsimp only [iStarP]; rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀]; norm_num
  have hp_ne0 : iStarP ≠ 0 := fun h ↦ by
    have hn := congrArg norm h
    dsimp only [iStarP] at hn; rw [norm_smul, norm_e₀, norm_zero] at hn; norm_num at hn
  have hp_in : ⟪e₀, iStarP⟫_ℝ = -3 / 5 := by
    dsimp only [iStarP]; rw [real_inner_smul_right, inner_e₀_self]; ring
  have hf_aux_p : f_aux iStarP = 0 := hingeFun_eq_zero_of_le (1 / 2) (by linarith)
  have hf_aux_0 : f_aux 0 = 1 / 4 := by
    dsimp only [f_aux]
    rw [hingeFun_eq_of_ge (1 / 2) (by rw [inner_zero_right]; norm_num), inner_zero_right]; norm_num
  have hi_p : iStarFO iStarP = (0, 0) := by
    dsimp only [iStarFO, hingeOverrideOracle, hingeSubgrad]; split_ifs with h1 h2
    · exact (hp_ne0 h1).elim
    · exact Prod.ext (hingeFun_eq_zero_of_le 20 (by linarith)) rfl
    · linarith
  have hf_p : fo_aux iStarP = (0, 0) := by
    dsimp only [fo_aux, hingeSubgrad]; split_ifs with h1
    · exact Prod.ext hf_aux_p rfl
    · linarith
  have hi_0 : iStarFO 0 = (1 / 4, (1 / 2 : ℝ) • e₀) := ite_eq_left rfl
  have hf_0 : fo_aux 0 = (1 / 4, (1 / 2 : ℝ) • e₀) := by
    dsimp only [fo_aux, hingeSubgrad]; split_ifs with h1
    · rw [inner_zero_right] at h1; norm_num at h1
    · exact Prod.ext hf_aux_0 rfl
  have hfo_agree : ∀ j : Fin 2, iStarFO (iStarQueries j) = fo_aux (iStarQueries j) := by
    intro j; fin_cases j
    · exact hi_p.trans hf_p.symm
    · exact hi_0.trans hf_0.symm
  have hsep_agree : ∀ j : Fin 2, iStarSep (iStarQueries j) = sep_aux (iStarQueries j) := by
    intro j; fin_cases j
    · have hp2 : iStarP ∈ C_aux := Metric.closedBall_subset_closedBall (by norm_num) hp_ball
      change iStarSep iStarP = sep_aux iStarP; dsimp only [iStarSep, sep_aux, ballSep]
      rw [dite_eq_left_of_eq_true (eq_true hp_ball), dite_eq_left_of_eq_true (eq_true hp2)]
    · have h01 : (0 : Euc 2) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
      have h02 : (0 : Euc 2) ∈ C_aux := Metric.mem_closedBall_self (by norm_num)
      change iStarSep 0 = sep_aux 0; dsimp only [iStarSep, sep_aux, ballSep]
      rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_left_of_eq_true (eq_true h02)]
  have hwp_eq : iStarAlg.wrappedPairs (foShiftFilter 2 2) (convExtFilter 2 2) iStarFO iStarSep =
      alg_probe.wrappedPairs (foShiftFilter 2 2) (convExtFilter 2 2) fo_aux sep_aux := by
    funext t; rw [iStarAlg.wrappedPairs_apply, alg_probe.wrappedPairs_apply]
    have hq1 : ∀ s : Fin 2, ConstrainedFirstOrderAlg.queriesWithOracles
        (iStarAlg.wrapOnline (foShiftFilter 2 2) (convExtFilter 2 2)) iStarFO iStarSep s =
        iStarQueries s := fun s ↦ iStarAlg.queriesWithOracles_wrapOnline _ _ _ _ s
    have hq2 : ∀ s : Fin 2, ConstrainedFirstOrderAlg.queriesWithOracles
        (alg_probe.wrapOnline (foShiftFilter 2 2) (convExtFilter 2 2)) fo_aux sep_aux s =
        iStarQueries s := fun s ↦ alg_probe.queriesWithOracles_wrapOnline _ _ _ _ s
    simp only [hq1, hq2, hfo_agree, hsep_agree]
  have hq_probe : ConstrainedQueriesInBall 2 alg_probe := by
    rw [constrainedQueriesInBall_iff]; intro _ t; fin_cases t
    · exact Metric.closedBall_subset_closedBall (by norm_num) hp_ball
    · exact Metric.mem_closedBall_self (by norm_num)
  have halg_probe : HasExactGuaranteeIDeepFeas Z_aux (1 / 2 + 0 / (2 * 2)) 2 (6 / 5 - 0) 0
      alg_probe := by
    rw [hasExactGuaranteeIDeepFeas_iff]; intro F K hFK_deep foO hFO sepO hSep
    obtain ⟨_, ⟨y₀, hy₀_deep, hy₀_Z⟩, _⟩ := inClassIDeepFeas_iff.mp hFK_deep
    have h0K : (0 : Euc 2) ∈ K := by
      rcases hy₀_Z with rfl | rfl
      · refine (mem_deepInterior_iff.mp hy₀_deep).2 ?_
        dsimp only [iStarP]; rw [Metric.mem_closedBall, dist_zero_left, norm_smul, norm_e₀]
        norm_num
      · exact (mem_deepInterior_iff.mp hy₀_deep).1
    have hrun := alg_probe.runWithOracles_eq_output_of_forall foO sepO
      (fun t ↦ (foO (iStarQueries t), sepO (iStarQueries t))) (fun _ ↦ rfl)
    have hv0 : (foO (iStarQueries 0)).1 = F iStarP := (isExactFirstOrderPair_iff.mp (hFO iStarP)).1
    have hv1 : (foO (iStarQueries 1)).1 = F 0 := (isExactFirstOrderPair_iff.mp (hFO 0)).1
    rw [hrun]; dsimp only [alg_probe]; rw [hv0, hv1]; split_ifs with hcond
    · have hpKZ : iStarP ∈ K ∩ Z_aux := ⟨(hSep iStarP).feasible_iff.mp hcond.1, Or.inl rfl⟩
      have hmin_p : IsMinOn F (K ∩ Z_aux) iStarP := isMinOn_iff.mpr fun z hz ↦ by
        rcases hz.2 with rfl | rfl
        · exact le_rfl
        · exact hcond.2.le
      exact ⟨hpKZ, by rw [optVal_eq_of_isMinOn hpKZ hmin_p, add_zero]⟩
    · have h0KZ : (0 : Euc 2) ∈ K ∩ Z_aux := ⟨h0K, Or.inr rfl⟩
      have hmin_0 : IsMinOn F (K ∩ Z_aux) 0 := isMinOn_iff.mpr fun z hz ↦ by
        rcases hz.2 with rfl | rfl
        · exact not_lt.mp fun hlt ↦ hcond ⟨(hSep iStarP).1 hz.1, hlt⟩
        · exact le_rfl
      exact ⟨h0KZ, by rw [optVal_eq_of_isMinOn h0KZ hmin_0, add_zero]⟩
  have hp_deep_aux : iStarP ∈ deepInterior C_aux (6 / 5) :=
    mem_deepInterior_iff.mpr ⟨Metric.closedBall_subset_closedBall (by norm_num) hp_ball,
      closedBall_subset_zero iStarP (by dsimp only [iStarP]; rw [norm_smul, norm_e₀]; norm_num)⟩
  obtain ⟨hstar_aux, hopt_aux⟩ := inClassIStar_ball_hinge (Z := Z_aux) (M := 1 / 2) (R := 2)
    (ρ := 6 / 5) (r := 2) (c := -1 / 2) (c₀ := 0) (v := e₀) (xStar := iStarP) (by norm_num)
    (by rw [norm_e₀]) Subset.rfl (Metric.closedBall_subset_closedBall (by norm_num))
    hp_deep_aux (Or.inl rfl) (by linarith)
  have hfo_aux_approx : IsApproxFirstOrderOracleOn (Metric.closedBall 0 2) f_aux 2 0 fo_aux :=
    (isApproxFirstOrderOracle_iff.mpr fun x ↦ (isExactFirstOrderPair_iff.mpr
      ⟨rfl, hingeSubgrad_mem_hilbertSubdiff (by norm_num) e₀ (-1 / 2) x⟩).isApproxFirstOrderPair
      (by norm_num) le_rfl).isApproxFirstOrderOracleOn _
  have hguar_aux := approxToExactConstrAlg_guarantee_IDeepFeas (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl le_rfl (by norm_num : (0 : ℝ) ≤ 6 / 5) hq_probe
    halg_probe hstar_aux hfo_aux_approx (isApproxSepOracle_ballSep 0 (by norm_num) (by norm_num)
      le_rfl)
  have hval_le : f_aux ((approxToExactConstrAlg alg_probe).runWithOracles fo_aux sep_aux) ≤ 0 := by
    have h2 := hguar_aux.2; dsimp only [f_aux, sep_aux] at h2 ⊢; rw [hopt_aux] at h2; linarith
  let wp := iStarAlg.wrappedPairs (foShiftFilter 2 2) (convExtFilter 2 2) iStarFO iStarSep
  have hrun_probe : (approxToExactConstrAlg alg_probe).runWithOracles fo_aux sep_aux =
      alg_probe.output wp := by
    rw [approxToExactConstrAlg_def]
    change alg_probe.output
      (alg_probe.wrappedPairs (foShiftFilter 2 2) (convExtFilter 2 2) fo_aux sep_aux) = _
    rw [← hwp_eq]
  rw [hrun_probe] at hval_le; dsimp only [alg_probe] at hval_le
  rw [approxToExactConstrAlg_def]; change iStarAlg.output wp = e₀; dsimp only [iStarAlg]
  split_ifs at hval_le ⊢
  · rfl
  · rw [hf_aux_0] at hval_le; norm_num at hval_le

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing that in the general-`Z` setting, assuming
`HasExactGuaranteeIStar` alone fails to preserve the `errM' + 4 * ηf * T` transfer bound. -/
theorem thm_approxSep_general_counterexample_iStarOnly :
    ∃ (Z C : Set (Euc 2)) (f : Euc 2 → ℝ) (alg : ConstrainedFirstOrderAlg 2 2)
      (approxFO : Euc 2 → FirstOrderPair 2) (approxSep : Euc 2 → SepResponse 2),
      IsClosed Z ∧ InClassIStar Z 20 1 (1 / 2) f C ∧ ConstrainedQueriesInBall 1 alg ∧
      HasExactGuaranteeIStar Z (20 + (1 : ℝ) / (2 * 1)) 1 (1 / 2 - 0) 0 alg ∧
      IsApproxFirstOrderOracle f 1 1 approxFO ∧ IsApproxSepOracle C 1 0 approxSep ∧
      (approxToExactConstrAlg alg).runWithOracles approxFO approxSep ∈ C ∩ Z ∧
      optVal (C ∩ Z) f + 0 + 4 * (1 : ℝ) * 2 <
        f ((approxToExactConstrAlg alg).runWithOracles approxFO approxSep) := by
  classical
  let C : Set (Euc 2) := Metric.closedBall 0 1
  let Z : Set (Euc 2) := {iStarP, 0, e₀}
  let f : Euc 2 → ℝ := hingeFun 20 e₀ 0
  have h0_Z : (0 : Euc 2) ∈ Z := Or.inr (Or.inl rfl)
  obtain ⟨hfC_star, hopt_f⟩ := inClassIStar_ball_hinge (Z := Z) (M := 20) (R := 1) (ρ := 1 / 2)
    (r := 1) (c := 0) (c₀ := 0) (v := e₀) (xStar := 0) (by norm_num) (by rw [norm_e₀])
    Subset.rfl (Metric.closedBall_subset_closedBall (by norm_num))
    (mem_deepInterior_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one,
      Metric.closedBall_subset_closedBall (by norm_num)⟩) h0_Z (by rw [inner_zero_right])
  have hp_ball : iStarP ∈ C := by
    dsimp only [C, iStarP]; rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀]
    norm_num
  have hq : ConstrainedQueriesInBall 1 iStarAlg := by
    rw [constrainedQueriesInBall_iff]; intro _ t; fin_cases t
    · exact hp_ball
    · exact Metric.mem_closedBall_self zero_le_one
  have halg : HasExactGuaranteeIStar Z (20 + (1 : ℝ) / (2 * 1)) 1 (1 / 2 - 0) 0 iStarAlg := by
    rw [hasExactGuaranteeIStar_iff]; intro F K hFK_star foOrc hFO sepOrc hSep
    obtain ⟨hFK, yStar, ⟨hyStar_deep, hyStar_Z⟩, hyStar_min⟩ := inClassIStar_iff.mp hFK_star
    have hyStar_norm : ‖yStar‖ ≤ 1 - (1 / 2 - 0) :=
      norm_center_le_sub_of_closedBall_subset (by norm_num) (inClassI_iff.mp hFK).2.2.2.2.1
        (mem_deepInterior_iff.mp hyStar_deep).2
    have hyStar_zero : yStar = 0 := by
      rcases hyStar_Z with rfl | rfl | rfl
      · dsimp only [iStarP] at hyStar_norm; rw [norm_smul, norm_e₀] at hyStar_norm
        norm_num at hyStar_norm
      · rfl
      · rw [norm_e₀] at hyStar_norm; norm_num at hyStar_norm
    subst hyStar_zero
    have h0KZ : (0 : Euc 2) ∈ K ∩ Z := ⟨(mem_deepInterior_iff.mp hyStar_deep).1, h0_Z⟩
    have hrun := iStarAlg.runWithOracles_eq_output_of_forall foOrc sepOrc
      (fun t ↦ (foOrc (iStarQueries t), sepOrc (iStarQueries t))) (fun _ ↦ rfl)
    have hv0 : (foOrc (iStarQueries 0)).1 = F iStarP :=
      (isExactFirstOrderPair_iff.mp (hFO iStarP)).1
    have hv1 : (foOrc (iStarQueries 1)).1 = F 0 := (isExactFirstOrderPair_iff.mp (hFO 0)).1
    rw [hrun]; dsimp only [iStarAlg]; rw [hv0, hv1]; split_ifs with hcond
    · linarith [isMinOn_iff.mp hyStar_min iStarP
        ⟨(hSep iStarP).feasible_iff.mp hcond.1, Or.inl rfl⟩, hcond.2]
    · exact ⟨h0KZ, by rw [optVal_eq_of_isMinOn h0KZ hyStar_min, add_zero]⟩
  have hFO_approx : IsApproxFirstOrderOracle f 1 1 iStarFO :=
    isApproxFirstOrderOracle_hingeOverride (by norm_num) zero_le_one zero_le_one
      (by rw [inner_zero_right]) (by norm_num) (by dsimp only; rw [norm_smul, norm_e₀]; norm_num)
  have hxBar_eq := approxToExactConstrAlg_iStarOnly_eval
  have hfe₀ : f e₀ = 20 := by
    dsimp only [f]; rw [hingeFun_eq_of_ge 20 (by rw [inner_e₀_self]; norm_num), inner_e₀_self]
    norm_num
  have he₀_CZ : e₀ ∈ C ∩ Z :=
    ⟨by dsimp only [C]; rw [Metric.mem_closedBall, dist_zero_right, norm_e₀], Or.inr (Or.inr rfl)⟩
  exact ⟨Z, C, f, iStarAlg, iStarFO, iStarSep, (Set.toFinite Z).isClosed, hfC_star, hq, halg,
    hFO_approx, isApproxSepOracle_ballSep 0 zero_le_one zero_le_one le_rfl, hxBar_eq ▸ he₀_CZ,
    by rw [hxBar_eq, hfe₀, hopt_f]; norm_num⟩

/-! ### 3. Counterexamples for Devolder–Glineur–Nesterov `(δ, L)`-Oracle Comparisons -/

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing shifting an `η`-approximate pair by
`(3 / 2) * η` can violate the `(δ, L)` lower bound on `closedBall 0 R`, while `2 * η` succeeds. -/
theorem devolder_lipschitz_counterexample_shift_three_halves :
    ∃ (f : Euc 2 → ℝ) (y : Euc 2) (fHat : ℝ) (gHat : Euc 2),
      ConvexOn ℝ Set.univ f ∧ IsMLipschitz 1 f ∧ y ∈ Metric.closedBall 0 1 ∧
      IsApproxFirstOrderPair f 1 1 y (fHat, gHat) ∧
      ¬ IsDevolderPairOn (Metric.closedBall 0 1) f (3 * (1 : ℝ) + 1 ^ 2 / 1) 1 y
          (fHat - (3 / 2 : ℝ) * 1, gHat) ∧
      IsDevolderPairOn (Metric.closedBall 0 1) f (4 * (1 : ℝ) + 2 * 1 ^ 2 / 1) 1 y
          (fHat - 2 * 1, gHat) := by
  let f : Euc 2 → ℝ := fun _ ↦ 0
  have hf_lip : IsMLipschitz 1 f := isMLipschitz_iff.mpr fun _ _ ↦ by
    simp only [f, sub_self, abs_zero, one_mul]; exact norm_nonneg _
  have hy : -e₀ ∈ Metric.closedBall (0 : Euc 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_e₀]
  have hp : IsApproxFirstOrderPair f 1 1 (-e₀) (1, (1 / 2 : ℝ) • e₀) :=
    isApproxFirstOrderPair_iff.mpr ⟨by norm_num [f], 0,
      Optimization.mem_hilbertSubdiff_iff.mpr fun _ ↦ by simp [f],
      by rw [sub_zero, norm_smul, norm_e₀]; norm_num⟩
  refine ⟨f, -e₀, 1, (1 / 2 : ℝ) • e₀, convexOn_const 0 convex_univ, hf_lip, hy, hp, fun hdev ↦ ?_,
    devolder_of_approxFOO_lipschitz hf_lip zero_le_one zero_lt_one zero_le_one zero_lt_one hy hp⟩
  have hlow := (isDevolderPairOn_iff.mp hdev e₀
    (by rw [Metric.mem_closedBall, dist_zero_right, norm_e₀])).1
  have hinner : ⟪(1 / 2 : ℝ) • e₀, e₀ - -e₀⟫_ℝ = 1 := by
    rw [sub_neg_eq_add, ← two_smul ℝ e₀, real_inner_smul_left, real_inner_smul_right,
      inner_e₀_self]; norm_num
  dsimp only [f] at hlow; linarith

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing that for nonsmooth `M`-Lipschitz convex
functions (even at `η = 0`), `δ = 3 * η + M ^ 2 / L` is too small whereas `2 * M ^ 2 / L` holds. -/
theorem devolder_lipschitz_counterexample_delta_M_sq_div_L :
    ∃ (f : Euc 2 → ℝ) (y : Euc 2) (fHat : ℝ) (gHat : Euc 2),
      ConvexOn ℝ Set.univ f ∧ IsMLipschitz 1 f ∧ y ∈ Metric.closedBall 0 2 ∧
      IsApproxFirstOrderPair f 2 0 y (fHat, gHat) ∧
      ¬ IsDevolderPairOn (Metric.closedBall 0 2) f (3 * (0 : ℝ) + 1 ^ 2 / 1) 1 y
          (fHat - (3 / 2 : ℝ) * 0, gHat) ∧
      ¬ IsDevolderPairOn (Metric.closedBall 0 2) f (3 * (0 : ℝ) + 1 ^ 2 / 1) 1 y
          (fHat - 2 * (0 : ℝ), gHat) ∧
      IsDevolderPairOn (Metric.closedBall 0 2) f (4 * (0 : ℝ) + 2 * 1 ^ 2 / 1) 1 y
          (fHat - 2 * (0 : ℝ), gHat) := by
  let f : Euc 2 → ℝ := fun x ↦ ‖x‖
  have hf_lip : IsMLipschitz 1 f := isMLipschitz_iff.mpr fun x z ↦ by
    simpa only [f, one_mul] using abs_norm_sub_norm_le x z
  have hy : (0 : Euc 2) ∈ Metric.closedBall 0 2 := Metric.mem_closedBall_self (by norm_num)
  have hsub : -e₀ ∈ Optimization.hilbertSubdiff f 0 := Optimization.mem_hilbertSubdiff_iff.mpr
    fun z ↦ by
      simp only [f, sub_zero, norm_zero, zero_add, inner_neg_left]
      exact (neg_le_abs _).trans ((abs_real_inner_le_norm e₀ z).trans_eq (by rw [norm_e₀, one_mul]))
  have hp : IsApproxFirstOrderPair f 2 0 0 (0, -e₀) :=
    isApproxFirstOrderPair_iff.mpr ⟨by simp [f], -e₀, hsub, by simp⟩
  have hnot : ¬ IsDevolderPairOn (Metric.closedBall 0 2) f 1 1 0 (0, -e₀) := fun hdev ↦ by
    have hup := (isDevolderPairOn_iff.mp hdev ((2 : ℝ) • e₀)
      (by rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀]; norm_num)).2
    dsimp only [f] at hup; rw [sub_zero, inner_neg_left, real_inner_smul_right, inner_e₀_self,
      norm_smul, norm_e₀] at hup; norm_num at hup
  exact ⟨f, 0, 0, -e₀, convexOn_univ_norm, hf_lip, hy, hp, by simpa using hnot, by simpa using hnot,
    devolder_of_approxFOO_lipschitz hf_lip zero_le_one (by norm_num) le_rfl zero_lt_one hy hp⟩

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing a ball-restricted `(δ, L)`-pair at a
boundary point `y ∈ closedBall 0 R` need not satisfy `IsApproxFirstOrderPair` without slack. -/
theorem approxFOO_of_devolder_counterexample_boundary :
    ∃ (f : Euc 2 → ℝ) (y : Euc 2) (fTil : ℝ) (gTil : Euc 2),
      ConvexOn ℝ Set.univ f ∧ y ∈ Metric.closedBall 0 1 ∧
      IsDevolderPairOn (Metric.closedBall 0 1) f 8 1 y (fTil, gTil) ∧
      ¬ IsApproxFirstOrderPair f 1 (max 8 (2 * 1 * Real.sqrt (2 * 8 * 1))) y (fTil, gTil) := by
  let f : Euc 2 → ℝ := fun _ ↦ 0
  refine ⟨f, e₀, 0, (5 : ℝ) • e₀, convexOn_const 0 convex_univ,
    by rw [Metric.mem_closedBall, dist_zero_right, norm_e₀], ?_, ?_⟩
  · rw [isDevolderPairOn_iff]; intro x hx
    have hx_norm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have habs : |⟪e₀, x⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm e₀ x).trans (by rw [norm_e₀, one_mul]; exact hx_norm)
    let u : ℝ := 1 - ⟪e₀, x⟫_ℝ
    have hu_nonneg : 0 ≤ u := by dsimp only [u]; linarith [(abs_le.mp habs).2]
    have hu_le_two : u ≤ 2 := by dsimp only [u]; linarith [(abs_le.mp habs).1]
    have hu_le_norm : u ≤ ‖x - e₀‖ :=
      calc u ≤ |⟪e₀, e₀ - x⟫_ℝ| := by rw [inner_sub_right, inner_e₀_self]; exact le_abs_self u
        _ ≤ ‖e₀‖ * ‖e₀ - x‖ := abs_real_inner_le_norm e₀ (e₀ - x)
        _ = ‖x - e₀‖ := by rw [norm_e₀, one_mul, norm_sub_rev]
    have hu_sq : u ^ 2 ≤ ‖x - e₀‖ ^ 2 := pow_le_pow_left₀ hu_nonneg hu_le_norm 2
    have hinner : ⟪(5 : ℝ) • e₀, x - e₀⟫_ℝ = -5 * u := by
      rw [real_inner_smul_left, inner_sub_right, inner_e₀_self]; dsimp only [u]; ring
    dsimp only [f]; rw [hinner]; exact ⟨by linarith, by nlinarith⟩
  · intro hap; obtain ⟨_, g, hg_sub, hgnorm⟩ := isApproxFirstOrderPair_iff.mp hap
    have hstep := Optimization.mem_hilbertSubdiff_iff.mp hg_sub (e₀ + g)
    dsimp only [f] at hstep; rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, zero_add] at hstep
    obtain rfl : g = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg g])
    rw [sub_zero, norm_smul, norm_e₀, show (2 : ℝ) * 8 * 1 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hgnorm; norm_num at hgnorm

/-! ### 4. Projected Subgradient Transfer Corollary and Two-Dimensional Witnesses -/

private def projSubgradIter (d : ℕ) (R h₀ : ℝ) (gs : ℕ → Euc d) : ℕ → Euc d
  | 0 => 0
  | k + 1 => Optimization.projSubgradStep (Metric.closedBall (0 : Euc d) R) h₀ (gs k)
      (projSubgradIter d R h₀ gs k)

private lemma projSubgradIter_congr {d : ℕ} {R h₀ : ℝ} {gs₁ gs₂ : ℕ → Euc d} :
    ∀ m : ℕ, (∀ i < m, gs₁ i = gs₂ i) →
      projSubgradIter d R h₀ gs₁ m = projSubgradIter d R h₀ gs₂ m
  | 0, _ => rfl
  | k + 1, h => by
    dsimp only [projSubgradIter]
    rw [h k (Nat.lt_succ_self k), projSubgradIter_congr k fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

private lemma projSubgradIter_mem_closedBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (h₀ : ℝ)
    (gs : ℕ → Euc d) : ∀ m : ℕ, projSubgradIter d R h₀ gs m ∈ Metric.closedBall (0 : Euc d) R
  | 0 => Metric.mem_closedBall_self hR
  | k + 1 => Optimization.projSubgradStep_mem ⟨0, Metric.mem_closedBall_self hR⟩
      Metric.isClosed_closedBall (convex_closedBall 0 R) h₀ (gs k) (projSubgradIter d R h₀ gs k)

/-- Constant-step-size `(N + 1)`-query projected subgradient black-box algorithm on
`closedBall (0 : Euc d) R` initialized at `0` with step size `R / (M' * √(N + 1))`. -/
def projSubgradAlg (d N : ℕ) (R M' : ℝ) : FirstOrderAlg d (N + 1) where
  nextQuery t hist :=
    let h₀ := R / (M' * Real.sqrt ((N : ℝ) + 1))
    projSubgradIter d R h₀ (fun i ↦ if hi : i < t.val then (hist ⟨i, hi⟩).2 else 0) t.val
  output pairs :=
    let h₀ := R / (M' * Real.sqrt ((N : ℝ) + 1))
    let gs : ℕ → Euc d := fun i ↦ if hi : i < N + 1 then (pairs ⟨i, hi⟩).2 else 0
    Optimization.ergodicSubgradAvg N (fun _ ↦ h₀) (fun k ↦ projSubgradIter d R h₀ gs (k - 1))

/-- Every query point issued by `projSubgradAlg d N R M'` (`0 ≤ R`) lies in `closedBall 0 R`. -/
theorem queriesInBall_projSubgradAlg (d N : ℕ) {R : ℝ} (hR : 0 ≤ R) (M' : ℝ) :
    QueriesInBall R (projSubgradAlg d N R M') := by
  rw [queriesInBall_iff]; intro _ t; exact projSubgradIter_mem_closedBall hR _ _ t.val

/-- Exact `O(M' * R / √(N + 1))` convergence guarantee of `projSubgradAlg d N R M'` over
`InClassF0 (closedBall 0 R) M' R` for `0 < R` and `0 < M'`. -/
theorem hasExactGuaranteeF0_projSubgradAlg (d N : ℕ) {R M' : ℝ} (hR : 0 < R) (hM' : 0 < M') :
    HasExactGuaranteeF0 (Metric.closedBall (0 : Euc d) R) M' R
      (M' * R / Real.sqrt ((N : ℝ) + 1)) (projSubgradAlg d N R M') := by
  rw [hasExactGuaranteeF0_iff]; intro F hF oracle horacle
  obtain ⟨hF_conv, hF_lip, xStar, ⟨hxStar_ball, _⟩, hmin⟩ := inClassF0_iff.mp hF
  let alg := projSubgradAlg d N R M'
  let X : Set (Euc d) := Metric.closedBall 0 R
  let h₀ : ℝ := R / (M' * Real.sqrt ((N : ℝ) + 1))
  let pairs := alg.responsesWithOracle oracle
  let gs : ℕ → Euc d := fun i ↦ if hi : i < N + 1 then (pairs ⟨i, hi⟩).2 else 0
  let iter : ℕ → Euc d := projSubgradIter d R h₀ gs
  have hq_eq : ∀ t : Fin (N + 1), alg.queriesWithOracle oracle t = iter t.val := fun t ↦ by
    rw [FirstOrderAlg.queriesWithOracle_apply]; refine projSubgradIter_congr t.val fun i hi ↦ ?_
    have hiN : i < N + 1 := Nat.lt_trans hi t.isLt; simp only [gs, hi, hiN, ↓reduceDIte]; rfl
  have hg_sub_iter : ∀ m < N + 1, gs m ∈ Optimization.hilbertSubdiff F (iter m) := fun m hm ↦ by
    have hp := alg.responsesWithOracle_apply oracle ⟨m, hm⟩
    have hex := isExactFirstOrderPair_iff.mp (horacle (alg.queriesWithOracle oracle ⟨m, hm⟩))
    rw [hq_eq ⟨m, hm⟩] at hp hex
    dsimp only [gs, pairs]; rw [dite_eq_left_of_eq_true (eq_true hm), hp]; exact hex.2
  have htraj : Optimization.IsProjSubgradTraj X F N (fun _ ↦ h₀)
      (fun k ↦ iter (k - 1)) (fun k ↦ gs (k - 1)) := by
    rw [Optimization.isProjSubgradTraj_iff]
    refine ⟨Metric.mem_closedBall_self hR.le, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk_mem := Finset.mem_Icc.mp hk; exact hg_sub_iter (k - 1) (by omega)
    · have hk_mem := Finset.mem_Icc.mp hk
      rw [Nat.add_sub_cancel, ← show k - 1 + 1 = k by omega]; rfl
  have hh0_pos : 0 < h₀ := div_pos hR (mul_pos hM' (Real.sqrt_pos.mpr (by positivity)))
  have hsum_pos : 0 < ∑ _k ∈ Finset.Icc 1 (N + 1), h₀ := by
    rw [Finset.sum_const, nsmul_eq_mul,
      show ((Finset.Icc 1 (N + 1)).card : ℝ) = (N : ℝ) + 1 by rw [Nat.card_Icc]; push_cast; ring]
    positivity
  have hxBar_mem : alg.runWithOracle oracle ∈ X :=
    Optimization.ergodicSubgradAvg_mem (convex_closedBall 0 R) (fun _ _ ↦ hh0_pos.le) hsum_pos
      fun k _ ↦ projSubgradIter_mem_closedBall hR.le h₀ gs (k - 1)
  have hsub_F : Optimization.IsSubdifferentiableOn X F :=
    Optimization.isSubdifferentiableOn_iff.mpr fun x _ ↦
      nonempty_hilbertSubdiff_of_convexOn hF_conv x
  have hb_F : Optimization.HasBoundedSubgradOn X F M' :=
    Optimization.hasBoundedSubgradOn_iff.mpr fun _ _ _ hg ↦
      norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hF_lip hM'.le hg
  have hx1_dist : ‖iter (1 - 1) - xStar‖ ≤ R := by
    simpa only [Nat.sub_self, iter, projSubgradIter, zero_sub, norm_neg, Metric.mem_closedBall,
      dist_zero_right] using hxStar_ball
  have hrate := Optimization.ergodicSubgradAvg_sub_le_div_sqrt Metric.isClosed_closedBall
    (convex_closedBall 0 R) hsub_F hb_F hxStar_ball htraj hM' hR hx1_dist (fun _ _ ↦ rfl)
  refine ⟨hxBar_mem, ?_⟩
  change F (Optimization.ergodicSubgradAvg N (fun _ ↦ h₀) (fun k ↦ iter (k - 1))) ≤ _
  linarith [optVal_eq_of_isMinOn hxStar_ball hmin]

/-- Black-box nonsmooth transfer corollary for projected subgradient descent under an
`η`-approximate first-order oracle on `closedBall 0 R`. -/
theorem thm_main_projected_subgradient {d N : ℕ} {f : Euc d → ℝ} {R M η : ℝ}
    {oracle : Euc d → FirstOrderPair d} (hR : 0 < R) (hM : 0 < M) (hη : 0 ≤ η)
    (hf : InClassF0 (Metric.closedBall (0 : Euc d) R) M R f)
    (horacle : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    let M' := M + η / (2 * R)
    let xBar := (approxToExactAlg (projSubgradAlg d N R M')).runWithOracle oracle
    xBar ∈ Metric.closedBall 0 R ∧
      f xBar ≤ optVal (Metric.closedBall 0 R) f +
        M' * R / Real.sqrt ((N : ℝ) + 1) + 4 * η * ((N : ℝ) + 1) := by
  have hM' : 0 < M + η / (2 * R) := by linarith [div_nonneg hη (mul_nonneg zero_le_two hR.le)]
  have hres := thm_main Metric.isClosed_closedBall Subset.rfl hR hM.le hη
    (queriesInBall_projSubgradAlg d N hR.le (M + η / (2 * R)))
    (hasExactGuaranteeF0_projSubgradAlg d N hR hM') hf horacle
  dsimp only at hres ⊢; refine ⟨hres.1, ?_⟩; push_cast at hres ⊢; exact hres.2

/-- Concrete two-dimensional intended-domain non-vacuity witness for `thm_main` and
`thm_main_projected_subgradient` (`d = 2, N = 3, R = 2, M = 3, η = 1 / 10`). -/
theorem thm_main_intended_domain_witness_d2 :
    ∃ (f : Euc 2 → ℝ) (oracle : Euc 2 → FirstOrderPair 2),
      InClassF0 (Metric.closedBall (0 : Euc 2) 2) 3 2 f ∧
      f 0 ≠ optVal (Metric.closedBall 0 2) f ∧
      IsApproxFirstOrderOracle f 2 (1 / 10) oracle ∧ ¬ IsExactFirstOrderOracle f oracle ∧
      let M' := (3 : ℝ) + (1 / 10) / (2 * 2)
      let xBar := (approxToExactAlg (projSubgradAlg 2 3 2 M')).runWithOracle oracle
      xBar ∈ Metric.closedBall 0 2 ∧
        f xBar ≤ optVal (Metric.closedBall 0 2) f +
          M' * 2 / Real.sqrt (3 + 1) + 4 * (1 / 10) * (3 + 1) := by
  let xStar : Euc 2 := (1 / 2 : ℝ) • e₀
  let f : Euc 2 → ℝ := hingeFun 3 (-e₀) (-1 / 2)
  let oracle := hingePerturbOracle 3 (-e₀) (-1 / 2) (1 / 20) ((1 / 40 : ℝ) • e₁)
  have hxStar_ball : xStar ∈ Metric.closedBall (0 : Euc 2) 2 := by
    dsimp only [xStar]; rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e₀]; norm_num
  have hx_le : ⟪-e₀, xStar⟫_ℝ ≤ -1 / 2 := by
    dsimp only [xStar]; rw [inner_neg_left, real_inner_smul_right, inner_e₀_self]; norm_num
  obtain ⟨hf_class, hopt⟩ := inClassF0_hingeFun (X := Metric.closedBall (0 : Euc 2) 2) (M := 3)
    (R := 2) (c := -1 / 2) (v := -e₀) (xStar := xStar) (by norm_num) (by rw [norm_neg, norm_e₀])
    hxStar_ball hxStar_ball hx_le
  have hf0_ne : f 0 ≠ optVal (Metric.closedBall 0 2) f := by
    rw [hopt]; dsimp only [f]
    rw [hingeFun_eq_of_ge 3 (by rw [inner_zero_right]; norm_num), inner_zero_right]; norm_num
  obtain ⟨horacle, hnot_exact⟩ := hingePerturbOracle_spec 3 2 (1 / 10) (-1 / 2) (1 / 20) (-e₀)
    ((1 / 40 : ℝ) • e₁) (by norm_num) (by norm_num) (by norm_num)
    (by rw [norm_smul, norm_e₁]; norm_num)
  have htrans := thm_main_projected_subgradient (N := 3) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) ≤ 1 / 10) hf_class
    (horacle.isApproxFirstOrderOracleOn _)
  have h2 := htrans.2; rw [hopt] at h2
  exact ⟨f, oracle, hf_class, hf0_ne, horacle, hnot_exact, htrans.1,
    by rw [hopt]; exact h2.trans_eq (by norm_num)⟩

private def twoQueryConstrAlg (q₁ : Euc 2) : ConstrainedFirstOrderAlg 2 2 where
  nextQuery | ⟨0, _⟩, _ => 0 | _, _ => q₁
  output pairs := @ite _ ((pairs 1).2.1 = .feasible ∧ (pairs 1).1.1 ≤ (pairs 0).1.1)
    (Classical.propDecidable _) q₁ 0

private lemma twoQueryConstrAlg_spec {Z : Set (Euc 2)} {q₁ : Euc 2} {M' ρ' : ℝ}
    (hq₁_norm : ‖q₁‖ ≤ 1) (h0_Z : (0 : Euc 2) ∈ Z) (hq₁_Z : q₁ ∈ Z) (hM' : 0 < M')
    (hρ' : 1 / 2 ≤ ρ') :
    ConstrainedQueriesInBall 1 (twoQueryConstrAlg q₁) ∧
      HasExactGuaranteeIDeepFeas Z M' 1 ρ' M' (twoQueryConstrAlg q₁) := by
  classical
  let xs₀ : Fin 2 → Euc 2 | ⟨0, _⟩ => 0 | _ => q₁
  refine ⟨constrainedQueriesInBall_iff.mpr fun _ t ↦ ?_, hasExactGuaranteeIDeepFeas_iff.mpr ?_⟩
  · fin_cases t
    · exact Metric.mem_closedBall_self zero_le_one
    · change q₁ ∈ Metric.closedBall 0 1; rwa [Metric.mem_closedBall, dist_zero_right]
  · intro F K hFK_deep foOrc hFO sepOrc hSep
    obtain ⟨hFK, ⟨y₀, hy₀_deep, _⟩, hbdd_KZ⟩ := inClassIDeepFeas_iff.mp hFK_deep
    obtain ⟨_, hF_lip, _, _, hK_ball, _⟩ := inClassI_iff.mp hFK
    have hy₀_norm : ‖y₀‖ ≤ 1 - ρ' := norm_center_le_sub_of_closedBall_subset (by linarith) hK_ball
      (mem_deepInterior_iff.mp hy₀_deep).2
    have h0KZ : (0 : Euc 2) ∈ K ∩ Z := ⟨(mem_deepInterior_iff.mp hy₀_deep).2
      (by rw [Metric.mem_closedBall, dist_zero_left]; linarith), h0_Z⟩
    have hF0_bound : F 0 ≤ optVal (K ∩ Z) F + M' := by
      have hle_opt : F 0 - M' ≤ optVal (K ∩ Z) F :=
        (le_optVal_iff ⟨0, h0KZ⟩ hbdd_KZ).mpr fun z hz ↦ by
          have hlip := (le_abs_self _).trans ((isMLipschitz_iff.mp hF_lip) 0 z)
          have hz_norm : ‖(0 : Euc 2) - z‖ ≤ 1 := by
            simpa only [zero_sub, norm_neg, Metric.mem_closedBall, dist_zero_right] using
              hK_ball hz.1
          linarith [mul_le_mul_of_nonneg_left hz_norm hM'.le]
      linarith
    have hrun := (twoQueryConstrAlg q₁).runWithOracles_eq_output_of_forall foOrc sepOrc
      (fun t ↦ (foOrc (xs₀ t), sepOrc (xs₀ t))) (fun t ↦ by fin_cases t <;> rfl)
    have hv0 : (foOrc (xs₀ 0)).1 = F 0 := (isExactFirstOrderPair_iff.mp (hFO 0)).1
    have hv1 : (foOrc (xs₀ 1)).1 = F q₁ := (isExactFirstOrderPair_iff.mp (hFO q₁)).1
    rw [hrun]; dsimp only [twoQueryConstrAlg]; rw [hv0, hv1]; split_ifs with hcond
    · exact ⟨⟨(hSep q₁).feasible_iff.mp hcond.1, hq₁_Z⟩, by linarith [hcond.2]⟩
    · exact ⟨h0KZ, hF0_bound⟩

private def witnessCenter : Euc 2 := (1 / 10 : ℝ) • e₁
private def witnessSet : Set (Euc 2) := Metric.closedBall witnessCenter (4 / 5)
private def witnessObj : Euc 2 → ℝ := hingeFun 2 (-e₁) (-1 / 10)
private def witnessFO : Euc 2 → FirstOrderPair 2 :=
  hingePerturbOracle 2 (-e₁) (-1 / 10) (1 / 20) ((1 / 20 : ℝ) • e₀)
private def witnessSep : Euc 2 → SepResponse 2 := ballSep witnessCenter (4 / 5) (by norm_num)

private lemma witnessInstance_spec {Z : Set (Euc 2)} (hc_Z : witnessCenter ∈ Z) :
    InClassIStar Z 2 1 (4 / 5) witnessObj witnessSet ∧
      optVal (witnessSet ∩ Z) witnessObj = 0 ∧ witnessObj 0 ≠ optVal (witnessSet ∩ Z) witnessObj ∧
      IsApproxFirstOrderOracle witnessObj 1 (1 / 10) witnessFO ∧
      ¬ IsExactFirstOrderOracle witnessObj witnessFO ∧
      IsApproxSepOracle witnessSet 1 (1 / 5) witnessSep := by
  obtain ⟨hstar, hopt⟩ := inClassIStar_ball_hinge (Z := Z) (M := 2) (R := 1) (ρ := 4 / 5)
    (r := 4 / 5) (c := -1 / 10) (c₀ := witnessCenter) (v := -e₁) (xStar := witnessCenter)
    (by norm_num) (by rw [norm_neg, norm_e₁])
    (closedBall_subset_zero witnessCenter
      (by dsimp only [witnessCenter]; rw [norm_smul, norm_e₁]; norm_num))
    Subset.rfl (mem_deepInterior_iff.mpr ⟨Metric.mem_closedBall_self (by norm_num), Subset.rfl⟩)
    hc_Z (by dsimp only [witnessCenter]; rw [inner_neg_left, real_inner_smul_right,
      inner_e₁_self]; norm_num)
  have hf0_ne : witnessObj 0 ≠ optVal (witnessSet ∩ Z) witnessObj := by
    dsimp only [witnessSet, witnessObj] at hopt ⊢; rw [hopt]
    rw [hingeFun_eq_of_ge 2 (by rw [inner_zero_right]; norm_num), inner_zero_right]; norm_num
  obtain ⟨hFO, hnot_ex⟩ := hingePerturbOracle_spec 2 1 (1 / 10) (-1 / 10) (1 / 20) (-e₁)
    ((1 / 20 : ℝ) • e₀) (by norm_num) (by norm_num) (by norm_num)
    (by rw [norm_smul, norm_e₀]; norm_num)
  exact ⟨hstar, hopt, hf0_ne, hFO, hnot_ex,
    isApproxSepOracle_ballSep witnessCenter (by norm_num) zero_le_one (by norm_num)⟩

/-- Concrete two-dimensional intended-domain non-vacuity witness for `thm_approxSep` and
`approxToExactConstrAlg_guarantee_I` (`d = 2, T = 2, R = 1, ρ = 4 / 5, M = 2, ηf = 1 / 10`). -/
theorem thm_approxSep_intended_domain_witness_d2 :
    let M' : ℝ := 2 + (1 / 10) / (2 * 1)
    let ρ' : ℝ := 4 / 5 - 1 / 5
    ∃ (alg : ConstrainedFirstOrderAlg 2 2) (f : Euc 2 → ℝ) (C : Set (Euc 2))
      (approxFO : Euc 2 → FirstOrderPair 2) (approxSep : Euc 2 → SepResponse 2),
      ConstrainedQueriesInBall 1 alg ∧ HasExactGuaranteeI M' 1 ρ' M' alg ∧
      InClassI 2 1 (4 / 5) f C ∧ f 0 ≠ optVal C f ∧
      IsApproxFirstOrderOracle f 1 (1 / 10) approxFO ∧ ¬ IsExactFirstOrderOracle f approxFO ∧
      IsApproxSepOracle C 1 (1 / 5) approxSep ∧
      (approxToExactConstrAlg alg).runWithOracles approxFO approxSep ∈ C ∧
      f ((approxToExactConstrAlg alg).runWithOracles approxFO approxSep) ≤
        optVal C f + M' + 4 * (1 / 10) * 2 + 2 * (1 / 5) * 2 * 1 / (4 / 5) := by
  let M' : ℝ := 2 + (1 / 10) / (2 * 1)
  let ρ' : ℝ := 4 / 5 - 1 / 5
  let alg := twoQueryConstrAlg ((1 / 2 : ℝ) • e₁)
  obtain ⟨hq, halg_univ⟩ := twoQueryConstrAlg_spec (Z := Set.univ) (q₁ := (1 / 2 : ℝ) • e₁)
    (M' := M') (ρ' := ρ') (by rw [norm_smul, norm_e₁]; norm_num) (mem_univ _) (mem_univ _)
    (by norm_num [M']) (by norm_num [ρ'])
  have halg : HasExactGuaranteeI M' 1 ρ' M' alg := by
    rw [hasExactGuaranteeI_iff]; intro F K hFK foOrc hFO sepOrc hSep
    obtain ⟨cK, hcK_ball⟩ := (inClassI_iff.mp hFK).2.2.2.2.2
    have hdeep : InClassIDeepFeas Set.univ M' 1 ρ' F K := inClassIDeepFeas_iff.mpr
      ⟨hFK, ⟨cK, mem_deepInterior_iff.mpr
        ⟨hcK_ball (Metric.mem_closedBall_self (by norm_num [ρ'])), hcK_ball⟩, mem_univ _⟩,
        hFK.bddBelow_image_inter _⟩
    have hres := hasExactGuaranteeIDeepFeas_iff.mp halg_univ F K hdeep foOrc hFO sepOrc hSep
    rw [Set.inter_univ] at hres; exact hres
  obtain ⟨hstar, hopt_u, hf0_ne_u, hFO, hnot_ex, hSep⟩ := witnessInstance_spec (mem_univ _)
  rw [Set.inter_univ] at hopt_u hf0_ne_u
  have hfC : InClassI 2 1 (4 / 5) witnessObj witnessSet := (inClassIStar_iff.mp hstar).1
  have hguar := approxToExactConstrAlg_guarantee_I zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) hq halg hfC (hFO.isApproxFirstOrderOracleOn _)
    hSep
  have h2 := hguar.2; rw [hopt_u] at h2
  exact ⟨alg, witnessObj, witnessSet, witnessFO, witnessSep, hq, halg, hfC, hf0_ne_u, hFO,
    hnot_ex, hSep, hguar.1, by rw [hopt_u]; exact h2.trans_eq (by norm_num)⟩

/-- Concrete two-dimensional mixed-integer intended-domain non-vacuity witness for
`thm_approxSep_general_deepFeas` on closed non-convex `Z = {x : Euc 2 | ∃ k : ℤ, ⟪e₀, x⟫_ℝ = k}`. -/
theorem thm_approxSep_general_intended_domain_witness_d2 :
    let M' : ℝ := 2 + (1 / 10) / (2 * 1)
    let ρ' : ℝ := 4 / 5 - 1 / 5
    ∃ (Z : Set (Euc 2)) (alg : ConstrainedFirstOrderAlg 2 2) (f : Euc 2 → ℝ) (C : Set (Euc 2))
      (approxFO : Euc 2 → FirstOrderPair 2) (approxSep : Euc 2 → SepResponse 2),
      IsClosed Z ∧ ¬ Convex ℝ Z ∧
      ConstrainedQueriesInBall 1 alg ∧ HasExactGuaranteeIDeepFeas Z M' 1 ρ' M' alg ∧
      InClassIStar Z 2 1 (4 / 5) f C ∧ f 0 ≠ optVal (C ∩ Z) f ∧
      IsApproxFirstOrderOracle f 1 (1 / 10) approxFO ∧ ¬ IsExactFirstOrderOracle f approxFO ∧
      IsApproxSepOracle C 1 (1 / 5) approxSep ∧
      (approxToExactConstrAlg alg).runWithOracles approxFO approxSep ∈ C ∩ Z ∧
      f ((approxToExactConstrAlg alg).runWithOracles approxFO approxSep) ≤
        optVal (C ∩ Z) f + M' + 4 * (1 / 10) * 2 := by
  let M' : ℝ := 2 + (1 / 10) / (2 * 1)
  let ρ' : ℝ := 4 / 5 - 1 / 5
  let Z : Set (Euc 2) := {x : Euc 2 | ∃ k : ℤ, ⟪e₀, x⟫_ℝ = (k : ℝ)}
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hnot
    let r : ℝ := ⟪e₀, x⟫_ℝ
    let m : ℤ := ⌊r⌋
    have hm_lt : (m : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) fun heq ↦ hnot ⟨m, heq.symm⟩
    have hr_lt : r < (m : ℝ) + 1 := Int.lt_floor_add_one r
    let ε : ℝ := min (r - ↑m) (↑m + 1 - r)
    have hε1 : ε ≤ r - ↑m := min_le_left _ _
    have hε2 : ε ≤ ↑m + 1 - r := min_le_right _ _
    refine ⟨ε, lt_min (by linarith) (by linarith), fun y hy ⟨k, hk⟩ ↦ ?_⟩
    have hdiff : |(k : ℝ) - r| < ε :=
      calc |(k : ℝ) - r| = |⟪e₀, y - x⟫_ℝ| := by rw [inner_sub_right, hk]
        _ ≤ ‖e₀‖ * ‖y - x‖ := abs_real_inner_le_norm e₀ (y - x)
        _ = dist y x := by rw [norm_e₀, one_mul, dist_eq_norm]
        _ < ε := Metric.mem_ball.mp hy
    have hk1 : (m : ℝ) < (k : ℝ) := by linarith [(abs_lt.mp hdiff).1, hε1]
    have hk2 : (k : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.mp hdiff).2, hε2]
    have h1 := Int.cast_lt.mp hk1
    have h2 := Int.cast_lt.mp hk2
    omega
  have h0_Z : (0 : Euc 2) ∈ Z := ⟨0, by simp⟩
  have he₀_Z : e₀ ∈ Z := ⟨1, by rw [inner_e₀_self]; norm_num⟩
  have hZ_not_conv : ¬ Convex ℝ Z := fun hcv ↦ by
    rcases hcv h0_Z he₀_Z (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) with ⟨k, hk⟩
    rw [smul_zero, zero_add, real_inner_smul_right, inner_e₀_self, mul_one] at hk
    have hk2 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk2' := Int.cast_injective hk2
    omega
  let q₁ : Euc 2 := (1 / 2 : ℝ) • e₁
  have hq₁_Z : q₁ ∈ Z := ⟨0, by dsimp only [q₁]; rw [real_inner_smul_right, inner_e₀_e₁]; simp⟩
  obtain ⟨hq, halg⟩ := twoQueryConstrAlg_spec (Z := Z) (q₁ := q₁) (M' := M') (ρ' := ρ')
    (by dsimp only [q₁]; rw [norm_smul, norm_e₁]; norm_num) h0_Z hq₁_Z (by norm_num [M'])
    (by norm_num [ρ'])
  have hcC_Z : witnessCenter ∈ Z :=
    ⟨0, by dsimp only [witnessCenter]; rw [real_inner_smul_right, inner_e₀_e₁]; simp⟩
  obtain ⟨hstar, hopt, hf0_ne, hFO, hnot_ex, hSep⟩ := witnessInstance_spec hcC_Z
  have hguar := approxToExactConstrAlg_guarantee_IDeepFeas zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) hq halg
    hstar (hFO.isApproxFirstOrderOracleOn _) hSep
  have h2 := hguar.2; rw [hopt] at h2
  exact ⟨Z, twoQueryConstrAlg q₁, witnessObj, witnessSet, witnessFO, witnessSep, hZ_closed,
    hZ_not_conv, hq, halg, hstar, hf0_ne, hFO, hnot_ex, hSep, hguar.1,
    by rw [hopt]; exact h2.trans_eq (by norm_num)⟩

end Papers.arxiv_2406_00576
end
