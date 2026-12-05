module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Lin, Daniel Zhuoyu Long, Viet Anh
   Nguyen, Jin Qi, "Asymptotically Optimal Distributionally Robust Solutions through Forecasting
   and Operations Decentralization", arXiv:2412.17257, https://arxiv.org/abs/2412.17257.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17257.MomentSetup
public import PaperLib.Optimization.Conic.SecondOrderCone

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Bernoulli

/-!
# Second-Order Cone Reformulation, TLDR-DRO Comparison, and Applications (`arXiv:2412.17257`)

This module formalizes Section 6.1 and Appendix B of `arXiv:2412.17257`, all proved under
standard Lean axioms:

* **Proposition 6 (`prop:wc-dual`, Eq. `eq:risk-reformulation`)**: optimality of the identity
  slope matrix `U = 1` under `H = 1` (`tldr_identity_optimal_of_H_eq_one`,
  `tldrBarVal_eq_sInf_identity_of_H_eq_one`), the exact second-order cone programming (SOCP)
  reformulation of the worst-case expected TLDR loss on
  `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` (`wc_expected_loss_eq_sInf_socp`), and
  the non-attainment counterexample showing why the dual `\min` must be `\inf` when `σ = 0` and
  `μ = v > 0`, `p > 0` (`socp_dual_not_attained_counterexample`).
* **TLDR-DRO comparison and worst-case ratio (`sec:asym-exp`, Eq. `eq:tldr-dro`)**:
  `tldrDroFeasible`, `tldrDroVal`, `IsTldrDroMin`, `tldrDroVal_le_tldrCost`, `worstCaseRatio`,
  and `worstCaseRatio_le_one`.
* **Appendix B.1 (`sec:ato`)**: assemble-to-order block matrix `atoBlockMatrix`, verification of
  Assumption 3(i) (`hasUniqueNonzeroPerCol_atoBlockMatrix`), and explicit TLDR slope matrix
  construction (`exists_tldrMatrix_of_atoBlockMatrix`).
* **Appendix B.2 (`appendix:inventory`)**: two-echelon single-warehouse inventory topology matrix
  `inventoryTopologyMatrix`, nonnegativity, and `hasUniqueNonzeroPerCol_one` for `H = 1`.
* **Non-vacuity witnesses**: concrete non-degenerate instantiations for the SOCP reformulation,
  ATO block matrix, and inventory TLDR-DRO comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2412_17257

/-! ### Proposition 6, Part 1: Optimality of `U = 1` when `H = 1` (`prop:wc-dual`) -/

private lemma one_matrix_nonneg {N : ℕ} (j k : Fin N) :
    0 ≤ (1 : Matrix (Fin N) (Fin N) ℝ) j k := by
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Matrix.one_apply_ne hjk]

private theorem tldrPolicy_identity_ge_of_H_eq_one {Nx N : ℕ}
    {A : Matrix (Fin Nx) (Fin N) ℝ} {x : Fin Nx → ℝ} {v : Fin N → ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ}
    (htldr : tldrFeasible A (1 : Matrix (Fin N) (Fin N) ℝ) x v U)
    {d : DemandVec N} (hd : d ∈ nonnegDemandSet N) (j : Fin N) :
    tldrPolicy v U d j ≤ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d j := by
  rw [tldrPolicy_apply, tldrPolicy_apply]
  refine min_le_min le_rfl ?_
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hUk : U j k ≤ (1 : Matrix (Fin N) (Fin N) ℝ) j k := by
    simpa only [Matrix.one_mul] using htldr.H_mul_U_le j k
  exact mul_le_mul_of_nonneg_right hUk ((mem_nonnegDemandSet_iff.mp hd) k)

/-- Proposition 6 (Part 1, `prop:wc-dual`): when `H = 1`, replacing any feasible TLDR slope matrix
`U` by the identity matrix `1` preserves TLDR feasibility and never increases the second-stage
risk. -/
theorem tldr_identity_optimal_of_H_eq_one {Nx N : ℕ}
    {A : Matrix (Fin Nx) (Fin N) ℝ} {x : Fin Nx → ℝ} {v : Fin N → ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {p : Fin N → ℝ} {ρ : RiskFamily N}
    {P : Measure (DemandVec N)}
    (htldr : tldrFeasible A (1 : Matrix (Fin N) (Fin N) ℝ) x v U)
    (hp : ∀ j, 0 ≤ p j) (hρ : RiskMeasureAssumption ρ)
    (hP : IsFiniteSecondMomentProb P) (hP_supp : P (nonnegDemandSet N)ᶜ = 0) :
    tldrFeasible A (1 : Matrix (Fin N) (Fin N) ℝ) x v (1 : Matrix (Fin N) (Fin N) ℝ) ∧
      ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)) ≤
        ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) := by
  have hfeas1 :
      tldrFeasible A (1 : Matrix (Fin N) (Fin N) ℝ) x v (1 : Matrix (Fin N) (Fin N) ℝ) :=
    ⟨htldr.v_nonneg, one_matrix_nonneg, htldr.mulVec_v_le, fun k k' ↦ by simp⟩
  refine ⟨hfeas1, ?_⟩
  have hae : (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)) ≤ᵐ[P]
      fun d ↦ -(p ⬝ᵥ tldrPolicy v U d) := by
    filter_upwards [ae_iff.mpr hP_supp] with d hd
    rw [neg_le_neg_iff, dotProduct, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (tldrPolicy_identity_ge_of_H_eq_one htldr hd j) (hp j)
  exact rho_mono_ae hρ hP
    (measurable_neg_dotProduct_tldrPolicy p v (1 : Matrix (Fin N) (Fin N) ℝ))
    (memLp_neg_dotProduct_tldrPolicy p v (1 : Matrix (Fin N) (Fin N) ℝ) hP)
    (measurable_neg_dotProduct_tldrPolicy p v U)
    (memLp_neg_dotProduct_tldrPolicy p v U hP) hae

private lemma bddBelow_tldrRiskImage_of_identity {N : ℕ}
    {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily N} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec N)} (hP : IsFiniteSecondMomentProb P)
    (hP_supp : P (nonnegDemandSet N)ᶜ = 0) (v : Fin N → ℝ) :
    ρ P (fun d ↦ -(p ⬝ᵥ d)) ≤
      ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hmeas_d : Measurable (fun d : DemandVec N ↦ -(p ⬝ᵥ d)) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (EuclideanSpace.proj j).continuous.measurable).neg
  have hlp_d : MemLp (fun d : DemandVec N ↦ -(p ⬝ᵥ d)) 2 P :=
    (memLp_finsetSum Finset.univ fun j _ ↦ (hP.memLp_coord j).const_mul (p j)).neg
  have hae : (fun d : DemandVec N ↦ -(p ⬝ᵥ d)) ≤ᵐ[P]
      fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d) := by
    filter_upwards [ae_iff.mpr hP_supp] with d _
    rw [neg_le_neg_iff, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
    simpa only [tldrPolicy_apply, Matrix.one_mulVec] using min_le_right (v j) (d j)
  exact rho_mono_ae hρ hP hmeas_d hlp_d
    (measurable_neg_dotProduct_tldrPolicy p v (1 : Matrix (Fin N) (Fin N) ℝ))
    (memLp_neg_dotProduct_tldrPolicy p v (1 : Matrix (Fin N) (Fin N) ℝ) hP) hae

/-- Reduction of `tldrBarVal` under `H = 1` to the infimum over threshold vectors `v` with
`U = 1`. -/
theorem tldrBarVal_eq_sInf_identity_of_H_eq_one {Nx N : ℕ}
    (c : Fin Nx → ℝ) {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j)
    (A : Matrix (Fin Nx) (Fin N) ℝ) (ρ : RiskFamily N) (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec N)} (hP : IsFiniteSecondMomentProb P)
    (hP_supp : P (nonnegDemandSet N)ᶜ = 0)
    {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    tldrBarVal c p A (1 : Matrix (Fin N) (Fin N) ℝ) ρ P x =
      sInf ((fun v : Fin N → ℝ ↦
        c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d))) ''
          {v : Fin N → ℝ | (∀ j, 0 ≤ v j) ∧ ∀ i, (A *ᵥ v) i ≤ x i}) := by
  rw [tldrBarVal_def]
  set S₁ : Set ℝ :=
    (fun vU : (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ ↦
      c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))) ''
        tldrBarFeasible A (1 : Matrix (Fin N) (Fin N) ℝ) x
  set S₂ : Set ℝ :=
    (fun v : Fin N → ℝ ↦
      c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d))) ''
        {v : Fin N → ℝ | (∀ j, 0 ≤ v j) ∧ ∀ i, (A *ᵥ v) i ≤ x i}
  have hS₂_sub : S₂ ⊆ S₁ := by
    rintro _ ⟨v, ⟨hv0, hAv⟩, rfl⟩
    refine ⟨(v, (1 : Matrix (Fin N) (Fin N) ℝ)), ?_, rfl⟩
    exact ⟨hv0, one_matrix_nonneg, hAv, fun k k' ↦ by simp⟩
  have hS₂_ne : S₂.Nonempty := by
    refine ⟨c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy 0 (1 : Matrix (Fin N) (Fin N) ℝ) d)),
      ⟨0, ⟨fun _ ↦ le_rfl, fun i ↦ ?_⟩, rfl⟩⟩
    simpa only [Matrix.mulVec_zero, Pi.zero_apply] using hx i
  have hS₁_ge : ∀ r ∈ S₁, ∃ s ∈ S₂, s ≤ r := by
    rintro _ ⟨⟨v, U⟩, hvU, rfl⟩
    obtain ⟨_, hle⟩ := tldr_identity_optimal_of_H_eq_one hvU hp hρ hP hP_supp
    refine ⟨c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)),
      ⟨v, ⟨hvU.v_nonneg, hvU.mulVec_v_le⟩, rfl⟩, by linarith⟩
  have hbdd₂ : BddBelow S₂ := by
    refine ⟨c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ d)), ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact add_le_add le_rfl (bddBelow_tldrRiskImage_of_identity hp hρ hP hP_supp v)
  have hbdd₁ : BddBelow S₁ := by
    obtain ⟨B, hB⟩ := hbdd₂
    refine ⟨B, fun r hr ↦ ?_⟩
    obtain ⟨s, hs, hsr⟩ := hS₁_ge r hr
    exact (hB hs).trans hsr
  refine le_antisymm (le_csInf hS₂_ne fun s hs ↦ csInf_le hbdd₁ (hS₂_sub hs)) ?_
  refine le_csInf (hS₂_ne.mono hS₂_sub) fun r hr ↦ ?_
  obtain ⟨s, hs, hsr⟩ := hS₁_ge r hr
  exact (csInf_le hbdd₂ hs).trans hsr

/-! ### Proposition 6, Part 2: SOCP Reformulation (`eq:risk-reformulation`) -/

/-- Dual objective `∑ i, (μ i * lam i + (μ i ^ 2 + σ i ^ 2) * s i + r i)` in Proposition 6
(`eq:risk-reformulation`). -/
def socDualObj {N : ℕ} (μ σ lam s r : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (μ i * lam i + (μ i ^ 2 + σ i ^ 2) * s i + r i)

theorem socDualObj_def {N : ℕ} (μ σ lam s r : Fin N → ℝ) :
    socDualObj μ σ lam s r = ∑ i : Fin N, (μ i * lam i + (μ i ^ 2 + σ i ^ 2) * s i + r i) :=
  rfl

/-- Dual feasibility predicate for the second-order cone program in Proposition 6
(`eq:risk-reformulation`). -/
def IsSocDualFeasible {N : ℕ} (p v lam s r q₁ q₂ : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ q₁ i) ∧ (∀ i, 0 ≤ q₂ i) ∧
    (∀ i, WithLp.toLp 2 (s i + r i + p i * v i,
        WithLp.toLp 2 ![q₁ i - lam i, s i - r i - p i * v i]) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, WithLp.toLp 2 (s i + r i,
        WithLp.toLp 2 ![q₂ i - lam i - p i, s i - r i]) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)))

theorem isSocDualFeasible_def {N : ℕ} (p v lam s r q₁ q₂ : Fin N → ℝ) :
    IsSocDualFeasible p v lam s r q₁ q₂ =
      ((∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ q₁ i) ∧ (∀ i, 0 ≤ q₂ i) ∧
        (∀ i, WithLp.toLp 2 (s i + r i + p i * v i,
            WithLp.toLp 2 ![q₁ i - lam i, s i - r i - p i * v i]) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (s i + r i,
            WithLp.toLp 2 ![q₂ i - lam i - p i, s i - r i]) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)))) := rfl

@[simp, grind =]
theorem isSocDualFeasible_iff {N : ℕ} {p v lam s r q₁ q₂ : Fin N → ℝ} :
    IsSocDualFeasible p v lam s r q₁ q₂ ↔
      (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ q₁ i) ∧ (∀ i, 0 ≤ q₂ i) ∧
        (∀ i, WithLp.toLp 2 (s i + r i + p i * v i,
            WithLp.toLp 2 ![q₁ i - lam i, s i - r i - p i * v i]) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, WithLp.toLp 2 (s i + r i,
            WithLp.toLp 2 ![q₂ i - lam i - p i, s i - r i]) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

namespace IsSocDualFeasible

variable {N : ℕ} {p v lam s r q₁ q₂ : Fin N → ℝ}

theorem s_nonneg (h : IsSocDualFeasible p v lam s r q₁ q₂) (i : Fin N) : 0 ≤ s i := h.1 i

theorem q₁_nonneg (h : IsSocDualFeasible p v lam s r q₁ q₂) (i : Fin N) : 0 ≤ q₁ i := h.2.1 i

theorem q₂_nonneg (h : IsSocDualFeasible p v lam s r q₁ q₂) (i : Fin N) : 0 ≤ q₂ i := h.2.2.1 i

theorem soc₁_mem (h : IsSocDualFeasible p v lam s r q₁ q₂) (i : Fin N) :
    WithLp.toLp 2 (s i + r i + p i * v i,
        WithLp.toLp 2 ![q₁ i - lam i, s i - r i - p i * v i]) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := h.2.2.2.1 i

theorem soc₂_mem (h : IsSocDualFeasible p v lam s r q₁ q₂) (i : Fin N) :
    WithLp.toLp 2 (s i + r i, WithLp.toLp 2 ![q₂ i - lam i - p i, s i - r i]) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := h.2.2.2.2 i

end IsSocDualFeasible

private lemma mem_secondOrderCone_fin2_iff {t z₁ z₂ : ℝ} :
    WithLp.toLp 2 (t, WithLp.toLp 2 ![z₁, z₂]) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ t ∧ z₁ ^ 2 + z₂ ^ 2 ≤ t ^ 2 := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst]
  have hsq : ‖(WithLp.toLp 2 ![z₁, z₂] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = z₁ ^ 2 + z₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  constructor
  · intro h
    refine ⟨(norm_nonneg _).trans h, ?_⟩
    rw [← hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · rintro ⟨ht, hle⟩
    rw [← hsq] at hle
    exact (sq_le_sq₀ (norm_nonneg _) ht).mp hle

private lemma soc_quad_iff {s c b q : ℝ} (hs : 0 ≤ s) :
    (0 ≤ s + c ∧ (q - b) ^ 2 ≤ 4 * s * c) ↔
      (∀ d : ℝ, 0 ≤ s * d ^ 2 + (b - q) * d + c) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [zero_add, zero_mul, mul_zero]
    constructor
    · rintro ⟨hc, hqb⟩ d
      have hq : q = b := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hqb (sq_nonneg _)))
      subst hq
      simpa using hc
    · intro h
      have hc : 0 ≤ c := by simpa using h 0
      have hbq : b - q = 0 := by
        by_contra hne
        have hneg := h (-(c + 1) / (b - q))
        have heq : (b - q) * (-(c + 1) / (b - q)) + c = -1 := by
          field_simp [hne]; ring
        linarith
      refine ⟨hc, ?_⟩
      have hqb : q - b = 0 := by linarith
      rw [hqb]
      norm_num
  · constructor
    · rintro ⟨_, hqb⟩ d
      have h4 : 0 ≤ 4 * s * (s * d ^ 2 + (b - q) * d + c) := by
        have hid : 4 * s * (s * d ^ 2 + (b - q) * d + c) =
            (2 * s * d + (b - q)) ^ 2 + (4 * s * c - (q - b) ^ 2) := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hqb)
      exact nonneg_of_mul_nonneg_right h4 (by positivity)
    · intro h
      have hmin := h ((q - b) / (2 * s))
      have h4 : 0 ≤ 4 * s * (s * ((q - b) / (2 * s)) ^ 2 + (b - q) * ((q - b) / (2 * s)) + c) :=
        mul_nonneg (by positivity) hmin
      have hid : 4 * s * (s * ((q - b) / (2 * s)) ^ 2 + (b - q) * ((q - b) / (2 * s)) + c) =
          4 * s * c - (q - b) ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [hid, sub_nonneg] at h4
      have hc : 0 ≤ c := by simpa using h 0
      exact ⟨by linarith, h4⟩

private def socPointFeasible (p₀ v₀ lam₀ s₀ r₀ q₁₀ q₂₀ : ℝ) : Prop :=
  0 ≤ s₀ ∧ 0 ≤ q₁₀ ∧ 0 ≤ q₂₀ ∧
    WithLp.toLp 2 (s₀ + r₀ + p₀ * v₀, WithLp.toLp 2 ![q₁₀ - lam₀, s₀ - r₀ - p₀ * v₀]) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
    WithLp.toLp 2 (s₀ + r₀, WithLp.toLp 2 ![q₂₀ - lam₀ - p₀, s₀ - r₀]) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))

private lemma socPointFeasible_iff_quad {p₀ v₀ lam₀ s₀ r₀ q₁₀ q₂₀ : ℝ} :
    socPointFeasible p₀ v₀ lam₀ s₀ r₀ q₁₀ q₂₀ ↔
      0 ≤ s₀ ∧ 0 ≤ q₁₀ ∧ 0 ≤ q₂₀ ∧
        (∀ d : ℝ, 0 ≤ s₀ * d ^ 2 + (lam₀ - q₁₀) * d + (r₀ + p₀ * v₀)) ∧
        (∀ d : ℝ, 0 ≤ s₀ * d ^ 2 + (lam₀ + p₀ - q₂₀) * d + r₀) := by
  simp only [socPointFeasible, mem_secondOrderCone_fin2_iff]
  constructor
  · rintro ⟨hs, hq₁, hq₂, ⟨ht₁, hle₁⟩, ⟨ht₂, hle₂⟩⟩
    refine ⟨hs, hq₁, hq₂, ?_, ?_⟩
    · refine (soc_quad_iff (s := s₀) (c := r₀ + p₀ * v₀) (b := lam₀) (q := q₁₀) hs).mp
        ⟨by linarith, by linarith⟩
    · refine (soc_quad_iff (s := s₀) (c := r₀) (b := lam₀ + p₀) (q := q₂₀) hs).mp
        ⟨by linarith, ?_⟩
      have heq : q₂₀ - (lam₀ + p₀) = q₂₀ - lam₀ - p₀ := by ring
      rw [heq]
      linarith
  · rintro ⟨hs, hq₁, hq₂, hquad₁, hquad₂⟩
    have h₁ := (soc_quad_iff (s := s₀) (c := r₀ + p₀ * v₀) (b := lam₀) (q := q₁₀) hs).mpr hquad₁
    have h₂ := (soc_quad_iff (s := s₀) (c := r₀) (b := lam₀ + p₀) (q := q₂₀) hs).mpr hquad₂
    refine ⟨hs, hq₁, hq₂, ⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩⟩
    have heq : q₂₀ - lam₀ - p₀ = q₂₀ - (lam₀ + p₀) := by ring
    rw [heq]
    linarith

private lemma socPointFeasible_imp_majorant {p₀ v₀ lam₀ s₀ r₀ q₁₀ q₂₀ : ℝ}
    (hfeas : socPointFeasible p₀ v₀ lam₀ s₀ r₀ q₁₀ q₂₀) {d : ℝ} (hd : 0 ≤ d) :
    -(p₀ * min v₀ d) ≤ lam₀ * d + s₀ * d ^ 2 + r₀ := by
  obtain ⟨_, hq₁, hq₂, hquad₁, hquad₂⟩ := socPointFeasible_iff_quad.mp hfeas
  have h1 : -(p₀ * v₀) ≤ lam₀ * d + s₀ * d ^ 2 + r₀ := by
    have := hquad₁ d
    have hq1d : 0 ≤ q₁₀ * d := mul_nonneg hq₁ hd
    linarith
  have h2 : -(p₀ * d) ≤ lam₀ * d + s₀ * d ^ 2 + r₀ := by
    have := hquad₂ d
    have hq2d : 0 ≤ q₂₀ * d := mul_nonneg hq₂ hd
    linarith
  rcases le_total v₀ d with hvd | hdv
  · rwa [min_eq_left hvd]
  · rwa [min_eq_right hdv]

private lemma integrable_sq_coord_of_mem {N : ℕ} {P : Measure (DemandVec N)}
    (hP : IsFiniteSecondMomentProb P) (i : Fin N) :
    Integrable (fun d : DemandVec N ↦ d i ^ 2) P :=
  hP.integrable_sq_coord i

/-- Weak duality for Proposition 6: every dual feasible point upper bounds the expected TLDR loss
under `H = 1` over the moment ambiguity set `𝒜(μ, σ)`. -/
theorem integral_neg_tldrPolicy_le_socDualObj {N : ℕ} {μ σ : DemandVec N}
    {p v lam s r q₁ q₂ : Fin N → ℝ}
    {P : Measure (DemandVec N)} (hP : P ∈ momentAmbiguitySet μ σ)
    (hfeas : IsSocDualFeasible p v lam s r q₁ q₂) :
    ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d) ∂P ≤
      socDualObj μ.ofLp σ.ofLp lam s r := by
  have hP2 := momentAmbiguitySet.isFiniteSecondMomentProb hP
  have : IsProbabilityMeasure P := hP2.isProbabilityMeasure
  let rhs : DemandVec N → ℝ := fun d ↦ ∑ i : Fin N, (lam i * d i + s i * d i ^ 2 + r i)
  have hrhs_int_i : ∀ i : Fin N,
      Integrable (fun d : DemandVec N ↦ lam i * d i + s i * d i ^ 2 + r i) P := fun i ↦
    (((hP2.integrable_coord i).const_mul (lam i)).add
      ((integrable_sq_coord_of_mem hP2 i).const_mul (s i))).add (integrable_const (r i))
  have hrhs_int : Integrable rhs P := integrable_finsetSum Finset.univ fun i _ ↦ hrhs_int_i i
  have hlhs_int :
      Integrable (fun d : DemandVec N ↦
        -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)) P :=
    (memLp_neg_dotProduct_tldrPolicy p v (1 : Matrix (Fin N) (Fin N) ℝ) hP2).integrable one_le_two
  have hae : (fun d : DemandVec N ↦
      -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)) ≤ᵐ[P] rhs := by
    filter_upwards [momentAmbiguitySet.ae_mem_nonnegDemandSet hP] with d hd
    have hpt : ∀ i : Fin N,
        -(p i * tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d i) ≤
          lam i * d i + s i * d i ^ 2 + r i := fun i ↦ by
      have hsoc_i : socPointFeasible (p i) (v i) (lam i) (s i) (r i) (q₁ i) (q₂ i) :=
        ⟨hfeas.s_nonneg i, hfeas.q₁_nonneg i, hfeas.q₂_nonneg i,
          hfeas.soc₁_mem i, hfeas.soc₂_mem i⟩
      simpa only [tldrPolicy_apply, Matrix.one_mulVec] using
        socPointFeasible_imp_majorant hsoc_i ((mem_nonnegDemandSet_iff.mp hd) i)
    calc
      -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)
          = ∑ i : Fin N, -(p i * tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d i) := by
            simp only [dotProduct, Finset.sum_neg_distrib]
      _ ≤ rhs d := Finset.sum_le_sum fun i _ ↦ hpt i
  have hmono := integral_mono_ae hlhs_int hrhs_int hae
  have hrhs_le : ∫ d, rhs d ∂P ≤ socDualObj μ.ofLp σ.ofLp lam s r := by
    dsimp only [rhs]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hrhs_int_i i, socDualObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint1 : Integrable (fun d : DemandVec N ↦ lam i * d i) P :=
      (hP2.integrable_coord i).const_mul (lam i)
    have hint2 : Integrable (fun d : DemandVec N ↦ s i * d i ^ 2) P :=
      (integrable_sq_coord_of_mem hP2 i).const_mul (s i)
    have hsplit : ∫ d : DemandVec N, lam i * d i + s i * d i ^ 2 + r i ∂P =
        lam i * (∫ d : DemandVec N, d i ∂P) +
          s i * (∫ d : DemandVec N, d i ^ 2 ∂P) + r i := by
      rw [integral_add (f := fun d : DemandVec N ↦ lam i * d i + s i * d i ^ 2)
          (g := fun _ ↦ r i) (hint1.add hint2) (integrable_const (r i)),
        integral_add (f := fun d : DemandVec N ↦ lam i * d i)
          (g := fun d : DemandVec N ↦ s i * d i ^ 2) hint1 hint2,
        integral_const_mul, integral_const_mul, integral_const]
      simp
    rw [hsplit, momentAmbiguitySet.integral_coord_eq hP i]
    have hvar_eq : ∫ d : DemandVec N, d i ^ 2 ∂P =
        ∫ d : DemandVec N, (d i - μ i) ^ 2 ∂P + μ i ^ 2 := by
      have hid : (fun d : DemandVec N ↦ (d i - μ i) ^ 2) =
          fun d : DemandVec N ↦ (d i ^ 2 - 2 * μ i * d i) + μ i ^ 2 := by
        ext d; ring
      have hsq_int := integrable_sq_coord_of_mem hP2 i
      have hlin_int : Integrable (fun d : DemandVec N ↦ 2 * μ i * d i) P :=
        (hP2.integrable_coord i).const_mul (2 * μ i)
      rw [hid, integral_add (f := fun d : DemandVec N ↦ d i ^ 2 - 2 * μ i * d i)
          (g := fun _ ↦ μ i ^ 2) (hsq_int.sub hlin_int) (integrable_const _),
        integral_sub (f := fun d : DemandVec N ↦ d i ^ 2)
          (g := fun d : DemandVec N ↦ 2 * μ i * d i) hsq_int hlin_int,
        integral_const_mul, momentAmbiguitySet.integral_coord_eq hP i, integral_const]
      simp
      linarith
    have hsq_le : ∫ d : DemandVec N, d i ^ 2 ∂P ≤ μ i ^ 2 + σ i ^ 2 := by
      rw [hvar_eq]
      linarith [momentAmbiguitySet.integral_sq_sub_coord_le hP i]
    have hs_mul := mul_le_mul_of_nonneg_left hsq_le (hfeas.s_nonneg i)
    dsimp only at hs_mul ⊢
    linarith
  exact hmono.trans hrhs_le

private lemma exists_oneDim_primal_and_dual_close
    {μ₀ σ₀ p₀ v₀ ε : ℝ} (hmu : 0 ≤ μ₀) (hσ : 0 ≤ σ₀) (hp : 0 ≤ p₀) (hv : 0 ≤ v₀)
    (hε : 0 < ε) :
    ∃ (Q : Measure ℝ) (lam₀ s₀ r₀ q₁₀ q₂₀ : ℝ),
      IsProbabilityMeasure Q ∧ (∀ᵐ x ∂Q, 0 ≤ x) ∧ MemLp (id : ℝ → ℝ) 2 Q ∧
      (∫ x, x ∂Q = μ₀) ∧ (∫ x, (x - μ₀) ^ 2 ∂Q ≤ σ₀ ^ 2) ∧
      socPointFeasible p₀ v₀ lam₀ s₀ r₀ q₁₀ q₂₀ ∧
      μ₀ * lam₀ + (μ₀ ^ 2 + σ₀ ^ 2) * s₀ + r₀ < (∫ x, -(p₀ * min v₀ x) ∂Q) + ε := by
  by_cases hdeg : p₀ = 0 ∨ v₀ = 0 ∨ μ₀ = 0
  · refine ⟨Measure.dirac μ₀, 0, 0, 0, 0, p₀, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ae_dirac_iff measurableSet_Ici]; exact hmu
    · exact (TauCeti.hasFiniteMoment_dirac 2 μ₀).memLp_id
    · exact integral_dirac id μ₀
    · rw [integral_dirac (fun x : ℝ ↦ (x - μ₀) ^ 2) μ₀]
      simp [sq_nonneg]
    · refine socPointFeasible_iff_quad.mpr ⟨le_rfl, le_rfl, hp, fun d ↦ ?_, fun d ↦ ?_⟩
      · rcases hdeg with rfl | rfl | rfl <;>
          simp [mul_nonneg hp hv]
      · simp
    · rw [integral_dirac (fun x : ℝ ↦ -(p₀ * min v₀ x)) μ₀]
      have hzero : p₀ * min v₀ μ₀ = 0 := by
        rcases hdeg with rfl | rfl | rfl
        · simp
        · simp [min_eq_left hmu]
        · simp [min_eq_right hv]
      rw [hzero]
      linarith
  · push Not at hdeg
    rcases hdeg with ⟨hp_pos_ne, hv_pos_ne, hmu_pos_ne⟩
    have hp_pos : 0 < p₀ := lt_of_le_of_ne hp hp_pos_ne.symm
    have hv_pos : 0 < v₀ := lt_of_le_of_ne hv hv_pos_ne.symm
    have hmu_pos : 0 < μ₀ := lt_of_le_of_ne hmu hmu_pos_ne.symm
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rcases lt_trichotomy μ₀ v₀ with hlt | heq | hgt
      · let s₀ : ℝ := p₀ / (4 * (v₀ - μ₀))
        let lam₀ : ℝ := -p₀ - 2 * s₀ * μ₀
        let r₀ : ℝ := s₀ * μ₀ ^ 2
        have hs₀_pos : 0 < s₀ := div_pos hp_pos (by linarith)
        have h4s : 4 * s₀ * (v₀ - μ₀) = p₀ := by
          dsimp [s₀]; field_simp [(by linarith : v₀ - μ₀ ≠ 0)]
        refine ⟨Measure.dirac μ₀, lam₀, s₀, r₀, 0, 0, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ae_dirac_iff measurableSet_Ici]; exact hmu
        · exact (TauCeti.hasFiniteMoment_dirac 2 μ₀).memLp_id
        · exact integral_dirac id μ₀
        · rw [integral_dirac (fun x : ℝ ↦ (x - μ₀) ^ 2) μ₀]; simp
        · refine socPointFeasible_iff_quad.mpr
            ⟨hs₀_pos.le, le_rfl, le_rfl, fun d ↦ ?_, fun d ↦ ?_⟩
          · have h4 : 0 ≤ 4 * s₀ * (s₀ * d ^ 2 + (lam₀ - 0) * d + (r₀ + p₀ * v₀)) := by
              have hid : 4 * s₀ * (s₀ * d ^ 2 + (lam₀ - 0) * d + (r₀ + p₀ * v₀)) =
                  (2 * s₀ * (d - μ₀) - p₀) ^ 2 + p₀ * (4 * s₀ * (v₀ - μ₀) - p₀) := by
                dsimp [lam₀, r₀]; ring
              rw [hid, h4s, sub_self, mul_zero, add_zero]
              exact sq_nonneg _
            exact nonneg_of_mul_nonneg_right h4 (by positivity)
          · have hid : s₀ * d ^ 2 + (lam₀ + p₀ - 0) * d + r₀ = s₀ * (d - μ₀) ^ 2 := by
              dsimp [lam₀, r₀]; ring
            rw [hid]; exact mul_nonneg hs₀_pos.le (sq_nonneg _)
        · rw [integral_dirac (fun x : ℝ ↦ -(p₀ * min v₀ x)) μ₀, min_eq_right hlt.le]
          have hobj : μ₀ * lam₀ + (μ₀ ^ 2 + 0 ^ 2) * s₀ + r₀ = -(p₀ * μ₀) := by
            dsimp [lam₀, r₀]; ring
          linarith
      · subst heq
        let δ : ℝ := 2 * ε / p₀
        have hδ_pos : 0 < δ := by positivity
        let s₀ : ℝ := p₀ / (4 * δ)
        let lam₀ : ℝ := -2 * s₀ * (μ₀ + δ)
        let r₀ : ℝ := s₀ * (μ₀ + δ) ^ 2 - p₀ * μ₀
        have hs₀_pos : 0 < s₀ := by positivity
        have h4s : 4 * s₀ * δ = p₀ := by dsimp [s₀]; field_simp [hδ_pos.ne']
        refine ⟨Measure.dirac μ₀, lam₀, s₀, r₀, 0, 0, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ae_dirac_iff measurableSet_Ici]; exact hmu
        · exact (TauCeti.hasFiniteMoment_dirac 2 μ₀).memLp_id
        · exact integral_dirac id μ₀
        · rw [integral_dirac (fun x : ℝ ↦ (x - μ₀) ^ 2) μ₀]; simp
        · refine socPointFeasible_iff_quad.mpr
            ⟨hs₀_pos.le, le_rfl, le_rfl, fun d ↦ ?_, fun d ↦ ?_⟩
          · have hid : s₀ * d ^ 2 + (lam₀ - 0) * d + (r₀ + p₀ * μ₀) =
                s₀ * (d - (μ₀ + δ)) ^ 2 := by
              dsimp [lam₀, r₀]; ring
            rw [hid]; exact mul_nonneg hs₀_pos.le (sq_nonneg _)
          · have hid' : s₀ * d ^ 2 + (lam₀ + p₀ - 0) * d + r₀ =
                s₀ * (d - (μ₀ - δ)) ^ 2 + (p₀ - 4 * s₀ * δ) * (d - μ₀) := by
              dsimp [lam₀, r₀]; ring
            rw [hid', h4s, sub_self, zero_mul, add_zero]
            exact mul_nonneg hs₀_pos.le (sq_nonneg _)
        · rw [integral_dirac (fun x : ℝ ↦ -(p₀ * min μ₀ x)) μ₀, min_self]
          have hobj : μ₀ * lam₀ + (μ₀ ^ 2 + 0 ^ 2) * s₀ + r₀ = s₀ * δ ^ 2 - p₀ * μ₀ := by
            dsimp [lam₀, r₀]; ring
          have hgap : s₀ * δ ^ 2 = ε / 2 := by
            dsimp [s₀, δ]; field_simp [hp_pos.ne']; ring
          linarith
      · let s₀ : ℝ := p₀ / (4 * (μ₀ - v₀))
        let lam₀ : ℝ := -2 * s₀ * μ₀
        let r₀ : ℝ := s₀ * μ₀ ^ 2 - p₀ * v₀
        have hs₀_pos : 0 < s₀ := div_pos hp_pos (by linarith)
        have h4s : 4 * s₀ * (μ₀ - v₀) = p₀ := by
          dsimp [s₀]; field_simp [(by linarith : μ₀ - v₀ ≠ 0)]
        refine ⟨Measure.dirac μ₀, lam₀, s₀, r₀, 0, 0, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ae_dirac_iff measurableSet_Ici]; exact hmu
        · exact (TauCeti.hasFiniteMoment_dirac 2 μ₀).memLp_id
        · exact integral_dirac id μ₀
        · rw [integral_dirac (fun x : ℝ ↦ (x - μ₀) ^ 2) μ₀]; simp
        · refine socPointFeasible_iff_quad.mpr
            ⟨hs₀_pos.le, le_rfl, le_rfl, fun d ↦ ?_, fun d ↦ ?_⟩
          · have hid : s₀ * d ^ 2 + (lam₀ - 0) * d + (r₀ + p₀ * v₀) = s₀ * (d - μ₀) ^ 2 := by
              dsimp [lam₀, r₀]; ring
            rw [hid]; exact mul_nonneg hs₀_pos.le (sq_nonneg _)
          · have h4 : 0 ≤ 4 * s₀ * (s₀ * d ^ 2 + (lam₀ + p₀ - 0) * d + r₀) := by
              have hid : 4 * s₀ * (s₀ * d ^ 2 + (lam₀ + p₀ - 0) * d + r₀) =
                  (2 * s₀ * (d - μ₀) + p₀) ^ 2 + p₀ * (4 * s₀ * (μ₀ - v₀) - p₀) := by
                dsimp [lam₀, r₀]; ring
              rw [hid, h4s, sub_self, mul_zero, add_zero]
              exact sq_nonneg _
            exact nonneg_of_mul_nonneg_right h4 (by positivity)
        · rw [integral_dirac (fun x : ℝ ↦ -(p₀ * min v₀ x)) μ₀, min_eq_left hgt.le]
          have hobj : μ₀ * lam₀ + (μ₀ ^ 2 + 0 ^ 2) * s₀ + r₀ = -(p₀ * v₀) := by
            dsimp [lam₀, r₀]; ring
          linarith
    · by_cases hreg : μ₀ ^ 2 + σ₀ ^ 2 ≤ 2 * μ₀ * v₀
      · let δ : ℝ := Real.sqrt ((μ₀ - v₀) ^ 2 + σ₀ ^ 2)
        have hδ_sq : δ ^ 2 = (μ₀ - v₀) ^ 2 + σ₀ ^ 2 := Real.sq_sqrt (by positivity)
        have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
        have hδ_le_v : δ ≤ v₀ := by
          have hvsq : δ ^ 2 ≤ v₀ ^ 2 := by linarith
          exact (sq_le_sq₀ hδ_pos.le hv).mp hvsq
        have habs_lt : |μ₀ - v₀| < δ := by
          have hsq_lt : (μ₀ - v₀) ^ 2 < δ ^ 2 := by linarith [sq_pos_of_pos hσ_pos]
          exact (sq_lt_sq₀ (abs_nonneg _) hδ_pos.le).mp (by simpa [sq_abs] using hsq_lt)
        have hlo_lt : v₀ - δ < μ₀ := by linarith [neg_lt_of_abs_lt habs_lt]
        have hhi_gt : μ₀ < v₀ + δ := by linarith [lt_of_abs_lt habs_lt]
        let d₁ : ℝ := v₀ - δ
        let d₂ : ℝ := v₀ + δ
        have hd₁_nonneg : 0 ≤ d₁ := by dsimp [d₁]; linarith
        have hd₂_nonneg : 0 ≤ d₂ := by dsimp [d₂]; linarith
        let τ : ℝ := (μ₀ - d₁) / (2 * δ)
        have hτ0 : 0 ≤ τ := div_nonneg (by dsimp [d₁]; linarith) (by positivity)
        have hτ1 : τ ≤ 1 := (div_le_one (by positivity)).mpr (by dsimp [d₁]; linarith)
        let t : unitInterval := ⟨τ, hτ0, hτ1⟩
        let Q : Measure ℝ := ProbabilityTheory.bernoulliMeasure d₂ d₁ t
        let s₀ : ℝ := p₀ / (4 * δ)
        let lam₀ : ℝ := -2 * s₀ * d₂
        let r₀ : ℝ := s₀ * d₂ ^ 2 - p₀ * v₀
        have hs₀_pos : 0 < s₀ := by positivity
        have h4s : 4 * s₀ * δ = p₀ := by dsimp [s₀]; field_simp [hδ_pos.ne']
        refine ⟨Q, lam₀, s₀, r₀, 0, 0, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ae_iff]
          exact bernoulliMeasure_apply_of_notMem_of_notMem t measurableSet_Ici.compl
            (not_not.mpr hd₂_nonneg) (not_not.mpr hd₁_nonneg)
        · exact (TauCeti.hasFiniteMoment_bernoulliMeasure 2 d₂ d₁ t).memLp_id
        · rw [integral_bernoulliMeasure]
          change τ * d₂ + (1 - τ) * d₁ = μ₀
          dsimp [τ, d₁, d₂]; field_simp [hδ_pos.ne']; ring
        · rw [integral_bernoulliMeasure d₂ d₁ t (fun x : ℝ ↦ (x - μ₀) ^ 2)]
          change τ * (d₂ - μ₀) ^ 2 + (1 - τ) * (d₁ - μ₀) ^ 2 ≤ σ₀ ^ 2
          have hvar : τ * (d₂ - μ₀) ^ 2 + (1 - τ) * (d₁ - μ₀) ^ 2 = σ₀ ^ 2 := by
            have h1 : τ * (d₂ - μ₀) ^ 2 + (1 - τ) * (d₁ - μ₀) ^ 2 =
                δ ^ 2 - (μ₀ - v₀) ^ 2 := by
              dsimp [τ, d₁, d₂]; field_simp [hδ_pos.ne']; ring
            rw [h1, hδ_sq]; ring
          exact hvar.le
        · refine socPointFeasible_iff_quad.mpr
            ⟨hs₀_pos.le, le_rfl, le_rfl, fun d ↦ ?_, fun d ↦ ?_⟩
          · have hid : s₀ * d ^ 2 + (lam₀ - 0) * d + (r₀ + p₀ * v₀) = s₀ * (d - d₂) ^ 2 := by
              dsimp [lam₀, r₀]; ring
            rw [hid]; exact mul_nonneg hs₀_pos.le (sq_nonneg _)
          · have hid : s₀ * d ^ 2 + (lam₀ + p₀ - 0) * d + r₀ =
                s₀ * (d - d₁) ^ 2 + (p₀ - 4 * s₀ * δ) * (d - v₀) := by
              dsimp [lam₀, r₀, d₁, d₂]; ring
            rw [hid, h4s, sub_self, zero_mul, add_zero]
            exact mul_nonneg hs₀_pos.le (sq_nonneg _)
        · rw [integral_bernoulliMeasure d₂ d₁ t (fun x : ℝ ↦ -(p₀ * min v₀ x))]
          have hmin2 : min v₀ d₂ = v₀ := min_eq_left (by dsimp [d₂]; linarith)
          have hmin1 : min v₀ d₁ = d₁ := min_eq_right (by dsimp [d₁]; linarith)
          change _ < τ * (-(p₀ * min v₀ d₂)) + (1 - τ) * (-(p₀ * min v₀ d₁)) + ε
          rw [hmin2, hmin1]
          have hobj_eq : μ₀ * lam₀ + (μ₀ ^ 2 + σ₀ ^ 2) * s₀ + r₀ =
              τ * (-(p₀ * v₀)) + (1 - τ) * (-(p₀ * d₁)) := by
            have hσsq : σ₀ ^ 2 = δ ^ 2 - (μ₀ - v₀) ^ 2 := by linarith
            rw [hσsq]
            dsimp [s₀, lam₀, r₀, τ, d₁, d₂]; field_simp [hδ_pos.ne']; ring
          linarith
      · have hgt_reg : 2 * μ₀ * v₀ < μ₀ ^ 2 + σ₀ ^ 2 := lt_of_not_ge hreg
        let d₂ : ℝ := (μ₀ ^ 2 + σ₀ ^ 2) / μ₀
        have hd₂_gt : 2 * v₀ < d₂ := by dsimp [d₂]; rw [lt_div_iff₀ hmu_pos]; linarith
        have hd₂_pos : 0 < d₂ := by linarith
        let τ : ℝ := μ₀ / d₂
        have hτ0 : 0 ≤ τ := div_nonneg hmu_pos.le hd₂_pos.le
        have hτ1 : τ ≤ 1 := by
          dsimp [τ, d₂]; rw [div_le_one hd₂_pos, le_div_iff₀ hmu_pos]; nlinarith [sq_nonneg σ₀]
        let t : unitInterval := ⟨τ, hτ0, hτ1⟩
        let Q : Measure ℝ := ProbabilityTheory.bernoulliMeasure d₂ 0 t
        let s₀ : ℝ := p₀ * v₀ / d₂ ^ 2
        let lam₀ : ℝ := -2 * s₀ * d₂
        let r₀ : ℝ := 0
        let q₂₀ : ℝ := p₀ + lam₀
        have hs₀_pos : 0 < s₀ := by positivity
        have hq₂₀_nonneg : 0 ≤ q₂₀ := by
          dsimp [q₂₀, lam₀, s₀]
          have hle : 2 * (p₀ * v₀ / d₂ ^ 2) * d₂ ≤ p₀ := by
            have h1 : 2 * (p₀ * v₀ / d₂ ^ 2) * d₂ = p₀ * (2 * v₀ / d₂) := by
              field_simp [hd₂_pos.ne']
            rw [h1]
            exact mul_le_of_le_one_right hp_pos.le ((div_le_one hd₂_pos).mpr hd₂_gt.le)
          linarith
        refine ⟨Q, lam₀, s₀, r₀, 0, q₂₀, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ae_iff]
          exact bernoulliMeasure_apply_of_notMem_of_notMem t measurableSet_Ici.compl
            (not_not.mpr hd₂_pos.le) (not_not.mpr le_rfl)
        · exact (TauCeti.hasFiniteMoment_bernoulliMeasure 2 d₂ 0 t).memLp_id
        · rw [integral_bernoulliMeasure]
          change τ * d₂ + (1 - τ) * 0 = μ₀
          dsimp [τ]; field_simp [hd₂_pos.ne']; ring
        · rw [integral_bernoulliMeasure d₂ 0 t (fun x : ℝ ↦ (x - μ₀) ^ 2)]
          change τ * (d₂ - μ₀) ^ 2 + (1 - τ) * (0 - μ₀) ^ 2 ≤ σ₀ ^ 2
          have hvar : τ * (d₂ - μ₀) ^ 2 + (1 - τ) * (0 - μ₀) ^ 2 = σ₀ ^ 2 := by
            dsimp [τ, d₂]
            field_simp [hmu_pos.ne', (by positivity : μ₀ ^ 2 + σ₀ ^ 2 ≠ 0)]; ring
          exact hvar.le
        · refine socPointFeasible_iff_quad.mpr
            ⟨hs₀_pos.le, le_rfl, hq₂₀_nonneg, fun d ↦ ?_, fun d ↦ ?_⟩
          · have hid : s₀ * d ^ 2 + (lam₀ - 0) * d + (r₀ + p₀ * v₀) = s₀ * (d - d₂) ^ 2 := by
              have hsd₂ : s₀ * d₂ ^ 2 = p₀ * v₀ := by dsimp [s₀]; field_simp [hd₂_pos.ne']
              dsimp [lam₀, r₀]
              linarith [show s₀ * d ^ 2 + (-2 * s₀ * d₂ - 0) * d + (0 + p₀ * v₀) =
                  s₀ * (d - d₂) ^ 2 + (p₀ * v₀ - s₀ * d₂ ^ 2) by ring]
            rw [hid]; exact mul_nonneg hs₀_pos.le (sq_nonneg _)
          · have hid : s₀ * d ^ 2 + (lam₀ + p₀ - q₂₀) * d + r₀ = s₀ * d ^ 2 := by
              dsimp [q₂₀, r₀]; ring
            rw [hid]; exact mul_nonneg hs₀_pos.le (sq_nonneg _)
        · rw [integral_bernoulliMeasure d₂ 0 t (fun x : ℝ ↦ -(p₀ * min v₀ x))]
          have hmin2 : min v₀ d₂ = v₀ := min_eq_left (by linarith)
          have hmin0 : min v₀ 0 = 0 := min_eq_right hv_pos.le
          change _ < τ * (-(p₀ * min v₀ d₂)) + (1 - τ) * (-(p₀ * min v₀ 0)) + ε
          rw [hmin2, hmin0, mul_zero, neg_zero, mul_zero, add_zero]
          have hobj_eq : μ₀ * lam₀ + (μ₀ ^ 2 + σ₀ ^ 2) * s₀ + r₀ = τ * (-(p₀ * v₀)) := by
            dsimp [τ, lam₀, s₀, r₀, d₂]
            field_simp [hmu_pos.ne', (by positivity : μ₀ ^ 2 + σ₀ ^ 2 ≠ 0)]; ring
          linarith

private lemma memLp_toLp_of_pi {N : ℕ} {Q : Fin N → Measure ℝ}
    [∀ i, IsProbabilityMeasure (Q i)] (hQ_lp : ∀ i, MemLp (id : ℝ → ℝ) 2 (Q i)) :
    MemLp (WithLp.toLp 2 : (Fin N → ℝ) → DemandVec N) 2 (Measure.pi Q) := by
  have hi_lp : ∀ i : Fin N, MemLp (fun f : Fin N → ℝ ↦ f i) 2 (Measure.pi Q) := fun i ↦ by
    have hmp := measurePreserving_eval Q i
    have h := hQ_lp i
    rw [← hmp.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_pi_apply i).aemeasurable).mp h
  have hsum_lp : MemLp (fun f : Fin N → ℝ ↦ ∑ i : Fin N, ‖f i‖) 2 (Measure.pi Q) :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hi_lp i).norm
  refine hsum_lp.mono' (WithLp.measurable_toLp 2 (Fin N → ℝ)).aestronglyMeasurable
    (.of_forall fun f ↦ ?_)
  have hdecomp : WithLp.toLp 2 f = ∑ i : Fin N, EuclideanSpace.single i (f i) := by
    ext j; simp
  rw [hdecomp]
  calc
    ‖∑ i : Fin N, EuclideanSpace.single i (f i)‖
        ≤ ∑ i : Fin N, ‖EuclideanSpace.single i (f i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin N, ‖f i‖ := by simp

private lemma integrable_neg_mul_min_coord {N : ℕ} {P : Measure (DemandVec N)}
    (hP : IsFiniteSecondMomentProb P) (p₀ v₀ : ℝ) (i : Fin N) :
    Integrable (fun d : DemandVec N ↦ -(p₀ * min v₀ (d i))) P := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hmeas : Measurable (fun d : DemandVec N ↦ -(p₀ * min v₀ (d i))) :=
    (measurable_const.mul
      (measurable_const.min (EuclideanSpace.proj i).continuous.measurable)).neg
  have hdom : Integrable (fun d : DemandVec N ↦ |p₀| * (|v₀| + ‖d i‖)) P :=
    ((integrable_const |v₀|).add (hP.integrable_coord i).norm).const_mul |p₀|
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun d ↦ ?_)
  rw [Real.norm_eq_abs, abs_neg, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases le_total v₀ (d i) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_right h, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- Proposition 6 (Part 2, `prop:wc-dual`, Eq. `eq:risk-reformulation`): under `H = 1` and
expected-value risk, the worst-case expected TLDR loss over `momentAmbiguitySet μ σ` equals the
infimum of the dual second-order cone program. -/
theorem wc_expected_loss_eq_sInf_socp {N : ℕ} {μ σ : DemandVec N} {p v : Fin N → ℝ}
    (hmu : μ ∈ nonnegDemandSet N) (hσ : σ ∈ nonnegDemandSet N)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) :
    sSup ((fun P ↦ ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d) ∂P) ''
        momentAmbiguitySet μ σ) =
      sInf { z : ℝ | ∃ lam s r q₁ q₂ : Fin N → ℝ,
        IsSocDualFeasible p v lam s r q₁ q₂ ∧ z = socDualObj μ.ofLp σ.ofLp lam s r } := by
  set S_primal : Set ℝ :=
    (fun P ↦ ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d) ∂P) ''
      momentAmbiguitySet μ σ
  set S_dual : Set ℝ :=
    { z : ℝ | ∃ lam s r q₁ q₂ : Fin N → ℝ,
      IsSocDualFeasible p v lam s r q₁ q₂ ∧ z = socDualObj μ.ofLp σ.ofLp lam s r }
  have hS_primal_ne : S_primal.Nonempty :=
    ⟨_, ⟨Measure.dirac μ, dirac_mem_momentAmbiguitySet σ hmu, rfl⟩⟩
  have hS_dual_ne : S_dual.Nonempty := by
    refine ⟨socDualObj μ.ofLp σ.ofLp 0 0 0, 0, 0, 0, 0, p, ?_, rfl⟩
    rw [isSocDualFeasible_iff]
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, hp, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [mem_secondOrderCone_fin2_iff]
      simp [mul_nonneg (hp i) (hv i)]
    · rw [mem_secondOrderCone_fin2_iff]
      simp
  have hweak : ∀ x ∈ S_primal, ∀ z ∈ S_dual, x ≤ z := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨lam, s, r, q₁, q₂, hfeas, rfl⟩
    exact integral_neg_tldrPolicy_le_socDualObj hP hfeas
  have hbdd_primal : BddAbove S_primal := by
    obtain ⟨z₀, hz₀⟩ := hS_dual_ne
    exact ⟨z₀, fun x hx ↦ hweak x hx z₀ hz₀⟩
  have hbdd_dual : BddBelow S_dual := by
    obtain ⟨x₀, hx₀⟩ := hS_primal_ne
    exact ⟨x₀, fun z hz ↦ hweak x₀ hx₀ z hz⟩
  have hle : sSup S_primal ≤ sInf S_dual :=
    csSup_le hS_primal_ne fun x hx ↦ le_csInf hS_dual_ne fun z hz ↦ hweak x hx z hz
  refine le_antisymm hle ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let εi : ℝ := ε / ((N : ℝ) + 1)
  have hεi : 0 < εi := div_pos hε (by positivity)
  have hcoord : ∀ i : Fin N, ∃ (Q : Measure ℝ) (lam₀ s₀ r₀ q₁₀ q₂₀ : ℝ),
      IsProbabilityMeasure Q ∧ (∀ᵐ x ∂Q, 0 ≤ x) ∧ MemLp (id : ℝ → ℝ) 2 Q ∧
      (∫ x, x ∂Q = μ i) ∧ (∫ x, (x - μ i) ^ 2 ∂Q ≤ σ i ^ 2) ∧
      socPointFeasible (p i) (v i) lam₀ s₀ r₀ q₁₀ q₂₀ ∧
      μ i * lam₀ + (μ i ^ 2 + σ i ^ 2) * s₀ + r₀ < (∫ x, -(p i * min (v i) x) ∂Q) + εi :=
    fun i ↦ exists_oneDim_primal_and_dual_close
      ((mem_nonnegDemandSet_iff.mp hmu) i) ((mem_nonnegDemandSet_iff.mp hσ) i)
      (hp i) (hv i) hεi
  choose Q lam s r q₁ q₂ hQ_prob hQ_nonneg hQ_lp hQ_mean hQ_var hsoc hgap using hcoord
  let Qpi : Measure (Fin N → ℝ) := Measure.pi Q
  let P : Measure (DemandVec N) := Qpi.map (WithLp.toLp 2)
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (WithLp.measurable_toLp 2 (Fin N → ℝ)).aemeasurable).mpr inferInstance
  have hP_lp : MemLp (id : DemandVec N → DemandVec N) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (WithLp.measurable_toLp 2 (Fin N → ℝ)).aemeasurable).mpr (memLp_toLp_of_pi hQ_lp)
  have hP_fin : IsFiniteSecondMomentProb P :=
    (isFiniteSecondMomentProb_iff_memLp_id P).mpr ⟨hP_prob, hP_lp⟩
  have hP_supp : P (nonnegDemandSet N)ᶜ = 0 := by
    refine ae_iff.mp ?_
    dsimp only [P, Qpi]
    simp only [mem_nonnegDemandSet_iff]
    rw [ae_map_iff (WithLp.measurable_toLp 2 (Fin N → ℝ)).aemeasurable
      (measurableSet_nonnegDemandSet N)]
    exact ae_all_iff.mpr fun i ↦
      (measurePreserving_eval Q i).quasiMeasurePreserving.ae (hQ_nonneg i)
  have hP_mean : ∫ d, d ∂P = μ := by
    ext i
    have hint : Integrable (fun d : DemandVec N ↦ d) P := hP_lp.integrable one_le_two
    have hcomm : (∫ d, d ∂P) i = ∫ d, (EuclideanSpace.proj (𝕜 := ℝ) i) d ∂P := by
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ d, d ∂P) =
        ∫ d, (EuclideanSpace.proj (𝕜 := ℝ) i) d ∂P
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
    rw [hcomm]
    dsimp only [P, Qpi]
    rw [integral_map (WithLp.measurable_toLp 2 (Fin N → ℝ)).aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable]
    change ∫ f : Fin N → ℝ, id (f i) ∂(Measure.pi Q) = μ i
    rw [integral_comp_eval (μ := Q) (i := i) (f := id) aestronglyMeasurable_id]
    change ∫ x : ℝ, x ∂(Q i) = μ i
    exact hQ_mean i
  have hP_var : ∀ i : Fin N, ∫ d, (d i - μ i) ^ 2 ∂P ≤ σ i ^ 2 := fun i ↦ by
    have hcont : Continuous (fun d : DemandVec N ↦ (d i - μ i) ^ 2) :=
      ((EuclideanSpace.proj i).continuous.sub continuous_const).pow 2
    dsimp only [P, Qpi]
    rw [integral_map (WithLp.measurable_toLp 2 (Fin N → ℝ)).aemeasurable
      hcont.aestronglyMeasurable]
    change ∫ f : Fin N → ℝ, (f i - μ i) ^ 2 ∂(Measure.pi Q) ≤ σ i ^ 2
    have hcont1 : Continuous (fun x : ℝ ↦ (x - μ i) ^ 2) :=
      (continuous_id.sub continuous_const).pow 2
    rw [integral_comp_eval (μ := Q) (i := i) (f := fun x : ℝ ↦ (x - μ i) ^ 2)
      hcont1.aestronglyMeasurable]
    exact hQ_var i
  have hP_mem : P ∈ momentAmbiguitySet μ σ := ⟨hP_fin, hP_supp, hP_mean, hP_var⟩
  have hdual_feas : IsSocDualFeasible p v lam s r q₁ q₂ :=
    ⟨fun i ↦ (hsoc i).1, fun i ↦ (hsoc i).2.1, fun i ↦ (hsoc i).2.2.1,
      fun i ↦ (hsoc i).2.2.2.1, fun i ↦ (hsoc i).2.2.2.2⟩
  have hdual_mem : socDualObj μ.ofLp σ.ofLp lam s r ∈ S_dual :=
    ⟨lam, s, r, q₁, q₂, hdual_feas, rfl⟩
  have hP_int_eq :
      ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d) ∂P =
        ∑ i : Fin N, ∫ x, -(p i * min (v i) x) ∂(Q i) := by
    have hfun : (fun d : DemandVec N ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)) =
        fun d : DemandVec N ↦ ∑ i : Fin N, -(p i * min (v i) (d i)) := by
      ext d
      simp only [dotProduct, tldrPolicy_apply, Matrix.one_mulVec, Finset.sum_neg_distrib]
    rw [hfun, integral_finsetSum Finset.univ
      fun i _ ↦ integrable_neg_mul_min_coord hP_fin (p i) (v i) i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcont : Continuous (fun d : DemandVec N ↦ -(p i * min (v i) (d i))) :=
      (continuous_const.mul (continuous_const.min (EuclideanSpace.proj i).continuous)).neg
    dsimp only [P, Qpi]
    rw [integral_map (WithLp.measurable_toLp 2 (Fin N → ℝ)).aemeasurable
      hcont.aestronglyMeasurable]
    change ∫ f : Fin N → ℝ, -(p i * min (v i) (f i)) ∂(Measure.pi Q) = _
    have hcont1 : Continuous (fun x : ℝ ↦ -(p i * min (v i) x)) :=
      (continuous_const.mul (continuous_const.min continuous_id)).neg
    exact integral_comp_eval (μ := Q) (i := i) (f := fun x : ℝ ↦ -(p i * min (v i) x))
      hcont1.aestronglyMeasurable
  have hsum_lt : socDualObj μ.ofLp σ.ofLp lam s r <
      (∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d) ∂P) + ε := by
    rw [socDualObj_def, hP_int_eq]
    have hN_lt : ∑ _i : Fin N, εi < ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, εi]
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    have hsum_strict : ∑ i : Fin N, (μ i * lam i + (μ i ^ 2 + σ i ^ 2) * s i + r i) ≤
        ∑ i : Fin N, ((∫ x, -(p i * min (v i) x) ∂(Q i)) + εi) :=
      Finset.sum_le_sum fun i _ ↦ (hgap i).le
    rw [Finset.sum_add_distrib (f := fun i ↦ ∫ x, -(p i * min (v i) x) ∂(Q i))] at hsum_strict
    linarith
  have hsInf_le : sInf S_dual ≤ socDualObj μ.ofLp σ.ofLp lam s r :=
    csInf_le hbdd_dual hdual_mem
  have hprimal_le :
      ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d) ∂P ≤ sSup S_primal :=
    le_csSup hbdd_primal ⟨P, hP_mem, rfl⟩
  linarith

/-- Non-attainment counterexample for Proposition 6 (`eq:risk-reformulation`): when `N = 1`,
`μ = ![1]`, `σ = ![0]`, `p = ![1]`, `v = ![1]`, the dual infimum equals `-1` (matching the primal
supremum) yet no dual feasible tuple attains `≤ -1`, showing why `\min` in Eq.
`eq:risk-reformulation` must be `\inf`. -/
theorem socp_dual_not_attained_counterexample :
    let μ : DemandVec 1 := WithLp.toLp 2 ![1]
    let σ : DemandVec 1 := WithLp.toLp 2 ![0]
    let p : Fin 1 → ℝ := ![1]
    let v : Fin 1 → ℝ := ![1]
    sInf { z : ℝ | ∃ lam s r q₁ q₂ : Fin 1 → ℝ,
        IsSocDualFeasible p v lam s r q₁ q₂ ∧ z = socDualObj μ.ofLp σ.ofLp lam s r } = -1 ∧
      ¬ ∃ lam s r q₁ q₂ : Fin 1 → ℝ,
        IsSocDualFeasible p v lam s r q₁ q₂ ∧ socDualObj μ.ofLp σ.ofLp lam s r ≤ -1 := by
  let μ : DemandVec 1 := WithLp.toLp 2 ![1]
  let σ : DemandVec 1 := WithLp.toLp 2 ![0]
  let p : Fin 1 → ℝ := ![1]
  let v : Fin 1 → ℝ := ![1]
  have hmu : μ ∈ nonnegDemandSet 1 := mem_nonnegDemandSet_iff.mpr fun i ↦ by
    fin_cases i; simp [μ]
  have hσ : σ ∈ nonnegDemandSet 1 := mem_nonnegDemandSet_iff.mpr fun i ↦ by
    fin_cases i; simp [σ]
  have hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i; simp [p]
  have hv : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i; simp [v]
  have hsup : sSup ((fun P ↦ ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d) ∂P) ''
      momentAmbiguitySet μ σ) = -1 := by
    have hdirac_mem : Measure.dirac μ ∈ momentAmbiguitySet μ σ :=
      dirac_mem_momentAmbiguitySet σ hmu
    have hdirac_val :
        ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d) ∂(Measure.dirac μ) = -1 := by
      rw [integral_dirac]
      simp [dotProduct, tldrPolicy_apply, Matrix.one_mulVec, p, v, μ]
    have hupper : ∀ z ∈ (fun P ↦
        ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d) ∂P) ''
          momentAmbiguitySet μ σ, z ≤ -1 := by
      rintro _ ⟨P, hP, rfl⟩
      have hP2 := momentAmbiguitySet.isFiniteSecondMomentProb hP
      have : IsProbabilityMeasure P := hP2.isProbabilityMeasure
      have hvar0 : ∫ d : DemandVec 1, (d 0 - 1) ^ 2 ∂P = 0 := by
        have hle0 : ∫ d : DemandVec 1, (d 0 - 1) ^ 2 ∂P ≤ 0 := by
          simpa [μ, σ] using momentAmbiguitySet.integral_sq_sub_coord_le hP 0
        exact le_antisymm hle0 (integral_nonneg fun d ↦ sq_nonneg _)
      have hsq_int : Integrable (fun d : DemandVec 1 ↦ (d 0 - 1) ^ 2) P :=
        ((hP2.memLp_coord 0).sub (memLp_const 1)).integrable_sq
      have hae0 : (fun d : DemandVec 1 ↦ (d 0 - 1) ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun d ↦ sq_nonneg _) hsq_int).mp hvar0
      have hae_val : (fun d : DemandVec 1 ↦
          -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d)) =ᵐ[P] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [hae0] with d hd
        have hd0 : d 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
        simp [dotProduct, tldrPolicy_apply, Matrix.one_mulVec, p, v, hd0]
      dsimp only
      rw [integral_congr_ae hae_val, integral_const]
      simp
    exact le_antisymm (csSup_le ⟨_, ⟨Measure.dirac μ, hdirac_mem, rfl⟩⟩ hupper)
      (le_csSup ⟨-1, hupper⟩ ⟨Measure.dirac μ, hdirac_mem, hdirac_val⟩)
  refine ⟨(wc_expected_loss_eq_sInf_socp hmu hσ hp hv).symm.trans hsup, ?_⟩
  rintro ⟨lam, s, r, q₁, q₂, hfeas, hle⟩
  let lam₀ : ℝ := lam 0
  let s₀ : ℝ := s 0
  let r₀ : ℝ := r 0
  let q₁₀ : ℝ := q₁ 0
  let q₂₀ : ℝ := q₂ 0
  have hsoc : socPointFeasible 1 1 lam₀ s₀ r₀ q₁₀ q₂₀ := by
    refine ⟨hfeas.s_nonneg 0, hfeas.q₁_nonneg 0, hfeas.q₂_nonneg 0, ?_, ?_⟩
    · simpa [p, v] using hfeas.soc₁_mem 0
    · simpa [p] using hfeas.soc₂_mem 0
  have hobj_le : lam₀ + s₀ + r₀ ≤ -1 := by
    simpa [socDualObj, μ, σ, lam₀, s₀, r₀] using hle
  have hmaj : ∀ d : ℝ, 0 ≤ d → -(min 1 d) ≤ lam₀ * d + s₀ * d ^ 2 + r₀ := fun d hd ↦ by
    simpa only [one_mul] using socPointFeasible_imp_majorant hsoc hd
  have h1 : lam₀ + s₀ + r₀ = -1 := le_antisymm hobj_le (by simpa using hmaj 1 zero_le_one)
  rcases eq_or_lt_of_le (hfeas.s_nonneg 0) with hs0 | hs_pos
  · have hq₁ : 0 ≤ s₀ + r₀ + 1 ∧ (q₁₀ - lam₀) ^ 2 ≤ 4 * s₀ * (r₀ + 1) := by
      have hm := (mem_secondOrderCone_fin2_iff.mp hsoc.2.2.2.1)
      exact ⟨by linarith, by linarith⟩
    have hq₂ : 0 ≤ s₀ + r₀ ∧ (q₂₀ - (lam₀ + 1)) ^ 2 ≤ 4 * s₀ * r₀ := by
      have hm := (mem_secondOrderCone_fin2_iff.mp hsoc.2.2.2.2)
      have heq : q₂₀ - (lam₀ + 1) = q₂₀ - lam₀ - 1 := by ring
      rw [heq]
      exact ⟨by linarith, by linarith⟩
    have hs0' : s₀ = 0 := hs0.symm
    simp only [hs0', mul_zero, zero_mul, zero_add] at hq₁ hq₂
    have hlam_eq : q₁₀ = lam₀ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hq₁.2 (sq_nonneg _)))
    have hlam_nonneg : 0 ≤ lam₀ := hlam_eq ▸ hsoc.2.1
    linarith [hq₂.1]
  · change 0 < s₀ at hs_pos
    have hright : ∀ t : ℝ, 0 < t → 0 ≤ (2 * s₀ + lam₀) + s₀ * t := fun t ht ↦ by
      have hge := hmaj (1 + t) (by linarith)
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ 1 + t)] at hge
      have hid : lam₀ * (1 + t) + s₀ * (1 + t) ^ 2 + r₀ + 1 =
          (lam₀ + s₀ + r₀ + 1) + t * ((2 * s₀ + lam₀) + s₀ * t) := by ring
      have hmul : 0 ≤ t * ((2 * s₀ + lam₀) + s₀ * t) := by linarith
      exact nonneg_of_mul_nonneg_right hmul ht
    have hderiv_nonneg : 0 ≤ 2 * s₀ + lam₀ := by
      by_contra hneg
      push Not at hneg
      have ht : 0 < -(2 * s₀ + lam₀) / (2 * s₀) := div_pos (by linarith) (by positivity)
      have := hright (-(2 * s₀ + lam₀) / (2 * s₀)) ht
      have heq : (2 * s₀ + lam₀) + s₀ * (-(2 * s₀ + lam₀) / (2 * s₀)) =
          (2 * s₀ + lam₀) / 2 := by
        field_simp [hs_pos.ne']; ring
      linarith
    let t₀ : ℝ := min (1 / 2) (1 / (2 * s₀))
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
    have ht₀_le1 : t₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht₀_le_s : s₀ * t₀ ≤ 1 / 2 := by
      have hle_s : t₀ ≤ 1 / (2 * s₀) := min_le_right _ _
      calc
        s₀ * t₀ ≤ s₀ * (1 / (2 * s₀)) := mul_le_mul_of_nonneg_left hle_s hs_pos.le
        _ = 1 / 2 := by field_simp [hs_pos.ne']
    have hleft := hmaj (1 - t₀) (by linarith)
    rw [min_eq_right (by linarith : 1 - t₀ ≤ 1)] at hleft
    have hid : lam₀ * (1 - t₀) + s₀ * (1 - t₀) ^ 2 + r₀ + (1 - t₀) =
        (lam₀ + s₀ + r₀ + 1) + t₀ * (s₀ * t₀ - (2 * s₀ + lam₀) - 1) := by ring
    have hmul : 0 ≤ t₀ * (s₀ * t₀ - (2 * s₀ + lam₀) - 1) := by linarith
    have hneg_ge : 0 ≤ s₀ * t₀ - (2 * s₀ + lam₀) - 1 := nonneg_of_mul_nonneg_right hmul ht₀_pos
    linarith

/-! ### TLDR-DRO Comparison and Worst-Case Ratio (`sec:asym-exp`, `eq:tldr-dro`) -/

/-- Feasibility predicate for the TLDR-DRO benchmark problem (`eq:tldr-dro`). -/
def tldrDroFeasible {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (A : Matrix (Fin Nx) (Fin N) ℝ) (x : Fin Nx → ℝ) (v : Fin N → ℝ) : Prop :=
  x ∈ firstStageSet G b ∧ (∀ j, 0 ≤ v j) ∧ ∀ i, (A *ᵥ v) i ≤ x i

theorem tldrDroFeasible_def {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (A : Matrix (Fin Nx) (Fin N) ℝ) (x : Fin Nx → ℝ) (v : Fin N → ℝ) :
    tldrDroFeasible G b A x v =
      (x ∈ firstStageSet G b ∧ (∀ j, 0 ≤ v j) ∧ ∀ i, (A *ᵥ v) i ≤ x i) := rfl

@[simp, grind =]
theorem tldrDroFeasible_iff {K Nx N : ℕ} {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {A : Matrix (Fin Nx) (Fin N) ℝ} {x : Fin Nx → ℝ} {v : Fin N → ℝ} :
    tldrDroFeasible G b A x v ↔
      x ∈ firstStageSet G b ∧ (∀ j, 0 ≤ v j) ∧ ∀ i, (A *ᵥ v) i ≤ x i := Iff.rfl

namespace tldrDroFeasible

variable {K Nx N : ℕ} {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
  {A : Matrix (Fin Nx) (Fin N) ℝ} {x : Fin Nx → ℝ} {v : Fin N → ℝ}

theorem mem_firstStageSet (h : tldrDroFeasible G b A x v) : x ∈ firstStageSet G b := h.1

theorem v_nonneg (h : tldrDroFeasible G b A x v) (j : Fin N) : 0 ≤ v j := h.2.1 j

theorem mulVec_v_le (h : tldrDroFeasible G b A x v) (i : Fin Nx) : (A *ᵥ v) i ≤ x i := h.2.2 i

theorem to_tldrFeasible (h : tldrDroFeasible G b A x v) :
    tldrFeasible A (1 : Matrix (Fin N) (Fin N) ℝ) x v (1 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨h.v_nonneg, one_matrix_nonneg, h.mulVec_v_le, fun k k' ↦ by simp⟩

end tldrDroFeasible

theorem zero_tldrDroFeasible {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) {b : Fin K → ℝ}
    (A : Matrix (Fin Nx) (Fin N) ℝ) (hb : ∀ k, 0 ≤ b k) :
    tldrDroFeasible G b A 0 0 :=
  ⟨zero_mem_firstStageSet G hb, fun _ ↦ le_rfl,
    fun _ ↦ by simp only [Matrix.mulVec_zero, Pi.zero_apply, le_rfl]⟩

/-- Optimal objective value of the TLDR-DRO benchmark problem (`eq:tldr-dro`). -/
noncomputable def tldrDroVal {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin N → ℝ) (A : Matrix (Fin Nx) (Fin N) ℝ) (ρ : RiskFamily N)
    (amb : Set (Measure (DemandVec N))) : ℝ :=
  sInf ((fun xv : (Fin Nx → ℝ) × (Fin N → ℝ) ↦
    tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1) ''
      {xv | tldrDroFeasible G b A xv.1 xv.2})

theorem tldrDroVal_def {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin N → ℝ) (A : Matrix (Fin Nx) (Fin N) ℝ) (ρ : RiskFamily N)
    (amb : Set (Measure (DemandVec N))) :
    tldrDroVal G b c p A ρ amb =
      sInf ((fun xv : (Fin Nx → ℝ) × (Fin N → ℝ) ↦
        tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1) ''
          {xv | tldrDroFeasible G b A xv.1 xv.2}) := rfl

/-- Optimality predicate for the TLDR-DRO benchmark problem (`eq:tldr-dro`). -/
def IsTldrDroMin {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin N → ℝ) (A : Matrix (Fin Nx) (Fin N) ℝ) (ρ : RiskFamily N)
    (amb : Set (Measure (DemandVec N))) (xv : (Fin Nx → ℝ) × (Fin N → ℝ)) : Prop :=
  tldrDroFeasible G b A xv.1 xv.2 ∧
    ∀ xv' : (Fin Nx → ℝ) × (Fin N → ℝ), tldrDroFeasible G b A xv'.1 xv'.2 →
      tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1 ≤
        tldrCost c p ρ amb xv'.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv'.1

theorem isTldrDroMin_def {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin N → ℝ) (A : Matrix (Fin Nx) (Fin N) ℝ) (ρ : RiskFamily N)
    (amb : Set (Measure (DemandVec N))) (xv : (Fin Nx → ℝ) × (Fin N → ℝ)) :
    IsTldrDroMin G b c p A ρ amb xv =
      (tldrDroFeasible G b A xv.1 xv.2 ∧
        ∀ xv' : (Fin Nx → ℝ) × (Fin N → ℝ), tldrDroFeasible G b A xv'.1 xv'.2 →
          tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1 ≤
            tldrCost c p ρ amb xv'.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv'.1) := rfl

@[simp, grind =]
theorem isTldrDroMin_iff {K Nx N : ℕ} {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin N → ℝ} {A : Matrix (Fin Nx) (Fin N) ℝ} {ρ : RiskFamily N}
    {amb : Set (Measure (DemandVec N))} {xv : (Fin Nx → ℝ) × (Fin N → ℝ)} :
    IsTldrDroMin G b c p A ρ amb xv ↔
      tldrDroFeasible G b A xv.1 xv.2 ∧
        ∀ xv' : (Fin Nx → ℝ) × (Fin N → ℝ), tldrDroFeasible G b A xv'.1 xv'.2 →
          tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1 ≤
            tldrCost c p ρ amb xv'.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv'.1 := Iff.rfl

namespace IsTldrDroMin

variable {K Nx N : ℕ} {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
  {c : Fin Nx → ℝ} {p : Fin N → ℝ} {A : Matrix (Fin Nx) (Fin N) ℝ} {ρ : RiskFamily N}
  {amb : Set (Measure (DemandVec N))} {xv : (Fin Nx → ℝ) × (Fin N → ℝ)}

theorem mem_feasible (h : IsTldrDroMin G b c p A ρ amb xv) :
    tldrDroFeasible G b A xv.1 xv.2 := h.1

theorem le_obj (h : IsTldrDroMin G b c p A ρ amb xv) {xv' : (Fin Nx → ℝ) × (Fin N → ℝ)}
    (hxv' : tldrDroFeasible G b A xv'.1 xv'.2) :
    tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1 ≤
      tldrCost c p ρ amb xv'.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv'.1 := h.2 xv' hxv'

theorem obj_eq_val (h : IsTldrDroMin G b c p A ρ amb xv) :
    tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1 =
      tldrDroVal G b c p A ρ amb := by
  rw [tldrDroVal_def]
  exact (show IsLeast ((fun xv' : (Fin Nx → ℝ) × (Fin N → ℝ) ↦
      tldrCost c p ρ amb xv'.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv'.1) ''
        {xv' | tldrDroFeasible G b A xv'.1 xv'.2})
      (tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1) from
    ⟨⟨xv, h.mem_feasible, rfl⟩, by
      rintro _ ⟨xv', hxv', rfl⟩; exact h.le_obj hxv'⟩).csInf_eq.symm

end IsTldrDroMin

theorem bddBelow_tldrDroObj {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    {c : Fin Nx → ℝ} (hc : ∀ i, 0 ≤ c i) {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j)
    (A : Matrix (Fin Nx) (Fin N) ℝ) {ρ : RiskFamily N} (hρ : RiskMeasureAssumption ρ)
    {amb : Set (Measure (DemandVec N))} (hamb_ne : amb.Nonempty)
    (hamb : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet N)ᶜ = 0) :
    BddBelow ((fun xv : (Fin Nx → ℝ) × (Fin N → ℝ) ↦
      tldrCost c p ρ amb xv.2 (1 : Matrix (Fin N) (Fin N) ℝ) xv.1) ''
        {xv | tldrDroFeasible G b A xv.1 xv.2}) := by
  obtain ⟨P₀, hP₀_mem⟩ := hamb_ne
  obtain ⟨hP₀, hP₀_supp⟩ := hamb P₀ hP₀_mem
  refine ⟨ρ P₀ (fun d ↦ -(p ⬝ᵥ d)), ?_⟩
  rintro _ ⟨⟨x, v⟩, hfeas, rfl⟩
  have hcx : 0 ≤ c ⬝ᵥ x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ((mem_firstStageSet_iff.mp hfeas.1).1 i)
  have hbdd_P : BddAbove
      ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d))) ''
        amb) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, hP_mem, rfl⟩
    obtain ⟨hP, hP_supp⟩ := hamb P hP_mem
    have hle0 : (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin N) (Fin N) ℝ) d)) ≤ᵐ[P] 0 := by
      filter_upwards [ae_iff.mpr hP_supp] with d hd
      rw [Pi.zero_apply, neg_nonpos, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hp j) (tldrPolicy_nonneg hfeas.v_nonneg one_matrix_nonneg hd j)
    exact (rho_mono_ae hρ hP
      (measurable_neg_dotProduct_tldrPolicy p v (1 : Matrix (Fin N) (Fin N) ℝ))
      (memLp_neg_dotProduct_tldrPolicy p v (1 : Matrix (Fin N) (Fin N) ℝ) hP)
      measurable_zero MemLp.zero hle0).trans_eq (rho_zero hρ hP)
  have hrho_le := bddBelow_tldrRiskImage_of_identity hp hρ hP₀ hP₀_supp v
  have hsup := le_csSup hbdd_P ⟨P₀, hP₀_mem, rfl⟩
  dsimp only
  rw [tldrCost_def]
  linarith

/-- Any TLDR-DRO feasible pair `(x, v)` upper bounds the TLDR-DRO optimal value `tldrDroVal`. -/
theorem tldrDroVal_le_tldrCost {K Nx N : ℕ} {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin N → ℝ} {A : Matrix (Fin Nx) (Fin N) ℝ} {ρ : RiskFamily N}
    {amb : Set (Measure (DemandVec N))}
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hρ : RiskMeasureAssumption ρ)
    (hamb_ne : amb.Nonempty)
    (hamb : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet N)ᶜ = 0)
    {x : Fin Nx → ℝ} {v : Fin N → ℝ} (hfeas : tldrDroFeasible G b A x v) :
    tldrDroVal G b c p A ρ amb ≤
      tldrCost c p ρ amb v (1 : Matrix (Fin N) (Fin N) ℝ) x := by
  rw [tldrDroVal_def]
  exact csInf_le (bddBelow_tldrDroObj G b hc hp A hρ hamb_ne hamb) ⟨(x, v), hfeas, rfl⟩

/-- Worst-case ratio `C(x, y) / C_TLDR` comparing a feasible TLDR solution `(x, v)` against the
TLDR-DRO benchmark value (`sec:asym-exp`). -/
noncomputable def worstCaseRatio {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin N → ℝ) (A : Matrix (Fin Nx) (Fin N) ℝ) (ρ : RiskFamily N)
    (amb : Set (Measure (DemandVec N))) (x : Fin Nx → ℝ) (v : Fin N → ℝ) : ℝ :=
  tldrCost c p ρ amb v (1 : Matrix (Fin N) (Fin N) ℝ) x / tldrDroVal G b c p A ρ amb

theorem worstCaseRatio_def {K Nx N : ℕ} (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin N → ℝ) (A : Matrix (Fin Nx) (Fin N) ℝ) (ρ : RiskFamily N)
    (amb : Set (Measure (DemandVec N))) (x : Fin Nx → ℝ) (v : Fin N → ℝ) :
    worstCaseRatio G b c p A ρ amb x v =
      tldrCost c p ρ amb v (1 : Matrix (Fin N) (Fin N) ℝ) x / tldrDroVal G b c p A ρ amb := rfl

/-- On profitable instances with `tldrDroVal < 0`, the worst-case ratio is bounded above by `1`
(`sec:asym-exp`). -/
theorem worstCaseRatio_le_one {K Nx N : ℕ} {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin N → ℝ} {A : Matrix (Fin Nx) (Fin N) ℝ} {ρ : RiskFamily N}
    {amb : Set (Measure (DemandVec N))}
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hρ : RiskMeasureAssumption ρ)
    (hamb_ne : amb.Nonempty)
    (hamb : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet N)ᶜ = 0)
    {x : Fin Nx → ℝ} {v : Fin N → ℝ} (hfeas : tldrDroFeasible G b A x v)
    (htldr_neg : tldrDroVal G b c p A ρ amb < 0) :
    worstCaseRatio G b c p A ρ amb x v ≤ 1 := by
  rw [worstCaseRatio_def, div_le_iff_of_neg htldr_neg]
  simpa only [one_mul] using tldrDroVal_le_tldrCost hc hp hρ hamb_ne hamb hfeas

/-! ### Appendix B.1: Assemble-to-Order (ATO) with Product Substitution (`sec:ato`) -/

/-- Block demand-aggregation matrix `H` for the assemble-to-order problem with product
substitution (`sec:ato`). -/
def atoBlockMatrix {Nd : ℕ} (segSize : Fin Nd → ℕ) :
    Matrix (Fin Nd) (Fin (∑ i, segSize i)) ℝ :=
  Matrix.of fun i j ↦ if (finSigmaFinEquiv.symm j).1 = i then 1 else 0

theorem atoBlockMatrix_def {Nd : ℕ} (segSize : Fin Nd → ℕ) :
    atoBlockMatrix segSize =
      Matrix.of fun i j ↦ if (finSigmaFinEquiv.symm j).1 = i then 1 else 0 := rfl

@[simp, grind =]
theorem atoBlockMatrix_apply {Nd : ℕ} (segSize : Fin Nd → ℕ)
    (i : Fin Nd) (j : Fin (∑ k, segSize k)) :
    atoBlockMatrix segSize i j = if (finSigmaFinEquiv.symm j).1 = i then 1 else 0 := rfl

theorem atoBlockMatrix_nonneg {Nd : ℕ} (segSize : Fin Nd → ℕ) :
    ∀ i j, 0 ≤ atoBlockMatrix segSize i j := fun i j ↦ by
  simp only [atoBlockMatrix_apply]
  split_ifs <;> norm_num

/-- Every column of `atoBlockMatrix segSize` has a unique nonzero entry, verifying Assumption 3(i)
for the ATO capacity management problem with product substitution (`sec:ato`). -/
theorem hasUniqueNonzeroPerCol_atoBlockMatrix {Nd : ℕ} (segSize : Fin Nd → ℕ) :
    HasUniqueNonzeroPerCol (atoBlockMatrix segSize) := fun j ↦ by
  refine ⟨(finSigmaFinEquiv.symm j).1, ?_, fun i hi ↦ ?_⟩
  · simp
  · by_contra hne
    exact hi (by simp [Ne.symm hne])

/-- Appendix B.1 (`sec:ato`): for any `y ≥ 0` and `z : DemandVec Nd` satisfying
`atoBlockMatrix segSize *ᵥ y ≤ z`, there exists an explicit nonnegative matrix `U` with
`atoBlockMatrix segSize * U ≤ 1` and `y ≤ U *ᵥ z`. -/
theorem exists_tldrMatrix_of_atoBlockMatrix {Nd : ℕ} (segSize : Fin Nd → ℕ)
    {y : Fin (∑ i, segSize i) → ℝ} (hy : ∀ j, 0 ≤ y j) {z : DemandVec Nd}
    (hHy : ∀ i, (atoBlockMatrix segSize *ᵥ y) i ≤ z i) :
    ∃ U : Matrix (Fin (∑ i, segSize i)) (Fin Nd) ℝ,
      (∀ j i, 0 ≤ U j i) ∧
      (∀ i i', (atoBlockMatrix segSize * U) i i' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) i i') ∧
      (∀ j, y j ≤ (U *ᵥ z) j) := by
  let H := atoBlockMatrix segSize
  let segSum : Fin Nd → ℝ := fun i ↦ (H *ᵥ y) i
  let U : Matrix (Fin (∑ i, segSize i)) (Fin Nd) ℝ := Matrix.of fun j i ↦
    if (finSigmaFinEquiv.symm j).1 = i then
      if 0 < segSum i then y j / segSum i else 0
    else 0
  have hsegSum_nonneg : ∀ i, 0 ≤ segSum i := fun i ↦ by
    dsimp only [segSum]
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (atoBlockMatrix_nonneg segSize i j) (hy j)
  refine ⟨U, fun j i ↦ ?_, fun i i' ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [U, Matrix.of_apply]
    split_ifs with _ hpos
    · exact div_nonneg (hy j) hpos.le
    · exact le_rfl
    · exact le_rfl
  · rw [Matrix.mul_apply]
    by_cases hii' : i = i'
    · subst hii'
      rw [Matrix.one_apply_eq]
      by_cases hpos : 0 < segSum i
      · have hsum_eq : ∑ j, H i j * U j i =
            (∑ j : Fin (∑ k, segSize k),
              if (finSigmaFinEquiv.symm j).1 = i then y j else 0) / segSum i := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [H, U, Matrix.of_apply, atoBlockMatrix_apply]
          split_ifs with hji
          · ring
          · simp
        have hnum : (∑ j : Fin (∑ k, segSize k),
            if (finSigmaFinEquiv.symm j).1 = i then y j else 0) = segSum i := by
          simp only [segSum, H, Matrix.mulVec, dotProduct, atoBlockMatrix_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hsum_eq, hnum, div_self hpos.ne']
      · refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans_le zero_le_one
        dsimp only [H, U, Matrix.of_apply, atoBlockMatrix_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]
        simp
    · rw [Matrix.one_apply_ne hii']
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).le
      dsimp only [H, U, Matrix.of_apply, atoBlockMatrix_apply]
      split_ifs with hj1 hj2
      · exact absurd (hj1.symm.trans hj2) hii'
      all_goals simp
  · let i₀ := (finSigmaFinEquiv.symm j).1
    have hmul : (U *ᵥ z) j = U j i₀ * z i₀ := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      dsimp only [U, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hii₀), zero_mul]
    rw [hmul]
    by_cases hpos : 0 < segSum i₀
    · have hU_eq : U j i₀ = y j / segSum i₀ := by
        dsimp only [U, Matrix.of_apply]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : (finSigmaFinEquiv.symm j).1 = i₀) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
      rw [hU_eq, div_mul_eq_mul_div]
      exact le_div_iff₀ hpos |>.mpr (mul_le_mul_of_nonneg_left (hHy i₀) (hy j))
    · have hseg0 : segSum i₀ = 0 := le_antisymm (not_lt.mp hpos) (hsegSum_nonneg i₀)
      have hy_le : y j ≤ segSum i₀ := by
        have hsingle := Finset.single_le_sum
          (f := fun j' ↦ H i₀ j' * y j')
          (fun j' _ ↦ mul_nonneg (atoBlockMatrix_nonneg segSize i₀ j') (hy j'))
          (Finset.mem_univ j)
        have hHj : H i₀ j = 1 := by simp [H, i₀]
        simpa [segSum, Matrix.mulVec, dotProduct, hHj] using hsingle
      have hy0 : y j = 0 := le_antisymm (hy_le.trans_eq hseg0) (hy j)
      have hU0 : U j i₀ = 0 := by
        dsimp only [U, Matrix.of_apply]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : (finSigmaFinEquiv.symm j).1 = i₀) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]
      rw [hy0, hU0, zero_mul]

/-! ### Appendix B.2: Two-Echelon Inventory Problem (`appendix:inventory`) -/

/-- Store-product incidence matrix `A` for the two-echelon single-warehouse inventory problem
(`appendix:inventory`). -/
def inventoryTopologyMatrix {Ns Nx : ℕ} (storeCount : Fin Ns → ℕ)
    (prodAt : (i : Fin Ns) → Fin (storeCount i) → Fin Nx) :
    Matrix (Fin Nx) (Fin (∑ i, storeCount i)) ℝ :=
  Matrix.of fun k j ↦
    let p := finSigmaFinEquiv.symm j
    if prodAt p.1 p.2 = k then 1 else 0

theorem inventoryTopologyMatrix_def {Ns Nx : ℕ} (storeCount : Fin Ns → ℕ)
    (prodAt : (i : Fin Ns) → Fin (storeCount i) → Fin Nx) :
    inventoryTopologyMatrix storeCount prodAt = Matrix.of fun k j ↦
      let p := finSigmaFinEquiv.symm j
      if prodAt p.1 p.2 = k then 1 else 0 := rfl

@[simp, grind =]
theorem inventoryTopologyMatrix_apply {Ns Nx : ℕ} (storeCount : Fin Ns → ℕ)
    (prodAt : (i : Fin Ns) → Fin (storeCount i) → Fin Nx)
    (k : Fin Nx) (j : Fin (∑ i, storeCount i)) :
    inventoryTopologyMatrix storeCount prodAt k j =
      if prodAt (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 = k then 1 else 0 :=
  rfl

theorem inventoryTopologyMatrix_nonneg {Ns Nx : ℕ} (storeCount : Fin Ns → ℕ)
    (prodAt : (i : Fin Ns) → Fin (storeCount i) → Fin Nx) :
    ∀ k j, 0 ≤ inventoryTopologyMatrix storeCount prodAt k j := fun k j ↦ by
  simp only [inventoryTopologyMatrix_apply]
  split_ifs <;> norm_num

/-- Each column of `inventoryTopologyMatrix` has unit column sum, reflecting that each
store-product pair corresponds to a single warehouse product. -/
theorem inventoryTopologyMatrix_col_sum {Ns Nx : ℕ} (storeCount : Fin Ns → ℕ)
    (prodAt : (i : Fin Ns) → Fin (storeCount i) → Fin Nx)
    (j : Fin (∑ i, storeCount i)) :
    ∑ k : Fin Nx, inventoryTopologyMatrix storeCount prodAt k j = 1 := by
  simp [inventoryTopologyMatrix_apply]

/-- Appendix B.2 (`appendix:inventory`): the identity matrix `1` satisfies Assumption 3(i)
(`HasUniqueNonzeroPerCol`) in the two-echelon single-warehouse inventory problem. -/
theorem hasUniqueNonzeroPerCol_one (N : ℕ) :
    HasUniqueNonzeroPerCol (1 : Matrix (Fin N) (Fin N) ℝ) := fun j ↦ by
  refine ⟨j, by simp, fun i hi ↦ ?_⟩
  by_contra hne
  exact hi (Matrix.one_apply_ne hne)

/-! ### Non-Vacuity Witnesses -/

/-- Concrete non-degenerate witness for Proposition 6 (`wc_expected_loss_eq_sInf_socp`): for
`N = 1, μ = ![2], σ = ![1], p = ![3], v = ![2]`, both the primal supremum and the dual SOCP
infimum equal `-9 / 2` and are attained. -/
theorem socp_non_vacuity_witness :
    let μ : DemandVec 1 := WithLp.toLp 2 ![2]
    let σ : DemandVec 1 := WithLp.toLp 2 ![1]
    let p : Fin 1 → ℝ := ![3]
    let v : Fin 1 → ℝ := ![2]
    let lam : Fin 1 → ℝ := ![-9 / 2]
    let s : Fin 1 → ℝ := ![3 / 4]
    let r : Fin 1 → ℝ := ![3 / 4]
    IsSocDualFeasible p v lam s r 0 0 ∧
      socDualObj μ.ofLp σ.ofLp lam s r = -9 / 2 ∧
      sSup ((fun P ↦ ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d) ∂P) ''
          momentAmbiguitySet μ σ) = -9 / 2 := by
  let μ : DemandVec 1 := WithLp.toLp 2 ![2]
  let σ : DemandVec 1 := WithLp.toLp 2 ![1]
  let p : Fin 1 → ℝ := ![3]
  let v : Fin 1 → ℝ := ![2]
  let lam : Fin 1 → ℝ := ![-9 / 2]
  let s : Fin 1 → ℝ := ![3 / 4]
  let r : Fin 1 → ℝ := ![3 / 4]
  have hfeas : IsSocDualFeasible p v lam s r 0 0 := by
    rw [isSocDualFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i; norm_num [s],
      fun i ↦ le_rfl, fun i ↦ le_rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      rw [mem_secondOrderCone_fin2_iff]
      norm_num [s, r, p, v, lam]
    · fin_cases i
      rw [mem_secondOrderCone_fin2_iff]
      norm_num [s, r, p, lam]
  have hobj : socDualObj μ.ofLp σ.ofLp lam s r = -9 / 2 := by
    norm_num [socDualObj, μ, σ, lam, s, r]
  let P₀ : Measure (DemandVec 1) :=
    ProbabilityTheory.bernoulliMeasure (WithLp.toLp 2 ![3]) (WithLp.toLp 2 ![1])
      ⟨1 / 2, by norm_num, by norm_num⟩
  have hP₀_mem : P₀ ∈ momentAmbiguitySet μ σ := by
    rw [mem_momentAmbiguitySet_iff]
    refine ⟨isFiniteSecondMomentProb_bernoulliMeasure _ _ _, ?_, ?_, fun i ↦ ?_⟩
    · refine bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_nonnegDemandSet 1).compl
        ?_ ?_
      · exact not_not.mpr (mem_nonnegDemandSet_iff.mpr fun i ↦ by fin_cases i; norm_num)
      · exact not_not.mpr (mem_nonnegDemandSet_iff.mpr fun i ↦ by fin_cases i; norm_num)
    · rw [integral_bernoulliMeasure]
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [μ]
      norm_num
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [integral_bernoulliMeasure _ _ _ (fun d : DemandVec 1 ↦ (d 0 - μ 0) ^ 2)]
      simp [μ, σ]
      norm_num
  have hP₀_val :
      ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d) ∂P₀ = -9 / 2 := by
    rw [integral_bernoulliMeasure _ _ _
      (fun d : DemandVec 1 ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d))]
    simp [dotProduct, tldrPolicy_apply, Matrix.one_mulVec, p, v]
    norm_num
  have hupper : ∀ z ∈
      (fun P ↦ ∫ d, -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 1) (Fin 1) ℝ) d) ∂P) ''
        momentAmbiguitySet μ σ, z ≤ -9 / 2 := by
    rintro _ ⟨P, hP, rfl⟩
    exact (integral_neg_tldrPolicy_le_socDualObj hP hfeas).trans_eq hobj
  refine ⟨hfeas, hobj, le_antisymm (csSup_le ⟨_, ⟨P₀, hP₀_mem, rfl⟩⟩ hupper)
    (hP₀_val.symm.trans_le (le_csSup ⟨-9 / 2, hupper⟩ ⟨P₀, hP₀_mem, rfl⟩))⟩

/-- Concrete non-vacuity witness for `atoBlockMatrix` (`sec:ato`) and `worstCaseRatio_le_one` on
the two-echelon inventory matrix (`appendix:inventory`). -/
theorem inventory_wcr_non_vacuity_witness :
    let segSize : Fin 2 → ℕ := ![2, 1]
    let storeCount : Fin 2 → ℕ := ![1, 1]
    let prodAt : (i : Fin 2) → Fin (storeCount i) → Fin 1 := fun _ _ ↦ 0
    let A := inventoryTopologyMatrix storeCount prodAt
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![2]
    let c : Fin 1 → ℝ := ![1]
    let p : Fin 2 → ℝ := ![4, 5]
    let amb := momentAmbiguitySet (WithLp.toLp 2 ![2, 2]) (WithLp.toLp 2 ![0, 0])
    let x : Fin 1 → ℝ := ![2]
    let v : Fin 2 → ℝ := ![1, 1]
    HasUniqueNonzeroPerCol (atoBlockMatrix segSize) ∧
      HasUniqueNonzeroPerCol (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      tldrDroFeasible G b A x v ∧
      tldrDroVal G b c p A expectationRisk amb < 0 ∧
      worstCaseRatio G b c p A expectationRisk amb x v ≤ 1 := by
  let segSize : Fin 2 → ℕ := ![2, 1]
  let storeCount : Fin 2 → ℕ := ![1, 1]
  let prodAt : (i : Fin 2) → Fin (storeCount i) → Fin 1 := fun _ _ ↦ 0
  let A := inventoryTopologyMatrix storeCount prodAt
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := ![2]
  let c : Fin 1 → ℝ := ![1]
  let p : Fin 2 → ℝ := ![4, 5]
  let μ : DemandVec 2 := WithLp.toLp 2 ![2, 2]
  let σ : DemandVec 2 := WithLp.toLp 2 ![0, 0]
  let amb := momentAmbiguitySet μ σ
  let x : Fin 1 → ℝ := ![2]
  let v : Fin 2 → ℝ := ![1, 1]
  have hmu : μ ∈ nonnegDemandSet 2 := mem_nonnegDemandSet_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num [μ]
  have hfeas : tldrDroFeasible G b A x v := by
    refine ⟨⟨fun i ↦ by fin_cases i; norm_num [x], fun k ↦ ?_⟩, ?_, fun i ↦ ?_⟩
    · fin_cases k; norm_num [G, x, b]
    · change ∀ j : Fin 2, 0 ≤ v j
      intro j
      fin_cases j <;> norm_num [v]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Matrix.mulVec, dotProduct, A, inventoryTopologyMatrix_apply, prodAt,
        ↓reduceIte, one_mul]
      change (∑ j : Fin 2, v j) ≤ x 0
      rw [Fin.sum_univ_two]
      norm_num [v, x]
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i; norm_num [c]
  have hp : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hρ := riskMeasureAssumption_expectationRisk 2
  have hamb_ne : amb.Nonempty := ⟨Measure.dirac μ, dirac_mem_momentAmbiguitySet σ hmu⟩
  have hamb : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet 2)ᶜ = 0 :=
    fun _ hP ↦ ⟨momentAmbiguitySet.isFiniteSecondMomentProb hP,
      momentAmbiguitySet.support_null hP⟩
  have hcost_neg : tldrCost c p expectationRisk amb v (1 : Matrix (Fin 2) (Fin 2) ℝ) x < 0 := by
    have hcx : c ⬝ᵥ x = 2 := by simp [dotProduct, c, x]
    have hsup_le : sSup ((fun P ↦ expectationRisk P
        (fun d ↦ -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 2) (Fin 2) ℝ) d))) '' amb) ≤ -9 := by
      refine csSup_le (hamb_ne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      have hP2 := momentAmbiguitySet.isFiniteSecondMomentProb hP
      have : IsProbabilityMeasure P := hP2.isProbabilityMeasure
      have hae : ∀ j : Fin 2, (fun d : DemandVec 2 ↦ d j) =ᵐ[P] fun _ ↦ μ j := fun j ↦ by
        have hvar0 : ∫ d : DemandVec 2, (d j - μ j) ^ 2 ∂P = 0 := by
          have hle0 := momentAmbiguitySet.integral_sq_sub_coord_le hP j
          have hσ0 : σ j ^ 2 = 0 := by fin_cases j <;> norm_num [σ]
          exact le_antisymm (hle0.trans_eq hσ0) (integral_nonneg fun d ↦ sq_nonneg _)
        have hsq_int : Integrable (fun d : DemandVec 2 ↦ (d j - μ j) ^ 2) P :=
          ((hP2.memLp_coord j).sub (memLp_const (μ j))).integrable_sq
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun d ↦ sq_nonneg _) hsq_int).mp hvar0
        filter_upwards [hae0] with d hd
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
      have hae_val : (fun d : DemandVec 2 ↦
          -(p ⬝ᵥ tldrPolicy v (1 : Matrix (Fin 2) (Fin 2) ℝ) d)) =ᵐ[P] fun _ ↦ (-9 : ℝ) := by
        filter_upwards [hae 0, hae 1] with d hd0 hd1
        have hμ0 : μ 0 = 2 := rfl
        have hμ1 : μ 1 = 2 := rfl
        simp [dotProduct, tldrPolicy_apply, Matrix.one_mulVec, p, v, hd0, hd1, hμ0, hμ1]
        norm_num
      dsimp only
      rw [expectationRisk_def, integral_congr_ae hae_val, integral_const]
      simp
    rw [tldrCost_def]
    linarith
  have hval_neg : tldrDroVal G b c p A expectationRisk amb < 0 :=
    (tldrDroVal_le_tldrCost hc hp hρ hamb_ne hamb hfeas).trans_lt hcost_neg
  exact ⟨hasUniqueNonzeroPerCol_atoBlockMatrix segSize, hasUniqueNonzeroPerCol_one 2,
    hfeas, hval_neg, worstCaseRatio_le_one hc hp hρ hamb_ne hamb hfeas hval_neg⟩

end Papers.arxiv_2412_17257
