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

public import Papers.arxiv_2412_17257.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Moment-Based Ambiguity Sets and Two-Point Mechanism (`arXiv:2412.17257`, Section 4)

This module formalizes the moment-based ambiguity set (Assumption 2), the Taylor's-law scaling
scheme, the two-point mechanism `M_{ς, τ}`, the expectation-LP lower bound (Proposition 1), the
repaired truncated linear decision rule (TLDR) feasibility characterization and counterexamples
(Proposition 2), positive homogeneity of the expectation LP (Lemma 1), the worst-case risk upper
bound for positive-part losses (Lemma 2), and the TLDR loss upper bound (Proposition 3), all
proved under standard Lean axioms.

## Main declarations

* `momentAmbiguitySet`, `dirac_mem_momentAmbiguitySet`: moment-based ambiguity set `𝒜(μ, σ)`.
* `tauMax`, `twoPointLowLoc`, `twoPointHighLoc`, `twoPointMechanism`,
  `twoPointMechanism_mem_momentAmbiguitySet`: the two-point mechanism `M_{ς, τ}(θ^(k))`.
* `expectationLPVal_le_droOpt_moment`, `bddBelow_droObj_moment`: Proposition 1 (`V₀ ≤ OPT`).
* `tldrFeasible_canonicalZero_of_forall_secondStageFeasible`,
  `tldrFeasible_of_forall_secondStageFeasible`,
  `prop_HU_naive_converse_counterexample_v_pos_U_zero`,
  `prop_HU_naive_converse_counterexample_v_zero_U_pos`: repaired Proposition 2 and
  counterexamples.
* `expectationLPVal_smul_eq`: Lemma 1 (`V₀(kb, kμ) = k V₀(b, μ)`).
* `rho_dotProduct_posPart_le_moment`: Lemma 2 (worst-case risk upper bound).
* `tldrBar_trunc_eq_high`, `tldrCost_sub_tldrBarVal_le_moment_zero`,
  `tldrCost_sub_tldrBarVal_le_moment`: Proposition 3 (loss upper bound).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2412_17257

variable {K Nx Ny Nd : ℕ}

/-! ### Moment-based ambiguity set (Assumption 2, Eq. 6) -/

/-- Assumption 2 (Eq. 6): moment-based ambiguity set `𝒜(μ, σ)` consisting of finite-second-moment
probability measures supported on `ℝ₊^{Nd}` with mean `μ` and coordinatewise second-moment
upper bounds `σ_i²`. -/
def momentAmbiguitySet {Nd : ℕ} (μ σ : DemandVec Nd) : Set (Measure (DemandVec Nd)) :=
  {P | IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0 ∧
    (∫ d, d ∂P = μ) ∧ ∀ i : Fin Nd, ∫ d, (d i - μ i) ^ 2 ∂P ≤ σ i ^ 2}

theorem momentAmbiguitySet_def {Nd : ℕ} (μ σ : DemandVec Nd) :
    momentAmbiguitySet μ σ = {P | IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0 ∧
      (∫ d, d ∂P = μ) ∧ ∀ i : Fin Nd, ∫ d, (d i - μ i) ^ 2 ∂P ≤ σ i ^ 2} := rfl

@[simp, grind =]
theorem mem_momentAmbiguitySet_iff {Nd : ℕ} {μ σ : DemandVec Nd}
    {P : Measure (DemandVec Nd)} :
    P ∈ momentAmbiguitySet μ σ ↔ IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0 ∧
      (∫ d, d ∂P = μ) ∧ ∀ i : Fin Nd, ∫ d, (d i - μ i) ^ 2 ∂P ≤ σ i ^ 2 := Iff.rfl

namespace momentAmbiguitySet

theorem isFiniteSecondMomentProb {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) : IsFiniteSecondMomentProb P := hP.1

theorem isProbabilityMeasure {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) : IsProbabilityMeasure P := hP.1.isProbabilityMeasure

theorem support_null {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) : P (nonnegDemandSet Nd)ᶜ = 0 := hP.2.1

theorem ae_mem_nonnegDemandSet {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd :=
  ae_iff.mpr (support_null hP)

theorem integral_eq {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) : ∫ d, d ∂P = μ := hP.2.2.1

theorem integral_sq_sub_coord_le {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) (i : Fin Nd) :
    ∫ d, (d i - μ i) ^ 2 ∂P ≤ σ i ^ 2 := hP.2.2.2 i

theorem integral_coord_eq {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) (i : Fin Nd) : ∫ d, d i ∂P = μ i := by
  have : IsProbabilityMeasure P := isProbabilityMeasure hP
  have hint : Integrable id P := (isFiniteSecondMomentProb hP).memLp_id.integrable one_le_two
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  simpa only [EuclideanSpace.coe_proj, id_eq, integral_eq hP] using hcomm

theorem variance_coord_le {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) (i : Fin Nd) :
    variance (fun d : DemandVec Nd ↦ d i) P ≤ σ i ^ 2 := by
  have hmeas : Measurable (fun d : DemandVec Nd ↦ d i) :=
    (EuclideanSpace.proj i).continuous.measurable
  rw [variance_eq_integral hmeas.aemeasurable, integral_coord_eq hP i]
  exact integral_sq_sub_coord_le hP i

theorem mean_mem_nonnegDemandSet {Nd : ℕ} {μ σ : DemandVec Nd} {P : Measure (DemandVec Nd)}
    (hP : P ∈ momentAmbiguitySet μ σ) : μ ∈ nonnegDemandSet Nd := by
  have : IsProbabilityMeasure P := isProbabilityMeasure hP
  rw [mem_nonnegDemandSet_iff]
  intro i
  rw [← integral_coord_eq hP i]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_nonnegDemandSet hP] with d hd
  exact (mem_nonnegDemandSet_iff.mp hd) i

end momentAmbiguitySet

theorem dirac_mem_momentAmbiguitySet {Nd : ℕ} {μ : DemandVec Nd} (σ : DemandVec Nd)
    (hmu : μ ∈ nonnegDemandSet Nd) : Measure.dirac μ ∈ momentAmbiguitySet μ σ := by
  rw [mem_momentAmbiguitySet_iff]
  refine ⟨isFiniteSecondMomentProb_dirac μ, ?_, integral_dirac id μ, fun i ↦ ?_⟩
  · rw [Measure.dirac_apply' _ (measurableSet_nonnegDemandSet Nd).compl]
    simp [hmu]
  · rw [integral_dirac (fun d : DemandVec Nd ↦ (d i - μ i) ^ 2) μ]
    simp [sq_nonneg]

/-! ### Moment scaling and two-point mechanism (`eq:scaling`, `eq:Mall`) -/

theorem smul_mem_nonnegDemandSet {Nd : ℕ} {d : DemandVec Nd} (hd : d ∈ nonnegDemandSet Nd)
    {k : ℝ} (hk : 0 ≤ k) : k • d ∈ nonnegDemandSet Nd := by
  rw [mem_nonnegDemandSet_iff] at hd ⊢
  intro i
  exact mul_nonneg hk (hd i)

theorem rpow_half_le_self {k s : ℝ} (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) :
    k ^ (s / 2) ≤ k := by
  have hle : s / 2 ≤ 1 := by linarith [hs.2]
  exact (Real.rpow_le_rpow_of_exponent_le hk hle).trans_eq (Real.rpow_one k)

/-- Upper bound `τ_max = γ² / (1 + γ²)` for the high-demand atom weight in Eq. (8c),
where `γ = min_{i : ς_i > 0} μ_i / ς_i` (defaulting to `1` when `ς ≤ 0`). -/
noncomputable def tauMax {Nd : ℕ} (μ ς : DemandVec Nd) : ℝ :=
  @dite ℝ (∃ i : Fin Nd, 0 < ς i) (Classical.propDecidable _)
    (fun h ↦
      let S : Finset (Fin Nd) := Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)
      have hS : S.Nonempty :=
        let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let γ : ℝ := S.inf' hS (fun i ↦ μ i / ς i)
      γ ^ 2 / (1 + γ ^ 2))
    (fun _ ↦ 1)

theorem tauMax_nonneg {Nd : ℕ} (μ ς : DemandVec Nd) : 0 ≤ tauMax μ ς := by
  unfold tauMax
  split_ifs
  · positivity
  · exact zero_le_one

theorem tauMax_le_one {Nd : ℕ} (μ ς : DemandVec Nd) : tauMax μ ς ≤ 1 := by
  unfold tauMax
  split_ifs
  · dsimp only
    rw [div_le_one (by positivity)]
    linarith
  · exact le_rfl

theorem tauMax_lt_one_of_exists_pos {Nd : ℕ} (μ ς : DemandVec Nd)
    (h : ∃ i : Fin Nd, 0 < ς i) : tauMax μ ς < 1 := by
  unfold tauMax
  split_ifs
  dsimp only
  rw [div_lt_one (by positivity)]
  linarith

theorem sqrt_div_mul_le_of_le_tauMax {Nd : ℕ} {μ ς : DemandVec Nd}
    (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) (hpos : ∃ i : Fin Nd, 0 < ς i)
    {τ : ℝ} (hτ1 : τ ≤ tauMax μ ς) :
    τ < 1 ∧ ∀ i : Fin Nd, Real.sqrt (τ / (1 - τ)) * ς i ≤ μ i := by
  classical
  have hlt1 : τ < 1 := hτ1.trans_lt (tauMax_lt_one_of_exists_pos μ ς hpos)
  refine ⟨hlt1, fun i ↦ ?_⟩
  by_cases hi : 0 < ς i
  · let S : Finset (Fin Nd) := Finset.univ.filter (fun j : Fin Nd ↦ 0 < ς j)
    have hS : S.Nonempty :=
      let ⟨j, hj⟩ := hpos; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let γ : ℝ := S.inf' hS (fun j ↦ μ j / ς j)
    have hγ_nonneg : 0 ≤ γ := by
      refine Finset.le_inf' hS _ fun j hj ↦ ?_
      have hj_pos : 0 < ς j := (Finset.mem_filter.mp hj).2
      exact div_nonneg ((mem_nonnegDemandSet_iff.mp hmu) j) hj_pos.le
    have hτ_le : τ ≤ γ ^ 2 / (1 + γ ^ 2) := by
      unfold tauMax at hτ1
      split_ifs at hτ1
      exact hτ1
    have h1mτ : 0 < 1 - τ := sub_pos.mpr hlt1
    have hdiv_le : τ / (1 - τ) ≤ γ ^ 2 := by
      rw [div_le_iff₀ h1mτ]
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + γ ^ 2)).mp hτ_le
      linarith
    have hsqrt_le : Real.sqrt (τ / (1 - τ)) ≤ γ :=
      (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq hγ_nonneg)
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hγ_le : γ ≤ μ i / ς i := Finset.inf'_le (fun j ↦ μ j / ς j) hi_mem
    have hmul_le : Real.sqrt (τ / (1 - τ)) * ς i ≤ (μ i / ς i) * ς i :=
      mul_le_mul_of_nonneg_right (hsqrt_le.trans hγ_le) hi.le
    simpa only [div_mul_cancel₀ _ hi.ne'] using hmul_le
  · have hςi : ς i = 0 := le_antisymm (not_lt.mp hi) (hς i)
    rw [hςi, mul_zero]
    exact (mem_nonnegDemandSet_iff.mp hmu) i

/-- Low demand atom `d_l` of the two-point mechanism `M_{ς, τ}(θ^(k))` (Eq. 8b). -/
noncomputable def twoPointLowLoc {Nd : ℕ} (μ ς : DemandVec Nd) (τ s k : ℝ) : DemandVec Nd :=
  @ite (DemandVec Nd) (τ = 0 ∨ ς = 0) (Classical.propDecidable _)
    (k • μ) (k • μ - (Real.sqrt (τ / (1 - τ)) * k ^ (s / 2)) • ς)

theorem twoPointLowLoc_def {Nd : ℕ} (μ ς : DemandVec Nd) (τ s k : ℝ) :
    twoPointLowLoc μ ς τ s k =
      @ite (DemandVec Nd) (τ = 0 ∨ ς = 0) (Classical.propDecidable _)
        (k • μ) (k • μ - (Real.sqrt (τ / (1 - τ)) * k ^ (s / 2)) • ς) := rfl

/-- High demand atom `d_h` of the two-point mechanism `M_{ς, τ}(θ^(k))` (Eq. 8b). -/
noncomputable def twoPointHighLoc {Nd : ℕ} (μ ς : DemandVec Nd) (τ s k : ℝ) : DemandVec Nd :=
  @ite (DemandVec Nd) (τ = 0 ∨ ς = 0) (Classical.propDecidable _)
    (k • μ) (k • μ + (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2)) • ς)

theorem twoPointHighLoc_def {Nd : ℕ} (μ ς : DemandVec Nd) (τ s k : ℝ) :
    twoPointHighLoc μ ς τ s k =
      @ite (DemandVec Nd) (τ = 0 ∨ ς = 0) (Classical.propDecidable _)
        (k • μ) (k • μ + (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2)) • ς) := rfl

/-- Eq. (8a): two-point mechanism `M_{ς, τ}(θ^(k)) = (1 - τ) δ_{d_l} + τ δ_{d_h}`
(collapsing to `δ_{kμ}` when `τ = 0` or `ς = 0`). -/
noncomputable def twoPointMechanism {Nd : ℕ} (μ ς : DemandVec Nd) (τ s k : ℝ) :
    Measure (DemandVec Nd) :=
  @dite (Measure (DemandVec Nd)) (τ ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (fun h ↦
      @ite (Measure (DemandVec Nd)) (τ = 0 ∨ ς = 0) (Classical.propDecidable _)
        (Measure.dirac (k • μ))
        (ProbabilityTheory.bernoulliMeasure (twoPointHighLoc μ ς τ s k)
          (twoPointLowLoc μ ς τ s k) ⟨τ, h.1, h.2⟩))
    (fun _ ↦ Measure.dirac (k • μ))

theorem twoPointMechanism_def {Nd : ℕ} (μ ς : DemandVec Nd) (τ s k : ℝ) :
    twoPointMechanism μ ς τ s k =
      @dite (Measure (DemandVec Nd)) (τ ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun h ↦
          @ite (Measure (DemandVec Nd)) (τ = 0 ∨ ς = 0) (Classical.propDecidable _)
            (Measure.dirac (k • μ))
            (ProbabilityTheory.bernoulliMeasure (twoPointHighLoc μ ς τ s k)
              (twoPointLowLoc μ ς τ s k) ⟨τ, h.1, h.2⟩))
        (fun _ ↦ Measure.dirac (k • μ)) := rfl

theorem twoPointMechanism_zero_eq_dirac {Nd : ℕ} (μ ς : DemandVec Nd) (τ s k : ℝ)
    (h : τ = 0 ∨ ς = 0) : twoPointMechanism μ ς τ s k = Measure.dirac (k • μ) := by
  rw [twoPointMechanism_def]
  split_ifs <;> rfl

theorem twoPointMechanism_eq_bernoulli {Nd : ℕ} (μ ς : DemandVec Nd) {τ : ℝ} (s k : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hτ_ne : τ ≠ 0) (hς_ne : ς ≠ 0) :
    twoPointMechanism μ ς τ s k = ProbabilityTheory.bernoulliMeasure
      (twoPointHighLoc μ ς τ s k) (twoPointLowLoc μ ς τ s k) ⟨τ, hτ.1, hτ.2⟩ := by
  rw [twoPointMechanism_def]
  split_ifs with h
  · exact absurd h (not_or.mpr ⟨hτ_ne, hς_ne⟩)
  · rfl

theorem twoPointLowLoc_mem_nonnegDemandSet {Nd : ℕ} {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ1 : τ ≤ tauMax μ ς) :
    twoPointLowLoc μ ς τ s k ∈ nonnegDemandSet Nd := by
  rw [twoPointLowLoc_def]
  split_ifs with h
  · exact smul_mem_nonnegDemandSet hmu (by linarith)
  · rcases not_or.mp h with ⟨_, hς_ne⟩
    have hpos : ∃ i : Fin Nd, 0 < ς i := by
      by_contra hno
      push Not at hno
      apply hς_ne
      ext i
      exact le_antisymm (hno i) (hς i)
    obtain ⟨_, hsqrt⟩ := sqrt_div_mul_le_of_le_tauMax hmu hς hpos hτ1
    have hrpow_nonneg : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (by linarith) _
    have hrpow_le : k ^ (s / 2) ≤ k := rpow_half_le_self hk hs
    rw [mem_nonnegDemandSet_iff]
    intro i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_nonneg]
    have hnonneg : 0 ≤ Real.sqrt (τ / (1 - τ)) * ς i :=
      mul_nonneg (Real.sqrt_nonneg _) (hς i)
    calc
      Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i
          = k ^ (s / 2) * (Real.sqrt (τ / (1 - τ)) * ς i) := by ring
      _ ≤ k * (Real.sqrt (τ / (1 - τ)) * ς i) := mul_le_mul_of_nonneg_right hrpow_le hnonneg
      _ ≤ k * μ i := mul_le_mul_of_nonneg_left (hsqrt i) (by linarith)

theorem twoPointHighLoc_mem_nonnegDemandSet {Nd : ℕ} {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 0 ≤ k) (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) :
    twoPointHighLoc μ ς τ s k ∈ nonnegDemandSet Nd := by
  rw [twoPointHighLoc_def]
  split_ifs
  · exact smul_mem_nonnegDemandSet hmu hk
  · rw [mem_nonnegDemandSet_iff]
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ k * μ i := mul_nonneg hk ((mem_nonnegDemandSet_iff.mp hmu) i)
    have h2 : 0 ≤ Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hk _)) (hς i)
    linarith

theorem twoPointLowLoc_le_twoPointHighLoc {Nd : ℕ} {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 0 ≤ k) (hς : ∀ i, 0 ≤ ς i) :
    twoPointLowLoc μ ς τ s k ≤ twoPointHighLoc μ ς τ s k := by
  intro i
  change twoPointLowLoc μ ς τ s k i ≤ twoPointHighLoc μ ς τ s k i
  rw [twoPointLowLoc_def, twoPointHighLoc_def]
  split_ifs
  · exact le_rfl
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hk _)) (hς i)
    have h2 : 0 ≤ Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hk _)) (hς i)
    linarith

theorem isFiniteSecondMomentProb_twoPointMechanism {Nd : ℕ} (μ ς : DemandVec Nd)
    (τ s k : ℝ) : IsFiniteSecondMomentProb (twoPointMechanism μ ς τ s k) := by
  rw [twoPointMechanism_def]
  split_ifs
  · exact isFiniteSecondMomentProb_dirac _
  · exact isFiniteSecondMomentProb_bernoulliMeasure _ _ _
  · exact isFiniteSecondMomentProb_dirac _

theorem twoPointMechanism_support_null {Nd : ℕ} {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    (twoPointMechanism μ ς τ s k) (nonnegDemandSet Nd)ᶜ = 0 := by
  by_cases h : τ = 0 ∨ ς = 0
  · rw [twoPointMechanism_zero_eq_dirac μ ς τ s k h,
      Measure.dirac_apply' _ (measurableSet_nonnegDemandSet Nd).compl,
      Set.indicator_of_notMem (not_not.mpr (smul_mem_nonnegDemandSet hmu (by linarith)))]
  · have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ0, hτ1.trans (tauMax_le_one μ ς)⟩
    rcases not_or.mp h with ⟨hτ_ne, hς_ne⟩
    rw [twoPointMechanism_eq_bernoulli _ _ _ _ hτ_mem hτ_ne hς_ne]
    refine bernoulliMeasure_apply_of_notMem_of_notMem _
      (measurableSet_nonnegDemandSet Nd).compl ?_ ?_
    · exact not_not.mpr (twoPointHighLoc_mem_nonnegDemandSet (by linarith) hmu hς)
    · exact not_not.mpr (twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1)

theorem twoPointMechanism_mem_momentAmbiguitySet {Nd : ℕ} {μ σ ς : DemandVec Nd}
    {τ s k : ℝ} (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2)
    (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    twoPointMechanism μ ς τ s k ∈ momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ) := by
  by_cases h : τ = 0 ∨ ς = 0
  · rw [twoPointMechanism_zero_eq_dirac μ ς τ s k h]
    exact dirac_mem_momentAmbiguitySet _ (smul_mem_nonnegDemandSet hmu (by linarith))
  · rcases not_or.mp h with ⟨hτ_ne, hς_ne⟩
    have hpos : ∃ i : Fin Nd, 0 < ς i := by
      by_contra hno
      push Not at hno
      apply hς_ne
      ext i
      exact le_antisymm (hno i) (hς i)
    obtain ⟨hτ_lt1, _⟩ := sqrt_div_mul_le_of_le_tauMax hmu hς hpos hτ1
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne)
    have h1mτ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt1
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ0, hτ_lt1.le⟩
    let t : unitInterval := ⟨τ, hτ_mem.1, hτ_mem.2⟩
    let d_h := twoPointHighLoc μ ς τ s k
    let d_l := twoPointLowLoc μ ς τ s k
    have hd_h : d_h = k • μ + (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2)) • ς := by
      dsimp only [d_h, twoPointHighLoc_def]
      split_ifs; rfl
    have hd_l : d_l = k • μ - (Real.sqrt (τ / (1 - τ)) * k ^ (s / 2)) • ς := by
      dsimp only [d_l, twoPointLowLoc_def]
      split_ifs; rfl
    have hbal : τ * Real.sqrt ((1 - τ) / τ) = (1 - τ) * Real.sqrt (τ / (1 - τ)) := by
      have h1 : τ * Real.sqrt ((1 - τ) / τ) = Real.sqrt (τ * (1 - τ)) := by
        calc
          τ * Real.sqrt ((1 - τ) / τ) = Real.sqrt (τ ^ 2) * Real.sqrt ((1 - τ) / τ) := by
              rw [Real.sqrt_sq hτ0]
          _ = Real.sqrt (τ ^ 2 * ((1 - τ) / τ)) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (τ * (1 - τ)) := by congr 1; field_simp
      have h2 : (1 - τ) * Real.sqrt (τ / (1 - τ)) = Real.sqrt (τ * (1 - τ)) := by
        calc
          (1 - τ) * Real.sqrt (τ / (1 - τ)) =
              Real.sqrt ((1 - τ) ^ 2) * Real.sqrt (τ / (1 - τ)) := by
              rw [Real.sqrt_sq h1mτ_pos.le]
          _ = Real.sqrt ((1 - τ) ^ 2 * (τ / (1 - τ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (τ * (1 - τ)) := by congr 1; field_simp
      exact h1.trans h2.symm
    have hmean : ∫ d, d ∂(ProbabilityTheory.bernoulliMeasure d_h d_l t) = k • μ := by
      rw [integral_bernoulliMeasure]
      ext i
      simp only [t, hd_h, hd_l, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        τ * (k * μ i + Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i) +
            (1 - τ) * (k * μ i - Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i)
            = k * μ i + (τ * Real.sqrt ((1 - τ) / τ) - (1 - τ) * Real.sqrt (τ / (1 - τ))) *
                (k ^ (s / 2) * ς i) := by ring
        _ = k * μ i := by rw [hbal, sub_self, zero_mul, add_zero]
    rw [mem_momentAmbiguitySet_iff, twoPointMechanism_eq_bernoulli _ _ _ _ hτ_mem hτ_ne hς_ne]
    refine ⟨isFiniteSecondMomentProb_bernoulliMeasure _ _ _, ?_, hmean, fun i ↦ ?_⟩
    · refine bernoulliMeasure_apply_of_notMem_of_notMem t
        (measurableSet_nonnegDemandSet Nd).compl ?_ ?_
      · exact not_not.mpr (twoPointHighLoc_mem_nonnegDemandSet (by linarith) hmu hς)
      · exact not_not.mpr (twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1)
    · rw [integral_bernoulliMeasure _ _ _ (fun d : DemandVec Nd ↦ (d i - (k • μ) i) ^ 2)]
      change (t : ℝ) * (d_h i - (k • μ) i) ^ 2 +
          (1 - (t : ℝ)) * (d_l i - (k • μ) i) ^ 2 ≤ ((k ^ (s / 2)) • σ) i ^ 2
      rw [hd_h, hd_l]
      simp only [t, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        add_sub_cancel_left, sub_sub_cancel_left]
      have hsq1 : (Real.sqrt ((1 - τ) / τ)) ^ 2 = (1 - τ) / τ :=
        Real.sq_sqrt (div_nonneg h1mτ_pos.le hτ_pos.le)
      have hsq2 : (Real.sqrt (τ / (1 - τ))) ^ 2 = τ / (1 - τ) :=
        Real.sq_sqrt (div_nonneg hτ_pos.le h1mτ_pos.le)
      have hvar_eq :
          τ * (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i) ^ 2 +
              (1 - τ) * (-(Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i)) ^ 2 =
            (k ^ (s / 2) * ς i) ^ 2 := by
        calc
          τ * (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i) ^ 2 +
              (1 - τ) * (-(Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i)) ^ 2
              = (τ * (Real.sqrt ((1 - τ) / τ)) ^ 2 + (1 - τ) * (Real.sqrt (τ / (1 - τ))) ^ 2) *
                  (k ^ (s / 2) * ς i) ^ 2 := by ring
          _ = (τ * ((1 - τ) / τ) + (1 - τ) * (τ / (1 - τ))) * (k ^ (s / 2) * ς i) ^ 2 := by
              rw [hsq1, hsq2]
          _ = (k ^ (s / 2) * ς i) ^ 2 := by
              rw [mul_div_cancel₀ _ hτ_pos.ne', mul_div_cancel₀ _ h1mτ_pos.ne']
              ring
      rw [hvar_eq]
      have hk_nonneg : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (by linarith) _
      exact pow_le_pow_left₀ (mul_nonneg hk_nonneg (hς i))
        (mul_le_mul_of_nonneg_left (hςσ i) hk_nonneg) 2

/-! ### Proposition 1: Expectation-LP lower bound (`prop:lower`) -/

theorem exists_expectationLPMin_scaled {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {mu : DemandVec Nd}
    (hb : ∀ k', 0 ≤ b k') (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hmu : mu ∈ nonnegDemandSet Nd)
    {k : ℝ} (hk : 0 ≤ k) :
    ∃ xy, IsExpectationLPMin G (k • b) c p A H (k • mu) xy :=
  exists_expectationLPMin_of_nonneg A (fun k' ↦ mul_nonneg hk (hb k')) hH hHcol hc hp
    (smul_mem_nonnegDemandSet hmu hk)

theorem expectationLPVal_le_droObj_moment {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k')
    {μ : DemandVec Nd} (hmu : μ ∈ nonnegDemandSet Nd)
    {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (σ : DemandVec Nd)
    {x : Fin Nx → ℝ} (hx : x ∈ firstStageSet G (k • b)) :
    expectationLPVal G (k • b) c p A H (k • μ) ≤
      droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) x := by
  let amb := momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)
  have hmu_k : k • μ ∈ nonnegDemandSet Nd := smul_mem_nonnegDemandSet hmu hk
  obtain ⟨xy, hxy_min⟩ := exists_expectationLPMin_scaled A hb hH hHcol hc hp hmu hk
  obtain ⟨y, hy, hy_eq⟩ :=
    exists_secondStageOpt A hH hHcol hp (mem_firstStageSet_iff.mp hx).1 hmu_k
  have hxy_feas : (x, y) ∈ expectationLPFeasible G (k • b) A H (k • μ) :=
    mem_expectationLPFeasible_iff_secondStage.mpr ⟨hx, hy⟩
  have hval_le : expectationLPVal G (k • b) c p A H (k • μ) ≤ c ⬝ᵥ x - p ⬝ᵥ y := by
    rw [← hxy_min.obj_eq_val]
    exact hxy_min.le_obj hxy_feas
  have hdirac_mem : Measure.dirac (k • μ) ∈ amb := dirac_mem_momentAmbiguitySet _ hmu_k
  have hbdd : BddAbove ((fun P ↦ ρ P (secondStageCost p A H x)) '' amb) :=
    bddAbove_droObj_riskSet p A hH hHcol hp hρ
      (fun _ hP ↦ ⟨momentAmbiguitySet.isFiniteSecondMomentProb hP,
        momentAmbiguitySet.support_null hP⟩)
      (mem_firstStageSet_iff.mp hx).1
  have hdro := le_droObj_of_mem c p A H ρ hbdd hdirac_mem
  have hdirac_eq : ρ (Measure.dirac (k • μ)) (secondStageCost p A H x) = -(p ⬝ᵥ y) := by
    rw [rho_dirac hρ (k • μ) (measurable_secondStageCost p A hH hHcol hp
      (mem_firstStageSet_iff.mp hx).1), hy_eq]
  linarith

theorem bddBelow_droObj_moment {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k')
    {μ : DemandVec Nd} (hmu : μ ∈ nonnegDemandSet Nd)
    {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (σ : DemandVec Nd) :
    BddBelow ((droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ))) ''
      firstStageSet G (k • b)) := by
  refine ⟨expectationLPVal G (k • b) c p A H (k • μ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact expectationLPVal_le_droObj_moment hρ hH hHcol hc hp hb hmu hk s σ hx

theorem expectationLPVal_le_droOpt_moment {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k')
    {μ : DemandVec Nd} (hmu : μ ∈ nonnegDemandSet Nd)
    {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (σ : DemandVec Nd) :
    expectationLPVal G (k • b) c p A H (k • μ) ≤
      droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) := by
  have hX : (firstStageSet G (k • b)).Nonempty :=
    ⟨0, zero_mem_firstStageSet G fun k' ↦ mul_nonneg hk (hb k')⟩
  exact le_droOpt_of_forall c p A H ρ _ hX
    fun x hx ↦ expectationLPVal_le_droObj_moment hρ hH hHcol hc hp hb hmu hk s σ hx

/-! ### Proposition 2: TLDR feasibility reduction and counterexamples (`prop:HU`) -/

theorem tldrFeasible_canonicalZero_of_forall_secondStageFeasible
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hfeas : ∀ d ∈ nonnegDemandSet Nd, tldrPolicy v U d ∈ secondStageFeasible A H x d) :
    let v' : Fin Ny → ℝ :=
      fun j ↦ @ite ℝ (v j = 0 ∨ ∀ k, U j k = 0) (Classical.propDecidable _) 0 (v j)
    let U' : Matrix (Fin Ny) (Fin Nd) ℝ :=
      fun j k ↦ @ite ℝ (v j = 0 ∨ ∀ k', U j k' = 0) (Classical.propDecidable _) 0 (U j k)
    (∀ d ∈ nonnegDemandSet Nd, tldrPolicy v' U' d = tldrPolicy v U d) ∧
      tldrFeasible A H x v' U' := by
  classical
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j ↦ by
    have h0 := (mem_secondStageFeasible_iff.mp (hfeas 0 (nonnegDemandSet_zero Nd))).1 j
    simp only [tldrPolicy_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply] at h0
    exact h0.trans (min_le_left _ _)
  have hU_nonneg : ∀ j k, 0 ≤ U j k := fun j k ↦ by
    let ek : DemandVec Nd := EuclideanSpace.single k (1 : ℝ)
    have hek : ek ∈ nonnegDemandSet Nd := mem_nonnegDemandSet_iff.mpr fun k' ↦ by
      simp only [ek, PiLp.single_apply]
      split_ifs <;> norm_num
    have hk0 := (mem_secondStageFeasible_iff.mp (hfeas ek hek)).1 j
    rw [tldrPolicy_apply] at hk0
    have hmul : (U *ᵥ ek) j = U j k := by
      rw [Matrix.mulVec, dotProduct]
      simp [ek, PiLp.single_apply]
    rw [hmul] at hk0
    exact hk0.trans (min_le_right _ _)
  let v' : Fin Ny → ℝ :=
    fun j ↦ @ite ℝ (v j = 0 ∨ ∀ k, U j k = 0) (Classical.propDecidable _) 0 (v j)
  let U' : Matrix (Fin Ny) (Fin Nd) ℝ :=
    fun j k ↦ @ite ℝ (v j = 0 ∨ ∀ k', U j k' = 0) (Classical.propDecidable _) 0 (U j k)
  have hpol : ∀ d ∈ nonnegDemandSet Nd, tldrPolicy v' U' d = tldrPolicy v U d := fun d hd ↦ by
    ext j
    rw [tldrPolicy_apply, tldrPolicy_apply]
    by_cases hzero : v j = 0 ∨ ∀ k, U j k = 0
    · have hv'0 : v' j = 0 := by simp [v', hzero]
      have hU'zero : (U' *ᵥ d) j = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [U', hzero]
      rw [hv'0, hU'zero, min_self]
      rcases hzero with hv0 | hU0
      · have hUd : 0 ≤ (U *ᵥ d) j := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun k _ ↦
            mul_nonneg (hU_nonneg j k) ((mem_nonnegDemandSet_iff.mp hd) k)
        rw [hv0, min_eq_left hUd]
      · have hUd : (U *ᵥ d) j = 0 := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun k _ ↦ by simp [hU0 k]
        rw [hUd, min_eq_right (hv_nonneg j)]
    · have hv'eq : v' j = v j := by simp [v', hzero]
      have hU'eq : (U' *ᵥ d) j = (U *ᵥ d) j := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [U', hzero]
      rw [hv'eq, hU'eq]
  refine ⟨hpol, ?_⟩
  have hv'_nonneg : ∀ j, 0 ≤ v' j := fun j ↦ by
    dsimp only [v']; split_ifs <;> [exact le_rfl; exact hv_nonneg j]
  have hU'_nonneg : ∀ j k, 0 ≤ U' j k := fun j k ↦ by
    dsimp only [U']; split_ifs <;> [exact le_rfl; exact hU_nonneg j k]
  have hfeas' : ∀ d ∈ nonnegDemandSet Nd,
      tldrPolicy v' U' d ∈ secondStageFeasible A H x d := fun d hd ↦ by
    rw [hpol d hd]; exact hfeas d hd
  have hAv' : ∀ i, (A *ᵥ v') i ≤ x i := by
    have hex : ∀ j : Fin Ny, v' j = 0 ∨ ∃ k : Fin Nd, 0 < U' j k := fun j ↦ by
      by_cases hzero : v j = 0 ∨ ∀ k, U j k = 0
      · left; simp [v', hzero]
      · right
        push Not at hzero
        obtain ⟨k, hk⟩ := hzero.2
        refine ⟨k, ?_⟩
        have hpos : 0 < U j k := lt_of_le_of_ne (hU_nonneg j k) hk.symm
        dsimp only [U']
        split_ifs with hzero'
        · exact absurd hzero' (not_or.mpr ⟨hzero.1, fun hall ↦ hk (hall k)⟩)
        · exact hpos
    let M : ℝ := ∑ j : Fin Ny, if hpos : ∃ k, 0 < U' j k then v' j / U' j hpos.choose else 0
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by
      split_ifs with hpos
      · exact div_nonneg (hv'_nonneg j) hpos.choose_spec.le
      · exact le_rfl
    let d : DemandVec Nd := WithLp.toLp 2 (fun _ : Fin Nd ↦ M)
    have hd : d ∈ nonnegDemandSet Nd := mem_nonnegDemandSet_iff.mpr fun _ ↦ hM_nonneg
    have hpol_d : tldrPolicy v' U' d = v' := by
      ext j
      rw [tldrPolicy_apply]
      rcases hex j with hj0 | ⟨k, hk⟩
      · have hUd : 0 ≤ (U' *ᵥ d) j := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun k' _ ↦
            mul_nonneg (hU'_nonneg j k') ((mem_nonnegDemandSet_iff.mp hd) k')
        rw [hj0, min_eq_left hUd]
      · have hpos : ∃ k', 0 < U' j k' := ⟨k, hk⟩
        let k₀ := hpos.choose
        have hk₀ : 0 < U' j k₀ := hpos.choose_spec
        have hterm_le : v' j / U' j k₀ ≤ M := by
          have hsingle := Finset.single_le_sum (s := Finset.univ)
            (f := fun j' : Fin Ny ↦ if h : ∃ k', 0 < U' j' k' then v' j' / U' j' h.choose else 0)
            (fun j' _ ↦ by
              split_ifs with h'
              · exact div_nonneg (hv'_nonneg j') h'.choose_spec.le
              · exact le_rfl)
            (Finset.mem_univ j)
          dsimp only [k₀]
          rwa [dite_eq_left_of_eq_true (eq_true hpos)] at hsingle
        have hv_le_mul : v' j ≤ U' j k₀ * M := (div_le_iff₀' hk₀).mp hterm_le
        have hmul_le_sum : U' j k₀ * M ≤ (U' *ᵥ d) j := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.single_le_sum (s := Finset.univ)
            (f := fun k' : Fin Nd ↦ U' j k' * d k')
            (fun k' _ ↦ mul_nonneg (hU'_nonneg j k') ((mem_nonnegDemandSet_iff.mp hd) k'))
            (Finset.mem_univ k₀)
        exact min_eq_left (hv_le_mul.trans hmul_le_sum)
    intro i
    have hAx := (mem_secondStageFeasible_iff.mp (hfeas' d hd)).2.1 i
    rwa [hpol_d] at hAx
  have hHU' : ∀ k k', (H * U') k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k' := fun k k' ↦ by
    let ek' : DemandVec Nd := EuclideanSpace.single k' (1 : ℝ)
    let denom : ℝ := 1 + ∑ j : Fin Ny, if 0 < v' j then U' j k' / v' j else 0
    have hsum_nonneg : 0 ≤ ∑ j : Fin Ny, if 0 < v' j then U' j k' / v' j else 0 :=
      Finset.sum_nonneg fun j _ ↦ by
        split_ifs with hvj
        · exact div_nonneg (hU'_nonneg j k') hvj.le
        · exact le_rfl
    have hdenom_pos : 0 < denom := by linarith
    let t : ℝ := denom⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hdenom_pos
    let d : DemandVec Nd := t • ek'
    have hd : d ∈ nonnegDemandSet Nd := mem_nonnegDemandSet_iff.mpr fun m ↦ by
      simp only [d, ek', PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      split_ifs <;> positivity
    have hpol_d : ∀ j, tldrPolicy v' U' d j = t * U' j k' := fun j ↦ by
      rw [tldrPolicy_apply]
      have hUd : (U' *ᵥ d) j = t * U' j k' := by
        rw [Matrix.mulVec, dotProduct]
        simp [d, ek', PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_comm]
      rw [hUd]
      by_cases hvj : 0 < v' j
      · have hle_denom : U' j k' / v' j ≤ denom := by
          have hsingle := Finset.single_le_sum (s := Finset.univ)
            (f := fun j' : Fin Ny ↦ if 0 < v' j' then U' j' k' / v' j' else 0)
            (fun j' _ ↦ by
              split_ifs with hj'
              · exact div_nonneg (hU'_nonneg j' k') hj'.le
              · exact le_rfl)
            (Finset.mem_univ j)
          have hif : U' j k' / v' j ≤ if 0 < v' j then U' j k' / v' j else 0 := by
            split_ifs; rfl
          have hle_sum := hif.trans hsingle
          dsimp only [denom]; linarith
        have ht_mul : t * (U' j k' / v' j) ≤ 1 := by
          dsimp only [t]
          rw [← div_eq_inv_mul]
          exact (div_le_one hdenom_pos).mpr hle_denom
        have hle_v' : t * U' j k' ≤ v' j := by
          have h := mul_le_mul_of_nonneg_right ht_mul hvj.le
          simpa only [mul_div_assoc', div_mul_cancel₀ _ hvj.ne', one_mul] using h
        exact min_eq_right hle_v'
      · have hv0 : v' j = 0 := le_antisymm (not_lt.mp hvj) (hv'_nonneg j)
        have hzero : v j = 0 ∨ ∀ m, U j m = 0 := by
          by_contra hnz
          have hne : v' j = v j := by simp [v', hnz]
          have hvne : v j ≠ 0 := (not_or.mp hnz).1
          have hvpos : 0 < v j := lt_of_le_of_ne (hv_nonneg j) hvne.symm
          linarith
        have hU'0 : U' j k' = 0 := by simp [U', hzero]
        rw [hv0, hU'0, mul_zero, min_self]
    have hHd := (mem_secondStageFeasible_iff.mp (hfeas' d hd)).2.2 k
    have hlhs : (H *ᵥ tldrPolicy v' U' d) k = t * (H * U') k k' := by
      rw [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpol_d j]; ring
    have hrhs : d k = t * (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k' := by
      simp only [d, ek', PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Matrix.one_apply]
    rw [hlhs, hrhs] at hHd
    exact le_of_mul_le_mul_left hHd ht_pos
  exact ⟨hv'_nonneg, hU'_nonneg, hAv', hHU'⟩

theorem tldrFeasible_of_forall_secondStageFeasible
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hv_pos : ∀ j, 0 < v j) (hU_nz : ∀ j, ∃ k, U j k ≠ 0) :
    (∀ d ∈ nonnegDemandSet Nd, tldrPolicy v U d ∈ secondStageFeasible A H x d) ↔
      tldrFeasible A H x v U := by
  refine ⟨fun hfeas ↦ ?_, fun htldr _ hd ↦ tldrPolicy_mem_secondStageFeasible hA hH htldr hd⟩
  have hcanon := (tldrFeasible_canonicalZero_of_forall_secondStageFeasible hfeas).2
  have hv_eq :
      (fun j ↦ @ite ℝ (v j = 0 ∨ ∀ k, U j k = 0) (Classical.propDecidable _) 0 (v j)) = v := by
    ext j
    have hj : ¬(v j = 0 ∨ ∀ k, U j k = 0) :=
      not_or.mpr ⟨(hv_pos j).ne', fun hall ↦ let ⟨k, hk⟩ := hU_nz j; hk (hall k)⟩
    split_ifs; rfl
  have hU_eq :
      (fun j k ↦ @ite ℝ (v j = 0 ∨ ∀ k', U j k' = 0) (Classical.propDecidable _) 0 (U j k)) =
        U := by
    ext j k
    have hj : ¬(v j = 0 ∨ ∀ k', U j k' = 0) :=
      not_or.mpr ⟨(hv_pos j).ne', fun hall ↦ let ⟨k', hk'⟩ := hU_nz j; hk' (hall k')⟩
    split_ifs; rfl
  simpa only [hv_eq, hU_eq] using hcanon

theorem prop_HU_naive_converse_counterexample_v_pos_U_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := ![1]
    let v : Fin 1 → ℝ := ![2]
    let U : Matrix (Fin 1) (Fin 1) ℝ := 0
    (∀ i j, 0 ≤ A i j) ∧ (∀ k j, 0 ≤ H k j) ∧ (∀ i, 0 ≤ x i) ∧
      (∀ d ∈ nonnegDemandSet 1, tldrPolicy v U d ∈ secondStageFeasible A H x d) ∧
      ¬ tldrFeasible A H x v U := by
  refine ⟨fun i j ↦ ?_, fun k j ↦ ?_, fun i ↦ ?_, fun d hd ↦ ?_, fun htldr ↦ ?_⟩
  · fin_cases i; fin_cases j; simp
  · fin_cases k; fin_cases j; simp
  · fin_cases i; norm_num
  · have hpol : tldrPolicy (![2] : Fin 1 → ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) d = 0 := by
      ext j
      fin_cases j
      simp [tldrPolicy_apply]
    rw [hpol]
    exact zero_mem_secondStageFeasible 1 1 (fun i ↦ by fin_cases i; norm_num) hd
  · have hAx := htldr.mulVec_v_le 0
    simp only [Matrix.one_mulVec, Matrix.cons_val_zero] at hAx
    norm_num at hAx

theorem prop_HU_naive_converse_counterexample_v_zero_U_pos :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := ![1]
    let v : Fin 1 → ℝ := 0
    let U : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    (∀ i j, 0 ≤ A i j) ∧ (∀ k j, 0 ≤ H k j) ∧ (∀ i, 0 ≤ x i) ∧
      (∀ d ∈ nonnegDemandSet 1, tldrPolicy v U d ∈ secondStageFeasible A H x d) ∧
      ¬ tldrFeasible A H x v U := by
  refine ⟨fun i j ↦ ?_, fun k j ↦ ?_, fun i ↦ ?_, fun d hd ↦ ?_, fun htldr ↦ ?_⟩
  · fin_cases i; fin_cases j; simp
  · fin_cases k; fin_cases j; simp
  · fin_cases i; norm_num
  · have hpol : tldrPolicy (0 : Fin 1 → ℝ) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) d = 0 := by
      ext j
      fin_cases j
      have hd0 : 0 ≤ d 0 := (mem_nonnegDemandSet_iff.mp hd) 0
      simp only [tldrPolicy_apply, Pi.zero_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
      exact min_eq_left (mul_nonneg (by norm_num) hd0)
    rw [hpol]
    exact zero_mem_secondStageFeasible 1 1 (fun i ↦ by fin_cases i; norm_num) hd
  · have hHU := htldr.H_mul_U_le 0 0
    simp only [Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hHU
    norm_num at hHU

/-! ### Lemma 1: Positive homogeneity of `expectationLPVal` (`lemma:risk-pos-homo`) -/

theorem expectationLPVal_smul_eq (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (μ : DemandVec Nd) {k : ℝ} (hk : 0 < k) :
    expectationLPVal G (k • b) c p A H (k • μ) = k * expectationLPVal G b c p A H μ := by
  rw [expectationLPVal_def, expectationLPVal_def]
  let f : (Fin Nx → ℝ) × (Fin Ny → ℝ) → ℝ := fun xy ↦ c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2
  let S₁ : Set ℝ := f '' expectationLPFeasible G b A H μ
  let Sk : Set ℝ := f '' expectationLPFeasible G (k • b) A H (k • μ)
  have hSk_eq : Sk = (fun r ↦ k * r) '' S₁ := by
    ext r
    simp only [Sk, S₁, Set.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      refine ⟨f (k⁻¹ • x, k⁻¹ • y), ⟨(k⁻¹ • x, k⁻¹ • y), ?_, rfl⟩, ?_⟩
      · rw [mem_expectationLPFeasible_iff, mem_firstStageSet_iff] at hxy ⊢
        refine ⟨⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hk.le) (hxy.1.1 i), fun k' ↦ ?_⟩,
          fun j ↦ mul_nonneg (inv_nonneg.mpr hk.le) (hxy.2.1 j), fun i ↦ ?_, fun m ↦ ?_⟩
        · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hk]
          simpa only [Pi.smul_apply, smul_eq_mul] using hxy.1.2 k'
        · rw [Matrix.mulVec_smul]
          change k⁻¹ * (A *ᵥ y) i ≤ k⁻¹ * x i
          exact mul_le_mul_of_nonneg_left (hxy.2.2.1 i) (inv_nonneg.mpr hk.le)
        · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hk]
          simpa only [PiLp.smul_apply, smul_eq_mul] using hxy.2.2.2 m
      · dsimp only [f]
        rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        field_simp [hk.ne']
    · rintro ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩
      refine ⟨(k • x, k • y), ?_, ?_⟩
      · rw [mem_expectationLPFeasible_iff, mem_firstStageSet_iff] at hxy ⊢
        refine ⟨⟨fun i ↦ mul_nonneg hk.le (hxy.1.1 i), fun k' ↦ ?_⟩,
          fun j ↦ mul_nonneg hk.le (hxy.2.1 j), fun i ↦ ?_, fun m ↦ ?_⟩
        · rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hxy.1.2 k') hk.le
        · rw [Matrix.mulVec_smul]
          change k * (A *ᵥ y) i ≤ k * x i
          exact mul_le_mul_of_nonneg_left (hxy.2.2.1 i) hk.le
        · rw [Matrix.mulVec_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hxy.2.2.2 m) hk.le
      · dsimp only [f]
        rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
  change sInf Sk = k * sInf S₁
  rw [hSk_eq]
  rcases Set.eq_empty_or_nonempty S₁ with hS₁_empty | hS₁_ne
  · simp [hS₁_empty]
  · by_cases hbdd : BddBelow S₁
    · have hbdd_k : BddBelow ((fun r ↦ k * r) '' S₁) := by
        obtain ⟨B, hB⟩ := hbdd
        refine ⟨k * B, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (hB hr) hk.le
      refine le_antisymm ?_ ?_
      · rw [← inv_mul_le_iff₀ hk]
        refine le_csInf hS₁_ne fun r hr ↦ ?_
        rw [inv_mul_le_iff₀ hk]
        exact csInf_le hbdd_k ⟨r, hr, rfl⟩
      · refine le_csInf (hS₁_ne.image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd hr) hk.le
    · have hnbdd_k : ¬ BddBelow ((fun r ↦ k * r) '' S₁) := fun ⟨B, hB⟩ ↦ by
        apply hbdd
        refine ⟨k⁻¹ * B, fun r hr ↦ ?_⟩
        rw [inv_mul_le_iff₀ hk]
        exact hB ⟨r, hr, rfl⟩
      rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hnbdd_k, mul_zero]

/-! ### Lemma 2: Worst-case risk upper bound (`lemma:risk-upper`) -/

private theorem variance_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hvar : ∀ i ∈ s, variance (f i) P ≤ b i ^ 2) :
    variance (fun ω ↦ ∑ i ∈ s, f i ω) P ≤ (∑ i ∈ s, b i) ^ 2 := by
  let g : ι → Ω → ℝ := fun i ω ↦ f i ω - ∫ ω', f i ω' ∂P
  have hg_lp : ∀ i ∈ s, MemLp (g i) 2 P := fun i hi ↦
    (hf i hi).sub (memLp_const _)
  have hg_sum_lp : MemLp (fun ω ↦ ∑ i ∈ s, g i ω) 2 P := memLp_finsetSum s hg_lp
  have hg_eLp : ∀ i ∈ s, (eLpNorm (g i) 2 P).toReal ≤ b i := fun i hi ↦ by
    have hnorm_sq : (eLpNorm (g i) 2 P).toReal ^ 2 = variance (f i) P := by
      rw [← Lp.norm_toLp (g i) (hg_lp i hi), MemLp.norm_toLp_sq,
        variance_eq_integral (hf i hi).aemeasurable]
      simp only [g, Real.norm_eq_abs, sq_abs]
    have hsq_le : (eLpNorm (g i) 2 P).toReal ^ 2 ≤ b i ^ 2 := hnorm_sq.trans_le (hvar i hi)
    exact ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (hb i hi))).trans_eq'
      (Real.sqrt_sq ENNReal.toReal_nonneg)
  have hsum_eLp : eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) 2 P ≤ ∑ i ∈ s, eLpNorm (g i) 2 P := by
    have hfun : (fun ω ↦ ∑ i ∈ s, g i ω) = ∑ i ∈ s, g i := by ext ω; simp
    rw [hfun]
    exact eLpNorm_sum_le one_le_two
  have hsum_ne_top : ∑ i ∈ s, eLpNorm (g i) 2 P ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ (hg_lp i hi).eLpNorm_lt_top).ne
  have htoReal : (eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) 2 P).toReal ≤ ∑ i ∈ s, b i := by
    calc
      (eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) 2 P).toReal
          ≤ (∑ i ∈ s, eLpNorm (g i) 2 P).toReal := ENNReal.toReal_mono hsum_ne_top hsum_eLp
      _ = ∑ i ∈ s, (eLpNorm (g i) 2 P).toReal :=
          ENNReal.toReal_sum fun i hi ↦ (hg_lp i hi).eLpNorm_ne_top
      _ ≤ ∑ i ∈ s, b i := Finset.sum_le_sum fun i hi ↦ hg_eLp i hi
  have hf_sum_lp : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := memLp_finsetSum s hf
  have hint_sum : ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P :=
    integral_finsetSum s fun i hi ↦ (hf i hi).integrable one_le_two
  have hvar_eq : variance (fun ω ↦ ∑ i ∈ s, f i ω) P =
      (eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) 2 P).toReal ^ 2 := by
    rw [← Lp.norm_toLp _ hg_sum_lp, MemLp.norm_toLp_sq,
      variance_eq_integral hf_sum_lp.aemeasurable, hint_sum]
    simp only [g, Real.norm_eq_abs, sq_abs, Finset.sum_sub_distrib]
  rw [hvar_eq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2

private theorem variance_max_zero_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    variance (fun ω ↦ max 0 (X ω)) P ≤ variance X P := by
  let Y : Ω → ℝ := fun ω ↦ max 0 (X ω)
  have hY_lp : MemLp Y 2 P := by
    refine hX.norm.mono' ((continuous_const.max continuous_id).comp_aestronglyMeasurable
      hX.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  let mY : ℝ := ∫ ω, Y ω ∂P
  let c : ℝ := max 0 (∫ ω, X ω ∂P)
  have hY_int : Integrable Y P := hY_lp.integrable one_le_two
  have hsq_int : Integrable (fun ω ↦ (Y ω - mY) ^ 2) P :=
    (hY_lp.sub (memLp_const mY)).integrable_sq
  have hlin_int : Integrable (fun ω ↦ 2 * (mY - c) * (Y ω - mY)) P :=
    (hY_int.sub (integrable_const mY)).const_mul _
  have hc_int : Integrable (fun _ : Ω ↦ (mY - c) ^ 2) P := integrable_const _
  have hmean_zero : ∫ ω, 2 * (mY - c) * (Y ω - mY) ∂P = 0 := by
    rw [integral_const_mul, integral_sub hY_int (integrable_const mY), integral_const]
    simp [mY]
  have hint_eq : ∫ ω, (Y ω - c) ^ 2 ∂P = variance Y P + (mY - c) ^ 2 := by
    have hfun : (fun ω ↦ (Y ω - c) ^ 2) =
        fun ω ↦ ((Y ω - mY) ^ 2 + 2 * (mY - c) * (Y ω - mY)) + (mY - c) ^ 2 := by
      ext ω; ring
    rw [hfun]
    change ∫ ω, ((fun ω' ↦ (Y ω' - mY) ^ 2) +
        (fun ω' ↦ 2 * (mY - c) * (Y ω' - mY))) ω + (fun _ ↦ (mY - c) ^ 2) ω ∂P = _
    rw [integral_add (hsq_int.add hlin_int) hc_int]
    change (∫ ω, ((fun ω' ↦ (Y ω' - mY) ^ 2) ω +
        (fun ω' ↦ 2 * (mY - c) * (Y ω' - mY)) ω) ∂P) + ∫ _ : Ω, (mY - c) ^ 2 ∂P = _
    rw [integral_add hsq_int hlin_int, hmean_zero, add_zero, integral_const,
      variance_eq_integral hY_lp.aemeasurable]
    simp [mY]
  have hvar_le_c : variance Y P ≤ ∫ ω, (Y ω - c) ^ 2 ∂P := by
    linarith [sq_nonneg (mY - c)]
  have hpt : ∀ ω, (Y ω - c) ^ 2 ≤ (X ω - ∫ ω', X ω' ∂P) ^ 2 := fun ω ↦ by
    have habs : |max 0 (X ω) - max 0 (∫ ω', X ω' ∂P)| ≤ |X ω - ∫ ω', X ω' ∂P| := by
      rcases le_total 0 (X ω) with hx | hx <;>
        rcases le_total 0 (∫ ω', X ω' ∂P) with hm | hm
      · rw [max_eq_right hx, max_eq_right hm]
      · rw [max_eq_right hx, max_eq_left hm, sub_zero, abs_of_nonneg hx,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_right hm, zero_sub, abs_neg, abs_of_nonneg hm,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_left hm, sub_self, abs_zero]
        exact abs_nonneg _
    exact sq_le_sq.mpr habs
  have hXsq_int : Integrable (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) ^ 2) P :=
    (hX.sub (memLp_const _)).integrable_sq
  have hYcsq_int : Integrable (fun ω ↦ (Y ω - c) ^ 2) P :=
    (hY_lp.sub (memLp_const c)).integrable_sq
  refine hvar_le_c.trans ((integral_mono hYcsq_int hXsq_int hpt).trans_eq ?_)
  exact (variance_eq_integral hX.aemeasurable).symm

/-- Lemma 2 (`lemma:risk-upper`): worst-case risk upper bound for positive-part linear losses
under moment ambiguity (with corrected index dimension `p : Fin Ny → ℝ`). -/
theorem rho_dotProduct_posPart_le_moment {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ' σ' : DemandVec Nd} (hσ' : ∀ k, 0 ≤ σ' k) {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j)
    (v : Fin Ny → ℝ) {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j k, 0 ≤ U j k)
    {P : Measure (DemandVec Nd)} (hP_mem : P ∈ momentAmbiguitySet μ' σ') :
    ρ P (fun d ↦ p ⬝ᵥ (fun j ↦ max 0 (v j - (U *ᵥ d) j))) ≤
      (1 / 2 + standardRiskCoeff ρ) * (p ⬝ᵥ (U *ᵥ σ')) +
        ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ μ') j) := by
  have hP := momentAmbiguitySet.isFiniteSecondMomentProb hP_mem
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let L : Fin Ny → DemandVec Nd → ℝ := fun j d ↦ v j - (U *ᵥ d) j
  let ξ : Fin Ny → DemandVec Nd → ℝ := fun j d ↦ max 0 (L j d)
  let Z : DemandVec Nd → ℝ := fun d ↦ p ⬝ᵥ (fun j ↦ ξ j d)
  have hL_meas : ∀ j, Measurable (L j) := fun j ↦
    measurable_const.sub (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (EuclideanSpace.proj k).continuous.measurable)
  have hL_lp : ∀ j, MemLp (L j) 2 P := fun j ↦ by
    have hmul : MemLp (fun d : DemandVec Nd ↦ ∑ k : Fin Nd, U j k * d k) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ (hP.memLp_coord k).const_mul (U j k)
    change MemLp (fun d : DemandVec Nd ↦ (fun _ ↦ v j) d -
      (fun d' : DemandVec Nd ↦ ∑ k : Fin Nd, U j k * d' k) d) 2 P
    exact (memLp_const (v j)).sub hmul
  have hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ measurable_const.max (hL_meas j)
  have hξ_lp : ∀ j, MemLp (ξ j) 2 P := fun j ↦ by
    refine (hL_lp j).norm.mono' (hξ_meas j).aestronglyMeasurable (.of_forall fun d ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hξ_meas j)
  have hZ_lp : MemLp Z 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hξ_lp j).const_mul (p j)
  have hL_mean : ∀ j, ∫ d, L j d ∂P = v j - (U *ᵥ μ') j := fun j ↦ by
    have hmul_int : Integrable (fun d : DemandVec Nd ↦ ∑ k : Fin Nd, U j k * d k) P :=
      integrable_finsetSum Finset.univ fun k _ ↦ (hP.integrable_coord k).const_mul (U j k)
    simp only [L, Matrix.mulVec, dotProduct]
    rw [integral_sub (integrable_const _) hmul_int, integral_const,
      integral_finsetSum Finset.univ fun k _ ↦ (hP.integrable_coord k).const_mul (U j k)]
    simp [integral_const_mul, momentAmbiguitySet.integral_coord_eq hP_mem]
  have hUσ'_nonneg : ∀ j, 0 ≤ (U *ᵥ σ') j := fun j ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hU j k) (hσ' k)
  have hL_var : ∀ j, variance (L j) P ≤ ((U *ᵥ σ') j) ^ 2 := fun j ↦ by
    have hvar_eq :
        variance (L j) P = variance (fun d : DemandVec Nd ↦ ∑ k : Fin Nd, U j k * d k) P := by
      have hmeas_sum : AEStronglyMeasurable
          (fun d : DemandVec Nd ↦ ∑ k : Fin Nd, U j k * d k) P :=
        (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul (EuclideanSpace.proj k).continuous.measurable).aestronglyMeasurable
      simpa only [L, Matrix.mulVec, dotProduct] using variance_const_sub hmeas_sum (v j)
    rw [hvar_eq, Matrix.mulVec, dotProduct]
    refine variance_finset_sum_le Finset.univ
      (fun k _ ↦ (hP.memLp_coord k).const_mul (U j k))
      (fun k _ ↦ mul_nonneg (hU j k) (hσ' k))
      fun k _ ↦ ?_
    rw [variance_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (momentAmbiguitySet.variance_coord_le hP_mem k) (sq_nonneg _)
  have hξ_var : ∀ j, variance (ξ j) P ≤ ((U *ᵥ σ') j) ^ 2 := fun j ↦
    (variance_max_zero_le (hL_lp j)).trans (hL_var j)
  have hZ_var : variance Z P ≤ (p ⬝ᵥ (U *ᵥ σ')) ^ 2 := by
    simp only [Z, dotProduct]
    refine variance_finset_sum_le Finset.univ (fun j _ ↦ (hξ_lp j).const_mul (p j))
      (fun j _ ↦ mul_nonneg (hp j) (hUσ'_nonneg j)) fun j _ ↦ ?_
    rw [variance_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (hξ_var j) (sq_nonneg _)
  have hpUσ_nonneg : 0 ≤ p ⬝ᵥ (U *ᵥ σ') :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hUσ'_nonneg j)
  have hrho_le := rho_le_mean_add_alpha_mul_bound hρ hP hZ_meas hZ_lp hpUσ_nonneg hZ_var
  have hξ_mean : ∀ j, ∫ d, ξ j d ∂P ≤ (U *ᵥ σ') j / 2 + max 0 (v j - (U *ᵥ μ') j) := fun j ↦ by
    have hgal := gallego_posPart_integral_le_max_of_var_le (hL_lp j) (hUσ'_nonneg j) (hL_var j)
    rwa [hL_mean j, max_comm] at hgal
  have hZ_mean : ∫ d, Z d ∂P ≤
      (1 / 2) * (p ⬝ᵥ (U *ᵥ σ')) + ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ μ') j) := by
    simp only [Z, dotProduct]
    rw [integral_finsetSum Finset.univ
      fun j _ ↦ ((hξ_lp j).integrable one_le_two).const_mul (p j)]
    calc
      ∑ j : Fin Ny, ∫ d, p j * ξ j d ∂P
          = ∑ j : Fin Ny, p j * ∫ d, ξ j d ∂P := by
            refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ ≤ ∑ j : Fin Ny, p j * ((U *ᵥ σ') j / 2 + max 0 (v j - (U *ᵥ μ') j)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hξ_mean j) (hp j)
      _ = (1 / 2) * ∑ j : Fin Ny, p j * (U *ᵥ σ') j +
            ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ μ') j) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  change ρ P Z ≤ _
  linarith

/-! ### Proposition 3: Loss upper bound (`prop:loss-upper-bound`) -/

theorem tldrBar_trunc_eq_high (c : Fin Nx → ℝ) {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j)
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {amb : Set (Measure (DemandVec Nd))}
    (hamb : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (htldr : tldrFeasible A H x v U) {d_h : DemandVec Nd} (hd_h : d_h ∈ nonnegDemandSet Nd) :
    let v' : Fin Ny → ℝ := fun j ↦ min (v j) ((U *ᵥ d_h) j)
    tldrFeasible A H x v' U ∧ (∀ j, v' j ≤ (U *ᵥ d_h) j) ∧
      (∀ d ∈ nonnegDemandSet Nd, d ≤ d_h → tldrPolicy v' U d = tldrPolicy v U d) ∧
      tldrCost c p ρ amb v U x ≤ tldrCost c p ρ amb v' U x := by
  let v' : Fin Ny → ℝ := fun j ↦ min (v j) ((U *ᵥ d_h) j)
  have hv'_nonneg : ∀ j, 0 ≤ v' j := fun j ↦ by
    refine le_min (htldr.v_nonneg j) ?_
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (htldr.U_nonneg j k) ((mem_nonnegDemandSet_iff.mp hd_h) k)
  have hv'_le_v : ∀ j, v' j ≤ v j := fun j ↦ min_le_left _ _
  have hv'_le_dh : ∀ j, v' j ≤ (U *ᵥ d_h) j := fun j ↦ min_le_right _ _
  have hfeas' : tldrFeasible A H x v' U := by
    refine ⟨hv'_nonneg, htldr.U_nonneg, fun i ↦ ?_, htldr.H_mul_U_le⟩
    have hAv : (A *ᵥ v') i ≤ (A *ᵥ v) i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv'_le_v j) (hA i j)
    exact hAv.trans (htldr.mulVec_v_le i)
  have hpol_eq : ∀ d ∈ nonnegDemandSet Nd, d ≤ d_h → tldrPolicy v' U d = tldrPolicy v U d := by
    intro d _ hddh
    ext j
    have hUd : (U *ᵥ d) j ≤ (U *ᵥ d_h) j := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hddh k) (htldr.U_nonneg j k)
    simp only [tldrPolicy_apply, v', min_assoc, min_eq_right hUd]
  have hcost_le : tldrCost c p ρ amb v U x ≤ tldrCost c p ρ amb v' U x := by
    rw [tldrCost_def, tldrCost_def]
    rcases Set.eq_empty_or_nonempty amb with hempty | hne
    · simp [hempty]
    · have hbdd' : BddAbove ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d))) '' amb) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨P, hP_mem, rfl⟩
        obtain ⟨hP, hP_supp⟩ := hamb P hP_mem
        have hae : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd := ae_iff.mpr hP_supp
        have hle0 : (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) ≤ᵐ[P] 0 := by
          filter_upwards [hae] with d hd
          rw [Pi.zero_apply, neg_nonpos, dotProduct]
          exact Finset.sum_nonneg fun j _ ↦
            mul_nonneg (hp j) (tldrPolicy_nonneg hv'_nonneg htldr.U_nonneg hd j)
        exact (rho_mono_ae hρ hP (measurable_neg_dotProduct_tldrPolicy p v' U)
          (memLp_neg_dotProduct_tldrPolicy p v' U hP) measurable_zero MemLp.zero hle0).trans_eq
          (rho_zero hρ hP)
      refine add_le_add le_rfl (csSup_le (hne.image _) ?_)
      rintro _ ⟨P, hP_mem, rfl⟩
      obtain ⟨hP, _⟩ := hamb P hP_mem
      have hle : (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) ≤ᵐ[P] fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d) := by
        refine .of_forall fun d ↦ ?_
        rw [neg_le_neg_iff, dotProduct, dotProduct]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
        exact min_le_min (hv'_le_v j) le_rfl
      have hrho := rho_mono_ae hρ hP (measurable_neg_dotProduct_tldrPolicy p v U)
        (memLp_neg_dotProduct_tldrPolicy p v U hP)
        (measurable_neg_dotProduct_tldrPolicy p v' U)
        (memLp_neg_dotProduct_tldrPolicy p v' U hP) hle
      exact hrho.trans (le_csSup hbdd' ⟨P, hP_mem, rfl⟩)
  exact ⟨hfeas', hv'_le_dh, hpol_eq, hcost_le⟩

private theorem tldrCost_sub_tldrBarVal_le_aux {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ j, 0 ≤ p j)
    {μ σ ς : DemandVec Nd} {τ s k : ℝ} (hk : 0 ≤ k)
    (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd)
    (hP_M_supp : ∀ᵐ d ∂(twoPointMechanism μ ς τ s k),
      d ∈ nonnegDemandSet Nd ∧ d ≤ twoPointHighLoc μ ς τ s k)
    (hd_h : twoPointHighLoc μ ς τ s k ∈ nonnegDemandSet Nd)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hmin : IsTldrBarMin c p A H ρ (twoPointMechanism μ ς τ s k) x (v, U)) :
    tldrCost c p ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) v U x -
        tldrBarVal c p A H ρ (twoPointMechanism μ ς τ s k) x ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σ)) +
        ∑ j : Fin Ny, p j * max 0 ((U *ᵥ twoPointHighLoc μ ς τ s k) j - (U *ᵥ (k • μ)) j) := by
  let P_M := twoPointMechanism μ ς τ s k
  let amb := momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)
  let d_h := twoPointHighLoc μ ς τ s k
  let v' : Fin Ny → ℝ := fun j ↦ min (v j) ((U *ᵥ d_h) j)
  have htldr : tldrFeasible A H x v U := hmin.mem_feasible
  obtain ⟨_, hv'_le_dh, hpol_eq, hcost_le⟩ := tldrBar_trunc_eq_high c hp hA H hρ
    (amb := amb) (fun _ hP ↦ ⟨momentAmbiguitySet.isFiniteSecondMomentProb hP,
      momentAmbiguitySet.support_null hP⟩) htldr hd_h
  have hP_M : IsFiniteSecondMomentProb P_M := isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k
  have hrho_M_eq : ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) =
      ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) := by
    refine rho_congr_ae hρ hP_M (measurable_neg_dotProduct_tldrPolicy p v' U)
      (memLp_neg_dotProduct_tldrPolicy p v' U hP_M)
      (measurable_neg_dotProduct_tldrPolicy p v U)
      (memLp_neg_dotProduct_tldrPolicy p v U hP_M) ?_
    filter_upwards [hP_M_supp] with d ⟨hd_nn, hd_le⟩
    rw [hpol_eq d hd_nn hd_le]
  have hval_eq : tldrBarVal c p A H ρ P_M x =
      c ⬝ᵥ x + ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) := by
    rw [← hmin.obj_eq_val, hrho_M_eq]
  have hneg_v'_le : -(p ⬝ᵥ v') ≤ ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) := by
    refine le_rho_of_forall hρ hP_M (measurable_neg_dotProduct_tldrPolicy p v' U)
      (memLp_neg_dotProduct_tldrPolicy p v' U hP_M) fun d ↦ ?_
    rw [neg_le_neg_iff, dotProduct, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hp j)
  have hamb_ne : amb.Nonempty :=
    ⟨Measure.dirac (k • μ), dirac_mem_momentAmbiguitySet _ (smul_mem_nonnegDemandSet hmu hk)⟩
  have hk_rpow_nonneg : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg hk _
  have hσ_k : ∀ i, 0 ≤ ((k ^ (s / 2)) • σ) i := fun i ↦
    mul_nonneg hk_rpow_nonneg ((mem_nonnegDemandSet_iff.mp hσ) i)
  have hpos_sum_le :
      ∑ j : Fin Ny, p j * max 0 (v' j - (U *ᵥ (k • μ)) j) ≤
        ∑ j : Fin Ny, p j * max 0 ((U *ᵥ d_h) j - (U *ᵥ (k • μ)) j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub_right (hv'_le_dh j) _)) (hp j)
  have hcost'_le : tldrCost c p ρ amb v' U x ≤ tldrBarVal c p A H ρ P_M x +
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σ)) +
      ∑ j : Fin Ny, p j * max 0 ((U *ᵥ d_h) j - (U *ᵥ (k • μ)) j) := by
    rw [tldrCost_def, hval_eq]
    have hsup_le : sSup ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d))) '' amb) ≤
        ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) +
          (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σ)) +
          ∑ j : Fin Ny, p j * max 0 ((U *ᵥ d_h) j - (U *ᵥ (k • μ)) j) := by
      refine csSup_le (hamb_ne.image _) ?_
      rintro _ ⟨P, hP_mem, rfl⟩
      dsimp only
      have hP := momentAmbiguitySet.isFiniteSecondMomentProb hP_mem
      have : IsProbabilityMeasure P := hP.isProbabilityMeasure
      have hL_meas : ∀ j : Fin Ny, Measurable (fun d : DemandVec Nd ↦ v' j - (U *ᵥ d) j) :=
        fun j ↦ measurable_const.sub (Finset.measurable_sum Finset.univ fun m _ ↦
          measurable_const.mul (EuclideanSpace.proj m).continuous.measurable)
      have hpos_meas :
          Measurable (fun d : DemandVec Nd ↦ p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d) j))) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_const.max (hL_meas j))
      have hpos_lp :
          MemLp (fun d : DemandVec Nd ↦ p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d) j))) 2 P := by
        refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
        have hL_lp : MemLp (fun d : DemandVec Nd ↦ v' j - (U *ᵥ d) j) 2 P := by
          have hmul : MemLp (fun d : DemandVec Nd ↦ ∑ m : Fin Nd, U j m * d m) 2 P :=
            memLp_finsetSum Finset.univ fun m _ ↦ (hP.memLp_coord m).const_mul (U j m)
          change MemLp (fun d : DemandVec Nd ↦ (fun _ ↦ v' j) d -
            (fun d' : DemandVec Nd ↦ ∑ m : Fin Nd, U j m * d' m) d) 2 P
          exact (memLp_const (v' j)).sub hmul
        refine (hL_lp.norm.mono' (measurable_const.max (hL_meas j)).aestronglyMeasurable
          (.of_forall fun d ↦ ?_)).const_mul (p j)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (abs_nonneg _) (le_abs_self _)
      have hsplit : (fun d : DemandVec Nd ↦ -(p ⬝ᵥ tldrPolicy v' U d)) =
          fun d : DemandVec Nd ↦ (p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d.ofLp) j))) +
            (-(p ⬝ᵥ v')) := by
        ext d
        have hpt : ∀ j, -(p j * tldrPolicy v' U d j) =
            p j * max 0 (v' j - (U *ᵥ d) j) + -(p j * v' j) := fun j ↦ by
          rw [tldrPolicy_apply]
          rcases le_total (v' j) ((U *ᵥ d) j) with hle | hle
          · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]; ring
          · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
        simp only [dotProduct, ← Finset.sum_neg_distrib, hpt, Finset.sum_add_distrib]
      have hP_eq : ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) =
          ρ P (fun d ↦ p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d.ofLp) j))) + -(p ⬝ᵥ v') := by
        rw [hsplit, rho_add_const hρ hP hpos_meas hpos_lp (-(p ⬝ᵥ v'))]
      have hlem2 := rho_dotProduct_posPart_le_moment hρ hσ_k hp v' htldr.U_nonneg hP_mem
      have hmul_eq :
          p ⬝ᵥ (U *ᵥ ((k ^ (s / 2)) • σ).ofLp) = k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σ)) := by
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [hmul_eq, WithLp.ofLp_smul, ← mul_assoc] at hlem2
      linarith
    linarith
  linarith

theorem tldrCost_sub_tldrBarVal_le_moment_zero {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ j, 0 ≤ p j)
    {μ σ ς : DemandVec Nd} {τ s k : ℝ} (hk : 0 ≤ k)
    (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd) (hzero : τ = 0 ∨ ς = 0)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hmin : IsTldrBarMin c p A H ρ (twoPointMechanism μ ς τ s k) x (v, U)) :
    tldrCost c p ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) v U x -
        tldrBarVal c p A H ρ (twoPointMechanism μ ς τ s k) x ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σ)) := by
  have hd_h_eq : twoPointHighLoc μ ς τ s k = k • μ := by
    rw [twoPointHighLoc_def]
    split_ifs; rfl
  have hd_h : twoPointHighLoc μ ς τ s k ∈ nonnegDemandSet Nd := by
    rw [hd_h_eq]; exact smul_mem_nonnegDemandSet hmu hk
  have hP_M_supp : ∀ᵐ d ∂(twoPointMechanism μ ς τ s k),
      d ∈ nonnegDemandSet Nd ∧ d ≤ twoPointHighLoc μ ς τ s k := by
    rw [twoPointMechanism_zero_eq_dirac μ ς τ s k hzero, ae_dirac_iff]
    · exact ⟨smul_mem_nonnegDemandSet hmu hk, hd_h_eq ▸ le_rfl⟩
    · exact (measurableSet_nonnegDemandSet Nd).inter
        (isClosed_le continuous_id continuous_const).measurableSet
  have hbound := tldrCost_sub_tldrBarVal_le_aux hρ hA hp hk hmu hσ hP_M_supp hd_h hmin
  rw [hd_h_eq, WithLp.ofLp_smul] at hbound
  have hsum0 :
      ∑ j : Fin Ny, p j * max 0 ((U *ᵥ (k • μ.ofLp)) j - (U *ᵥ (k • μ.ofLp)) j) = 0 := by
    simp
  linarith

/-- Proposition 3 (`prop:loss-upper-bound`): upper bound on `C(x, y, b^(k), θ^(k)) - V̄`
for both the expectation mechanism `M_0` and the two-point mechanism `M_{ς, τ}`. -/
theorem tldrCost_sub_tldrBarVal_le_moment {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ j, 0 ≤ p j)
    {μ σ ς : DemandVec Nd} {τ s k : ℝ} (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2)
    (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hmin : IsTldrBarMin c p A H ρ (twoPointMechanism μ ς τ s k) x (v, U)) :
    ((τ = 0 ∨ ς = 0) →
      tldrCost c p ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) v U x -
          tldrBarVal c p A H ρ (twoPointMechanism μ ς τ s k) x ≤
        (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σ))) ∧
    ((ς ≠ 0 ∧ 0 < τ) →
      tldrCost c p ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) v U x -
          tldrBarVal c p A H ρ (twoPointMechanism μ ς τ s k) x ≤
        (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σ)) +
          Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ ς))) := by
  have hσ : σ ∈ nonnegDemandSet Nd := fun i ↦ (hς i).trans (hςσ i)
  refine ⟨fun hzero ↦
    tldrCost_sub_tldrBarVal_le_moment_zero hρ hA hp (by linarith) hmu hσ hzero hmin, ?_⟩
  rintro ⟨hς_ne, hτ_pos⟩
  have hne : ¬(τ = 0 ∨ ς = 0) := not_or.mpr ⟨hτ_pos.ne', hς_ne⟩
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ0, hτ1.trans (tauMax_le_one μ ς)⟩
  have hd_h : twoPointHighLoc μ ς τ s k ∈ nonnegDemandSet Nd :=
    twoPointHighLoc_mem_nonnegDemandSet (by linarith) hmu hς
  have hd_l : twoPointLowLoc μ ς τ s k ∈ nonnegDemandSet Nd :=
    twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1
  have hd_le : twoPointLowLoc μ ς τ s k ≤ twoPointHighLoc μ ς τ s k :=
    twoPointLowLoc_le_twoPointHighLoc (by linarith) hς
  have hP_M_supp : ∀ᵐ d ∂(twoPointMechanism μ ς τ s k),
      d ∈ nonnegDemandSet Nd ∧ d ≤ twoPointHighLoc μ ς τ s k := by
    rw [twoPointMechanism_eq_bernoulli _ _ _ _ hτ_mem hτ_pos.ne' hς_ne, ae_iff]
    refine bernoulliMeasure_apply_of_notMem_of_notMem _
      ((measurableSet_nonnegDemandSet Nd).inter
        (isClosed_le continuous_id continuous_const).measurableSet).compl ?_ ?_
    · exact not_not.mpr ⟨hd_h, le_rfl⟩
    · exact not_not.mpr ⟨hd_l, hd_le⟩
  have hbound := tldrCost_sub_tldrBarVal_le_aux hρ hA hp (by linarith) hmu hσ hP_M_supp hd_h hmin
  have hd_h_eq : twoPointHighLoc μ ς τ s k =
      k • μ + (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2)) • ς := by
    rw [twoPointHighLoc_def]
    split_ifs; rfl
  have hdiff_sum :
      ∑ j : Fin Ny, p j * max 0 ((U *ᵥ twoPointHighLoc μ ς τ s k) j - (U *ᵥ (k • μ)) j) =
        Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ ς)) := by
    have hk_rpow : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (by linarith) _
    have hUς_nonneg : ∀ j, 0 ≤ (U *ᵥ ς) j := fun j ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hmin.mem_feasible.U_nonneg j m) (hς m)
    have hterm : ∀ j : Fin Ny,
        (U *ᵥ twoPointHighLoc μ ς τ s k) j - (U *ᵥ (k • μ)) j =
          Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * (U *ᵥ ς) j := fun j ↦ by
      rw [hd_h_eq, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hterm]
    have hmax : ∀ j : Fin Ny,
        max 0 (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * (U *ᵥ ς) j) =
          Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * (U *ᵥ ς) j := fun j ↦
      max_eq_right (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hk_rpow) (hUς_nonneg j))
    simp_rw [hmax]
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [hdiff_sum] at hbound

end Papers.arxiv_2412_17257
