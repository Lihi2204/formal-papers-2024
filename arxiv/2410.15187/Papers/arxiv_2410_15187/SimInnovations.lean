module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.NullBispectrum
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Section 5 Innovation Laws, Cumulants, and Canonical Realizations (`arXiv:2410.15187v1`)

Formalizes the centered innovation measures (`Exp(1) - 1`, `χ²_4 - 4`), raw moments and diagonal
cumulants (`0, 1, 2, 6` and `0, 8, 32, 192`), general 3rd/4th cumulant moment formulas, and
canonical bi-infinite product-space realizations (`iidSeqMeasure`, `coordInnov`) for Section 5 of
`arXiv:2410.15187v1` under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology
open TauCeti.Probability

/-! ### 1. Innovation Laws (`Exp(1) - 1`, `χ²_4 - 4`) and Diagonal Cumulants -/
section InnovationCumulants

/-- Third-order diagonal cumulant expansion in terms of raw moments. -/
theorem diagCumulant_three_eq {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : Measure Ω) :
    diagCumulant 3 f μ =
      (∫ ω, f ω ^ 3 ∂μ) - 3 * (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, f ω ∂μ) +
        2 * (∫ ω, f ω ∂μ) ^ 3 := by
  rw [diagCumulant_def, jointCumulant_def, ← ringSetCumulant_real_eq_setCumulant,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    ringSetCumulant_triple (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)]
  have hm2 (i j : Fin 3) (hij : i ≠ j) :
      jointMomentSetFun (fun _ : Fin 3 ↦ f) μ {i, j} = ∫ ω, f ω ^ 2 ∂μ := by
    rw [jointMomentSetFun_def]; simp_rw [Finset.prod_pair hij, ← sq]
  have hm3 : jointMomentSetFun (fun _ : Fin 3 ↦ f) μ {0, 1, 2} = ∫ ω, f ω ^ 3 ∂μ := by
    rw [jointMomentSetFun_def]
    simp_rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  simp only [jointMomentSetFun_singleton, hm3, hm2 0 1 (by decide),
    hm2 0 2 (by decide), hm2 1 2 (by decide)]; ring

/-- Fourth-order diagonal cumulant expansion `κ_4 = μ_4 - 3 μ_2^2` for a centered variable. -/
theorem diagCumulant_four_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} {μ : Measure Ω} (hf : ∫ ω, f ω ∂μ = 0) :
    diagCumulant 4 f μ = (∫ ω, f ω ^ 4 ∂μ) - 3 * (∫ ω, f ω ^ 2 ∂μ) ^ 2 := by
  let Z : Fin 2 × Fin 2 → Ω → ℂ := fun _ ω ↦ (f ω : ℂ)
  have h := complexJointCumulant_prod_two_two_of_centered Z μ fun _ ↦ by
    dsimp only [Z]; rw [integral_complex_ofReal, hf, Complex.ofReal_zero]
  have hlhs : complexJointCumulant (Finset.univ : Finset (Fin 2))
      (fun a ω ↦ Z (a, 0) ω * Z (a, 1) ω) μ = (diagCumulant 2 (fun ω ↦ f ω ^ 2) μ : ℂ) := by
    rw [show (fun a : Fin 2 ↦ fun ω ↦ Z (a, 0) ω * Z (a, 1) ω) =
          fun _ ω ↦ ((f ω ^ 2 : ℝ) : ℂ) by ext _ ω; simp [Z, sq],
      complexJointCumulant_ofReal_eq_jointCumulant, ← diagCumulant_def]
  have hB (B : Finset (Fin 2 × Fin 2)) :
      complexJointCumulant B Z μ = (diagCumulant B.card f μ : ℂ) := by
    dsimp only [Z]
    rw [complexJointCumulant_ofReal_eq_jointCumulant, jointCumulant_const_eq_diagCumulant]
  rw [hlhs, hB, hB, hB, hB, hB] at h
  simp only [show (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 by decide,
    show ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)).card = 2 by decide,
    show ({(0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)).card = 2 by decide,
    show ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)).card = 2 by decide,
    show ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).card = 2 by decide] at h
  have hreal : diagCumulant 2 (fun ω ↦ f ω ^ 2) μ =
      diagCumulant 4 f μ + diagCumulant 2 f μ * diagCumulant 2 f μ +
        diagCumulant 2 f μ * diagCumulant 2 f μ :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_add, Complex.ofReal_mul] using h)
  rw [diagCumulant_two, diagCumulant_two, hf,
    show (fun ω ↦ (f ω ^ 2) ^ 2) = fun ω ↦ f ω ^ 4 by ext ω; ring] at hreal
  linarith

/-- Invariance of `diagCumulant r` under distributional equality `IdentDistrib X id P μ`. -/
theorem diagCumulant_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : IdentDistrib X id P μ) (r : ℕ) :
    diagCumulant r X P = diagCumulant r id μ := by
  have hmap : P.map X = μ := by simpa [Measure.map_id] using hX.map_eq
  rw [diagCumulant_def, diagCumulant_def, jointCumulant_eq_sum_finpartition,
    jointCumulant_eq_sum_finpartition]
  refine Finset.sum_congr rfl fun P' _ ↦ congrArg _ <| Finset.prod_congr rfl fun I _ ↦ ?_
  have hint := integral_map hX.aemeasurable_fst
    (measurable_id.pow_const I.card).aestronglyMeasurable
  rw [hmap] at hint; simpa [Finset.prod_const] using hint.symm

private lemma diagCumulants_of_centered_moments {μ : Measure ℝ} {m₂ m₃ m₄ : ℝ}
    (hm1 : ∫ x, x ^ 1 ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = m₂)
    (hm3 : ∫ x, x ^ 3 ∂μ = m₃) (hm4 : ∫ x, x ^ 4 ∂μ = m₄) :
    diagCumulant 1 id μ = 0 ∧ diagCumulant 2 id μ = m₂ ∧
      diagCumulant 3 id μ = m₃ ∧ diagCumulant 4 id μ = m₄ - 3 * m₂ ^ 2 := by
  have hm0 : ∫ x, x ∂μ = 0 := by simpa using hm1
  refine ⟨by rw [diagCumulant_one]; exact hm0,
    by rw [diagCumulant_two]; simp only [id_eq]; rw [hm2, hm0]; ring,
    by rw [diagCumulant_three_eq]; simp only [id_eq]; rw [hm3, hm2, hm0]; ring,
    by rw [diagCumulant_four_of_integral_eq_zero (f := id) hm0]; simp only [id_eq]; rw [hm4, hm2]⟩

private lemma memLp_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp id p (gammaMeasure a r) := by
  by_cases hp0 : p = 0
  · subst hp0; exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · rw [← integrable_norm_rpow_iff aestronglyMeasurable_id hp0 hp]
    exact ((integrable_rpow_gammaMeasure_iff ha hr p.toReal).mpr
      (by linarith [ENNReal.toReal_pos hp0 hp])).congr
      ((ae_pos_gammaMeasure a r).mono fun x hx ↦ by simp [Real.norm_of_nonneg hx.le])

private lemma memLp_id_map_sub_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (m : ℝ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp id p ((gammaMeasure a r).map (fun x ↦ x - m)) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_id_gammaMeasure ha hr p hp).sub (memLp_const m)

private lemma integral_pow_map_sub_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (m : ℝ)
    (c : ℕ → ℝ) (hc : ∀ k, ∫ x, x ^ k ∂gammaMeasure a r = c k) (n : ℕ) :
    ∫ x, x ^ n ∂((gammaMeasure a r).map (fun x ↦ x - m)) =
      ∑ k ∈ Finset.range (n + 1), ((-m) ^ (n - k) * (n.choose k : ℝ)) * c k := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun x : ℝ ↦ (x - m) ^ n) = fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), ((-m) ^ (n - k) * (n.choose k : ℝ)) * x ^ k := by
    ext x; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun k _ ↦ (integrable_pow_gammaMeasure ha hr k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hc k]

/-- Centering map `x ↦ x - 1` for unit-rate exponential innovations. -/
def expCentered (x : ℝ) : ℝ := x - 1
theorem expCentered_def : expCentered = fun x : ℝ ↦ x - 1 := rfl
theorem expCentered_apply (x : ℝ) : expCentered x = x - 1 := rfl

/-- Centered unit-rate exponential innovation law `Exp(1) - 1`. -/
noncomputable def expCenteredMeasure : Measure ℝ := (expMeasure 1).map (fun x ↦ x - 1)
theorem expCenteredMeasure_def : expCenteredMeasure = (expMeasure 1).map (fun x ↦ x - 1) := rfl

theorem isProbabilityMeasure_expCenteredMeasure : IsProbabilityMeasure expCenteredMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [expCenteredMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem memLp_id_expCenteredMeasure' (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp id p expCenteredMeasure :=
  memLp_id_map_sub_gammaMeasure zero_lt_one zero_lt_one 1 p hp
theorem memLp_id_expCenteredMeasure (p : ℕ) : MemLp id (p : ℝ≥0∞) expCenteredMeasure :=
  memLp_id_expCenteredMeasure' p (ENNReal.natCast_ne_top p)

private lemma expCentered_moments :
    (∫ x, x ^ 1 ∂expCenteredMeasure = 0) ∧ (∫ x, x ^ 2 ∂expCenteredMeasure = 1) ∧
      (∫ x, x ^ 3 ∂expCenteredMeasure = 2) ∧ (∫ x, x ^ 4 ∂expCenteredMeasure = 9) := by
  have h := integral_pow_map_sub_gamma zero_lt_one zero_lt_one 1 (fun k ↦ (k.factorial : ℝ))
    (fun k ↦ by rw [integral_pow_gammaMeasure zero_lt_one zero_lt_one k, Real.Gamma_one,
      one_pow, mul_one, div_one, show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring,
      Real.Gamma_nat_eq_factorial])
  rw [expCenteredMeasure_def, expMeasure, h 1, h 2, h 3, h 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.choose]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem integral_pow_expCenteredMeasure_one : ∫ x, x ^ 1 ∂expCenteredMeasure = 0 :=
  expCentered_moments.1
theorem integral_pow_expCenteredMeasure_two : ∫ x, x ^ 2 ∂expCenteredMeasure = 1 :=
  expCentered_moments.2.1
theorem integral_pow_expCenteredMeasure_three : ∫ x, x ^ 3 ∂expCenteredMeasure = 2 :=
  expCentered_moments.2.2.1
theorem integral_pow_expCenteredMeasure_four : ∫ x, x ^ 4 ∂expCenteredMeasure = 9 :=
  expCentered_moments.2.2.2

private lemma diagCumulants_expCenteredMeasure :
    diagCumulant 1 id expCenteredMeasure = 0 ∧ diagCumulant 2 id expCenteredMeasure = 1 ∧
      diagCumulant 3 id expCenteredMeasure = 2 ∧ diagCumulant 4 id expCenteredMeasure = 6 := by
  have h := diagCumulants_of_centered_moments integral_pow_expCenteredMeasure_one
    integral_pow_expCenteredMeasure_two integral_pow_expCenteredMeasure_three
    integral_pow_expCenteredMeasure_four
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rw [h.2.2.2]; norm_num

theorem diagCumulant_one_id_expCenteredMeasure : diagCumulant 1 id expCenteredMeasure = 0 :=
  diagCumulants_expCenteredMeasure.1
theorem diagCumulant_two_id_expCenteredMeasure : diagCumulant 2 id expCenteredMeasure = 1 :=
  diagCumulants_expCenteredMeasure.2.1
theorem diagCumulant_three_id_expCenteredMeasure : diagCumulant 3 id expCenteredMeasure = 2 :=
  diagCumulants_expCenteredMeasure.2.2.1
theorem diagCumulant_four_id_expCenteredMeasure : diagCumulant 4 id expCenteredMeasure = 6 :=
  diagCumulants_expCenteredMeasure.2.2.2
theorem diagCumulant_four_id_expCenteredMeasure_ne_nine :
    diagCumulant 4 id expCenteredMeasure ≠ 9 := by
  rw [diagCumulant_four_id_expCenteredMeasure]; norm_num

/-- Centered `χ²_4` innovation law `χ²_4 - 4`. -/
noncomputable def chiSq4CenteredMeasure : Measure ℝ := (chiSquaredMeasure 4).map (fun x ↦ x - 4)
theorem chiSq4CenteredMeasure_def :
    chiSq4CenteredMeasure = (chiSquaredMeasure 4).map (fun x ↦ x - 4) := rfl

theorem chiSquaredMeasure_four_eq_conv_expMeasure :
    chiSquaredMeasure 4 = expMeasure (1 / 2) ∗ expMeasure (1 / 2) := by
  rw [← chiSquaredMeasure_two,
    chiSquaredMeasure_conv_chiSquaredMeasure (by norm_num) (by norm_num)]; norm_num

private lemma chiSquaredMeasure_four_eq_gammaMeasure :
    chiSquaredMeasure 4 = gammaMeasure 2 (1 / 2) := by
  rw [chiSquaredMeasure_eq_gammaMeasure (by norm_num : (0 : ℝ) < 4)]; norm_num

theorem isProbabilityMeasure_chiSq4CenteredMeasure :
    IsProbabilityMeasure chiSq4CenteredMeasure := by
  have : IsProbabilityMeasure (chiSquaredMeasure 4) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  rw [chiSq4CenteredMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem memLp_id_chiSq4CenteredMeasure' (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp id p chiSq4CenteredMeasure := by
  rw [chiSq4CenteredMeasure_def, chiSquaredMeasure_four_eq_gammaMeasure]
  exact memLp_id_map_sub_gammaMeasure two_pos one_half_pos 4 p hp
theorem memLp_id_chiSq4CenteredMeasure (p : ℕ) : MemLp id (p : ℝ≥0∞) chiSq4CenteredMeasure :=
  memLp_id_chiSq4CenteredMeasure' p (ENNReal.natCast_ne_top p)

private lemma chiSq4Centered_moments :
    (∫ x, x ^ 1 ∂chiSq4CenteredMeasure = 0) ∧ (∫ x, x ^ 2 ∂chiSq4CenteredMeasure = 8) ∧
      (∫ x, x ^ 3 ∂chiSq4CenteredMeasure = 32) ∧ (∫ x, x ^ 4 ∂chiSq4CenteredMeasure = 384) := by
  have h := integral_pow_map_sub_gamma two_pos one_half_pos 4
    (fun k ↦ 2 ^ k * ((k + 1).factorial : ℝ)) (fun k ↦ by
      rw [integral_pow_gammaMeasure two_pos one_half_pos k, Real.Gamma_two, one_mul,
        show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial, one_div, inv_pow, div_inv_eq_mul, mul_comm])
  rw [chiSq4CenteredMeasure_def, chiSquaredMeasure_four_eq_gammaMeasure, h 1, h 2, h 3, h 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.choose]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem integral_pow_chiSq4CenteredMeasure_one : ∫ x, x ^ 1 ∂chiSq4CenteredMeasure = 0 :=
  chiSq4Centered_moments.1
theorem integral_pow_chiSq4CenteredMeasure_two : ∫ x, x ^ 2 ∂chiSq4CenteredMeasure = 8 :=
  chiSq4Centered_moments.2.1
theorem integral_pow_chiSq4CenteredMeasure_three : ∫ x, x ^ 3 ∂chiSq4CenteredMeasure = 32 :=
  chiSq4Centered_moments.2.2.1
theorem integral_pow_chiSq4CenteredMeasure_four : ∫ x, x ^ 4 ∂chiSq4CenteredMeasure = 384 :=
  chiSq4Centered_moments.2.2.2

private lemma diagCumulants_chiSq4CenteredMeasure :
    diagCumulant 1 id chiSq4CenteredMeasure = 0 ∧ diagCumulant 2 id chiSq4CenteredMeasure = 8 ∧
      diagCumulant 3 id chiSq4CenteredMeasure = 32 ∧
      diagCumulant 4 id chiSq4CenteredMeasure = 192 := by
  have h := diagCumulants_of_centered_moments integral_pow_chiSq4CenteredMeasure_one
    integral_pow_chiSq4CenteredMeasure_two integral_pow_chiSq4CenteredMeasure_three
    integral_pow_chiSq4CenteredMeasure_four
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rw [h.2.2.2]; norm_num

theorem diagCumulant_one_id_chiSq4CenteredMeasure :
    diagCumulant 1 id chiSq4CenteredMeasure = 0 := diagCumulants_chiSq4CenteredMeasure.1
theorem diagCumulant_two_id_chiSq4CenteredMeasure :
    diagCumulant 2 id chiSq4CenteredMeasure = 8 := diagCumulants_chiSq4CenteredMeasure.2.1
theorem diagCumulant_three_id_chiSq4CenteredMeasure :
    diagCumulant 3 id chiSq4CenteredMeasure = 32 := diagCumulants_chiSq4CenteredMeasure.2.2.1
theorem diagCumulant_four_id_chiSq4CenteredMeasure :
    diagCumulant 4 id chiSq4CenteredMeasure = 192 := diagCumulants_chiSq4CenteredMeasure.2.2.2
theorem diagCumulant_four_id_chiSq4CenteredMeasure_ne_raw_fourth :
    diagCumulant 4 id chiSq4CenteredMeasure ≠ ∫ x, x ^ 4 ∂chiSq4CenteredMeasure := by
  rw [diagCumulant_four_id_chiSq4CenteredMeasure, integral_pow_chiSq4CenteredMeasure_four]
  norm_num

end InnovationCumulants

/-! ### 2. Canonical Product-Space Realizations (Joint Non-Vacuity) -/
section CanonicalRealizations

/-- Bi-infinite product measure `⊗_{t ∈ ℤ} μ` on `ℤ → ℝ`. -/
noncomputable def iidSeqMeasure (μ : Measure ℝ) : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ μ
theorem iidSeqMeasure_def (μ : Measure ℝ) :
    iidSeqMeasure μ = Measure.infinitePi fun _ : ℤ ↦ μ := rfl

/-- Coordinate innovation process `ε_t(ω) = ω t` on `ℤ → ℝ`. -/
def coordInnov (t : ℤ) (ω : ℤ → ℝ) : ℝ := ω t
theorem coordInnov_def : coordInnov = fun (t : ℤ) (ω : ℤ → ℝ) ↦ ω t := rfl
theorem coordInnov_apply (t : ℤ) (ω : ℤ → ℝ) : coordInnov t ω = ω t := rfl

theorem isProbabilityMeasure_iidSeqMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidSeqMeasure μ) := by rw [iidSeqMeasure_def]; infer_instance

theorem isTwoSidedIID_coordInnov {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsTwoSidedIID coordInnov (iidSeqMeasure μ) := by
  have : IsProbabilityMeasure (iidSeqMeasure μ) := isProbabilityMeasure_iidSeqMeasure
  rw [isTwoSidedIID_iff, iidSeqMeasure_def]
  exact ⟨iIndepFun_infinitePi (X := fun _ : ℤ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id,
    fun t ↦ Measure.identDistrib_eval_infinitePi μ t 0⟩

theorem identDistrib_coordInnov_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IdentDistrib (coordInnov 0) id (iidSeqMeasure μ) μ := by
  refine ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, ?_⟩
  rw [Measure.map_id, iidSeqMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℤ ↦ μ) 0

/-- Joint non-vacuity witness: all three centered innovation laws (`Exp(1) - 1`, `χ²_4 - 4`,
`N(0, 1)`) admit canonical i.i.d. coordinate realizations on `ℤ → ℝ`. -/
theorem simModels_canonical_realizations :
    (IsProbabilityMeasure (iidSeqMeasure expCenteredMeasure) ∧
      IsTwoSidedIID coordInnov (iidSeqMeasure expCenteredMeasure) ∧
      IdentDistrib (coordInnov 0) id (iidSeqMeasure expCenteredMeasure) expCenteredMeasure) ∧
    (IsProbabilityMeasure (iidSeqMeasure chiSq4CenteredMeasure) ∧
      IsTwoSidedIID coordInnov (iidSeqMeasure chiSq4CenteredMeasure) ∧
      IdentDistrib (coordInnov 0) id (iidSeqMeasure chiSq4CenteredMeasure)
        chiSq4CenteredMeasure) ∧
    (IsProbabilityMeasure (iidSeqMeasure (gaussianReal 0 1)) ∧
      IsTwoSidedIID coordInnov (iidSeqMeasure (gaussianReal 0 1)) ∧
      IdentDistrib (coordInnov 0) id (iidSeqMeasure (gaussianReal 0 1)) (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure expCenteredMeasure := isProbabilityMeasure_expCenteredMeasure
  have : IsProbabilityMeasure chiSq4CenteredMeasure := isProbabilityMeasure_chiSq4CenteredMeasure
  exact ⟨⟨isProbabilityMeasure_iidSeqMeasure, isTwoSidedIID_coordInnov,
      identDistrib_coordInnov_zero⟩,
    ⟨isProbabilityMeasure_iidSeqMeasure, isTwoSidedIID_coordInnov,
      identDistrib_coordInnov_zero⟩,
    ⟨isProbabilityMeasure_iidSeqMeasure, isTwoSidedIID_coordInnov,
      identDistrib_coordInnov_zero⟩⟩

end CanonicalRealizations

end Papers.arxiv_2410_15187
