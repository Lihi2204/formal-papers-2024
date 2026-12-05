module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Mendelson, Grigoris Paouris, Roman
   Vershynin, "Can we spot a fake?", arXiv:2410.18880 (v1), https://arxiv.org/abs/2410.18880.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18880.Defs
public import Papers.arxiv_2410_18880.DetectableUpper
public import Papers.arxiv_2410_18880.NonGaussianAndFocused
public import Papers.arxiv_2410_18880.UndetectableLower

import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.Concentration.TalagrandCorollaries
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.Herbst
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Concrete Examples and Non-Vacuity Witnesses (`arXiv:2410.18880v1`, Sections 1.4, 1.5, 5.1, 5.3)

This module formalizes the three canonical examples analyzed in Mendelson, Paouris, and Vershynin,
*Can we spot a fake?* (`arXiv:2410.18880v1`), together with concrete intended-domain inhabitation
witnesses for the main upper and lower theorems:

- `ballComplementSet` (`Tₙ = {t ∈ ℝⁿ : ‖t‖₂ ≥ 1}`, Section 1.4, Eq. (1.7)): high symmetry,
  closedness, `inradius = 1`, `scaledGaussianWidth n Tₙ = 𝔼[‖X‖₂] ≤ √n`, and
  `detectabilityRadius n Tₙ ≤ 2 √n + √(8 ln 10)`.
- `sparseBallComplementSet` (`T_{n,s} = {t ∈ ℝⁿ : ‖t‖₂ ≥ 1, ‖t‖₀ ≤ s}`, Section 1.5, Eq. (1.8)):
  high symmetry, closedness, `inradius = 1`, and sparse width upper bound.
- `fixedFirstCoordUnitSphere` (`T = {t ∈ ℝⁿ : ‖t‖₂ = 1, |t₁| = 1/2}`, Sections 5.1 & 5.3,
  Eq. (5.1)): separation between `scaledGaussianWidth n T` (growing as `(√3 / 2) w̄(T_{n-1})`,
  i.e., `Θ(√n)`), constant detectability radius `detectabilityRadius n T ≤ 100`, and constant
  focused Gaussian width `focusedGaussianWidth n T ≤ 2 √(2 / π)`.
- Concrete joint-satisfiability witnesses for `detectable_upper` and `undetectable_lower` in
  dimension `n = 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_18880

/-! ### Section 1.4: Unrestricted Perturbations `Tₙ = {t ∈ ℝⁿ : ‖t‖₂ ≥ 1}` -/

section BallComplement

/-- **Equation (1.7) (Section 1.4)**: the set `Tₙ = {t ∈ ℝⁿ : ‖t‖₂ ≥ 1}` of all vectors of
Euclidean norm at least `1`. -/
def ballComplementSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {t | 1 ≤ ‖t‖}

theorem ballComplementSet_def (n : ℕ) :
    ballComplementSet n = {t : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖t‖} :=
  rfl

theorem isClosed_ballComplementSet (n : ℕ) : IsClosed (ballComplementSet n) :=
  isClosed_le continuous_const continuous_norm

theorem isOriginSymmetric_ballComplementSet (n : ℕ) : isOriginSymmetric (ballComplementSet n) := by
  intro t ht
  simpa [ballComplementSet_def] using ht

theorem isHighlySymmetric_ballComplementSet (n : ℕ) : IsHighlySymmetric (ballComplementSet n) := by
  intro x hx y _ hxy
  exact le_trans hx hxy

theorem inradius_ballComplementSet {n : ℕ} (hn : 0 < n) :
    inradius (ballComplementSet n) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ ballComplementSet n := by simp [ballComplementSet_def, he₀_norm]
  refine le_antisymm ?_ ?_
  · calc inradius (ballComplementSet n) ≤ ‖e₀‖ := inradius_le he₀_mem
      _ = 1 := he₀_norm
  · refine le_csInf ⟨‖e₀‖, ⟨e₀, he₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ht

/-- For every `x ∈ ℝⁿ`, `sup_{t ∈ Tₙ} ⟪x, t / ‖t‖₂²⟫ = ‖x‖₂`. -/
theorem scaledSup_ballComplementSet {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    scaledSup (ballComplementSet n) x = ‖x‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hρ : 0 < inradius (ballComplementSet n) := by
    rw [inradius_ballComplementSet hn]; exact zero_lt_one
  have hT_ne : (ballComplementSet n).Nonempty := nonempty_of_inradius_pos hρ
  have hbdd : ∀ z : EuclideanSpace ℝ (Fin n),
      BddAbove ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ z t / ‖t‖ ^ 2) ''
        ballComplementSet n) := by
    intro z
    refine ⟨‖z‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : 1 ≤ ‖t‖ := ht
    have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht1
    calc inner ℝ z t / ‖t‖ ^ 2
        ≤ (‖z‖ * ‖t‖) / ‖t‖ ^ 2 :=
          div_le_div_of_nonneg_right (real_inner_le_norm z t) (sq_nonneg _)
      _ = ‖z‖ / ‖t‖ := by field_simp [ht_pos.ne']
      _ ≤ ‖z‖ := div_le_self (norm_nonneg _) ht1
  refine le_antisymm ?_ ?_
  · refine csSup_le (hT_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : 1 ≤ ‖t‖ := ht
    have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht1
    calc inner ℝ x t / ‖t‖ ^ 2
        ≤ (‖x‖ * ‖t‖) / ‖t‖ ^ 2 :=
          div_le_div_of_nonneg_right (real_inner_le_norm x t) (sq_nonneg _)
      _ = ‖x‖ / ‖t‖ := by field_simp [ht_pos.ne']
      _ ≤ ‖x‖ := div_le_self (norm_nonneg _) ht1
  · by_cases hx : x = 0
    · simp only [hx, norm_zero]
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he₀_mem : e₀ ∈ ballComplementSet n := by simp [ballComplementSet_def, e₀]
      calc (0 : ℝ) = inner ℝ (0 : EuclideanSpace ℝ (Fin n)) e₀ / ‖e₀‖ ^ 2 := by simp
        _ ≤ scaledSup (ballComplementSet n) 0 := le_csSup (hbdd 0) ⟨e₀, he₀_mem, rfl⟩
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let t₀ : EuclideanSpace ℝ (Fin n) := (1 / ‖x‖) • x
      have ht₀_norm : ‖t₀‖ = 1 := by
        simp [t₀, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have ht₀_mem : t₀ ∈ ballComplementSet n := by simp [ballComplementSet_def, ht₀_norm]
      calc ‖x‖ = inner ℝ x t₀ / ‖t₀‖ ^ 2 := by
            rw [ht₀_norm]
            simp only [t₀, one_pow, div_one, inner_smul_right, real_inner_self_eq_norm_sq, one_div]
            field_simp [hx_pos.ne']
        _ ≤ scaledSup (ballComplementSet n) x := le_csSup (hbdd x) ⟨t₀, ht₀_mem, rfl⟩

/-- **Section 1.4**: `w̄(Tₙ) = 𝔼[‖X‖₂]` for `n ≥ 1`. -/
theorem scaledGaussianWidth_ballComplementSet_eq_integral_norm {n : ℕ} (hn : 0 < n) :
    scaledGaussianWidth n (ballComplementSet n) =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [scaledGaussianWidth_def, scaledWidth_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ scaledSup_ballComplementSet hn x)

private lemma stdGaussian_coord_map {n : ℕ} (i : Fin n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ x.ofLp i) = gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian (ι := Fin n), Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) ∘
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) = fun y ↦ y i := rfl
  rw [hcomp]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq

private lemma integrable_coord_sq_stdGaussian {n : ℕ} (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) := by fun_prop
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
    simpa [pow_two] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [← stdGaussian_coord_map i] at hsq
  exact hsq.comp_aemeasurable hmeas.aemeasurable

private lemma integral_coord_sq_stdGaussian {n : ℕ} (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), (x.ofLp i) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) := by fun_prop
  calc ∫ x : EuclideanSpace ℝ (Fin n), (x.ofLp i) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      = ∫ t : ℝ, t ^ 2 ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).map fun x ↦ x.ofLp i) :=
        (integral_map hmeas.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
    _ = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := by rw [stdGaussian_coord_map i]
    _ = 1 := by
        have hv := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)] at hv
        have hid0 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
        simp only [hid0, NNReal.coe_one, Pi.pow_apply, id_eq] at hv
        linarith

/-- **Section 1.4**: `w̄(Tₙ) ≤ √n` by Cauchy–Schwarz / Jensen on `𝔼[‖X‖₂]`. -/
theorem scaledGaussianWidth_ballComplementSet_le_sqrt {n : ℕ} (hn : 0 < n) :
    scaledGaussianWidth n (ballComplementSet n) ≤ Real.sqrt n := by
  rw [scaledGaussianWidth_ballComplementSet_eq_integral_norm hn]
  have hnorm_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin n))).integrable_of_lipschitzWith
      (C := 1) hnorm_lip
  have hsum : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (x.ofLp i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hint_finset : ∀ s : Finset (Fin n),
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, (x.ofLp i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (integrable_coord_sq_stdGaussian a).add ih
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [hsum]; exact hint_finset Finset.univ
  have hsq_eval : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = n := by
    rw [hsum]
    have hsum_int : ∀ s : Finset (Fin n),
        (∫ x : EuclideanSpace ℝ (Fin n), ∑ i ∈ s, (x.ofLp i) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one]
        rw [integral_add (integrable_coord_sq_stdGaussian a) (hint_finset s),
          integral_coord_sq_stdGaussian a, ih, add_comm]
    simpa using hsum_int Finset.univ
  set m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  have hnonneg_sq : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ - m) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hexpand_eq : ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ - m) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) - m ^ 2 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ - m) ^ 2) =
        fun x ↦ (‖x‖ ^ 2 - 2 * m * ‖x‖) + m ^ 2 := by ext x; ring
    have hint_diff : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 - 2 * m * ‖x‖)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      hint_sq.sub (hint_norm.const_mul (2 * m))
    rw [hfun, integral_add hint_diff (integrable_const (m ^ 2)),
      integral_sub hint_sq (hint_norm.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ x, ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) - 2 * m * m + m ^ 2 = _
    ring
  have hjensen : m ^ 2 ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by linarith
  rw [hsq_eval] at hjensen
  exact Real.le_sqrt_of_sq_le hjensen

/-- **Section 1.4**: `r(Tₙ) ≤ 2 √n + √(8 ln 10)` for `n ≥ 1`. -/
theorem detectabilityRadius_ballComplementSet_le {n : ℕ} (hn : 0 < n) :
    detectabilityRadius n (ballComplementSet n) ≤
      2 * Real.sqrt n + Real.sqrt (8 * Real.log 10) := by
  have hρ : 0 < inradius (ballComplementSet n) := by
    rw [inradius_ballComplementSet hn]; exact zero_lt_one
  calc detectabilityRadius n (ballComplementSet n)
      ≤ 2 * scaledGaussianWidth n (ballComplementSet n) +
          Real.sqrt (8 * Real.log 10) / inradius (ballComplementSet n) :=
        detectabilityRadius_le hρ
    _ ≤ 2 * Real.sqrt n + Real.sqrt (8 * Real.log 10) := by
        rw [inradius_ballComplementSet hn, div_one]
        linarith [scaledGaussianWidth_ballComplementSet_le_sqrt hn]

/-- **Section 1.4**: `w̄(Tₙ) ≥ √(n - 4)` for `4 ≤ n`, proved via Gaussian variance concentration
`Var[‖X‖₂] ≤ 4` and `𝔼[‖X‖₂²] = n`. -/
theorem scaledGaussianWidth_ballComplementSet_ge_sqrt_sub {n : ℕ} (hn : 4 ≤ n) :
    Real.sqrt ((n : ℝ) - 4) ≤ scaledGaussianWidth n (ballComplementSet n) := by
  have hn0 : 0 < n := by omega
  rw [scaledGaussianWidth_ballComplementSet_eq_integral_norm hn0]
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hnorm_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hsum : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (x.ofLp i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hint_finset : ∀ s : Finset (Fin n),
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, (x.ofLp i) ^ 2) γ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (integrable_coord_sq_stdGaussian a).add ih
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) γ := by
    rw [hsum]; exact hint_finset Finset.univ
  have hsq_eval : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 ∂γ = n := by
    rw [hsum]
    have hsum_int : ∀ s : Finset (Fin n),
        (∫ x : EuclideanSpace ℝ (Fin n), ∑ i ∈ s, (x.ofLp i) ^ 2 ∂γ) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one]
        rw [integral_add (integrable_coord_sq_stdGaussian a) (hint_finset s),
          integral_coord_sq_stdGaussian a, ih, add_comm]
    simpa using hsum_int Finset.univ
  set m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂γ
  have hm_nonneg : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hvar_le : variance (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) γ ≤ 4 := by
    have h := variance_le_of_gaussian_median_tail (P := γ) (M := m) continuous_norm.measurable
      (C := 2) (v := 2) (by norm_num) (by norm_num) fun s hs ↦ ?_
    · linarith
    · simpa [NNReal.coe_one, one_pow, mul_one, m] using
        measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hnorm_lip hs
  have hmem2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) 2 γ :=
    (memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mpr hint_sq
  rw [variance_eq_sub hmem2] at hvar_le
  simp only [Pi.pow_apply, hsq_eval] at hvar_le
  exact Real.sqrt_le_iff.mpr ⟨hm_nonneg, by linarith⟩

/-- **Section 1.4**: `r(Tₙ) ≥ 2 √(n - 4) - √(8 ln(5/4))` for `5 ≤ n`. -/
theorem detectabilityRadius_ballComplementSet_ge {n : ℕ} (hn : 5 ≤ n) :
    2 * Real.sqrt ((n : ℝ) - 4) - Real.sqrt (8 * Real.log (5 / 4)) ≤
      detectabilityRadius n (ballComplementSet n) := by
  have hn0 : 0 < n := by omega
  have hρ : 0 < inradius (ballComplementSet n) := by
    rw [inradius_ballComplementSet hn0]; exact zero_lt_one
  calc 2 * Real.sqrt ((n : ℝ) - 4) - Real.sqrt (8 * Real.log (5 / 4))
      ≤ 2 * scaledGaussianWidth n (ballComplementSet n) -
          Real.sqrt (8 * Real.log (5 / 4)) / inradius (ballComplementSet n) := by
        rw [inradius_ballComplementSet hn0, div_one]
        linarith [scaledGaussianWidth_ballComplementSet_ge_sqrt_sub (by omega : 4 ≤ n)]
    _ ≤ detectabilityRadius n (ballComplementSet n) :=
        detectabilityRadius_ge (isClosed_ballComplementSet n)
          (isHighlySymmetric_ballComplementSet n) hρ

end BallComplement

/-! ### Sections 5.1 & 5.3: Non-Sharpness Example `T = {t ∈ ℝⁿ : ‖t‖₂ = 1, |t₁| = 1/2}` -/

section NonSharpnessExample

/-- **Equation (5.1) (Sections 5.1 & 5.3)**: the set of unit vectors in `ℝⁿ` (`n ≥ 2`) whose
first coordinate equals `± 1 / 2`. -/
def fixedFirstCoordUnitSphere (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {t | ‖t‖ = 1 ∧ |t.ofLp 0| = 1 / 2}

theorem fixedFirstCoordUnitSphere_def (n : ℕ) [NeZero n] :
    fixedFirstCoordUnitSphere n =
      {t : EuclideanSpace ℝ (Fin n) | ‖t‖ = 1 ∧ |t.ofLp 0| = 1 / 2} :=
  rfl

theorem isOriginSymmetric_fixedFirstCoordUnitSphere (n : ℕ) [NeZero n] :
    isOriginSymmetric (fixedFirstCoordUnitSphere n) := by
  intro t ht
  exact ⟨by simpa using ht.1, by simpa using ht.2⟩

private noncomputable def twoCoordUnitVec (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin n) 1 +
    (Real.sqrt 3 / 2) • EuclideanSpace.single ⟨1, hn⟩ 1

private lemma twoCoordUnitVec_mem {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    twoCoordUnitVec n hn ∈ fixedFirstCoordUnitSphere n := by
  have hne : (0 : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  have h0 : (twoCoordUnitVec n hn).ofLp 0 = 1 / 2 := by
    simp [twoCoordUnitVec, EuclideanSpace.single, hne]
  have h1 : (twoCoordUnitVec n hn).ofLp ⟨1, hn⟩ = Real.sqrt 3 / 2 := by
    simp [twoCoordUnitVec, EuclideanSpace.single, Ne.symm hne]
  have hother : ∀ i : Fin n, i ≠ 0 → i ≠ ⟨1, hn⟩ → (twoCoordUnitVec n hn).ofLp i = 0 := by
    intro i hi0 hi1
    simp [twoCoordUnitVec, EuclideanSpace.single, Ne.symm hi0, Ne.symm hi1]
  have hnorm_sq : ‖twoCoordUnitVec n hn‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ i : Fin n, ‖(twoCoordUnitVec n hn).ofLp i‖ ^ 2 =
        ‖(twoCoordUnitVec n hn).ofLp 0‖ ^ 2 + ‖(twoCoordUnitVec n hn).ofLp ⟨1, hn⟩‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
      congr 1
      have hmem1 : (⟨1, hn⟩ : Fin n) ∈ Finset.univ.erase (0 : Fin n) :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem1]
      have hzero : ∑ i ∈ (Finset.univ.erase (0 : Fin n)).erase ⟨1, hn⟩,
          ‖(twoCoordUnitVec n hn).ofLp i‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi1 : i ≠ ⟨1, hn⟩ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hother i hi0 hi1]
      rw [hzero, add_zero]
    rw [hsplit, h0, h1]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨?_, by rw [h0]; norm_num⟩
  nlinarith [norm_nonneg (twoCoordUnitVec n hn)]

/-- **Section 5.1**: `inradius T = 1` for `T = {t ∈ ℝⁿ : ‖t‖₂ = 1, |t₁| = 1/2}` (`n ≥ 2`). -/
theorem inradius_fixedFirstCoordUnitSphere {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    inradius (fixedFirstCoordUnitSphere n) = 1 := by
  have hmem := twoCoordUnitVec_mem hn
  refine le_antisymm ?_ ?_
  · calc inradius (fixedFirstCoordUnitSphere n) ≤ ‖twoCoordUnitVec n hn‖ := inradius_le hmem
      _ = 1 := hmem.1
  · refine le_csInf ⟨‖twoCoordUnitVec n hn‖, ⟨twoCoordUnitVec n hn, hmem, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact le_of_eq ht.1.symm

/-- **Section 5.1 (Large Scaled Gaussian Width)**: for `n ≥ 2`, `w̄(T) ≥ (√3 / 2) w̄(T_{n-1})`,
which grows as `Θ(√n)` in high dimension. -/
theorem scaledGaussianWidth_fixedFirstCoordUnitSphere_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (Real.sqrt 3 / 2) * scaledGaussianWidth (n - 1) (ballComplementSet (n - 1)) ≤
      scaledGaussianWidth n (fixedFirstCoordUnitSphere n) := by
  have hn1 : 0 < n - 1 := by omega
  have hρ : 0 < inradius (fixedFirstCoordUnitSphere n) := by
    rw [inradius_fixedFirstCoordUnitSphere hn]; exact zero_lt_one
  have hρ_sub : 0 < inradius (ballComplementSet (n - 1)) := by
    rw [inradius_ballComplementSet hn1]; exact zero_lt_one
  let embedFn (v : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if h : i.val = 0 then 0 else v.ofLp ⟨i.val - 1, by omega⟩)
  let tailProj (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
    WithLp.toLp 2 (fun j : Fin (n - 1) ↦ x.ofLp ⟨j.val + 1, by omega⟩)
  have htailProj_meas : Measurable tailProj := by fun_prop
  have hpwise : ∀ x : EuclideanSpace ℝ (Fin n),
      (Real.sqrt 3 / 2) * scaledSup (ballComplementSet (n - 1)) (tailProj x) ≤
        scaledSup (fixedFirstCoordUnitSphere n) x := by
    intro x
    set y : EuclideanSpace ℝ (Fin (n - 1)) := tailProj x
    rw [scaledSup_ballComplementSet hn1 y]
    have hbdd : BddAbove ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) ''
        fixedFirstCoordUnitSphere n) := by
      refine ⟨‖x‖ / inradius (fixedFirstCoordUnitSphere n), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs_pos : 0 < ‖s‖ := norm_pos_of_inradius_pos hρ hs
      calc inner ℝ x s / ‖s‖ ^ 2
          ≤ (‖x‖ * ‖s‖) / ‖s‖ ^ 2 :=
            div_le_div_of_nonneg_right (real_inner_le_norm x s) (sq_nonneg _)
        _ = ‖x‖ / ‖s‖ := by field_simp [hs_pos.ne']
        _ ≤ ‖x‖ / inradius (fixedFirstCoordUnitSphere n) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hρ (inradius_le hs)
    by_cases hy : y = 0
    · simp only [hy, norm_zero, mul_zero]
      have hmem := twoCoordUnitVec_mem hn
      have hneg_mem : -twoCoordUnitVec n hn ∈ fixedFirstCoordUnitSphere n :=
        isOriginSymmetric_fixedFirstCoordUnitSphere n _ hmem
      have h1 : inner ℝ x (twoCoordUnitVec n hn) / ‖twoCoordUnitVec n hn‖ ^ 2 ≤
          scaledSup (fixedFirstCoordUnitSphere n) x := le_csSup hbdd ⟨_, hmem, rfl⟩
      have h2 : inner ℝ x (-twoCoordUnitVec n hn) / ‖-twoCoordUnitVec n hn‖ ^ 2 ≤
          scaledSup (fixedFirstCoordUnitSphere n) x := le_csSup hbdd ⟨_, hneg_mem, rfl⟩
      have hsum0 : inner ℝ x (twoCoordUnitVec n hn) / ‖twoCoordUnitVec n hn‖ ^ 2 +
          inner ℝ x (-twoCoordUnitVec n hn) / ‖-twoCoordUnitVec n hn‖ ^ 2 = 0 := by
        simp [inner_neg_right, neg_div]
      linarith
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let u : EuclideanSpace ℝ (Fin (n - 1)) := (1 / ‖y‖) • y
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      let sgn0 : ℝ := if 0 ≤ x.ofLp 0 then 1 else -1
      have hsgn0_abs : |sgn0| = 1 := by
        simp only [sgn0]; split_ifs <;> norm_num
      have hsgn0_mul : sgn0 * x.ofLp 0 = |x.ofLp 0| := by
        simp only [sgn0]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
      let t : EuclideanSpace ℝ (Fin n) :=
        ((1 / 2) * sgn0) • EuclideanSpace.single (0 : Fin n) 1 +
          (Real.sqrt 3 / 2) • embedFn u
      have ht0 : t.ofLp 0 = (1 / 2) * sgn0 := by
        simp [t, embedFn, EuclideanSpace.single]
      have htsucc : ∀ j : Fin (n - 1),
          t.ofLp ⟨j.val + 1, by omega⟩ = (Real.sqrt 3 / 2) * u.ofLp j := by
        intro j
        have hj0 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
        simp [t, embedFn, EuclideanSpace.single, hj0]
      have hsplit_fin : ∀ f : Fin n → ℝ,
          ∑ i : Fin n, f i = f 0 + ∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := by
        intro f
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Fin.sum_univ_succ]
        congr 1
      have ht_norm_sq : ‖t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, hsplit_fin]
        simp only [ht0, htsucc, Real.norm_eq_abs, sq_abs]
        have hsum_u : ∑ j : Fin (n - 1), u.ofLp j ^ 2 = 1 := by
          have h := hu_norm
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have hmul_sum : ∑ j : Fin (n - 1), ((Real.sqrt 3 / 2) * u.ofLp j) ^ 2 =
            (Real.sqrt 3 / 2) ^ 2 * ∑ j : Fin (n - 1), u.ofLp j ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hmul_sum, hsum_u, mul_one]
        have hsgn_sq : sgn0 ^ 2 = 1 := by
          rw [← sq_abs, hsgn0_abs, one_pow]
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith
      have ht_norm : ‖t‖ = 1 := by nlinarith [norm_nonneg t]
      have ht_mem : t ∈ fixedFirstCoordUnitSphere n := by
        refine ⟨ht_norm, ?_⟩
        rw [ht0, abs_mul, hsgn0_abs, mul_one]; norm_num
      have hinner : inner ℝ x t = (1 / 2) * |x.ofLp 0| + (Real.sqrt 3 / 2) * ‖y‖ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsplit_fin]
        simp only [star_trivial, ht0, htsucc]
        have htail :
            ∑ j : Fin (n - 1), ((Real.sqrt 3 / 2) * u.ofLp j) * x.ofLp ⟨j.val + 1, by omega⟩ =
            (Real.sqrt 3 / 2) * ∑ j : Fin (n - 1), u.ofLp j * y.ofLp j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [y, tailProj]; ring
        have hu_inner : ∑ j : Fin (n - 1), u.ofLp j * y.ofLp j = ‖y‖ := by
          have h := inner_smul_left (𝕜 := ℝ) y y (1 / ‖y‖)
          rw [RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            EuclideanSpace.inner_eq_star_dotProduct] at h
          simp only [star_trivial, dotProduct] at h
          have hu_eq : ∑ j : Fin (n - 1), u.ofLp j * y.ofLp j =
              ∑ j : Fin (n - 1), y.ofLp j * ((1 / ‖y‖) • y).ofLp j :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [hu_eq, h, one_div]; field_simp [hy_pos.ne']
        rw [htail, hu_inner]
        nlinarith [hsgn0_mul]
      calc (Real.sqrt 3 / 2) * ‖y‖
          ≤ (1 / 2) * |x.ofLp 0| + (Real.sqrt 3 / 2) * ‖y‖ := by linarith [abs_nonneg (x.ofLp 0)]
        _ = inner ℝ x t / ‖t‖ ^ 2 := by rw [hinner, ht_norm, one_pow, div_one]
        _ ≤ scaledSup (fixedFirstCoordUnitSphere n) x := le_csSup hbdd ⟨t, ht_mem, rfl⟩
  have hproj_law : (stdGaussian (EuclideanSpace ℝ (Fin n))).map tailProj =
      stdGaussian (EuclideanSpace ℝ (Fin (n - 1))) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hmap1 : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ fun j : Fin m ↦ x.ofLp j.succ) =
        Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) := by
      rw [← map_pi_eq_stdGaussian (ι := Fin (m + 1)), Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ fun j : Fin m ↦ x.ofLp j.succ) ∘
          (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)))) =
          fun z : Fin (m + 1) → ℝ ↦ fun j : Fin m ↦ z j.succ := rfl
      rw [hcomp]
      exact (measurePreserving_snd.comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0)).map_eq
    have htail_eq : tailProj = fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        WithLp.toLp 2 (fun j : Fin m ↦ x.ofLp j.succ) := by
      ext x j; rfl
    rw [htail_eq]
    calc (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map
            (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
              WithLp.toLp 2 (fun j : Fin m ↦ x.ofLp j.succ))
        = ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map
            (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ fun j : Fin m ↦ x.ofLp j.succ)).map
            (WithLp.toLp 2) := (Measure.map_map (by fun_prop) (by fun_prop)).symm
      _ = (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)).map (WithLp.toLp 2) := by
            rw [hmap1]
      _ = stdGaussian (EuclideanSpace ℝ (Fin m)) := map_pi_eq_stdGaussian
  have hint_sub : Integrable (scaledSup (ballComplementSet (n - 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin (n - 1)))) :=
    (logSobolevInequality_stdGaussian
      (E := EuclideanSpace ℝ (Fin (n - 1)))).integrable_of_lipschitzWith
      (C := 1) (lipschitzWith_scaledSup hρ_sub)
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Real.sqrt 3 / 2) * scaledSup (ballComplementSet (n - 1)) (tailProj x))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine Integrable.const_mul ?_ _
    have h1 := hint_sub
    rw [← hproj_law] at h1
    exact h1.comp_aemeasurable htailProj_meas.aemeasurable
  have hint_rhs : Integrable (scaledSup (fixedFirstCoordUnitSphere n))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin n))).integrable_of_lipschitzWith
      (C := 1) (lipschitzWith_scaledSup hρ)
  have hint_eq : ∫ x : EuclideanSpace ℝ (Fin n),
      scaledSup (ballComplementSet (n - 1)) (tailProj x)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      scaledGaussianWidth (n - 1) (ballComplementSet (n - 1)) := by
    calc ∫ x : EuclideanSpace ℝ (Fin n),
            scaledSup (ballComplementSet (n - 1)) (tailProj x)
            ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        = ∫ y : EuclideanSpace ℝ (Fin (n - 1)), scaledSup (ballComplementSet (n - 1)) y
            ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).map tailProj) :=
          (integral_map htailProj_meas.aemeasurable
            (lipschitzWith_scaledSup hρ_sub).continuous.aestronglyMeasurable).symm
      _ = scaledGaussianWidth (n - 1) (ballComplementSet (n - 1)) := by
          rw [hproj_law]; rfl
  calc (Real.sqrt 3 / 2) * scaledGaussianWidth (n - 1) (ballComplementSet (n - 1))
      = ∫ x : EuclideanSpace ℝ (Fin n),
          (Real.sqrt 3 / 2) * scaledSup (ballComplementSet (n - 1)) (tailProj x)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        rw [integral_const_mul, hint_eq]
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin n), scaledSup (fixedFirstCoordUnitSphere n) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        integral_mono hint_lhs hint_rhs hpwise
    _ = scaledGaussianWidth n (fixedFirstCoordUnitSphere n) := rfl

/-- **Section 5.1**: explicit `Ω(√n)` lower bound
`w̄(T) ≥ (√3 / 2) √(n - 5)` for `5 ≤ n`. -/
theorem scaledGaussianWidth_fixedFirstCoordUnitSphere_ge_sqrt_sub {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (Real.sqrt 3 / 2) * Real.sqrt ((n : ℝ) - 5) ≤
      scaledGaussianWidth n (fixedFirstCoordUnitSphere n) := by
  have hsub := scaledGaussianWidth_ballComplementSet_ge_sqrt_sub (n := n - 1) (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) - 4 = (n : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  rw [hcast] at hsub
  calc (Real.sqrt 3 / 2) * Real.sqrt ((n : ℝ) - 5)
      ≤ (Real.sqrt 3 / 2) * scaledGaussianWidth (n - 1) (ballComplementSet (n - 1)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ ≤ scaledGaussianWidth n (fixedFirstCoordUnitSphere n) :=
        scaledGaussianWidth_fixedFirstCoordUnitSphere_ge (by omega)

/-- **Section 5.1 (Constant Detectability Radius `r(T) ≤ 100`)**: for `[NeZero n]` and
`T = {t ∈ ℝⁿ : ‖t‖₂ = 1, |t₁| = 1/2}`, the first-coordinate slab test `A = {x : |x₁| < 25}`
achieves `γₙ(A) ≥ 0.9` and `γₙ(A - 100 T) ≤ 0.1`, proving `r(T) ≤ 100` independent of `n`. -/
theorem detectabilityRadius_fixedFirstCoordUnitSphere_le_hundred {n : ℕ} [NeZero n] :
    detectabilityRadius n (fixedFirstCoordUnitSphere n) ≤ 100 := by
  have hslab_detect : ∀ r : ℝ, 100 ≤ r →
      IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n)))
        (fixedFirstCoordUnitSphere n) r (1 / 10) (1 / 10) := by
    intro r hr
    let A : Set (EuclideanSpace ℝ (Fin n)) := {x | |x.ofLp 0| < r / 4}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt (continuous_abs.comp (EuclideanSpace.proj 0).continuous).measurable
        measurable_const
    have htail : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x : EuclideanSpace ℝ (Fin n) | r / 4 ≤ |x.ofLp 0|} ≤ 1 / 10 := by
      have hcoord_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp 0) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          simp only [NNReal.coe_one, one_mul, Real.dist_eq]
          calc |x.ofLp 0 - y.ofLp 0| = ‖(x - y).ofLp 0‖ := by rw [Real.norm_eq_abs]; rfl
            _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
            _ = dist x y := (dist_eq_norm x y).symm
      have hmeas0 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp 0) := by fun_prop
      have hint0 : ∫ y : EuclideanSpace ℝ (Fin n), y.ofLp 0
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
        calc ∫ y : EuclideanSpace ℝ (Fin n), y.ofLp 0 ∂stdGaussian (EuclideanSpace ℝ (Fin n))
            = ∫ t : ℝ, t ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).map fun y ↦ y.ofLp 0) :=
              (integral_map hmeas0.aemeasurable measurable_id.aestronglyMeasurable).symm
          _ = ∫ t : ℝ, t ∂gaussianReal 0 1 := by rw [stdGaussian_coord_map 0]
          _ = 0 := integral_id_gaussianReal
      have hconc := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
        hcoord_lip (ε := r / 4) (by linarith)
      simp only [hint0, sub_zero, NNReal.coe_one, one_pow, mul_one] at hconc
      have hexp : 2 * Real.exp (-(r / 4) ^ 2 / 2) ≤ 1 / 10 := by
        have hsq : 312 ≤ (r / 4) ^ 2 / 2 := by nlinarith
        have h1 : Real.exp (-(r / 4) ^ 2 / 2) ≤ Real.exp (-312) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-312) ≤ 1 / 20 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have h3 : (1 : ℝ) + 312 ≤ Real.exp 312 := by
            linarith [Real.add_one_le_exp (312 : ℝ)]
          linarith
        linarith
      exact hconc.trans hexp
    have hA_compl : Aᶜ = {x : EuclideanSpace ℝ (Fin n) | r / 4 ≤ |x.ofLp 0|} := by
      ext x; simp [A]
    have hA_prob : 1 - (1 / 10 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
      have hadd := measureReal_add_measureReal_compl (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
        hA_meas
      rw [probReal_univ, hA_compl] at hadd
      linarith
    have hsub_disj : A - r • fixedFirstCoordUnitSphere n ⊆ Aᶜ := by
      rintro x ⟨a, ha, y, ⟨t, ht, rfl⟩, rfl⟩
      rw [hA_compl, Set.mem_ofPred_eq]
      have ha0 : |a.ofLp 0| < r / 4 := ha
      have ht0 : |t.ofLp 0| = 1 / 2 := ht.2
      have hdiff : (a - r • t).ofLp 0 = a.ofLp 0 - r * t.ofLp 0 := rfl
      rw [hdiff]
      have htri : |r * t.ofLp 0| ≤ |a.ofLp 0 - r * t.ofLp 0| + |a.ofLp 0| := by
        calc |r * t.ofLp 0| = |(r * t.ofLp 0 - a.ofLp 0) + a.ofLp 0| := by ring_nf
          _ ≤ |r * t.ofLp 0 - a.ofLp 0| + |a.ofLp 0| := abs_add_le _ _
          _ = |a.ofLp 0 - r * t.ofLp 0| + |a.ofLp 0| := by rw [abs_sub_comm]
      rw [abs_mul, abs_of_pos (by linarith : 0 < r), ht0, mul_one_div] at htri
      by_contra hlt
      push Not at hlt
      linarith
    have hsub_prob : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        (A - r • fixedFirstCoordUnitSphere n) ≤ 1 / 10 :=
      (measureReal_mono hsub_disj).trans (hA_compl ▸ htail)
    exact ⟨A, hA_meas, hA_prob, hsub_prob⟩
  by_cases hne : {r : ℝ | 0 < r ∧
      ¬ IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n)))
        (fixedFirstCoordUnitSphere n) r (1 / 10) (1 / 10)}.Nonempty
  · refine csSup_le hne ?_
    intro r hr
    by_contra hgt
    push Not at hgt
    exact hr.2 (hslab_detect r hgt.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [detectabilityRadius_def, hne, Real.sSup_empty]
    norm_num

/-- **Section 5.3 (`Revisiting a challenging example`)**: taking the two-point focus set
`S = {-2 e₁, 2 e₁}` yields `w̃(T) ≤ w(S) = 2 √(2 / π)`, resolving the non-sharpness of
`w̄(T) ≍ √n` for `T = {t ∈ ℝⁿ : ‖t‖₂ = 1, |t₁| = 1/2}` (`n ≥ 2`). -/
theorem focusedGaussianWidth_fixedFirstCoordUnitSphere_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    focusedGaussianWidth n (fixedFirstCoordUnitSphere n) ≤ 2 * Real.sqrt (2 / Real.pi) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  let S : Set (EuclideanSpace ℝ (Fin n)) := {-(2 : ℝ) • e₀, (2 : ℝ) • e₀}
  have hS_cover : IsFocusedCover (fixedFirstCoordUnitSphere n) S := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
      rcases hs with rfl | rfl
      · exact Or.inr (by module)
      · exact Or.inl (by module)
    · exact (Set.finite_singleton _ |>.insert _).isBounded
    · intro t ht
      have ht0 : |t.ofLp 0| = 1 / 2 := ht.2
      have hinner_e₀ : inner ℝ t e₀ = t.ofLp 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e₀, dotProduct, EuclideanSpace.single]
      rcases le_total 0 (t.ofLp 0) with hpos | hneg
      · refine ⟨(2 : ℝ) • e₀, Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
        rw [inner_smul_right, hinner_e₀, abs_of_nonneg hpos] at *
        linarith
      · refine ⟨-(2 : ℝ) • e₀, Set.mem_insert _ _, ?_⟩
        rw [inner_smul_right, hinner_e₀]
        have habs : -t.ofLp 0 = 1 / 2 := by linarith [abs_of_nonpos hneg]
        linarith
  have hS_sup : ∀ x : EuclideanSpace ℝ (Fin n),
      sSup ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' S) = 2 * |x.ofLp 0| := by
    intro x
    have hinner_e₀ : inner ℝ x e₀ = x.ofLp 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₀, dotProduct, EuclideanSpace.single]
    have himg : ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' S) =
        {-(2 * x.ofLp 0), 2 * x.ofLp 0} := by
      ext y
      simp only [S, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, rfl | rfl, rfl⟩
        · left; rw [inner_smul_right, hinner_e₀]; ring
        · right; rw [inner_smul_right, hinner_e₀]
      · rintro (rfl | rfl)
        · exact ⟨-(2 : ℝ) • e₀, Or.inl rfl, by rw [inner_smul_right, hinner_e₀]; ring⟩
        · exact ⟨(2 : ℝ) • e₀, Or.inr rfl, by rw [inner_smul_right, hinner_e₀]⟩
    rw [himg, csSup_pair, max_comm, ← abs_eq_max_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmeas0 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp 0) := by fun_prop
  have hwS : width id (stdGaussian (EuclideanSpace ℝ (Fin n))) S =
      2 * Real.sqrt (2 / Real.pi) := by
    rw [width_def]
    calc ∫ x : EuclideanSpace ℝ (Fin n),
            sSup ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' S)
            ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        = ∫ x : EuclideanSpace ℝ (Fin n), 2 * |x.ofLp 0|
            ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
          integral_congr_ae (Filter.Eventually.of_forall hS_sup)
      _ = 2 * ∫ x : EuclideanSpace ℝ (Fin n), |x.ofLp 0|
            ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := integral_const_mul _ _
      _ = 2 * ∫ t : ℝ, |t|
            ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).map fun x ↦ x.ofLp 0) := by
          rw [(integral_map hmeas0.aemeasurable (by fun_prop)).symm]
      _ = 2 * ∫ t : ℝ, |t| ∂gaussianReal 0 1 := by rw [stdGaussian_coord_map 0]
      _ = 2 * Real.sqrt (2 / Real.pi) := by
          rw [TauCeti.Probability.integral_abs_gaussianReal 1]
          simp
  have hbdd_below : BddBelow {w : ℝ | ∃ S' : Set (EuclideanSpace ℝ (Fin n)),
      IsFocusedCover (fixedFirstCoordUnitSphere n) S' ∧
        w = width id (stdGaussian (EuclideanSpace ℝ (Fin n))) S'} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S', ⟨hS'_sym, hS'_bdd, hS'_cov⟩, rfl⟩
    have hT_ne : (fixedFirstCoordUnitSphere n).Nonempty :=
      ⟨twoCoordUnitVec n hn, twoCoordUnitVec_mem hn⟩
    obtain ⟨t₀, ht₀⟩ := hT_ne
    obtain ⟨s₀, hs₀, hts⟩ := hS'_cov t₀ ht₀
    have hneg_s₀ : -s₀ ∈ S' := hS'_sym s₀ hs₀
    obtain ⟨R, hR⟩ := hS'_bdd.subset_closedBall 0
    have hR0 : 0 ≤ R := by
      have h := hR hs₀
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact (norm_nonneg s₀).trans h
    refine integral_nonneg fun x ↦ ?_
    have hb : BddAbove ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' S') := by
      refine ⟨‖x‖ * R, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hsR : ‖s‖ ≤ R := by simpa using hR hs
      exact (real_inner_le_norm x s).trans (mul_le_mul_of_nonneg_left hsR (norm_nonneg x))
    have h1 : inner ℝ x s₀ ≤
        sSup ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' S') :=
      le_csSup hb ⟨s₀, hs₀, rfl⟩
    have h2 : inner ℝ x (-s₀) ≤
        sSup ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' S') :=
      le_csSup hb ⟨-s₀, hneg_s₀, rfl⟩
    rw [inner_neg_right] at h2
    change 0 ≤ sSup ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' S')
    linarith
  calc focusedGaussianWidth n (fixedFirstCoordUnitSphere n)
      ≤ width id (stdGaussian (EuclideanSpace ℝ (Fin n))) S :=
        csInf_le hbdd_below ⟨S, hS_cover, rfl⟩
    _ = 2 * Real.sqrt (2 / Real.pi) := hwS

end NonSharpnessExample

/-! ### Intended-Domain Joint-Satisfiability Witnesses -/

section JointWitnesses

/-- Concrete intended-domain witness in dimension `n = 2` jointly satisfying all hypotheses of
`detectable_upper` (Theorem 2.1). -/
theorem exists_joint_witness_detectable_upper :
    ∃ (T : Set (EuclideanSpace ℝ (Fin 2))) (u r : ℝ),
      0 < inradius T ∧ 0 < u ∧ 2 * scaledGaussianWidth 2 T + u / inradius T ≤ r := by
  refine ⟨ballComplementSet 2, 1, 2 * scaledGaussianWidth 2 (ballComplementSet 2) + 1, ?_,
    zero_lt_one, ?_⟩
  · rw [inradius_ballComplementSet (by norm_num)]; exact zero_lt_one
  · rw [inradius_ballComplementSet (by norm_num), div_one]

/-- Concrete intended-domain witness in dimension `n = 2` jointly satisfying all hypotheses of
`undetectable_lower` (Theorem 3.2) with strictly positive `r`. -/
theorem exists_joint_witness_undetectable_lower :
    ∃ (T : Set (EuclideanSpace ℝ (Fin 2))) (u r : ℝ),
      IsClosed T ∧ IsHighlySymmetric T ∧ 0 < inradius T ∧ 0 < u ∧ 0 < r ∧
        r ≤ 2 * scaledGaussianWidth 2 T - u / inradius T := by
  have hρ : inradius (ballComplementSet 2) = 1 := inradius_ballComplementSet (by norm_num)
  have hsym_orig : isOriginSymmetric (ballComplementSet 2) :=
    isOriginSymmetric_ballComplementSet 2
  have hw_ge : Real.sqrt (2 / Real.pi) ≤ scaledGaussianWidth 2 (ballComplementSet 2) := by
    have h := inv_inradius_le_scaledGaussianWidth hsym_orig (by rw [hρ]; exact zero_lt_one)
    rw [hρ, div_one] at h
    have hsqrt_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    have hdiv : 1 / Real.sqrt (Real.pi / 2) ≤ scaledGaussianWidth 2 (ballComplementSet 2) := by
      rwa [div_le_iff₀' hsqrt_pos]
    have heq : 1 / Real.sqrt (Real.pi / 2) = Real.sqrt (2 / Real.pi) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    rwa [← heq]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsqrt_half : 1 / 2 < Real.sqrt (2 / Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_lt_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  refine ⟨ballComplementSet 2, 1 / 10, 1 / 10, isClosed_ballComplementSet 2,
    isHighlySymmetric_ballComplementSet 2, by rw [hρ]; exact zero_lt_one,
    by norm_num, by norm_num, ?_⟩
  rw [hρ, div_one]
  linarith

end JointWitnesses

end Papers.arxiv_2410_18880
