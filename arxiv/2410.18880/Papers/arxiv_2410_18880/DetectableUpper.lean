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

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Upper Bound on the Detectability Radius and Proximity Test (`arXiv:2410.18880v1`)

This module formalizes Section 2, Section 2.1, Theorem 1.2 (upper bound), and Remark 2.2 of
Mendelson, Paouris, and Vershynin, *Can we spot a fake?* (`arXiv:2410.18880v1`), under standard
Lean axioms:

- `smul_half_polarHalfSpaceSet_disjoint` and `half_polarHalfSpaceSet_disjoint`: disjointness of
  `(r / 2) • K` and `r • T - (r / 2) • K` for `K = {x | ∀ t ∈ T, ⟪x, t⟫ < ‖t‖₂²}`.
- `scaledSup`, `scaledSublevel_subset_smul_polarHalfSpaceSet`, and `isOpen_scaledSublevel`:
  properties of the scaled support function `x ↦ sup_{t ∈ T} ⟪x, t / ‖t‖₂²⟫`.
- `detectable_upper`: Theorem 2.1, proving that whenever `0 < ρ(T)`, `u > 0`, and
  `r ≥ 2 w̄(T) + u / ρ(T)`, there exists a measurable set `A` with `γₙ(A) > 1 - exp(-u² / 8)` and
  `γₙ(A - rT) < exp(-u² / 8)`.
- `proximity_test_error_bounds`: Section 2.1, verifying that the proximity test acceptance region
  `{x | ∀ t ∈ T, ‖x‖₂ < ‖x - r t‖₂}` achieves the same error bounds.
- `detectabilityRadius_le`: Theorem 1.2 Part 1, bounding `r(T) ≤ 2 w̄(T) + √(8 log 10) / ρ(T)`.
- `originSymmetric_gaussianWidth_ge` and `inv_inradius_le_scaledGaussianWidth`: Remark 2.2,
  relating `w(T)` and `w̄(T)` to `‖t‖₂` and `1 / ρ(T)` for origin-symmetric `T`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_18880

/-! ### Disjointness of Scaled Half-Space Sets -/

section Disjointness

variable {n : ℕ}

/-- **Equation (2.2) (`\label{eq: disjoint}`, scaled form)**: for any `T ⊆ ℝⁿ` and `r > 0`, the
dilated polar half-space intersection `(r / 2) • K` is disjoint from `r • T - (r / 2) • K`. -/
theorem smul_half_polarHalfSpaceSet_disjoint (T : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ}
    (hr : 0 < r) :
    Disjoint ((r / 2) • polarHalfSpaceSet T) (r • T - (r / 2) • polarHalfSpaceSet T) := by
  have hr2 : r / 2 ≠ 0 := by positivity
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨a, ⟨t, ht, rfl⟩, b, ⟨y, hy, rfl⟩, hab⟩
  dsimp only at hab
  have hxy : (r / 2) • (x + y) = (r / 2) • ((2 : ℝ) • t) := by
    calc (r / 2) • (x + y)
        = (r / 2) • x + (r / 2) • y := smul_add _ _ _
      _ = r • t := by rw [← hab, sub_add_cancel]
      _ = ((r / 2) * 2) • t := by ring_nf
      _ = (r / 2) • ((2 : ℝ) • t) := mul_smul _ _ _
  have hsum : x + y = (2 : ℝ) • t := smul_right_injective _ hr2 hxy
  have hinner : inner ℝ x t + inner ℝ y t = 2 * ‖t‖ ^ 2 := by
    calc inner ℝ x t + inner ℝ y t
        = inner ℝ (x + y) t := (inner_add_left x y t).symm
      _ = inner ℝ ((2 : ℝ) • t) t := by rw [hsum]
      _ = 2 * inner ℝ t t := by rw [inner_smul_left]; simp
      _ = 2 * ‖t‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  have hx_lt : inner ℝ x t < ‖t‖ ^ 2 := by
    rw [polarHalfSpaceSet_def] at hx
    exact hx t ht
  have hy_lt : inner ℝ y t < ‖t‖ ^ 2 := by
    rw [polarHalfSpaceSet_def] at hy
    exact hy t ht
  linarith

/-- **Equation (2.2)**: for any `T ⊆ ℝⁿ`, `(1 / 2) • K` is disjoint from
`T - (1 / 2) • K`. -/
theorem half_polarHalfSpaceSet_disjoint (T : Set (EuclideanSpace ℝ (Fin n))) :
    Disjoint ((1 / 2 : ℝ) • polarHalfSpaceSet T) (T - (1 / 2 : ℝ) • polarHalfSpaceSet T) := by
  simpa only [one_smul] using smul_half_polarHalfSpaceSet_disjoint T zero_lt_one

end Disjointness

/-! ### Scaled Support Function & Sublevel Sets -/

section ScaledSup

variable {n : ℕ}

/-- The scaled support function `x ↦ sup_{t ∈ T} ⟪x, t / ‖t‖₂²⟫`. -/
@[expose] def scaledSup (T : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) '' T)

theorem scaledSup_def (T : Set (EuclideanSpace ℝ (Fin n))) :
    scaledSup T = fun x ↦ sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) '' T) :=
  rfl

@[simp]
theorem scaledSup_apply (T : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    scaledSup T x = sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) '' T) :=
  rfl

private lemma bddAbove_scaled_image {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) '' T) := by
  refine ⟨‖x‖ / inradius T, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht_pos : 0 < ‖t‖ := norm_pos_of_inradius_pos hρ ht
  calc inner ℝ x t / ‖t‖ ^ 2
      ≤ (‖x‖ * ‖t‖) / ‖t‖ ^ 2 :=
        div_le_div_of_nonneg_right (real_inner_le_norm x t) (sq_nonneg _)
    _ = ‖x‖ / ‖t‖ := by field_simp [ht_pos.ne']
    _ ≤ ‖x‖ / inradius T := div_le_div_of_nonneg_left (norm_nonneg _) hρ (inradius_le ht)

/-- For `0 < inradius T` and `r > 0`, the strict sublevel set `{x | scaledSup T x < r / 2}` is
contained in `(r / 2) • polarHalfSpaceSet T`. -/
theorem scaledSublevel_subset_smul_polarHalfSpaceSet {T : Set (EuclideanSpace ℝ (Fin n))}
    (hρ : 0 < inradius T) {r : ℝ} (hr : 0 < r) :
    {x | scaledSup T x < r / 2} ⊆ (r / 2) • polarHalfSpaceSet T := by
  have hr2 : 0 < r / 2 := by positivity
  intro x hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr2.ne', polarHalfSpaceSet_def, Set.mem_ofPred_eq]
  intro t ht
  have ht_pos : 0 < ‖t‖ := norm_pos_of_inradius_pos hρ ht
  have hle : inner ℝ x t / ‖t‖ ^ 2 ≤ scaledSup T x :=
    le_csSup (bddAbove_scaled_image hρ x) ⟨t, ht, rfl⟩
  have hlt : inner ℝ x t / ‖t‖ ^ 2 < r / 2 := lt_of_le_of_lt hle hx
  rw [inner_smul_left, RCLike.conj_to_real]
  have h1 : inner ℝ x t < (r / 2) * ‖t‖ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos ht_pos)).mp hlt
  calc (r / 2)⁻¹ * inner ℝ x t
      < (r / 2)⁻¹ * ((r / 2) * ‖t‖ ^ 2) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr2)
    _ = ‖t‖ ^ 2 := by field_simp [hr2.ne']

/-- Whenever `0 < inradius T`, every strict sublevel set `{x | scaledSup T x < c}` is open. -/
theorem isOpen_scaledSublevel {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T) (c : ℝ) :
    IsOpen {x | scaledSup T x < c} :=
  isOpen_Iio.preimage (lipschitzWith_scaledSup hρ).continuous

private lemma integrable_inner_stdGaussian (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x v)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hL : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ (innerSL ℝ v) x)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    IsGaussian.hasGaussianLaw_id.map_fun (innerSL ℝ v)
  simpa [innerSL_apply_apply, real_inner_comm] using hL.integrable

private lemma integral_inner_stdGaussian (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x : EuclideanSpace ℝ (Fin n), inner ℝ x v ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
  have h0 := integral_strongDual_stdGaussian (innerSL ℝ v)
  simpa [innerSL_apply_apply, real_inner_comm] using h0

private lemma integrable_of_lipschitzWith_stdGaussian {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith K f) :
    Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ((hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hf).integrable.add
    (integrable_const _)).congr (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _)

/-- Whenever `0 < inradius T`, the scaled Gaussian width `scaledGaussianWidth n T` is
nonnegative. -/
theorem scaledGaussianWidth_nonneg {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T) :
    0 ≤ scaledGaussianWidth n T := by
  obtain ⟨t₀, ht₀⟩ := nonempty_of_inradius_pos hρ
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hint_sup : Integrable (scaledSup T) γ :=
    integrable_of_lipschitzWith_stdGaussian (lipschitzWith_scaledSup hρ)
  have hint_term : Integrable (fun x ↦ inner ℝ x t₀ / ‖t₀‖ ^ 2) γ :=
    (integrable_inner_stdGaussian t₀).div_const (‖t₀‖ ^ 2)
  have hle : ∀ x, inner ℝ x t₀ / ‖t₀‖ ^ 2 ≤ scaledSup T x := fun x ↦
    le_csSup (bddAbove_scaled_image hρ x) ⟨t₀, ht₀, rfl⟩
  have h0 : ∫ x, inner ℝ x t₀ / ‖t₀‖ ^ 2 ∂γ = 0 := by
    rw [integral_div, integral_inner_stdGaussian, zero_div]
  rw [scaledGaussianWidth_def, scaledWidth_def]
  calc (0 : ℝ)
      = ∫ x, inner ℝ x t₀ / ‖t₀‖ ^ 2 ∂γ := h0.symm
    _ ≤ ∫ x, scaledSup T x ∂γ := integral_mono hint_term hint_sup hle

end ScaledSup

/-! ### Theorem 2.1, Proximity Test, and Theorem 1.2 Part 1 -/

section MainUpperBound

variable {n : ℕ}

private lemma strict_tail_lt_of_open_nonempty {T : Set (EuclideanSpace ℝ (Fin n))}
    (hρ : 0 < inradius T) {u : ℝ} (hu : 0 < u) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | u / (2 * inradius T) ≤ scaledSup T x - scaledGaussianWidth n T} <
        Real.exp (-u ^ 2 / 8) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set K : ℝ≥0 := ⟨1 / inradius T, by positivity⟩
  set ε : ℝ := u / (2 * inradius T)
  set Y : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ scaledSup T x - scaledGaussianWidth n T
  have hε_pos : 0 < ε := by positivity
  have hK_val : (K : ℝ) = 1 / inradius T := NNReal.coe_mk _ _
  have hK_pos : 0 < (K : ℝ) := hK_val ▸ div_pos one_pos hρ
  have hY_subG : HasSubgaussianMGF Y (K ^ 2) γ := by
    convert hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
      (lipschitzWith_scaledSup hρ) using 1
    rfl
  set t : ℝ := ε / (K : ℝ) ^ 2
  have ht_pos : 0 < t := div_pos hε_pos (sq_pos_of_pos hK_pos)
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | ε ≤ Y x}
  set U : Set (EuclideanSpace ℝ (Fin n)) := {x | ε < Y x}
  have hY_cont : Continuous Y := (lipschitzWith_scaledSup hρ).continuous.sub continuous_const
  have hS_meas : MeasurableSet S := (isClosed_Ici.preimage hY_cont).measurableSet
  have hU_open : IsOpen U := isOpen_Ioi.preimage hY_cont
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hUS : U ⊆ S := fun _ (hx : ε < Y _) ↦ le_of_lt hx
  have hU_ne : U.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := nonempty_of_inradius_pos hρ
    have ht₀_pos : 0 < ‖t₀‖ := norm_pos_of_inradius_pos hρ ht₀
    refine ⟨(scaledGaussianWidth n T + ε + 1) • t₀, ?_⟩
    have hle : inner ℝ ((scaledGaussianWidth n T + ε + 1) • t₀) t₀ / ‖t₀‖ ^ 2 ≤
        scaledSup T ((scaledGaussianWidth n T + ε + 1) • t₀) :=
      le_csSup (bddAbove_scaled_image hρ _) ⟨t₀, ht₀, rfl⟩
    have heq : inner ℝ ((scaledGaussianWidth n T + ε + 1) • t₀) t₀ / ‖t₀‖ ^ 2 =
        scaledGaussianWidth n T + ε + 1 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [ht₀_pos.ne']
    change ε < scaledSup T ((scaledGaussianWidth n T + ε + 1) • t₀) - scaledGaussianWidth n T
    linarith
  obtain ⟨x₀, hx₀⟩ := hU_ne
  have hγU_ne : γ U ≠ 0 := by
    have hsupp : x₀ ∈ γ.support := by
      rw [TauCeti.Probability.support_stdGaussian]
      exact Set.mem_univ x₀
    exact ((Measure.mem_support_iff_forall x₀).mp hsupp U (hU_open.mem_nhds hx₀)).ne'
  have hγU_pos : 0 < γ.real U := ENNReal.toReal_pos hγU_ne (measure_ne_top γ U)
  have hint_exp : Integrable (fun x ↦ Real.exp (t * Y x)) γ := hY_subG.integrable_exp_mul t
  have h_U_strict : Real.exp (t * ε) * γ.real U < ∫ x in U, Real.exp (t * Y x) ∂γ := by
    have hdiff_int : IntegrableOn (fun x ↦ Real.exp (t * Y x) - Real.exp (t * ε)) U γ :=
      hint_exp.integrableOn.sub (integrableOn_const (hs := measure_ne_top γ U))
    have hdiff_pos : 0 < ∫ x in U, (Real.exp (t * Y x) - Real.exp (t * ε)) ∂γ := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsub_supp : U ⊆ Function.support (fun x ↦ Real.exp (t * Y x) - Real.exp (t * ε)) := by
          intro x hx
          have hlt : Real.exp (t * ε) < Real.exp (t * Y x) :=
            Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx ht_pos)
          rw [Function.mem_support]
          intro h0
          linarith
        have hne : (γ.restrict U)
            (Function.support (fun x ↦ Real.exp (t * Y x) - Real.exp (t * ε))) ≠ 0 := by
          rw [Measure.restrict_apply' hU_meas, Set.inter_eq_right.mpr hsub_supp]
          exact hγU_ne
        exact pos_iff_ne_zero.mpr hne
      · filter_upwards [ae_restrict_mem hU_meas] with x hx
        have hle : Real.exp (t * ε) ≤ Real.exp (t * Y x) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) ht_pos.le)
        exact sub_nonneg.mpr hle
      · exact hdiff_int
    rw [integral_sub hint_exp.integrableOn (integrableOn_const (hs := measure_ne_top γ U)),
      setIntegral_const, smul_eq_mul, mul_comm (γ.real U)] at hdiff_pos
    linarith
  have h_SU_le : Real.exp (t * ε) * γ.real (S \ U) ≤ ∫ x in S \ U, Real.exp (t * Y x) ∂γ := by
    have hle : Real.exp (t * ε) * γ.real (S \ U) = ∫ _ in S \ U, Real.exp (t * ε) ∂γ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hle]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top γ (S \ U)))
      hint_exp.integrableOn (hS_meas.diff hU_meas) fun x hx ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 ht_pos.le)
  have hS_split : S = U ∪ (S \ U) := (Set.union_sdiff_cancel hUS).symm
  have hγS_split : γ.real S = γ.real U + γ.real (S \ U) := by
    conv_lhs => rw [hS_split]
    exact measureReal_union disjoint_sdiff_self_right (hS_meas.diff hU_meas)
  have h_S_int : ∫ x in S, Real.exp (t * Y x) ∂γ =
      (∫ x in U, Real.exp (t * Y x) ∂γ) + (∫ x in S \ U, Real.exp (t * Y x) ∂γ) := by
    conv_lhs => rw [hS_split]
    exact setIntegral_union disjoint_sdiff_self_right (hS_meas.diff hU_meas)
      hint_exp.integrableOn hint_exp.integrableOn
  have h_tot_int : ∫ x, Real.exp (t * Y x) ∂γ =
      (∫ x in S, Real.exp (t * Y x) ∂γ) + (∫ x in Sᶜ, Real.exp (t * Y x) ∂γ) :=
    (integral_add_compl hS_meas hint_exp).symm
  have h_compl_nonneg : 0 ≤ ∫ x in Sᶜ, Real.exp (t * Y x) ∂γ :=
    setIntegral_nonneg hS_meas.compl fun x _ ↦ (Real.exp_pos _).le
  have h_markov : Real.exp (t * ε) * γ.real S < ∫ x, Real.exp (t * Y x) ∂γ := by
    rw [hγS_split, mul_add, h_tot_int, h_S_int]
    linarith
  have h_mgf : ∫ x, Real.exp (t * Y x) ∂γ ≤ Real.exp (((K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
    simpa [mgf] using hY_subG.mgf_le t
  have h_comb : Real.exp (t * ε) * γ.real S < Real.exp (((K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
    lt_of_lt_of_le h_markov h_mgf
  have hK2_val : ((K ^ 2 : ℝ≥0) : ℝ) = (1 / inradius T) ^ 2 := by
    rw [NNReal.coe_pow, hK_val]
  have h_alg : -t * ε + ((K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2 = -u ^ 2 / 8 := by
    simp only [t, ε, hK_val, hK2_val]
    field_simp [hρ.ne']
    ring
  calc γ.real S
      = Real.exp (-t * ε) * (Real.exp (t * ε) * γ.real S) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
    _ < Real.exp (-t * ε) * Real.exp (((K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
          mul_lt_mul_of_pos_left h_comb (Real.exp_pos _)
    _ = Real.exp (-t * ε + ((K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := (Real.exp_add _ _).symm
    _ = Real.exp (-u ^ 2 / 8) := by rw [h_alg]

private lemma measureReal_sub_smul_eq (A T : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (r • T - A) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let negEquiv : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.neg _
  have hneg_pre : A - r • T = negEquiv ⁻¹' (r • T - A) := by
    ext x
    simp only [Set.mem_sub, Set.mem_preimage, negEquiv, MeasurableEquiv.neg_apply]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, a, ha, (neg_sub a b).symm⟩
    · rintro ⟨b, hb, a, ha, hba⟩
      refine ⟨a, ha, b, hb, ?_⟩
      have : a - b = -(b - a) := (neg_sub b a).symm
      rw [this, hba, neg_neg]
  have hmap_neg : γ.map negEquiv = γ := stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  rw [measureReal_def, hneg_pre, ← negEquiv.map_apply, hmap_neg, measureReal_def]

private lemma scaledSublevel_error_bounds {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T)
    {u r : ℝ} (hu : 0 < u) (hr : 2 * scaledGaussianWidth n T + u / inradius T ≤ r) :
    1 - Real.exp (-u ^ 2 / 8) <
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | scaledSup T x < r / 2} ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | scaledSup T x < r / 2}ᶜ <
        Real.exp (-u ^ 2 / 8) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set A : Set (EuclideanSpace ℝ (Fin n)) := {x | scaledSup T x < r / 2}
  have hA_meas : MeasurableSet A := (isOpen_scaledSublevel hρ (r / 2)).measurableSet
  have hAc_sub : Aᶜ ⊆ {x | u / (2 * inradius T) ≤ scaledSup T x - scaledGaussianWidth n T} := by
    intro x hx
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx ⊢
    have h1 : scaledGaussianWidth n T + u / (2 * inradius T) ≤ r / 2 := by
      have : u / (2 * inradius T) = (u / inradius T) / 2 := by ring
      linarith
    linarith
  have hAc_lt : γ.real Aᶜ < Real.exp (-u ^ 2 / 8) :=
    lt_of_le_of_lt (measureReal_mono hAc_sub) (strict_tail_lt_of_open_nonempty hρ hu)
  refine ⟨?_, hAc_lt⟩
  have hcompl : γ.real A + γ.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA_meas]
    simp [measureReal_def]
  linarith

/-- **Theorem 2.1**: for any set `T ⊆ ℝⁿ` with `0 < inradius T`, any `u > 0`,
and any `r ≥ 2 * scaledGaussianWidth n T + u / inradius T`, there exists a measurable set
`A ⊆ ℝⁿ` such that `γₙ(A) > 1 - exp(-u² / 8)` and `γₙ(A - r T) < exp(-u² / 8)`. -/
theorem detectable_upper {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T) {u r : ℝ}
    (hu : 0 < u) (hr : 2 * scaledGaussianWidth n T + u / inradius T ≤ r) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
      1 - Real.exp (-u ^ 2 / 8) < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T) < Real.exp (-u ^ 2 / 8) := by
  have hw_nonneg : 0 ≤ scaledGaussianWidth n T := scaledGaussianWidth_nonneg hρ
  have hr_pos : 0 < r := by
    have : 0 < u / inradius T := div_pos hu hρ
    linarith
  set A : Set (EuclideanSpace ℝ (Fin n)) := {x | scaledSup T x < r / 2}
  obtain ⟨hA_gt, hAc_lt⟩ := scaledSublevel_error_bounds hρ hu hr
  have hA_sub_K : A ⊆ (r / 2) • polarHalfSpaceSet T :=
    scaledSublevel_subset_smul_polarHalfSpaceSet hρ hr_pos
  have hdisj : Disjoint A (r • T - A) :=
    (smul_half_polarHalfSpaceSet_disjoint T hr_pos).mono hA_sub_K (sub_subset_sub_left hA_sub_K)
  refine ⟨A, (isOpen_scaledSublevel hρ (r / 2)).measurableSet, hA_gt, ?_⟩
  rw [measureReal_sub_smul_eq]
  exact lt_of_le_of_lt (measureReal_mono hdisj.subset_compl_left) hAc_lt

/-- For any closed set `T ⊆ ℝⁿ`, `polarHalfSpaceSet T` is open. -/
theorem isOpen_polarHalfSpaceSet_of_isClosed
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsClosed T) :
    IsOpen (polarHalfSpaceSet T) := by
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  rw [polarHalfSpaceSet_def, Set.mem_ofPred_eq] at hx₀
  set R : ℝ := ‖x₀‖ + 2
  have hR_pos : 0 < R := by positivity
  have hfar : ∀ {x t : EuclideanSpace ℝ (Fin n)}, ‖x - x₀‖ < 1 → R < ‖t‖ →
      inner ℝ x t < ‖t‖ ^ 2 := by
    intro x t hx htR
    have hx_norm : ‖x‖ < ‖t‖ := by
      have h1 := norm_le_insert' x x₀
      linarith [show R = ‖x₀‖ + 2 from rfl]
    have ht_pos : 0 < ‖t‖ := lt_of_le_of_lt (norm_nonneg x) hx_norm
    calc inner ℝ x t
        ≤ ‖x‖ * ‖t‖ := real_inner_le_norm x t
      _ < ‖t‖ * ‖t‖ := mul_lt_mul_of_pos_right hx_norm ht_pos
      _ = ‖t‖ ^ 2 := (sq ‖t‖).symm
  set K₀ : Set (EuclideanSpace ℝ (Fin n)) := T ∩ Metric.closedBall 0 R
  have hK₀_compact : IsCompact K₀ := (isCompact_closedBall 0 R).inter_left hT
  by_cases hK₀_ne : K₀.Nonempty
  · have hcont : ContinuousOn (fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x₀ t - ‖t‖ ^ 2) K₀ :=
      ((continuous_const.inner continuous_id).sub (continuous_norm.pow 2)).continuousOn
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hK₀_compact.exists_isMaxOn hK₀_ne hcont
    have hgap_pos : 0 < ‖t₀‖ ^ 2 - inner ℝ x₀ t₀ := by
      have := hx₀ t₀ ht₀_mem.1
      linarith
    set δ : ℝ := min 1 ((‖t₀‖ ^ 2 - inner ℝ x₀ t₀) / (2 * R))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hgap_pos (by positivity))
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    rw [polarHalfSpaceSet_def, Set.mem_ofPred_eq]
    intro t ht
    have hdist : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hx
    by_cases htR : ‖t‖ ≤ R
    · have hmax : inner ℝ x₀ t - ‖t‖ ^ 2 ≤ inner ℝ x₀ t₀ - ‖t₀‖ ^ 2 :=
        ht₀_max ⟨ht, mem_closedBall_zero_iff.mpr htR⟩
      have hdiff : inner ℝ x t - inner ℝ x₀ t ≤ δ * R := by
        calc inner ℝ x t - inner ℝ x₀ t
            = inner ℝ (x - x₀) t := (inner_sub_left x x₀ t).symm
          _ ≤ ‖x - x₀‖ * ‖t‖ := real_inner_le_norm (x - x₀) t
          _ ≤ δ * R := mul_le_mul hdist.le htR (norm_nonneg t) hδ_pos.le
      have hδ_bound : δ * R ≤ (‖t₀‖ ^ 2 - inner ℝ x₀ t₀) / 2 := by
        calc δ * R
            ≤ ((‖t₀‖ ^ 2 - inner ℝ x₀ t₀) / (2 * R)) * R :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
          _ = (‖t₀‖ ^ 2 - inner ℝ x₀ t₀) / 2 := by field_simp [hR_pos.ne']
      linarith
    · push Not at htR
      exact hfar (lt_of_lt_of_le hdist (min_le_left _ _)) htR
  · rw [Set.not_nonempty_iff_eq_empty] at hK₀_ne
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [polarHalfSpaceSet_def, Set.mem_ofPred_eq]
    intro t ht
    have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
    have htR : R < ‖t‖ := by
      by_contra hle
      push Not at hle
      have : t ∈ K₀ := ⟨ht, mem_closedBall_zero_iff.mpr hle⟩
      rw [hK₀_ne] at this
      exact this
    exact hfar hdist htR

/-- For any closed set `T ⊆ ℝⁿ` and `r > 0`, the proximity test acceptance region
`proximityAcceptSet r T` is open. -/
theorem isOpen_proximityAcceptSet_of_isClosed {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsClosed T)
    {r : ℝ} (hr : 0 < r) :
    IsOpen (proximityAcceptSet r T) := by
  rw [proximityAcceptSet_eq_smul_polarHalfSpaceSet hr T]
  have hr2 : r / 2 ≠ 0 := by positivity
  rw [show ((r / 2) • polarHalfSpaceSet T : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (r / 2)⁻¹ • x) ⁻¹' polarHalfSpaceSet T by
    ext x
    exact Set.mem_smul_set_iff_inv_smul_mem₀ hr2 (polarHalfSpaceSet T) x]
  exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (r / 2)⁻¹ • x).isOpen_preimage
    _ (isOpen_polarHalfSpaceSet_of_isClosed hT)

/-- For any closed set `T ⊆ ℝⁿ` and `r > 0`, `proximityAcceptSet r T` is Borel measurable. -/
theorem measurableSet_proximityAcceptSet_of_isClosed {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : IsClosed T) {r : ℝ} (hr : 0 < r) :
    MeasurableSet (proximityAcceptSet r T) :=
  (isOpen_proximityAcceptSet_of_isClosed hT hr).measurableSet

/-- **Section 2.1**: under the hypotheses of Theorem 2.1, the
proximity test acceptance region `A = proximityAcceptSet r T` satisfies
`γₙ(A) > 1 - exp(-u² / 8)` and `γₙ(A - r T) < exp(-u² / 8)`. -/
theorem proximity_test_error_bounds {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T)
    {u r : ℝ} (hu : 0 < u) (hr : 2 * scaledGaussianWidth n T + u / inradius T ≤ r) :
    let A := proximityAcceptSet r T
    1 - Real.exp (-u ^ 2 / 8) < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T) < Real.exp (-u ^ 2 / 8) := by
  intro A
  have hw_nonneg : 0 ≤ scaledGaussianWidth n T := scaledGaussianWidth_nonneg hρ
  have hr_pos : 0 < r := by
    have : 0 < u / inradius T := div_pos hu hρ
    linarith
  set A₀ : Set (EuclideanSpace ℝ (Fin n)) := {x | scaledSup T x < r / 2}
  obtain ⟨hA₀_gt, hAc_lt⟩ := scaledSublevel_error_bounds hρ hu hr
  have hA_eq : A = (r / 2) • polarHalfSpaceSet T :=
    proximityAcceptSet_eq_smul_polarHalfSpaceSet hr_pos T
  have hA₀_sub_A : A₀ ⊆ A := by
    rw [hA_eq]
    exact scaledSublevel_subset_smul_polarHalfSpaceSet hρ hr_pos
  have hdisj : Disjoint A (r • T - A) := by
    rw [hA_eq]
    exact smul_half_polarHalfSpaceSet_disjoint T hr_pos
  have hsub_compl : r • T - A ⊆ A₀ᶜ :=
    hdisj.subset_compl_left.trans (Set.compl_subset_compl.mpr hA₀_sub_A)
  refine ⟨lt_of_lt_of_le hA₀_gt (measureReal_mono hA₀_sub_A), ?_⟩
  rw [measureReal_sub_smul_eq]
  exact lt_of_le_of_lt (measureReal_mono hsub_compl) hAc_lt

/-- **Section 2.1**: for any closed set `T ⊆ ℝⁿ` with
`0 < inradius T`, `u > 0`, and `r ≥ 2 * scaledGaussianWidth n T + u / inradius T`, the proximity
test certifies `IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r (exp(-u²/8))
(exp(-u²/8))`. -/
theorem proximity_test_isDetectable {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsClosed T)
    (hρ : 0 < inradius T) {u r : ℝ} (hu : 0 < u)
    (hr : 2 * scaledGaussianWidth n T + u / inradius T ≤ r) :
    IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r
      (Real.exp (-u ^ 2 / 8)) (Real.exp (-u ^ 2 / 8)) := by
  have hw_nonneg : 0 ≤ scaledGaussianWidth n T := scaledGaussianWidth_nonneg hρ
  have hr_pos : 0 < r := by
    have : 0 < u / inradius T := div_pos hu hρ
    linarith
  obtain ⟨hA_gt, hdiff_lt⟩ := proximity_test_error_bounds hρ hu hr
  exact ⟨proximityAcceptSet r T, measurableSet_proximityAcceptSet_of_isClosed hT hr_pos,
    hA_gt.le, hdiff_lt.le⟩

/-- **Theorem 1.2 (Part 1, upper bound)**: for any set `T ⊆ ℝⁿ` with `0 < inradius T`,
`detectabilityRadius n T ≤ 2 * scaledGaussianWidth n T + Real.sqrt (8 * Real.log 10) / inradius T`.
-/
theorem detectabilityRadius_le {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T) :
    detectabilityRadius n T ≤
      2 * scaledGaussianWidth n T + Real.sqrt (8 * Real.log 10) / inradius T := by
  set u : ℝ := Real.sqrt (8 * Real.log 10)
  set R₀ : ℝ := 2 * scaledGaussianWidth n T + u / inradius T
  have hlog_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hR₀_nonneg : 0 ≤ R₀ := by
    have : 0 ≤ scaledGaussianWidth n T := scaledGaussianWidth_nonneg hρ
    positivity
  have hexp : Real.exp (-u ^ 2 / 8) = 1 / 10 := by
    have hsq : u ^ 2 = 8 * Real.log 10 := Real.sq_sqrt (by positivity)
    have harg : -u ^ 2 / 8 = -Real.log 10 := by linarith
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [detectabilityRadius_def]
  refine Real.sSup_le ?_ hR₀_nonneg
  rintro r ⟨_, hnot⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA_meas, hA_gt, hdiff_lt⟩ := detectable_upper hρ hu_pos hlt.le
  rw [hexp] at hA_gt hdiff_lt
  exact hnot ⟨A, hA_meas, hA_gt.le, hdiff_lt.le⟩

end MainUpperBound

/-! ### Remark 2.2: Width Lower Bounds for Origin-Symmetric Sets -/

section Remark22

variable {n : ℕ}

private lemma opNorm_innerSL_eq (t : EuclideanSpace ℝ (Fin n)) :
    ‖innerSL ℝ t‖ = ‖t‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg t) fun x ↦ ?_
    rw [innerSL_apply_apply]
    exact abs_real_inner_le_norm t x
  · by_cases ht : t = 0
    · simp [ht]
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
      have hsq : ‖t‖ * ‖t‖ ≤ ‖innerSL ℝ t‖ * ‖t‖ := by
        calc ‖t‖ * ‖t‖
            = ‖t‖ ^ 2 := (sq ‖t‖).symm
          _ = ‖inner ℝ t t‖ := by
              rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
          _ = ‖(innerSL ℝ t) t‖ := by rw [innerSL_apply_apply]
          _ ≤ ‖innerSL ℝ t‖ * ‖t‖ := (innerSL ℝ t).le_opNorm t
      exact le_of_mul_le_mul_right hsq ht_pos

private lemma integral_abs_inner_stdGaussian (t : EuclideanSpace ℝ (Fin n)) :
    ∫ x : EuclideanSpace ℝ (Fin n), |inner ℝ x t| ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      Real.sqrt (2 / Real.pi) * ‖t‖ := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ t
  have hL_gauss : HasGaussianLaw L γ := IsGaussian.hasGaussianLaw_id.map_fun L
  have hmap : γ.map L = gaussianReal 0 ⟨‖t‖ ^ 2, sq_nonneg _⟩ := by
    rw [hL_gauss.map_eq_gaussianReal, integral_strongDual_stdGaussian L,
      variance_dual_stdGaussian L, opNorm_innerSL_eq t]
    congr 1
    ext
    exact Real.coe_toNNReal _ (sq_nonneg _)
  have hL_meas : AEMeasurable L γ := L.continuous.aemeasurable
  have habs_meas : AEStronglyMeasurable (fun y : ℝ ↦ |y|) (γ.map L) :=
    continuous_abs.aestronglyMeasurable
  calc ∫ x, |inner ℝ x t| ∂γ
      = ∫ x, |L x| ∂γ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp [L, innerSL_apply_apply, real_inner_comm]
    _ = ∫ y, |y| ∂(γ.map L) := (integral_map hL_meas habs_meas).symm
    _ = ∫ y, |y| ∂gaussianReal 0 ⟨‖t‖ ^ 2, sq_nonneg _⟩ := by rw [hmap]
    _ = Real.sqrt (2 * ‖t‖ ^ 2 / Real.pi) := by
          rw [TauCeti.Probability.integral_abs_gaussianReal ⟨‖t‖ ^ 2, sq_nonneg _⟩]
          rfl
    _ = Real.sqrt (2 / Real.pi) * ‖t‖ := by
          have : 2 * ‖t‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖t‖ ^ 2 := by ring
          rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg t)]

/-- **Remark 2.2 (Part 1)**: for any origin-symmetric bounded set `T ⊆ ℝⁿ` and any `t ∈ T`,
`Real.sqrt (2 / Real.pi) * ‖t‖ ≤ gaussianWidth n T`. -/
theorem originSymmetric_gaussianWidth_ge {T : Set (EuclideanSpace ℝ (Fin n))}
    (hsym : isOriginSymmetric T) (hbdd : Bornology.IsBounded T)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ T) :
    Real.sqrt (2 / Real.pi) * ‖t‖ ≤ gaussianWidth n T := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  set C : ℝ := max R 0
  have hC_nonneg : 0 ≤ C := le_max_right R 0
  have hbdd_inner : ∀ x : EuclideanSpace ℝ (Fin n),
      BddAbove ((fun s : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x s) '' T) := by
    intro x
    refine ⟨‖x‖ * C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs_norm : ‖s‖ ≤ C := (mem_closedBall_zero_iff.mp (hR hs)).trans (le_max_left R 0)
    calc inner ℝ x s
        ≤ ‖x‖ * ‖s‖ := real_inner_le_norm x s
      _ ≤ ‖x‖ * C := mul_le_mul_of_nonneg_left hs_norm (norm_nonneg x)
  set K : ℝ≥0 := ⟨C, hC_nonneg⟩
  have hK_coe : (K : ℝ) = C := rfl
  have hside : ∀ a b : EuclideanSpace ℝ (Fin n),
      sSup ((fun s ↦ inner ℝ a s) '' T) ≤ sSup ((fun s ↦ inner ℝ b s) '' T) + C * dist a b := by
    intro a b
    refine csSup_le ⟨inner ℝ a t, ⟨t, ht, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs_norm : ‖s‖ ≤ C := (mem_closedBall_zero_iff.mp (hR hs)).trans (le_max_left R 0)
    have h1 : inner ℝ (a - b) s ≤ C * dist a b := by
      rw [dist_eq_norm, mul_comm]
      exact (real_inner_le_norm (a - b) s).trans
        (mul_le_mul_of_nonneg_left hs_norm (norm_nonneg _))
    have h2 : inner ℝ b s ≤ sSup ((fun u ↦ inner ℝ b u) '' T) :=
      le_csSup (hbdd_inner b) ⟨s, hs, rfl⟩
    rw [inner_sub_left] at h1
    dsimp only at *
    linarith
  have hlip : LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin n) ↦ sSup ((fun s ↦ inner ℝ x s) '' T)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, abs_le, hK_coe]
    exact ⟨by rw [neg_le_sub_iff_le_add, dist_comm]; exact hside y x,
      by rw [tsub_le_iff_right]; exact (hside x y).trans_eq (add_comm _ _)⟩
  have hint_sup : Integrable (fun x ↦ sSup ((fun s ↦ inner ℝ x s) '' T)) γ :=
    integrable_of_lipschitzWith_stdGaussian hlip
  have hint_abs : Integrable (fun x ↦ |inner ℝ x t|) γ :=
    (integrable_inner_stdGaussian t).abs
  have hpoint : ∀ x, |inner ℝ x t| ≤ sSup ((fun s ↦ inner ℝ x s) '' T) := by
    intro x
    rw [abs_le]
    constructor
    · have hneg := le_csSup (hbdd_inner x) ⟨-t, hsym t ht, rfl⟩
      dsimp only at hneg; rw [inner_neg_right] at hneg; linarith
    · exact le_csSup (hbdd_inner x) ⟨t, ht, rfl⟩
  rw [gaussianWidth_def, width_def]
  calc Real.sqrt (2 / Real.pi) * ‖t‖
      = ∫ x, |inner ℝ x t| ∂γ := (integral_abs_inner_stdGaussian t).symm
    _ ≤ ∫ x, sSup ((fun s ↦ inner ℝ x s) '' T) ∂γ := integral_mono hint_abs hint_sup hpoint

/-- **Remark 2.2 (Part 2)**: for any origin-symmetric set `T ⊆ ℝⁿ` with `0 < inradius T`,
`1 / inradius T ≤ Real.sqrt (Real.pi / 2) * scaledGaussianWidth n T`. -/
theorem inv_inradius_le_scaledGaussianWidth {T : Set (EuclideanSpace ℝ (Fin n))}
    (hsym : isOriginSymmetric T) (hρ : 0 < inradius T) :
    1 / inradius T ≤ Real.sqrt (Real.pi / 2) * scaledGaussianWidth n T := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hint_sup : Integrable (scaledSup T) γ :=
    integrable_of_lipschitzWith_stdGaussian (lipschitzWith_scaledSup hρ)
  have hpoint_bound : ∀ t ∈ T, Real.sqrt (2 / Real.pi) / ‖t‖ ≤ scaledGaussianWidth n T := by
    intro t ht
    have ht_pos : 0 < ‖t‖ := norm_pos_of_inradius_pos hρ ht
    have hint_term : Integrable (fun x ↦ |inner ℝ x t| / ‖t‖ ^ 2) γ :=
      (integrable_inner_stdGaussian t).abs.div_const (‖t‖ ^ 2)
    have hpoint : ∀ x, |inner ℝ x t| / ‖t‖ ^ 2 ≤ scaledSup T x := by
      intro x
      rw [div_le_iff₀ (sq_pos_of_pos ht_pos), abs_le]
      constructor
      · have hneg : inner ℝ x (-t) / ‖-t‖ ^ 2 ≤ scaledSup T x :=
          le_csSup (bddAbove_scaled_image hρ x) ⟨-t, hsym t ht, rfl⟩
        rw [inner_neg_right, norm_neg, div_le_iff₀ (sq_pos_of_pos ht_pos)] at hneg
        linarith
      · have hpos : inner ℝ x t / ‖t‖ ^ 2 ≤ scaledSup T x :=
          le_csSup (bddAbove_scaled_image hρ x) ⟨t, ht, rfl⟩
        exact (div_le_iff₀ (sq_pos_of_pos ht_pos)).mp hpos
    have hint_val : ∫ x, |inner ℝ x t| / ‖t‖ ^ 2 ∂γ = Real.sqrt (2 / Real.pi) / ‖t‖ := by
      rw [integral_div, integral_abs_inner_stdGaussian t]
      field_simp [ht_pos.ne']
    rw [scaledGaussianWidth_def, scaledWidth_def]
    calc Real.sqrt (2 / Real.pi) / ‖t‖
        = ∫ x, |inner ℝ x t| / ‖t‖ ^ 2 ∂γ := hint_val.symm
      _ ≤ ∫ x, scaledSup T x ∂γ := integral_mono hint_term hint_sup hpoint
  have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_inv : (Real.sqrt (2 / Real.pi))⁻¹ = Real.sqrt (Real.pi / 2) := by
    rw [← Real.sqrt_inv, inv_div]
  obtain ⟨t₀, ht₀⟩ := nonempty_of_inradius_pos hρ
  have hw_pos : 0 < scaledGaussianWidth n T :=
    lt_of_lt_of_le (div_pos hsqrt_pos (norm_pos_of_inradius_pos hρ ht₀)) (hpoint_bound t₀ ht₀)
  set C : ℝ := Real.sqrt (Real.pi / 2) * scaledGaussianWidth n T
  have hC_pos : 0 < C := mul_pos (Real.sqrt_pos.mpr (by positivity)) hw_pos
  have h_inv_le : 1 / C ≤ inradius T := by
    rw [inradius_def]
    refine le_csInf ((nonempty_of_inradius_pos hρ).image norm) ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht_pos : 0 < ‖t‖ := norm_pos_of_inradius_pos hρ ht
    have h2 : 1 / ‖t‖ ≤ C := by
      calc 1 / ‖t‖
          = (Real.sqrt (2 / Real.pi))⁻¹ * (Real.sqrt (2 / Real.pi) / ‖t‖) := by
              field_simp [hsqrt_pos.ne']
        _ ≤ Real.sqrt (Real.pi / 2) * scaledGaussianWidth n T := by
              rw [hsqrt_inv]
              exact mul_le_mul_of_nonneg_left (hpoint_bound t ht) (Real.sqrt_nonneg _)
    exact (one_div_le ht_pos hC_pos).mp h2
  exact (one_div_le hC_pos hρ).mp h_inv_le

end Remark22

end Papers.arxiv_2410_18880
