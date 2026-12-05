module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.CountingFunction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Collapse and Extra Two-String Criteria via the Zero-Deviation Limit

This module formalizes Section 7 (`sec:collapse_extra`) and the equivalence with Section 2
(`eq:condition_of_N_collapse_form_complex_solution` and
`eq:condition_of_extra-two-string_form_complex_solution`) of Imoto and Deguchi
(`arXiv:2409.05362v1`):

- Purely real reformulation `tanSqRealZero` of `tanSqX N 0 φ ζ` for small $\phi$, together with
  the $\phi \to 0^+$ limit `tanSqZeroLimit = tanSqZeroCrit` and exact $O(\phi^2)$ Taylor
  expansion coefficient `tanSqZeroSecondCoeff`.
- Convergence of the counting function $N W(\phi)$ at the center `countingCenter N ζ φ` to
  `critThreshold N ζ` as $\phi \to 0^+$.
- Equivalence between the Section 7 counting-function inequalities and the Section 2 hyperbolic
  tangent thresholds `extraTwoStringThreshold` and `collapseThreshold`, together with automatic
  satisfaction of the extra two-string inequality throughout the stable regime.
-/

public section

namespace Papers.arxiv_2409_05362

open Filter
open scoped Topology

/-! ## Purely Real Simplification and $\phi \to 0^+$ Expansion of $\tan^2 x(\phi)$ -/

/-- Limiting value of $\tan^2 x(\phi)$ at $n = 0$ as $\phi \to 0^+$ in terms of $\coth\zeta$
and $\tanh(\zeta/2)$. -/
noncomputable def tanSqZeroLimit (N : ℕ) (ζ : ℝ) : ℝ :=
  (2 * (Real.tanh ζ)⁻¹ * Real.tanh (ζ / 2) ^ 2 - (N : ℝ) * Real.tanh (ζ / 2)) /
    ((N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹)

/-- Definitional expansion of `tanSqZeroLimit`. -/
lemma tanSqZeroLimit_def (N : ℕ) (ζ : ℝ) :
    tanSqZeroLimit N ζ =
      (2 * (Real.tanh ζ)⁻¹ * Real.tanh (ζ / 2) ^ 2 - (N : ℝ) * Real.tanh (ζ / 2)) /
        ((N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹) := by
  rfl

/-- Simplified critical-threshold value
$\frac{t^2 (N - (1 + t^2))}{1 - (N - 1) t^2}$ where $t = \tanh(\zeta/2)$. -/
noncomputable def tanSqZeroCrit (N : ℕ) (ζ : ℝ) : ℝ :=
  Real.tanh (ζ / 2) ^ 2 * ((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
    (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2)

/-- Definitional expansion of `tanSqZeroCrit`. -/
lemma tanSqZeroCrit_def (N : ℕ) (ζ : ℝ) :
    tanSqZeroCrit N ζ =
      Real.tanh (ζ / 2) ^ 2 * ((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
        (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2) := by
  rfl

/-- In the unstable regime with $N \ge 2$ and $\zeta > 0$, the denominator of `tanSqZeroLimit` is
strictly negative (and hence nonzero). -/
lemma tanSqZeroLimit_den_neg {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    (N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹ < 0 := by
  have ht : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  have hsub : 0 < 1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2 := one_sub_mul_tanh_sq_pos hN hu
  have heq : (N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹ =
      -(1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2) / Real.tanh (ζ / 2) := by
    rw [tanh_eq_two_tanh_half ζ]
    field_simp [ht.ne']
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsub) ht

/-- In the unstable regime with $N \ge 2$ and $\zeta > 0$, `tanSqZeroLimit` equals
`tanSqZeroCrit`. -/
theorem tanSqZeroLimit_eq_tanSqZeroCrit {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    tanSqZeroLimit N ζ = tanSqZeroCrit N ζ := by
  rw [tanSqZeroLimit_def, tanSqZeroCrit_def]
  set t := Real.tanh (ζ / 2)
  have ht : 0 < t := (tanh_half_mem_Ioo hζ).1
  have hsub : 1 - ((N : ℝ) - 1) * t ^ 2 ≠ 0 := (one_sub_mul_tanh_sq_pos hN hu).ne'
  have hth : Real.tanh ζ = 2 * t / (1 + t ^ 2) := tanh_eq_two_tanh_half ζ
  have hnum : 2 * (Real.tanh ζ)⁻¹ * t ^ 2 - (N : ℝ) * t =
      -t * ((N : ℝ) - (1 + t ^ 2)) := by
    rw [hth]; field_simp [ht.ne']; ring
  have hden : (N : ℝ) * t - 2 * (Real.tanh ζ)⁻¹ = -(1 - ((N : ℝ) - 1) * t ^ 2) / t := by
    rw [hth]; field_simp [ht.ne']; ring
  rw [hnum, hden]
  field_simp [ht.ne', hsub]

/-- In the unstable regime with $N \ge 2$ and $\zeta > 0$, `tanSqZeroCrit N ζ` is positive. -/
theorem tanSqZeroCrit_pos {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    0 < tanSqZeroCrit N ζ := by
  rw [tanSqZeroCrit_def, mul_div_assoc]
  exact mul_pos (sq_pos_of_pos (tanh_half_mem_Ioo hζ).1) (critThreshold_radicand_pos hN hζ hu)

/-- Argument angle $\theta(N, \zeta, \phi) = -\frac{2}{N} \arctan(\tan(2\phi) / \tanh\zeta)$
satisfying `mobiusC N 0 φ ζ = exp(2 i θ)`. -/
noncomputable def mobiusTheta (N : ℕ) (ζ φ : ℝ) : ℝ :=
  -(2 / (N : ℝ)) * Real.arctan (Real.tan (2 * φ) / Real.tanh ζ)

/-- Definitional expansion of `mobiusTheta`. -/
lemma mobiusTheta_def (N : ℕ) (ζ φ : ℝ) :
    mobiusTheta N ζ φ = -(2 / (N : ℝ)) * Real.arctan (Real.tan (2 * φ) / Real.tanh ζ) := by
  rfl

/-- Purely real rational form of $\tan^2 x(\phi)$ at $n = 0$ in terms of $\tan\phi$,
$\tanh(\zeta/2)$, and $\tan\theta(N, \zeta, \phi)$. -/
noncomputable def tanSqRealZero (N : ℕ) (ζ φ : ℝ) : ℝ :=
  ((Real.tan φ ^ 2 - Real.tanh (ζ / 2) ^ 2) * Real.tan (mobiusTheta N ζ φ) -
      2 * Real.tanh (ζ / 2) * Real.tan φ) /
    ((1 - Real.tanh (ζ / 2) ^ 2 * Real.tan φ ^ 2) * Real.tan (mobiusTheta N ζ φ) +
      2 * Real.tanh (ζ / 2) * Real.tan φ)

/-- Definitional expansion of `tanSqRealZero`. -/
lemma tanSqRealZero_def (N : ℕ) (ζ φ : ℝ) :
    tanSqRealZero N ζ φ =
      ((Real.tan φ ^ 2 - Real.tanh (ζ / 2) ^ 2) * Real.tan (mobiusTheta N ζ φ) -
          2 * Real.tanh (ζ / 2) * Real.tan φ) /
        ((1 - Real.tanh (ζ / 2) ^ 2 * Real.tan φ ^ 2) * Real.tan (mobiusTheta N ζ φ) +
          2 * Real.tanh (ζ / 2) * Real.tan φ) := by
  rfl

private lemma arctan_tan_two_mul_div_tanh_bound {ζ φ : ℝ} (hζ : 0 < ζ)
    (htan : |Real.tan (2 * φ)| < Real.tanh ζ) :
    |Real.arctan (Real.tan (2 * φ) / Real.tanh ζ)| < Real.pi / 4 := by
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have hlt1 : |Real.tan (2 * φ) / Real.tanh ζ| < 1 := by
    rw [abs_div, abs_of_pos hth, div_lt_one hth]; exact htan
  rw [abs_lt] at hlt1 ⊢
  rw [← Real.arctan_one, ← Real.arctan_neg]
  exact ⟨Real.arctan_strictMono hlt1.1, Real.arctan_strictMono hlt1.2⟩

private lemma mobiusC_zero_eq_exp_two_I_theta {N : ℕ} (hN : 0 < N) {ζ φ : ℝ} (hζ : 0 < ζ)
    (hφ : φ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4))
    (htan : |Real.tan (2 * φ)| < Real.tanh ζ) :
    mobiusC N 0 φ ζ = Complex.exp (2 * Complex.I * (mobiusTheta N ζ φ : ℂ)) := by
  have hNneC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have hcos1 : Real.cos φ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩).ne'
  have hcos2 : Real.cos (2 * φ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩).ne'
  have hL : mobiusL ζ φ ^ 2 =
      Complex.exp (-4 * Complex.I * (Real.arctan (Real.tan (2 * φ) / Real.tanh ζ) : ℂ)) := by
    rw [mobiusL_sq_eq_ratio hζ hcos1 hcos2, show -2 * φ = -(2 * φ) by ring, Real.tan_neg,
      ← complex_exp_two_I_arctan hth (-Real.tan (2 * φ)), neg_div, Real.arctan_neg,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hα_bd := abs_lt.mp (arctan_tan_two_mul_div_tanh_bound hζ htan)
  have himL : (-4 * Complex.I * (Real.arctan (Real.tan (2 * φ) / Real.tanh ζ) : ℂ)).im =
      -4 * Real.arctan (Real.tan (2 * φ) / Real.tanh ζ) := by
    simp only [Complex.mul_im, Complex.neg_re, Complex.re_ofNat, Complex.I_re, Complex.neg_im,
      Complex.im_ofNat, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hlogL : Complex.log (mobiusL ζ φ ^ 2) =
      -4 * Complex.I * (Real.arctan (Real.tan (2 * φ) / Real.tanh ζ) : ℂ) := by
    rw [hL]
    exact Complex.log_exp (by rw [himL]; linarith) (by rw [himL]; linarith)
  have hLne : mobiusL ζ φ ^ 2 ≠ 0 := by rw [hL]; exact Complex.exp_ne_zero _
  rw [mobiusC_def, Complex.cpow_def_of_ne_zero hLne, hlogL]
  simp only [Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
  congr 1
  rw [mobiusTheta_def]
  push_cast
  field_simp [hNneC]
  ring

/-- On the principal branch $|\tan(2\phi)| < \tanh\zeta$ for $\phi \in (-\pi/4, \pi/4)$,
`tanSqX N 0 φ ζ` equals the real value `(tanSqRealZero N ζ φ : ℂ)`. -/
theorem tanSqX_zero_eq_ofReal_tanSqRealZero {N : ℕ} (hN : 0 < N) {ζ φ : ℝ} (hζ : 0 < ζ)
    (hφ : φ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4))
    (htan : |Real.tan (2 * φ)| < Real.tanh ζ) :
    tanSqX N 0 φ ζ = (tanSqRealZero N ζ φ : ℂ) := by
  set θ := mobiusTheta N ζ φ
  have hθ_bd : |θ| < Real.pi / 2 := by
    have harc := arctan_tan_two_mul_div_tanh_bound hζ htan
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2N_pos : 0 < 2 / (N : ℝ) := by positivity
    have h2N_le : 2 / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    dsimp only [θ]; rw [mobiusTheta_def, abs_mul, abs_neg, abs_of_pos h2N_pos]
    nlinarith [abs_nonneg (Real.arctan (Real.tan (2 * φ) / Real.tanh ζ))]
  have hθ_lr := abs_lt.mp hθ_bd
  have hcosθC : (Real.cos θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨hθ_lr.1, hθ_lr.2⟩).ne'
  have hpos_exp : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hneg_exp : (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hC : mobiusC N 0 φ ζ =
      (1 + Complex.I * (Real.tan θ : ℂ)) / (1 - Complex.I * (Real.tan θ : ℂ)) := by
    rw [mobiusC_zero_eq_exp_two_I_theta hN hζ hφ htan]
    have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) /
          ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) := by
      rw [hpos_exp, hneg_exp, ← Complex.exp_sub]; congr 1; ring
    rw [hexp, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp [hcosθC]
  have h1sub : 1 - Complex.I * (Real.tan θ : ℂ) ≠ 0 := by
    intro h; have hre := congr_arg Complex.re h; simp at hre
  have hfac_ne : -2 * Complex.I / (1 - Complex.I * (Real.tan θ : ℂ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h1sub
  set t := Real.tanh (ζ / 2)
  set v := Real.tan φ
  set u := Real.tan θ
  have hnum : mobiusC N 0 φ ζ * mobiusEPos ζ φ - mobiusENeg ζ φ =
      (-2 * Complex.I / (1 - Complex.I * (u : ℂ))) *
        (((v ^ 2 - t ^ 2) * u - 2 * t * v : ℝ) : ℂ) := by
    rw [hC, mobiusEPos_def, mobiusENeg_def]
    change ((1 + Complex.I * (u : ℂ)) / (1 - Complex.I * (u : ℂ))) *
        ((t : ℂ) ^ 2 + 2 * Complex.I * (t : ℂ) * (v : ℂ) - (v : ℂ) ^ 2) -
        ((t : ℂ) ^ 2 - 2 * Complex.I * (t : ℂ) * (v : ℂ) - (v : ℂ) ^ 2) = _
    push_cast; field_simp [h1sub]; ring
  have hden : mobiusDNeg ζ φ - mobiusC N 0 φ ζ * mobiusDPos ζ φ =
      (-2 * Complex.I / (1 - Complex.I * (u : ℂ))) *
        (((1 - t ^ 2 * v ^ 2) * u + 2 * t * v : ℝ) : ℂ) := by
    rw [hC, mobiusDNeg_def, mobiusDPos_def]
    change (-(t : ℂ) ^ 2 * (v : ℂ) ^ 2 - 2 * Complex.I * (t : ℂ) * (v : ℂ) + 1) -
        ((1 + Complex.I * (u : ℂ)) / (1 - Complex.I * (u : ℂ))) *
          (-(t : ℂ) ^ 2 * (v : ℂ) ^ 2 + 2 * Complex.I * (t : ℂ) * (v : ℂ) + 1) = _
    push_cast; field_simp [h1sub]; ring
  rw [tanSqX_def, hnum, hden, mul_div_mul_left _ _ hfac_ne, tanSqRealZero_def, ← Complex.ofReal_div]

/-- Real-part specialization of `tanSqX_zero_eq_ofReal_tanSqRealZero`. -/
theorem tanSqX_zero_re_eq_tanSqRealZero {N : ℕ} (hN : 0 < N) {ζ φ : ℝ} (hζ : 0 < ζ)
    (hφ : φ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4))
    (htan : |Real.tan (2 * φ)| < Real.tanh ζ) :
    (tanSqX N 0 φ ζ).re = tanSqRealZero N ζ φ := by
  rw [tanSqX_zero_eq_ofReal_tanSqRealZero hN hζ hφ htan, Complex.ofReal_re]

private lemma eventually_small_pos_domain {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ φ in 𝓝[>] (0 : ℝ),
      0 < φ ∧ φ ∈ Set.Ioo (-Real.pi / 4) (Real.pi / 4) ∧ |Real.tan (2 * φ)| < Real.tanh ζ := by
  have hpi4 : ∀ᶠ φ in 𝓝[>] (0 : ℝ), φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) :=
    Ioo_mem_nhdsGT (by positivity)
  have h2_cont : ContinuousAt (fun φ : ℝ ↦ 2 * φ) 0 :=
    (continuous_const.mul continuous_id).continuousAt
  have htan0 : ContinuousAt Real.tan ((fun φ : ℝ ↦ 2 * φ) 0) :=
    (Real.continuousAt_tan (x := (fun φ : ℝ ↦ 2 * φ) 0)).mpr (by simp)
  have hcont : ContinuousAt (fun φ : ℝ ↦ |Real.tan (2 * φ)|) 0 :=
    continuous_abs.continuousAt.comp (htan0.comp h2_cont)
  have hlim0 : Tendsto (fun φ : ℝ ↦ |Real.tan (2 * φ)|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using hcont.tendsto
  have hlim : Tendsto (fun φ : ℝ ↦ |Real.tan (2 * φ)|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hlim0.mono_left nhdsWithin_le_nhds
  filter_upwards [hpi4, hlim.eventually (gt_mem_nhds (tanh_mem_Ioo hζ).1)] with φ hφ htanφ
  exact ⟨hφ.1, ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩, htanφ⟩

private lemma tendsto_tan_div_self :
    Tendsto (fun u : ℝ ↦ Real.tan u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hcos : ∀ᶠ u in 𝓝[≠] (0 : ℝ), Real.cos u ≠ 0 :=
    (Real.continuous_cos.continuousAt.eventually_ne (by simp)).filter_mono nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u ↦ 1 / Real.cos u ^ 2)
    (g' := fun _ ↦ 1) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hcos] with u hu using Real.hasDerivAt_tan hu
  · exact Eventually.of_forall fun u ↦ hasDerivAt_id u
  · exact Eventually.of_forall fun _ ↦ one_ne_zero
  · have h0 : Tendsto Real.tan (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((Real.continuousAt_tan (x := 0)).mpr (by simp)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · exact (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt (fun u : ℝ ↦ (1 / Real.cos u ^ 2) / 1) 0 :=
      (continuousAt_const.div (Real.continuous_cos.continuousAt.pow 2) (by simp)).div_const 1
    have h1 : Tendsto (fun u : ℝ ↦ (1 / Real.cos u ^ 2) / 1) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using hcont.tendsto
    exact h1.mono_left nhdsWithin_le_nhds

private lemma tendsto_arctan_div_self :
    Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u ↦ 1 / (1 + u ^ 2))
    (g' := fun _ ↦ 1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u ↦ Real.hasDerivAt_arctan u
  · exact Eventually.of_forall fun u ↦ hasDerivAt_id u
  · exact Eventually.of_forall fun _ ↦ one_ne_zero
  · have h0 : Tendsto Real.arctan (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using Real.continuous_arctan.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  · exact (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt (fun u : ℝ ↦ (1 / (1 + u ^ 2)) / 1) 0 :=
      (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
        (by norm_num)).div_const 1
    have h1 : Tendsto (fun u : ℝ ↦ (1 / (1 + u ^ 2)) / 1) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using hcont.tendsto
    exact h1.mono_left nhdsWithin_le_nhds

private lemma tendsto_tan_sub_self_div_cube :
    Tendsto (fun u : ℝ ↦ (Real.tan u - u) / u ^ 3) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have hcos : ∀ᶠ u in 𝓝[≠] (0 : ℝ), Real.cos u ≠ 0 :=
    (Real.continuous_cos.continuousAt.eventually_ne (by simp)).filter_mono nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u ↦ 1 / Real.cos u ^ 2 - 1)
    (g' := fun u ↦ 3 * u ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hcos] with u hu using (Real.hasDerivAt_tan hu).sub (hasDerivAt_id u)
  · exact Eventually.of_forall fun u ↦ by simpa using (hasDerivAt_pow 3 u)
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); positivity
  · have htan0 : ContinuousAt Real.tan 0 := (Real.continuousAt_tan (x := 0)).mpr (by simp)
    have hcont : ContinuousAt (fun u : ℝ ↦ Real.tan u - u) 0 := htan0.sub continuousAt_id
    have h0 : Tendsto (fun u : ℝ ↦ Real.tan u - u) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · have h0 : Tendsto (fun u : ℝ ↦ u ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 3).tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · have hlim : Tendsto (fun u : ℝ ↦ (1 / 3 : ℝ) * (Real.tan u / u) ^ 2) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
      simpa using (tendsto_const_nhds.mul (tendsto_tan_div_self.pow 2))
    refine hlim.congr' ?_
    filter_upwards [hcos, self_mem_nhdsWithin] with u hcu (hu : u ≠ 0)
    have hsec : 1 / Real.cos u ^ 2 - 1 = Real.tan u ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcu]; linarith [Real.sin_sq_add_cos_sq u]
    rw [hsec]; field_simp [hu]

private lemma tendsto_arctan_sub_self_div_cube :
    Tendsto (fun u : ℝ ↦ (Real.arctan u - u) / u ^ 3) (𝓝[≠] 0) (𝓝 (-1 / 3)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u ↦ 1 / (1 + u ^ 2) - 1)
    (g' := fun u ↦ 3 * u ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u ↦ (Real.hasDerivAt_arctan u).sub (hasDerivAt_id u)
  · exact Eventually.of_forall fun u ↦ by simpa using (hasDerivAt_pow 3 u)
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); positivity
  · have hcont : ContinuousAt (fun u : ℝ ↦ Real.arctan u - u) 0 :=
      Real.continuous_arctan.continuousAt.sub continuousAt_id
    have h0 : Tendsto (fun u : ℝ ↦ Real.arctan u - u) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · have h0 : Tendsto (fun u : ℝ ↦ u ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 3).tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt (fun u : ℝ ↦ -1 / (3 * (1 + u ^ 2))) 0 :=
      continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) (by norm_num)
    have h0 : Tendsto (fun u : ℝ ↦ -1 / (3 * (1 + u ^ 2))) (𝓝 0) (𝓝 (-1 / 3)) := by
      simpa using hcont.tendsto
    have hlim : Tendsto (fun u : ℝ ↦ -1 / (3 * (1 + u ^ 2))) (𝓝[≠] 0) (𝓝 (-1 / 3)) :=
      h0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [h1u, hu]; ring

private lemma tendsto_two_mul_nhdsGT :
    Tendsto (fun φ : ℝ ↦ 2 * φ) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun φ : ℝ ↦ 2 * φ) := continuous_const.mul continuous_id
    have h0 : Tendsto (fun φ : ℝ ↦ 2 * φ) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    exact mul_ne_zero two_ne_zero hφ.ne'

private lemma eventually_mobius_pos_ne {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ φ in 𝓝[>] (0 : ℝ),
      0 < φ ∧ Real.tan (2 * φ) ≠ 0 ∧ Real.tan (2 * φ) / Real.tanh ζ ≠ 0 ∧
        mobiusTheta N ζ φ ≠ 0 := by
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have h2N : 0 < 2 / (N : ℝ) := by positivity
  filter_upwards [eventually_small_pos_domain hζ] with φ hφ
  have htan2_pos : 0 < Real.tan (2 * φ) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hφ.1]) (by linarith [hφ.2.1.2])
  have hw_pos : 0 < Real.tan (2 * φ) / Real.tanh ζ := div_pos htan2_pos hth
  refine ⟨hφ.1, htan2_pos.ne', hw_pos.ne', ?_⟩
  rw [mobiusTheta_def]
  exact mul_ne_zero (neg_ne_zero.mpr h2N.ne') (Real.arctan_pos.mpr hw_pos).ne'

private lemma tendsto_mobius_arg_nhdsNE {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun φ : ℝ ↦ Real.tan (2 * φ) / Real.tanh ζ) (𝓝[>] 0) (𝓝[≠] 0) := by
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h2_cont : ContinuousAt (fun φ : ℝ ↦ 2 * φ) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have htan0 : ContinuousAt Real.tan ((fun φ : ℝ ↦ 2 * φ) 0) :=
      (Real.continuousAt_tan (x := (fun φ : ℝ ↦ 2 * φ) 0)).mpr (by simp)
    have hcont : ContinuousAt (fun φ : ℝ ↦ Real.tan (2 * φ) / Real.tanh ζ) 0 :=
      (htan0.comp h2_cont).div_const _
    have h0 : Tendsto (fun φ : ℝ ↦ Real.tan (2 * φ) / Real.tanh ζ) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_small_pos_domain hζ] with φ hφ
    have htan2_pos : 0 < Real.tan (2 * φ) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hφ.1]) (by linarith [hφ.2.1.2])
    exact (div_pos htan2_pos hth).ne'

private lemma tendsto_mobiusTheta_nhdsNE {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun φ : ℝ ↦ mobiusTheta N ζ φ) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : mobiusTheta N ζ 0 = 0 := by simp [mobiusTheta_def]
    have h2_cont : ContinuousAt (fun φ : ℝ ↦ 2 * φ) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have htan0 : ContinuousAt Real.tan ((fun φ : ℝ ↦ 2 * φ) 0) :=
      (Real.continuousAt_tan (x := (fun φ : ℝ ↦ 2 * φ) 0)).mpr (by simp)
    have hcont : ContinuousAt (fun φ : ℝ ↦ mobiusTheta N ζ φ) 0 := by
      simp only [mobiusTheta_def]
      exact continuousAt_const.mul
        (Real.continuous_arctan.continuousAt.comp ((htan0.comp h2_cont).div_const _))
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mobius_pos_ne hN hζ] with φ hφ
    exact hφ.2.2.2

private lemma tendsto_tan_mobiusTheta_div_self {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun φ : ℝ ↦ mobiusTheta N ζ φ / φ) (𝓝[>] 0)
        (𝓝 (-4 * (Real.tanh ζ)⁻¹ / (N : ℝ))) ∧
      Tendsto (fun φ : ℝ ↦ Real.tan (mobiusTheta N ζ φ) / φ) (𝓝[>] 0)
        (𝓝 (-4 * (Real.tanh ζ)⁻¹ / (N : ℝ))) := by
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have h_wdiv : Tendsto (fun φ : ℝ ↦ (Real.tan (2 * φ) / Real.tanh ζ) / φ) (𝓝[>] 0)
      (𝓝 (2 * (Real.tanh ζ)⁻¹)) := by
    have h1 := (tendsto_tan_div_self.comp tendsto_two_mul_nhdsGT).const_mul (2 * (Real.tanh ζ)⁻¹)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    dsimp only [Function.comp_apply]; field_simp [hφ.ne', hth.ne']
  have h_arc : Tendsto (fun φ : ℝ ↦ Real.arctan (Real.tan (2 * φ) / Real.tanh ζ) / φ)
      (𝓝[>] 0) (𝓝 (2 * (Real.tanh ζ)⁻¹)) := by
    have h1 := (tendsto_arctan_div_self.comp (tendsto_mobius_arg_nhdsNE hζ)).mul h_wdiv
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_mobius_pos_ne hN hζ] with φ hφ
    dsimp only [Function.comp_apply]; field_simp [hφ.2.1, hφ.2.2.1, hφ.1.ne', hth.ne']
  have hθ_div : Tendsto (fun φ : ℝ ↦ mobiusTheta N ζ φ / φ) (𝓝[>] 0)
      (𝓝 (-4 * (Real.tanh ζ)⁻¹ / (N : ℝ))) := by
    have h1 := h_arc.const_mul (-(2 / (N : ℝ)))
    rw [show -(2 / (N : ℝ)) * (2 * (Real.tanh ζ)⁻¹) = -4 * (Real.tanh ζ)⁻¹ / (N : ℝ) by ring]
      at h1
    refine h1.congr' ?_
    filter_upwards with φ
    rw [mobiusTheta_def]; ring
  have htanθ_div : Tendsto (fun φ : ℝ ↦ Real.tan (mobiusTheta N ζ φ) / φ) (𝓝[>] 0)
      (𝓝 (-4 * (Real.tanh ζ)⁻¹ / (N : ℝ))) := by
    have h1 := (tendsto_tan_div_self.comp (tendsto_mobiusTheta_nhdsNE hN hζ)).mul hθ_div
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_mobius_pos_ne hN hζ] with φ hφ
    dsimp only [Function.comp_apply]; field_simp [hφ.2.2.2, hφ.1.ne']
  exact ⟨hθ_div, htanθ_div⟩

/-- Limit of `(tanSqX N 0 φ ζ).re` as $\phi \to 0^+$. -/
theorem tendsto_tanSqX_zero_nhdsGT {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    (hden : (N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹ ≠ 0) :
    Tendsto (fun φ : ℝ ↦ (tanSqX N 0 φ ζ).re) (𝓝[>] 0) (𝓝 (tanSqZeroLimit N ζ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set t := Real.tanh (ζ / 2)
  set c := (Real.tanh ζ)⁻¹
  have hφ_ne : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_id.mono_left (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)
  have htanφ_div : Tendsto (fun φ : ℝ ↦ Real.tan φ / φ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_tan_div_self.comp hφ_ne
  have htanθ_div : Tendsto (fun φ : ℝ ↦ Real.tan (mobiusTheta N ζ φ) / φ) (𝓝[>] 0)
      (𝓝 (-4 * c / (N : ℝ))) :=
    (tendsto_tan_mobiusTheta_div_self hN hζ).2
  have htanφ : Tendsto Real.tan (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.tan (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuousAt_tan (x := 0)).mpr (by simp)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  let numDiv : ℝ → ℝ := fun φ ↦
    (Real.tan φ ^ 2 - t ^ 2) * (Real.tan (mobiusTheta N ζ φ) / φ) - 2 * t * (Real.tan φ / φ)
  let denDiv : ℝ → ℝ := fun φ ↦
    (1 - t ^ 2 * Real.tan φ ^ 2) * (Real.tan (mobiusTheta N ζ φ) / φ) + 2 * t * (Real.tan φ / φ)
  have hnum : Tendsto numDiv (𝓝[>] 0) (𝓝 ((0 ^ 2 - t ^ 2) * (-4 * c / (N : ℝ)) - 2 * t * 1)) :=
    ((htanφ.pow 2 |>.sub tendsto_const_nhds).mul htanθ_div).sub (tendsto_const_nhds.mul htanφ_div)
  have hden_lim : Tendsto denDiv (𝓝[>] 0)
      (𝓝 ((1 - t ^ 2 * 0 ^ 2) * (-4 * c / (N : ℝ)) + 2 * t * 1)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (htanφ.pow 2))).mul htanθ_div).add
      (tendsto_const_nhds.mul htanφ_div)
  have hden_ne : (1 - t ^ 2 * (0 : ℝ) ^ 2) * (-4 * c / (N : ℝ)) + 2 * t * 1 ≠ 0 := by
    have heq : (1 - t ^ 2 * (0 : ℝ) ^ 2) * (-4 * c / (N : ℝ)) + 2 * t * 1 =
        2 / (N : ℝ) * ((N : ℝ) * t - 2 * c) := by field_simp [hNne]; ring
    rw [heq]; exact mul_ne_zero (by positivity) hden
  have hdiv : Tendsto (fun φ ↦ numDiv φ / denDiv φ) (𝓝[>] 0) (𝓝 (tanSqZeroLimit N ζ)) := by
    have hlim_eq : ((0 ^ 2 - t ^ 2) * (-4 * c / (N : ℝ)) - 2 * t * 1) /
        ((1 - t ^ 2 * (0 : ℝ) ^ 2) * (-4 * c / (N : ℝ)) + 2 * t * 1) = tanSqZeroLimit N ζ := by
      rw [tanSqZeroLimit_def]
      change _ = (2 * c * t ^ 2 - (N : ℝ) * t) / ((N : ℝ) * t - 2 * c)
      rw [show (0 ^ 2 - t ^ 2) * (-4 * c / (N : ℝ)) - 2 * t * 1 =
            (2 / (N : ℝ)) * (2 * c * t ^ 2 - (N : ℝ) * t) by field_simp [hNne]; ring,
          show (1 - t ^ 2 * (0 : ℝ) ^ 2) * (-4 * c / (N : ℝ)) + 2 * t * 1 =
            (2 / (N : ℝ)) * ((N : ℝ) * t - 2 * c) by field_simp [hNne]; ring,
          mul_div_mul_left _ _ (by positivity)]
    have h0 := hnum.div hden_lim hden_ne
    rw [hlim_eq] at h0
    exact h0
  refine hdiv.congr' ?_
  filter_upwards [eventually_small_pos_domain hζ] with φ hφ
  rw [tanSqX_zero_re_eq_tanSqRealZero hN hζ hφ.2.1 hφ.2.2, tanSqRealZero_def]
  change _ = ((Real.tan φ ^ 2 - t ^ 2) * Real.tan (mobiusTheta N ζ φ) - 2 * t * Real.tan φ) /
    ((1 - t ^ 2 * Real.tan φ ^ 2) * Real.tan (mobiusTheta N ζ φ) + 2 * t * Real.tan φ)
  dsimp only [numDiv, denDiv]
  field_simp [hφ.1.ne']

/-- Second-order Taylor coefficient of $\tan^2 x(\phi)$ around $\phi = 0$. -/
noncomputable def tanSqZeroSecondCoeff (N : ℕ) (ζ : ℝ) : ℝ :=
  let t := Real.tanh (ζ / 2)
  let c := (Real.tanh ζ)⁻¹
  2 / (3 * (N : ℝ) * ((N : ℝ) * t - 2 * c) ^ 2) *
    (6 * (N : ℝ) * c ^ 2 - 6 * (N : ℝ) ^ 2 * c * t - 16 * c ^ 3 * t +
      4 * (N : ℝ) ^ 2 * c ^ 3 * t + 6 * (N : ℝ) ^ 2 * c * t ^ 3 +
      16 * c ^ 3 * t ^ 3 - 4 * (N : ℝ) ^ 2 * c ^ 3 * t ^ 3 -
      6 * (N : ℝ) * c ^ 2 * t ^ 4)

/-- Definitional expansion of `tanSqZeroSecondCoeff`. -/
lemma tanSqZeroSecondCoeff_def (N : ℕ) (ζ : ℝ) :
    tanSqZeroSecondCoeff N ζ =
      2 / (3 * (N : ℝ) * ((N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹) ^ 2) *
        (6 * (N : ℝ) * (Real.tanh ζ)⁻¹ ^ 2 -
          6 * (N : ℝ) ^ 2 * (Real.tanh ζ)⁻¹ * Real.tanh (ζ / 2) -
          16 * (Real.tanh ζ)⁻¹ ^ 3 * Real.tanh (ζ / 2) +
          4 * (N : ℝ) ^ 2 * (Real.tanh ζ)⁻¹ ^ 3 * Real.tanh (ζ / 2) +
          6 * (N : ℝ) ^ 2 * (Real.tanh ζ)⁻¹ * Real.tanh (ζ / 2) ^ 3 +
          16 * (Real.tanh ζ)⁻¹ ^ 3 * Real.tanh (ζ / 2) ^ 3 -
          4 * (N : ℝ) ^ 2 * (Real.tanh ζ)⁻¹ ^ 3 * Real.tanh (ζ / 2) ^ 3 -
          6 * (N : ℝ) * (Real.tanh ζ)⁻¹ ^ 2 * Real.tanh (ζ / 2) ^ 4) := by
  rfl

private lemma tendsto_tan_mobiusTheta_cubic_rem {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) :
    let c := (Real.tanh ζ)⁻¹
    let θ₁ := -4 * c / (N : ℝ)
    let θ₃ := 16 * (c ^ 3 - c) / (3 * (N : ℝ)) - 64 * c ^ 3 / (3 * (N : ℝ) ^ 3)
    Tendsto (fun φ : ℝ ↦ (Real.tan (mobiusTheta N ζ φ) - θ₁ * φ) / φ ^ 3)
      (𝓝[>] 0) (𝓝 θ₃) := by
  intro c θ₁ θ₃
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have hw_cube : Tendsto (fun φ : ℝ ↦ (Real.tan (2 * φ) / Real.tanh ζ - 2 * c * φ) / φ ^ 3)
      (𝓝[>] 0) (𝓝 (8 * c / 3)) := by
    have h1 := (tendsto_tan_sub_self_div_cube.comp tendsto_two_mul_nhdsGT).const_mul (8 * c)
    rw [show 8 * c * (1 / 3 : ℝ) = 8 * c / 3 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    dsimp only [Function.comp_apply, c]; field_simp [hφ.ne', hth.ne']; ring
  have hw_div : Tendsto (fun φ : ℝ ↦ (Real.tan (2 * φ) / Real.tanh ζ) / φ) (𝓝[>] 0)
      (𝓝 (2 * c)) := by
    have h1 := (tendsto_tan_div_self.comp tendsto_two_mul_nhdsGT).const_mul (2 * c)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    dsimp only [Function.comp_apply, c]; field_simp [hφ.ne', hth.ne']
  have harc_cube : Tendsto (fun φ : ℝ ↦
      (Real.arctan (Real.tan (2 * φ) / Real.tanh ζ) - 2 * c * φ) / φ ^ 3)
      (𝓝[>] 0) (𝓝 (8 * (c - c ^ 3) / 3)) := by
    have h1 := ((tendsto_arctan_sub_self_div_cube.comp (tendsto_mobius_arg_nhdsNE hζ)).mul
      (hw_div.pow 3)).add hw_cube
    rw [show (-1 / 3 : ℝ) * (2 * c) ^ 3 + 8 * c / 3 = 8 * (c - c ^ 3) / 3 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_mobius_pos_ne hN hζ] with φ hφ
    dsimp only [Function.comp_apply, c]
    field_simp [hφ.2.1, hφ.2.2.1, hφ.1.ne', hth.ne']; ring
  have hθ_cube : Tendsto (fun φ : ℝ ↦ (mobiusTheta N ζ φ - θ₁ * φ) / φ ^ 3) (𝓝[>] 0)
      (𝓝 (16 * (c ^ 3 - c) / (3 * (N : ℝ)))) := by
    have h1 := harc_cube.const_mul (-(2 / (N : ℝ)))
    rw [show -(2 / (N : ℝ)) * (8 * (c - c ^ 3) / 3) = 16 * (c ^ 3 - c) / (3 * (N : ℝ)) by ring]
      at h1
    refine h1.congr' ?_
    filter_upwards with φ; rw [mobiusTheta_def]; dsimp only [θ₁]; ring
  have hθ_div : Tendsto (fun φ : ℝ ↦ mobiusTheta N ζ φ / φ) (𝓝[>] 0) (𝓝 θ₁) :=
    (tendsto_tan_mobiusTheta_div_self hN hζ).1
  have hfinal := ((tendsto_tan_sub_self_div_cube.comp (tendsto_mobiusTheta_nhdsNE hN hζ)).mul
    (hθ_div.pow 3)).add hθ_cube
  rw [show (1 / 3 : ℝ) * θ₁ ^ 3 + 16 * (c ^ 3 - c) / (3 * (N : ℝ)) = θ₃ by
    dsimp only [θ₁, θ₃, c]; ring] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_mobius_pos_ne hN hζ] with φ hφ
  dsimp only [Function.comp_apply]; field_simp [hφ.2.2.2, hφ.1.ne']; ring

/-- Second-order Taylor expansion of `(tanSqX N 0 φ ζ).re` around $\phi = 0^+$: the quotient
$(\mathrm{Re}\,\tan^2 x(\phi) - \mathrm{tanSqZeroLimit}) / \phi^2$ converges to
`tanSqZeroSecondCoeff`. -/
theorem tendsto_tanSqX_zero_second_order {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    (hden : (N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹ ≠ 0) :
    Tendsto (fun φ : ℝ ↦ ((tanSqX N 0 φ ζ).re - tanSqZeroLimit N ζ) / φ ^ 2)
      (𝓝[>] 0) (𝓝 (tanSqZeroSecondCoeff N ζ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set t := Real.tanh (ζ / 2)
  set c := (Real.tanh ζ)⁻¹
  set θ₁ := -4 * c / (N : ℝ)
  set θ₃ := 16 * (c ^ 3 - c) / (3 * (N : ℝ)) - 64 * c ^ 3 / (3 * (N : ℝ) ^ 3)
  set a₁ := -t ^ 2 * θ₁ - 2 * t
  set b₁ := θ₁ + 2 * t
  set a₃ := θ₁ - t ^ 2 * θ₃ - 2 * t / 3
  set b₃ := θ₃ - t ^ 2 * θ₁ + 2 * t / 3
  have hb₁_eq : b₁ = 2 / (N : ℝ) * ((N : ℝ) * t - 2 * c) := by
    dsimp only [b₁, θ₁]; field_simp [hNne]; ring
  have hb1_ne : b₁ ≠ 0 := by rw [hb₁_eq]; exact mul_ne_zero (by positivity) hden
  have hlim_eq : a₁ / b₁ = tanSqZeroLimit N ζ := by
    rw [tanSqZeroLimit_def]
    change _ = (2 * c * t ^ 2 - (N : ℝ) * t) / ((N : ℝ) * t - 2 * c)
    rw [show a₁ = (2 / (N : ℝ)) * (2 * c * t ^ 2 - (N : ℝ) * t) by
          dsimp only [a₁, θ₁]; field_simp [hNne]; ring,
        hb₁_eq, mul_div_mul_left _ _ (by positivity)]
  have hφ_ne : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_id.mono_left (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)
  have htanφ_div : Tendsto (fun φ : ℝ ↦ Real.tan φ / φ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_tan_div_self.comp hφ_ne
  have htanφ_cube : Tendsto (fun φ : ℝ ↦ (Real.tan φ - φ) / φ ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) :=
    tendsto_tan_sub_self_div_cube.comp hφ_ne
  have htanθ_div : Tendsto (fun φ : ℝ ↦ Real.tan (mobiusTheta N ζ φ) / φ) (𝓝[>] 0) (𝓝 θ₁) :=
    (tendsto_tan_mobiusTheta_div_self hN hζ).2
  have htanθ_cube :
      Tendsto (fun φ : ℝ ↦ (Real.tan (mobiusTheta N ζ φ) - θ₁ * φ) / φ ^ 3) (𝓝[>] 0) (𝓝 θ₃) :=
    tendsto_tan_mobiusTheta_cubic_rem hN hζ
  have htanφ : Tendsto Real.tan (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.tan (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuousAt_tan (x := 0)).mpr (by simp)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  let num : ℝ → ℝ := fun φ ↦
    (Real.tan φ ^ 2 - t ^ 2) * Real.tan (mobiusTheta N ζ φ) - 2 * t * Real.tan φ
  let den : ℝ → ℝ := fun φ ↦
    (1 - t ^ 2 * Real.tan φ ^ 2) * Real.tan (mobiusTheta N ζ φ) + 2 * t * Real.tan φ
  have hnum_cube : Tendsto (fun φ : ℝ ↦ (num φ - a₁ * φ) / φ ^ 3) (𝓝[>] 0) (𝓝 a₃) := by
    have h1 := (((htanφ_div.pow 2).mul htanθ_div).sub (htanθ_cube.const_mul (t ^ 2))).sub
      (htanφ_cube.const_mul (2 * t))
    rw [show 1 ^ 2 * θ₁ - t ^ 2 * θ₃ - 2 * t * (1 / 3 : ℝ) = a₃ by dsimp only [a₃]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    dsimp only [num, a₁]; field_simp [hφ.ne']; ring
  have hden_cube : Tendsto (fun φ : ℝ ↦ (den φ - b₁ * φ) / φ ^ 3) (𝓝[>] 0) (𝓝 b₃) := by
    have h1 := (htanθ_cube.sub ((htanφ_div.pow 2 |>.mul htanθ_div).const_mul (t ^ 2))).add
      (htanφ_cube.const_mul (2 * t))
    rw [show θ₃ - t ^ 2 * (1 ^ 2 * θ₁) + 2 * t * (1 / 3 : ℝ) = b₃ by dsimp only [b₃]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    dsimp only [den, b₁]; field_simp [hφ.ne']; ring
  have hden_div : Tendsto (fun φ : ℝ ↦ den φ / φ) (𝓝[>] 0) (𝓝 b₁) := by
    have h1 : Tendsto (fun φ : ℝ ↦
        (1 - t ^ 2 * Real.tan φ ^ 2) * (Real.tan (mobiusTheta N ζ φ) / φ) +
          2 * t * (Real.tan φ / φ))
        (𝓝[>] 0) (𝓝 ((1 - t ^ 2 * (0 : ℝ) ^ 2) * θ₁ + 2 * t * 1)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (htanφ.pow 2))).mul htanθ_div).add
        (tendsto_const_nhds.mul htanφ_div)
    rw [show (1 - t ^ 2 * (0 : ℝ) ^ 2) * θ₁ + 2 * t * 1 = b₁ by dsimp only [b₁]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    dsimp only [den]; field_simp [hφ.ne']
  have h_quot : Tendsto (fun φ : ℝ ↦
      (b₁ * ((num φ - a₁ * φ) / φ ^ 3) - a₁ * ((den φ - b₁ * φ) / φ ^ 3)) / (b₁ * (den φ / φ)))
      (𝓝[>] 0) (𝓝 (tanSqZeroSecondCoeff N ζ)) := by
    have hcoeff_eq : (b₁ * a₃ - a₁ * b₃) / (b₁ * b₁) = tanSqZeroSecondCoeff N ζ := by
      rw [tanSqZeroSecondCoeff_def]
      change _ = 2 / (3 * (N : ℝ) * ((N : ℝ) * t - 2 * c) ^ 2) *
        (6 * (N : ℝ) * c ^ 2 - 6 * (N : ℝ) ^ 2 * c * t - 16 * c ^ 3 * t +
          4 * (N : ℝ) ^ 2 * c ^ 3 * t + 6 * (N : ℝ) ^ 2 * c * t ^ 3 +
          16 * c ^ 3 * t ^ 3 - 4 * (N : ℝ) ^ 2 * c ^ 3 * t ^ 3 -
          6 * (N : ℝ) * c ^ 2 * t ^ 4)
      rw [hb₁_eq]
      dsimp only [a₁, a₃, b₃, θ₁, θ₃]
      field_simp [hNne, hden]; ring
    have hq := ((hnum_cube.const_mul b₁).sub (hden_cube.const_mul a₁)).div
      (hden_div.const_mul b₁) (mul_ne_zero hb1_ne hb1_ne)
    rw [hcoeff_eq] at hq
    exact hq
  refine h_quot.congr' ?_
  filter_upwards [eventually_small_pos_domain hζ, hden_div.eventually_ne hb1_ne] with φ hφ hdenφ
  have hden_raw_ne : den φ ≠ 0 := fun h0 ↦ hdenφ (by rw [h0, zero_div])
  rw [tanSqX_zero_re_eq_tanSqRealZero hN hζ hφ.2.1 hφ.2.2, ← hlim_eq, tanSqRealZero_def]
  change _ = (num φ / den φ - a₁ / b₁) / φ ^ 2
  field_simp [hφ.1.ne', hden_raw_ne, hb1_ne]; ring

/-! ## Limiting Value of the Counting Function $W(\phi)$ as $\phi \to 0^+$ -/

/-- Positive center $x(\phi) = \arctan\sqrt{\mathrm{Re}\,\tan^2 x(\phi)}$ associated with the
real $n = 0$ solution branch. -/
noncomputable def countingCenter (N : ℕ) (ζ φ : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (tanSqX N 0 φ ζ).re)

/-- Definitional expansion of `countingCenter`. -/
lemma countingCenter_def (N : ℕ) (ζ φ : ℝ) :
    countingCenter N ζ φ = Real.arctan (Real.sqrt (tanSqX N 0 φ ζ).re) := by
  rfl

/-- As $\phi \to 0^+$ in the unstable regime ($N \ge 2$, $\zeta > 0$), the scaled counting
function $N W(\phi)$ converges to the critical threshold `critThreshold N ζ`. -/
theorem tendsto_countingW_zero {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    Tendsto (fun φ : ℝ ↦ (N : ℝ) * countingW N (countingCenter N ζ φ) (2 * φ / ζ) ζ)
      (𝓝[>] 0) (𝓝 (critThreshold N ζ)) := by
  have hden : (N : ℝ) * Real.tanh (ζ / 2) - 2 * (Real.tanh ζ)⁻¹ ≠ 0 :=
    (tanSqZeroLimit_den_neg hN hζ hu).ne
  have htanSq_tend : Tendsto (fun φ : ℝ ↦ (tanSqX N 0 φ ζ).re) (𝓝[>] 0)
      (𝓝 (tanSqZeroCrit N ζ)) := by
    rw [← tanSqZeroLimit_eq_tanSqZeroCrit hN hζ hu]
    exact tendsto_tanSqX_zero_nhdsGT (by omega) hζ hden
  set x₀ := Real.arctan (Real.sqrt (tanSqZeroCrit N ζ))
  have hx₀_tend : Tendsto (fun φ : ℝ ↦ countingCenter N ζ φ) (𝓝[>] 0) (𝓝 x₀) :=
    ((Real.continuous_arctan.comp Real.continuous_sqrt).continuousAt.tendsto.comp
      htanSq_tend).congr fun _ ↦ rfl
  have hcos_x₀ : Real.cos x₀ ≠ 0 := by
    have hx₀_pos : 0 < x₀ := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (tanSqZeroCrit_pos hN hζ hu))
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], Real.arctan_lt_pi_div_two _⟩).ne'
  have ht : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  have htan_x₀ : Real.tan x₀ / Real.tanh (ζ / 2) =
      Real.sqrt (((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
        (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2)) := by
    dsimp only [x₀]
    rw [Real.tan_arctan, tanSqZeroCrit_def, mul_div_assoc, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq ht.le, mul_div_cancel_left₀ _ ht.ne']
  have hsub_tend : Tendsto (fun φ : ℝ ↦
      Real.arctan (Real.tan (countingCenter N ζ φ - φ) / Real.tanh (ζ / 2)))
      (𝓝[>] 0) (𝓝 (Real.arctan (Real.tan x₀ / Real.tanh (ζ / 2)))) :=
    Real.continuous_arctan.continuousAt.tendsto.comp
      (((Real.continuousAt_tan.mpr hcos_x₀).tendsto.comp
        (by simpa using hx₀_tend.sub (tendsto_id.mono_left nhdsWithin_le_nhds))).div_const _)
  have hadd_tend : Tendsto (fun φ : ℝ ↦
      Real.arctan (Real.tan (countingCenter N ζ φ + φ) / Real.tanh (ζ / 2)))
      (𝓝[>] 0) (𝓝 (Real.arctan (Real.tan x₀ / Real.tanh (ζ / 2)))) :=
    Real.continuous_arctan.continuousAt.tendsto.comp
      (((Real.continuousAt_tan.mpr hcos_x₀).tendsto.comp
        (by simpa using hx₀_tend.add (tendsto_id.mono_left nhdsWithin_le_nhds))).div_const _)
  have hW_lim : Tendsto (fun φ : ℝ ↦ (N : ℝ) / (2 * Real.pi) *
      (Real.arctan (Real.tan (countingCenter N ζ φ - φ) / Real.tanh (ζ / 2)) +
        Real.arctan (Real.tan (countingCenter N ζ φ + φ) / Real.tanh (ζ / 2))))
      (𝓝[>] 0) (𝓝 (critThreshold N ζ)) := by
    have hmul := (hsub_tend.add hadd_tend).const_mul ((N : ℝ) / (2 * Real.pi))
    have hEq : (N : ℝ) / (2 * Real.pi) *
        (Real.arctan (Real.tan x₀ / Real.tanh (ζ / 2)) +
          Real.arctan (Real.tan x₀ / Real.tanh (ζ / 2))) = critThreshold N ζ := by
      rw [htan_x₀, critThreshold_def]; field_simp [Real.pi_ne_zero]; ring
    rwa [hEq] at hmul
  refine hW_lim.congr' ?_
  filter_upwards [eventually_small_pos_domain hζ] with φ hφ
  have hγζ : (2 * φ / ζ) * ζ = 2 * φ := div_mul_cancel₀ _ hζ.ne'
  have hγζ_half : (2 * φ / ζ) * ζ / 2 = φ := by rw [hγζ]; ring
  have hg : gaussFloor (-((2 * φ / ζ) * ζ)) = 0 := by
    rw [hγζ]
    exact gaussFloor_eq_zero (by linarith [hφ.2.1.2]) (by linarith [hφ.1, Real.pi_pos])
  rw [countingW_def, hγζ_half, hg]
  simp only [Int.cast_zero, mul_zero, sub_zero]
  ring

/-! ## Equivalence of Section 7 and Section 2 Collapse / Extra Two-String Criteria -/

/-- Hyperbolic tangent collapse threshold for index $m$:
$\frac{1 - (N - 1)\tan^2((1 + 2m)\pi / (2N))}{(N - 1) - \tan^2((1 + 2m)\pi / (2N))}$. -/
noncomputable def collapseThreshold (N m : ℕ) : ℝ :=
  (1 - ((N : ℝ) - 1) * Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2) /
    (((N : ℝ) - 1) - Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2)

/-- Definitional expansion of `collapseThreshold`. -/
lemma collapseThreshold_def (N m : ℕ) :
    collapseThreshold N m =
      (1 - ((N : ℝ) - 1) * Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2) /
        (((N : ℝ) - 1) - Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2) := by
  rfl

/-- Hyperbolic tangent threshold for the emergence of extra two-string solutions ($m = 0$). -/
noncomputable def extraTwoStringThreshold (N : ℕ) : ℝ :=
  collapseThreshold N 0

/-- Definitional expansion of `extraTwoStringThreshold`. -/
lemma extraTwoStringThreshold_def (N : ℕ) :
    extraTwoStringThreshold N =
      (1 - ((N : ℝ) - 1) * Real.tan (Real.pi / (2 * (N : ℝ))) ^ 2) /
        (((N : ℝ) - 1) - Real.tan (Real.pi / (2 * (N : ℝ))) ^ 2) := by
  simp [extraTwoStringThreshold, collapseThreshold_def]

/-- For $N \ge 3$, $\tan^2(\pi / (2N)) < N - 1$ holds automatically. -/
lemma extraTwoString_tan_sq_lt {N : ℕ} (hN : 3 ≤ N) :
    Real.tan (Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  have hle : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 6 := by gcongr; linarith
  have hlt_pi2 : Real.pi / (2 * (N : ℝ)) < Real.pi / 2 := by linarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan (Real.pi / (2 * (N : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt_pi2
  have htan_le : Real.tan (Real.pi / (2 * (N : ℝ))) ≤ Real.tan (Real.pi / 6) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], hlt_pi2⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
  rw [Real.tan_pi_div_six] at htan_le
  have hsq : Real.tan (Real.pi / (2 * (N : ℝ))) ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 :=
    sq_le_sq' (by linarith) htan_le
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith

/-- For $N \ge 6$ and $m = 1$, $\tan^2(3\pi / (2N)) < N - 1$ holds automatically. -/
lemma collapse_one_tan_sq_lt {N : ℕ} (hN : 6 ≤ N) :
    Real.tan ((1 + 2 * (1 : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1 := by
  have hN6 : (6 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpos : 0 < (1 + 2 * (1 : ℝ)) * Real.pi / (2 * (N : ℝ)) := by positivity
  have hle : (1 + 2 * (1 : ℝ)) * Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  have hlt_pi2 : (1 + 2 * (1 : ℝ)) * Real.pi / (2 * (N : ℝ)) < Real.pi / 2 := by
    linarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan ((1 + 2 * (1 : ℝ)) * Real.pi / (2 * (N : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt_pi2
  have htan_le : Real.tan ((1 + 2 * (1 : ℝ)) * Real.pi / (2 * (N : ℝ))) ≤ Real.tan (Real.pi / 4) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], hlt_pi2⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
  rw [Real.tan_pi_div_four] at htan_le
  have hsq : Real.tan ((1 + 2 * (1 : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith) htan_le
  linarith

private lemma critThreshold_compare_aux {N m : ℕ} (hN : 2 ≤ N) (hmN : 1 + 2 * m < N)
    {ζ : ℝ} (hζ : 0 < ζ) (hu : IsUnstableRegime N ζ)
    (htan_lt : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1) :
    let θ := (1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))
    let u := Real.tan θ ^ 2
    let s := Real.tanh (ζ / 2) ^ 2
    let R := ((N : ℝ) - (1 + s)) / (1 - ((N : ℝ) - 1) * s)
    (0 < Real.tan θ ∧ 0 < u ∧ 0 < R ∧ 0 < 1 - ((N : ℝ) - 1) * s ∧ 0 < (N : ℝ) - 1 - u) ∧
      (Real.pi / 2 - θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        Real.arctan (Real.sqrt R) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      ((N : ℝ) / Real.pi * Real.arctan (Real.sqrt R) = critThreshold N ζ ∧
        (N : ℝ) / Real.pi * (Real.pi / 2 - θ) = ((N : ℝ) - (1 + 2 * (m : ℝ))) / 2 ∧
        Real.tan (Real.pi / 2 - θ) = (Real.tan θ)⁻¹) := by
  intro θ u s R
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmN' : 1 + 2 * (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have htanθ_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  refine ⟨⟨htanθ_pos, sq_pos_of_pos htanθ_pos, critThreshold_radicand_pos hN hζ hu,
      one_sub_mul_tanh_sq_pos hN hu, sub_pos.mpr htan_lt⟩,
    ⟨⟨by linarith [Real.pi_pos], by linarith⟩,
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩⟩,
    ⟨(critThreshold_def N ζ).symm, ?_, Real.tan_pi_div_two_sub θ⟩⟩
  dsimp only [θ]; field_simp [hNpos.ne', Real.pi_ne_zero]

private lemma critThreshold_gt_iff_collapseThreshold_lt {N m : ℕ} (hN : 2 ≤ N)
    (hmN : 1 + 2 * m < N) {ζ : ℝ} (hζ : 0 < ζ) (hu : IsUnstableRegime N ζ)
    (htan_lt : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1) :
    ((N : ℝ) - (1 + 2 * (m : ℝ))) / 2 < critThreshold N ζ ↔
      collapseThreshold N m < Real.tanh (ζ / 2) ^ 2 := by
  rcases critThreshold_compare_aux hN hmN hζ hu htan_lt with
    ⟨⟨htanθ_pos, hu_pos, _, hsub_s, hsub_u⟩, ⟨hpi2_mem, harc_mem⟩, ⟨hc_eq, hα_eq, hcot⟩⟩
  set θ := (1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))
  set u := Real.tan θ ^ 2
  set s := Real.tanh (ζ / 2) ^ 2
  set R := ((N : ℝ) - (1 + s)) / (1 - ((N : ℝ) - 1) * s)
  have hNpi : 0 < (N : ℝ) / Real.pi := div_pos (by positivity) Real.pi_pos
  have h1 : ((N : ℝ) - (1 + 2 * (m : ℝ))) / 2 < critThreshold N ζ ↔
      Real.pi / 2 - θ < Real.arctan (Real.sqrt R) := by
    rw [← hα_eq, ← hc_eq, mul_lt_mul_iff_right₀ hNpi]
  have h2 : Real.pi / 2 - θ < Real.arctan (Real.sqrt R) ↔ (Real.tan θ)⁻¹ < Real.sqrt R := by
    rw [← Real.strictMonoOn_tan.lt_iff_lt hpi2_mem harc_mem, Real.tan_arctan, hcot]
  have h3 : (Real.tan θ)⁻¹ < Real.sqrt R ↔ u⁻¹ < R := by
    rw [← Real.sqrt_sq (inv_pos.mpr htanθ_pos).le, Real.sqrt_lt_sqrt_iff (sq_nonneg _), inv_pow]
  have h4 : u⁻¹ < R ↔ collapseThreshold N m < s := by
    dsimp only [R, collapseThreshold]
    change u⁻¹ < ((N : ℝ) - (1 + s)) / (1 - ((N : ℝ) - 1) * s) ↔
      (1 - ((N : ℝ) - 1) * u) / ((N : ℝ) - 1 - u) < s
    rw [inv_eq_one_div, div_lt_div_iff₀ hu_pos hsub_s, div_lt_iff₀ hsub_u]
    constructor <;> intro h <;> nlinarith
  exact h1.trans (h2.trans (h3.trans h4))

private lemma critThreshold_lt_iff_lt_collapseThreshold {N m : ℕ} (hN : 2 ≤ N)
    (hmN : 1 + 2 * m < N) {ζ : ℝ} (hζ : 0 < ζ) (hu : IsUnstableRegime N ζ)
    (htan_lt : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1) :
    critThreshold N ζ < ((N : ℝ) - (1 + 2 * (m : ℝ))) / 2 ↔
      Real.tanh (ζ / 2) ^ 2 < collapseThreshold N m := by
  rcases critThreshold_compare_aux hN hmN hζ hu htan_lt with
    ⟨⟨htanθ_pos, hu_pos, hR_pos, hsub_s, hsub_u⟩, ⟨hpi2_mem, harc_mem⟩, ⟨hc_eq, hα_eq, hcot⟩⟩
  set θ := (1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))
  set u := Real.tan θ ^ 2
  set s := Real.tanh (ζ / 2) ^ 2
  set R := ((N : ℝ) - (1 + s)) / (1 - ((N : ℝ) - 1) * s)
  have hNpi : 0 < (N : ℝ) / Real.pi := div_pos (by positivity) Real.pi_pos
  have h1 : critThreshold N ζ < ((N : ℝ) - (1 + 2 * (m : ℝ))) / 2 ↔
      Real.arctan (Real.sqrt R) < Real.pi / 2 - θ := by
    rw [← hα_eq, ← hc_eq, mul_lt_mul_iff_right₀ hNpi]
  have h2 : Real.arctan (Real.sqrt R) < Real.pi / 2 - θ ↔ Real.sqrt R < (Real.tan θ)⁻¹ := by
    rw [← Real.strictMonoOn_tan.lt_iff_lt harc_mem hpi2_mem, Real.tan_arctan, hcot]
  have h3 : Real.sqrt R < (Real.tan θ)⁻¹ ↔ R < u⁻¹ := by
    rw [← Real.sqrt_sq (inv_pos.mpr htanθ_pos).le, Real.sqrt_lt_sqrt_iff hR_pos.le, inv_pow]
  have h4 : R < u⁻¹ ↔ s < collapseThreshold N m := by
    dsimp only [R, collapseThreshold]
    change ((N : ℝ) - (1 + s)) / (1 - ((N : ℝ) - 1) * s) < u⁻¹ ↔
      s < (1 - ((N : ℝ) - 1) * u) / ((N : ℝ) - 1 - u)
    rw [inv_eq_one_div, div_lt_div_iff₀ hsub_s hu_pos, lt_div_iff₀ hsub_u]
    constructor <;> intro h <;> nlinarith
  exact h1.trans (h2.trans (h3.trans h4))

/-- Equivalence between the counting-function condition for an extra two-string
solution and the hyperbolic tangent inequality ($m = 0$). -/
theorem extraTwoString_iff_section2 {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    ((N : ℝ) - 1) / 2 < critThreshold N ζ ↔ extraTwoStringThreshold N < Real.tanh (ζ / 2) ^ 2 := by
  have h := critThreshold_gt_iff_collapseThreshold_lt (N := N) (m := 0) (by omega) (by omega) hζ hu
    (by simpa using extraTwoString_tan_sq_lt hN)
  simpa [extraTwoStringThreshold] using h

/-- Equivalence between the counting-function upper bound for the collapse of $m$ two-string
solutions and the hyperbolic tangent inequality. -/
theorem collapse_upper_iff_section2 {N m : ℕ} (hmN : 3 + 2 * m ≤ N) {ζ : ℝ}
    (hζ : 0 < ζ) (hu : IsUnstableRegime N ζ)
    (htan_lt : Real.tan ((1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 < (N : ℝ) - 1) :
    critThreshold N ζ < ((N : ℝ) - (1 + 2 * (m : ℝ))) / 2 ↔
      Real.tanh (ζ / 2) ^ 2 < collapseThreshold N m :=
  critThreshold_lt_iff_lt_collapseThreshold (by omega) (by omega) hζ hu htan_lt

/-- Equivalence between the two-sided counting-function condition for the collapse of $m$
two-string solutions and the two-sided hyperbolic tangent interval. -/
theorem m_collapse_iff_section2 {N m : ℕ} (hmN : 4 + 2 * m ≤ N) {ζ : ℝ}
    (hζ : 0 < ζ) (hu : IsUnstableRegime N ζ)
    (htan_lt : Real.tan ((1 + 2 * ((m + 1 : ℕ) : ℝ)) * Real.pi / (2 * (N : ℝ))) ^ 2 <
      (N : ℝ) - 1) :
    ((N : ℝ) - (3 + 2 * (m : ℝ))) / 2 < critThreshold N ζ ∧
        critThreshold N ζ < ((N : ℝ) - (1 + 2 * (m : ℝ))) / 2 ↔
      collapseThreshold N (m + 1) < Real.tanh (ζ / 2) ^ 2 ∧
        Real.tanh (ζ / 2) ^ 2 < collapseThreshold N m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ₁ := (1 + 2 * (m : ℝ)) * Real.pi / (2 * (N : ℝ))
  set θ₂ := (1 + 2 * ((m + 1 : ℕ) : ℝ)) * Real.pi / (2 * (N : ℝ))
  have hθ₁_pos : 0 < θ₁ := by positivity
  have hθ₁_lt : θ₁ < θ₂ := by dsimp only [θ₁, θ₂]; gcongr; linarith
  have hθ₂_lt : θ₂ < Real.pi / 2 := by
    have hle : 1 + 2 * ((m + 1 : ℕ) : ℝ) < (N : ℝ) := by
      have : 1 + 2 * (m + 1) < N := by omega
      exact_mod_cast this
    dsimp only [θ₂]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have htan₁_pos : 0 < Real.tan θ₁ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ₁_pos (hθ₁_lt.trans hθ₂_lt)
  have htan₁_lt_tan₂ : Real.tan θ₁ < Real.tan θ₂ :=
    Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], hθ₁_lt.trans hθ₂_lt⟩
      ⟨by linarith [Real.pi_pos], hθ₂_lt⟩ hθ₁_lt
  have htan_m_lt : Real.tan θ₁ ^ 2 < (N : ℝ) - 1 := by
    have hsq : Real.tan θ₁ ^ 2 < Real.tan θ₂ ^ 2 := by nlinarith
    linarith
  have hlo := critThreshold_gt_iff_collapseThreshold_lt (N := N) (m := m + 1)
    (by omega) (by omega) hζ hu htan_lt
  have hhi := collapse_upper_iff_section2 (by omega) hζ hu htan_m_lt
  have hcast : ((N : ℝ) - (1 + 2 * ((m + 1 : ℕ) : ℝ))) / 2 =
      ((N : ℝ) - (3 + 2 * (m : ℝ))) / 2 := by
    push_cast; ring
  rw [hcast] at hlo
  exact and_congr hlo hhi

/-- Throughout the stable regime for $N \ge 3$, the extra two-string hyperbolic tangent
threshold inequality holds automatically. -/
theorem extraTwoString_of_isStableRegime {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ}
    (hs : IsStableRegime N ζ) :
    extraTwoStringThreshold N < Real.tanh (ζ / 2) ^ 2 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
  have hpos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  have hlt : Real.pi / (2 * (N : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hu_pos : 0 < Real.tan (Real.pi / (2 * (N : ℝ))) ^ 2 :=
    sq_pos_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt)
  have hsub : 0 < (N : ℝ) - 1 - Real.tan (Real.pi / (2 * (N : ℝ))) ^ 2 :=
    sub_pos.mpr (extraTwoString_tan_sq_lt hN)
  have hlt_stable : extraTwoStringThreshold N < 1 / ((N : ℝ) - 1) := by
    rw [extraTwoStringThreshold_def, div_lt_div_iff₀ hsub hN1_pos]
    set u := Real.tan (Real.pi / (2 * (N : ℝ))) ^ 2
    have hsq : 1 < ((N : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith
  rw [isStableRegime_iff] at hs
  linarith

end Papers.arxiv_2409_05362
