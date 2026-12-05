module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, "Complex fractal trainability
   boundary can arise from trivial non-convexity", arXiv:2406.13971 (v1),
   https://arxiv.org/abs/2406.13971v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2406_13971.Dynamics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Second-Order Calculus and Convexity Transition

Second-order derivatives and convexity characterization for the additive and multiplicative
cosine-perturbed quadratic loss functions in Yizhou Liu,
*Complex fractal trainability boundary can arise from trivial non-convexity*
(`arXiv:2406.13971v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_13971.hasDerivAt_deriv_additiveLoss`, `deriv2_additiveLoss`,
  `differentiable_deriv_additiveLoss`: second derivative of `additiveLoss`.
- `Papers.arxiv_2406_13971.hasDerivAt_deriv_multiplicativeLoss`, `deriv2_multiplicativeLoss`,
  `differentiable_deriv_multiplicativeLoss`: second derivative of `multiplicativeLoss`.
- `Papers.arxiv_2406_13971.convexOn_additiveLoss_iff`, `strictConvexOn_additiveLoss_of_lt`,
  `critical_additiveRoughness_iff`: sharp convexity threshold `θ₊ = 1 / (2 * π²)` for
  `additiveLoss`.
- `Papers.arxiv_2406_13971.not_convexOn_multiplicativeLoss`,
  `strictConvexOn_multiplicativeLoss_on_Icc`, `deriv2_multiplicativeLoss_neg_of_threshold`:
  global non-convexity versus bounded-region convexity on `[-√f_max, √f_max]` for
  `multiplicativeLoss`.

## Source correspondence

- Roughness threshold `θ₊ = 1 / (2 * π²)` (`main.tex:108-111`, Fig. 3a):
  `deriv2_additiveLoss_ge`, `deriv2_additiveLoss_zero`, `convexOn_additiveLoss_iff`,
  `strictConvexOn_additiveLoss_of_lt`, `critical_additiveRoughness_iff`.
- Global non-convexity and bounded-horizon convexity of `f_×` (`main.tex:125, 326-339`,
  Eqs. S1–S3, Fig. SIartifact): `deriv2_multiplicativeLoss`, `not_convexOn_multiplicativeLoss`,
  `deriv2_multiplicativeLoss_pos_on_Icc`, `strictConvexOn_multiplicativeLoss_on_Icc`,
  `deriv2_multiplicativeLoss_neg_of_threshold`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2406_13971

public section

section SecondOrderCalculus

private theorem hasDerivAt_sin_scaled (lam x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t / lam))
      (Real.cos (2 * Real.pi * x / lam) * (2 * Real.pi / lam)) x := by
  have harg : HasDerivAt (fun t ↦ 2 * Real.pi * t / lam) (2 * Real.pi / lam) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id x).const_mul (2 * Real.pi / lam))
  exact (Real.hasDerivAt_cos (2 * Real.pi * x / lam)).comp x harg |> fun _ ↦
    (Real.hasDerivAt_sin (2 * Real.pi * x / lam)).comp x harg

private theorem hasDerivAt_cos_scaled' (lam x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (2 * Real.pi * t / lam))
      (-Real.sin (2 * Real.pi * x / lam) * (2 * Real.pi / lam)) x := by
  have harg : HasDerivAt (fun t ↦ 2 * Real.pi * t / lam) (2 * Real.pi / lam) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id x).const_mul (2 * Real.pi / lam))
  exact (Real.hasDerivAt_cos (2 * Real.pi * x / lam)).comp x harg

/-- Second derivative of `additiveLoss ε lam` at `x`. -/
theorem hasDerivAt_deriv_additiveLoss (ε lam x : ℝ) :
    HasDerivAt (deriv (additiveLoss ε lam))
      (2 - ε * (2 * Real.pi / lam) ^ 2 * Real.cos (2 * Real.pi * x / lam)) x := by
  have hfn : deriv (additiveLoss ε lam) =
      fun t ↦ 2 * t - 2 * Real.pi * ε / lam * Real.sin (2 * Real.pi * t / lam) :=
    funext (deriv_additiveLoss ε lam)
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 := (hasDerivAt_sin_scaled lam x).const_mul (2 * Real.pi * ε / lam)
  convert h1.sub h2 using 1
  ring

/-- Formula for the second derivative `deriv (deriv (additiveLoss ε lam)) x`. -/
theorem deriv2_additiveLoss (ε lam x : ℝ) :
    deriv (deriv (additiveLoss ε lam)) x =
      2 - ε * (2 * Real.pi / lam) ^ 2 * Real.cos (2 * Real.pi * x / lam) :=
  (hasDerivAt_deriv_additiveLoss ε lam x).deriv

/-- The first derivative of `additiveLoss ε lam` is everywhere differentiable. -/
theorem differentiable_deriv_additiveLoss (ε lam : ℝ) :
    Differentiable ℝ (deriv (additiveLoss ε lam)) :=
  fun x ↦ (hasDerivAt_deriv_additiveLoss ε lam x).differentiableAt

/-- Second derivative of `multiplicativeLoss ε lam` at `x` (Equation S1). -/
theorem hasDerivAt_deriv_multiplicativeLoss (ε lam x : ℝ) :
    HasDerivAt (deriv (multiplicativeLoss ε lam))
      (2 + 2 * ε * Real.cos (2 * Real.pi * x / lam) -
        4 * ε * (2 * Real.pi * x / lam) * Real.sin (2 * Real.pi * x / lam) -
        ε * (2 * Real.pi * x / lam) ^ 2 * Real.cos (2 * Real.pi * x / lam)) x := by
  have hfn : deriv (multiplicativeLoss ε lam) =
      fun t ↦ 2 * t * (1 + ε * Real.cos (2 * Real.pi * t / lam)) -
        2 * Real.pi * ε * t ^ 2 / lam * Real.sin (2 * Real.pi * t / lam) :=
    funext (deriv_multiplicativeLoss ε lam)
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hfac := ((hasDerivAt_cos_scaled' lam x).const_mul ε).const_add 1
  have hsq : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * ε * t ^ 2 / lam)
      (2 * Real.pi * ε * (2 * x) / lam) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      convert hasDerivAt_quadLoss x using 1
      exact quadLoss_def
    convert (hp.const_mul (2 * Real.pi * ε)).div_const lam using 1
  have hsin := hasDerivAt_sin_scaled lam x
  convert (hlin.mul hfac).sub (hsq.mul hsin) using 1
  ring

/-- Formula for the second derivative `deriv (deriv (multiplicativeLoss ε lam)) x`
(Equation S1). -/
theorem deriv2_multiplicativeLoss (ε lam x : ℝ) :
    deriv (deriv (multiplicativeLoss ε lam)) x =
      2 + 2 * ε * Real.cos (2 * Real.pi * x / lam) -
        4 * ε * (2 * Real.pi * x / lam) * Real.sin (2 * Real.pi * x / lam) -
        ε * (2 * Real.pi * x / lam) ^ 2 * Real.cos (2 * Real.pi * x / lam) :=
  (hasDerivAt_deriv_multiplicativeLoss ε lam x).deriv

/-- The first derivative of `multiplicativeLoss ε lam` is everywhere differentiable. -/
theorem differentiable_deriv_multiplicativeLoss (ε lam : ℝ) :
    Differentiable ℝ (deriv (multiplicativeLoss ε lam)) :=
  fun x ↦ (hasDerivAt_deriv_multiplicativeLoss ε lam x).differentiableAt

end SecondOrderCalculus

section AdditiveConvexityTransition

private theorem cos_le_one_sub_sq_div_two_add_pow_four {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h1 : 0 ≤ u / 2 - (u / 2) ^ 3 / 6 := by nlinarith [sq_nonneg u]
  have h2 : u / 2 - (u / 2) ^ 3 / 6 ≤ Real.sin (u / 2) :=
    Real.sin_ge_sub_cube (by positivity)
  have hsq : (u / 2 - (u / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (u / 2) ^ 2 :=
    pow_le_pow_left₀ h1 h2 2
  have hhalf : Real.sin (u / 2) ^ 2 = 2⁻¹ - Real.cos u / 2 := by
    simpa [mul_div_cancel₀ u two_ne_zero] using Real.sin_sq_eq_half_sub (u / 2)
  rw [hhalf] at hsq
  nlinarith [sq_nonneg (u ^ 3)]

/-- Global lower bound on the second derivative of `additiveLoss` in terms of `θ₊ = ε / λ²`. -/
theorem deriv2_additiveLoss_ge {ε lam : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    2 * (1 - 2 * Real.pi ^ 2 * additiveRoughness ε lam) ≤
      deriv (deriv (additiveLoss ε lam)) x := by
  rw [deriv2_additiveLoss, additiveRoughness_apply]
  have hcoeff : 0 ≤ ε * (2 * Real.pi / lam) ^ 2 := mul_nonneg hε (sq_nonneg _)
  have hcos : ε * (2 * Real.pi / lam) ^ 2 * Real.cos (2 * Real.pi * x / lam) ≤
      ε * (2 * Real.pi / lam) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one _) hcoeff
  have hid : ε * (2 * Real.pi / lam) ^ 2 * 1 = 4 * Real.pi ^ 2 * (ε / lam ^ 2) := by
    ring
  linarith

/-- At `x = 0`, the second derivative of `additiveLoss` equals `2 * (1 - 2 * π² * θ₊)`. -/
theorem deriv2_additiveLoss_zero (ε lam : ℝ) :
    deriv (deriv (additiveLoss ε lam)) 0 =
      2 * (1 - 2 * Real.pi ^ 2 * additiveRoughness ε lam) := by
  rw [deriv2_additiveLoss, additiveRoughness_apply]
  simp
  ring

/-- For `0 ≤ ε`, `additiveLoss ε lam` is globally convex when `θ₊ ≤ 1 / (2 * π²)`. -/
theorem convexOn_additiveLoss_of_le {ε lam : ℝ} (hε : 0 ≤ ε)
    (hθ : additiveRoughness ε lam ≤ 1 / (2 * Real.pi ^ 2)) :
    ConvexOn ℝ Set.univ (additiveLoss ε lam) := by
  refine convexOn_of_deriv2_nonneg' convex_univ
    (differentiable_additiveLoss ε lam).differentiableOn
    (differentiable_deriv_additiveLoss ε lam).differentiableOn ?_
  intro x _
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  have hnonneg : 0 ≤ 2 * (1 - 2 * Real.pi ^ 2 * additiveRoughness ε lam) := by
    have hmul : 2 * Real.pi ^ 2 * additiveRoughness ε lam ≤ 1 :=
      (le_div_iff₀' hpi).mp hθ
    linarith
  exact hnonneg.trans (deriv2_additiveLoss_ge hε x)

/-- For `0 ≤ ε`, `additiveLoss ε lam` is strictly convex when `θ₊ < 1 / (2 * π²)`. -/
theorem strictConvexOn_additiveLoss_of_lt {ε lam : ℝ} (hε : 0 ≤ ε)
    (hθ : additiveRoughness ε lam < 1 / (2 * Real.pi ^ 2)) :
    StrictConvexOn ℝ Set.univ (additiveLoss ε lam) := by
  refine strictConvexOn_of_deriv2_pos' convex_univ
    (differentiable_additiveLoss ε lam).continuous.continuousOn ?_
  intro x _
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  have hpos : 0 < 2 * (1 - 2 * Real.pi ^ 2 * additiveRoughness ε lam) := by
    have hmul : 2 * Real.pi ^ 2 * additiveRoughness ε lam < 1 :=
      (lt_div_iff₀' hpi).mp hθ
    linarith
  exact hpos.trans_le (deriv2_additiveLoss_ge hε x)

/-- For `0 ≤ ε` and `lam ≠ 0`, `additiveLoss ε lam` is non-convex whenever `1 / (2 * π²) < θ₊`. -/
theorem not_convexOn_additiveLoss_of_gt {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : lam ≠ 0)
    (hθ : 1 / (2 * Real.pi ^ 2) < additiveRoughness ε lam) :
    ¬ConvexOn ℝ Set.univ (additiveLoss ε lam) := by
  intro hconv
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  have hM : 1 < 2 * Real.pi ^ 2 * additiveRoughness ε lam := (div_lt_iff₀' hpi).mp hθ
  set M : ℝ := 2 * Real.pi ^ 2 * additiveRoughness ε lam
  set δ : ℝ := M - 1
  have hδ : 0 < δ := sub_pos.mpr hM
  have hMpos : 0 < M := zero_lt_one.trans hM
  set u : ℝ := min 1 (δ / M)
  have hu0 : 0 < u := lt_min zero_lt_one (div_pos hδ hMpos)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u ≤ 2 := hu1.trans one_le_two
  have huδ : M * u ^ 2 ≤ δ := by
    have hsq : u ^ 2 ≤ u := by nlinarith
    have hle : u ≤ δ / M := min_le_right _ _
    have hmul : M * u ≤ δ := (le_div_iff₀' hMpos).mp hle
    nlinarith
  set x : ℝ := u * lam / (2 * Real.pi)
  have harg : 2 * Real.pi * x / lam = u := by
    simp only [x]
    field_simp [hlam, Real.pi_ne_zero]
  have hargNeg : 2 * Real.pi * (-x) / lam = -u := by
    rw [mul_neg, neg_div, harg]
  have hmid := hconv.2 (Set.mem_univ (-x)) (Set.mem_univ x)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hcomb : (1 / 2 : ℝ) • (-x) + (1 / 2 : ℝ) • x = 0 := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  rw [hcomb, smul_eq_mul, smul_eq_mul, additiveLoss_apply, additiveLoss_apply,
    additiveLoss_apply, harg, hargNeg, Real.cos_neg] at hmid
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.cos_zero, mul_one, zero_add, neg_sq] at hmid
  have hcos := cos_le_one_sub_sq_div_two_add_pow_four hu0.le hu2
  have hcosMul : ε * Real.cos u ≤ ε * (1 - u ^ 2 / 2 + u ^ 4 / 24) :=
    mul_le_mul_of_nonneg_left hcos hε
  have hx2 : x ^ 2 = lam ^ 2 / (4 * Real.pi ^ 2) * u ^ 2 := by
    simp only [x]
    field_simp [Real.pi_ne_zero]
    ring
  have hMdef : ε = lam ^ 2 / (2 * Real.pi ^ 2) * M := by
    simp only [M, additiveRoughness_apply]
    field_simp [hlam, Real.pi_ne_zero]
  have hneg : x ^ 2 + ε * (1 - u ^ 2 / 2 + u ^ 4 / 24) < ε := by
    rw [hx2, hMdef]
    have hfac : 0 < lam ^ 2 / (4 * Real.pi ^ 2) * u ^ 2 := by positivity
    have hinner : 1 - M + M / 12 * u ^ 2 < 0 := by
      have : M / 12 * u ^ 2 ≤ δ / 12 := by linarith
      dsimp only [δ] at this
      linarith
    have hprod : lam ^ 2 / (4 * Real.pi ^ 2) * u ^ 2 * (1 - M + M / 12 * u ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hfac hinner
    have hexp : lam ^ 2 / (4 * Real.pi ^ 2) * u ^ 2 +
        lam ^ 2 / (2 * Real.pi ^ 2) * M * (1 - u ^ 2 / 2 + u ^ 4 / 24) -
        lam ^ 2 / (2 * Real.pi ^ 2) * M =
        lam ^ 2 / (4 * Real.pi ^ 2) * u ^ 2 * (1 - M + M / 12 * u ^ 2) := by
      ring
    linarith
  linarith

/-- Global convexity criterion for `additiveLoss`: for `0 ≤ ε` and `lam ≠ 0`, `additiveLoss ε lam`
is convex on `ℝ` if and only if `θ₊ ≤ 1 / (2 * π²)`. -/
theorem convexOn_additiveLoss_iff {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : lam ≠ 0) :
    ConvexOn ℝ Set.univ (additiveLoss ε lam) ↔
      additiveRoughness ε lam ≤ 1 / (2 * Real.pi ^ 2) :=
  ⟨fun h ↦ not_lt.mp fun hgt ↦ not_convexOn_additiveLoss_of_gt hε hlam hgt h,
    convexOn_additiveLoss_of_le hε⟩

/-- Critical roughness characterization: for `0 ≤ ε` and `lam ≠ 0`, the second derivative of
`additiveLoss ε lam` is everywhere nonnegative and attains zero if and only if
`θ₊ = 1 / (2 * π²)`. -/
theorem critical_additiveRoughness_iff {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : lam ≠ 0) :
    ((∀ x : ℝ, 0 ≤ deriv (deriv (additiveLoss ε lam)) x) ∧
      ∃ x : ℝ, deriv (deriv (additiveLoss ε lam)) x = 0) ↔
      additiveRoughness ε lam = 1 / (2 * Real.pi ^ 2) := by
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  constructor
  · rintro ⟨hnonneg, x₀, hx₀⟩
    have h0 := hnonneg 0
    rw [deriv2_additiveLoss_zero] at h0
    have hle : additiveRoughness ε lam ≤ 1 / (2 * Real.pi ^ 2) :=
      (le_div_iff₀' hpi).mpr (by linarith)
    refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
    have hmul : 2 * Real.pi ^ 2 * additiveRoughness ε lam < 1 := (lt_div_iff₀' hpi).mp hlt
    have hpos : 0 < deriv (deriv (additiveLoss ε lam)) x₀ := by
      have : 0 < 2 * (1 - 2 * Real.pi ^ 2 * additiveRoughness ε lam) := by linarith
      exact this.trans_le (deriv2_additiveLoss_ge hε x₀)
    linarith
  · intro hθ
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    have heps : 2 * Real.pi ^ 2 * ε = lam ^ 2 := by
      have h1 : ε / lam ^ 2 = 1 / (2 * Real.pi ^ 2) := by
        simpa [additiveRoughness_apply] using hθ
      rw [div_eq_div_iff hlam2 (by positivity)] at h1
      linarith
    have heps_ne : ε ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heps
      exact hlam2 heps.symm
    have hzero : 2 * (1 - 2 * Real.pi ^ 2 * additiveRoughness ε lam) = 0 := by
      rw [additiveRoughness_apply, ← heps]
      field_simp [hlam2, heps_ne]
      simp
    refine ⟨fun x ↦ ?_, 0, ?_⟩
    · rw [← hzero]
      exact deriv2_additiveLoss_ge hε x
    · rw [deriv2_additiveLoss_zero, hzero]

end AdditiveConvexityTransition

section MultiplicativeConvexityAnalysis

/-- For any nonzero `ε` and `lam`, `multiplicativeLoss ε lam` is never globally convex on `ℝ`. -/
theorem not_convexOn_multiplicativeLoss {ε lam : ℝ} (hε : ε ≠ 0) (hlam : lam ≠ 0) :
    ¬ConvexOn ℝ Set.univ (multiplicativeLoss ε lam) := by
  intro hconv
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  rcases lt_or_gt_of_ne hε with hεNeg | hεPos
  · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (-ε))
    set n : ℕ := k + 1
    have hn1 : (1 : ℝ) ≤ n := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hεn : 1 < (-ε) * (n : ℝ) := by
      have hk' : 1 < (-ε) * (k : ℝ) := (div_lt_iff₀' (neg_pos.mpr hεNeg)).mp hk
      simp only [n, Nat.cast_add, Nat.cast_one]
      nlinarith
    set x₁ : ℝ := (n : ℝ) * lam
    set x₂ : ℝ := ((n + 1 : ℕ) : ℝ) * lam
    have hmid := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomb : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = ((n : ℝ) + 1 / 2) * lam := by
      simp only [x₁, x₂, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    have ha₁ : 2 * Real.pi * x₁ / lam = (n : ℝ) * (2 * Real.pi) := by
      simp only [x₁]
      field_simp [hlam]
    have ha₂ : 2 * Real.pi * x₂ / lam = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [x₂]
      field_simp [hlam]
    have haMid : 2 * Real.pi * (((n : ℝ) + 1 / 2) * lam) / lam =
        (n : ℝ) * (2 * Real.pi) + Real.pi := by
      field_simp [hlam]
    rw [hcomb, smul_eq_mul, smul_eq_mul, multiplicativeLoss_apply, multiplicativeLoss_apply,
      multiplicativeLoss_apply, ha₁, ha₂, haMid, Real.cos_nat_mul_two_pi,
      Real.cos_nat_mul_two_pi, Real.cos_nat_mul_two_pi_add_pi] at hmid
    have hsq : 1 < (-ε) * ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have hdiff : 0 < lam ^ 2 * ((-2 * ε) * ((n : ℝ) + 1 / 2) ^ 2 - (1 + ε) / 4) := by
      refine mul_pos hlam2 ?_
      linarith
    have hid : (((n : ℝ) + 1 / 2) * lam) ^ 2 * (1 + ε * -1) -
        ((1 / 2 : ℝ) * (x₁ ^ 2 * (1 + ε * 1)) + (1 / 2 : ℝ) * (x₂ ^ 2 * (1 + ε * 1))) =
        lam ^ 2 * ((-2 * ε) * ((n : ℝ) + 1 / 2) ^ 2 - (1 + ε) / 4) := by
      simp only [x₁, x₂, Nat.cast_add, Nat.cast_one]
      ring
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    set n : ℕ := k + 1
    have hn1 : (1 : ℝ) ≤ n := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hεn : 1 < ε * (n : ℝ) := by
      have hk' : 1 < ε * (k : ℝ) := (div_lt_iff₀' hεPos).mp hk
      simp only [n, Nat.cast_add, Nat.cast_one]
      nlinarith
    set x₁ : ℝ := ((n : ℝ) - 1 / 2) * lam
    set x₂ : ℝ := ((n : ℝ) + 1 / 2) * lam
    have hmid := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomb : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = (n : ℝ) * lam := by
      simp only [x₁, x₂, smul_eq_mul]
      ring
    have ha₁ : 2 * Real.pi * x₁ / lam = (n : ℝ) * (2 * Real.pi) - Real.pi := by
      simp only [x₁]
      field_simp [hlam]
    have ha₂ : 2 * Real.pi * x₂ / lam = (n : ℝ) * (2 * Real.pi) + Real.pi := by
      simp only [x₂]
      field_simp [hlam]
    have haMid : 2 * Real.pi * ((n : ℝ) * lam) / lam = (n : ℝ) * (2 * Real.pi) := by
      field_simp [hlam]
    rw [hcomb, smul_eq_mul, smul_eq_mul, multiplicativeLoss_apply, multiplicativeLoss_apply,
      multiplicativeLoss_apply, ha₁, ha₂, haMid, Real.cos_nat_mul_two_pi_sub_pi,
      Real.cos_nat_mul_two_pi_add_pi, Real.cos_nat_mul_two_pi] at hmid
    have hsq : 1 < ε * (n : ℝ) ^ 2 := by nlinarith
    have hdiff : 0 < lam ^ 2 * (2 * ε * (n : ℝ) ^ 2 - (1 - ε) / 4) := by
      refine mul_pos hlam2 ?_
      linarith
    have hid : ((n : ℝ) * lam) ^ 2 * (1 + ε * 1) -
        ((1 / 2 : ℝ) * (x₁ ^ 2 * (1 + ε * -1)) + (1 / 2 : ℝ) * (x₂ ^ 2 * (1 + ε * -1))) =
        lam ^ 2 * (2 * ε * (n : ℝ) ^ 2 - (1 - ε) / 4) := by
      simp only [x₁, x₂]
      ring
    linarith

/-- On `[-√fMax, √fMax]`, the second derivative of `multiplicativeLoss ε lam` stays strictly
positive whenever `|ε|` is below the bounded-region convexity threshold. -/
theorem deriv2_multiplicativeLoss_pos_on_Icc {ε lam fMax : ℝ} (hlam : 0 < lam) (hfMax : 0 < fMax)
    (hSmall : |ε| * (2 + 4 * (2 * Real.pi * Real.sqrt fMax / lam) +
      (2 * Real.pi * Real.sqrt fMax / lam) ^ 2) < 2)
    {x : ℝ} (hx : x ∈ Set.Icc (-Real.sqrt fMax) (Real.sqrt fMax)) :
    0 < deriv (deriv (multiplicativeLoss ε lam)) x := by
  rw [deriv2_multiplicativeLoss]
  have hsqrt : 0 < Real.sqrt fMax := Real.sqrt_pos.mpr hfMax
  set u : ℝ := 2 * Real.pi * x / lam
  set U : ℝ := 2 * Real.pi * Real.sqrt fMax / lam
  have hU : 0 < U := by positivity
  have habs_x : |x| ≤ Real.sqrt fMax := abs_le.mpr hx
  have habs_u : |u| ≤ U := by
    simp only [u, U, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos hlam]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs_x (by positivity)) hlam.le
  have ht1 : |2 * ε * Real.cos u| ≤ 2 * |ε| := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u)
      (mul_nonneg zero_le_two (abs_nonneg ε))
  have ht2 : |4 * ε * u * Real.sin u| ≤ 4 * |ε| * U := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 * |ε| * |u| * |Real.sin u| ≤ 4 * |ε| * |u| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u)
        (mul_nonneg (mul_nonneg zero_le_four (abs_nonneg ε)) (abs_nonneg u))
    have h2 : 4 * |ε| * |u| ≤ 4 * |ε| * U :=
      mul_le_mul_of_nonneg_left habs_u (mul_nonneg zero_le_four (abs_nonneg ε))
    linarith
  have ht3 : |ε * u ^ 2 * Real.cos u| ≤ |ε| * U ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow]
    have h1 : |ε| * |u| ^ 2 * |Real.cos u| ≤ |ε| * |u| ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u)
        (mul_nonneg (abs_nonneg ε) (sq_nonneg |u|))
    have h2 : |u| ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (abs_nonneg u) habs_u 2
    have h3 : |ε| * |u| ^ 2 ≤ |ε| * U ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg ε)
    linarith
  have htri : |2 * ε * Real.cos u - 4 * ε * u * Real.sin u - ε * u ^ 2 * Real.cos u| ≤
      |ε| * (2 + 4 * U + U ^ 2) := by
    have hsub1 := abs_sub (2 * ε * Real.cos u - 4 * ε * u * Real.sin u)
      (ε * u ^ 2 * Real.cos u)
    have hsub2 := abs_sub (2 * ε * Real.cos u) (4 * ε * u * Real.sin u)
    linarith
  have hneg : -(2 * ε * Real.cos u - 4 * ε * u * Real.sin u - ε * u ^ 2 * Real.cos u) ≤
      |2 * ε * Real.cos u - 4 * ε * u * Real.sin u - ε * u ^ 2 * Real.cos u| :=
    neg_le_abs _
  linarith

/-- Consequently, `multiplicativeLoss ε lam` is strictly convex on `[-√fMax, √fMax]` when `|ε|`
is small enough (explaining the small-`ε` numerical artifact in Fig. SIartifact). -/
theorem strictConvexOn_multiplicativeLoss_on_Icc {ε lam fMax : ℝ}
    (hlam : 0 < lam) (hfMax : 0 < fMax)
    (hSmall : |ε| * (2 + 4 * (2 * Real.pi * Real.sqrt fMax / lam) +
      (2 * Real.pi * Real.sqrt fMax / lam) ^ 2) < 2) :
    StrictConvexOn ℝ (Set.Icc (-Real.sqrt fMax) (Real.sqrt fMax))
      (multiplicativeLoss ε lam) :=
  strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    (differentiable_multiplicativeLoss ε lam).continuous.continuousOn
    fun _ hx ↦ deriv2_multiplicativeLoss_pos_on_Icc hlam hfMax hSmall hx

/-- Once `k * lam ≤ √fMax` satisfies the threshold `1 / (2 * π²) < ε * k² - ε / (2 * π²)`
(Equation S3), the second derivative of `multiplicativeLoss` becomes strictly negative at
`x = k * lam`. -/
theorem deriv2_multiplicativeLoss_neg_of_threshold {ε lam fMax : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hfMax : 0 < fMax) {k : ℕ}
    (hkRange : (k : ℝ) * lam ≤ Real.sqrt fMax)
    (hkThresh : 1 / (2 * Real.pi ^ 2) < ε * (k : ℝ) ^ 2 - ε / (2 * Real.pi ^ 2)) :
    deriv (deriv (multiplicativeLoss ε lam)) ((k : ℝ) * lam) < 0 := by
  have hk_sq : ((k : ℝ) * lam) ^ 2 ≤ fMax :=
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) hlam.le) hkRange 2).trans_eq
      (Real.sq_sqrt hfMax.le)
  have hS3 : ε * (k : ℝ) ^ 2 ≤ ε * fMax / lam ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_ne_zero hlam.ne')]
    have hmul : ε * ((k : ℝ) * lam) ^ 2 ≤ ε * fMax :=
      mul_le_mul_of_nonneg_left hk_sq hε.le
    linarith [show ε * ((k : ℝ) * lam) ^ 2 = ε * (k : ℝ) ^ 2 * lam ^ 2 by ring]
  rw [deriv2_multiplicativeLoss]
  have harg : 2 * Real.pi * ((k : ℝ) * lam) / lam = (k : ℝ) * (2 * Real.pi) := by
    field_simp [hlam.ne']
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using
      Real.sin_nat_mul_pi (2 * k)
  rw [harg, Real.cos_nat_mul_two_pi, hsin]
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  have hmul : 1 < 2 * Real.pi ^ 2 * (ε * (k : ℝ) ^ 2 - ε / (2 * Real.pi ^ 2)) :=
    (div_lt_iff₀' hpi).mp hkThresh
  have hid : 2 * Real.pi ^ 2 * (ε * (k : ℝ) ^ 2 - ε / (2 * Real.pi ^ 2)) =
      2 * Real.pi ^ 2 * ε * (k : ℝ) ^ 2 - ε := by
    field_simp [Real.pi_ne_zero]
  rw [hid] at hmul
  linarith [show (0 : ℝ) ≤ ε * fMax / lam ^ 2 - ε * (k : ℝ) ^ 2 by linarith]

end MultiplicativeConvexityAnalysis

end

end Papers.arxiv_2406_13971
