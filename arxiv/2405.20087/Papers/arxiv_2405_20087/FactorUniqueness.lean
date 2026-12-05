module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import Papers.arxiv_2405_20087.ProductCharacters
public import Papers.arxiv_2405_20087.ClassTheta
public import Papers.arxiv_2405_20087.FiniteAbelianHeyde

/-!
# Uniqueness of Convolution Factorizations on `ℝ × ZMod 2 × G`

Formalization of Lemma 4.3 (`\label{lenew11}`) and Proposition 4.4 (`\label{pr1}`) from Gennadiy
Feldman, *Characterization of probability distributions on some locally compact Abelian groups
containing an element of order 2* (`arXiv:2405.20087`,
`main.tex`), for an arbitrary finite Abelian group `G`:

1. **Signed measures on the `ZMod 2` subgroup of `ℝ × ZMod 2 × G`**: explicit embedding
   `zmodTwoSignedOnProd`, characteristic functions, convolution multiplicativity, convolution
   inverses, and Dirac specializations at `c = ±1`.
2. **Lemma 4.3 (`\label{lenew11}`)**: for `γ` with characteristic function `phiGaussianZModTwo`
   and `0 < |κ|` (in particular under `(\ref{08.01.8})`), any factorization `γ ∗ ω = γ₁ ∗ ω₁` with
   `γ₁ ∈ Θ`, `ω` and `ω₁` supported on `{0} × ZMod 2 × G`, and `ω` having nonvanishing
   characteristic function satisfies `γ₁ = γ ∗ π` and `ω₁ = ω ∗ π⁻¹` for
   `π = zmodTwoSignedOnProd G c` (`c ≠ 0`), with matching `(σ, σ', m, m')` and scaled `c * κ`.
3. **Proposition 4.4 (`\label{pr1}`)**: for `ω = tauDiscreteMeasure a b` with nonvanishing
   characteristic function, every such factorization agrees with `(γ, ω)` up to a shift by a point
   mass in `{0} × ZMod 2 × {0}` iff `|κ|` attains the equality boundary
   `√(σ' / σ) exp(-(m - m')² / (4(σ - σ')))` and some `g ∈ G` has exactly one of `a g`, `b g`
   strictly positive.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_def`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_one`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_neg_one`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_pontryaginCharFun`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_pontryaginCharFun_zero`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_pontryaginCharFun_one`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_conv`,
  `Papers.«arxiv-2405.20087».zmodTwoSignedOnProd_conv_inv`,
  `Papers.«arxiv-2405.20087».pontryaginCharFun_map_realZModTwo_zero`,
  `Papers.«arxiv-2405.20087».pontryaginCharFun_eq_zero_freq_of_fst_eq_zero`.
* `Papers.«arxiv-2405.20087».factorization_unique_up_to_zmodTwo_signedMeasure_params`,
  `Papers.«arxiv-2405.20087».factorization_unique_up_to_zmodTwo_signedMeasure`.
* `Papers.«arxiv-2405.20087».factorization_unique_up_to_zmodTwo_shift_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.20087`):
* Section 4, Lemma 4.3 (`\label{lenew11}`, `main.tex:1061-1133`):
  `factorization_unique_up_to_zmodTwo_signedMeasure_params`,
  `factorization_unique_up_to_zmodTwo_signedMeasure`.
* Section 4, Proposition 4.4 (`\label{pr1}`, `main.tex:1135-1253`):
  `factorization_unique_up_to_zmodTwo_shift_iff`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2405_20087

private lemma zmodTwo_dichotomy (n : ZMod 2) : n = 0 ∨ n = 1 := by
  fin_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma measurable_embedRealZModTwo (G : Type*) [AddCommGroup G] [MeasurableSpace G] :
    Measurable (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G))) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

private lemma isProbabilityMeasure_map_embedRealZModTwo {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] (γ : Measure (ℝ × ZMod 2)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (γ.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_embedRealZModTwo G).aemeasurable).mpr
    inferInstance

/-! ### Part 1: Signed Measures on the `ZMod 2` Subgroup of `ℝ × ZMod 2 × G` -/

section ZModTwoSignedOnProd

/-- The signed measure `((1 + c) / 2) E_{(0,0,0)} + ((1 - c) / 2) E_{(0,1,0)}` on
`ℝ × ZMod 2 × G`, obtained by embedding `zmodTwoSignedMeasure c` into the `ZMod 2` subgroup. -/
def zmodTwoSignedOnProd (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    (c : ℝ) : SignedMeasure (ℝ × ZMod 2 × G) :=
  ((1 + c) / 2) • (Measure.dirac ((0 : ℝ), (0 : ZMod 2), (0 : G))).toSignedMeasure +
    ((1 - c) / 2) • (Measure.dirac ((0 : ℝ), (1 : ZMod 2), (0 : G))).toSignedMeasure

/-- Definitional expansion of `zmodTwoSignedOnProd`. -/
theorem zmodTwoSignedOnProd_def (G : Type*) [AddCommGroup G] [MeasurableSpace G] (c : ℝ) :
    zmodTwoSignedOnProd G c =
      ((1 + c) / 2) • (Measure.dirac ((0 : ℝ), (0 : ZMod 2), (0 : G))).toSignedMeasure +
        ((1 - c) / 2) • (Measure.dirac ((0 : ℝ), (1 : ZMod 2), (0 : G))).toSignedMeasure := by
  rfl

/-- At `c = 1`, `zmodTwoSignedOnProd G 1` is the Dirac measure at `(0, 0, 0)`. -/
@[simp]
theorem zmodTwoSignedOnProd_one (G : Type*) [AddCommGroup G] [MeasurableSpace G] :
    zmodTwoSignedOnProd G 1 =
      (Measure.dirac ((0 : ℝ), (0 : ZMod 2), (0 : G))).toSignedMeasure := by
  rw [zmodTwoSignedOnProd_def]
  norm_num

/-- At `c = -1`, `zmodTwoSignedOnProd G (-1)` is the Dirac measure at `(0, 1, 0)`. -/
@[simp]
theorem zmodTwoSignedOnProd_neg_one (G : Type*) [AddCommGroup G] [MeasurableSpace G] :
    zmodTwoSignedOnProd G (-1) =
      (Measure.dirac ((0 : ℝ), (1 : ZMod 2), (0 : G))).toSignedMeasure := by
  rw [zmodTwoSignedOnProd_def]
  norm_num

/-- Characteristic function of `zmodTwoSignedOnProd G c` at `realZModTwoGroupChar s n h`. -/
theorem zmodTwoSignedOnProd_pontryaginCharFun {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (c s : ℝ) (n : ZMod 2)
    (h : PontryaginDual (Multiplicative G)) :
    (zmodTwoSignedOnProd G c).pontryaginCharFun (realZModTwoGroupChar s n h) =
      if n = 0 then 1 else (c : ℂ) := by
  rw [zmodTwoSignedOnProd_def, SignedMeasure.pontryaginCharFun_add,
    SignedMeasure.pontryaginCharFun_smul, SignedMeasure.pontryaginCharFun_smul,
    Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_toSignedMeasure,
    Measure.pontryaginCharFun_dirac, Measure.pontryaginCharFun_dirac,
    realZModTwoGroupChar_coe_apply, realZModTwoGroupChar_coe_apply]
  rcases zmodTwo_dichotomy n with rfl | rfl
  · simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      ZMod.val_zero, pow_zero, ofAdd_zero, map_one, Circle.coe_one, mul_one, Complex.real_smul]
    push_cast; ring
  · simp only [one_ne_zero, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      ZMod.val_zero, pow_zero, ZMod.val_one, one_mul, pow_one, ofAdd_zero, map_one,
      Circle.coe_one, mul_one, Complex.real_smul]
    push_cast; ring

/-- Characteristic function of `zmodTwoSignedOnProd G c` at `n = 0` is `1`. -/
@[simp]
theorem zmodTwoSignedOnProd_pontryaginCharFun_zero {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (c s : ℝ)
    (h : PontryaginDual (Multiplicative G)) :
    (zmodTwoSignedOnProd G c).pontryaginCharFun (realZModTwoGroupChar s 0 h) = 1 := by
  simp [zmodTwoSignedOnProd_pontryaginCharFun]

/-- Characteristic function of `zmodTwoSignedOnProd G c` at `n = 1` is `c`. -/
@[simp]
theorem zmodTwoSignedOnProd_pontryaginCharFun_one {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (c s : ℝ)
    (h : PontryaginDual (Multiplicative G)) :
    (zmodTwoSignedOnProd G c).pontryaginCharFun (realZModTwoGroupChar s 1 h) = (c : ℂ) := by
  simp [zmodTwoSignedOnProd_pontryaginCharFun]

private lemma dirac_conv_dirac_toSignedMeasure {H : Type*} [AddCommGroup H] [MeasurableSpace H]
    [MeasurableAdd₂ H] (x y : H) :
    (Measure.dirac x).toSignedMeasure.conv (Measure.dirac y).toSignedMeasure =
      (Measure.dirac (x + y)).toSignedMeasure := by
  rw [SignedMeasure.conv_toSignedMeasure, Measure.toSignedMeasure_eq_toSignedMeasure_iff,
    Measure.dirac_conv]
  ext s hs
  rw [Measure.map_apply (measurable_const_add x) hs, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ ((measurable_const_add x) hs)]
  by_cases h : x + y ∈ s <;> simp [h]

/-- Convolution of `zmodTwoSignedOnProd G c₁` and `zmodTwoSignedOnProd G c₂` equals
`zmodTwoSignedOnProd G (c₁ * c₂)`. -/
theorem zmodTwoSignedOnProd_conv {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ (ℝ × ZMod 2 × G)] (c₁ c₂ : ℝ) :
    (zmodTwoSignedOnProd G c₁).conv (zmodTwoSignedOnProd G c₂) =
      zmodTwoSignedOnProd G (c₁ * c₂) := by
  rw [zmodTwoSignedOnProd_def, zmodTwoSignedOnProd_def, zmodTwoSignedOnProd_def,
    SignedMeasure.add_conv, SignedMeasure.conv_add, SignedMeasure.conv_add,
    SignedMeasure.smul_conv, SignedMeasure.smul_conv, SignedMeasure.smul_conv,
    SignedMeasure.smul_conv, SignedMeasure.conv_smul, SignedMeasure.conv_smul,
    SignedMeasure.conv_smul, SignedMeasure.conv_smul,
    dirac_conv_dirac_toSignedMeasure, dirac_conv_dirac_toSignedMeasure,
    dirac_conv_dirac_toSignedMeasure, dirac_conv_dirac_toSignedMeasure]
  have h11 : ((0 : ℝ), (1 : ZMod 2), (0 : G)) + ((0 : ℝ), (1 : ZMod 2), (0 : G)) =
      ((0 : ℝ), (0 : ZMod 2), (0 : G)) := by
    ext <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [Prod.mk_add_mk, add_zero, zero_add, h11, smul_smul]
  set δ₀ := (Measure.dirac ((0 : ℝ), (0 : ZMod 2), (0 : G))).toSignedMeasure
  set δ₁ := (Measure.dirac ((0 : ℝ), (1 : ZMod 2), (0 : G))).toSignedMeasure
  have hre : (((1 + c₁) / 2 * ((1 + c₂) / 2)) • δ₀ + ((1 + c₁) / 2 * ((1 - c₂) / 2)) • δ₁) +
      (((1 - c₁) / 2 * ((1 + c₂) / 2)) • δ₁ + ((1 - c₁) / 2 * ((1 - c₂) / 2)) • δ₀) =
      ((1 + c₁) / 2 * ((1 + c₂) / 2) + (1 - c₁) / 2 * ((1 - c₂) / 2)) • δ₀ +
      ((1 + c₁) / 2 * ((1 - c₂) / 2) + (1 - c₁) / 2 * ((1 + c₂) / 2)) • δ₁ := by
    simp_rw [add_smul]; abel
  rw [hre]; congr 2 <;> ring

/-- Convolution inverse of `zmodTwoSignedOnProd G c` for `c ≠ 0`. -/
theorem zmodTwoSignedOnProd_conv_inv {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ (ℝ × ZMod 2 × G)] {c : ℝ} (hc : c ≠ 0) :
    (zmodTwoSignedOnProd G c).conv (zmodTwoSignedOnProd G c⁻¹) =
      (Measure.dirac ((0 : ℝ), (0 : ZMod 2), (0 : G))).toSignedMeasure := by
  rw [zmodTwoSignedOnProd_conv, mul_inv_cancel₀ hc, zmodTwoSignedOnProd_one]

/-- Pushing `γ` forward into `ℝ × ZMod 2 × G` via `p ↦ (p.1, p.2, 0)` evaluates its
characteristic function at `realZModTwoGroupChar s n h` to `γ.pontryaginCharFun
(realZModTwoChar s n)`. -/
theorem pontryaginCharFun_map_realZModTwo_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (γ : Measure (ℝ × ZMod 2)) (s : ℝ) (n : ZMod 2)
    (h : PontryaginDual (Multiplicative G)) :
    (γ.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))).pontryaginCharFun
        (realZModTwoGroupChar s n h) =
      γ.pontryaginCharFun (realZModTwoChar s n) := by
  have hcont : Continuous (fun p : ℝ × ZMod 2 × G ↦
      (realZModTwoGroupChar s n h (Multiplicative.ofAdd p) : ℂ)) :=
    continuous_subtype_val.comp
      ((map_continuous (realZModTwoGroupChar s n h)).comp continuous_ofAdd)
  rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply,
    integral_map (measurable_embedRealZModTwo G).aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [realZModTwoGroupChar_apply, realZModTwoChar_apply, ofAdd_zero, map_one, mul_one]

/-- A measure `ω` on `ℝ × ZMod 2 × G` supported on `{0} × ZMod 2 × G` has a characteristic
function independent of the real frequency `s`. -/
theorem pontryaginCharFun_eq_zero_freq_of_fst_eq_zero {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] {ω : Measure (ℝ × ZMod 2 × G)}
    (hω_supp : ω {p | p.1 ≠ 0} = 0) (s : ℝ) (n : ZMod 2)
    (h : PontryaginDual (Multiplicative G)) :
    ω.pontryaginCharFun (realZModTwoGroupChar s n h) =
      ω.pontryaginCharFun (realZModTwoGroupChar 0 n h) := by
  have hae : ∀ᵐ p ∂ω, p.1 = 0 := ae_iff.mpr hω_supp
  rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply]
  refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
  rcases p with ⟨t, m, g⟩; dsimp only at hp; subst hp
  simp [realZModTwoGroupChar_apply]

end ZModTwoSignedOnProd

/-! ### Part 2: Lemma 4.3 (`\label{lenew11}`) -/

section Lemma43

private lemma gaussian_params_eq_of_exp_eq {σ₁ σ₂ m₁ m₂ : ℝ}
    (h : ∀ s : ℝ,
      Complex.exp (-(σ₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m₁ : ℂ) * (s : ℂ)) =
        Complex.exp (-(σ₂ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m₂ : ℂ) * (s : ℂ))) :
    σ₁ = σ₂ ∧ m₁ = m₂ := by
  have hσ : σ₁ = σ₂ := by
    have hnorm := congrArg norm (h 1)
    rw [Complex.norm_exp, Complex.norm_exp] at hnorm
    have hre : ∀ σ m : ℝ,
        (-(σ : ℂ) * ((1 : ℝ) : ℂ) ^ 2 + Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)).re = -σ :=
      fun _ _ ↦ by simp
    rw [hre, hre] at hnorm
    exact neg_injective (Real.exp_injective hnorm)
  subst hσ
  refine ⟨rfl, realChar_injective (PontryaginDual.ext fun x ↦ ?_)⟩
  rw [← ofAdd_toAdd x, PontryaginDual.realChar_apply, PontryaginDual.realChar_apply]
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  have hs := h x.toAdd
  rw [Complex.exp_add, Complex.exp_add] at hs
  have hcomm : ∀ m : ℝ,
      Complex.exp (↑(m * x.toAdd) * Complex.I) =
        Complex.exp (Complex.I * (m : ℂ) * (x.toAdd : ℂ)) :=
    fun _ ↦ by congr 1; push_cast; ring
  rw [hcomm, hcomm]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hs

private lemma phiGaussianZModTwo_ne_zero {σ σ' m m' κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) (n : ZMod 2) :
    phiGaussianZModTwo σ σ' m m' κ s n ≠ 0 := by
  rcases zmodTwo_dichotomy n with rfl | rfl
  · rw [phiGaussianZModTwo_zero]; exact Complex.exp_ne_zero _
  · rw [phiGaussianZModTwo_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ) (Complex.exp_ne_zero _)

private lemma map_embedRealZModTwo_eq_conv_zmodTwoSignedOnProd {G : Type*} [AddCommGroup G]
    [Finite G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {σ σ' m m' κ c : ℝ} {γ γ₁ : Measure (ℝ × ZMod 2)}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure γ₁]
    (hγ : ∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' κ s n)
    (hγ₁ : ∀ s n, γ₁.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' (c * κ) s n) :
    (γ₁.map (fun p ↦ (p.1, p.2, (0 : G)))).toSignedMeasure =
      (γ.map (fun p ↦ (p.1, p.2, (0 : G)))).toSignedMeasure.conv (zmodTwoSignedOnProd G c) := by
  have : IsProbabilityMeasure (γ.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
    isProbabilityMeasure_map_embedRealZModTwo γ
  have : IsProbabilityMeasure (γ₁.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
    isProbabilityMeasure_map_embedRealZModTwo γ₁
  refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
  obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar χ
  rw [Measure.pontryaginCharFun_toSignedMeasure, SignedMeasure.pontryaginCharFun_conv,
    Measure.pontryaginCharFun_toSignedMeasure, pontryaginCharFun_map_realZModTwo_zero,
    pontryaginCharFun_map_realZModTwo_zero, hγ, hγ₁]
  rcases zmodTwo_dichotomy n with rfl | rfl
  · rw [phiGaussianZModTwo_zero, phiGaussianZModTwo_zero,
      zmodTwoSignedOnProd_pontryaginCharFun_zero, mul_one]
  · rw [phiGaussianZModTwo_one, phiGaussianZModTwo_one,
      zmodTwoSignedOnProd_pontryaginCharFun_one]
    push_cast; ring

/-- **Parameter-matching factorization uniqueness up to a `ZMod 2` signed measure**: for `γ` with
characteristic function `phiGaussianZModTwo σ σ' m m' κ` and `0 < |κ|`, if `γ ∗ ω = γ₁ ∗ ω₁` with
`γ₁ ∈ Θ`, `ω` and `ω₁` supported on `{0} × ZMod 2 × G`, and `ω` having nonvanishing characteristic
function, then `γ₁` has the same parameters `(σ, σ', m, m')` and scaled parameter `c * κ`
(`c ≠ 0`), with `γ₁ = γ ∗ π` and `ω₁ = ω ∗ π⁻¹` for `π = zmodTwoSignedOnProd G c`. -/
theorem factorization_unique_up_to_zmodTwo_signedMeasure_params
    {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {σ σ' m m' κ : ℝ} (hκ_pos : 0 < |κ|)
    {γ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure γ]
    (hγ : ∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' κ s n)
    {ω : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure ω]
    (hω_supp : ω {p | p.1 ≠ 0} = 0) (hω_ne : ∀ y, ω.pontryaginCharFun y ≠ 0)
    {γ₁ : Measure (ℝ × ZMod 2)} (hγ₁ : InClassTheta γ₁)
    {ω₁ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure ω₁]
    (hω₁_supp : ω₁ {p | p.1 ≠ 0} = 0)
    (hconv : γ.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ ω =
      γ₁.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ ω₁) :
    have : IsProbabilityMeasure γ₁ := ((inClassTheta_iff γ₁).mp hγ₁).1
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ s n, γ₁.pontryaginCharFun (realZModTwoChar s n) =
        phiGaussianZModTwo σ σ' m m' (c * κ) s n) ∧
      (γ₁.map (fun p ↦ (p.1, p.2, (0 : G)))).toSignedMeasure =
        (γ.map (fun p ↦ (p.1, p.2, (0 : G)))).toSignedMeasure.conv (zmodTwoSignedOnProd G c) ∧
      ω₁.toSignedMeasure = ω.toSignedMeasure.conv (zmodTwoSignedOnProd G c⁻¹) := by
  have hκ_ne : κ ≠ 0 := abs_pos.mp hκ_pos
  obtain ⟨hγ₁_prob, σ₁, σ'₁, m₁, m'₁, κ₁, _, _, hγ₁_char, _⟩ := (inClassTheta_iff γ₁).mp hγ₁
  have : IsProbabilityMeasure γ₁ := hγ₁_prob
  have : IsProbabilityMeasure (γ.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
    isProbabilityMeasure_map_embedRealZModTwo γ
  have : IsProbabilityMeasure (γ₁.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
    isProbabilityMeasure_map_embedRealZModTwo γ₁
  have hchar_eq : ∀ (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)),
      phiGaussianZModTwo σ σ' m m' κ s n * ω.pontryaginCharFun (realZModTwoGroupChar 0 n h) =
        phiGaussianZModTwo σ₁ σ'₁ m₁ m'₁ κ₁ s n *
          ω₁.pontryaginCharFun (realZModTwoGroupChar 0 n h) := fun s n h ↦ by
    have heq := congrArg (fun μ : Measure (ℝ × ZMod 2 × G) ↦
      μ.pontryaginCharFun (realZModTwoGroupChar s n h)) hconv
    rwa [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
      pontryaginCharFun_map_realZModTwo_zero, pontryaginCharFun_map_realZModTwo_zero,
      hγ, hγ₁_char, pontryaginCharFun_eq_zero_freq_of_fst_eq_zero hω_supp,
      pontryaginCharFun_eq_zero_freq_of_fst_eq_zero hω₁_supp] at heq
  have h00 : σ = σ₁ ∧ m = m₁ := gaussian_params_eq_of_exp_eq fun s ↦ by
    have hs := hchar_eq s 0 1
    rw [phiGaussianZModTwo_zero, phiGaussianZModTwo_zero, realZModTwoGroupChar_zero,
      Measure.pontryaginCharFun_one, Measure.pontryaginCharFun_one,
      probReal_univ, probReal_univ] at hs
    simpa using hs
  rcases h00 with ⟨rfl, rfl⟩
  have hprod1 : (κ : ℂ) * ω.pontryaginCharFun (realZModTwoGroupChar 0 1 1) =
      (κ₁ : ℂ) * ω₁.pontryaginCharFun (realZModTwoGroupChar 0 1 1) := by
    have h0 := hchar_eq 0 1 1
    rw [phiGaussianZModTwo_one, phiGaussianZModTwo_one] at h0; simpa using h0
  have hprod1_ne : (κ : ℂ) * ω.pontryaginCharFun (realZModTwoGroupChar 0 1 1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ_ne) (hω_ne _)
  have hκ₁_ne : κ₁ ≠ 0 := fun h0 ↦ hprod1_ne (by rw [hprod1, h0, Complex.ofReal_zero, zero_mul])
  have h01 : σ' = σ'₁ ∧ m' = m'₁ := gaussian_params_eq_of_exp_eq fun s ↦ by
    have hs := hchar_eq s 1 1
    rw [phiGaussianZModTwo_one, phiGaussianZModTwo_one] at hs
    refine mul_left_cancel₀ hprod1_ne ?_
    calc ((κ : ℂ) * ω.pontryaginCharFun (realZModTwoGroupChar 0 1 1)) *
            Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m' : ℂ) * (s : ℂ))
        = (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m' : ℂ) * (s : ℂ)) *
            ω.pontryaginCharFun (realZModTwoGroupChar 0 1 1) := by ring
      _ = (κ₁ : ℂ) * Complex.exp (-(σ'₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m'₁ : ℂ) * (s : ℂ)) *
            ω₁.pontryaginCharFun (realZModTwoGroupChar 0 1 1) := hs
      _ = ((κ : ℂ) * ω.pontryaginCharFun (realZModTwoGroupChar 0 1 1)) *
            Complex.exp (-(σ'₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m'₁ : ℂ) * (s : ℂ)) := by
          rw [hprod1]; ring
  rcases h01 with ⟨rfl, rfl⟩
  let c : ℝ := κ₁ / κ
  have hc_ne : c ≠ 0 := div_ne_zero hκ₁_ne hκ_ne
  have hcκ : c * κ = κ₁ := div_mul_cancel₀ κ₁ hκ_ne
  have hγ₁_scaled : ∀ s n, γ₁.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' (c * κ) s n := fun s n ↦ by rw [hγ₁_char s n, hcκ]
  have hγ₁_conv := map_embedRealZModTwo_eq_conv_zmodTwoSignedOnProd (G := G) hγ hγ₁_scaled
  have hω₁_conv : ω₁.toSignedMeasure = ω.toSignedMeasure.conv (zmodTwoSignedOnProd G c⁻¹) := by
    refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
    obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar χ
    have heq := congrArg (fun μ : Measure (ℝ × ZMod 2 × G) ↦
      μ.pontryaginCharFun (realZModTwoGroupChar s n h)) hconv
    rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv] at heq
    have hγ₁_at := congrArg (fun u : SignedMeasure (ℝ × ZMod 2 × G) ↦
      u.pontryaginCharFun (realZModTwoGroupChar s n h)) hγ₁_conv
    rw [Measure.pontryaginCharFun_toSignedMeasure, SignedMeasure.pontryaginCharFun_conv,
      Measure.pontryaginCharFun_toSignedMeasure] at hγ₁_at
    rw [hγ₁_at, mul_assoc] at heq
    have hγ_ne : (γ.map (fun p ↦ (p.1, p.2, (0 : G)))).pontryaginCharFun
        (realZModTwoGroupChar s n h) ≠ 0 := by
      rw [pontryaginCharFun_map_realZModTwo_zero, hγ]; exact phiGaussianZModTwo_ne_zero hκ_ne s n
    have hω_rel := mul_left_cancel₀ hγ_ne heq
    rw [Measure.pontryaginCharFun_toSignedMeasure, SignedMeasure.pontryaginCharFun_conv,
      Measure.pontryaginCharFun_toSignedMeasure, hω_rel]
    have hinv : (zmodTwoSignedOnProd G c).pontryaginCharFun (realZModTwoGroupChar s n h) *
        (zmodTwoSignedOnProd G c⁻¹).pontryaginCharFun (realZModTwoGroupChar s n h) = 1 := by
      rw [← SignedMeasure.pontryaginCharFun_conv, zmodTwoSignedOnProd_conv_inv hc_ne,
        Measure.pontryaginCharFun_toSignedMeasure, Measure.pontryaginCharFun_dirac]; simp
    linear_combination -ω₁.pontryaginCharFun (realZModTwoGroupChar s n h) * hinv
  exact ⟨c, hc_ne, hγ₁_scaled, hγ₁_conv, hω₁_conv⟩

/-- **Factorization uniqueness up to a `ZMod 2` signed measure**: for `γ` with characteristic
function `phiGaussianZModTwo σ σ' m m' κ` and `0 < |κ|` and a probability measure `ω` supported on
`{0} × ZMod 2 × G` with nonvanishing characteristic function, any factorization `γ ∗ ω = γ₁ ∗ ω₁`
with `γ₁ ∈ Θ` and `ω₁` supported on `{0} × ZMod 2 × G` satisfies `γ₁ = γ ∗ π` and `ω₁ = ω ∗ π⁻¹`
for a signed measure `π = zmodTwoSignedOnProd G c` (`c ≠ 0`). -/
theorem factorization_unique_up_to_zmodTwo_signedMeasure
    {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {σ σ' m m' κ : ℝ} (hκ_pos : 0 < |κ|)
    {γ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure γ]
    (hγ : ∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' κ s n)
    {ω : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure ω]
    (hω_supp : ω {p | p.1 ≠ 0} = 0) (hω_ne : ∀ y, ω.pontryaginCharFun y ≠ 0)
    {γ₁ : Measure (ℝ × ZMod 2)} (hγ₁ : InClassTheta γ₁)
    {ω₁ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure ω₁]
    (hω₁_supp : ω₁ {p | p.1 ≠ 0} = 0)
    (hconv : γ.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ ω =
      γ₁.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ ω₁) :
    have : IsProbabilityMeasure γ₁ := ((inClassTheta_iff γ₁).mp hγ₁).1
    ∃ c : ℝ, c ≠ 0 ∧
      (γ₁.map (fun p ↦ (p.1, p.2, (0 : G)))).toSignedMeasure =
        (γ.map (fun p ↦ (p.1, p.2, (0 : G)))).toSignedMeasure.conv (zmodTwoSignedOnProd G c) ∧
      ω₁.toSignedMeasure = ω.toSignedMeasure.conv (zmodTwoSignedOnProd G c⁻¹) := by
  obtain ⟨c, hc_ne, -, hγ₁_eq, hω₁_eq⟩ :=
    factorization_unique_up_to_zmodTwo_signedMeasure_params hκ_pos hγ hω_supp hω_ne hγ₁ hω₁_supp
      hconv
  exact ⟨c, hc_ne, hγ₁_eq, hω₁_eq⟩

end Lemma43

/-! ### Part 3: Proposition 4.4 (`\label{pr1}`) -/

section Proposition44

private lemma measure_finset_sum_apply' {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (f : ι → Measure α) (S : Set α) : (∑ i ∈ t, f i) S = ∑ i ∈ t, f i S := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

private lemma signedMeasure_finset_sum_apply' {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (f : ι → SignedMeasure α) (S : Set α) : (∑ i ∈ t, f i) S = ∑ i ∈ t, f i S := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

private lemma conv_finset_sum_left {H ι : Type*} [AddMonoid H] [MeasurableSpace H]
    [MeasurableAdd₂ H] (t : Finset ι) (f : ι → SignedMeasure H) (u : SignedMeasure H) :
    (∑ i ∈ t, f i).conv u = ∑ i ∈ t, (f i).conv u := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, SignedMeasure.add_conv, ih]

private lemma tauDiscreteMeasure_supp {G : Type*} [Fintype G]
    [MeasurableSpace G] (a b : G → ℝ) : tauDiscreteMeasure a b {p | p.1 ≠ 0} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ZMod 2 × G | p.1 ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_fst
  rw [tauDiscreteMeasure_def, add_apply, measure_finset_sum_apply', measure_finset_sum_apply']
  have hdirac : ∀ (w : G → ℝ) (m₀ : ZMod 2),
      ∑ g : G, (ENNReal.ofReal (w g) • Measure.dirac ((0 : ℝ), m₀, g)) {p | p.1 ≠ 0} = 0 :=
    fun w m₀ ↦ Finset.sum_eq_zero fun g _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem, mul_zero]
      simp
  rw [hdirac a 0, hdirac b 1, add_zero]

private lemma toSignedMeasure_tauDiscreteMeasure' {G : Type*} [Fintype G]
    [MeasurableSpace G] {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) :
    (tauDiscreteMeasure a b).toSignedMeasure =
      ∑ g : G, a g • (Measure.dirac ((0 : ℝ), (0 : ZMod 2), g)).toSignedMeasure +
        ∑ g : G, b g • (Measure.dirac ((0 : ℝ), (1 : ZMod 2), g)).toSignedMeasure := by
  ext A hA
  have hfin : ∀ (r : ℝ) (x : ℝ × ZMod 2 × G), (ENNReal.ofReal r • Measure.dirac x) A ≠ ⊤ :=
    fun _ _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.toSignedMeasure_apply_measurable hA, add_apply, signedMeasure_finset_sum_apply',
    signedMeasure_finset_sum_apply', tauDiscreteMeasure_def, Measure.real, add_apply,
    measure_finset_sum_apply', measure_finset_sum_apply',
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun g _ ↦ hfin _ _)
      (ENNReal.sum_ne_top.mpr fun g _ ↦ hfin _ _),
    ENNReal.toReal_sum (fun g _ ↦ hfin _ _), ENNReal.toReal_sum (fun g _ ↦ hfin _ _)]
  congr 1 <;> refine Finset.sum_congr rfl fun g _ ↦ by
    rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable hA, Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by first | exact ha g | exact hb g)]

private lemma tauDiscreteMeasure_conv_zmodTwoSignedOnProd {G : Type*} [AddCommGroup G]
    [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (d : ℝ) :
    (tauDiscreteMeasure a b).toSignedMeasure.conv (zmodTwoSignedOnProd G d) =
      ∑ g : G, (a g * ((1 + d) / 2) + b g * ((1 - d) / 2)) •
          (Measure.dirac ((0 : ℝ), (0 : ZMod 2), g)).toSignedMeasure +
        ∑ g : G, (b g * ((1 + d) / 2) + a g * ((1 - d) / 2)) •
          (Measure.dirac ((0 : ℝ), (1 : ZMod 2), g)).toSignedMeasure := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hstep : ∀ (w : G → ℝ) (m₁ m₂ : ZMod 2) (r : ℝ),
      (∑ g : G, w g • (Measure.dirac ((0 : ℝ), m₁, g)).toSignedMeasure).conv
          (r • (Measure.dirac ((0 : ℝ), m₂, (0 : G))).toSignedMeasure) =
        ∑ g : G, (w g * r) • (Measure.dirac ((0 : ℝ), m₁ + m₂, g)).toSignedMeasure := by
    intro w m₁ m₂ r
    rw [conv_finset_sum_left]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [SignedMeasure.smul_conv, SignedMeasure.conv_smul, dirac_conv_dirac_toSignedMeasure,
      smul_smul, show ((0 : ℝ), m₁, g) + ((0 : ℝ), m₂, (0 : G)) = ((0 : ℝ), m₁ + m₂, g) by
        ext <;> simp]
  rw [toSignedMeasure_tauDiscreteMeasure' ha hb, zmodTwoSignedOnProd_def,
    SignedMeasure.add_conv, SignedMeasure.conv_add, SignedMeasure.conv_add,
    hstep, hstep, hstep, hstep]
  simp only [add_zero, zero_add, h11]
  simp_rw [add_smul, Finset.sum_add_distrib]
  abel

private lemma discrete_signed_sum_singleton {G : Type*} [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (u v : G → ℝ) (g₀ : G) :
    (∑ g : G, u g • (Measure.dirac ((0 : ℝ), (0 : ZMod 2), g)).toSignedMeasure +
        ∑ g : G, v g • (Measure.dirac ((0 : ℝ), (1 : ZMod 2), g)).toSignedMeasure)
        {((0 : ℝ), (0 : ZMod 2), g₀)} = u g₀ ∧
      (∑ g : G, u g • (Measure.dirac ((0 : ℝ), (0 : ZMod 2), g)).toSignedMeasure +
          ∑ g : G, v g • (Measure.dirac ((0 : ℝ), (1 : ZMod 2), g)).toSignedMeasure)
          {((0 : ℝ), (1 : ZMod 2), g₀)} = v g₀ := by
  classical
  have heval : ∀ (w : G → ℝ) (m₁ m₂ : ZMod 2),
      (∑ g : G, w g • (Measure.dirac ((0 : ℝ), m₁, g)).toSignedMeasure)
          {((0 : ℝ), m₂, g₀)} = if m₁ = m₂ then w g₀ else 0 := fun w m₁ m₂ ↦ by
    rw [signedMeasure_finset_sum_apply']
    split_ifs with hm
    · subst hm
      rw [Finset.sum_eq_single g₀]
      · simp [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
          Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
      · intro g _ hne
        simp [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
          Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _), hne]
      · intro h; exact absurd (Finset.mem_univ g₀) h
    · exact Finset.sum_eq_zero fun g _ ↦ by
        simp [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
          Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _), hm]
  exact ⟨by rw [add_apply, heval u 0 0, heval v 1 0]; simp,
    by rw [add_apply, heval u 0 1, heval v 1 1]; simp⟩

private lemma not_unique_shift_of_nonunit_factor {G : Type*} [AddCommGroup G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {σ σ' m m' κ : ℝ} (hσ' : 0 < σ') (hσ'σ : σ' < σ) (hκ_pos : 0 < |κ|)
    {γ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure γ]
    (hγ : ∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' κ s n)
    {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hsum : ∑ g : G, (a g + b g) = 1)
    (huniq : ∀ (γ₁ : Measure (ℝ × ZMod 2)) (ω₁ : Measure (ℝ × ZMod 2 × G)),
      InClassTheta γ₁ → IsProbabilityMeasure ω₁ → ω₁ {p | p.1 ≠ 0} = 0 →
      γ.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ tauDiscreteMeasure a b =
        γ₁.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ ω₁ →
      ∃ m₀ : ZMod 2,
        γ₁.map (fun p ↦ (p.1, p.2, (0 : G))) =
          γ.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ Measure.dirac ((0 : ℝ), m₀, (0 : G)) ∧
        ω₁ = tauDiscreteMeasure a b ∗ Measure.dirac ((0 : ℝ), m₀, (0 : G)))
    {c : ℝ} (hc_ne : c ≠ 0) (hc_abs_ne : |c| ≠ 1)
    (hcκ_le : |c * κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ')))))
    (ha' : ∀ g, 0 ≤ a g * ((1 + c⁻¹) / 2) + b g * ((1 - c⁻¹) / 2))
    (hb' : ∀ g, 0 ≤ b g * ((1 + c⁻¹) / 2) + a g * ((1 - c⁻¹) / 2)) : False := by
  have hσ : 0 ≤ σ := (hσ'.trans hσ'σ).le
  have hκ_ne : κ ≠ 0 := abs_pos.mp hκ_pos
  obtain ⟨γ₁, hγ₁_prob, hγ₁_theta, hγ₁_mix⟩ :=
    exists_inClassTheta_of_strict hσ' hσ'σ (abs_pos.mpr (mul_ne_zero hc_ne hκ_ne)) hcκ_le
  have : IsProbabilityMeasure γ₁ := hγ₁_prob
  have hγ₁_char : ∀ s n, γ₁.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' (c * κ) s n := fun s n ↦ by
    rw [← Measure.pontryaginCharFun_toSignedMeasure, hγ₁_mix,
      realZModTwoGaussianMix_pontryaginCharFun hσ hσ'.le m m' (c * κ) s n]
  let a' : G → ℝ := fun g ↦ a g * ((1 + c⁻¹) / 2) + b g * ((1 - c⁻¹) / 2)
  let b' : G → ℝ := fun g ↦ b g * ((1 + c⁻¹) / 2) + a g * ((1 - c⁻¹) / 2)
  have hsum' : ∑ g : G, (a' g + b' g) = 1 := by
    convert hsum using 1
    exact Finset.sum_congr rfl fun g _ ↦ by dsimp only [a', b']; ring
  let ω₁ : Measure (ℝ × ZMod 2 × G) := tauDiscreteMeasure a' b'
  have hω₁_prob : IsProbabilityMeasure ω₁ := isProbabilityMeasure_tauDiscreteMeasure ha' hb' hsum'
  have : IsProbabilityMeasure (tauDiscreteMeasure a b) :=
    isProbabilityMeasure_tauDiscreteMeasure ha hb hsum
  have : IsProbabilityMeasure (γ.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
    isProbabilityMeasure_map_embedRealZModTwo γ
  have : IsProbabilityMeasure (γ₁.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
    isProbabilityMeasure_map_embedRealZModTwo γ₁
  have hγ₁_sm := map_embedRealZModTwo_eq_conv_zmodTwoSignedOnProd (G := G) hγ hγ₁_char
  have hω₁_sm : ω₁.toSignedMeasure =
      (tauDiscreteMeasure a b).toSignedMeasure.conv (zmodTwoSignedOnProd G c⁻¹) := by
    rw [tauDiscreteMeasure_conv_zmodTwoSignedOnProd ha hb c⁻¹]
    exact toSignedMeasure_tauDiscreteMeasure' ha' hb'
  have hconv : γ.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ tauDiscreteMeasure a b =
      γ₁.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ ω₁ := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_conv,
      Measure.toSignedMeasure_conv, hγ₁_sm, hω₁_sm, SignedMeasure.conv_assoc,
      ← SignedMeasure.conv_assoc (zmodTwoSignedOnProd G c),
      SignedMeasure.conv_comm (zmodTwoSignedOnProd G c) (tauDiscreteMeasure a b).toSignedMeasure,
      SignedMeasure.conv_assoc (tauDiscreteMeasure a b).toSignedMeasure,
      zmodTwoSignedOnProd_conv_inv hc_ne,
      show ((0 : ℝ), (0 : ZMod 2), (0 : G)) = 0 from rfl, SignedMeasure.conv_dirac_zero]
  obtain ⟨m₀, hshift, -⟩ := huniq γ₁ ω₁ hγ₁_theta hω₁_prob (tauDiscreteMeasure_supp a' b') hconv
  have heval := congrArg (fun μ : Measure (ℝ × ZMod 2 × G) ↦
    μ.pontryaginCharFun (realZModTwoGroupChar 0 1 1)) hshift
  rw [Measure.pontryaginCharFun_conv, pontryaginCharFun_map_realZModTwo_zero,
    pontryaginCharFun_map_realZModTwo_zero, hγ₁_char, hγ, phiGaussianZModTwo_one,
    phiGaussianZModTwo_one, Measure.pontryaginCharFun_dirac,
    realZModTwoGroupChar_coe_apply] at heval
  rcases zmodTwo_dichotomy m₀ with rfl | rfl
  · simp only [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, add_zero, Complex.exp_zero,
      mul_one, ZMod.val_zero, zero_mul, pow_zero, ofAdd_zero, map_one, Circle.coe_one] at heval
    exact hc_abs_ne (by
      rw [mul_right_cancel₀ hκ_ne ((Complex.ofReal_injective heval).trans (one_mul κ).symm),
        abs_one])
  · simp only [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, add_zero, Complex.exp_zero,
      mul_one, ZMod.val_one, pow_one, ofAdd_zero, map_one, Circle.coe_one, mul_neg_one] at heval
    have hcm1 : c * κ = -κ := Complex.ofReal_injective (by simpa using heval)
    exact hc_abs_ne (by
      rw [mul_right_cancel₀ hκ_ne (hcm1.trans (neg_one_mul κ).symm), abs_neg, abs_one])

/-- **Characterization of unique class-`Θ` factorization up to a `ZMod 2` shift**: for `γ ∈ Θ`
in the strict-variance regime (`0 < σ' < σ`, `0 < |κ| ≤ √(σ' / σ) exp(-(m - m')² / (4(σ - σ')))`)
and `ω = tauDiscreteMeasure a b` with nonvanishing characteristic function on `ℝ × ZMod 2 × G`,
the factorization `γ ∗ ω = γ₁ ∗ ω₁` (`γ₁ ∈ Θ`, `ω₁` supported on `{0} × ZMod 2 × G`) is unique
up to a shift by a point mass `E_{(0, m₀, 0)}` (`m₀ ∈ ZMod 2`) if and only if
`|κ| = √(σ' / σ) exp(-(m - m')² / (4(σ - σ')))` and there exists `g ∈ G` with either
`a g = 0 ∧ 0 < b g` or `0 < a g ∧ b g = 0`. -/
theorem factorization_unique_up_to_zmodTwo_shift_iff
    {G : Type*} [AddCommGroup G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {σ σ' m m' κ : ℝ} (hσ' : 0 < σ') (hσ'σ : σ' < σ) (hκ_pos : 0 < |κ|)
    (hκ_le : |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ')))))
    {γ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure γ]
    (hγ : ∀ s n, γ.pontryaginCharFun (realZModTwoChar s n) =
      phiGaussianZModTwo σ σ' m m' κ s n)
    {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g)
    (hsum : ∑ g : G, (a g + b g) = 1)
    (hω_ne : ∀ y, (tauDiscreteMeasure a b).pontryaginCharFun y ≠ 0) :
    (∀ (γ₁ : Measure (ℝ × ZMod 2)) (ω₁ : Measure (ℝ × ZMod 2 × G)),
        InClassTheta γ₁ → IsProbabilityMeasure ω₁ → ω₁ {p | p.1 ≠ 0} = 0 →
        γ.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ tauDiscreteMeasure a b =
          γ₁.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ ω₁ →
        ∃ m₀ : ZMod 2,
          γ₁.map (fun p ↦ (p.1, p.2, (0 : G))) =
            γ.map (fun p ↦ (p.1, p.2, (0 : G))) ∗ Measure.dirac ((0 : ℝ), m₀, (0 : G)) ∧
          ω₁ = tauDiscreteMeasure a b ∗ Measure.dirac ((0 : ℝ), m₀, (0 : G))) ↔
      |κ| = Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ')))) ∧
        ∃ g : G, (a g = 0 ∧ 0 < b g) ∨ (0 < a g ∧ b g = 0) := by
  let ρ : ℝ := Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))
  have hκ_ne : κ ≠ 0 := abs_pos.mp hκ_pos
  have : IsProbabilityMeasure (tauDiscreteMeasure a b) :=
    isProbabilityMeasure_tauDiscreteMeasure ha hb hsum
  have : IsProbabilityMeasure (γ.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
    isProbabilityMeasure_map_embedRealZModTwo γ
  constructor
  · intro huniq
    have hκ_eq : |κ| = ρ := by
      rcases eq_or_lt_of_le hκ_le with heq | hlt
      · exact heq
      · exfalso
        let r : ℝ := (|κ| + ρ) / 2
        have hr_gt : |κ| < r := by dsimp only [r]; linarith
        have hr_lt : r < ρ := by dsimp only [r]; linarith
        have hr_pos : 0 < r := hκ_pos.trans hr_gt
        let c : ℝ := r / κ
        have hc_gt1 : 1 < |c| := by
          rw [show |c| = r / |κ| by dsimp only [c]; rw [abs_div, abs_of_pos hr_pos],
            one_lt_div hκ_pos]
          exact hr_gt
        have hc_inv_le1 : |c⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hc_gt1.le
        have hpos1 : 0 ≤ (1 + c⁻¹) / 2 := by linarith [(abs_le.mp hc_inv_le1).1]
        have hpos2 : 0 ≤ (1 - c⁻¹) / 2 := by linarith [(abs_le.mp hc_inv_le1).2]
        have hcκ_le : |c * κ| ≤ ρ := by
          rw [show c * κ = r from div_mul_cancel₀ r hκ_ne, abs_of_pos hr_pos]; exact hr_lt.le
        exact not_unique_shift_of_nonunit_factor hσ' hσ'σ hκ_pos hγ ha hb hsum huniq
          (div_ne_zero hr_pos.ne' hκ_ne) hc_gt1.ne' hcκ_le
          (fun g ↦ add_nonneg (mul_nonneg (ha g) hpos1) (mul_nonneg (hb g) hpos2))
          (fun g ↦ add_nonneg (mul_nonneg (hb g) hpos1) (mul_nonneg (ha g) hpos2))
    refine ⟨hκ_eq, ?_⟩
    by_contra hno
    push Not at hno
    let ratio : G → ℝ := fun g ↦ if a g + b g = 0 then 0 else |a g - b g| / (a g + b g)
    have hratio_lt1 : ∀ g : G, ratio g < 1 := fun g ↦ by
      dsimp only [ratio]
      split_ifs with h0
      · norm_num
      · have ha_pos : 0 < a g := lt_of_le_of_ne (ha g) fun ha0 ↦
          h0 (by linarith [hb g, (hno g).1 ha0.symm])
        have hb_pos : 0 < b g := lt_of_le_of_ne (hb g) fun hb0 ↦ (hno g).2 ha_pos hb0.symm
        rw [div_lt_one (by linarith), abs_lt]
        constructor <;> linarith
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty ratio
    have hM_nonneg : 0 ≤ M := by
      refine le_trans ?_ (Finset.le_sup' ratio (Finset.mem_univ (0 : G)))
      dsimp only [ratio]; split_ifs
      · exact le_rfl
      · exact div_nonneg (abs_nonneg _) (add_nonneg (ha 0) (hb 0))
    have hM_lt1 : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun g _ ↦ hratio_lt1 g
    let c : ℝ := (M + 1) / 2
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hc_lt1 : c < 1 := by dsimp only [c]; linarith
    have hM_le_c : M ≤ c := by dsimp only [c]; linarith
    have hcκ_le : |c * κ| ≤ ρ := by
      rw [abs_mul, abs_of_pos hc_pos, hκ_eq]
      have hρ_pos : 0 < ρ := by rw [← hκ_eq]; exact hκ_pos
      nlinarith
    have hdiff_le : ∀ g : G, |a g - b g| ≤ (a g + b g) * c := fun g ↦ by
      by_cases h0 : a g + b g = 0
      · have : a g = 0 := by linarith [ha g, hb g]
        have : b g = 0 := by linarith [ha g, hb g]
        simp [*]
      · have hpos : 0 < a g + b g := lt_of_le_of_ne (add_nonneg (ha g) (hb g)) (Ne.symm h0)
        have hle : ratio g ≤ c := (Finset.le_sup' ratio (Finset.mem_univ g)).trans hM_le_c
        dsimp only [ratio] at hle
        rw [ite_eq_right h0, div_le_iff₀ hpos] at hle
        linarith
    have hmix_nn : ∀ u v : ℝ, |u - v| ≤ (u + v) * c →
        0 ≤ u * ((1 + c⁻¹) / 2) + v * ((1 - c⁻¹) / 2) := fun u v hle ↦ by
      rw [show u * ((1 + c⁻¹) / 2) + v * ((1 - c⁻¹) / 2) = ((u + v) * c + (u - v)) / (2 * c) by
        field_simp [hc_pos.ne']; ring]
      exact div_nonneg (by linarith [(abs_le.mp hle).1]) (by positivity)
    exact not_unique_shift_of_nonunit_factor hσ' hσ'σ hκ_pos hγ ha hb hsum huniq
      hc_pos.ne' (by rw [abs_of_pos hc_pos]; exact hc_lt1.ne) hcκ_le
      (fun g ↦ hmix_nn (a g) (b g) (hdiff_le g))
      (fun g ↦ hmix_nn (b g) (a g) (by rw [abs_sub_comm, add_comm]; exact hdiff_le g))
  · rintro ⟨hκ_eq, g₀, hg₀⟩ γ₁ ω₁ hγ₁ hω₁_prob hω₁_supp hconv
    have : IsProbabilityMeasure ω₁ := hω₁_prob
    have : IsProbabilityMeasure γ₁ := ((inClassTheta_iff γ₁).mp hγ₁).1
    have : IsProbabilityMeasure (γ₁.map (fun p : ℝ × ZMod 2 ↦ (p.1, p.2, (0 : G)))) :=
      isProbabilityMeasure_map_embedRealZModTwo γ₁
    obtain ⟨c, hc_ne, hγ₁_char, hγ₁_eq, hω₁_eq⟩ :=
      factorization_unique_up_to_zmodTwo_signedMeasure_params hκ_pos hγ
        (tauDiscreteMeasure_supp a b) hω_ne hγ₁ hω₁_supp hconv
    have hσ : 0 ≤ σ := (hσ'.trans hσ'σ).le
    have hγ₁_mix : γ₁.toSignedMeasure = realZModTwoGaussianMix σ σ' m m' (c * κ) := by
      refine SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
      obtain ⟨⟨s, n⟩, rfl, -⟩ := existsUnique_realZModTwoChar χ
      rw [Measure.pontryaginCharFun_toSignedMeasure, hγ₁_char,
        realZModTwoGaussianMix_pontryaginCharFun hσ hσ'.le m m' (c * κ) s n]
    have hcκ_le : |c * κ| ≤ ρ := by
      rcases (isProb_realZModTwoGaussianMix_iff_of_ne_zero hσ hσ'.le m m'
          (mul_ne_zero hc_ne hκ_ne)).mp ⟨γ₁, inferInstance, hγ₁_mix⟩ with
        ⟨_, _, _, hle⟩ | ⟨heq, _, _⟩
      · exact hle
      · exact absurd heq.symm hσ'σ.ne
    have hc_le1 : |c| ≤ 1 := by
      have hκ_eq' : |κ| = ρ := hκ_eq
      rw [abs_mul, hκ_eq'] at hcκ_le
      nlinarith [show 0 < ρ by rw [← hκ_eq']; exact hκ_pos]
    have hsing := discrete_signed_sum_singleton
      (fun g ↦ a g * ((1 + c⁻¹) / 2) + b g * ((1 - c⁻¹) / 2))
      (fun g ↦ b g * ((1 + c⁻¹) / 2) + a g * ((1 - c⁻¹) / 2)) g₀
    have hnn0 : 0 ≤ a g₀ * ((1 + c⁻¹) / 2) + b g₀ * ((1 - c⁻¹) / 2) := by
      rw [← hsing.1, ← tauDiscreteMeasure_conv_zmodTwoSignedOnProd ha hb c⁻¹, ← hω₁_eq,
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)]
      exact measureReal_nonneg
    have hnn1 : 0 ≤ b g₀ * ((1 + c⁻¹) / 2) + a g₀ * ((1 - c⁻¹) / 2) := by
      rw [← hsing.2, ← tauDiscreteMeasure_conv_zmodTwoSignedOnProd ha hb c⁻¹, ← hω₁_eq,
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)]
      exact measureReal_nonneg
    have hcinv_le1 : |c⁻¹| ≤ 1 := by
      rw [abs_le]
      rcases hg₀ with ⟨ha0, hb_pos⟩ | ⟨ha_pos, hb0⟩
      · rw [ha0, zero_mul, zero_add] at hnn0; rw [ha0, zero_mul, add_zero] at hnn1
        constructor <;> linarith [nonneg_of_mul_nonneg_right hnn0 hb_pos,
          nonneg_of_mul_nonneg_right hnn1 hb_pos]
      · rw [hb0, zero_mul, add_zero] at hnn0; rw [hb0, zero_mul, zero_add] at hnn1
        constructor <;> linarith [nonneg_of_mul_nonneg_right hnn0 ha_pos,
          nonneg_of_mul_nonneg_right hnn1 ha_pos]
    have hc_ge1 : 1 ≤ |c| := by
      rw [abs_inv] at hcinv_le1; have hc_abs_pos : 0 < |c| := abs_pos.mpr hc_ne
      simpa [inv_mul_cancel₀ hc_abs_pos.ne'] using
        mul_le_mul_of_nonneg_right hcinv_le1 hc_abs_pos.le
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (le_antisymm hc_le1 hc_ge1) with rfl | rfl
    · refine ⟨0, ?_, ?_⟩ <;>
        rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_conv]
      · rw [hγ₁_eq, zmodTwoSignedOnProd_one]
      · rw [hω₁_eq, inv_one, zmodTwoSignedOnProd_one]
    · refine ⟨1, ?_, ?_⟩ <;>
        rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_conv]
      · rw [hγ₁_eq, zmodTwoSignedOnProd_neg_one]
      · rw [hω₁_eq, inv_neg, inv_one, zmodTwoSignedOnProd_neg_one]

end Proposition44

end Papers.arxiv_2405_20087

end
