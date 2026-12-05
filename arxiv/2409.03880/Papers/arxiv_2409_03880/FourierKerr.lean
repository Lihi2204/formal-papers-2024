module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis R. Menyuk, Pradyoth Shandilya, Logan
   Courtright, Grégory Moille, Kartik Srinivasan, "Multi-color solitons and frequency combs in
   microresonators", arXiv:2409.03880 (v1), https://arxiv.org/abs/2409.03880v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Azimuthal Fourier Analysis and Cubic Kerr Convolution on `AddCircle (2 * π)`

Azimuthal Fourier series synthesis, translation and carrier-modulation identities, and the
triple-product Kerr convolution theorem on the `2π`-periodic microresonator cavity
`AddCircle (2 * Real.pi)`.

## Main declarations

- `azimuthalMode`: the `m`-th azimuthal basis mode `exp (I * m * θ)` on `AddCircle (2 * Real.pi)`.
- `azimuthalSynth`: Fourier synthesis `∑' m : ℤ, X m * azimuthalMode m θ`.
- `kerrTripleConv`: the discrete triple convolution
  `∑' p : ℤ × ℤ, X (m + p.1 - p.2) * star (Y p.1) * Z p.2`.
- `azimuthalSynth_kerrTripleConv`: pointwise identity equating `f θ * star (g θ) * h θ` with the
  synthesis of `kerrTripleConv X Y Z`.
- `fourierCoeff_kerrTripleProd`: spectral identity equating `fourierCoeff (f * star g * h) m`
  with `kerrTripleConv (fourierCoeff f) (fourierCoeff g) (fourierCoeff h) m`.
- `fourierCoeff_comp_add`: azimuthal translation phase factor `fourier μ c * fourierCoeff f μ`.
- `fourierCoeff_mul_azimuthalMode`: frequency-shift identity `fourierCoeff g (μ - k)`.

## Source correspondence

- `menyuk_multi-color-solitons.tex` (`arXiv:2409.03880v1`): Eq. (3) (`eq:Eq03-FTdef`), the
  mode-to-azimuthal Kerr nonlinearity transformation between Eq. (1) (`eq:Eq01-LLE-mnd`) and
  Eq. (2) (`eq:Eq02-LLE-thd`), the co-moving frame Fourier relation following Eq. (6)
  (`eq:Eq06-LLE-final`), and the mode-domain linearization Eq. (10) (`eq:Eq10-B--linear`).

## Formalization Notes

- In `arXiv:2409.03880v1` (lines 126 and 144), the inline Fourier definition for `\bar{A}(\mu,t)`
  writes `\exp(i\mu\theta)` instead of `\exp(-i\mu\theta)` and omits `\mu` in
  `A(\mu,t) = \bar{A}(\mu,t)\exp(-i\omega_{\rm rep} t)`; `fourierCoeff_comp_add` proves the exact
  phase factor `fourier μ (ω_rep * t) = exp (I * μ * ω_rep * t)` for the reverse shift
  `a(φ) = \bar{a}(φ - ω_rep * t)`.
-/

public section

namespace Papers.arxiv_2409_03880

open scoped ComplexConjugate Papers.arxiv_2409_03880
open Complex MeasureTheory AddCircle Filter

/-- Canonical `2π`-periodic azimuthal coordinate of a microresonator cavity. -/
abbrev CavityAngle := AddCircle (2 * Real.pi)

/-- Positivity witness for the `2π` cavity circumference. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The `m`-th azimuthal Fourier mode `θ ↦ exp (i m θ)` on `CavityAngle`. -/
noncomputable def azimuthalMode (m : ℤ) (θ : CavityAngle) : ℂ :=
  fourier (T := 2 * Real.pi) m θ

@[simp]
theorem azimuthalMode_coe (m : ℤ) (x : ℝ) :
    azimuthalMode m (x : CavityAngle) = Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [azimuthalMode, fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  push_cast
  ring

@[simp]
theorem azimuthalMode_zero (θ : CavityAngle) : azimuthalMode 0 θ = 1 :=
  fourier_zero

@[simp]
theorem azimuthalMode_add (m n : ℤ) (θ : CavityAngle) :
    azimuthalMode (m + n) θ = azimuthalMode m θ * azimuthalMode n θ :=
  fourier_add

@[simp]
theorem azimuthalMode_neg (m : ℤ) (θ : CavityAngle) :
    azimuthalMode (-m) θ = star (azimuthalMode m θ) :=
  fourier_neg

@[simp]
theorem norm_azimuthalMode (m : ℤ) (θ : CavityAngle) :
    ‖azimuthalMode m θ‖ = 1 := by
  rw [azimuthalMode, fourier_apply, Circle.norm_coe]

theorem continuous_azimuthalMode (m : ℤ) : Continuous (azimuthalMode m) :=
  (fourier (T := 2 * Real.pi) m).continuous

/-- Azimuthal Fourier series synthesis `∑' m : ℤ, X m * exp (i m θ)`. -/
noncomputable def azimuthalSynth (X : ℤ → ℂ) (θ : CavityAngle) : ℂ :=
  ∑' m : ℤ, X m * azimuthalMode m θ

theorem azimuthalSynth_apply (X : ℤ → ℂ) (θ : CavityAngle) :
    azimuthalSynth X θ = ∑' m : ℤ, X m * azimuthalMode m θ := by rfl

/-- Termwise summability of `azimuthalSynth` under `ℓ¹(ℤ)` modal bounds. -/
theorem summable_azimuthalSynth {X : ℤ → ℂ} (hX : Summable (fun m ↦ ‖X m‖)) (θ : CavityAngle) :
    Summable (fun m ↦ X m * azimuthalMode m θ) := by
  refine Summable.of_norm ?_
  simpa [norm_mul, norm_azimuthalMode] using hX

/-- Linearity of `azimuthalSynth` under scalar multiplication. -/
theorem azimuthalSynth_const_mul (c : ℂ) (X : ℤ → ℂ) (θ : CavityAngle) :
    azimuthalSynth (fun m ↦ c * X m) θ = c * azimuthalSynth X θ := by
  simp only [azimuthalSynth, mul_assoc, tsum_mul_left]

/-- Linearity of `azimuthalSynth` under pointwise addition. -/
theorem azimuthalSynth_add {X Y : ℤ → ℂ}
    (hX : Summable (fun m ↦ ‖X m‖)) (hY : Summable (fun m ↦ ‖Y m‖)) (θ : CavityAngle) :
    azimuthalSynth (fun m ↦ X m + Y m) θ = azimuthalSynth X θ + azimuthalSynth Y θ := by
  simp only [azimuthalSynth, add_mul]
  exact (summable_azimuthalSynth hX θ).tsum_add (summable_azimuthalSynth hY θ)

/-- Shifting the azimuthal argument `θ ↦ azimuthalSynth Y (θ - c)` multiplies each mode `μ` by
`azimuthalMode μ (-c)`. -/
theorem azimuthalSynth_comp_sub (Y : ℤ → ℂ) (θ c : CavityAngle) :
    azimuthalSynth (fun μ : ℤ ↦ Y μ * azimuthalMode μ (-c)) θ = azimuthalSynth Y (θ - c) := by
  simp only [azimuthalSynth]
  refine tsum_congr fun μ ↦ ?_
  have hmode : azimuthalMode μ (-c) * azimuthalMode μ θ = azimuthalMode μ (θ - c) := by
    simp only [azimuthalMode, fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg,
      toCircle_add, Circle.coe_mul]
    ring
  calc
    Y μ * azimuthalMode μ (-c) * azimuthalMode μ θ =
        Y μ * (azimuthalMode μ (-c) * azimuthalMode μ θ) := by ring
    _ = Y μ * azimuthalMode μ (θ - c) := by rw [hmode]

/-- Shifting mode indices `μ ↦ Y (μ - k)` multiplies `azimuthalSynth Y θ` by
`azimuthalMode k θ`. -/
theorem azimuthalSynth_shift_index (Y : ℤ → ℂ) (k : ℤ) (θ : CavityAngle) :
    azimuthalSynth (fun μ : ℤ ↦ Y (μ - k)) θ = azimuthalSynth Y θ * azimuthalMode k θ := by
  simp only [azimuthalSynth]
  let e : ℤ ≃ ℤ := Equiv.addLeft k
  rw [← e.tsum_eq, ← tsum_mul_right]
  refine tsum_congr fun μ ↦ ?_
  simp only [e, Equiv.coe_addLeft, add_sub_cancel_left, azimuthalMode_add]
  ring

/-- The `m`-th Fourier coefficient of an `ℓ¹`-summable synthesis `azimuthalSynth X`
recovers `X m`. -/
@[simp]
theorem fourierCoeff_azimuthalSynth {X : ℤ → ℂ} (hX : Summable (fun m ↦ ‖X m‖)) (m : ℤ) :
    fourierCoeff (azimuthalSynth X) m = X m := by
  have hrew : azimuthalSynth X = fun θ : CavityAngle ↦ ∑' k : ℤ, fourier k θ • X k := by
    ext θ
    simp [azimuthalSynth, azimuthalMode, smul_eq_mul, mul_comm]
  rw [hrew, fourierCoeff_tsum_fourier_smul hX]

/-- Pointwise Fourier inversion `azimuthalSynth (fourierCoeff f) θ = f θ` for continuous
functions with summable Fourier coefficients. -/
theorem azimuthalSynth_fourierCoeff {f : C(CavityAngle, ℂ)}
    (hf : Summable (fourierCoeff f)) (θ : CavityAngle) :
    azimuthalSynth (fourierCoeff f) θ = f θ := by
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := f) hf θ
  have hrew : (fun m : ℤ ↦ fourierCoeff f m • fourier m θ) =
      (fun m : ℤ ↦ fourierCoeff f m * azimuthalMode m θ) := by
    ext m
    simp [azimuthalMode, smul_eq_mul]
  rw [hrew] at hsum
  exact hsum.tsum_eq

/-- Discrete triple-product Kerr convolution in mode space:
`(X * Ȳ * Z)_m = ∑_{n, p ∈ ℤ} X(m + n - p) \overline{Y(n)} Z(p)`. -/
noncomputable def kerrTripleConv (X Y Z : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑' p : ℤ × ℤ, X (m + p.1 - p.2) * star (Y p.1) * Z p.2

/-- Symmetric single-field Kerr mode convolution `∑_{n, p} A(m + n - p) \overline{A(n)} A(p)`. -/
noncomputable def kerrModeConv (A : ℤ → ℂ) (m : ℤ) : ℂ :=
  kerrTripleConv A A A m

private def tripleIndexEquiv : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ where
  toFun t := (t.1 + t.2.1 - t.2.2, t.2.1, t.2.2)
  invFun t := (t.1 - t.2.1 + t.2.2, t.2.1, t.2.2)
  left_inv t := by
    rcases t with ⟨m, n, p⟩
    dsimp
    ext <;> ring
  right_inv t := by
    rcases t with ⟨q, n, p⟩
    dsimp
    ext <;> ring

private theorem summable_triple_norm {X Y Z : ℤ → ℂ}
    (hX : Summable (fun m ↦ ‖X m‖)) (hY : Summable (fun m ↦ ‖Y m‖))
    (hZ : Summable (fun m ↦ ‖Z m‖)) :
    Summable (fun t : ℤ × ℤ × ℤ ↦ ‖X t.1 * star (Y t.2.1) * Z t.2.2‖) := by
  have hYZ : Summable (fun p : ℤ × ℤ ↦ ‖star (Y p.1)‖ * ‖Z p.2‖) :=
    (hY.mul_of_nonneg hZ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      (fun p ↦ congrArg (· * ‖Z p.2‖) (norm_star (Y p.1)).symm)
  have hXYZ : Summable (fun t : ℤ × ℤ × ℤ ↦ ‖X t.1‖ * (‖star (Y t.2.1)‖ * ‖Z t.2.2‖)) :=
    hX.mul_of_nonneg hYZ (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
  refine hXYZ.congr fun t ↦ ?_
  simp [mul_assoc]

private theorem summable_reindexed_triple_norm {X Y Z : ℤ → ℂ}
    (hX : Summable (fun m ↦ ‖X m‖)) (hY : Summable (fun m ↦ ‖Y m‖))
    (hZ : Summable (fun m ↦ ‖Z m‖)) :
    Summable (fun t : ℤ × ℤ × ℤ ↦ ‖X (t.1 + t.2.1 - t.2.2) * star (Y t.2.1) * Z t.2.2‖) :=
  (tripleIndexEquiv.summable_iff).mpr (summable_triple_norm hX hY hZ)

/-- Norm summability of the discrete triple Kerr convolution. -/
theorem summable_norm_kerrTripleConv {X Y Z : ℤ → ℂ}
    (hX : Summable (fun m ↦ ‖X m‖)) (hY : Summable (fun m ↦ ‖Y m‖))
    (hZ : Summable (fun m ↦ ‖Z m‖)) :
    Summable (fun m : ℤ ↦ ‖kerrTripleConv X Y Z m‖) := by
  have hre := summable_reindexed_triple_norm hX hY hZ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hre.prod
  exact norm_tsum_le_tsum_norm (hre.prod_factor m)

/-- Norm summability of the symmetric Kerr mode convolution `kerrModeConv A`. -/
theorem summable_norm_kerrModeConv {A : ℤ → ℂ} (hA : Summable (fun m ↦ ‖A m‖)) :
    Summable (fun m : ℤ ↦ ‖kerrModeConv A m‖) :=
  summable_norm_kerrTripleConv hA hA hA

/-- **Kerr Triple-Product Convolution Theorem (Synthesis Form)**:
For `ℓ¹`-summable mode sequences `X, Y, Z`, the pointwise product
`(azimuthalSynth X θ) * star (azimuthalSynth Y θ) * (azimuthalSynth Z θ)` equals the Fourier
synthesis of `kerrTripleConv X Y Z`. -/
theorem azimuthalSynth_kerrTripleConv {X Y Z : ℤ → ℂ}
    (hX : Summable (fun m ↦ ‖X m‖)) (hY : Summable (fun m ↦ ‖Y m‖))
    (hZ : Summable (fun m ↦ ‖Z m‖)) (θ : CavityAngle) :
    azimuthalSynth X θ * star (azimuthalSynth Y θ) * azimuthalSynth Z θ =
      azimuthalSynth (kerrTripleConv X Y Z) θ := by
  have hXθ : Summable (fun q ↦ X q * azimuthalMode q θ) := summable_azimuthalSynth hX θ
  have hYθ : Summable (fun n ↦ star (Y n) * azimuthalMode (-n) θ) := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_azimuthalMode] using hY
  have hZθ : Summable (fun p ↦ Z p * azimuthalMode p θ) := summable_azimuthalSynth hZ θ
  have hYstar : star (azimuthalSynth Y θ) = ∑' n : ℤ, star (Y n) * azimuthalMode (-n) θ := by
    rw [azimuthalSynth, Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [map_mul, ← Complex.star_def, azimuthalMode_neg]
  rw [azimuthalSynth, hYstar, azimuthalSynth]
  have hYZ_norm : Summable (fun p : ℤ × ℤ ↦ ‖Y p.1‖ * ‖Z p.2‖) :=
    hY.mul_of_nonneg hZ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hYZ : Summable (fun p : ℤ × ℤ ↦
      (star (Y p.1) * azimuthalMode (-p.1) θ) * (Z p.2 * azimuthalMode p.2 θ)) :=
    hYZ_norm.of_norm_bounded fun p ↦ by simp
  have hprodYZ :
      (∑' n : ℤ, star (Y n) * azimuthalMode (-n) θ) * (∑' p : ℤ, Z p * azimuthalMode p θ) =
        ∑' p : ℤ × ℤ, (star (Y p.1) * azimuthalMode (-p.1) θ) * (Z p.2 * azimuthalMode p.2 θ) :=
    hYθ.tsum_mul_tsum hZθ hYZ
  have hXYZ : Summable (fun t : ℤ × ℤ × ℤ ↦
      (X t.1 * azimuthalMode t.1 θ) *
        ((star (Y t.2.1) * azimuthalMode (-t.2.1) θ) * (Z t.2.2 * azimuthalMode t.2.2 θ))) := by
    refine (summable_triple_norm hX hY hZ).of_norm_bounded fun t ↦ ?_
    simp [mul_assoc]
  rw [mul_assoc, hprodYZ, hXθ.tsum_mul_tsum hYZ hXYZ]
  have hre :
      (∑' t : ℤ × ℤ × ℤ, (X t.1 * azimuthalMode t.1 θ) *
        ((star (Y t.2.1) * azimuthalMode (-t.2.1) θ) * (Z t.2.2 * azimuthalMode t.2.2 θ))) =
      ∑' t : ℤ × ℤ × ℤ,
        (X (t.1 + t.2.1 - t.2.2) * star (Y t.2.1) * Z t.2.2) * azimuthalMode t.1 θ := by
    rw [← tripleIndexEquiv.tsum_eq]
    refine tsum_congr fun t ↦ ?_
    rcases t with ⟨m, n, p⟩
    dsimp [tripleIndexEquiv]
    have hmode : azimuthalMode (m + n - p) θ * (azimuthalMode (-n) θ * azimuthalMode p θ) =
        azimuthalMode m θ := by
      rw [← azimuthalMode_add, ← azimuthalMode_add]
      congr 1
      ring
    calc
      (X (m + n - p) * azimuthalMode (m + n - p) θ) *
          ((star (Y n) * azimuthalMode (-n) θ) * (Z p * azimuthalMode p θ))
        = (X (m + n - p) * star (Y n) * Z p) *
            (azimuthalMode (m + n - p) θ * (azimuthalMode (-n) θ * azimuthalMode p θ)) := by
          ring
      _ = (X (m + n - p) * star (Y n) * Z p) * azimuthalMode m θ := by rw [hmode]
  rw [hre]
  have hre_summable : Summable (fun t : ℤ × ℤ × ℤ ↦
      (X (t.1 + t.2.1 - t.2.2) * star (Y t.2.1) * Z t.2.2) * azimuthalMode t.1 θ) := by
    refine (summable_reindexed_triple_norm hX hY hZ).of_norm_bounded fun t ↦ ?_
    simp
  rw [hre_summable.tsum_prod, azimuthalSynth]
  refine tsum_congr fun m ↦ ?_
  rw [kerrTripleConv, ← tsum_mul_right]

/-- Single-field Kerr synthesis identity:
`azimuthalSynth A θ * star (azimuthalSynth A θ) * azimuthalSynth A θ =
  azimuthalSynth (kerrModeConv A) θ`. -/
theorem azimuthalSynth_kerrModeConv {A : ℤ → ℂ} (hA : Summable (fun m ↦ ‖A m‖))
    (θ : CavityAngle) :
    azimuthalSynth A θ * star (azimuthalSynth A θ) * azimuthalSynth A θ =
      azimuthalSynth (kerrModeConv A) θ :=
  azimuthalSynth_kerrTripleConv hA hA hA θ

/-- **Kerr Triple-Product Convolution Theorem (Spectral Form)**:
For continuous periodic functions `f, g, h` with `ℓ¹`-summable Fourier coefficients, the `m`-th
Fourier coefficient of `θ ↦ f θ * star (g θ) * h θ` equals
`kerrTripleConv (fourierCoeff f) (fourierCoeff g) (fourierCoeff h) m`. -/
theorem fourierCoeff_kerrTripleProd {f g h : C(CavityAngle, ℂ)}
    (hf : Summable (fun m ↦ ‖fourierCoeff f m‖))
    (hg : Summable (fun m ↦ ‖fourierCoeff g m‖))
    (hh : Summable (fun m ↦ ‖fourierCoeff h m‖)) (m : ℤ) :
    fourierCoeff (fun θ : CavityAngle ↦ f θ * star (g θ) * h θ) m =
      kerrTripleConv (fourierCoeff f) (fourierCoeff g) (fourierCoeff h) m := by
  have hf_sum : Summable (fourierCoeff f) := Summable.of_norm hf
  have hg_sum : Summable (fourierCoeff g) := Summable.of_norm hg
  have hh_sum : Summable (fourierCoeff h) := Summable.of_norm hh
  have hfun : (fun θ : CavityAngle ↦ f θ * star (g θ) * h θ) =
      azimuthalSynth (kerrTripleConv (fourierCoeff f) (fourierCoeff g) (fourierCoeff h)) := by
    ext θ
    rw [← azimuthalSynth_fourierCoeff hf_sum θ, ← azimuthalSynth_fourierCoeff hg_sum θ,
      ← azimuthalSynth_fourierCoeff hh_sum θ]
    exact azimuthalSynth_kerrTripleConv hf hg hh θ
  rw [hfun, fourierCoeff_azimuthalSynth (summable_norm_kerrTripleConv hf hg hh) m]

/-- Azimuthal translation `θ ↦ f (θ + c)` multiplies the `μ`-th Fourier coefficient by
`azimuthalMode μ c` (Haar translation invariance on `AddCircle (2 * π)`). -/
theorem fourierCoeff_comp_add (f : CavityAngle → ℂ) (c : CavityAngle) (μ : ℤ) :
    fourierCoeff (fun θ : CavityAngle ↦ f (θ + c)) μ =
      azimuthalMode μ c * fourierCoeff f μ := by
  simp only [fourierCoeff, azimuthalMode, smul_eq_mul]
  have hrewrite :
      (∫ θ : CavityAngle, fourier (-μ) θ * f (θ + c) ∂haarAddCircle) =
      fourier μ c * ∫ θ : CavityAngle, fourier (-μ) (θ + c) * f (θ + c) ∂haarAddCircle := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hshift : fourier (-μ) (θ + c) = fourier (-μ) θ * fourier (-μ) c := by
      simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
    have hchar : fourier μ c * fourier (-μ) (θ + c) = fourier (-μ) θ := by
      rw [hshift, ← mul_assoc, mul_comm (fourier μ c), mul_assoc, ← fourier_add,
        add_neg_cancel, fourier_zero, mul_one]
    calc
      fourier (-μ) θ * f (θ + c) = (fourier μ c * fourier (-μ) (θ + c)) * f (θ + c) := by
        rw [hchar]
      _ = fourier μ c * (fourier (-μ) (θ + c) * f (θ + c)) := by ring
  rw [hrewrite, integral_add_right_eq_self (fun θ : CavityAngle ↦ fourier (-μ) θ * f θ) c]

/-- Multiplying a periodic function `g` by the `k`-th azimuthal mode `azimuthalMode k` shifts its
Fourier coefficients by `k`: `fourierCoeff (g * azimuthalMode k) μ = fourierCoeff g (μ - k)`. -/
theorem fourierCoeff_mul_azimuthalMode (g : CavityAngle → ℂ) (k μ : ℤ) :
    fourierCoeff (fun θ : CavityAngle ↦ g θ * azimuthalMode k θ) μ =
      fourierCoeff g (μ - k) := by
  simp only [fourierCoeff, azimuthalMode, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hchar : fourier (-μ) θ * fourier k θ = fourier (-(μ - k)) θ := by
    rw [← fourier_add, neg_sub, add_comm, ← sub_eq_add_neg]
  calc
    fourier (-μ) θ * (g θ * fourier k θ) = (fourier (-μ) θ * fourier k θ) * g θ := by ring
    _ = fourier (-(μ - k)) θ * g θ := by rw [hchar]

end Papers.arxiv_2409_03880
