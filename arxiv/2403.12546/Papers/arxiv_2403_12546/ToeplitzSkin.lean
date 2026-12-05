module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Silvio Barandun, Erik Orvehed
   Hiltunen, Richard V. Craster, Habib Ammari, "A two-scale effective model for defect-induced
   localization transitions in non-Hermitian systems", arXiv:2403.12546 (v1),
   https://arxiv.org/abs/2403.12546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2403_12546.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Unperturbed Toeplitz Symbol, Winding Number, and Non-Hermitian Skin Effect

Parametric elliptical parameterization of the unperturbed Hatano-Nelson Toeplitz symbol,
circle winding number and Toeplitz Fredholm index characterization of the open skin-effect
region $\mathbb{W}$, diagonal similarity of the finite $N$-site Dirichlet Hatano-Nelson matrix
to a real symmetric tridiagonal matrix, exponential edge localization of finite-lattice
eigenmodes, reality of the finite-lattice spectrum, and containment of all unperturbed
finite-lattice eigenvalues inside $\mathbb{W}$.

## Main declarations

- `Papers.arxiv_2403_12546.toeplitzSymbol_exp_I`: Parametric ellipse formula
  $f_H(e^{i\theta}) = (v - 2\cosh\gamma\cos\theta) - i(2\sinh\gamma\sin\theta)$.
- `Papers.arxiv_2403_12546.mem_range_toeplitzSymbolCircle_iff`: Image of `UnitAddCircle` under
  `toeplitzSymbolCircle v γ` as the ellipse
  $\bigl(\frac{\mathrm{Re}\,z - v}{2\cosh\gamma}\bigr)^2 +
   \bigl(\frac{\mathrm{Im}\,z}{2\sinh\gamma}\bigr)^2 = 1$.
- `Papers.arxiv_2403_12546.circleWindingNumber_toeplitzSymbolCircle_sub_of_mem_skinRegion`:
  Circle winding number $+1$ around every point $z \in \mathbb{W}$ for $\gamma > 0$.
- `Papers.arxiv_2403_12546.index_continuousToeplitz_sub_of_mem_skinRegion`: Fredholm index
  $-1$ of $T_{f_H} - zI$ on Hardy space for every $z \in \mathbb{W}$ and $\gamma > 0$.
- `Papers.arxiv_2403_12546.circleWindingNumber_toeplitzSymbolCircle_sub_of_gt_one`: Zero
  circle winding number around every point strictly outside the closed ellipse.
- `Papers.arxiv_2403_12546.skinGaugeMatrix`: Diagonal similarity gauge matrix
  $S_N(\gamma) = \mathrm{diag}(e^{-\gamma j})_{0 \le j < N}$.
- `Papers.arxiv_2403_12546.hatanoNelsonMatrix_conj_skinGauge`: Similarity identity
  $S_N(-\gamma) H^{(N)}(V,\gamma) S_N(\gamma) = J^{(N)}(V)$.
- `Papers.arxiv_2403_12546.hatanoNelsonMatrix_eigenvector_iff`: Eigenvector correspondence
  $\psi_j = e^{-\gamma j}\phi_j$ showing boundary skin localization for $\gamma > 0$.
- `Papers.arxiv_2403_12546.hatanoNelsonMatrix_complex_eigenvalue_real`: Every complex
  eigenvalue of `hatanoNelsonMatrix N V γ` is real.
- `Papers.arxiv_2403_12546.unperturbed_hatanoNelsonMatrix_eigenvalue_mem_skinRegion`: Every
  real eigenvalue of the unperturbed $N$-site matrix lies inside $\mathbb{W}$ for $\gamma > 0$.

## Source correspondence

- `combined_for_arXiv.tex:140-145`: `toeplitzSymbol_exp_I`, `toeplitzSymbolCircle_apply_eq`,
  `mem_range_toeplitzSymbolCircle_iff`,
  `circleWindingNumber_toeplitzSymbolCircle_sub_of_mem_skinRegion`,
  `index_continuousToeplitz_sub_of_mem_skinRegion`,
  `circleWindingNumber_toeplitzSymbolCircle_sub_of_gt_one`, `real_mem_skinRegion_iff`,
  `real_mem_range_toeplitzSymbolCircle_iff`.
- `combined_for_arXiv.tex:188, 194`: `skinGaugeMatrix`, `hatanoNelsonMatrix_conj_skinGauge`,
  `hatanoNelsonMatrix_eigenvector_iff`, `hatanoNelsonMatrix_complex_eigenvalue_real`,
  `unperturbed_hatanoNelsonMatrix_eigenvalue_mem_skinRegion`.

## Formalization Notes

See `README.md#formalization-notes` for the orientation convention of `circleWindingNumber`
(winding number $+1$ and Toeplitz Fredholm index $-1$ on $\mathbb{W}$ for $\gamma > 0$).
-/

namespace Papers.arxiv_2403_12546

public section

/-! ### Parametric Ellipse Formula for the Unperturbed Toeplitz Symbol -/

/-- Parametric evaluation of the unperturbed Toeplitz symbol on the unit circle:
$f_H(e^{i\theta}) = (v - 2\cosh\gamma\cos\theta) - i(2\sinh\gamma\sin\theta)$. -/
theorem toeplitzSymbol_exp_I (v γ θ : ℝ) :
    toeplitzSymbol v γ (Complex.exp (θ * Complex.I)) =
      ((v - 2 * Real.cosh γ * Real.cos θ : ℝ) : ℂ) -
        ((2 * Real.sinh γ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [toeplitzSymbol_apply, ← Complex.exp_neg]
  have hneg : -(↑θ * Complex.I) = ↑(-θ) * Complex.I := by
    push_cast
    ring
  rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, two_mul_cosh,
    two_mul_sinh]
  push_cast
  ring

/-- Evaluation of `toeplitzSymbolCircle v γ` at the canonical projection `(θ : UnitAddCircle)`
equals `toeplitzSymbol v γ (Complex.exp (2 * Real.pi * θ * Complex.I))`. -/
theorem toeplitzSymbolCircle_apply_eq (v γ θ : ℝ) :
    toeplitzSymbolCircle v γ (θ : UnitAddCircle) =
      toeplitzSymbol v γ (Complex.exp (2 * Real.pi * θ * Complex.I)) := by
  rw [toeplitzSymbolCircle_apply, toeplitzSymbol_apply, fourier_coe_apply, fourier_coe_apply,
    ← Complex.exp_neg]
  have h1 : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑θ / ↑(1 : ℝ) =
      2 * ↑Real.pi * ↑θ * Complex.I := by
    push_cast
    ring
  have h2 : 2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑θ / ↑(1 : ℝ) =
      -(2 * ↑Real.pi * ↑θ * Complex.I) := by
    push_cast
    ring
  rw [h1, h2]

private lemma toeplitzSymbolCircle_coe_re_im (v γ θ : ℝ) :
    (toeplitzSymbolCircle v γ (θ : UnitAddCircle)).re =
      v - 2 * Real.cosh γ * Real.cos (2 * Real.pi * θ) ∧
    (toeplitzSymbolCircle v γ (θ : UnitAddCircle)).im =
      -(2 * Real.sinh γ * Real.sin (2 * Real.pi * θ)) := by
  rw [toeplitzSymbolCircle_apply_eq]
  have harg : (2 * Real.pi * θ * Complex.I : ℂ) = ↑(2 * Real.pi * θ) * Complex.I := by
    push_cast
    ring
  rw [harg, toeplitzSymbol_exp_I]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub, add_zero]
  exact ⟨trivial, trivial⟩

/-- For $\gamma > 0$, the image of `UnitAddCircle` under `toeplitzSymbolCircle v γ` is the
ellipse $\bigl(\frac{\mathrm{Re}\,z - v}{2\cosh\gamma}\bigr)^2 +
\bigl(\frac{\mathrm{Im}\,z}{2\sinh\gamma}\bigr)^2 = 1$. -/
theorem mem_range_toeplitzSymbolCircle_iff {v γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    z ∈ Set.range (toeplitzSymbolCircle v γ) ↔
      ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 = 1 := by
  have hcosh : 2 * Real.cosh γ ≠ 0 := by linarith [Real.cosh_pos γ]
  have hsinh : 2 * Real.sinh γ ≠ 0 := by linarith [Real.sinh_pos_iff.mpr hγ]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨hre, him⟩ := toeplitzSymbolCircle_coe_re_im v γ θ
    rw [hre, him]
    have h1 : (v - 2 * Real.cosh γ * Real.cos (2 * Real.pi * θ) - v) / (2 * Real.cosh γ) =
        -Real.cos (2 * Real.pi * θ) := by
      field_simp [hcosh]
      ring
    have h2 : -(2 * Real.sinh γ * Real.sin (2 * Real.pi * θ)) / (2 * Real.sinh γ) =
        -Real.sin (2 * Real.pi * θ) := by
      field_simp [hsinh]
    rw [h1, h2]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * θ)]
  · intro heq
    set a : ℝ := -(z.re - v) / (2 * Real.cosh γ)
    set b : ℝ := -z.im / (2 * Real.sinh γ)
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have ha2 : a ^ 2 = ((z.re - v) / (2 * Real.cosh γ)) ^ 2 := by
        dsimp [a]
        ring
      have hb2 : b ^ 2 = (z.im / (2 * Real.sinh γ)) ^ 2 := by
        dsimp [b]
        ring
      linarith
    have ha_le : a ≤ 1 := by nlinarith [sq_nonneg b]
    have ha_ge : -1 ≤ a := by nlinarith [sq_nonneg b]
    set φ₀ : ℝ := Real.arccos a
    have hcos₀ : Real.cos φ₀ = a := Real.cos_arccos ha_ge ha_le
    have hsin₀_sq : Real.sin φ₀ ^ 2 = b ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ₀]
    have hsin_cases : Real.sin φ₀ = b ∨ Real.sin φ₀ = -b := sq_eq_sq_iff_eq_or_eq_neg.mp hsin₀_sq
    have hex_φ : ∃ φ : ℝ, Real.cos φ = a ∧ Real.sin φ = b := by
      rcases hsin_cases with hpos | hneg
      · exact ⟨φ₀, hcos₀, hpos⟩
      · refine ⟨-φ₀, ?_, ?_⟩
        · rw [Real.cos_neg, hcos₀]
        · rw [Real.sin_neg, hneg, neg_neg]
    obtain ⟨φ, hcos, hsin⟩ := hex_φ
    refine ⟨((φ / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
    obtain ⟨hre, him⟩ := toeplitzSymbolCircle_coe_re_im v γ (φ / (2 * Real.pi))
    have h2pi : 2 * Real.pi * (φ / (2 * Real.pi)) = φ := by
      field_simp [Real.pi_ne_zero]
    rw [h2pi] at hre him
    rw [hcos] at hre
    rw [hsin] at him
    apply Complex.ext
    · rw [hre]
      dsimp [a]
      field_simp [hcosh]
      ring
    · rw [him]
      dsimp [b]
      field_simp [hsinh]

/-! ### Winding Number and Toeplitz Fredholm Index on the Skin-Effect Region -/

private lemma symbol_sub_ne_zero_of_notMem_range {v γ : ℝ} {z : ℂ}
    (hz : z ∉ Set.range (toeplitzSymbolCircle v γ)) (t : UnitAddCircle) :
    (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle z) t ≠ 0 := by
  rw [ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_ne_zero]
  exact fun ht ↦ hz ⟨t, ht⟩

private lemma circleWindingNumber_sub_eq_along_segment {v γ : ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {p : ℝ → ℂ} (hp_cont : ContinuousOn p s)
    (hp_range : ∀ r ∈ s, p r ∉ Set.range (toeplitzSymbolCircle v γ))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ s) (hr₂ : r₂ ∈ s) :
    TauCeti.circleWindingNumber
        (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle (p r₁)) =
      TauCeti.circleWindingNumber
        (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle (p r₂)) := by
  let f : Subtype (· ∈ s) → C(UnitAddCircle, ℂ) := fun x ↦
    toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle (p x.1)
  have hf_unit : ∀ x : Subtype (· ∈ s), IsUnit (f x) := fun x ↦
    (ContinuousMap.isUnit_iff_forall_ne_zero (f x)).mpr
      (symbol_sub_ne_zero_of_notMem_range (hp_range x.1 x.2))
  let g : Subtype (· ∈ s) → (C(UnitAddCircle, ℂ))ˣ := fun x ↦ (hf_unit x).unit
  have hval_uncurry : Continuous (fun q : Subtype (· ∈ s) × UnitAddCircle ↦ f q.1 q.2) := by
    have hp_sub : Continuous (fun x : Subtype (· ∈ s) ↦ p x.1) := hp_cont.domRestrict
    exact ((toeplitzSymbolCircle v γ).continuous.comp continuous_snd).sub
      (hp_sub.comp continuous_fst)
  have hf_cont : Continuous f :=
    ContinuousMap.continuous_of_continuous_uncurry f hval_uncurry
  have hfinv_cont : Continuous (fun x : Subtype (· ∈ s) ↦ (↑(g x)⁻¹ : C(UnitAddCircle, ℂ))) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hne : ∀ q : Subtype (· ∈ s) × UnitAddCircle, f q.1 q.2 ≠ 0 := fun q ↦
      symbol_sub_ne_zero_of_notMem_range (hp_range q.1.1 q.1.2) q.2
    refine (hval_uncurry.inv₀ hne).congr fun q ↦ ?_
    have hmul : (g q.1 : C(UnitAddCircle, ℂ)) q.2 * (↑(g q.1)⁻¹ : C(UnitAddCircle, ℂ)) q.2 = 1 :=
      congrArg (fun h : C(UnitAddCircle, ℂ) ↦ h q.2) (g q.1).val_inv
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hg_cont : Continuous g := Units.continuous_iff.mpr ⟨hf_cont, hfinv_cont⟩
  have hloc : IsLocallyConstant (fun x : Subtype (· ∈ s) ↦
      TauCeti.circleWindingNumber (g x : C(UnitAddCircle, ℂ))) :=
    TauCeti.isLocallyConstant_circleWindingNumber.comp_continuous hg_cont
  have hconn : IsPreconnected (Set.univ : Set (Subtype (· ∈ s))) :=
    (isPreconnected_iff_preconnectedSpace.mp hs).isPreconnected_univ
  exact hloc.apply_eq_of_isPreconnected hconn (Set.mem_univ ⟨r₁, hr₁⟩) (Set.mem_univ ⟨r₂, hr₂⟩)

private lemma circleWindingNumber_toeplitzSymbolCircle_sub_center {v γ : ℝ} (hγ : 0 < γ) :
    TauCeti.circleWindingNumber
      (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle (v : ℂ)) = 1 := by
  let a : C(UnitAddCircle, ℂ) :=
    ContinuousMap.const UnitAddCircle (-(Real.exp γ : ℂ)) * fourier (T := 1) 1
  let b : C(UnitAddCircle, ℂ) :=
    toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle (v : ℂ)
  have hlt : ∀ t : UnitAddCircle, ‖b t - a t‖ < ‖a t‖ := by
    intro t
    have hdiff : b t - a t = -((Real.exp (-γ) : ℂ) * fourier (T := 1) (-1) t) := by
      simp only [b, a, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
        ContinuousMap.const_apply, toeplitzSymbolCircle_apply]
      ring
    rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      fourier_apply, Circle.norm_coe, mul_one]
    have ha_norm : ‖a t‖ = Real.exp γ := by
      simp only [a, ContinuousMap.mul_apply, ContinuousMap.const_apply, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, fourier_apply, Circle.norm_coe,
        mul_one]
    rw [ha_norm]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [(TauCeti.circleWindingNumber_eq_of_norm_sub_lt hlt).2]
  have hc_ne : -(Real.exp γ : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero γ))
  rw [TauCeti.circleWindingNumber_mul (fun _ ↦ hc_ne) (TauCeti.fourier_apply_ne_zero 1),
    TauCeti.circleWindingNumber_const hc_ne, TauCeti.circleWindingNumber_fourier, zero_add]

/-- For $\gamma > 0$, `toeplitzSymbolCircle v γ` has winding number $+1$ around every point $z$
in the open skin-effect region $\mathbb{W}$. -/
theorem circleWindingNumber_toeplitzSymbolCircle_sub_of_mem_skinRegion
    {v γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ skinRegion v γ) :
    TauCeti.circleWindingNumber
      (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle z) = 1 := by
  let p : ℝ → ℂ := fun r ↦ (v : ℂ) + (r : ℂ) * (z - (v : ℂ))
  have hp_cont : Continuous p :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp_skin : ∀ r ∈ Set.Icc (0 : ℝ) 1, p r ∈ skinRegion v γ := by
    rintro r ⟨hr0, hr1⟩
    rw [mem_skinRegion_iff] at hz ⊢
    have hre : (p r).re - v = r * (z.re - v) := by
      simp [p]
    have him : (p r).im = r * z.im := by
      simp [p]
    rw [hre, him]
    have hquad : (r * (z.re - v) / (2 * Real.cosh γ)) ^ 2 + (r * z.im / (2 * Real.sinh γ)) ^ 2 =
        r ^ 2 * (((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2) := by
      ring
    rw [hquad]
    have hr_sq : r ^ 2 ≤ 1 := by nlinarith
    have hsum_nonneg :
        0 ≤ ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 := by
      positivity
    nlinarith
  have hp_range : ∀ r ∈ Set.Icc (0 : ℝ) 1, p r ∉ Set.range (toeplitzSymbolCircle v γ) := by
    intro r hr hmem
    have h1 := (mem_skinRegion_iff v γ (p r)).mp (hp_skin r hr)
    have h2 := (mem_range_toeplitzSymbolCircle_iff hγ (p r)).mp hmem
    linarith
  have heq := circleWindingNumber_sub_eq_along_segment (v := v) (γ := γ) isPreconnected_Icc
    hp_cont.continuousOn hp_range ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hp0 : p 0 = (v : ℂ) := by simp [p]
  have hp1 : p 1 = z := by simp [p]
  rw [hp0, hp1, circleWindingNumber_toeplitzSymbolCircle_sub_center hγ] at heq
  exact heq.symm

/-- For $\gamma > 0$ and every $z \in \mathbb{W}$, the shifted continuous Toeplitz operator
$T_{f_H} - zI$ on Hardy space is Fredholm of index $-1$. -/
theorem index_continuousToeplitz_sub_of_mem_skinRegion
    {v γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ skinRegion v γ) :
    (TauCeti.continuousToeplitz
      (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle z)).index = -1 := by
  have hz_notMem : z ∉ Set.range (toeplitzSymbolCircle v γ) := by
    intro hmem
    have h1 := (mem_skinRegion_iff v γ z).mp hz
    have h2 := (mem_range_toeplitzSymbolCircle_iff hγ z).mp hmem
    linarith
  rw [TauCeti.index_continuousToeplitz (symbol_sub_ne_zero_of_notMem_range hz_notMem),
    circleWindingNumber_toeplitzSymbolCircle_sub_of_mem_skinRegion hγ hz]

/-- For $\gamma > 0$, `toeplitzSymbolCircle v γ` has winding number `0` around every point $z$
strictly outside the closed skin-effect ellipse. -/
theorem circleWindingNumber_toeplitzSymbolCircle_sub_of_gt_one
    {v γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : 1 < ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2) :
    TauCeti.circleWindingNumber
      (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle z) = 0 := by
  have hz_ne_v : z ≠ (v : ℂ) := by
    rintro rfl
    simp at hz
    linarith
  have hnorm_pos : 0 < ‖z - (v : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_v)
  let p : ℝ → ℂ := fun r ↦ (v : ℂ) + (r : ℂ) * (z - (v : ℂ))
  have hp_cont : Continuous p :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp_out : ∀ r ∈ Set.Ici (1 : ℝ),
      1 < (((p r).re - v) / (2 * Real.cosh γ)) ^ 2 + ((p r).im / (2 * Real.sinh γ)) ^ 2 := by
    intro r hr
    rw [Set.mem_Ici] at hr
    have hre : (p r).re - v = r * (z.re - v) := by simp [p]
    have him : (p r).im = r * z.im := by simp [p]
    rw [hre, him]
    have hquad : (r * (z.re - v) / (2 * Real.cosh γ)) ^ 2 + (r * z.im / (2 * Real.sinh γ)) ^ 2 =
        r ^ 2 * (((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2) := by
      ring
    rw [hquad]
    have hr_sq : 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  have hp_range : ∀ r ∈ Set.Ici (1 : ℝ), p r ∉ Set.range (toeplitzSymbolCircle v γ) := by
    intro r hr hmem
    have h1 := hp_out r hr
    have h2 := (mem_range_toeplitzSymbolCircle_iff hγ (p r)).mp hmem
    linarith
  set r₀ : ℝ := max 1 ((2 * Real.cosh γ + 1) / ‖z - (v : ℂ)‖)
  have hr₀_ge_one : (1 : ℝ) ≤ r₀ := le_max_left _ _
  have hr₀_large : 2 * Real.cosh γ < ‖(v : ℂ) - p r₀‖ := by
    have hsub : (v : ℂ) - p r₀ = -((r₀ : ℂ) * (z - (v : ℂ))) := by
      simp [p]
    rw [hsub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hr₀_ge_one)]
    have hmul : 2 * Real.cosh γ + 1 ≤ r₀ * ‖z - (v : ℂ)‖ := by
      have hdiv := le_max_right (1 : ℝ) ((2 * Real.cosh γ + 1) / ‖z - (v : ℂ)‖)
      exact (div_le_iff₀ hnorm_pos).mp hdiv
    linarith
  have hwind_r₀ : TauCeti.circleWindingNumber
      (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle (p r₀)) = 0 := by
    let a : C(UnitAddCircle, ℂ) := ContinuousMap.const UnitAddCircle ((v : ℂ) - p r₀)
    let b : C(UnitAddCircle, ℂ) :=
      toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle (p r₀)
    have hlt : ∀ t : UnitAddCircle, ‖b t - a t‖ < ‖a t‖ := by
      intro t
      have hdiff : b t - a t =
          -(Real.exp γ : ℂ) * fourier (T := 1) 1 t -
            (Real.exp (-γ) : ℂ) * fourier (T := 1) (-1) t := by
        simp only [b, a, ContinuousMap.sub_apply, ContinuousMap.const_apply,
          toeplitzSymbolCircle_apply]
        ring
      have hle1 : ‖-(Real.exp γ : ℂ) * fourier (T := 1) 1 t‖ = Real.exp γ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          fourier_apply, Circle.norm_coe, mul_one]
      have hle2 : ‖(Real.exp (-γ) : ℂ) * fourier (T := 1) (-1) t‖ = Real.exp (-γ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          fourier_apply, Circle.norm_coe, mul_one]
      calc
        ‖b t - a t‖ ≤
            ‖-(Real.exp γ : ℂ) * fourier (T := 1) 1 t‖ +
              ‖(Real.exp (-γ) : ℂ) * fourier (T := 1) (-1) t‖ := by
          rw [hdiff]
          exact norm_sub_le _ _
        _ = Real.exp γ + Real.exp (-γ) := by rw [hle1, hle2]
        _ = 2 * Real.cosh γ := (two_mul_cosh γ).symm
        _ < ‖(v : ℂ) - p r₀‖ := hr₀_large
        _ = ‖a t‖ := rfl
    rw [(TauCeti.circleWindingNumber_eq_of_norm_sub_lt hlt).2]
    have hc_ne : (v : ℂ) - p r₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hr₀_large
      linarith [Real.cosh_pos γ]
    exact TauCeti.circleWindingNumber_const hc_ne
  have heq := circleWindingNumber_sub_eq_along_segment (v := v) (γ := γ) isPreconnected_Ici
    hp_cont.continuousOn hp_range Set.self_mem_Ici hr₀_ge_one
  have hp1 : p 1 = z := by simp [p]
  rw [hp1, hwind_r₀] at heq
  exact heq

/-- A real number $x \in \mathbb{R}$ belongs to the open skin-effect region $\mathbb{W}$ if and
only if $v - 2\cosh\gamma < x < v + 2\cosh\gamma$. -/
theorem real_mem_skinRegion_iff {v γ x : ℝ} (hγ : 0 < γ) :
    (x : ℂ) ∈ skinRegion v γ ↔ v - 2 * Real.cosh γ < x ∧ x < v + 2 * Real.cosh γ := by
  have _ := hγ
  have hcosh_pos : 0 < 2 * Real.cosh γ := by linarith [Real.cosh_pos γ]
  rw [mem_skinRegion_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hcosh_pos, div_lt_one hcosh_pos,
    abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A real number $x \in \mathbb{R}$ lies on the boundary curve
`Set.range (toeplitzSymbolCircle v γ)` if and only if $x = v + 2\cosh\gamma$ or
$x = v - 2\cosh\gamma$. -/
theorem real_mem_range_toeplitzSymbolCircle_iff {v γ x : ℝ} (hγ : 0 < γ) :
    (x : ℂ) ∈ Set.range (toeplitzSymbolCircle v γ) ↔
      x = v + 2 * Real.cosh γ ∨ x = v - 2 * Real.cosh γ := by
  have hcosh : 2 * Real.cosh γ ≠ 0 := by linarith [Real.cosh_pos γ]
  rw [mem_range_toeplitzSymbolCircle_iff hγ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [sq_eq_one_iff, div_eq_iff hcosh, div_eq_iff hcosh, one_mul, neg_one_mul]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-! ### Finite $N$-Site Dirichlet Hatano-Nelson Similarity, Spectrum, and Skin Localization -/

/-- Diagonal gauge transformation matrix $S_N(\gamma) = \mathrm{diag}(e^{-\gamma j})_{0 \le j < N}$
conjugating the finite $N$-site Hatano-Nelson matrix to a symmetric tridiagonal matrix. -/
noncomputable def skinGaugeMatrix (N : ℕ) (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ Real.exp (-γ * (i : ℕ))

theorem skinGaugeMatrix_def (N : ℕ) (γ : ℝ) :
    skinGaugeMatrix N γ = Matrix.diagonal fun i : Fin N ↦ Real.exp (-γ * (i : ℕ)) := by
  unfold skinGaugeMatrix
  rfl

@[simp]
theorem skinGaugeMatrix_apply (N : ℕ) (γ : ℝ) (i j : Fin N) :
    skinGaugeMatrix N γ i j = if i = j then Real.exp (-γ * (i : ℕ)) else 0 := by
  rw [skinGaugeMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem skinGaugeMatrix_neg_mul (N : ℕ) (γ : ℝ) :
    skinGaugeMatrix N (-γ) * skinGaugeMatrix N γ = 1 := by
  ext i j
  rw [skinGaugeMatrix_def, skinGaugeMatrix_def, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · rw [← Real.exp_add]
    have h0 : -(-γ) * (i : ℕ) + -γ * (i : ℕ) = 0 := by ring
    rw [h0, Real.exp_zero]
  · rfl

@[simp]
theorem skinGaugeMatrix_mul_neg (N : ℕ) (γ : ℝ) :
    skinGaugeMatrix N γ * skinGaugeMatrix N (-γ) = 1 := by
  simpa using skinGaugeMatrix_neg_mul N (-γ)

/-- Diagonal gauge similarity $S_N(-\gamma) H^{(N)}(V,\gamma) S_N(\gamma) = J^{(N)}(V)$
between the non-Hermitian finite $N$-site Hatano-Nelson matrix and the symmetric tridiagonal
matrix with diagonal $V$ and unit off-diagonals. -/
theorem hatanoNelsonMatrix_conj_skinGauge (N : ℕ) (V : Fin N → ℝ) (γ : ℝ) :
    skinGaugeMatrix N (-γ) * hatanoNelsonMatrix N V γ * skinGaugeMatrix N γ =
      symmetricTridiagonalMatrix N V := by
  ext i j
  rw [skinGaugeMatrix_def, skinGaugeMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    hatanoNelsonMatrix_apply, symmetricTridiagonalMatrix_apply]
  split_ifs with hij hsup hsub
  · rw [← hij]
    calc
      Real.exp (-(-γ) * (i : ℕ)) * V i * Real.exp (-γ * (i : ℕ)) =
          V i * (Real.exp (-(-γ) * (i : ℕ)) * Real.exp (-γ * (i : ℕ))) := by ring
      _ = V i * Real.exp (-(-γ) * (i : ℕ) + -γ * (i : ℕ)) := by rw [← Real.exp_add]
      _ = V i := by
        have h0 : -(-γ) * (i : ℕ) + -γ * (i : ℕ) = 0 := by ring
        rw [h0, Real.exp_zero, mul_one]
  · rw [← hsup, ← Real.exp_add, ← Real.exp_add]
    have h0 : -(-γ) * (i : ℕ) + γ + -γ * ((i : ℕ) + 1 : ℕ) = 0 := by
      push_cast
      ring
    rw [h0, Real.exp_zero]
  · rw [← hsub, ← Real.exp_add, ← Real.exp_add]
    have h0 : -(-γ) * ((j : ℕ) + 1 : ℕ) + -γ + -γ * (j : ℕ) = 0 := by
      push_cast
      ring
    rw [h0, Real.exp_zero]
  · ring

/-- Eigenvector correspondence between `hatanoNelsonMatrix N V γ` and
`symmetricTridiagonalMatrix N V`: $\psi$ is a $\mu$-eigenvector of $H^{(N)}(V,\gamma)$ if and
only if $\phi_j = e^{\gamma j}\psi_j$ is a $\mu$-eigenvector of $J^{(N)}(V)$, yielding the
exponential skin-localization profile $\psi_j = e^{-\gamma j}\phi_j$. -/
theorem hatanoNelsonMatrix_eigenvector_iff (N : ℕ) (V : Fin N → ℝ) (γ μ : ℝ) (ψ : Fin N → ℝ) :
    (ψ ≠ 0 ∧ (hatanoNelsonMatrix N V γ).mulVec ψ = μ • ψ) ↔
      ∃ φ : Fin N → ℝ, φ ≠ 0 ∧ (symmetricTridiagonalMatrix N V).mulVec φ = μ • φ ∧
        ∀ j : Fin N, ψ j = Real.exp (-γ * (j : ℕ)) * φ j := by
  constructor
  · rintro ⟨hψ0, hψ⟩
    refine ⟨(skinGaugeMatrix N (-γ)).mulVec ψ, ?_, ?_, ?_⟩
    · intro hφ0
      apply hψ0
      calc
        ψ = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec ψ := (Matrix.one_mulVec ψ).symm
        _ = (skinGaugeMatrix N γ * skinGaugeMatrix N (-γ)).mulVec ψ := by
          rw [skinGaugeMatrix_mul_neg]
        _ = (skinGaugeMatrix N γ).mulVec ((skinGaugeMatrix N (-γ)).mulVec ψ) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hφ0, Matrix.mulVec_zero]
    · calc
        (symmetricTridiagonalMatrix N V).mulVec ((skinGaugeMatrix N (-γ)).mulVec ψ) =
            (skinGaugeMatrix N (-γ) * hatanoNelsonMatrix N V γ * skinGaugeMatrix N γ).mulVec
              ((skinGaugeMatrix N (-γ)).mulVec ψ) := by
          rw [hatanoNelsonMatrix_conj_skinGauge]
        _ = ((skinGaugeMatrix N (-γ) * hatanoNelsonMatrix N V γ) *
              (skinGaugeMatrix N γ * skinGaugeMatrix N (-γ))).mulVec ψ := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (skinGaugeMatrix N (-γ)).mulVec ((hatanoNelsonMatrix N V γ).mulVec ψ) := by
          rw [skinGaugeMatrix_mul_neg, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = μ • (skinGaugeMatrix N (-γ)).mulVec ψ := by
          rw [hψ, Matrix.mulVec_smul]
    · intro j
      have hrec : ((skinGaugeMatrix N γ).mulVec ((skinGaugeMatrix N (-γ)).mulVec ψ)) j = ψ j := by
        rw [Matrix.mulVec_mulVec, skinGaugeMatrix_mul_neg, Matrix.one_mulVec]
      rw [← hrec, skinGaugeMatrix_def, Matrix.mulVec_diagonal]
  · rintro ⟨φ, hφ0, hφ, hprof⟩
    have hψ_eq : ψ = (skinGaugeMatrix N γ).mulVec φ := by
      ext j
      rw [hprof j, skinGaugeMatrix_def, Matrix.mulVec_diagonal]
    refine ⟨?_, ?_⟩
    · intro hψ0
      apply hφ0
      calc
        φ = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec φ := (Matrix.one_mulVec φ).symm
        _ = (skinGaugeMatrix N (-γ) * skinGaugeMatrix N γ).mulVec φ := by
          rw [skinGaugeMatrix_neg_mul]
        _ = (skinGaugeMatrix N (-γ)).mulVec ((skinGaugeMatrix N γ).mulVec φ) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [← hψ_eq, hψ0, Matrix.mulVec_zero]
    · calc
        (hatanoNelsonMatrix N V γ).mulVec ψ =
            ((1 : Matrix (Fin N) (Fin N) ℝ) * hatanoNelsonMatrix N V γ *
              skinGaugeMatrix N γ).mulVec φ := by
          rw [hψ_eq, Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = (skinGaugeMatrix N γ *
              (skinGaugeMatrix N (-γ) * hatanoNelsonMatrix N V γ * skinGaugeMatrix N γ)).mulVec
              φ := by
          rw [← skinGaugeMatrix_mul_neg N γ]
          simp only [Matrix.mul_assoc]
        _ = (skinGaugeMatrix N γ).mulVec ((symmetricTridiagonalMatrix N V).mulVec φ) := by
          rw [hatanoNelsonMatrix_conj_skinGauge, Matrix.mulVec_mulVec]
        _ = μ • ψ := by
          rw [hφ, Matrix.mulVec_smul, ← hψ_eq]

private lemma symmetricTridiagonalMatrix_isSymm (N : ℕ) (V : Fin N → ℝ) :
    (symmetricTridiagonalMatrix N V).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, symmetricTridiagonalMatrix_apply, symmetricTridiagonalMatrix_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hji : (j : ℕ) = (i : ℕ) := hij.symm
    have hfi : j = i := Fin.ext hji
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
      ite_eq_left_iff.mpr fun h ↦ absurd hji h, hfi]
  · have hji : (j : ℕ) ≠ (i : ℕ) := Ne.symm hij
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · have h2 : ¬(j : ℕ) + 1 = (i : ℕ) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1]

/-- Every complex eigenvalue $\mu \in \mathbb{C}$ of the finite $N$-site Dirichlet Hatano-Nelson
matrix `hatanoNelsonMatrix N V γ` is purely real ($\mathrm{Im}\,\mu = 0$). -/
theorem hatanoNelsonMatrix_complex_eigenvalue_real
    {N : ℕ} {V : Fin N → ℝ} {γ : ℝ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((hatanoNelsonMatrix N V γ).map Complex.ofReal)) μ) :
    μ.im = 0 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hμ
  obtain ⟨ψ, hψ_mem, hψ0⟩ := hμ
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hψ_mem
  let S : Matrix (Fin N) (Fin N) ℂ := (skinGaugeMatrix N γ).map Complex.ofReal
  let Sinv : Matrix (Fin N) (Fin N) ℂ := (skinGaugeMatrix N (-γ)).map Complex.ofReal
  let J : Matrix (Fin N) (Fin N) ℂ := (symmetricTridiagonalMatrix N V).map Complex.ofReal
  have hSSinv : S * Sinv = 1 := by
    change (skinGaugeMatrix N γ).map Complex.ofRealHom *
        (skinGaugeMatrix N (-γ)).map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, skinGaugeMatrix_mul_neg,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  have hconj : Sinv * (hatanoNelsonMatrix N V γ).map Complex.ofReal * S = J := by
    change (skinGaugeMatrix N (-γ)).map Complex.ofRealHom *
        (hatanoNelsonMatrix N V γ).map Complex.ofRealHom *
        (skinGaugeMatrix N γ).map Complex.ofRealHom =
      (symmetricTridiagonalMatrix N V).map Complex.ofRealHom
    rw [← Matrix.map_mul, ← Matrix.map_mul, hatanoNelsonMatrix_conj_skinGauge]
  let φ : Fin N → ℂ := Sinv.mulVec ψ
  have hφ0 : φ ≠ 0 := by
    intro h0
    apply hψ0
    calc
      ψ = (1 : Matrix (Fin N) (Fin N) ℂ).mulVec ψ := (Matrix.one_mulVec ψ).symm
      _ = (S * Sinv).mulVec ψ := by rw [hSSinv]
      _ = S.mulVec φ := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hJφ : J.mulVec φ = μ • φ := by
    calc
      J.mulVec φ =
          (Sinv * (hatanoNelsonMatrix N V γ).map Complex.ofReal * S).mulVec (Sinv.mulVec ψ) := by
        rw [hconj]
      _ = ((Sinv * (hatanoNelsonMatrix N V γ).map Complex.ofReal) * (S * Sinv)).mulVec ψ := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Sinv.mulVec (((hatanoNelsonMatrix N V γ).map Complex.ofReal).mulVec ψ) := by
        rw [hSSinv, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = μ • φ := by
        rw [hψ_mem, Matrix.mulVec_smul]
  have hquad_eq :
      ∑ i : Fin N, star (φ i) * (J.mulVec φ) i = μ * ∑ i : Fin N, star (φ i) * φ i := by
    have hterm : ∀ i : Fin N, star (φ i) * (J.mulVec φ) i = μ * (star (φ i) * φ i) := by
      intro i
      rw [hJφ, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  have hquad_herm :
      star (∑ i : Fin N, star (φ i) * (J.mulVec φ) i) =
        ∑ i : Fin N, star (φ i) * (J.mulVec φ) i := by
    simp only [star_sum, star_mul, star_star, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hJij : star (J i j) = J j i := by
      simp only [J, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
      exact congrArg Complex.ofReal
        (congrFun (congrFun (symmetricTridiagonalMatrix_isSymm N V) j) i)
    rw [hJij]
    ring
  have hnorm_sum : ∑ i : Fin N, star (φ i) * φ i = ∑ i : Fin N, ((‖φ i‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnorm_ne : ∑ i : Fin N, star (φ i) * φ i ≠ 0 := by
    rw [hnorm_sum, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hφ0
    have hpos : 0 < ‖φ i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    have hle : ‖φ i₀‖ ^ 2 ≤ ∑ i : Fin N, ‖φ i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖φ i‖) (Finset.mem_univ i₀)
    linarith
  have hstar_norm : star (∑ i : Fin N, star (φ i) * φ i) = ∑ i : Fin N, star (φ i) * φ i := by
    rw [hnorm_sum, ← Complex.ofReal_sum, Complex.star_def, Complex.conj_ofReal]
  have hstar_μ : star μ = μ := by
    have hmul : star μ * ∑ i : Fin N, star (φ i) * φ i = μ * ∑ i : Fin N, star (φ i) * φ i := by
      calc
        star μ * ∑ i : Fin N, star (φ i) * φ i =
            star (μ * ∑ i : Fin N, star (φ i) * φ i) := by rw [star_mul, hstar_norm, mul_comm]
        _ = star (∑ i : Fin N, star (φ i) * (J.mulVec φ) i) := by rw [hquad_eq]
        _ = ∑ i : Fin N, star (φ i) * (J.mulVec φ) i := hquad_herm
        _ = μ * ∑ i : Fin N, star (φ i) * φ i := hquad_eq
    exact mul_right_cancel₀ hnorm_ne hmul
  exact Complex.conj_eq_iff_im.mp hstar_μ

/-- For $\gamma > 0$, every real eigenvalue $E$ of the unperturbed finite $N$-site Hatano-Nelson
matrix `hatanoNelsonMatrix N (fun _ ↦ v) γ` satisfies $|E - v| \le 2 < 2\cosh\gamma$ and hence
lies strictly inside the open skin-effect region $\mathbb{W}$. -/
theorem unperturbed_hatanoNelsonMatrix_eigenvalue_mem_skinRegion
    {N : ℕ} {v γ E : ℝ} (hγ : 0 < γ)
    (hE : Module.End.HasEigenvalue (Matrix.toLin' (hatanoNelsonMatrix N (fun _ ↦ v) γ)) E) :
    (E : ℂ) ∈ skinRegion v γ := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hE
  obtain ⟨ψ, hψ_mem, hψ0⟩ := hE
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hψ_mem
  obtain ⟨φ, hφ0, hφ, -⟩ :=
    (hatanoNelsonMatrix_eigenvector_iff N (fun _ ↦ v) γ E ψ).mp ⟨hψ0, hψ_mem⟩
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hφ0
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N ↦ |φ i|) huniv_ne
  have hi₀_pos : 0 < |φ i₀| := lt_of_lt_of_le (abs_pos.mpr hi₁) (hi₀_max i₁ (Finset.mem_univ i₁))
  have hrow : (E - v) * φ i₀ =
      ∑ j ∈ Finset.univ.erase i₀, symmetricTridiagonalMatrix N (fun _ ↦ v) i₀ j * φ j := by
    have hmul : ((symmetricTridiagonalMatrix N (fun _ ↦ v)).mulVec φ) i₀ = E * φ i₀ :=
      congrFun hφ i₀
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      symmetricTridiagonalMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hmul
    linarith
  have hbound_sum :
      |∑ j ∈ Finset.univ.erase i₀, symmetricTridiagonalMatrix N (fun _ ↦ v) i₀ j * φ j| ≤
        2 * |φ i₀| := by
    let S : Finset (Fin N) :=
      (Finset.univ.erase i₀).filter fun j : Fin N ↦
        (i₀ : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i₀ : ℕ)
    have hsum_eq :
        ∑ j ∈ Finset.univ.erase i₀, symmetricTridiagonalMatrix N (fun _ ↦ v) i₀ j * φ j =
          ∑ j ∈ S, φ j := by
      dsimp only [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : (i₀ : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj).symm
      rw [symmetricTridiagonalMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      by_cases h1 : (i₀ : ℕ) + 1 = (j : ℕ)
      · have h2 : ¬(j : ℕ) + 1 = (i₀ : ℕ) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h, one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        by_cases h2 : (j : ℕ) + 1 = (i₀ : ℕ)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h, one_mul]
        · have hor : ¬((i₀ : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i₀ : ℕ)) := not_or.mpr ⟨h1, h2⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hor, zero_mul]
    have hcard : S.card ≤ 2 := by
      let S₁ : Finset (Fin N) := (Finset.univ.erase i₀).filter fun j ↦ (i₀ : ℕ) + 1 = (j : ℕ)
      let S₂ : Finset (Fin N) := (Finset.univ.erase i₀).filter fun j ↦ (j : ℕ) + 1 = (i₀ : ℕ)
      have hsub : S ⊆ S₁ ∪ S₂ := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hj1, h1 | h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj1, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj1, h2⟩)
      have hc₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        Fin.ext (by linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
      have hc₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        Fin.ext (by linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₁ S₂).trans (by omega))
    rw [hsum_eq]
    calc
      |∑ j ∈ S, φ j| ≤ ∑ j ∈ S, |φ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, |φ i₀| := Finset.sum_le_sum fun j _ ↦ hi₀_max j (Finset.mem_univ j)
      _ = (S.card : ℝ) * |φ i₀| := by simp
      _ ≤ 2 * |φ i₀| := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (abs_nonneg _)
  have habs_le : |E - v| ≤ 2 := by
    have hmul_le : |E - v| * |φ i₀| ≤ 2 * |φ i₀| := by
      rw [← abs_mul, hrow]
      exact hbound_sum
    exact le_of_mul_le_mul_right hmul_le hi₀_pos
  have hcosh_gt : 1 < Real.cosh γ := Real.one_lt_cosh.mpr hγ.ne'
  rw [real_mem_skinRegion_iff hγ]
  rw [abs_sub_le_iff] at habs_le
  constructor <;> linarith

/-- For $\gamma > 0$ and any $z \in \mathbb{C}$ off the boundary curve
`Set.range (toeplitzSymbolCircle v γ)`, the circle winding number of $f_H - z$ equals $+1$ if
and only if $z \in \mathbb{W}$, and is $0$ outside the closed ellipse (never negative). -/
theorem circleWindingNumber_toeplitzSymbolCircle_sub_eq_one_iff
    {v γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∉ Set.range (toeplitzSymbolCircle v γ)) :
    TauCeti.circleWindingNumber
        (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle z) = 1 ↔
      z ∈ skinRegion v γ := by
  have hne_one :
      ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 ≠ 1 := by
    intro heq
    exact hz ((mem_range_toeplitzSymbolCircle_iff hγ z).mpr heq)
  constructor
  · intro hw
    rcases lt_trichotomy
        (((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2) 1 with
      hlt | heq | hgt
    · exact (mem_skinRegion_iff v γ z).mpr hlt
    · exact absurd heq hne_one
    · have hw0 := circleWindingNumber_toeplitzSymbolCircle_sub_of_gt_one hγ hgt
      omega
  · exact circleWindingNumber_toeplitzSymbolCircle_sub_of_mem_skinRegion hγ

/-- Counterexample verification for the winding-number sign in `arXiv:2403.12546v1`: for
$\gamma > 0$ and any $z \in \mathbb{C}$ off the boundary curve
`Set.range (toeplitzSymbolCircle v γ)`, the circle winding number around $z$ is non-negative
(specifically $+1$ on $\mathbb{W}$ and $0$ outside), never negative. -/
theorem erratum_windingNumber_nonneg
    {v γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∉ Set.range (toeplitzSymbolCircle v γ)) :
    0 ≤ TauCeti.circleWindingNumber
      (toeplitzSymbolCircle v γ - ContinuousMap.const UnitAddCircle z) := by
  by_cases hmem : z ∈ skinRegion v γ
  · rw [circleWindingNumber_toeplitzSymbolCircle_sub_of_mem_skinRegion hγ hmem]
    decide
  · have hne_one :
        ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 ≠ 1 := fun heq ↦
      hz ((mem_range_toeplitzSymbolCircle_iff hγ z).mpr heq)
    have hnlt :
        ¬(((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 < 1) := fun hlt ↦
      hmem ((mem_skinRegion_iff v γ z).mpr hlt)
    have hgt :
        1 < ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 := by
      rcases lt_trichotomy
          (((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2) 1 with
        hlt | heq | hgt
      · exact absurd hlt hnlt
      · exact absurd heq hne_one
      · exact hgt
    rw [circleWindingNumber_toeplitzSymbolCircle_sub_of_gt_one hγ hgt]

end

end Papers.arxiv_2403_12546
