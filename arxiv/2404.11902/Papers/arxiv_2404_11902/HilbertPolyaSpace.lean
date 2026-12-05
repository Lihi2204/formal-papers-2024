module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2404_11902.HMinus

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Data.PNat.Equiv

/-!
# Fourier Transform, $\mathcal{H}_\cap$, and the Hilbert–Pólya Space $\mathcal{H}$

Formalization of $\mathcal{H}_\cap$, Poisson-summation decay of $Z\mathcal{H}_\cap$, and the
quotient operator $D_-$ on $\mathcal{H} = \mathcal{H}_- / Z\mathcal{H}_\cap$ from Section 1 of
Xian-Jin Li, *"On the spectrum of a differential operator on a Hilbert–Pólya space"*
(`arXiv:2404.11902`).

## Main declarations

* `fourier2Pi`, `fourier2Pi_even`, `fourier2Pi_even_eq_fourier`: the normalized Fourier transform
  $\mathfrak{F} f(y) = \int_{-\infty}^\infty f(x) e^{2\pi i x y} \, dx$.
* `IsHCap`, `HCap`: the subspace $\mathcal{H}_\cap \subset S(\mathbb{R})$ of even Schwartz
  functions vanishing at $0$ with vanishing mean $\mathfrak{F} f(0) = 0$.
* `zetaOp_mem_HMinus`, `zetaLinearHCap`, `ZImageHCap`: $Z$ maps $\mathcal{H}_\cap$ into
  $\mathcal{H}_-$ with range $Z\mathcal{H}_\cap$.
* `eulerDiffOp_zetaOp`, `eulerDiffLinear_mem_ZImageHCap`: $Z\mathcal{H}_\cap$ is invariant under
  the Euler differential operator $D$.
* `HilbertPolyaSpace`, `hilbertPolyaDiffOp`: the quotient space
  $\mathcal{H} = \mathcal{H}_- / Z\mathcal{H}_\cap$ and induced operator $D_-$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Fourier Transform $\mathfrak{F}$ and Subspace $\mathcal{H}_\cap$ -/

/-- The Fourier transform $\mathfrak{F} f(y) = \int_{-\infty}^\infty f(x) e^{2\pi i x y} \, dx$. -/
noncomputable def fourier2Pi (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ))

/-- Definitional unfolding for `fourier2Pi`. -/
theorem fourier2Pi_def (f : ℝ → ℂ) (y : ℝ) : fourier2Pi f y =
    ∫ x : ℝ, f x * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) := by rfl

/-- Evaluation of `fourier2Pi` at `0` reduces to the Lebesgue integral over `ℝ`. -/
theorem fourier2Pi_zero_eq_integral (f : ℝ → ℂ) : fourier2Pi f 0 = ∫ x : ℝ, f x := by
  simp [fourier2Pi]

/-- Identification of `fourier2Pi f y` with Mathlib's reflected Fourier integral `𝓕 f (-y)`. -/
theorem fourier2Pi_eq_fourierIntegral_neg (f : ℝ → ℂ) (y : ℝ) : fourier2Pi f y = 𝓕 f (-y) := by
  rw [fourier2Pi_def, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply', conj_trivial, mul_comm (f x)]
  congr 2; push_cast; ring

/-- For an even integrable function `f : ℝ → ℂ`, `fourier2Pi f` reduces to the cosine transform on
$(0, \infty)$. -/
theorem fourier2Pi_even {f : ℝ → ℂ} (heven : ∀ x : ℝ, f (-x) = f x) (hint : Integrable f) (y : ℝ) :
    fourier2Pi f y =
      2 * ∫ x in Set.Ioi (0 : ℝ), f x * Complex.cos (2 * Real.pi * (x : ℂ) * (y : ℂ)) := by
  let g : ℝ → ℂ := fun x ↦ f x * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ))
  have hg_int : Integrable g :=
    ((Real.fourierIntegral_convergent_iff (f := f) (-y)).mpr hint).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [g]; rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply',
          conj_trivial, smul_eq_mul, mul_comm]
        congr 2; push_cast; ring)
  rw [fourier2Pi_def, show ∫ x : ℝ, g x = (∫ x in Set.Ioi (0 : ℝ), g x) +
      (∫ x in Set.Iic (0 : ℝ), g x) by
      simpa only [Set.compl_Ioi] using (integral_add_compl measurableSet_Ioi hg_int).symm,
    show ∫ x in Set.Iic (0 : ℝ), g x = ∫ x in Set.Ioi (0 : ℝ), g (-x) by
      rw [← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb measurableEmbedding_neg
        g (Set.Iic 0), show (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) by ext x; simp]
      exact setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici.symm,
    ← integral_add hg_int.integrableOn (hg_int.comp_neg).integrableOn, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
    dsimp only [g]; rw [heven x, ← mul_add, Complex.cos,
      show 2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) =
        (2 * Real.pi * (x : ℂ) * (y : ℂ)) * Complex.I by ring,
      show 2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) * (y : ℂ) =
        -(2 * Real.pi * (x : ℂ) * (y : ℂ)) * Complex.I by push_cast; ring]
    ring

/-- For an even function `f : ℝ → ℂ`, `fourier2Pi f y = 𝓕 f y`. -/
theorem fourier2Pi_even_eq_fourier {f : ℝ → ℂ} (heven : ∀ x : ℝ, f (-x) = f x) (y : ℝ) :
    fourier2Pi f y = 𝓕 f y := by
  rw [fourier2Pi_eq_fourierIntegral_neg, ← Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_comp_neg, funext heven]

/-- Membership predicate for $\mathcal{H}_\cap \subset S(\mathbb{R})$ of even Schwartz functions
$f$ with $f(0) = 0$ and $\mathfrak{F} f(0) = 0$. -/
def IsHCap (f : SchwartzMap ℝ ℂ) : Prop :=
  (∀ x : ℝ, f (-x) = f x) ∧ f 0 = 0 ∧ fourier2Pi f 0 = 0

/-- Definitional equality for `IsHCap`. -/
lemma isHCap_def (f : SchwartzMap ℝ ℂ) :
    IsHCap f = ((∀ x : ℝ, f (-x) = f x) ∧ f 0 = 0 ∧ fourier2Pi f 0 = 0) := by rfl

/-- Unfolding equivalence for `IsHCap`. -/
theorem isHCap_iff (f : SchwartzMap ℝ ℂ) :
    IsHCap f ↔ (∀ x : ℝ, f (-x) = f x) ∧ f 0 = 0 ∧ fourier2Pi f 0 = 0 := by rfl

/-- The subspace $\mathcal{H}_\cap$ as a $\mathbb{C}$-submodule of `SchwartzMap ℝ ℂ`. -/
def HCap : Submodule ℂ (SchwartzMap ℝ ℂ) where
  carrier := {f | IsHCap f}
  zero_mem' := ⟨fun _ ↦ rfl, rfl, by simp [fourier2Pi]⟩
  add_mem' {a b} ha hb := ⟨fun x ↦ by simp [ha.1 x, hb.1 x], by simp [ha.2.1, hb.2.1], by
    simpa [fourier2Pi_zero_eq_integral] using
      (integral_add (SchwartzMap.integrable a) (SchwartzMap.integrable b)).trans
        (by rw [← fourier2Pi_zero_eq_integral, ← fourier2Pi_zero_eq_integral, ha.2.2, hb.2.2,
          add_zero])⟩
  smul_mem' c f hf := ⟨fun x ↦ by simp [hf.1 x], by simp [hf.2.1], by
    simpa [fourier2Pi_zero_eq_integral] using (integral_const_mul c (f : ℝ → ℂ)).trans
      (by rw [← fourier2Pi_zero_eq_integral, hf.2.2, mul_zero])⟩

/-- Constructor for `HCap` from a proof of `IsHCap`. -/
def HCap.ofIsHCap (f : SchwartzMap ℝ ℂ) (hf : IsHCap f) : HCap := ⟨f, hf⟩

/-- Coercion of `HCap.ofIsHCap`. -/
@[simp] theorem HCap.ofIsHCap_coe (f : SchwartzMap ℝ ℂ) (hf : IsHCap f) :
    (HCap.ofIsHCap f hf : SchwartzMap ℝ ℂ) = f := by rfl

/-- Membership characterization for `HCap`. -/
@[simp] theorem HCap.mem_iff (f : SchwartzMap ℝ ℂ) : f ∈ HCap ↔ IsHCap f := by rfl

/-- Membership witness for any element of `HCap`. -/
theorem HCap.isHCap (f : HCap) : IsHCap (f : SchwartzMap ℝ ℂ) := f.2

/-! ### 2. Zeta Summation $Z : \mathcal{H}_\cap \to \mathcal{H}_-$ and Poisson Invariance -/

/-- Summability of `(n : ℝ) ^ (-2 : ℝ)` over `ℕ+`. -/
theorem summable_pnat_rpow_neg_two : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
  ((Real.summable_nat_rpow_inv.mpr one_lt_two).comp_injective PNat.coe_injective).congr
    fun n ↦ (Real.rpow_neg (Nat.cast_nonneg (n : ℕ)) 2).symm

/-- Uniform `(n : ℝ) ^ (-2)` bound on `n ^ k * iteratedDeriv k g (n * x)` for Schwartz `g` on
`[δ, ∞)`. -/
theorem summable_pnat_iteratedDeriv_schwartz (g : 𝓢(ℝ, ℂ)) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ+) (x : ℝ), δ ≤ x →
      ‖(n : ℂ) ^ k * iteratedDeriv k g ((n : ℝ) * x)‖ ≤ C * (n : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := g.decay (k + 2) k
  refine ⟨C / δ ^ (k + 2), div_pos hC0 (pow_pos hδ (k + 2)), fun n x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
  have hbound := hC ((n : ℝ) * x)
  rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    abs_of_pos (mul_pos hn_pos (hδ.trans_le hx))] at hbound
  have hpow : (n : ℝ) ^ (k + 2) * δ ^ (k + 2) ≤ ((n : ℝ) * x) ^ (k + 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hn_pos.le hδ.le) (mul_le_mul_of_nonneg_left hx hn_pos.le)
      (k + 2)
  have hderiv : (n : ℝ) ^ (k + 2) * δ ^ (k + 2) * ‖iteratedDeriv k g ((n : ℝ) * x)‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hbound
  have hdiv : ‖iteratedDeriv k g ((n : ℝ) * x)‖ ≤
      (C / δ ^ (k + 2)) * ((n : ℝ) ^ (k + 2))⁻¹ := by
    have hden : 0 < (n : ℝ) ^ (k + 2) * δ ^ (k + 2) := by positivity
    calc ‖iteratedDeriv k g ((n : ℝ) * x)‖
        ≤ C / ((n : ℝ) ^ (k + 2) * δ ^ (k + 2)) := (le_div_iff₀' hden).mpr hderiv
      _ = (C / δ ^ (k + 2)) * ((n : ℝ) ^ (k + 2))⁻¹ := by ring
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc (n : ℝ) ^ k * ‖iteratedDeriv k g ((n : ℝ) * x)‖
      ≤ (n : ℝ) ^ k * ((C / δ ^ (k + 2)) * ((n : ℝ) ^ (k + 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hdiv (pow_nonneg hn_pos.le k)
    _ = (C / δ ^ (k + 2)) * (n : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_two]
        field_simp [hn_pos.ne']
        rw [pow_add]

private lemma hasDerivAt_tsum_iteratedDeriv_schwartz (g : 𝓢(ℝ, ℂ)) (k : ℕ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ+, (n : ℂ) ^ k * iteratedDeriv k g ((n : ℝ) * z))
      (∑' n : ℕ+, (n : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) g ((n : ℝ) * x)) x := by
  obtain ⟨C, _, hC⟩ := summable_pnat_iteratedDeriv_schwartz g (k + 1) (half_pos hx)
  obtain ⟨C₀, _, hC₀⟩ := summable_pnat_iteratedDeriv_schwartz g k (half_pos hx)
  refine hasDerivAt_tsum_of_isPreconnected (summable_pnat_rpow_neg_two.mul_left C) isOpen_Ioi
    isPreconnected_Ioi (fun n y _ ↦ ?_) (fun n y hy ↦ hC n y (le_of_lt hy)) (half_lt_self hx)
    (Summable.of_norm_bounded (summable_pnat_rpow_neg_two.mul_left C₀)
      fun n ↦ hC₀ n x (le_of_lt (half_lt_self hx))) (half_lt_self hx)
  have hd : HasDerivAt (iteratedDeriv k (g : ℝ → ℂ)) (iteratedDeriv (k + 1) g ((n : ℝ) * y))
      ((n : ℝ) * y) := by
    rw [iteratedDeriv_succ]
    exact ((g.smooth (k + 1)).differentiable_iteratedDeriv' k ((n : ℝ) * y)).hasDerivAt
  exact ((hd.scomp y (by simpa using (hasDerivAt_id y).const_mul (n : ℝ))).const_mul
    ((n : ℂ) ^ k)).congr_deriv
    (by rw [Complex.real_smul, Complex.ofReal_natCast, pow_succ']; ring)

private lemma iteratedDeriv_zetaOp_schwartz (g : 𝓢(ℝ, ℂ)) (k : ℕ) : ∀ x : ℝ, 0 < x →
    iteratedDeriv k (zetaOp g) x = ∑' n : ℕ+, (n : ℂ) ^ k * iteratedDeriv k g ((n : ℝ) * x) := by
  induction k with
  | zero => intro x hx; simp [zetaOp_apply_pos hx]
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ,
      Filter.EventuallyEq.deriv_eq
        (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)) ih)]
    exact (hasDerivAt_tsum_iteratedDeriv_schwartz g k hx).deriv

private lemma contDiffOn_zetaOp_schwartz (g : 𝓢(ℝ, ℂ)) : ContDiffOn ℝ ∞ (zetaOp g) (Set.Ioi 0) :=
  contDiffOn_of_differentiableOn_deriv (n := ⊤) fun m _ x hx ↦
    ((hasDerivAt_tsum_iteratedDeriv_schwartz g m hx).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)) fun z hz ↦ by
        rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hz,
          iteratedDeriv_zetaOp_schwartz g m z hz])).differentiableWithinAt

private lemma bddAbove_Ici_one_zetaOp_schwartz (g : 𝓢(ℝ, ℂ)) (α : ℝ) (b : ℕ) :
    BddAbove (Set.range fun x : Set.Ici (1 : ℝ) ↦ x.1 ^ α * ‖iteratedDeriv b (zetaOp g) x.1‖) := by
  let M : ℕ := Nat.ceil (max α 0) + b + 2; obtain ⟨C, _, hC⟩ := g.decay M b
  refine ⟨C * ∑' n : ℕ+, (n : ℝ) ^ (-2 : ℝ), fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢
  have hx1 : (1 : ℝ) ≤ x.1 := x.2; have hx0 : 0 < x.1 := zero_lt_one.trans_le hx1
  rw [← hx, iteratedDeriv_zetaOp_schwartz g b x.1 hx0]
  have hterm : ∀ n : ℕ+,
      ‖(n : ℂ) ^ b * iteratedDeriv b g ((n : ℝ) * x.1)‖ ≤ x.1 ^ (-α) * C * (n : ℝ) ^ (-2 : ℝ) := by
    intro n; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr n.pos
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
    have hnx1 : (1 : ℝ) ≤ (n : ℝ) * x.1 := one_le_mul_of_one_le_of_one_le hn1 hx1
    have hbd := hC ((n : ℝ) * x.1)
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      abs_of_nonneg (zero_le_one.trans hnx1)] at hbd
    have hpow_le : x.1 ^ α * (n : ℝ) ^ b * (n : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) * x.1) ^ M := by
      calc x.1 ^ α * (n : ℝ) ^ b * (n : ℝ) ^ (2 : ℝ)
          = 1 * x.1 ^ α * (n : ℝ) ^ b * (n : ℝ) ^ (2 : ℝ) * 1 * 1 := by ring
        _ ≤ (n : ℝ) ^ (max α 0) * x.1 ^ (max α 0) * (n : ℝ) ^ b * (n : ℝ) ^ (2 : ℝ) *
              x.1 ^ (2 : ℝ) * x.1 ^ b := by
            gcongr
            · exact Real.one_le_rpow hn1 (le_max_right α 0)
            · exact le_max_left α 0
            · exact Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 2)
            · exact one_le_pow₀ hx1
        _ = ((n : ℝ) * x.1) ^ (max α 0 + (b : ℝ) + 2) := by
            rw [Real.mul_rpow hn0.le hx0.le, Real.rpow_add hn0, Real.rpow_add hn0,
              Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast, Real.rpow_natCast]
            ring
        _ ≤ ((n : ℝ) * x.1) ^ (M : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hnx1 ?_
            have := Nat.le_ceil (max α 0); dsimp [M]; push_cast; linarith
        _ = ((n : ℝ) * x.1) ^ M := Real.rpow_natCast _ M
    have hprod : x.1 ^ α * (n : ℝ) ^ b * (n : ℝ) ^ (2 : ℝ) * ‖iteratedDeriv b g ((n : ℝ) * x.1)‖ ≤
        C :=
      (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans hbd
    rw [norm_mul, norm_pow, Complex.norm_natCast, Real.rpow_neg hn0.le, Real.rpow_neg hx0.le]
    calc (n : ℝ) ^ b * ‖iteratedDeriv b g ((n : ℝ) * x.1)‖
        = (x.1 ^ α)⁻¹ * (x.1 ^ α * (n : ℝ) ^ b * (n : ℝ) ^ (2 : ℝ) *
            ‖iteratedDeriv b g ((n : ℝ) * x.1)‖) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
          field_simp [(Real.rpow_pos_of_pos hx0 α).ne', (Real.rpow_pos_of_pos hn0 2).ne']
      _ ≤ (x.1 ^ α)⁻¹ * C * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by gcongr
  have hsum : Summable fun n : ℕ+ ↦ x.1 ^ (-α) * C * (n : ℝ) ^ (-2 : ℝ) :=
    summable_pnat_rpow_neg_two.mul_left (x.1 ^ (-α) * C)
  have hsum_norm : Summable fun n : ℕ+ ↦ ‖(n : ℂ) ^ b * iteratedDeriv b g ((n : ℝ) * x.1)‖ :=
    Summable.of_norm_bounded hsum (fun n : ℕ+ ↦ by simpa using hterm n)
  exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hsum).trans_eq tsum_mul_left))
    (Real.rpow_nonneg hx0.le α)).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, one_mul])

private noncomputable def scaleSchwartz {t : ℝ} (ht : 0 < t) (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    { toFun := fun u ↦ t * u, invFun := fun u ↦ t⁻¹ * u,
      left_inv := fun u ↦ inv_mul_cancel_left₀ ht.ne' u,
      right_inv := fun u ↦ mul_inv_cancel_left₀ ht.ne' u,
      map_add' := fun u v ↦ mul_add t u v, map_smul' := fun r u ↦ by simp [smul_eq_mul]; ring,
      continuous_toFun := continuous_const.mul continuous_id,
      continuous_invFun := continuous_const.mul continuous_id } g

private lemma tsum_int_of_even_zero {f : ℝ → ℂ} (heven : ∀ x : ℝ, f (-x) = f x) (hf0 : f 0 = 0)
    (hsum : Summable (fun n : ℕ+ ↦ f n)) : ∑' n : ℤ, f n = 2 * ∑' n : ℕ+, f n := by
  have hpos : Summable (fun n : ℕ ↦ f ((n + 1 : ℤ) : ℝ)) :=
    (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum).congr fun n ↦ by simp
  have hsum_pos : ∑' n : ℕ, f ((n + 1 : ℤ) : ℝ) = ∑' n : ℕ+, f n :=
    (tsum_congr fun n : ℕ ↦ by simp).trans (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ f n))
  have hneg : (fun n : ℕ ↦ f ((-(n + 1 : ℤ) : ℤ) : ℝ)) = fun n : ℕ ↦ f ((n + 1 : ℤ) : ℝ) :=
    funext fun n ↦ by simp only [Int.cast_neg, heven]
  rw [tsum_of_add_one_of_neg_add_one (f := fun n : ℤ ↦ f n) hpos (hneg ▸ hpos),
    show f ((0 : ℤ) : ℝ) = 0 by simp [hf0], add_zero, hneg, hsum_pos, two_mul]

private lemma fourier_scaleSchwartz {t : ℝ} (ht : 0 < t) (g : 𝓢(ℝ, ℂ)) (y : ℝ) :
    𝓕 (scaleSchwartz ht g : ℝ → ℂ) y = (t : ℂ)⁻¹ * 𝓕 (g : ℝ → ℂ) (t⁻¹ * y) := by
  simp only [Real.fourier_eq', smul_eq_mul]
  have h2 : (∫ v : ℝ, Complex.exp (↑(-2 * π * inner ℝ v y) * I) * scaleSchwartz ht g v) =
      |t⁻¹| • ∫ u : ℝ, Complex.exp (↑(-2 * π * inner ℝ (t⁻¹ * u) y) * I) * g u := by
    refine Eq.trans ?_ (Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp (↑(-2 * π * inner ℝ (t⁻¹ * u) y) * I) * g u) t)
    congr 1 with v
    change Complex.exp _ * g (t * v) = Complex.exp (↑(-2 * π * inner ℝ (t⁻¹ * (t * v)) y) * I) *
      g (t * v)
    rw [inv_mul_cancel_left₀ ht.ne' v]
  rw [h2, abs_inv, abs_of_pos ht, Complex.real_smul, Complex.ofReal_inv]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [RCLike.inner_apply', conj_trivial]; congr 2; push_cast; ring

private lemma zetaOp_poisson_eq {g : 𝓢(ℝ, ℂ)} (hg : IsHCap g) {x : ℝ} (hx : 0 < x) :
    zetaOp g x = (x : ℂ)⁻¹ * zetaOp (fourier2Pi g) x⁻¹ := by
  obtain ⟨heven, hg0, hF0⟩ := hg
  have hpoisson := SchwartzMap.tsum_eq_tsum_fourier (scaleSchwartz hx g) 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpoisson
  have lhs_eq : (∑' n : ℤ, (scaleSchwartz hx g : ℝ → ℂ) n) = 2 * zetaOp g x := by
    obtain ⟨C, _, hC⟩ := summable_pnat_iteratedDeriv_schwartz g 0 hx
    rw [tsum_int_of_even_zero (fun u ↦ by simp [scaleSchwartz, heven (x * u)])
      (by simp [scaleSchwartz, hg0])
      (Summable.of_norm_bounded (summable_pnat_rpow_neg_two.mul_left C)
        fun n ↦ by simpa [scaleSchwartz, mul_comm x (n : ℝ)] using hC n x le_rfl),
      zetaOp_apply_pos hx]
    congr 1; refine tsum_congr fun n ↦ ?_; change g (x * n) = g (n * x); rw [mul_comm]
  have rhs_eq : (∑' n : ℤ, 𝓕 (scaleSchwartz hx g : ℝ → ℂ) n) =
      2 * ((x : ℂ)⁻¹ * zetaOp (fourier2Pi g) x⁻¹) := by
    obtain ⟨C, _, hC⟩ := summable_pnat_iteratedDeriv_schwartz
      (SchwartzMap.fourierTransformCLM ℂ g) 0 (inv_pos.mpr hx)
    have hevenF : ∀ u : ℝ, 𝓕 (g : ℝ → ℂ) (-u) = 𝓕 (g : ℝ → ℂ) u := fun u ↦ by
      rw [← fourier2Pi_even_eq_fourier heven (-u), ← fourier2Pi_even_eq_fourier heven u,
        fourier2Pi_def, fourier2Pi_def]
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only; rw [heven v]; congr 2; push_cast; ring
    rw [tsum_congr fun n : ℤ ↦ fourier_scaleSchwartz hx g n,
      tsum_int_of_even_zero (f := fun u : ℝ ↦ (x : ℂ)⁻¹ * 𝓕 (g : ℝ → ℂ) (x⁻¹ * u))
        (fun u ↦ by simp only [mul_neg, hevenF])
        (by rw [mul_zero, ← fourier2Pi_even_eq_fourier heven 0, hF0, mul_zero])
        (Summable.of_norm_bounded (summable_pnat_rpow_neg_two.mul_left (x⁻¹ * C)) fun n ↦ by
          have hbd := hC n x⁻¹ le_rfl
          simp only [pow_zero, one_mul, iteratedDeriv_zero,
            SchwartzMap.fourierTransformCLM_apply] at hbd
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le,
            mul_comm x⁻¹ (n : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hx.le)),
      zetaOp_apply_pos (inv_pos.mpr hx), tsum_mul_left]
    congr 1; refine congrArg ((x : ℂ)⁻¹ * ·) (tsum_congr fun n ↦ ?_)
    rw [fourier2Pi_even_eq_fourier heven ((n : ℝ) * x⁻¹), mul_comm (n : ℝ) x⁻¹]
  exact mul_left_cancel₀ two_ne_zero (lhs_eq.symm.trans (hpoisson.trans rhs_eq))

private lemma contDiffOn_real_inv_Ioi : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) :=
  fun _ ht ↦ (contDiffAt_inv (𝕜 := ℝ) (n := ∞) (ne_of_gt ht)).contDiffWithinAt

private lemma bddAbove_Ioc_zero_one_comp_inv :
    ∀ (b : ℕ) (H : ℝ → ℂ), ContDiffOn ℝ ∞ H (Set.Ioi 0) → (∀ (β : ℝ) (k : ℕ), BddAbove
      (Set.range fun y : Set.Ici (1 : ℝ) ↦ y.1 ^ β * ‖iteratedDeriv k H y.1‖)) → ∀ α : ℝ, BddAbove
        (Set.range fun x : Set.Ioc (0 : ℝ) 1 ↦
          x.1 ^ α * ‖iteratedDeriv b (fun t ↦ H t⁻¹) x.1‖) := by
  intro b; induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro H hH_smooth hH_bdd α; rcases b with _ | m
    · obtain ⟨M, hM⟩ := hH_bdd (-α) 0; refine ⟨M, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢
      rw [← hx, iteratedDeriv_zero, show x.1 ^ α = (x.1⁻¹) ^ (-α) by
        rw [Real.inv_rpow x.2.1.le, ← Real.rpow_neg x.2.1.le, neg_neg]]
      simpa only [iteratedDeriv_zero] using hM ⟨⟨x.1⁻¹, one_le_inv₀ x.2.1 |>.mpr x.2.2⟩, rfl⟩
    · have hH'_smooth : ContDiffOn ℝ ∞ (deriv H) (Set.Ioi 0) :=
        hH_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
      obtain ⟨M, hM⟩ := bddAbove_cpow_mul_iteratedDeriv_of_bdd
        (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0) (-2)
        (hH'_smooth.comp contDiffOn_real_inv_Ioi (fun _ ht ↦ inv_pos.mpr ht)) m α
        fun k hk ↦ ih k (Nat.lt_succ_of_le hk) (deriv H) hH'_smooth
          (fun β j ↦ by simpa only [iteratedDeriv_succ'] using hH_bdd β (j + 1))
          (α + -2 - (m - k : ℕ))
      refine ⟨M, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢
      have hderiv_ev : deriv (fun u : ℝ ↦ H u⁻¹) =ᶠ[𝓝 x.1]
          fun t : ℝ ↦ -((t : ℂ) ^ ((-2 : ℝ) : ℂ) * deriv H t⁻¹) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr x.2.1)) fun t ht ↦ by
          dsimp only
          rw [show (fun u : ℝ ↦ H u⁻¹) = H ∘ Inv.inv from rfl,
            (((contDiffAt_of_contDiffOn_Ioi hH_smooth (inv_pos.mpr ht) 1).differentiableAt
              (by simp)).hasDerivAt.scomp t (hasDerivAt_inv ht.ne')).deriv, Complex.real_smul,
            show ((-2 : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
            zpow_neg, zpow_ofNat]
          push_cast; ring
      rw [← hx, iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m,
        show (fun t : ℝ ↦ -((t : ℂ) ^ ((-2 : ℝ) : ℂ) * deriv H t⁻¹)) =
          -(fun t : ℝ ↦ (t : ℂ) ^ ((-2 : ℝ) : ℂ) * deriv H t⁻¹) from rfl,
        iteratedDeriv_neg, norm_neg]
      exact hM ⟨x, rfl⟩

private lemma bddAbove_Ioc_zero_one_zetaOp_HCap {g : 𝓢(ℝ, ℂ)} (hg : IsHCap g) (α : ℝ) (b : ℕ) :
    BddAbove (Set.range fun x : Set.Ioc (0 : ℝ) 1 ↦
      x.1 ^ α * ‖iteratedDeriv b (zetaOp g) x.1‖) := by
  let gHat : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ g
  have hzeta_eq : zetaOp (fourier2Pi g) = zetaOp gHat := by
    ext x; rcases le_or_gt x 0 with hx | hx
    · simp [hx]
    · simp only [zetaOp_apply_pos hx]; refine tsum_congr fun n ↦ ?_
      rw [fourier2Pi_even_eq_fourier hg.1]; rfl
  have hH_smooth : ContDiffOn ℝ ∞ (zetaOp (fourier2Pi g)) (Set.Ioi 0) :=
    hzeta_eq ▸ contDiffOn_zetaOp_schwartz gHat
  obtain ⟨M, hM⟩ := bddAbove_cpow_mul_iteratedDeriv_of_bdd
    (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0) (-1)
    (hH_smooth.comp contDiffOn_real_inv_Ioi (fun _ ht ↦ inv_pos.mpr ht)) b α fun k _ ↦
      bddAbove_Ioc_zero_one_comp_inv k (zetaOp (fourier2Pi g)) hH_smooth
        (fun β j ↦ hzeta_eq ▸ bddAbove_Ici_one_zetaOp_schwartz gHat β j) (α + -1 - (b - k : ℕ))
  refine ⟨M, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢
  have hev : zetaOp g =ᶠ[𝓝 x.1]
      fun t : ℝ ↦ (t : ℂ) ^ ((-1 : ℝ) : ℂ) * zetaOp (fourier2Pi g) t⁻¹ :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr x.2.1)) fun t ht ↦ by
      dsimp only
      rw [zetaOp_poisson_eq hg ht, show ((-1 : ℝ) : ℂ) = (-1 : ℤ) by norm_num,
        Complex.cpow_intCast, zpow_neg_one]
  rw [← hx, hev.iteratedDeriv_eq b]
  exact hM ⟨x, rfl⟩

/-- The zeta summation operator $Z$ maps $\mathcal{H}_\cap$ into $\mathcal{H}_-$. -/
theorem zetaOp_mem_HMinus : ∀ g ∈ HCap, IsHMinus (zetaOp g) := by
  intro g hg; rw [HCap.mem_iff] at hg
  rw [isHMinus_iff_rpow_mul_iteratedDeriv_bdd]
  refine ⟨fun _ hx ↦ zetaOp_apply_nonpos hx, contDiffOn_zetaOp_schwartz g, fun α b ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := bddAbove_Ioc_zero_one_zetaOp_HCap hg α b
  obtain ⟨M₂, hM₂⟩ := bddAbove_Ici_one_zetaOp_schwartz g α b
  refine ⟨max M₁ M₂, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢; rw [← hx]
  rcases le_or_gt x.1 1 with hx1 | hx1
  · exact (hM₁ ⟨⟨x.1, x.2, hx1⟩, rfl⟩).trans (le_max_left M₁ M₂)
  · exact (hM₂ ⟨⟨x.1, hx1.le⟩, rfl⟩).trans (le_max_right M₁ M₂)

/-- The zeta summation operator $Z$ as a $\mathbb{C}$-linear map from $\mathcal{H}_\cap$ into
$\mathcal{H}_-$. -/
noncomputable def zetaLinearHCap : HCap →ₗ[ℂ] HMinus where
  toFun g := HMinus.ofIsHMinus (zetaOp g.1) (zetaOp_mem_HMinus g.1 g.2)
  map_add' f g := by
    ext x
    simp only [HMinus.ofIsHMinus_apply, AddMemClass.coe_add, Pi.add_apply]
    change zetaOp (f.1 + g.1 : 𝓢(ℝ, ℂ)) x = zetaOp f.1 x + zetaOp g.1 x
    rcases le_or_gt x 0 with hx | hx
    · simp [hx]
    · rw [zetaOp_apply_pos hx, zetaOp_apply_pos hx, zetaOp_apply_pos hx]; simp only [add_apply]
      obtain ⟨Cf, _, hCf⟩ := summable_pnat_iteratedDeriv_schwartz f.1 0 hx
      obtain ⟨Cg, _, hCg⟩ := summable_pnat_iteratedDeriv_schwartz g.1 0 hx
      exact (Summable.of_norm_bounded (summable_pnat_rpow_neg_two.mul_left Cf)
        fun n ↦ by simpa using hCf n x le_rfl).tsum_add
        (Summable.of_norm_bounded (summable_pnat_rpow_neg_two.mul_left Cg)
          fun n ↦ by simpa using hCg n x le_rfl)
  map_smul' c f := by
    ext x
    simp only [HMinus.ofIsHMinus_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    change zetaOp (c • f.1 : 𝓢(ℝ, ℂ)) x = c * zetaOp f.1 x
    rcases le_or_gt x 0 with hx | hx
    · simp [hx]
    · rw [zetaOp_apply_pos hx, zetaOp_apply_pos hx]; simp only [smul_apply, smul_eq_mul]
      exact tsum_mul_left

/-- Pointwise evaluation of `zetaLinearHCap`. -/
@[simp] theorem zetaLinearHCap_apply (g : HCap) (x : ℝ) :
    zetaLinearHCap g x = zetaOp (g : SchwartzMap ℝ ℂ) x := by
  simp [zetaLinearHCap]

/-- The image $Z \mathcal{H}_\cap$ as a $\mathbb{C}$-submodule of $\mathcal{H}_-$. -/
noncomputable def ZImageHCap : Submodule ℂ HMinus := LinearMap.range zetaLinearHCap

/-- Membership characterization for `ZImageHCap`. -/
@[simp] theorem mem_ZImageHCap_iff (f : HMinus) :
    f ∈ ZImageHCap ↔ ∃ g ∈ HCap, (f : ℝ → ℂ) = zetaOp g := by
  refine ⟨fun ⟨g, h⟩ ↦ ⟨g.1, g.2, funext fun x ↦ by
    rw [← zetaLinearHCap_apply g x, h]⟩,
    fun ⟨g, hg, h⟩ ↦ ⟨HCap.ofIsHCap g ((HCap.mem_iff g).mp hg), HMinus.ext fun x ↦ by
      rw [zetaLinearHCap_apply, HCap.ofIsHCap_coe, ← h]⟩⟩

/-! ### 3. Invariance under $D$ and the Hilbert–Pólya Quotient Space $\mathcal{H}$ -/

/-- Commutation of the Euler differential operator $D$ with $Z$ on Schwartz functions. -/
theorem eulerDiffOp_zetaOp (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    eulerDiffOp (zetaOp g) x = zetaOp (eulerDiffOp g) x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [hx]
  · rw [eulerDiffOp_apply_pos hx, zetaOp_apply_pos hx,
      show deriv (zetaOp g) x = ∑' n : ℕ+, (n : ℂ) * deriv g ((n : ℝ) * x) by
        simpa only [iteratedDeriv_one, pow_one] using iteratedDeriv_zetaOp_schwartz g 1 x hx,
      ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [eulerDiffOp_apply_pos (mul_pos (Nat.cast_pos.mpr n.pos) hx)]; push_cast; ring

private lemma tendsto_schwartz_atTop_zero (h : 𝓢(ℝ, ℂ)) : Tendsto h atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := h.decay 1 0; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero :
      Tendsto (fun R : ℝ ↦ C * R⁻¹) atTop (𝓝 0)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ by
      have hbd := hC R; simp only [pow_one, Real.norm_eq_abs, abs_of_pos hR,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero] at hbd
      rw [mul_comm C R⁻¹, ← div_eq_inv_mul, le_div_iff₀ hR, mul_comm]; exact hbd)

private lemma integral_deriv_schwartz_eq_zero (h : 𝓢(ℝ, ℂ)) : ∫ x : ℝ, deriv h x = 0 := by
  let hneg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    { toFun := fun x : ℝ ↦ -x, invFun := fun x : ℝ ↦ -x, left_inv := neg_neg,
      right_inv := neg_neg, map_add' := neg_add, map_smul' := fun r x ↦ by simp,
      continuous_toFun := continuous_neg, continuous_invFun := continuous_neg } h
  have htend := intervalIntegral_tendsto_integral
    ((SchwartzMap.derivCLM ℂ ℂ h).integrable (μ := volume))
    tendsto_neg_atTop_atBot tendsto_id
  simp only [SchwartzMap.derivCLM_apply] at htend
  have hint_eq : (fun R : ℝ ↦ ∫ x in (-R)..id R, deriv h x) = fun R : ℝ ↦ h R - hneg R :=
    funext fun R ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h.hasDerivAt x)
      ((SchwartzMap.derivCLM ℂ ℂ h).continuous.intervalIntegrable (-R) R)
  rw [hint_eq] at htend
  exact (tendsto_nhds_unique htend
    ((tendsto_schwartz_atTop_zero h).sub (tendsto_schwartz_atTop_zero hneg))).trans (sub_self 0)

private noncomputable def mulNegIdDerivSchwartz (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ -(x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ g)

private lemma mulNegIdDerivSchwartz_apply (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    mulNegIdDerivSchwartz g x = -(x : ℂ) * deriv g x := by
  simp [mulNegIdDerivSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : (fun x : ℝ ↦ -(x : ℂ)).HasTemperateGrowth)]

/-- The subspace $Z\mathcal{H}_\cap \subset \mathcal{H}_-$ is invariant under $D$. -/
theorem eulerDiffLinear_mem_ZImageHCap {f : HMinus} (hf : f ∈ ZImageHCap) :
    eulerDiffLinear f ∈ ZImageHCap := by
  obtain ⟨g, hg, hfg⟩ := (mem_ZImageHCap_iff f).mp hf
  rw [HCap.mem_iff] at hg
  rw [mem_ZImageHCap_iff]; refine ⟨mulNegIdDerivSchwartz g, ?_, ?_⟩
  · rw [HCap.mem_iff, isHCap_iff]
    refine ⟨fun x ↦ ?_, by simp [mulNegIdDerivSchwartz_apply], ?_⟩
    · rw [mulNegIdDerivSchwartz_apply g (-x), mulNegIdDerivSchwartz_apply g x,
        show deriv g (-x) = -deriv g x by
          have hcomp := (g.hasDerivAt (-x)).scomp x (hasDerivAt_neg x)
          rw [show ((g : ℝ → ℂ) ∘ fun t : ℝ ↦ -t) = g from funext fun t ↦ hg.1 t] at hcomp
          have huniq := hcomp.unique (g.hasDerivAt x)
          rw [Complex.real_smul] at huniq; push_cast at huniq; linear_combination -huniq]
      push_cast; ring
    · rw [fourier2Pi_zero_eq_integral]
      let xg : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) g
      have hderiv_xg : ∀ x : ℝ, deriv xg x = g x + (x : ℂ) * deriv g x := fun x ↦ by
        rw [show (xg : ℝ → ℂ) = fun t : ℝ ↦ (t : ℂ) * g t from funext fun t ↦ by
          simp [xg, SchwartzMap.smulLeftCLM_apply_apply
            (by fun_prop : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth)]]
        have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g t) (1 * g x + (x : ℂ) * deriv g x) x :=
          ((hasDerivAt_id x).ofReal_comp.fun_mul (g.hasDerivAt x))
        rw [hd.deriv, one_mul]
      have hxg_int : Integrable (fun x : ℝ ↦ deriv xg x) volume :=
        ((SchwartzMap.derivCLM ℂ ℂ xg).integrable (μ := volume)).congr
          (Eventually.of_forall fun _ ↦ rfl)
      rw [show (fun x : ℝ ↦ mulNegIdDerivSchwartz g x) = fun x : ℝ ↦ g x - deriv xg x from
        funext fun x ↦ by rw [mulNegIdDerivSchwartz_apply, hderiv_xg x]; ring,
        integral_sub (SchwartzMap.integrable g) hxg_int,
        integral_deriv_schwartz_eq_zero xg, sub_zero, ← fourier2Pi_zero_eq_integral, hg.2.2]
  · ext x; rw [eulerDiffLinear_apply, hfg, eulerDiffOp_zetaOp]
    rcases le_or_gt x 0 with hx | hx
    · simp [hx]
    · simp only [zetaOp_apply_pos hx]; refine tsum_congr fun n ↦ ?_
      rw [eulerDiffOp_apply_pos (mul_pos (Nat.cast_pos.mpr n.pos) hx),
        mulNegIdDerivSchwartz_apply g ((n : ℝ) * x)]; ring

/-- The Hilbert–Pólya quotient space $\mathcal{H} = \mathcal{H}_- / Z\mathcal{H}_\cap$. -/
abbrev HilbertPolyaSpace : Type := HMinus ⧸ ZImageHCap

/-- The differential operator $D_-$ induced by $D$ on the Hilbert–Pólya space $\mathcal{H}$. -/
noncomputable def hilbertPolyaDiffOp : HilbertPolyaSpace →ₗ[ℂ] HilbertPolyaSpace :=
  Submodule.mapQ ZImageHCap ZImageHCap eulerDiffLinear
    (fun _ hf ↦ eulerDiffLinear_mem_ZImageHCap hf)

/-- Action of `hilbertPolyaDiffOp` on quotient cosets. -/
@[simp] theorem hilbertPolyaDiffOp_mk (f : HMinus) :
    hilbertPolyaDiffOp (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (eulerDiffLinear f) := by rfl

end Papers.arxiv_2404_11902
