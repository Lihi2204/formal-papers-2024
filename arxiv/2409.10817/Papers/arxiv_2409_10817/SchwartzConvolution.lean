module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.arxiv_2409_10817.MultiIndexDeriv
public import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv

/-!
# Schwartz Derivatives, Dominated Convolutions, and Tempered Derivatives

This module establishes the smoothness, differentiation, and $L^\infty$ bounds for convolutions
with Schwartz kernels, as well as the compatibility between classical `partialDeriv k` and
distributional derivatives `partialDerivDistr k` on `𝓢'(CoordinateSpace d, ℂ)` for
`arXiv:2409.10817v1`:

* `partialDerivSchwartz`: continuous linear operator $\partial^k$ on `𝓢(CoordinateSpace d, ℂ)`.
* `contDiff_schwartz_convolution`: convolution of a Schwartz kernel with an essentially bounded
  function is $C^\infty$.
* `partialDeriv_schwartz_convolution`, `norm_partialDeriv_schwartz_convolution_le`:
  $\partial^k (K \star g) = (\partial^k K) \star g$ and its $L^\infty$ bound
  $\|\partial^k K\|_{L^1} \|g\|_{L^\infty}$.
* `partialDerivDistr`: continuous linear operator $\partial^k$ on `𝓢'(CoordinateSpace d, F)`.
* `partialDerivDistr_apply`, `partialDerivDistr_toDistr_eq_partialDeriv`: duality identity
  $(\partial^k u, \varphi) = (-1)^{|k|} (u, \partial^k \varphi)$ and equality of weak/tempered
  and classical derivatives for bounded smooth functions.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal LineDeriv SchwartzMap

namespace Papers.arxiv_2409_10817

section SchwartzPartialDeriv

variable {d : ℕ}

/-- Iterated directional derivative of a Schwartz map along a coordinate word. -/
def partialDerivWordSchwartz :
    List (Fin d) → 𝓢(CoordinateSpace d, ℂ) →L[ℂ] 𝓢(CoordinateSpace d, ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | i :: is =>
      LineDeriv.lineDerivOpCLM ℂ 𝓢(CoordinateSpace d, ℂ)
        (EuclideanSpace.single i (1 : ℝ)) ∘L partialDerivWordSchwartz is

/-- Partial derivative $\partial^k K \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ of a Schwartz
function. -/
def partialDerivSchwartz (k : MultiIndex d) :
    𝓢(CoordinateSpace d, ℂ) →L[ℂ] 𝓢(CoordinateSpace d, ℂ) :=
  partialDerivWordSchwartz (multiIndexToWord k)

private theorem coe_partialDerivWordSchwartz (L : List (Fin d)) (K : 𝓢(CoordinateSpace d, ℂ)) :
    (partialDerivWordSchwartz L K : CoordinateSpace d → ℂ) =
      TauCeti.coordinateDeriv L (K : CoordinateSpace d → ℂ) := by
  induction L with
  | nil => ext x; simp [partialDerivWordSchwartz, TauCeti.coordinateDeriv_nil]
  | cons i is ih =>
    ext x
    change (∂_{EuclideanSpace.single i (1 : ℝ)} (partialDerivWordSchwartz is K)) x = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, ih, TauCeti.coordinateDeriv_cons]

/-- Pointwise evaluation of `partialDerivSchwartz k K` equals `partialDeriv k K`. -/
@[simp]
theorem coe_partialDerivSchwartz (k : MultiIndex d) (K : 𝓢(CoordinateSpace d, ℂ)) :
    (partialDerivSchwartz k K : CoordinateSpace d → ℂ) =
      partialDeriv k (K : CoordinateSpace d → ℂ) :=
  coe_partialDerivWordSchwartz (multiIndexToWord k) K

private theorem partialDerivWordSchwartz_perm {L₁ L₂ : List (Fin d)} (h : L₁.Perm L₂)
    (φ : 𝓢(CoordinateSpace d, ℂ)) :
    partialDerivWordSchwartz L₁ φ = partialDerivWordSchwartz L₂ φ := by
  ext x
  rw [coe_partialDerivWordSchwartz, coe_partialDerivWordSchwartz,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  exact congrFun ((h.map _).iteratedFDerivAlong_eq (φ.smooth ⊤) (by simp)) x

end SchwartzPartialDeriv

section SchwartzConvolution

variable {d : ℕ}

/-- Canonical `ℝ`-bilinear scalar multiplication `ℂ →L[ℝ] ℂ →L[ℝ] ℂ`. -/
private def lsmulR : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℂ ℂ).bilinearRestrictScalars ℝ

private theorem convolution_lsmulR_eq (f g : CoordinateSpace d → ℂ) :
    (f ⋆[lsmulR, volume] g) = (f ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) :=
  rfl

private theorem lsmulR_flip : lsmulR.flip = lsmulR := by
  ext a b
  exact mul_comm b a

/-- Every Schwartz function satisfies the unit-translate domination condition for
`MeasureTheory.contDiff_convolution_left_of_dominated`. -/
private theorem schwartz_iteratedFDeriv_dominated (K : 𝓢(CoordinateSpace d, ℂ)) (n : ℕ) :
    ∃ φ : CoordinateSpace d → ℝ, Integrable φ volume ∧
      ∀ z h : CoordinateSpace d, ‖h‖ ≤ 1 →
        ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) (z + h)‖ ≤ φ z := by
  let r : ℕ := d + 1
  obtain ⟨C₀, -, hC₀⟩ := K.decay 0 n
  obtain ⟨Cr, -, hCr⟩ := K.decay r n
  have hbd : ∀ w : CoordinateSpace d,
      (1 + ‖w‖) ^ r * ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) w‖ ≤
        (2 : ℝ) ^ r * (C₀ + Cr) := by
    intro w
    have hpow : (1 + ‖w‖) ^ r ≤ (2 : ℝ) ^ r * (1 + ‖w‖ ^ r) := by
      rcases le_total ‖w‖ 1 with hw | hw
      · calc (1 + ‖w‖) ^ r ≤ (1 + 1 : ℝ) ^ r := by gcongr
          _ = (2 : ℝ) ^ r * 1 := by ring
          _ ≤ (2 : ℝ) ^ r * (1 + ‖w‖ ^ r) := by
                gcongr; exact le_add_of_nonneg_right (by positivity)
      · calc (1 + ‖w‖) ^ r ≤ (‖w‖ + ‖w‖) ^ r := by gcongr
          _ = (2 : ℝ) ^ r * ‖w‖ ^ r := by rw [← two_mul, mul_pow]
          _ ≤ (2 : ℝ) ^ r * (1 + ‖w‖ ^ r) := by gcongr; exact le_add_of_nonneg_left zero_le_one
    have h0 : ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) w‖ ≤ C₀ := by
      simpa using hC₀ w
    have hr : ‖w‖ ^ r * ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) w‖ ≤ Cr := hCr w
    calc (1 + ‖w‖) ^ r * ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) w‖
        ≤ (2 : ℝ) ^ r * (1 + ‖w‖ ^ r) *
            ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) w‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ r * (‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) w‖ +
            ‖w‖ ^ r * ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) w‖) := by ring
      _ ≤ (2 : ℝ) ^ r * (C₀ + Cr) := mul_le_mul_of_nonneg_left (add_le_add h0 hr) (by positivity)
  let C : ℝ := (2 : ℝ) ^ r * ((2 : ℝ) ^ r * (C₀ + Cr))
  refine ⟨fun z ↦ C * (1 + ‖z‖) ^ (-(r : ℝ)), ?_, fun z h hh ↦ ?_⟩
  · have hlt : (Module.finrank ℝ (CoordinateSpace d) : ℝ) < (r : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast Nat.lt_succ_self d
    exact (integrable_one_add_norm hlt).const_mul C
  · have hzh : 1 + ‖z‖ ≤ 2 * (1 + ‖z + h‖) := by
      have htri : ‖z‖ ≤ ‖z + h‖ + ‖h‖ := by simpa using norm_sub_le (z + h) h
      linarith [norm_nonneg (z + h)]
    have hp1 : (1 + ‖z‖) ^ r ≤ (2 : ℝ) ^ r * (1 + ‖z + h‖) ^ r := by
      calc (1 + ‖z‖) ^ r ≤ (2 * (1 + ‖z + h‖)) ^ r :=
            pow_le_pow_left₀ (by positivity) hzh r
        _ = (2 : ℝ) ^ r * (1 + ‖z + h‖) ^ r := mul_pow _ _ _
    have hpos : 0 < (1 + ‖z‖) ^ r := pow_pos (by positivity) r
    have hbound : (1 + ‖z‖) ^ r * ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) (z + h)‖ ≤ C :=
      calc (1 + ‖z‖) ^ r * ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) (z + h)‖
          ≤ (2 : ℝ) ^ r * (1 + ‖z + h‖) ^ r *
              ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) (z + h)‖ :=
            mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)
        _ = (2 : ℝ) ^ r * ((1 + ‖z + h‖) ^ r *
              ‖iteratedFDeriv ℝ n (K : CoordinateSpace d → ℂ) (z + h)‖) := by ring
        _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * (C₀ + Cr)) :=
            mul_le_mul_of_nonneg_left (hbd (z + h)) (by positivity)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_mul_inv_iff₀ hpos, mul_comm]
    simpa [mul_comm] using hbound

/-- Convolution of a Schwartz kernel with an essentially bounded function is `C^∞`. -/
theorem contDiff_schwartz_convolution (K : 𝓢(CoordinateSpace d, ℂ))
    {g : CoordinateSpace d → ℂ} {M : ℝ} (hg_m : AEStronglyMeasurable g volume)
    (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M) :
    ContDiff ℝ ∞ ((K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) := by
  rw [← convolution_lsmulR_eq]
  exact MeasureTheory.contDiff_convolution_left_of_dominated lsmulR
    (K.smooth ⊤) (fun n _ ↦ schwartz_iteratedFDeriv_dominated K n) hg_m hg_b

/-- First coordinate derivative of `K ⋆ g` equals `(∂_i K) ⋆ g`. -/
private theorem fderiv_schwartz_convolution_single (K : 𝓢(CoordinateSpace d, ℂ))
    {g : CoordinateSpace d → ℂ} {M : ℝ} (hg_m : AEStronglyMeasurable g volume)
    (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M) (i : Fin d) (x : CoordinateSpace d) :
    TauCeti.coordinateDeriv [i]
        ((K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) x =
      ((TauCeti.coordinateDeriv [i] (K : CoordinateSpace d → ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ,
        volume] g) x := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  obtain ⟨φ, hφ_int, hφ_bd⟩ := schwartz_iteratedFDeriv_dominated K 1
  have hfd_dom : ∀ z h : CoordinateSpace d, ‖h‖ ≤ 1 →
      ‖fderiv ℝ (K : CoordinateSpace d → ℂ) (z + h)‖ ≤ φ z := by
    intro z h hh
    simpa [norm_iteratedFDeriv_one] using hφ_bd z h hh
  have hhas := MeasureTheory.hasFDerivAt_convolution_right_of_dominated (L := lsmulR)
    hg_m hg_b ((K.smooth ⊤).of_le (by simp)) K.integrable hφ_int hfd_dom x
  have hconv_eq : (g ⋆[lsmulR, volume] (K : CoordinateSpace d → ℂ)) =
      ((K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) := by
    rw [← lsmulR_flip, MeasureTheory.convolution_flip, convolution_lsmulR_eq]
  rw [hconv_eq] at hhas
  have hint : Integrable (fun t ↦
      (lsmulR.precompR (CoordinateSpace d)) (g t) (fderiv ℝ (K : CoordinateSpace d → ℂ) (x - t)))
      volume := by
    have hae : AEStronglyMeasurable (fun t ↦
        (lsmulR.precompR (CoordinateSpace d)) (g t) (fderiv ℝ (K : CoordinateSpace d → ℂ) (x - t)))
        volume :=
      (lsmulR.precompR (CoordinateSpace d)).aestronglyMeasurable_comp₂ hg_m
        ((((K.smooth ⊤).of_le (by simp)).continuous_fderiv one_ne_zero).comp
          ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
    refine ((hφ_int.comp_sub_left x).const_mul (‖lsmulR‖ * max M 0)).mono' hae ?_
    filter_upwards [hg_b] with t ht
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have hleM : ‖g t‖ ≤ max M 0 := ht.trans (le_max_left M 0)
    have hφ0 := hfd_dom (x - t) 0 (by simp)
    rw [add_zero] at hφ0
    have hL : ‖(lsmulR.precompR (CoordinateSpace d)) (g t)
        (fderiv ℝ (K : CoordinateSpace d → ℂ) (x - t))‖ ≤
        ‖lsmulR‖ * ‖g t‖ * ‖fderiv ℝ (K : CoordinateSpace d → ℂ) (x - t)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (lsmulR.le_opNorm (g t)) (norm_nonneg _))
    exact hL.trans (by gcongr)
  rw [hhas.fderiv, MeasureTheory.convolution_def]
  change ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)
      (∫ t, (lsmulR.precompR (CoordinateSpace d)) (g t)
        (fderiv ℝ (K : CoordinateSpace d → ℂ) (x - t)) ∂volume) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hint, MeasureTheory.convolution_eq_swap]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [lsmulR, TauCeti.coordinateDeriv_cons, mul_comm]

/-- Iterated partial derivative of `K ⋆ g` equals `(partialDerivSchwartz k K) ⋆ g`. -/
theorem partialDeriv_schwartz_convolution (K : 𝓢(CoordinateSpace d, ℂ))
    {g : CoordinateSpace d → ℂ} {M : ℝ} (hg_m : AEStronglyMeasurable g volume)
    (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M) (k : MultiIndex d) :
    partialDeriv k ((K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) =
      ((partialDerivSchwartz k K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ,
        volume] g) := by
  suffices h : ∀ (L : List (Fin d)) (K : 𝓢(CoordinateSpace d, ℂ)),
      TauCeti.coordinateDeriv L
          ((K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) =
        ((partialDerivWordSchwartz L K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ,
          volume] g) by
    exact h (multiIndexToWord k) K
  intro L K'
  induction L generalizing K' with
  | nil =>
    rw [TauCeti.coordinateDeriv_nil, partialDerivWordSchwartz, ContinuousLinearMap.id_apply]
  | cons i is ih =>
    rw [show partialDerivWordSchwartz (i :: is) K' =
        ∂_{EuclideanSpace.single i (1 : ℝ)} (partialDerivWordSchwartz is K') from rfl,
      show i :: is = [i] ++ is from rfl, TauCeti.coordinateDeriv_append, ih K']
    funext x
    rw [fderiv_schwartz_convolution_single (partialDerivWordSchwartz is K') hg_m hg_b i x]
    congr 1
    funext y
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Pointwise bound on `‖partialDeriv k (K ⋆ g) x‖` by `‖∂^k K‖_{L^1} * M`. -/
theorem norm_partialDeriv_schwartz_convolution_le (K : 𝓢(CoordinateSpace d, ℂ))
    {g : CoordinateSpace d → ℂ} {M : ℝ} (hg_m : AEStronglyMeasurable g volume)
    (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M) (k : MultiIndex d) (x : CoordinateSpace d) :
    ‖partialDeriv k ((K : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g) x‖ ≤
      (∫ t, ‖partialDeriv k (K : CoordinateSpace d → ℂ) t‖ ∂volume) * max M 0 := by
  rw [partialDeriv_schwartz_convolution K hg_m hg_b k, MeasureTheory.convolution_def]
  have hint_norm : Integrable (fun t ↦ ‖partialDeriv k (K : CoordinateSpace d → ℂ) t‖ * max M 0)
      volume :=
    ((partialDerivSchwartz k K).integrable.norm.mono'
      ((partialDerivSchwartz k K).continuous.norm.aestronglyMeasurable.congr
        (.of_forall fun t ↦ by simp [coe_partialDerivSchwartz]))
      (.of_forall fun t ↦ by simp [coe_partialDerivSchwartz])).mul_const (max M 0)
  have hle : ∀ᵐ t ∂volume,
      ‖(ContinuousLinearMap.lsmul ℂ ℂ (partialDerivSchwartz k K t)) (g (x - t))‖ ≤
        ‖partialDeriv k (K : CoordinateSpace d → ℂ) t‖ * max M 0 := by
    have hg_sub : ∀ᵐ t ∂volume, ‖g (x - t)‖ ≤ M :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg_b
    filter_upwards [hg_sub] with t ht
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, coe_partialDerivSchwartz]
    exact mul_le_mul_of_nonneg_left (ht.trans (le_max_left M 0)) (norm_nonneg _)
  exact (norm_integral_le_of_norm_le hint_norm hle).trans_eq (integral_mul_const _ _)

end SchwartzConvolution

section TemperedPartialDeriv

variable {d : ℕ}

/-- Iterated directional derivative on `𝓢'(CoordinateSpace d, F)` along a coordinate word. -/
def partialDerivWordDistr (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    List (Fin d) → 𝓢'(CoordinateSpace d, F) →L[ℂ] 𝓢'(CoordinateSpace d, F)
  | [] => ContinuousLinearMap.id ℂ _
  | i :: is =>
      LineDeriv.lineDerivOpCLM ℂ 𝓢'(CoordinateSpace d, F)
        (EuclideanSpace.single i (1 : ℝ)) ∘L partialDerivWordDistr F is

/-- Base case for `partialDerivWordDistr`. -/
@[simp]
theorem partialDerivWordDistr_nil (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    partialDerivWordDistr (d := d) F [] = ContinuousLinearMap.id ℂ _ :=
  rfl

/-- Cons step for `partialDerivWordDistr`. -/
theorem partialDerivWordDistr_cons (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (i : Fin d) (is : List (Fin d)) :
    partialDerivWordDistr (d := d) F (i :: is) =
      LineDeriv.lineDerivOpCLM ℂ 𝓢'(CoordinateSpace d, F)
        (EuclideanSpace.single i (1 : ℝ)) ∘L partialDerivWordDistr F is :=
  rfl

/-- Multi-index partial derivative $\partial^k u$ on `𝓢'(CoordinateSpace d, F)`. -/
def partialDerivDistr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : MultiIndex d) : 𝓢'(CoordinateSpace d, F) →L[ℂ] 𝓢'(CoordinateSpace d, F) :=
  partialDerivWordDistr F (multiIndexToWord k)

/-- Definition unfolding of `partialDerivDistr`. -/
theorem partialDerivDistr_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : MultiIndex d) :
    partialDerivDistr (F := F) k = partialDerivWordDistr F (multiIndexToWord k) :=
  rfl

/-- Zeroth distributional derivative is the identity. -/
@[simp]
theorem partialDerivDistr_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : 𝓢'(CoordinateSpace d, F)) :
    partialDerivDistr (0 : MultiIndex d) u = u := by
  have h : multiIndexToWord (0 : MultiIndex d) = [] := by
    rw [← List.length_eq_zero_iff, length_multiIndexToWord, MultiIndex.degree_zero]
  rw [partialDerivDistr, h, partialDerivWordDistr]
  rfl

private theorem partialDerivWordDistr_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : List (Fin d)) (u : 𝓢'(CoordinateSpace d, F)) (φ : 𝓢(CoordinateSpace d, ℂ)) :
    partialDerivWordDistr F L u φ =
      (-1 : ℂ) ^ L.length • u (partialDerivWordSchwartz L.reverse φ) := by
  induction L generalizing u φ with
  | nil => simp [partialDerivWordDistr, partialDerivWordSchwartz]
  | cons i is ih =>
    rw [partialDerivWordDistr, ContinuousLinearMap.comp_apply,
      LineDeriv.lineDerivOpCLM_apply, TemperedDistribution.lineDerivOp_apply_apply, ih]
    have hrev : partialDerivWordSchwartz (i :: is).reverse φ =
        partialDerivWordSchwartz is.reverse (∂_{EuclideanSpace.single i (1 : ℝ)} φ) := by
      have hconcat : (i :: is).reverse = is.reverse ++ [i] := by simp
      rw [hconcat]
      clear hconcat
      induction is.reverse with
      | nil => rfl
      | cons j js ihj =>
        simp only [List.cons_append, partialDerivWordSchwartz, ContinuousLinearMap.comp_apply,
          LineDeriv.lineDerivOpCLM_apply] at ihj ⊢
        rw [ihj]
    have hneg : partialDerivWordSchwartz is.reverse (-∂_{EuclideanSpace.single i (1 : ℝ)} φ) =
        -partialDerivWordSchwartz is.reverse (∂_{EuclideanSpace.single i (1 : ℝ)} φ) :=
      map_neg _ _
    rw [hneg, map_neg, smul_neg, hrev, List.length_cons, pow_succ', neg_one_mul, neg_smul]

/-- Distributional pairing identity for `partialDerivDistr k u`:
$(\partial^k u, \varphi) = (-1)^{|k|} (u, \partial^k \varphi)$. -/
theorem partialDerivDistr_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : MultiIndex d) (u : 𝓢'(CoordinateSpace d, F)) (φ : 𝓢(CoordinateSpace d, ℂ)) :
    partialDerivDistr k u φ = (-1 : ℂ) ^ k.degree • u (partialDerivSchwartz k φ) := by
  rw [partialDerivDistr, partialDerivWordDistr_apply, length_multiIndexToWord,
    partialDerivSchwartz, partialDerivWordSchwartz_perm (List.reverse_perm _) φ]

private theorem partialDerivWordDistr_toDistr_eq
    (L : List (Fin d)) {f : CoordinateSpace d → ℂ} (hf : ContDiff ℝ L.length f)
    (hb : ∀ M : List (Fin d), M.length ≤ L.length →
      ∃ C : ℝ, ∀ x : CoordinateSpace d, ‖TauCeti.coordinateDeriv M f x‖ ≤ C) :
    ∀ (hu : MemLp f ∞ volume) (hdu : MemLp (TauCeti.coordinateDeriv L f) ∞ volume),
      partialDerivWordDistr ℂ L ((hu.toLp f : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)) =
        ((hdu.toLp (TauCeti.coordinateDeriv L f) : Lp ℂ ∞ volume) :
          𝓢'(CoordinateSpace d, ℂ)) := by
  induction L with
  | nil =>
    intro hu hdu
    simp only [partialDerivWordDistr, ContinuousLinearMap.id_apply, TauCeti.coordinateDeriv_nil]
  | cons i is ih =>
    intro hu hdu
    have hf_is : ContDiff ℝ is.length f := hf.of_le (by exact_mod_cast Nat.le_succ is.length)
    obtain ⟨C_is, hC_is⟩ := hb is (Nat.le_succ is.length)
    have hmem_is : MemLp (TauCeti.coordinateDeriv is f) ∞ volume :=
      memLp_top_of_bound
        ((hf_is.coordinateDeriv_of_le (m := 0) is (by simp)).continuous.aestronglyMeasurable) C_is
        (.of_forall hC_is)
    have hweak : HasWeakLineDerivOn volume ⊤ (hmem_is.toLp (TauCeti.coordinateDeriv is f))
        (hdu.toLp (TauCeti.coordinateDeriv (i :: is) f)) (EuclideanSpace.single i 1) := by
      have hderiv_pt : ∀ x : CoordinateSpace d,
          HasLineDerivAt ℝ (TauCeti.coordinateDeriv is f)
            (TauCeti.coordinateDeriv (i :: is) f x) x (EuclideanSpace.single i 1) := by
        intro x
        have hdiff : DifferentiableAt ℝ (TauCeti.coordinateDeriv is f) x :=
          ((hf.coordinateDeriv_of_le is
            (by rw [add_comm]; exact_mod_cast le_rfl)).differentiable one_ne_zero) x
        rw [TauCeti.coordinateDeriv_cons]
        exact hdiff.hasFDerivAt.hasLineDerivAt _
      have hraw : HasWeakLineDerivOn volume ⊤ (TauCeti.coordinateDeriv is f)
          (TauCeti.coordinateDeriv (i :: is) f) (EuclideanSpace.single i 1) :=
        hasWeakLineDerivOn_of_hasLineDerivAt
          (hmem_is.locallyIntegrable le_top |>.locallyIntegrableOn _)
          (hdu.locallyIntegrable le_top |>.locallyIntegrableOn _)
          (fun x _ ↦ hderiv_pt x)
      have hae1 : (TauCeti.coordinateDeriv is f : CoordinateSpace d → ℂ) =ᵐ[volume.restrict
          (⊤ : TopologicalSpace.Opens (CoordinateSpace d))]
          (hmem_is.toLp (TauCeti.coordinateDeriv is f)) := by
        simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
          hmem_is.coeFn_toLp.symm
      have hae2 : (TauCeti.coordinateDeriv (i :: is) f : CoordinateSpace d → ℂ) =ᵐ[volume.restrict
          (⊤ : TopologicalSpace.Opens (CoordinateSpace d))]
          (hdu.toLp (TauCeti.coordinateDeriv (i :: is) f)) := by
        simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
          hdu.coeFn_toLp.symm
      exact (hraw.congr_ae hae1).congr_ae_deriv hae2
    rw [partialDerivWordDistr, ContinuousLinearMap.comp_apply,
      LineDeriv.lineDerivOpCLM_apply, ih hf_is (fun M hM ↦ hb M (hM.trans (Nat.le_succ _)))
        hu hmem_is]
    exact hweak.lineDerivOp_toTemperedDistribution_eq

/-- Compatibility between `partialDerivDistr k` and classical `partialDeriv k` for smooth functions
with all derivatives of order `≤ |k|` uniformly bounded. -/
theorem partialDerivDistr_toDistr_eq_partialDeriv
    (k : MultiIndex d) {f : CoordinateSpace d → ℂ} (hf : ContDiff ℝ k.degree f)
    (hb : ∀ M : List (Fin d), M.length ≤ k.degree →
      ∃ C : ℝ, ∀ x : CoordinateSpace d, ‖TauCeti.coordinateDeriv M f x‖ ≤ C)
    (hu : MemLp f ∞ volume) (hdu : MemLp (partialDeriv k f) ∞ volume) :
    partialDerivDistr k ((hu.toLp f : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)) =
      ((hdu.toLp (partialDeriv k f) : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)) :=
  partialDerivWordDistr_toDistr_eq (multiIndexToWord k) (by simpa using hf)
    (fun M hM ↦ hb M (by simpa using hM)) hu hdu

/-- If partial sums converge to `u` in `𝓢'(CoordinateSpace d, F)`, their `k`-th distributional
derivatives converge to `partialDerivDistr k u`. -/
theorem tendsto_partialDerivDistr_of_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {useq : ℕ → 𝓢'(CoordinateSpace d, F)} {u : 𝓢'(CoordinateSpace d, F)} (k : MultiIndex d)
    (hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, useq j) atTop (𝓝 u)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, partialDerivDistr k (useq j)) atTop
      (𝓝 (partialDerivDistr k u)) := by
  have hc := ((partialDerivDistr (F := F) k).continuous.tendsto u).comp hlim
  simpa only [Function.comp_def, map_sum] using hc

end TemperedPartialDeriv

end Papers.arxiv_2409_10817
