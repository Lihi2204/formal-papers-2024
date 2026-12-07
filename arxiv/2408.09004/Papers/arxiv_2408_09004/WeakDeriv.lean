module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v2), https://arxiv.org/abs/2408.09004v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.FourierL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Smooth Periodic Partials and Weak Mixed Partial Derivatives on $\mathbb{T}^d$

This module formalizes the weak mixed partial derivatives $\partial^k u \in L^2(\mathbb{T}^d,
\mathbb{R})$ underlying Section 2.3 of `arXiv:2408.09004v2`:
iterated coordinate partial derivatives $\partial^k \varphi$ of smooth periodic test functions,
the integration-by-parts weak-derivative relation `HasWeakMixedPartial`, its exact Fourier-symbol
characterization `hasWeakMixedPartial_iff_fourier`, uniqueness, and $L^2$ existence criterion.

## Main declarations

* `Papers.arxiv_2408_09004.torusCoordPartial`, `Papers.arxiv_2408_09004.torusMixedPartial`,
  `Papers.arxiv_2408_09004.IsSmoothTorusFun`: classical coordinate and iterated mixed partial
  derivatives of smooth periodic test functions on `UnitAddTorus (Fin d)`.
* `Papers.arxiv_2408_09004.derivSymbol`: Fourier symbol $\prod_{j=1}^d (2\pi i m_j)^{k_j}$ of
  $\partial^k$.
* `Papers.arxiv_2408_09004.HasWeakMixedPartial`,
  `Papers.arxiv_2408_09004.hasWeakMixedPartial_iff_fourier`,
  `Papers.arxiv_2408_09004.exists_hasWeakMixedPartial_iff`: weak mixed partial derivatives in
  $L^2(\mathbb{T}^d, \mathbb{R})$ and their Fourier characterization.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v2`), Section 2.3
  (`\label{sec:Sobolev}`, `main.tex:230-243`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Real

/-- Directional coordinate partial derivative $\partial_i \varphi$ of a function on
`UnitAddTorus (Fin d)`. -/
def torusCoordPartial {d : ℕ} (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ)
    (z : UnitAddTorus (Fin d)) : ℝ :=
  deriv (fun t : ℝ ↦ φ (z + Pi.single i (t : UnitAddCircle))) 0

/-- Iterated mixed partial derivative $\partial^k \varphi$ of multi-index `k : Fin d → ℕ` on
`UnitAddTorus (Fin d)`. -/
def torusMixedPartial {d : ℕ} (k : Fin d → ℕ) (φ : UnitAddTorus (Fin d) → ℝ) :
    UnitAddTorus (Fin d) → ℝ :=
  Fin.foldl d (fun F i ↦ (torusCoordPartial i)^[k i] F) φ

/-- Smoothness predicate on `UnitAddTorus (Fin d)` via its periodic lift to `Fin d → ℝ`. -/
def IsSmoothTorusFun {d : ℕ} (φ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ ↦ φ (fun i ↦ (x i : UnitAddCircle))

theorem isSmoothTorusFun_def {d : ℕ} (φ : UnitAddTorus (Fin d) → ℝ) :
    IsSmoothTorusFun φ ↔
      ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ ↦ φ (fun i ↦ (x i : UnitAddCircle)) := by rfl

theorem IsSmoothTorusFun.contDiff_lift {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothTorusFun φ) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ ↦ φ (fun i ↦ (x i : UnitAddCircle)) := hφ

theorem IsSmoothTorusFun.continuous_torus {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothTorusFun φ) : Continuous φ :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hφ.continuous

/-- Fourier symbol $\prod_{j=1}^d (2\pi i m_j)^{k_j}$ of the mixed partial derivative
$\partial^k$. -/
def derivSymbol {d : ℕ} (k : Fin d → ℕ) (m : Fin d → ℤ) : ℂ :=
  ∏ i : Fin d, (2 * Real.pi * I * (m i : ℂ)) ^ k i

theorem derivSymbol_def {d : ℕ} (k : Fin d → ℕ) (m : Fin d → ℤ) :
    derivSymbol k m = ∏ i : Fin d, (2 * Real.pi * I * (m i : ℂ)) ^ k i := by rfl

@[simp]
theorem derivSymbol_zero {d : ℕ} (m : Fin d → ℤ) : derivSymbol (0 : Fin d → ℕ) m = 1 := by
  simp [derivSymbol]

theorem norm_derivSymbol_sq {d : ℕ} (k : Fin d → ℕ) (m : Fin d → ℤ) :
    ‖derivSymbol k m‖ ^ 2 = ∏ i : Fin d, (2 * Real.pi * (m i : ℝ)) ^ (2 * k i) := by
  rw [derivSymbol, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_pow]
  have hnorm : ‖(2 : ℂ) * Real.pi * I * (m i : ℂ)‖ = 2 * Real.pi * |(m i : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [hnorm, ← pow_mul, mul_comm (k i) 2, pow_mul, mul_pow, sq_abs, ← mul_pow, ← pow_mul]

theorem conj_derivSymbol {d : ℕ} (k : Fin d → ℕ) (m : Fin d → ℤ) :
    conj (derivSymbol k m) = ((-1 : ℝ) ^ (∑ i : Fin d, k i) : ℂ) * derivSymbol k m := by
  rw [derivSymbol, map_prod]
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, ← mul_pow]
  congr 1
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]
  ring

theorem derivSymbol_neg_eq_conj {d : ℕ} (k : Fin d → ℕ) (m : Fin d → ℤ) :
    derivSymbol k (-m) = conj (derivSymbol k m) := by
  rw [derivSymbol, derivSymbol, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]
  ring

private theorem contDiff_torusCoordPartial {d : ℕ} (i : Fin d) {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothTorusFun φ) :
    IsSmoothTorusFun (torusCoordPartial i φ) ∧
      ∀ z : UnitAddTorus (Fin d), HasDerivAt
        (fun t : ℝ ↦ φ (z + fun j ↦ ((t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) :
          UnitAddCircle)))
        (torusCoordPartial i φ z) 0 := by
  let Φ : (Fin d → ℝ) → ℝ := fun x ↦ φ (fun j ↦ (x j : UnitAddCircle))
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := hφ
  let e_i : Fin d → ℝ := Pi.single i 1
  have hcurve (x : Fin d → ℝ) (t : ℝ) :
      ((fun j ↦ (x j : UnitAddCircle)) + Pi.single i (t : UnitAddCircle)) =
        fun j ↦ (((x + t • e_i) j : ℝ) : UnitAddCircle) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [e_i]
    · simp [e_i, Pi.single_eq_of_ne hj]
  have hderiv_lift (x : Fin d → ℝ) :
      HasDerivAt (fun t : ℝ ↦
          φ ((fun j ↦ (x j : UnitAddCircle)) + Pi.single i (t : UnitAddCircle)))
        (fderiv ℝ Φ x e_i) 0 := by
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ x) (x + (0 : ℝ) • e_i) := by
      simpa using (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ x + t • e_i) e_i 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add x
    have hcomp := h1.comp_hasDerivAt 0 h2
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Φ, Function.comp_apply]
    rw [hcurve x t]
  have heq (x : Fin d → ℝ) :
      torusCoordPartial i φ (fun j ↦ (x j : UnitAddCircle)) = fderiv ℝ Φ x e_i :=
    (hderiv_lift x).deriv
  refine ⟨?_, fun z ↦ ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ ↦
      torusCoordPartial i φ (fun j ↦ (x j : UnitAddCircle))
    simp_rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ e_i).contDiff.comp (hΦ.fderiv_right (by simp))
  · obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [heq x]
    refine (hderiv_lift x).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ congrArg φ ?_)
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]

private theorem smooth_and_mFourierCoeff_coordIter {d : ℕ} (i : Fin d) (r : ℕ)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothTorusFun φ) :
    IsSmoothTorusFun ((torusCoordPartial i)^[r] φ) ∧
      ∀ m : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (((torusCoordPartial i)^[r] φ z : ℝ) : ℂ)) m =
          (2 * Real.pi * I * (m i : ℂ)) ^ r * mFourierCoeff (fun z ↦ (φ z : ℂ)) m := by
  induction r generalizing φ with
  | zero => simp [hφ]
  | succ r ih =>
    obtain ⟨h1, hderiv⟩ := contDiff_torusCoordPartial i hφ
    obtain ⟨hsmooth, hcoeff⟩ := ih h1
    refine ⟨hsmooth, fun m ↦ ?_⟩
    rw [Function.iterate_succ_apply, hcoeff m]
    have hcont0 : Continuous φ :=
      TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hφ.continuous
    have hcont1 : Continuous (torusCoordPartial i φ) :=
      TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 h1.continuous
    have hstep := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
      (f := fun z ↦ (φ z : ℂ)) (g := fun z ↦ (torusCoordPartial i φ z : ℂ))
      (w := (Pi.single i (1 : ℝ) : Fin d → ℝ))
      (Complex.continuous_ofReal.comp hcont0) (Complex.continuous_ofReal.comp hcont1)
      (fun z ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv z)) m
    have hsum : (∑ j : Fin d,
        (m j : ℂ) * (((Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : ℂ)) = m i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    rw [hsum, smul_eq_mul] at hstep
    rw [hstep, pow_succ]
    ring

theorem isSmoothTorusFun_torusMixedPartial {d : ℕ} (k : Fin d → ℕ)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothTorusFun φ) :
    IsSmoothTorusFun (torusMixedPartial k φ) ∧
      ∀ m : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (torusMixedPartial k φ z : ℂ)) m =
          derivSymbol k m * mFourierCoeff (fun z ↦ (φ z : ℂ)) m := by
  unfold torusMixedPartial derivSymbol
  suffices ∀ (n : ℕ) (hn : n ≤ d),
      let F := Fin.foldl n (fun G j ↦
        (torusCoordPartial ⟨j.1, j.2.trans_le hn⟩)^[k ⟨j.1, j.2.trans_le hn⟩] G) φ
      IsSmoothTorusFun F ∧ ∀ m : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (F z : ℂ)) m =
          (∏ j : Fin n, (2 * Real.pi * I * (m ⟨j.1, j.2.trans_le hn⟩ : ℂ)) ^
            k ⟨j.1, j.2.trans_le hn⟩) * mFourierCoeff (fun z ↦ (φ z : ℂ)) m by
    simpa using this d le_rfl
  intro n hn
  induction n with
  | zero => simp [hφ]
  | succ n ih =>
    obtain ⟨hsmooth_prev, hcoeff_prev⟩ := ih (Nat.le_of_succ_le hn)
    dsimp only at hsmooth_prev hcoeff_prev ⊢
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    let i_last : Fin d := ⟨n, hn⟩
    obtain ⟨hsmooth_next, hcoeff_next⟩ :=
      smooth_and_mFourierCoeff_coordIter i_last (k i_last) hsmooth_prev
    refine ⟨hsmooth_next, fun m ↦ ?_⟩
    change mFourierCoeff (fun z ↦ (((torusCoordPartial i_last)^[k i_last] _ z : ℝ) : ℂ)) m = _
    rw [hcoeff_next m, hcoeff_prev m, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, i_last]
    ring

/-- **Weak mixed partial derivative** $g = \partial^k u$ in $L^2(\mathbb{T}^d, \mathbb{R})$:
for every smooth periodic test function $\varphi \in C^\infty(\mathbb{T}^d, \mathbb{R})$,
$\int_{\mathbb{T}^d} g \varphi = (-1)^{|k|_1} \int_{\mathbb{T}^d} u (\partial^k \varphi)$. -/
def HasWeakMixedPartial {d : ℕ} (k : Fin d → ℕ) (u g : L2RealTorus d) : Prop :=
  ∀ φ : UnitAddTorus (Fin d) → ℝ, IsSmoothTorusFun φ →
    ∫ z : UnitAddTorus (Fin d), g z * φ z =
      (-1 : ℝ) ^ (∑ i : Fin d, k i) * ∫ z : UnitAddTorus (Fin d), u z * torusMixedPartial k φ z

theorem hasWeakMixedPartial_def {d : ℕ} (k : Fin d → ℕ) (u g : L2RealTorus d) :
    HasWeakMixedPartial k u g ↔
      ∀ φ : UnitAddTorus (Fin d) → ℝ, IsSmoothTorusFun φ →
        ∫ z : UnitAddTorus (Fin d), g z * φ z =
          (-1 : ℝ) ^ (∑ i : Fin d, k i) *
            ∫ z : UnitAddTorus (Fin d), u z * torusMixedPartial k φ z := by rfl

theorem isSmoothTorusFun_re_mFourier {d : ℕ} (m : Fin d → ℤ) :
    IsSmoothTorusFun (fun z : UnitAddTorus (Fin d) ↦ (mFourier m z).re) :=
  Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe m)

theorem isSmoothTorusFun_im_mFourier {d : ℕ} (m : Fin d → ℤ) :
    IsSmoothTorusFun (fun z : UnitAddTorus (Fin d) ↦ (mFourier m z).im) :=
  Complex.imCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe m)

private theorem integral_mul_smooth_eq_tsum {d : ℕ} (w : L2RealTorus d)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothTorusFun φ) :
    (∫ z : UnitAddTorus (Fin d), w z * φ z : ℝ) =
      (∑' n : Fin d → ℤ, conj (realFourierCoeff w n) *
        mFourierCoeff (fun z ↦ (φ z : ℂ)) n).re := by
  have hcont : Continuous φ :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hφ.continuous
  let φLp : L2RealTorus d := ContinuousMap.toLp 2 volume ℝ ⟨φ, hcont⟩
  have hae : (φLp : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] φ :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) ⟨φ, hcont⟩
  have hint_eq : (∫ z : UnitAddTorus (Fin d), w z * φ z) = ⟪w, φLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    have hz' : (φLp : UnitAddTorus (Fin d) → ℝ) z = φ z := hz
    change w z * φ z = ⟪w z, (φLp : UnitAddTorus (Fin d) → ℝ) z⟫_ℝ
    rw [hz', RCLike.inner_apply, conj_trivial, mul_comm]
  have hφ_coeff (n : Fin d → ℤ) :
      realFourierCoeff φLp n = mFourierCoeff (fun z ↦ (φ z : ℂ)) n := by
    rw [realFourierCoeff_eq_integral, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    have hz' : (φLp : UnitAddTorus (Fin d) → ℝ) z = φ z := hz
    change mFourier (-n) z * ((φLp : UnitAddTorus (Fin d) → ℝ) z : ℂ) =
      mFourier (-n) z • (φ z : ℂ)
    rw [hz', smul_eq_mul]
  rw [hint_eq]
  have hhs : HasSum (fun n : Fin d → ℤ ↦ conj (realFourierCoeff w n) *
      mFourierCoeff (fun z ↦ (φ z : ℂ)) n) ⟪realToComplexL2 w, realToComplexL2 φLp⟫_ℂ :=
    (hasSum_inner_mFourierCoeff (realToComplexL2 w) (realToComplexL2 φLp)).congr_fun fun n ↦ by
      rw [RCLike.inner_apply, ← realFourierCoeff_def, ← realFourierCoeff_def, hφ_coeff n, mul_comm]
  rw [hhs.tsum_eq, inner_realToComplexL2, ofReal_re]

/-- Exact Fourier characterization of weak mixed partial derivatives:
$g = \partial^k u$ weakly in $L^2(\mathbb{T}^d, \mathbb{R})$ iff
$(\mathcal{F}g)(m) = (\prod_{j=1}^d (2\pi i m_j)^{k_j}) (\mathcal{F}u)(m)$ for all
$m \in \mathbb{Z}^d$. -/
theorem hasWeakMixedPartial_iff_fourier {d : ℕ} (k : Fin d → ℕ) (u g : L2RealTorus d) :
    HasWeakMixedPartial k u g ↔
      ∀ m : Fin d → ℤ, realFourierCoeff g m = derivSymbol k m * realFourierCoeff u m := by
  constructor
  · intro h m
    have hcos := h (fun z ↦ (mFourier (-m) z).re) (isSmoothTorusFun_re_mFourier (-m))
    have hsin := h (fun z ↦ (mFourier (-m) z).im) (isSmoothTorusFun_im_mFourier (-m))
    have hcomb : ((∫ z : UnitAddTorus (Fin d), g z * (mFourier (-m) z).re : ℝ) : ℂ) +
        I * ((∫ z : UnitAddTorus (Fin d), g z * (mFourier (-m) z).im : ℝ) : ℂ) =
        ((-1 : ℝ) ^ (∑ i : Fin d, k i) : ℂ) *
          (((∫ z : UnitAddTorus (Fin d),
              u z * torusMixedPartial k (fun y ↦ (mFourier (-m) y).re) z : ℝ) : ℂ) +
            I * ((∫ z : UnitAddTorus (Fin d),
              u z * torusMixedPartial k (fun y ↦ (mFourier (-m) y).im) z : ℝ) : ℂ)) := by
      rw [hcos, hsin]
      push_cast
      ring
    have hg_lhs : ((∫ z : UnitAddTorus (Fin d), g z * (mFourier (-m) z).re : ℝ) : ℂ) +
        I * ((∫ z : UnitAddTorus (Fin d), g z * (mFourier (-m) z).im : ℝ) : ℂ) =
        realFourierCoeff g m := by
      have hint_re : Integrable (fun z : UnitAddTorus (Fin d) ↦ g z * (mFourier (-m) z).re) :=
        ((Lp.memLp g).integrable one_le_two).smul_bdd 1
          (Complex.continuous_re.comp (mFourier (-m)).continuous).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ (Complex.abs_re_le_norm _).trans
            (((mFourier (-m)).norm_coe_le_norm z).trans_eq mFourier_norm))
      have hint_im : Integrable (fun z : UnitAddTorus (Fin d) ↦ g z * (mFourier (-m) z).im) :=
        ((Lp.memLp g).integrable one_le_two).smul_bdd 1
          (Complex.continuous_im.comp (mFourier (-m)).continuous).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ (Complex.abs_im_le_norm _).trans
            (((mFourier (-m)).norm_coe_le_norm z).trans_eq mFourier_norm))
      rw [realFourierCoeff_eq_integral, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm hint_re,
        ← Complex.ofRealCLM.integral_comp_comm hint_im, ← integral_const_mul,
        ← integral_add (Complex.ofRealCLM.integrable_comp hint_re)
          ((Complex.ofRealCLM.integrable_comp hint_im).const_mul I)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
      push_cast
      conv_rhs => rw [← Complex.re_add_im (mFourier (-m) z)]
      ring
    have hc_re (n : Fin d → ℤ) :
        mFourierCoeff (fun z ↦ ((mFourier (-m) z).re : ℂ)) n =
          ((if n = -m then (1 : ℂ) else 0) + (if n = m then (1 : ℂ) else 0)) / 2 := by
      have hfun : (fun z : UnitAddTorus (Fin d) ↦ ((mFourier (-m) z).re : ℂ)) =
          (1 / 2 : ℂ) • (mFourier (-m) : UnitAddTorus (Fin d) → ℂ) +
            (1 / 2 : ℂ) • (mFourier m : UnitAddTorus (Fin d) → ℂ) := by
        ext z
        have hneg : mFourier m z = conj (mFourier (-m) z) := by rw [← mFourier_neg, neg_neg]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hneg]
        (apply Complex.ext <;> simp); ring
      have hi1 : Integrable ((1 / 2 : ℂ) • (mFourier (-m) : UnitAddTorus (Fin d) → ℂ)) :=
        (continuous_const.smul (mFourier (-m)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hi2 : Integrable ((1 / 2 : ℂ) • (mFourier m : UnitAddTorus (Fin d) → ℂ)) :=
        (continuous_const.smul (mFourier m).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [hfun, mFourierCoeff_add hi1 hi2, mFourierCoeff_smul, mFourierCoeff_smul,
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      simp only [Pi.single_apply, smul_eq_mul, eq_comm]
      split_ifs <;> ring
    have hc_im (n : Fin d → ℤ) :
        mFourierCoeff (fun z ↦ ((mFourier (-m) z).im : ℂ)) n =
          ((if n = -m then (1 : ℂ) else 0) - (if n = m then (1 : ℂ) else 0)) / (2 * I) := by
      have hfun : (fun z : UnitAddTorus (Fin d) ↦ ((mFourier (-m) z).im : ℂ)) =
          (1 / (2 * I) : ℂ) • (mFourier (-m) : UnitAddTorus (Fin d) → ℂ) +
            (-1 / (2 * I) : ℂ) • (mFourier m : UnitAddTorus (Fin d) → ℂ) := by
        ext z
        have hneg : mFourier m z = conj (mFourier (-m) z) := by rw [← mFourier_neg, neg_neg]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hneg]
        have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
        field_simp [h2I]
        (apply Complex.ext <;> simp); ring
      have hi1 : Integrable ((1 / (2 * I) : ℂ) • (mFourier (-m) : UnitAddTorus (Fin d) → ℂ)) :=
        (continuous_const.smul (mFourier (-m)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hi2 : Integrable ((-1 / (2 * I) : ℂ) • (mFourier m : UnitAddTorus (Fin d) → ℂ)) :=
        (continuous_const.smul (mFourier m).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [hfun, mFourierCoeff_add hi1 hi2, mFourierCoeff_smul, mFourierCoeff_smul,
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      simp only [Pi.single_apply, smul_eq_mul, eq_comm]
      split_ifs <;> field_simp [h2I] <;> ring
    obtain ⟨hs_re, hFour_re⟩ :=
      isSmoothTorusFun_torusMixedPartial k (isSmoothTorusFun_re_mFourier (-m))
    obtain ⟨hs_im, hFour_im⟩ :=
      isSmoothTorusFun_torusMixedPartial k (isSmoothTorusFun_im_mFourier (-m))
    rw [hg_lhs, integral_mul_smooth_eq_tsum u hs_re, integral_mul_smooth_eq_tsum u hs_im] at hcomb
    have htsum_re : (∑' n : Fin d → ℤ, conj (realFourierCoeff u n) *
        mFourierCoeff (fun z ↦ (torusMixedPartial k (fun y ↦ (mFourier (-m) y).re) z : ℂ)) n) =
        (conj (realFourierCoeff u (-m)) * derivSymbol k (-m) +
          conj (realFourierCoeff u m) * derivSymbol k m) / 2 := by
      have hhs : HasSum (fun n : Fin d → ℤ ↦ conj (realFourierCoeff u n) *
          mFourierCoeff (fun z ↦ (torusMixedPartial k (fun y ↦ (mFourier (-m) y).re) z : ℂ)) n)
          (conj (realFourierCoeff u (-m)) * derivSymbol k (-m) / 2 +
            conj (realFourierCoeff u m) * derivSymbol k m / 2) :=
        ((hasSum_ite_eq (-m)
          (conj (realFourierCoeff u (-m)) * derivSymbol k (-m) / 2)).add
          (hasSum_ite_eq m (conj (realFourierCoeff u m) * derivSymbol k m / 2))).congr_fun
          fun n ↦ by
            rw [hFour_re n, hc_re n]
            split_ifs with h1 h2 h3
            all_goals (try rw [← h1]); (try rw [← h2]); (try rw [← h3]); ring
      exact hhs.tsum_eq.trans (by ring)
    have htsum_im : (∑' n : Fin d → ℤ, conj (realFourierCoeff u n) *
        mFourierCoeff (fun z ↦ (torusMixedPartial k (fun y ↦ (mFourier (-m) y).im) z : ℂ)) n) =
        (conj (realFourierCoeff u (-m)) * derivSymbol k (-m) -
          conj (realFourierCoeff u m) * derivSymbol k m) / (2 * I) := by
      have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      have hhs : HasSum (fun n : Fin d → ℤ ↦ conj (realFourierCoeff u n) *
          mFourierCoeff (fun z ↦ (torusMixedPartial k (fun y ↦ (mFourier (-m) y).im) z : ℂ)) n)
          (conj (realFourierCoeff u (-m)) * derivSymbol k (-m) / (2 * I) +
            -(conj (realFourierCoeff u m) * derivSymbol k m) / (2 * I)) :=
        ((hasSum_ite_eq (-m)
          (conj (realFourierCoeff u (-m)) * derivSymbol k (-m) / (2 * I))).add
          (hasSum_ite_eq m (-(conj (realFourierCoeff u m) * derivSymbol k m) / (2 * I)))).congr_fun
          fun n ↦ by
            rw [hFour_im n, hc_im n]
            split_ifs with h1 h2 h3
            all_goals (try rw [← h1]); (try rw [← h2]); (try rw [← h3]); field_simp [h2I]; ring
      exact hhs.tsum_eq.trans (by field_simp [h2I]; ring)
    rw [htsum_re, htsum_im] at hcomb
    have hsym : conj (realFourierCoeff u (-m)) * derivSymbol k (-m) =
        conj (conj (realFourierCoeff u m) * derivSymbol k m) := by
      rw [realFourierCoeff_neg_mode, conj_conj, derivSymbol_neg_eq_conj, map_mul, conj_conj]
    set z : ℂ := conj (realFourierCoeff u m) * derivSymbol k m
    have hz1 : ((conj z + z) / 2).re = z.re := by
      have hadd : (conj z + z) / 2 = (z.re : ℂ) := by
        apply Complex.ext <;> simp
      simp [hadd]
    have hz2 : ((conj z - z) / (2 * I)).re = -z.im := by
      have hsub : (conj z - z) / (2 * I) = ((-z.im : ℝ) : ℂ) := by
        have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
        field_simp [h2I]
        (apply Complex.ext <;> simp); ring
      simp [hsub]
    rw [hsym, hz1, hz2] at hcomb
    have hz_eq : ((z.re : ℂ) + I * ((-z.im : ℝ) : ℂ)) = conj z := by
      apply Complex.ext <;> simp
    rw [hz_eq] at hcomb
    rw [hcomb]
    simp only [z, map_mul, conj_conj, conj_derivSymbol]
    push_cast
    have hsign : ((-1 : ℂ) ^ (∑ i : Fin d, k i)) * ((-1 : ℂ) ^ (∑ i : Fin d, k i)) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (norm := ring) derivSymbol k m * realFourierCoeff u m * hsign
  · intro h φ hφ
    obtain ⟨hs_k, hFour_k⟩ := isSmoothTorusFun_torusMixedPartial k hφ
    rw [integral_mul_smooth_eq_tsum g hφ, integral_mul_smooth_eq_tsum u hs_k]
    have hterm_eq : (fun n : Fin d → ℤ ↦ conj (realFourierCoeff g n) *
          mFourierCoeff (fun z ↦ (φ z : ℂ)) n) =
        fun n ↦ (((-1 : ℝ) ^ (∑ i : Fin d, k i) : ℝ) : ℂ) *
          (conj (realFourierCoeff u n) *
            mFourierCoeff (fun z ↦ (torusMixedPartial k φ z : ℂ)) n) := by
      ext n
      rw [h n, hFour_k n, map_mul, conj_derivSymbol]
      push_cast
      ring
    rw [hterm_eq, tsum_mul_left, Complex.re_ofReal_mul]

theorem HasWeakMixedPartial.unique {d : ℕ} {k : Fin d → ℕ} {u g₁ g₂ : L2RealTorus d}
    (h₁ : HasWeakMixedPartial k u g₁) (h₂ : HasWeakMixedPartial k u g₂) : g₁ = g₂ := by
  rw [hasWeakMixedPartial_iff_fourier] at h₁ h₂
  exact eq_of_realFourierCoeff_eq fun m ↦ (h₁ m).trans (h₂ m).symm

theorem hasWeakMixedPartial_zero {d : ℕ} (u : L2RealTorus d) :
    HasWeakMixedPartial 0 u u := by
  rw [hasWeakMixedPartial_iff_fourier]
  simp

theorem exists_hasWeakMixedPartial_iff {d : ℕ} (k : Fin d → ℕ) (u : L2RealTorus d) :
    (∃ g : L2RealTorus d, HasWeakMixedPartial k u g) ↔
      Summable fun m : Fin d → ℤ ↦ ‖derivSymbol k m‖ ^ 2 * ‖realFourierCoeff u m‖ ^ 2 := by
  constructor
  · rintro ⟨g, hg⟩
    rw [hasWeakMixedPartial_iff_fourier] at hg
    refine (hasSum_norm_sq_realFourierCoeff g).summable.congr fun m ↦ ?_
    rw [hg m, norm_mul, mul_pow]
  · intro hsum
    have hconj (m : Fin d → ℤ) :
        derivSymbol k (-m) * realFourierCoeff u (-m) =
          conj (derivSymbol k m * realFourierCoeff u m) := by
      rw [derivSymbol_neg_eq_conj, realFourierCoeff_neg_mode, map_mul]
    have hsum' : Summable fun m : Fin d → ℤ ↦ ‖derivSymbol k m * realFourierCoeff u m‖ ^ 2 :=
      hsum.congr fun m ↦ by rw [norm_mul, mul_pow]
    refine ⟨ofConjSymmCoeffsL2 (fun m ↦ derivSymbol k m * realFourierCoeff u m) hsum', ?_⟩
    rw [hasWeakMixedPartial_iff_fourier]
    intro m
    exact realFourierCoeff_ofConjSymmCoeffsL2 _ hconj hsum' m

end Papers.arxiv_2408_09004
