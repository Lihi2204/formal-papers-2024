module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14791.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Gevrey Kernel and Reproducing Kernel Hilbert Space

This module constructs the real orthonormal Fourier basis on the `d`-dimensional unit torus
`UnitAddTorus (Fin d)`, the periodic Gevrey kernel `K_{d, α, β, p}(x, y)`, the periodic Gevrey
reproducing kernel Hilbert space `G^{α, β, p}(𝕋^d)`, its canonical embeddings into `C(𝕋^d)`,
`L²(𝕋^d)`, and `L∞(𝕋^d)`, and the Gevrey covariance integral operator on `L²(𝕋^d)`.

## Main declarations

- `lexPos`, `realFourier`, `realFourierLp`, `realFourierBasis`: the real orthonormal Fourier
  Hilbert basis on `Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))`.
- `gevreyKernel`: the periodic Gevrey kernel `K_{d, α, β, p}(x, y)`, its complex and real
  Mercer expansions, symmetry, diagonal trace identity, and joint continuity.
- `GevreySpace`: the periodic Gevrey RKHS `G^{α, β, p}(𝕋^d)` with its `InnerProductSpace ℝ`,
  `CompleteSpace`, and `RKHS ℝ` instances, reproducing kernel identity, orthonormal basis
  `gevreyBasis`, and embeddings `gevreyEmbedC`, `gevreyEmbedL2`, `gevreyEmbedLInf`.
- `norm_sq_eq_weighted_realFourier`, `norm_sq_eq_weighted_mFourierCoeff`: identification of the
  RKHS squared norm with the weighted real and complex Fourier coefficient norms.
- `gevreyCovOp`, `gevreyCovOp_apply_realFourierBasis`, `gevreyCovOp_ae_eq_integral`: the
  covariance integral operator `S_d S_d^*` on `L²(𝕋^d)` and its spectral/integral descriptions.

## Source correspondence

Sections 2.1–2.2 (`main.tex`, `arXiv:2412.14791`), eq. (2.1.1).
-/

public section

open Filter Finset MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2412_14791

/-! ### Lexicographic sign splitting on `ℤ^d` -/

/-- A multi-index `k : Fin d → ℤ` is lexicographically positive if its first nonzero coordinate
is strictly positive. -/
def lexPos {d : ℕ} (k : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, 0 < k i ∧ ∀ j : Fin d, j < i → k j = 0

lemma lexPos_def {d : ℕ} (k : Fin d → ℤ) :
    lexPos k ↔ ∃ i : Fin d, 0 < k i ∧ ∀ j : Fin d, j < i → k j = 0 := by rfl

lemma not_lexPos_zero {d : ℕ} : ¬ lexPos (0 : Fin d → ℤ) := by
  rintro ⟨i, hi, _⟩
  exact lt_irrefl 0 hi

lemma lexPos_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : lexPos k) : k ≠ 0 := by
  intro h; subst h; exact not_lexPos_zero hk

lemma lexPos_neg_not_lexPos {d : ℕ} {k : Fin d → ℤ} (hk : lexPos k) : ¬ lexPos (-k) := by
  rcases hk with ⟨i, hi, hzi⟩
  rintro ⟨j, hj, hzj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hzj i hij; simp only [Pi.neg_apply, neg_eq_zero] at this; omega
  · simp only [Pi.neg_apply] at hj; omega
  · have := hzi j hji; simp only [Pi.neg_apply, this, neg_zero] at hj; exact lt_irrefl 0 hj

lemma lexPos_trichotomy {d : ℕ} (k : Fin d → ℤ) : k = 0 ∨ lexPos k ∨ lexPos (-k) := by
  classical
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    have hex : ∃ i : Fin d, k i ≠ 0 := by
      by_contra h; push Not at h; exact hk (funext h)
    let S : Finset (Fin d) := Finset.univ.filter fun i ↦ k i ≠ 0
    have hS : S.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin d := S.min' hS
    have hi₀_ne : k i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hzero : ∀ j : Fin d, j < i₀ → k j = 0 := by
      intro j hj; by_contra hkj
      exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩))
    rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
    · right
      refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
      · simp only [Pi.neg_apply]; omega
      · simp only [Pi.neg_apply, hzero j hj, neg_zero]
    · exact Or.inl ⟨i₀, hpos, hzero⟩

private lemma tsum_eq_zero_add_tsum_lexPos {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {g : (Fin d → ℤ) → E} (hg : Summable g) :
    (∑' k : Fin d → ℤ, g k) =
      g 0 + ∑' k : {k : Fin d → ℤ // lexPos k}, (g k.1 + g (-k.1)) := by
  have h1 := hg.sum_add_tsum_subtype_compl ({0} : Finset (Fin d → ℤ))
  simp only [Finset.sum_singleton] at h1
  rw [← h1]
  congr 1
  let f : {k : Fin d → ℤ // k ∉ ({0} : Finset (Fin d → ℤ))} → E := fun k ↦ g k.1
  have hf : Summable f := hg.subtype _
  let s : Set {k : Fin d → ℤ // k ∉ ({0} : Finset (Fin d → ℤ))} := {k | lexPos k.1}
  have h2 := hf.tsum_subtype_add_tsum_subtype_compl s
  rw [← h2]
  let e1 : s ≃ {k : Fin d → ℤ // lexPos k} :=
    { toFun := fun k ↦ ⟨k.1.1, k.2⟩
      invFun := fun k ↦ ⟨⟨k.1, Finset.notMem_singleton.mpr (lexPos_ne_zero k.2)⟩, k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : ↑sᶜ ≃ {k : Fin d → ℤ // lexPos k} :=
    { toFun := fun k ↦ ⟨-k.1.1, by
        rcases lexPos_trichotomy k.1.1 with h0 | hpos | hneg
        · exact absurd h0 (Finset.notMem_singleton.mp k.1.2)
        · exact absurd hpos k.2
        · exact hneg⟩
      invFun := fun k ↦
        ⟨⟨-k.1, Finset.notMem_singleton.mpr (neg_ne_zero.mpr (lexPos_ne_zero k.2))⟩,
          lexPos_neg_not_lexPos k.2⟩
      left_inv := fun k ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }
  have hl : (∑' k : s, f k) = ∑' k : {k : Fin d → ℤ // lexPos k}, g k.1 :=
    e1.tsum_eq (fun k : {k : Fin d → ℤ // lexPos k} ↦ g k.1)
  have hr : (∑' k : ↑sᶜ, f k) = ∑' k : {k : Fin d → ℤ // lexPos k}, g (-k.1) := by
    rw [← e2.tsum_eq (fun k : {k : Fin d → ℤ // lexPos k} ↦ g (-k.1))]
    exact tsum_congr fun k ↦ by simp [f, e2]
  have hsl : Summable fun k : {k : Fin d → ℤ // lexPos k} ↦ g k.1 := hg.subtype _
  have hsr : Summable fun k : {k : Fin d → ℤ // lexPos k} ↦ g (-k.1) :=
    (hg.comp_injective neg_injective).subtype _
  rw [hl, hr, ← hsl.tsum_add hsr]

/-! ### Auxiliary identities for `UnitAddTorus.mFourier` -/

private lemma fourier_sub_eq {T : ℝ} (n : ℤ) (x y : AddCircle T) :
    fourier n (x - y) = fourier n x * conj (fourier n y) := by
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]

private lemma mFourier_sub {d : ℕ} (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * conj (UnitAddTorus.mFourier k y) := by
  change (∏ i : Fin d, fourier (k i) (x i - y i)) =
    (∏ i : Fin d, fourier (k i) (x i)) * conj (∏ i : Fin d, fourier (k i) (y i))
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_sub_eq (k i) (x i) (y i)

private lemma mFourier_zero_apply {d : ℕ} (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (0 : Fin d → ℤ) x = 1 := by
  rw [UnitAddTorus.mFourier_zero]; rfl

private lemma mFourier_eval_zero {d : ℕ} (k : Fin d → ℤ) :
    UnitAddTorus.mFourier k (0 : UnitAddTorus (Fin d)) = 1 := by
  change (∏ i : Fin d, fourier (k i) (0 : AddCircle (1 : ℝ))) = 1
  simp [fourier_apply]

private lemma norm_mFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  change ‖∏ i : Fin d, fourier (k i) (x i)‖ = 1
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [fourier_apply]

private lemma sqrt2_div2_mul_self :
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hR : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Complex.ofReal_mul, hR]
  norm_num

/-! ### Real orthonormal Fourier basis on `UnitAddTorus (Fin d)` -/

/-- The `k`-th real trigonometric Fourier function on `UnitAddTorus (Fin d)`. -/
noncomputable def realFourier {d : ℕ} (k : Fin d → ℤ) : C(UnitAddTorus (Fin d), ℝ) := by
  classical
  exact if k = 0 then 1
    else if lexPos k then
      Real.sqrt 2 • ⟨fun x ↦ (UnitAddTorus.mFourier k x).re,
        Complex.continuous_re.comp (UnitAddTorus.mFourier k).continuous⟩
    else
      Real.sqrt 2 • ⟨fun x ↦ (UnitAddTorus.mFourier (-k) x).im,
        Complex.continuous_im.comp (UnitAddTorus.mFourier (-k)).continuous⟩

@[simp]
lemma realFourier_zero {d : ℕ} : realFourier (0 : Fin d → ℤ) = 1 := by
  classical
  simp [realFourier]

lemma realFourier_zero_apply {d : ℕ} (x : UnitAddTorus (Fin d)) :
    realFourier (0 : Fin d → ℤ) x = 1 := by
  simp [realFourier_zero]

lemma realFourier_of_lexPos {d : ℕ} {k : Fin d → ℤ} (hk : lexPos k)
    (x : UnitAddTorus (Fin d)) :
    realFourier k x = Real.sqrt 2 * (UnitAddTorus.mFourier k x).re := by
  classical
  simp [realFourier, lexPos_ne_zero hk, hk]

lemma realFourier_of_lexPos_neg {d : ℕ} {k : Fin d → ℤ} (hk : lexPos (-k))
    (x : UnitAddTorus (Fin d)) :
    realFourier k x = Real.sqrt 2 * (UnitAddTorus.mFourier (-k) x).im := by
  classical
  have hne : k ≠ 0 := by intro h0; subst h0; simp only [neg_zero] at hk; exact not_lexPos_zero hk
  have hnot : ¬ lexPos k := fun hpos ↦ lexPos_neg_not_lexPos hpos hk
  simp [realFourier, hne, hnot]

lemma realFourier_neg_of_lexPos {d : ℕ} {k : Fin d → ℤ} (hk : lexPos k)
    (x : UnitAddTorus (Fin d)) :
    realFourier (-k) x = Real.sqrt 2 * (UnitAddTorus.mFourier k x).im := by
  have hk' : lexPos (- -k) := by simpa using hk
  simpa using realFourier_of_lexPos_neg hk' x

lemma abs_realFourier_le {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    |realFourier k x| ≤ Real.sqrt 2 := by
  rcases lexPos_trichotomy k with rfl | hk | hk
  · rw [realFourier_zero_apply, abs_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [realFourier_of_lexPos hk, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * |(UnitAddTorus.mFourier k x).re|
        ≤ Real.sqrt 2 * ‖UnitAddTorus.mFourier k x‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := by rw [norm_mFourier_apply, mul_one]
  · rw [realFourier_of_lexPos_neg hk, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * |(UnitAddTorus.mFourier (-k) x).im|
        ≤ Real.sqrt 2 * ‖UnitAddTorus.mFourier (-k) x‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := by rw [norm_mFourier_apply, mul_one]

lemma norm_realFourier_le {d : ℕ} (k : Fin d → ℤ) :
    ‖realFourier k‖ ≤ Real.sqrt 2 :=
  (ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)).mpr fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_realFourier_le k x

lemma realFourier_pair_identity {d : ℕ} {k : Fin d → ℤ} (hk : lexPos k)
    (x y : UnitAddTorus (Fin d)) :
    realFourier k x * realFourier k y + realFourier (-k) x * realFourier (-k) y =
      2 * (UnitAddTorus.mFourier k (x - y)).re := by
  rw [realFourier_of_lexPos hk x, realFourier_of_lexPos hk y,
    realFourier_neg_of_lexPos hk x, realFourier_neg_of_lexPos hk y, mFourier_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination
    ((UnitAddTorus.mFourier k x).re * (UnitAddTorus.mFourier k y).re +
      (UnitAddTorus.mFourier k x).im * (UnitAddTorus.mFourier k y).im) * hsq

/-- The `k`-th real Fourier basis function viewed in `L²(𝕋^d, ℝ)`. -/
noncomputable def realFourierLp (d : ℕ) (k : Fin d → ℤ) :
    Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ (realFourier k)

lemma realFourierLp_def (d : ℕ) (k : Fin d → ℤ) :
    realFourierLp d k =
      ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ (realFourier k) := by rfl

lemma coeFn_realFourierLp (d : ℕ) (k : Fin d → ℤ) :
    (realFourierLp d k : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] realFourier k :=
  ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (UnitAddTorus (Fin d))) (𝕜 := ℝ)
    (realFourier k)

private noncomputable def mFourierL2 (d : ℕ) (k : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ (UnitAddTorus.mFourier k)

private lemma coeFn_mFourierL2 (d : ℕ) (k : Fin d → ℤ) :
    (mFourierL2 d k : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] UnitAddTorus.mFourier k :=
  ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (UnitAddTorus (Fin d))) (𝕜 := ℂ)
    (UnitAddTorus.mFourier k)

private lemma orthonormal_mFourierL2 (d : ℕ) : Orthonormal ℂ (mFourierL2 d) := by
  have hm := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))
  rw [orthonormal_iff_ite]
  intro k m
  have h1 : ⟪mFourierL2 d k, mFourierL2 d m⟫_ℂ =
      ∫ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier m x * conj (UnitAddTorus.mFourier k x) ∂volume :=
    ContinuousMap.inner_toLp (volume : Measure (UnitAddTorus (Fin d)))
      (UnitAddTorus.mFourier k) (UnitAddTorus.mFourier m)
  have h2 : ⟪UnitAddTorus.mFourierLp 2 k, UnitAddTorus.mFourierLp 2 m⟫_ℂ =
      ∫ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier m x * conj (UnitAddTorus.mFourier k x)
          ∂(Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    ContinuousMap.inner_toLp
      (Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (UnitAddTorus.mFourier k) (UnitAddTorus.mFourier m)
  rw [h1, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h2]
  exact hm k m

private lemma span_mFourierL2_closure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range (mFourierL2 d))).topologicalClosure = ⊤ := by
  change (Submodule.span ℂ (Set.range fun k : Fin d → ℤ ↦
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (UnitAddTorus.mFourier k))).topologicalClosure = ⊤
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (p := 2) (by simp)).topologicalClosure_map_submodule
      (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin d))

private noncomputable def ofRealL2 (d : ℕ) :
    Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))

private lemma coeFn_ofRealL2 {d : ℕ}
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (ofRealL2 d f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

private lemma inner_ofRealL2 {d : ℕ}
    (f g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ⟪ofRealL2 d f, ofRealL2 d g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ ⟪(ofRealL2 d f) x, (ofRealL2 d g) x⟫_ℂ) =ᵐ[volume]
      fun x ↦ ((⟪f x, g x⟫_ℝ : ℝ) : ℂ) := by
    filter_upwards [coeFn_ofRealL2 f, coeFn_ofRealL2 g] with x hfx hgx
    rw [hfx, hgx]; simp [mul_comm]
  rw [integral_congr_ae hae]
  exact Complex.ofRealCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner f g)

private lemma norm_ofRealL2 {d : ℕ}
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖ofRealL2 d f‖ = ‖f‖ := by
  have hsq : ‖ofRealL2 d f‖ ^ 2 = ‖f‖ ^ 2 := by
    have h1 : (‖ofRealL2 d f‖ ^ 2 : ℂ) = ⟪ofRealL2 d f, ofRealL2 d f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    have h2 : (‖f‖ ^ 2 : ℝ) = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq f).symm
    rw [inner_ofRealL2, ← h2] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (ofRealL2 d f), norm_nonneg f]

private lemma ofRealL2_realFourierLp_zero (d : ℕ) :
    ofRealL2 d (realFourierLp d 0) = mFourierL2 d (0 : Fin d → ℤ) := by
  apply Lp.ext
  filter_upwards [coeFn_ofRealL2 (realFourierLp d 0), coeFn_realFourierLp d 0,
    coeFn_mFourierL2 d (0 : Fin d → ℤ)] with x h1 h2 h3
  rw [h1, h2, h3, realFourier_zero_apply, mFourier_zero_apply, Complex.ofReal_one]

private lemma ofRealL2_realFourierLp_lexPos {d : ℕ} {k : Fin d → ℤ} (hk : lexPos k) :
    ofRealL2 d (realFourierLp d k) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (mFourierL2 d k + mFourierL2 d (-k)) := by
  apply Lp.ext
  filter_upwards [coeFn_ofRealL2 (realFourierLp d k), coeFn_realFourierLp d k,
    Lp.coeFn_smul ((Real.sqrt 2 / 2 : ℝ) : ℂ) (mFourierL2 d k + mFourierL2 d (-k)),
    Lp.coeFn_add (mFourierL2 d k) (mFourierL2 d (-k)),
    coeFn_mFourierL2 d k, coeFn_mFourierL2 d (-k)] with x h1 h2 h3 h4 h5 h6
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h3 h4
  rw [h1, h2, h3, h4, h5, h6, realFourier_of_lexPos hk, UnitAddTorus.mFourier_neg,
    Complex.add_conj]
  push_cast; ring

private lemma ofRealL2_realFourierLp_lexPos_neg {d : ℕ} {k : Fin d → ℤ} (hk : lexPos (-k)) :
    ofRealL2 d (realFourierLp d k) =
      (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) • (mFourierL2 d (-k) - mFourierL2 d k) := by
  apply Lp.ext
  filter_upwards [coeFn_ofRealL2 (realFourierLp d k), coeFn_realFourierLp d k,
    Lp.coeFn_smul (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
      (mFourierL2 d (-k) - mFourierL2 d k),
    Lp.coeFn_sub (mFourierL2 d (-k)) (mFourierL2 d k),
    coeFn_mFourierL2 d k, coeFn_mFourierL2 d (-k)] with x h1 h2 h3 h4 h5 h6
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3 h4
  rw [h1, h2, h3, h4, h5, h6, realFourier_of_lexPos_neg hk]
  have hconj : UnitAddTorus.mFourier k x = conj (UnitAddTorus.mFourier (-k) x) := by
    simpa using (UnitAddTorus.mFourier_neg (n := -k) (x := x))
  rw [hconj, Complex.sub_conj]
  push_cast
  calc (Real.sqrt 2 : ℂ) * ((UnitAddTorus.mFourier (-k) x).im : ℂ)
      = -((Real.sqrt 2 : ℂ) * ((UnitAddTorus.mFourier (-k) x).im : ℂ)) * Complex.I ^ 2 := by
        rw [Complex.I_sq]; ring
    _ = -((Real.sqrt 2 : ℂ) / 2) * Complex.I *
          (2 * ((UnitAddTorus.mFourier (-k) x).im : ℂ) * Complex.I) := by ring

private lemma mFourierL2_eq_ofRealL2_lexPos {d : ℕ} {k : Fin d → ℤ} (hk : lexPos k) :
    mFourierL2 d k =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
        (ofRealL2 d (realFourierLp d k) + Complex.I • ofRealL2 d (realFourierLp d (-k))) := by
  have hk' : lexPos (- -k) := by simpa using hk
  rw [ofRealL2_realFourierLp_lexPos hk, ofRealL2_realFourierLp_lexPos_neg hk']
  simp only [neg_neg, smul_smul, smul_add, smul_sub]
  have hc1 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      (Complex.I * (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)) = (1 / 2 : ℂ) := by
    calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (Complex.I * (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I))
        = -(((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
            (Complex.I * Complex.I) := by ring
      _ = (1 / 2 : ℂ) := by rw [sqrt2_div2_mul_self, Complex.I_mul_I]; norm_num
  rw [sqrt2_div2_mul_self, hc1]
  module

private lemma mFourierL2_eq_ofRealL2_lexPos_neg {d : ℕ} {k : Fin d → ℤ} (hk : lexPos (-k)) :
    mFourierL2 d k =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
        (ofRealL2 d (realFourierLp d (-k)) - Complex.I • ofRealL2 d (realFourierLp d k)) := by
  rw [ofRealL2_realFourierLp_lexPos hk, ofRealL2_realFourierLp_lexPos_neg hk]
  simp only [neg_neg, smul_smul, smul_add, smul_sub]
  have hc1 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      (Complex.I * (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)) = (1 / 2 : ℂ) := by
    calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (Complex.I * (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I))
        = -(((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
            (Complex.I * Complex.I) := by ring
      _ = (1 / 2 : ℂ) := by rw [sqrt2_div2_mul_self, Complex.I_mul_I]; norm_num
  rw [sqrt2_div2_mul_self, hc1]
  module

theorem orthonormal_realFourierLp (d : ℕ) : Orthonormal ℝ (realFourierLp d) := by
  classical
  have hm := orthonormal_iff_ite.mp (orthonormal_mFourierL2 d)
  rw [orthonormal_iff_ite]
  intro k m
  have hcomplex : (⟪realFourierLp d k, realFourierLp d m⟫_ℝ : ℂ) =
      (if k = m then (1 : ℂ) else 0) := by
    rw [← inner_ofRealL2]
    rcases lexPos_trichotomy k with rfl | hk | hk <;>
      rcases lexPos_trichotomy m with rfl | hm' | hm'
    · rw [ofRealL2_realFourierLp_zero, hm 0 0]
    · rw [ofRealL2_realFourierLp_zero, ofRealL2_realFourierLp_lexPos hm',
        inner_smul_right, inner_add_right, hm 0 m, hm 0 (-m)]
      have h1 : (0 : Fin d → ℤ) ≠ m := (lexPos_ne_zero hm').symm
      have h2 : (0 : Fin d → ℤ) ≠ -m := (neg_ne_zero.mpr (lexPos_ne_zero hm')).symm
      simp [h1, h2]
    · rw [ofRealL2_realFourierLp_zero, ofRealL2_realFourierLp_lexPos_neg hm',
        inner_smul_right, inner_sub_right, hm 0 (-m), hm 0 m]
      have h1 : (0 : Fin d → ℤ) ≠ -m := (lexPos_ne_zero hm').symm
      have h2 : (0 : Fin d → ℤ) ≠ m := by
        intro h; subst h; simp only [neg_zero] at hm'; exact not_lexPos_zero hm'
      simp [h1, h2]
    · rw [ofRealL2_realFourierLp_lexPos hk, ofRealL2_realFourierLp_zero,
        inner_smul_left, inner_add_left, hm k 0, hm (-k) 0]
      have h1 : k ≠ 0 := lexPos_ne_zero hk
      have h2 : -k ≠ 0 := neg_ne_zero.mpr h1
      simp [h1, h2]
    · rw [ofRealL2_realFourierLp_lexPos hk, ofRealL2_realFourierLp_lexPos hm',
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        hm k m, hm k (-m), hm (-k) m, hm (-k) (-m)]
      have hknm : k ≠ -m := fun h ↦ lexPos_neg_not_lexPos hm' (h ▸ hk)
      have hnkm : -k ≠ m := fun h ↦ lexPos_neg_not_lexPos hk (h ▸ hm')
      simp only [Complex.conj_ofReal, hknm, hnkm, ↓reduceIte, neg_inj, add_zero, zero_add]
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte]; linear_combination 2 * sqrt2_div2_mul_self
      · simp [hkm]
    · rw [ofRealL2_realFourierLp_lexPos hk, ofRealL2_realFourierLp_lexPos_neg hm',
        inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
        hm k (-m), hm k m, hm (-k) (-m), hm (-k) m]
      have hkm : k ≠ m := fun h ↦ lexPos_neg_not_lexPos hk (h ▸ hm')
      have hnknm : -k ≠ -m := fun h ↦ hkm (neg_inj.mp h)
      have hiff : (-k = m) ↔ (k = -m) := by
        constructor <;> intro h <;> [rw [← neg_neg k, h]; rw [h, neg_neg]]
      simp only [hkm, hnknm, ↓reduceIte, hiff, sub_zero, zero_sub, add_neg_cancel, mul_zero]
    · rw [ofRealL2_realFourierLp_lexPos_neg hk, ofRealL2_realFourierLp_zero,
        inner_smul_left, inner_sub_left, hm (-k) 0, hm k 0]
      have h1 : -k ≠ 0 := lexPos_ne_zero hk
      have h2 : k ≠ 0 := fun h ↦ h1 (by simp [h])
      simp [h1, h2]
    · rw [ofRealL2_realFourierLp_lexPos_neg hk, ofRealL2_realFourierLp_lexPos hm',
        inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
        hm (-k) m, hm (-k) (-m), hm k m, hm k (-m)]
      have hkm : k ≠ m := fun h ↦ lexPos_neg_not_lexPos hm' (h ▸ hk)
      have hnknm : -k ≠ -m := fun h ↦ hkm (neg_inj.mp h)
      have hiff : (k = -m) ↔ (-k = m) := by
        constructor <;> intro h <;> [rw [h, neg_neg]; rw [← neg_neg k, h]]
      simp only [hkm, hnknm, ↓reduceIte, hiff, add_zero, zero_add, sub_self, mul_zero]
    · rw [ofRealL2_realFourierLp_lexPos_neg hk, ofRealL2_realFourierLp_lexPos_neg hm',
        inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
        hm (-k) (-m), hm (-k) m, hm k (-m), hm k m]
      have hknm : k ≠ -m := fun h ↦ lexPos_neg_not_lexPos hm' (by simpa [h] using hk)
      have hnkm : -k ≠ m := fun h ↦ lexPos_neg_not_lexPos hk (by simpa [h] using hm')
      simp only [hknm, hnkm, ↓reduceIte, neg_inj, sub_zero, zero_sub, sub_neg_eq_add,
        map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte]
        have hcoef : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) *
            (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) = (1 / 2 : ℂ) := by
          calc (((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) *
                (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
              = -(((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
                  (Complex.I * Complex.I) := by ring
            _ = (1 / 2 : ℂ) := by rw [sqrt2_div2_mul_self, Complex.I_mul_I]; norm_num
        linear_combination 2 * hcoef
      · simp [hkm]
  by_cases hkm : k = m
  · subst hkm; simp only [↓reduceIte] at hcomplex ⊢; exact_mod_cast hcomplex
  · simp only [hkm, ↓reduceIte] at hcomplex ⊢; exact_mod_cast hcomplex

theorem span_realFourierLp_closure_eq_top (d : ℕ) :
    (Submodule.span ℝ (Set.range (realFourierLp d))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf
  have horth_real : ∀ k : Fin d → ℤ, ⟪realFourierLp d k, f⟫_ℝ = 0 := fun k ↦
    hf (realFourierLp d k) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
  have horth_cplx : ∀ k : Fin d → ℤ, ⟪mFourierL2 d k, ofRealL2 d f⟫_ℂ = 0 := by
    intro k
    rcases lexPos_trichotomy k with rfl | hk | hk
    · rw [← ofRealL2_realFourierLp_zero, inner_ofRealL2, horth_real 0, Complex.ofReal_zero]
    · rw [mFourierL2_eq_ofRealL2_lexPos hk, inner_smul_left, inner_add_left,
        inner_smul_left, inner_ofRealL2, inner_ofRealL2, horth_real k, horth_real (-k)]
      simp
    · rw [mFourierL2_eq_ofRealL2_lexPos_neg hk, inner_smul_left, inner_sub_left,
        inner_smul_left, inner_ofRealL2, inner_ofRealL2, horth_real (-k), horth_real k]
      simp
  have hspan_orth : ∀ v ∈ Submodule.span ℂ (Set.range (mFourierL2 d)),
      ⟪v, ofRealL2 d f⟫_ℂ = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
    rintro _ ⟨k, rfl⟩
    exact horth_cplx k
  have hclosed : IsClosed {v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) |
      ⟪v, ofRealL2 d f⟫_ℂ = 0} :=
    isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
  have hcl_sub : closure (Submodule.span ℂ (Set.range (mFourierL2 d)) :
      Set (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))) ⊆
      {v | ⟪v, ofRealL2 d f⟫_ℂ = 0} :=
    closure_minimal hspan_orth hclosed
  have hself : ⟪ofRealL2 d f, ofRealL2 d f⟫_ℂ = 0 := by
    apply hcl_sub
    change ofRealL2 d f ∈ (Submodule.span ℂ (Set.range (mFourierL2 d))).topologicalClosure
    rw [span_mFourierL2_closure_eq_top]
    trivial
  have hzero : ofRealL2 d f = 0 := inner_self_eq_zero.mp hself
  exact norm_eq_zero.mp (by rw [← norm_ofRealL2, hzero, norm_zero])

/-- The real orthonormal Fourier Hilbert basis on `L²(𝕋^d, ℝ)`. -/
noncomputable def realFourierBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℝ (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
  HilbertBasis.mk (orthonormal_realFourierLp d) (span_realFourierLp_closure_eq_top d).ge

@[simp]
theorem realFourierBasis_apply (d : ℕ) (k : Fin d → ℤ) :
    realFourierBasis d k = realFourierLp d k :=
  congrFun (HilbertBasis.coe_mk (orthonormal_realFourierLp d)
    (span_realFourierLp_closure_eq_top d).ge) k

/-! ### Periodic Gevrey kernel `K_{d, α, β, p}` -/

/-- The periodic Gevrey kernel `K_{d, α, β, p}(x, y)` on `UnitAddTorus (Fin d)`. -/
noncomputable def gevreyKernel (d : ℕ) (α β p : ℝ) (x y : UnitAddTorus (Fin d)) : ℝ :=
  ∑' k : Fin d → ℤ, gevreyWeight α β p k * (UnitAddTorus.mFourier k (x - y)).re

lemma gevreyKernel_def (d : ℕ) (α β p : ℝ) (x y : UnitAddTorus (Fin d)) :
    gevreyKernel d α β p x y =
      ∑' k : Fin d → ℤ, gevreyWeight α β p k * (UnitAddTorus.mFourier k (x - y)).re := by rfl

private lemma summable_gevreyWeight_mul_mFourier {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (z : UnitAddTorus (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ (gevreyWeight α β p k : ℂ) * UnitAddTorus.mFourier k z := by
  refine Summable.of_norm_bounded (summable_gevreyWeight (d := d) hα hβ hp) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gevreyWeight_nonneg α β p k),
    norm_mFourier_apply, mul_one]

private lemma summable_gevreyWeight_mul_mFourier_re {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (z : UnitAddTorus (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ gevreyWeight α β p k * (UnitAddTorus.mFourier k z).re := by
  refine Summable.of_norm_bounded (summable_gevreyWeight (d := d) hα hβ hp) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gevreyWeight_nonneg α β p k)]
  calc gevreyWeight α β p k * |(UnitAddTorus.mFourier k z).re|
      ≤ gevreyWeight α β p k * ‖UnitAddTorus.mFourier k z‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (gevreyWeight_nonneg α β p k)
    _ = gevreyWeight α β p k := by rw [norm_mFourier_apply, mul_one]

private lemma summable_gevreyWeight_mul_mFourier_im {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (z : UnitAddTorus (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ gevreyWeight α β p k * (UnitAddTorus.mFourier k z).im := by
  refine Summable.of_norm_bounded (summable_gevreyWeight (d := d) hα hβ hp) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gevreyWeight_nonneg α β p k)]
  calc gevreyWeight α β p k * |(UnitAddTorus.mFourier k z).im|
      ≤ gevreyWeight α β p k * ‖UnitAddTorus.mFourier k z‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (gevreyWeight_nonneg α β p k)
    _ = gevreyWeight α β p k := by rw [norm_mFourier_apply, mul_one]

theorem gevreyKernel_eq_complex {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (x y : UnitAddTorus (Fin d)) :
    (gevreyKernel d α β p x y : ℂ) =
      ∑' k : Fin d → ℤ, (gevreyWeight α β p k : ℂ) * UnitAddTorus.mFourier k (x - y) := by
  have hsum := summable_gevreyWeight_mul_mFourier hα hβ hp (x - y)
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_tsum hsum, gevreyKernel_def]
    exact tsum_congr fun k ↦ by simp
  · rw [Complex.ofReal_im, Complex.im_tsum hsum]
    have him : (fun k : Fin d → ℤ ↦
        ((gevreyWeight α β p k : ℂ) * UnitAddTorus.mFourier k (x - y)).im) =
        fun k : Fin d → ℤ ↦ gevreyWeight α β p k * (UnitAddTorus.mFourier k (x - y)).im := by
      ext k; simp
    rw [him, tsum_eq_zero_add_tsum_lexPos
      (summable_gevreyWeight_mul_mFourier_im hα hβ hp (x - y))]
    simp [mFourier_zero_apply, UnitAddTorus.mFourier_neg]

private lemma summable_gevreyWeight_realFourier_mul {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (x y : UnitAddTorus (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ gevreyWeight α β p k * realFourier k x * realFourier k y := by
  refine Summable.of_norm_bounded ((summable_gevreyWeight (d := d) hα hβ hp).mul_left 2) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gevreyWeight_nonneg α β p k)]
  have hmul : |realFourier k x| * |realFourier k y| ≤ 2 := by
    calc |realFourier k x| * |realFourier k y|
        ≤ Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul (abs_realFourier_le k x) (abs_realFourier_le k y)
            (abs_nonneg _) (Real.sqrt_nonneg 2)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  calc gevreyWeight α β p k * |realFourier k x| * |realFourier k y|
      = gevreyWeight α β p k * (|realFourier k x| * |realFourier k y|) := mul_assoc _ _ _
    _ ≤ gevreyWeight α β p k * 2 :=
        mul_le_mul_of_nonneg_left hmul (gevreyWeight_nonneg α β p k)
    _ = 2 * gevreyWeight α β p k := mul_comm _ _

theorem gevreyKernel_eq_tsum_realFourier {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (x y : UnitAddTorus (Fin d)) :
    gevreyKernel d α β p x y =
      ∑' k : Fin d → ℤ, gevreyWeight α β p k * realFourier k x * realFourier k y := by
  rw [gevreyKernel_def,
    tsum_eq_zero_add_tsum_lexPos (summable_gevreyWeight_mul_mFourier_re hα hβ hp (x - y)),
    tsum_eq_zero_add_tsum_lexPos (summable_gevreyWeight_realFourier_mul hα hβ hp x y)]
  congr 1
  · simp [mFourier_zero_apply]
  · refine tsum_congr fun ⟨k, hk⟩ ↦ ?_
    simp only [gevreyWeight_neg, UnitAddTorus.mFourier_neg, Complex.conj_re]
    linear_combination -gevreyWeight α β p k * realFourier_pair_identity hk x y

lemma gevreyKernel_symm (d : ℕ) (α β p : ℝ) (x y : UnitAddTorus (Fin d)) :
    gevreyKernel d α β p x y = gevreyKernel d α β p y x := by
  rw [gevreyKernel_def, gevreyKernel_def]
  refine tsum_congr fun k ↦ ?_
  have hre : (UnitAddTorus.mFourier k (x - y)).re = (UnitAddTorus.mFourier k (y - x)).re := by
    rw [mFourier_sub, mFourier_sub]; simp [Complex.mul_re, mul_comm]
  rw [hre]

lemma gevreyKernel_diag (d : ℕ) (α β p : ℝ) (x : UnitAddTorus (Fin d)) :
    gevreyKernel d α β p x x = gevreyTrace d α β p := by
  rw [gevreyKernel_def, gevreyTrace_def]
  refine tsum_congr fun k ↦ ?_
  rw [sub_self, mFourier_eval_zero, Complex.one_re, mul_one]

theorem continuous_gevreyKernel {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    Continuous fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      gevreyKernel d α β p q.1 q.2 := by
  refine continuous_tsum (fun k ↦ ?_) (summable_gevreyWeight (d := d) hα hβ hp) (fun k q ↦ ?_)
  · exact continuous_const.mul
      (Complex.continuous_re.comp
        ((UnitAddTorus.mFourier k).continuous.comp (continuous_fst.sub continuous_snd)))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gevreyWeight_nonneg α β p k)]
    calc gevreyWeight α β p k * |(UnitAddTorus.mFourier k (q.1 - q.2)).re|
        ≤ gevreyWeight α β p k * ‖UnitAddTorus.mFourier k (q.1 - q.2)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (gevreyWeight_nonneg α β p k)
      _ = gevreyWeight α β p k := by rw [norm_mFourier_apply, mul_one]

/-! ### Periodic Gevrey RKHS `G^{α, β, p}(𝕋^d)` -/

/-- The periodic Gevrey reproducing kernel Hilbert space `G^{α, β, p}(𝕋^d)`, realized via its
orthonormal real Fourier coefficient sequence in `ℓ²(ℤ^d, ℝ)`. -/
@[ext]
structure GevreySpace (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) where
  /-- The `ℓ²(ℤ^d, ℝ)` sequence of normalized real Fourier coefficients. -/
  toℓ2 : lp (fun _ : Fin d → ℤ ↦ ℝ) 2

section GevreySpaceInstances

variable {d : ℕ} {α β p : ℝ} {hα : 0 < α} {hβ : 0 < β} {hp : 0 < p}

noncomputable instance : NormedAddCommGroup (GevreySpace d α β p hα hβ hp) where
  add f g := ⟨f.toℓ2 + g.toℓ2⟩
  add_assoc f g h := GevreySpace.ext (add_assoc f.toℓ2 g.toℓ2 h.toℓ2)
  zero := ⟨0⟩
  zero_add f := GevreySpace.ext (zero_add f.toℓ2)
  add_zero f := GevreySpace.ext (add_zero f.toℓ2)
  nsmul n f := ⟨n • f.toℓ2⟩
  nsmul_zero f := GevreySpace.ext (zero_nsmul f.toℓ2)
  nsmul_succ n f := GevreySpace.ext (succ_nsmul f.toℓ2 n)
  neg f := ⟨-f.toℓ2⟩
  sub f g := ⟨f.toℓ2 - g.toℓ2⟩
  sub_eq_add_neg f g := GevreySpace.ext (sub_eq_add_neg f.toℓ2 g.toℓ2)
  zsmul n f := ⟨n • f.toℓ2⟩
  zsmul_zero' f := GevreySpace.ext (zero_zsmul f.toℓ2)
  zsmul_succ' n f := GevreySpace.ext (SubNegMonoid.zsmul_succ' n f.toℓ2)
  zsmul_neg' n f := GevreySpace.ext (SubNegMonoid.zsmul_neg' n f.toℓ2)
  neg_add_cancel f := GevreySpace.ext (neg_add_cancel f.toℓ2)
  add_comm f g := GevreySpace.ext (add_comm f.toℓ2 g.toℓ2)
  norm f := ‖f.toℓ2‖
  dist f g := dist f.toℓ2 g.toℓ2
  dist_self f := dist_self f.toℓ2
  dist_comm f g := dist_comm f.toℓ2 g.toℓ2
  dist_triangle f g h := dist_triangle f.toℓ2 g.toℓ2 h.toℓ2
  dist_eq f g := by
    change dist f.toℓ2 g.toℓ2 = ‖-f.toℓ2 + g.toℓ2‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  eq_of_dist_eq_zero h := GevreySpace.ext (eq_of_dist_eq_zero h)

noncomputable instance : InnerProductSpace ℝ (GevreySpace d α β p hα hβ hp) where
  smul c f := ⟨c • f.toℓ2⟩
  one_smul f := GevreySpace.ext (one_smul ℝ f.toℓ2)
  mul_smul a b f := GevreySpace.ext (mul_smul a b f.toℓ2)
  smul_zero a := GevreySpace.ext (smul_zero a)
  smul_add a f g := GevreySpace.ext (smul_add a f.toℓ2 g.toℓ2)
  add_smul a b f := GevreySpace.ext (add_smul a b f.toℓ2)
  zero_smul f := GevreySpace.ext (zero_smul ℝ f.toℓ2)
  norm_smul_le c f := norm_smul_le c f.toℓ2
  inner f g := ⟪f.toℓ2, g.toℓ2⟫_ℝ
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner f.toℓ2
  conj_inner_symm f g := inner_conj_symm f.toℓ2 g.toℓ2
  add_left f g h := inner_add_left f.toℓ2 g.toℓ2 h.toℓ2
  smul_left f g c := inner_smul_left f.toℓ2 g.toℓ2 c

@[simp]
lemma toℓ2_zero : ((0 : GevreySpace d α β p hα hβ hp).toℓ2) = 0 := by rfl

@[simp]
lemma toℓ2_add (f g : GevreySpace d α β p hα hβ hp) : (f + g).toℓ2 = f.toℓ2 + g.toℓ2 := by rfl

@[simp]
lemma toℓ2_sub (f g : GevreySpace d α β p hα hβ hp) : (f - g).toℓ2 = f.toℓ2 - g.toℓ2 := by rfl

@[simp]
lemma toℓ2_neg (f : GevreySpace d α β p hα hβ hp) : (-f).toℓ2 = -f.toℓ2 := by rfl

@[simp]
lemma toℓ2_smul (c : ℝ) (f : GevreySpace d α β p hα hβ hp) : (c • f).toℓ2 = c • f.toℓ2 := by rfl

@[simp]
lemma norm_gevreySpace_eq (f : GevreySpace d α β p hα hβ hp) : ‖f‖ = ‖f.toℓ2‖ := by rfl

@[simp]
lemma inner_gevreySpace_eq (f g : GevreySpace d α β p hα hβ hp) :
    ⟪f, g⟫_ℝ = ⟪f.toℓ2, g.toℓ2⟫_ℝ := by rfl

/-- The canonical isometric isomorphism `GevreySpace d α β p hα hβ hp ≃ₗᵢ[ℝ] ℓ²(ℤ^d, ℝ)`. -/
noncomputable def gevreyToℓ2Equiv (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    GevreySpace d α β p hα hβ hp ≃ₗᵢ[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) 2 where
  toFun f := f.toℓ2
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
lemma gevreyToℓ2Equiv_apply (f : GevreySpace d α β p hα hβ hp) :
    gevreyToℓ2Equiv d α β p hα hβ hp f = f.toℓ2 := by rfl

@[simp]
lemma gevreyToℓ2Equiv_symm_apply (u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    (gevreyToℓ2Equiv d α β p hα hβ hp).symm u = ⟨u⟩ := by rfl

instance : CompleteSpace (GevreySpace d α β p hα hβ hp) :=
  ((gevreyToℓ2Equiv d α β p hα hβ hp).isometry.isUniformInducing.completeSpace_congr
    (gevreyToℓ2Equiv d α β p hα hβ hp).surjective).mpr inferInstance

/-- The canonical orthonormal Hilbert basis of `GevreySpace d α β p hα hβ hp`. -/
noncomputable def gevreyBasis (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    HilbertBasis (Fin d → ℤ) ℝ (GevreySpace d α β p hα hβ hp) :=
  ⟨gevreyToℓ2Equiv d α β p hα hβ hp⟩

lemma gevreyBasis_repr (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    (gevreyBasis d α β p hα hβ hp).repr = gevreyToℓ2Equiv d α β p hα hβ hp := by rfl

@[simp]
lemma toℓ2_gevreyBasis (k : Fin d → ℤ) :
    (gevreyBasis d α β p hα hβ hp k).toℓ2 = lp.single 2 k (1 : ℝ) := by
  have h := (gevreyBasis d α β p hα hβ hp).repr_self k
  simpa [gevreyBasis_repr] using h

private lemma lp_inner_eq_tsum (u v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ, u k * v k := by
  let b := gevreyBasis d 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  have h := b.tsum_inner_mul_inner ⟨u⟩ ⟨v⟩
  rw [inner_gevreySpace_eq] at h
  rw [← h]
  refine tsum_congr fun k ↦ ?_
  have h1 : ⟪(⟨u⟩ : GevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one), b k⟫_ℝ = u k := by
    rw [real_inner_comm]
    simpa [b, gevreyBasis_repr] using (b.repr_apply_apply ⟨u⟩ k).symm
  have h2 : ⟪b k, (⟨v⟩ : GevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one)⟫_ℝ = v k := by
    simpa [b, gevreyBasis_repr] using (b.repr_apply_apply ⟨v⟩ k).symm
  rw [h1, h2]

private lemma norm_sq_gevreySpace_eq_tsum (f : GevreySpace d α β p hα hβ hp) :
    ‖f‖ ^ 2 = ∑' k : Fin d → ℤ, (f.toℓ2 k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gevreySpace_eq, lp_inner_eq_tsum]
  exact tsum_congr fun k ↦ (sq (f.toℓ2 k)).symm

private noncomputable def kerVec (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (x : UnitAddTorus (Fin d)) : GevreySpace d α β p hα hβ hp :=
  ⟨⟨fun k ↦ Real.sqrt (gevreyWeight α β p k) * realFourier k x, by
    change Memℓp (fun k ↦ Real.sqrt (gevreyWeight α β p k) * realFourier k x) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_gevreyWeight (d := d) hα hβ hp).mul_left 2)
    rw [mul_pow, Real.sq_sqrt (gevreyWeight_nonneg α β p k)]
    have hle : (realFourier k x) ^ 2 ≤ 2 := by
      have h2 := mul_self_le_mul_self (abs_nonneg _) (abs_realFourier_le k x)
      simpa [sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h2
    calc gevreyWeight α β p k * (realFourier k x) ^ 2
        ≤ gevreyWeight α β p k * 2 :=
          mul_le_mul_of_nonneg_left hle (gevreyWeight_nonneg α β p k)
      _ = 2 * gevreyWeight α β p k := mul_comm _ _⟩⟩

private lemma toℓ2_kerVec (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    (kerVec d α β p hα hβ hp x).toℓ2 k =
      Real.sqrt (gevreyWeight α β p k) * realFourier k x := rfl

private lemma inner_kerVec_kerVec (x y : UnitAddTorus (Fin d)) :
    ⟪kerVec d α β p hα hβ hp x, kerVec d α β p hα hβ hp y⟫_ℝ = gevreyKernel d α β p x y := by
  rw [inner_gevreySpace_eq, lp_inner_eq_tsum, gevreyKernel_eq_tsum_realFourier hα hβ hp x y]
  refine tsum_congr fun k ↦ ?_
  simp only [toℓ2_kerVec]
  calc (Real.sqrt (gevreyWeight α β p k) * realFourier k x) *
        (Real.sqrt (gevreyWeight α β p k) * realFourier k y)
      = (Real.sqrt (gevreyWeight α β p k) * Real.sqrt (gevreyWeight α β p k)) *
          realFourier k x * realFourier k y := by ring
    _ = gevreyWeight α β p k * realFourier k x * realFourier k y := by
        rw [Real.mul_self_sqrt (gevreyWeight_nonneg α β p k)]

private lemma norm_kerVec_sq (x : UnitAddTorus (Fin d)) :
    ‖kerVec d α β p hα hβ hp x‖ ^ 2 = gevreyTrace d α β p := by
  rw [← real_inner_self_eq_norm_sq, inner_kerVec_kerVec, gevreyKernel_diag]

/-- Pointwise evaluation of a Gevrey function `f ∈ G^{α, β, p}(𝕋^d)` at `x ∈ 𝕋^d`. -/
noncomputable def evalGevrey (f : GevreySpace d α β p hα hβ hp)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑' k : Fin d → ℤ, Real.sqrt (gevreyWeight α β p k) * f.toℓ2 k * realFourier k x

lemma evalGevrey_def (f : GevreySpace d α β p hα hβ hp) (x : UnitAddTorus (Fin d)) :
    evalGevrey f x =
      ∑' k : Fin d → ℤ, Real.sqrt (gevreyWeight α β p k) * f.toℓ2 k * realFourier k x := by rfl

private lemma evalGevrey_eq_inner_kerVec (f : GevreySpace d α β p hα hβ hp)
    (x : UnitAddTorus (Fin d)) :
    evalGevrey f x = ⟪kerVec d α β p hα hβ hp x, f⟫_ℝ := by
  rw [evalGevrey_def, inner_gevreySpace_eq, lp_inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [toℓ2_kerVec]; ring

private lemma abs_evalGevrey_le (f : GevreySpace d α β p hα hβ hp)
    (x : UnitAddTorus (Fin d)) :
    |evalGevrey f x| ≤ Real.sqrt (gevreyTrace d α β p) * ‖f‖ := by
  rw [evalGevrey_eq_inner_kerVec]
  calc |⟪kerVec d α β p hα hβ hp x, f⟫_ℝ|
      ≤ ‖kerVec d α β p hα hβ hp x‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt (gevreyTrace d α β p) * ‖f‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (kerVec d α β p hα hβ hp x)), norm_kerVec_sq]

theorem continuous_evalGevrey (f : GevreySpace d α β p hα hβ hp) :
    Continuous (evalGevrey f) := by
  have hsq : Summable fun k : Fin d → ℤ ↦ (f.toℓ2 k) ^ 2 := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hbound : Summable fun k : Fin d → ℤ ↦
      Real.sqrt 2 * ((gevreyWeight α β p k + (f.toℓ2 k) ^ 2) / 2) :=
    (((summable_gevreyWeight (d := d) hα hβ hp).add hsq).div_const 2).mul_left (Real.sqrt 2)
  refine continuous_tsum (fun k ↦ continuous_const.mul (realFourier k).continuous) hbound
    (fun k x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg (gevreyWeight α β p k))]
  have ham : Real.sqrt (gevreyWeight α β p k) * |f.toℓ2 k| ≤
      (gevreyWeight α β p k + (f.toℓ2 k) ^ 2) / 2 := by
    have h0 : 0 ≤ (Real.sqrt (gevreyWeight α β p k) - |f.toℓ2 k|) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (gevreyWeight α β p k)) ^ 2 = gevreyWeight α β p k :=
      Real.sq_sqrt (gevreyWeight_nonneg α β p k)
    have h2 : |f.toℓ2 k| ^ 2 = (f.toℓ2 k) ^ 2 := sq_abs _
    nlinarith
  have hnn : 0 ≤ (gevreyWeight α β p k + (f.toℓ2 k) ^ 2) / 2 :=
    div_nonneg (add_nonneg (gevreyWeight_nonneg α β p k) (sq_nonneg _)) (by norm_num)
  calc Real.sqrt (gevreyWeight α β p k) * |f.toℓ2 k| * |realFourier k x|
      ≤ ((gevreyWeight α β p k + (f.toℓ2 k) ^ 2) / 2) * Real.sqrt 2 :=
        mul_le_mul ham (abs_realFourier_le k x) (abs_nonneg _) hnn
    _ = Real.sqrt 2 * ((gevreyWeight α β p k + (f.toℓ2 k) ^ 2) / 2) := mul_comm _ _

/-- The continuous linear embedding `G^{α, β, p}(𝕋^d) →L[ℝ] C(𝕋^d, ℝ)`. -/
noncomputable def gevreyEmbedC (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    GevreySpace d α β p hα hβ hp →L[ℝ] C(UnitAddTorus (Fin d), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨evalGevrey f, continuous_evalGevrey f⟩
      map_add' := fun f g ↦ by ext x; simp [evalGevrey_eq_inner_kerVec, inner_add_right]
      map_smul' := fun c f ↦ by ext x; simp [evalGevrey_eq_inner_kerVec, inner_smul_right] }
    (Real.sqrt (gevreyTrace d α β p))
    (fun f ↦ (ContinuousMap.norm_le _
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_evalGevrey_le f x)

@[simp]
lemma gevreyEmbedC_apply (f : GevreySpace d α β p hα hβ hp) (x : UnitAddTorus (Fin d)) :
    gevreyEmbedC d α β p hα hβ hp f x = evalGevrey f x := by rfl

/-- The continuous linear embedding `S_d : G^{α, β, p}(𝕋^d) →L[ℝ] L²(𝕋^d, ℝ)`. -/
noncomputable def gevreyEmbedL2 (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    GevreySpace d α β p hα hβ hp →L[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ).comp
    (gevreyEmbedC d α β p hα hβ hp)

lemma gevreyEmbedL2_def (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    gevreyEmbedL2 d α β p hα hβ hp =
      (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ).comp
        (gevreyEmbedC d α β p hα hβ hp) := by rfl

lemma gevreyEmbedL2_apply (f : GevreySpace d α β p hα hβ hp) :
    gevreyEmbedL2 d α β p hα hβ hp f =
      (gevreyEmbedC d α β p hα hβ hp f).toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ := by
  rfl

/-- The continuous linear embedding `S_{∞, d} : G^{α, β, p}(𝕋^d) →L[ℝ] L∞(𝕋^d, ℝ)`. -/
noncomputable def gevreyEmbedLInf (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    GevreySpace d α β p hα hβ hp →L[ℝ] Lp ℝ ∞ (volume : Measure (UnitAddTorus (Fin d))) :=
  (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℝ).comp
    (gevreyEmbedC d α β p hα hβ hp)

lemma gevreyEmbedLInf_def (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    gevreyEmbedLInf d α β p hα hβ hp =
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℝ).comp
        (gevreyEmbedC d α β p hα hβ hp) := by rfl

lemma gevreyEmbedLInf_apply (f : GevreySpace d α β p hα hβ hp) :
    gevreyEmbedLInf d α β p hα hβ hp f =
      (gevreyEmbedC d α β p hα hβ hp f).toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℝ := by
  rfl

theorem norm_gevreyEmbedLInf (f : GevreySpace d α β p hα hβ hp) :
    ‖gevreyEmbedLInf d α β p hα hβ hp f‖ = ‖gevreyEmbedC d α β p hα hβ hp f‖ := by
  set g : C(UnitAddTorus (Fin d), ℝ) := gevreyEmbedC d α β p hα hβ hp f
  rw [gevreyEmbedLInf_apply]
  apply le_antisymm
  · have hle := ContinuousMap.toLp_norm_le (α := UnitAddTorus (Fin d)) (E := ℝ) (𝕜 := ℝ)
      (p := ∞) (μ := (volume : Measure (UnitAddTorus (Fin d))))
    have hnorm : ‖(ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℝ :
        C(UnitAddTorus (Fin d), ℝ) →L[ℝ]
          Lp ℝ ∞ (volume : Measure (UnitAddTorus (Fin d))))‖ ≤ 1 := by
      simpa using hle
    calc ‖g.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℝ‖
        ≤ ‖(ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℝ :
            C(UnitAddTorus (Fin d), ℝ) →L[ℝ]
              Lp ℝ ∞ (volume : Measure (UnitAddTorus (Fin d))))‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ g
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg g)
      _ = ‖g‖ := one_mul _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
    by_contra hlt
    push Not at hlt
    set c : ℝ := ‖g.toLp ∞ (volume : Measure (UnitAddTorus (Fin d))) ℝ‖
    have hpos : volume {y : UnitAddTorus (Fin d) | c < ‖g y‖} ≠ 0 :=
      (isOpen_lt continuous_const g.continuous.norm).measure_ne_zero volume ⟨x, hlt⟩
    have hae : ∀ᵐ y ∂(volume : Measure (UnitAddTorus (Fin d))), ‖g y‖ ≤ c := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞)
          (volume : Measure (UnitAddTorus (Fin d))) (𝕜 := ℝ) g,
        ae_le_eLpNormEssSup (f := (g.toLp ∞ volume ℝ : UnitAddTorus (Fin d) → ℝ))
          (μ := volume)] with y hy1 hy2
      rw [← hy1]
      have htop : eLpNorm (g.toLp ∞ volume ℝ : UnitAddTorus (Fin d) → ℝ) ∞ volume =
          eLpNormEssSup (g.toLp ∞ volume ℝ : UnitAddTorus (Fin d) → ℝ) volume :=
        eLpNorm_exponent_top (Lp.aestronglyMeasurable _)
      have hfin : eLpNormEssSup (g.toLp ∞ volume ℝ : UnitAddTorus (Fin d) → ℝ) volume ≠ ∞ := by
        rw [← htop]; exact (Lp.eLpNorm_lt_top (g.toLp ∞ volume ℝ)).ne
      have hc : c =
          (eLpNormEssSup (g.toLp ∞ volume ℝ : UnitAddTorus (Fin d) → ℝ) volume).toReal := by
        rw [← htop]; exact Lp.norm_def (g.toLp ∞ volume ℝ)
      rw [hc]
      simpa using ENNReal.toReal_mono hfin hy2
    have hzero : volume {y : UnitAddTorus (Fin d) | c < ‖g y‖} = 0 := by
      have : {y : UnitAddTorus (Fin d) | c < ‖g y‖} =
          {y : UnitAddTorus (Fin d) | ¬ ‖g y‖ ≤ c} := by
        ext y; simp [not_le]
      rw [this]
      exact ae_iff.mp hae
    exact hpos hzero

theorem gevreyEmbedC_gevreyBasis (k : Fin d → ℤ) :
    gevreyEmbedC d α β p hα hβ hp (gevreyBasis d α β p hα hβ hp k) =
      Real.sqrt (gevreyWeight α β p k) • realFourier k := by
  ext x
  rw [gevreyEmbedC_apply, evalGevrey_def, ContinuousMap.smul_apply, smul_eq_mul, tsum_eq_single k]
  · simp [toℓ2_gevreyBasis]
  · intro m hm; simp [toℓ2_gevreyBasis, lp.single_apply, hm]

theorem gevreyEmbedL2_gevreyBasis (k : Fin d → ℤ) :
    gevreyEmbedL2 d α β p hα hβ hp (gevreyBasis d α β p hα hβ hp k) =
      Real.sqrt (gevreyWeight α β p k) • realFourierBasis d k := by
  rw [gevreyEmbedL2_apply, gevreyEmbedC_gevreyBasis, map_smul, realFourierBasis_apply,
    realFourierLp_def]

theorem inner_gevreyEmbedL2_realFourierBasis (f : GevreySpace d α β p hα hβ hp) (k : Fin d → ℤ) :
    ⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ =
      Real.sqrt (gevreyWeight α β p k) * f.toℓ2 k := by
  have hsum : HasSum (fun m : Fin d → ℤ ↦ f.toℓ2 m • gevreyBasis d α β p hα hβ hp m) f := by
    simpa [gevreyBasis_repr] using (gevreyBasis d α β p hα hβ hp).hasSum_repr f
  have hsumL2 : HasSum
      (fun m : Fin d → ℤ ↦
        (f.toℓ2 m * Real.sqrt (gevreyWeight α β p m)) • realFourierBasis d m)
      (gevreyEmbedL2 d α β p hα hβ hp f) := by
    have h1 := hsum.map (gevreyEmbedL2 d α β p hα hβ hp)
      (gevreyEmbedL2 d α β p hα hβ hp).continuous
    refine h1.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [map_smul, gevreyEmbedL2_gevreyBasis, smul_smul]
  have hinner := hsumL2.map (innerSL ℝ (realFourierBasis d k))
    (innerSL ℝ (realFourierBasis d k)).continuous
  have hterm : ∀ m : Fin d → ℤ,
      (if m = k then Real.sqrt (gevreyWeight α β p k) * f.toℓ2 k else 0) =
        (innerSL ℝ (realFourierBasis d k) ∘ fun m ↦
          (f.toℓ2 m * Real.sqrt (gevreyWeight α β p m)) • realFourierBasis d m) m := by
    intro m
    dsimp only [Function.comp_def]
    simp only [innerSL_apply_apply, inner_smul_right]
    rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal k m]
    by_cases hmk : m = k
    · subst hmk; simp [mul_comm]
    · simp [hmk, Ne.symm hmk]
  have hsingle : HasSum
      (fun m : Fin d → ℤ ↦
        if m = k then Real.sqrt (gevreyWeight α β p k) * f.toℓ2 k else 0)
      (Real.sqrt (gevreyWeight α β p k) * f.toℓ2 k) :=
    hasSum_ite_eq k _
  have heq := hsingle.unique (hinner.congr_fun hterm)
  rw [real_inner_comm]
  exact heq.symm

lemma evalGevrey_injective :
    Function.Injective (evalGevrey (d := d) (α := α) (β := β) (p := p) (hα := hα)
      (hβ := hβ) (hp := hp)) := by
  intro f g hfg
  have hC : gevreyEmbedC d α β p hα hβ hp f = gevreyEmbedC d α β p hα hβ hp g :=
    ContinuousMap.ext fun x ↦ congrFun hfg x
  have hL2 : gevreyEmbedL2 d α β p hα hβ hp f = gevreyEmbedL2 d α β p hα hβ hp g := by
    rw [gevreyEmbedL2_apply, gevreyEmbedL2_apply, hC]
  apply GevreySpace.ext
  ext k
  have hk : ⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ =
      ⟪gevreyEmbedL2 d α β p hα hβ hp g, realFourierBasis d k⟫_ℝ := by rw [hL2]
  rw [inner_gevreyEmbedL2_realFourierBasis, inner_gevreyEmbedL2_realFourierBasis] at hk
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (gevreyWeight_pos α β p k)).ne' hk

noncomputable instance : RKHS ℝ (GevreySpace d α β p hα hβ hp) (UnitAddTorus (Fin d)) ℝ where
  coeCLM :=
    { toFun := evalGevrey
      map_add' := fun f g ↦ by ext x; simp [evalGevrey_eq_inner_kerVec, inner_add_right]
      map_smul' := fun c f ↦ by ext x; simp [evalGevrey_eq_inner_kerVec, inner_smul_right]
      cont := continuous_pi fun x ↦ by
        have h : (fun f : GevreySpace d α β p hα hβ hp ↦ evalGevrey f x) =
            fun f ↦ ⟪kerVec d α β p hα hβ hp x, f⟫_ℝ :=
          funext fun f ↦ evalGevrey_eq_inner_kerVec f x
        rw [h]
        exact (innerSL ℝ (kerVec d α β p hα hβ hp x)).continuous }
  coeCLM_injective := evalGevrey_injective

@[simp]
lemma coe_gevreySpace_apply (f : GevreySpace d α β p hα hβ hp) (x : UnitAddTorus (Fin d)) :
    f x = evalGevrey f x := by rfl

theorem rkhs_kernel_gevreySpace (x y : UnitAddTorus (Fin d)) :
    RKHS.kernel (GevreySpace d α β p hα hβ hp) x y 1 = gevreyKernel d α β p x y := by
  have hker : RKHS.kerFun (GevreySpace d α β p hα hβ hp) y 1 =
      kerVec d α β p hα hβ hp y := by
    apply ext_inner_right ℝ
    intro f
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one,
      coe_gevreySpace_apply, evalGevrey_eq_inner_kerVec]
  rw [← RKHS.kerFun_apply (H := GevreySpace d α β p hα hβ hp) y 1 x, hker,
    coe_gevreySpace_apply, evalGevrey_eq_inner_kerVec, inner_kerVec_kerVec]

theorem norm_sq_eq_weighted_realFourier (f : GevreySpace d α β p hα hβ hp) :
    ‖f‖ ^ 2 = ∑' k : Fin d → ℤ,
      Real.exp (2 * β * (lpNorm p k) ^ α) *
        (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ) ^ 2 := by
  rw [norm_sq_gevreySpace_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [inner_gevreyEmbedL2_realFourierBasis, mul_pow,
    Real.sq_sqrt (gevreyWeight_nonneg α β p k), gevreyWeight_def, ← mul_assoc, ← Real.exp_add]
  have h0 : 2 * β * (lpNorm p k) ^ α + -2 * β * (lpNorm p k) ^ α = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

private lemma mFourierCoeff_gevrey_eq_inner (f : GevreySpace d α β p hα hβ hp) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) k =
      ⟪mFourierL2 d k, ofRealL2 d (gevreyEmbedL2 d α β p hα hβ hp f)⟫_ℂ := by
  let fc : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x ↦ (f x : ℂ),
      Complex.continuous_ofReal.comp (gevreyEmbedC d α β p hα hβ hp f).continuous⟩
  have hlp : fc.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ =
      ofRealL2 d (gevreyEmbedL2 d α β p hα hβ hp f) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (UnitAddTorus (Fin d)))
        (𝕜 := ℂ) fc,
      coeFn_ofRealL2 (gevreyEmbedL2 d α β p hα hβ hp f),
      ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (UnitAddTorus (Fin d))) (𝕜 := ℝ)
        (gevreyEmbedC d α β p hα hβ hp f)] with x hx1 hx2 hx3
    rw [hx1, hx2, gevreyEmbedL2_apply, hx3]
    rfl
  rw [← hlp, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, mFourierL2,
    ContinuousMap.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [fc, UnitAddTorus.mFourier_neg, mul_comm]

private lemma norm_sq_sqrt2_div2_mul (a b : ℝ) :
    ‖((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))‖ ^ 2 =
      (a ^ 2 + b ^ 2) / 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.sq_norm]
  have hnormSq : Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
    simp [Complex.normSq_apply]; ring
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hnormSq, hsq]; ring

private lemma norm_sq_mFourierCoeff_gevrey_zero (f : GevreySpace d α β p hα hβ hp) :
    ‖UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) (0 : Fin d → ℤ)‖ ^ 2 =
      (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d 0⟫_ℝ) ^ 2 := by
  rw [mFourierCoeff_gevrey_eq_inner, ← ofRealL2_realFourierLp_zero, inner_ofRealL2,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, real_inner_comm, realFourierBasis_apply]

private lemma norm_sq_mFourierCoeff_gevrey_lexPos (f : GevreySpace d α β p hα hβ hp)
    {k : Fin d → ℤ} (hk : lexPos k) :
    ‖UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2 =
      ((⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ) ^ 2 +
        (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d (-k)⟫_ℝ) ^ 2) / 2 := by
  rw [mFourierCoeff_gevrey_eq_inner, mFourierL2_eq_ofRealL2_lexPos hk,
    inner_smul_left, inner_add_left, inner_smul_left, inner_ofRealL2, inner_ofRealL2]
  simp only [Complex.conj_ofReal, Complex.conj_I]
  have hneg := norm_sq_sqrt2_div2_mul
    ⟪realFourierLp d k, gevreyEmbedL2 d α β p hα hβ hp f⟫_ℝ
    (-⟪realFourierLp d (-k), gevreyEmbedL2 d α β p hα hβ hp f⟫_ℝ)
  have hrew : ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      ((⟪realFourierLp d k, gevreyEmbedL2 d α β p hα hβ hp f⟫_ℝ : ℂ) +
        -Complex.I * (⟪realFourierLp d (-k), gevreyEmbedL2 d α β p hα hβ hp f⟫_ℝ : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        ((⟪realFourierLp d k, gevreyEmbedL2 d α β p hα hβ hp f⟫_ℝ : ℂ) +
          Complex.I *
            ((-⟪realFourierLp d (-k), gevreyEmbedL2 d α β p hα hβ hp f⟫_ℝ : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hrew, hneg, neg_sq,
    real_inner_comm (gevreyEmbedL2 d α β p hα hβ hp f) (realFourierLp d k),
    real_inner_comm (gevreyEmbedL2 d α β p hα hβ hp f) (realFourierLp d (-k)),
    ← realFourierBasis_apply, ← realFourierBasis_apply]

private lemma norm_sq_mFourierCoeff_gevrey_lexPos_neg (f : GevreySpace d α β p hα hβ hp)
    {k : Fin d → ℤ} (hk : lexPos (-k)) :
    ‖UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2 =
      ((⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d (-k)⟫_ℝ) ^ 2 +
        (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ) ^ 2) / 2 := by
  rw [mFourierCoeff_gevrey_eq_inner, mFourierL2_eq_ofRealL2_lexPos_neg hk,
    inner_smul_left, inner_sub_left, inner_smul_left, inner_ofRealL2, inner_ofRealL2]
  simp only [Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_neg_eq_add]
  rw [norm_sq_sqrt2_div2_mul,
    real_inner_comm (gevreyEmbedL2 d α β p hα hβ hp f) (realFourierLp d (-k)),
    real_inner_comm (gevreyEmbedL2 d α β p hα hβ hp f) (realFourierLp d k),
    ← realFourierBasis_apply, ← realFourierBasis_apply]

theorem norm_sq_eq_weighted_mFourierCoeff (f : GevreySpace d α β p hα hβ hp) :
    ‖f‖ ^ 2 = ∑' k : Fin d → ℤ,
      Real.exp (2 * β * (lpNorm p k) ^ α) *
        ‖UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
  have hsum_real : Summable fun k : Fin d → ℤ ↦
      Real.exp (2 * β * (lpNorm p k) ^ α) *
        (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ) ^ 2 := by
    have hsq : Summable fun k : Fin d → ℤ ↦ (f.toℓ2 k) ^ 2 := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.toℓ2.prop
      simpa [Real.norm_eq_abs, sq_abs] using h
    refine hsq.congr fun k ↦ ?_
    rw [inner_gevreyEmbedL2_realFourierBasis, mul_pow,
      Real.sq_sqrt (gevreyWeight_nonneg α β p k), gevreyWeight_def, ← mul_assoc, ← Real.exp_add]
    have h0 : 2 * β * (lpNorm p k) ^ α + -2 * β * (lpNorm p k) ^ α = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hsum_cplx : Summable fun k : Fin d → ℤ ↦
      Real.exp (2 * β * (lpNorm p k) ^ α) *
        ‖UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
    have hneg : Summable fun k : Fin d → ℤ ↦
        Real.exp (2 * β * (lpNorm p (-k)) ^ α) *
          (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d (-k)⟫_ℝ) ^ 2 :=
      hsum_real.comp_injective neg_injective
    have hdom : Summable fun k : Fin d → ℤ ↦
        Real.exp (2 * β * (lpNorm p k) ^ α) *
          ((⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ) ^ 2 +
            (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d (-k)⟫_ℝ) ^ 2) :=
      (hsum_real.add hneg).congr fun k ↦ by simp [lpNorm_neg, mul_add]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
    rcases lexPos_trichotomy k with rfl | hk | hk
    · rw [norm_sq_mFourierCoeff_gevrey_zero]
      have hnn : 0 ≤ (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d (-0)⟫_ℝ) ^ 2 :=
        sq_nonneg _
      nlinarith [Real.exp_pos (2 * β * (lpNorm p (0 : Fin d → ℤ)) ^ α)]
    · rw [norm_sq_mFourierCoeff_gevrey_lexPos f hk]
      have hnn : 0 ≤ (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ) ^ 2 +
          (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d (-k)⟫_ℝ) ^ 2 := by positivity
      nlinarith [Real.exp_pos (2 * β * (lpNorm p k) ^ α)]
    · rw [norm_sq_mFourierCoeff_gevrey_lexPos_neg f hk]
      have hnn : 0 ≤ (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d k⟫_ℝ) ^ 2 +
          (⟪gevreyEmbedL2 d α β p hα hβ hp f, realFourierBasis d (-k)⟫_ℝ) ^ 2 := by positivity
      nlinarith [Real.exp_pos (2 * β * (lpNorm p k) ^ α)]
  rw [norm_sq_eq_weighted_realFourier,
    tsum_eq_zero_add_tsum_lexPos hsum_real, tsum_eq_zero_add_tsum_lexPos hsum_cplx]
  congr 1
  · rw [norm_sq_mFourierCoeff_gevrey_zero]
  · refine tsum_congr fun ⟨k, hk⟩ ↦ ?_
    have hk' : lexPos (- -k) := by simpa using hk
    rw [norm_sq_mFourierCoeff_gevrey_lexPos f hk,
      norm_sq_mFourierCoeff_gevrey_lexPos_neg f hk']
    simp only [lpNorm_neg, neg_neg]; ring

/-! ### Gevrey covariance operator on `L²(𝕋^d, ℝ)` -/

/-- The Gevrey covariance operator `C_{ν_d} = S_d S_d^*` on `L²(𝕋^d, ℝ)`. -/
noncomputable def gevreyCovOp (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  (gevreyEmbedL2 d α β p hα hβ hp).comp (gevreyEmbedL2 d α β p hα hβ hp).adjoint

lemma gevreyCovOp_def (d : ℕ) (α β p : ℝ) (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    gevreyCovOp d α β p hα hβ hp =
      (gevreyEmbedL2 d α β p hα hβ hp).comp (gevreyEmbedL2 d α β p hα hβ hp).adjoint := by rfl

theorem gevreyEmbedL2_adjoint_apply_realFourierBasis (k : Fin d → ℤ) :
    (gevreyEmbedL2 d α β p hα hβ hp).adjoint (realFourierBasis d k) =
      Real.sqrt (gevreyWeight α β p k) • gevreyBasis d α β p hα hβ hp k := by
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
    inner_gevreyEmbedL2_realFourierBasis, inner_smul_left, conj_trivial]
  have hrepr : ⟪gevreyBasis d α β p hα hβ hp k, g⟫_ℝ = g.toℓ2 k := by
    simpa [gevreyBasis_repr] using ((gevreyBasis d α β p hα hβ hp).repr_apply_apply g k).symm
  rw [hrepr]

theorem gevreyCovOp_apply_realFourierBasis (k : Fin d → ℤ) :
    gevreyCovOp d α β p hα hβ hp (realFourierBasis d k) =
      gevreyWeight α β p k • realFourierBasis d k := by
  rw [gevreyCovOp_def, ContinuousLinearMap.comp_apply,
    gevreyEmbedL2_adjoint_apply_realFourierBasis, map_smul, gevreyEmbedL2_gevreyBasis,
    smul_smul, Real.mul_self_sqrt (gevreyWeight_nonneg α β p k)]

theorem gevreyCovOp_ae_eq_integral
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (gevreyCovOp d α β p hα hβ hp f : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y : UnitAddTorus (Fin d), gevreyKernel d α β p x y * f y := by
  set g : GevreySpace d α β p hα hβ hp := (gevreyEmbedL2 d α β p hα hβ hp).adjoint f
  have h1 : (gevreyCovOp d α β p hα hβ hp f : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ evalGevrey g x := by
    rw [gevreyCovOp_def, ContinuousLinearMap.comp_apply, gevreyEmbedL2_apply]
    exact ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (UnitAddTorus (Fin d))) (𝕜 := ℝ)
      (gevreyEmbedC d α β p hα hβ hp g)
  refine h1.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [evalGevrey_eq_inner_kerVec,
    ContinuousLinearMap.adjoint_inner_right (gevreyEmbedL2 d α β p hα hβ hp),
    MeasureTheory.L2.inner_def]
  have hkerC : ∀ y, gevreyEmbedC d α β p hα hβ hp (kerVec d α β p hα hβ hp x) y =
      gevreyKernel d α β p x y := fun y ↦ by
    rw [gevreyEmbedC_apply, evalGevrey_eq_inner_kerVec, inner_kerVec_kerVec, gevreyKernel_symm]
  have hae : (fun y ↦
      ⟪(gevreyEmbedL2 d α β p hα hβ hp (kerVec d α β p hα hβ hp x)) y, f y⟫_ℝ) =ᵐ[volume]
      fun y ↦ gevreyKernel d α β p x y * f y := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (UnitAddTorus (Fin d)))
      (𝕜 := ℝ) (gevreyEmbedC d α β p hα hβ hp (kerVec d α β p hα hβ hp x))] with y hy
    rw [gevreyEmbedL2_apply, hy, hkerC y, real_inner_eq_re_inner, RCLike.re_to_real,
      RCLike.inner_apply, conj_trivial, mul_comm]
  exact integral_congr_ae hae

end GevreySpaceInstances

end Papers.arxiv_2412_14791
