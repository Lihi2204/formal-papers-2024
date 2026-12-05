module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Hoekstra, Daan Crommelin, Wouter
   Edeling, "Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics",
   arXiv:2407.14132, https://arxiv.org/abs/2407.14132, DOI:
   https://doi.org/10.1016/j.compfluid.2024.106469. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Fourier Discretization, Spectral Filters, and Discrete Laplacian Operators

Formalization of Sections 2.1–2.3 (`eq:EZ`, $\hat{R}_C$, $\hat{R}_{[0,15]}$, $\hat{R}_{[16,21]}$),
Section 3.2 ($\hat{G}$ and inverse), and Appendix D (lines 987–1041: $\hat{\nabla}^2$,
$\hat{\nabla}^{-2}$, moment inequality, and inverse-Laplacian bounds) of
`main.tex`, verified under standard Lean axioms.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2407_14132

/-! ### Discrete 2D Grid Fields and $L^2$ Inner Product -/
section GridFields

/-- A real-valued scalar field on an $N \times N$ doubly periodic discrete grid. -/
@[ext] structure GridField2D (N : ℕ) where
  /-- Pointwise field value at grid site `x : ZMod N × ZMod N`. -/
  val : ZMod N × ZMod N → ℝ

instance instZeroGridField2D (N : ℕ) : Zero (GridField2D N) := ⟨⟨0⟩⟩
instance instAddGridField2D (N : ℕ) : Add (GridField2D N) := ⟨fun f g ↦ ⟨f.val + g.val⟩⟩
instance instNegGridField2D (N : ℕ) : Neg (GridField2D N) := ⟨fun f ↦ ⟨-f.val⟩⟩
instance instSubGridField2D (N : ℕ) : Sub (GridField2D N) := ⟨fun f g ↦ ⟨f.val - g.val⟩⟩
instance instSMulRealGridField2D (N : ℕ) : SMul ℝ (GridField2D N) := ⟨fun c f ↦ ⟨c • f.val⟩⟩

@[simp] theorem zero_val {N : ℕ} (x : ZMod N × ZMod N) : (0 : GridField2D N).val x = 0 := by rfl
@[simp] theorem add_val {N : ℕ} (f g : GridField2D N) (x : ZMod N × ZMod N) :
    (f + g).val x = f.val x + g.val x := by rfl
@[simp] theorem neg_val {N : ℕ} (f : GridField2D N) (x : ZMod N × ZMod N) :
    (-f).val x = -f.val x := by rfl
@[simp] theorem sub_val {N : ℕ} (f g : GridField2D N) (x : ZMod N × ZMod N) :
    (f - g).val x = f.val x - g.val x := by rfl
@[simp] theorem smul_val {N : ℕ} (c : ℝ) (f : GridField2D N) (x : ZMod N × ZMod N) :
    (c • f).val x = c * f.val x := by rfl
instance instAddCommGroupGridField2D (N : ℕ) : AddCommGroup (GridField2D N) :=
  { add_assoc := fun _ _ _ ↦ by ext x; simp [add_assoc],
    zero_add := fun _ ↦ by ext x; simp, add_zero := fun _ ↦ by ext x; simp,
    nsmul := nsmulRec, zsmul := zsmulRec, neg_add_cancel := fun _ ↦ by ext x; simp,
    add_comm := fun _ _ ↦ by ext x; simp [add_comm],
    sub_eq_add_neg := fun _ _ ↦ by ext x; simp [sub_eq_add_neg] }
instance instModuleRealGridField2D (N : ℕ) : Module ℝ (GridField2D N) :=
  { one_smul := fun _ ↦ by ext x; simp, mul_smul := fun _ _ _ ↦ by ext x; simp [mul_assoc],
    smul_zero := fun _ ↦ by ext x; simp, smul_add := fun _ _ _ ↦ by ext x; simp [mul_add],
    add_smul := fun _ _ _ ↦ by ext x; simp [add_mul], zero_smul := fun _ ↦ by ext x; simp }

@[irreducible]
private noncomputable def gridInner (N : ℕ) [NeZero N] (f g : GridField2D N) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ x : ZMod N × ZMod N, f.val x * g.val x

/-- Normalized discrete $L^2$ inner-product core on `GridField2D N` for `[NeZero N]`. -/
@[instance_reducible]
noncomputable def innerCore (N : ℕ) [NeZero N] : InnerProductSpace.Core ℝ (GridField2D N) where
  inner f g := gridInner N f g
  conj_inner_symm _ _ := by
    rw [RCLike.conj_to_real]; unfold gridInner
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  re_inner_nonneg _ := by
    rw [RCLike.re_to_real]; unfold gridInner
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  add_left _ _ _ := by simp only [gridInner, add_val, add_mul, Finset.sum_add_distrib, mul_add]
  smul_left _ _ _ := by
    simp only [gridInner, smul_val, RCLike.conj_to_real, mul_assoc, ← Finset.mul_sum]; ring
  definite f hf := by
    unfold gridInner at hf
    have hsum := (mul_eq_zero.mp hf).resolve_left
      (by have : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); positivity : ((N : ℝ) ^ 2)⁻¹ ≠ 0)
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (f.val x)).mp hsum
    ext x; exact mul_self_eq_zero.mp (hpt x (Finset.mem_univ x))

noncomputable instance instNormedAddCommGroupGridField2D (N : ℕ) [NeZero N] :
    NormedAddCommGroup (GridField2D N) := (innerCore N).toNormedAddCommGroup
noncomputable instance instInnerProductSpaceGridField2D (N : ℕ) [NeZero N] :
    InnerProductSpace ℝ (GridField2D N) := InnerProductSpace.ofCore (innerCore N).toCore

/-- Exact discrete area-averaged $L^2$ inner-product and squared-norm formulas. -/
@[simp] theorem inner_eq_gridAvg {N : ℕ} [NeZero N] (f g : GridField2D N) :
    ⟪f, g⟫_ℝ = ((N : ℝ) ^ 2)⁻¹ * ∑ x : ZMod N × ZMod N, f.val x * g.val x := by
  change gridInner N f g = _
  unfold gridInner
  rfl
theorem norm_sq_eq_gridAvg {N : ℕ} [NeZero N] (f : GridField2D N) :
    ‖f‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ x : ZMod N × ZMod N, f.val x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_gridAvg]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (sq _).symm)
end GridFields

/-! ### 2D Discrete Fourier Expansion and Parseval Identity -/
section Fourier2D

/-- Plane-wave character $\chi_{\mathbf{k}}(x_1, x_2)$ on $(\mathbb{Z}/N\mathbb{Z})^2$. -/
noncomputable def char2D (N : ℕ) [NeZero N] (k : ZMod N × ZMod N) :
    AddChar (ZMod N × ZMod N) ℂ where
  toFun x := ZMod.stdAddChar (x.1 * k.1 + x.2 * k.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, show (x.1 + y.1) * k.1 + (x.2 + y.2) * k.2 =
      (x.1 * k.1 + x.2 * k.2) + (y.1 * k.1 + y.2 * k.2) by ring, AddChar.map_add_eq_mul]
@[simp] theorem char2D_apply (N : ℕ) [NeZero N] (k x : ZMod N × ZMod N) :
    char2D N k x = ZMod.stdAddChar (x.1 * k.1 + x.2 * k.2) := by rfl
@[simp] theorem char2D_zero (N : ℕ) [NeZero N] : char2D N 0 = 0 := by ext x; simp
@[simp] theorem char2D_neg (N : ℕ) [NeZero N] (k : ZMod N × ZMod N) :
    char2D N (-k) = -char2D N k := by
  ext x; rw [AddChar.neg_apply, char2D_apply, char2D_apply, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_neg, Prod.snd_neg, show x.1 * (-k.1) + x.2 * (-k.2) =
      (-x.1) * k.1 + (-x.2) * k.2 by ring]
theorem char2D_injective (N : ℕ) [NeZero N] : Function.Injective (char2D N) := by
  intro _ _ hk; have h1 := DFunLike.congr_fun hk (1, 0); have h2 := DFunLike.congr_fun hk (0, 1)
  simp only [char2D_apply, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  exact Prod.ext (ZMod.injective_stdAddChar h1) (ZMod.injective_stdAddChar h2)

/-- Pontryagin self-duality equivalence on $(\mathbb{Z}/N\mathbb{Z})^2$. -/
noncomputable def char2DEquiv (N : ℕ) [NeZero N] :
    (ZMod N × ZMod N) ≃ AddChar (ZMod N × ZMod N) ℂ :=
  Equiv.ofBijective (char2D N) ((Fintype.bijective_iff_injective_and_card (char2D N)).mpr
    ⟨char2D_injective N, AddChar.card_eq.symm⟩)
@[simp] theorem char2DEquiv_apply (N : ℕ) [NeZero N] (k : ZMod N × ZMod N) :
    char2DEquiv N k = char2D N k := by rfl

/-- Two-dimensional discrete Fourier transform of a real grid field `f : GridField2D N`. -/
noncomputable def dft2D {N : ℕ} [NeZero N] (f : GridField2D N) (k : ZMod N × ZMod N) : ℂ :=
  AddChar.dft (fun x ↦ (f.val x : ℂ)) (char2DEquiv N k)
theorem dft2D_apply {N : ℕ} [NeZero N] (f : GridField2D N) (k : ZMod N × ZMod N) :
    dft2D f k = ∑ x : ZMod N × ZMod N, char2D N k (-x) * (f.val x : ℂ) := by
  rw [dft2D, AddChar.dft_apply, char2DEquiv_apply]; rfl
@[simp] theorem dft2D_zero {N : ℕ} [NeZero N] (k : ZMod N × ZMod N) :
    dft2D (0 : GridField2D N) k = 0 := by simp [dft2D_apply]
theorem dft2D_add {N : ℕ} [NeZero N] (f g : GridField2D N) (k : ZMod N × ZMod N) :
    dft2D (f + g) k = dft2D f k + dft2D g k := by
  simp only [dft2D_apply, add_val, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
theorem dft2D_smul {N : ℕ} [NeZero N] (c : ℝ) (f : GridField2D N) (k : ZMod N × ZMod N) :
    dft2D (c • f) k = (c : ℂ) * dft2D f k := by
  simp only [dft2D_apply, smul_val, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem dft2D_real_neg {N : ℕ} [NeZero N] (f : GridField2D N) (k : ZMod N × ZMod N) :
    dft2D f (-k) = star (dft2D f k) := by
  rw [dft2D_apply, dft2D_apply, star_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    show star (char2D N k (-x)) = char2D N k x by
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, ← Complex.star_def, star_star],
    show char2D N (-k) (-x) = char2D N k x by rw [char2D_neg, AddChar.neg_apply, neg_neg],
    mul_comm]

/-- Inverse 2D DFT $N^{-2} \sum_{\mathbf{k}} \hat{\omega}_{\mathbf{k}} \chi_{\mathbf{k}}(x)$. -/
noncomputable def invDft2D {N : ℕ} [NeZero N] (F : ZMod N × ZMod N → ℂ)
    (x : ZMod N × ZMod N) : ℂ := AddChar.dftInv (fun χ ↦ F ((char2DEquiv N).symm χ)) x
@[simp] theorem invDft2D_apply {N : ℕ} [NeZero N] (F : ZMod N × ZMod N → ℂ)
    (x : ZMod N × ZMod N) :
    invDft2D F x = AddChar.dftInv (fun χ ↦ F ((char2DEquiv N).symm χ)) x := by rfl
theorem invDft2D_eq_sum {N : ℕ} [NeZero N] (F : ZMod N × ZMod N → ℂ) (x : ZMod N × ZMod N) :
    invDft2D F x = ((N : ℂ) ^ 2)⁻¹ * ∑ k : ZMod N × ZMod N, char2D N k x * F k := by
  rw [invDft2D_apply, AddChar.dftInv_apply, Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq,
    smul_eq_mul]; congr 1; refine (Fintype.sum_equiv (char2DEquiv N) _ _ fun k ↦ ?_).symm
  simp only [char2DEquiv_apply, smul_eq_mul]; rw [← char2DEquiv_apply N k, Equiv.symm_apply_apply]

/-- Bilateral Fourier inversion, injectivity of `dft2D`, and real-valued inverse DFT. -/
theorem invDft2D_dft2D {N : ℕ} [NeZero N] (f : GridField2D N) (x : ZMod N × ZMod N) :
    invDft2D (dft2D f) x = (f.val x : ℂ) := by
  have hc : (fun χ ↦ dft2D f ((char2DEquiv N).symm χ)) = AddChar.dft (fun y ↦ (f.val y : ℂ)) :=
    by ext χ; simp [dft2D]
  rw [invDft2D_apply, hc, AddChar.dftInv_dft_apply]
theorem dft_invDft2D {N : ℕ} [NeZero N] (F : ZMod N × ZMod N → ℂ) (k : ZMod N × ZMod N) :
    AddChar.dft (invDft2D F) (char2DEquiv N k) = F k := by
  change AddChar.dft (fun x ↦ AddChar.dftInv (fun χ ↦ F ((char2DEquiv N).symm χ)) x)
    (char2DEquiv N k) = F k; rw [AddChar.dft_dftInv_apply, Equiv.symm_apply_apply]
theorem dft2D_injective {N : ℕ} [NeZero N] : Function.Injective (dft2D (N := N)) := by
  intro _ _ hfg; ext x; have hx := congrArg (fun F ↦ invDft2D F x) hfg
  rw [invDft2D_dft2D, invDft2D_dft2D] at hx; exact Complex.ofReal_injective hx
theorem invDft2D_im_eq_zero {N : ℕ} [NeZero N] {F : ZMod N × ZMod N → ℂ}
    (hF : ∀ k, F (-k) = star (F k)) (x : ZMod N × ZMod N) : (invDft2D F x).im = 0 := by
  have hconj : star (invDft2D F x) = invDft2D F x := by
    rw [invDft2D_eq_sum, star_mul, star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast,
      ← Complex.star_def, star_sum, mul_comm (∑ _, _)]; congr 1
    refine (Fintype.sum_equiv (Equiv.neg (ZMod N × ZMod N)) _ _ fun k ↦ ?_).symm
    rw [Equiv.neg_apply, star_mul, show star (char2D N (-k) x) = char2D N k x by
      rw [char2D_neg, AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
        ← Complex.star_def, star_star], ← hF (-k), neg_neg, mul_comm]
  have h := congrArg Complex.im hconj; rw [Complex.star_def, Complex.conj_im] at h; linarith

/-- Exact discrete Parseval identity (`eq:EZ`) and norm-squared formula. -/
theorem inner_eq_dft2D {N : ℕ} [NeZero N] (f g : GridField2D N) :
    ⟪f, g⟫_ℝ = ((N : ℝ) ^ 4)⁻¹ * ∑ k : ZMod N × ZMod N, (dft2D f k * star (dft2D g k)).re := by
  have hp := AddChar.sum_inner_dft_eq (fun x ↦ (f.val x : ℂ)) (fun x ↦ (g.val x : ℂ))
  have hlhs : (∑ χ, ⟪AddChar.dft (fun x ↦ (f.val x : ℂ)) χ,
      AddChar.dft (fun x ↦ (g.val x : ℂ)) χ⟫_ℂ).re =
        ∑ k, (dft2D f k * star (dft2D g k)).re := by
    rw [← Fintype.sum_equiv (char2DEquiv N) _ _ fun _ ↦ rfl, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; change (⟪dft2D f k, dft2D g k⟫_ℂ).re = _
    rw [RCLike.inner_apply, ← Complex.conj_re]; simp [mul_comm]
  have hrhs : ((Fintype.card (ZMod N × ZMod N) : ℂ) *
      ∑ x, ⟪(f.val x : ℂ), (g.val x : ℂ)⟫_ℂ).re = (N : ℝ) ^ 2 * ∑ x, f.val x * g.val x := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq, show (∑ x, ⟪(f.val x : ℂ),
        (g.val x : ℂ)⟫_ℂ) = ((∑ x, f.val x * g.val x : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm],
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre := congrArg Complex.re hp; rw [hlhs, hrhs] at hre
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [inner_eq_gridAvg, show ((N : ℝ) ^ 2)⁻¹ * ∑ x, f.val x * g.val x =
    ((N : ℝ) ^ 4)⁻¹ * ((N : ℝ) ^ 2 * ∑ x, f.val x * g.val x) by field_simp [hN], hre]
theorem norm_sq_eq_dft2D {N : ℕ} [NeZero N] (f : GridField2D N) :
    ‖f‖ ^ 2 = ((N : ℝ) ^ 4)⁻¹ * ∑ k : ZMod N × ZMod N, ‖dft2D f k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dft2D]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re])
end Fourier2D

/-! ### Centered Integer Wave Numbers and Real Even Spectral Filters -/
section SpectralFilters

/-- Centered signed integer wave number representative of `k : ZMod N` in `(-N/2, N/2]`. -/
def centeredMode (N : ℕ) (k : ZMod N) : ℤ :=
  if 2 * k.val < N then (k.val : ℤ) else (k.val : ℤ) - (N : ℤ)
/-- Centered signed integer wave vector `(k₁, k₂) ∈ ℤ × ℤ` associated to `k`. -/
def centeredVec (N : ℕ) (k : ZMod N × ZMod N) : ℤ × ℤ :=
  (centeredMode N k.1, centeredMode N k.2)
theorem centeredMode_def (N : ℕ) (k : ZMod N) :
    centeredMode N k = if 2 * k.val < N then (k.val : ℤ) else (k.val : ℤ) - (N : ℤ) := by rfl
theorem centeredVec_def (N : ℕ) (k : ZMod N × ZMod N) :
    centeredVec N k = (centeredMode N k.1, centeredMode N k.2) := by rfl
@[simp] theorem centeredMode_zero (N : ℕ) [NeZero N] : centeredMode N 0 = 0 := by
  simp [centeredMode, NeZero.pos N]
theorem centeredMode_eq_zero_iff (N : ℕ) [NeZero N] (k : ZMod N) :
    centeredMode N k = 0 ↔ k = 0 := by
  refine ⟨fun hk ↦ ?_, by rintro rfl; exact centeredMode_zero N⟩
  rw [centeredMode] at hk; split_ifs at hk
  · exact (ZMod.val_eq_zero k).mp (Int.ofNat.inj hk)
  · have := ZMod.val_lt k; omega
theorem centeredMode_natCast {N n : ℕ} (hn : 2 * n < N) :
    centeredMode N (n : ZMod N) = (n : ℤ) := by
  rw [centeredMode, ZMod.val_natCast_of_lt (by omega)]; simp [hn]
theorem centeredMode_neg_of_odd {N : ℕ} (hodd : N % 2 = 1) (k : ZMod N) :
    centeredMode N (-k) = -centeredMode N k := by
  have : NeZero N := ⟨by omega⟩
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have := Nat.pos_of_ne_zero fun hz ↦ hk0 ((ZMod.val_eq_zero k).mp hz); have := ZMod.val_lt k
    rw [centeredMode, centeredMode, ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    split_ifs <;> omega
theorem centeredVec_neg_of_odd {N : ℕ} (hodd : N % 2 = 1) (k : ZMod N × ZMod N) :
    centeredVec N (-k) = (-(centeredVec N k).1, -(centeredVec N k).2) := by
  simp [centeredVec, centeredMode_neg_of_odd hodd]

/-- Squared Euclidean wave number $\|\mathbf{k}\|_2^2 = k_1^2 + k_2^2$ on `ZMod N × ZMod N`. -/
def waveNumberNormSq (N : ℕ) (k : ZMod N × ZMod N) : ℝ :=
  (centeredMode N k.1 : ℝ) ^ 2 + (centeredMode N k.2 : ℝ) ^ 2
theorem waveNumberNormSq_apply (N : ℕ) (k : ZMod N × ZMod N) :
    waveNumberNormSq N k =
      (centeredMode N k.1 : ℝ) ^ 2 + (centeredMode N k.2 : ℝ) ^ 2 := by rfl
theorem waveNumberNormSq_nonneg (N : ℕ) (k : ZMod N × ZMod N) :
    0 ≤ waveNumberNormSq N k := by rw [waveNumberNormSq_apply]; positivity
@[simp] theorem waveNumberNormSq_zero (N : ℕ) [NeZero N] : waveNumberNormSq N 0 = 0 := by
  simp [waveNumberNormSq_apply]
theorem waveNumberNormSq_eq_zero_iff (N : ℕ) [NeZero N] (k : ZMod N × ZMod N) :
    waveNumberNormSq N k = 0 ↔ k = 0 := by
  rw [waveNumberNormSq_apply]; refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have h1 : (centeredMode N k.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (centeredMode N k.2 : ℝ)]
  have h2 : (centeredMode N k.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (centeredMode N k.1 : ℝ)]
  exact Prod.ext ((centeredMode_eq_zero_iff N k.1).mp (by exact_mod_cast sq_eq_zero_iff.mp h1))
    ((centeredMode_eq_zero_iff N k.2).mp (by exact_mod_cast sq_eq_zero_iff.mp h2))
theorem one_le_waveNumberNormSq_of_ne_zero {N : ℕ} [NeZero N] {k : ZMod N × ZMod N}
    (hk : k ≠ 0) : (1 : ℝ) ≤ waveNumberNormSq N k := by
  let z : ℤ := centeredMode N k.1 ^ 2 + centeredMode N k.2 ^ 2
  have hne : z ≠ 0 := fun hz ↦ hk ((waveNumberNormSq_eq_zero_iff N k).mp (by
    rw [waveNumberNormSq_apply]; exact_mod_cast hz))
  rw [waveNumberNormSq_apply]
  exact_mod_cast Int.add_one_le_of_lt (lt_of_le_of_ne (by positivity) hne.symm)
theorem waveNumberNormSq_neg_of_odd {N : ℕ} (hodd : N % 2 = 1) (k : ZMod N × ZMod N) :
    waveNumberNormSq N (-k) = waveNumberNormSq N k := by
  simp [waveNumberNormSq_apply, centeredMode_neg_of_odd hodd]

/-- Real linear operator acting in Fourier space by an even multiplier `m (-k) = m k`. -/
noncomputable def spectralFilter {N : ℕ} [NeZero N]
    (m : ZMod N × ZMod N → ℝ) (_hm : ∀ k, m (-k) = m k) :
    GridField2D N →ₗ[ℝ] GridField2D N where
  toFun f := ⟨fun x ↦ (invDft2D (fun k ↦ (m k : ℂ) * dft2D f k) x).re⟩
  map_add' _ _ := by
    ext x; simp only [add_val, invDft2D_eq_sum, dft2D_add, mul_add, Finset.sum_add_distrib,
      Complex.add_re]
  map_smul' c _ := by
    ext x; simp only [RingHom.id_apply, smul_val, invDft2D_eq_sum, dft2D_smul,
      ← Complex.re_ofReal_mul]; congr 1
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem dft2D_spectralFilter {N : ℕ} [NeZero N]
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) (f : GridField2D N)
    (k : ZMod N × ZMod N) : dft2D (spectralFilter m hm f) k = (m k : ℂ) * dft2D f k := by
  let F : ZMod N × ZMod N → ℂ := fun j ↦ (m j : ℂ) * dft2D f j
  have hF : ∀ j, F (-j) = star (F j) := fun j ↦ by
    have hr : star (m j : ℂ) = (m j : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    simp only [F, hm j, dft2D_real_neg, star_mul, hr, mul_comm]
  rw [dft2D, show (fun x ↦ ((spectralFilter m hm f).val x : ℂ)) = invDft2D F from
    funext fun x ↦ Complex.ext rfl (invDft2D_im_eq_zero hF x).symm, dft_invDft2D]
theorem inner_spectralFilter_right {N : ℕ} [NeZero N]
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) (f g : GridField2D N) :
    ⟪f, spectralFilter m hm g⟫_ℝ =
      ((N : ℝ) ^ 4)⁻¹ * ∑ k : ZMod N × ZMod N, m k * (dft2D f k * star (dft2D g k)).re := by
  rw [inner_eq_dft2D]; refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hr : star (m k : ℂ) = (m k : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [dft2D_spectralFilter, star_mul, hr, show dft2D f k * (star (dft2D g k) * (m k : ℂ)) =
    (m k : ℂ) * (dft2D f k * star (dft2D g k)) by ring, Complex.re_ofReal_mul]
theorem inner_self_spectralFilter {N : ℕ} [NeZero N]
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) (f : GridField2D N) :
    ⟪f, spectralFilter m hm f⟫_ℝ =
      ((N : ℝ) ^ 4)⁻¹ * ∑ k : ZMod N × ZMod N, m k * ‖dft2D f k‖ ^ 2 := by
  rw [inner_spectralFilter_right]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re])

/-- Self-adjointness, composition, commutativity, and contraction of `spectralFilter`. -/
theorem spectralFilter_isSymmetric {N : ℕ} [NeZero N]
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) : (spectralFilter m hm).IsSymmetric := by
  intro f g; rw [real_inner_comm, inner_spectralFilter_right, inner_spectralFilter_right]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_); rw [← Complex.conj_re]; simp [mul_comm]
theorem spectralFilter_comp {N : ℕ} [NeZero N]
    (m₁ m₂ : ZMod N × ZMod N → ℝ) (h₁ : ∀ k, m₁ (-k) = m₁ k) (h₂ : ∀ k, m₂ (-k) = m₂ k) :
    spectralFilter m₁ h₁ ∘ₗ spectralFilter m₂ h₂ =
      spectralFilter (fun k ↦ m₁ k * m₂ k) (fun k ↦ by rw [h₁, h₂]) := by
  ext1 f; apply dft2D_injective; funext k
  simp only [LinearMap.comp_apply, dft2D_spectralFilter, Complex.ofReal_mul, mul_assoc]
theorem spectralFilter_comm {N : ℕ} [NeZero N]
    (m₁ m₂ : ZMod N × ZMod N → ℝ) (h₁ : ∀ k, m₁ (-k) = m₁ k) (h₂ : ∀ k, m₂ (-k) = m₂ k) :
    spectralFilter m₁ h₁ ∘ₗ spectralFilter m₂ h₂ =
      spectralFilter m₂ h₂ ∘ₗ spectralFilter m₁ h₁ := by
  rw [spectralFilter_comp, spectralFilter_comp]; congr 1; funext k; exact mul_comm _ _
theorem spectralFilter_eq_id_of {N : ℕ} [NeZero N] {m : ZMod N × ZMod N → ℝ}
    (hm : ∀ k, m (-k) = m k) (hone : ∀ k, m k = 1) : spectralFilter m hm = LinearMap.id := by
  ext1 f; apply dft2D_injective; funext k
  simp only [dft2D_spectralFilter, hone k, Complex.ofReal_one, one_mul, LinearMap.id_apply]
theorem spectralFilter_eq_zero_of {N : ℕ} [NeZero N] {m : ZMod N × ZMod N → ℝ}
    (hm : ∀ k, m (-k) = m k) (hzero : ∀ k, m k = 0) : spectralFilter m hm = 0 := by
  ext1 f; apply dft2D_injective; funext k
  simp only [dft2D_spectralFilter, hzero k, Complex.ofReal_zero, zero_mul, LinearMap.zero_apply,
    dft2D_zero]
theorem spectralFilter_idempotent_of {N : ℕ} [NeZero N] {m : ZMod N × ZMod N → ℝ}
    (hm : ∀ k, m (-k) = m k) (hid : ∀ k, m k * m k = m k) :
    spectralFilter m hm ∘ₗ spectralFilter m hm = spectralFilter m hm := by
  rw [spectralFilter_comp]; congr 1; funext k; exact hid k
theorem norm_spectralFilter_le {N : ℕ} [NeZero N] {m : ZMod N × ZMod N → ℝ}
    (hm : ∀ k, m (-k) = m k) (hbound : ∀ k, |m k| ≤ 1) (f : GridField2D N) :
    ‖spectralFilter m hm f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f); rw [norm_sq_eq_dft2D, norm_sq_eq_dft2D]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rw [dft2D_spectralFilter, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hbound k)])

end SpectralFilters

/-! ### Sharp Square Filter, Round Scale-Selective Filters, and Gaussian Filter -/
section ConcreteFilters

/-- High-fidelity grid dimension $N_{HF} = 257$. -/
def nHF : ℕ := 257
/-- Low-fidelity grid dimension $N_{LF} = 65$. -/
def nLF : ℕ := 65
/-- Sharp spectral cutoff wavenumber $C = 32$. -/
def cutoffC : ℕ := 32
theorem nHF_def : nHF = 257 := by rfl
theorem nLF_def : nLF = 65 := by rfl
theorem cutoffC_def : cutoffC = 32 := by rfl
theorem nLF_odd : nLF % 2 = 1 := by decide

/-- Sharp square cutoff multiplier $\hat{R}_{C,\mathbf{k}}$. -/
def sharpMask (N C : ℕ) (k : ZMod N × ZMod N) : ℝ :=
  if max (centeredMode N k.1).natAbs (centeredMode N k.2).natAbs ≤ C then 1 else 0
@[simp] theorem sharpMask_apply (N C : ℕ) (k : ZMod N × ZMod N) : sharpMask N C k =
    if max (centeredMode N k.1).natAbs (centeredMode N k.2).natAbs ≤ C then 1 else 0 := by rfl
theorem sharpMask_neg {N C : ℕ} (hodd : N % 2 = 1) (k : ZMod N × ZMod N) :
    sharpMask N C (-k) = sharpMask N C k := by
  simp only [sharpMask_apply, Prod.fst_neg, Prod.snd_neg, centeredMode_neg_of_odd hodd,
    Int.natAbs_neg]
/-- Sharp square spectral filter operator $\hat{R}_C$. -/
noncomputable def sharpFilter (N C : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    GridField2D N →ₗ[ℝ] GridField2D N := spectralFilter (sharpMask N C) (sharpMask_neg hodd)
theorem sharpFilter_def (N C : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    sharpFilter N C hodd = spectralFilter (sharpMask N C) (sharpMask_neg hodd) := by rfl
theorem sharpFilter_isSymmetric (N C : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (sharpFilter N C hodd).IsSymmetric := spectralFilter_isSymmetric _ _
theorem sharpFilter_idempotent (N C : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    sharpFilter N C hodd ∘ₗ sharpFilter N C hodd = sharpFilter N C hodd :=
  spectralFilter_idempotent_of _ fun _ ↦ by simp only [sharpMask_apply]; split_ifs <;> norm_num

/-- Round scale-selective multiplier $\hat{R}_{[l,m],\mathbf{k}}$. -/
noncomputable def roundMask (N l m : ℕ) (k : ZMod N × ZMod N) : ℝ :=
  if (l : ℝ) - 1 / 2 ≤ Real.sqrt (waveNumberNormSq N k) ∧
      Real.sqrt (waveNumberNormSq N k) < (m : ℝ) + 1 / 2 then 1 else 0
@[simp] theorem roundMask_apply (N l m : ℕ) (k : ZMod N × ZMod N) :
    roundMask N l m k = if (l : ℝ) - 1 / 2 ≤ Real.sqrt (waveNumberNormSq N k) ∧
      Real.sqrt (waveNumberNormSq N k) < (m : ℝ) + 1 / 2 then 1 else 0 := by rfl
theorem roundMask_neg {N l m : ℕ} (hodd : N % 2 = 1) (k : ZMod N × ZMod N) :
    roundMask N l m (-k) = roundMask N l m k := by
  simp only [roundMask_apply, waveNumberNormSq_neg_of_odd hodd]
/-- Round scale-selective spectral filter operator $\hat{R}_{[l,m]}$. -/
noncomputable def roundFilter (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    GridField2D N →ₗ[ℝ] GridField2D N := spectralFilter (roundMask N l m) (roundMask_neg hodd)
theorem roundFilter_def (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    roundFilter N l m hodd = spectralFilter (roundMask N l m) (roundMask_neg hodd) := by rfl
theorem roundFilter_isSymmetric (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (roundFilter N l m hodd).IsSymmetric := spectralFilter_isSymmetric _ _
theorem roundFilter_idempotent (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    roundFilter N l m hodd ∘ₗ roundFilter N l m hodd = roundFilter N l m hodd :=
  spectralFilter_idempotent_of _ fun _ ↦ by simp only [roundMask_apply]; split_ifs <;> norm_num

/-- Orthogonality of disjoint round wavenumber bands (`[0, 15]` and `[16, 21]`). -/
theorem roundFilter_comp_eq_zero_of_lt {N l₁ m₁ l₂ m₂ : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (hdisj : m₁ < l₂) : roundFilter N l₁ m₁ hodd ∘ₗ roundFilter N l₂ m₂ hodd = 0 := by
  rw [roundFilter, roundFilter, spectralFilter_comp]
  refine spectralFilter_eq_zero_of _ fun _ ↦ ?_
  have hcast : (m₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast hdisj
  simp only [roundMask_apply]; split_ifs <;> linarith
theorem roundFilter_0_15_comp_16_21 {N : ℕ} [NeZero N] (hodd : N % 2 = 1) :
    roundFilter N 0 15 hodd ∘ₗ roundFilter N 16 21 hodd = 0 :=
  roundFilter_comp_eq_zero_of_lt hodd (by decide)
theorem roundFilter_16_21_comp_0_15 {N : ℕ} [NeZero N] (hodd : N % 2 = 1) :
    roundFilter N 16 21 hodd ∘ₗ roundFilter N 0 15 hodd = 0 := by
  rw [roundFilter, roundFilter, spectralFilter_comm]; exact roundFilter_0_15_comp_16_21 hodd

private lemma natAbs_centeredMode_le_of_sqrt_lt {N m : ℕ} {k : ZMod N × ZMod N}
    (hlt : Real.sqrt (waveNumberNormSq N k) < (m : ℝ) + 1 / 2) :
    max (centeredMode N k.1).natAbs (centeredMode N k.2).natAbs ≤ m := by
  have hb (z : ℤ) (hz : (z : ℝ) ^ 2 ≤ waveNumberNormSq N k) : z.natAbs ≤ m := by
    have hle : ((z.natAbs : ℕ) : ℝ) ≤ Real.sqrt (waveNumberNormSq N k) :=
      (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by
        rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]))
    have : z.natAbs < m + 1 :=
      by exact_mod_cast (by push_cast; linarith : ((z.natAbs : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ))
    omega
  refine max_le (hb _ ?_) (hb _ ?_) <;>
    · rw [waveNumberNormSq_apply]; linarith [sq_nonneg (centeredMode N k.1 : ℝ),
        sq_nonneg (centeredMode N k.2 : ℝ)]

/-- Whenever $m \le C$, $\hat{R}_{[l,m]} \circ \hat{R}_C = \hat{R}_{[l,m]}$. -/
theorem roundFilter_comp_sharpFilter {N l m C : ℕ} [NeZero N] (hodd : N % 2 = 1) (hmC : m ≤ C) :
    roundFilter N l m hodd ∘ₗ sharpFilter N C hodd = roundFilter N l m hodd := by
  rw [roundFilter, sharpFilter, spectralFilter_comp]; congr 1; funext k
  by_cases hr : (l : ℝ) - 1 / 2 ≤ Real.sqrt (waveNumberNormSq N k) ∧
      Real.sqrt (waveNumberNormSq N k) < (m : ℝ) + 1 / 2
  · have hs := le_trans (natAbs_centeredMode_le_of_sqrt_lt hr.2) hmC
    rw [roundMask_apply, sharpMask_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h,
      ite_eq_left_iff.mpr fun h ↦ absurd hs h, mul_one]
  · rw [roundMask_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr, zero_mul]
theorem roundFilter_65_0_15_comp_sharpFilter :
    roundFilter 65 0 15 (by decide) ∘ₗ sharpFilter 65 32 (by decide) =
      roundFilter 65 0 15 (by decide) := roundFilter_comp_sharpFilter (by decide) (by decide)
theorem roundFilter_65_16_21_comp_sharpFilter :
    roundFilter 65 16 21 (by decide) ∘ₗ sharpFilter 65 32 (by decide) =
      roundFilter 65 16 21 (by decide) := roundFilter_comp_sharpFilter (by decide) (by decide)

/-- Gaussian filter width $\Delta_F = 2 \cdot \frac{2\pi}{N}$. -/
noncomputable def filterWidth (N : ℕ) : ℝ := 2 * (2 * Real.pi / N)
theorem filterWidth_def (N : ℕ) : filterWidth N = 2 * (2 * Real.pi / N) := by rfl
/-- Gaussian Fourier multiplier $\hat{G}_{\mathbf{k}} = \exp(-\|\mathbf{k}\|^2 \Delta_F^2 / 24)$. -/
noncomputable def gaussianMask (N : ℕ) (Δf : ℝ) (k : ZMod N × ZMod N) : ℝ :=
  Real.exp (-(waveNumberNormSq N k * Δf ^ 2 / 24))
/-- Inverse Gaussian Fourier multiplier $\hat{G}_{\mathbf{k}}^{-1}$. -/
noncomputable def gaussianInvMask (N : ℕ) (Δf : ℝ) (k : ZMod N × ZMod N) : ℝ :=
  Real.exp (waveNumberNormSq N k * Δf ^ 2 / 24)
@[simp] theorem gaussianMask_apply (N : ℕ) (Δf : ℝ) (k : ZMod N × ZMod N) :
    gaussianMask N Δf k = Real.exp (-(waveNumberNormSq N k * Δf ^ 2 / 24)) := by rfl
@[simp] theorem gaussianInvMask_apply (N : ℕ) (Δf : ℝ) (k : ZMod N × ZMod N) :
    gaussianInvMask N Δf k = Real.exp (waveNumberNormSq N k * Δf ^ 2 / 24) := by rfl
theorem gaussianMask_pos (N : ℕ) (Δf : ℝ) (k : ZMod N × ZMod N) :
    0 < gaussianMask N Δf k := Real.exp_pos _
theorem gaussianMask_le_one (N : ℕ) (Δf : ℝ) (k : ZMod N × ZMod N) :
    gaussianMask N Δf k ≤ 1 := by
  rw [gaussianMask_apply, Real.exp_le_one_iff]
  linarith [mul_nonneg (waveNumberNormSq_nonneg N k) (sq_nonneg Δf)]
theorem gaussianMask_neg {N : ℕ} (hodd : N % 2 = 1) (Δf : ℝ) (k : ZMod N × ZMod N) :
    gaussianMask N Δf (-k) = gaussianMask N Δf k := by
  rw [gaussianMask_apply, gaussianMask_apply, waveNumberNormSq_neg_of_odd hodd]
theorem gaussianInvMask_neg {N : ℕ} (hodd : N % 2 = 1) (Δf : ℝ) (k : ZMod N × ZMod N) :
    gaussianInvMask N Δf (-k) = gaussianInvMask N Δf k := by
  rw [gaussianInvMask_apply, gaussianInvMask_apply, waveNumberNormSq_neg_of_odd hodd]

/-- Gaussian spectral filter operator $\hat{G}$. -/
noncomputable def gaussianFilter (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    GridField2D N →ₗ[ℝ] GridField2D N :=
  spectralFilter (gaussianMask N Δf) (gaussianMask_neg hodd Δf)
/-- Inverse Gaussian spectral filter operator $\hat{G}^{-1}$. -/
noncomputable def gaussianInvFilter (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    GridField2D N →ₗ[ℝ] GridField2D N :=
  spectralFilter (gaussianInvMask N Δf) (gaussianInvMask_neg hodd Δf)
theorem gaussianFilter_def (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    gaussianFilter N Δf hodd = spectralFilter (gaussianMask N Δf) (gaussianMask_neg hodd Δf) :=
  by rfl
theorem gaussianInvFilter_def (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    gaussianInvFilter N Δf hodd =
      spectralFilter (gaussianInvMask N Δf) (gaussianInvMask_neg hodd Δf) := by rfl
theorem gaussianFilter_isSymmetric (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    (gaussianFilter N Δf hodd).IsSymmetric := spectralFilter_isSymmetric _ _
theorem gaussianInvFilter_isSymmetric (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    (gaussianInvFilter N Δf hodd).IsSymmetric := spectralFilter_isSymmetric _ _
theorem norm_gaussianFilter_le (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1)
    (f : GridField2D N) : ‖gaussianFilter N Δf hodd f‖ ≤ ‖f‖ :=
  norm_spectralFilter_le _
    (fun k ↦ by rw [abs_of_pos (gaussianMask_pos N Δf k)]; exact gaussianMask_le_one N Δf k) f
theorem gaussianInvFilter_comp_gaussianFilter (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    gaussianInvFilter N Δf hodd ∘ₗ gaussianFilter N Δf hodd = LinearMap.id := by
  rw [gaussianInvFilter, gaussianFilter, spectralFilter_comp]; refine spectralFilter_eq_id_of _
    fun _ ↦ by rw [gaussianInvMask_apply, gaussianMask_apply, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
theorem gaussianFilter_comp_gaussianInvFilter (N : ℕ) [NeZero N] (Δf : ℝ) (hodd : N % 2 = 1) :
    gaussianFilter N Δf hodd ∘ₗ gaussianInvFilter N Δf hodd = LinearMap.id := by
  rw [gaussianFilter, gaussianInvFilter, spectralFilter_comm]
  exact gaussianInvFilter_comp_gaussianFilter N Δf hodd

end ConcreteFilters

/-! ### Discrete Spectral Laplacian, Inverse Laplacian, and Moment Bounds -/
section DiscreteLaplacian

/-- Discrete spectral Laplacian multiplier $\hat{\nabla}^2_{\mathbf{k}} = -\|\mathbf{k}\|_2^2$. -/
def discreteLaplacianMask (N : ℕ) (k : ZMod N × ZMod N) : ℝ := -waveNumberNormSq N k
/-- Discrete inverse-Laplacian multiplier $\hat{\nabla}^{-2}_{\mathbf{k}}$ (`0` at `k = 0`). -/
noncomputable def discreteInvLaplacianMask (N : ℕ) (k : ZMod N × ZMod N) : ℝ :=
  if k = 0 then 0 else -(waveNumberNormSq N k)⁻¹
@[simp] theorem discreteLaplacianMask_apply (N : ℕ) (k : ZMod N × ZMod N) :
    discreteLaplacianMask N k = -waveNumberNormSq N k := by rfl
@[simp] theorem discreteInvLaplacianMask_apply (N : ℕ) (k : ZMod N × ZMod N) :
    discreteInvLaplacianMask N k = if k = 0 then 0 else -(waveNumberNormSq N k)⁻¹ := by rfl
private lemma discreteInvLaplacianMask_eq_neg_inv (N : ℕ) [NeZero N] (k : ZMod N × ZMod N) :
    discreteInvLaplacianMask N k = -(waveNumberNormSq N k)⁻¹ := by
  by_cases hk : k = 0 <;> simp [discreteInvLaplacianMask_apply, hk]
theorem discreteLaplacianMask_neg {N : ℕ} (hodd : N % 2 = 1) (k : ZMod N × ZMod N) :
    discreteLaplacianMask N (-k) = discreteLaplacianMask N k := by
  rw [discreteLaplacianMask_apply, discreteLaplacianMask_apply, waveNumberNormSq_neg_of_odd hodd]
theorem discreteInvLaplacianMask_neg {N : ℕ} (hodd : N % 2 = 1) (k : ZMod N × ZMod N) :
    discreteInvLaplacianMask N (-k) = discreteInvLaplacianMask N k := by
  simp only [discreteInvLaplacianMask_apply, neg_eq_zero, waveNumberNormSq_neg_of_odd hodd]

/-- Discrete Laplacian operator $\nabla^2$. -/
noncomputable def discreteLaplacian (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    GridField2D N →ₗ[ℝ] GridField2D N :=
  spectralFilter (discreteLaplacianMask N) (discreteLaplacianMask_neg hodd)
/-- Discrete inverse-Laplacian operator $\nabla^{-2}$ (fixing mean-zero fields). -/
noncomputable def discreteInvLaplacian (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    GridField2D N →ₗ[ℝ] GridField2D N :=
  spectralFilter (discreteInvLaplacianMask N) (discreteInvLaplacianMask_neg hodd)
theorem discreteLaplacian_def (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    discreteLaplacian N hodd =
      spectralFilter (discreteLaplacianMask N) (discreteLaplacianMask_neg hodd) := by rfl
theorem discreteInvLaplacian_def (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    discreteInvLaplacian N hodd =
      spectralFilter (discreteInvLaplacianMask N) (discreteInvLaplacianMask_neg hodd) := by rfl
theorem discreteLaplacian_isSymmetric (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (discreteLaplacian N hodd).IsSymmetric := spectralFilter_isSymmetric _ _
theorem discreteInvLaplacian_isSymmetric (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (discreteInvLaplacian N hodd).IsSymmetric := spectralFilter_isSymmetric _ _
theorem discreteLaplacian_comm_spectralFilter {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) :
    discreteLaplacian N hodd ∘ₗ spectralFilter m hm =
      spectralFilter m hm ∘ₗ discreteLaplacian N hodd := spectralFilter_comm _ _ _ _
theorem discreteInvLaplacian_comm_spectralFilter {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) :
    discreteInvLaplacian N hodd ∘ₗ spectralFilter m hm =
      spectralFilter m hm ∘ₗ discreteInvLaplacian N hodd := spectralFilter_comm _ _ _ _
@[simp] theorem dft2D_discreteLaplacian_zero {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (f : GridField2D N) : dft2D (discreteLaplacian N hodd f) 0 = 0 := by
  rw [discreteLaplacian, dft2D_spectralFilter]; simp
@[simp] theorem dft2D_discreteInvLaplacian_zero {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (f : GridField2D N) : dft2D (discreteInvLaplacian N hodd f) 0 = 0 := by
  rw [discreteInvLaplacian, dft2D_spectralFilter]; simp

/-- Mutual inversion of `discreteLaplacian` and `discreteInvLaplacian` on zero-mean fields. -/
theorem discreteLaplacian_discreteInvLaplacian_of_mean_zero {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    {f : GridField2D N} (hf : dft2D f 0 = 0) :
    discreteLaplacian N hodd (discreteInvLaplacian N hodd f) = f := by
  apply dft2D_injective; funext k
  rw [discreteLaplacian, discreteInvLaplacian, dft2D_spectralFilter, dft2D_spectralFilter,
    ← mul_assoc]
  by_cases hk : k = 0
  · subst hk; simp only [hf, mul_zero]
  · have hw : waveNumberNormSq N k ≠ 0 := (waveNumberNormSq_eq_zero_iff N k).not.mpr hk
    rw [show (discreteLaplacianMask N k : ℂ) * (discreteInvLaplacianMask N k : ℂ) = 1 from by
      exact_mod_cast (by rw [discreteLaplacianMask_apply, discreteInvLaplacianMask_eq_neg_inv]
                         field_simp [hw] :
        discreteLaplacianMask N k * discreteInvLaplacianMask N k = 1), one_mul]
theorem discreteInvLaplacian_discreteLaplacian_of_mean_zero {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    {f : GridField2D N} (hf : dft2D f 0 = 0) :
    discreteInvLaplacian N hodd (discreteLaplacian N hodd f) = f :=
  (LinearMap.congr_fun (spectralFilter_comm (discreteInvLaplacianMask N) (discreteLaplacianMask N)
    (discreteInvLaplacianMask_neg hodd) (discreteLaplacianMask_neg hodd)) f).trans
    (discreteLaplacian_discreteInvLaplacian_of_mean_zero hodd hf)

private lemma neg_half_inner_laplacian_eq {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (ψ : GridField2D N) : -(1 / 2 : ℝ) * ⟪ψ, discreteLaplacian N hodd ψ⟫_ℝ =
      (1 / 2 : ℝ) * ((N : ℝ) ^ 4)⁻¹ * ∑ k, waveNumberNormSq N k * ‖dft2D ψ k‖ ^ 2 := by
  rw [discreteLaplacian, inner_self_spectralFilter]
  simp only [discreteLaplacianMask_apply, neg_mul, Finset.sum_neg_distrib]; ring

/-- Nonnegativity and strict positivity of kinetic energy
$E = -\frac{1}{2}\langle \psi, \nabla^2 \psi \rangle$. -/
theorem energy_discreteLaplacian_nonneg {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (ψ : GridField2D N) : 0 ≤ -(1 / 2 : ℝ) * ⟪ψ, discreteLaplacian N hodd ψ⟫_ℝ := by
  rw [neg_half_inner_laplacian_eq]; exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (waveNumberNormSq_nonneg N _) (sq_nonneg _))
theorem energy_discreteLaplacian_pos {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    {ψ : GridField2D N} (hmean : dft2D ψ 0 = 0) (hne : ψ ≠ 0) :
    0 < -(1 / 2 : ℝ) * ⟪ψ, discreteLaplacian N hodd ψ⟫_ℝ := by
  rw [neg_half_inner_laplacian_eq]
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have ⟨k₀, hk₀⟩ : ∃ k, dft2D ψ k ≠ 0 := by
    by_contra h; push Not at h
    exact hne (dft2D_injective (funext fun k ↦ (h k).trans (dft2D_zero k).symm))
  exact mul_pos (by positivity) (Finset.sum_pos' (fun _ _ ↦ mul_nonneg
    (waveNumberNormSq_nonneg N _) (sq_nonneg _)) ⟨k₀, Finset.mem_univ k₀, mul_pos
      (lt_of_lt_of_le zero_lt_one (one_le_waveNumberNormSq_of_ne_zero fun hz ↦ hk₀ (hz ▸ hmean)))
      (sq_pos_of_pos (norm_pos_iff.mpr hk₀))⟩)

private lemma chebyshev_reciprocal_moments {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (ha : ∀ k ∈ s, 0 ≤ a k) (hz : ∀ k ∈ s, w k = 0 → a k = 0) :
    (∑ k ∈ s, w k * a k) * (∑ j ∈ s, a j) ≤
      (∑ k ∈ s, w k ^ 2 * a k) * (∑ j ∈ s, (w j)⁻¹ * a j) := by
  have hdiff : 0 ≤ ∑ k ∈ s, ∑ j ∈ s,
      ((w k ^ 2 * a k) * ((w j)⁻¹ * a j) + ((w k)⁻¹ * a k) * (w j ^ 2 * a j) -
        (w k * a k) * a j - a k * (w j * a j)) := by
    refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun j hj ↦ ?_
    by_cases h0 : a k = 0 ∨ a j = 0
    · rcases h0 with h | h <;> simp [h]
    · push Not at h0
      have hwk : 0 < w k := lt_of_le_of_ne (hw k hk) fun e ↦ h0.1 (hz k hk e.symm)
      have hwj : 0 < w j := lt_of_le_of_ne (hw j hj) fun e ↦ h0.2 (hz j hj e.symm)
      have hak := ha k hk; have haj := ha j hj
      rw [show (w k ^ 2 * a k) * ((w j)⁻¹ * a j) + ((w k)⁻¹ * a k) * (w j ^ 2 * a j) -
        (w k * a k) * a j - a k * (w j * a j) =
        a k * a j * ((w k - w j) ^ 2 * (w k + w j) / (w k * w j)) by
          field_simp [hwk.ne', hwj.ne']; ring]; positivity
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum] at hdiff
  linarith [mul_comm (∑ k ∈ s, w k ^ 2 * a k) (∑ j ∈ s, (w j)⁻¹ * a j),
    mul_comm (∑ k ∈ s, w k * a k) (∑ j ∈ s, a j)]

private lemma half_inner_invLaplacian_eq {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) (ψ : GridField2D N) :
    (1 / 2 : ℝ) * ⟪spectralFilter m hm ψ,
        spectralFilter m hm (discreteInvLaplacian N hodd ψ)⟫_ℝ =
      -((1 / 2 : ℝ) * ((N : ℝ) ^ 4)⁻¹ *
        ∑ k, (waveNumberNormSq N k)⁻¹ * ‖dft2D (spectralFilter m hm ψ) k‖ ^ 2) := by
  let R := spectralFilter m hm
  have hRinv : R (discreteInvLaplacian N hodd ψ) = discreteInvLaplacian N hodd (R ψ) :=
    LinearMap.congr_fun (discreteInvLaplacian_comm_spectralFilter hodd m hm).symm ψ
  change (1 / 2 : ℝ) * ⟪R ψ, R (discreteInvLaplacian N hodd ψ)⟫_ℝ = _
  rw [hRinv, discreteInvLaplacian, inner_self_spectralFilter, Finset.sum_congr rfl fun k _ ↦ by
    rw [discreteInvLaplacianMask_eq_neg_inv, neg_mul], Finset.sum_neg_distrib]; ring

/-- Spectral moment inequality (`E * S ≤ Z * (-F)`) for any real even spectral filter `R` on a
filtered zero-mean field `dft2D (R ψ) 0 = 0`. -/
theorem spectral_moment_ineq {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) (ψ : GridField2D N)
    (h0 : dft2D (spectralFilter m hm ψ) 0 = 0) :
    let R := spectralFilter m hm; let ω := discreteLaplacian N hodd ψ
    let F := (1 / 2 : ℝ) * ⟪R ψ, R (discreteInvLaplacian N hodd ψ)⟫_ℝ
    let S := (1 / 2 : ℝ) * ⟪R ψ, R ψ⟫_ℝ; let E := -(1 / 2 : ℝ) * ⟪R ψ, R ω⟫_ℝ
    let Z := (1 / 2 : ℝ) * ⟪R ω, R ω⟫_ℝ; E * S ≤ Z * (-F) := by
  intro R ω F S E Z
  let a : ZMod N × ZMod N → ℝ := fun k ↦ ‖dft2D (R ψ) k‖ ^ 2
  let w := waveNumberNormSq N; let c : ℝ := (1 / 2 : ℝ) * ((N : ℝ) ^ 4)⁻¹
  have hRω : R ω = discreteLaplacian N hodd (R ψ) :=
    LinearMap.congr_fun (discreteLaplacian_comm_spectralFilter hodd m hm).symm ψ
  have hS : S = c * ∑ k, a k := by
    dsimp [S]; rw [real_inner_self_eq_norm_sq, norm_sq_eq_dft2D]; ring
  have hE : E = c * ∑ k, w k * a k := by dsimp [E]; rw [hRω, neg_half_inner_laplacian_eq]
  have hZ : Z = c * ∑ k, w k ^ 2 * a k := by
    dsimp [Z]; rw [hRω, real_inner_self_eq_norm_sq, norm_sq_eq_dft2D,
      Finset.sum_congr rfl fun _ _ ↦ by rw [discreteLaplacian, dft2D_spectralFilter,
        discreteLaplacianMask_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        mul_pow, sq_abs]]; ring
  have hF : -F = c * ∑ k, (w k)⁻¹ * a k := by
    dsimp [F]; rw [half_inner_invLaplacian_eq hodd m hm ψ, neg_neg]
  rw [hE, hS, hZ, hF, show (c * ∑ k, w k * a k) * (c * ∑ j, a j) =
      c ^ 2 * ((∑ k, w k * a k) * (∑ j, a j)) by ring,
    show (c * ∑ k, w k ^ 2 * a k) * (c * ∑ j, (w j)⁻¹ * a j) =
      c ^ 2 * ((∑ k, w k ^ 2 * a k) * (∑ j, (w j)⁻¹ * a j)) by ring]
  exact mul_le_mul_of_nonneg_left (chebyshev_reciprocal_moments Finset.univ w a
    (fun _ _ ↦ waveNumberNormSq_nonneg N _) (fun _ _ ↦ sq_nonneg _) (fun k _ hwk ↦ by
      rw [show k = 0 from (waveNumberNormSq_eq_zero_iff N k).mp hwk]; dsimp [a, R]
      rw [h0]; simp)) (sq_nonneg c)

theorem spectral_moment_ineq_of_mean_zero {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) {ψ : GridField2D N}
    (hmean : dft2D ψ 0 = 0) :
    let R := spectralFilter m hm; let ω := discreteLaplacian N hodd ψ
    let F := (1 / 2 : ℝ) * ⟪R ψ, R (discreteInvLaplacian N hodd ψ)⟫_ℝ
    let S := (1 / 2 : ℝ) * ⟪R ψ, R ψ⟫_ℝ; let E := -(1 / 2 : ℝ) * ⟪R ψ, R ω⟫_ℝ
    let Z := (1 / 2 : ℝ) * ⟪R ω, R ω⟫_ℝ; E * S ≤ Z * (-F) :=
  spectral_moment_ineq hodd m hm ψ (by rw [dft2D_spectralFilter, hmean, mul_zero])

/-- General inverse-Laplacian bound (Appendix D, eq. (1037)) and `[0, 15]`, `[16, 21]` cases. -/
theorem invLaplacian_bound {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) {kmin : ℝ} (hkmin : 0 < kmin)
    (hsupp : ∀ k, k ≠ 0 → m k ≠ 0 → kmin ^ 2 ≤ waveNumberNormSq N k) (ψ : GridField2D N) :
    let R := spectralFilter m hm
    let F := (1 / 2 : ℝ) * ⟪R ψ, R (discreteInvLaplacian N hodd ψ)⟫_ℝ
    let S := (1 / 2 : ℝ) * ⟪R ψ, R ψ⟫_ℝ; |F| ≤ (1 / kmin ^ 2) * S := by
  intro R F S
  let c : ℝ := (1 / 2 : ℝ) * ((N : ℝ) ^ 4)⁻¹; have hc : 0 ≤ c := by positivity
  have hS : S = c * ∑ k, ‖dft2D (R ψ) k‖ ^ 2 := by
    dsimp [S]; rw [real_inner_self_eq_norm_sq, norm_sq_eq_dft2D]; ring
  rw [show F = -(c * _) from half_inner_invLaplacian_eq hodd m hm ψ, abs_neg,
    abs_of_nonneg (mul_nonneg hc (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr
      (waveNumberNormSq_nonneg N k)) (sq_nonneg _))), hS, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k = 0
  · simp only [hk, waveNumberNormSq_zero, inv_zero, zero_mul]; positivity
  · by_cases hm0 : m k = 0
    · simp only [R, dft2D_spectralFilter, hm0, Complex.ofReal_zero, zero_mul, norm_zero,
        zero_pow two_ne_zero, mul_zero, le_rfl]
    · rw [one_div]; exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hkmin) (hsupp k hk hm0)) (sq_nonneg _)

theorem invLaplacian_bound_0_15 {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (ψ : GridField2D N) :
    let R := roundFilter N 0 15 hodd
    let F := (1 / 2 : ℝ) * ⟪R ψ, R (discreteInvLaplacian N hodd ψ)⟫_ℝ
    let S := (1 / 2 : ℝ) * ⟪R ψ, R ψ⟫_ℝ; |F| ≤ (1 / (1 : ℝ) ^ 2) * S :=
  invLaplacian_bound hodd (roundMask N 0 15) (roundMask_neg hodd) one_pos
    (fun k hk _ ↦ by simpa using one_le_waveNumberNormSq_of_ne_zero hk) ψ

theorem invLaplacian_bound_16_21 {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (ψ : GridField2D N) :
    let R := roundFilter N 16 21 hodd
    let F := (1 / 2 : ℝ) * ⟪R ψ, R (discreteInvLaplacian N hodd ψ)⟫_ℝ
    let S := (1 / 2 : ℝ) * ⟪R ψ, R ψ⟫_ℝ; |F| ≤ (1 / 241 : ℝ) * S := by
  have h := invLaplacian_bound hodd (roundMask N 16 21) (roundMask_neg hodd)
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 241)) (fun k _ hmk ↦ by
      simp only [roundMask_apply] at hmk
      have hr : (16 : ℝ) - 1 / 2 ≤ Real.sqrt (waveNumberNormSq N k) := by
        split_ifs at hmk with hc; exacts [hc.1, absurd rfl hmk]
      let z : ℤ := centeredMode N k.1 ^ 2 + centeredMode N k.2 ^ 2
      have hwn : waveNumberNormSq N k = (z : ℝ) := by simp [z, waveNumberNormSq_apply]
      have hnn := waveNumberNormSq_nonneg N k
      have hsq : (31 / 2 : ℝ) ^ 2 ≤ (z : ℝ) := by
        nlinarith [Real.sqrt_nonneg (waveNumberNormSq N k), Real.sq_sqrt hnn]
      have hz : 241 ≤ z := by
        have : (240 : ℤ) < z := by exact_mod_cast (by linarith : (240 : ℝ) < (z : ℝ))
        omega
      rw [Real.sq_sqrt (by norm_num), hwn]; exact_mod_cast hz) ψ
  rwa [show (1 / (Real.sqrt 241) ^ 2 : ℝ) = 1 / 241 by rw [Real.sq_sqrt (by norm_num)]] at h

/-- Explicit mode `(15, 4)` in `ZMod 65 × ZMod 65` belonging to `roundFilter 65 16 21`
while satisfying `15 ^ 2 + 4 ^ 2 = 241 < 16 ^ 2 = 256`. -/
theorem mode_15_4_mem_roundFilter_65_16_21 :
    roundMask 65 16 21 ((15 : ZMod 65), (4 : ZMod 65)) = 1 ∧
      15 ^ 2 + 4 ^ 2 = 241 ∧ 241 < 16 ^ 2 := by
  refine ⟨?_, by decide, by decide⟩
  have hw : waveNumberNormSq 65 ((15 : ZMod 65), (4 : ZMod 65)) = 241 := by
    rw [waveNumberNormSq_apply,
      show centeredMode 65 ((15 : ZMod 65), (4 : ZMod 65)).1 = 15 by decide,
      show centeredMode 65 ((15 : ZMod 65), (4 : ZMod 65)).2 = 4 by decide]; norm_num
  have hlow : (16 : ℝ) - 1 / 2 ≤ Real.sqrt 241 :=
    (by rw [Real.sqrt_sq (by norm_num)]; norm_num :
      (16 : ℝ) - 1 / 2 = Real.sqrt ((31 / 2 : ℝ) ^ 2)).trans_le (Real.sqrt_le_sqrt (by norm_num))
  have hhi : Real.sqrt 241 < (21 : ℝ) + 1 / 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (241 : ℝ) < (43 / 2 : ℝ) ^ 2)).trans_eq
      (by rw [Real.sqrt_sq (by norm_num)]; norm_num)
  rw [roundMask_apply, hw, ite_eq_left_iff]; exact fun hnot ↦ absurd ⟨hlow, hhi⟩ hnot

end DiscreteLaplacian

end Papers.arxiv_2407_14132
