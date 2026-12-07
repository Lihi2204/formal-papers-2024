module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.GridSpaces
public import PaperLib.Analysis.Fourier.ProductTorus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Inverse Inequality and Fourier Spectral Bounds on 2D Periodic Grids

Diagonalization of the 2D periodic finite-difference operators on `GridFun N` via the two-axis
discrete Fourier transform `ZMod.piVarDFT` from `PaperLib.Analysis.Fourier.ProductTorus`,
yielding Parseval identities for the discrete $L^2$, gradient, Laplacian, and $H_h^{-1}$ norms,
discrete Poincaré and spectral inverse bounds, and the 2D discrete inverse inequality (2.17):
$\|\phi\|_\infty \le C_{\mathrm{Inv}}(\delta_0) h^{-\delta_0} \|\nabla_h \phi\|_2$ for
$\phi \in \mathring{\mathcal{C}}_{\mathrm{per}}$ and $\delta_0 > 0$.

## Main declarations

- `Papers.arxiv_2401_16316.gridToPiFun` and `Papers.arxiv_2401_16316.gridDFT`: embedding
  of `GridFun N` into `(Fin 2 → ZMod N) → ℂ` and its 2D DFT.
- `Papers.arxiv_2401_16316.symRep` and `Papers.arxiv_2401_16316.laplacianEigenval`:
  symmetric integer frequency representative and discrete-Laplacian eigenvalue $\lambda_N(m)$.
- `Papers.arxiv_2401_16316.l2Norm_sq_eq_sum_norm_gridDFT`,
  `Papers.arxiv_2401_16316.gradNorm_sq_eq_sum_norm_gridDFT`,
  `Papers.arxiv_2401_16316.gridDFT_discreteLaplacian`, and
  `Papers.arxiv_2401_16316.hMinusOneNorm_sq_eq_sum_norm_gridDFT`: Parseval identities and
  Fourier diagonalization.
- `Papers.arxiv_2401_16316.discretePoincare_l2_le_gradNorm` and
  `Papers.arxiv_2401_16316.hMinusOneNorm_le_l2Norm`: discrete Poincaré and $H_h^{-1}$ bounds.
- `Papers.arxiv_2401_16316.invConst`, `Papers.arxiv_2401_16316.linfNorm_le_inv_gradNorm`, and
  `Papers.arxiv_2401_16316.exists_invConst`: discrete inverse inequality (2.17).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Section 2.3:
  `\label{inverse ineq-1}` (Equation (2.17)).

## Formalization notes

None in the statements formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open Finset

/-! ### Mesh Size Conversion, Norm Nonnegativity, and 2D DFT Bridge -/

lemma meshSize_mul_natCast {N : ℕ} [NeZero N] : meshSize N * (N : ℝ) = 1 := by
  have h1 : gridMean (fun _ : GridIdx N ↦ (1 : ℝ)) = 1 := gridMean_const 1
  rw [gridMean_def, cellInner_def] at h1
  have hsum : ∑ _p : GridIdx N, (1 : ℝ) * 1 = (N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  rw [hsum] at h1
  have hsq : (meshSize N * (N : ℝ)) ^ 2 = 1 := by
    calc (meshSize N * (N : ℝ)) ^ 2 = (meshSize N) ^ 2 * (N : ℝ) ^ 2 := by ring
      _ = 1 := h1
  have hpos : 0 < meshSize N * (N : ℝ) :=
    mul_pos (meshSize_pos N) (Nat.cast_pos.mpr (NeZero.pos N))
  nlinarith

lemma inv_meshSize_eq {N : ℕ} [NeZero N] : (meshSize N)⁻¹ = (N : ℝ) :=
  inv_eq_of_mul_eq_one_right meshSize_mul_natCast

lemma meshSize_eq {N : ℕ} [NeZero N] : meshSize N = (N : ℝ)⁻¹ := by
  rw [← inv_meshSize_eq, inv_inv]

private lemma pos_of_sqrt_mul_pos {a b c : ℝ} (hc : 0 < c)
    (h : c ≤ Real.sqrt a * Real.sqrt b) : 0 < a ∧ 0 < b := by
  have hmul : 0 < Real.sqrt a * Real.sqrt b := lt_of_lt_of_le hc h
  have ha : 0 < Real.sqrt a := by
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _), zero_mul] at hmul
    exact lt_irrefl 0 hmul
  have hb : 0 < Real.sqrt b := by
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _), mul_zero] at hmul
    exact lt_irrefl 0 hmul
  exact ⟨Real.sqrt_pos.mp ha, Real.sqrt_pos.mp hb⟩

private lemma norm_pos_of_meanZero_ne_zero {N : ℕ} [NeZero N] {u : MeanZeroGrid N}
    (hu : u.1 ≠ 0) : 0 < hMinusOneNorm u ∧ 0 < gradNorm u.1 := by
  have hcell : 0 < cellInner u.1 u.1 :=
    lt_of_le_of_ne (cellInner_self_nonneg u.1)
      (Ne.symm ((cellInner_self_eq_zero_iff u.1).not.mpr hu))
  have hl2 : 0 < l2Norm u.1 := by
    have hsq : 0 < (l2Norm u.1) ^ 2 := by rwa [sq_l2Norm]
    nlinarith [l2Norm_nonneg u.1]
  exact pos_of_sqrt_mul_pos hl2 (l2Norm_le_sqrt_hMinusOne_mul_grad u)

lemma hMinusOneNorm_nonneg {N : ℕ} [NeZero N] (u : MeanZeroGrid N) : 0 ≤ hMinusOneNorm u := by
  by_cases hu : u.1 = 0
  · have hu0 : u = 0 := Subtype.ext hu
    have hh0 : (hMinusOneNorm u) ^ 2 = 0 := by
      rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm, sq_gradNorm, edgeInner_grad_def,
        hu0, map_zero, Submodule.coe_zero]
      simp
    exact (sq_eq_zero_iff.mp hh0).ge
  · exact (norm_pos_of_meanZero_ne_zero hu).1.le

lemma gradNorm_nonneg {N : ℕ} [NeZero N] (f : GridFun N) : 0 ≤ gradNorm f := by
  let g : GridFun N := fun p ↦ f p - gridMean f
  have hg_mem : g ∈ MeanZeroGrid N := by
    rw [mem_meanZeroGrid_iff]
    change gridMean (f - fun _ ↦ gridMean f) = 0
    rw [gridMean_sub, gridMean_const, sub_self]
  have hedge_fg : edgeInner (discreteGrad f) (discreteGrad g) = (gradNorm g) ^ 2 := by
    rw [sq_gradNorm, edgeInner_grad_def, edgeInner_grad_def]
    congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;> [simp only [g];
      simp only [g]] <;> ring
  have hedge_ff : (gradNorm f) ^ 2 = (gradNorm g) ^ 2 := by
    rw [sq_gradNorm, sq_gradNorm, edgeInner_grad_def, edgeInner_grad_def]
    congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;> [simp only [g];
      simp only [g]] <;> ring
  by_cases hg0 : g = 0
  · have hf0 : (gradNorm f) ^ 2 = 0 := by
      rw [hedge_ff, sq_gradNorm, edgeInner_grad_def, hg0]; simp
    exact (sq_eq_zero_iff.mp hf0).ge
  · have hg_pos : 0 < gradNorm g := (norm_pos_of_meanZero_ne_zero (u := ⟨g, hg_mem⟩) hg0).2
    have hle : (gradNorm g) ^ 2 ≤ gradNorm f * gradNorm g :=
      hedge_fg.symm.trans_le ((le_abs_self _).trans (abs_edgeInner_grad_le f g))
    nlinarith

/-- Complex-valued lift of a periodic 2D grid function `f : GridFun N` to `Fin 2 → ZMod N`. -/
def gridToPiFun {N : ℕ} (f : GridFun N) : (Fin 2 → ZMod N) → ℂ :=
  fun x ↦ (f (x 0, x 1) : ℂ)

lemma gridToPiFun_def {N : ℕ} (f : GridFun N) :
    gridToPiFun f = fun x : Fin 2 → ZMod N ↦ (f (x 0, x 1) : ℂ) := by unfold gridToPiFun; rfl

@[simp] lemma gridToPiFun_apply {N : ℕ} (f : GridFun N) (x : Fin 2 → ZMod N) :
    gridToPiFun f x = (f (x 0, x 1) : ℂ) := by unfold gridToPiFun; rfl

@[simp] lemma gridToPiFun_zero {N : ℕ} : gridToPiFun (0 : GridFun N) = 0 := by ext x; simp
@[simp] lemma gridToPiFun_add {N : ℕ} (f g : GridFun N) :
    gridToPiFun (f + g) = gridToPiFun f + gridToPiFun g := by ext x; simp
@[simp] lemma gridToPiFun_sub {N : ℕ} (f g : GridFun N) :
    gridToPiFun (f - g) = gridToPiFun f - gridToPiFun g := by ext x; simp
@[simp] lemma gridToPiFun_neg {N : ℕ} (f : GridFun N) :
    gridToPiFun (-f) = -gridToPiFun f := by ext x; simp
@[simp] lemma gridToPiFun_smul {N : ℕ} (c : ℝ) (f : GridFun N) :
    gridToPiFun (c • f) = (c : ℂ) • gridToPiFun f := by ext x; simp [smul_eq_mul]

/-- Two-dimensional discrete Fourier transform of `f : GridFun N` via `ZMod.piVarDFT`. -/
def gridDFT {N : ℕ} [NeZero N] (f : GridFun N) : (Fin 2 → ZMod N) → ℂ :=
  ZMod.piVarDFT (fun _ : Fin 2 ↦ N) (gridToPiFun f)

lemma gridDFT_def {N : ℕ} [NeZero N] (f : GridFun N) :
    gridDFT f = ZMod.piVarDFT (fun _ : Fin 2 ↦ N) (gridToPiFun f) := by unfold gridDFT; rfl

lemma gridDFT_apply {N : ℕ} [NeZero N] (f : GridFun N) (m : Fin 2 → ZMod N) :
    gridDFT f m = ZMod.piVarDFT (fun _ : Fin 2 ↦ N) (gridToPiFun f) m := by
  unfold gridDFT; rfl

@[simp] lemma gridDFT_zero {N : ℕ} [NeZero N] : gridDFT (0 : GridFun N) = 0 := by
  rw [gridDFT_def, gridToPiFun_zero, ZMod.piVarDFT_zero]

lemma gridDFT_add {N : ℕ} [NeZero N] (f g : GridFun N) :
    gridDFT (f + g) = gridDFT f + gridDFT g := by
  rw [gridDFT_def, gridDFT_def, gridDFT_def, gridToPiFun_add, ZMod.piVarDFT_add]

lemma gridDFT_smul {N : ℕ} [NeZero N] (c : ℝ) (f : GridFun N) :
    gridDFT (c • f) = (c : ℂ) • gridDFT f := by
  rw [gridDFT_def, gridDFT_def, gridToPiFun_smul, ZMod.piVarDFT_smul]

lemma gridDFT_neg {N : ℕ} [NeZero N] (f : GridFun N) : gridDFT (-f) = -gridDFT f := by
  rw [show -f = (-1 : ℝ) • f from (neg_one_smul ℝ f).symm, gridDFT_smul]; ext m; simp

lemma gridDFT_sub {N : ℕ} [NeZero N] (f g : GridFun N) :
    gridDFT (f - g) = gridDFT f - gridDFT g := by
  rw [sub_eq_add_neg, gridDFT_add, gridDFT_neg, sub_eq_add_neg]

private def finTwoEquivProd (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun x := (x 0, x 1)
  invFun p i := match i with | 0 => p.1 | 1 => p.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

lemma gridDFT_eq_sum_gridIdx {N : ℕ} [NeZero N] (f : GridFun N) (m : Fin 2 → ZMod N) :
    gridDFT f m = ∑ p : GridIdx N,
      ZMod.stdAddChar (-(m 0 * p.1)) * ZMod.stdAddChar (-(m 1 * p.2)) * (f p : ℂ) := by
  rw [gridDFT_apply, ZMod.piVarDFT_apply_stdAddChar]
  refine Fintype.sum_equiv (finTwoEquivProd (ZMod N)) _ _ fun x ↦ ?_
  rw [Fin.prod_univ_two]; rfl

lemma gridDFT_zero_mode_eq_zero_of_meanZero {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    gridDFT u.1 0 = 0 := by
  rw [gridDFT_eq_sum_gridIdx]
  have hmean : gridMean u.1 = 0 := (mem_meanZeroGrid_iff u.1).mp u.2
  rw [gridMean_def, cellInner_def] at hmean
  have hsum : ∑ p : GridIdx N, u.1 p = 0 := by
    simpa only [mul_one] using
      (mul_eq_zero.mp hmean).resolve_left (ne_of_gt (sq_pos_of_pos (meshSize_pos N)))
  simp only [Pi.zero_apply, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul]
  exact_mod_cast hsum

private def shiftXEquiv {N : ℕ} (a : ZMod N) : GridIdx N ≃ GridIdx N where
  toFun p := (p.1 + a, p.2)
  invFun p := (p.1 - a, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def shiftYEquiv {N : ℕ} (b : ZMod N) : GridIdx N ≃ GridIdx N where
  toFun p := (p.1, p.2 + b)
  invFun p := (p.1, p.2 - b)
  left_inv p := by simp
  right_inv p := by simp

private lemma gridDFT_shiftX {N : ℕ} [NeZero N] (f : GridFun N) (a : ZMod N)
    (m : Fin 2 → ZMod N) :
    gridDFT (fun p ↦ f (p.1 + a, p.2)) m = ZMod.stdAddChar (m 0 * a) * gridDFT f m := by
  rw [gridDFT_eq_sum_gridIdx, gridDFT_eq_sum_gridIdx, Finset.mul_sum]
  refine (Fintype.sum_equiv (shiftXEquiv (-a)) _ _ fun p ↦ ?_).symm
  change ZMod.stdAddChar (m 0 * a) *
      (ZMod.stdAddChar (-(m 0 * p.1)) * ZMod.stdAddChar (-(m 1 * p.2)) * (f p : ℂ)) =
    ZMod.stdAddChar (-(m 0 * (p.1 + -a))) * ZMod.stdAddChar (-(m 1 * p.2)) *
      (f (p.1 + -a + a, p.2) : ℂ)
  have hchar : ZMod.stdAddChar (m 0 * a) * ZMod.stdAddChar (-(m 0 * p.1)) =
      ZMod.stdAddChar (-(m 0 * (p.1 + -a))) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hpt : (p.1 + -a + a, p.2) = p := by simp
  rw [hpt, ← mul_assoc, ← mul_assoc, hchar]

private lemma gridDFT_shiftY {N : ℕ} [NeZero N] (f : GridFun N) (b : ZMod N)
    (m : Fin 2 → ZMod N) :
    gridDFT (fun p ↦ f (p.1, p.2 + b)) m = ZMod.stdAddChar (m 1 * b) * gridDFT f m := by
  rw [gridDFT_eq_sum_gridIdx, gridDFT_eq_sum_gridIdx, Finset.mul_sum]
  refine (Fintype.sum_equiv (shiftYEquiv (-b)) _ _ fun p ↦ ?_).symm
  change ZMod.stdAddChar (m 1 * b) *
      (ZMod.stdAddChar (-(m 0 * p.1)) * ZMod.stdAddChar (-(m 1 * p.2)) * (f p : ℂ)) =
    ZMod.stdAddChar (-(m 0 * p.1)) * ZMod.stdAddChar (-(m 1 * (p.2 + -b))) *
      (f (p.1, p.2 + -b + b) : ℂ)
  have hchar : ZMod.stdAddChar (m 1 * b) * ZMod.stdAddChar (-(m 1 * p.2)) =
      ZMod.stdAddChar (-(m 1 * (p.2 + -b))) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hpt : (p.1, p.2 + -b + b) = p := by simp
  rw [hpt]
  calc ZMod.stdAddChar (m 1 * b) *
        (ZMod.stdAddChar (-(m 0 * p.1)) * ZMod.stdAddChar (-(m 1 * p.2)) * (f p : ℂ))
      = ZMod.stdAddChar (-(m 0 * p.1)) *
          (ZMod.stdAddChar (m 1 * b) * ZMod.stdAddChar (-(m 1 * p.2))) * (f p : ℂ) := by ring
    _ = ZMod.stdAddChar (-(m 0 * p.1)) * ZMod.stdAddChar (-(m 1 * (p.2 + -b))) *
          (f p : ℂ) := by rw [hchar]

/-! ### Symmetric Frequency Representative and Laplacian Eigenvalues -/

/-- Symmetric integer representative of `z : ZMod N` in `[-(N/2), N/2]`. -/
def symRep (N : ℕ) (z : ZMod N) : ℤ :=
  if z.val ≤ N / 2 then (z.val : ℤ) else (z.val : ℤ) - N

lemma symRep_def (N : ℕ) (z : ZMod N) :
    symRep N z = if z.val ≤ N / 2 then (z.val : ℤ) else (z.val : ℤ) - N := by
  unfold symRep; rfl

lemma symRep_apply (N : ℕ) (z : ZMod N) :
    symRep N z = if z.val ≤ N / 2 then (z.val : ℤ) else (z.val : ℤ) - N := by
  unfold symRep; rfl

@[simp] lemma symRep_zero (N : ℕ) : symRep N 0 = 0 := by simp [symRep_apply]

@[simp]
lemma zmodCast_symRep {N : ℕ} [NeZero N] (z : ZMod N) : ((symRep N z : ℤ) : ZMod N) = z := by
  rw [symRep_apply]; split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

@[simp]
lemma symRep_eq_zero_iff {N : ℕ} [NeZero N] (z : ZMod N) : symRep N z = 0 ↔ z = 0 := by
  constructor
  · intro h; have hz := congrArg (fun k : ℤ ↦ (k : ZMod N)) h
    rwa [zmodCast_symRep, Int.cast_zero] at hz
  · rintro rfl; exact symRep_zero N

lemma abs_symRep_le {N : ℕ} [NeZero N] (z : ZMod N) :
    |(symRep N z : ℝ)| ≤ (N : ℝ) / 2 := by
  have hlt : z.val < N := ZMod.val_lt z
  rw [symRep_apply]; split_ifs with hle
  · have h2r : (2 : ℝ) * (z.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * z.val ≤ N)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; linarith
  · have h2r : (N : ℝ) ≤ 2 * (z.val : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * z.val)
    have hneg : (((z.val : ℤ) - (N : ℤ) : ℤ) : ℝ) ≤ 0 := by
      have hr : (z.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlt.le
      push_cast; linarith
    rw [abs_of_nonpos hneg]; push_cast; linarith

lemma symRep_natAbs_le {N : ℕ} [NeZero N] (z : ZMod N) : (symRep N z).natAbs ≤ N := by
  have hle : |(symRep N z : ℝ)| ≤ (N : ℝ) :=
    (abs_symRep_le z).trans (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have hcast : ((symRep N z).natAbs : ℝ) = |(symRep N z : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast (hcast ▸ hle)

/-- Discrete Laplacian eigenvalue
$\lambda_N(m) = 4 N^2 (\sin^2(\pi k_0 / N) + \sin^2(\pi k_1 / N))$. -/
def laplacianEigenval (N : ℕ) (m : Fin 2 → ZMod N) : ℝ :=
  4 * (N : ℝ) ^ 2 *
    ((Real.sin (Real.pi * (symRep N (m 0) : ℝ) / N)) ^ 2 +
      (Real.sin (Real.pi * (symRep N (m 1) : ℝ) / N)) ^ 2)

lemma laplacianEigenval_def (N : ℕ) (m : Fin 2 → ZMod N) :
    laplacianEigenval N m =
      4 * (N : ℝ) ^ 2 *
        ((Real.sin (Real.pi * (symRep N (m 0) : ℝ) / N)) ^ 2 +
          (Real.sin (Real.pi * (symRep N (m 1) : ℝ) / N)) ^ 2) := by
  unfold laplacianEigenval; rfl

lemma laplacianEigenval_apply (N : ℕ) (m : Fin 2 → ZMod N) :
    laplacianEigenval N m =
      4 * (N : ℝ) ^ 2 *
        ((Real.sin (Real.pi * (symRep N (m 0) : ℝ) / N)) ^ 2 +
          (Real.sin (Real.pi * (symRep N (m 1) : ℝ) / N)) ^ 2) := by
  unfold laplacianEigenval; rfl

@[simp] lemma laplacianEigenval_zero (N : ℕ) : laplacianEigenval N 0 = 0 := by
  simp [laplacianEigenval_apply]

lemma laplacianEigenval_nonneg (N : ℕ) (m : Fin 2 → ZMod N) :
    0 ≤ laplacianEigenval N m := by rw [laplacianEigenval_apply]; positivity

private lemma stdAddChar_eq_exp_symRep {N : ℕ} [NeZero N] (z : ZMod N) :
    ZMod.stdAddChar z =
      Complex.exp (((2 * (Real.pi * (symRep N z : ℝ) / N) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← zmodCast_symRep z]
  rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring

private lemma stdAddChar_neg_eq_exp_symRep {N : ℕ} [NeZero N] (z : ZMod N) :
    ZMod.stdAddChar (-z) =
      Complex.exp (((-(2 * (Real.pi * (symRep N z : ℝ) / N)) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← zmodCast_symRep z]
  rw [← Int.cast_neg, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

private lemma norm_sq_stdAddChar_sub_one {N : ℕ} [NeZero N] (z : ZMod N) :
    ‖ZMod.stdAddChar z - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 := by
  let θ : ℝ := Real.pi * (symRep N z : ℝ) / N
  rw [stdAddChar_eq_exp_symRep]
  change ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * (Real.sin θ) ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have htrig : (Real.cos (2 * θ)) ^ 2 + (Real.sin (2 * θ)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * θ)
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
    linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ]
  nlinarith

lemma norm_sq_inv_meshSize_mul_stdAddChar_sub_one {N : ℕ} [NeZero N] (z : ZMod N) :
    ‖((meshSize N)⁻¹ : ℂ) * (ZMod.stdAddChar z - 1)‖ ^ 2 =
      4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 := by
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (meshSize_pos N), inv_meshSize_eq, norm_sq_stdAddChar_sub_one]
  ring

theorem laplacianEigenval_eq_norm_sq {N : ℕ} [NeZero N] (m : Fin 2 → ZMod N) :
    laplacianEigenval N m =
      ‖((meshSize N)⁻¹ : ℂ) * (ZMod.stdAddChar (m 0) - 1)‖ ^ 2 +
      ‖((meshSize N)⁻¹ : ℂ) * (ZMod.stdAddChar (m 1) - 1)‖ ^ 2 := by
  rw [norm_sq_inv_meshSize_mul_stdAddChar_sub_one (m 0),
    norm_sq_inv_meshSize_mul_stdAddChar_sub_one (m 1), laplacianEigenval_apply]
  ring

private lemma stdAddChar_add_neg_sub_two {N : ℕ} [NeZero N] (z : ZMod N) :
    ZMod.stdAddChar z + ZMod.stdAddChar (-z) - 2 =
      ((-4 * (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 : ℝ) : ℂ) := by
  let θ : ℝ := Real.pi * (symRep N z : ℝ) / N
  rw [stdAddChar_eq_exp_symRep, stdAddChar_neg_eq_exp_symRep]
  change Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) - ((2 : ℝ) : ℂ) =
    ((-4 * (Real.sin θ) ^ 2 : ℝ) : ℂ)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.ofReal_re]
    linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ]
  · simp only [Complex.add_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Complex.ofReal_im]
    ring

/-! ### Parseval Identities and Fourier Diagonalization -/

theorem l2Norm_sq_eq_sum_norm_gridDFT {N : ℕ} [NeZero N] (f : GridFun N) :
    (l2Norm f) ^ 2 = ((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N, ‖gridDFT f m‖ ^ 2 := by
  let v : EuclideanSpace ℂ (Fin 2 → ZMod N) := WithLp.toLp 2 (gridToPiFun f)
  have hpl := ZMod.sum_norm_piVarDFT_sq_eq (fun _ : Fin 2 ↦ N) v
  have hprod : ∏ _i : Fin 2, (N : ℝ) = (N : ℝ) ^ 2 := by simp [sq]
  have hv_norm : ‖v‖ ^ 2 = ∑ p : GridIdx N, (f p) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv (finTwoEquivProd (ZMod N)) _ _ fun x ↦ ?_
    simp [v, gridToPiFun_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, finTwoEquivProd]
  have hdft : ∑ m : Fin 2 → ZMod N, ‖gridDFT f m‖ ^ 2 =
      (N : ℝ) ^ 2 * ∑ p : GridIdx N, (f p) ^ 2 := by
    simpa only [gridDFT_apply, hprod, hv_norm] using hpl
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [sq_l2Norm, cellInner_def, meshSize_eq, hdft,
    show ∑ p : GridIdx N, f p * f p = ∑ p : GridIdx N, (f p) ^ 2 from
      Finset.sum_congr rfl fun p _ ↦ by ring]
  field_simp [hN]

theorem gradNorm_sq_eq_sum_norm_gridDFT {N : ℕ} [NeZero N] (f : GridFun N) :
    (gradNorm f) ^ 2 =
      ((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N, laplacianEigenval N m * ‖gridDFT f m‖ ^ 2 := by
  let fx : GridFun N := fun p ↦ (meshSize N)⁻¹ * (f (p.1 + 1, p.2) - f p)
  let fy : GridFun N := fun p ↦ (meshSize N)⁻¹ * (f (p.1, p.2 + 1) - f p)
  have hgrad : (gradNorm f) ^ 2 = (l2Norm fx) ^ 2 + (l2Norm fy) ^ 2 := by
    rw [sq_gradNorm, edgeInner_grad_def, sq_l2Norm, sq_l2Norm, cellInner_def, cellInner_def]
  have hfx_dft (m : Fin 2 → ZMod N) :
      gridDFT fx m = ((meshSize N)⁻¹ : ℂ) * (ZMod.stdAddChar (m 0) - 1) * gridDFT f m := by
    rw [show fx = (meshSize N)⁻¹ • ((fun p ↦ f (p.1 + 1, p.2)) - f) from by ext p; simp [fx],
      gridDFT_smul, gridDFT_sub]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, gridDFT_shiftX, mul_one,
      Complex.ofReal_inv]
    ring
  have hfy_dft (m : Fin 2 → ZMod N) :
      gridDFT fy m = ((meshSize N)⁻¹ : ℂ) * (ZMod.stdAddChar (m 1) - 1) * gridDFT f m := by
    rw [show fy = (meshSize N)⁻¹ • ((fun p ↦ f (p.1, p.2 + 1)) - f) from by ext p; simp [fy],
      gridDFT_smul, gridDFT_sub]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, gridDFT_shiftY, mul_one,
      Complex.ofReal_inv]
    ring
  rw [hgrad, l2Norm_sq_eq_sum_norm_gridDFT fx, l2Norm_sq_eq_sum_norm_gridDFT fy, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hfx_dft, hfy_dft, laplacianEigenval_eq_norm_sq]
  simp only [norm_mul, mul_pow]
  ring

theorem gridDFT_discreteLaplacian {N : ℕ} [NeZero N] (f : GridFun N) (m : Fin 2 → ZMod N) :
    gridDFT (discreteLaplacian f) m = -(laplacianEigenval N m : ℂ) * gridDFT f m := by
  have hfun : discreteLaplacian f =
      ((meshSize N)⁻¹ ^ 2) •
        (((fun p ↦ f (p.1 + 1, p.2)) + (fun p ↦ f (p.1 - 1, p.2)) - (2 : ℝ) • f) +
        ((fun p ↦ f (p.1, p.2 + 1)) + (fun p ↦ f (p.1, p.2 - 1)) - (2 : ℝ) • f)) := by
    ext p; rw [discreteLaplacian_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]; ring
  rw [hfun, gridDFT_smul, gridDFT_add, gridDFT_sub, gridDFT_sub, gridDFT_add, gridDFT_add,
    gridDFT_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, inv_meshSize_eq,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have hxp : gridDFT (fun p ↦ f (p.1 + 1, p.2)) m = ZMod.stdAddChar (m 0) * gridDFT f m := by
    simpa only [mul_one] using gridDFT_shiftX f 1 m
  have hxm : gridDFT (fun p ↦ f (p.1 - 1, p.2)) m = ZMod.stdAddChar (-m 0) * gridDFT f m := by
    rw [show (fun p : GridIdx N ↦ f (p.1 - 1, p.2)) = fun p ↦ f (p.1 + (-1), p.2) from
      funext fun p ↦ by simp [sub_eq_add_neg], gridDFT_shiftX]
    simp
  have hyp : gridDFT (fun p ↦ f (p.1, p.2 + 1)) m = ZMod.stdAddChar (m 1) * gridDFT f m := by
    simpa only [mul_one] using gridDFT_shiftY f 1 m
  have hym : gridDFT (fun p ↦ f (p.1, p.2 - 1)) m = ZMod.stdAddChar (-m 1) * gridDFT f m := by
    rw [show (fun p : GridIdx N ↦ f (p.1, p.2 - 1)) = fun p ↦ f (p.1, p.2 + (-1)) from
      funext fun p ↦ by simp [sub_eq_add_neg], gridDFT_shiftY]
    simp
  rw [hxp, hxm, hyp, hym]
  have hcomb : (N : ℂ) ^ 2 *
      ((ZMod.stdAddChar (m 0) * gridDFT f m + ZMod.stdAddChar (-m 0) * gridDFT f m -
          2 * gridDFT f m) +
        (ZMod.stdAddChar (m 1) * gridDFT f m + ZMod.stdAddChar (-m 1) * gridDFT f m -
          2 * gridDFT f m)) =
      ((N : ℂ) ^ 2 * (ZMod.stdAddChar (m 0) + ZMod.stdAddChar (-m 0) - 2) +
        (N : ℂ) ^ 2 * (ZMod.stdAddChar (m 1) + ZMod.stdAddChar (-m 1) - 2)) * gridDFT f m := by
    ring
  rw [hcomb, stdAddChar_add_neg_sub_two (m 0), stdAddChar_add_neg_sub_two (m 1),
    laplacianEigenval_apply]
  push_cast; ring

/-! ### Eigenvalue Lower Bound, Discrete Poincaré, and $H_h^{-1}$ Bounds -/

private lemma four_mul_sq_symRep_le {N : ℕ} [NeZero N] (z : ZMod N) :
    4 * (symRep N z : ℝ) ^ 2 ≤
      (N : ℝ) ^ 2 * (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let x : ℝ := Real.pi * |(symRep N z : ℝ)| / N
  have hxpi : x ≤ Real.pi / 2 := by
    rw [show Real.pi / 2 = Real.pi * ((N : ℝ) / 2) / N by field_simp [hNpos.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_symRep_le z) Real.pi_pos.le) hNpos.le
  have hsin_sq : (2 / Real.pi * x) ^ 2 ≤ (Real.sin x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Real.mul_le_sin (by positivity) hxpi) 2
  have hsin_eq : (Real.sin x) ^ 2 = (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 := by
    rcases abs_cases (symRep N z : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · simp [x, h]
    · rw [show x = -(Real.pi * (symRep N z : ℝ) / N) from by simp [x, h]; ring,
        Real.sin_neg, neg_sq]
  have hlhs : 2 / Real.pi * x = 2 * |(symRep N z : ℝ)| / N := by
    simp only [x]; field_simp [Real.pi_pos.ne', hNpos.ne']
  rw [hlhs, hsin_eq] at hsin_sq
  have hmul := mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg (N : ℝ))
  have hsimp : (N : ℝ) ^ 2 * (2 * |(symRep N z : ℝ)| / N) ^ 2 = 4 * (symRep N z : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]; field_simp [hNpos.ne']; ring
  linarith

theorem sixteen_mul_sq_symRep_le_laplacianEigenval {N : ℕ} [NeZero N] (m : Fin 2 → ZMod N) :
    16 * ((symRep N (m 0) : ℝ) ^ 2 + (symRep N (m 1) : ℝ) ^ 2) ≤ laplacianEigenval N m := by
  have h0 := four_mul_sq_symRep_le (m 0)
  have h1 := four_mul_sq_symRep_le (m 1)
  rw [laplacianEigenval_apply]; linarith

private lemma sq_symRep_sum_ge_one {N : ℕ} [NeZero N] {m : Fin 2 → ZMod N} (hm : m ≠ 0) :
    (1 : ℝ) ≤ (symRep N (m 0) : ℝ) ^ 2 + (symRep N (m 1) : ℝ) ^ 2 := by
  have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hm (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hsq : ∀ {k : ℤ}, k ≠ 0 → 1 ≤ k ^ 2 := fun {k} hk ↦ by
    rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with h | h <;> nlinarith
  have hk : (1 : ℤ) ≤ (symRep N (m 0)) ^ 2 + (symRep N (m 1)) ^ 2 := by
    rcases hne with h0 | h1
    · linarith [hsq ((symRep_eq_zero_iff (m 0)).not.mpr h0), sq_nonneg (symRep N (m 1))]
    · linarith [hsq ((symRep_eq_zero_iff (m 1)).not.mpr h1), sq_nonneg (symRep N (m 0))]
  exact_mod_cast hk

lemma sixteen_le_laplacianEigenval_of_ne_zero {N : ℕ} [NeZero N] {m : Fin 2 → ZMod N}
    (hm : m ≠ 0) : 16 ≤ laplacianEigenval N m := by
  linarith [sixteen_mul_sq_symRep_le_laplacianEigenval m, sq_symRep_sum_ge_one hm]

lemma laplacianEigenval_pos_of_ne_zero {N : ℕ} [NeZero N] {m : Fin 2 → ZMod N}
    (hm : m ≠ 0) : 0 < laplacianEigenval N m :=
  lt_of_lt_of_le (by norm_num) (sixteen_le_laplacianEigenval_of_ne_zero hm)

lemma laplacianEigenval_le {N : ℕ} (m : Fin 2 → ZMod N) :
    laplacianEigenval N m ≤ 8 * (N : ℝ) ^ 2 := by
  rw [laplacianEigenval_apply]
  have h0 := Real.sin_sq_le_one (Real.pi * (symRep N (m 0) : ℝ) / N)
  have h1 := Real.sin_sq_le_one (Real.pi * (symRep N (m 1) : ℝ) / N)
  nlinarith [sq_nonneg (N : ℝ)]

theorem hMinusOneNorm_sq_eq_sum_norm_gridDFT {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    (hMinusOneNorm u) ^ 2 =
      ((N : ℝ) ^ 4)⁻¹ *
        ∑ m : Fin 2 → ZMod N,
          (if m = 0 then 0 else (laplacianEigenval N m)⁻¹) * ‖gridDFT u.1 m‖ ^ 2 := by
  let ψ := weightedInvElliptic (unitEdgeCoeff N) u
  have hpsi_dft (m : Fin 2 → ZMod N) (hm : m ≠ 0) :
      gridDFT ψ.1 m = (laplacianEigenval N m : ℂ)⁻¹ * gridDFT u.1 m := by
    have hd := congrFun (congrArg gridDFT (discreteLaplacian_weightedInvElliptic u)) m
    rw [gridDFT_discreteLaplacian, gridDFT_neg] at hd
    have hlam : (laplacianEigenval N m : ℂ) ≠ 0 := by
      exact_mod_cast (laplacianEigenval_pos_of_ne_zero hm).ne'
    have hd' : (laplacianEigenval N m : ℂ) * gridDFT ψ.1 m = gridDFT u.1 m := by
      simpa using congrArg Neg.neg hd
    calc gridDFT ψ.1 m = (laplacianEigenval N m : ℂ)⁻¹ *
          ((laplacianEigenval N m : ℂ) * gridDFT ψ.1 m) := by field_simp [hlam]
      _ = (laplacianEigenval N m : ℂ)⁻¹ * gridDFT u.1 m := by rw [hd']
  rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm, gradNorm_sq_eq_sum_norm_gridDFT]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp [laplacianEigenval_zero]
  · change laplacianEigenval N m * ‖gridDFT ψ.1 m‖ ^ 2 =
      (if m = 0 then 0 else (laplacianEigenval N m)⁻¹) * ‖gridDFT u.1 m‖ ^ 2
    rw [hpsi_dft m hm, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (laplacianEigenval_nonneg N m), mul_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    field_simp [(laplacianEigenval_pos_of_ne_zero hm).ne']

/-- Discrete Poincaré inequality on $\mathring{\mathcal{C}}_{\mathrm{per}}$:
$\|\phi\|_2 \le \frac{1}{4} \|\nabla_h \phi\|_2$. -/
theorem discretePoincare_l2_le_gradNorm {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    l2Norm u.1 ≤ (1 / 4 : ℝ) * gradNorm u.1 := by
  have hsq : 16 * (l2Norm u.1) ^ 2 ≤ (gradNorm u.1) ^ 2 := by
    rw [l2Norm_sq_eq_sum_norm_gridDFT, gradNorm_sq_eq_sum_norm_gridDFT,
      show 16 * (((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N, ‖gridDFT u.1 m‖ ^ 2) =
        ((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N, 16 * ‖gridDFT u.1 m‖ ^ 2 from by
        rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
    by_cases hm : m = 0
    · subst hm; simp [gridDFT_zero_mode_eq_zero_of_meanZero u]
    · exact mul_le_mul_of_nonneg_right (sixteen_le_laplacianEigenval_of_ne_zero hm) (sq_nonneg _)
  nlinarith [l2Norm_nonneg u.1, gradNorm_nonneg u.1]

/-- Discrete $H_h^{-1}$--$L^2$ spectral bound: $\|\phi\|_{-1,h} \le \frac{1}{4} \|\phi\|_2$. -/
theorem hMinusOneNorm_le_l2Norm {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    hMinusOneNorm u ≤ (1 / 4 : ℝ) * l2Norm u.1 := by
  have hsq : 16 * (hMinusOneNorm u) ^ 2 ≤ (l2Norm u.1) ^ 2 := by
    rw [hMinusOneNorm_sq_eq_sum_norm_gridDFT, l2Norm_sq_eq_sum_norm_gridDFT,
      show 16 * (((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N,
          (if m = 0 then 0 else (laplacianEigenval N m)⁻¹) * ‖gridDFT u.1 m‖ ^ 2) =
        ((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N,
          16 * ((if m = 0 then 0 else (laplacianEigenval N m)⁻¹) * ‖gridDFT u.1 m‖ ^ 2) from by
        rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), ← mul_assoc]
      have hcoeff : 16 * (laplacianEigenval N m)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one (laplacianEigenval_pos_of_ne_zero hm)).mpr
          (sixteen_le_laplacianEigenval_of_ne_zero hm)
      nlinarith [sq_nonneg ‖gridDFT u.1 m‖]
  nlinarith [hMinusOneNorm_nonneg u, l2Norm_nonneg u.1]

/-- Discrete $H_h^{-1}$--$H_h^1$ Poincaré bound:
$\|\phi\|_{-1,h} \le \frac{1}{16} \|\nabla_h \phi\|_2$. -/
theorem hMinusOneNorm_le_gradNorm {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    hMinusOneNorm u ≤ (1 / 16 : ℝ) * gradNorm u.1 := by
  calc hMinusOneNorm u ≤ (1 / 4 : ℝ) * l2Norm u.1 := hMinusOneNorm_le_l2Norm u
    _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) * gradNorm u.1) :=
        mul_le_mul_of_nonneg_left (discretePoincare_l2_le_gradNorm u) (by norm_num)
    _ = (1 / 16 : ℝ) * gradNorm u.1 := by ring

/-- Discrete inverse bound for the gradient:
$\|\nabla_h f\|_2 \le 2\sqrt{2}\, h^{-1} \|f\|_2$. -/
theorem gradNorm_le_inv_meshSize_mul_l2Norm {N : ℕ} [NeZero N] (f : GridFun N) :
    gradNorm f ≤ 2 * Real.sqrt 2 * (meshSize N)⁻¹ * l2Norm f := by
  have hsq : (gradNorm f) ^ 2 ≤ (2 * Real.sqrt 2 * (meshSize N)⁻¹ * l2Norm f) ^ 2 := by
    rw [gradNorm_sq_eq_sum_norm_gridDFT, inv_meshSize_eq]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrhs : (2 * Real.sqrt 2 * (N : ℝ) * l2Norm f) ^ 2 =
        8 * (N : ℝ) ^ 2 * (l2Norm f) ^ 2 := by
      calc (2 * Real.sqrt 2 * (N : ℝ) * l2Norm f) ^ 2
          = 4 * (Real.sqrt 2) ^ 2 * (N : ℝ) ^ 2 * (l2Norm f) ^ 2 := by ring
        _ = 8 * (N : ℝ) ^ 2 * (l2Norm f) ^ 2 := by rw [h2]; ring
    rw [hrhs, l2Norm_sq_eq_sum_norm_gridDFT,
      show 8 * (N : ℝ) ^ 2 * (((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N, ‖gridDFT f m‖ ^ 2) =
        ((N : ℝ) ^ 4)⁻¹ * ∑ m : Fin 2 → ZMod N, (8 * (N : ℝ) ^ 2) * ‖gridDFT f m‖ ^ 2 from by
        rw [← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (laplacianEigenval_le m) (sq_nonneg _)) (by positivity)
  have hr : 0 ≤ 2 * Real.sqrt 2 * (meshSize N)⁻¹ * l2Norm f := by
    have := meshSize_pos N; have := l2Norm_nonneg f; positivity
  nlinarith [gradNorm_nonneg f]

/-- Discrete inverse $L^2$--$H_h^{-1}$ bound:
$\|\phi\|_2 \le 2\sqrt{2}\, h^{-1} \|\phi\|_{-1,h}$. -/
theorem discreteInv_l2_le {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    l2Norm u.1 ≤ 2 * Real.sqrt 2 * (meshSize N)⁻¹ * hMinusOneNorm u := by
  have hl2_nn : 0 ≤ l2Norm u.1 := l2Norm_nonneg u.1
  have hh1_nn : 0 ≤ hMinusOneNorm u := hMinusOneNorm_nonneg u
  have hinv_nn : 0 ≤ (meshSize N)⁻¹ := inv_nonneg.mpr (meshSize_pos N).le
  have hsq : (l2Norm u.1) ^ 2 ≤
      (2 * Real.sqrt 2 * (meshSize N)⁻¹ * hMinusOneNorm u) * l2Norm u.1 := by
    calc (l2Norm u.1) ^ 2
        ≤ (Real.sqrt (hMinusOneNorm u) * Real.sqrt (gradNorm u.1)) ^ 2 :=
            pow_le_pow_left₀ hl2_nn (l2Norm_le_sqrt_hMinusOne_mul_grad u) 2
      _ = hMinusOneNorm u * gradNorm u.1 := by
            rw [mul_pow, Real.sq_sqrt hh1_nn, Real.sq_sqrt (gradNorm_nonneg u.1)]
      _ ≤ hMinusOneNorm u * (2 * Real.sqrt 2 * (meshSize N)⁻¹ * l2Norm u.1) :=
            mul_le_mul_of_nonneg_left (gradNorm_le_inv_meshSize_mul_l2Norm u.1) hh1_nn
      _ = (2 * Real.sqrt 2 * (meshSize N)⁻¹ * hMinusOneNorm u) * l2Norm u.1 := by ring
  by_cases hl2_0 : l2Norm u.1 = 0
  · rw [hl2_0]; positivity
  · have hl2_pos : 0 < l2Norm u.1 := lt_of_le_of_ne hl2_nn (Ne.symm hl2_0); nlinarith

/-! ### Discrete Inverse Inequality Equation (2.17) -/

/-- Explicit inverse-inequality constant $C_{\mathrm{Inv}}(\delta_0) =
\sqrt{\frac{1}{2}(1 + \frac{1}{2\delta_0})}$. -/
def invConst (δ₀ : ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * (1 + 1 / (2 * δ₀)))

lemma invConst_def (δ₀ : ℝ) :
    invConst δ₀ = Real.sqrt ((1 / 2 : ℝ) * (1 + 1 / (2 * δ₀))) := by
  unfold invConst; rfl

lemma invConst_pos {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : 0 < invConst δ₀ := by
  rw [invConst_def]; exact Real.sqrt_pos.mpr (by positivity)

private def shellCover (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ioc (-(r : ℤ)) r).image (fun b ↦ ((r : ℤ), b)) ∪
    (Finset.Ico (-(r : ℤ)) r).image (fun b ↦ (-(r : ℤ), b)) ∪
    (Finset.Ico (-(r : ℤ)) r).image (fun a ↦ (a, (r : ℤ))) ∪
    (Finset.Ioc (-(r : ℤ)) r).image (fun a ↦ (a, -(r : ℤ)))

private lemma shellCover_card_le (r : ℕ) : (shellCover r).card ≤ 8 * r := by
  have hioc : (Finset.Ioc (-(r : ℤ)) r).card = 2 * r := by rw [Int.card_Ioc]; omega
  have hico : (Finset.Ico (-(r : ℤ)) r).card = 2 * r := by rw [Int.card_Ico]; omega
  unfold shellCover
  refine ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans hioc.le) (Finset.card_image_le.trans hico.le)))
      (Finset.card_image_le.trans hico.le))) (Finset.card_image_le.trans hioc.le))).trans ?_
  omega

private lemma mem_shellCover_of_max {a b : ℤ} {r : ℕ} (hr : 1 ≤ r)
    (hmax : max a.natAbs b.natAbs = r) : (a, b) ∈ shellCover r := by
  have hbnd : -(r : ℤ) ≤ a ∧ a ≤ r ∧ -(r : ℤ) ≤ b ∧ b ≤ r := by omega
  have hcase : a = r ∨ a = -(r : ℤ) ∨ b = r ∨ b = -(r : ℤ) := by omega
  unfold shellCover
  rcases hcase with rfl | rfl | rfl | rfl
  · by_cases hb : b = -(r : ℤ)
    · subst hb; exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(r : ℤ), Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b, Finset.mem_Ioc.mpr ⟨by omega, hbnd.2.2.2⟩, rfl⟩)))
  · by_cases hb : b = (r : ℤ)
    · subst hb; exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨-(r : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, Finset.mem_Ico.mpr ⟨hbnd.2.2.1, by omega⟩, rfl⟩)))
  · by_cases ha : a = (r : ℤ)
    · subst ha; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(r : ℤ), Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, rfl⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, Finset.mem_Ico.mpr ⟨hbnd.1, by omega⟩, rfl⟩))
  · by_cases ha : a = -(r : ℤ)
    · subst ha; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨-(r : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, Finset.mem_Ioc.mpr ⟨by omega, hbnd.2.1⟩, rfl⟩)

private lemma r_sq_le_of_mem_shellCover {r : ℕ} {ab : ℤ × ℤ} (hab : ab ∈ shellCover r) :
    (r : ℝ) ^ 2 ≤ (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 := by
  have hz : (r : ℤ) ^ 2 ≤ ab.1 ^ 2 + ab.2 ^ 2 := by
    unfold shellCover at hab
    simp only [Finset.mem_union, Finset.mem_image] at hab
    rcases hab with ((⟨x, _, hx⟩ | ⟨x, _, hx⟩) | ⟨x, _, hx⟩) | ⟨x, _, hx⟩ <;>
      rw [← hx] <;> dsimp <;> nlinarith [sq_nonneg x]
  exact_mod_cast hz

lemma sum_inv_laplacianEigenval_le {N : ℕ} [NeZero N] :
    ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod N), (laplacianEigenval N m)⁻¹ ≤
      (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := by
  let S : Finset (Fin 2 → ZMod N) := Finset.univ.erase 0
  let φ : (Fin 2 → ZMod N) → ℤ × ℤ := fun m ↦ (symRep N (m 0), symRep N (m 1))
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    have h0 := congrArg (fun k : ℤ ↦ (k : ZMod N)) (Prod.ext_iff.mp h).1
    have h1 := congrArg (fun k : ℤ ↦ (k : ZMod N)) (Prod.ext_iff.mp h).2
    rw [zmodCast_symRep, zmodCast_symRep] at h0 h1
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hsub : S.image φ ⊆ (Finset.Icc 1 N).biUnion shellCover := by
    intro ab hab; rcases Finset.mem_image.mp hab with ⟨m, hm, rfl⟩
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hm0 (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    let r : ℕ := max (symRep N (m 0)).natAbs (symRep N (m 1)).natAbs
    have hr1 : 1 ≤ r := by
      rcases hne with h0 | h1
      · have hs0 := (symRep_eq_zero_iff (m 0)).not.mpr h0; omega
      · have hs1 := (symRep_eq_zero_iff (m 1)).not.mpr h1; omega
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1,
      max_le (symRep_natAbs_le (m 0)) (symRep_natAbs_le (m 1))⟩, mem_shellCover_of_max hr1 rfl⟩
  let g : ℤ × ℤ → ℝ := fun ab ↦ (16 * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))⁻¹
  have hg_nn : ∀ ab : ℤ × ℤ, 0 ≤ g ab := fun ab ↦ by dsimp [g]; positivity
  have hstep1 : ∑ m ∈ S, (laplacianEigenval N m)⁻¹ ≤ ∑ m ∈ S, g (φ m) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hpos : 0 < 16 * ((symRep N (m 0) : ℝ) ^ 2 + (symRep N (m 1) : ℝ) ^ 2) := by
      linarith [sq_symRep_sum_ge_one (Finset.mem_erase.mp hm).1]
    exact inv_anti₀ hpos (sixteen_mul_sq_symRep_le_laplacianEigenval m)
  have hstep2 : ∑ m ∈ S, g (φ m) = ∑ ab ∈ S.image φ, g ab :=
    (Finset.sum_image fun x _ y _ hxy ↦ hφ_inj hxy).symm
  have hstep3 : ∑ ab ∈ S.image φ, g ab ≤ ∑ ab ∈ (Finset.Icc 1 N).biUnion shellCover, g ab :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ab _ _ ↦ hg_nn ab
  have hstep4 : ∑ ab ∈ (Finset.Icc 1 N).biUnion shellCover, g ab ≤
      ∑ r ∈ Finset.Icc 1 N, ∑ ab ∈ shellCover r, g ab := by
    induction Finset.Icc 1 N using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have hun :=
        Finset.sum_union_inter (s₁ := shellCover a) (s₂ := s.biUnion shellCover) (f := g)
      have hinter : 0 ≤ ∑ ab ∈ shellCover a ∩ s.biUnion shellCover, g ab :=
        Finset.sum_nonneg fun ab _ ↦ hg_nn ab
      linarith
  have hstep5 : ∑ r ∈ Finset.Icc 1 N, ∑ ab ∈ shellCover r, g ab ≤
      ∑ r ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (r : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
    have hterm : ∑ ab ∈ shellCover r, g ab ≤ ∑ _ab ∈ shellCover r, (16 * (r : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum fun ab hab ↦ inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left (r_sq_le_of_mem_shellCover hab) (by norm_num))
    rw [Finset.sum_const, nsmul_eq_mul] at hterm
    have hcard : ((shellCover r).card : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast shellCover_card_le r
    have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (16 * (r : ℝ) ^ 2)⁻¹)
    have heq : (8 * (r : ℝ)) * (16 * (r : ℝ) ^ 2)⁻¹ = (1 / 2 : ℝ) * (r : ℝ)⁻¹ := by
      field_simp [hrpos.ne']; norm_num
    linarith
  rw [← Finset.mul_sum] at hstep5
  exact hstep1.trans (hstep2.le.trans (hstep3.trans (hstep4.trans hstep5)))

private lemma harmonic_sum_le_one_add_log :
    ∀ {N : ℕ}, 1 ≤ N → ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ ≤ 1 + Real.log N
  | 0, h0 => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := harmonic_sum_le_one_add_log (N := n + 1) (by omega)
    have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn2_pos)
    rw [Real.log_div hn1_pos.ne' hn2_pos.ne'] at hlog
    have hdiff : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -(((n + 2 : ℕ) : ℝ)⁻¹) := by
      push_cast; field_simp [hn2_pos.ne']; ring
    rw [hdiff] at hlog; linarith

private lemma log_natCast_le_rpow {N : ℕ} [NeZero N] {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    Real.log N ≤ (2 * δ₀)⁻¹ * (N : ℝ) ^ (2 * δ₀) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (2 * δ₀))
  rw [Real.log_rpow hNpos (2 * δ₀)] at hlog
  have h2d : 0 < 2 * δ₀ := by positivity
  calc Real.log N = (2 * δ₀)⁻¹ * ((2 * δ₀) * Real.log N) := by field_simp [h2d.ne']
    _ ≤ (2 * δ₀)⁻¹ * (N : ℝ) ^ (2 * δ₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h2d.le)

/-- Discrete inverse inequality (Equation (2.17)): for any `δ₀ > 0` and any
`u ∈ MeanZeroGrid N`, $\|u\|_\infty \le C_{\mathrm{Inv}}(\delta_0) h^{-\delta_0}
\|\nabla_h u\|_2$. -/
theorem linfNorm_le_inv_gradNorm {N : ℕ} [NeZero N] {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (u : MeanZeroGrid N) :
    linfNorm u.1 ≤ invConst δ₀ * gradNorm u.1 / (meshSize N) ^ δ₀ := by
  rw [linfNorm_le_iff]; intro p
  let x : Fin 2 → ZMod N := fun i ↦ match i with | 0 => p.1 | 1 => p.2
  have hinv := congrFun (ZMod.piVarIDFT_piVarDFT (fun _ : Fin 2 ↦ N) (gridToPiFun u.1)) x
  let S : Finset (Fin 2 → ZMod N) := Finset.univ.erase 0
  have hval : (u.1 p : ℂ) = ((N : ℂ) ^ 2)⁻¹ *
      ∑ m ∈ S, gridDFT u.1 m * ZMod.piVarAddChar (fun _ : Fin 2 ↦ N) x m := by
    have hpx : gridToPiFun u.1 x = (u.1 p : ℂ) := by simp [gridToPiFun_apply, x]
    rw [← hpx, ← hinv, ZMod.piVarIDFT_apply_sum,
      show (∏ _i : Fin 2, (N : ℂ)) = (N : ℂ) ^ 2 from by simp [sq]]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 2 → ZMod N)),
      ← gridDFT_apply, gridDFT_zero_mode_eq_zero_of_meanZero u, zero_mul, zero_add]; rfl
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hnorm : |u.1 p| ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ S, ‖gridDFT u.1 m‖ := by
    rw [show |u.1 p| = ‖(u.1 p : ℂ)‖ by simp, hval, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sum_le S _).trans_eq (Finset.sum_congr rfl fun m _ ↦ by
      rw [norm_mul, ZMod.norm_piVarAddChar, mul_one])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun m ↦ (Real.sqrt (laplacianEigenval N m))⁻¹)
    (fun m ↦ Real.sqrt (laplacianEigenval N m) * ‖gridDFT u.1 m‖)
  rw [show ∑ m ∈ S, (Real.sqrt (laplacianEigenval N m))⁻¹ *
        (Real.sqrt (laplacianEigenval N m) * ‖gridDFT u.1 m‖) =
      ∑ m ∈ S, ‖gridDFT u.1 m‖ from Finset.sum_congr rfl fun m hm ↦ by
        have hsqrt : Real.sqrt (laplacianEigenval N m) ≠ 0 :=
          (Real.sqrt_pos.mpr (laplacianEigenval_pos_of_ne_zero (Finset.mem_erase.mp hm).1)).ne'
        field_simp [hsqrt],
    show ∑ m ∈ S, ((Real.sqrt (laplacianEigenval N m))⁻¹) ^ 2 =
      ∑ m ∈ S, (laplacianEigenval N m)⁻¹ from Finset.sum_congr rfl fun m _ ↦ by
        rw [inv_pow, Real.sq_sqrt (laplacianEigenval_nonneg N m)]] at hcs
  have hsum_grad : ∑ m ∈ S, (Real.sqrt (laplacianEigenval N m) * ‖gridDFT u.1 m‖) ^ 2 ≤
      (N : ℝ) ^ 4 * (gradNorm u.1) ^ 2 := by
    have hle : ∑ m ∈ S, (Real.sqrt (laplacianEigenval N m) * ‖gridDFT u.1 m‖) ^ 2 ≤
        ∑ m : Fin 2 → ZMod N, laplacianEigenval N m * ‖gridDFT u.1 m‖ ^ 2 :=
      (Finset.sum_congr rfl fun m _ ↦ by
        rw [mul_pow, Real.sq_sqrt (laplacianEigenval_nonneg N m)]).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun m _ _ ↦
          mul_nonneg (laplacianEigenval_nonneg N m) (sq_nonneg _))
    rw [gradNorm_sq_eq_sum_norm_gridDFT]
    have heq : (N : ℝ) ^ 4 * (((N : ℝ) ^ 4)⁻¹ *
          ∑ m : Fin 2 → ZMod N, laplacianEigenval N m * ‖gridDFT u.1 m‖ ^ 2) =
        ∑ m : Fin 2 → ZMod N, laplacianEigenval N m * ‖gridDFT u.1 m‖ ^ 2 := by
      field_simp [hNpos.ne']
    linarith
  have hpt_sq : |u.1 p| ^ 2 ≤ (∑ m ∈ S, (laplacianEigenval N m)⁻¹) * (gradNorm u.1) ^ 2 := by
    have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hsum_grad
      (Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (laplacianEigenval_nonneg N m)))
    calc |u.1 p| ^ 2 ≤ (((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ S, ‖gridDFT u.1 m‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      _ = ((N : ℝ) ^ 4)⁻¹ * (∑ m ∈ S, ‖gridDFT u.1 m‖) ^ 2 := by ring
      _ ≤ ((N : ℝ) ^ 4)⁻¹ *
            ((∑ m ∈ S, (laplacianEigenval N m)⁻¹) * ((N : ℝ) ^ 4 * (gradNorm u.1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs' (by positivity)
      _ = (∑ m ∈ S, (laplacianEigenval N m)⁻¹) * (gradNorm u.1) ^ 2 := by
          field_simp [hNpos.ne']
  have h1_le_rpow : 1 ≤ (N : ℝ) ^ (2 * δ₀) :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)) (by positivity)
  have hsum_bound : ∑ m ∈ S, (laplacianEigenval N m)⁻¹ ≤
      (invConst δ₀) ^ 2 * (N : ℝ) ^ (2 * δ₀) := by
    have h1 := sum_inv_laplacianEigenval_le (N := N)
    have h2 := harmonic_sum_le_one_add_log (Nat.succ_le_of_lt (NeZero.pos N))
    have h3 := log_natCast_le_rpow (N := N) hδ₀
    rw [show (invConst δ₀) ^ 2 = (1 / 2 : ℝ) * (1 + 1 / (2 * δ₀)) from by
      rw [invConst_def]; exact Real.sq_sqrt (by positivity)]
    calc ∑ m ∈ S, (laplacianEigenval N m)⁻¹
        ≤ (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := h1
      _ ≤ (1 / 2 : ℝ) * (1 + Real.log N) := by linarith
      _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (2 * δ₀) + (2 * δ₀)⁻¹ * (N : ℝ) ^ (2 * δ₀)) := by linarith
      _ = (1 / 2 : ℝ) * (1 + 1 / (2 * δ₀)) * (N : ℝ) ^ (2 * δ₀) := by ring
  have hrhs_sq : (invConst δ₀ * gradNorm u.1 / (meshSize N) ^ δ₀) ^ 2 =
      ((invConst δ₀) ^ 2 * (N : ℝ) ^ (2 * δ₀)) * (gradNorm u.1) ^ 2 := by
    rw [meshSize_eq, Real.inv_rpow hNpos.le, div_inv_eq_mul]
    have hrpow2 : ((N : ℝ) ^ δ₀) ^ 2 = (N : ℝ) ^ (2 * δ₀) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hNpos.le]; congr 1; ring
    calc (invConst δ₀ * gradNorm u.1 * (N : ℝ) ^ δ₀) ^ 2
        = (invConst δ₀) ^ 2 * ((N : ℝ) ^ δ₀) ^ 2 * (gradNorm u.1) ^ 2 := by ring
      _ = ((invConst δ₀) ^ 2 * (N : ℝ) ^ (2 * δ₀)) * (gradNorm u.1) ^ 2 := by rw [hrpow2]
  have hfinal_sq : |u.1 p| ^ 2 ≤ (invConst δ₀ * gradNorm u.1 / (meshSize N) ^ δ₀) ^ 2 :=
    hrhs_sq ▸ hpt_sq.trans (mul_le_mul_of_nonneg_right hsum_bound (sq_nonneg _))
  have hrhs_nn : 0 ≤ invConst δ₀ * gradNorm u.1 / (meshSize N) ^ δ₀ := by
    have := (invConst_pos hδ₀).le; have := gradNorm_nonneg u.1
    have := Real.rpow_pos_of_pos (meshSize_pos N) δ₀; positivity
  nlinarith [abs_nonneg (u.1 p)]

/-- Existential form of the discrete inverse inequality (Equation (2.17)) with an
$N$-independent constant $C(\delta_0) > 0$. -/
theorem exists_invConst {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (u : MeanZeroGrid N),
      linfNorm u.1 ≤ C * gradNorm u.1 / (meshSize N) ^ δ₀ :=
  ⟨invConst δ₀, invConst_pos hδ₀, fun _ _ u ↦ linfNorm_le_inv_gradNorm hδ₀ u⟩

end Papers.arxiv_2401_16316
