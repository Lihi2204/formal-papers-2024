module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Papers.arxiv_2407_08385.Defs

/-!
# Hermitian-Chebyshev Upper Bound for Decomposed Complex Span Programs

This module defines `DecompSpanProgram` (a complex span program `B(x) = B₁(x) + B₂(x)` whose
second piece vanishes on the target row and whose pieces each have uniform operator norm `≤ M`)
and proves the self-contained Hermitian-Chebyshev upper bound
`adeg_{1/3}(f) ≤ 4 * ⌈24 * M * max W₁ W₀⌉₊` unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Function Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal Matrix ComplexOrder

/-! ### Part 3: Hermitian-Chebyshev upper bound for complex span programs -/

/-- Monotonicity and quadratic growth of Chebyshev polynomials `T ℝ m` on `[1, ∞)`:
for `1 ≤ x ≤ y`, `1 ≤ T_m(x) ≤ T_m(y)` and `1 + m^2 * (x - 1) ≤ T_m(x)`. -/
private theorem chebyshev_T_ge_one_add_sq_and_mono (m : ℕ) :
    ∀ {x y : ℝ}, 1 ≤ x → x ≤ y →
      1 ≤ (Polynomial.Chebyshev.T ℝ m).eval x ∧
      (Polynomial.Chebyshev.T ℝ m).eval x ≤ (Polynomial.Chebyshev.T ℝ m).eval y ∧
      (Polynomial.Chebyshev.T ℝ (m + 1)).eval x - (Polynomial.Chebyshev.T ℝ m).eval x ≥
        (2 * (m : ℝ) + 1) * (x - 1) ∧
      (Polynomial.Chebyshev.T ℝ (m + 1)).eval x - (Polynomial.Chebyshev.T ℝ m).eval x ≤
        (Polynomial.Chebyshev.T ℝ (m + 1)).eval y - (Polynomial.Chebyshev.T ℝ m).eval y ∧
      1 + (m : ℝ) ^ 2 * (x - 1) ≤ (Polynomial.Chebyshev.T ℝ m).eval x := by
  induction m with
  | zero =>
    intro x y hx hxy
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
      zero_add, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩ <;> linarith
  | succ m ih =>
    intro x y hx hxy
    have hprev := ih hx hxy
    have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
    have hm2 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
    have hrec_x : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) + 1)).eval x =
        2 * x * (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval x -
          (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := by
      rw [hm2]; simp [Polynomial.Chebyshev.T_add_two]
    have hrec_y : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) + 1)).eval y =
        2 * y * (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval y -
          (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y := by
      rw [hm2]; simp [Polynomial.Chebyshev.T_add_two]
    have h1 : 1 ≤ (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval x := by
      nlinarith [hprev.1, hprev.2.2.1]
    have h2 : (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval x ≤
        (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval y := by
      linarith [hprev.2.1, hprev.2.2.2.1]
    have hdiff_x : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) + 1)).eval x -
        (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval x =
        2 * (x - 1) * (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval x +
          ((Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval x -
            (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x) := by linarith [hrec_x]
    have hdiff_y : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) + 1)).eval y -
        (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval y =
        2 * (y - 1) * (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval y +
          ((Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval y -
            (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y) := by linarith [hrec_y]
    rw [hm1]
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · rw [← hm1] at hdiff_x ⊢; rw [hdiff_x]; push_cast; nlinarith [hprev.2.2.1]
    · rw [← hm1] at hdiff_x hdiff_y ⊢; rw [hdiff_x, hdiff_y, hm1]; nlinarith [h1, h2, hprev.2.2.2.1]
    · push_cast; nlinarith [hprev.2.2.1, hprev.2.2.2.2]

/-- Explicit real polynomial `q` of degree `≤ 2 * m` with `q(0) = 1`, `|q(t)| ≤ 1` on `[-1, 1]`,
and `|q(t)| ≤ 1 / 4` for `δ ≤ |t| ≤ 1`, whenever `0 < δ ≤ 1 / 2` and `m ≥ ⌈2 / δ⌉₊`. -/
private theorem exists_chebyshev_kernel_filter {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (m : ℕ) (hm : 2 / δ ≤ (m : ℝ)) :
    ∃ q : Polynomial ℝ,
      q.natDegree ≤ 2 * m ∧
      q.eval 0 = 1 ∧
      (∀ t : ℝ, |t| ≤ 1 → |q.eval t| ≤ 1) ∧
      (∀ t : ℝ, δ ≤ |t| → |t| ≤ 1 → |q.eval t| ≤ 1 / 4) := by
  set d0 : ℝ := 1 - δ ^ 2
  have hd0_pos : 0 < d0 := by dsimp only [d0]; nlinarith
  set z₀ : ℝ := (1 + δ ^ 2) / d0
  have hz₀_ge : 1 + 2 * δ ^ 2 ≤ z₀ := by
    dsimp only [z₀, d0]
    rw [le_div_iff₀ hd0_pos]
    nlinarith [pow_nonneg hδ0.le 4]
  have hz₀_gt1 : 1 ≤ z₀ := by nlinarith
  have hT_z0 := chebyshev_T_ge_one_add_sq_and_mono m hz₀_gt1 le_rfl
  set c_norm : ℝ := (Polynomial.Chebyshev.T ℝ m).eval z₀
  have hc_ge : 9 ≤ c_norm := by
    have h1 := hT_z0.2.2.2.2
    have h2 : (m : ℝ) ^ 2 * (z₀ - 1) ≥ 8 := by
      have hm2 : 4 / δ ^ 2 ≤ (m : ℝ) ^ 2 := by
        have hpos : 0 ≤ 2 / δ := by positivity
        have := pow_le_pow_left₀ hpos hm 2
        rw [div_pow] at this
        norm_num at this
        exact this
      have hmul : 4 / δ ^ 2 * (2 * δ ^ 2) = 8 := by field_simp [hδ0.ne']; ring
      have hz' : 2 * δ ^ 2 ≤ z₀ - 1 := by linarith
      nlinarith [mul_le_mul hm2 hz' (by positivity) (by positivity)]
    linarith
  have hc_pos : 0 < c_norm := by linarith
  -- `s(t) = (1 + δ^2 - 2 t^2) / (1 - δ^2)`.
  let s : Polynomial ℝ := Polynomial.C (d0⁻¹) * (Polynomial.C (1 + δ ^ 2) - 2 * Polynomial.X ^ 2)
  let q : Polynomial ℝ := Polynomial.C c_norm⁻¹ * (Polynomial.Chebyshev.T ℝ m).comp s
  have hs_eval (t : ℝ) : s.eval t = (1 + δ ^ 2 - 2 * t ^ 2) / d0 := by
    simp only [s, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, div_eq_inv_mul]
  have hs_deg : s.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    have : (2 * Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    exact this
  have hT_deg : (Polynomial.Chebyshev.T ℝ m).natDegree ≤ m := by
    have h := Polynomial.Chebyshev.natDegree_T ℝ m
    omega
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
    calc (Polynomial.Chebyshev.T ℝ m).natDegree * s.natDegree ≤ m * 2 :=
          Nat.mul_le_mul hT_deg hs_deg
      _ = 2 * m := mul_comm m 2
  · simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hs_eval]
    have h0 : (1 + δ ^ 2 - 2 * (0 : ℝ) ^ 2) / d0 = z₀ := by simp [z₀]
    rw [h0]
    exact inv_mul_cancel₀ hc_pos.ne'
  · intro t ht
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hs_eval]
    rw [abs_mul, abs_inv, abs_of_pos hc_pos, inv_mul_le_iff₀ hc_pos, mul_one]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.1 ht]
    by_cases hbig : δ ≤ |t|
    · have htsq : δ ^ 2 ≤ t ^ 2 := by
        have := pow_le_pow_left₀ hδ0.le hbig 2
        simpa [sq_abs] using this
      have hs_ge : -1 ≤ (1 + δ ^ 2 - 2 * t ^ 2) / d0 := by
        rw [le_div_iff₀ hd0_pos]; dsimp only [d0]; nlinarith
      have hs_le : (1 + δ ^ 2 - 2 * t ^ 2) / d0 ≤ 1 := by
        rw [div_le_iff₀ hd0_pos]; dsimp only [d0]; nlinarith
      have hbd : |(Polynomial.Chebyshev.T ℝ m).eval ((1 + δ ^ 2 - 2 * t ^ 2) / d0)| ≤ 1 := by
        rw [← Real.cos_arccos hs_ge hs_le, Polynomial.Chebyshev.T_real_cos]
        exact Real.abs_cos_le_one _
      linarith
    · push Not at hbig
      have htsq : t ^ 2 ≤ δ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg t) hbig.le 2
        simpa [sq_abs] using this
      have hs_ge1 : 1 ≤ (1 + δ ^ 2 - 2 * t ^ 2) / d0 := by
        rw [le_div_iff₀ hd0_pos]; dsimp only [d0]; nlinarith
      have hs_lez : (1 + δ ^ 2 - 2 * t ^ 2) / d0 ≤ z₀ := by
        dsimp only [z₀]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg t]) hd0_pos.le
      have hmono := chebyshev_T_ge_one_add_sq_and_mono m hs_ge1 hs_lez
      rw [abs_of_nonneg (by linarith [hmono.1])]
      exact hmono.2.1
  · intro t hδt ht
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hs_eval]
    rw [abs_mul, abs_inv, abs_of_pos hc_pos, inv_mul_le_iff₀ hc_pos]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.1 ht]
    have htsq : δ ^ 2 ≤ t ^ 2 := by
      have := pow_le_pow_left₀ hδ0.le hδt 2
      simpa [sq_abs] using this
    have hs_ge : -1 ≤ (1 + δ ^ 2 - 2 * t ^ 2) / d0 := by
      rw [le_div_iff₀ hd0_pos]; dsimp only [d0]; nlinarith
    have hs_le : (1 + δ ^ 2 - 2 * t ^ 2) / d0 ≤ 1 := by
      rw [div_le_iff₀ hd0_pos]; dsimp only [d0]; nlinarith
    have hbd : |(Polynomial.Chebyshev.T ℝ m).eval ((1 + δ ^ 2 - 2 * t ^ 2) / d0)| ≤ 1 := by
      rw [← Real.cos_arccos hs_ge hs_le, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    linarith

/-- Evaluate a real polynomial `q` on a complex square matrix `A`. -/
private noncomputable def evalRealPolyMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Polynomial ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ range (q.natDegree + 1), (q.coeff k : ℂ) • A ^ k

/-- Entries of powers of a degree-1 matrix lie in `lowDegree ℝ (Fin n) k`. -/
private theorem mat_pow_mem_lowDegree {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : BitString n → Matrix ι ι ℂ)
    (hre : ∀ i j, (fun x => (M x i j).re) ∈ lowDegree ℝ (Fin n) 1)
    (him : ∀ i j, (fun x => (M x i j).im) ∈ lowDegree ℝ (Fin n) 1) :
    ∀ (k : ℕ) (i j : ι),
      (fun x => ((M x ^ k) i j).re) ∈ lowDegree ℝ (Fin n) k ∧
      (fun x => ((M x ^ k) i j).im) ∈ lowDegree ℝ (Fin n) k := by
  intro k
  induction k with
  | zero =>
    intro i j
    have heq (x : BitString n) : ((M x ^ 0) i j) = if i = j then 1 else 0 := by
      simp [Matrix.one_apply]
    constructor
    · have : (fun x => ((M x ^ 0) i j).re) = fun _ => if i = j then (1 : ℝ) else 0 := by
        funext x; rw [heq]; split_ifs <;> simp
      rw [this]; exact const_mem_lowDegree 0 _
    · have : (fun x => ((M x ^ 0) i j).im) = fun _ => (0 : ℝ) := by
        funext x; rw [heq]; split_ifs <;> simp
      rw [this]; exact const_mem_lowDegree 0 _
  | succ k ih =>
    intro i j
    have hmul (x : BitString n) : (M x ^ (k + 1)) i j =
        ∑ l : ι, (M x ^ k) i l * M x l j := by
      rw [pow_succ, Matrix.mul_apply]
    constructor
    · have hrew : (fun x => ((M x ^ (k + 1)) i j).re) =
          ∑ l : ι, ((fun x => ((M x ^ k) i l).re) * (fun x => (M x l j).re) -
            (fun x => ((M x ^ k) i l).im) * (fun x => (M x l j).im)) := by
        funext x; rw [hmul x, Complex.re_sum]
        simp only [Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, Complex.mul_re]
      rw [hrew]
      refine sum_mem_lowDegree _ fun l _ => Submodule.sub_mem _
        (mul_mem_lowDegree (ih i l).1 (hre l j)) (mul_mem_lowDegree (ih i l).2 (him l j))
    · have hrew : (fun x => ((M x ^ (k + 1)) i j).im) =
          ∑ l : ι, ((fun x => ((M x ^ k) i l).re) * (fun x => (M x l j).im) +
            (fun x => ((M x ^ k) i l).im) * (fun x => (M x l j).re)) := by
        funext x; rw [hmul x, Complex.im_sum]
        simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Complex.mul_im]
      rw [hrew]
      refine sum_mem_lowDegree _ fun l _ => Submodule.add_mem _
        (mul_mem_lowDegree (ih i l).1 (him l j)) (mul_mem_lowDegree (ih i l).2 (hre l j))

/-- Spectral action of `evalRealPolyMat q A` on an eigenvector of a Hermitian matrix `A`. -/
private theorem evalRealPolyMat_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : Polynomial ℝ) (a : ι) :
    evalRealPolyMat q A *ᵥ ⇑(hA.eigenvectorBasis a) =
      ((q.eval (hA.eigenvalues a) : ℝ) : ℂ) • ⇑(hA.eigenvectorBasis a) := by
  have hpow (k : ℕ) : A ^ k *ᵥ ⇑(hA.eigenvectorBasis a) =
      ((hA.eigenvalues a : ℂ) ^ k) • ⇑(hA.eigenvectorBasis a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis]
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, pow_succ']
      ring
  dsimp only [evalRealPolyMat]
  rw [Matrix.sum_mulVec]
  have hterm (k : ℕ) : ((q.coeff k : ℂ) • A ^ k) *ᵥ ⇑(hA.eigenvectorBasis a) =
      ((q.coeff k : ℂ) * (hA.eigenvalues a : ℂ) ^ k) • ⇑(hA.eigenvectorBasis a) := by
    rw [Matrix.smul_mulVec, hpow k, smul_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  rw [Polynomial.eval_eq_sum_range]
  push_cast; rfl

/-- Adjoint operator norm equals forward operator norm on finite-dimensional `ℂ` spaces. -/
theorem conjTranspose_opNorm_le {R C : Type*} [Fintype R] [Fintype C]
    (B : Matrix R C ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ v : C → ℂ, ∑ i : R, ‖(B *ᵥ v) i‖ ^ 2 ≤ M ^ 2 * ∑ j : C, ‖v j‖ ^ 2) :
    ∀ w : R → ℂ, ∑ j : C, ‖(Bᴴ *ᵥ w) j‖ ^ 2 ≤ M ^ 2 * ∑ i : R, ‖w i‖ ^ 2 := by
  intro w
  set v : C → ℂ := Bᴴ *ᵥ w
  have hv_sq : ∑ j : C, ‖v j‖ ^ 2 = (star v ⬝ᵥ v).re := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    refine sum_congr rfl fun j _ => by ring
  have hinner : star v ⬝ᵥ v = star (B *ᵥ v) ⬝ᵥ w := by
    calc star v ⬝ᵥ v = star v ⬝ᵥ (Bᴴ *ᵥ w) := rfl
      _ = (star v ᵥ* Bᴴ) ⬝ᵥ w := Matrix.dotProduct_mulVec (star v) Bᴴ w
      _ = star (B *ᵥ v) ⬝ᵥ w := by
          congr 1; funext i
          simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
            Matrix.mulVec, star_sum, star_mul', mul_comm]
  have hcs : (star (B *ᵥ v) ⬝ᵥ w).re ≤
      Real.sqrt (∑ i : R, ‖(B *ᵥ v) i‖ ^ 2) * Real.sqrt (∑ i : R, ‖w i‖ ^ 2) := by
    have hle1 : (star (B *ᵥ v) ⬝ᵥ w).re ≤ ∑ i : R, ‖(B *ᵥ v) i‖ * ‖w i‖ := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
      refine sum_le_sum fun i _ => ?_
      calc ((starRingEnd ℂ) ((B *ᵥ v) i) * w i).re
          ≤ ‖(starRingEnd ℂ) ((B *ᵥ v) i) * w i‖ := Complex.re_le_norm _
        _ = ‖(B *ᵥ v) i‖ * ‖w i‖ := by simp
    have hle2 : (∑ i : R, ‖(B *ᵥ v) i‖ * ‖w i‖) ^ 2 ≤
        (∑ i : R, ‖(B *ᵥ v) i‖ ^ 2) * (∑ i : R, ‖w i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖(B *ᵥ v) i‖) (fun i => ‖w i‖)
    have hnn1 : 0 ≤ ∑ i : R, ‖(B *ᵥ v) i‖ * ‖w i‖ :=
      sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnn2 : 0 ≤ Real.sqrt (∑ i : R, ‖(B *ᵥ v) i‖ ^ 2) * Real.sqrt (∑ i : R, ‖w i‖ ^ 2) := by
      positivity
    have hsq : (∑ i : R, ‖(B *ᵥ v) i‖ * ‖w i‖) ^ 2 ≤
        (Real.sqrt (∑ i : R, ‖(B *ᵥ v) i‖ ^ 2) * Real.sqrt (∑ i : R, ‖w i‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      exact hle2
    nlinarith
  have h1 : ∑ j : C, ‖v j‖ ^ 2 ≤
      M * Real.sqrt (∑ j : C, ‖v j‖ ^ 2) * Real.sqrt (∑ i : R, ‖w i‖ ^ 2) := by
    have hBv : Real.sqrt (∑ i : R, ‖(B *ᵥ v) i‖ ^ 2) ≤ M * Real.sqrt (∑ j : C, ‖v j‖ ^ 2) := by
      calc Real.sqrt (∑ i : R, ‖(B *ᵥ v) i‖ ^ 2)
          ≤ Real.sqrt (M ^ 2 * ∑ j : C, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt (hB v)
        _ = M * Real.sqrt (∑ j : C, ‖v j‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
    calc ∑ j : C, ‖v j‖ ^ 2 = (star (B *ᵥ v) ⬝ᵥ w).re := by rw [hv_sq, hinner]
      _ ≤ Real.sqrt (∑ i : R, ‖(B *ᵥ v) i‖ ^ 2) * Real.sqrt (∑ i : R, ‖w i‖ ^ 2) := hcs
      _ ≤ (M * Real.sqrt (∑ j : C, ‖v j‖ ^ 2)) * Real.sqrt (∑ i : R, ‖w i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hBv (Real.sqrt_nonneg _)
  rcases (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg ‖v j‖).eq_or_lt with hv0 | hvpos
  · rw [← hv0]; positivity
  · have hsqrt_pos : 0 < Real.sqrt (∑ j : C, ‖v j‖ ^ 2) := Real.sqrt_pos.2 hvpos
    have hle : Real.sqrt (∑ j : C, ‖v j‖ ^ 2) ≤ M * Real.sqrt (∑ i : R, ‖w i‖ ^ 2) := by
      have : Real.sqrt (∑ j : C, ‖v j‖ ^ 2) * Real.sqrt (∑ j : C, ‖v j‖ ^ 2) ≤
          (M * Real.sqrt (∑ i : R, ‖w i‖ ^ 2)) * Real.sqrt (∑ j : C, ‖v j‖ ^ 2) := by
        rw [Real.mul_self_sqrt hvpos.le]; linarith
      exact le_of_mul_le_mul_right this hsqrt_pos
    have hsq := pow_le_pow_left₀ hsqrt_pos.le hle 2
    rw [Real.sq_sqrt hvpos.le, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq

/-- A decomposed complex span program for `f : BooleanFunction n`:
`B(x) = B₁(x) + B₂(x)` where `B₂(x)` vanishes on the target row `r₀`, both pieces have uniform
operator norm at most `M`, and `W₁, W₀` bound the primal and dual witness sizes. -/
structure DecompSpanProgram (n : ℕ) (f : BooleanFunction n) where
  /-- Finite row index type of the span program matrices. -/
  R : Type
  /-- Finite column index type of the span program matrices. -/
  C : Type
  /-- Fintype instance on the row index type `R`. -/
  [fR : Fintype R]
  /-- Fintype instance on the column index type `C`. -/
  [fC : Fintype C]
  /-- Decidable equality on the row index type `R`. -/
  [dR : DecidableEq R]
  /-- Decidable equality on the column index type `C`. -/
  [dC : DecidableEq C]
  /-- Distinguished target row index. -/
  r₀ : R
  /-- First degree-1 complex matrix summand `B₁(x)`. -/
  B₁ : BitString n → Matrix R C ℂ
  /-- Second degree-1 complex matrix summand `B₂(x)` vanishing on row `r₀`. -/
  B₂ : BitString n → Matrix R C ℂ
  B₂_r₀ : ∀ x j, B₂ x r₀ j = 0
  deg₁_re : ∀ i j, (fun x => (B₁ x i j).re) ∈ lowDegree ℝ (Fin n) 1
  deg₁_im : ∀ i j, (fun x => (B₁ x i j).im) ∈ lowDegree ℝ (Fin n) 1
  deg₂_re : ∀ i j, (fun x => (B₂ x i j).re) ∈ lowDegree ℝ (Fin n) 1
  deg₂_im : ∀ i j, (fun x => (B₂ x i j).im) ∈ lowDegree ℝ (Fin n) 1
  /-- Uniform operator-norm bound `M ≥ 1` on `B₁(x)` and `B₂(x)`. -/
  M : ℝ
  M_ge : 1 ≤ M
  opNorm₁ : ∀ x (v : C → ℂ), ∑ i : R, ‖(B₁ x *ᵥ v) i‖ ^ 2 ≤ M ^ 2 * ∑ j : C, ‖v j‖ ^ 2
  opNorm₂ : ∀ x (v : C → ℂ), ∑ i : R, ‖(B₂ x *ᵥ v) i‖ ^ 2 ≤ M ^ 2 * ∑ j : C, ‖v j‖ ^ 2
  /-- Positive witness size upper bound `W₁ ≥ 1`. -/
  W₁ : ℝ
  /-- Negative witness size upper bound `W₀ ≥ 1`. -/
  W₀ : ℝ
  W₁_ge : 1 ≤ W₁
  W₀_ge : 1 ≤ W₀
  complete : ∀ x, f x = true → ∃ v : C → ℂ,
    (B₁ x + B₂ x) *ᵥ v = Pi.single r₀ 1 ∧ ∑ j : C, ‖v j‖ ^ 2 ≤ W₁
  sound : ∀ x, f x = false → ∃ w : R → ℂ,
    (B₁ x + B₂ x)ᴴ *ᵥ w = 0 ∧ w r₀ = 1 ∧ ∑ i : R, ‖w i‖ ^ 2 ≤ W₀

attribute [local instance] DecompSpanProgram.fR DecompSpanProgram.fC
  DecompSpanProgram.dR DecompSpanProgram.dC

/-- **Hermitian-Chebyshev upper bound for decomposed span programs**: if `f` admits a
`DecompSpanProgram` with piece norm `M ≥ 1` and witness sizes `W₁, W₀ ≥ 1`, then
`adeg_{1/3}(f) ≤ 4 * ⌈24 * M * max W₁ W₀⌉₊`. -/
theorem approxDegree_le_of_decompSpanProgram {n : ℕ} {f : BooleanFunction n}
    (S : DecompSpanProgram n f) :
    approxDegree (1 / 3) f ≤ 4 * Nat.ceil (24 * S.M * max S.W₁ S.W₀) := by
  classical
  set W : ℝ := max S.W₁ S.W₀
  have hW_ge : 1 ≤ W := le_trans S.W₁_ge (le_max_left _ _)
  have hW_pos : 0 < W := by linarith
  set C_op : ℝ := 2 * S.M
  have hC_ge : 2 ≤ C_op := by dsimp only [C_op]; linarith [S.M_ge]
  have hC_pos : 0 < C_op := by linarith
  set β : ℝ := 1 / Real.sqrt (6 * W)
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]
    rw [div_le_one (by positivity)]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (6 * W) := Real.sqrt_le_sqrt (by linarith)
  set δ : ℝ := 1 / (6 * C_op * W)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set m : ℕ := Nat.ceil (24 * S.M * W)
  have hm : 2 / δ ≤ (m : ℝ) := by
    have heq : 2 / δ = 24 * S.M * W := by
      dsimp only [δ, C_op]; field_simp; ring
    rw [heq]
    exact Nat.le_ceil _
  obtain ⟨q, hq_deg, hq_zero, hq_le1, hq_tail⟩ := exists_chebyshev_kernel_filter hδ_pos hδ_le m hm
  -- Build scaled matrix `A(x) = (1/C_op) * diag(β, 1, ..., 1) * (B₁(x) + B₂(x))`.
  let rowScale (i : S.R) : ℝ := if i = S.r₀ then β else 1
  have hrow_pos (i : S.R) : 0 < rowScale i := by dsimp only [rowScale]; split_ifs <;> positivity
  have hrow_le1 (i : S.R) : rowScale i ≤ 1 := by dsimp only [rowScale]; split_ifs <;> linarith
  let A (x : BitString n) : Matrix S.R S.C ℂ :=
    fun i j => ((rowScale i / C_op : ℝ) : ℂ) * (S.B₁ x i j + S.B₂ x i j)
  let H (x : BitString n) : Matrix (S.R ⊕ S.C) (S.R ⊕ S.C) ℂ :=
    Matrix.fromBlocks 0 (A x) (A x)ᴴ 0
  have hH_herm (x : BitString n) : (H x).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    rcases a with i | j <;> rcases b with i' | j' <;>
      simp [H, Matrix.conjTranspose_apply]
  have hA_norm (x : BitString n) (v : S.C → ℂ) :
      ∑ i : S.R, ‖(A x *ᵥ v) i‖ ^ 2 ≤ ∑ j : S.C, ‖v j‖ ^ 2 := by
    have hsum_le : ∑ i : S.R, ‖((S.B₁ x + S.B₂ x) *ᵥ v) i‖ ^ 2 ≤
        C_op ^ 2 * ∑ j : S.C, ‖v j‖ ^ 2 := by
      have htri (i : S.R) : ‖((S.B₁ x + S.B₂ x) *ᵥ v) i‖ ^ 2 ≤
          2 * ‖(S.B₁ x *ᵥ v) i‖ ^ 2 + 2 * ‖(S.B₂ x *ᵥ v) i‖ ^ 2 := by
        rw [Matrix.add_mulVec, Pi.add_apply]
        have h1 := norm_add_le ((S.B₁ x *ᵥ v) i) ((S.B₂ x *ᵥ v) i)
        have hnn : 0 ≤ ‖(S.B₁ x *ᵥ v) i + (S.B₂ x *ᵥ v) i‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖(S.B₁ x *ᵥ v) i‖ - ‖(S.B₂ x *ᵥ v) i‖)]
      calc ∑ i : S.R, ‖((S.B₁ x + S.B₂ x) *ᵥ v) i‖ ^ 2
          ≤ ∑ i : S.R, (2 * ‖(S.B₁ x *ᵥ v) i‖ ^ 2 + 2 * ‖(S.B₂ x *ᵥ v) i‖ ^ 2) :=
            sum_le_sum fun i _ => htri i
        _ = 2 * ∑ i : S.R, ‖(S.B₁ x *ᵥ v) i‖ ^ 2 + 2 * ∑ i : S.R, ‖(S.B₂ x *ᵥ v) i‖ ^ 2 := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 2 * (S.M ^ 2 * ∑ j : S.C, ‖v j‖ ^ 2) + 2 * (S.M ^ 2 * ∑ j : S.C, ‖v j‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (S.opNorm₁ x v) (by norm_num))
              (mul_le_mul_of_nonneg_left (S.opNorm₂ x v) (by norm_num))
        _ = C_op ^ 2 * ∑ j : S.C, ‖v j‖ ^ 2 := by dsimp only [C_op]; ring
    have hrow_apply (i : S.R) : (A x *ᵥ v) i =
        ((rowScale i / C_op : ℝ) : ℂ) * ((S.B₁ x + S.B₂ x) *ᵥ v) i := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.add_apply, mul_sum, mul_assoc]
    calc ∑ i : S.R, ‖(A x *ᵥ v) i‖ ^ 2
        = ∑ i : S.R, (rowScale i / C_op) ^ 2 * ‖((S.B₁ x + S.B₂ x) *ᵥ v) i‖ ^ 2 := by
            refine sum_congr rfl fun i _ => ?_
            rw [hrow_apply i, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos (hrow_pos i) hC_pos), mul_pow]
      _ ≤ ∑ i : S.R, (1 / C_op) ^ 2 * ‖((S.B₁ x + S.B₂ x) *ᵥ v) i‖ ^ 2 := by
            refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (div_nonneg (hrow_pos i).le hC_pos.le)
              (div_le_div_of_nonneg_right (hrow_le1 i) hC_pos.le) 2
      _ = (1 / C_op) ^ 2 * ∑ i : S.R, ‖((S.B₁ x + S.B₂ x) *ᵥ v) i‖ ^ 2 := (mul_sum ..).symm
      _ ≤ (1 / C_op) ^ 2 * (C_op ^ 2 * ∑ j : S.C, ‖v j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = ∑ j : S.C, ‖v j‖ ^ 2 := by field_simp [hC_pos.ne']
  have hAt_norm (x : BitString n) (w : S.R → ℂ) :
      ∑ j : S.C, ‖((A x)ᴴ *ᵥ w) j‖ ^ 2 ≤ ∑ i : S.R, ‖w i‖ ^ 2 := by
    have := conjTranspose_opNorm_le (A x) zero_le_one (fun v => by simpa using hA_norm x v) w
    simpa using this
  have hH_norm (x : BitString n) (z : S.R ⊕ S.C → ℂ) :
      ∑ a : S.R ⊕ S.C, ‖(H x *ᵥ z) a‖ ^ 2 ≤ ∑ a : S.R ⊕ S.C, ‖z a‖ ^ 2 := by
    have hmul_inl (i : S.R) : (H x *ᵥ z) (Sum.inl i) = (A x *ᵥ (z ∘ Sum.inr)) i := by
      simp [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hmul_inr (j : S.C) : (H x *ᵥ z) (Sum.inr j) = ((A x)ᴴ *ᵥ (z ∘ Sum.inl)) j := by
      simp [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [hmul_inl, hmul_inr]
    have h1 := hA_norm x (z ∘ Sum.inr)
    have h2 := hAt_norm x (z ∘ Sum.inl)
    dsimp only [Function.comp_apply] at h1 h2
    linarith
  -- Degree-1 entries of `H`.
  have hH_deg_re (a b : S.R ⊕ S.C) : (fun x => (H x a b).re) ∈ lowDegree ℝ (Fin n) 1 := by
    rcases a with i | j <;> rcases b with i' | j'
    · simpa [H] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 0
    · have hrew : (fun x => (H x (Sum.inl i) (Sum.inr j')).re) =
          (rowScale i / C_op) • ((fun x => (S.B₁ x i j').re) + (fun x => (S.B₂ x i j').re)) := by
        funext x
        rw [show H x (Sum.inl i) (Sum.inr j') = A x i j' from rfl]
        simp only [A, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re]
        ring
      rw [hrew]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (S.deg₁_re i j') (S.deg₂_re i j'))
    · have hrew : (fun x => (H x (Sum.inr j) (Sum.inl i')).re) =
          (rowScale i' / C_op) • ((fun x => (S.B₁ x i' j).re) + (fun x => (S.B₂ x i' j).re)) := by
        funext x
        rw [show H x (Sum.inr j) (Sum.inl i') = star (A x i' j) from rfl]
        simp only [A, RCLike.star_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.conj_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re]
        ring
      rw [hrew]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (S.deg₁_re i' j) (S.deg₂_re i' j))
    · simpa [H] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 0
  have hH_deg_im (a b : S.R ⊕ S.C) : (fun x => (H x a b).im) ∈ lowDegree ℝ (Fin n) 1 := by
    rcases a with i | j <;> rcases b with i' | j'
    · simpa [H] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 0
    · have hrew : (fun x => (H x (Sum.inl i) (Sum.inr j')).im) =
          (rowScale i / C_op) • ((fun x => (S.B₁ x i j').im) + (fun x => (S.B₂ x i j').im)) := by
        funext x
        rw [show H x (Sum.inl i) (Sum.inr j') = A x i j' from rfl]
        simp only [A, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im]
        ring
      rw [hrew]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (S.deg₁_im i j') (S.deg₂_im i j'))
    · have hrew : (fun x => (H x (Sum.inr j) (Sum.inl i')).im) =
          (-(rowScale i' / C_op)) •
            ((fun x => (S.B₁ x i' j).im) + (fun x => (S.B₂ x i' j).im)) := by
        funext x
        rw [show H x (Sum.inr j) (Sum.inl i') = star (A x i' j) from rfl]
        simp only [A, RCLike.star_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.conj_im,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im]
        ring
      rw [hrew]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (S.deg₁_im i' j) (S.deg₂_im i' j))
    · simpa [H] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 0
  -- Approximating polynomial `P(x) = 1 - ∑ a, ‖(evalRealPolyMat q (H x) *ᵥ e₀) a‖^2`.
  let e₀ : S.R ⊕ S.C → ℂ := Pi.single (Sum.inl S.r₀) 1
  let P (x : BitString n) : ℝ :=
    1 - ∑ a : S.R ⊕ S.C, ‖(evalRealPolyMat q (H x) *ᵥ e₀) a‖ ^ 2
  have hP_deg : P ∈ lowDegree ℝ (Fin n) (4 * m) := by
    have hpow_deg := mat_pow_mem_lowDegree H hH_deg_re hH_deg_im
    have hvec_deg (a : S.R ⊕ S.C) :
        (fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).re) ∈ lowDegree ℝ (Fin n) (2 * m) ∧
        (fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).im) ∈ lowDegree ℝ (Fin n) (2 * m) := by
      have heval_entry (x : BitString n) :
          (evalRealPolyMat q (H x) *ᵥ e₀) a =
            ∑ k ∈ range (q.natDegree + 1), (q.coeff k : ℂ) * (H x ^ k) a (Sum.inl S.r₀) := by
        simp [evalRealPolyMat, e₀]
      constructor
      · have hrew : (fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).re) =
            ∑ k ∈ range (q.natDegree + 1),
              (q.coeff k) • (fun x => ((H x ^ k) a (Sum.inl S.r₀)).re) := by
          funext x; rw [heval_entry x, Complex.re_sum]
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re]
        rw [hrew]
        refine sum_mem_lowDegree _ fun k hk => Submodule.smul_mem _ _ ?_
        have hk_le : k ≤ 2 * m := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hq_deg
        exact lowDegree_mono hk_le (hpow_deg k a (Sum.inl S.r₀)).1
      · have hrew : (fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).im) =
            ∑ k ∈ range (q.natDegree + 1),
              (q.coeff k) • (fun x => ((H x ^ k) a (Sum.inl S.r₀)).im) := by
          funext x; rw [heval_entry x, Complex.im_sum]
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im]
        rw [hrew]
        refine sum_mem_lowDegree _ fun k hk => Submodule.smul_mem _ _ ?_
        have hk_le : k ≤ 2 * m := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hq_deg
        exact lowDegree_mono hk_le (hpow_deg k a (Sum.inl S.r₀)).2
    have hP_rew : P = (fun _ => (1 : ℝ)) - ∑ a : S.R ⊕ S.C,
        ((fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).re) *
          (fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).re) +
         (fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).im) *
          (fun x => ((evalRealPolyMat q (H x) *ᵥ e₀) a).im)) := by
      funext x
      simp only [P, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
      congr 1; refine sum_congr rfl fun a _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hP_rew]
    refine Submodule.sub_mem _ (const_mem_lowDegree _ 1) (sum_mem_lowDegree _ fun a _ => ?_)
    have h4m : 2 * m + 2 * m = 4 * m := by omega
    rw [← h4m]
    exact Submodule.add_mem _ (mul_mem_lowDegree (hvec_deg a).1 (hvec_deg a).1)
      (mul_mem_lowDegree (hvec_deg a).2 (hvec_deg a).2)
  -- Spectral accuracy bound at each `x : BitString n`.
  refine approxDegree_le_of_mem_lowDegree hP_deg fun x => ?_
  let hH := hH_herm x
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  let E₀ : EuclideanSpace ℂ (S.R ⊕ S.C) := WithLp.toLp 2 e₀
  let c (a : S.R ⊕ S.C) : ℂ := inner ℂ (b a) E₀
  have hE₀_norm : ∑ a, ‖c a‖ ^ 2 = 1 := by
    have h1 := b.sum_sq_norm_inner_right E₀
    have h2 : ‖E₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [sum_eq_single (Sum.inl S.r₀)]
      · simp [E₀, e₀]
      · intro a _ ha; simp [E₀, e₀, Pi.single_eq_of_ne ha]
      · simp
    linarith
  have hlam_le (a : S.R ⊕ S.C) : |lam a| ≤ 1 := by
    have heig := hH.mulVec_eigenvectorBasis a
    have hnorm_v : ∑ i, ‖(b a).ofLp i‖ ^ 2 = 1 := by
      have := b.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at this
      have hsq := congrArg (· ^ 2) this
      rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
    have hmv := hH_norm x (b a).ofLp
    rw [heig] at hmv
    have hlhs : ∑ i, ‖((lam a) • ⇑(b a)) i‖ ^ 2 = lam a ^ 2 := by
      have : ∑ i, ‖((lam a) • ⇑(b a)) i‖ ^ 2 = lam a ^ 2 * ∑ i, ‖(b a).ofLp i‖ ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      rw [this, hnorm_v, mul_one]
    rw [hlhs, hnorm_v] at hmv
    have : |lam a| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hmv
    nlinarith [abs_nonneg (lam a)]
  have hparseval :
      ∑ i : S.R ⊕ S.C, ‖(evalRealPolyMat q (H x) *ᵥ e₀) i‖ ^ 2 =
        ∑ a : S.R ⊕ S.C, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 := by
    have hexp : e₀ = ∑ a, c a • (b a).ofLp := by
      have h := b.sum_repr' E₀
      funext i
      have hi := congrArg (fun v : EuclideanSpace ℂ (S.R ⊕ S.C) => v.ofLp i) h.symm
      simpa [E₀, c, Finset.sum_apply] using hi
    have hq_exp : evalRealPolyMat q (H x) *ᵥ e₀ =
        ∑ a, (((q.eval (lam a) : ℝ) : ℂ) * c a) • (b a).ofLp := by
      conv_lhs => rw [hexp]
      rw [Matrix.mulVec_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_smul, evalRealPolyMat_mulVec_eigenvector hH q a, smul_smul, mul_comm]
    let Y : EuclideanSpace ℂ (S.R ⊕ S.C) := WithLp.toLp 2 (evalRealPolyMat q (H x) *ᵥ e₀)
    have hY_eq : Y = ∑ a, (((q.eval (lam a) : ℝ) : ℂ) * c a) • b a := by
      apply PiLp.ext; intro i
      simpa [Y, Finset.sum_apply] using congrFun hq_exp i
    have hY_sq : ∑ i, ‖(evalRealPolyMat q (H x) *ᵥ e₀) i‖ ^ 2 = ‖Y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hY_sq, ← b.sum_sq_norm_inner_right Y]
    refine sum_congr rfl fun a _ => ?_
    rw [hY_eq, inner_sum]
    have hinner : ∑ a', inner ℂ (b a) ((((q.eval (lam a') : ℝ) : ℂ) * c a') • b a') =
        ((q.eval (lam a) : ℝ) : ℂ) * c a := by
      rw [sum_eq_single a]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 a]; simp
      · intro a' _ hne
        rw [inner_smul_right, b.orthonormal.2 hne.symm, mul_zero]
      · simp
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsym_inner (u : S.R ⊕ S.C → ℂ) (a : S.R ⊕ S.C) :
      inner ℂ (b a) (WithLp.toLp 2 (H x *ᵥ u)) =
        (lam a : ℂ) * inner ℂ (b a) (WithLp.toLp 2 u) := by
    have hH_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have h1 : inner ℂ (b a) (WithLp.toLp 2 (H x *ᵥ u)) =
        inner ℂ (b a) (Matrix.toEuclideanLin (H x) (WithLp.toLp 2 u)) := rfl
    rw [h1, ← hH_sym (b a) (WithLp.toLp 2 u)]
    have h2 : Matrix.toEuclideanLin (H x) (b a) = (lam a : ℂ) • b a := by
      apply PiLp.ext; intro i
      have := congrFun (hH.mulVec_eigenvectorBasis a) i
      simpa [Matrix.toEuclideanLin, Complex.real_smul] using this
    rw [h2, inner_smul_left]
    simp
  have hnorm_sum_le1 : ∑ a, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 ≤ 1 := by
    calc ∑ a, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2
        ≤ ∑ a, 1 * ‖c a‖ ^ 2 := by
            refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h := hq_le1 (lam a) (hlam_le a)
            have : |q.eval (lam a)| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
            simpa [sq_abs] using this
      _ = 1 := by simpa using hE₀_norm
  cases hfx : f x
  · -- Case `f x = false`: show `6/7 ≤ ∑ q(λ_a)^2 ‖c_a‖^2 ≤ 1`.
    obtain ⟨w, hw_ker, hw0, hw_norm⟩ := S.sound x hfx
    let u : S.R ⊕ S.C → ℂ := Sum.elim (fun i => ((rowScale i)⁻¹ : ℂ) * w i) 0
    have hHu : H x *ᵥ u = 0 := by
      funext a
      rcases a with i | j
      · simp [H, u, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · have hrow : ((A x)ᴴ *ᵥ (fun i => ((rowScale i)⁻¹ : ℂ) * w i)) j =
            ((C_op⁻¹ : ℝ) : ℂ) * ((S.B₁ x + S.B₂ x)ᴴ *ᵥ w) j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.add_apply,
            mul_sum]
          refine sum_congr rfl fun i _ => ?_
          dsimp only [A]
          have hri : (rowScale i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hrow_pos i).ne'
          rw [star_mul', RCLike.star_def, Complex.conj_ofReal]
          push_cast; field_simp [hri]
        have hcomp : (H x *ᵥ u) (Sum.inr j) =
            ((A x)ᴴ *ᵥ (fun i => ((rowScale i)⁻¹ : ℂ) * w i)) j := by
          simp [H, u, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hcomp, hrow, hw_ker, Pi.zero_apply, mul_zero, Pi.zero_apply]
    let U : EuclideanSpace ℂ (S.R ⊕ S.C) := WithLp.toLp 2 u
    have hU_sq : ‖U‖ ^ 2 ≤ 7 * W := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have h0 : ∑ j : S.C, ‖u (Sum.inr j)‖ ^ 2 = 0 := by simp [u]
      rw [h0, add_zero]
      have hsplit : ∑ i : S.R, ‖u (Sum.inl i)‖ ^ 2 =
          ‖u (Sum.inl S.r₀)‖ ^ 2 + ∑ i ∈ univ.erase S.r₀, ‖u (Sum.inl i)‖ ^ 2 :=
        (add_sum_erase univ _ (mem_univ S.r₀)).symm
      rw [hsplit]
      have hr0_val : ‖u (Sum.inl S.r₀)‖ ^ 2 = 6 * W := by
        have hu0 : u (Sum.inl S.r₀) = (Real.sqrt (6 * W) : ℂ) := by
          simp [u, rowScale, β, hw0]
        rw [hu0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
      have hrest : ∑ i ∈ univ.erase S.r₀, ‖u (Sum.inl i)‖ ^ 2 ≤ W := by
        calc ∑ i ∈ univ.erase S.r₀, ‖u (Sum.inl i)‖ ^ 2
            = ∑ i ∈ univ.erase S.r₀, ‖w i‖ ^ 2 := by
                refine sum_congr rfl fun i hi => ?_
                have hne : i ≠ S.r₀ := (mem_erase.1 hi).1
                simp [u, rowScale, hne]
          _ ≤ ∑ i : S.R, ‖w i‖ ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ ≤ S.W₀ := hw_norm
          _ ≤ W := le_max_right _ _
      linarith
    have hker_orth (a : S.R ⊕ S.C) (hne : lam a ≠ 0) : inner ℂ (b a) U = 0 := by
      have h := hsym_inner u a
      rw [hHu] at h
      have hzero : inner ℂ (b a) (WithLp.toLp 2 (0 : S.R ⊕ S.C → ℂ)) = 0 := by
        change inner ℂ (b a) (0 : EuclideanSpace ℂ (S.R ⊕ S.C)) = 0
        exact inner_zero_right _
      rw [hzero] at h
      have hlam_ne : (lam a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne
      exact (mul_eq_zero.1 h.symm).resolve_left hlam_ne
    -- Overlap `⟪E₀, U⟫ = u (Sum.inl S.r₀) = √(6 * W)`.
    have hoverlap : inner ℂ E₀ U = (Real.sqrt (6 * W) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, E₀, U, e₀, Pi.star_apply]
      rw [sum_eq_single (Sum.inl S.r₀)]
      · simp [u, rowScale, β, hw0]
      · intro a _ ha; simp [Pi.single_eq_of_ne ha]
      · simp
    let Z0 : Finset (S.R ⊕ S.C) := univ.filter fun a => lam a = 0
    have hinner_sum : inner ℂ E₀ U = ∑ a ∈ Z0, (starRingEnd ℂ) (c a) * inner ℂ (b a) U := by
      have h := b.sum_inner_mul_inner E₀ U
      rw [← h, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases h0 : lam a = 0
      · simp only [h0, ↓reduceIte, c, inner_conj_symm]
      · simp only [h0, ↓reduceIte, hker_orth a h0, mul_zero]
    have hZ0_ge : 6 / 7 ≤ ∑ a ∈ Z0, ‖c a‖ ^ 2 := by
      have hnorm_ov : Real.sqrt (6 * W) ≤ ∑ a ∈ Z0, ‖c a‖ * ‖inner ℂ (b a) U‖ := by
        calc Real.sqrt (6 * W) = ‖(Real.sqrt (6 * W) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ = ‖∑ a ∈ Z0, (starRingEnd ℂ) (c a) * inner ℂ (b a) U‖ := by
              rw [← hoverlap, hinner_sum]
          _ ≤ ∑ a ∈ Z0, ‖(starRingEnd ℂ) (c a) * inner ℂ (b a) U‖ := norm_sum_le _ _
          _ = ∑ a ∈ Z0, ‖c a‖ * ‖inner ℂ (b a) U‖ := by
              refine sum_congr rfl fun a _ => by simp
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z0 (fun a => ‖c a‖)
        (fun a => ‖inner ℂ (b a) U‖)
      have hU_part : ∑ a ∈ Z0, ‖inner ℂ (b a) U‖ ^ 2 ≤ 7 * W := by
        calc ∑ a ∈ Z0, ‖inner ℂ (b a) U‖ ^ 2
            ≤ ∑ a : S.R ⊕ S.C, ‖inner ℂ (b a) U‖ ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ = ‖U‖ ^ 2 := b.sum_sq_norm_inner_right U
          _ ≤ 7 * W := hU_sq
      have h6W : 6 * W ≤ (∑ a ∈ Z0, ‖c a‖ ^ 2) * (7 * W) := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_ov 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hU_part
          (sum_nonneg fun _ _ => sq_nonneg _)))
      nlinarith
    have hquad_ge : 6 / 7 ≤ ∑ a, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 := by
      calc (6 / 7 : ℝ) ≤ ∑ a ∈ Z0, ‖c a‖ ^ 2 := hZ0_ge
        _ = ∑ a ∈ Z0, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 := by
            refine sum_congr rfl fun a ha => ?_
            rw [(mem_filter.1 ha).2, hq_zero, one_pow, one_mul]
        _ ≤ ∑ a : S.R ⊕ S.C, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    simp only [P, bitVal_false, sub_zero, hparseval, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    rw [abs_le]
    constructor <;> linarith
  · -- Case `f x = true`: show `∑ q(λ_a)^2 ‖c_a‖^2 ≤ 11/48 < 1/3`.
    obtain ⟨v, hv_eq, hv_norm⟩ := S.complete x hfx
    let u : S.R ⊕ S.C → ℂ := Sum.elim 0 v
    have hHu : H x *ᵥ u = ((β / C_op : ℝ) : ℂ) • e₀ := by
      funext a
      rcases a with i | j
      · have hcomp : (H x *ᵥ u) (Sum.inl i) = (A x *ᵥ v) i := by
          simp [H, u, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have hrow : (A x *ᵥ v) i = ((rowScale i / C_op : ℝ) : ℂ) * ((S.B₁ x + S.B₂ x) *ᵥ v) i := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.add_apply, mul_sum, mul_assoc]
        rw [hcomp, hrow, hv_eq]
        by_cases hi : i = S.r₀
        · subst hi; simp [e₀, rowScale]
        · have hne : (Sum.inl i : S.R ⊕ S.C) ≠ Sum.inl S.r₀ := fun h => hi (Sum.inl.inj h)
          simp [e₀, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]
      · simp [H, u, e₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    let U : EuclideanSpace ℂ (S.R ⊕ S.C) := WithLp.toLp 2 u
    have hU_sq : ‖U‖ ^ 2 ≤ W := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have h0 : ∑ i : S.R, ‖u (Sum.inl i)‖ ^ 2 = 0 := by simp [u]
      rw [h0, zero_add]
      exact hv_norm.trans (le_max_left _ _)
    have hca_eq (a : S.R ⊕ S.C) : ((β / C_op : ℝ) : ℂ) * c a = (lam a : ℂ) * inner ℂ (b a) U := by
      have h := hsym_inner u a
      rw [hHu] at h
      have hsmul : WithLp.toLp 2 (((β / C_op : ℝ) : ℂ) • e₀) =
          ((β / C_op : ℝ) : ℂ) • E₀ := rfl
      rw [hsmul, inner_smul_right] at h
      exact h
    let Small : Finset (S.R ⊕ S.C) := univ.filter fun a => |lam a| ≤ δ
    have hsmall_sum : ∑ a ∈ Small, ‖c a‖ ^ 2 ≤ 1 / 6 := by
      have hterm (a : S.R ⊕ S.C) (ha : a ∈ Small) :
          ‖c a‖ ^ 2 ≤ (1 / (6 * W)) * ‖inner ℂ (b a) U‖ ^ 2 := by
        have hnorm_eq := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hca_eq a)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hβ_pos hC_pos), mul_pow, sq_abs] at hnorm_eq
        have hlam_sq : lam a ^ 2 ≤ δ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (mem_filter.1 ha).2 2
          simpa [sq_abs] using this
        have hcoeff : (β / C_op) ^ 2 = 1 / (6 * C_op ^ 2 * W) := by
          dsimp only [β]
          rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * W)]
          field_simp [hC_pos.ne', hW_pos.ne']
        have hδsq : δ ^ 2 = 1 / (36 * C_op ^ 2 * W ^ 2) := by
          dsimp only [δ]; rw [div_pow, one_pow]; ring
        have hpos_bc : 0 < (β / C_op) ^ 2 := by positivity
        have h1 : (β / C_op) ^ 2 * ‖c a‖ ^ 2 ≤ δ ^ 2 * ‖inner ℂ (b a) U‖ ^ 2 := by
          rw [hnorm_eq]; exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
        rw [hcoeff, hδsq] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * C_op ^ 2 * W)
        have hL : 6 * C_op ^ 2 * W * (1 / (6 * C_op ^ 2 * W) * ‖c a‖ ^ 2) = ‖c a‖ ^ 2 := by
          field_simp [hC_pos.ne', hW_pos.ne']
        have hR : 6 * C_op ^ 2 * W * (1 / (36 * C_op ^ 2 * W ^ 2) * ‖inner ℂ (b a) U‖ ^ 2) =
            1 / (6 * W) * ‖inner ℂ (b a) U‖ ^ 2 := by
          field_simp [hC_pos.ne', hW_pos.ne']; ring
        linarith
      calc ∑ a ∈ Small, ‖c a‖ ^ 2
          ≤ ∑ a ∈ Small, (1 / (6 * W)) * ‖inner ℂ (b a) U‖ ^ 2 := sum_le_sum hterm
        _ = (1 / (6 * W)) * ∑ a ∈ Small, ‖inner ℂ (b a) U‖ ^ 2 := (mul_sum ..).symm
        _ ≤ (1 / (6 * W)) * ∑ a : S.R ⊕ S.C, ‖inner ℂ (b a) U‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = (1 / (6 * W)) * ‖U‖ ^ 2 := by rw [b.sum_sq_norm_inner_right U]
        _ ≤ (1 / (6 * W)) * W := mul_le_mul_of_nonneg_left hU_sq (by positivity)
        _ = 1 / 6 := by field_simp [hW_pos.ne']
    have hquad_le : ∑ a, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 ≤ 11 / 48 := by
      have hsplit : ∑ a, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 =
          (∑ a ∈ Small, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2) +
          (∑ a ∈ univ \ Small, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2) :=
        (sum_add_sum_compl Small _).symm
      rw [hsplit]
      have h1 : ∑ a ∈ Small, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 ≤ 1 / 6 := by
        calc _ ≤ ∑ a ∈ Small, 1 * ‖c a‖ ^ 2 := by
              refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have h := hq_le1 (lam a) (hlam_le a)
              have : |q.eval (lam a)| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
              simpa [sq_abs] using this
          _ = ∑ a ∈ Small, ‖c a‖ ^ 2 := by simp
          _ ≤ 1 / 6 := hsmall_sum
      have h2 : ∑ a ∈ univ \ Small, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 ≤ 1 / 16 := by
        calc _ ≤ ∑ a ∈ univ \ Small, (1 / 16 : ℝ) * ‖c a‖ ^ 2 := by
              refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hgt : δ < |lam a| := by
                have hnot : ¬(|lam a| ≤ δ) := by simpa [Small] using (mem_sdiff.1 ha).2
                linarith
              have h := hq_tail (lam a) hgt.le (hlam_le a)
              have : |q.eval (lam a)| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
              rw [sq_abs] at this
              linarith
          _ = (1 / 16 : ℝ) * ∑ a ∈ univ \ Small, ‖c a‖ ^ 2 := (mul_sum ..).symm
          _ ≤ (1 / 16 : ℝ) * ∑ a : S.R ⊕ S.C, ‖c a‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by norm_num)
          _ = 1 / 16 := by rw [hE₀_norm, mul_one]
      linarith
    have hquad_nn : 0 ≤ ∑ a, (q.eval (lam a)) ^ 2 * ‖c a‖ ^ 2 :=
      sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    simp only [P, bitVal_true, hparseval, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [abs_le]
    constructor <;> linarith

end Papers.arxiv_2407_08385
