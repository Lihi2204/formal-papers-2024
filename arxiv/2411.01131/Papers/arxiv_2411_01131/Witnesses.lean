module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.MainTheorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Note Witnesses & Intended-Domain Non-Vacuity Witnesses

Standalone witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `prob_decay_linear_normalized`: Formalization Note #3 witness showing that for `f(x) = x` on
  any normalized `n`-qubit grid (`∑ x_k² = 1`), the exact post-selection probability
  `‖unnormFunctionState n a b f‖² / (2^n Λ²) = 1 / (2^n Λ²)` decays exponentially in `n`.
- `ceil_vs_floor_breakpoint`: Formalization Note #4 witness showing that on `n = 2`, `a = 0`,
  `b = 3`, `K = 1`, `⌈(K - a) / Δx⌉ = 1` misclassifies `x_1 = 1 = K`, whereas
  `piecewiseBreakIndex 2 0 3 1 = 2` matches `K_{g-1} < x ≤ K_g` everywhere.
- `linear_combination_of_polynomials_nonvacuous`, `piecewise_polynomial_statePrep_nonvacuous`:
  intended-domain joint-hypothesis non-vacuity witnesses on `n = 3` qubits (`a = 0, b = 7 / √140`).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Polynomial Complex Finset Matrix

/-- Formalization Note #3 witness (`main.tex:238, 258, 439, 721`):
for the linear function `f(x) = x` on any `n`-qubit normalized coordinate grid
`∑_k (coordGrid n a b k)² = 1`, `‖unnormFunctionState n a b f‖² = 1`, so the exact
post-selection probability `‖unnormFunctionState n a b f‖² / (2^n Λ²) = 1 / (2^n Λ²)`
decays exponentially in `n` (showing that `P = O(1)` requires `‖unnormFunctionState‖² / (2^n Λ²)
= Ω(1)` rather than merely `∑ x_k² = 1`). -/
theorem prob_decay_linear_normalized {n : ℕ} (a b : ℝ)
    (hnorm : ∑ k : Fin n → Bool, (coordGrid n a b k) ^ 2 = 1) (Λ : ℝ) :
    ‖unnormFunctionState n a b (fun x ↦ (x : ℂ))‖ ^ 2 / ((2 : ℝ) ^ n * Λ ^ 2) =
      1 / ((2 : ℝ) ^ n * Λ ^ 2) := by
  have h1 : ‖unnormFunctionState n a b (fun x ↦ (x : ℂ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [unnormFunctionState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm
  rw [h1]

/-- Formalization Note #4 witness (`main.tex:676`):
on the 2-qubit grid `n = 2`, `a = 0`, `b = 3` (`Δx = 1`, `x_k = k`) with breakpoint `K = 1`,
the ceiling formula `⌈(K - a) / Δx⌉ = 1` misclassifies `k = 1` (`x_1 = 1 = K`) as `k ≥ 1`
(piece 2, `x > K`), whereas `piecewiseBreakIndex 2 0 3 1 = 2` keeps `k = 1` in piece 1
(`x_1 ≤ K`) and puts `k = 2` (`x_2 = 2 > K`) in piece 2. -/
theorem ceil_vs_floor_breakpoint :
    let Δx : ℝ := (3 - 0) / ((2 ^ 2 - 1 : ℕ) : ℝ)
    let k1 : Fin 2 → Bool := ![true, false]
    let k2 : Fin 2 → Bool := ![false, true]
    Nat.ceil ((1 - 0 : ℝ) / Δx) = 1 ∧
    piecewiseBreakIndex 2 0 3 1 = 2 ∧
    1 ≤ bitsToNat k1 ∧
    coordGrid 2 0 3 k1 = 1 ∧
    ¬(piecewiseBreakIndex 2 0 3 1 ≤ bitsToNat k1) ∧
    coordGrid 2 0 3 k2 = 2 ∧
    piecewiseBreakIndex 2 0 3 1 ≤ bitsToNat k2 := by
  intro Δx k1 k2
  have hΔ : Δx = 1 := by dsimp only [Δx]; norm_num
  have hk1 : bitsToNat k1 = 1 := by
    rw [bitsToNat_eq_sum, Fin.sum_univ_two]; simp [k1]
  have hk2 : bitsToNat k2 = 2 := by
    rw [bitsToNat_eq_sum, Fin.sum_univ_two]; simp [k2]
  have hg1 : coordGrid 2 0 3 k1 = 1 := by rw [coordGrid_eq, hk1]; norm_num
  have hg2 : coordGrid 2 0 3 k2 = 2 := by rw [coordGrid_eq, hk2]; norm_num
  have hpb_ge : ¬(piecewiseBreakIndex 2 0 3 1 ≤ bitsToNat k1) := by
    rw [bitsToNat_ge_piecewiseBreakIndex_iff (by omega) (by norm_num) (by norm_num), hg1]
    norm_num
  have hpb_le : piecewiseBreakIndex 2 0 3 1 ≤ bitsToNat k2 := by
    rw [bitsToNat_ge_piecewiseBreakIndex_iff (by omega) (by norm_num) (by norm_num), hg2]
    norm_num
  have hpb : piecewiseBreakIndex 2 0 3 1 = 2 := by omega
  refine ⟨?_, hpb, by omega, hg1, hpb_ge, hg2, hpb_le⟩
  rw [hΔ]; norm_num

private def boolTripleEquiv : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun s := (s 0, s 1, s 2)
  left_inv := fun ⟨_, _, _⟩ ↦ by simp
  right_inv s := by funext i; fin_cases i <;> rfl

private theorem sum_coordGrid_three_norm :
    ∑ k : Fin 3 → Bool, (coordGrid 3 0 (7 / Real.sqrt 140) k) ^ 2 = 1 := by
  have hgrid (k : Fin 3 → Bool) :
      coordGrid 3 0 (7 / Real.sqrt 140) k = (bitsToNat k : ℝ) / Real.sqrt 140 := by
    rw [coordGrid_eq]; ring
  simp_rw [hgrid, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 140)]
  rw [← Finset.sum_div]
  have hsum140 : ∑ k : Fin 3 → Bool, ((bitsToNat k : ℝ) ^ 2) = 140 := by
    rw [← Fintype.sum_equiv boolTripleEquiv
      (fun p ↦ (bitsToNat (boolTripleEquiv p) : ℝ) ^ 2) _ (fun _ ↦ rfl)]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, boolTripleEquiv, Equiv.coe_fn_mk, bitsToNat_eq_sum,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, ↓reduceIte]
    norm_num
  rw [hsum140]; norm_num

private theorem isValid_C_mul_X_pow {Q p d : ℕ} {c : ℝ} (hd : d ≤ Q) (hp : d % 2 = p % 2)
    (hc : |c| < 1) : IsValidPolyComponent Q p (C c * X ^ d) := by
  rw [isValidPolyComponent_iff]
  refine ⟨(Polynomial.natDegree_C_mul_X_pow_le c d).trans hd, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hkd : k ≠ d := by omega
    simp [hkd]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      abs_mul, abs_pow]
    have hpow : |x| ^ d ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    calc |c| * |x| ^ d ≤ |c| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg c)
      _ < 1 := by linarith

private theorem isValid_zero {Q p : ℕ} : IsValidPolyComponent Q p 0 := by
  rw [isValidPolyComponent_iff]; exact ⟨by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Intended-domain joint-hypothesis non-vacuity witness for Theorem 1 / Theorem 3
(`linear_combination_of_polynomials`) on `n = 3` qubits, degree `Q = 2`, normalized grid
`a = 0, b = 7 / √140`, and non-trivial mixed-parity polynomial `f(x) = (1/2) x + (1/4) x²`. -/
theorem linear_combination_of_polynomials_nonvacuous :
    let a : ℝ := 0
    let b : ℝ := 7 / Real.sqrt 140
    let α : Fin 4 → ℂ := ![1, 1, 0, 0]
    let P : Fin 4 → Polynomial ℝ := ![C (1 / 2) * X, C (1 / 4) * X ^ 2, 0, 0]
    let f : ℝ → ℂ := fun x ↦
      α 0 * (((P 0).eval x : ℝ) : ℂ) + α 1 * (((P 1).eval x : ℝ) : ℂ) +
      Complex.I * α 2 * (((P 2).eval x : ℝ) : ℂ) + Complex.I * α 3 * (((P 3).eval x : ℝ) : ℂ)
    unnormFunctionState 3 a b f ≠ 0 ∧
      ∃ C : Circuit (4 + ((if (3 : ℕ) ≤ 2 then 0 else 3 + 1) + 3)),
        C.IsOver elementaryGateSet ∧
        0 < postSelectZeroProb 4 ((if (3 : ℕ) ≤ 2 then 0 else 3 + 1) + 3)
          (Circuit.eval C (ketZero (4 + ((if (3 : ℕ) ≤ 2 then 0 else 3 + 1) + 3)))) := by
  intro a b α P f
  have hP0 : IsValidPolyComponent 2 1 (P 0) := by
    have h := isValid_C_mul_X_pow (Q := 2) (p := 1) (d := 1) (c := 1 / 2)
      (by omega) (by omega) (by norm_num)
    simpa [P] using h
  have hP1 : IsValidPolyComponent 2 0 (P 1) :=
    isValid_C_mul_X_pow (Q := 2) (p := 0) (d := 2) (c := 1 / 4) (by omega) (by omega) (by norm_num)
  have hP2 : IsValidPolyComponent 2 1 (P 2) := isValid_zero
  have hP3 : IsValidPolyComponent 2 0 (P 3) := isValid_zero
  have hΛ : 0 < ∑ s : Fin 4, ‖α s‖ := by simp [α, Fin.sum_univ_four]
  have hne : unnormFunctionState 3 a b f ≠ 0 := by
    intro h0
    have hk := congrArg (fun v : Qubits 3 ↦ (v.ofLp ![true, false, false]).re) h0
    simp only [unnormFunctionState_apply, WithLp.ofLp_zero, Pi.zero_apply, Complex.zero_re,
      f, α, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero,
      Complex.ofReal_zero, mul_zero, add_zero, one_mul, Complex.add_re, Complex.ofReal_re] at hk
    have hbit : bitsToNat (![true, false, false] : Fin 3 → Bool) = 1 := by
      rw [bitsToNat_eq_sum, Fin.sum_univ_three]; simp
    have hgx : coordGrid 3 a b ![true, false, false] = 1 / Real.sqrt 140 := by
      rw [coordGrid_eq, hbit]; dsimp only [a, b]; ring
    rw [hgx] at hk
    have hpos : 0 < (1 / 2 : ℝ) * (1 / Real.sqrt 140) + (1 / 4) * (1 / Real.sqrt 140) ^ 2 := by
      positivity
    linarith
  obtain ⟨C, _, hOver, _, _, _, _, hNZ⟩ :=
    linear_combination_of_polynomials (n := 3) (Q := 2) (by omega) (by omega) a b
      sum_coordGrid_three_norm α P hP0 hP1 hP2 hP3 hΛ
  exact ⟨hne, C, hOver, (hNZ hne).1⟩

/-- Intended-domain joint-hypothesis non-vacuity witness for Theorem 2 / Theorem 8
(`piecewise_polynomial_statePrep`) on `n = 3` qubits, `G = 2` pieces, normalized grid
`a = 0, b = 7 / √140`, internal breakpoint `K = ![3 / √140]`, and distinct non-constant polynomial
pieces of degrees `Q = ![1, 2]`. -/
theorem piecewise_polynomial_statePrep_nonvacuous :
    let a : ℝ := 0
    let b : ℝ := 7 / Real.sqrt 140
    let K : Fin 1 → ℝ := ![3 / Real.sqrt 140]
    let α : Fin 2 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    let P : Fin 2 → Fin 4 → Polynomial ℝ :=
      ![![C (1 / 2) * X, 0, 0, 0], ![0, C (1 / 2) * X ^ 2, 0, 0]]
    let f_piece : Fin 2 → ℝ → ℂ := fun g x ↦
      α g 0 * (((P g 0).eval x : ℝ) : ℂ) + α g 1 * (((P g 1).eval x : ℝ) : ℂ) +
      Complex.I * α g 2 * (((P g 2).eval x : ℝ) : ℂ) +
      Complex.I * α g 3 * (((P g 3).eval x : ℝ) : ℂ)
    let f : ℝ → ℂ := evalPiecewisePoly (by omega : 0 < 2) K f_piece
    unnormFunctionState 3 a b f ≠ 0 ∧
      ∃ C : Circuit (4 + (piecewiseAncCount 3 + 3)),
        C.IsOver elementaryGateSet ∧
        0 < postSelectZeroProb 4 (piecewiseAncCount 3 + 3)
          (Circuit.eval C (ketZero (4 + (piecewiseAncCount 3 + 3)))) := by
  intro a b K α P f_piece f
  let Q : Fin 2 → ℕ := ![1, 2]
  have hab : a < b := by dsimp only [a, b]; positivity
  have hK_mono : Monotone K := fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hK_mem : ∀ j : Fin 1, a ≤ K j ∧ K j ≤ b := fun j ↦ by
    rw [Fin.eq_zero j]; dsimp only [a, b, K]
    simp only [Matrix.cons_val_zero]
    exact ⟨by positivity, div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)⟩
  have hQ : ∀ g : Fin 2, 1 ≤ Q g := fun g ↦ by fin_cases g <;> simp [Q]
  have hP0 : ∀ g : Fin 2, IsValidPolyComponent (Q g) 1 (P g 0) := fun g ↦ by
    fin_cases g
    · change IsValidPolyComponent 1 1 (C (1 / 2) * X)
      simpa using isValid_C_mul_X_pow (Q := 1) (p := 1) (d := 1) (c := 1 / 2)
        (by omega) (by omega) (by norm_num)
    · exact isValid_zero
  have hP1 : ∀ g : Fin 2, IsValidPolyComponent (Q g) 0 (P g 1) := fun g ↦ by
    fin_cases g
    · exact isValid_zero
    · change IsValidPolyComponent 2 0 (C (1 / 2) * X ^ 2)
      exact isValid_C_mul_X_pow (Q := 2) (p := 0) (d := 2) (c := 1 / 2)
        (by omega) (by omega) (by norm_num)
  have hP2 : ∀ g : Fin 2, IsValidPolyComponent (Q g) 1 (P g 2) := fun g ↦ by
    fin_cases g <;> exact isValid_zero
  have hP3 : ∀ g : Fin 2, IsValidPolyComponent (Q g) 0 (P g 3) := fun g ↦ by
    fin_cases g <;> exact isValid_zero
  have hΛ_ge : ∀ g : Fin 2, ∑ s : Fin 4, ‖α g s‖ ≤ 1 := fun g ↦ by
    fin_cases g <;> simp [α, Fin.sum_univ_four]
  have hne : unnormFunctionState 3 a b f ≠ 0 := by
    intro h0
    have hk := congrArg (fun v : Qubits 3 ↦ (v.ofLp ![true, false, false]).re) h0
    have hbit : bitsToNat (![true, false, false] : Fin 3 → Bool) = 1 := by
      rw [bitsToNat_eq_sum, Fin.sum_univ_three]; simp
    have hgx : coordGrid 3 a b ![true, false, false] = 1 / Real.sqrt 140 := by
      rw [coordGrid_eq, hbit]; dsimp only [a, b]; ring
    have hidx : pieceIndex (by omega : 0 < 2) K (coordGrid 3 a b ![true, false, false]) =
        ⟨0, by omega⟩ := by
      rw [pieceIndex_eq_zero_iff]
      intro j; rw [Fin.eq_zero j, hgx]; dsimp only [K]; simp only [Matrix.cons_val_zero]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    rw [unnormFunctionState_apply] at hk
    dsimp only [f] at hk
    rw [evalPiecewisePoly_eq, hidx] at hk
    change (f_piece 0 (coordGrid 3 a b ![true, false, false])).re = 0 at hk
    simp only [f_piece, α, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Complex.ofReal_zero,
      mul_zero, add_zero, one_mul, Complex.ofReal_re, hgx] at hk
    have hpos : 0 < (1 / 2 : ℝ) * (1 / Real.sqrt 140) := by positivity
    linarith
  obtain ⟨C, _, hOver, _, _, _, _, hNZ⟩ :=
    piecewise_polynomial_statePrep (n := 3) (G := 2) (by omega) (by omega) a b hab
      sum_coordGrid_three_norm K hK_mono hK_mem Q hQ α P hP0 hP1 hP2 hP3 1 (by norm_num) hΛ_ge
  exact ⟨hne, C, hOver, (hNZ hne).1⟩

end Papers.arxiv_2411_01131
