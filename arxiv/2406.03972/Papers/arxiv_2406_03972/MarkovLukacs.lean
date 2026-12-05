module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.Defs
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots

/-!
# Block Encodings and the Markov–Lukács Complementary Polynomial Theorem

This module provides the block-encoding interface (`IsBlockEncoding`) and the elementary real
Markov–Lukács complementary polynomial theorem (`exists_complementary_real_poly`), used by
`Papers.arxiv_2406_03972.QSP` to synthesize Quantum Signal Processing (QSP) and Quantum Singular
Value Transformation (QSVT) unitaries for Proposition 11 (`main.tex:489-493`).

## Main definitions

* `Papers.arxiv_2406_03972.topLeftBlock`: Top-left ancilla-zero block `⟨0^m| U |0^m⟩`.
* `Papers.arxiv_2406_03972.IsBlockEncoding`: Standard `(α, m, δ)`-block-encoding of a matrix.
* `Papers.arxiv_2406_03972.HasParity`: Definite-parity predicate on polynomials.

## Main results

* `Papers.arxiv_2406_03972.l2_opNorm_topLeftBlock_le_one`
* `Papers.arxiv_2406_03972.exists_complementary_real_poly`
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open Polynomial

namespace Papers.arxiv_2406_03972

/-! ### Part 1: Block Encodings -/

section BlockEncodings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Top-left block `⟨0^m| U |0^m⟩` of an operator `U` on `ι × (Fin m → Bool)`. -/
@[expose] public def topLeftBlock (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => U (i, fun _ => false) (j, fun _ => false)

omit [Fintype ι] [DecidableEq ι] in
/-- Entrywise evaluation of `topLeftBlock`. -/
public lemma topLeftBlock_apply (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) (i j : ι) :
    topLeftBlock m U i j = U (i, fun _ => false) (j, fun _ => false) := rfl

omit [Fintype ι] in
/-- The top-left block of the identity matrix is the identity matrix. -/
public lemma topLeftBlock_one (m : ℕ) :
    topLeftBlock m (1 : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) = 1 := by
  ext i j; simp [topLeftBlock, Matrix.one_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- `topLeftBlock` preserves scalar multiplication. -/
public lemma topLeftBlock_smul (m : ℕ) (c : ℂ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    topLeftBlock m (c • U) = c • topLeftBlock m U := by
  ext i j; simp [topLeftBlock]

omit [Fintype ι] [DecidableEq ι] in
/-- `topLeftBlock` preserves addition. -/
public lemma topLeftBlock_add (m : ℕ)
    (U V : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    topLeftBlock m (U + V) = topLeftBlock m U + topLeftBlock m V := by
  ext i j; simp [topLeftBlock]

omit [Fintype ι] [DecidableEq ι] in
/-- `topLeftBlock` preserves subtraction. -/
public lemma topLeftBlock_sub (m : ℕ)
    (U V : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    topLeftBlock m (U - V) = topLeftBlock m U - topLeftBlock m V := by
  ext i j; simp [topLeftBlock]

/-- An `(α, m, δ)`-block-encoding `U` of `A : Matrix ι ι ℂ` (`main.tex:489-494`):
`U` is unitary on `ι × (Fin m → Bool)` and `‖A - α • ⟨0^m| U |0^m⟩‖ ≤ δ`. -/
@[expose] public def IsBlockEncoding (α : ℝ) (m : ℕ) (δ : ℝ) (A : Matrix ι ι ℂ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) : Prop :=
  0 < α ∧ U ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ ∧
    ‖A - (α : ℂ) • topLeftBlock m U‖ ≤ δ

/-- The top-left block of any unitary matrix is a contraction (`‖⟨0^m| U |0^m⟩‖ ≤ 1`). -/
public theorem l2_opNorm_topLeftBlock_le_one {m : ℕ}
    {U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ) :
    ‖topLeftBlock m U‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  let zeroAnc : Fin m → Bool := fun _ => false
  let xExt : EuclideanSpace ℂ (ι × (Fin m → Bool)) :=
    WithLp.toLp 2 (fun p => if p.2 = zeroAnc then x p.1 else 0)
  have hxExt_norm : ‖xExt‖ = ‖x‖ := by
    have hsq : ‖xExt‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, xExt]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single zeroAnc]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact (h (Finset.mem_univ zeroAnc)).elim
    nlinarith [norm_nonneg xExt, norm_nonneg x]
  have hU_norm : ‖U‖ ≤ 1 := by
    have h1 := l2_opNorm_unitary_mul U hU (1 : Matrix _ _ ℂ)
    rw [Matrix.mul_one] at h1
    rw [h1]
    exact Matrix.l2_opNorm_one_le
  have hle_ext : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U xExt‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) x‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U xExt‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      have hterm : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) x).ofLp i‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U xExt).ofLp (i, zeroAnc)‖ ^ 2 := by
        have hval : (Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) x).ofLp i =
            (Matrix.toEuclideanCLM (𝕜 := ℂ) U xExt).ofLp (i, zeroAnc) := by
          simp only [Matrix.ofLp_toEuclideanCLM, topLeftBlock, Matrix.mulVec, dotProduct,
            Matrix.of_apply, Fintype.sum_prod_type, xExt]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single zeroAnc]
          · simp [zeroAnc]
          · intro a _ ha; simp [ha]
          · intro h; exact (h (Finset.mem_univ zeroAnc)).elim
        rw [hval]
      rw [hterm]
      exact Finset.single_le_sum
        (fun a _ => sq_nonneg ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U xExt).ofLp (i, a)‖)
        (Finset.mem_univ zeroAnc)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) x),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U xExt)]
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) x‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U xExt‖ := hle_ext
    _ ≤ ‖U‖ * ‖xExt‖ := by rw [Matrix.cstar_norm_def]; exact ContinuousLinearMap.le_opNorm _ xExt
    _ ≤ 1 * ‖xExt‖ := mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)
    _ = ‖x‖ := by rw [one_mul, hxExt_norm]

omit [Fintype ι] [DecidableEq ι] in
/-- Top-left block of `Uᴴ` equals `(topLeftBlock m U)ᴴ`. -/
public lemma topLeftBlock_conjTranspose (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    topLeftBlock m Uᴴ = (topLeftBlock m U)ᴴ := by
  ext i j
  simp [topLeftBlock, Matrix.conjTranspose_apply]

end BlockEncodings

/-! ### Part 2: Real Markov–Lukács Complementary Polynomial Theorem -/

section MarkovLukacs

/-- Definite parity predicate: `P` only has nonzero coefficients of parity `b mod 2`. -/
@[expose] public def HasParity {R : Type*} [Semiring R] (P : Polynomial R) (b : ℕ) : Prop :=
  ∀ k : ℕ, k % 2 ≠ b % 2 → P.coeff k = 0

/-- Representation `R(x) = B(x)² + (1 - x²) Q(x)²` with `deg B ≤ d`, `deg Q ≤ d - 1`, and
parities `d mod 2` and `(d - 1) mod 2`. -/
private def HasMLDecomp (d : ℕ) (R : Polynomial ℝ) : Prop :=
  ∃ B Q : Polynomial ℝ,
    (∀ k, d < k → B.coeff k = 0) ∧
    (∀ k, d ≤ k → Q.coeff k = 0) ∧
    HasParity B d ∧
    (d = 0 ∨ HasParity Q (d - 1)) ∧
    R = B ^ 2 + (1 - Polynomial.X ^ 2) * Q ^ 2

private lemma hasMLDecomp_mul {d₁ d₂ : ℕ} {R₁ R₂ : Polynomial ℝ}
    (h₁ : HasMLDecomp d₁ R₁) (h₂ : HasMLDecomp d₂ R₂) :
    HasMLDecomp (d₁ + d₂) (R₁ * R₂) := by
  rcases h₁ with ⟨B₁, Q₁, hB₁d, hQ₁d, hB₁p, hQ₁p, hR₁⟩
  rcases h₂ with ⟨B₂, Q₂, hB₂d, hQ₂d, hB₂p, hQ₂p, hR₂⟩
  refine ⟨B₁ * B₂ + (1 - Polynomial.X ^ 2) * (Q₁ * Q₂), B₁ * Q₂ - B₂ * Q₁, ?_, ?_, ?_, ?_, ?_⟩
  · -- Degree bound on `B`
    intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal k, B₁.coeff x.1 * B₂.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h : d₁ < x.1
      · rw [hB₁d x.1 h, zero_mul]
      · rw [hB₂d x.2 (by omega), mul_zero]
    have h2 : ((1 - Polynomial.X ^ 2) * (Q₁ * Q₂)).coeff k = 0 := by
      have hQQ : ∀ j, d₁ + d₂ < j + 2 → (Q₁ * Q₂).coeff j = 0 := by
        intro j hj
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        by_cases h : d₁ ≤ x.1
        · rw [hQ₁d x.1 h, zero_mul]
        · rw [hQ₂d x.2 (by omega), mul_zero]
      rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      have hc1 : (Q₁ * Q₂).coeff k = 0 := hQQ k (by omega)
      rw [hc1, zero_sub]
      split_ifs with hge
      · rw [hQQ (k - 2) (by omega), neg_zero]
      · simp
    rw [h1, h2, add_zero]
  · -- Degree bound on `Q`
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal k, B₁.coeff x.1 * Q₂.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h : d₁ < x.1
      · rw [hB₁d x.1 h, zero_mul]
      · rw [hQ₂d x.2 (by omega), mul_zero]
    have h2 : ∑ x ∈ Finset.antidiagonal k, B₂.coeff x.1 * Q₁.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h : d₂ < x.1
      · rw [hB₂d x.1 h, zero_mul]
      · rw [hQ₁d x.2 (by omega), mul_zero]
    rw [h1, h2, sub_self]
  · -- Parity of `B`
    intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal k, B₁.coeff x.1 * B₂.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h : x.1 % 2 = d₁ % 2
      · rw [hB₂p x.2 (by omega), mul_zero]
      · rw [hB₁p x.1 h, zero_mul]
    have h2 : ((1 - Polynomial.X ^ 2) * (Q₁ * Q₂)).coeff k = 0 := by
      have hQQ : ∀ j, j % 2 ≠ (d₁ + d₂) % 2 → (Q₁ * Q₂).coeff j = 0 := by
        intro j hj
        rcases hQ₁p with rfl | hQ₁p
        · have hQ10 : Q₁ = 0 := by ext i; exact hQ₁d i (Nat.zero_le i)
          simp [hQ10]
        · rcases hQ₂p with rfl | hQ₂p
          · have hQ20 : Q₂ = 0 := by ext i; exact hQ₂d i (Nat.zero_le i)
            simp [hQ20]
          · rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.mem_antidiagonal] at hx
            by_cases h1 : d₁ = 0
            · rw [hQ₁d x.1 (by omega), zero_mul]
            · by_cases h2 : d₂ = 0
              · rw [hQ₂d x.2 (by omega), mul_zero]
              · by_cases hp1 : x.1 % 2 = (d₁ - 1) % 2
                · rw [hQ₂p x.2 (by omega), mul_zero]
                · rw [hQ₁p x.1 hp1, zero_mul]
      rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      rw [hQQ k hk, zero_sub]
      split_ifs with hge
      · rw [hQQ (k - 2) (by omega), neg_zero]
      · simp
    rw [h1, h2, add_zero]
  · -- Parity of `Q`
    by_cases h0 : d₁ + d₂ = 0
    · exact Or.inl h0
    · refine Or.inr fun k hk => ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have h1 : ∑ x ∈ Finset.antidiagonal k, B₁.coeff x.1 * Q₂.coeff x.2 = 0 := by
        rcases hQ₂p with rfl | hQ₂p
        · refine Finset.sum_eq_zero fun x _ => by rw [hQ₂d x.2 (Nat.zero_le _), mul_zero]
        · refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          by_cases hd2 : d₂ = 0
          · rw [hQ₂d x.2 (by omega), mul_zero]
          · by_cases hp : x.1 % 2 = d₁ % 2
            · rw [hQ₂p x.2 (by omega), mul_zero]
            · rw [hB₁p x.1 hp, zero_mul]
      have h2 : ∑ x ∈ Finset.antidiagonal k, B₂.coeff x.1 * Q₁.coeff x.2 = 0 := by
        rcases hQ₁p with rfl | hQ₁p
        · refine Finset.sum_eq_zero fun x _ => by rw [hQ₁d x.2 (Nat.zero_le _), mul_zero]
        · refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          by_cases hd1 : d₁ = 0
          · rw [hQ₁d x.2 (by omega), mul_zero]
          · by_cases hp : x.1 % 2 = d₂ % 2
            · rw [hQ₁p x.2 (by omega), mul_zero]
            · rw [hB₂p x.1 hp, zero_mul]
      rw [h1, h2, sub_self]
  · rw [hR₁, hR₂]; ring

private lemma hasMLDecomp_const {c : ℝ} (hc : 0 ≤ c) : HasMLDecomp 0 (Polynomial.C c) := by
  refine ⟨Polynomial.C (Real.sqrt c), 0, ?_, ?_, ?_, Or.inl rfl, ?_⟩
  · intro k hk; rw [Polynomial.coeff_C]; split_ifs <;> first | omega | rfl
  · intro k _; simp
  · intro k hk; rw [Polynomial.coeff_C]; split_ifs <;> first | omega | rfl
  · simp [← Polynomial.C_pow, Real.sq_sqrt hc]

private lemma hasMLDecomp_one_step : HasMLDecomp 1 (1 : Polynomial ℝ) := by
  refine ⟨Polynomial.X, 1, ?_, ?_, ?_, Or.inr ?_, by ring⟩
  · intro k hk; rw [Polynomial.coeff_X]; split_ifs <;> first | omega | rfl
  · intro k hk; rw [Polynomial.coeff_one]; split_ifs <;> first | omega | rfl
  · intro k hk; rw [Polynomial.coeff_X]; split_ifs <;> first | omega | rfl
  · intro k hk; rw [Polynomial.coeff_one]; split_ifs <;> first | omega | rfl

private lemma hasMLDecomp_add_two {d : ℕ} {R : Polynomial ℝ} (h : HasMLDecomp d R) :
    HasMLDecomp (d + 2) R := by
  rcases h with ⟨B, Q, hBd, hQd, hBp, hQp, hR⟩
  refine ⟨B, Q, fun k hk => hBd k (by omega), fun k hk => hQd k (by omega),
    fun k hk => hBp k (by omega), Or.inr ?_, hR⟩
  rcases hQp with rfl | hQp
  · intro k _; exact hQd k (Nat.zero_le k)
  · intro k hk
    by_cases hd : d = 0
    · subst hd; exact hQd k (Nat.zero_le k)
    · exact hQp k (by omega)

private lemma hasMLDecomp_le {d₁ d₂ : ℕ} {R : Polynomial ℝ} (hle : d₁ ≤ d₂)
    (h : HasMLDecomp d₁ R) : HasMLDecomp d₂ R := by
  have h1 : HasMLDecomp (d₁ + (d₂ - d₁)) R := by
    induction (d₂ - d₁) with
    | zero => simpa using h
    | succ m ih =>
      rw [← Nat.add_assoc]
      have hmul := hasMLDecomp_mul ih hasMLDecomp_one_step
      rwa [mul_one] at hmul
  rwa [Nat.add_sub_cancel' hle] at h1

/-- Atomic factor `X² + t` (`t ≥ 0`), corresponding to a real root `r = -t ≤ 0` of `S`. -/
private lemma hasMLDecomp_X_sq_add {t : ℝ} (ht : 0 ≤ t) :
    HasMLDecomp 1 (Polynomial.X ^ 2 + Polynomial.C t) := by
  refine ⟨Polynomial.C (Real.sqrt (1 + t)) * Polynomial.X, Polynomial.C (Real.sqrt t),
    ?_, ?_, ?_, Or.inr ?_, ?_⟩
  · intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; split_ifs <;> first | omega | simp
  · intro k hk; rw [Polynomial.coeff_C]; split_ifs <;> first | omega | rfl
  · intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; split_ifs <;> first | omega | simp
  · intro k hk; rw [Polynomial.coeff_C]; split_ifs <;> first | omega | rfl
  · rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt ht, map_add, map_one]
    ring

/-- Atomic factor `r - X²` (`r ≥ 1`), corresponding to a real root `r ≥ 1` of `S`. -/
private lemma hasMLDecomp_const_sub_X_sq {r : ℝ} (hr : 1 ≤ r) :
    HasMLDecomp 1 (Polynomial.C r - Polynomial.X ^ 2) := by
  refine ⟨Polynomial.C (Real.sqrt (r - 1)) * Polynomial.X, Polynomial.C (Real.sqrt r),
    ?_, ?_, ?_, Or.inr ?_, ?_⟩
  · intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; split_ifs <;> first | omega | simp
  · intro k hk; rw [Polynomial.coeff_C]; split_ifs <;> first | omega | rfl
  · intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; split_ifs <;> first | omega | simp
  · intro k hk; rw [Polynomial.coeff_C]; split_ifs <;> first | omega | rfl
  · rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith), map_sub, map_one]
    ring

/-- Atomic factor `(X² - r)²`, corresponding to a double real root `r ∈ (0, 1)` of `S`. -/
private lemma hasMLDecomp_X_sq_sub_sq (r : ℝ) :
    HasMLDecomp 2 ((Polynomial.X ^ 2 - Polynomial.C r) ^ 2) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C r, 0, ?_, ?_, ?_, Or.inr ?_, by ring⟩
  · intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp
  · intro k _; simp
  · intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp
  · intro k _; simp

/-- Atomic factor `(X² - a)² + b²`, corresponding to a non-real conjugate root pair `a ± i b`. -/
private lemma hasMLDecomp_quadratic_pair (a b : ℝ) :
    HasMLDecomp 2 ((Polynomial.X ^ 2 - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) := by
  let v : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let s : ℝ := Real.sqrt ((a - 1) ^ 2 + b ^ 2)
  let u : ℝ := -(v + s)
  have hv_ge : |a| ≤ v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  have hs_ge : |1 - a| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    dsimp only [s]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  have h1_le : 1 ≤ v + s := by
    have htri : (1 : ℝ) ≤ |a| + |1 - a| := by
      simpa [add_sub_cancel] using abs_add_le a (1 - a)
    linarith
  have hu2_ge : 1 ≤ u ^ 2 := by
    dsimp only [u]; nlinarith
  let w : ℝ := Real.sqrt (u ^ 2 - 1)
  refine ⟨Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v,
    Polynomial.C w * Polynomial.X, ?_, ?_, ?_, Or.inr ?_, ?_⟩
  · intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp
  · intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; split_ifs <;> first | omega | simp
  · intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp
  · intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; split_ifs <;> first | omega | simp
  · have hv2 : v ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hs2 : s ^ 2 = (a - 1) ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hw2 : w ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by linarith)
    have hcoeff2 : 2 * u * v + w ^ 2 = -2 * a := by
      have huv : (u + v) ^ 2 = s ^ 2 := by dsimp only [u]; ring
      linarith
    have hcoeff4 : u ^ 2 - w ^ 2 = 1 := by linarith
    calc
      (Polynomial.X ^ 2 - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
          = Polynomial.C (u ^ 2 - w ^ 2) * Polynomial.X ^ 4 +
            Polynomial.C (2 * u * v + w ^ 2) * Polynomial.X ^ 2 +
            Polynomial.C (v ^ 2) := by
            rw [hcoeff4, hcoeff2, hv2]
            simp only [map_one, one_mul, map_add, map_mul, map_neg, map_ofNat, map_pow]
            ring
      _ = (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v) ^ 2 +
            (1 - Polynomial.X ^ 2) * (Polynomial.C w * Polynomial.X) ^ 2 := by
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
            ring

/-- Substitution of `X²` into any polynomial `S : Polynomial ℝ` that is nonnegative on `[0, 1]`
admits a Markov–Lukács decomposition of degree `S.natDegree`. -/
private lemma hasMLDecomp_comp_X_sq (S : Polynomial ℝ)
    (hS : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ S.eval y) :
    HasMLDecomp S.natDegree (S.comp (Polynomial.X ^ 2)) := by
  -- Strong induction on `n = S.natDegree`
  induction hn : S.natDegree using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS0 : S = 0
    · subst hS0
      simp only [Polynomial.natDegree_zero, Polynomial.zero_comp] at hn ⊢
      rw [← hn]
      simpa using hasMLDecomp_const (le_refl 0)
    by_cases hdeg0 : n = 0
    · subst hdeg0
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero hn
      rw [hconst, Polynomial.C_comp]
      have hc_nn : 0 ≤ S.coeff 0 := by
        have h0 := hS 0 ⟨le_refl 0, zero_le_one⟩
        rwa [hconst, Polynomial.eval_C] at h0
      exact hasMLDecomp_const hc_nn
    -- `n ≥ 1`, so `S.map (algebraMap ℝ ℂ)` has a complex root `z`
    have hdeg_pos : 0 < (S.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_eq_natDegree hS0, hn]
      exact_mod_cast Nat.pos_of_ne_zero hdeg0
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
    by_cases hz_im : z.im = 0
    · -- Real root `r = z.re` of `S`
      let r : ℝ := z.re
      have hr_root : S.IsRoot r := by
        have hz_eq : z = algebraMap ℝ ℂ r := Complex.ext rfl (by simp [hz_im])
        rw [Polynomial.IsRoot, hz_eq, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hz
        exact Complex.ofReal_injective (by simpa [Polynomial.IsRoot] using hz)
      obtain ⟨T, hST⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
      have hT0 : T ≠ 0 := fun h0 => hS0 (by rw [hST, h0, mul_zero])
      have hdegT : T.natDegree + 1 = n := by
        have h := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hT0
        rw [← hST, hn, Polynomial.natDegree_X_sub_C, add_comm] at h
        exact h.symm
      by_cases hr0 : r ≤ 0
      · -- `r ≤ 0`: factor `(X - C r) = X + C (-r)`
        have hT_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ T.eval y := by
          have hT_pos : ∀ y ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ T.eval y := fun y hy => by
            have hSy := hS y ⟨le_of_lt hy.1, hy.2⟩
            rw [hST, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at hSy
            exact nonneg_of_mul_nonneg_right hSy (by linarith [hy.1])
          intro y hy
          by_cases hy0 : y = 0
          · subst hy0
            have hlim : Filter.Tendsto (fun t : ℝ => T.eval t) (𝓝[>] (0 : ℝ)) (𝓝 (T.eval 0)) :=
              (T.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
            refine ge_of_tendsto hlim ?_
            filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
            exact hT_pos t ⟨ht.1, le_of_lt ht.2⟩
          · exact hT_pos y ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩
        have hih := ih T.natDegree (by omega) T hT_nn rfl
        have hfac := hasMLDecomp_X_sq_add (t := -r) (by linarith)
        have hmul := hasMLDecomp_mul hfac hih
        have hcomp : S.comp (Polynomial.X ^ 2) =
            (Polynomial.X ^ 2 + Polynomial.C (-r)) * T.comp (Polynomial.X ^ 2) := by
          rw [hST, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
            map_neg, sub_eq_add_neg]
        rw [hcomp, show n = 1 + T.natDegree by omega]
        exact hmul
      · by_cases hr1 : 1 ≤ r
        · -- `r ≥ 1`: factor `(C r - X) * (-T)`
          have hT_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (-T).eval y := by
            have hT_pos : ∀ y ∈ Set.Ico (0 : ℝ) 1, 0 ≤ (-T).eval y := fun y hy => by
              have hSy := hS y ⟨hy.1, le_of_lt hy.2⟩
              rw [hST, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hSy
              rw [Polynomial.eval_neg]
              have : 0 ≤ (r - y) * (-T.eval y) := by linarith
              exact nonneg_of_mul_nonneg_right this (by linarith [hy.2])
            intro y hy
            by_cases hy1 : y = 1
            · subst hy1
              have hlim : Filter.Tendsto (fun t : ℝ => (-T).eval t)
                  (𝓝[<] (1 : ℝ)) (𝓝 ((-T).eval 1)) :=
                ((-T).continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
              refine ge_of_tendsto hlim ?_
              filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
              exact hT_pos t ⟨le_of_lt ht.1, ht.2⟩
            · exact hT_pos y ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
          have hdegNegT : (-T).natDegree = T.natDegree := Polynomial.natDegree_neg T
          have hih := ih (-T).natDegree (by omega) (-T) hT_nn rfl
          have hfac := hasMLDecomp_const_sub_X_sq hr1
          have hmul := hasMLDecomp_mul hfac hih
          have hcomp : S.comp (Polynomial.X ^ 2) =
              (Polynomial.C r - Polynomial.X ^ 2) * (-T).comp (Polynomial.X ^ 2) := by
            rw [hST, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
              Polynomial.neg_comp]
            ring
          rw [hcomp, show n = 1 + (-T).natDegree by omega]
          exact hmul
        · -- `r ∈ (0, 1)`: must be a root of `T` as well, so `(X - C r)² ∣ S`!
          have hr_gt0 : 0 < r := not_le.mp hr0
          have hr_lt1 : r < 1 := not_le.mp hr1
          have hT_root : T.IsRoot r := by
            by_contra hTr_ne
            rw [Polynomial.IsRoot] at hTr_ne
            have hcont : ContinuousAt (fun y => T.eval y) r := T.continuous.continuousAt
            rcases lt_or_gt_of_ne hTr_ne with hneg | hpos
            · have hev := hcont.eventually (Iio_mem_nhds hneg)
              rw [Metric.eventually_nhds_iff] at hev
              rcases hev with ⟨δ, hδ, hball⟩
              let y : ℝ := r + min (δ / 2) ((1 - r) / 2)
              have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
                have hm : 0 < min (δ / 2) ((1 - r) / 2) := lt_min (by linarith) (by linarith)
                exact ⟨by linarith, by linarith [min_le_right (δ / 2) ((1 - r) / 2)]⟩
              have hy_dist : dist y r < δ := by
                rw [Real.dist_eq]
                have hm_pos : 0 < min (δ / 2) ((1 - r) / 2) := lt_min (by linarith) (by linarith)
                have hm_le : min (δ / 2) ((1 - r) / 2) ≤ δ / 2 := min_le_left _ _
                have hdiff : y - r = min (δ / 2) ((1 - r) / 2) := by dsimp only [y]; ring
                rw [hdiff, abs_of_pos hm_pos]; linarith
              have hTy : T.eval y < 0 := hball hy_dist
              have hSy := hS y hy_mem
              rw [hST, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hSy
              have hyr : 0 < y - r := by
                dsimp only [y]; linarith [lt_min (by linarith : 0 < δ / 2)
                  (by linarith : 0 < (1 - r) / 2)]
              nlinarith
            · have hev := hcont.eventually (Ioi_mem_nhds hpos)
              rw [Metric.eventually_nhds_iff] at hev
              rcases hev with ⟨δ, hδ, hball⟩
              let y : ℝ := r - min (δ / 2) (r / 2)
              have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
                have hm : 0 < min (δ / 2) (r / 2) := lt_min (by linarith) (by linarith)
                exact ⟨by linarith [min_le_right (δ / 2) (r / 2)], by linarith⟩
              have hy_dist : dist y r < δ := by
                rw [Real.dist_eq]
                have hm_pos : 0 < min (δ / 2) (r / 2) := lt_min (by linarith) (by linarith)
                have hm_le : min (δ / 2) (r / 2) ≤ δ / 2 := min_le_left _ _
                have hdiff : y - r = -min (δ / 2) (r / 2) := by dsimp only [y]; ring
                rw [hdiff, abs_neg, abs_of_pos hm_pos]; linarith
              have hTy : 0 < T.eval y := hball hy_dist
              have hSy := hS y hy_mem
              rw [hST, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hSy
              have hyr : y - r < 0 := by
                dsimp only [y]; linarith [lt_min (by linarith : 0 < δ / 2)
                  (by linarith : 0 < r / 2)]
              nlinarith
          obtain ⟨U, hTU⟩ := Polynomial.dvd_iff_isRoot.mpr hT_root
          have hU0 : U ≠ 0 := fun h0 => hT0 (by rw [hTU, h0, mul_zero])
          have hdegU : U.natDegree + 2 = n := by
            have h := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hU0
            rw [← hTU, Polynomial.natDegree_X_sub_C] at h
            omega
          have hU_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ U.eval y := by
            have hU_ne : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ r → 0 ≤ U.eval y := fun y hy hyr => by
              have hSy := hS y hy
              rw [hST, hTU, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C] at hSy
              have hsq : 0 < (y - r) * (y - r) := mul_self_pos.mpr (sub_ne_zero.mpr hyr)
              have : 0 ≤ ((y - r) * (y - r)) * U.eval y := by linarith
              exact nonneg_of_mul_nonneg_right this hsq
            intro y hy
            by_cases hyr : y = r
            · subst hyr
              have hlim : Filter.Tendsto (fun t : ℝ => U.eval t) (𝓝[>] r) (𝓝 (U.eval r)) :=
                (U.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
              refine ge_of_tendsto hlim ?_
              filter_upwards [Ioo_mem_nhdsGT hr_lt1] with t ht
              exact hU_ne t ⟨by linarith [ht.1], le_of_lt ht.2⟩ (ne_of_gt ht.1)
            · exact hU_ne y hy hyr
          have hih := ih U.natDegree (by omega) U hU_nn rfl
          have hfac := hasMLDecomp_X_sq_sub_sq r
          have hmul := hasMLDecomp_mul hfac hih
          have hcomp : S.comp (Polynomial.X ^ 2) =
              (Polynomial.X ^ 2 - Polynomial.C r) ^ 2 * U.comp (Polynomial.X ^ 2) := by
            rw [hST, hTU, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.sub_comp,
              Polynomial.X_comp, Polynomial.C_comp]
            ring
          rw [hcomp, show n = 2 + U.natDegree by omega]
          exact hmul
    · -- Non-real conjugate pair `z = a + i b` (`b ≠ 0`): `(X - a)² + b² ∣ S` in `ℝ[X]`
      let a : ℝ := z.re
      let b : ℝ := z.im
      let Q₂ : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
      have hQ₂_map : Q₂.map (algebraMap ℝ ℂ) =
          (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (star z)) := by
        have hsum : z + star z = ((2 * a : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [a]; ring
        have hprod : z * star z = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
          simp [a, b, sq]
        dsimp only [Q₂]
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, Complex.coe_algebraMap]
        calc
          (Polynomial.X - Polynomial.C (a : ℂ)) ^ 2 + Polynomial.C ((b ^ 2 : ℝ) : ℂ)
              = Polynomial.X ^ 2 - Polynomial.C ((2 * a : ℝ) : ℂ) * Polynomial.X +
                Polynomial.C ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
                push_cast; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
          _ = Polynomial.X ^ 2 - Polynomial.C (z + star z) * Polynomial.X +
                Polynomial.C (z * star z) := by rw [hsum, hprod]
          _ = (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (star z)) := by
                simp only [map_add, map_mul]; ring
      have hconj_root : (S.map (algebraMap ℝ ℂ)).IsRoot (star z) := by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hz ⊢
        have h1 := congrArg (starRingEnd ℂ) hz
        rw [map_zero] at h1
        have h2 : ∀ p : Polynomial ℝ,
            starRingEnd ℂ (Polynomial.aeval z p) = Polynomial.aeval (star z) p := fun p => by
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [hp, hq]
          | monomial k c => simp [Polynomial.aeval_monomial]
        simpa [h2 S] using h1
      have hne_conj : z ≠ star z := by
        intro heq
        have him := congrArg Complex.im heq
        simp at him
        exact hz_im (by linarith)
      have hdvd_C : Q₂.map (algebraMap ℝ ℂ) ∣ S.map (algebraMap ℝ ℂ) := by
        rw [hQ₂_map]
        obtain ⟨W, hW⟩ := Polynomial.dvd_iff_isRoot.mpr hz
        have hW_root : W.IsRoot (star z) := by
          rw [Polynomial.IsRoot] at hconj_root ⊢
          rw [hW, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hconj_root
          exact (mul_eq_zero.mp hconj_root).resolve_left (sub_ne_zero.mpr (Ne.symm hne_conj))
        obtain ⟨V, hV⟩ := Polynomial.dvd_iff_isRoot.mpr hW_root
        exact ⟨V, by rw [hW, hV]; ring⟩
      -- Transfer divisibility from `ℂ[X]` back to `ℝ[X]` via polynomial Euclidean division!
      have hQ₂_monic : Q₂.Monic := by
        have h1 : Q₂ = Polynomial.X ^ 2 - Polynomial.C (2 * a) * Polynomial.X +
            Polynomial.C (a ^ 2 + b ^ 2) := by
          dsimp only [Q₂]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
        rw [h1]
        have hdeg :
            (Polynomial.C (2 * a) * Polynomial.X).degree < (Polynomial.X ^ 2 : ℝ[X]).degree :=
          lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by simp)
        have hdeg2 : (Polynomial.C (a ^ 2 + b ^ 2) : ℝ[X]).degree <
            (Polynomial.X ^ 2 - Polynomial.C (2 * a) * Polynomial.X : ℝ[X]).degree := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
        exact ((Polynomial.monic_X_pow 2).sub_of_left hdeg).add_of_left hdeg2
      have hdvd_R : Q₂ ∣ S := by
        have hmod0 : (S %ₘ Q₂).map (algebraMap ℝ ℂ) = 0 := by
          rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hQ₂_monic,
            Polynomial.modByMonic_eq_zero_iff_dvd (hQ₂_monic.map _)]
          exact hdvd_C
        have hmod_R0 : S %ₘ Q₂ = 0 :=
          Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using hmod0)
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ₂_monic).mp hmod_R0
      rcases hdvd_R with ⟨U, hSU⟩
      have hU0 : U ≠ 0 := fun h0 => hS0 (by rw [hSU, h0, mul_zero])
      have hdegQ₂ : Q₂.natDegree = 2 := by
        have h1 : Q₂ = Polynomial.X ^ 2 + (Polynomial.C (-2 * a) * Polynomial.X +
            Polynomial.C (a ^ 2 + b ^ 2)) := by
          dsimp only [Q₂]; simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]; ring
        rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · rw [Polynomial.natDegree_X_pow]
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          have hlt1 : (Polynomial.C (-2 * a) * Polynomial.X).natDegree < 2 := by
            refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
            norm_num
          have hlt2 : (Polynomial.C (a ^ 2 + b ^ 2) : ℝ[X]).natDegree < 2 := by
            rw [Polynomial.natDegree_C]; norm_num
          exact max_lt hlt1 hlt2
      have hdegU : U.natDegree + 2 = n := by
        have h := Polynomial.natDegree_mul hQ₂_monic.ne_zero hU0
        rw [← hSU, hn, hdegQ₂, add_comm] at h
        exact h.symm
      have hU_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ U.eval y := fun y hy => by
        have hSy := hS y hy
        rw [hSU, Polynomial.eval_mul] at hSy
        have hQ₂_pos : 0 < Q₂.eval y := by
          dsimp only [Q₂]; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hz_im
          linarith [sq_nonneg (y - a)]
        exact nonneg_of_mul_nonneg_right hSy hQ₂_pos
      have hih := ih U.natDegree (by omega) U hU_nn rfl
      have hfac := hasMLDecomp_quadratic_pair a b
      have hmul := hasMLDecomp_mul hfac hih
      have hcomp : S.comp (Polynomial.X ^ 2) =
          ((Polynomial.X ^ 2 - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) *
            U.comp (Polynomial.X ^ 2) := by
        rw [hSU, Polynomial.mul_comp]
        congr 1
        dsimp only [Q₂]
        simp [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.sub_comp]
      rw [hcomp, show n = 2 + U.natDegree by omega]
      exact hmul

/-- **Markov–Lukács Complementary Polynomial Theorem** (GSLW Theorem 4):
Every real polynomial `A` of degree `≤ d` and definite parity `d mod 2` with `|A(x)| ≤ 1` on
`[-1, 1]` admits real polynomials `B, Q` of degrees `≤ d, d - 1` and parities `d, d - 1 mod 2`
satisfying `A² + B² + (1 - X²) Q² = 1`. -/
public theorem exists_complementary_real_poly {d : ℕ} {A : Polynomial ℝ}
    (hAd : ∀ k, d < k → A.coeff k = 0)
    (hAp : HasParity A d)
    (hAbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |A.eval x| ≤ 1) :
    ∃ B Q : Polynomial ℝ,
      (∀ k, d < k → B.coeff k = 0) ∧
      (∀ k, d ≤ k → Q.coeff k = 0) ∧
      HasParity B d ∧
      (d = 0 ∨ HasParity Q (d - 1)) ∧
      A ^ 2 + B ^ 2 + (1 - Polynomial.X ^ 2) * Q ^ 2 = 1 := by
  let R : Polynomial ℝ := 1 - A ^ 2
  have hRd : ∀ k, 2 * d < k → R.coeff k = 0 := by
    intro k hk
    dsimp only [R]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, sq, Polynomial.coeff_mul]
    have h0 : ∑ x ∈ Finset.antidiagonal k, A.coeff x.1 * A.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h : d < x.1
      · rw [hAd x.1 h, zero_mul]
      · rw [hAd x.2 (by omega), mul_zero]
    rw [h0, sub_zero]; split_ifs <;> first | omega | rfl
  have hReven : ∀ k, k % 2 = 1 → R.coeff k = 0 := by
    intro k hk
    dsimp only [R]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, sq, Polynomial.coeff_mul]
    have h0 : ∑ x ∈ Finset.antidiagonal k, A.coeff x.1 * A.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h : x.1 % 2 = d % 2
      · rw [hAp x.2 (by omega), mul_zero]
      · rw [hAp x.1 h, zero_mul]
    rw [h0, sub_zero]; split_ifs <;> first | omega | rfl
  -- Define `S(y) = ∑_{j=0}^d R.coeff (2*j) * y^j`, so `S(X²) = R` and `S.natDegree ≤ d`
  let S : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (R.coeff (2 * j))
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (k : ℕ),
      (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
    intro s f k
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp only [Finset.sum_cons, Polynomial.coeff_add, ih]
  have hS_comp : S.comp (Polynomial.X ^ 2) = R := by
    ext k
    have hS_eval : S.comp (Polynomial.X ^ 2) =
        ∑ j ∈ Finset.range (d + 1), Polynomial.monomial (2 * j) (R.coeff (2 * j)) := by
      dsimp only [S]
      have hcomp_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
          (∑ j ∈ s, f j).comp (Polynomial.X ^ 2) = ∑ j ∈ s, (f j).comp (Polynomial.X ^ 2) := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp only [Finset.sum_cons, Polynomial.add_comp, ih]
      rw [hcomp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hS_eval, hcoeff_sum]
    by_cases hk_even : k % 2 = 0
    · by_cases hkd : k ≤ 2 * d
      · have hj : k / 2 ∈ Finset.range (d + 1) := by rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single (k / 2)]
        · have h2 : 2 * (k / 2) = k := by omega
          rw [h2, Polynomial.coeff_monomial_same]
        · intro j _ hjk
          exact Polynomial.coeff_monomial_of_ne _ (by omega)
        · intro h; exact (h hj).elim
      · rw [hRd k (by omega)]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        exact Polynomial.coeff_monomial_of_ne _ (by omega)
    · rw [hReven k (by omega)]
      refine Finset.sum_eq_zero fun j _ => ?_
      exact Polynomial.coeff_monomial_of_ne _ (by omega)
  have hS_deg : S.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    dsimp only [S]
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact Polynomial.coeff_monomial_of_ne _ (by omega)
  have hS_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ S.eval y := fun y hy => by
    let x : ℝ := Real.sqrt y
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.mpr hy.2⟩
    have hx2 : x ^ 2 = y := Real.sq_sqrt hy.1
    have hcomp := congrArg (fun P => Polynomial.eval x P) hS_comp
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hx2] at hcomp
    rw [hcomp]
    dsimp only [R]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
    have hle := hAbnd x hx_mem
    nlinarith [sq_abs (A.eval x), abs_nonneg (A.eval x)]
  have hML := hasMLDecomp_le hS_deg (hasMLDecomp_comp_X_sq S hS_nn)
  rw [hS_comp] at hML
  rcases hML with ⟨B, Q, hBd, hQd, hBp, hQp, hR⟩
  refine ⟨B, Q, hBd, hQd, hBp, hQp, ?_⟩
  dsimp only [R] at hR
  linear_combination -hR

end MarkovLukacs

end Papers.arxiv_2406_03972
