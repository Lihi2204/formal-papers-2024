module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxiang Chen, Meng Li, Xiaoming Sun,
   "Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices",
   arXiv:2410.04924, https://arxiv.org/abs/2410.04924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Yoder–Low–Chuang Fixed-Point Quantum Search via QSP Peeling

This module provides a self-contained, standard-Lean-axioms proof of the Yoder–Low–Chuang (2014)
fixed-point quantum search theorem used in Section 4.2 of `arXiv:2410.04924` (`main.tex:537-554`).

## Main definitions

- `yoderCsub`, `yoderQsub`, `yoderStep`, `yoderProduct`: the `2 × 2` reflections `C_sub(α)`,
  `Q_sub(β)`, single iteration `C_sub(α) Q_sub(β)`, and `m`-step product.

## Main results

- `yoder_fixed_point_search`: for every `m : ℕ` and `δ ∈ (0, 1)`, letting `L = 2m + 1` and
  `γ = (cosh (arcosh (1 / δ) / L))⁻¹`, there exist phase angles `α, β : Fin m → ℝ` such that for
  all real `(a, b)` with `a² + b² = 1` and `|b| ≤ γ`, the unmarked amplitude after `m` steps
  satisfies `‖(yoderProduct a b m α β *ᵥ ![↑a, ↑b]) 1‖² ≤ δ²`.
- `tanh_le_self_of_nonneg`, `arcosh_lt_log_two_mul`: elementary real inequalities used to convert
  the Chebyshev threshold into the query complexity bound of Theorem 1.
-/

public section

namespace Papers.arxiv_2410_04924

open Complex Polynomial
open scoped BigOperators Matrix

section YoderMatrices

/-- The `2 × 2` reflection `C_sub(α) = (1 - e^{-iα}) |s⟩⟨s| - I₂` for `|s⟩ = (a, b)^⊤`
(`main.tex:486`). -/
noncomputable def yoderCsub (a b α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  !![c * ((a : ℂ) * (a : ℂ)) - 1, c * ((a : ℂ) * (b : ℂ));
     c * ((a : ℂ) * (b : ℂ)), c * ((b : ℂ) * (b : ℂ)) - 1]

/-- The `2 × 2` phase oracle `Q_sub(β) = diag(e^{iβ}, 1)` (`main.tex:487`). -/
noncomputable def yoderQsub (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (β : ℂ)), 0; 0, 1]

/-- One Yoder–Low–Chuang iteration `G(α, β) = C_sub(α) Q_sub(β)`. -/
noncomputable def yoderStep (a b α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  yoderCsub a b α * yoderQsub β

/-- The `m`-step product `G(α_{m-1}, β_{m-1}) ⋯ G(α_0, β_0)`. -/
noncomputable def yoderProduct (a b : ℝ) :
    (m : ℕ) → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _, _ => 1
  | m + 1, α, β =>
      yoderStep a b (α (Fin.last m)) (β (Fin.last m)) *
        yoderProduct a b m (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc)

@[simp]
theorem yoderProduct_zero (a b : ℝ) (α β : Fin 0 → ℝ) :
    yoderProduct a b 0 α β = 1 := by
  unfold yoderProduct; rfl

theorem yoderProduct_succ (a b : ℝ) (m : ℕ) (α β : Fin (m + 1) → ℝ) :
    yoderProduct a b (m + 1) α β =
      yoderStep a b (α (Fin.last m)) (β (Fin.last m)) *
        yoderProduct a b m (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc) := by
  rfl

theorem yoderCsub_zero (a b : ℝ) : yoderCsub a b 0 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yoderCsub]

theorem yoderQsub_zero : yoderQsub 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yoderQsub]

theorem yoderCsub_mul_neg (a b α : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    yoderCsub a b α * yoderCsub a b (-α) = 1 := by
  have habc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hexp : Complex.exp (-Complex.I * (α : ℂ)) *
      Complex.exp (-Complex.I * ((-α : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg]
    have : -Complex.I * (α : ℂ) + -Complex.I * -(α : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  set c₁ : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  set c₂ : ℂ := 1 - Complex.exp (-Complex.I * ((-α : ℝ) : ℂ))
  have hc : c₁ * c₂ - c₁ - c₂ = 0 := by
    dsimp only [c₁, c₂]
    linear_combination hexp
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [yoderCsub, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq]
    change (c₁ * (↑a * ↑a) - 1) * (c₂ * (↑a * ↑a) - 1) +
        (c₁ * (↑a * ↑b)) * (c₂ * (↑a * ↑b)) = 1
    linear_combination (↑a ^ 2 * c₁ * c₂) * habc + (↑a ^ 2) * hc
  · simp only [yoderCsub, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (c₁ * (↑a * ↑a) - 1) * (c₂ * (↑a * ↑b)) +
        (c₁ * (↑a * ↑b)) * (c₂ * (↑b * ↑b) - 1) = 0
    linear_combination (↑a * ↑b * c₁ * c₂) * habc + (↑a * ↑b) * hc
  · simp only [yoderCsub, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (c₁ * (↑a * ↑b)) * (c₂ * (↑a * ↑a) - 1) +
        (c₁ * (↑b * ↑b) - 1) * (c₂ * (↑a * ↑b)) = 0
    linear_combination (↑a * ↑b * c₁ * c₂) * habc + (↑a * ↑b) * hc
  · simp only [yoderCsub, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq]
    change (c₁ * (↑a * ↑b)) * (c₂ * (↑a * ↑b)) +
        (c₁ * (↑b * ↑b) - 1) * (c₂ * (↑b * ↑b) - 1) = 1
    linear_combination (↑b ^ 2 * c₁ * c₂) * habc + (↑b ^ 2) * hc

theorem yoderQsub_mul_neg (β : ℝ) : yoderQsub β * yoderQsub (-β) = 1 := by
  have hexp : Complex.exp (Complex.I * (β : ℂ)) *
      Complex.exp (-(Complex.I * (β : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [yoderQsub, Matrix.mul_apply, Fin.sum_univ_two, hexp]
  · simp [yoderQsub, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [yoderQsub, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [yoderQsub, Matrix.mul_apply, Fin.sum_univ_two]

theorem yoderStep_mul_inv (a b α β : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    yoderStep a b α β * (yoderQsub (-β) * yoderCsub a b (-α)) = 1 := by
  unfold yoderStep
  calc yoderCsub a b α * yoderQsub β * (yoderQsub (-β) * yoderCsub a b (-α))
      = yoderCsub a b α * (yoderQsub β * yoderQsub (-β)) * yoderCsub a b (-α) := by
          simp only [Matrix.mul_assoc]
    _ = yoderCsub a b α * yoderCsub a b (-α) := by rw [yoderQsub_mul_neg, Matrix.mul_one]
    _ = 1 := yoderCsub_mul_neg a b α hab

theorem yoderCsub_mulVec_s (a b α : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    yoderCsub a b α *ᵥ ![(a : ℂ), (b : ℂ)] =
      (-Complex.exp (-Complex.I * (α : ℂ))) • ![(a : ℂ), (b : ℂ)] := by
  have habc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hneg : -Complex.I * (α : ℂ) = -(Complex.I * (α : ℂ)) := by ring
  ext i
  fin_cases i <;>
    simp [yoderCsub, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hneg]
  · linear_combination (↑a * (1 - Complex.exp (-(Complex.I * ↑α)))) * habc
  · linear_combination (↑b * (1 - Complex.exp (-(Complex.I * ↑α)))) * habc

theorem yoderStep_eq (a b α β : ℝ) :
    yoderStep a b α β = yoderCsub a b α * yoderQsub β := by
  unfold yoderStep; rfl

theorem yoderCsub_entries (a b α : ℝ) :
    let c : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
    yoderCsub a b α 0 0 = c * ((a : ℂ) * (a : ℂ)) - 1 ∧
    yoderCsub a b α 0 1 = c * ((a : ℂ) * (b : ℂ)) ∧
    yoderCsub a b α 1 0 = c * ((a : ℂ) * (b : ℂ)) ∧
    yoderCsub a b α 1 1 = c * ((b : ℂ) * (b : ℂ)) - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [yoderCsub]

theorem yoderQsub_entries (β : ℝ) :
    yoderQsub β 0 0 = Complex.exp (Complex.I * (β : ℂ)) ∧
    yoderQsub β 0 1 = 0 ∧
    yoderQsub β 1 0 = 0 ∧
    yoderQsub β 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [yoderQsub]

end YoderMatrices

section QSPPeeling

/-- Entrywise complex conjugation of a polynomial in `ℂ[X]`. -/
private noncomputable def starPoly (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

private lemma starPoly_coeff (p : ℂ[X]) (k : ℕ) : (starPoly p).coeff k = star (p.coeff k) := by
  simp [starPoly]

private lemma starPoly_add (p q : ℂ[X]) : starPoly (p + q) = starPoly p + starPoly q :=
  Polynomial.map_add _

private lemma starPoly_sub (p q : ℂ[X]) : starPoly (p - q) = starPoly p - starPoly q :=
  Polynomial.map_sub _

private lemma starPoly_mul (p q : ℂ[X]) : starPoly (p * q) = starPoly p * starPoly q :=
  Polynomial.map_mul _

private lemma starPoly_C (c : ℂ) : starPoly (C c) = C (star c) :=
  Polynomial.map_C _

private lemma starPoly_X : starPoly X = X :=
  Polynomial.map_X _

private lemma starPoly_one : starPoly 1 = 1 :=
  Polynomial.map_one _

private lemma starPoly_pow (p : ℂ[X]) (n : ℕ) : starPoly (p ^ n) = starPoly p ^ n :=
  Polynomial.map_pow _ _

private lemma starPoly_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    starPoly (∏ i ∈ s, f i) = ∏ i ∈ s, starPoly (f i) :=
  Polynomial.map_prod _ _ _

private lemma coeff_X_mul_eq (p : ℂ[X]) (k : ℕ) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp

private lemma complex_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast; rfl

/-- A valid degree-`m` QSP polynomial pair `(Q, B)` representing a state
`![a * Q(b), B(b)]` on the unit circle `a² + b² = 1`. -/
private structure IsQspPair (m : ℕ) (Q B : ℂ[X]) : Prop where
  Q_even : ∀ k, Odd k → Q.coeff k = 0
  Q_deg : ∀ k, 2 * m < k → Q.coeff k = 0
  B_odd : ∀ k, Even k → B.coeff k = 0
  B_deg : ∀ k, 2 * m + 1 < k → B.coeff k = 0
  unitary : (1 - X ^ 2) * (Q * starPoly Q) + B * starPoly B = 1
  lead_eq : Q.coeff (2 * m) = B.coeff (2 * m + 1)

private lemma coeff_mul_top {p q : ℂ[X]} {d₁ d₂ : ℕ}
    (hp : ∀ k, d₁ < k → p.coeff k = 0) (hq : ∀ k, d₂ < k → q.coeff k = 0) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d₁, d₂)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hne' : i ≠ d₁ ∨ j ≠ d₂ := by
      by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
    by_cases hi : d₁ < i
    · rw [hp i hi, zero_mul]
    · have hj : d₂ < j := by omega
      rw [hq j hj, mul_zero]
  · intro h
    exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)

private lemma coeff_mul_above {p q : ℂ[X]} {d₁ d₂ k : ℕ}
    (hp : ∀ j, d₁ < j → p.coeff j = 0) (hq : ∀ j, d₂ < j → q.coeff j = 0)
    (hk : d₁ + d₂ < k) : (p * q).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : d₁ < x.1
  · rw [hp x.1 h1, zero_mul]
  · have h2 : d₂ < x.2 := by omega
    rw [hq x.2 h2, mul_zero]

private lemma coeff_mul_top_sub_two {p q : ℂ[X]} {d : ℕ} (hd : 2 ≤ d)
    (hp : ∀ k, d < k → p.coeff k = 0) (hq : ∀ k, d < k → q.coeff k = 0)
    (hp_par : p.coeff (d - 1) = 0) :
    (p * q).coeff (2 * d - 2) = p.coeff d * q.coeff (d - 2) + p.coeff (d - 2) * q.coeff d := by
  rw [Polynomial.coeff_mul]
  have hmem1 : (d, d - 2) ∈ Finset.antidiagonal (2 * d - 2) :=
    Finset.mem_antidiagonal.mpr (by omega)
  have hmem2 : (d - 2, d) ∈ Finset.antidiagonal (2 * d - 2) :=
    Finset.mem_antidiagonal.mpr (by omega)
  have hne12 : (d, d - 2) ≠ (d - 2, d) := by
    intro h; have := congrArg Prod.fst h; omega
  rw [← Finset.sum_subset (show ({(d, d - 2), (d - 2, d)} : Finset (ℕ × ℕ)) ⊆
      Finset.antidiagonal (2 * d - 2) by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)]
  · rw [Finset.sum_pair hne12]
  · intro x hx hxnot
    rw [Finset.mem_antidiagonal] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    by_cases h1 : d < x.1
    · rw [hp x.1 h1, zero_mul]
    · by_cases h2 : d < x.2
      · rw [hq x.2 h2, mul_zero]
      · have hx1 : x.1 = d - 1 := by
          have hne_d : x.1 ≠ d := fun h ↦ hxnot.1 (Prod.ext h (by omega))
          have hne_d2 : x.1 ≠ d - 2 := fun h ↦ hxnot.2 (Prod.ext h (by omega))
          omega
        rw [hx1, hp_par, zero_mul]

private lemma coeff_one_sub_X_sq_mul (p : ℂ[X]) (k : ℕ) (hk : 2 ≤ k) :
    ((1 - X ^ 2) * p).coeff k = p.coeff k - p.coeff (k - 2) := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  rw [ite_eq_left hk]

private lemma exists_exp_I_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) = z := by
  refine ⟨Complex.arg z, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

private lemma inv_step_eval {a b α β : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (Q B : ℂ[X]) :
    let c' : ℂ := 1 - Complex.exp (Complex.I * (α : ℂ))
    let D : ℂ[X] := (1 - X ^ 2) * Q + X * B
    let Q₁ : ℂ[X] := C c' * D - Q
    let B₁ : ℂ[X] := C c' * X * D - B
    let Q' : ℂ[X] := C (Complex.exp (-Complex.I * (β : ℂ))) * Q₁
    yoderStep a b α β *ᵥ ![(a : ℂ) * Q'.eval (b : ℂ), B₁.eval (b : ℂ)] =
      ![(a : ℂ) * Q.eval (b : ℂ), B.eval (b : ℂ)] := by
  dsimp only
  have habc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have h1b2 : 1 - (b : ℂ) ^ 2 = (a : ℂ) ^ 2 := by linear_combination -habc
  have hinv : (yoderQsub (-β) * yoderCsub a b (-α)) *ᵥ
      ![(a : ℂ) * Q.eval (b : ℂ), B.eval (b : ℂ)] =
      ![(a : ℂ) * (C (Complex.exp (-Complex.I * (β : ℂ))) *
        (C (1 - Complex.exp (Complex.I * (α : ℂ))) *
          ((1 - X ^ 2) * Q + X * B) - Q)).eval (b : ℂ),
        (C (1 - Complex.exp (Complex.I * (α : ℂ))) * X *
          ((1 - X ^ 2) * Q + X * B) - B).eval (b : ℂ)] := by
    rw [← Matrix.mulVec_mulVec]
    have hD : (a : ℂ) * ((a : ℂ) * Q.eval (b : ℂ)) + (b : ℂ) * B.eval (b : ℂ) =
        ((1 - X ^ 2) * Q + X * B).eval (b : ℂ) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, h1b2]
      ring
    have hexpβ : Complex.I * (-(β : ℂ)) = -(Complex.I * (β : ℂ)) := by ring
    have hexpβ' : -Complex.I * (β : ℂ) = -(Complex.I * (β : ℂ)) := by ring
    ext i
    fin_cases i
    · change (yoderQsub (-β) *ᵥ (yoderCsub a b (-α) *ᵥ
          ![(a : ℂ) * Q.eval (b : ℂ), B.eval (b : ℂ)])) 0 = _
      simp [yoderQsub, yoderCsub, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hexpβ, hexpβ']
      linear_combination (Complex.exp (-(Complex.I * (β : ℂ))) * (a : ℂ) *
        (1 - Complex.exp (Complex.I * (α : ℂ))) * Q.eval (b : ℂ)) * habc
    · change (yoderQsub (-β) *ᵥ (yoderCsub a b (-α) *ᵥ
          ![(a : ℂ) * Q.eval (b : ℂ), B.eval (b : ℂ)])) 1 = _
      simp [yoderQsub, yoderCsub, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination ((1 - Complex.exp (Complex.I * (α : ℂ))) * (b : ℂ) *
        Q.eval (b : ℂ)) * habc
  rw [← hinv, Matrix.mulVec_mulVec, yoderStep_mul_inv a b α β hab, Matrix.one_mulVec]

private lemma qsp_peel_step {m : ℕ} {Q B : ℂ[X]} (h : IsQspPair (m + 1) Q B) :
    ∃ (α β : ℝ) (Q' B' : ℂ[X]), IsQspPair m Q' B' ∧
      ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
        yoderStep a b α β *ᵥ ![(a : ℂ) * Q'.eval (b : ℂ), B'.eval (b : ℂ)] =
          ![(a : ℂ) * Q.eval (b : ℂ), B.eval (b : ℂ)] := by
  have hlead_eq : Q.coeff (2 * m + 2) = B.coeff (2 * m + 3) := h.lead_eq
  set D : ℂ[X] := (1 - X ^ 2) * Q + X * B
  have hD_even : ∀ k, Odd k → D.coeff k = 0 := by
    intro k hk
    have hk_ne : k ≠ 0 := by rcases hk with ⟨r, rfl⟩; omega
    have hD_coeff : D.coeff k = Q.coeff k - (if 2 ≤ k then Q.coeff (k - 2) else 0) +
        B.coeff (k - 1) := by
      dsimp only [D]
      rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul', coeff_X_mul_eq]
      simp [hk_ne]
    rw [hD_coeff, h.Q_even k hk]
    have hkm1 : Even (k - 1) := by rcases hk with ⟨r, rfl⟩; exact ⟨r, by omega⟩
    rw [h.B_odd (k - 1) hkm1]
    split_ifs with h2
    · have hkm2 : Odd (k - 2) := by rcases hk with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
      rw [h.Q_even (k - 2) hkm2]; ring
    · ring
  have hD_deg : ∀ k, 2 * m + 2 < k → D.coeff k = 0 := by
    intro k hk
    have hk2 : 2 ≤ k := by omega
    have hk1 : k ≠ 0 := by omega
    dsimp only [D]
    rw [Polynomial.coeff_add, coeff_one_sub_X_sq_mul Q k hk2, coeff_X_mul_eq, ite_eq_right hk1]
    rw [h.Q_deg k (by omega)]
    by_cases hk4 : k = 2 * m + 4
    · subst hk4
      have h1 : 2 * m + 4 - 2 = 2 * m + 2 := by omega
      have h2 : 2 * m + 4 - 1 = 2 * m + 3 := by omega
      rw [h1, h2, hlead_eq]; ring
    · by_cases hk3 : k = 2 * m + 3
      · subst hk3
        have h1 : 2 * m + 3 - 2 = 2 * m + 1 := by omega
        have h2 : 2 * m + 3 - 1 = 2 * m + 2 := by omega
        rw [h1, h2, h.Q_even (2 * m + 1) ⟨m, by omega⟩, h.B_odd (2 * m + 2) ⟨m + 1, by omega⟩]
        ring
      · rw [h.Q_deg (k - 2) (by omega), h.B_deg (k - 1) (by omega)]; ring
  have hD_top : D.coeff (2 * m + 2) =
      Q.coeff (2 * m + 2) - Q.coeff (2 * m) + B.coeff (2 * m + 1) := by
    dsimp only [D]
    rw [Polynomial.coeff_add, coeff_one_sub_X_sq_mul Q (2 * m + 2) (by omega),
      coeff_X_mul_eq, ite_eq_right (by omega : 2 * m + 2 ≠ 0)]
    have h1 : 2 * m + 2 - 2 = 2 * m := by omega
    have h2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [h1, h2]
  set q : ℂ := Q.coeff (2 * m + 2)
  set d : ℂ := D.coeff (2 * m + 2)
  have hα_ex : ∃ α : ℝ, (1 - Complex.exp (Complex.I * (α : ℂ))) * d = q := by
    by_cases hq : q = 0
    · refine ⟨0, ?_⟩; simp [hq]
    · have hcoeff4 : ((1 - X ^ 2) * (Q * starPoly Q) + B * starPoly B).coeff (4 * m + 4) = 0 := by
        rw [h.unitary, Polynomial.coeff_one]
        rw [ite_eq_right (by omega : 4 * m + 4 ≠ 0)]
      have hQstar_deg : ∀ k, 2 * m + 2 < k → (starPoly Q).coeff k = 0 := fun k hk ↦ by
        rw [starPoly_coeff, h.Q_deg k hk, star_zero]
      have hBstar_deg : ∀ k, 2 * m + 3 < k → (starPoly B).coeff k = 0 := fun k hk ↦ by
        rw [starPoly_coeff, h.B_deg k hk, star_zero]
      have hQQ_top : (Q * starPoly Q).coeff (4 * m + 4) = q * star q := by
        have := coeff_mul_top (d₁ := 2 * m + 2) (d₂ := 2 * m + 2) h.Q_deg hQstar_deg
        rw [show 2 * m + 2 + (2 * m + 2) = 4 * m + 4 by omega, starPoly_coeff] at this
        exact this
      have hQQ_sub : (Q * starPoly Q).coeff (4 * m + 2) =
          q * star (Q.coeff (2 * m)) + Q.coeff (2 * m) * star q := by
        have := coeff_mul_top_sub_two (d := 2 * m + 2) (by omega) h.Q_deg hQstar_deg
          (h.Q_even (2 * m + 1) ⟨m, by omega⟩)
        rw [show 2 * (2 * m + 2) - 2 = 4 * m + 2 by omega,
          show 2 * m + 2 - 2 = 2 * m by omega, starPoly_coeff, starPoly_coeff] at this
        exact this
      have hBB_sub : (B * starPoly B).coeff (4 * m + 4) =
          q * star (B.coeff (2 * m + 1)) + B.coeff (2 * m + 1) * star q := by
        have := coeff_mul_top_sub_two (d := 2 * m + 3) (by omega) h.B_deg hBstar_deg
          (h.B_odd (2 * m + 2) ⟨m + 1, by omega⟩)
        rw [show 2 * (2 * m + 3) - 2 = 4 * m + 4 by omega,
          show 2 * m + 3 - 2 = 2 * m + 1 by omega, starPoly_coeff, starPoly_coeff,
          ← hlead_eq] at this
        exact this
      rw [Polynomial.coeff_add, coeff_one_sub_X_sq_mul _ (4 * m + 4) (by omega),
        show 4 * m + 4 - 2 = 4 * m + 2 by omega, hQQ_top, hQQ_sub, hBB_sub] at hcoeff4
      have hqd : q * star d + star q * d = q * star q := by
        have hd_eq : d = q - Q.coeff (2 * m) + B.coeff (2 * m + 1) := hD_top
        rw [hd_eq, star_add, star_sub]
        linear_combination hcoeff4
      have hd_ne : d ≠ 0 := by
        intro hd0
        rw [hd0, star_zero, mul_zero, mul_zero, add_zero] at hqd
        have hqnorm : ‖q‖ ^ 2 = 0 := by
          exact_mod_cast (complex_norm_sq_eq_mul_star q).trans hqd.symm
        exact hq (norm_eq_zero.mp (sq_eq_zero_iff.mp hqnorm))
      have hnorm : ‖1 - q / d‖ = 1 := by
        have hsq : ‖1 - q / d‖ ^ 2 = 1 := by
          have hsd : star d ≠ 0 := star_ne_zero.mpr hd_ne
          have h2 : (1 - q / d) * star (1 - q / d) = 1 := by
            rw [star_sub, star_one, star_div₀]
            field_simp [hd_ne, hsd]
            linear_combination -hqd
          exact_mod_cast (complex_norm_sq_eq_mul_star (1 - q / d)).trans h2
        nlinarith [norm_nonneg (1 - q / d)]
      obtain ⟨α, hα⟩ := exists_exp_I_eq_of_norm_eq_one hnorm
      refine ⟨α, ?_⟩
      rw [hα]
      field_simp [hd_ne]
      ring
  obtain ⟨α, hα⟩ := hα_ex
  set c' : ℂ := 1 - Complex.exp (Complex.I * (α : ℂ))
  set Q₁ : ℂ[X] := C c' * D - Q
  set B₁ : ℂ[X] := C c' * X * D - B
  have hQ₁_even : ∀ k, Odd k → Q₁.coeff k = 0 := by
    intro k hk
    simp only [Q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [hD_even k hk, h.Q_even k hk]; ring
  have hB₁_odd : ∀ k, Even k → B₁.coeff k = 0 := by
    intro k hk
    simp only [B₁, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_X_mul_eq]
    rw [h.B_odd k hk]
    split_ifs with h0
    · ring
    · have hkm1 : Odd (k - 1) := by rcases hk with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
      rw [hD_even (k - 1) hkm1]; ring
  have hQ₁_deg : ∀ k, 2 * m < k → Q₁.coeff k = 0 := by
    intro k hk
    by_cases hk2 : k = 2 * m + 2
    · subst hk2
      simp only [Q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      exact sub_eq_zero.mpr hα
    · by_cases hk1 : k = 2 * m + 1
      · subst hk1; exact hQ₁_even (2 * m + 1) ⟨m, by omega⟩
      · simp only [Q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [hD_deg k (by omega), h.Q_deg k (by omega)]; ring
  have hB₁_deg : ∀ k, 2 * m + 1 < k → B₁.coeff k = 0 := by
    intro k hk
    by_cases hk3 : k = 2 * m + 3
    · subst hk3
      simp only [B₁, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_X_mul_eq]
      rw [ite_eq_right (by omega : 2 * m + 3 ≠ 0), show 2 * m + 3 - 1 = 2 * m + 2 by omega,
        ← hlead_eq]
      exact sub_eq_zero.mpr hα
    · by_cases hk2 : k = 2 * m + 2
      · subst hk2; exact hB₁_odd (2 * m + 2) ⟨m + 1, by omega⟩
      · simp only [B₁, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_X_mul_eq]
        rw [ite_eq_right (by omega : k ≠ 0)]
        rw [hD_deg (k - 1) (by omega), h.B_deg k (by omega)]; ring
  have hc'_id : c' * star c' - c' - star c' = 0 := by
    dsimp only [c']
    have hprod : Complex.exp (Complex.I * (α : ℂ)) *
        star (Complex.exp (Complex.I * (α : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have : Complex.I * (α : ℂ) + (starRingEnd ℂ) (Complex.I * (α : ℂ)) = 0 := by
        simp [Complex.conj_I]
      rw [this, Complex.exp_zero]
    rw [star_sub, star_one]
    linear_combination hprod
  have hQ₁B₁_unitary : (1 - X ^ 2) * (Q₁ * starPoly Q₁) + B₁ * starPoly B₁ = 1 := by
    have hDstar : starPoly D = (1 - X ^ 2) * starPoly Q + X * starPoly B := by
      dsimp only [D]
      simp only [starPoly_add, starPoly_mul, starPoly_sub, starPoly_one, starPoly_pow, starPoly_X]
    have hQ₁star : starPoly Q₁ = C (star c') * starPoly D - starPoly Q := by
      dsimp only [Q₁]
      simp only [starPoly_sub, starPoly_mul, starPoly_C]
    have hB₁star : starPoly B₁ = C (star c') * X * starPoly D - starPoly B := by
      dsimp only [B₁]
      simp only [starPoly_sub, starPoly_mul, starPoly_C, starPoly_X]
    have hC_zero : C (c' * star c' - c' - star c') = (0 : ℂ[X]) := by rw [hc'_id, map_zero]
    have hC_expand : C c' * C (star c') - C c' - C (star c') = 0 := by
      rw [← map_mul, ← map_sub, ← map_sub]; exact hC_zero
    have hD_def : D = (1 - X ^ 2) * Q + X * B := rfl
    calc (1 - X ^ 2) * (Q₁ * starPoly Q₁) + B₁ * starPoly B₁
        = (C c' * C (star c') - C c' - C (star c')) * (D * starPoly D) +
            ((1 - X ^ 2) * (Q * starPoly Q) + B * starPoly B) := by
            rw [hQ₁star, hB₁star]
            dsimp only [Q₁, B₁]
            rw [hDstar, hD_def]
            ring
      _ = 1 := by rw [hC_expand, zero_mul, zero_add, h.unitary]
  have hlead_norm : ‖Q₁.coeff (2 * m)‖ = ‖B₁.coeff (2 * m + 1)‖ := by
    have hcoeff2 : ((1 - X ^ 2) * (Q₁ * starPoly Q₁) + B₁ * starPoly B₁).coeff (4 * m + 2) = 0 := by
      rw [hQ₁B₁_unitary, Polynomial.coeff_one, ite_eq_right (by omega : 4 * m + 2 ≠ 0)]
    have hQ₁star_deg : ∀ k, 2 * m < k → (starPoly Q₁).coeff k = 0 := fun k hk ↦ by
      rw [starPoly_coeff, hQ₁_deg k hk, star_zero]
    have hB₁star_deg : ∀ k, 2 * m + 1 < k → (starPoly B₁).coeff k = 0 := fun k hk ↦ by
      rw [starPoly_coeff, hB₁_deg k hk, star_zero]
    have hQ₁_above : (Q₁ * starPoly Q₁).coeff (4 * m + 2) = 0 :=
      coeff_mul_above hQ₁_deg hQ₁star_deg (by omega)
    have hQ₁_top : (Q₁ * starPoly Q₁).coeff (4 * m) =
        Q₁.coeff (2 * m) * star (Q₁.coeff (2 * m)) := by
      have := coeff_mul_top (d₁ := 2 * m) (d₂ := 2 * m) hQ₁_deg hQ₁star_deg
      rw [show 2 * m + 2 * m = 4 * m by omega, starPoly_coeff] at this
      exact this
    have hB₁_top : (B₁ * starPoly B₁).coeff (4 * m + 2) =
        B₁.coeff (2 * m + 1) * star (B₁.coeff (2 * m + 1)) := by
      have := coeff_mul_top (d₁ := 2 * m + 1) (d₂ := 2 * m + 1) hB₁_deg hB₁star_deg
      rw [show 2 * m + 1 + (2 * m + 1) = 4 * m + 2 by omega, starPoly_coeff] at this
      exact this
    rw [Polynomial.coeff_add, coeff_one_sub_X_sq_mul _ (4 * m + 2) (by omega),
      show 4 * m + 2 - 2 = 4 * m by omega, hQ₁_above, hQ₁_top, hB₁_top] at hcoeff2
    have hsq_eq : Q₁.coeff (2 * m) * star (Q₁.coeff (2 * m)) =
        B₁.coeff (2 * m + 1) * star (B₁.coeff (2 * m + 1)) := by linear_combination -hcoeff2
    have hnorm_sq : ‖Q₁.coeff (2 * m)‖ ^ 2 = ‖B₁.coeff (2 * m + 1)‖ ^ 2 := by
      exact_mod_cast (complex_norm_sq_eq_mul_star _).trans
        (hsq_eq.trans (complex_norm_sq_eq_mul_star _).symm)
    nlinarith [norm_nonneg (Q₁.coeff (2 * m)), norm_nonneg (B₁.coeff (2 * m + 1))]
  have hβ_ex : ∃ β : ℝ,
      Complex.exp (-Complex.I * (β : ℂ)) * Q₁.coeff (2 * m) = B₁.coeff (2 * m + 1) := by
    by_cases hq1 : Q₁.coeff (2 * m) = 0
    · have hb1 : B₁.coeff (2 * m + 1) = 0 := by
        rw [hq1, norm_zero] at hlead_norm
        exact norm_eq_zero.mp hlead_norm.symm
      exact ⟨0, by simp [hq1, hb1]⟩
    · have hnorm_div : ‖B₁.coeff (2 * m + 1) / Q₁.coeff (2 * m)‖ = 1 := by
        rw [norm_div, ← hlead_norm, div_self (norm_ne_zero_iff.mpr hq1)]
      obtain ⟨θ, hθ⟩ := exists_exp_I_eq_of_norm_eq_one hnorm_div
      refine ⟨-θ, ?_⟩
      have heq : -Complex.I * ((-θ : ℝ) : ℂ) = Complex.I * (θ : ℂ) := by push_cast; ring
      rw [heq, hθ, div_mul_cancel₀ _ hq1]
  obtain ⟨β, hβ⟩ := hβ_ex
  set Q' : ℂ[X] := C (Complex.exp (-Complex.I * (β : ℂ))) * Q₁
  refine ⟨α, β, Q', B₁, ?_, fun a b hab ↦ inv_step_eval hab Q B⟩
  refine ⟨?_, ?_, hB₁_odd, hB₁_deg, ?_, ?_⟩
  · intro k hk; simp only [Q', Polynomial.coeff_C_mul, hQ₁_even k hk, mul_zero]
  · intro k hk; simp only [Q', Polynomial.coeff_C_mul, hQ₁_deg k hk, mul_zero]
  · have hphase : C (Complex.exp (-Complex.I * (β : ℂ))) *
        C (star (Complex.exp (-Complex.I * (β : ℂ)))) = 1 := by
      rw [← map_mul]
      have h1 : Complex.exp (-Complex.I * (β : ℂ)) *
          star (Complex.exp (-Complex.I * (β : ℂ))) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have : -Complex.I * (β : ℂ) + (starRingEnd ℂ) (-Complex.I * (β : ℂ)) = 0 := by
          simp [Complex.conj_I]
        rw [this, Complex.exp_zero]
      rw [h1, map_one]
    have hQ'star : Q' * starPoly Q' = Q₁ * starPoly Q₁ := by
      dsimp only [Q']
      rw [starPoly_mul, starPoly_C]
      calc C (Complex.exp (-Complex.I * ↑β)) * Q₁ *
            (C (star (Complex.exp (-Complex.I * ↑β))) * starPoly Q₁)
          = (C (Complex.exp (-Complex.I * ↑β)) * C (star (Complex.exp (-Complex.I * ↑β)))) *
              (Q₁ * starPoly Q₁) := by ring
        _ = Q₁ * starPoly Q₁ := by rw [hphase, one_mul]
    rw [hQ'star]; exact hQ₁B₁_unitary
  · simp only [Q', Polynomial.coeff_C_mul]; exact hβ

private lemma exists_yoder_angles_of_isQspPair (m : ℕ) :
    ∀ (Q B : ℂ[X]), IsQspPair m Q B →
      ∃ (α β : Fin m → ℝ) (u : ℂ), ‖u‖ = 1 ∧
        ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
          yoderProduct a b m α β *ᵥ ![(a : ℂ), (b : ℂ)] =
            u • ![(a : ℂ) * Q.eval (b : ℂ), B.eval (b : ℂ)] := by
  induction m with
  | zero =>
    intro Q B h
    have hQ : Q = C (Q.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp [h.Q_deg (k + 1) (by omega)]
    have hB : B = C (Q.coeff 0) * X := by
      ext k
      cases k with
      | zero => simp [h.B_odd 0 ⟨0, rfl⟩]
      | succ k =>
        cases k with
        | zero => simp [h.lead_eq]
        | succ k => simp [h.B_deg (k + 2) (by omega)]
    set q₀ : ℂ := Q.coeff 0
    have hq₀_norm : ‖q₀‖ = 1 := by
      have h1 := congrArg (Polynomial.eval 0) h.unitary
      rw [hQ, hB, starPoly_C, starPoly_mul, starPoly_C, starPoly_X] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul, mul_zero, add_zero] at h1
      have hnorm_sq : ‖q₀‖ ^ 2 = 1 := by
        exact_mod_cast (complex_norm_sq_eq_mul_star q₀).trans h1
      nlinarith [norm_nonneg q₀]
    refine ⟨Fin.elim0, Fin.elim0, q₀⁻¹, by rw [norm_inv, hq₀_norm, inv_one], fun a b _ ↦ ?_⟩
    rw [yoderProduct_zero, Matrix.one_mulVec, hQ, hB]
    have hq₀_ne : q₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hq₀_norm]; norm_num)
    ext i
    fin_cases i
    · change (a : ℂ) = q₀⁻¹ * ((a : ℂ) * (C q₀).eval (b : ℂ))
      rw [Polynomial.eval_C, mul_left_comm, inv_mul_cancel₀ hq₀_ne, mul_one]
    · change (b : ℂ) = q₀⁻¹ * (C q₀ * X).eval (b : ℂ)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, inv_mul_cancel_left₀ hq₀_ne]
  | succ m ih =>
    intro Q B h
    obtain ⟨α_last, β_last, Q', B', h', hstep⟩ := qsp_peel_step h
    obtain ⟨α', β', u, hu, hprod⟩ := ih Q' B' h'
    let α : Fin (m + 1) → ℝ := Fin.snoc α' α_last
    let β : Fin (m + 1) → ℝ := Fin.snoc β' β_last
    refine ⟨α, β, u, hu, fun a b hab ↦ ?_⟩
    rw [yoderProduct_succ]
    have hα_init : (fun i : Fin m ↦ α i.castSucc) = α' := by ext i; simp [α]
    have hβ_init : (fun i : Fin m ↦ β i.castSucc) = β' := by ext i; simp [β]
    have hα_last : α (Fin.last m) = α_last := by simp [α]
    have hβ_last : β (Fin.last m) = β_last := by simp [β]
    rw [hα_init, hβ_init, hα_last, hβ_last, ← Matrix.mulVec_mulVec,
      hprod a b hab, Matrix.mulVec_smul, hstep a b hab]

end QSPPeeling

section ChebyshevPair

private lemma coeff_comp_neg_X (p : ℂ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℂ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    rw [Polynomial.monomial_comp,
      show (-X : ℂ[X]) = C (-1) * X by simp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp [mul_comm]
    · simp [hnk]

private lemma starPoly_chebyshev_T : ∀ n : ℕ, starPoly (Chebyshev.T ℂ (n : ℤ)) =
    Chebyshev.T ℂ (n : ℤ)
  | 0 => by simp [starPoly_one]
  | 1 => by simp [starPoly_X]
  | n + 2 => by
    have h := Chebyshev.T_add_two ℂ (n : ℤ)
    rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega] at h
    have h2 : starPoly (2 : ℂ[X]) = 2 := by
      unfold starPoly; exact map_ofNat (Polynomial.mapRingHom (starRingEnd ℂ)) 2
    rw [h, starPoly_sub, starPoly_mul, starPoly_mul, h2, starPoly_X,
      starPoly_chebyshev_T (n + 1), starPoly_chebyshev_T n]

private lemma chebyshev_T_comp_neg_X : ∀ n : ℕ,
    (Chebyshev.T ℂ (n : ℤ)).comp (-X) = ((-1 : ℂ[X]) ^ n) * Chebyshev.T ℂ (n : ℤ)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have h := Chebyshev.T_add_two ℂ (n : ℤ)
    rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega] at h
    rw [h, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp,
      chebyshev_T_comp_neg_X (n + 1), chebyshev_T_comp_neg_X n]
    have h1 : (-1 : ℂ[X]) ^ (n + 2) = (-1 : ℂ[X]) ^ n := by rw [pow_add]; ring
    have h2 : (-1 : ℂ[X]) ^ (n + 1) = -((-1 : ℂ[X]) ^ n) := by rw [pow_succ]; ring
    rw [h1, h2]; ring

private lemma chebyshev_T_odd_comp_neg_X (m : ℕ) :
    (Chebyshev.T ℂ ((2 * m + 1 : ℕ) : ℤ)).comp (-X) = -Chebyshev.T ℂ ((2 * m + 1 : ℕ) : ℤ) := by
  rw [chebyshev_T_comp_neg_X (2 * m + 1)]
  have hneg : (-1 : ℂ[X]) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hneg, neg_one_mul]

private lemma chebyshev_T_real_eval : ∀ (n : ℕ) (x : ℝ),
    (Chebyshev.T ℂ (n : ℤ)).eval (x : ℂ) = (((Chebyshev.T ℝ (n : ℤ)).eval x : ℝ) : ℂ)
  | 0, _ => by simp
  | 1, _ => by simp
  | k + 2, x => by
    have hC := Chebyshev.T_add_two ℂ (k : ℤ)
    have hR := Chebyshev.T_add_two ℝ (k : ℤ)
    rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hC hR
    rw [hC, hR]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      chebyshev_T_real_eval (k + 1) x, chebyshev_T_real_eval k x]
    push_cast; rfl

private lemma cos_I_mul_eq (z : ℂ) : Complex.cos (Complex.I * z) = Complex.cosh z := by
  rw [mul_comm, Complex.cos_mul_I]

private lemma sin_I_mul_eq (z : ℂ) :
    Complex.sin (Complex.I * z) = Complex.I * Complex.sinh z := by
  rw [mul_comm, Complex.sin_mul_I, mul_comm]

private lemma isCoprime_X_sub_C {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨C (-(a - b)⁻¹), C ((a - b)⁻¹), ?_⟩
  have hsub : (a - b) ≠ 0 := sub_ne_zero.mpr hab
  have h1 : C (-(a - b)⁻¹) * (X - C a) + C ((a - b)⁻¹) * (X - C b) =
      C ((a - b)⁻¹ * (a - b)) := by
    simp only [map_neg, map_mul, map_sub]
    ring
  rw [h1, inv_mul_cancel₀ hsub, map_one]

private lemma cos_add_I_mul_injective {ξ : ℝ} (hξ : 0 < ξ) {L : ℕ} (hL : 0 < L) :
    Function.Injective fun j : Fin L ↦
      Complex.cos (((2 * Real.pi * (j.val : ℝ) / (L : ℝ) : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) := by
  intro j k hjk
  dsimp only at hjk
  have hcos_eq : ∀ θ : ℝ,
      Complex.cos ((θ : ℂ) + Complex.I * (ξ : ℂ)) =
        ((Real.cos θ * Real.cosh ξ : ℝ) : ℂ) -
          Complex.I * ((Real.sin θ * Real.sinh ξ : ℝ) : ℂ) := by
    intro θ
    rw [Complex.cos_add, cos_I_mul_eq, sin_I_mul_eq, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [hcos_eq, hcos_eq] at hjk
  have hre := congrArg Complex.re hjk
  have him := congrArg Complex.im hjk
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
    one_mul, zero_add, zero_sub, neg_inj] at hre him
  have hcosh_ne : Real.cosh ξ ≠ 0 := (Real.cosh_pos ξ).ne'
  have hsinh_ne : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  set θ₁ : ℝ := 2 * Real.pi * (j.val : ℝ) / (L : ℝ)
  set θ₂ : ℝ := 2 * Real.pi * (k.val : ℝ) / (L : ℝ)
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_right_cancel₀ hcosh_ne hre
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_right_cancel₀ hsinh_ne him
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ1_0 : 0 ≤ θ₁ := by dsimp only [θ₁]; positivity
  have hθ2_0 : 0 ≤ θ₂ := by dsimp only [θ₂]; positivity
  have hθ1_2pi : θ₁ < 2 * Real.pi := by
    dsimp only [θ₁]
    rw [div_lt_iff₀ hLr]
    have hjL : (j.val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr j.isLt
    nlinarith
  have hθ2_2pi : θ₂ < 2 * Real.pi := by
    dsimp only [θ₂]
    rw [div_lt_iff₀ hLr]
    have hkL : (k.val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr k.isLt
    nlinarith
  have hθ_eq : θ₁ = θ₂ := by
    by_cases h1 : θ₁ ≤ Real.pi <;> by_cases h2 : θ₂ ≤ Real.pi
    · exact Real.injOn_cos ⟨hθ1_0, h1⟩ ⟨hθ2_0, h2⟩ hcos
    · push Not at h2
      have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hθ1_0 h1
      have hs2 : Real.sin θ₂ < 0 := by
        rw [show θ₂ = (θ₂ - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      linarith
    · push Not at h1
      have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hθ2_0 h2
      have hs1 : Real.sin θ₁ < 0 := by
        rw [show θ₁ = (θ₁ - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      linarith
    · push Not at h1 h2
      have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
      have heq := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos'
      linarith
  have hjk_r : (j.val : ℝ) = (k.val : ℝ) := by
    dsimp only [θ₁, θ₂] at hθ_eq
    have hmul := congrArg (fun t ↦ t * (L : ℝ) / (2 * Real.pi)) hθ_eq
    field_simp [hLr.ne', (show (2 * Real.pi : ℝ) ≠ 0 by positivity)] at hmul
    exact hmul
  exact Fin.ext (by exact_mod_cast hjk_r)

private lemma chebyshev_qsp_pair (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L : ℕ := 2 * m + 1
    let ξ : ℝ := Real.arcosh (1 / δ) / (L : ℝ)
    let γ : ℝ := (Real.cosh ξ)⁻¹
    ∃ Q B : ℂ[X], IsQspPair m Q B ∧
      ∀ x : ℝ, |x| ≤ γ → ‖B.eval (x : ℂ)‖ ≤ δ := by
  dsimp only
  set L : ℕ := 2 * m + 1
  have hL_pos : 0 < L := by omega
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have h1δ : 1 < 1 / δ := (one_lt_div hδ0).mpr hδ1
  set ξ : ℝ := Real.arcosh (1 / δ) / (L : ℝ)
  have hξ_pos : 0 < ξ := div_pos (Real.arcosh_pos h1δ) hLr
  have hcosh_pos : 0 < Real.cosh ξ := Real.cosh_pos ξ
  set γ : ℝ := (Real.cosh ξ)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hcosh_pos
  set B : ℂ[X] := C (δ : ℂ) * (Chebyshev.T ℂ (L : ℤ)).comp (C ((γ⁻¹ : ℝ) : ℂ) * X)
  have hB_odd_poly : B.comp (-X) = -B := by
    dsimp only [B]
    have hlin : (C ((γ⁻¹ : ℝ) : ℂ) * X).comp (-X) = -(C ((γ⁻¹ : ℝ) : ℂ) * X) := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, mul_neg]
    have hstep : (Chebyshev.T ℂ (L : ℤ)).comp (-(C ((γ⁻¹ : ℝ) : ℂ) * X)) =
        ((Chebyshev.T ℂ (L : ℤ)).comp (-X)).comp (C ((γ⁻¹ : ℝ) : ℂ) * X) := by
      rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, hlin, hstep,
      chebyshev_T_odd_comp_neg_X m, Polynomial.neg_comp, mul_neg]
  have hB_star : starPoly B = B := by
    dsimp only [B]
    rw [starPoly_mul, starPoly_C, Complex.star_def, Complex.conj_ofReal]
    congr 1
    unfold starPoly
    rw [Polynomial.map_comp, ← starPoly, starPoly_chebyshev_T L]
    congr 1
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have hB_natDeg : B.natDegree = L := by
    dsimp only [B]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
    have hγc : ((γ⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hγ_pos.ne')
    have hlin_deg : (C ((γ⁻¹ : ℝ) : ℂ) * X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hγc, Polynomial.natDegree_X]
    rw [Polynomial.natDegree_C_mul hδc, Polynomial.natDegree_comp, Chebyshev.natDegree_T,
      Int.natAbs_natCast, hlin_deg, mul_one]
  have hB_lc_real : star B.leadingCoeff = B.leadingCoeff := by
    have := starPoly_coeff B B.natDegree
    rw [hB_star] at this
    exact this.symm
  have hB_sub_one_natDeg : (B - 1).natDegree = L := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hB_natDeg
    · rw [Polynomial.natDegree_one, hB_natDeg]; exact hL_pos
  have hB_sub_one_lc : (B - 1).leadingCoeff = B.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hB_sub_one_natDeg, Polynomial.coeff_sub,
      Polynomial.coeff_one, ite_eq_right hL_pos.ne', sub_zero, ← hB_natDeg,
      ← Polynomial.leadingCoeff]
  let z : Fin L → ℂ := fun j ↦
    (γ : ℂ) * Complex.cos (((2 * Real.pi * (j.val : ℝ) / (L : ℝ) : ℝ) : ℂ) +
      Complex.I * (ξ : ℂ))
  have hz_inj : Function.Injective z := fun j k hjk ↦
    cos_add_I_mul_injective hξ_pos hL_pos
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hγ_pos.ne') hjk)
  have hz_root : ∀ j : Fin L, (B - 1).IsRoot (z j) := by
    intro j
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one]
    dsimp only [B, z]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hγ_pos.ne', Complex.ofReal_one, one_mul, Chebyshev.T_complex_cos]
    have harg : ((L : ℤ) : ℂ) * (((2 * Real.pi * (j.val : ℝ) / (L : ℝ) : ℝ) : ℂ) +
        Complex.I * (ξ : ℂ)) =
        Complex.I * ((Real.arcosh (1 / δ) : ℝ) : ℂ) + (j.val : ℂ) * (2 * (Real.pi : ℂ)) := by
      dsimp only [ξ]
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
      push_cast; field_simp [hLc]; ring
    rw [harg, Complex.cos_periodic.nat_mul j.val, cos_I_mul_eq, ← Complex.ofReal_cosh,
      Real.cosh_arcosh h1δ.le]
    push_cast
    rw [mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hδ0.ne'), sub_self]
  have hdvd : (∏ j : Fin L, (X - C (z j))) ∣ (B - 1) := by
    refine Fintype.prod_dvd_of_coprime (fun j k hjk ↦ isCoprime_X_sub_C (hz_inj.ne hjk))
      (fun j ↦ (Polynomial.dvd_iff_isRoot).mpr (hz_root j))
  obtain ⟨R, hR⟩ := hdvd
  set P : ℂ[X] := ∏ j : Fin L, (X - C (z j))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = L := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hB1_ne : B - 1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hB_sub_one_natDeg; omega
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hB1_ne hR
  have hR_deg : R.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hR
    rw [hB_sub_one_natDeg, Polynomial.natDegree_mul hP_monic.ne_zero hR_ne, hP_deg] at h1
    omega
  have hR_eq : R = C B.leadingCoeff := by
    have h1 : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
    have h2 : R.coeff 0 = R.leadingCoeff := by rw [Polynomial.leadingCoeff, hR_deg]
    have h3 : (B - 1).leadingCoeff = (P * R).leadingCoeff := congrArg Polynomial.leadingCoeff hR
    rw [hB_sub_one_lc, Polynomial.leadingCoeff_mul (p := P) (q := R),
      hP_monic.leadingCoeff, one_mul] at h3
    rw [h1, h2, ← h3]
  have hB_sub_one_fac : B - 1 = C B.leadingCoeff * P := by rw [hR, hR_eq, mul_comm]
  have hz0 : z ⟨0, hL_pos⟩ = 1 := by
    dsimp only [z, γ]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_add]
    rw [cos_I_mul_eq, ← Complex.ofReal_cosh, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hcosh_pos.ne', Complex.ofReal_one]
  have hz_conj : ∀ j : Fin m, z ⟨L - (j.val + 1), by omega⟩ = star (z ⟨j.val + 1, by omega⟩) := by
    intro j
    dsimp only [z]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    congr 1
    rw [← Complex.cos_conj]
    have hsub : ((L - (j.val + 1) : ℕ) : ℝ) = (L : ℝ) - ((j.val + 1 : ℕ) : ℝ) := by
      exact Nat.cast_sub (by omega)
    have harg : ((2 * Real.pi * ((L - (j.val + 1) : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) +
        Complex.I * (ξ : ℂ) =
        2 * (Real.pi : ℂ) -
          (((2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) := by
      rw [hsub]; push_cast
      field_simp [show (L : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hL_pos.ne']; ring
    have hconj : (starRingEnd ℂ)
        (((2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) =
        ((2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) - Complex.I * (ξ : ℂ) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [harg, hconj, Complex.cos_two_pi_sub]
  let zPos : Fin m → ℂ := fun j ↦ z ⟨j.val + 1, by omega⟩
  have hP_split : P = (X - 1) * (∏ j : Fin m, (X - C (zPos j))) *
      (∏ j : Fin m, (X - C (star (zPos j)))) := by
    dsimp only [P]
    let e : Option (Fin m ⊕ Fin m) ≃ Fin L :=
      { toFun := fun
          | none => ⟨0, hL_pos⟩
          | some (Sum.inl j) => ⟨j.val + 1, by omega⟩
          | some (Sum.inr j) => ⟨L - (j.val + 1), by omega⟩
        invFun := fun k ↦
          if hk0 : k.val = 0 then none
          else if hk1 : k.val ≤ m then some (Sum.inl ⟨k.val - 1, by omega⟩)
          else some (Sum.inr ⟨L - 1 - k.val, by omega⟩)
        left_inv := fun x ↦ by
          rcases x with _ | (j | j)
          · simp
          · have h2 : j.val + 1 ≤ m := by omega
            simp [h2]
          · have h1 : L - (j.val + 1) ≠ 0 := by omega
            have h2 : ¬(L - (j.val + 1) ≤ m) := by omega
            simp only [h1, ↓reduceDIte, h2, Option.some.injEq, Sum.inr.injEq, Fin.ext_iff]
            omega
        right_inv := fun k ↦ by
          by_cases hk0 : k.val = 0
          · simp [hk0, Fin.ext_iff]
          · by_cases hk1 : k.val ≤ m
            · simp only [hk0, ↓reduceDIte, hk1, Fin.ext_iff]; omega
            · simp only [hk0, ↓reduceDIte, hk1, Fin.ext_iff]; omega }
    rw [← Equiv.prod_comp e]
    simp only [Fintype.prod_option, Fintype.prod_sum_type, e, Equiv.coe_fn_mk, hz0, map_one,
      hz_conj, zPos]
    ring
  set Q : ℂ[X] := C B.leadingCoeff * ∏ j : Fin m, (X ^ 2 - C (zPos j ^ 2))
  have hQ_star : starPoly Q = C B.leadingCoeff * ∏ j : Fin m, (X ^ 2 - C (star (zPos j) ^ 2)) := by
    dsimp only [Q]
    rw [starPoly_mul, starPoly_C, hB_lc_real, starPoly_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [starPoly_sub, starPoly_pow, starPoly_X, starPoly_C, star_pow]
  have hB_add_one_fac : B + 1 = C B.leadingCoeff * (X + 1) *
      (∏ j : Fin m, (X + C (zPos j))) * (∏ j : Fin m, (X + C (star (zPos j)))) := by
    have hcomp := congrArg (fun p : ℂ[X] ↦ p.comp (-X)) hB_sub_one_fac
    simp only [Polynomial.sub_comp, Polynomial.one_comp, hB_odd_poly, Polynomial.mul_comp,
      Polynomial.C_comp, hP_split, Polynomial.X_comp, Polynomial.prod_comp] at hcomp
    have hprod_neg : ∀ f : Fin m → ℂ,
        (∏ j : Fin m, (-X - C (f j))) = ((-1 : ℂ[X]) ^ m) * ∏ j : Fin m, (X + C (f j)) := by
      intro f
      calc (∏ j : Fin m, (-X - C (f j)))
          = ∏ j : Fin m, ((-1 : ℂ[X]) * (X + C (f j))) :=
              Finset.prod_congr rfl fun j _ ↦ by ring
        _ = (∏ _j : Fin m, (-1 : ℂ[X])) * ∏ j : Fin m, (X + C (f j)) := Finset.prod_mul_distrib
        _ = (-1 : ℂ[X]) ^ m * ∏ j : Fin m, (X + C (f j)) := by simp
    rw [hprod_neg, hprod_neg] at hcomp
    have hneg1 : ((-1 : ℂ[X]) ^ m) * ((-1 : ℂ[X]) ^ m) = 1 := by
      rw [← mul_pow]; norm_num
    have hfinal : -(B + 1) = -(C B.leadingCoeff * (X + 1) *
        (∏ j : Fin m, (X + C (zPos j))) * (∏ j : Fin m, (X + C (star (zPos j))))) := by
      calc -(B + 1) = -B - 1 := by ring
        _ = C B.leadingCoeff *
              ((-X - 1) * ((-1 : ℂ[X]) ^ m * ∏ j : Fin m, (X + C (zPos j))) *
                ((-1 : ℂ[X]) ^ m * ∏ j : Fin m, (X + C (star (zPos j))))) := hcomp
        _ = -(((-1 : ℂ[X]) ^ m * (-1 : ℂ[X]) ^ m) * (C B.leadingCoeff * (X + 1) *
              (∏ j : Fin m, (X + C (zPos j))) * (∏ j : Fin m, (X + C (star (zPos j)))))) := by
            ring
        _ = -(C B.leadingCoeff * (X + 1) *
              (∏ j : Fin m, (X + C (zPos j))) * (∏ j : Fin m, (X + C (star (zPos j))))) := by
            rw [hneg1, one_mul]
    exact neg_inj.mp hfinal
  have hunitary : (1 - X ^ 2) * (Q * starPoly Q) + B * starPoly B = 1 := by
    rw [hB_star]
    have hdiff_sq : ∀ f : Fin m → ℂ,
        (∏ j : Fin m, (X - C (f j))) * (∏ j : Fin m, (X + C (f j))) =
          ∏ j : Fin m, (X ^ 2 - C (f j ^ 2)) := fun f ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow]; ring
    have hmul : (1 - X ^ 2) * (Q * starPoly Q) = 1 - B * B := by
      calc (1 - X ^ 2) * (Q * starPoly Q)
          = -(X - 1) * (X + 1) * (C B.leadingCoeff * C B.leadingCoeff) *
              ((∏ j : Fin m, (X ^ 2 - C (zPos j ^ 2))) *
                (∏ j : Fin m, (X ^ 2 - C (star (zPos j) ^ 2)))) := by
              rw [hQ_star]; dsimp only [Q]; ring
        _ = -(C B.leadingCoeff * ((X - 1) * (∏ j : Fin m, (X - C (zPos j))) *
                (∏ j : Fin m, (X - C (star (zPos j)))))) *
              (C B.leadingCoeff * (X + 1) * (∏ j : Fin m, (X + C (zPos j))) *
                (∏ j : Fin m, (X + C (star (zPos j))))) := by
              rw [← hdiff_sq zPos, ← hdiff_sq (fun j ↦ star (zPos j))]; ring
        _ = -(B - 1) * (B + 1) := by rw [← hP_split, ← hB_sub_one_fac, ← hB_add_one_fac]
        _ = 1 - B * B := by ring
    rw [hmul]; ring
  have hQ_comp_neg : Q.comp (-X) = Q := by
    dsimp only [Q]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Polynomial.sub_comp, Polynomial.pow_comp]
  have hQ_prod_monic : (∏ j : Fin m, (X ^ 2 - C (zPos j ^ 2))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦
      Polynomial.monic_X_pow_sub_C (zPos j ^ 2) (by norm_num : 2 ≠ 0)
  have hQ_prod_deg : (∏ j : Fin m, (X ^ 2 - C (zPos j ^ 2))).natDegree = 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦
      Polynomial.monic_X_pow_sub_C (zPos j ^ 2) (by norm_num : 2 ≠ 0)]
    have h2 : ∀ j : Fin m, (X ^ 2 - C (zPos j ^ 2)).natDegree = 2 := fun j ↦ by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ h2 j]
    simp [mul_comm]
  refine ⟨Q, B, ⟨?_, ?_, ?_, ?_, hunitary, ?_⟩, ?_⟩
  · intro k hk
    have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff k) hQ_comp_neg
    rw [coeff_comp_neg_X, hk.neg_one_pow] at h1
    linear_combination -h1 / 2
  · intro k hk
    have hQ_deg_le : Q.natDegree ≤ 2 * m := by
      dsimp only [Q]
      calc (C B.leadingCoeff * ∏ j : Fin m, (X ^ 2 - C (zPos j ^ 2))).natDegree
          ≤ (C B.leadingCoeff).natDegree + (∏ j : Fin m, (X ^ 2 - C (zPos j ^ 2))).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 2 * m := by rw [Polynomial.natDegree_C, zero_add, hQ_prod_deg]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg_le hk)
  · intro k hk
    have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff k) hB_odd_poly
    rw [coeff_comp_neg_X, hk.neg_one_pow, Polynomial.coeff_neg, one_mul] at h1
    linear_combination h1 / 2
  · intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hB_natDeg]; exact hk)
  · have hQ_coeff : Q.coeff (2 * m) = B.leadingCoeff := by
      dsimp only [Q]
      rw [Polynomial.coeff_C_mul, ← hQ_prod_deg, ← Polynomial.leadingCoeff,
        hQ_prod_monic.leadingCoeff, mul_one]
    have hB_coeff : B.coeff (2 * m + 1) = B.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hB_natDeg]
    rw [hQ_coeff, hB_coeff]
  · intro x hx
    have hy : |γ⁻¹ * x| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hγ_pos]
      exact (inv_mul_le_iff₀ hγ_pos).mpr (by simpa using hx)
    have hy_bounds : -1 ≤ γ⁻¹ * x ∧ γ⁻¹ * x ≤ 1 := abs_le.mp hy
    set θ : ℝ := Real.arccos (γ⁻¹ * x)
    have hcosθ : Real.cos θ = γ⁻¹ * x := Real.cos_arccos hy_bounds.1 hy_bounds.2
    have heval : B.eval (x : ℂ) = ((δ * Real.cos ((L : ℝ) * θ) : ℝ) : ℂ) := by
      dsimp only [B]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, ← Complex.ofReal_mul, chebyshev_T_real_eval L,
        ← hcosθ, Chebyshev.T_real_cos]
      push_cast; rfl
    rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0]
    calc δ * |Real.cos ((L : ℝ) * θ)| ≤ δ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hδ0.le
      _ = δ := mul_one δ

end ChebyshevPair

section MainTheorem

/-- Elementary hyperbolic inequality `tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hf_diff : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t ↦ by
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 := h1.sub (Real.hasDerivAt_sinh t)
    have hf_eq : f = id * Real.cosh - Real.sinh := by ext s; rfl
    rw [hf_eq]
    exact h2.congr_deriv (by simp only [id_eq]; ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_diff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_diff t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf_diff t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0))
  have h0x : f 0 ≤ f x := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  dsimp only [f] at h0x
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0x
  linarith

/-- Elementary bound `arcosh x < log (2 * x)` for `x > 1`. -/
theorem arcosh_lt_log_two_mul {x : ℝ} (hx : 1 < x) : Real.arcosh x < Real.log (2 * x) := by
  have hx0 : 0 < x := by linarith
  have hexp := Real.exp_arcosh hx.le
  have hsqrt : Real.sqrt (x ^ 2 - 1) < x := by
    have h1 : Real.sqrt (x ^ 2 - 1) < Real.sqrt (x ^ 2) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    rwa [Real.sqrt_sq hx0.le] at h1
  have hlt : Real.exp (Real.arcosh x) < 2 * x := by linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at hlog

/-- Yoder–Low–Chuang (2014) fixed-point quantum search theorem (used in Section 4.2,
`main.tex:537-554`): for every `m : ℕ` and `δ ∈ (0, 1)`, letting `L = 2m + 1` and
`γ = (cosh (arcosh (1 / δ) / L))⁻¹`, there exist angles `α, β : Fin m → ℝ` such that for all
real `(a, b)` on the unit circle with `|b| ≤ γ`, the unmarked amplitude after `m` iterations
satisfies `‖(yoderProduct a b m α β *ᵥ ![↑a, ↑b]) 1‖² ≤ δ²`. -/
theorem yoder_fixed_point_search (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L : ℕ := 2 * m + 1
    let γ : ℝ := (Real.cosh (Real.arcosh (1 / δ) / (L : ℝ)))⁻¹
    ∃ α β : Fin m → ℝ, ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → |b| ≤ γ →
      ‖(yoderProduct a b m α β *ᵥ ![(a : ℂ), (b : ℂ)]) 1‖ ^ 2 ≤ δ ^ 2 := by
  dsimp only
  obtain ⟨Q, B, hQB, hbound⟩ := chebyshev_qsp_pair m hδ0 hδ1
  obtain ⟨α, β, u, hu, hprod⟩ := exists_yoder_angles_of_isQspPair m Q B hQB
  refine ⟨α, β, fun a b hab hb ↦ ?_⟩
  rw [hprod a b hab, Pi.smul_apply, smul_eq_mul, norm_mul, hu, one_mul]
  change ‖B.eval (b : ℂ)‖ ^ 2 ≤ δ ^ 2
  have hle : ‖B.eval (b : ℂ)‖ ≤ δ := hbound b hb
  nlinarith [norm_nonneg (B.eval (b : ℂ))]

end MainTheorem

end Papers.arxiv_2410_04924
