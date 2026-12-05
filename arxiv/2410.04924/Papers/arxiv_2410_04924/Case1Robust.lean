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

public import Papers.arxiv_2410_04924.Case1Subspace
public import Papers.arxiv_2410_04924.YoderQSP
import Mathlib.Tactic.FinCases

/-!
# Case 1 Robust Quantum Walk Search — Theorem 1 (Section 4.2)

This module formalizes the Kronecker product decomposition of the Case 1 parameterized walk
operators (`main.tex:468-536`) and proves Theorem 1 (`th:theorem1`, `main.tex:457-460`)
unconditionally under standard Lean axioms, for all `M ≥ 2`, `N ≥ 1`, `ε ∈ (0, 1]`, and
`t ≥ ln(2 / √ε) √N + 1`, uniformly over every unknown `1 ≤ n ≤ N`.

## Main definitions

- `fin2ProdEquivFin4`, `kron4`, `vecKron4`: explicit Kronecker product on `Fin 4` matching
  `{|aa⟩, |ab⟩, |ba⟩, |bb⟩} = {|1̄⟩, |0̄⟩} ⊗ {|1̄⟩, |0̄⟩}`.
- `case1DoubleStep`, `case1RobustWalkMatrix`: reduced `4 × 4` robust walk operators.

## Main results

- `case1Coin_eq_kron4`, `case1Query_eq_kron4`, `case1Shift_conj_kron4`,
  `case1DoubleStep_eq_kron4`: exact Kronecker identities (`main.tex:468-535`).
- `case1RobustWalkMatrix_shifted_kron4`: shifting Yoder parameters by one zero-angle step
  (`α₀ = 0, β₀ = 0, β_{m+1} = 0`) makes `case1RobustWalkMatrix` equal to `Y ⊗ Y` on `|ψ₀⟩`.
- `theorem1`: full formal statement and proof of Theorem 1 (`main.tex:457-460`).
- `theorem1_nonvacuity`: unconditional non-degenerate parameter witness (`M = 4, N = 5, n = 2`).
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix

section Kronecker4

/-- Bijection `Fin 2 × Fin 2 ≃ Fin 4` ordering `(0,0) ↦ 0 (aa)`, `(0,1) ↦ 1 (ab)`,
`(1,0) ↦ 2 (ba)`, `(1,1) ↦ 3 (bb)`. -/
def fin2ProdEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 0) => 2
    | (1, 1) => 3
  invFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 0)
    | 3 => (1, 1)
  left_inv x := by rcases x with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

@[simp]
theorem fin2ProdEquivFin4_symm_0 : fin2ProdEquivFin4.symm 0 = (0, 0) := by
  unfold fin2ProdEquivFin4; rfl

@[simp]
theorem fin2ProdEquivFin4_symm_1 : fin2ProdEquivFin4.symm 1 = (0, 1) := by
  unfold fin2ProdEquivFin4; rfl

@[simp]
theorem fin2ProdEquivFin4_symm_2 : fin2ProdEquivFin4.symm 2 = (1, 0) := by
  unfold fin2ProdEquivFin4; rfl

@[simp]
theorem fin2ProdEquivFin4_symm_3 : fin2ProdEquivFin4.symm 3 = (1, 1) := by
  unfold fin2ProdEquivFin4; rfl

/-- Kronecker product of two `2 × 2` complex matrices reindexed onto `Fin 4`. -/
def kron4 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    A (fin2ProdEquivFin4.symm i).1 (fin2ProdEquivFin4.symm j).1 *
    B (fin2ProdEquivFin4.symm i).2 (fin2ProdEquivFin4.symm j).2

/-- Tensor product of two `2`-dimensional complex vectors reindexed onto `Fin 4`. -/
def vecKron4 (u v : Fin 2 → ℂ) : Fin 4 → ℂ :=
  fun i ↦ u (fin2ProdEquivFin4.symm i).1 * v (fin2ProdEquivFin4.symm i).2

theorem kron4_one_one : kron4 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kron4]

theorem kron4_neg_neg (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 (-A) (-B) = kron4 A B := by
  ext i j
  simp [kron4]

theorem kron4_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 A₁ B₁ * kron4 A₂ B₂ = kron4 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    ring

theorem kron4_mulVec (A B : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    kron4 A B *ᵥ vecKron4 u v = vecKron4 (A *ᵥ u) (B *ᵥ v) := by
  ext i
  fin_cases i <;>
    simp [kron4, vecKron4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    ring

theorem vecKron4_three (u v : Fin 2 → ℂ) : vecKron4 u v 3 = u 1 * v 1 := by
  simp [vecKron4]

theorem case1Shift_conj_kron4 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    case1Shift * kron4 A B * case1Shift = kron4 B A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [case1Shift_apply, kron4, Matrix.mul_apply, Fin.sum_univ_four, mul_comm]

theorem case1Shift_mul_case1Shift : case1Shift * case1Shift = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [case1Shift_apply, Matrix.mul_apply, Fin.sum_univ_four]

theorem case1Coin_eq_kron4 {N n : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    let a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
    let b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
    case1Coin N n α = kron4 1 (yoderCsub a b α) := by
  dsimp only
  set a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
  set b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ha2 : (a : ℂ) * (a : ℂ) = ((n : ℝ) / (N : ℝ) : ℂ) := by
    dsimp only [a]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hb2 : (b : ℂ) * (b : ℂ) = (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ) := by
    dsimp only [b]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hab : (a : ℂ) * (b : ℂ) =
      ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) := by
    dsimp only [a, b]; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    have h1 : (n : ℝ) / (N : ℝ) * (((N - n : ℕ) : ℝ) / (N : ℝ)) =
        ((n : ℝ) * ((N - n : ℕ) : ℝ)) / ((N : ℝ) ^ 2) := by ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hNpos.le]
  obtain ⟨hc00, hc01, hc10, hc11⟩ := yoderCsub_entries a b α
  rw [ha2] at hc00
  rw [hab] at hc01 hc10
  rw [hb2] at hc11
  clear_value a b
  ext i j
  rw [case1Coin_apply]
  fin_cases i <;> fin_cases j <;>
    simp [kron4, Matrix.one_apply, hc00, hc01, hc10, hc11]

theorem case1Query_eq_kron4 (β : ℝ) :
    case1Query β = kron4 (yoderQsub β) 1 := by
  obtain ⟨hq00, hq01, hq10, hq11⟩ := yoderQsub_entries β
  ext i j
  rw [case1Query_apply]
  fin_cases i <;> fin_cases j <;>
    simp [kron4, hq00, hq01, hq10, hq11]

theorem case1UniformVec_eq_vecKron4 {N n : ℕ} (hN : 1 ≤ N) :
    let a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
    let b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
    case1UniformVec N n = vecKron4 ![(a : ℂ), (b : ℂ)] ![(a : ℂ), (b : ℂ)] := by
  dsimp only
  set a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
  set b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ha2 : (a : ℂ) * (a : ℂ) = ((n : ℝ) / (N : ℝ) : ℂ) := by
    dsimp only [a]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hb2 : (b : ℂ) * (b : ℂ) = (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ) := by
    dsimp only [b]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hab : (a : ℂ) * (b : ℂ) =
      ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) := by
    dsimp only [a, b]; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    have h1 : (n : ℝ) / (N : ℝ) * (((N - n : ℕ) : ℝ) / (N : ℝ)) =
        ((n : ℝ) * ((N - n : ℕ) : ℝ)) / ((N : ℝ) ^ 2) := by ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hNpos.le]
  clear_value a b
  obtain ⟨hu0, hu1, hu2, hu3⟩ := case1UniformVec_entries N n
  ext i
  fin_cases i
  · change case1UniformVec N n 0 = _
    rw [hu0]; simp [vecKron4, ha2]
  · change case1UniformVec N n 1 = _
    rw [hu1]; simp [vecKron4, hab]
  · change case1UniformVec N n 2 = _
    rw [hu2]; simp [vecKron4, mul_comm, hab]
  · change case1UniformVec N n 3 = _
    rw [hu3]; simp [vecKron4, hb2]

/-- Reduced `4 × 4` paired step `U(α, β₂) U(α, β₁)`. -/
noncomputable def case1DoubleStep (N n : ℕ) (α β₁ β₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  case1Search N n α β₂ * case1Search N n α β₁

/-- Reduced `4 × 4` `2t`-step robust walk matrix matching `robustWalkMatrix`. -/
noncomputable def case1RobustWalkMatrix (N n : ℕ) :
    (t : ℕ) → (Fin t → ℝ) → (Fin (t + 1) → ℝ) → Matrix (Fin 4) (Fin 4) ℂ
  | 0, _, _ => 1
  | t + 1, α, β =>
      case1DoubleStep N n (α (Fin.last t))
        (β (Fin.castSucc (Fin.last t))) (β (Fin.last (t + 1))) *
      case1RobustWalkMatrix N n t (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc)

theorem case1DoubleStep_eq_kron4 {N n : ℕ} (hN : 1 ≤ N) (α β₁ β₂ : ℝ) :
    let a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
    let b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
    case1DoubleStep N n α β₁ β₂ =
      kron4 (yoderCsub a b α * yoderQsub β₁) (yoderQsub β₂ * yoderCsub a b α) := by
  dsimp only
  unfold case1DoubleStep
  rw [case1Search_eq, case1Search_eq, case1Coin_eq_kron4 hN α, case1Query_eq_kron4 β₂,
    case1Query_eq_kron4 β₁]
  set C : Matrix (Fin 2) (Fin 2) ℂ :=
    yoderCsub (Real.sqrt ((n : ℝ) / (N : ℝ))) (Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))) α
  set Q₁ : Matrix (Fin 2) (Fin 2) ℂ := yoderQsub β₁
  set Q₂ : Matrix (Fin 2) (Fin 2) ℂ := yoderQsub β₂
  calc case1Shift * kron4 1 C * kron4 Q₂ 1 * (case1Shift * kron4 1 C * kron4 Q₁ 1)
      = (case1Shift * (kron4 1 C * kron4 Q₂ 1) * case1Shift) * (kron4 1 C * kron4 Q₁ 1) := by
          simp only [Matrix.mul_assoc]
    _ = (case1Shift * kron4 Q₂ C * case1Shift) * kron4 Q₁ C := by
          rw [kron4_mul, kron4_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    _ = kron4 C Q₂ * kron4 Q₁ C := by rw [case1Shift_conj_kron4]
    _ = kron4 (C * Q₁) (Q₂ * C) := kron4_mul C Q₂ Q₁ C

theorem case1RobustWalkMatrix_succ (N n t : ℕ) (α : Fin (t + 1) → ℝ) (β : Fin (t + 2) → ℝ) :
    case1RobustWalkMatrix N n (t + 1) α β =
      case1DoubleStep N n (α (Fin.last t))
        (β (Fin.castSucc (Fin.last t))) (β (Fin.last (t + 1))) *
      case1RobustWalkMatrix N n t (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc) := by
  rfl

private lemma case1RobustWalkMatrix_kron4_gen {N n : ℕ} (hN : 1 ≤ N) :
    ∀ (m : ℕ) (α : Fin (m + 1) → ℝ) (β : Fin (m + 2) → ℝ),
      let a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
      let b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
      case1RobustWalkMatrix N n (m + 1) α β =
        kron4 (yoderProduct a b (m + 1) α (fun i ↦ β i.castSucc))
          (yoderQsub (β (Fin.last (m + 1))) *
            yoderProduct a b m (fun i ↦ α i.succ) (fun i ↦ β i.succ.castSucc) *
            yoderCsub a b (α 0))
  | 0, α, β => by
    dsimp only
    rw [case1RobustWalkMatrix_succ]
    change case1DoubleStep N n (α 0) (β 0) (β 1) * 1 = _
    rw [Matrix.mul_one, case1DoubleStep_eq_kron4 hN, yoderProduct_succ, yoderProduct_zero,
      yoderProduct_zero, Matrix.mul_one, Matrix.mul_one, yoderStep_eq]
    rfl
  | m + 1, α, β => by
    dsimp only
    set a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
    set b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
    have ih := case1RobustWalkMatrix_kron4_gen (n := n) hN m
      (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc)
    rw [case1RobustWalkMatrix_succ, case1DoubleStep_eq_kron4 hN, ih, kron4_mul]
    congr 1
    · rw [yoderProduct_succ (m := m + 1), yoderStep_eq]
    · have hcast : (Fin.last (m + 1)).castSucc = (Fin.last m).succ.castSucc := by
        ext; simp
      have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [yoderProduct_succ (m := m), yoderStep_eq]
      simp only [Matrix.mul_assoc, hsucc_last, hcast, Fin.castSucc_zero]
      rfl

/-- Shifting a length-`m` Yoder–Low–Chuang schedule by one zero-angle step
`α = Fin.cons 0 αY`, `β = Fin.cons 0 (Fin.snoc βY 0)` produces the symmetric tensor product
`Y ⊗ Y` where `Y = yoderProduct a b m αY βY`. -/
theorem case1RobustWalkMatrix_shifted_kron4 {N n : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (αY βY : Fin m → ℝ) :
    let a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
    let b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
    let α : Fin (m + 1) → ℝ := Fin.cons 0 αY
    let β : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc βY 0)
    case1RobustWalkMatrix N n (m + 1) α β =
      kron4 (yoderProduct a b m αY βY) (yoderProduct a b m αY βY) := by
  dsimp only
  set a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
  set b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
  set α : Fin (m + 1) → ℝ := @Fin.cons m (fun _ ↦ ℝ) 0 αY
  set β : Fin (m + 2) → ℝ := @Fin.cons (m + 1) (fun _ ↦ ℝ) 0 (Fin.snoc βY (0 : ℝ))
  rw [case1RobustWalkMatrix_kron4_gen (n := n) hN m α β]
  have hL : yoderProduct a b (m + 1) α (fun i ↦ β i.castSucc) =
      -(yoderProduct a b m αY βY) := by
    have hgen : ∀ (k : ℕ) (f g : Fin k → ℝ),
        yoderProduct a b (k + 1) (@Fin.cons k (fun _ ↦ ℝ) 0 f) (@Fin.cons k (fun _ ↦ ℝ) 0 g) =
          -(yoderProduct a b k f g) := by
      intro k
      induction k with
      | zero =>
        intro f g
        rw [yoderProduct_succ, yoderProduct_zero, Matrix.mul_one, yoderProduct_zero, yoderStep_eq]
        change yoderCsub a b (@Fin.cons 0 (fun _ ↦ ℝ) 0 f 0) *
          yoderQsub (@Fin.cons 0 (fun _ ↦ ℝ) 0 g 0) = -1
        rw [Fin.cons_zero, Fin.cons_zero, yoderCsub_zero, yoderQsub_zero, Matrix.mul_one]
      | succ k ih =>
        intro f g
        rw [yoderProduct_succ (m := k + 1)]
        have hf : (fun i : Fin (k + 1) ↦ @Fin.cons (k + 1) (fun _ ↦ ℝ) 0 f i.castSucc) =
            @Fin.cons k (fun _ ↦ ℝ) 0 (fun i : Fin k ↦ f i.castSucc) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; rfl
        have hg : (fun i : Fin (k + 1) ↦ @Fin.cons (k + 1) (fun _ ↦ ℝ) 0 g i.castSucc) =
            @Fin.cons k (fun _ ↦ ℝ) 0 (fun i : Fin k ↦ g i.castSucc) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; rfl
        have hfl : @Fin.cons (k + 1) (fun _ ↦ ℝ) 0 f (Fin.last (k + 1)) = f (Fin.last k) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        have hgl : @Fin.cons (k + 1) (fun _ ↦ ℝ) 0 g (Fin.last (k + 1)) = g (Fin.last k) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        rw [hf, hg, hfl, hgl, ih, Matrix.mul_neg, yoderProduct_succ (m := k)]
    have hβc : (fun i : Fin (m + 1) ↦ β i.castSucc) = @Fin.cons m (fun _ ↦ ℝ) 0 βY := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [β]
      · intro j; simp [β]
    rw [hβc]
    exact hgen m αY βY
  have hR : yoderQsub (β (Fin.last (m + 1))) *
      yoderProduct a b m (fun i ↦ α i.succ) (fun i ↦ β i.succ.castSucc) *
      yoderCsub a b (α 0) = -(yoderProduct a b m αY βY) := by
    have hβlast : β (Fin.last (m + 1)) = 0 := by
      dsimp only [β]
      rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    have hα0 : α 0 = 0 := by simp [α]
    have hαs : (fun i : Fin m ↦ α i.succ) = αY := by ext i; simp [α]
    have hβs : (fun i : Fin m ↦ β i.succ.castSucc) = βY := by
      ext i
      have hsc : i.succ.castSucc = i.castSucc.succ := rfl
      rw [hsc]; simp [β]
    rw [hβlast, hα0, hαs, hβs, yoderQsub_zero, yoderCsub_zero, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_one]
  rw [hL, hR, kron4_neg_neg]

theorem robustWalkState_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (t : ℕ) (α : Fin t → ℝ) (β : Fin (t + 1) → ℝ) (v : Fin 4 → ℂ) :
    robustWalkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t α β
        (case1Embed M N n v) =
      case1Embed M N n (case1RobustWalkMatrix N n t α β *ᵥ v) := by
  induction t with
  | zero =>
    rw [robustWalkState_zero]
    change case1Embed M N n v = case1Embed M N n (1 *ᵥ v)
    rw [Matrix.one_mulVec]
  | succ t ih =>
    rw [robustWalkState_succ, ih, applyMatrix_robustDoubleStepMatrix,
      applyMatrix_searchMatrix_case1Embed hM hn hnN,
      applyMatrix_searchMatrix_case1Embed hM hn hnN]
    change case1Embed M N n _ = case1Embed M N n ((case1DoubleStep N n _ _ _ * _) *ᵥ v)
    unfold case1DoubleStep
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end Kronecker4

section Theorem1

private lemma robustWalkState_zeros {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (isMarked : V → Bool) (t : ℕ)
    (ψ : EuclideanSpace ℂ G.Dart) :
    robustWalkState G isMarked t (fun _ ↦ 0) (fun _ ↦ 0) ψ = ψ := by
  induction t with
  | zero => exact robustWalkState_zero G isMarked _ _ ψ
  | succ t ih =>
    rw [robustWalkState_succ, ih, robustDoubleStepMatrix_zero]
    ext d; simp

private lemma successProb_all_marked {M N : ℕ}
    (ψ : EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart) (hψ : ‖ψ‖ = 1) :
    successProb (completeEquipartiteGraph M N) (isMarkedCase1 M N N) ψ = 1 := by
  rw [successProb_eq_norm_sq_sub_unmarked, hψ, one_pow]
  have hzero : (∑ d : (completeEquipartiteGraph M N).Dart,
      if !(isMarkedCase1 M N N d.fst || isMarkedCase1 M N N d.snd) then ‖ψ.ofLp d‖ ^ 2 else 0) =
      0 := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hm : isMarkedCase1 M N N d.fst = true := by
      rw [isMarkedCase1_apply]; simp [d.fst.2.isLt]
    simp [hm]
  rw [hzero, sub_zero]

/-- **Theorem 1** (`th:theorem1`, `main.tex:457-460`): Robust quantum walk search on the complete
equipartite graph `completeEquipartiteGraph M N` (`M ≥ 2`, `N ≥ 1`) when each of the `M` subsets
contains an unknown number `n` (`1 ≤ n ≤ N`) of marked vertices. For any `ε ∈ (0, 1]` and
`t ≥ ln(2 / √ε) √N + 1`, there exist `n`-independent phase schedules `α : Fin t → ℝ` and
`β : Fin (t + 1) → ℝ` such that after `2t` steps from the uniform superposition initial state,
the probability of finding a marked vertex strictly exceeds `1 - ε²`. -/
theorem theorem1 {M N t : ℕ} {ε : ℝ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht : Real.log (2 / Real.sqrt ε) * Real.sqrt (N : ℝ) + 1 ≤ (t : ℝ)) :
    ∃ (α : Fin t → ℝ) (β : Fin (t + 1) → ℝ),
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        1 - ε ^ 2 < successProb (completeEquipartiteGraph M N) (isMarkedCase1 M N n)
          (robustWalkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t α β
            (uniformInitialState (completeEquipartiteGraph M N))) := by
  have hD : Nonempty (completeEquipartiteGraph M N).Dart :=
    nonempty_dart_completeEquipartiteGraph hM hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hε_eq : ε = 1
  · subst hε_eq
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun n hn hnN ↦ ?_⟩
    rw [robustWalkState_zeros]
    rcases eq_or_lt_of_le hnN with rfl | hlt
    · rw [successProb_all_marked _ (norm_uniformInitialState _ hD)]
      norm_num
    · rw [uniformInitialState_eq_case1Embed hM hn hlt, successProb_case1Embed hM hn hlt,
        ← uniformInitialState_eq_case1Embed hM hn hlt, norm_uniformInitialState _ hD, one_pow]
      obtain ⟨_, _, _, hu3⟩ := case1UniformVec_entries N n
      rw [hu3]
      have hnorm : ‖(((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ)‖ = ((N - n : ℕ) : ℝ) / (N : ℝ) := by
        rw [show (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ) = ((((N - n : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hnorm]
      have hlt_one : ((N - n : ℕ) : ℝ) / (N : ℝ) < 1 := by
        rw [div_lt_one hNpos]
        exact_mod_cast (by omega : N - n < N)
      nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (N - n)) hNpos.le]
  · have hε_lt : ε < 1 := lt_of_le_of_ne hε1 hε_eq
    have hsqrt_ε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hsqrt_ε_lt : Real.sqrt ε < 1 := by
      calc Real.sqrt ε < Real.sqrt 1 := Real.sqrt_lt_sqrt hε0.le hε_lt
        _ = 1 := Real.sqrt_one
    have hlog_pos : 0 < Real.log (2 / Real.sqrt ε) :=
      Real.log_pos (by rw [one_lt_div hsqrt_ε_pos]; linarith)
    have ht_ge1 : 1 ≤ t := by
      have : (1 : ℝ) ≤ (t : ℝ) := by nlinarith [Real.sqrt_nonneg (N : ℝ)]
      exact_mod_cast this
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, by omega⟩
    have hm_bound : Real.log (2 / Real.sqrt ε) * Real.sqrt (N : ℝ) ≤ (m : ℝ) := by
      have ht' : Real.log (2 / Real.sqrt ε) * Real.sqrt (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using ht
      linarith
    set δ' : ℝ := Real.sqrt ε / 2
    have hδ0 : 0 < δ' := by dsimp only [δ']; positivity
    have hδ1 : δ' < 1 := by dsimp only [δ']; linarith
    obtain ⟨αY, βY, hYoder⟩ := yoder_fixed_point_search m hδ0 hδ1
    let α : Fin (m + 1) → ℝ := Fin.cons 0 αY
    let β : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc βY 0)
    refine ⟨α, β, fun n hn hnN ↦ ?_⟩
    rcases eq_or_lt_of_le hnN with rfl | hlt
    · rw [successProb_all_marked _
        (by rw [norm_robustWalkState, norm_uniformInitialState _ hD])]
      nlinarith
    · set a : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
      set b : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (N : ℝ))
      have hab : a ^ 2 + b ^ 2 = 1 := by
        dsimp only [a, b]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hadd : (n : ℝ) + ((N - n : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.add_sub_cancel' hlt.le
        field_simp [hNpos.ne']
        linarith
      set L : ℕ := 2 * m + 1
      have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
      set ξ : ℝ := Real.arcosh (1 / δ') / (L : ℝ)
      have h1δ' : 1 < 1 / δ' := (one_lt_div hδ0).mpr hδ1
      have hξ0 : 0 ≤ ξ := div_nonneg (Real.arcosh_pos h1δ').le hLr.le
      have hξ_lt : ξ < 1 / Real.sqrt (N : ℝ) := by
        dsimp only [ξ]
        rw [div_lt_div_iff₀ hLr (Real.sqrt_pos.mpr hNpos), one_mul]
        have h1 : Real.arcosh (1 / δ') < Real.log (4 / Real.sqrt ε) := by
          have h := arcosh_lt_log_two_mul h1δ'
          have heq : 2 * (1 / δ') = 4 / Real.sqrt ε := by dsimp only [δ']; field_simp; ring
          rwa [heq] at h
        have h2 : Real.log (4 / Real.sqrt ε) < 2 * Real.log (2 / Real.sqrt ε) := by
          have hsq : 2 * Real.log (2 / Real.sqrt ε) = Real.log (4 / ε) := by
            rw [← Real.log_rpow (by positivity), show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_pow, Real.sq_sqrt hε0.le]
            norm_num
          rw [hsq]
          refine Real.log_lt_log (by positivity) ?_
          rw [div_lt_div_iff₀ hsqrt_ε_pos hε0]
          have hε_lt_sqrt : ε < Real.sqrt ε := by
            have := Real.sq_sqrt hε0.le
            nlinarith
          linarith
        have h3 : Real.arcosh (1 / δ') * Real.sqrt (N : ℝ) <
            2 * Real.log (2 / Real.sqrt ε) * Real.sqrt (N : ℝ) :=
          mul_lt_mul_of_pos_right (h1.trans h2) (Real.sqrt_pos.mpr hNpos)
        have hL_eq : (L : ℝ) = 2 * (m : ℝ) + 1 := by dsimp only [L]; push_cast; ring
        linarith
      have hb_le : |b| ≤ (Real.cosh ξ)⁻¹ := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have htanh : Real.tanh ξ < 1 / Real.sqrt (N : ℝ) :=
          lt_of_le_of_lt (tanh_le_self_of_nonneg hξ0) hξ_lt
        have htanh0 : 0 ≤ Real.tanh ξ := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_nonneg (Real.sinh_nonneg_iff.mpr hξ0) (Real.cosh_pos ξ).le
        have htanh_sq : Real.tanh ξ ^ 2 < 1 / (N : ℝ) := by
          calc Real.tanh ξ ^ 2 < (1 / Real.sqrt (N : ℝ)) ^ 2 := by nlinarith
            _ = 1 / (N : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]
        have hcosh_inv_sq : ((Real.cosh ξ)⁻¹) ^ 2 = 1 - Real.tanh ξ ^ 2 := by
          rw [Real.tanh_eq_sinh_div_cosh, inv_pow, div_pow]
          have hc := Real.cosh_sq_sub_sinh_sq ξ
          have hcne : Real.cosh ξ ≠ 0 := (Real.cosh_pos ξ).ne'
          field_simp [hcne]
          linarith
        have hb_sq : b ^ 2 < ((Real.cosh ξ)⁻¹) ^ 2 := by
          rw [hcosh_inv_sq]
          dsimp only [b]
          rw [Real.sq_sqrt (by positivity)]
          have hsub : ((N - n : ℕ) : ℝ) / (N : ℝ) ≤ 1 - 1 / (N : ℝ) := by
            have h1 : ((N - n : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
              have : N - n + 1 ≤ N := by omega
              have hcast : ((N - n : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
              linarith
            calc ((N - n : ℕ) : ℝ) / (N : ℝ)
                ≤ ((N : ℝ) - 1) / (N : ℝ) := (div_le_div_iff_of_pos_right hNpos).mpr h1
              _ = 1 - 1 / (N : ℝ) := by rw [sub_div, div_self hNpos.ne']
          linarith
        nlinarith [Real.sqrt_nonneg (((N - n : ℕ) : ℝ) / (N : ℝ)),
          inv_nonneg.mpr (Real.cosh_pos ξ).le]
      have hY := hYoder a b hab hb_le
      set Y : Matrix (Fin 2) (Fin 2) ℂ := yoderProduct a b m αY βY
      have hstate :
          robustWalkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) (m + 1) α β
            (uniformInitialState (completeEquipartiteGraph M N)) =
          case1Embed M N n (vecKron4 (Y *ᵥ ![(a : ℂ), (b : ℂ)]) (Y *ᵥ ![(a : ℂ), (b : ℂ)])) := by
        rw [uniformInitialState_eq_case1Embed hM hn hlt,
          robustWalkState_case1Embed hM hn hlt,
          case1RobustWalkMatrix_shifted_kron4 hN m αY βY,
          case1UniformVec_eq_vecKron4 hN, kron4_mulVec]
      have hnorm_state :
          ‖case1Embed M N n
            (vecKron4 (Y *ᵥ ![(a : ℂ), (b : ℂ)]) (Y *ᵥ ![(a : ℂ), (b : ℂ)]))‖ = 1 := by
        rw [← hstate, norm_robustWalkState, norm_uniformInitialState _ hD]
      rw [hstate, successProb_case1Embed hM hn hlt, hnorm_state, one_pow, vecKron4_three,
        norm_mul, mul_pow]
      have hδsq : δ' ^ 2 = ε / 4 := by
        dsimp only [δ']; rw [div_pow, Real.sq_sqrt hε0.le]; norm_num
      have hfail_le : ‖(Y *ᵥ ![(a : ℂ), (b : ℂ)]) 1‖ ^ 2 *
          ‖(Y *ᵥ ![(a : ℂ), (b : ℂ)]) 1‖ ^ 2 ≤ (ε / 4) ^ 2 := by
        rw [hδsq] at hY
        nlinarith [sq_nonneg ‖(Y *ᵥ ![(a : ℂ), (b : ℂ)]) 1‖]
      nlinarith

/-- Non-degenerate joint-hypothesis witness for `theorem1` (`M = 4`, `N = 5`, `n = 2`, `ε = 1/2`,
matching Figure 1 of `arXiv:2410.04924`). -/
theorem theorem1_nonvacuity :
    ∃ (M N t n : ℕ) (ε : ℝ),
      2 ≤ M ∧ 1 ≤ N ∧ 0 < ε ∧ ε ≤ 1 ∧
      Real.log (2 / Real.sqrt ε) * Real.sqrt (N : ℝ) + 1 ≤ (t : ℝ) ∧
      1 ≤ n ∧ n ≤ N ∧
      ∃ (α : Fin t → ℝ) (β : Fin (t + 1) → ℝ),
        1 - ε ^ 2 < successProb (completeEquipartiteGraph M N) (isMarkedCase1 M N n)
          (robustWalkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t α β
            (uniformInitialState (completeEquipartiteGraph M N))) := by
  have hlog : Real.log (2 / Real.sqrt (1 / 2 : ℝ)) * Real.sqrt (5 : ℝ) + 1 ≤ (10 : ℕ) := by
    have hsqrt12 : (1 / 2 : ℝ) < Real.sqrt (1 / 2 : ℝ) := by
      have : (1 / 2 : ℝ) ^ 2 < (1 / 2 : ℝ) := by norm_num
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) this
    have hdiv : 2 / Real.sqrt (1 / 2 : ℝ) < 4 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hlog4 : Real.log (2 / Real.sqrt (1 / 2 : ℝ)) < 3 := by
      have h1 : Real.log (2 / Real.sqrt (1 / 2 : ℝ)) < Real.log 4 :=
        Real.log_lt_log (by positivity) hdiv
      have h2 : (4 : ℝ) < Real.exp 3 := by
        have := Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0); linarith
      have h3 : Real.log 4 < 3 := by
        have := Real.log_lt_log (by norm_num) h2
        rwa [Real.log_exp] at this
      linarith
    have hsqrt5 : Real.sqrt (5 : ℝ) < 3 := by
      calc Real.sqrt (5 : ℝ) < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hlog0 : 0 ≤ Real.log (2 / Real.sqrt (1 / 2 : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div (Real.sqrt_pos.mpr (by norm_num))]
      calc Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 := Real.sqrt_one
        _ ≤ 2 := by norm_num
    push_cast
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  obtain ⟨α, β, h⟩ := theorem1 (M := 4) (N := 5) (t := 10) (ε := 1 / 2)
    (by omega) (by omega) (by norm_num) (by norm_num) hlog
  exact ⟨4, 5, 10, 2, 1 / 2, by omega, by omega, by norm_num, by norm_num, hlog,
    by omega, by omega, α, β, h 2 (by omega) (by omega)⟩

end Theorem1

end Papers.arxiv_2410_04924
