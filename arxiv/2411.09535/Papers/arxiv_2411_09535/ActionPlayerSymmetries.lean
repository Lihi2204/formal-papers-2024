module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v1), https://arxiv.org/abs/2411.09535v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2411_09535.Defs

/-!
# Action and Player Symmetries for Memory-$N$ Games (Sections 3.1–3.2 and Lemma 3.7)

This module formalizes Sections 3.1 and 3.2 and Lemma 3.7 of `arXiv:2411.09535v1` under standard
Lean axioms:

* **Symmetry permutation matrices** (`symmMatrix`, `actionSwapMatrix`, `playerSwapMatrix`):
  orthogonality, determinant square equal to `1`, conjugation formulas, action on $\mathbf{1}_N$,
  involutive properties of $J_N^8$ and $J_N^2$, and recursive block structure (`eq: recursive J2`).
* **Section 3.1 (`Exchanging C and D`)**: Theorem 3.1 (`thm: symmetry of M`), Observation 3.2, and
  Lemma 3.3 (`st: lemma payoff vector zero sum`).
* **Section 3.2 (`Exchanging p and q`)**: Theorem 3.4 (`st: decomposition memory N`), its two
  supporting lemmas on $J_N^2$-conjugation of $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ and
  Press-Dyson column-replaced matrices, and an explicit counterexample to the literal right-hand
  side typo $-A_a(\mathbf{q}, \mathbf{q})$ at `main.tex:654` paired with the sharp anti-symmetry
  identity $A_a(\mathbf{p}, \mathbf{q}) = -A_a(\mathbf{q}, \mathbf{p})$.
* **Lemma 3.7 (`st: lemma classification`)**: invariance of stationary distributions and inner
  product payoffs under simultaneous orthogonal transformations.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Part 1: Properties of Symmetry Matrices $J_N^k$, $J_N^8$, and $J_N^2$ -/

private theorem sub_one_sub_div_mod {A P x : ℕ} (hP : 0 < P) (hx : x < A * P) :
    (A * P - 1 - x) / P = A - 1 - x / P ∧ (A * P - 1 - x) % P = P - 1 - x % P := by
  have hq : x / P < A := Nat.div_lt_of_lt_mul (by linarith)
  have hr : x % P < P := Nat.mod_lt _ hP
  have hdiv : P * (x / P) + x % P = x := Nat.div_add_mod x P
  have hdecomp : A * P - 1 - x = (P - 1 - x % P) + (A - 1 - x / P) * P := by
    have hr1 : P - 1 - x % P + x % P + 1 = P := by omega
    have hq1 : 1 + (A - 1 - x / P) + x / P = A := by omega
    have hsum : (P - 1 - x % P) + (A - 1 - x / P) * P + x + 1 = A * P := calc
      (P - 1 - x % P) + (A - 1 - x / P) * P + x + 1
        = (P - 1 - x % P + x % P + 1) + (A - 1 - x / P) * P + (x / P) * P := by linarith [hdiv]
      _ = (1 + (A - 1 - x / P) + x / P) * P := by rw [hr1]; ring
      _ = A * P := by rw [hq1]
    omega
  have hr' : P - 1 - x % P < P := by omega
  exact ⟨by rw [hdecomp, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hr', zero_add],
    by rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']⟩

/-- Composition of one-round permutations lifts to composition of $N$-round `kronPerm` maps. -/
theorem kronPerm_trans (σ₁ σ₂ : Equiv.Perm (Fin 4)) (N : ℕ) :
    (kronPerm σ₁ N).trans (kronPerm σ₂ N) = kronPerm (σ₁.trans σ₂) N := by
  induction N with
  | zero => rw [kronPerm_zero, kronPerm_zero, kronPerm_zero]; rfl
  | succ n ih =>
    ext i
    simp only [kronPerm_succ, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.prodCongr_apply, Prod.map_map, ← ih, Equiv.coe_trans]

/-- Applying `symmPerm1 7` across all $N$ rounds reverses the lexicographic state index. -/
@[simp]
theorem kronPerm_rev_eq_rev (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    kronPerm (symmPerm1 7) N i = Fin.rev i := by
  induction N with
  | zero => ext; rw [kronPerm_zero, Equiv.refl_apply, Fin.val_rev]; have := i.isLt; omega
  | succ n ih =>
    ext
    rw [kronPerm_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, symmPerm1_seven_apply, ih, splitOldestRound_symm_val]
    set M := 2 ^ (2 * n)
    have hpow : 2 ^ (2 * (n + 1)) = 4 * M := by dsimp [M]; rw [Nat.mul_add, pow_add]; ring
    have hd : ((splitOldestRound n i).1).val = i.val / M := splitOldestRound_fst_val n i
    have hr : ((splitOldestRound n i).2).val = i.val % M := splitOldestRound_snd_val n i
    have hd_lt : i.val / M < 4 := by simpa [hd] using ((splitOldestRound n i).1).isLt
    have hr_lt : i.val % M < M := Nat.mod_lt _ (by positivity)
    have hdiv : M * (i.val / M) + i.val % M = i.val := Nat.div_add_mod i.val M
    simp only [Fin.val_rev, hd, hr, hpow]
    rcases (by omega : i.val / M = 0 ∨ i.val / M = 1 ∨ i.val / M = 2 ∨ i.val / M = 3) with
      hq | hq | hq | hq <;> rw [hq] at hdiv ⊢ <;> omega

/-- Explicit entry formula for $J_N^8$ (`main.tex:453-460`). -/
theorem actionSwapMatrix_apply (N : ℕ) (i j : Fin (2 ^ (2 * N))) :
    actionSwapMatrix N i j = if Fin.rev i = j then 1 else 0 := by
  simp only [symmMatrix_apply, kronPerm_rev_eq_rev]

/-- Explicit entry formula for $J_N^2$ (`main.tex:618-636`). -/
theorem playerSwapMatrix_apply (N : ℕ) (i j : Fin (2 ^ (2 * N))) :
    playerSwapMatrix N i j = if dualState N i = j then 1 else 0 := by
  simp only [symmMatrix_apply, symmPerm1_one, kronPerm_swapCDDC]

/-- Transpose of $J_N^k$ corresponds to the inverse permutation. -/
theorem symmMatrix_transpose (N : ℕ) (k : Fin 8) :
    (symmMatrix N k)ᵀ =
      Matrix.of fun i j ↦ if (kronPerm (symmPerm1 k) N).symm i = j then 1 else 0 := by
  ext i j
  simp only [Matrix.transpose_apply, symmMatrix_apply, Matrix.of_apply]
  have h : (kronPerm (symmPerm1 k) N j = i) ↔ ((kronPerm (symmPerm1 k) N).symm i = j) := by
    rw [← (kronPerm (symmPerm1 k) N).eq_symm_apply, eq_comm]
  simp only [h]

/-- Right orthogonality identity $J_N^k (J_N^k)^T = I$. -/
theorem symmMatrix_mul_transpose (N : ℕ) (k : Fin 8) :
    symmMatrix N k * (symmMatrix N k)ᵀ = 1 := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]

/-- Left orthogonality identity $(J_N^k)^T J_N^k = I$. -/
theorem transpose_mul_symmMatrix (N : ℕ) (k : Fin 8) :
    (symmMatrix N k)ᵀ * symmMatrix N k = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, symmMatrix_apply, Matrix.one_apply]
  have hrew : ∀ x, (kronPerm (symmPerm1 k) N x = i) ↔
      (x = (kronPerm (symmPerm1 k) N).symm i) := fun _ ↦ (Equiv.eq_symm_apply _).symm
  simp only [hrew, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((kronPerm (symmPerm1 k) N).symm i)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every symmetry matrix $J_N^k$ belongs to $O(2^{2N})$. -/
theorem symmMatrix_mem_orthogonalGroup (N : ℕ) (k : Fin 8) :
    symmMatrix N k ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [Matrix.star_eq_conjTranspose] using symmMatrix_mul_transpose N k

/-- Every symmetry matrix $J_N^k$ satisfies $(\det J_N^k)^2 = 1$. -/
theorem det_symmMatrix_sq (N : ℕ) (k : Fin 8) : (symmMatrix N k).det ^ 2 = 1 := by
  calc
    (symmMatrix N k).det ^ 2
      = (symmMatrix N k).det * ((symmMatrix N k)ᵀ).det := by rw [sq, Matrix.det_transpose]
    _ = (symmMatrix N k * (symmMatrix N k)ᵀ).det := (Matrix.det_mul _ _).symm
    _ = 1 := by rw [symmMatrix_mul_transpose, Matrix.det_one]

/-- Conjugating $M$ by $J_N^k$ permutes rows and columns by `kronPerm (symmPerm1 k) N`. -/
theorem symmMatrix_conj_apply (N : ℕ) (k : Fin 8)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (i j : Fin (2 ^ (2 * N))) :
    (symmMatrix N k * M * (symmMatrix N k)ᵀ) i j =
      M (kronPerm (symmPerm1 k) N i) (kronPerm (symmPerm1 k) N j) := by
  simp [Matrix.mul_apply]

@[simp] theorem symmMatrix_mulVec_apply (N : ℕ) (k : Fin 8)
    (v : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) :
    (symmMatrix N k *ᵥ v) i = v (kronPerm (symmPerm1 k) N i) := by
  simp [Matrix.mulVec, dotProduct]

@[simp] theorem symmMatrix_mulVec_ones (N : ℕ) (k : Fin 8) :
    symmMatrix N k *ᵥ (onesVec N).ofLp = (onesVec N).ofLp := by ext i; simp

@[simp] theorem matVec_symmMatrix_ones (N : ℕ) (k : Fin 8) :
    matVec (symmMatrix N k) (onesVec N) = onesVec N := by ext i; simp

/-- Recursive Kronecker block form of $J_{N+1}^k$ (`main.tex:962-985`). -/
theorem symmMatrix_succ_block (N : ℕ) (k : Fin 8) (d₁ d₂ : Fin 4)
    (r₁ r₂ : Fin (2 ^ (2 * N))) :
    symmMatrix (N + 1) k
        ((splitOldestRound N).symm (d₁, r₁)) ((splitOldestRound N).symm (d₂, r₂)) =
      symmMatrix1 k d₁ d₂ * symmMatrix N k r₁ r₂ := by
  simp only [symmMatrix_apply, symmMatrix1_apply, kronPerm_succ, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_eq,
    Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp] theorem actionSwapMatrix_transpose (N : ℕ) :
    (actionSwapMatrix N)ᵀ = actionSwapMatrix N := by
  ext i j
  simp only [Matrix.transpose_apply, symmMatrix_apply, kronPerm_rev_eq_rev]
  have h : (Fin.rev j = i) ↔ (Fin.rev i = j) := by rw [Fin.rev_eq_iff, eq_comm]
  simp only [h]

@[simp] theorem actionSwapMatrix_mul_self (N : ℕ) :
    actionSwapMatrix N * actionSwapMatrix N = 1 := by
  simpa [actionSwapMatrix_transpose] using symmMatrix_mul_transpose N 7

theorem actionSwapMatrix_conj_apply (N : ℕ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (i j : Fin (2 ^ (2 * N))) :
    (actionSwapMatrix N * M * actionSwapMatrix N) i j = M (Fin.rev i) (Fin.rev j) := by
  have h := symmMatrix_conj_apply N 7 M i j
  simp only [actionSwapMatrix_transpose, kronPerm_rev_eq_rev] at h
  exact h

theorem actionSwapMatrix_mulVec_apply (N : ℕ) (v : Fin (2 ^ (2 * N)) → ℝ)
    (i : Fin (2 ^ (2 * N))) : (actionSwapMatrix N *ᵥ v) i = v (Fin.rev i) := by simp

/-- Vector representation $\varphi(\mathbf{p}) = \mathbf{1}_N - J_N^8 \mathbf{p}$. -/
theorem actionSwapStrategy_eq_onesVec_sub {N : ℕ} (p : StrategySpace N) :
    actionSwapStrategy p = onesVec N - matVec (actionSwapMatrix N) p := by ext i; simp

@[simp] theorem playerSwapMatrix_transpose (N : ℕ) :
    (playerSwapMatrix N)ᵀ = playerSwapMatrix N := by
  ext i j
  simp only [Matrix.transpose_apply, symmMatrix_apply, symmPerm1_one, kronPerm_swapCDDC]
  have hiff : (dualState N j = i) ↔ (dualState N i = j) := by
    constructor <;> (rintro rfl; exact dualState_involutive N _)
  simp [hiff]

@[simp] theorem playerSwapMatrix_mul_self (N : ℕ) :
    playerSwapMatrix N * playerSwapMatrix N = 1 := by
  simpa [playerSwapMatrix_transpose] using symmMatrix_mul_transpose N 1

theorem playerSwapMatrix_conj_apply (N : ℕ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (i j : Fin (2 ^ (2 * N))) :
    (playerSwapMatrix N * M * playerSwapMatrix N) i j =
      M (dualState N i) (dualState N j) := by
  have h := symmMatrix_conj_apply N 1 M i j
  simp only [playerSwapMatrix_transpose, symmPerm1_one, kronPerm_swapCDDC] at h
  exact h

theorem playerSwapMatrix_mulVec_apply (N : ℕ) (v : Fin (2 ^ (2 * N)) → ℝ)
    (i : Fin (2 ^ (2 * N))) : (playerSwapMatrix N *ᵥ v) i = v (dualState N i) := by simp

/-- Recursive $4 \times 4$ block structure of $J_{N+1}^2$ (`\label{eq: recursive J2}`,
`main.tex:629-636`). -/
theorem playerSwapMatrix_succ_apply (N : ℕ) (i j : Fin (2 ^ (2 * (N + 1)))) :
    playerSwapMatrix (N + 1) i j =
      if swapCDDC (splitOldestRound N i).1 = (splitOldestRound N j).1 then
        playerSwapMatrix N (splitOldestRound N i).2 (splitOldestRound N j).2
      else 0 := by
  have h := symmMatrix_succ_block N 1 (splitOldestRound N i).1 (splitOldestRound N j).1
    (splitOldestRound N i).2 (splitOldestRound N j).2
  rw [Prod.mk.eta, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  refine h.trans ?_
  simp only [symmMatrix1_apply, symmPerm1_one]
  split_ifs <;> simp

/-- `dualState N` commutes with lexicographic state reversal `Fin.rev`. -/
theorem dualState_rev (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    dualState N (Fin.rev i) = Fin.rev (dualState N i) := by
  have hcomm : swapCDDC.trans (symmPerm1 7) = (symmPerm1 7).trans swapCDDC := by
    ext x; fin_cases x <;> simp
  have hk := Equiv.congr_fun (kronPerm_trans swapCDDC (symmPerm1 7) N) i
  have hk' := Equiv.congr_fun (kronPerm_trans (symmPerm1 7) swapCDDC N) i
  rw [hcomm] at hk
  simpa [Equiv.trans_apply] using hk'.trans hk.symm

@[simp] theorem dualState_zero_state (N : ℕ) : dualState N (0 : Fin (2 ^ (2 * N))) = 0 := by
  induction N with
  | zero => rw [dualState_zero]; rfl
  | succ n ih =>
    ext
    rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, splitOldestRound_symm_val]
    have h1 : (splitOldestRound n 0).1 = 0 := by ext; simp [splitOldestRound_fst_val]
    have h2 : (splitOldestRound n 0).2 = 0 := by ext; simp [splitOldestRound_snd_val]
    simp [h1, h2, ih]

theorem rev_zero_eq_lastState (N : ℕ) : Fin.rev (0 : Fin (2 ^ (2 * N))) = lastState N := by
  ext; simp [Fin.val_rev]

@[simp] theorem dualState_lastState (N : ℕ) : dualState N (lastState N) = lastState N := by
  rw [← rev_zero_eq_lastState, dualState_rev, dualState_zero_state]

theorem playerSwapMatrix_zero_left (N : ℕ) (j : Fin (2 ^ (2 * N))) :
    playerSwapMatrix N 0 j = if 0 = j then 1 else 0 := by simp

theorem playerSwapMatrix_lastState_left (N : ℕ) (j : Fin (2 ^ (2 * N))) :
    playerSwapMatrix N (lastState N) j = if lastState N = j then 1 else 0 := by simp

theorem playerSwapMatrix_lastState_right (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    playerSwapMatrix N i (lastState N) = if i = lastState N then 1 else 0 := by
  rw [← playerSwapMatrix_transpose, Matrix.transpose_apply, playerSwapMatrix_lastState_left]
  simp [eq_comm]

/-! ### Part 2: Section 3.1 — Theorem 3.1 (`thm: symmetry of M`) and Observation 3.2 -/

theorem skewTranspose_transpose_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : skewTranspose Mᵀ i j = M (Fin.rev i) (Fin.rev j) := by
  simp [Matrix.transpose_apply]

/-- Transpose and skew-transpose commute on any square matrix (`main.tex:554`). -/
theorem skewTranspose_transpose_comm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (skewTranspose M)ᵀ = skewTranspose Mᵀ := by ext i j; simp [Matrix.transpose_apply]

/-- Conjugating any $2^{2N} \times 2^{2N}$ matrix by $J_N^8$ yields `(Mᵀ)^τ` (`main.tex:564`). -/
theorem actionSwapMatrix_conj_eq_skewTranspose_transpose (N : ℕ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    actionSwapMatrix N * M * actionSwapMatrix N = skewTranspose Mᵀ := by
  ext i j; rw [actionSwapMatrix_conj_apply, skewTranspose_transpose_apply]

theorem pos_of_fin_four_mul {m : ℕ} (i : Fin (4 * m)) : 0 < m := by have := i.isLt; omega

/-- Simultaneous reversal of row and column order on a rectangular `m × k` matrix
(`main.tex:554-560`). -/
def revSubmatrix {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun r c ↦ A (Fin.rev r) (Fin.rev c)

@[simp] theorem revSubmatrix_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (r : Fin m) (c : Fin k) : revSubmatrix A r c = A (Fin.rev r) (Fin.rev c) := by rfl

/-- Vertical 4-strip stacking `(M₁; M₂; M₃; M₄)` as in `(\ref{eq: memory N-1 matrix})`
(`main.tex:306-314`). -/
def stripStack4 {m k : ℕ} (B : Fin 4 → Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin (4 * m)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    B ⟨i.val / m, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
      ⟨i.val % m, Nat.mod_lt _ (pos_of_fin_four_mul i)⟩ j

@[simp] theorem stripStack4_apply {m k : ℕ} (B : Fin 4 → Matrix (Fin m) (Fin k) ℝ)
    (i : Fin (4 * m)) (j : Fin k) :
    stripStack4 B i j =
      B ⟨i.val / m, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
        ⟨i.val % m, Nat.mod_lt _ (pos_of_fin_four_mul i)⟩ j := by rfl

/-- Four-block diagonal placement `diag(M₁, M₂, M₃, M₄)` as in `(\ref{eq:block})`
(`main.tex:541-548`). -/
def diagBlock4 {m k : ℕ} (B : Fin 4 → Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin (4 * m)) (Fin (4 * k)) ℝ :=
  Matrix.of fun i j ↦
    let d : Fin 4 := ⟨i.val / m, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
    let c : Fin 4 := ⟨j.val / k, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩
    if d = c then
      B d ⟨i.val % m, Nat.mod_lt _ (pos_of_fin_four_mul i)⟩
        ⟨j.val % k, Nat.mod_lt _ (pos_of_fin_four_mul j)⟩
    else 0

@[simp] theorem diagBlock4_apply {m k : ℕ} (B : Fin 4 → Matrix (Fin m) (Fin k) ℝ)
    (i : Fin (4 * m)) (j : Fin (4 * k)) :
    diagBlock4 B i j =
      let d : Fin 4 := ⟨i.val / m, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
      let c : Fin 4 := ⟨j.val / k, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩
      if d = c then
        B d ⟨i.val % m, Nat.mod_lt _ (pos_of_fin_four_mul i)⟩
          ⟨j.val % k, Nat.mod_lt _ (pos_of_fin_four_mul j)⟩
      else 0 := by rfl

private theorem rev_four_mul_div_mod {m : ℕ} (i : Fin (4 * m)) :
    (Fin.rev i).val / m = 3 - i.val / m ∧ (Fin.rev i).val % m = m - 1 - i.val % m := by
  have h := sub_one_sub_div_mod (pos_of_fin_four_mul i) i.isLt
  have hrev : (Fin.rev i).val = 4 * m - 1 - i.val := by rw [Fin.val_rev]; omega
  rwa [← hrev] at h

private theorem fin_rev_div_four_mul {m : ℕ} (i : Fin (4 * m)) :
    (⟨(Fin.rev i).val / m, Nat.div_lt_of_lt_mul (by linarith [(Fin.rev i).isLt])⟩ : Fin 4) =
      Fin.rev ⟨i.val / m, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩ := by
  have hdiv := (rev_four_mul_div_mod i).1
  have hq : i.val / m < 4 := Nat.div_lt_of_lt_mul (by linarith [i.isLt])
  ext; dsimp only; rw [hdiv, Fin.val_rev]; dsimp only; omega

private theorem fin_rev_mod_four_mul {m : ℕ} (i : Fin (4 * m)) :
    (⟨(Fin.rev i).val % m, Nat.mod_lt _ (pos_of_fin_four_mul (Fin.rev i))⟩ : Fin m) =
      Fin.rev ⟨i.val % m, Nat.mod_lt _ (pos_of_fin_four_mul i)⟩ := by
  have hmod := (rev_four_mul_div_mod i).2
  have hr : i.val % m < m := Nat.mod_lt _ (pos_of_fin_four_mul i)
  ext; dsimp only; rw [hmod, Fin.val_rev]; dsimp only; omega

/-- **Observation 3.2 (part 1, `main.tex:556-560`)**: reversing rows and columns of the 4-strip
stacked matrix `(\ref{eq: memory N-1 matrix})` reverses each constituent strip and swaps strip `d`
with strip `Fin.rev d`. -/
theorem stripStack4_rev {m k : ℕ} (B : Fin 4 → Matrix (Fin m) (Fin k) ℝ) :
    revSubmatrix (stripStack4 B) = stripStack4 (fun d ↦ revSubmatrix (B (Fin.rev d))) := by
  ext i j
  simp only [revSubmatrix_apply, stripStack4_apply, fin_rev_div_four_mul, fin_rev_mod_four_mul]

/-- **Observation 3.2 (part 2, `main.tex:556-560`)**: reversing rows and columns of the 4-block
diagonal matrix `(\ref{eq:block})` transforms the four blocks by the exact same strip-reversal map
`d ↦ revSubmatrix (B (Fin.rev d))` as `stripStack4_rev`. -/
theorem diagBlock4_rev {m k : ℕ} (B : Fin 4 → Matrix (Fin m) (Fin k) ℝ) :
    revSubmatrix (diagBlock4 B) = diagBlock4 (fun d ↦ revSubmatrix (B (Fin.rev d))) := by
  ext i j
  simp only [revSubmatrix_apply, diagBlock4_apply, fin_rev_div_four_mul, fin_rev_mod_four_mul,
    Fin.rev_injective.eq_iff]

private theorem quadrupleProb_one_sub (y z : ℝ) (d : Fin 4) :
    quadrupleProb (1 - y) (1 - z) d = quadrupleProb y z (Fin.rev d) := by fin_cases d <;> simp

/-- **Theorem 3.1 (skew-transpose form, `main.tex:464-467`)**:
$\mathbf{M}_N(\varphi(\mathbf{p}), \varphi(\mathbf{q})) = (\mathbf{M}_N(\mathbf{p},
\mathbf{q})^T)^\tau$. -/
theorem transitionMatrix_actionSwapStrategy_eq_skewTranspose {N : ℕ} (hN : 1 ≤ N)
    (p q : StrategySpace N) :
    transitionMatrix N (actionSwapStrategy p) (actionSwapStrategy q) =
      skewTranspose (transitionMatrix N p q)ᵀ := by
  ext i j
  rw [skewTranspose_transpose_apply, transitionMatrix_apply, transitionMatrix_apply]
  set M := 2 ^ (2 * (N - 1))
  have hM : 0 < M := by positivity
  have hpow : 2 ^ (2 * N) = 4 * M := by
    conv_lhs => rw [← Nat.sub_add_cancel hN]
    dsimp [M]; rw [Nat.mul_add, pow_add]; ring
  have hi_lt : i.val < 4 * M := by linarith [i.isLt]
  have hj_lt : j.val < 4 * M := by linarith [j.isLt]
  have hrev_j : (Fin.rev j).val = 2 ^ (2 * N) - (j.val + 1) := Fin.val_rev j
  have hj_div : (Fin.rev j).val / 4 = M - 1 - j.val / 4 := by omega
  have hj_mod : (Fin.rev j).val % 4 = 3 - j.val % 4 := by omega
  have hi_mod : (Fin.rev i).val % M = M - 1 - i.val % M := by
    have h := (rev_four_mul_div_mod ⟨i.val, hi_lt⟩).2
    have hrev_eq : (Fin.rev (⟨i.val, hi_lt⟩ : Fin (4 * M))).val = (Fin.rev i).val := by
      rw [Fin.val_rev, Fin.val_rev]; dsimp; omega
    simpa only [← hrev_eq] using h
  have hj_q_lt : j.val / 4 < M := by omega
  have hi_r_lt : i.val % M < M := Nat.mod_lt _ hM
  have hcond : ((Fin.rev j).val / 4 = (Fin.rev i).val % M) ↔ (j.val / 4 = i.val % M) := by
    rw [hj_div, hi_mod]; omega
  have hmod_fin :
      Fin.rev (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
        ⟨(Fin.rev j).val % 4, Nat.mod_lt _ (by decide)⟩ := by
    ext; dsimp only; rw [Fin.val_rev, hj_mod]; dsimp only; omega
  simp only [hcond]
  split_ifs with hc
  · rw [actionSwapStrategy_apply, actionSwapStrategy_apply, dualState_rev,
      quadrupleProb_one_sub, hmod_fin]
  · rfl

/-- **Theorem 3.1 (conjugation form, `main.tex:464-467`)**:
$\mathbf{M}_N(\varphi(\mathbf{p}), \varphi(\mathbf{q})) = J_N^8 \mathbf{M}_N(\mathbf{p},
\mathbf{q}) J_N^8$. -/
theorem transitionMatrix_actionSwapStrategy_eq_conj {N : ℕ} (hN : 1 ≤ N)
    (p q : StrategySpace N) :
    transitionMatrix N (actionSwapStrategy p) (actionSwapStrategy q) =
      actionSwapMatrix N * transitionMatrix N p q * actionSwapMatrix N := by
  rw [transitionMatrix_actionSwapStrategy_eq_skewTranspose hN,
    actionSwapMatrix_conj_eq_skewTranspose_transpose]

/-! ### Part 3: Section 3.1 — Lemma 3.3 (`st: lemma payoff vector zero sum`) -/

/-- Reversing the history index `i` reverses the action pair in every round `k`. -/
theorem roundPair_rev (N : ℕ) (i : Fin (2 ^ (2 * N))) (k : Fin N) :
    roundPair N (Fin.rev i) k = Fin.rev (roundPair N i k) := by
  ext
  simp only [val_roundPair, Fin.val_rev]
  have hpow : 2 ^ (2 * N) = (4 * 4 ^ k.val) * 4 ^ (N - 1 - k.val) := by
    have hk : k.val + 1 + (N - 1 - k.val) = N := by omega
    calc
      2 ^ (2 * N) = (2 ^ 2) ^ N := pow_mul 2 2 N
      _ = 4 ^ (k.val + 1 + (N - 1 - k.val)) := by norm_num [hk]
      _ = (4 * 4 ^ k.val) * 4 ^ (N - 1 - k.val) := by rw [pow_add, pow_add]; ring
  have hrev : 2 ^ (2 * N) - (i.val + 1) =
      (4 * 4 ^ k.val) * 4 ^ (N - 1 - k.val) - 1 - i.val := by omega
  have hq : i.val / 4 ^ (N - 1 - k.val) < 4 * 4 ^ k.val :=
    Nat.div_lt_of_lt_mul (by linarith [i.isLt])
  rw [hrev, (sub_one_sub_div_mod (by positivity) (by linarith [i.isLt])).1]
  omega

private theorem stageRoundPayoff_rev_of_hasEqualGains {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : HasEqualGains U) (d : Fin 4) :
    stageRoundPayoff U (Fin.rev d) = U 0 0 + U 1 1 - stageRoundPayoff U d := by
  have h := hasEqualGains_iff.mp hU; fin_cases d <;> simp <;> linarith

/-- **Lemma 3.3 (`\label{st: lemma payoff vector zero sum}`, `main.tex:567-575`)**: for any stage
game `U` with equal gains from switching ($R + P = T + S$) and memory $N \ge 1$,
$-\mathbf{f}_N + (R + P)\mathbf{1}_N = J_N^8 \mathbf{f}_N$. -/
theorem neg_payoffVec_add_ones_eq_actionSwap {N : ℕ} (hN : 1 ≤ N)
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : HasEqualGains U) :
    -payoffVec N U + (U 0 0 + U 1 1) • onesVec N =
      matVec (actionSwapMatrix N) (payoffVec N U) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  ext i
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
    mul_one, matVec_apply, actionSwapMatrix_mulVec_apply, payoffVec_apply]
  have hsum : ∑ k : Fin N, stageRoundPayoff U (roundPair N (Fin.rev i) k) =
      (N : ℝ) * (U 0 0 + U 1 1) - ∑ k : Fin N, stageRoundPayoff U (roundPair N i k) := by
    simp_rw [roundPair_rev, stageRoundPayoff_rev_of_hasEqualGains hU, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]; field_simp [hN0]; ring

/-- Existential form of **Lemma 3.3** (`main.tex:569-574`). -/
theorem exists_const_neg_payoffVec_add_ones_eq_actionSwap {N : ℕ} (hN : 1 ≤ N)
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : HasEqualGains U) :
    ∃ K : ℝ, -payoffVec N U + K • onesVec N =
      matVec (actionSwapMatrix N) (payoffVec N U) :=
  ⟨U 0 0 + U 1 1, neg_payoffVec_add_ones_eq_actionSwap hN hU⟩

/-! ### Part 4: Section 3.2 — Supporting Lemmas and Theorem 3.4 (`st: decomposition memory N`) -/

private theorem mul_four_mul_add_div_mod (a M b : ℕ) :
    (a * (4 * M) + b) / 4 = a * M + b / 4 ∧ (a * (4 * M) + b) % 4 = b % 4 := by
  have h : a * (4 * M) + b = b + (a * M) * 4 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by decide : 0 < 4), Nat.add_mul_mod_self_right, add_comm]
  exact ⟨rfl, rfl⟩

private theorem dualState_div_mod_four (n : ℕ) (j : Fin (2 ^ (2 * (n + 1)))) :
    (dualState (n + 1) j).val / 4 =
        (dualState n ⟨j.val / 4, by
          have hp : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by rw [Nat.mul_add, pow_add]; ring
          have := j.isLt; omega⟩).val ∧
      (dualState (n + 1) j).val % 4 =
        (swapCDDC ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩).val := by
  induction n with
  | zero =>
    have hj4 : j.val < 4 := by simp
    have hsplit : (splitOldestRound 0 j).1 = ⟨j.val, hj4⟩ := by
      ext; rw [splitOldestRound_fst_val]; simp
    have hval : (dualState 1 j).val = (swapCDDC ⟨j.val, hj4⟩).val := by
      rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
        Prod.map_apply, splitOldestRound_symm_val, hsplit]
      have h2 : (dualState 0 (splitOldestRound 0 j).2).val = 0 := by omega
      rw [h2]; simp
    have hlt4 : (swapCDDC ⟨j.val, hj4⟩).val < 4 := (swapCDDC _).isLt
    have hmod_eq : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨j.val, hj4⟩ := by
      ext; simp [Nat.mod_eq_of_lt hj4]
    refine ⟨?_, by rw [hval, Nat.mod_eq_of_lt hlt4, hmod_eq]⟩
    rw [hval, Nat.div_eq_of_lt hlt4]
    have hd0 : (dualState 0 ⟨j.val / 4, by omega⟩).val = 0 := by omega
    omega
  | succ m ih =>
    set M := 2 ^ (2 * m)
    have hM : 0 < M := by positivity
    have hP : 2 ^ (2 * (m + 1)) = 4 * M := by dsimp [M]; rw [Nat.mul_add, pow_add]; ring
    set d := (splitOldestRound (m + 1) j).1
    set r := (splitOldestRound (m + 1) j).2
    obtain ⟨ih_div, ih_mod⟩ := ih r
    have hj_eq : j.val = d.val * (4 * M) + r.val := by
      have h := congrArg Fin.val ((splitOldestRound (m + 1)).symm_apply_apply j)
      rw [splitOldestRound_symm_val] at h
      exact h.symm.trans (by rw [congrArg (d.val * ·) hP])
    have hdual_eq : (dualState (m + 2) j).val =
        (swapCDDC d).val * (4 * M) + (dualState (m + 1) r).val := by
      rw [dualState_succ (m + 1), Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
        Prod.map_apply, splitOldestRound_symm_val]
      change (swapCDDC d).val * 2 ^ (2 * (m + 1)) + (dualState (m + 1) r).val = _
      rw [congrArg ((swapCDDC d).val * ·) hP]
    obtain ⟨lhs_div, lhs_mod⟩ := mul_four_mul_add_div_mod (swapCDDC d).val M (dualState (m + 1) r)
    obtain ⟨hj_div, hj_mod⟩ := mul_four_mul_add_div_mod d.val M r.val
    rw [← hdual_eq] at lhs_div lhs_mod
    rw [← hj_eq] at hj_div hj_mod
    have hr_div_lt : r.val / 4 < M := by have := r.isLt; omega
    let qFin : Fin (2 ^ (2 * (m + 1))) := ⟨j.val / 4, by
      have := d.isLt
      rcases (by omega : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3) with
        hd | hd | hd | hd <;> rw [hj_div, hd] <;> omega⟩
    have hq1 : (splitOldestRound m qFin).1 = d := by
      ext; rw [splitOldestRound_fst_val]; change (j.val / 4) / M = d.val
      rw [hj_div, add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr_div_lt, zero_add]
    have hq2 : (splitOldestRound m qFin).2 = ⟨r.val / 4, hr_div_lt⟩ := by
      ext; rw [splitOldestRound_snd_val]; change (j.val / 4) % M = r.val / 4
      rw [hj_div, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_div_lt]
    refine ⟨?_, by rw [lhs_mod, ih_mod]; congr 2; ext; exact hj_mod.symm⟩
    rw [lhs_div, ih_div, show (⟨j.val / 4, _⟩ : Fin (2 ^ (2 * (m + 1)))) = qFin from rfl,
      dualState_succ m, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, splitOldestRound_symm_val, hq1, hq2]

private theorem quadrupleProb_swapCDDC (y z : ℝ) (d : Fin 4) :
    quadrupleProb y z (swapCDDC d) = quadrupleProb z y d := by fin_cases d <;> simp [mul_comm]

/-- **Supporting Lemma 2 (`main.tex:677-679`)**: $J_N^2 \mathbf{M}_N(\mathbf{p}, \mathbf{q})
J_N^2 = \mathbf{M}_N(\mathbf{q}, \mathbf{p})$. -/
theorem playerSwapMatrix_conj_transitionMatrix (N : ℕ) (p q : StrategySpace N) :
    playerSwapMatrix N * transitionMatrix N p q * playerSwapMatrix N = transitionMatrix N q p := by
  ext i j; rw [playerSwapMatrix_conj_apply]
  cases N with
  | zero => fin_cases i; fin_cases j; simp [dualState_zero, mul_comm]
  | succ n =>
    simp only [transitionMatrix_apply, Nat.add_sub_cancel, dualState_involutive]
    obtain ⟨hj_div, hj_mod⟩ := dualState_div_mod_four n j
    have hi_mod : (dualState (n + 1) i).val % 2 ^ (2 * n) =
        (dualState n (splitOldestRound n i).2).val := by
      have h := splitOldestRound_snd_val n (dualState (n + 1) i)
      conv_lhs at h =>
        rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
          Equiv.prodCongr_apply, Prod.map_snd]
      exact h.symm
    have hcond : ((dualState (n + 1) j).val / 4 = (dualState (n + 1) i).val % 2 ^ (2 * n)) ↔
        (j.val / 4 = i.val % 2 ^ (2 * n)) := by
      rw [hj_div, hi_mod, ← Fin.ext_iff, (dualState n).injective.eq_iff, Fin.ext_iff,
        splitOldestRound_snd_val]
    have hmod_fin : (⟨(dualState (n + 1) j).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
        swapCDDC ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ := by ext; exact hj_mod
    simp only [hcond]
    split_ifs with hc
    · rw [hmod_fin, quadrupleProb_swapCDDC]
    · rfl

private theorem pressDysonMatrix_eq_updateCol (N : ℕ) (p q v : StrategySpace N) :
    pressDysonMatrix N p q v = (transitionMatrix N p q - 1).updateCol (lastState N) v.ofLp := by
  ext i j; simp [Matrix.updateCol_apply]

/-- **Supporting Lemma 1 (`main.tex:659-675`, conjugation step)**: conjugating the column-replaced
matrix $(M(\mathbf{q}, \mathbf{p}) - I)[\text{last} \leftarrow \mathbf{v}]$ by $J_N^2$. -/
theorem pressDysonMatrix_conj_of_conj_eq {N : ℕ}
    (M_fn : StrategySpace N → StrategySpace N →
      Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ)
    {p q : StrategySpace N} (v : StrategySpace N)
    (hM : playerSwapMatrix N * M_fn p q * playerSwapMatrix N = M_fn q p) :
    playerSwapMatrix N * ((M_fn q p - 1).updateCol (lastState N) v.ofLp) * playerSwapMatrix N =
      (M_fn p q - 1).updateCol (lastState N) (matVec (playerSwapMatrix N) v).ofLp := by
  have hM_inv : playerSwapMatrix N * M_fn q p * playerSwapMatrix N = M_fn p q := by
    rw [← hM]
    calc
      playerSwapMatrix N * (playerSwapMatrix N * M_fn p q * playerSwapMatrix N) *
          playerSwapMatrix N
        = (playerSwapMatrix N * playerSwapMatrix N) *
            (M_fn p q * (playerSwapMatrix N * playerSwapMatrix N)) := by
              simp only [Matrix.mul_assoc]
      _ = M_fn p q := by rw [playerSwapMatrix_mul_self, Matrix.mul_one, Matrix.one_mul]
  have hM_sub : playerSwapMatrix N * (M_fn q p - 1) * playerSwapMatrix N = M_fn p q - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hM_inv, Matrix.mul_one, playerSwapMatrix_mul_self]
  ext i j
  have hsub_ij : (M_fn q p - 1) (dualState N i) (dualState N j) = (M_fn p q - 1) i j := by
    rw [← hM_sub, playerSwapMatrix_conj_apply]
  rw [playerSwapMatrix_conj_apply, Matrix.updateCol_apply, Matrix.updateCol_apply]
  have hlast : (dualState N j = lastState N) ↔ (j = lastState N) :=
    ⟨fun h ↦ (dualState N).injective (by simpa using h), fun h ↦ by subst h; simp⟩
  simp only [hlast]
  split_ifs with hj
  · rw [matVec_apply, playerSwapMatrix_mulVec_apply]
  · exact hsub_ij

/-- **Supporting Lemma 1 (`main.tex:659-675`, determinant sufficiency)**. -/
theorem det_updateCol_eq_of_playerSwap_conj {N : ℕ}
    (M_fn : StrategySpace N → StrategySpace N →
      Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ)
    {p q : StrategySpace N} (v : StrategySpace N)
    (hM : playerSwapMatrix N * M_fn p q * playerSwapMatrix N = M_fn q p) :
    ((M_fn q p - 1).updateCol (lastState N) v.ofLp).det =
      ((M_fn p q - 1).updateCol (lastState N) (matVec (playerSwapMatrix N) v).ofLp).det := by
  rw [← pressDysonMatrix_conj_of_conj_eq M_fn v hM, Matrix.det_mul, Matrix.det_mul]
  linear_combination -(((M_fn q p - 1).updateCol (lastState N) v.ofLp).det) * det_symmMatrix_sq N 1

theorem pressDysonMatrix_conj_playerSwap (N : ℕ) (p q v : StrategySpace N) :
    playerSwapMatrix N * pressDysonMatrix N q p v * playerSwapMatrix N =
      pressDysonMatrix N p q (matVec (playerSwapMatrix N) v) := by
  rw [pressDysonMatrix_eq_updateCol, pressDysonMatrix_eq_updateCol]
  exact pressDysonMatrix_conj_of_conj_eq (transitionMatrix N) v
    (playerSwapMatrix_conj_transitionMatrix N p q)

/-- Exchanging $\mathbf{p}$ and $\mathbf{q}$ in `pressDysonDet` replaces `v` by `J_N^2 v`. -/
theorem pressDysonDet_swap (N : ℕ) (v p q : StrategySpace N) :
    pressDysonDet N v q p = pressDysonDet N (matVec (playerSwapMatrix N) v) p q := by
  rw [pressDysonDet_def, pressDysonDet_def, pressDysonMatrix_eq_updateCol,
    pressDysonMatrix_eq_updateCol]
  exact det_updateCol_eq_of_playerSwap_conj (transitionMatrix N) v
    (playerSwapMatrix_conj_transitionMatrix N p q)

theorem pressDysonDet_onesVec_comm (N : ℕ) (p q : StrategySpace N) :
    pressDysonDet N (onesVec N) q p = pressDysonDet N (onesVec N) p q := by
  rw [pressDysonDet_swap, matVec_symmMatrix_ones]

private theorem pressDysonDet_add (N : ℕ) (u v p q : StrategySpace N) :
    pressDysonDet N (u + v) p q = pressDysonDet N u p q + pressDysonDet N v p q := by
  rw [pressDysonDet_def, pressDysonDet_def, pressDysonDet_def, pressDysonMatrix_eq_updateCol,
    pressDysonMatrix_eq_updateCol, pressDysonMatrix_eq_updateCol]
  exact Matrix.det_updateCol_add _ _ u.ofLp v.ofLp

private theorem pressDysonDet_smul (N : ℕ) (c : ℝ) (v p q : StrategySpace N) :
    pressDysonDet N (c • v) p q = c * pressDysonDet N v p q := by
  rw [pressDysonDet_def, pressDysonDet_def, pressDysonMatrix_eq_updateCol,
    pressDysonMatrix_eq_updateCol]
  exact Matrix.det_updateCol_smul _ _ c v.ofLp

private theorem pressDysonDet_sub (N : ℕ) (u v p q : StrategySpace N) :
    pressDysonDet N (u - v) p q = pressDysonDet N u p q - pressDysonDet N v p q := by
  rw [sub_eq_add_neg, pressDysonDet_add, ← neg_one_smul ℝ v, pressDysonDet_smul]; ring

/-- **Theorem 3.4 (`\label{st: decomposition memory N}`, `main.tex:642-644`)**:
$A(\mathbf{p}, \mathbf{q}) = A_s(\mathbf{p}, \mathbf{q}) + A_a(\mathbf{p}, \mathbf{q})$. -/
theorem payoffDet_eq_symm_add_antisymm (N : ℕ) (f p q : StrategySpace N) :
    payoffDet N f p q = symmPayoffDet N f p q + antisymmPayoffDet N f p q := by
  rw [symmPayoffDet_def, antisymmPayoffDet_def]; ring

/-- **Theorem 3.4 (Eq. (3.7), `main.tex:647-649`)**: symmetric determinant formula. -/
theorem symmPayoffDet_eq_det_div (N : ℕ) (f p q : StrategySpace N) :
    symmPayoffDet N f p q = (1 / 2 : ℝ) *
      (pressDysonDet N (matVec (playerSwapMatrix N) f + f) p q /
        pressDysonDet N (onesVec N) p q) := by
  rw [symmPayoffDet_def, payoffDet_def, payoffDet_def, pressDysonDet_swap N f p q,
    pressDysonDet_onesVec_comm N p q, ← add_div, add_comm (pressDysonDet N f p q),
    ← pressDysonDet_add]

theorem symmPayoffDet_eq_payoffDet (N : ℕ) (f p q : StrategySpace N) :
    symmPayoffDet N f p q =
      payoffDet N ((1 / 2 : ℝ) • (f + matVec (playerSwapMatrix N) f)) p q := by
  rw [payoffDet_def, pressDysonDet_smul, add_comm f, mul_div_assoc, ← symmPayoffDet_eq_det_div]

/-- **Theorem 3.4 (`main.tex:650`)**: symmetry $A_s(\mathbf{p}, \mathbf{q}) =
A_s(\mathbf{q}, \mathbf{p})$. -/
theorem symmPayoffDet_comm (N : ℕ) (f p q : StrategySpace N) :
    symmPayoffDet N f p q = symmPayoffDet N f q p := by
  rw [symmPayoffDet_def, symmPayoffDet_def, add_comm]

/-- **Theorem 3.4 (Eq. (3.8), `main.tex:651-653`)**: anti-symmetric determinant formula. -/
theorem antisymmPayoffDet_eq_det_div (N : ℕ) (f p q : StrategySpace N) :
    antisymmPayoffDet N f p q = (1 / 2 : ℝ) *
      (pressDysonDet N (f - matVec (playerSwapMatrix N) f) p q /
        pressDysonDet N (onesVec N) p q) := by
  rw [antisymmPayoffDet_def, payoffDet_def, payoffDet_def, pressDysonDet_swap N f p q,
    pressDysonDet_onesVec_comm N p q, ← sub_div, ← pressDysonDet_sub]

theorem antisymmPayoffDet_eq_payoffDet (N : ℕ) (f p q : StrategySpace N) :
    antisymmPayoffDet N f p q =
      payoffDet N ((1 / 2 : ℝ) • (f - matVec (playerSwapMatrix N) f)) p q := by
  rw [payoffDet_def, pressDysonDet_smul, mul_div_assoc, ← antisymmPayoffDet_eq_det_div]

/-- **Theorem 3.4 (sharp anti-symmetry of $A_a$, repairing `main.tex:654`)**. -/
theorem antisymmPayoffDet_swap (N : ℕ) (f p q : StrategySpace N) :
    antisymmPayoffDet N f p q = -antisymmPayoffDet N f q p := by
  rw [antisymmPayoffDet_def, antisymmPayoffDet_def]; ring

@[simp] theorem antisymmPayoffDet_self (N : ℕ) (f q : StrategySpace N) :
    antisymmPayoffDet N f q q = 0 := by rw [antisymmPayoffDet_def, sub_self, mul_zero]

/-- Explicit counterexample to the literal formula $A_a(\mathbf{p}, \mathbf{q}) =
-A_a(\mathbf{q}, \mathbf{q})$ at `main.tex:654` on interior memory-1 donation-game strategies. -/
theorem counterexample_thm3_4_literal :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (p q : StrategySpace 1),
      IsPrisonersDilemma U ∧ HasEqualGains U ∧
        p ∈ openStrategyCube 1 ∧ q ∈ openStrategyCube 1 ∧
        antisymmPayoffDet 1 (payoffVec 1 U) p q ≠ -antisymmPayoffDet 1 (payoffVec 1 U) q q := by
  refine ⟨donationStageMatrix 2 1, (3 / 4 : ℝ) • onesVec 1, (1 / 4 : ℝ) • onesVec 1,
    isPrisonersDilemma_donationStageMatrix (by norm_num) (by norm_num),
    hasEqualGains_donationStageMatrix 2 1, ?_, ?_, ?_⟩
  · simp [mem_openStrategyCube_iff]; norm_num
  · simp [mem_openStrategyCube_iff]; norm_num
  · have hlast : lastState 1 = 3 := by ext; simp
    have hrp : ∀ i : Fin (2 ^ (2 * 1)), roundPair 1 i 0 = ⟨i.val, i.isLt⟩ := fun i ↦ by ext; simp
    rw [antisymmPayoffDet_self, neg_zero, antisymmPayoffDet_def, payoffDet_def, payoffDet_def,
      pressDysonDet_def, pressDysonDet_def, pressDysonDet_def, pressDysonDet_def]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.one_apply, hlast, hrp]
    norm_num

/-! ### Part 5: Lemma 3.7 (`st: lemma classification`) — Orthogonal Invariance -/

private theorem transpose_mul_of_mem_orthogonalGroup {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Oᵀ * O = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hO)

private theorem mulVec_eq_vecMul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : A *ᵥ v = v ᵥ* Aᵀ := by
  ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

/-- **Lemma 3.7 (`\label{st: lemma classification}`, `main.tex:799-802`)**: stationary-distribution
equivariance $(O \nu)^T (O M O^T) = (O (\nu^T M)^T)^T$. -/
theorem orthogonal_vecMul_conj {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (ν : StrategySpace N) :
    (O *ᵥ ν.ofLp) ᵥ* (O * M * Oᵀ) = O *ᵥ (ν.ofLp ᵥ* M) := by
  have hOTO : Oᵀ * O = 1 := transpose_mul_of_mem_orthogonalGroup hO
  calc
    (O *ᵥ ν.ofLp) ᵥ* (O * M * Oᵀ)
      = (ν.ofLp ᵥ* Oᵀ) ᵥ* (O * M * Oᵀ) := by rw [mulVec_eq_vecMul_transpose]
    _ = ν.ofLp ᵥ* ((Oᵀ * O) * (M * Oᵀ)) := by simp [Matrix.vecMul_vecMul, Matrix.mul_assoc]
    _ = (ν.ofLp ᵥ* M) ᵥ* Oᵀ := by rw [hOTO, Matrix.one_mul, Matrix.vecMul_vecMul]
    _ = O *ᵥ (ν.ofLp ᵥ* M) := by rw [mulVec_eq_vecMul_transpose]

theorem orthogonal_vecMul_conj_fixed_iff {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (ν : StrategySpace N) :
    (O *ᵥ ν.ofLp) ᵥ* (O * M * Oᵀ) = O *ᵥ ν.ofLp ↔ ν.ofLp ᵥ* M = ν.ofLp := by
  rw [orthogonal_vecMul_conj hO]
  have hOTO : Oᵀ * O = 1 := transpose_mul_of_mem_orthogonalGroup hO
  exact ⟨fun h ↦ by simpa [Matrix.mulVec_mulVec, hOTO] using congrArg (Oᵀ *ᵥ ·) h,
    congrArg (O *ᵥ ·)⟩

/-- **Lemma 3.7 (`\label{st: lemma classification}`, `main.tex:789-804`)**:
$\langle O\nu, O\mathbf{f} \rangle = \langle \nu, \mathbf{f} \rangle$. -/
theorem inner_matVec_orthogonal {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 ^ (2 * N))) ℝ) (ν f : StrategySpace N) :
    inner ℝ (matVec O ν) (matVec O f) = inner ℝ ν f := by
  have hOTO : Oᵀ * O = 1 := transpose_mul_of_mem_orthogonalGroup hO
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, funext (matVec_apply O f), funext (matVec_apply O ν)]
  calc
    (O *ᵥ f.ofLp) ⬝ᵥ (O *ᵥ ν.ofLp)
      = ((f.ofLp ᵥ* Oᵀ) ᵥ* O) ⬝ᵥ ν.ofLp := by
          rw [Matrix.dotProduct_mulVec, mulVec_eq_vecMul_transpose]
    _ = (f.ofLp ᵥ* (Oᵀ * O)) ⬝ᵥ ν.ofLp := by rw [Matrix.vecMul_vecMul]
    _ = f.ofLp ⬝ᵥ ν.ofLp := by rw [hOTO, Matrix.vecMul_one]

end Papers.arxiv_2411_09535
