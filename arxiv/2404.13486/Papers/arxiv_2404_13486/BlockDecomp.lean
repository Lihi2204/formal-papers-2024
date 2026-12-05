module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.SubunitMongeOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Block Decomposition and Pointwise Minimum Formula (Section 3.1, Part 1)

This module formalizes the first half of Section 3.1 (`\label{sec41}`, `main.tex:357-400`) of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`).

For $n = H \cdot B$ ($H, B \ge 1$) and permutation matrices $P_A, P_B$ represented by
`σA σB : Equiv.Perm (Fin (H * B))`, we slice $P_A$ into $H$ column blocks $P_{A, q}$ and $P_B$
into $H$ row blocks $P_{B, q}$, form $P_{C, q} = P_{A, q} \boxdot P_{B, q}$, construct the
union permutation $p = \sum_q P_{C, q}$, and prove `lem:idk` and `lem:pointwisemin`.

## Main definitions

- `rowColor`, `colColor`: subproblem color maps $M_A(\cdot)_{\mathrm{sub}}$ and
  $M_B(\cdot)_{\mathrm{sub}}$.
- `blockA`, `blockB`, `blockC`, `blockDist`: the $H$ column/row slices, their $\boxdot$-products
  $P_{C, q}$, and their distribution matrices $P_{C, q}^\Sigma$.
- `unionPerm`: the union permutation $p = \sum_q P_{C, q}$ (`main.tex:544`).
- `blockF`: the aggregate function $F_q(i, j)$ (`main.tex:391-393`).

## Main results

- `lemma_idk` (`\label{lem:idk}`, `main.tex:366-385`)
- `lemma_pointwisemin` (`\label{lem:pointwisemin}`, `main.tex:387-399`)
-/

public section

namespace Papers.arxiv_2404_13486

section BlockSetup

variable {H B : ℕ}

/-- Helper bound: for `q : Fin H` and `j : Fin B`, `q * B + j < H * B`. -/
private lemma block_idx_lt (q : Fin H) (j : Fin B) : q.val * B + j.val < H * B := by
  have hq : q.val + 1 ≤ H := q.isLt
  have hj : j.val < B := j.isLt
  have hmul : (q.val + 1) * B ≤ H * B := Nat.mul_le_mul_right B hq
  have hadd : (q.val + 1) * B = q.val * B + B := Nat.succ_mul q.val B
  omega

/-- For `q : Fin H` and `j : Fin (B + 1)`, the block offset `q * B + j` is `< H * B + 1`. -/
theorem block_dist_idx_lt (q : Fin H) (j : Fin (B + 1)) :
    q.val * B + j.val < H * B + 1 := by
  have hq : q.val + 1 ≤ H := q.isLt
  have hj : j.val ≤ B := Nat.le_of_lt_succ j.isLt
  have hmul : (q.val + 1) * B ≤ H * B := Nat.mul_le_mul_right B hq
  have hadd : (q.val + 1) * B = q.val * B + B := Nat.succ_mul q.val B
  omega

/-- Helper arithmetic equivalence for Euclidean division against `q * B + j` (`j ≤ B`). -/
private lemma lt_mul_add_iff_div_mod {a q j B : ℕ} (hB : 0 < B) (hj : j ≤ B) :
    a < q * B + j ↔ a / B < q ∨ (a / B = q ∧ a % B < j) := by
  have hdm : a / B * B + a % B = a := by rw [mul_comm]; exact Nat.div_add_mod a B
  have hmod : a % B < B := Nat.mod_lt a hB
  constructor
  · intro hlt
    by_cases h1 : a / B < q
    · exact Or.inl h1
    · right
      have hge : q ≤ a / B := Nat.le_of_not_lt h1
      have heq : a / B = q := by
        by_contra hne
        have hgt : q + 1 ≤ a / B := by omega
        have hmul : (q + 1) * B ≤ a / B * B := Nat.mul_le_mul_right B hgt
        have hadd : (q + 1) * B = q * B + B := Nat.succ_mul q B
        omega
      refine ⟨heq, ?_⟩
      rw [heq] at hdm
      omega
  · rintro (hlt | ⟨heq, hlt⟩)
    · have hmul : (a / B + 1) * B ≤ q * B := Nat.mul_le_mul_right B hlt
      have hadd : (a / B + 1) * B = a / B * B + B := Nat.succ_mul (a / B) B
      omega
    · rw [heq] at hdm
      omega

/-- Helper arithmetic equivalence for `q * B + j ≤ a` (`j ≤ B`). -/
private lemma mul_add_le_iff_div_mod {a q j B : ℕ} (hB : 0 < B) (hj : j ≤ B) :
    q * B + j ≤ a ↔ q < a / B ∨ (a / B = q ∧ j ≤ a % B) := by
  have h := lt_mul_add_iff_div_mod (a := a) (q := q) (j := j) hB hj
  omega

/-- The subproblem color $M_A(\hat{r})_{\mathrm{sub}} \in \mathrm{Fin}\, H$ of row `r`
for `σA : Equiv.Perm (Fin (H * B))`. -/
def rowColor (σA : Equiv.Perm (Fin (H * B))) (r : Fin (H * B)) : Fin H :=
  ⟨(σA r).val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ (σA r).isLt)⟩

/-- Underlying index of `rowColor`. -/
theorem rowColor_val (σA : Equiv.Perm (Fin (H * B))) (r : Fin (H * B)) :
    (rowColor σA r).val = (σA r).val / B := by rfl

/-- The subproblem color $M_B(\hat{c})_{\mathrm{sub}} \in \mathrm{Fin}\, H$ of column `c`
for `σB : Equiv.Perm (Fin (H * B))`. -/
def colColor (σB : Equiv.Perm (Fin (H * B))) (c : Fin (H * B)) : Fin H :=
  ⟨(σB.symm c).val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ (σB.symm c).isLt)⟩

/-- Underlying index of `colColor`. -/
theorem colColor_val (σB : Equiv.Perm (Fin (H * B))) (c : Fin (H * B)) :
    (colColor σB c).val = (σB.symm c).val / B := by rfl

/-- The `q`-th column slice $P_{A, q}$ of size `(H * B) × B` extracted from `σA`. -/
def blockA (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H) : Fin (H * B) ≃. Fin B where
  toFun r :=
    if (σA r).val / B = q.val then some ⟨(σA r).val % B, Nat.mod_lt _ hB⟩ else none
  invFun j :=
    some (σA.symm ⟨q.val * B + j.val, block_idx_lt q j⟩)
  inv r j := by
    constructor
    · intro h
      simp only [Option.some.injEq] at h
      have hσ : σA r = ⟨q.val * B + j.val, block_idx_lt q j⟩ := by
        rw [← h, Equiv.apply_symm_apply]
      have hdiv : (σA r).val / B = q.val := by
        rw [hσ]; simp only
        rw [mul_comm q.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (σA r).val % B = j.val := by
        rw [hσ]; simp only
        rw [mul_comm q.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp [hdiv, hmod]
    · intro h
      split_ifs at h with hdiv
      simp only [Option.some.injEq] at h
      have hmod : (σA r).val % B = j.val := congrArg Fin.val h
      have hval : (σA r).val = q.val * B + j.val := by
        have hdm := Nat.div_add_mod (σA r).val B
        rw [hdiv, hmod, mul_comm] at hdm
        exact hdm.symm
      have hσ : σA r = ⟨q.val * B + j.val, block_idx_lt q j⟩ := Fin.ext hval
      simp only [Option.some.injEq]
      rw [← hσ, Equiv.symm_apply_apply]

/-- The `q`-th row slice $P_{B, q}$ of size `B × (H * B)` extracted from `σB`. -/
def blockB (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H) : Fin B ≃. Fin (H * B) where
  toFun j := some (σB ⟨q.val * B + j.val, block_idx_lt q j⟩)
  invFun c :=
    if (σB.symm c).val / B = q.val then some ⟨(σB.symm c).val % B, Nat.mod_lt _ hB⟩ else none
  inv j c := by
    constructor
    · intro h
      split_ifs at h with hdiv
      simp only [Option.some.injEq] at h
      have hmod : (σB.symm c).val % B = j.val := congrArg Fin.val h
      have hval : (σB.symm c).val = q.val * B + j.val := by
        have hdm := Nat.div_add_mod (σB.symm c).val B
        rw [hdiv, hmod, mul_comm] at hdm
        exact hdm.symm
      have hσ : σB.symm c = ⟨q.val * B + j.val, block_idx_lt q j⟩ := Fin.ext hval
      simp only [Option.some.injEq]
      rw [← hσ, Equiv.apply_symm_apply]
    · intro h
      simp only [Option.some.injEq] at h
      have hσ : σB.symm c = ⟨q.val * B + j.val, block_idx_lt q j⟩ := by
        rw [← h, Equiv.symm_apply_apply]
      have hdiv : (σB.symm c).val / B = q.val := by
        rw [hσ]; simp only
        rw [mul_comm q.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (σB.symm c).val % B = j.val := by
        rw [hσ]; simp only
        rw [mul_comm q.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp [hdiv, hmod]

/-- The `q`-th block product $P_{C, q} = P_{A, q} \boxdot P_{B, q}$ (`main.tex:358`). -/
def blockC (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    Fin (H * B) ≃. Fin (H * B) :=
  boxdot (blockA hB σA q) (blockB hB σB q)

/-- Equation lemma exposing `blockC` as `boxdot (blockA ...) (blockB ...)`. -/
theorem blockC_eq_boxdot (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    blockC hB σA σB q = boxdot (blockA hB σA q) (blockB hB σB q) := by rfl

/-- The distribution matrix $P_{C, q}^\Sigma(i, j)$ of the `q`-th block product. -/
def blockDist (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (i j : Fin (H * B + 1)) : ℕ :=
  distMatrix ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j

/-- Equation lemma exposing `blockDist` in terms of `distMatrix (blockC ...)`. -/
theorem blockDist_eq_distMatrix (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (i j : Fin (H * B + 1)) :
    blockDist hB σA σB q i j =
      distMatrix ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j := by
  rfl

/-- Every column of `blockA hB σA q` sums to `1`. -/
theorem blockA_col_sum_eq_one (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (j : Fin B) :
    ∑ r : Fin (H * B), ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r j = 1 := by
  have hinv : ∃ r₀ : Fin (H * B), (blockA hB σA q).symm j = some r₀ := ⟨_, rfl⟩
  rcases hinv with ⟨r₀, hr₀⟩
  have h1 : ∀ r : Fin (H * B),
      ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r j =
      if r = r₀ then 1 else 0 := by
    intro r
    rw [PEquiv.toMatrix_apply]
    have hmem : j ∈ blockA hB σA q r ↔ r = r₀ := by
      rw [← PEquiv.mem_iff_mem, hr₀, Option.mem_def, Option.some.injEq]
      exact eq_comm
    simp [hmem]
  simp_rw [h1]
  simp

/-- Every row of `blockB hB σB q` sums to `1`. -/
theorem blockB_row_sum_eq_one (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (j : Fin B) :
    ∑ c : Fin (H * B), ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j c = 1 := by
  have hto : ∃ c₀ : Fin (H * B), blockB hB σB q j = some c₀ := ⟨_, rfl⟩
  rcases hto with ⟨c₀, hc₀⟩
  have h1 : ∀ c : Fin (H * B),
      ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j c =
      if c = c₀ then 1 else 0 := by
    intro c
    rw [PEquiv.toMatrix_apply, hc₀]
    simp [Option.mem_def, eq_comm]
  simp_rw [h1]
  simp

/-- Characterization of `blockA`: `blockA hB σA q r = some j` iff `σA r = q * B + j`. -/
theorem blockA_eq_some_iff (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (r : Fin (H * B)) (j : Fin B) :
    blockA hB σA q r = some j ↔ (σA r).val = q.val * B + j.val := by
  rw [← (blockA hB σA q).eq_some_iff]
  change some (σA.symm ⟨q.val * B + j.val, block_idx_lt q j⟩) = some r ↔ _
  simp only [Option.some.injEq, Equiv.symm_apply_eq]
  constructor
  · intro h; exact (congrArg Fin.val h).symm
  · intro h; exact Fin.ext h.symm

/-- Characterization of `blockB`: `blockB hB σB q j = some c` iff `σB.symm c = q * B + j`. -/
theorem blockB_eq_some_iff (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (j : Fin B) (c : Fin (H * B)) :
    blockB hB σB q j = some c ↔ (σB.symm c).val = q.val * B + j.val := by
  change some (σB ⟨q.val * B + j.val, block_idx_lt q j⟩) = some c ↔ _
  simp only [Option.some.injEq, ← Equiv.eq_symm_apply]
  constructor
  · intro h; exact (congrArg Fin.val h).symm
  · intro h; exact Fin.ext h.symm

/-- `blockC hB σA σB q` has `distMatrix` at the right edge equal to
`distMatrix (blockA q) i B`. -/
theorem blockDist_last_col (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (i : Fin (H * B + 1)) :
    blockDist hB σA σB q i (Fin.last (H * B)) =
      distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i (Fin.last B) := by
  change distMatrix ((boxdot (blockA hB σA q) (blockB hB σB q)).toMatrix :
    Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i (Fin.last (H * B)) = _
  rw [distMatrix_boxdot]
  exact minPlusProd_last_col_of_row_sum_eq_one
    (isSubPermMatrix_pequiv_toMatrix (blockA hB σA q))
    (blockB_row_sum_eq_one hB σB q) i

/-- `blockC hB σA σB q` has `distMatrix` at the top edge equal to
`distMatrix (blockB q) 0 k`. -/
theorem blockDist_zero_row (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (k : Fin (H * B + 1)) :
    blockDist hB σA σB q 0 k =
      distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) 0 k := by
  change distMatrix ((boxdot (blockA hB σA q) (blockB hB σB q)).toMatrix :
    Matrix (Fin (H * B)) (Fin (H * B)) ℕ) 0 k = _
  rw [distMatrix_boxdot]
  exact minPlusProd_zero_row_of_col_sum_eq_one
    (blockA_col_sum_eq_one hB σA q)
    (isSubPermMatrix_pequiv_toMatrix (blockB hB σB q)) k

/-- Each row `r` of `blockC hB σA σB q` has sum `1` if `rowColor σA r = q`, and `0`
otherwise. -/
theorem blockC_row_sum (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (r : Fin (H * B)) :
    (∑ c : Fin (H * B),
      ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c) =
      if rowColor σA r = q then 1 else 0 := by
  have hstep := distMatrix_castSucc_row
    ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r (Fin.last (H * B))
  have hall : (∑ c : Fin (H * B), if c.val < (Fin.last (H * B)).val then
      ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c else 0) =
      ∑ c : Fin (H * B),
        ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c :=
    Finset.sum_congr rfl fun c _ ↦ by simp [c.isLt]
  rw [hall] at hstep
  change blockDist hB σA σB q r.castSucc (Fin.last (H * B)) =
    blockDist hB σA σB q r.succ (Fin.last (H * B)) + _ at hstep
  rw [blockDist_last_col, blockDist_last_col] at hstep
  have hAstep := distMatrix_castSucc_row
    ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r (Fin.last B)
  have hallA : (∑ j : Fin B, if j.val < (Fin.last B).val then
      ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r j else 0) =
      ∑ j : Fin B, ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hallA] at hAstep
  have hAsum : (∑ j : Fin B, ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r j) =
      if rowColor σA r = q then 1 else 0 := by
    by_cases hcol : rowColor σA r = q
    · have hdiv : (σA r).val / B = q.val := congrArg Fin.val hcol
      let j₀ : Fin B := ⟨(σA r).val % B, Nat.mod_lt _ hB⟩
      have hj₀ : blockA hB σA q r = some j₀ := by
        rw [blockA_eq_some_iff]
        have hdm := Nat.div_add_mod (σA r).val B
        rw [hdiv, mul_comm] at hdm
        exact hdm.symm
      have h1 : ∀ j : Fin B,
          ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r j =
          if j = j₀ then 1 else 0 := by
        intro j; rw [PEquiv.toMatrix_apply, hj₀]; simp [Option.mem_def, eq_comm]
      simp_rw [h1]
      simp [hcol]
    · have hdiv : (σA r).val / B ≠ q.val := fun h ↦ hcol (Fin.ext h)
      have hnone : blockA hB σA q r = none := by
        change (if (σA r).val / B = q.val then _ else none) = none
        simp [hdiv]
      simp [PEquiv.toMatrix_apply, hnone, hcol]
  omega

/-- Each column `c` of `blockC hB σA σB q` has sum `1` if `colColor σB c = q`, and `0`
otherwise. -/
theorem blockC_col_sum (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (c : Fin (H * B)) :
    (∑ r : Fin (H * B),
      ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c) =
      if colColor σB c = q then 1 else 0 := by
  have hstep := distMatrix_succ_col
    ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) 0 c
  have hall : (∑ r : Fin (H * B), if (0 : Fin (H * B + 1)).val ≤ r.val then
      ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c else 0) =
      ∑ r : Fin (H * B),
        ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c :=
    Finset.sum_congr rfl fun r _ ↦ by simp
  rw [hall] at hstep
  change blockDist hB σA σB q 0 c.succ = blockDist hB σA σB q 0 c.castSucc + _ at hstep
  rw [blockDist_zero_row, blockDist_zero_row] at hstep
  have hBstep := distMatrix_succ_col
    ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) 0 c
  have hallB : (∑ j : Fin B, if (0 : Fin (B + 1)).val ≤ j.val then
      ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j c else 0) =
      ∑ j : Fin B, ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j c :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hallB] at hBstep
  have hBsum : (∑ j : Fin B, ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j c) =
      if colColor σB c = q then 1 else 0 := by
    by_cases hcol : colColor σB c = q
    · have hdiv : (σB.symm c).val / B = q.val := congrArg Fin.val hcol
      let j₀ : Fin B := ⟨(σB.symm c).val % B, Nat.mod_lt _ hB⟩
      have hj₀ : (blockB hB σB q).symm c = some j₀ := by
        rw [(blockB hB σB q).eq_some_iff, blockB_eq_some_iff]
        have hdm := Nat.div_add_mod (σB.symm c).val B
        rw [hdiv, mul_comm] at hdm
        exact hdm.symm
      have h1 : ∀ j : Fin B,
          ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j c =
          if j = j₀ then 1 else 0 := by
        intro j
        rw [PEquiv.toMatrix_apply]
        have hmem : c ∈ blockB hB σB q j ↔ j = j₀ := by
          rw [← PEquiv.mem_iff_mem, hj₀, Option.mem_def, Option.some.injEq]
          exact eq_comm
        simp [hmem]
      simp_rw [h1]
      simp [hcol]
    · have hdiv : (σB.symm c).val / B ≠ q.val := fun h ↦ hcol (Fin.ext h)
      have hnone : (blockB hB σB q).symm c = none := by
        change (if (σB.symm c).val / B = q.val then _ else none) = none
        simp [hdiv]
      have hno : ∀ j : Fin B, c ∉ blockB hB σB q j := by
        intro j hj
        rw [← PEquiv.mem_iff_mem, hnone] at hj
        simp at hj
      simp [PEquiv.toMatrix_apply, hno, hcol]
  omega

/-- `blockC hB σA σB q r` is defined iff `rowColor σA r = q`. -/
theorem blockC_isSome_iff (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (r : Fin (H * B)) :
    (blockC hB σA σB q r).isSome ↔ rowColor σA r = q := by
  have hsum := blockC_row_sum hB σA σB q r
  cases h : blockC hB σA σB q r with
  | none =>
    simp only [PEquiv.toMatrix_apply, h, Option.not_mem_none, ↓reduceIte, Finset.sum_const_zero]
      at hsum
    by_cases hcol : rowColor σA r = q
    · simp [hcol] at hsum
    · simp [hcol]
  | some c₀ =>
    have h1 : ∀ c : Fin (H * B),
        ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c =
        if c = c₀ then 1 else 0 := by
      intro c; rw [PEquiv.toMatrix_apply, h]; simp [Option.mem_def, eq_comm]
    simp_rw [h1] at hsum
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    by_cases hcol : rowColor σA r = q
    · simp [hcol]
    · simp [hcol] at hsum

/-- `(blockC hB σA σB q).symm c` is defined iff `colColor σB c = q`. -/
theorem blockC_symm_isSome_iff (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (c : Fin (H * B)) :
    ((blockC hB σA σB q).symm c).isSome ↔ colColor σB c = q := by
  have hsum := blockC_col_sum hB σA σB q c
  cases h : (blockC hB σA σB q).symm c with
  | none =>
    have hno : ∀ r : Fin (H * B), c ∉ blockC hB σA σB q r := by
      intro r hr; rw [← PEquiv.mem_iff_mem, h] at hr; simp at hr
    simp only [PEquiv.toMatrix_apply, hno, ↓reduceIte, Finset.sum_const_zero] at hsum
    by_cases hcol : colColor σB c = q
    · simp [hcol] at hsum
    · simp [hcol]
  | some r₀ =>
    have h1 : ∀ r : Fin (H * B),
        ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c =
        if r = r₀ then 1 else 0 := by
      intro r
      rw [PEquiv.toMatrix_apply]
      have hmem : c ∈ blockC hB σA σB q r ↔ r = r₀ := by
        rw [← PEquiv.mem_iff_mem, h, Option.mem_def, Option.some.injEq]
        exact eq_comm
      simp [hmem]
    simp_rw [h1] at hsum
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    by_cases hcol : colColor σB c = q
    · simp [hcol]
    · simp [hcol] at hsum

/-- Helper: extracting the value from `Option.get` when the option equals `some x`. -/
private lemma option_get_eq_of_eq_some {α : Type*} {o : Option α} (h : o.isSome) {x : α}
    (hx : o = some x) : o.get h = x := by
  cases o with
  | none => simp at hx
  | some y => exact Option.some.inj hx

/-- The union permutation $p = \sum_{q=1}^H P_{C, q}$ (`main.tex:544`), matching each row `r`
of color `q` to its unique partner in `blockC hB σA σB q`. -/
def unionPerm (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) : Equiv.Perm (Fin (H * B)) where
  toFun r :=
    (blockC hB σA σB (rowColor σA r) r).get
      ((blockC_isSome_iff hB σA σB (rowColor σA r) r).mpr rfl)
  invFun c :=
    ((blockC hB σA σB (colColor σB c)).symm c).get
      ((blockC_symm_isSome_iff hB σA σB (colColor σB c) c).mpr rfl)
  left_inv r := by
    set q := rowColor σA r
    set c := (blockC hB σA σB q r).get ((blockC_isSome_iff hB σA σB q r).mpr rfl)
    have h1 : blockC hB σA σB q r = some c := (Option.some_get _).symm
    have h2 : (blockC hB σA σB q).symm c = some r := (blockC hB σA σB q).eq_some_iff.mpr h1
    have hcol : colColor σB c = q :=
      (blockC_symm_isSome_iff hB σA σB q c).mp (by rw [h2]; rfl)
    exact option_get_eq_of_eq_some _ (by rw [hcol]; exact h2)
  right_inv c := by
    set q := colColor σB c
    set r := ((blockC hB σA σB q).symm c).get ((blockC_symm_isSome_iff hB σA σB q c).mpr rfl)
    have h1 : (blockC hB σA σB q).symm c = some r := (Option.some_get _).symm
    have h2 : blockC hB σA σB q r = some c := (blockC hB σA σB q).eq_some_iff.mp h1
    have hrow : rowColor σA r = q :=
      (blockC_isSome_iff hB σA σB q r).mp (by rw [h2]; rfl)
    exact option_get_eq_of_eq_some _ (by rw [hrow]; exact h2)

/-- `unionPerm` preserves color: `colColor σB (unionPerm hB σA σB r) = rowColor σA r`. -/
theorem colColor_unionPerm (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (r : Fin (H * B)) :
    colColor σB (unionPerm hB σA σB r) = rowColor σA r := by
  set q := rowColor σA r
  have h1 : blockC hB σA σB q r = some (unionPerm hB σA σB r) := (Option.some_get _).symm
  have h2 : (blockC hB σA σB q).symm (unionPerm hB σA σB r) = some r :=
    (blockC hB σA σB q).eq_some_iff.mpr h1
  exact (blockC_symm_isSome_iff hB σA σB q (unionPerm hB σA σB r)).mp (by rw [h2]; rfl)

/-- `blockC hB σA σB q r = some c` iff `rowColor σA r = q` and `unionPerm hB σA σB r = c`. -/
theorem blockC_eq_some_iff (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (r c : Fin (H * B)) :
    blockC hB σA σB q r = some c ↔ rowColor σA r = q ∧ unionPerm hB σA σB r = c := by
  constructor
  · intro h
    have hq : rowColor σA r = q := (blockC_isSome_iff hB σA σB q r).mp (by rw [h]; rfl)
    refine ⟨hq, ?_⟩
    have hget : blockC hB σA σB (rowColor σA r) r = some (unionPerm hB σA σB r) :=
      (Option.some_get _).symm
    rw [hq, h] at hget
    exact Option.some.inj hget.symm
  · rintro ⟨hq, hc⟩
    rw [← hq, ← hc]
    exact (Option.some_get _).symm

/-- Splitting `distMatrix σA` across blocks: for `j' = q * B + j`,
`P_A^\Sigma(i, q * B + j) = ∑_{x < q} P_{A,x}^\Sigma(i, B) + P_{A,q}^\Sigma(i, j)`. -/
private lemma distMatrix_split_left (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) (q : Fin H) (j : Fin (B + 1)) :
    distMatrix (σA.permMatrix ℕ) i ⟨q.val * B + j.val, block_dist_idx_lt q j⟩ =
    (∑ x : Fin H, if x < q then
      distMatrix ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i (Fin.last B)
      else 0) +
    distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i j := by
  have hrow_eq : ∀ r : Fin (H * B),
      (∑ c : Fin (H * B),
        if i.val ≤ r.val ∧ c.val < q.val * B + j.val then
          (σA.permMatrix ℕ) r c else 0) =
      (∑ x : Fin H, if x < q then
        ∑ c : Fin B, if i.val ≤ r.val ∧ c.val < B then
          ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0 else 0) +
      (∑ c : Fin B, if i.val ≤ r.val ∧ c.val < j.val then
        ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0) := by
    intro r
    by_cases hir : i.val ≤ r.val
    · have hL : (∑ c : Fin (H * B),
          if i.val ≤ r.val ∧ c.val < q.val * B + j.val then (σA.permMatrix ℕ) r c else 0) =
          if (σA r).val < q.val * B + j.val then 1 else 0 := by
        have h1 : ∀ c : Fin (H * B),
            (if i.val ≤ r.val ∧ c.val < q.val * B + j.val then (σA.permMatrix ℕ) r c else 0) =
            if c = σA r then (if (σA r).val < q.val * B + j.val then 1 else 0) else 0 := by
          intro c
          simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Option.mem_def, Option.some.injEq]
          by_cases hc : c = σA r
          · subst hc; simp [hir]
          · simp [hc, Ne.symm hc]
        simp_rw [h1]
        rw [Finset.sum_ite_eq' Finset.univ (σA r)]
        simp
      have hR1 : ∀ x : Fin H,
          (∑ c : Fin B, if i.val ≤ r.val ∧ c.val < B then
            ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0) =
          if (σA r).val / B = x.val then 1 else 0 := by
        intro x
        have h1 : ∀ c : Fin B,
            (if i.val ≤ r.val ∧ c.val < B then
              ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0) =
            ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c :=
          fun c ↦ by simp [hir, c.isLt]
        simp_rw [h1]
        by_cases hdiv : (σA r).val / B = x.val
        · let j₀ : Fin B := ⟨(σA r).val % B, Nat.mod_lt _ hB⟩
          have hj₀ : blockA hB σA x r = some j₀ := by
            rw [blockA_eq_some_iff]
            have hdm := Nat.div_add_mod (σA r).val B
            rw [hdiv, mul_comm] at hdm; exact hdm.symm
          have h2 : ∀ c : Fin B,
              ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c =
              if c = j₀ then 1 else 0 := by
            intro c; rw [PEquiv.toMatrix_apply, hj₀]; simp [Option.mem_def, eq_comm]
          simp_rw [h2]; simp [hdiv]
        · have hnone : blockA hB σA x r = none := by
            change (if (σA r).val / B = x.val then _ else none) = none
            simp [hdiv]
          simp [PEquiv.toMatrix_apply, hnone, hdiv]
      have hR2 : (∑ c : Fin B, if i.val ≤ r.val ∧ c.val < j.val then
          ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0) =
          if (σA r).val / B = q.val ∧ (σA r).val % B < j.val then 1 else 0 := by
        by_cases hdiv : (σA r).val / B = q.val
        · let j₀ : Fin B := ⟨(σA r).val % B, Nat.mod_lt _ hB⟩
          have hj₀ : blockA hB σA q r = some j₀ := by
            rw [blockA_eq_some_iff]
            have hdm := Nat.div_add_mod (σA r).val B
            rw [hdiv, mul_comm] at hdm; exact hdm.symm
          have h2 : ∀ c : Fin B,
              (if i.val ≤ r.val ∧ c.val < j.val then
                ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0) =
              if c = j₀ then (if j₀.val < j.val then 1 else 0) else 0 := by
            intro c
            rw [PEquiv.toMatrix_apply, hj₀]
            by_cases hc : c = j₀
            · subst hc; simp [hir, Option.mem_def]
            · simp [hc, Option.mem_def, Ne.symm hc]
          simp_rw [h2]
          rw [Finset.sum_ite_eq' Finset.univ j₀]
          simp [hdiv, j₀]
        · have hnone : blockA hB σA q r = none := by
            change (if (σA r).val / B = q.val then _ else none) = none
            simp [hdiv]
          simp [PEquiv.toMatrix_apply, hnone, hdiv]
      rw [hL, hR2]
      have hsum_x : (∑ x : Fin H, if x < q then
          ∑ c : Fin B, if i.val ≤ r.val ∧ c.val < B then
            ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0 else 0) =
          if (σA r).val / B < q.val then 1 else 0 := by
        have h3 : ∀ x : Fin H,
            (if x < q then ∑ c : Fin B, if i.val ≤ r.val ∧ c.val < B then
              ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r c else 0 else 0) =
            if x = rowColor σA r then (if (σA r).val / B < q.val then 1 else 0) else 0 := by
          intro x
          rw [hR1 x]
          by_cases hx : x = rowColor σA r
          · subst hx
            have hlt : rowColor σA r < q ↔ (σA r).val / B < q.val := Iff.rfl
            have hself : (σA r).val / B = (rowColor σA r).val := rfl
            simp only [↓reduceIte]
            exact if_congr hlt (by simp [hself]) rfl
          · have hne : (σA r).val / B ≠ x.val := fun h ↦ hx (Fin.ext h.symm)
            simp [hx, hne]
        simp_rw [h3]
        rw [Finset.sum_ite_eq' Finset.univ (rowColor σA r)]
        simp
      rw [hsum_x]
      simp only [lt_mul_add_iff_div_mod hB (Nat.le_of_lt_succ j.isLt)]
      by_cases h1 : (σA r).val / B < q.val
      · have hne : (σA r).val / B ≠ q.val := ne_of_lt h1
        simp [h1, hne]
      · by_cases h2 : (σA r).val / B = q.val ∧ (σA r).val % B < j.val
        · simp [h2]
        · simp [h1, h2]
    · simp [hir]
  rw [distMatrix_eq_sum]
  simp_rw [hrow_eq]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxq : x < q
    · simp only [hxq, ↓reduceIte, distMatrix_eq_sum, Fin.val_last]
    · simp [hxq]
  · rw [distMatrix_eq_sum]

/-- Splitting `distMatrix σB` across blocks: for `j' = q * B + j`,
`P_B^\Sigma(q * B + j, k) = P_{B,q}^\Sigma(j, k) + ∑_{x > q} P_{B,x}^\Sigma(0, k)`. -/
private lemma distMatrix_split_right (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B)))
    (q : Fin H) (j : Fin (B + 1)) (k : Fin (H * B + 1)) :
    distMatrix (σB.permMatrix ℕ) ⟨q.val * B + j.val, block_dist_idx_lt q j⟩ k =
    distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j k +
    (∑ x : Fin H, if q < x then
      distMatrix ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) 0 k else 0) := by
  have hcol_eq : ∀ c : Fin (H * B),
      (∑ r : Fin (H * B),
        if q.val * B + j.val ≤ r.val ∧ c.val < k.val then (σB.permMatrix ℕ) r c else 0) =
      (∑ r : Fin B, if j.val ≤ r.val ∧ c.val < k.val then
        ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0) +
      (∑ x : Fin H, if q < x then
        ∑ r : Fin B, if 0 ≤ r.val ∧ c.val < k.val then
          ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0 else 0) := by
    intro c
    by_cases hck : c.val < k.val
    · have hL : (∑ r : Fin (H * B),
          if q.val * B + j.val ≤ r.val ∧ c.val < k.val then (σB.permMatrix ℕ) r c else 0) =
          if q.val * B + j.val ≤ (σB.symm c).val then 1 else 0 := by
        have h1 : ∀ r : Fin (H * B),
            (if q.val * B + j.val ≤ r.val ∧ c.val < k.val then (σB.permMatrix ℕ) r c else 0) =
            if r = σB.symm c then (if q.val * B + j.val ≤ (σB.symm c).val then 1 else 0)
            else 0 := by
          intro r
          simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Option.mem_def, Option.some.injEq]
          by_cases hr : r = σB.symm c
          · subst hr; simp [hck]
          · have hne : σB r ≠ c := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
            simp [hr, hne]
        simp_rw [h1]
        rw [Finset.sum_ite_eq' Finset.univ (σB.symm c)]
        simp
      have hR1 : (∑ r : Fin B, if j.val ≤ r.val ∧ c.val < k.val then
          ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0) =
          if (σB.symm c).val / B = q.val ∧ j.val ≤ (σB.symm c).val % B then 1 else 0 := by
        by_cases hdiv : (σB.symm c).val / B = q.val
        · let j₀ : Fin B := ⟨(σB.symm c).val % B, Nat.mod_lt _ hB⟩
          have hj₀ : (blockB hB σB q).symm c = some j₀ := by
            rw [(blockB hB σB q).eq_some_iff, blockB_eq_some_iff]
            have hdm := Nat.div_add_mod (σB.symm c).val B
            rw [hdiv, mul_comm] at hdm; exact hdm.symm
          have h2 : ∀ r : Fin B,
              (if j.val ≤ r.val ∧ c.val < k.val then
                ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0) =
              if r = j₀ then (if j.val ≤ j₀.val then 1 else 0) else 0 := by
            intro r
            rw [PEquiv.toMatrix_apply]
            have hmem : c ∈ blockB hB σB q r ↔ r = j₀ := by
              rw [← PEquiv.mem_iff_mem, hj₀, Option.mem_def, Option.some.injEq]
              exact eq_comm
            by_cases hr : r = j₀
            · subst hr; simp [hck, hmem]
            · simp [hr, hmem]
          simp_rw [h2]
          rw [Finset.sum_ite_eq' Finset.univ j₀]
          simp [hdiv, j₀]
        · have hnone : (blockB hB σB q).symm c = none := by
            change (if (σB.symm c).val / B = q.val then _ else none) = none
            simp [hdiv]
          have hno : ∀ r : Fin B, c ∉ blockB hB σB q r := by
            intro r hr; rw [← PEquiv.mem_iff_mem, hnone] at hr; simp at hr
          simp [PEquiv.toMatrix_apply, hno, hdiv]
      have hR2x : ∀ x : Fin H,
          (∑ r : Fin B, if 0 ≤ r.val ∧ c.val < k.val then
            ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0) =
          if (σB.symm c).val / B = x.val then 1 else 0 := by
        intro x
        have h1 : ∀ r : Fin B,
            (if 0 ≤ r.val ∧ c.val < k.val then
              ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0) =
            ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c :=
          fun r ↦ by simp [hck]
        simp_rw [h1]
        by_cases hdiv : (σB.symm c).val / B = x.val
        · let j₀ : Fin B := ⟨(σB.symm c).val % B, Nat.mod_lt _ hB⟩
          have hj₀ : (blockB hB σB x).symm c = some j₀ := by
            rw [(blockB hB σB x).eq_some_iff, blockB_eq_some_iff]
            have hdm := Nat.div_add_mod (σB.symm c).val B
            rw [hdiv, mul_comm] at hdm; exact hdm.symm
          have h2 : ∀ r : Fin B,
              ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c =
              if r = j₀ then 1 else 0 := by
            intro r
            rw [PEquiv.toMatrix_apply]
            have hmem : c ∈ blockB hB σB x r ↔ r = j₀ := by
              rw [← PEquiv.mem_iff_mem, hj₀, Option.mem_def, Option.some.injEq]
              exact eq_comm
            simp [hmem]
          simp_rw [h2]; simp [hdiv]
        · have hnone : (blockB hB σB x).symm c = none := by
            change (if (σB.symm c).val / B = x.val then _ else none) = none
            simp [hdiv]
          have hno : ∀ r : Fin B, c ∉ blockB hB σB x r := by
            intro r hr; rw [← PEquiv.mem_iff_mem, hnone] at hr; simp at hr
          simp [PEquiv.toMatrix_apply, hno, hdiv]
      have hR2 : (∑ x : Fin H, if q < x then
          ∑ r : Fin B, if 0 ≤ r.val ∧ c.val < k.val then
            ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0 else 0) =
          if q.val < (σB.symm c).val / B then 1 else 0 := by
        have h3 : ∀ x : Fin H,
            (if q < x then ∑ r : Fin B, if 0 ≤ r.val ∧ c.val < k.val then
              ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) r c else 0 else 0) =
            if x = colColor σB c then (if q.val < (σB.symm c).val / B then 1 else 0) else 0 := by
          intro x
          rw [hR2x x]
          by_cases hx : x = colColor σB c
          · subst hx
            have hlt : q < colColor σB c ↔ q.val < (σB.symm c).val / B := Iff.rfl
            have hself : (σB.symm c).val / B = (colColor σB c).val := rfl
            simp only [↓reduceIte]
            exact if_congr hlt (by simp [hself]) rfl
          · have hne : (σB.symm c).val / B ≠ x.val := fun h ↦ hx (Fin.ext h.symm)
            simp [hx, hne]
        simp_rw [h3]
        rw [Finset.sum_ite_eq' Finset.univ (colColor σB c)]
        simp
      rw [hL, hR1, hR2]
      simp only [mul_add_le_iff_div_mod hB (Nat.le_of_lt_succ j.isLt)]
      by_cases h1 : q.val < (σB.symm c).val / B
      · have hne : (σB.symm c).val / B ≠ q.val := ne_of_gt h1
        simp [h1, hne]
      · by_cases h2 : (σB.symm c).val / B = q.val ∧ j.val ≤ (σB.symm c).val % B
        · simp [h2]
        · simp [h1, h2]
    · simp [hck]
  rw [distMatrix_eq_sum, Finset.sum_comm]
  simp_rw [hcol_eq]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [distMatrix_eq_sum, Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hqx : q < x
    · simp only [hqx, ↓reduceIte, distMatrix_eq_sum, Fin.val_zero]
      rw [Finset.sum_comm]
      rfl
    · simp [hqx]

/-- The block aggregate function $F_q(i, j)$ from `lem:pointwisemin` (`main.tex:391-393`). -/
def blockF (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (i j : Fin (H * B + 1)) : ℕ :=
  (∑ x : Fin H, if x < q then blockDist hB σA σB x i (Fin.last (H * B)) else 0) +
    blockDist hB σA σB q i j +
  (∑ x : Fin H, if q < x then blockDist hB σA σB x 0 j else 0)

/-- Explicit formula for `blockF`. -/
theorem blockF_eq (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (i j : Fin (H * B + 1)) :
    blockF hB σA σB q i j =
      (∑ x : Fin H, if x < q then blockDist hB σA σB x i (Fin.last (H * B)) else 0) +
        blockDist hB σA σB q i j +
      (∑ x : Fin H, if q < x then blockDist hB σA σB x 0 j else 0) := by
  rfl

/-- **Lemma `lem:idk`** (`main.tex:366-385`):
for all $0 \le i, k \le n$ and $q \in \mathrm{Fin}\, H$, the minimum over block $q$ equals
$F_q(i, k)$. -/
theorem lemma_idk (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (i k : Fin (H * B + 1)) :
    (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (B + 1) ↦
      distMatrix (σA.permMatrix ℕ) i ⟨q.val * B + j.val, block_dist_idx_lt q j⟩ +
      distMatrix (σB.permMatrix ℕ) ⟨q.val * B + j.val, block_dist_idx_lt q j⟩ k) =
      blockF hB σA σB q i k := by
  set S_left := ∑ x : Fin H, if x < q then blockDist hB σA σB x i (Fin.last (H * B)) else 0
  set S_right := ∑ x : Fin H, if q < x then blockDist hB σA σB x 0 k else 0
  have hterm : ∀ j : Fin (B + 1),
      distMatrix (σA.permMatrix ℕ) i ⟨q.val * B + j.val, block_dist_idx_lt q j⟩ +
      distMatrix (σB.permMatrix ℕ) ⟨q.val * B + j.val, block_dist_idx_lt q j⟩ k =
      S_left + (distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i j +
        distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j k) + S_right := by
    intro j
    rw [distMatrix_split_left hB σA i q j, distMatrix_split_right hB σB q j k]
    have hL : (∑ x : Fin H, if x < q then
        distMatrix ((blockA hB σA x).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i (Fin.last B)
        else 0) = S_left := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxq : x < q
      · simp [hxq, blockDist_last_col]
      · simp [hxq]
    have hR : (∑ x : Fin H, if q < x then
        distMatrix ((blockB hB σB x).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) 0 k else 0) =
        S_right := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hqx : q < x
      · simp [hqx, blockDist_zero_row]
      · simp [hqx]
    rw [hL, hR]
    omega
  have hmid : blockDist hB σA σB q i k =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (B + 1) ↦
        distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i j +
        distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j k := by
    change distMatrix ((boxdot (blockA hB σA q) (blockB hB σB q)).toMatrix :
      Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i k = _
    rw [distMatrix_boxdot, minPlusProd_eq_inf']
  rw [blockF_eq]
  change _ = S_left + blockDist hB σA σB q i k + S_right
  apply le_antisymm
  · rw [hmid]
    rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (B + 1) ↦
      distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i j +
      distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j k) with ⟨j₀, _, hj₀⟩
    rw [hj₀]
    calc (Finset.univ.inf' Finset.univ_nonempty _)
        ≤ _ := Finset.inf'_le _ (Finset.mem_univ j₀)
      _ = _ := hterm j₀
  · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    rw [hterm j, hmid]
    have hle := Finset.inf'_le (f := fun j : Fin (B + 1) ↦
      distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i j +
      distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) j k)
      (Finset.mem_univ j)
    omega

/-- **Lemma `lem:pointwisemin`** (`main.tex:387-399`):
for all $0 \le i, j \le n$, $P_C^\Sigma(i, j) = \min_{q \in \mathrm{Fin}\, H} F_q(i, j)$. -/
theorem lemma_pointwisemin (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i k : Fin (H * B + 1)) :
    distMatrix ((permBoxdot σA σB).permMatrix ℕ) i k =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hH))
        fun q : Fin H ↦ blockF hB σA σB q i k := by
  have : Nonempty (Fin H) := Fin.pos_iff_nonempty.mp hH
  rw [distMatrix_permBoxdot, minPlusProd_eq_inf']
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun q _ ↦ ?_
    rw [← lemma_idk hB σA σB q i k]
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    exact Finset.inf'_le (f := fun t : Fin (H * B + 1) ↦
      distMatrix (σA.permMatrix ℕ) i t + distMatrix (σB.permMatrix ℕ) t k)
      (Finset.mem_univ ⟨q.val * B + j.val, block_dist_idx_lt q j⟩)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ ↦ ?_
    by_cases ht : t.val < H * B
    · let q : Fin H := ⟨t.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ ht)⟩
      let j : Fin (B + 1) := ⟨t.val % B, Nat.lt_succ_of_lt (Nat.mod_lt _ hB)⟩
      have hteq : (⟨q.val * B + j.val, block_dist_idx_lt q j⟩ : Fin (H * B + 1)) = t := by
        apply Fin.ext
        have hdm := Nat.div_add_mod t.val B
        simp only [q, j]; linarith
      calc Finset.univ.inf' Finset.univ_nonempty (fun q' : Fin H ↦ blockF hB σA σB q' i k)
          ≤ blockF hB σA σB q i k := Finset.inf'_le _ (Finset.mem_univ q)
        _ = _ := (lemma_idk hB σA σB q i k).symm
        _ ≤ _ := Finset.inf'_le _ (Finset.mem_univ j)
        _ = distMatrix (σA.permMatrix ℕ) i t + distMatrix (σB.permMatrix ℕ) t k := by rw [hteq]
    · have htval : t.val = H * B := by have := t.isLt; omega
      let q : Fin H := ⟨H - 1, Nat.sub_lt hH Nat.zero_lt_one⟩
      let j : Fin (B + 1) := Fin.last B
      have hteq : (⟨q.val * B + j.val, block_dist_idx_lt q j⟩ : Fin (H * B + 1)) = t := by
        apply Fin.ext
        simp only [q, j, Fin.val_last]
        have : (H - 1) * B + B = H * B := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hH]
        omega
      calc Finset.univ.inf' Finset.univ_nonempty (fun q' : Fin H ↦ blockF hB σA σB q' i k)
          ≤ blockF hB σA σB q i k := Finset.inf'_le _ (Finset.mem_univ q)
        _ = _ := (lemma_idk hB σA σB q i k).symm
        _ ≤ _ := Finset.inf'_le _ (Finset.mem_univ j)
        _ = distMatrix (σA.permMatrix ℕ) i t + distMatrix (σB.permMatrix ℕ) t k := by rw [hteq]

end BlockSetup

end Papers.arxiv_2404_13486
