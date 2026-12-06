module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etan Basser, Nicholas Ovenhouse, and Anuj
   Sakarda, "Some Aspects of Higher Continued Fractions", arXiv:2401.12859,
   https://arxiv.org/abs/2401.12859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Higher Continued Fractions: Multichoose, $\Lambda$-Matrices, and Convergence

Formalizes the algebraic matrix apparatus and irrational convergence theorem for the higher
continued fractions of Musiker–Ovenhouse–Schiffler–Zhang as studied by Basser, Ovenhouse, and
Sakarda (`paper.tex`, Sections 1 and 4):

1. **Multichoose identities**: Hockey Stick identity, Pascal differences, negative-argument
   binomial formula, and absorption identities in `ℕ` and `ℤ`.
2. **Higher CF matrices**: upper/lower unitriangular matrices $R_m, R_m^{-1}, L_m$, the
   anti-diagonal permutation matrix $W_m$, and $\Lambda_m(a)$ for $a \in \mathbb{Z}$, together with
   $\Lambda_m(a) = R_m^a W_m = W_m L_m^a$, $\Lambda_m(-c) = (R_m^{-1})^{c+1}\Lambda_m(1)$, and
   trailing-collapse invariance $\Lambda_m(a - 1)\Lambda_m(1) e_1 = \Lambda_m(a) e_1$.
3. **Finite products & convergence**: `cfMatrixList`, `cfVecList`, `rList`, and a self-contained
   proof (`tendsto_rList_of_pos_digits`) that the rational convergent ratios $r_{i,m}(x_n)$
   converge exponentially fast for any integer head $a_0 \in \mathbb{Z}$ and infinite stream of
   positive partial quotients $a_k \ge 1$.

## Main declarations

- `Papers.arxiv_2401_12859.upperOnesMatrix`, `Papers.arxiv_2401_12859.upperOnesInvMatrix`,
  `Papers.arxiv_2401_12859.lowerOnesMatrix`, `Papers.arxiv_2401_12859.antiDiagMatrix`,
  `Papers.arxiv_2401_12859.lambdaMatrix`: the matrices $R_m, R_m^{-1}, L_m, W_m, \Lambda_m(a)$.
- `Papers.arxiv_2401_12859.prodLambdaMatrix`, `Papers.arxiv_2401_12859.cfMatrixList`,
  `Papers.arxiv_2401_12859.cfVecList`, `Papers.arxiv_2401_12859.rList`: finite
  continued-fraction matrix products and normalized first columns.
- `Papers.arxiv_2401_12859.tendsto_rList_of_pos_digits`: convergence of finite convergent ratios
  $r_{i,m}(x_n)$ for any infinite regular continued-fraction digit stream (proving the cited
  convergence theorem from Musiker–Ovenhouse–Schiffler–Zhang).

## Source correspondence

From `paper.tex`:
- Section 1 (lines 66–146): $R_m, L_m, W_m, \Lambda_m(a)$, Definition 1, and
  convergence theorem.
- Section 4 (lines 412–481): integer extension of $\Lambda_m(a)$, negative-argument formula, and
  $(R_m^{-1})^{c+1}\Lambda_m(1) = \Lambda_m(-c)$.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2401_12859

/-! ### Integer and Natural Multichoose Identities -/

section Multichoose

@[simp]
theorem int_multichoose_zero_right (a : ℤ) : Int.multichoose a 0 = 1 :=
  Ring.multichoose_zero_right a

@[simp]
theorem int_multichoose_one_right (a : ℤ) : Int.multichoose a 1 = a :=
  Ring.multichoose_one_right a

@[simp]
theorem int_multichoose_one (k : ℕ) : Int.multichoose 1 k = 1 :=
  Ring.multichoose_one k

@[simp]
theorem int_multichoose_zero_succ (k : ℕ) : Int.multichoose 0 (k + 1) = 0 :=
  Ring.multichoose_zero_succ k

@[simp]
theorem int_multichoose_natCast (n k : ℕ) :
    Int.multichoose (n : ℤ) k = (Nat.multichoose n k : ℤ) := by
  change Int.multichoose (Int.ofNat n) k = (Nat.multichoose n k : ℤ)
  rw [Int.multichoose, Nat.multichoose_eq]

/-- Hockey Stick identity for integer multichoose:
`∑ r ∈ Finset.range (s + 1), Int.multichoose a r = Int.multichoose (a + 1) s` for all `a : ℤ`. -/
theorem sum_range_int_multichoose (a : ℤ) (s : ℕ) :
    ∑ r ∈ Finset.range (s + 1), Int.multichoose a r = Int.multichoose (a + 1) s := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    change Ring.multichoose (a + 1) s + Ring.multichoose a (s + 1) =
      Ring.multichoose (a + 1) (s + 1)
    rw [Ring.multichoose_succ_succ a s, add_comm]

/-- Pascal difference identity for integer multichoose:
`Int.multichoose a (r + 1) - Int.multichoose a r = Int.multichoose (a - 1) (r + 1)`. -/
theorem int_multichoose_sub_eq (a : ℤ) (r : ℕ) :
    Int.multichoose a (r + 1) - Int.multichoose a r = Int.multichoose (a - 1) (r + 1) := by
  have h := Ring.multichoose_succ_succ (a - 1) r
  rw [sub_add_cancel] at h
  change Int.multichoose a (r + 1) =
    Int.multichoose (a - 1) (r + 1) + Int.multichoose a r at h
  omega

/-- Negative-argument multichoose formula `((-n).multichoose k) = (-1)^k * n.choose k`. -/
theorem int_multichoose_neg (n k : ℕ) :
    Int.multichoose (-(n : ℤ)) k = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  rcases n with _ | n
  · cases k <;> simp
  · rw [show -(↑(n + 1) : ℤ) = Int.negSucc n by rfl]
    simp [Int.multichoose, Int.negOnePow_def]

/-- Positivity of `Nat.multichoose a k` for `1 ≤ a`. -/
theorem nat_multichoose_pos {a : ℕ} (ha : 1 ≤ a) (k : ℕ) : 1 ≤ Nat.multichoose a k := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- Monotonicity of `Nat.multichoose a` in the second argument for `1 ≤ a`. -/
theorem nat_multichoose_mono_right {a : ℕ} (ha : 1 ≤ a) {j k : ℕ} (hjk : j ≤ k) :
    Nat.multichoose a j ≤ Nat.multichoose a k := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    calc Nat.multichoose a j ≤ Nat.multichoose a m := ih
      _ ≤ Nat.multichoose a (m + 1) := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
        rw [Nat.multichoose_succ_succ]
        exact Nat.le_add_left _ _

/-- Absorption identity `a * multichoose (a + 1) r = (a + r) * multichoose a r` in `ℕ`. -/
theorem nat_mul_multichoose_add_one (a r : ℕ) :
    a * Nat.multichoose (a + 1) r = (a + r) * Nat.multichoose a r := by
  rcases a with _ | a
  · cases r with
    | zero => simp
    | succ r => simp
  · rw [Nat.multichoose_eq, Nat.multichoose_eq,
      show a + 1 + 1 + r - 1 = a + r + 1 by omega,
      show a + 1 + r - 1 = a + r by omega,
      ← Nat.choose_symm (by omega : r ≤ a + r + 1),
      ← Nat.choose_symm (by omega : r ≤ a + r),
      show a + r + 1 - r = a + 1 by omega,
      show a + r - r = a by omega]
    have h := Nat.add_one_mul_choose_eq (a + r) a
    linarith [h]

/-- Absorption ratio identity `(k + 1) * multichoose a (k + 1) = (a + k) * multichoose a k`. -/
theorem nat_succ_mul_multichoose_succ (a k : ℕ) :
    (k + 1) * Nat.multichoose a (k + 1) = (a + k) * Nat.multichoose a k := by
  rcases a with _ | a
  · cases k <;> simp
  · rw [Nat.multichoose_eq, Nat.multichoose_eq,
      show a + 1 + (k + 1) - 1 = a + k + 1 by omega,
      show a + 1 + k - 1 = a + k by omega]
    have h := Nat.add_one_mul_choose_eq (a + k) k
    linarith [h]

end Multichoose

/-! ### Matrices $R_m$, $L_m$, $W_m$, and $\Lambda_m(a)$ -/

section Matrices

/-- Upper unitriangular $(m + 1) \times (m + 1)$ matrix $R_m$ with $1$'s on and above the
diagonal. -/
@[expose, nolint defsWithUnderscore]
def upperOnesMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

theorem upperOnesMatrix_def (m : ℕ) :
    upperOnesMatrix m = Matrix.of fun i j ↦ if i ≤ j then 1 else 0 := rfl

@[simp, grind =]
theorem upperOnesMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    upperOnesMatrix m i j = if i ≤ j then 1 else 0 := rfl

/-- Explicit inverse $R_m^{-1}$ with $1$ on the diagonal and $-1$ on the superdiagonal. -/
@[expose, nolint defsWithUnderscore]
def upperOnesInvMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val + 1 = j.val then -1 else 0

theorem upperOnesInvMatrix_def (m : ℕ) :
    upperOnesInvMatrix m =
      Matrix.of fun i j ↦ if i = j then 1 else if i.val + 1 = j.val then -1 else 0 := rfl

@[simp, grind =]
theorem upperOnesInvMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    upperOnesInvMatrix m i j =
      if i = j then 1 else if i.val + 1 = j.val then -1 else 0 := rfl

/-- Lower unitriangular $(m + 1) \times (m + 1)$ matrix $L_m$ with $1$'s on and below the
diagonal. -/
@[expose, nolint defsWithUnderscore]
def lowerOnesMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

theorem lowerOnesMatrix_def (m : ℕ) :
    lowerOnesMatrix m = Matrix.of fun i j ↦ if j ≤ i then 1 else 0 := rfl

@[simp, grind =]
theorem lowerOnesMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    lowerOnesMatrix m i j = if j ≤ i then 1 else 0 := rfl

/-- Anti-diagonal permutation matrix $W_m$ for the longest permutation in $S_{m+1}$. -/
@[expose, nolint defsWithUnderscore]
def antiDiagMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦ if i.val + j.val = m then 1 else 0

theorem antiDiagMatrix_def (m : ℕ) :
    antiDiagMatrix m = Matrix.of fun i j ↦ if i.val + j.val = m then 1 else 0 := rfl

@[simp, grind =]
theorem antiDiagMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    antiDiagMatrix m i j = if i.val + j.val = m then 1 else 0 := rfl

/-- The $(m + 1) \times (m + 1)$ matrix $\Lambda_m(a)$ with $(i, j)$-entry
$\multiset{a}{m - (i + j)}$ for $i + j \le m$ and $0$ otherwise, defined for all
$a \in \mathbb{Z}$. -/
@[expose, nolint defsWithUnderscore]
def lambdaMatrix (m : ℕ) (a : ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i.val + j.val ≤ m then Int.multichoose a (m - (i.val + j.val)) else 0

theorem lambdaMatrix_def (m : ℕ) (a : ℤ) :
    lambdaMatrix m a = Matrix.of fun i j ↦
      if i.val + j.val ≤ m then Int.multichoose a (m - (i.val + j.val)) else 0 := rfl

@[simp, grind =]
theorem lambdaMatrix_apply (m : ℕ) (a : ℤ) (i j : Fin (m + 1)) :
    lambdaMatrix m a i j =
      if i.val + j.val ≤ m then Int.multichoose a (m - (i.val + j.val)) else 0 := rfl

@[simp]
theorem antiDiagMatrix_mul_self (m : ℕ) : antiDiagMatrix m * antiDiagMatrix m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrw : (∑ k : Fin (m + 1), antiDiagMatrix m i k * antiDiagMatrix m k j) =
      ∑ k : Fin (m + 1), if k = i.rev then (if i.rev.val + j.val = m then (1 : ℤ) else 0)
      else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [antiDiagMatrix_apply]
    by_cases h1 : i.val + k.val = m
    · have hk : k = i.rev := Fin.ext (by simp [Fin.val_rev]; omega)
      subst hk
      simp [Fin.val_rev, show i.val + (m - i.val) = m by omega]
    · have hk : k ≠ i.rev := fun h ↦ h1 (by subst h; simp [Fin.val_rev]; omega)
      simp [h1, hk]
  rw [hrw, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hij : i.rev.val + j.val = m ↔ i = j := by
    simp only [Fin.val_rev, Fin.ext_iff]
    omega
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hij.mp h1) h2
  · exact absurd (hij.mpr h2) h1
  · rfl

@[simp]
theorem upperOnesMatrix_mul_upperOnesInvMatrix (m : ℕ) :
    upperOnesMatrix m * upperOnesInvMatrix m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrw : (∑ k : Fin (m + 1), upperOnesMatrix m i k * upperOnesInvMatrix m k j) =
      (if i ≤ j then (1 : ℤ) else 0) -
        if 1 ≤ j.val ∧ i.val ≤ j.val - 1 then 1 else 0 := by
    have hsum : (∑ k : Fin (m + 1), upperOnesMatrix m i k * upperOnesInvMatrix m k j) =
        (∑ k : Fin (m + 1), if k = j then (if i ≤ j then (1 : ℤ) else 0) else 0) -
          ∑ k : Fin (m + 1),
            if k.val + 1 = j.val then (if i ≤ k then (1 : ℤ) else 0) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [upperOnesMatrix_apply, upperOnesInvMatrix_apply]
      by_cases hkj : k = j
      · subst hkj; split_ifs <;> simp_all
      · by_cases hks : k.val + 1 = j.val
        · split_ifs <;> simp_all
        · split_ifs <;> simp_all
    rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    congr 1
    by_cases hj0 : j.val = 0
    · have hnone : ∀ k : Fin (m + 1), k.val + 1 ≠ j.val := fun k ↦ by omega
      simp [hj0]
    · let p : Fin (m + 1) := ⟨j.val - 1, by omega⟩
      have hp : p.val + 1 = j.val := by simp [p]; omega
      have huniq : ∀ k : Fin (m + 1), k.val + 1 = j.val ↔ k = p := fun k ↦ by
        simp [Fin.ext_iff, p]; omega
      have hsum2 : (∑ k : Fin (m + 1),
          if k.val + 1 = j.val then (if i ≤ k then (1 : ℤ) else 0) else 0) =
          if i ≤ p then 1 else 0 := by
        rw [show (∑ k : Fin (m + 1),
            if k.val + 1 = j.val then (if i ≤ k then (1 : ℤ) else 0) else 0) =
            ∑ k : Fin (m + 1), if k = p then (if i ≤ p then (1 : ℤ) else 0) else 0 from
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k = p
            · subst hk; simp [hp]
            · simp [hk, (huniq k).not.mpr hk]]
        simp
      rw [hsum2]
      have hle : i ≤ p ↔ 1 ≤ j.val ∧ i.val ≤ j.val - 1 := by
        rw [Fin.le_iff_val_le_val]
        simp [p]; omega
      simp [hle]
  rw [hrw]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ i.val - 1) := by omega
    simp [hnot]
  · have hlt_or_gt : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      omega
    rcases hlt_or_gt with h | h
    · have h1 : i ≤ j := Fin.le_iff_val_le_val.mpr h.le
      have h2 : 1 ≤ j.val ∧ i.val ≤ j.val - 1 := by omega
      simp [hij, h1, h2]
    · have h1 : ¬ (i ≤ j) := by rw [Fin.le_iff_val_le_val]; omega
      have h2 : ¬ (1 ≤ j.val ∧ i.val ≤ j.val - 1) := by omega
      simp [hij, h1, h2]

@[simp]
theorem upperOnesInvMatrix_mul_upperOnesMatrix (m : ℕ) :
    upperOnesInvMatrix m * upperOnesMatrix m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : (∑ k : Fin (m + 1), upperOnesInvMatrix m i k * upperOnesMatrix m k j) =
      (if i ≤ j then (1 : ℤ) else 0) -
        if h : i.val + 1 ≤ m then (if i.val + 1 ≤ j.val then (1 : ℤ) else 0) else 0 := by
    have hsplit : ∀ k : Fin (m + 1),
        upperOnesInvMatrix m i k * upperOnesMatrix m k j =
          (if k = i then (if i ≤ j then (1 : ℤ) else 0) else 0) -
            (if i.val + 1 = k.val then (if k ≤ j then (1 : ℤ) else 0) else 0) := by
      intro k
      simp only [upperOnesInvMatrix_apply, upperOnesMatrix_apply]
      by_cases hki : i = k
      · subst hki; split_ifs <;> simp_all
      · by_cases hks : i.val + 1 = k.val
        · have hkni : k ≠ i := Ne.symm hki
          split_ifs <;> simp_all
        · have hkni : k ≠ i := Ne.symm hki
          split_ifs <;> simp_all
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    by_cases him : i.val + 1 ≤ m
    · let p : Fin (m + 1) := ⟨i.val + 1, by omega⟩
      have hp : i.val + 1 = p.val := rfl
      have huniq : ∀ k : Fin (m + 1), i.val + 1 = k.val ↔ k = p := fun k ↦ by
        simp [Fin.ext_iff, p]; omega
      have hsum2 : (∑ k : Fin (m + 1),
          if i.val + 1 = k.val then (if k ≤ j then (1 : ℤ) else 0) else 0) =
          if p ≤ j then 1 else 0 := by
        rw [show (∑ k : Fin (m + 1),
            if i.val + 1 = k.val then (if k ≤ j then (1 : ℤ) else 0) else 0) =
            ∑ k : Fin (m + 1), if k = p then (if p ≤ j then (1 : ℤ) else 0) else 0 from
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k = p
            · subst hk; simp [hp]
            · simp [hk, (huniq k).not.mpr hk]]
        simp
      have hle : p ≤ j ↔ i.val + 1 ≤ j.val := by rw [Fin.le_iff_val_le_val]
      rw [hsum2]
      simp [him, hle]
    · have hnone : ∀ k : Fin (m + 1), i.val + 1 ≠ k.val := fun k ↦ by omega
      simp [him, hnone]
  rw [h1]
  by_cases hij : i = j
  · subst hij
    have hn : ¬ (i.val + 1 ≤ i.val) := by omega
    by_cases him : i.val + 1 ≤ m <;> simp [hn, him]
  · have hlt_or_gt : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      omega
    rcases hlt_or_gt with h | h
    · have him : i.val + 1 ≤ m := by omega
      simp [hij, Fin.le_iff_val_le_val.mpr h.le, him, show i.val + 1 ≤ j.val by omega]
    · have h1n : ¬ (i ≤ j) := by rw [Fin.le_iff_val_le_val]; omega
      have h2n : ¬ (i.val + 1 ≤ j.val) := by omega
      simp [hij, h1n, h2n]

theorem antiDiagMatrix_mul_upperOnesMatrix_mul_antiDiagMatrix (m : ℕ) :
    antiDiagMatrix m * upperOnesMatrix m * antiDiagMatrix m = lowerOnesMatrix m := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin (m + 1),
      (antiDiagMatrix m * upperOnesMatrix m) i k =
        if i.rev ≤ k then (1 : ℤ) else 0 := by
    intro k
    rw [Matrix.mul_apply]
    have hs : (∑ l : Fin (m + 1), antiDiagMatrix m i l * upperOnesMatrix m l k) =
        ∑ l : Fin (m + 1), if l = i.rev then (if i.rev ≤ k then (1 : ℤ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [antiDiagMatrix_apply, upperOnesMatrix_apply]
      by_cases hl : l = i.rev
      · subst hl; simp [Fin.val_rev, show i.val + (m - i.val) = m by omega]
      · have hne : i.val + l.val ≠ m := fun h ↦ hl (Fin.ext (by simp [Fin.val_rev]; omega))
        simp [hl, hne]
    rw [hs]; simp
  simp_rw [h1, antiDiagMatrix_apply]
  have hs2 : (∑ x : Fin (m + 1), (if i.rev ≤ x then (1 : ℤ) else 0) *
      if x.val + j.val = m then 1 else 0) =
      ∑ x : Fin (m + 1), if x = j.rev then (if i.rev ≤ j.rev then (1 : ℤ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = j.rev
    · subst hx; simp [Fin.val_rev, show m - j.val + j.val = m by omega]
    · have hne : x.val + j.val ≠ m := fun h ↦ hx (Fin.ext (by simp [Fin.val_rev]; omega))
      simp [hx, hne]
  rw [hs2, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, lowerOnesMatrix_apply]
  have hrev : i.rev ≤ j.rev ↔ j ≤ i := by
    rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.val_rev, Fin.val_rev]
    omega
  simp [hrev]

@[simp]
theorem lambdaMatrix_zero (m : ℕ) : lambdaMatrix m 0 = antiDiagMatrix m := by
  ext i j
  simp only [lambdaMatrix_apply, antiDiagMatrix_apply]
  split_ifs with h1 h2 h2
  · simp [h2]
  · obtain ⟨k, hk⟩ : ∃ k, m - (i.val + j.val) = k + 1 := ⟨m - (i.val + j.val) - 1, by omega⟩
    simp [hk]
  · omega
  · rfl

/-- $R_m \Lambda_m(a) = \Lambda_m(a + 1)$ for all $a \in \mathbb{Z}$. -/
theorem upperOnesMatrix_mul_lambdaMatrix (m : ℕ) (a : ℤ) :
    upperOnesMatrix m * lambdaMatrix m a = lambdaMatrix m (a + 1) := by
  ext i j
  rw [Matrix.mul_apply, lambdaMatrix_apply]
  simp only [upperOnesMatrix_apply, lambdaMatrix_apply]
  have hsum : (∑ k : Fin (m + 1), (if i ≤ k then (1 : ℤ) else 0) *
      (if k.val + j.val ≤ m then Int.multichoose a (m - (k.val + j.val)) else 0)) =
      if i.val + j.val ≤ m then
        ∑ r ∈ Finset.range (m - (i.val + j.val) + 1), Int.multichoose a r else 0 := by
    split_ifs with hij
    · let S := m - (i.val + j.val)
      have hbi : ∑ k ∈ Finset.univ.filter
          (fun k : Fin (m + 1) ↦ i.val ≤ k.val ∧ k.val + j.val ≤ m),
          Int.multichoose a (m - (k.val + j.val)) =
          ∑ r ∈ Finset.range (S + 1), Int.multichoose a r := by
        refine Finset.sum_bij (fun k _ ↦ m - (k.val + j.val)) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_range, S]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          ext; omega
        · intro r hr
          simp only [Finset.mem_range, S] at hr
          refine ⟨⟨m - j.val - r, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · simp; omega
        · intro k _; rfl
      rw [← hbi, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle : i ≤ k ↔ i.val ≤ k.val := Fin.le_iff_val_le_val
      split_ifs <;> simp_all
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hle : i ≤ k ↔ i.val ≤ k.val := Fin.le_iff_val_le_val
      split_ifs with h1 h2
      · exact absurd (by omega : i.val + j.val ≤ m) hij
      · simp
      · simp
      · simp
  rw [hsum]
  split_ifs with hij
  · exact sum_range_int_multichoose a (m - (i.val + j.val))
  · rfl

/-- $R_m^{-1} \Lambda_m(a) = \Lambda_m(a - 1)$ for all $a \in \mathbb{Z}$. -/
theorem upperOnesInvMatrix_mul_lambdaMatrix (m : ℕ) (a : ℤ) :
    upperOnesInvMatrix m * lambdaMatrix m a = lambdaMatrix m (a - 1) := by
  have h := upperOnesMatrix_mul_lambdaMatrix m (a - 1)
  rw [sub_add_cancel] at h
  calc upperOnesInvMatrix m * lambdaMatrix m a
      = upperOnesInvMatrix m * (upperOnesMatrix m * lambdaMatrix m (a - 1)) := by rw [h]
    _ = (upperOnesInvMatrix m * upperOnesMatrix m) * lambdaMatrix m (a - 1) := by
        rw [Matrix.mul_assoc]
    _ = lambdaMatrix m (a - 1) := by
        rw [upperOnesInvMatrix_mul_upperOnesMatrix, Matrix.one_mul]

/-- $\Lambda_m(a) = R_m^a W_m$ for all $a \in \mathbb{N}$. -/
theorem lambdaMatrix_nat_eq_pow_mul_antiDiag (m a : ℕ) :
    lambdaMatrix m (a : ℤ) = upperOnesMatrix m ^ a * antiDiagMatrix m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ, ← upperOnesMatrix_mul_lambdaMatrix, ih, pow_succ', Matrix.mul_assoc]

/-- $\Lambda_m(a) = W_m L_m^a$ for all $a \in \mathbb{N}$. -/
theorem lambdaMatrix_nat_eq_antiDiag_mul_pow (m a : ℕ) :
    lambdaMatrix m (a : ℤ) = antiDiagMatrix m * lowerOnesMatrix m ^ a := by
  rw [lambdaMatrix_nat_eq_pow_mul_antiDiag, ← antiDiagMatrix_mul_upperOnesMatrix_mul_antiDiagMatrix]
  have hconj : (antiDiagMatrix m * upperOnesMatrix m * antiDiagMatrix m) ^ a =
      antiDiagMatrix m * upperOnesMatrix m ^ a * antiDiagMatrix m := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, ih, pow_succ]
      calc antiDiagMatrix m * upperOnesMatrix m ^ a * antiDiagMatrix m *
            (antiDiagMatrix m * upperOnesMatrix m * antiDiagMatrix m)
          = antiDiagMatrix m * upperOnesMatrix m ^ a * (antiDiagMatrix m * antiDiagMatrix m) *
              upperOnesMatrix m * antiDiagMatrix m := by simp only [Matrix.mul_assoc]
        _ = antiDiagMatrix m * upperOnesMatrix m ^ a * 1 * upperOnesMatrix m * antiDiagMatrix m :=
            by rw [antiDiagMatrix_mul_self]
        _ = antiDiagMatrix m * (upperOnesMatrix m ^ a * upperOnesMatrix m) * antiDiagMatrix m :=
            by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hconj]
  symm
  calc antiDiagMatrix m * (antiDiagMatrix m * upperOnesMatrix m ^ a * antiDiagMatrix m)
      = (antiDiagMatrix m * antiDiagMatrix m) * upperOnesMatrix m ^ a * antiDiagMatrix m := by
        simp only [Matrix.mul_assoc]
    _ = upperOnesMatrix m ^ a * antiDiagMatrix m := by
        rw [antiDiagMatrix_mul_self, Matrix.one_mul]

/-- $\Lambda_m(1) = R_m W_m = W_m L_m$. -/
theorem lambdaMatrix_one (m : ℕ) :
    lambdaMatrix m 1 = upperOnesMatrix m * antiDiagMatrix m := by
  simpa using lambdaMatrix_nat_eq_pow_mul_antiDiag m 1

/-- $\Lambda_m(-c) = (R_m^{-1})^{c+1} \Lambda_m(1)$ for all $c \in \mathbb{N}$. -/
theorem lambdaMatrix_neg_eq_pow_mul_lambdaMatrix_one (m c : ℕ) :
    lambdaMatrix m (-(c : ℤ)) = upperOnesInvMatrix m ^ (c + 1) * lambdaMatrix m 1 := by
  induction c with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_add, pow_one, lambdaMatrix_zero]
    rw [lambdaMatrix_one, ← Matrix.mul_assoc, upperOnesInvMatrix_mul_upperOnesMatrix,
      Matrix.one_mul]
  | succ c ih =>
    rw [show -(↑(c + 1) : ℤ) = -(c : ℤ) - 1 by omega, ← upperOnesInvMatrix_mul_lambdaMatrix, ih]
    rw [← Matrix.mul_assoc, ← pow_succ']

theorem lambdaMatrix_last_row (m : ℕ) (a : ℤ) (j : Fin (m + 1)) :
    lambdaMatrix m a (Fin.last m) j = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj; simp [lambdaMatrix_apply]
  · have hjpos : 0 < j.val := Fin.pos_of_ne_zero hj
    simp only [lambdaMatrix_apply, Fin.val_last, show ¬ (m + j.val ≤ m) by omega, ite_false,
      hj]

theorem lambdaMatrix_col_zero (m : ℕ) (a : ℤ) (i : Fin (m + 1)) :
    lambdaMatrix m a i 0 = Int.multichoose a (m - i.val) := by
  have hilt := i.isLt
  simp [lambdaMatrix_apply, show i.val ≤ m by omega]

/-- Key invariance: the first column of $\Lambda_m(a - 1) \Lambda_m(1)$ equals the first column
of $\Lambda_m(a)$ for every $a \in \mathbb{Z}$. -/
theorem lambdaMatrix_sub_one_mul_lambdaMatrix_one_col_zero (m : ℕ) (a : ℤ) (i : Fin (m + 1)) :
    (lambdaMatrix m (a - 1) * lambdaMatrix m 1) i 0 = lambdaMatrix m a i 0 := by
  rw [Matrix.mul_apply, lambdaMatrix_col_zero]
  have hsum : (∑ k : Fin (m + 1), lambdaMatrix m (a - 1) i k * lambdaMatrix m 1 k 0) =
      ∑ r ∈ Finset.range (m - i.val + 1), Int.multichoose (a - 1) r := by
    have h1 : ∀ k : Fin (m + 1),
        lambdaMatrix m (a - 1) i k * lambdaMatrix m 1 k 0 =
          if i.val + k.val ≤ m then Int.multichoose (a - 1) (m - (i.val + k.val)) else 0 := by
      intro k
      rw [lambdaMatrix_col_zero, int_multichoose_one, mul_one, lambdaMatrix_apply]
    simp_rw [h1]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ m - (i.val + k.val)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      ext; omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨m - i.val - r, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · simp; omega
    · intro k _; rfl
  rw [hsum, sum_range_int_multichoose, sub_add_cancel]

end Matrices

/-! ### Finite Continued-Fraction Matrix Products -/

section FiniteMatrixProducts

/-- Integer matrix product `∏_{a ∈ l} Λ_m(a)` (with `l` of natural digits). -/
@[expose, nolint defsWithUnderscore]
def prodLambdaMatrix (m : ℕ) (l : List ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  (l.map fun a ↦ lambdaMatrix m (a : ℤ)).prod

theorem prodLambdaMatrix_def (m : ℕ) (l : List ℕ) :
    prodLambdaMatrix m l = (l.map fun a ↦ lambdaMatrix m (a : ℤ)).prod := rfl

@[simp]
theorem prodLambdaMatrix_nil (m : ℕ) : prodLambdaMatrix m [] = 1 := rfl

@[simp]
theorem prodLambdaMatrix_cons (m : ℕ) (a : ℕ) (l : List ℕ) :
    prodLambdaMatrix m (a :: l) = lambdaMatrix m (a : ℤ) * prodLambdaMatrix m l := by
  simp [prodLambdaMatrix_def]

@[simp]
theorem prodLambdaMatrix_append (m : ℕ) (l₁ l₂ : List ℕ) :
    prodLambdaMatrix m (l₁ ++ l₂) = prodLambdaMatrix m l₁ * prodLambdaMatrix m l₂ := by
  simp [prodLambdaMatrix_def, List.prod_append]

/-- Real matrix product `Λ_m(a₀) * ∏_{a ∈ l} Λ_m(a)` for integer head `a₀` and natural tail
`l`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cfMatrixList (m : ℕ) (a₀ : ℤ) (l : List ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (lambdaMatrix m a₀ * prodLambdaMatrix m l).map (Int.castRingHom ℝ)

theorem cfMatrixList_def (m : ℕ) (a₀ : ℤ) (l : List ℕ) :
    cfMatrixList m a₀ l =
      (lambdaMatrix m a₀ * prodLambdaMatrix m l).map (Int.castRingHom ℝ) := rfl

@[simp]
theorem cfMatrixList_nil (m : ℕ) (a₀ : ℤ) :
    cfMatrixList m a₀ [] = (lambdaMatrix m a₀).map (Int.castRingHom ℝ) := by
  simp [cfMatrixList_def]

theorem cfMatrixList_cons (m : ℕ) (a₀ : ℤ) (b : ℕ) (rest : List ℕ) :
    cfMatrixList m a₀ (b :: rest) =
      (lambdaMatrix m a₀).map (Int.castRingHom ℝ) * cfMatrixList m (b : ℤ) rest := by
  simp only [cfMatrixList_def, prodLambdaMatrix_cons]
  exact Matrix.map_mul

theorem prodLambdaMatrix_nonneg (m : ℕ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b)
    (i j : Fin (m + 1)) : 0 ≤ prodLambdaMatrix m l i j := by
  induction l generalizing i j with
  | nil =>
    rw [prodLambdaMatrix_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons a rest ih =>
    have ha : 1 ≤ a := hl a List.mem_cons_self
    have hr : ∀ b ∈ rest, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    rw [prodLambdaMatrix_cons, Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (ih hr k j)
    simp only [lambdaMatrix_apply]
    split_ifs <;> simp

theorem one_le_prodLambdaMatrix_zero_zero (m : ℕ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    1 ≤ prodLambdaMatrix m l 0 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : 1 ≤ a := hl a List.mem_cons_self
    have hr : ∀ b ∈ rest, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    rw [prodLambdaMatrix_cons, Matrix.mul_apply]
    have h0 : 1 ≤ lambdaMatrix m (a : ℤ) 0 0 * prodLambdaMatrix m rest 0 0 := by
      have hlam : (1 : ℤ) ≤ lambdaMatrix m (a : ℤ) 0 0 := by
        simp only [lambdaMatrix_col_zero, Fin.val_zero, tsub_zero, int_multichoose_natCast]
        exact_mod_cast nat_multichoose_pos ha m
      exact one_le_mul_of_one_le_of_one_le hlam (ih hr)
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
        0 ≤ lambdaMatrix m (a : ℤ) 0 k * prodLambdaMatrix m rest k 0 := fun k _ ↦ by
      refine mul_nonneg ?_ (prodLambdaMatrix_nonneg m hr k 0)
      simp only [lambdaMatrix_apply]
      split_ifs <;> simp
    exact le_trans h0 (Finset.single_le_sum hnonneg (Finset.mem_univ (0 : Fin (m + 1))))

theorem one_le_cfMatrixList_last_zero (m : ℕ) (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    1 ≤ cfMatrixList m a₀ l (Fin.last m) 0 := by
  rw [cfMatrixList_def, Matrix.map_apply, Int.coe_castRingHom]
  have hrow : (lambdaMatrix m a₀ * prodLambdaMatrix m l) (Fin.last m) 0 =
      prodLambdaMatrix m l 0 0 := by
    rw [Matrix.mul_apply]
    have hs : (∑ x : Fin (m + 1), lambdaMatrix m a₀ (Fin.last m) x * prodLambdaMatrix m l x 0) =
        ∑ x : Fin (m + 1), if x = 0 then prodLambdaMatrix m l 0 0 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [lambdaMatrix_last_row]
      split_ifs with hx
      · subst hx; simp
      · simp
    rw [hs, Finset.sum_ite_eq']
    simp
  rw [hrow]
  change (1 : ℝ) ≤ ((prodLambdaMatrix m l 0 0 : ℤ) : ℝ)
  exact_mod_cast one_le_prodLambdaMatrix_zero_zero m hl

theorem cfMatrixList_last_zero_pos (m : ℕ) (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    0 < cfMatrixList m a₀ l (Fin.last m) 0 :=
  lt_of_lt_of_le zero_lt_one (one_le_cfMatrixList_last_zero m a₀ hl)

/-- Normalized first column of `cfMatrixList m a₀ l` (`Fin (m + 1) → ℝ`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def cfVecList (m : ℕ) (a₀ : ℤ) (l : List ℕ) : Fin (m + 1) → ℝ :=
  fun k ↦ cfMatrixList m a₀ l k 0 / cfMatrixList m a₀ l (Fin.last m) 0

theorem cfVecList_def (m : ℕ) (a₀ : ℤ) (l : List ℕ) (k : Fin (m + 1)) :
    cfVecList m a₀ l k = cfMatrixList m a₀ l k 0 / cfMatrixList m a₀ l (Fin.last m) 0 := rfl

@[simp]
theorem cfVecList_last (m : ℕ) (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    cfVecList m a₀ l (Fin.last m) = 1 := by
  rw [cfVecList_def, div_self (cfMatrixList_last_zero_pos m a₀ hl).ne']

/-- Coordinate `rList i m a₀ l` corresponding to `r_{i,m}([a₀; l])` (`0 ≤ i ≤ m`, `0` if
`i > m`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rList (i m : ℕ) (a₀ : ℤ) (l : List ℕ) : ℝ :=
  if _ : i ≤ m then cfVecList m a₀ l ⟨m - i, by omega⟩ else 0

theorem rList_def (i m : ℕ) (a₀ : ℤ) (l : List ℕ) :
    rList i m a₀ l = if _ : i ≤ m then cfVecList m a₀ l ⟨m - i, by omega⟩ else 0 := rfl

@[simp]
theorem rList_zero (m : ℕ) (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    rList 0 m a₀ l = 1 := by
  simp only [rList_def, Nat.zero_le, dite_true]
  have hidx : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  rw [hidx]
  exact cfVecList_last m a₀ hl

@[simp]
theorem rList_nil (i m : ℕ) (a₀ : ℤ) (hi : i ≤ m) :
    rList i m a₀ [] = (Int.multichoose a₀ i : ℝ) := by
  simp only [rList_def, hi, dite_true, cfVecList_def, cfMatrixList_nil]
  simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_col_zero,
    Fin.val_last, Nat.sub_self, int_multichoose_zero_right, Int.cast_one, div_one]
  congr 2; omega

theorem rList_m (m : ℕ) (a₀ : ℤ) (l : List ℕ) :
    rList m m a₀ l = cfVecList m a₀ l 0 := by
  simp only [rList_def, le_rfl, dite_true]
  have hidx : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
  rw [hidx]

theorem cfVecList_eq_rList (m : ℕ) (a₀ : ℤ) (l : List ℕ) (k : Fin (m + 1)) :
    cfVecList m a₀ l k = rList (m - k.val) m a₀ l := by
  simp only [rList_def, Nat.sub_le, dite_true]
  congr 1; ext; simp; omega

theorem cfVecList_cons (m : ℕ) (a₀ : ℤ) {b : ℕ} (hb : 1 ≤ b) {rest : List ℕ}
    (hrest : ∀ c ∈ rest, 1 ≤ c) :
    cfVecList m a₀ (b :: rest) =
      (rList m m (b : ℤ) rest)⁻¹ •
        (((lambdaMatrix m a₀).map (Int.castRingHom ℝ)).mulVec (cfVecList m (b : ℤ) rest)) := by
  have hbr : ∀ c ∈ b :: rest, 1 ≤ c := fun c hc ↦
    (List.mem_cons.mp hc).elim (fun h ↦ h ▸ hb) (hrest c)
  have hden1 : cfMatrixList m (b : ℤ) rest (Fin.last m) 0 ≠ 0 :=
    (cfMatrixList_last_zero_pos m (b : ℤ) hrest).ne'
  have hden2 : cfMatrixList m a₀ (b :: rest) (Fin.last m) 0 ≠ 0 :=
    (cfMatrixList_last_zero_pos m a₀ hbr).ne'
  have hlast : cfMatrixList m a₀ (b :: rest) (Fin.last m) 0 =
      cfMatrixList m (b : ℤ) rest 0 0 := by
    rw [cfMatrixList_cons, Matrix.mul_apply]
    have hs : (∑ k : Fin (m + 1),
        ((lambdaMatrix m a₀).map (Int.castRingHom ℝ)) (Fin.last m) k *
          cfMatrixList m (b : ℤ) rest k 0) =
        ∑ k : Fin (m + 1), if k = 0 then cfMatrixList m (b : ℤ) rest 0 0 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_last_row]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hs, Finset.sum_ite_eq']
    simp
  ext k
  have hnum : (∑ x : Fin (m + 1),
      ((lambdaMatrix m a₀).map (Int.castRingHom ℝ)) k x *
        (cfMatrixList m (b : ℤ) rest x 0 / cfMatrixList m (b : ℤ) rest (Fin.last m) 0)) =
      cfMatrixList m a₀ (b :: rest) k 0 / cfMatrixList m (b : ℤ) rest (Fin.last m) 0 := by
    rw [cfMatrixList_cons, Matrix.mul_apply, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  simp only [Pi.smul_apply, smul_eq_mul, cfVecList_def, rList_m, Matrix.mulVec, dotProduct]
  rw [hnum, hlast]
  have hrm : cfMatrixList m (b : ℤ) rest 0 0 ≠ 0 := hlast ▸ hden2
  field_simp [hrm, hden1]

theorem rList_cons (i m : ℕ) (a₀ : ℤ) {b : ℕ} (hb : 1 ≤ b) {rest : List ℕ} (hi : i ≤ m)
    (hrest : ∀ c ∈ rest, 1 ≤ c) :
    rList i m a₀ (b :: rest) =
      (((lambdaMatrix m a₀).map (Int.castRingHom ℝ)).mulVec (cfVecList m (b : ℤ) rest))
          ⟨m - i, by omega⟩ /
        rList m m (b : ℤ) rest := by
  simp only [rList_def, hi, dite_true, cfVecList_cons m a₀ hb hrest, Pi.smul_apply, smul_eq_mul,
    inv_mul_eq_div]

/-- Lower bound `(Int.multichoose a₀ i : ℝ) ≤ rList i m a₀ l` (in particular `1 ≤ rList i m a₀ l`)
when `1 ≤ a₀` and all digits in `l` are `≥ 1`. -/
theorem multichoose_le_rList_of_one_le (i m : ℕ) {a₀ : ℤ} (ha₀ : 1 ≤ a₀) {l : List ℕ}
    (hl : ∀ b ∈ l, 1 ≤ b) (hi : i ≤ m) :
    (Int.multichoose a₀ i : ℝ) ≤ rList i m a₀ l := by
  obtain ⟨n₀, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a₀)
  have hn₀ : 1 ≤ n₀ := by omega
  simp only [rList_def, hi, dite_true, cfVecList_def]
  have hden_pos : 0 < cfMatrixList m (n₀ : ℤ) l (Fin.last m) 0 :=
    cfMatrixList_last_zero_pos m (n₀ : ℤ) hl
  rw [le_div_iff₀ hden_pos]
  have hrow : cfMatrixList m (n₀ : ℤ) l (Fin.last m) 0 =
      ((prodLambdaMatrix m l 0 0 : ℤ) : ℝ) := by
    rw [cfMatrixList_def, Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_apply]
    have hs : (∑ x : Fin (m + 1),
        lambdaMatrix m (n₀ : ℤ) (Fin.last m) x * prodLambdaMatrix m l x 0) =
        prodLambdaMatrix m l 0 0 := by
      have hs' : (∑ x : Fin (m + 1),
          lambdaMatrix m (n₀ : ℤ) (Fin.last m) x * prodLambdaMatrix m l x 0) =
          ∑ x : Fin (m + 1), if x = 0 then prodLambdaMatrix m l 0 0 else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [lambdaMatrix_last_row]
        split_ifs with hx
        · subst hx; simp
        · simp
      rw [hs', Finset.sum_ite_eq']
      simp
    rw [hs]
  rw [hrow, cfMatrixList_def, Matrix.map_apply, Int.coe_castRingHom]
  have hle_int : Int.multichoose (n₀ : ℤ) i * prodLambdaMatrix m l 0 0 ≤
      (lambdaMatrix m (n₀ : ℤ) * prodLambdaMatrix m l) ⟨m - i, by omega⟩ 0 := by
    rw [Matrix.mul_apply]
    have h0 : Int.multichoose (n₀ : ℤ) i * prodLambdaMatrix m l 0 0 =
        lambdaMatrix m (n₀ : ℤ) ⟨m - i, by omega⟩ 0 * prodLambdaMatrix m l 0 0 := by
      simp only [lambdaMatrix_col_zero]
      congr 2; omega
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
        0 ≤ lambdaMatrix m (n₀ : ℤ) ⟨m - i, by omega⟩ k * prodLambdaMatrix m l k 0 :=
      fun k _ ↦ by
        refine mul_nonneg ?_ (prodLambdaMatrix_nonneg m hl k 0)
        simp only [lambdaMatrix_apply]
        split_ifs <;> simp
    rw [h0]
    exact Finset.single_le_sum hnonneg (Finset.mem_univ (0 : Fin (m + 1)))
  change ((Int.multichoose (n₀ : ℤ) i : ℤ) : ℝ) * ((prodLambdaMatrix m l 0 0 : ℤ) : ℝ) ≤
    (((lambdaMatrix m (n₀ : ℤ) * prodLambdaMatrix m l) ⟨m - i, by omega⟩ 0 : ℤ) : ℝ)
  rw [← Int.cast_mul]
  exact_mod_cast hle_int

/-- Lower bound `1 ≤ rList i m a₀ l` when `1 ≤ a₀` and all digits in `l` are `≥ 1`. -/
theorem one_le_rList_of_one_le (i m : ℕ) {a₀ : ℤ} (ha₀ : 1 ≤ a₀) {l : List ℕ}
    (hl : ∀ b ∈ l, 1 ≤ b) (hi : i ≤ m) : 1 ≤ rList i m a₀ l := by
  obtain ⟨n₀, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a₀)
  have hn₀ : 1 ≤ n₀ := by omega
  have h1 : (1 : ℝ) ≤ Int.multichoose (n₀ : ℤ) i := by
    rw [int_multichoose_natCast]
    exact_mod_cast nat_multichoose_pos hn₀ i
  exact le_trans h1 (multichoose_le_rList_of_one_le i m ha₀ hl hi)

/-- Positivity of `rList i m a₀ l` when `1 ≤ a₀` and all digits in `l` are `≥ 1`. -/
theorem rList_pos_of_one_le (i m : ℕ) {a₀ : ℤ} (ha₀ : 1 ≤ a₀) {l : List ℕ}
    (hl : ∀ b ∈ l, 1 ≤ b) (hi : i ≤ m) : 0 < rList i m a₀ l :=
  lt_of_lt_of_le zero_lt_one (one_le_rList_of_one_le i m ha₀ hl hi)

/-- Invariance of `cfVecList` under trailing collapse `[c, 1] ↔ [c + 1]`. -/
theorem cfVecList_append_collapse (m : ℕ) (a₀ : ℤ) (l : List ℕ) (c : ℕ) :
    cfVecList m a₀ (l ++ [c, 1]) = cfVecList m a₀ (l ++ [c + 1]) := by
  have hcol : ∀ k : Fin (m + 1),
      (lambdaMatrix m a₀ * prodLambdaMatrix m (l ++ [c, 1])) k 0 =
        (lambdaMatrix m a₀ * prodLambdaMatrix m (l ++ [c + 1])) k 0 := by
    intro k
    have hmat : prodLambdaMatrix m [c, 1] = lambdaMatrix m (c : ℤ) * lambdaMatrix m 1 := by
      simp [prodLambdaMatrix_cons]
    have hmat2 : prodLambdaMatrix m [c + 1] = lambdaMatrix m (c + 1 : ℤ) := by
      simp [prodLambdaMatrix_cons]
    rw [prodLambdaMatrix_append, prodLambdaMatrix_append, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hmat, hmat2, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have h1 := lambdaMatrix_sub_one_mul_lambdaMatrix_one_col_zero m (c + 1 : ℤ) j
    simpa [add_sub_cancel_right] using h1
  ext k
  simp only [cfVecList_def, cfMatrixList_def, Matrix.map_apply, Int.coe_castRingHom]
  rw [hcol k, hcol (Fin.last m)]

/-- Invariance of `cfVecList` under `[a₀, 1] ↔ [a₀ + 1]`. -/
theorem cfVecList_singleton_one (m : ℕ) (a₀ : ℤ) :
    cfVecList m a₀ [1] = cfVecList m (a₀ + 1) [] := by
  have hcol : ∀ k : Fin (m + 1),
      (lambdaMatrix m a₀ * prodLambdaMatrix m [1]) k 0 =
        (lambdaMatrix m (a₀ + 1) * prodLambdaMatrix m []) k 0 := by
    intro k
    simp only [prodLambdaMatrix_cons, prodLambdaMatrix_nil, Matrix.mul_one]
    have h1 := lambdaMatrix_sub_one_mul_lambdaMatrix_one_col_zero m (a₀ + 1) k
    simpa [add_sub_cancel_right] using h1
  ext k
  simp only [cfVecList_def, cfMatrixList_def, Matrix.map_apply, Int.coe_castRingHom]
  rw [hcol k, hcol (Fin.last m)]

theorem rList_append_collapse (i m : ℕ) (a₀ : ℤ) (l : List ℕ) (c : ℕ) :
    rList i m a₀ (l ++ [c, 1]) = rList i m a₀ (l ++ [c + 1]) := by
  by_cases hi : i ≤ m
  · simp [rList_def, hi, cfVecList_append_collapse]
  · simp [rList_def, hi]

theorem rList_singleton_one (i m : ℕ) (a₀ : ℤ) :
    rList i m a₀ [1] = rList i m (a₀ + 1) [] := by
  by_cases hi : i ≤ m
  · simp [rList_def, hi, cfVecList_singleton_one]
  · simp [rList_def, hi]

end FiniteMatrixProducts

/-! ### Convergence of $r_{i,m}(x_n)$ for Infinite Continued Fractions -/

section Convergence

private lemma weighted_convex_step {m : ℕ} {ρ w : Fin (m + 1) → ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_pos : 0 < ∑ k, w k)
    (hdom : 1 / ((m : ℝ) + 1) ≤ w 0 / ∑ k, w k)
    (lo hi : ℝ) (hlo : ∀ k, lo ≤ ρ k) (hhi : ∀ k, ρ k ≤ hi) :
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    let val : ℝ := (∑ k, w k * ρ k) / ∑ k, w k
    lo + δ * (ρ 0 - lo) ≤ val ∧ val ≤ hi - δ * (hi - ρ 0) := by
  intro δ val
  let lam := w 0 / ∑ k, w k
  have hsum_split : ∑ k, w k = w 0 + ∑ k ∈ Finset.univ.erase 0, w k :=
    (Finset.add_sum_erase Finset.univ w (Finset.mem_univ 0)).symm
  have hnum_split : ∑ k, w k * ρ k = w 0 * ρ 0 + ∑ k ∈ Finset.univ.erase 0, w k * ρ k :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ w k * ρ k) (Finset.mem_univ 0)).symm
  have hrem_sum : ∑ k ∈ Finset.univ.erase 0, w k = (∑ k, w k) - w 0 := by linarith
  have hupper_rem : ∑ k ∈ Finset.univ.erase 0, w k * ρ k ≤
      (∑ k ∈ Finset.univ.erase 0, w k) * hi := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hhi k) (hw_nonneg k)
  have hlower_rem : (∑ k ∈ Finset.univ.erase 0, w k) * lo ≤
      ∑ k ∈ Finset.univ.erase 0, w k * ρ k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlo k) (hw_nonneg k)
  have hlam_mul : lam * (∑ k, w k) = w 0 := div_mul_cancel₀ _ hw_pos.ne'
  have hval_le : val ≤ hi - lam * (hi - ρ 0) := by
    rw [show val = (∑ k, w k * ρ k) / ∑ k, w k from rfl, div_le_iff₀ hw_pos]
    have h_rhs : (hi - lam * (hi - ρ 0)) * ∑ k, w k =
        w 0 * ρ 0 + (∑ k ∈ Finset.univ.erase 0, w k) * hi := by
      rw [hrem_sum]
      calc (hi - lam * (hi - ρ 0)) * ∑ k, w k
          = hi * ∑ k, w k - (lam * ∑ k, w k) * (hi - ρ 0) := by ring
        _ = w 0 * ρ 0 + (∑ k, w k - w 0) * hi := by rw [hlam_mul]; ring
    linarith [hnum_split, hupper_rem, h_rhs]
  have hval_ge : lo + lam * (ρ 0 - lo) ≤ val := by
    rw [show val = (∑ k, w k * ρ k) / ∑ k, w k from rfl, le_div_iff₀ hw_pos]
    have h_lhs : (lo + lam * (ρ 0 - lo)) * ∑ k, w k =
        w 0 * ρ 0 + (∑ k ∈ Finset.univ.erase 0, w k) * lo := by
      rw [hrem_sum]
      calc (lo + lam * (ρ 0 - lo)) * ∑ k, w k
          = lo * ∑ k, w k + (lam * ∑ k, w k) * (ρ 0 - lo) := by ring
        _ = w 0 * ρ 0 + (∑ k, w k - w 0) * lo := by rw [hlam_mul]; ring
    linarith [hnum_split, hlower_rem, h_lhs]
  have hρ0_lo : 0 ≤ ρ 0 - lo := sub_nonneg.mpr (hlo 0)
  have hhi_ρ0 : 0 ≤ hi - ρ 0 := sub_nonneg.mpr (hhi 0)
  constructor
  · exact le_trans (by gcongr) hval_ge
  · exact le_trans hval_le (by gcongr)

private lemma cfMatrixList_last_row_mono (m : ℕ) (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ k, 1 ≤ k → 1 ≤ a k) :
    ∀ n : ℕ, 1 ≤ n →
      let M := cfMatrixList m a₀ ((List.range n).map fun k ↦ a (k + 1))
      (∀ j : Fin (m + 1), 1 ≤ M (Fin.last m) j) ∧
      (∀ j₁ j₂ : Fin (m + 1), j₁ ≤ j₂ → M (Fin.last m) j₂ ≤ M (Fin.last m) j₁) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have hl : ((List.range 1).map fun k ↦ a (k + 1)) = [a 1] := by simp
    simp only [hl, cfMatrixList_def, prodLambdaMatrix_cons, prodLambdaMatrix_nil, Matrix.mul_one,
      Matrix.map_apply, Int.coe_castRingHom]
    have hrow : ∀ j : Fin (m + 1),
        (lambdaMatrix m a₀ * lambdaMatrix m (a 1 : ℤ)) (Fin.last m) j =
          lambdaMatrix m (a 1 : ℤ) 0 j := by
      intro j
      rw [Matrix.mul_apply]
      have hs : (∑ x : Fin (m + 1),
          lambdaMatrix m a₀ (Fin.last m) x * lambdaMatrix m (a 1 : ℤ) x j) =
          ∑ x : Fin (m + 1), if x = 0 then lambdaMatrix m (a 1 : ℤ) 0 j else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [lambdaMatrix_last_row]
        split_ifs with hx
        · subst hx; simp
        · simp
      rw [hs, Finset.sum_ite_eq']
      simp
    constructor
    · intro j
      rw [hrow j, lambdaMatrix_apply, Fin.val_zero, zero_add]
      have hjlt := j.isLt
      split_ifs with h
      · simp only [int_multichoose_natCast]
        exact_mod_cast nat_multichoose_pos (ha 1 le_rfl) (m - j.val)
      · omega
    · intro j₁ j₂ hj
      rw [hrow j₁, hrow j₂, lambdaMatrix_apply, lambdaMatrix_apply, Fin.val_zero, zero_add]
      have hj1 := j₁.isLt
      have hj2 := j₂.isLt
      split_ifs with h1 h2 h2
      · simp only [int_multichoose_natCast]
        exact_mod_cast nat_multichoose_mono_right (ha 1 le_rfl)
          (by rw [Fin.le_iff_val_le_val] at hj; omega)
      · omega
      · omega
      · exact le_rfl
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    let l₁ := (List.range (k + 1)).map fun j ↦ a (j + 1)
    let M₁ := cfMatrixList m a₀ l₁
    have hl2 : (List.range (k + 1 + 1)).map (fun j ↦ a (j + 1)) = l₁ ++ [a (k + 2)] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hM2 : cfMatrixList m a₀ (l₁ ++ [a (k + 2)]) =
        M₁ * (lambdaMatrix m (a (k + 2) : ℤ)).map (Int.castRingHom ℝ) := by
      simp only [M₁, cfMatrixList_def, prodLambdaMatrix_append, prodLambdaMatrix_cons,
        prodLambdaMatrix_nil, Matrix.mul_one, ← Matrix.mul_assoc]
      exact Matrix.map_mul
    rw [hl2, hM2]
    have ha2 : 1 ≤ a (k + 2) := ha (k + 2) (by omega)
    constructor
    · intro j
      rw [Matrix.mul_apply]
      have h0 : 1 ≤ M₁ (Fin.last m) 0 *
          ((lambdaMatrix m (a (k + 2) : ℤ)).map (Int.castRingHom ℝ)) 0 j := by
        have h1 : 1 ≤ M₁ (Fin.last m) 0 := ih1 0
        have h2 : (1 : ℝ) ≤
            ((lambdaMatrix m (a (k + 2) : ℤ)).map (Int.castRingHom ℝ)) 0 j := by
          simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply,
            Fin.val_zero, zero_add]
          have hjlt := j.isLt
          split_ifs with h
          · rw [int_multichoose_natCast]
            exact_mod_cast nat_multichoose_pos ha2 (m - j.val)
          · omega
        exact one_le_mul_of_one_le_of_one_le h1 h2
      have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin (m + 1))),
          0 ≤ M₁ (Fin.last m) x *
            ((lambdaMatrix m (a (k + 2) : ℤ)).map (Int.castRingHom ℝ)) x j := fun x _ ↦ by
        refine mul_nonneg (le_trans zero_le_one (ih1 x)) ?_
        simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply]
        split_ifs <;> simp
      exact le_trans h0 (Finset.single_le_sum hnonneg (Finset.mem_univ (0 : Fin (m + 1))))
    · intro j₁ j₂ hj
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (ih1 x))
      simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply]
      rw [Fin.le_iff_val_le_val] at hj
      split_ifs with h1 h2 h2
      · simp only [int_multichoose_natCast]
        exact_mod_cast nat_multichoose_mono_right ha2 (by omega)
      · omega
      · simp only [int_multichoose_natCast, Int.cast_zero]
        exact Nat.cast_nonneg _
      · exact le_rfl

/-- **Convergence of higher continued fractions (Musiker–Ovenhouse–Schiffler–Zhang)**:
for any `m : ℕ`, integer head `a₀ : ℤ`, and infinite sequence of positive digits `a : ℕ → ℕ`
with `∀ k ≥ 1, 1 ≤ a k`, the convergent ratios `rList i m a₀ ((List.range n).map (a ∘ (· + 1)))`
converge as `n → ∞` (in fact, exponentially fast with rate `m / (m + 1)`). -/
theorem tendsto_rList_of_pos_digits (i m : ℕ) (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ k, 1 ≤ k → 1 ≤ a k) :
    ∃ L : ℝ, Tendsto
      (fun n ↦ rList i m a₀ ((List.range n).map fun k ↦ a (k + 1))) atTop (𝓝 L) := by
  by_cases hi : i ≤ m
  · let row : Fin (m + 1) := ⟨m - i, by omega⟩
    let M : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun n ↦ cfMatrixList m a₀ ((List.range n).map fun k ↦ a (k + 1))
    let ρ : ℕ → Fin (m + 1) → ℝ := fun n j ↦ M n row j / M n (Fin.last m) j
    let lo : ℕ → ℝ := fun n ↦ Finset.univ.inf' Finset.univ_nonempty (ρ n)
    let hiB : ℕ → ℝ := fun n ↦ Finset.univ.sup' Finset.univ_nonempty (ρ n)
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hstep : ∀ n : ℕ, 1 ≤ n →
        lo n ≤ lo (n + 1) ∧ hiB (n + 1) ≤ hiB n ∧
        hiB (n + 1) - lo (n + 1) ≤ (1 - δ) * (hiB n - lo n) := by
      intro n hn
      obtain ⟨hq_pos, hq_mono⟩ := cfMatrixList_last_row_mono m a₀ ha n hn
      have han : 1 ≤ a (n + 1) := ha (n + 1) (by omega)
      have hl_succ : (List.range (n + 1)).map (fun k ↦ a (k + 1)) =
          (List.range n).map (fun k ↦ a (k + 1)) ++ [a (n + 1)] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      have hM_succ : M (n + 1) =
          M n * (lambdaMatrix m (a (n + 1) : ℤ)).map (Int.castRingHom ℝ) := by
        simp only [M, hl_succ, cfMatrixList_def, prodLambdaMatrix_append, prodLambdaMatrix_cons,
          prodLambdaMatrix_nil, Matrix.mul_one, ← Matrix.mul_assoc]
        exact Matrix.map_mul
      have hbounds : ∀ j : Fin (m + 1),
          lo n + δ * (ρ n 0 - lo n) ≤ ρ (n + 1) j ∧
            ρ (n + 1) j ≤ hiB n - δ * (hiB n - ρ n 0) := by
        intro j
        let w : Fin (m + 1) → ℝ := fun k ↦
          M n (Fin.last m) k *
            ((lambdaMatrix m (a (n + 1) : ℤ)).map (Int.castRingHom ℝ)) k j
        have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by
          refine mul_nonneg (le_trans zero_le_one (hq_pos k)) ?_
          simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply]
          split_ifs <;> simp
        have hq_succ : M (n + 1) (Fin.last m) j = ∑ k, w k := by
          rw [hM_succ, Matrix.mul_apply]
        have hp_succ : M (n + 1) row j = ∑ k, w k * ρ n k := by
          rw [hM_succ, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hqk : M n (Fin.last m) k ≠ 0 := (lt_of_lt_of_le zero_lt_one (hq_pos k)).ne'
          change M n row k * ((lambdaMatrix m (a (n + 1) : ℤ)).map (Int.castRingHom ℝ)) k j =
            M n (Fin.last m) k *
              ((lambdaMatrix m (a (n + 1) : ℤ)).map (Int.castRingHom ℝ)) k j *
              (M n row k / M n (Fin.last m) k)
          field_simp [hqk]
        have hw_pos : 0 < ∑ k, w k := by
          rw [← hq_succ]
          exact lt_of_lt_of_le zero_lt_one
            ((cfMatrixList_last_row_mono m a₀ ha (n + 1) (by omega)).1 j)
        have hdom : δ ≤ w 0 / ∑ k, w k := by
          rw [le_div_iff₀ hw_pos]
          have hw0 : w 0 = M n (Fin.last m) 0 *
              (Nat.multichoose (a (n + 1)) (m - j.val) : ℝ) := by
            dsimp [w]
            have hjlt := j.isLt
            simp only [zero_add, show j.val ≤ m by omega, ite_true, int_multichoose_natCast,
              Int.cast_natCast]
          have hsum_le : ∑ k, w k ≤ M n (Fin.last m) 0 *
              (Nat.multichoose (a (n + 1) + 1) (m - j.val) : ℝ) := by
            calc ∑ k, w k
                ≤ ∑ k : Fin (m + 1), M n (Fin.last m) 0 *
                    ((lambdaMatrix m (a (n + 1) : ℤ)).map (Int.castRingHom ℝ)) k j := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  refine mul_le_mul_of_nonneg_right (hq_mono 0 k (Fin.zero_le k)) ?_
                  simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply]
                  split_ifs <;> simp
              _ = M n (Fin.last m) 0 *
                    ∑ k : Fin (m + 1),
                      ((lambdaMatrix m (a (n + 1) : ℤ)).map (Int.castRingHom ℝ)) k j := by
                  rw [Finset.mul_sum]
              _ = M n (Fin.last m) 0 * (Nat.multichoose (a (n + 1) + 1) (m - j.val) : ℝ) := by
                  congr 1
                  have hsum_int :
                      (∑ k : Fin (m + 1),
                        if k.val + j.val ≤ m then
                          Int.multichoose (a (n + 1) : ℤ) (m - (k.val + j.val))
                        else 0) =
                      ∑ r ∈ Finset.range (m - j.val + 1), Int.multichoose (a (n + 1) : ℤ) r := by
                    rw [← Finset.sum_filter]
                    refine Finset.sum_bij (fun k _ ↦ m - (k.val + j.val)) ?_ ?_ ?_ ?_
                    · intro k hk
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                      simp only [Finset.mem_range]; omega
                    · intro k₁ hk₁ k₂ hk₂ heq
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
                      ext; omega
                    · intro r hr
                      simp only [Finset.mem_range] at hr
                      refine ⟨⟨m - j.val - r, by omega⟩, ?_, ?_⟩
                      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                      · simp; omega
                    · intro k _; rfl
                  have hcast :
                      (∑ k : Fin (m + 1),
                        ((lambdaMatrix m (a (n + 1) : ℤ)).map (Int.castRingHom ℝ)) k j) =
                      ((∑ k : Fin (m + 1),
                        if k.val + j.val ≤ m then
                          Int.multichoose (a (n + 1) : ℤ) (m - (k.val + j.val))
                        else 0 : ℤ) : ℝ) := by
                    simp [lambdaMatrix_apply]
                  rw [hcast, hsum_int, sum_range_int_multichoose,
                    show ((a (n + 1) : ℤ) + 1) = ((a (n + 1) + 1 : ℕ) : ℤ) by omega,
                    int_multichoose_natCast, Int.cast_natCast]
          have hmul_nat : Nat.multichoose (a (n + 1) + 1) (m - j.val) ≤
              (m + 1) * Nat.multichoose (a (n + 1)) (m - j.val) := by
            have hid := nat_mul_multichoose_add_one (a (n + 1)) (m - j.val)
            have hle1 : (a (n + 1) + (m - j.val)) * Nat.multichoose (a (n + 1)) (m - j.val) ≤
                a (n + 1) * ((m + 1) * Nat.multichoose (a (n + 1)) (m - j.val)) := by
              rw [← mul_assoc]
              refine Nat.mul_le_mul_right _ ?_
              have hm1 : m - j.val ≤ m := Nat.sub_le m j.val
              nlinarith
            rw [← hid] at hle1
            exact Nat.le_of_mul_le_mul_left hle1 han
          have hmul_real : (Nat.multichoose (a (n + 1) + 1) (m - j.val) : ℝ) ≤
              ((m : ℝ) + 1) * (Nat.multichoose (a (n + 1)) (m - j.val) : ℝ) := by
            exact_mod_cast hmul_nat
          have hq0_nonneg : 0 ≤ M n (Fin.last m) 0 := le_trans zero_le_one (hq_pos 0)
          calc δ * ∑ k, w k
              ≤ δ * (M n (Fin.last m) 0 * (Nat.multichoose (a (n + 1) + 1) (m - j.val) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_le hδ_pos.le
            _ ≤ δ * (M n (Fin.last m) 0 *
                  (((m : ℝ) + 1) * (Nat.multichoose (a (n + 1)) (m - j.val) : ℝ))) := by
                gcongr
            _ = w 0 := by
                rw [hw0]; simp only [δ]; field_simp
        rw [show ρ (n + 1) j = (∑ k, w k * ρ n k) / ∑ k, w k by rw [← hp_succ, ← hq_succ]]
        exact weighted_convex_step hw_nonneg hw_pos hdom (lo n) (hiB n)
          (fun k ↦ Finset.inf'_le (ρ n) (Finset.mem_univ k))
          (fun k ↦ Finset.le_sup' (ρ n) (Finset.mem_univ k))
      have hlo_ρ : lo n ≤ ρ n 0 := Finset.inf'_le (ρ n) (Finset.mem_univ 0)
      have hρ_hi : ρ n 0 ≤ hiB n := Finset.le_sup' (ρ n) (Finset.mem_univ 0)
      have h1 : lo n ≤ lo (n + 1) := by
        refine Finset.le_inf' _ _ fun j _ ↦ ?_
        exact le_trans (by linarith [mul_nonneg hδ_pos.le (sub_nonneg.mpr hlo_ρ)]) (hbounds j).1
      have h2 : hiB (n + 1) ≤ hiB n := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        exact le_trans (hbounds j).2 (by linarith [mul_nonneg hδ_pos.le (sub_nonneg.mpr hρ_hi)])
      have h3 : hiB (n + 1) - lo (n + 1) ≤ (1 - δ) * (hiB n - lo n) := by
        rw [sub_le_iff_le_add]
        refine Finset.sup'_le _ _ fun j₁ _ ↦ ?_
        have hj2 : lo (n + 1) ≥ lo n + δ * (ρ n 0 - lo n) :=
          Finset.le_inf' _ _ fun j _ ↦ (hbounds j).1
        have hj1 : ρ (n + 1) j₁ ≤ hiB n - δ * (hiB n - ρ n 0) := (hbounds j₁).2
        linarith
      exact ⟨h1, h2, h3⟩
    have hlo_mono : ∀ ⦃j k⦄, 1 ≤ j → j ≤ k → lo j ≤ lo k := by
      intro j k hj hjk
      induction hjk with
      | refl => exact le_rfl
      | step hle ih => exact le_trans ih (hstep _ (le_trans hj hle)).1
    have hhi_anti : ∀ ⦃j k⦄, 1 ≤ j → j ≤ k → hiB k ≤ hiB j := by
      intro j k hj hjk
      induction hjk with
      | refl => exact le_rfl
      | step hle ih => exact le_trans (hstep _ (le_trans hj hle)).2.1 ih
    have hgap : ∀ k : ℕ, hiB (k + 1) - lo (k + 1) ≤ (1 - δ) ^ k * (hiB 1 - lo 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstepk := (hstep (k + 1) (by omega)).2.2
        have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
        calc hiB (k + 2) - lo (k + 2)
            ≤ (1 - δ) * (hiB (k + 1) - lo (k + 1)) := hstepk
          _ ≤ (1 - δ) * ((1 - δ) ^ k * (hiB 1 - lo 1)) := mul_le_mul_of_nonneg_left ih h1δ
          _ = (1 - δ) ^ (k + 1) * (hiB 1 - lo 1) := by rw [pow_succ', mul_assoc]
    have htend : Tendsto (fun k ↦ (1 - δ) ^ k * (hiB 1 - lo 1)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (1 - δ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ_le) (by linarith)
      simpa using hpow.mul_const (hiB 1 - lo 1)
    have hcauchy : CauchySeq (fun n ↦ rList i m a₀ ((List.range n).map fun k ↦ a (k + 1))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine ⟨K + 1, fun n hn k hk ↦ ?_⟩
      have hgapK : |hiB (K + 1) - lo (K + 1)| < ε := by
        have hle0 : 0 ≤ hiB (K + 1) - lo (K + 1) :=
          sub_nonneg.mpr (le_trans (Finset.inf'_le _ (Finset.mem_univ 0))
            (Finset.le_sup' _ (Finset.mem_univ 0)))
        have hK_lt : |(1 - δ) ^ K * (hiB 1 - lo 1)| < ε := by simpa [Real.dist_eq] using hK K le_rfl
        have hnn : 0 ≤ (1 - δ) ^ K * (hiB 1 - lo 1) := by
          have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
          have h1gap : 0 ≤ hiB 1 - lo 1 :=
            sub_nonneg.mpr (le_trans (Finset.inf'_le _ (Finset.mem_univ 0))
              (Finset.le_sup' _ (Finset.mem_univ 0)))
          positivity
        rw [abs_of_nonneg hle0]
        rw [abs_of_nonneg hnn] at hK_lt
        exact lt_of_le_of_lt (hgap K) hK_lt
      have hrn : rList i m a₀ ((List.range n).map fun k ↦ a (k + 1)) = ρ n 0 := by
        simp [rList_def, hi, cfVecList_def, M, ρ, row]
      have hrk : rList i m a₀ ((List.range k).map fun j ↦ a (j + 1)) = ρ k 0 := by
        simp [rList_def, hi, cfVecList_def, M, ρ, row]
      have hn_mem : lo (K + 1) ≤ ρ n 0 ∧ ρ n 0 ≤ hiB (K + 1) :=
        ⟨le_trans (hlo_mono (by omega) hn) (Finset.inf'_le _ (Finset.mem_univ 0)),
         le_trans (Finset.le_sup' _ (Finset.mem_univ 0)) (hhi_anti (by omega) hn)⟩
      have hk_mem : lo (K + 1) ≤ ρ k 0 ∧ ρ k 0 ≤ hiB (K + 1) :=
        ⟨le_trans (hlo_mono (by omega) hk) (Finset.inf'_le _ (Finset.mem_univ 0)),
         le_trans (Finset.le_sup' _ (Finset.mem_univ 0)) (hhi_anti (by omega) hk)⟩
      rw [hrn, hrk, Real.dist_eq, abs_lt]
      have hle0 : 0 ≤ hiB (K + 1) - lo (K + 1) := sub_nonneg.mpr (by linarith [hn_mem.1, hn_mem.2])
      rw [abs_of_nonneg hle0] at hgapK
      constructor <;> linarith [hn_mem.1, hn_mem.2, hk_mem.1, hk_mem.2]
    exact cauchySeq_tendsto_of_complete hcauchy
  · refine ⟨0, tendsto_const_nhds.congr fun n ↦ by simp [rList_def, hi]⟩

end Convergence

end Papers.arxiv_2401_12859
