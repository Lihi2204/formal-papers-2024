module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09847.Preliminaries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bitmask Pattern Encoding, Decoding, and Finite Pattern Finsets

This module formalizes injective base-$2^{mn}$ pattern codes (`rowMask`, `patternCode`), their
explicit decoder (`decodePattern` with left-inverse proof `decodePattern_patternCode`), and the
computable `Finset` representation `finitePatternsFinset` of subpatterns in a finite binary
matrix, supporting kernel-verified pattern enumerations in `arxiv-2409.09847`.

## Main declarations

- `Papers.arxiv_2409_09847.rowMask`, `Papers.arxiv_2409_09847.rowMask_lt_two_pow`,
  `Papers.arxiv_2409_09847.rowMask_injective`, `Papers.arxiv_2409_09847.rowMask_four`.
- `Papers.arxiv_2409_09847.patternCode`, `Papers.arxiv_2409_09847.patternCode_lt_two_pow`,
  `Papers.arxiv_2409_09847.patternCode_injective`, `Papers.arxiv_2409_09847.patternCode_four`.
- `Papers.arxiv_2409_09847.decodePattern`,
  `Papers.arxiv_2409_09847.decodePattern_patternCode`.
- `Papers.arxiv_2409_09847.finitePatternsFinset`,
  `Papers.arxiv_2409_09847.coe_finitePatternsFinset`.

## Source correspondence

- `squiral.tex`:
  - Kernel encoding and finite-set bridge supporting `\label{ex:patterncount}` and
    `\label{ex:disjointPij}` in Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-- Row bitmask of an $m \times n$ binary matrix. -/
def rowMask {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) : ℕ :=
  (List.finRange n).foldl (fun acc j ↦ 2 * acc + (A i j).1) 0

/-- Definitional unfolding of `rowMask`. -/
theorem rowMask_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) :
    rowMask A i = (List.finRange n).foldl (fun acc j ↦ 2 * acc + (A i j).1) 0 :=
  (rfl)

private theorem foldl_bit_inj :
    ∀ {k : ℕ} (f g : Fin k → Fin 2) (a₁ a₂ : ℕ),
      (List.finRange k).foldl (fun acc j ↦ 2 * acc + (f j).1) a₁ =
        (List.finRange k).foldl (fun acc j ↦ 2 * acc + (g j).1) a₂ →
      a₁ = a₂ ∧ ∀ j, f j = g j
  | 0, f, g, a₁, a₂, h => ⟨h, fun j ↦ j.elim0⟩
  | k + 1, f, g, a₁, a₂, h => by
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map] at h
    obtain ⟨h0, hrest⟩ := foldl_bit_inj (fun j ↦ f j.succ) (fun j ↦ g j.succ)
      (2 * a₁ + (f 0).1) (2 * a₂ + (g 0).1) h
    have hf0 := (f 0).2
    have hg0 := (g 0).2
    have ha : a₁ = a₂ := by omega
    have hfg0 : f 0 = g 0 := Fin.ext (by omega)
    refine ⟨ha, fun j ↦ ?_⟩
    cases j using Fin.cases with
    | zero => exact hfg0
    | succ j => exact hrest j

/-- Two matrices with identical row masks are entrywise equal. -/
theorem rowMask_injective {m n : ℕ} {A B : Matrix (Fin m) (Fin n) (Fin 2)}
    (h : ∀ i, rowMask A i = rowMask B i) : A = B := by
  refine Matrix.ext fun i j ↦ ?_
  exact (foldl_bit_inj (A i) (B i) 0 0 (h i)).2 j

/-- Bitmask encoding an $m \times n$ binary matrix into a single natural number below $2^{m n}$. -/
def patternCode {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) : ℕ :=
  (List.finRange m).foldl (fun acc i ↦ acc * 2 ^ n + rowMask A i) 0

/-- Definitional unfolding of `patternCode`. -/
theorem patternCode_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    patternCode A = (List.finRange m).foldl (fun acc i ↦ acc * 2 ^ n + rowMask A i) 0 :=
  (rfl)

/-- Every row mask of an $m \times n$ binary matrix is strictly below $2^n$. -/
theorem rowMask_lt_two_pow {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) :
    rowMask A i < 2 ^ n := by
  rw [rowMask_def]
  suffices ∀ (k : ℕ) (f : Fin k → Fin 2) (a : ℕ),
      (List.finRange k).foldl (fun acc j ↦ 2 * acc + (f j).1) a < (a + 1) * 2 ^ k by
    simpa using this n (A i) 0
  intro k
  induction k with
  | zero => intro _ a; simp
  | succ k ih =>
    intro f a
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map]
    have hstep := ih (fun j ↦ f j.succ) (2 * a + (f 0).1)
    have hf0 := (f 0).2
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hle : (2 * a + (f 0).1 + 1) * 2 ^ k ≤ (a + 1) * 2 ^ (k + 1) := by
      rw [hpow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact lt_of_lt_of_le hstep hle

/-- Every pattern code of an $m \times n$ binary matrix is strictly below $2^{m n}$. -/
theorem patternCode_lt_two_pow {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    patternCode A < 2 ^ (m * n) := by
  rw [patternCode_def]
  suffices ∀ (k : ℕ) (f : Fin k → ℕ) (hf : ∀ i, f i < 2 ^ n) (a : ℕ),
      (List.finRange k).foldl (fun acc i ↦ acc * 2 ^ n + f i) a < (a + 1) * 2 ^ (k * n) by
    simpa using this m (rowMask A) (rowMask_lt_two_pow A) 0
  intro k
  induction k with
  | zero => intro _ _ a; simp
  | succ k ih =>
    intro f hf a
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map]
    have hstep := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (a * 2 ^ n + f 0)
    have hpow : 2 ^ ((k + 1) * n) = 2 ^ n * 2 ^ (k * n) := by
      rw [Nat.succ_mul, add_comm, pow_add]
    have hf0 : f 0 < 2 ^ n := hf 0
    have hle1 : a * 2 ^ n + f 0 + 1 ≤ (a + 1) * 2 ^ n := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hle : (a * 2 ^ n + f 0 + 1) * 2 ^ (k * n) ≤ (a + 1) * 2 ^ ((k + 1) * n) := by
      rw [hpow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hle1
    exact lt_of_lt_of_le hstep hle

private theorem foldl_row_inj :
    ∀ {k n : ℕ} (f g : Fin k → ℕ),
      (∀ i, f i < 2 ^ n) → (∀ i, g i < 2 ^ n) →
      ∀ (a₁ a₂ : ℕ),
      (List.finRange k).foldl (fun acc i ↦ acc * 2 ^ n + f i) a₁ =
        (List.finRange k).foldl (fun acc i ↦ acc * 2 ^ n + g i) a₂ →
      a₁ = a₂ ∧ ∀ i, f i = g i
  | 0, _, _, _, _, _, a₁, a₂, h => ⟨h, fun i ↦ i.elim0⟩
  | k + 1, n, f, g, hf, hg, a₁, a₂, h => by
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map] at h
    obtain ⟨h0, hrest⟩ := foldl_row_inj (fun i ↦ f i.succ) (fun i ↦ g i.succ)
      (fun i ↦ hf i.succ) (fun i ↦ hg i.succ) (a₁ * 2 ^ n + f 0) (a₂ * 2 ^ n + g 0) h
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
    have hdiv₁ : (a₁ * 2 ^ n + f 0) / 2 ^ n = a₁ := by
      rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (hf 0), zero_add]
    have hdiv₂ : (a₂ * 2 ^ n + g 0) / 2 ^ n = a₂ := by
      rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (hg 0), zero_add]
    have ha : a₁ = a₂ := by rw [← hdiv₁, h0, hdiv₂]
    subst ha
    have hfg0 : f 0 = g 0 := by omega
    refine ⟨rfl, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact hfg0
    | succ i => exact hrest i

/-- Injectivity of `patternCode`: two $m \times n$ binary matrices are equal iff their codes
coincide. -/
theorem patternCode_injective {m n : ℕ} :
    Function.Injective (patternCode : Matrix (Fin m) (Fin n) (Fin 2) → ℕ) := by
  intro A B h
  exact rowMask_injective
    ((foldl_row_inj (rowMask A) (rowMask B) (rowMask_lt_two_pow A) (rowMask_lt_two_pow B)
      0 0 h).2)

/-- Explicit $4$-column Horner expansion of `rowMask`. -/
theorem rowMask_four (A : Matrix (Fin 4) (Fin 4) (Fin 2)) (u : Fin 4) :
    rowMask A u = (((A u 0).1 * 2 + (A u 1).1) * 2 + (A u 2).1) * 2 + (A u 3).1 := by
  simp only [rowMask_def, List.finRange_succ, List.finRange_zero, List.foldl_cons, List.foldl_nil,
    List.foldl_map]
  change 2 * (2 * (2 * (2 * 0 + (A u 0).1) + (A u 1).1) + (A u 2).1) + (A u 3).1 = _
  ring

/-- Explicit $4 \times 4$ base-$16$ Horner expansion of `patternCode`. -/
theorem patternCode_four (A : Matrix (Fin 4) (Fin 4) (Fin 2)) :
    patternCode A =
      ((rowMask A 0 * 16 + rowMask A 1) * 16 + rowMask A 2) * 16 + rowMask A 3 := by
  simp only [patternCode_def, List.finRange_succ, List.finRange_zero, List.foldl_cons,
    List.foldl_nil, List.foldl_map]
  change (((0 * 2 ^ 4 + rowMask A 0) * 2 ^ 4 + rowMask A 1) * 2 ^ 4 + rowMask A 2) * 2 ^ 4 +
      rowMask A 3 = _
  norm_num

/-- Decode an $m \times n$ binary matrix from its `patternCode` $c$. -/
def decodePattern (m n c : ℕ) : Matrix (Fin m) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦
    ⟨((c / 2 ^ ((m - 1 - i.1) * n)) / 2 ^ (n - 1 - j.1)) % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `decodePattern`. -/
theorem decodePattern_def (m n c : ℕ) :
    decodePattern m n c = Matrix.of fun i j ↦
      ⟨((c / 2 ^ ((m - 1 - i.1) * n)) / 2 ^ (n - 1 - j.1)) % 2, Nat.mod_lt _ (by decide)⟩ :=
  (rfl)

/-- Entrywise evaluation of `decodePattern`. -/
@[simp, grind =]
theorem decodePattern_apply (m n c : ℕ) (i : Fin m) (j : Fin n) :
    decodePattern m n c i j =
      ⟨((c / 2 ^ ((m - 1 - i.1) * n)) / 2 ^ (n - 1 - j.1)) % 2, Nat.mod_lt _ (by decide)⟩ :=
  (rfl)

private theorem foldl_bit_div_pow {r : ℕ} (g : Fin r → Fin 2) (b : ℕ) :
    (List.finRange r).foldl (fun acc t ↦ 2 * acc + (g t).1) b / 2 ^ r = b := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map]
    have hp : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    rw [hp, ← Nat.div_div_eq_div_mul, ih (fun t ↦ g t.succ) (2 * b + (g 0).1)]
    have hg0 := (g 0).2
    omega

private theorem foldl_bit_div {k : ℕ} (f : Fin k → Fin 2) (a : ℕ) (j : Fin k) :
    ((List.finRange k).foldl (fun acc t ↦ 2 * acc + (f t).1) a / 2 ^ (k - 1 - j.1)) % 2 =
      (f j).1 := by
  induction k generalizing a with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, tsub_zero, Nat.add_sub_cancel]
      rw [foldl_bit_div_pow (fun t ↦ f t.succ) (2 * a + (f 0).1)]
      have hf0 := (f 0).2
      omega
    | succ j =>
      have hsub : k + 1 - 1 - (j : ℕ).succ = k - 1 - j.1 := by omega
      change List.foldl (fun x y ↦ 2 * x + (f y.succ).1) (2 * a + (f 0).1) (List.finRange k) /
          2 ^ (k + 1 - 1 - (j : ℕ).succ) % 2 = (f j.succ).1
      rw [hsub]
      exact ih (fun t ↦ f t.succ) (2 * a + (f 0).1) j

private theorem foldl_row_div_pow {r n : ℕ} (g : Fin r → ℕ) (hg : ∀ t, g t < 2 ^ n) (b : ℕ) :
    (List.finRange r).foldl (fun acc t ↦ acc * 2 ^ n + g t) b / 2 ^ (r * n) = b := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map]
    have hmul : (r + 1) * n = r * n + n := Nat.succ_mul r n
    rw [hmul, pow_add, ← Nat.div_div_eq_div_mul,
      ih (fun t ↦ g t.succ) (fun t ↦ hg t.succ) (b * 2 ^ n + g 0)]
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
    rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (hg 0), zero_add]

private theorem foldl_row_div {m n : ℕ} (f : Fin m → ℕ) (hf : ∀ i, f i < 2 ^ n)
    (a : ℕ) (i : Fin m) :
    ((List.finRange m).foldl (fun acc t ↦ acc * 2 ^ n + f t) a /
      2 ^ ((m - 1 - i.1) * n)) % 2 ^ n = f i := by
  induction m generalizing a with
  | zero => exact i.elim0
  | succ m ih =>
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, tsub_zero, Nat.add_sub_cancel]
      rw [foldl_row_div_pow (fun t ↦ f t.succ) (fun t ↦ hf t.succ) (a * 2 ^ n + f 0)]
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0)]
    | succ i =>
      have hsub : m + 1 - 1 - (i : ℕ).succ = m - 1 - i.1 := by omega
      change List.foldl (fun x y ↦ x * 2 ^ n + f y.succ) (a * 2 ^ n + f 0) (List.finRange m) /
          2 ^ ((m + 1 - 1 - (i : ℕ).succ) * n) % 2 ^ n = f i.succ
      rw [hsub]
      exact ih (fun t ↦ f t.succ) (fun t ↦ hf t.succ) (a * 2 ^ n + f 0) i

/-- `decodePattern m n` is a left inverse to `patternCode`. -/
@[simp]
theorem decodePattern_patternCode {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    decodePattern m n (patternCode A) = A := by
  refine Matrix.ext fun i j ↦ Fin.ext ?_
  simp only [decodePattern_apply]
  have hrow := foldl_row_div (rowMask A) (rowMask_lt_two_pow A) 0 i
  have hbit := foldl_bit_div (A i) 0 j
  change ((patternCode A / 2 ^ ((m - 1 - i.1) * n)) / 2 ^ (n - 1 - j.1)) % 2 = (A i j).1
  rw [← hbit]
  have hQ : (patternCode A / 2 ^ ((m - 1 - i.1) * n)) % 2 ^ n = rowMask A i := by
    rw [patternCode_def]
    exact hrow
  have hj := j.2
  have hsplit : n = (n - 1 - j.1) + (j.1 + 1) := by omega
  have hpow : 2 ^ n = 2 ^ (n - 1 - j.1) * (2 * 2 ^ j.1) := by
    calc 2 ^ n = 2 ^ ((n - 1 - j.1) + (j.1 + 1)) := congrArg (2 ^ ·) hsplit
      _ = 2 ^ (n - 1 - j.1) * (2 * 2 ^ j.1) := by rw [pow_add, pow_succ']
  let P := 2 ^ (n - 1 - j.1)
  let K := 2 ^ j.1
  let Q := patternCode A / 2 ^ ((m - 1 - i.1) * n)
  have hP : 0 < P := Nat.pow_pos (by omega)
  have h2n : 2 ^ n = P * (2 * K) := hpow
  change Q / P % 2 = (List.finRange n).foldl (fun acc t ↦ 2 * acc + (A i t).1) 0 / P % 2
  rw [← rowMask_def A i, ← hQ]
  change Q / P % 2 = (Q % 2 ^ n) / P % 2
  rw [h2n]
  have hdecomp : Q = P * (2 * K) * (Q / (P * (2 * K))) + Q % (P * (2 * K)) :=
    (Nat.div_add_mod Q (P * (2 * K))).symm
  conv_lhs => rw [hdecomp]
  have hassoc : P * (2 * K) * (Q / (P * (2 * K))) = (2 * (K * (Q / (P * (2 * K))))) * P := by
    ring
  rw [hassoc, add_comm, Nat.add_mul_div_right _ _ hP,
    show Q % (P * (2 * K)) / P + 2 * (K * (Q / (P * (2 * K)))) =
      Q % (P * (2 * K)) / P + (K * (Q / (P * (2 * K)))) * 2 from by ring,
    Nat.add_mul_mod_self_right]

/-- Computable `Finset` of all $m \times n$ subpatterns occurring in a finite matrix $S$. -/
def finitePatternsFinset {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (m n : ℕ) :
    Finset (Matrix (Fin m) (Fin n) (Fin 2)) :=
  if h : m ≤ M ∧ n ≤ N then
    (Finset.univ : Finset (Fin (M + 1 - m) × Fin (N + 1 - n))).image fun p ↦
      submatrixAt S p.1.1 p.2.1 m n (by have := p.1.2; omega) (by have := p.2.2; omega)
  else ∅

/-- Definitional unfolding of `finitePatternsFinset`. -/
theorem finitePatternsFinset_def {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (m n : ℕ) :
    finitePatternsFinset S m n =
      if h : m ≤ M ∧ n ≤ N then
        (Finset.univ : Finset (Fin (M + 1 - m) × Fin (N + 1 - n))).image fun p ↦
          submatrixAt S p.1.1 p.2.1 m n (by have := p.1.2; omega) (by have := p.2.2; omega)
      else ∅ :=
  (rfl)

/-- Coercion of `finitePatternsFinset` to `Set` equals `finitePatterns`. -/
@[simp, norm_cast]
theorem coe_finitePatternsFinset {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) (m n : ℕ) :
    (finitePatternsFinset S m n : Set (Matrix (Fin m) (Fin n) (Fin 2))) =
      finitePatterns S m n := by
  ext X
  simp only [finitePatternsFinset, mem_finitePatterns]
  split_ifs with h
  · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Prod.exists,
      Fin.exists_iff]
    constructor
    · rintro ⟨r, hr, c, hc, rfl⟩
      exact ⟨r, c, by omega, by omega, rfl⟩
    · rintro ⟨r, c, hr, hc, rfl⟩
      exact ⟨r, by omega, c, by omega, rfl⟩
  · simp only [Finset.coe_empty, Set.mem_empty_iff_false, false_iff, not_exists]
    intro r c hr hc _
    exact h ⟨by omega, by omega⟩

end Papers.arxiv_2409_09847
