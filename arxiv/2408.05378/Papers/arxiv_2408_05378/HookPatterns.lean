module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgis Kemeklis, "Fertility Numbers of
   Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps", arXiv:2408.05378 (v1),
   https://arxiv.org/abs/2408.05378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05378.TraceSymmetry

/-!
# Fertility Numbers of $\mathrm{SC}_{312}$ and $\mathrm{SC}_{132}$ (`arXiv:2408.05378v1`, Section 3)

Formalizes the target permutations, explicit `CRO`-indexed preimage families, execution trace
evaluations, uniqueness claims (`\label{eq1}` and `\label{eq2}`), and fertility theorems for the
consecutive hook patterns $\sigma = 312$ and $\sigma = 132$ in Section 3 (`proofs.tex`) of Jurgis
Kemeklis, *Fertility Numbers of Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps*
(`arXiv:2408.05378v1`).

## Main declarations

- **Target permutations**: `targetPerm312`, `targetPerm132`.
- **`CRO`-indexed preimage families**: `preimage312`, `preimage312_injective`, `preimage132`,
  `preimage132_injective`.
- **Forward evaluation**: `scMap_preimage312`, `croCount_preimage312`, `scMap_preimage132`.
- **Uniqueness per `CRO` value**: `eq1_permInd_le_m`,
  `eq2_strictAnti_prefix`, `eq_preimage312_of_scMap_eq`, `scMap_perm312_eq_targetPerm312_iff`,
  `scMap_perm132_eq_targetPerm132_iff`.
- **Fertility theorems and corollaries**: `theorem4_fertility_perm312`, `fertility_targetPerm132`,
  `isFertilityNumber_perm312`, `isFertilityNumber_perm132`,
  `theorem4_preimage_list_typo_counterexample`.

## Source correspondence

Corresponds to `proofs.tex` in `arXiv:2408.05378v1`:
- `proofs.tex:12-15` (summary chart rows 3–4): `targetPerm312`, `targetPerm132`,
  `theorem4_fertility_perm312`, `fertility_targetPerm132`.
- `proofs.tex:72, 101`: `fertility_targetPerm132`, `isFertilityNumber_perm312`,
  `isFertilityNumber_perm132`.
- `proofs.tex:104-135`: `preimage312`,
  `scMap_preimage312`, `croCount_preimage312`, `eq1_permInd_le_m`, `eq2_strictAnti_prefix`,
  `eq_preimage312_of_scMap_eq`, `theorem4_fertility_perm312`,
  `theorem4_preimage_list_typo_counterexample`.

## Formalization Notes

- **Theorem 3.8 illustrative preimage list (`proofs.tex:132`)**: The final line prints
  `n(n-2)...321(n-1)(n+1)`, which is not a preimage of `12...(n-1)(n+1)n` under $\mathrm{SC}_{312}$
  (at `n = 4`, $\mathrm{SC}_{312}(42135) = 15324 \ne 12354$; the actual `m = n - 2` and
  `m = n - 1` preimages are `n(n-2)...321(n+1)(n-1)` and `n(n-1)...21(n+1)`). Formalized via
  `preimage312`; counterexample witness: `theorem4_preimage_list_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2408_05378

/-! ### 1. Target permutations for $\sigma = 312$ and $\sigma = 132$ -/

/-- Target permutation $\pi = 12\cdots(n-1)(n+1)n \in S_{n+1}$ (`1 ≤ n`), realized on `0`-indexed
`Fin (n + 1)` by swapping `n - 1` and `n`. -/
def targetPerm312 (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap ⟨n - 1, Nat.lt_trans (Nat.sub_lt hn Nat.one_pos) (Nat.lt_succ_self n)⟩
    ⟨n, Nat.lt_succ_self n⟩

theorem targetPerm312_def (n : ℕ) (hn : 1 ≤ n) :
    targetPerm312 n hn = Equiv.swap ⟨n - 1, by omega⟩ ⟨n, by omega⟩ := by rfl

@[simp] theorem targetPerm312_apply_of_lt {n : ℕ} (hn : 1 ≤ n) {i : Fin (n + 1)}
    (hi : i.val < n - 1) : targetPerm312 n hn i = i := by
  rw [targetPerm312_def]
  exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega))

@[simp] theorem targetPerm312_apply_pred (n : ℕ) (hn : 1 ≤ n) :
    targetPerm312 n hn ⟨n - 1, by omega⟩ = ⟨n, by omega⟩ := by
  rw [targetPerm312_def, Equiv.swap_apply_left]

@[simp] theorem targetPerm312_apply_n (n : ℕ) (hn : 1 ≤ n) :
    targetPerm312 n hn ⟨n, by omega⟩ = ⟨n - 1, by omega⟩ := by
  rw [targetPerm312_def, Equiv.swap_apply_right]

theorem targetPerm312_apply_last (n : ℕ) (hn : 1 ≤ n) :
    targetPerm312 n hn (Fin.last n) = ⟨n - 1, by omega⟩ :=
  targetPerm312_apply_n n hn

/-- Complement target permutation $\mathrm{comp}(\pi) = (n+1)n(n-1)\cdots 312 \in S_{n+1}$
(`1 ≤ n`) for the hook pattern $\sigma = 132$. -/
def targetPerm132 (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin (n + 1)) :=
  permComp (targetPerm312 n hn)

theorem targetPerm132_def (n : ℕ) (hn : 1 ≤ n) :
    targetPerm132 n hn = permComp (targetPerm312 n hn) := by rfl

/-! ### 2. Explicit `CRO`-indexed preimage family for $\sigma = 312$ and $\sigma = 132$ -/

private def preimage312Fun (n : ℕ) (m : Fin n) (j : Fin (n + 1)) : Fin (n + 1) :=
  if _ : j.val = 0 then ⟨n - 1, by omega⟩
  else if _ : j.val ≤ m.val then ⟨m.val - j.val, by have := m.isLt; omega⟩
  else if _ : j.val = m.val + 1 then ⟨n, by omega⟩
  else ⟨n + m.val - j.val, by have := m.isLt; have := j.isLt; omega⟩

private def preimage312Inv (n : ℕ) (m : Fin n) (v : Fin (n + 1)) : Fin (n + 1) :=
  if _ : v.val = n - 1 then ⟨0, by omega⟩
  else if _ : v.val = n then ⟨m.val + 1, by have := m.isLt; omega⟩
  else if _ : v.val < m.val then ⟨m.val - v.val, by have := m.isLt; omega⟩
  else ⟨n + m.val - v.val, by have := m.isLt; have := v.isLt; omega⟩

/-- Explicit preimage permutation $\tau^{(m)} = n m \cdots 2 1 (n + 1)(n - 1)\cdots(m + 1)$
in $S_{n+1}$ (`m : Fin n`) having $\mathrm{SC}_{312}(\tau^{(m)}) = \pi$ and
$\mathrm{CRO}(\mathrm{SC}_{312}(\tau^{(m)})) = m$. -/
def preimage312 (n : ℕ) (m : Fin n) : Equiv.Perm (Fin (n + 1)) where
  toFun := preimage312Fun n m
  invFun := preimage312Inv n m
  left_inv j := by
    have := m.isLt; have := j.isLt; ext
    by_cases hj0 : j.val = 0
    · simp [preimage312Fun, preimage312Inv, hj0]
    · by_cases hjm : j.val ≤ m.val
      · simp [preimage312Fun, preimage312Inv, hj0, hjm, show m.val - j.val ≠ n - 1 by omega,
          show m.val - j.val ≠ n by omega, show m.val - j.val < m.val by omega]; omega
      · by_cases hjm1 : j.val = m.val + 1
        · simp [preimage312Fun, preimage312Inv, hjm1, show n ≠ n - 1 by omega]
        · simp [preimage312Fun, preimage312Inv, hj0, hjm, hjm1,
            show n + m.val - j.val ≠ n - 1 by omega, show n + m.val - j.val ≠ n by omega,
            show ¬ n + m.val - j.val < m.val by omega]; omega
  right_inv v := by
    have := m.isLt; have := v.isLt; ext
    by_cases hv1 : v.val = n - 1
    · simp [preimage312Fun, preimage312Inv, hv1]
    · by_cases hv2 : v.val = n
      · simp [preimage312Fun, preimage312Inv, hv2, show n ≠ n - 1 by omega,
          show ¬ m.val + 1 ≤ m.val by omega]
      · by_cases hv3 : v.val < m.val
        · simp [preimage312Fun, preimage312Inv, hv1, hv2, hv3,
            show m.val - v.val ≠ 0 by omega, show m.val - v.val ≤ m.val by omega]; omega
        · simp [preimage312Fun, preimage312Inv, hv1, hv2, hv3,
            show n + m.val - v.val ≠ 0 by omega, show ¬ n + m.val - v.val ≤ m.val by omega,
            show n + m.val - v.val ≠ m.val + 1 by omega]; omega

theorem preimage312_def (n : ℕ) (m : Fin n) (j : Fin (n + 1)) :
    preimage312 n m j =
      if _ : j.val = 0 then ⟨n - 1, by omega⟩
      else if _ : j.val ≤ m.val then ⟨m.val - j.val, by have := m.isLt; omega⟩
      else if _ : j.val = m.val + 1 then ⟨n, by omega⟩
      else ⟨n + m.val - j.val, by have := m.isLt; have := j.isLt; omega⟩ := by rfl

@[simp] theorem preimage312_zero (n : ℕ) (m : Fin n) :
    preimage312 n m 0 = ⟨n - 1, by omega⟩ := by simp [preimage312_def]

theorem preimage312_apply_of_le_m {n : ℕ} (m : Fin n) {j : Fin (n + 1)}
    (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ m.val) :
    preimage312 n m j = ⟨m.val - j.val, by have := m.isLt; omega⟩ := by
  rw [preimage312_def]; split_ifs <;> omega

theorem preimage312_apply_succ_m {n : ℕ} (m : Fin n) :
    preimage312 n m ⟨m.val + 1, by have := m.isLt; omega⟩ = ⟨n, by omega⟩ := by
  rw [preimage312_def]; simp [show ¬ m.val + 1 ≤ m.val by omega]

theorem preimage312_apply_of_ge_add_two {n : ℕ} (m : Fin n) {j : Fin (n + 1)}
    (hj : m.val + 2 ≤ j.val) :
    preimage312 n m j =
      ⟨n + m.val - j.val, by have := m.isLt; have := j.isLt; omega⟩ := by
  rw [preimage312_def]; split_ifs <;> omega

/-- Distinct `CRO` indices `m : Fin n` yield distinct preimages `preimage312 n m`. -/
theorem preimage312_injective (n : ℕ) :
    Function.Injective (preimage312 n) := by
  intro m₁ m₂ h
  have := m₁.isLt
  have hsymm : preimage312Inv n m₁ ⟨n, by omega⟩ = preimage312Inv n m₂ ⟨n, by omega⟩ :=
    congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π.symm ⟨n, by omega⟩) h
  dsimp only [preimage312Inv] at hsymm
  split_ifs at hsymm <;> simp only [Fin.mk.injEq] at hsymm <;> exact Fin.ext (by omega)

/-- Complement preimage family `permComp (preimage312 n m)` for $\sigma = 132$. -/
def preimage132 (n : ℕ) (m : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  permComp (preimage312 n m)

theorem preimage132_def (n : ℕ) (m : Fin n) :
    preimage132 n m = permComp (preimage312 n m) := by rfl

/-- Distinct indices `m : Fin n` yield distinct preimages `preimage132 n m`. -/
theorem preimage132_injective (n : ℕ) :
    Function.Injective (preimage132 n) :=
  (permComp_injective (n + 1)).comp (preimage312_injective n)

/-! ### 3. Forward execution of $\mathrm{SC}_{312}$ and `croCount` on `preimage312` -/

private lemma push_anti_perm312 {α : Type*} [LinearOrder α] :
    ∀ (xs rest : List α) (a : α) (s outRev : List α), (a :: xs).Pairwise (· ≥ ·) →
      runState PatternPerm.perm312 (xs ++ rest) (a :: s) outRev =
        runState PatternPerm.perm312 rest (xs.reverse ++ a :: s) outRev ∧
      croAux PatternPerm.perm312 (xs ++ rest) (a :: s) =
        croAux PatternPerm.perm312 rest (xs.reverse ++ a :: s)
  | [], _, _, _, _, _ => by simp
  | x :: xs, rest, a, s, outRev, hpw => by
    obtain ⟨hax, hpw'⟩ := List.pairwise_cons.mp hpw
    have hnot : ¬ List.HasConsecutiveTop PatternPerm.perm312 x (a :: s) := by
      cases s with
      | nil => exact List.hasConsecutiveTop_of_length_lt (by simp [PatternPerm.size_perm312])
      | cons b s' =>
        rw [List.hasConsecutiveTop_perm312_iff]
        exact fun ⟨hab, hbx⟩ ↦ not_lt_of_ge (hax x List.mem_cons_self) (hab.trans hbx)
    simp only [List.cons_append]
    rw [runState_cons_cons_neg _ hnot, croAux_cons_cons_neg _ hnot]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      push_anti_perm312 xs rest x (a :: s) outRev hpw'

private lemma pop_chain_perm312 {α : Type*} [LinearOrder α] :
    ∀ (ys : List α) {x b : α} (rest outRev : List α), (ys ++ [b]).Pairwise (· < ·) → b < x →
      runState PatternPerm.perm312 (x :: rest) (ys ++ [b]) outRev =
        runState PatternPerm.perm312 rest [x, b] (ys.reverse ++ outRev) ∧
      croAux PatternPerm.perm312 (x :: rest) (ys ++ [b]) =
        ys.length + croAux PatternPerm.perm312 rest [x, b]
  | [], x, b, rest, outRev, _, _ => by
    have hnot : ¬ List.HasConsecutiveTop PatternPerm.perm312 x [b] :=
      List.hasConsecutiveTop_of_length_lt (by simp [PatternPerm.size_perm312])
    exact ⟨runState_cons_cons_neg _ hnot, by simpa using croAux_cons_cons_neg _ hnot⟩
  | y :: ys, x, b, rest, outRev, hpw, hbx => by
    simp only [List.cons_append] at hpw ⊢
    obtain ⟨hy, hpw'⟩ := List.pairwise_cons.mp hpw
    have htop : List.HasConsecutiveTop PatternPerm.perm312 x (y :: (ys ++ [b])) := by
      cases ys with
      | nil => exact (List.hasConsecutiveTop_perm312_iff _ _ _ _).mpr ⟨hy b List.mem_cons_self, hbx⟩
      | cons z ys' =>
        simp only [List.cons_append] at hy hpw' ⊢
        exact (List.hasConsecutiveTop_perm312_iff _ _ _ _).mpr ⟨hy z List.mem_cons_self,
          ((List.pairwise_cons.mp hpw').1 b (List.mem_append_right _ List.mem_cons_self)).trans hbx⟩
    rw [runState_cons_cons_pos _ htop, croAux_cons_cons_pos _ htop]
    obtain ⟨ih1, ih2⟩ := pop_chain_perm312 ys rest (y :: outRev) hpw' hbx
    exact ⟨by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih1,
      by simp [ih2]; omega⟩

private def lowBlock (n : ℕ) (m : Fin n) : List (Fin (n + 1)) :=
  (List.finRange m.val).map fun i ↦ ⟨i.val, by have := i.isLt; have := m.isLt; omega⟩

private def highBlock (n : ℕ) (m : Fin n) : List (Fin (n + 1)) :=
  (List.finRange (n - 1 - m.val)).map fun i ↦
    ⟨m.val + i.val, by have := i.isLt; have := m.isLt; omega⟩

private lemma toWord_preimage312_decomp {n : ℕ} (m : Fin n) :
    (preimage312 n m).toWord =
      ⟨n - 1, by omega⟩ :: (lowBlock n m).reverse ++
        ⟨n, by omega⟩ :: (highBlock n m).reverse := by
  have hm := m.isLt
  refine List.ext_getElem (by simp [lowBlock, highBlock]; omega) fun j hj1 hj2 ↦ ?_
  simp only [Equiv.Perm.toWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  cases j with
  | zero => simp
  | succ k =>
    simp only [List.cons_append, List.getElem_cons_succ]
    by_cases hkm : k < m.val
    · rw [preimage312_apply_of_le_m m (by dsimp; omega) (by dsimp; omega),
        List.getElem_append_left (by simp [lowBlock]; omega)]
      simp only [lowBlock, List.getElem_reverse, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange]; ext; dsimp; omega
    · rw [List.getElem_append_right (by simp [lowBlock]; omega)]
      by_cases hkeq : k = m.val
      · subst hkeq; rw [preimage312_apply_succ_m m]
        have hzero : m.val - (lowBlock n m).reverse.length = 0 := by simp [lowBlock]
        simp only [hzero, List.getElem_cons_zero]
      · rw [preimage312_apply_of_ge_add_two m (by dsimp; omega)]
        have hidx : k - (lowBlock n m).reverse.length = (k - m.val - 1) + 1 := by
          simp [lowBlock]; omega
        simp only [hidx, List.getElem_cons_succ, highBlock, List.getElem_reverse, List.length_map,
          List.length_finRange, List.getElem_map, List.getElem_finRange]
        simp only [Equiv.Perm.length_toWord] at hj1; ext; dsimp; omega

private lemma toWord_targetPerm312_decomp {n : ℕ} (hn : 1 ≤ n) (m : Fin n) :
    (targetPerm312 n hn).toWord =
      lowBlock n m ++ highBlock n m ++ [⟨n, by omega⟩, ⟨n - 1, by omega⟩] := by
  have hm := m.isLt
  refine List.ext_getElem (by simp [lowBlock, highBlock]; omega) fun j hj1 hj2 ↦ ?_
  simp only [Equiv.Perm.length_toWord] at hj1
  simp only [Equiv.Perm.toWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
    List.append_assoc]
  by_cases hjm : j < m.val
  · rw [targetPerm312_apply_of_lt hn (by dsimp; omega),
      List.getElem_append_left (by simp [lowBlock]; omega)]; simp [lowBlock]
  · rw [List.getElem_append_right (by simp [lowBlock]; omega)]
    by_cases hjn : j < n - 1
    · rw [targetPerm312_apply_of_lt hn hjn,
        List.getElem_append_left (by simp [lowBlock, highBlock]; omega)]
      simp only [lowBlock, highBlock, List.length_map, List.length_finRange, List.getElem_map,
        List.getElem_finRange]; ext; dsimp; omega
    · rw [List.getElem_append_right (by simp [lowBlock, highBlock]; omega)]
      by_cases hjeq : j = n - 1
      · have hfin : (⟨j, hj1⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := Fin.ext hjeq
        have hidx : j - (lowBlock n m).length - (highBlock n m).length = 0 := by
          simp [lowBlock, highBlock]; omega
        rw [hfin, targetPerm312_apply_pred]; simp only [hidx, List.getElem_cons_zero]
      · have hfin : (⟨j, hj1⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx : j - (lowBlock n m).length - (highBlock n m).length = 1 := by
          simp [lowBlock, highBlock]; omega
        rw [hfin, targetPerm312_apply_n]
        simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]

private lemma pairwise_block_lt {n d offset : ℕ} (top : Fin (n + 1))
    (htop : offset + d ≤ top.val) :
    (((List.finRange d).map fun i : Fin d ↦
      (⟨offset + i.val, by have := i.isLt; have := top.isLt; omega⟩ : Fin (n + 1))) ++
        [top]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, fun u hu v hv ↦ ?_⟩
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro a b _ _ hab; simp only [List.getElem_finRange, Fin.lt_def]; dsimp; omega
  · rw [List.mem_singleton.mp hv]
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    rw [Fin.lt_def]; dsimp; have := i.isLt; omega

private lemma pairwise_rev_cons_ge {α : Type*} [LinearOrder α] {l : List α} {top : α}
    (h : (l ++ [top]).Pairwise (· < ·)) : (top :: l.reverse).Pairwise (· ≥ ·) := by
  have hrev := List.pairwise_reverse.mpr h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
  exact hrev.imp fun hlt ↦ le_of_lt hlt

private lemma scMap_and_croCount_preimage312 {n : ℕ} (m : Fin n) :
    scMap PatternPerm.perm312 (preimage312 n m) = targetPerm312 n (by have := m.isLt; omega) ∧
      croCount PatternPerm.perm312 (preimage312 n m) = m.val := by
  have hm := m.isLt
  have hn : 1 ≤ n := by omega
  have hlow_lt : (lowBlock n m ++ [(⟨n - 1, by omega⟩ : Fin (n + 1))]).Pairwise (· < ·) := by
    simpa [lowBlock] using pairwise_block_lt (d := m.val) (offset := 0) ⟨n - 1, by omega⟩
      (by dsimp; omega)
  have hhigh_lt : (highBlock n m ++ [(⟨n, by omega⟩ : Fin (n + 1))]).Pairwise (· < ·) :=
    pairwise_block_lt (d := n - 1 - m.val) (offset := m.val) ⟨n, by omega⟩ (by dsimp; omega)
  have hhigh_eq : (highBlock n m).reverse = (highBlock n m).reverse ++ [] := by simp
  refine ⟨Equiv.Perm.toWord_injective ?_, ?_⟩
  · rw [toWord_scMap, ← runState_init, toWord_preimage312_decomp m, List.cons_append,
      runState_cons_nil, (push_anti_perm312 _ _ _ [] [] (pairwise_rev_cons_ge hlow_lt)).1,
      List.reverse_reverse, (pop_chain_perm312 _ _ [] hlow_lt
        (by rw [Fin.lt_def]; dsimp; omega)).1, List.append_nil, hhigh_eq,
      (push_anti_perm312 _ [] _ _ _ (pairwise_rev_cons_ge hhigh_lt)).1, List.reverse_reverse,
      runState_nil, List.reverse_reverse, toWord_targetPerm312_decomp hn m]
    simp [List.append_assoc]
  · rw [croCount_def, listCroCount_def, toWord_preimage312_decomp m, List.cons_append,
      croAux_cons_nil, (push_anti_perm312 _ _ _ [] [] (pairwise_rev_cons_ge hlow_lt)).2,
      List.reverse_reverse, (pop_chain_perm312 _ _ [] hlow_lt
        (by rw [Fin.lt_def]; dsimp; omega)).2, hhigh_eq,
      (push_anti_perm312 _ [] _ _ [] (pairwise_rev_cons_ge hhigh_lt)).2, croAux_nil]
    simp [lowBlock]

/-- Applying $\mathrm{SC}_{312}$ to `preimage312 n m` yields `targetPerm312 n hn`. -/
theorem scMap_preimage312 {n : ℕ} (hn : 1 ≤ n) (m : Fin n) :
    scMap PatternPerm.perm312 (preimage312 n m) = targetPerm312 n hn :=
  (scMap_and_croCount_preimage312 m).1

/-- Executing $\mathrm{SC}_{312}$ on `preimage312 n m` performs `m.val` consecutive-order pops. -/
@[simp] theorem croCount_preimage312 (n : ℕ) (m : Fin n) :
    croCount PatternPerm.perm312 (preimage312 n m) = m.val :=
  (scMap_and_croCount_preimage312 m).2

/-- Applying $\mathrm{SC}_{132}$ to `preimage132 n m` yields `targetPerm132 n hn`. -/
theorem scMap_preimage132 {n : ℕ} (hn : 1 ≤ n) (m : Fin n) :
    scMap PatternPerm.perm132 (preimage132 n m) = targetPerm132 n hn := by
  rw [preimage132_def, targetPerm132_def, ← PatternPerm.complement_perm312]
  exact theorem1_scMap_permComp (scMap_preimage312 hn m)

/-! ### 4. Uniqueness per `CRO` value (`\label{eq1}` and `\label{eq2}`) -/

private lemma strictMono_fin_eq_id {d : ℕ} {f : Fin d → Fin d} (hf : StrictMono f) :
    ∀ i : Fin d, f i = i := by
  have hge : ∀ {g : Fin d → Fin d}, StrictMono g → ∀ (k : ℕ) (hk : k < d), k ≤ (g ⟨k, hk⟩).val := by
    intro g hg k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk; have := ih (by omega)
      have := Fin.lt_def.mp (hg (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩)
        (by rw [Fin.lt_def]; dsimp; omega)); omega
  have hrf : StrictMono (fun i : Fin d ↦ (f i.rev).rev) :=
    fun _ _ h ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr h))
  intro i
  have hlo := hge hf i.val i.isLt
  have hhi := hge hrf i.rev.val i.rev.isLt
  have hrev_eq : ((⟨i.rev.val, i.rev.isLt⟩ : Fin d).rev) = i := by rw [Fin.eta, Fin.rev_rev]
  rw [Fin.eta] at hlo; rw [hrev_eq] at hhi; simp only [Fin.val_rev] at hhi
  have := i.isLt; have := (f i).isLt; exact Fin.ext (by omega)

private lemma cro_lt_and_first_eq_pred {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) :
    m < n ∧ τ 0 = ⟨n - 1, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · have := croCount_le_pred (σ := PatternPerm.perm312) (by decide) hn τ; omega
  · have h0 := lemma5_first_eq_last (σ := PatternPerm.perm312) (by decide) hπ
    rwa [targetPerm312_apply_last] at h0

private lemma pair_sublist_of_lt_length {α : Type*} (l : List α) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : [l[a]'(Nat.lt_trans hab hb), l[b]'hb].Sublist l := by
  have ha : l[a]'(Nat.lt_trans hab hb) ∈ l.take (a + 1) := by
    have hlt : a < (l.take (a + 1)).length := by simp; omega
    have hget : (l.take (a + 1))[a]'hlt = l[a]'(Nat.lt_trans hab hb) := List.getElem_take
    exact hget ▸ List.getElem_mem hlt
  have hb' : l[b]'hb ∈ l.drop (a + 1) := by
    have hlt : b - (a + 1) < (l.drop (a + 1)).length := by simp; omega
    have hget : (l.drop (a + 1))[b - (a + 1)]'hlt = l[b]'hb := by
      rw [List.getElem_drop]; congr 1; omega
    exact hget ▸ List.getElem_mem hlt
  simpa only [List.singleton_append, List.take_append_drop] using
    (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb')

private lemma permInd_targetPerm312_anti_of_ge_cro {n m : ℕ} (hn : 1 ≤ n)
    {τ : Equiv.Perm (Fin (n + 1))} (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) {i j : Fin (n + 1)} (hmi : m ≤ i.val) (hij : i < j) :
    permInd τ (targetPerm312 n hn j) < permInd τ (targetPerm312 n hn i) := by
  have hi := i.isLt; have hj := j.isLt
  have hsub_drop := sublist_reverse_drop_croCount PatternPerm.perm312 τ
  rw [hπ, hm] at hsub_drop
  set l := (targetPerm312 n hn).toWord.drop m
  have hab : i.val - m < j.val - m := by rw [Fin.lt_def] at hij; omega
  have hb_lt : j.val - m < l.length := by simp [l]; omega
  have hp := pair_sublist_of_lt_length l hab hb_lt
  have hget : ∀ (u : Fin (n + 1)) (hu : u.val - m < l.length),
      m ≤ u.val → l[u.val - m]'hu = targetPerm312 n hn u := fun u _ _ ↦ by
    simp only [l, List.getElem_drop, Equiv.Perm.toWord_def, List.getElem_map,
      List.getElem_finRange]; congr 1; ext; dsimp; omega
  rw [hget i _ hmi, hget j _ (by rw [Fin.lt_def] at hij; omega)] at hp
  have hr := List.reverse_sublist.mpr hp
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hr
  exact permInd_lt_of_sublist_toWord (pre := []) (suf := [targetPerm312 n hn i])
    (hr.trans hsub_drop) List.mem_cons_self

private lemma permInd_lt_last_val {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) {v : Fin (n + 1)} (hv : v.val < m) :
    permInd τ v < permInd τ ⟨n, by omega⟩ := by
  obtain ⟨hm_lt, hτ0⟩ := cro_lt_and_first_eq_pred hn hπ hm
  by_contra hnot_lt
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun w ↦
    w.val < m ∧ permInd τ ⟨n, by omega⟩ < permInd τ w
  have hmem_S : ∀ w : Fin (n + 1), w.val < m → ¬ permInd τ w < permInd τ ⟨n, by omega⟩ → w ∈ S := by
    intro w hwm hnw; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hwm, lt_of_le_of_ne (not_lt.mp hnw) fun heq ↦ ?_⟩
    have hnw_eq : n = w.val := congrArg Fin.val (τ.symm.injective heq); omega
  let u := S.max' ⟨v, hmem_S v hv hnot_lt⟩
  obtain ⟨hu_lt_m, hn_lt_u⟩ : u.val < m ∧ permInd τ ⟨n, by omega⟩ < permInd τ u := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using S.max'_mem _
  have hu_max : ∀ w : Fin (n + 1), w.val < m → u < w → permInd τ w < permInd τ ⟨n, by omega⟩ :=
    fun w hwm huw ↦ by by_contra hnw; exact not_le_of_gt huw (S.le_max' w (hmem_S w hwm hnw))
  set σ := PatternPerm.perm312
  set st := stateAfterPops σ u.val τ.toWord [] []
  have hcro_eq : croAux σ τ.toWord [] = m := hm
  obtain ⟨hcro, _⟩ := croAux_stateAfterPops σ (k := u.val) (inp := τ.toWord) (stack := []) []
    (by omega)
  have hpos : 0 < croAux σ st.1 st.2.1 := by
    change croAux σ st.1 st.2.1 + u.val = croAux σ τ.toWord [] at hcro; omega
  obtain ⟨pushed, x, y, z, xs, s', hinp, hst_comb, htop, hst1⟩ :=
    exists_one_croPop_step (σ := σ) (by decide) st.2.2 hpos
  have hy_eq : y = u := by
    have hp := next_pop_outRev_eq σ τ u; dsimp only at hp
    rw [hst1, hπ, targetPerm312_apply_of_lt hn (by omega)] at hp; exact (List.cons.inj hp).1
  subst hy_eq
  obtain ⟨huz, hzx⟩ := (List.hasConsecutiveTop_perm312_iff x u z s').mp htop
  have hsub_u := sublist_stackCombination_stateAfterPops σ u.val τ.toWord [] []
  dsimp only at hsub_u
  have hcomb_u : stackCombination st.2.1 st.1 = s'.reverse ++ [z, u] ++ (x :: xs) := by
    have h1 : st.2.1.reverse ++ pushed = (pushed.reverse ++ st.2.1).reverse := by simp
    rw [stackCombination_def, hinp, ← List.append_assoc, h1, hst_comb]; simp [List.append_assoc]
  rw [hcomb_u, stackCombination_nil_left] at hsub_u
  have h_ind_zu : permInd τ z < permInd τ u :=
    permInd_lt_of_sublist_toWord (pre := s'.reverse) (suf := u :: x :: xs)
      (by simpa [List.append_assoc] using hsub_u) List.mem_cons_self
  have h_ind_ux : permInd τ u < permInd τ x :=
    permInd_lt_of_sublist_toWord (pre := s'.reverse ++ [z]) (suf := x :: xs)
      (by simpa [List.append_assoc] using hsub_u) List.mem_cons_self
  have hn_mem_comb : (⟨n, by omega⟩ : Fin (n + 1)) ∈ s'.reverse ++ [z, u] ++ (x :: xs) := by
    rw [← hcomb_u]
    have hperm := perm_stackCombination_drop σ (l := τ.toWord) (k := u.val)
      (by simp only [Equiv.Perm.length_toWord]; omega)
    dsimp only at hperm; rw [← toWord_scMap, hπ] at hperm; refine hperm.mem_iff.mpr ?_
    have hlt_d : n - 1 - u.val < ((targetPerm312 n hn).toWord.drop u.val).length := by simp; omega
    have hget_d : ((targetPerm312 n hn).toWord.drop u.val)[n - 1 - u.val]'hlt_d =
        ⟨n, by omega⟩ := by
      rw [List.getElem_drop]; simp only [Equiv.Perm.toWord_def, List.getElem_map,
        List.getElem_finRange]
      have hidx : (⟨u.val + (n - 1 - u.val), by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [Fin.cast_mk, hidx, targetPerm312_apply_pred]
    exact hget_d ▸ List.getElem_mem hlt_d
  have hn_mem_s' : (⟨n, by omega⟩ : Fin (n + 1)) ∈ s'.reverse := by
    rcases List.mem_append.mp hn_mem_comb with hleft | hxxs
    · rcases List.mem_append.mp hleft with hs | hzu
      · exact hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzu
        rcases hzu with hnz | hnu
        · have hval := congrArg Fin.val hnz; dsimp at hval
          have := x.isLt; rw [Fin.lt_def] at hzx; omega
        · have hval := congrArg Fin.val hnu; dsimp at hval; omega
    · exact absurd (permInd_lt_of_sublist_toWord (pre := s'.reverse ++ [z]) (suf := x :: xs)
        (by simpa [List.append_assoc] using hsub_u) hxxs) (not_lt_of_gt hn_lt_u)
  have hn_lt_z : permInd τ ⟨n, by omega⟩ < permInd τ z := by
    obtain ⟨pre, suf, hs_eq⟩ := List.append_of_mem hn_mem_s'
    rw [hs_eq] at hsub_u
    exact permInd_lt_of_sublist_toWord (pre := pre) (suf := suf ++ [z, u] ++ (x :: xs))
      (by simpa [List.append_assoc] using hsub_u)
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hx_ge_m : m ≤ x.val := by
    by_contra hxm
    exact absurd (hu_max x (by omega) (huz.trans hzx)) (not_lt_of_gt (hn_lt_u.trans h_ind_ux))
  have hx_le_n2 : x.val ≤ n - 2 := by
    have hx_lt := x.isLt
    have hx_ne_n : x.val ≠ n := fun hxn ↦ by
      have hxe : x = ⟨n, by omega⟩ := Fin.ext hxn
      rw [hxe] at h_ind_ux; exact lt_irrefl _ (hn_lt_u.trans h_ind_ux)
    have hx_ne_n1 : x.val ≠ n - 1 := fun hxn1 ↦ by
      have hxe : x = ⟨n - 1, by omega⟩ := Fin.ext hxn1
      have hind0 : permInd τ ⟨n - 1, by omega⟩ = 0 := (permInd_eq_iff τ _ _).mpr hτ0
      rw [hxe, hind0] at h_ind_ux; exact Nat.not_lt_zero _ (Fin.lt_def.mp h_ind_ux)
    omega
  have hz_ge_m : m ≤ z.val := by
    by_contra hzm; exact absurd (hu_max z (by omega) huz) (not_lt_of_gt hn_lt_z)
  have hanti_zx := permInd_targetPerm312_anti_of_ge_cro hn hπ hm hz_ge_m hzx
  rw [targetPerm312_apply_of_lt hn (by omega),
    targetPerm312_apply_of_lt hn (by have := Fin.lt_def.mp hzx; omega)] at hanti_zx
  exact lt_irrefl _ ((h_ind_zu.trans h_ind_ux).trans hanti_zx)

private lemma permInd_lt_last_val_iff {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) (v : Fin (n + 1)) :
    permInd τ v < permInd τ ⟨n, by omega⟩ ↔ v.val < m ∨ v.val = n - 1 := by
  obtain ⟨hm_lt, hτ0⟩ := cro_lt_and_first_eq_pred hn hπ hm
  refine ⟨fun hlt ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨hge_m, hne_n1⟩ := hnot
    by_cases hvn : v.val = n
    · have hve : v = ⟨n, by omega⟩ := Fin.ext hvn
      rw [hve] at hlt; exact lt_irrefl _ hlt
    · have hv_lt_n1 : v.val < n - 1 := by have := v.isLt; omega
      have hgt := permInd_targetPerm312_anti_of_ge_cro hn hπ hm (j := ⟨n - 1, by omega⟩) hge_m
        (by rw [Fin.lt_def]; dsimp; exact hv_lt_n1)
      rw [targetPerm312_apply_pred, targetPerm312_apply_of_lt hn hv_lt_n1] at hgt
      exact lt_irrefl _ (hlt.trans hgt)
  · rcases hor with hvm | hvn1
    · exact permInd_lt_last_val hn hπ hm hvm
    · have hve : v = ⟨n - 1, by omega⟩ := Fin.ext hvn1
      rw [hve, (permInd_eq_iff τ _ _).mpr hτ0, Fin.lt_def, Fin.val_zero]
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hτn : τ 0 = ⟨n, by omega⟩ := (permInd_eq_iff τ _ 0).mp (Fin.ext h0)
      rw [hτ0, Fin.mk.injEq] at hτn; omega

private lemma permInd_last_val_eq {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) : (permInd τ ⟨n, by omega⟩).val = m + 1 := by
  obtain ⟨hm_lt, _⟩ := cro_lt_and_first_eq_pred hn hπ hm
  set idx := permInd τ ⟨n, by omega⟩
  have hcard_lt : ∀ (k : ℕ) (hk : k ≤ n + 1),
      (Finset.univ.filter fun u : Fin (n + 1) ↦ u.val < k).card = k := fun k hk ↦ by
    let f : Fin k → Fin (n + 1) := fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
    have hf : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
    have heq : (Finset.univ.filter fun u : Fin (n + 1) ↦ u.val < k) = Finset.univ.image f := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      exact ⟨fun hu ↦ ⟨⟨u.val, hu⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
    rw [heq, Finset.card_image_of_injective Finset.univ hf, Finset.card_fin]
  have hcard_idx : (Finset.univ.filter fun j : Fin (n + 1) ↦ j < idx).card = idx.val := by
    simpa only [Fin.lt_def] using hcard_lt idx.val (Nat.le_of_lt idx.isLt)
  have hcard_val : (Finset.univ.filter fun v : Fin (n + 1) ↦
      v.val < m ∨ v.val = n - 1).card = m + 1 := by
    have heq : (Finset.univ.filter fun v : Fin (n + 1) ↦ v.val < m ∨ v.val = n - 1) =
        insert (⟨n - 1, by omega⟩ : Fin (n + 1))
          (Finset.univ.filter fun v : Fin (n + 1) ↦ v.val < m) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim Or.inr (fun hv ↦ Or.inl (Fin.ext hv)),
        fun h ↦ h.elim (fun hv ↦ Or.inr (by rw [hv])) Or.inl⟩
    have hnot : (⟨n - 1, by omega⟩ : Fin (n + 1)) ∉
        Finset.univ.filter (fun v : Fin (n + 1) ↦ v.val < m) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, Finset.card_insert_of_notMem hnot, hcard_lt m (by omega)]
  have hbij : (Finset.univ.filter fun j : Fin (n + 1) ↦ j < idx).card =
      (Finset.univ.filter fun v : Fin (n + 1) ↦ v.val < m ∨ v.val = n - 1).card := by
    refine Finset.card_bij (fun j _ ↦ τ j) ?_ (fun _ _ _ _ h ↦ τ.injective h) ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [← permInd_lt_last_val_iff hn hπ hm (τ j), permInd_perm_apply]
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨permInd τ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (permInd_lt_last_val_iff hn hπ hm v).mpr hv⟩, perm_apply_permInd τ v⟩
  omega

/-- If $\mathrm{SC}_{312}(\tau) = \pi$ and $\mathrm{CRO}(\mathrm{SC}_{312}(\tau)) = m$, then every
value `v` with `v.val < m` appears at a `0`-indexed position in `[1, m]` (matching the `1`-indexed
bound $2 \le \mathrm{ind}_\tau(i) \le m + 1$). -/
theorem eq1_permInd_le_m {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) {v : Fin (n + 1)} (hv : v.val < m) :
    1 ≤ (permInd τ v).val ∧ (permInd τ v).val ≤ m := by
  obtain ⟨_, hτ0⟩ := cro_lt_and_first_eq_pred hn hπ hm
  have hlt := Fin.lt_def.mp (permInd_lt_last_val hn hπ hm hv)
  rw [permInd_last_val_eq hn hπ hm] at hlt
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, by omega⟩
  have htv : τ 0 = v := (permInd_eq_iff τ v 0).mp (Fin.ext h0)
  rw [hτ0] at htv; have hnv : n - 1 = v.val := congrArg Fin.val htv; omega

private lemma val_apply_lt_m {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m)
    {j : Fin (n + 1)} (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ m) : (τ j).val < m := by
  obtain ⟨hm_lt, hτ0⟩ := cro_lt_and_first_eq_pred hn hπ hm
  have hlt_idx : j < permInd τ ⟨n, by omega⟩ := by
    rw [Fin.lt_def, permInd_last_val_eq hn hπ hm]; omega
  rcases (permInd_lt_last_val_iff hn hπ hm (τ j)).mp
      (by simpa only [permInd_perm_apply] using hlt_idx) with hvm | hvn1
  · exact hvm
  · have hjeq := congrArg Fin.val (τ.injective (hτ0 ▸ Fin.ext hvn1 : τ j = τ 0))
    simp only [Fin.val_zero] at hjeq; omega

private lemma mem_outRev_mem_stack_sublist_runState {α : Type*} [LinearOrder α] (σ : PatternPerm) :
    ∀ (f : ℕ) (inp stack outRev : List α) {w c : α}, 2 * inp.length + stack.length ≤ f →
      w ∈ outRev → c ∈ stack → [w, c].Sublist (runState σ inp stack outRev)
  | _, [], stack, outRev, _, _, _, hw, hc => by
    rw [runState_nil]; simpa only [List.singleton_append] using
      (List.singleton_sublist.mpr (List.mem_reverse.mpr hw)).append (List.singleton_sublist.mpr hc)
  | 0, _ :: _, _, _, _, _, hf, _, _ => by simp at hf
  | _ + 1, _ :: _, [], _, _, _, _, _, hc => by simp at hc
  | f + 1, x :: xs, a :: s, outRev, w, c, hf, hw, hc => by
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [runState_cons_cons_pos σ h]
      rcases List.mem_cons.mp hc with rfl | hcs
      · have hpair : [w, c].Sublist (c :: outRev).reverse := by
          rw [List.reverse_cons]; exact (List.singleton_sublist.mpr
            (List.mem_reverse.mpr hw)).append (List.Sublist.refl [c])
        exact hpair.trans (isPrefix_outRev_runState σ (x :: xs) s (c :: outRev)).sublist
      · exact mem_outRev_mem_stack_sublist_runState σ f (x :: xs) s (a :: outRev)
          (by simp at hf ⊢; omega) (List.mem_cons_of_mem a hw) hcs
    · rw [runState_cons_cons_neg σ h]
      exact mem_outRev_mem_stack_sublist_runState σ f xs (x :: a :: s) outRev
        (by simp at hf ⊢; omega) hw (List.mem_cons_of_mem x hc)

private lemma pair_sublist_runState_of_above {α : Type*} [LinearOrder α] (σ : PatternPerm) :
    ∀ (f : ℕ) (inp above below outRev : List α) {w c : α}, 2 * inp.length + above.length ≤ f →
      w ∈ above → [w, c].Sublist (runState σ inp (above ++ c :: below) outRev)
  | _, [], above, below, outRev, _, _, _, hw => by
    rw [runState_nil]; exact ((List.singleton_sublist.mpr hw).append
      (List.singleton_sublist.mpr List.mem_cons_self)).trans
      (List.sublist_append_right outRev.reverse _)
  | 0, _ :: _, _, _, _, _, _, hf, _ => by simp at hf
  | _ + 1, _ :: _, [], _, _, _, _, _, hw => by simp at hw
  | f + 1, x :: xs, a :: above', below, outRev, w, c, hf, hw => by
    simp only [List.cons_append]
    by_cases h : List.HasConsecutiveTop σ x (a :: (above' ++ c :: below))
    · rw [runState_cons_cons_pos σ h]
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact mem_outRev_mem_stack_sublist_runState σ
          (2 * (x :: xs).length + (above' ++ c :: below).length)
          (x :: xs) (above' ++ c :: below) (w :: outRev) le_rfl List.mem_cons_self
          (List.mem_append_right _ List.mem_cons_self)
      · exact pair_sublist_runState_of_above σ f (x :: xs) above' below (a :: outRev)
          (by simp at hf ⊢; omega) hw'
    · rw [runState_cons_cons_neg σ h]
      exact pair_sublist_runState_of_above σ f xs (x :: a :: above') below outRev
        (by simp at hf ⊢; omega) (List.mem_cons_of_mem x hw)

private lemma exists_in_stack_pair_sublist_perm312 {α : Type*} [LinearOrder α] :
    ∀ (ys : List α) {c x : α} (rem outRev : List α), (c :: ys).Pairwise (· < ·) → c < x →
      (∃ b ∈ ys, x < b) → ∃ c' ∈ c :: ys, c' < x ∧
        [x, c'].Sublist (runState PatternPerm.perm312 (x :: rem) (c :: ys) outRev)
  | [], _, _, _, _, _, _, ⟨_, hb, _⟩ => nomatch hb
  | d :: ys', c, x, rem, outRev, hpw, hcx, hgt => by
    obtain ⟨hcd_all, hpw'⟩ := List.pairwise_cons.mp hpw
    by_cases hdx : d < x
    · rw [runState_cons_cons_pos _
        ((List.hasConsecutiveTop_perm312_iff x c d ys').mpr ⟨hcd_all d List.mem_cons_self, hdx⟩)]
      have hgt' : ∃ b ∈ ys', x < b := by
        rcases hgt with ⟨b, hb, hxb⟩; rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd (hdx.trans hxb) (lt_irrefl _)
        · exact ⟨b, hb', hxb⟩
      obtain ⟨c', hc'_mem, hc'_lt, hsub⟩ :=
        exists_in_stack_pair_sublist_perm312 ys' rem (c :: outRev) hpw' hdx hgt'
      exact ⟨c', List.mem_cons_of_mem c hc'_mem, hc'_lt, hsub⟩
    · have hnot : ¬ List.HasConsecutiveTop PatternPerm.perm312 x (c :: d :: ys') := by
        rw [List.hasConsecutiveTop_perm312_iff]; exact fun ⟨_, h⟩ ↦ hdx h
      rw [runState_cons_cons_neg _ hnot]
      exact ⟨c, List.mem_cons_self, hcx, pair_sublist_runState_of_above PatternPerm.perm312
        (2 * rem.length + ([x] : List α).length) rem [x] (d :: ys') outRev le_rfl
        List.mem_cons_self⟩

/-- If $\mathrm{SC}_{312}(\tau) = \pi$ and $\mathrm{CRO}(\mathrm{SC}_{312}(\tau)) = m$, then the
first $m + 1$ entries of $\tau$ are strictly decreasing: $\tau_0 > \tau_1 > \dots > \tau_m$. -/
theorem eq2_strictAnti_prefix {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) {i j : Fin (n + 1)} (hij : i < j) (hj : j.val ≤ m) :
    τ j < τ i := by
  obtain ⟨hm_lt, hτ0⟩ := cro_lt_and_first_eq_pred hn hπ hm
  have hstep : ∀ (t : ℕ) (ht : t + 1 ≤ m), τ ⟨t + 1, by omega⟩ < τ ⟨t, by omega⟩ := by
    intro t; refine Nat.strong_induction_on t fun t ih ht ↦ ?_
    cases t with
    | zero =>
      have h1 := val_apply_lt_m hn hπ hm (j := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      have hz0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
      rw [hz0, hτ0, Fin.lt_def]; dsimp at h1 ⊢; omega
    | succ k =>
      have hprev : ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ k + 1),
          τ ⟨b, by omega⟩ < τ ⟨a, by omega⟩ := by
        intro a b hab hb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
        induction d with
        | zero => exact ih a (by omega) (by omega)
        | succ d ihd =>
          exact (ih (a + d + 1) (by omega) (by omega)).trans (ihd (by omega) (by omega))
      by_contra hnot
      have hlt_jk : τ ⟨k + 1, by omega⟩ < τ ⟨k + 2, by omega⟩ :=
        lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ by
          have := congrArg Fin.val (τ.injective heq); dsimp at this; omega
      set pref := (τ.toWord.take (k + 2)).tail
      set rem := τ.toWord.drop (k + 3)
      have htake_eq : τ.toWord.take (k + 2) = τ 0 :: pref := by
        have hlen : 0 < (τ.toWord.take (k + 2)).length := by simp
        have hhd : (τ.toWord.take (k + 2))[0]'hlen = τ 0 := by
          simp [List.getElem_take, Equiv.Perm.toWord_def]
        cases htk : τ.toWord.take (k + 2) with
        | nil => simp [htk] at hlen
        | cons hd tl => simp only [htk, List.getElem_cons_zero] at hhd; simp [pref, htk, hhd]
      have hdrop_eq : τ.toWord.drop (k + 2) = τ ⟨k + 2, by omega⟩ :: rem := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [rem, Equiv.Perm.toWord_def]
      have hpw_gt : (τ 0 :: pref).Pairwise (fun a b ↦ b < a) := by
        rw [← htake_eq, List.pairwise_iff_getElem]; intro a b ha hb hab
        simp only [List.length_take, Equiv.Perm.length_toWord] at ha hb
        simp only [List.getElem_take, Equiv.Perm.toWord_def, List.getElem_map,
          List.getElem_finRange]
        exact hprev a b hab (by omega)
      have hrev_pw : (pref.reverse ++ [τ 0]).Pairwise (· < ·) := by
        simpa using List.pairwise_reverse.mpr hpw_gt
      have hrev_hd : ∃ ys₀, pref.reverse ++ [τ 0] = τ ⟨k + 1, by omega⟩ :: ys₀ ∧ τ 0 ∈ ys₀ := by
        have hlen_r : 2 ≤ (pref.reverse ++ [τ 0]).length := by
          have := congrArg List.length htake_eq
          simp only [List.length_take, Equiv.Perm.length_toWord, List.length_cons] at this
          simp; omega
        have h0_r : (pref.reverse ++ [τ 0])[0]'(by omega) = τ ⟨k + 1, by omega⟩ := by
          have heq_r : pref.reverse ++ [τ 0] = (τ.toWord.take (k + 2)).reverse := by
            rw [htake_eq]; simp
          simp only [heq_r, List.getElem_reverse, List.length_take, Equiv.Perm.length_toWord,
            List.getElem_take]
          simp only [Equiv.Perm.toWord_def, List.getElem_map, List.getElem_finRange]
          congr 1; ext; dsimp; omega
        cases hr : pref.reverse with
        | nil => simp [hr] at hlen_r
        | cons hd tl =>
          simp only [hr, List.cons_append, List.getElem_cons_zero] at h0_r
          exact ⟨tl ++ [τ 0], by simp [h0_r], List.mem_append_right _ List.mem_cons_self⟩
      obtain ⟨ys₀, hrev_eq, hτ0_mem⟩ := hrev_hd
      rw [hrev_eq] at hrev_pw
      have hx_lt_m := val_apply_lt_m hn hπ hm (j := ⟨k + 2, by omega⟩) (by dsimp; omega)
        (by dsimp; omega)
      obtain ⟨c', _, hc'_lt, hsub_run⟩ := exists_in_stack_pair_sublist_perm312 ys₀ rem [] hrev_pw
        hlt_jk ⟨τ 0, hτ0_mem, by rw [Fin.lt_def, hτ0]; dsimp at hx_lt_m ⊢; omega⟩
      have hrun_eq : runState PatternPerm.perm312 (τ ⟨k + 2, by omega⟩ :: rem)
          (τ ⟨k + 1, by omega⟩ :: ys₀) [] = (targetPerm312 n hn).toWord := by
        rw [← hrev_eq, ← (push_anti_perm312 pref _ (τ 0) [] [] (hpw_gt.imp fun h ↦ le_of_lt h)).1,
          ← runState_cons_nil, ← List.cons_append, ← htake_eq, ← hdrop_eq, List.take_append_drop,
          runState_init, ← toWord_scMap, hπ]
      rw [hrun_eq] at hsub_run
      have hc'_lt_m : c'.val < m := lt_trans (Fin.lt_def.mp hc'_lt) hx_lt_m
      have hind_ord := permInd_lt_of_sublist_toWord (pre := []) (suf := [c']) hsub_run
        List.mem_cons_self
      rw [(permInd_eq_iff _ _ _).mpr (targetPerm312_apply_of_lt hn (by omega)),
        (permInd_eq_iff _ _ _).mpr (targetPerm312_apply_of_lt hn (by omega))] at hind_ord
      exact lt_irrefl _ (hc'_lt.trans hind_ord)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hij)
  have hchain : ∀ t : ℕ, (ht : i.val + t + 1 ≤ m) →
      τ ⟨i.val + t + 1, by omega⟩ < τ ⟨i.val, i.isLt⟩ := by
    intro t; induction t with
    | zero => intro ht; exact hstep i.val ht
    | succ t iht => intro ht; exact (hstep (i.val + t + 1) ht).trans (iht (by omega))
  rw [show j = ⟨i.val + d + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  simpa only [Fin.eta] using hchain d (by omega)

/-- Uniqueness per `CRO` value: if $\mathrm{SC}_{312}(\tau) = \pi$ and
$\mathrm{CRO}(\mathrm{SC}_{312}(\tau)) = m$, then `m < n` and `τ = preimage312 n ⟨m, hm_lt⟩`. -/
theorem eq_preimage312_of_scMap_eq {n m : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm312 τ = targetPerm312 n hn)
    (hm : croCount PatternPerm.perm312 τ = m) :
    ∃ hm_lt : m < n, τ = preimage312 n ⟨m, hm_lt⟩ := by
  obtain ⟨hm_lt, hτ0⟩ := cro_lt_and_first_eq_pred hn hπ hm
  refine ⟨hm_lt, ?_⟩
  have hτ_m1 : τ ⟨m + 1, by omega⟩ = ⟨n, by omega⟩ :=
    (permInd_eq_iff τ _ _).mp (Fin.ext (permInd_last_val_eq hn hπ hm))
  have hlow_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ m), (τ ⟨j, by omega⟩).val = m - j := by
    let g : Fin m → Fin m := fun i ↦
      ⟨(τ ⟨m - i.val, by have := i.isLt; omega⟩).val,
        val_apply_lt_m hn hπ hm (by dsimp; have := i.isLt; omega) (by dsimp; omega)⟩
    have hg_mono : StrictMono g := fun a b hab ↦ by
      rw [Fin.lt_def] at hab ⊢; dsimp only [g]
      exact Fin.lt_def.mp (eq2_strictAnti_prefix hn hπ hm
        (i := ⟨m - b.val, by have := b.isLt; omega⟩) (j := ⟨m - a.val, by have := a.isLt; omega⟩)
        (by rw [Fin.lt_def]; dsimp; have := a.isLt; have := b.isLt; omega) (by dsimp; omega))
    intro j hj1 hj2
    have hgi := congrArg Fin.val (strictMono_fin_eq_id hg_mono ⟨m - j, by omega⟩)
    dsimp only [g] at hgi; simpa only [show m - (m - j) = j by omega] using hgi
  have hhigh_eq : ∀ (j : ℕ) (hj1 : m + 2 ≤ j) (hj2 : j ≤ n),
      (τ ⟨j, by omega⟩).val = n + m - j := by
    have hbounds : ∀ i : Fin (n - 1 - m),
        m ≤ (τ ⟨n - i.val, by have := i.isLt; omega⟩).val ∧
          (τ ⟨n - i.val, by have := i.isLt; omega⟩).val < n - 1 := fun i ↦ by
      have hi := i.isLt
      have hgt_idx : permInd τ ⟨n, by omega⟩ < ⟨n - i.val, by omega⟩ := by
        rw [Fin.lt_def, permInd_last_val_eq hn hπ hm]; dsimp; omega
      have hnot_low : ¬ ((τ ⟨n - i.val, by omega⟩).val < m ∨
          (τ ⟨n - i.val, by omega⟩).val = n - 1) := by
        rw [← permInd_lt_last_val_iff hn hπ hm, permInd_perm_apply]; exact not_lt_of_gt hgt_idx
      push Not at hnot_low; refine ⟨hnot_low.1, ?_⟩
      have hlt_n1 := (τ ⟨n - i.val, by omega⟩).isLt
      have hne_n : (τ ⟨n - i.val, by omega⟩).val ≠ n := fun hvn ↦ by
        have hte : τ ⟨n - i.val, by omega⟩ = τ ⟨m + 1, by omega⟩ := by
          rw [hτ_m1]; exact Fin.ext hvn
        have hkeq := congrArg Fin.val (τ.injective hte)
        dsimp at hkeq; omega
      have := hnot_low.2; omega
    let h : Fin (n - 1 - m) → Fin (n - 1 - m) := fun i ↦
      ⟨(τ ⟨n - i.val, by have := i.isLt; omega⟩).val - m, by have := hbounds i; omega⟩
    have hh_mono : StrictMono h := fun a b hab ↦ by
      have ha_b := hbounds a; have hb_b := hbounds b
      rw [Fin.lt_def] at hab ⊢; dsimp only [h]
      have hlt_val : τ ⟨n - a.val, by have := a.isLt; omega⟩ <
          τ ⟨n - b.val, by have := b.isLt; omega⟩ := by
        rcases lt_trichotomy (τ ⟨n - a.val, by have := a.isLt; omega⟩)
          (τ ⟨n - b.val, by have := b.isLt; omega⟩) with hlt | heq | hgt
        · exact hlt
        · have := congrArg Fin.val (τ.injective heq); dsimp at this
          have := a.isLt; have := b.isLt; omega
        · have hanti_ab := permInd_targetPerm312_anti_of_ge_cro hn hπ hm hb_b.1 hgt
          rw [targetPerm312_apply_of_lt hn ha_b.2, targetPerm312_apply_of_lt hn hb_b.2,
            permInd_perm_apply, permInd_perm_apply, Fin.lt_def] at hanti_ab
          dsimp at hanti_ab; have := a.isLt; have := b.isLt; omega
      rw [Fin.lt_def] at hlt_val; omega
    intro j hj1 hj2
    have hb_j := hbounds ⟨n - j, by omega⟩
    have hhi := congrArg Fin.val (strictMono_fin_eq_id hh_mono ⟨n - j, by omega⟩)
    dsimp only [h] at hhi hb_j
    have hsub : n - (n - j) = j := by omega
    simp only [hsub] at hhi hb_j; omega
  ext j; have hj_lt := j.isLt
  by_cases hj0 : j.val = 0
  · have hje : j = 0 := Fin.ext hj0; rw [hje]; simp [hτ0]
  · by_cases hjm : j.val ≤ m
    · rw [preimage312_apply_of_le_m ⟨m, hm_lt⟩ (by omega) hjm]
      exact hlow_eq j.val (by omega) hjm
    · by_cases hjm1 : j.val = m + 1
      · have hje : j = ⟨m + 1, by omega⟩ := Fin.ext hjm1
        rw [hje, hτ_m1]; exact congrArg Fin.val (preimage312_apply_succ_m ⟨m, hm_lt⟩).symm
      · rw [preimage312_apply_of_ge_add_two ⟨m, hm_lt⟩ (by dsimp; omega)]
        exact hhigh_eq j.val (by omega) (by omega)

/-- Complete characterization of the preimage fiber $\mathrm{SC}_{312}^{-1}(\pi)$:
`scMap PatternPerm.perm312 τ = targetPerm312 n hn` if and only if `τ = preimage312 n m` for
some `m : Fin n`. -/
theorem scMap_perm312_eq_targetPerm312_iff {n : ℕ} (hn : 1 ≤ n)
    (τ : Equiv.Perm (Fin (n + 1))) :
    scMap PatternPerm.perm312 τ = targetPerm312 n hn ↔ ∃ m : Fin n, τ = preimage312 n m := by
  refine ⟨fun hπ ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ scMap_preimage312 hn m⟩
  obtain ⟨hm_lt, hτ⟩ := eq_preimage312_of_scMap_eq hn hπ rfl
  exact ⟨⟨croCount PatternPerm.perm312 τ, hm_lt⟩, hτ⟩

/-- Complete characterization of the preimage fiber $\mathrm{SC}_{132}^{-1}(\mathrm{comp}(\pi))$:
`scMap PatternPerm.perm132 τ = targetPerm132 n hn` if and only if `τ = preimage132 n m` for
some `m : Fin n`. -/
theorem scMap_perm132_eq_targetPerm132_iff {n : ℕ} (hn : 1 ≤ n)
    (τ : Equiv.Perm (Fin (n + 1))) :
    scMap PatternPerm.perm132 τ = targetPerm132 n hn ↔ ∃ m : Fin n, τ = preimage132 n m := by
  refine ⟨fun hπ ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ scMap_preimage132 hn m⟩
  have hcomp : scMap PatternPerm.perm312 (permComp τ) = targetPerm312 n hn := by
    have h1 := theorem1_scMap_permComp (σ := PatternPerm.perm132) hπ
    have h132 : PatternPerm.perm132.complement = PatternPerm.perm312 := by
      rw [← PatternPerm.complement_perm312, PatternPerm.complement_complement]
    rwa [h132, targetPerm132_def, permComp_permComp] at h1
  obtain ⟨m, hm⟩ := (scMap_perm312_eq_targetPerm312_iff hn (permComp τ)).mp hcomp
  exact ⟨m, by rw [preimage132_def, ← hm, permComp_permComp]⟩

/-! ### 5. Main fertility theorems and fertility-number corollaries -/

/-- For $\sigma = 312$ and every `1 ≤ n`, the fertility of
$\pi = 12\cdots(n-1)(n+1)n \in S_{n+1}$ (`targetPerm312 n hn`) under $\mathrm{SC}_{312}$ is `n`. -/
theorem theorem4_fertility_perm312 (n : ℕ) (hn : 1 ≤ n) :
    fertility PatternPerm.perm312 (targetPerm312 n hn) = n := by
  rw [fertility_eq_card_filter]
  have heq : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm312 τ = targetPerm312 n hn) =
      (Finset.univ : Finset (Fin n)).image (preimage312 n) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      scMap_perm312_eq_targetPerm312_iff hn]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩
  rw [heq, Finset.card_image_of_injective Finset.univ (preimage312_injective n), Finset.card_fin]

/-- For $\sigma = 132$ and every `1 ≤ n`, the fertility of
$\mathrm{comp}(\pi) = (n+1)n(n-1)\cdots 312 \in S_{n+1}$ (`targetPerm132 n hn`) under
$\mathrm{SC}_{132}$ is `n`. -/
theorem fertility_targetPerm132 (n : ℕ) (hn : 1 ≤ n) :
    fertility PatternPerm.perm132 (targetPerm132 n hn) = n := by
  rw [targetPerm132_def, ← PatternPerm.complement_perm312]
  exact cor1_fertility_permComp (theorem4_fertility_perm312 n hn)

/-- Every positive integer `1 ≤ f` is a fertility number for $\mathrm{SC}_{312}$. -/
theorem isFertilityNumber_perm312 {f : ℕ} (hf : 1 ≤ f) :
    IsFertilityNumber PatternPerm.perm312 f := by
  rw [isFertilityNumber_iff]
  exact ⟨f + 1, by omega, targetPerm312 f hf, theorem4_fertility_perm312 f hf⟩

/-- Every positive integer `1 ≤ f` is a fertility number for $\mathrm{SC}_{132}$. -/
theorem isFertilityNumber_perm132 {f : ℕ} (hf : 1 ≤ f) :
    IsFertilityNumber PatternPerm.perm132 f := by
  rw [isFertilityNumber_iff]
  exact ⟨f + 1, by omega, targetPerm132 f hf, fertility_targetPerm132 f hf⟩

/-- Counterexample to the final entry `n(n-2)...321(n-1)(n+1)` printed in `proofs.tex:132`: at
`n = 4`, `τ = 42135` (`[3, 1, 0, 2, 4]`) satisfies
$\mathrm{SC}_{312}(42135) = 15324 \ne 12354 = \mathrm{targetPerm312}\,4$, whereas
`preimage312 4 ⟨2, _⟩ = 42153` and `preimage312 4 ⟨3, _⟩ = 43215` do map to `targetPerm312 4`. -/
theorem theorem4_preimage_list_typo_counterexample :
    let w : List (Fin 5) := [3, 1, 0, 2, 4]
    have hw : w.Perm (List.finRange 5) := by decide
    let τ : Equiv.Perm (Fin 5) := Equiv.Perm.ofWord w hw
    scMap PatternPerm.perm312 τ ≠ targetPerm312 4 (by decide) ∧
      (scMap PatternPerm.perm312 τ).toWord = [0, 4, 2, 1, 3] ∧
      scMap PatternPerm.perm312 (preimage312 4 ⟨2, by decide⟩) = targetPerm312 4 (by decide) ∧
      scMap PatternPerm.perm312 (preimage312 4 ⟨3, by decide⟩) = targetPerm312 4 (by decide) := by
  decide

end Papers.arxiv_2408_05378
