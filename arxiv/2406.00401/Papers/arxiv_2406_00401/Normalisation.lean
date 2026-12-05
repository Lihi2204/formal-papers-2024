module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Basic

/-!
# Matrix Normalization of Configurations

This module formalizes the configuration normalization algorithm from Section 2.2 of *Loose
Hamilton paths in the 3-uniform cube hypergraph* (`arXiv:2406.00401`):

- `Papers.arxiv_2406_00401.rowKey`: base-3 lexicographic key on `Fin 4 → Fin 3`.
- `Papers.arxiv_2406_00401.firstTraversalPerm`, `Papers.arxiv_2406_00401.firstTraversalRow`:
  first-traversal row normalization, proved to be the unique lexicographically minimal value
  permutation of any row (`firstTraversalRow_le`, `firstTraversalRow_perm`).
- `Papers.arxiv_2406_00401.sortPerm`, `Papers.arxiv_2406_00401.halfNormalize`,
  `Papers.arxiv_2406_00401.normalizeConfig`, `Papers.arxiv_2406_00401.Config.Normalized`:
  row-wise normalization, lexicographic row sorting, and comparison with `(x, y)` swapped.
- `Papers.arxiv_2406_00401.symEquiv_iff_normalizeConfig_eq`: `normalizeConfig` chooses a unique
  canonical representative per `SymEquiv` class (`Config.Normalized ↔ normalizeConfig c = c`).
- `Papers.arxiv_2406_00401.workedExample_normalize`: verification of the paper's $4 \times 4$
  worked normalization example.

## Source correspondence

- `main.tex`, Section 2.2:
  - First traversal & row sorting: `firstTraversalPerm`, `firstTraversalRow`,
    `firstTraversalRow_le`, `sortPerm`, `halfNormalize`.
  - Normalized configurations: `normalizeConfig`, `Config.Normalized`,
    `symEquiv_iff_normalizeConfig_eq`, `normalized_iff_row_prop`.
  - Worked example (`main.tex:327-363`): `workedExampleInput`, `workedExampleNormalized`,
    `workedExample_normalize`.

## Formalization Notes

None in Section 2.2.
-/

public section

namespace Papers.arxiv_2406_00401

section RowKeyAndFirstTraversal

/-- Base-3 lexicographic key of a row `r : Fin 4 → Fin 3`, taking values in `0..80`. -/
def rowKey (r : Fin 4 → Fin 3) : ℕ :=
  27 * (r 0).1 + 9 * (r 1).1 + 3 * (r 2).1 + (r 3).1

lemma rowKey_def (r : Fin 4 → Fin 3) :
    rowKey r = 27 * (r 0).1 + 9 * (r 1).1 + 3 * (r 2).1 + (r 3).1 := by rfl

theorem rowKey_injective : Function.Injective rowKey := by
  intro r₁ r₂ h
  simp only [rowKey_def] at h
  have h01 := (r₁ 0).isLt; have h02 := (r₂ 0).isLt
  have h11 := (r₁ 1).isLt; have h12 := (r₂ 1).isLt
  have h21 := (r₁ 2).isLt; have h22 := (r₂ 2).isLt
  have h31 := (r₁ 3).isLt; have h32 := (r₂ 3).isLt
  funext j
  match j with
  | 0 => exact Fin.ext (by omega)
  | 1 => exact Fin.ext (by omega)
  | 2 => exact Fin.ext (by omega)
  | 3 => exact Fin.ext (by omega)

private lemma fin3_ne_add_one (x : Fin 3) : x ≠ x + 1 := by
  fin_cases x <;> decide

private def tripleToPerm (v₀ v₁ : Fin 3) (h01 : v₀ ≠ v₁) : Equiv.Perm (Fin 3) :=
  let v₂ : Fin 3 := -(v₀ + v₁)
  { toFun := fun x ↦ if x = v₀ then 0 else if x = v₁ then 1 else 2
    invFun := ![v₀, v₁, v₂]
    left_inv := fun x ↦ by
      fin_cases v₀ <;> fin_cases v₁ <;> fin_cases x <;>
        first | exact absurd rfl h01 | decide
    right_inv := fun y ↦ by
      fin_cases v₀ <;> fin_cases v₁ <;> fin_cases y <;>
        first | exact absurd rfl h01 | decide }

private lemma tripleToPerm_first (v₀ v₁ : Fin 3) (h01 : v₀ ≠ v₁) :
    tripleToPerm v₀ v₁ h01 v₀ = 0 := by
  simp [tripleToPerm]

private lemma tripleToPerm_second (v₀ v₁ : Fin 3) (h01 : v₀ ≠ v₁) :
    tripleToPerm v₀ v₁ h01 v₁ = 1 := by
  simp [tripleToPerm, h01.symm]

private lemma tripleToPerm_third (v₀ v₁ : Fin 3) (h01 : v₀ ≠ v₁) {x : Fin 3}
    (hx0 : x ≠ v₀) (hx1 : x ≠ v₁) : tripleToPerm v₀ v₁ h01 x = 2 := by
  simp [tripleToPerm, hx0, hx1]

/-- First-traversal value permutation on `Fin 3` for a row `r : Fin 4 → Fin 3`. -/
def firstTraversalPerm (r : Fin 4 → Fin 3) : Equiv.Perm (Fin 3) :=
  let v₀ := r 0
  if h1 : r 1 ≠ v₀ then tripleToPerm v₀ (r 1) h1.symm
  else if h2 : r 2 ≠ v₀ then tripleToPerm v₀ (r 2) h2.symm
  else if h3 : r 3 ≠ v₀ then tripleToPerm v₀ (r 3) h3.symm
  else tripleToPerm v₀ (v₀ + 1) (fin3_ne_add_one v₀)

/-- The first-traversal normalization of a single row `r : Fin 4 → Fin 3`. -/
def firstTraversalRow (r : Fin 4 → Fin 3) : Fin 4 → Fin 3 :=
  fun j ↦ firstTraversalPerm r (r j)

lemma firstTraversalRow_def (r : Fin 4 → Fin 3) :
    firstTraversalRow r = fun j ↦ firstTraversalPerm r (r j) := by rfl

private lemma firstTraversalPerm_first (r : Fin 4 → Fin 3) :
    firstTraversalPerm r (r 0) = 0 := by
  dsimp only [firstTraversalPerm]
  split_ifs <;> exact tripleToPerm_first _ _ _

private lemma firstTraversalRow_zero (r : Fin 4 → Fin 3) :
    firstTraversalRow r 0 = 0 :=
  firstTraversalPerm_first r

private lemma firstTraversalRow_one_ne {r : Fin 4 → Fin 3} (h1 : r 1 ≠ r 0) :
    firstTraversalRow r 1 = 1 := by
  dsimp only [firstTraversalRow, firstTraversalPerm]
  split_ifs with c1
  · exact tripleToPerm_second _ _ h1.symm
  · exact absurd h1 c1

private lemma firstTraversalRow_two_of_eq {r : Fin 4 → Fin 3} (h1 : r 1 = r 0) (h2 : r 2 ≠ r 0) :
    firstTraversalRow r 2 = 1 := by
  dsimp only [firstTraversalRow, firstTraversalPerm]
  split_ifs with c1
  · exact absurd h1 c1
  · exact tripleToPerm_second _ _ h2.symm

private lemma firstTraversalRow_two_ne {r : Fin 4 → Fin 3} (h1 : r 1 ≠ r 0) (h20 : r 2 ≠ r 0)
    (h21 : r 2 ≠ r 1) : firstTraversalRow r 2 = 2 := by
  dsimp only [firstTraversalRow, firstTraversalPerm]
  split_ifs with c1
  · exact tripleToPerm_third _ _ h1.symm h20 h21
  · exact absurd h1 c1

private lemma firstTraversalRow_three_of_eq {r : Fin 4 → Fin 3} (h1 : r 1 = r 0) (h2 : r 2 = r 0)
    (h3 : r 3 ≠ r 0) : firstTraversalRow r 3 = 1 := by
  dsimp only [firstTraversalRow, firstTraversalPerm]
  split_ifs with c1 c2
  · exact absurd h1 c1
  · exact absurd h2 c2
  · exact tripleToPerm_second _ _ h3.symm

theorem firstTraversalRow_le (r : Fin 4 → Fin 3) (π : Equiv.Perm (Fin 3)) :
    rowKey (firstTraversalRow r) ≤ rowKey (fun j ↦ π (r j)) := by
  let q := firstTraversalRow r
  let p : Fin 4 → Fin 3 := fun j ↦ π (r j)
  have hq0v : (q 0).1 = 0 := by rw [show q 0 = 0 from firstTraversalRow_zero r]; rfl
  have hq1v := (q 1).isLt; have hp1v := (p 1).isLt
  have hq2v := (q 2).isLt; have hp2v := (p 2).isLt
  have hq3v := (q 3).isLt; have hp3v := (p 3).isLt
  have hp0v := (p 0).isLt
  simp only [rowKey_def]
  change 27 * (q 0).1 + 9 * (q 1).1 + 3 * (q 2).1 + (q 3).1 ≤
    27 * (p 0).1 + 9 * (p 1).1 + 3 * (p 2).1 + (p 3).1
  by_cases hp0 : p 0 = 0
  · have hp0' : (p 0).1 = 0 := by rw [hp0]; rfl
    have h1_le : (q 1).1 ≤ (p 1).1 := by
      by_cases hr1 : r 1 = r 0
      · have hq1 : q 1 = 0 := by simp [q, firstTraversalRow, hr1, firstTraversalPerm_first]
        rw [hq1]; exact Nat.zero_le _
      · have hq1 : (q 1).1 = 1 := by rw [show q 1 = 1 from firstTraversalRow_one_ne hr1]; rfl
        have hp1 : p 1 ≠ 0 := fun h ↦ hr1 (π.injective (h.trans hp0.symm))
        have hp1' : (p 1).1 ≠ 0 := fun h ↦ hp1 (Fin.ext h)
        omega
    by_cases h1_lt : (q 1).1 < (p 1).1
    · omega
    · have h1_eq : q 1 = p 1 := Fin.ext (by omega)
      have h2_le : (q 2).1 ≤ (p 2).1 := by
        by_cases h20 : r 2 = r 0
        · have hq2 : q 2 = 0 := by simp [q, firstTraversalRow, h20, firstTraversalPerm_first]
          rw [hq2]; exact Nat.zero_le _
        · have hp20 : (p 2).1 ≠ 0 := fun h ↦ h20 (π.injective (Fin.ext h |>.trans hp0.symm))
          by_cases h10 : r 1 = r 0
          · have hq2 : (q 2).1 = 1 := by
              rw [show q 2 = 1 from firstTraversalRow_two_of_eq h10 h20]; rfl
            omega
          · have hp1 : p 1 = 1 := by
              rw [← h1_eq]; exact firstTraversalRow_one_ne h10
            by_cases h21 : r 2 = r 1
            · have hq2 : (q 2).1 = 1 := by
                have hq21 : q 2 = q 1 := by simp only [q, firstTraversalRow, h21]
                rw [hq21, show q 1 = 1 from firstTraversalRow_one_ne h10]; rfl
              have hp21 : p 2 = 1 := by simpa [p, h21] using hp1
              rw [hq2, hp21]; rfl
            · have hp21 : (p 2).1 ≠ 1 :=
                fun h ↦ h21 (π.injective ((Fin.ext h).trans hp1.symm))
              omega
      by_cases h2_lt : (q 2).1 < (p 2).1
      · omega
      · have h2_eq : q 2 = p 2 := Fin.ext (by omega)
        have h3_le : (q 3).1 ≤ (p 3).1 := by
          by_cases h30 : r 3 = r 0
          · have hq3 : q 3 = 0 := by simp [q, firstTraversalRow, h30, firstTraversalPerm_first]
            rw [hq3]; exact Nat.zero_le _
          · have hp30 : (p 3).1 ≠ 0 := fun h ↦ h30 (π.injective ((Fin.ext h).trans hp0.symm))
            by_cases h10 : r 1 = r 0
            · by_cases h20 : r 2 = r 0
              · have hq3 : (q 3).1 = 1 := by
                  rw [show q 3 = 1 from firstTraversalRow_three_of_eq h10 h20 h30]; rfl
                omega
              · have hp2 : p 2 = 1 := by rw [← h2_eq]; exact firstTraversalRow_two_of_eq h10 h20
                by_cases h32 : r 3 = r 2
                · have : q 3 = q 2 := by simp [q, firstTraversalRow, h32]
                  rw [this, h2_eq, show p 3 = p 2 by simp [p, h32]]
                · have hp32 : (p 3).1 ≠ 1 :=
                    fun h ↦ h32 (π.injective ((Fin.ext h).trans hp2.symm))
                  omega
            · have hp1 : p 1 = 1 := by rw [← h1_eq]; exact firstTraversalRow_one_ne h10
              by_cases h31 : r 3 = r 1
              · have : q 3 = q 1 := by simp [q, firstTraversalRow, h31]
                rw [this, h1_eq, show p 3 = p 1 by simp [p, h31]]
              · have hp31 : (p 3).1 ≠ 1 :=
                  fun h ↦ h31 (π.injective ((Fin.ext h).trans hp1.symm))
                omega
        omega
  · have hp0' : (p 0).1 ≠ 0 := fun h ↦ hp0 (Fin.ext h)
    omega

theorem firstTraversalRow_perm (r : Fin 4 → Fin 3) (π : Equiv.Perm (Fin 3)) :
    firstTraversalRow (fun j ↦ π (r j)) = firstTraversalRow r := by
  apply rowKey_injective
  refine le_antisymm ?_ (firstTraversalRow_le r (π.trans (firstTraversalPerm (fun j ↦ π (r j)))))
  have h := firstTraversalRow_le (fun j ↦ π (r j)) (π.symm.trans (firstTraversalPerm r))
  simpa [firstTraversalRow_def] using h

@[simp] theorem firstTraversalRow_idem (r : Fin 4 → Fin 3) :
    firstTraversalRow (firstTraversalRow r) = firstTraversalRow r :=
  firstTraversalRow_perm r (firstTraversalPerm r)

end RowKeyAndFirstTraversal

section RowSortingAndNormalize

private def rowLtBool {d : ℕ} (f : Fin d → ℕ) (i j : Fin d) : Bool :=
  decide (f i < f j) || (decide (f i = f j) && decide (i.1 < j.1))

private lemma rowLtBool_eq_true {d : ℕ} (f : Fin d → ℕ) (i j : Fin d) :
    rowLtBool f i j = true ↔ f i < f j ∨ (f i = f j ∧ i < j) := by
  simp only [rowLtBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [Fin.lt_def]

private lemma rowLtBool_trans {d : ℕ} {f : Fin d → ℕ} {a b c : Fin d}
    (hab : rowLtBool f a b = true) (hbc : rowLtBool f b c = true) :
    rowLtBool f a c = true := by
  rw [rowLtBool_eq_true] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

private lemma rowLtBool_irrefl {d : ℕ} (f : Fin d → ℕ) (a : Fin d) :
    rowLtBool f a a = false := by
  simp [rowLtBool]

private lemma countP_rowLtBool_lt {d : ℕ} (f : Fin d → ℕ) (i : Fin d) :
    (List.finRange d).countP (fun j ↦ rowLtBool f j i) < d := by
  have hle := List.countP_le_length (l := List.finRange d) (p := fun j ↦ rowLtBool f j i)
  rw [List.length_finRange] at hle
  by_contra hge
  have heq : (List.finRange d).countP (fun j ↦ rowLtBool f j i) = (List.finRange d).length := by
    rw [List.length_finRange]; omega
  rw [List.countP_eq_length] at heq
  have h := heq i (List.mem_finRange i)
  rw [rowLtBool_irrefl] at h
  exact Bool.false_ne_true h

private def sortRank {d : ℕ} (f : Fin d → ℕ) (i : Fin d) : Fin d :=
  ⟨(List.finRange d).countP (fun j ↦ rowLtBool f j i), countP_rowLtBool_lt f i⟩

private lemma countP_lt_of_rowLtBool {d : ℕ} {f : Fin d → ℕ} {a b : Fin d}
    (hab : rowLtBool f a b = true) : sortRank f a < sortRank f b := by
  have hmono : ∀ x, rowLtBool f x a = true → rowLtBool f x b = true :=
    fun _ hx ↦ rowLtBool_trans hx hab
  have hc : ∀ (l : List (Fin d)), a ∈ l →
      l.countP (fun j ↦ rowLtBool f j a) < l.countP (fun j ↦ rowLtBool f j b) := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons x xs ih =>
      simp only [List.mem_cons] at hl
      simp only [List.countP_cons]
      rcases hl with rfl | hmem
      · rw [rowLtBool_irrefl, hab]
        have hle : xs.countP (fun j ↦ rowLtBool f j a) ≤
            xs.countP (fun j ↦ rowLtBool f j b) := by
          clear hab ih; induction xs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.countP_cons]
            by_cases hy : rowLtBool f y a = true
            · simp [hy, hmono y hy]; omega
            · simp [hy]; omega
        simp; omega
      · have hih := ih hmem
        by_cases hx : rowLtBool f x a = true
        · simp [hx, hmono x hx]; omega
        · simp [hx]; omega
  exact Fin.lt_def.mpr (hc (List.finRange d) (List.mem_finRange a))

private lemma sortRank_injective {d : ℕ} (f : Fin d → ℕ) : Function.Injective (sortRank f) := by
  intro a b heq
  rcases lt_trichotomy a b with h1 | rfl | h2
  · by_cases hfa : f a = f b
    · exact absurd heq (ne_of_lt (countP_lt_of_rowLtBool ((rowLtBool_eq_true f a b).mpr
        (Or.inr ⟨hfa, h1⟩))))
    · rcases lt_or_gt_of_ne hfa with hf1 | hf2
      · exact absurd heq (ne_of_lt (countP_lt_of_rowLtBool ((rowLtBool_eq_true f a b).mpr
          (Or.inl hf1))))
      · exact absurd heq.symm (ne_of_lt (countP_lt_of_rowLtBool ((rowLtBool_eq_true f b a).mpr
          (Or.inl hf2))))
  · rfl
  · by_cases hfa : f a = f b
    · exact absurd heq.symm (ne_of_lt (countP_lt_of_rowLtBool ((rowLtBool_eq_true f b a).mpr
        (Or.inr ⟨hfa.symm, h2⟩))))
    · rcases lt_or_gt_of_ne hfa with hf1 | hf2
      · exact absurd heq (ne_of_lt (countP_lt_of_rowLtBool ((rowLtBool_eq_true f a b).mpr
          (Or.inl hf1))))
      · exact absurd heq.symm (ne_of_lt (countP_lt_of_rowLtBool ((rowLtBool_eq_true f b a).mpr
          (Or.inl hf2))))

private def sortInv {d : ℕ} (f : Fin d → ℕ) (j : Fin d) : Fin d :=
  match (List.finRange d).find? (fun i ↦ sortRank f i == j) with
  | some i => i
  | none => j

/-- The canonical computable permutation of `Fin d` sorting `f : Fin d → ℕ` in nondecreasing order
(with ties broken by index). -/
def sortPerm {d : ℕ} (f : Fin d → ℕ) : Equiv.Perm (Fin d) where
  toFun := sortRank f
  invFun := sortInv f
  left_inv i := by
    simp only [sortInv]
    cases hfind : (List.finRange d).find? (fun k ↦ sortRank f k == sortRank f i) with
    | none =>
      have h := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simp at h
    | some k =>
      have hk := List.find?_some hfind
      simp only [beq_iff_eq] at hk
      exact sortRank_injective f hk
  right_inv j := by
    have hsurj : Function.Surjective (sortRank f) :=
      Finite.surjective_of_injective (sortRank_injective f)
    obtain ⟨i, hi⟩ := hsurj j
    simp only [sortInv]
    cases hfind : (List.finRange d).find? (fun k ↦ sortRank f k == j) with
    | none =>
      have h := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simp [hi] at h
    | some k =>
      have hk := List.find?_some hfind
      simpa using hk

theorem sortPerm_monotone {d : ℕ} (f : Fin d → ℕ) :
    Monotone (fun j ↦ f ((sortPerm f).symm j)) := by
  intro j₁ j₂ hj
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact le_rfl
  · let i₁ := (sortPerm f).symm j₁
    let i₂ := (sortPerm f).symm j₂
    by_contra hgt
    have hfi : f i₂ < f i₁ := not_le.mp hgt
    have hs : sortRank f i₂ < sortRank f i₁ :=
      countP_lt_of_rowLtBool ((rowLtBool_eq_true f i₂ i₁).mpr (Or.inl hfi))
    have hj1 : sortRank f i₁ = j₁ := by change sortPerm f i₁ = j₁; simp [i₁]
    have hj2 : sortRank f i₂ = j₂ := by change sortPerm f i₂ = j₂; simp [i₂]
    rw [hj1, hj2] at hs
    exact absurd hlt (not_lt_of_gt hs)

/-- Normalize rows (via `firstTraversalPerm`) and sort rows lexicographically, without yet
comparing against `swapXY`. -/
def halfNormalize {d : ℕ} (c : Config d) : Config d :=
  let c₁ := (CubeSym.mk (Equiv.refl (Fin d)) (fun i ↦ firstTraversalPerm (c.row i))).applyConfig c
  let σ := sortPerm (fun i ↦ rowKey (c₁.row i))
  (CubeSym.mk σ (fun _ ↦ Equiv.refl (Fin 3))).applyConfig c₁

/-- Lexicographic `≤` comparison between two `Config d` matrices (row by row). -/
def configLe {d : ℕ} (c₁ c₂ : Config d) : Bool :=
  match (List.finRange d).find? (fun i ↦ rowKey (c₁.row i) != rowKey (c₂.row i)) with
  | none => true
  | some i => rowKey (c₁.row i) ≤ rowKey (c₂.row i)

lemma configLe_def {d : ℕ} (c₁ c₂ : Config d) :
    configLe c₁ c₂ =
      match (List.finRange d).find? (fun i ↦ rowKey (c₁.row i) != rowKey (c₂.row i)) with
      | none => true
      | some i => rowKey (c₁.row i) ≤ rowKey (c₂.row i) := by rfl

/-- The canonical normalization of `c : Config d` (Section 2.2): choose the lexicographically
smaller of `halfNormalize c` and `halfNormalize c.swapXY`. -/
def normalizeConfig {d : ℕ} (c : Config d) : Config d :=
  let c₁ := halfNormalize c
  let c₂ := halfNormalize c.swapXY
  if configLe c₁ c₂ then c₁ else c₂

lemma normalizeConfig_def {d : ℕ} (c : Config d) :
    normalizeConfig c =
      let c₁ := halfNormalize c
      let c₂ := halfNormalize c.swapXY
      if configLe c₁ c₂ then c₁ else c₂ := by rfl

/-- A configuration `c : Config d` is *normalized* if it arises from `normalizeConfig`. -/
def Config.Normalized {d : ℕ} (c : Config d) : Prop :=
  ∃ c₀ : Config d, normalizeConfig c₀ = c

private def halfNormRows {d : ℕ} (rows : Fin d → (Fin 4 → Fin 3)) : Fin d → (Fin 4 → Fin 3) :=
  let r₁ := fun i ↦ firstTraversalRow (rows i)
  let σ := sortPerm (fun i ↦ rowKey (r₁ i))
  fun i ↦ r₁ (σ.symm i)

private lemma halfNormalize_row_eq {d : ℕ} (c : Config d) :
    (halfNormalize c).row = halfNormRows c.row := by
  funext i t
  simp [halfNormalize, halfNormRows, CubeSym.applyConfig_row, firstTraversalRow_def]

private def rowsLeBool {d : ℕ} (r₁ r₂ : Fin d → (Fin 4 → Fin 3)) : Bool :=
  match (List.finRange d).find? (fun i ↦ rowKey (r₁ i) != rowKey (r₂ i)) with
  | none => true
  | some i => rowKey (r₁ i) ≤ rowKey (r₂ i)

private lemma configLe_eq_rowsLeBool {d : ℕ} (c₁ c₂ : Config d) :
    configLe c₁ c₂ = rowsLeBool c₁.row c₂.row := rfl

private lemma swapXY_row_eq {d : ℕ} (c : Config d) (i : Fin d) :
    c.swapXY.row i = ![c.row i 0, c.row i 1, c.row i 3, c.row i 2] := by
  funext t; fin_cases t <;> simp

theorem exists_cubeSym_halfNormalize {d : ℕ} (c : Config d) :
    ∃ g : CubeSym d, halfNormalize c = g.applyConfig c := by
  let g₁ : CubeSym d := CubeSym.mk (Equiv.refl (Fin d)) (fun i ↦ firstTraversalPerm (c.row i))
  let c₁ := g₁.applyConfig c
  let σ := sortPerm (fun i ↦ rowKey (c₁.row i))
  let g₂ : CubeSym d := CubeSym.mk σ (fun _ ↦ Equiv.refl (Fin 3))
  exact ⟨g₂.comp g₁, by simp [halfNormalize, g₁, g₂, c₁, σ]⟩

theorem symEquiv_halfNormalize {d : ℕ} (c : Config d) : SymEquiv c (halfNormalize c) := by
  obtain ⟨g, hg⟩ := exists_cubeSym_halfNormalize c
  rw [hg]
  exact symEquiv_applyConfig g c

theorem symEquiv_normalizeConfig {d : ℕ} (c : Config d) : SymEquiv c (normalizeConfig c) := by
  rw [normalizeConfig]
  split_ifs
  · exact symEquiv_halfNormalize c
  · exact symEquiv_trans (symEquiv_swapXY c) (symEquiv_halfNormalize c.swapXY)

theorem halfNormalize_row_monotone {d : ℕ} (c : Config d) :
    Monotone (fun i ↦ rowKey ((halfNormalize c).row i)) := by
  let c₁ := (CubeSym.mk (Equiv.refl (Fin d)) (fun i ↦ firstTraversalPerm (c.row i))).applyConfig c
  have hm := sortPerm_monotone (fun i ↦ rowKey (c₁.row i))
  intro i₁ i₂ hi
  simpa [halfNormalize, c₁, CubeSym.applyConfig_row] using hm hi

theorem halfNormalize_row_firstTraversal {d : ℕ} (c : Config d) (i : Fin d) :
    firstTraversalRow ((halfNormalize c).row i) = (halfNormalize c).row i := by
  let c₁ := (CubeSym.mk (Equiv.refl (Fin d)) (fun i ↦ firstTraversalPerm (c.row i))).applyConfig c
  let σ := sortPerm (fun i ↦ rowKey (c₁.row i))
  have hrow : (halfNormalize c).row i = firstTraversalRow (c.row (σ.symm i)) := by
    funext t
    simp [halfNormalize, c₁, σ, CubeSym.applyConfig_row, firstTraversalRow_def]
  rw [hrow, firstTraversalRow_idem]

private lemma sorted_eq_of_perm {d : ℕ} (f g : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (hmono_f : Monotone f) (hmono_g : Monotone g) (hperm : ∀ i, g i = f (σ i)) :
    f = g := by
  have hcount : ∀ v : ℕ,
      (Finset.univ.filter (fun i ↦ f i < v)).card =
        (Finset.univ.filter (fun i ↦ g i < v)).card := fun v ↦ by
    refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [hperm] using hi
    · intro i₁ _ i₂ _ h; exact σ.symm.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hperm j).symm ▸ hj⟩, by simp⟩
  funext i
  by_contra hne
  wlog hlt : f i < g i generalizing f g σ hmono_f hmono_g hperm hcount
  · exact this g f σ.symm hmono_g hmono_f (fun j ↦ by simp [hperm])
      (fun v ↦ (hcount v).symm) (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hcard1 : i.1 + 1 ≤ (Finset.univ.filter (fun j ↦ f j < g i)).card := by
    have hsub : Finset.univ.filter (fun j : Fin d ↦ j ≤ i) ⊆
        Finset.univ.filter (fun j ↦ f j < g i) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt (hmono_f hj) hlt
    have hc1 : (Finset.univ.filter (fun j : Fin d ↦ j ≤ i)).card = i.1 + 1 := by
      have : Finset.univ.filter (fun j : Fin d ↦ j ≤ i) = Finset.Iic i := by ext j; simp
      rw [this, Fin.card_Iic]
    exact hc1 ▸ Finset.card_le_card hsub
  have hcard2 : (Finset.univ.filter (fun j ↦ g j < g i)).card ≤ i.1 := by
    have hsub : Finset.univ.filter (fun j ↦ g j < g i) ⊆
        Finset.univ.filter (fun j : Fin d ↦ j < i) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      exact absurd (lt_of_le_of_lt (hmono_g (not_lt.mp hge)) hj) (lt_irrefl _)
    have hc2 : (Finset.univ.filter (fun j ↦ j < i)).card = i.1 := by
      have : Finset.univ.filter (fun j : Fin d ↦ j < i) = Finset.Iio i := by ext j; simp
      rw [this, Fin.card_Iio]
    exact (Finset.card_le_card hsub).trans hc2.le
  rw [hcount (g i)] at hcard1
  omega

theorem halfNormalize_applyConfig {d : ℕ} (g : CubeSym d) (c : Config d) :
    halfNormalize (g.applyConfig c) = halfNormalize c := by
  let h₁ := halfNormalize c
  let h₂ := halfNormalize (g.applyConfig c)
  have hkey_eq : (fun i ↦ rowKey (h₁.row i)) = (fun i ↦ rowKey (h₂.row i)) := by
    let c₁ := (CubeSym.mk (Equiv.refl (Fin d)) (fun k ↦ firstTraversalPerm (c.row k))).applyConfig c
    let σ₁ := sortPerm (fun k ↦ rowKey (c₁.row k))
    let c₂ := (CubeSym.mk (Equiv.refl (Fin d))
      (fun k ↦ firstTraversalPerm ((g.applyConfig c).row k))).applyConfig (g.applyConfig c)
    let σ₂ := sortPerm (fun k ↦ rowKey (c₂.row k))
    let σ := σ₁.symm.trans (g.coordPerm.trans σ₂)
    refine sorted_eq_of_perm _ _ σ.symm (halfNormalize_row_monotone c)
      (halfNormalize_row_monotone (g.applyConfig c)) (fun i ↦ ?_)
    have hr2 : h₂.row i = firstTraversalRow ((g.applyConfig c).row (σ₂.symm i)) := by
      funext t; simp [h₂, halfNormalize, c₂, σ₂, CubeSym.applyConfig_row, firstTraversalRow_def]
    have hr1 : h₁.row (σ.symm i) = firstTraversalRow (c.row (g.coordPerm.symm (σ₂.symm i))) := by
      funext t; simp [h₁, halfNormalize, c₁, σ₁, σ, CubeSym.applyConfig_row, firstTraversalRow_def]
    rw [hr2, hr1, CubeSym.applyConfig_row, firstTraversalRow_perm]
  exact Config.ext_row fun i ↦ rowKey_injective (congrFun hkey_eq.symm i)

theorem halfNormalize_idem {d : ℕ} (c : Config d) :
    halfNormalize (halfNormalize c) = halfNormalize c := by
  obtain ⟨g, h⟩ := exists_cubeSym_halfNormalize c
  conv_lhs => rw [h]
  rw [halfNormalize_applyConfig]

private lemma halfNormalize_halfNormalize_swapXY {d : ℕ} (c : Config d) :
    halfNormalize (halfNormalize c).swapXY = halfNormalize c.swapXY := by
  obtain ⟨g, hg⟩ := exists_cubeSym_halfNormalize c
  rw [hg, CubeSym.applyConfig_swapXY, halfNormalize_applyConfig]

theorem configLe_refl {d : ℕ} (c : Config d) : configLe c c = true := by
  simp only [configLe]
  cases (List.finRange d).find? (fun i ↦ rowKey (c.row i) != rowKey (c.row i)) <;> simp

theorem configLe_total {d : ℕ} (c₁ c₂ : Config d) :
    configLe c₁ c₂ = true ∨ configLe c₂ c₁ = true := by
  have hpred : (fun i : Fin d ↦ rowKey (c₁.row i) != rowKey (c₂.row i)) =
      (fun i : Fin d ↦ rowKey (c₂.row i) != rowKey (c₁.row i)) := by
    funext i; exact bne_comm
  simp only [configLe, hpred]
  cases h : (List.finRange d).find? (fun i ↦ rowKey (c₂.row i) != rowKey (c₁.row i)) with
  | none => exact Or.inl rfl
  | some i => simpa using Nat.le_total (rowKey (c₁.row i)) (rowKey (c₂.row i))

theorem configLe_antisymm {d : ℕ} {c₁ c₂ : Config d}
    (h12 : configLe c₁ c₂ = true) (h21 : configLe c₂ c₁ = true) : c₁ = c₂ := by
  have hpred : (fun i : Fin d ↦ rowKey (c₂.row i) != rowKey (c₁.row i)) =
      (fun i : Fin d ↦ rowKey (c₁.row i) != rowKey (c₂.row i)) := by
    funext i; exact bne_comm
  simp only [configLe, hpred] at h12 h21
  cases h : (List.finRange d).find? (fun i ↦ rowKey (c₁.row i) != rowKey (c₂.row i)) with
  | none =>
    apply Config.ext_row
    intro i
    have hnone := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnone
    exact rowKey_injective hnone
  | some i =>
    have hi := List.find?_some h
    simp only [bne_iff_ne, ne_eq] at hi
    rw [h] at h12 h21
    simp only [decide_eq_true_eq] at h12 h21
    exact absurd (le_antisymm h12 h21) hi

theorem normalizeConfig_idem {d : ℕ} (c : Config d) :
    normalizeConfig (normalizeConfig c) = normalizeConfig c := by
  by_cases h : configLe (halfNormalize c) (halfNormalize c.swapXY) = true
  · have hnc : normalizeConfig c = halfNormalize c := by
      rw [normalizeConfig]; simp [h]
    have h1 : halfNormalize (halfNormalize c) = halfNormalize c := halfNormalize_idem c
    have h2 : halfNormalize (halfNormalize c).swapXY = halfNormalize c.swapXY :=
      halfNormalize_halfNormalize_swapXY c
    rw [hnc, normalizeConfig, h1, h2]
    simp [h]
  · have hnc : normalizeConfig c = halfNormalize c.swapXY := by
      rw [normalizeConfig]; simp [h]
    have h1 : halfNormalize (halfNormalize c.swapXY) = halfNormalize c.swapXY :=
      halfNormalize_idem c.swapXY
    have h2 : halfNormalize (halfNormalize c.swapXY).swapXY = halfNormalize c := by
      simpa using halfNormalize_halfNormalize_swapXY c.swapXY
    have hle : configLe (halfNormalize c.swapXY) (halfNormalize c) = true :=
      (configLe_total (halfNormalize c) (halfNormalize c.swapXY)).resolve_left h
    rw [hnc, normalizeConfig, h1, h2]
    simp [hle]

theorem normalized_iff_eq_normalize {d : ℕ} (c : Config d) :
    c.Normalized ↔ normalizeConfig c = c := by
  constructor
  · rintro ⟨c₀, rfl⟩; exact normalizeConfig_idem c₀
  · intro h; exact ⟨c, h⟩

theorem normalizeConfig_eq_of_symEquiv {d : ℕ} {c₁ c₂ : Config d} (h : SymEquiv c₁ c₂) :
    normalizeConfig c₁ = normalizeConfig c₂ := by
  rw [symEquiv_def] at h
  obtain ⟨g, sw, rfl⟩ := h
  cases sw
  · simp [normalizeConfig, halfNormalize_applyConfig]
  · simp only [↓reduceIte]
    have hA : halfNormalize (g.applyConfig c₁.swapXY) = halfNormalize c₁.swapXY :=
      halfNormalize_applyConfig g c₁.swapXY
    have hB : halfNormalize (g.applyConfig c₁.swapXY).swapXY = halfNormalize c₁ := by
      rw [CubeSym.applyConfig_swapXY, Config.swapXY_swapXY, halfNormalize_applyConfig]
    rw [normalizeConfig, normalizeConfig, hA, hB]
    by_cases h1 : configLe (halfNormalize c₁) (halfNormalize c₁.swapXY) = true
    · by_cases h2 : configLe (halfNormalize c₁.swapXY) (halfNormalize c₁) = true
      · simp [configLe_antisymm h1 h2]
      · simp [h1, h2]
    · have h2 : configLe (halfNormalize c₁.swapXY) (halfNormalize c₁) = true :=
        (configLe_total _ _).resolve_left h1
      simp [h1, h2]

theorem symEquiv_iff_normalizeConfig_eq {d : ℕ} (c₁ c₂ : Config d) :
    SymEquiv c₁ c₂ ↔ normalizeConfig c₁ = normalizeConfig c₂ :=
  ⟨normalizeConfig_eq_of_symEquiv, fun h ↦
    symEquiv_trans (symEquiv_normalizeConfig c₁) (h ▸ symEquiv_symm (symEquiv_normalizeConfig c₂))⟩

theorem normalized_iff_row_prop {d : ℕ} (c : Config d) :
    c.Normalized ↔
      (∀ i, firstTraversalRow (c.row i) = c.row i) ∧
        Monotone (fun i ↦ rowKey (c.row i)) ∧
        configLe c (halfNormalize c.swapXY) = true := by
  constructor
  · intro hn
    have hnorm : normalizeConfig c = c := (normalized_iff_eq_normalize c).mp hn
    have hhalf : halfNormalize c = c := by
      have hnorm' := hnorm
      rw [normalizeConfig] at hnorm'
      split_ifs at hnorm'
      · exact hnorm'
      · rw [← hnorm', halfNormalize_idem]
    have hle : configLe c (halfNormalize c.swapXY) = true := by
      have hnorm' := hnorm
      rw [normalizeConfig] at hnorm'
      split_ifs at hnorm' with h
      · have hsw := halfNormalize_halfNormalize_swapXY c
        rw [hhalf] at h hsw
        simpa [hsw] using h
      · rw [hnorm']
        exact configLe_refl c
    refine ⟨fun i ↦ ?_, ?_, hle⟩
    · have := halfNormalize_row_firstTraversal c i
      rwa [hhalf] at this
    · have := halfNormalize_row_monotone c
      rwa [hhalf] at this
  · rintro ⟨hft, hmono, hle⟩
    have hhalf : halfNormalize c = c := by
      let c₁ :=
        (CubeSym.mk (Equiv.refl (Fin d)) (fun i ↦ firstTraversalPerm (c.row i))).applyConfig c
      have hc₁ : c₁ = c := by
        apply Config.ext_row
        intro i
        have hi : c₁.row i = firstTraversalRow (c.row i) := by
          funext t; simp [c₁, CubeSym.applyConfig_row, firstTraversalRow_def]
        exact hi.trans (hft i)
      let σ := sortPerm (fun i ↦ rowKey (c₁.row i))
      have hkey : (fun i ↦ rowKey ((halfNormalize c).row i)) = (fun i ↦ rowKey (c.row i)) := by
        refine sorted_eq_of_perm _ _ σ (halfNormalize_row_monotone c) hmono (fun i ↦ ?_)
        have hrow : (halfNormalize c).row (σ i) = c₁.row i := by
          funext t; simp [halfNormalize, c₁, σ, CubeSym.applyConfig_row]
        rw [hrow, hc₁]
      exact Config.ext_row fun i ↦ rowKey_injective (congrFun hkey i)
    rw [normalized_iff_eq_normalize, normalizeConfig, hhalf]
    simp [hle]

/-- Worked $4 \times 4$ normalization example from Section 2.2 (`main.tex:327-363`). -/
def workedExampleInput : Config 4 where
  a := ![2, 2, 0, 1]
  b := ![0, 2, 1, 1]
  x := ![2, 0, 1, 1]
  y := ![1, 0, 2, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

/-- Expected normalized $4 \times 4$ matrix `C` from Section 2.2 (`main.tex:354`). -/
def workedExampleNormalized : Config 4 where
  a := ![0, 0, 0, 0]
  b := ![0, 0, 1, 1]
  x := ![0, 1, 0, 1]
  y := ![0, 1, 2, 2]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem workedExample_normalize :
    normalizeConfig workedExampleInput = workedExampleNormalized := by
  let rIn : Fin 4 → Fin 4 → Fin 3 :=
    ![![2, 0, 2, 1], ![2, 2, 0, 0], ![0, 1, 1, 2], ![1, 1, 1, 1]]
  let rSwap : Fin 4 → Fin 4 → Fin 3 :=
    ![![2, 0, 1, 2], ![2, 2, 0, 0], ![0, 1, 2, 1], ![1, 1, 1, 1]]
  let rOut : Fin 4 → Fin 4 → Fin 3 :=
    ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 2], ![0, 1, 1, 2]]
  have hrIn : workedExampleInput.row = rIn := by
    funext i t; fin_cases i <;> fin_cases t <;> simp [workedExampleInput, rIn]
  have hrSwap : workedExampleInput.swapXY.row = rSwap := by
    funext i t; fin_cases i <;> fin_cases t <;> simp [workedExampleInput, rSwap]
  have hrOut : workedExampleNormalized.row = rOut := by
    funext i t; fin_cases i <;> fin_cases t <;> simp [workedExampleNormalized, rOut]
  have hle : rowsLeBool (halfNormRows rIn) (halfNormRows rSwap) = true := by decide
  have hres : halfNormRows rIn = rOut := by
    funext i t; revert i t; decide
  apply Config.ext_row
  rw [normalizeConfig, configLe_eq_rowsLeBool, halfNormalize_row_eq, halfNormalize_row_eq,
    hrIn, hrSwap, hle]
  simp only [↓reduceIte]
  rw [halfNormalize_row_eq, hrIn, hres, hrOut]
  intro i; rfl

end RowSortingAndNormalize

end Papers.arxiv_2406_00401
