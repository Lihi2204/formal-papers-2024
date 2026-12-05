module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06559.PrimaryCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Down-Step Reduction and Primary Subspace Enumeration (Theorem 3.5)

Formalization of the down-step reduction (`s_{t+1} = D`) and the full proof of Theorem 3.5 from
Section 3 of Jonathan D. Farley and Murali K. Srinivasan, *"Subspaces, subsets, and Motzkin paths"*
(`arXiv:2407.06559`): for any finite field $F$ of cardinality $q = |F|$ and any closed Motzkin path
$P \in \mathcal{M}(n)$, the number of primary subspaces $X \le F^n$ with $\Psi(X) = P$ equals
$(q - 1)^{|P|} w(P, q)$.

## Main declarations

- `downStepCardEq`: reduction of primary subspace counting at the first non-up step when that step
  is `.down` (`s_{t+1} = D`).
- `card_primary_psiPath_eq`, `fintypeCard_primary_psiPath_eq`, `natCard_primary_psiPath_eq`:
  Theorem 3.5 in `Finset.card`, `Fintype.card`, and `Nat.card` forms.

## Source correspondence (`bp.tex`, Section 3)

- Lines 1133–1186 (`\label{bpb}`, case (ii) and full induction): `downStepCardEq`,
  `card_primary_psiPath_eq`, `fintypeCard_primary_psiPath_eq`, `natCard_primary_psiPath_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_06559

open scoped Finset Matrix

/-! ### Row/Column Embeddings and Down-Step Matrix Operations -/

section DownEmbeddings

private def predFin {m : ℕ} (j₀ c : Fin (m + 1)) (hc : c ≠ j₀) : Fin m :=
  if h : c.val < j₀.val then ⟨c.val, by omega⟩
  else ⟨c.val - 1, by have := c.isLt; have := Fin.val_ne_of_ne hc; omega⟩

private lemma succAbove_predFin {m : ℕ} (j₀ c : Fin (m + 1)) (hc : c ≠ j₀) :
    j₀.succAbove (predFin j₀ c hc) = c := by
  ext; simp only [predFin, Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; rw [Fin.lt_def] at h2; simp at h2; omega
  · exfalso; rw [Fin.lt_def] at h2; simp at h2; omega
  · have := Fin.val_ne_of_ne hc; simp; omega

private lemma predFin_succAbove {m : ℕ} (j₀ : Fin (m + 1)) (i : Fin m) :
    predFin j₀ (j₀.succAbove i) (Fin.succAbove_ne j₀ i) = i :=
  j₀.succAbove_right_injective (succAbove_predFin j₀ (j₀.succAbove i) _)

private def colEmbed {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    (c' : Fin m') : Fin (m' + 2) :=
  (⟨t' + 1, ht'⟩ : Fin (m' + 2)).succAbove ((⟨j_row.val, by omega⟩ : Fin (m' + 1)).succAbove c')

private lemma colEmbed_strictMono {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1)) :
    StrictMono (colEmbed ht' j_row) := fun _ _ h ↦
  (Fin.succAbove_lt_succAbove_iff).mpr ((Fin.succAbove_lt_succAbove_iff).mpr h)

private lemma succAbove_val_eq {m n : ℕ} {p : Fin (m + 1)} {q : Fin (n + 1)}
    {i : Fin m} {j : Fin n} (hpq : p.val = q.val) (hij : i.val = j.val) :
    (p.succAbove i).val = (q.succAbove j).val := by
  dsimp [Fin.succAbove]; split_ifs with h1 h2 h2
  · exact hij
  · exfalso; rw [Fin.lt_def, Fin.val_castSucc] at h1 h2; omega
  · exfalso; rw [Fin.lt_def, Fin.val_castSucc] at h1 h2; omega
  · exact congrArg (· + 1) hij

private lemma succAbove_j₀_jrow {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1)) :
    (⟨t' + 1, ht'⟩ : Fin (m' + 2)).succAbove ⟨j_row.val, by omega⟩ = ⟨j_row.val, by omega⟩ :=
  Fin.ext (by rw [Fin.succAbove_of_castSucc_lt _ (⟨j_row.val, by omega⟩ : Fin (m' + 1))
    (Fin.mk_lt_mk.mpr j_row.isLt)]; rfl)

private lemma colEmbed_ne_jrow {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    (c' : Fin m') : colEmbed ht' j_row c' ≠ ⟨j_row.val, by omega⟩ := fun heq ↦
  Fin.succAbove_ne _ c' (Fin.succAbove_right_injective
    (heq.trans (succAbove_j₀_jrow ht' j_row).symm))

private lemma colEmbed_ne_j₀ {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    (c' : Fin m') : colEmbed ht' j_row c' ≠ ⟨t' + 1, ht'⟩ := Fin.succAbove_ne _ _

private lemma exists_colEmbed_eq {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    {c : Fin (m' + 2)} (hc1 : c ≠ ⟨j_row.val, by omega⟩) (hc2 : c ≠ ⟨t' + 1, ht'⟩) :
    ∃ c' : Fin m', colEmbed ht' j_row c' = c := by
  obtain ⟨c₁, rfl⟩ := Fin.exists_succAbove_eq hc2
  obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq
    (fun h ↦ hc1 (h ▸ succAbove_j₀_jrow ht' j_row) : c₁ ≠ ⟨j_row.val, by omega⟩)
  exact ⟨c', rfl⟩

private lemma colEmbed_lt_eq {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    {c' : Fin m'} (hc' : c'.val < t') :
    (colEmbed ht' j_row c').val = (j_row.succAbove ⟨c'.val, by omega⟩).val := by
  dsimp only [colEmbed]
  have hval : ((⟨j_row.val, by omega⟩ : Fin (m' + 1)).succAbove c').val ≤ c'.val + 1 := by
    dsimp [Fin.succAbove]; split_ifs <;> simp
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega)), Fin.val_castSucc]
  exact succAbove_val_eq rfl rfl

private lemma colEmbed_val_lt {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    {c' : Fin m'} (hc' : c'.val < t') : (colEmbed ht' j_row c').val < t' + 1 := by
  rw [colEmbed_lt_eq ht' j_row hc']; exact (j_row.succAbove ⟨c'.val, by omega⟩).isLt

private lemma colEmbed_of_ge {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    {c' : Fin m'} (hc' : t' ≤ c'.val) : (colEmbed ht' j_row c').val = c'.val + 2 := by
  dsimp only [colEmbed]
  rw [Fin.succAbove_of_le_castSucc (⟨j_row.val, by omega⟩ : Fin (m' + 1)) c'
      (Fin.le_def.mpr (by change j_row.val ≤ c'.val; have := j_row.isLt; omega)),
    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change t' + 1 ≤ c'.val + 1; omega))]; rfl

private def colPred {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    (c : Fin (m' + 2)) (hc1 : c ≠ ⟨j_row.val, by omega⟩) (hc2 : c ≠ ⟨t' + 1, ht'⟩) : Fin m' :=
  have := j_row.isLt; have := c.isLt
  have h1 : c.val ≠ j_row.val := Fin.val_ne_of_ne hc1
  have h2 : c.val ≠ t' + 1 := Fin.val_ne_of_ne hc2
  if hlt1 : c.val < j_row.val then ⟨c.val, by omega⟩
  else if hlt2 : c.val < t' + 1 then ⟨c.val - 1, by omega⟩ else ⟨c.val - 2, by omega⟩

private lemma colEmbed_colPred {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    (c : Fin (m' + 2)) (hc1 : c ≠ ⟨j_row.val, by omega⟩) (hc2 : c ≠ ⟨t' + 1, ht'⟩) :
    colEmbed ht' j_row (colPred ht' j_row c hc1 hc2) = c := by
  have := j_row.isLt; have := c.isLt
  have hne1 : c.val ≠ j_row.val := Fin.val_ne_of_ne hc1
  have hne2 : c.val ≠ t' + 1 := Fin.val_ne_of_ne hc2
  ext; dsimp only [colPred]; split_ifs with h1 h2
  · rw [colEmbed_lt_eq ht' j_row (by simp; omega),
      Fin.succAbove_of_castSucc_lt j_row _ (Fin.mk_lt_mk.mpr h1)]; rfl
  · rw [colEmbed_lt_eq ht' j_row (by simp; omega), Fin.succAbove_of_le_castSucc j_row _
      (Fin.le_def.mpr (by change j_row.val ≤ c.val - 1; omega))]; simp; omega
  · rw [colEmbed_of_ge ht' j_row (by simp; omega)]; simp; omega

private lemma colPred_colEmbed {m' t' : ℕ} (ht' : t' + 1 < m' + 2) (j_row : Fin (t' + 1))
    (c' : Fin m') :
    colPred ht' j_row (colEmbed ht' j_row c')
      (colEmbed_ne_jrow ht' j_row c') (colEmbed_ne_j₀ ht' j_row c') = c' :=
  (colEmbed_strictMono ht' j_row).injective (colEmbed_colPred ht' j_row _ _ _)

private def rowEmbed {k t' : ℕ} (htk : t' + 1 ≤ k) (j_row : Fin (t' + 1))
    (i' : Fin (k - 1)) : Fin k :=
  ((⟨j_row.val, by omega⟩ : Fin ((k - 1) + 1)).succAbove i').cast (by omega)

private lemma rowEmbed_strictMono {k t' : ℕ} (htk : t' + 1 ≤ k) (j_row : Fin (t' + 1)) :
    StrictMono (rowEmbed htk j_row) := fun _ _ h ↦ (Fin.succAbove_lt_succAbove_iff).mpr h

private lemma rowEmbed_ne {k t' : ℕ} (htk : t' + 1 ≤ k) (j_row : Fin (t' + 1)) (i' : Fin (k - 1)) :
    rowEmbed htk j_row i' ≠ ⟨j_row.val, by omega⟩ := fun heq ↦
  Fin.succAbove_ne (⟨j_row.val, by omega⟩ : Fin ((k - 1) + 1)) i'
    (Fin.ext (by simpa [rowEmbed] using congrArg Fin.val heq))

private lemma exists_rowEmbed_eq {k t' : ℕ} (htk : t' + 1 ≤ k) (j_row : Fin (t' + 1))
    {r : Fin k} (hr : r ≠ ⟨j_row.val, by omega⟩) :
    ∃ i' : Fin (k - 1), rowEmbed htk j_row i' = r := by
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq
    (fun h ↦ hr (Fin.ext (by simpa using congrArg Fin.val h)) :
      r.cast (by omega : k = (k - 1) + 1) ≠ ⟨j_row.val, by omega⟩)
  exact ⟨i', Fin.ext (by simpa [rowEmbed] using congrArg Fin.val hi')⟩

private lemma rowEmbed_lt_eq {k t' : ℕ} (htk : t' + 1 ≤ k) (j_row : Fin (t' + 1))
    {i' : Fin (k - 1)} (hi' : i'.val < t') :
    (rowEmbed htk j_row i').val = (j_row.succAbove ⟨i'.val, by omega⟩).val :=
  succAbove_val_eq (p := (⟨j_row.val, by omega⟩ : Fin ((k - 1) + 1))) (j := ⟨i'.val, by omega⟩)
    rfl rfl

private lemma rowEmbed_of_ge {k t' : ℕ} (htk : t' + 1 ≤ k) (j_row : Fin (t' + 1))
    {i' : Fin (k - 1)} (hi' : t' ≤ i'.val) : (rowEmbed htk j_row i').val = i'.val + 1 := by
  dsimp only [rowEmbed, Fin.val_cast]
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change j_row.val ≤ i'.val; omega))]; rfl

private noncomputable def lastOneIdx {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {t : ℕ} (a : NormalizedLastOne F t) : Fin t := (existsUnique_lastOne_index a).exists.choose

private lemma lastOneIdx_apply {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {t : ℕ} (a : NormalizedLastOne F t) : a.1 (lastOneIdx a) = 1 :=
  (existsUnique_lastOne_index a).exists.choose_spec.1

private lemma lastOneIdx_gt {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {t : ℕ} (a : NormalizedLastOne F t) {i : Fin t} (hi : lastOneIdx a < i) : a.1 i = 0 :=
  (existsUnique_lastOne_index a).exists.choose_spec.2 i hi

private noncomputable def downDel {F : Type*} {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (htk : t' + 1 ≤ k) (j_row : Fin (t' + 1)) (M : Matrix (Fin k) (Fin (m' + 2)) F) :
    Matrix (Fin (k - 1)) (Fin m') F :=
  Matrix.of fun i' c' ↦ M (rowEmbed htk j_row i') (colEmbed ht' j_row c')

private noncomputable def downIns {F : Type*} [Field F] {k' m' t' : ℕ}
    (ht' : t' + 1 < m' + 2) (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F) :
    Matrix (Fin (k' + 1)) (Fin (m' + 2)) F :=
  let _ := Classical.propDecidable
  Matrix.of fun r c ↦
    if hr : r = ⟨j_row.val, Nat.lt_of_lt_of_le j_row.isLt (Nat.succ_le_succ htk')⟩ then
      if c = ⟨j_row.val, Nat.lt_trans j_row.isLt ht'⟩ then 1
      else if c = ⟨t' + 1, ht'⟩ then v j_row
      else if hc : t' + 2 ≤ c.val then
        ∑ i : Fin t', (-a.1 (j_row.succAbove i)) *
          M' ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk'⟩
            ⟨c.val - 2, Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_add_left 2 t') hc)
              (Nat.lt_of_lt_of_eq c.isLt (Nat.add_comm m' 2))⟩
      else 0
    else if hc1 : c = ⟨j_row.val, Nat.lt_trans j_row.isLt ht'⟩ then 0
    else if hc2 : c = ⟨t' + 1, ht'⟩ then if hr_lt : r.val < t' + 1 then v ⟨r.val, hr_lt⟩ else 0
    else M' (predFin ⟨j_row.val, Nat.lt_of_lt_of_le j_row.isLt (Nat.succ_le_succ htk')⟩ r hr)
      (colPred ht' j_row c hc1 hc2)

private lemma downIns_rins_cins {F : Type*} [Field F] {k' m' t' : ℕ}
    (ht' : t' + 1 < m' + 2) (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F) :
    downIns ht' htk' a j_row v M' ⟨j_row.val, by omega⟩ ⟨j_row.val, by omega⟩ = 1 := by
  simp [downIns]

private lemma downIns_rins_j₀ {F : Type*} [Field F] {k' m' t' : ℕ}
    (ht' : t' + 1 < m' + 2) (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F) :
    downIns ht' htk' a j_row v M' ⟨j_row.val, by omega⟩ ⟨t' + 1, ht'⟩ = v j_row := by
  simp [downIns, show (⟨t' + 1, ht'⟩ : Fin (m' + 2)) ≠ ⟨j_row.val, by omega⟩ from
    fun h ↦ by have := Fin.mk.inj h; have := j_row.isLt; omega]

private lemma downIns_rins_colEmbed {F : Type*} [Field F] {k' m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1)) (j_row : Fin (t' + 1))
    (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F) (c' : Fin m') :
    downIns ht' htk' a j_row v M' ⟨j_row.val, by omega⟩ (colEmbed ht' j_row c') =
      if c'.val < t' then 0
      else ∑ i : Fin t', (-a.1 (j_row.succAbove i)) * M' ⟨i.val, by omega⟩ c' := by
  dsimp only [downIns, Matrix.of_apply]
  rw [dite_eq_left rfl, ite_eq_right (colEmbed_ne_jrow ht' j_row c'),
    ite_eq_right (colEmbed_ne_j₀ ht' j_row c')]
  by_cases hc' : c'.val < t'
  · have := colEmbed_val_lt ht' j_row hc'; rw [dite_eq_right (by omega), ite_eq_left hc']
  · have hge := colEmbed_of_ge ht' j_row (not_lt.mp hc')
    rw [dite_eq_left (by omega), ite_eq_right hc']
    exact Finset.sum_congr rfl fun i _ ↦ by congr 2; exact Fin.ext (by simp [hge])

private lemma downIns_succAbove_cins {F : Type*} [Field F] {k' m' t' : ℕ}
    (ht' : t' + 1 < m' + 2) (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F) (i' : Fin k') :
    downIns ht' htk' a j_row v M' ((⟨j_row.val, by omega⟩ : Fin (k' + 1)).succAbove i')
      ⟨j_row.val, by omega⟩ = 0 := by
  dsimp only [downIns, Matrix.of_apply]
  rw [dite_eq_right (Fin.succAbove_ne _ i'), dite_eq_left rfl]

private lemma downIns_succAbove_j₀ {F : Type*} [Field F] {k' m' t' : ℕ}
    (ht' : t' + 1 < m' + 2) (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F) (i' : Fin k') :
    downIns ht' htk' a j_row v M' ((⟨j_row.val, by omega⟩ : Fin (k' + 1)).succAbove i')
      ⟨t' + 1, ht'⟩ = if hi' : ((⟨j_row.val, by omega⟩ : Fin (k' + 1)).succAbove i').val < t' + 1
      then v ⟨_, hi'⟩ else 0 := by
  have hne : (⟨t' + 1, ht'⟩ : Fin (m' + 2)) ≠ ⟨j_row.val, by omega⟩ :=
    fun h ↦ by have := Fin.mk.inj h; have := j_row.isLt; omega
  dsimp only [downIns, Matrix.of_apply]
  rw [dite_eq_right (Fin.succAbove_ne _ i'), dite_eq_right hne, dite_eq_left rfl]; split_ifs <;> rfl

private lemma downIns_succAbove_colEmbed {F : Type*} [Field F] {k' m' t' : ℕ}
    (ht' : t' + 1 < m' + 2) (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F)
    (i' : Fin k') (c' : Fin m') :
    downIns ht' htk' a j_row v M' ((⟨j_row.val, by omega⟩ : Fin (k' + 1)).succAbove i')
      (colEmbed ht' j_row c') = M' i' c' := by
  dsimp only [downIns, Matrix.of_apply]; rw [dite_eq_right (Fin.succAbove_ne _ i'),
    dite_eq_right (colEmbed_ne_jrow ht' j_row c'), dite_eq_right (colEmbed_ne_j₀ ht' j_row c'),
    predFin_succAbove, colPred_colEmbed]

private lemma downDel_downIns {F : Type*} [Field F] {k' m' t' : ℕ}
    (ht' : t' + 1 < m' + 2) (htk' : t' ≤ k') (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k') (Fin m') F) :
    downDel ht' (by omega : t' + 1 ≤ k' + 1) j_row (downIns ht' htk' a j_row v M') = M' := by
  ext i' c'; exact downIns_succAbove_colEmbed ht' htk' a j_row v M' i' c'

end DownEmbeddings

/-! ### RREF, Section Ranks, and Essential Columns Under Down-Step Deletion & Insertion -/

section DownStepRrefAndEssential

private lemma downDel_rref {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (j_row : Fin (t' + 1)) {M : Matrix (Fin k) (Fin (m' + 2)) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hpiv_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j)
    (hnp_j₀ : ¬ IsPivotCol M ⟨t' + 1, ht'⟩) :
    ∃ (htk : t' + 1 ≤ k) (hM' : (downDel ht' htk j_row M).IsReducedRowEchelon)
      (hM'0 : ∀ i', downDel ht' htk j_row M i' ≠ 0),
      (∀ c' : Fin m', IsPivotCol (downDel ht' htk j_row M) c' ↔
        IsPivotCol M (colEmbed ht' j_row c')) ∧
      (∀ i' : Fin (k - 1), colEmbed ht' j_row (matrixPivotCol hM'.isRowEchelon hM'0 i') =
        matrixPivotCol hM.isRowEchelon hM0 (rowEmbed htk j_row i')) ∧
      (∀ i' : Fin (k - 1), (hi' : i'.val < t') →
        matrixPivotCol hM'.isRowEchelon hM'0 i' = ⟨i'.val, by omega⟩) := by
  obtain ⟨htk, hpref⟩ := pivotCol_prefix_eq hM hM0 (by omega : t' + 1 ≤ m' + 2) hpiv_lt
  have hge := (pivotCol_ge_lt_and_sectionRows_eq hM hM0 ht' hpiv_lt hnp_j₀).1
  let M' := downDel ht' htk j_row M; let p := matrixPivotCol hM.isRowEchelon hM0
  have hp_ne1 : ∀ i' : Fin (k - 1),
      p (rowEmbed htk j_row i') ≠ ⟨j_row.val, by omega⟩ := fun i' heq ↦ by
    by_cases hr : (rowEmbed htk j_row i').val < t' + 1
    · exact rowEmbed_ne htk j_row i'
        (Fin.ext ((congrArg Fin.val (hpref _ hr)).symm.trans (congrArg Fin.val heq)))
    · have hgt : t' + 1 < (p (rowEmbed htk j_row i')).val := hge _ (not_lt.mp hr)
      have heq_val : (p (rowEmbed htk j_row i')).val = j_row.val := congrArg Fin.val heq
      have := j_row.isLt; omega
  have hp_ne2 : ∀ i' : Fin (k - 1), p (rowEmbed htk j_row i') ≠ ⟨t' + 1, ht'⟩ := fun i' h ↦
    hnp_j₀ ((isPivotCol_iff_mem_range hM.isRowEchelon hM0 _).mpr ⟨rowEmbed htk j_row i', h⟩)
  let p' : Fin (k - 1) → Fin m' :=
    fun i' ↦ colPred ht' j_row (p (rowEmbed htk j_row i')) (hp_ne1 i') (hp_ne2 i')
  have hcol_p' : ∀ i', colEmbed ht' j_row (p' i') = p (rowEmbed htk j_row i') :=
    fun i' ↦ colEmbed_colPred ht' j_row _ _ _
  have hp'_mono : StrictMono p' := fun i₁ i₂ h ↦ by
    rw [← (colEmbed_strictMono ht' j_row).lt_iff_lt, hcol_p', hcol_p']
    exact strictMono_matrixPivotCol hM.isRowEchelon hM0 (rowEmbed_strictMono htk j_row h)
  have hp'_lead : ∀ i' : Fin (k - 1), M'.IsLeadingEntry i' (p' i') := fun i' ↦ by
    refine ⟨fun c' hc' ↦ (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _).1 _
      (by change colEmbed ht' j_row c' < p (rowEmbed htk j_row i')
          rw [← hcol_p']; exact colEmbed_strictMono ht' j_row hc'), ?_⟩
    change M (rowEmbed htk j_row i') (colEmbed ht' j_row (p' i')) ≠ 0
    rw [hcol_p']; exact (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _).2
  have hM' : M'.IsReducedRowEchelon := by
    refine isReducedRowEchelon_of_isLeadingEntry p' hp'_mono hp'_lead
      (fun i' ↦ ?_) (fun i₁ i₂ hi ↦ ?_)
    · change M (rowEmbed htk j_row i') (colEmbed ht' j_row (p' i')) = 1
      rw [hcol_p']; exact hM.eq_one (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _)
    · change M (rowEmbed htk j_row i₁) (colEmbed ht' j_row (p' i₂)) = 0
      rw [hcol_p']; exact hM.eq_zero (rowEmbed_strictMono htk j_row hi)
        (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _)
  have hM'0 : ∀ i', M' i' ≠ 0 := fun i' ↦ (hp'_lead i').row_ne_zero
  have hp'_eq : matrixPivotCol hM'.isRowEchelon hM'0 = p' :=
    (eq_matrixPivotCol_of_isLeadingEntry hM'.isRowEchelon hM'0 hp'_lead).symm
  refine ⟨htk, hM', hM'0, fun c' ↦ ?_, fun i' ↦ hp'_eq ▸ hcol_p' i', fun i' hi' ↦ ?_⟩
  · rw [isPivotCol_iff_mem_range hM'.isRowEchelon hM'0,
      isPivotCol_iff_mem_range hM.isRowEchelon hM0, hp'_eq]
    refine ⟨fun ⟨i', hi'⟩ ↦ ⟨rowEmbed htk j_row i', hi' ▸ (hcol_p' i').symm⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    have hr_ne : r ≠ ⟨j_row.val, by omega⟩ := fun heq ↦ by
      rw [heq] at hr; have hp_eq := hpref ⟨j_row.val, by omega⟩ (by simp; omega)
      exact colEmbed_ne_jrow ht' j_row c' ((hr.symm.trans hp_eq).trans (Fin.ext rfl))
    obtain ⟨i', rfl⟩ := exists_rowEmbed_eq htk j_row hr_ne
    exact ⟨i', (colEmbed_strictMono ht' j_row).injective ((hcol_p' i').trans hr)⟩
  · rw [hp'_eq]; apply (colEmbed_strictMono ht' j_row).injective; rw [hcol_p']
    have hr_lt : (rowEmbed htk j_row i').val < t' + 1 := by
      rw [rowEmbed_lt_eq htk j_row hi']; exact (j_row.succAbove ⟨i'.val, hi'⟩).isLt
    dsimp only [p]; rw [hpref _ hr_lt]; ext
    rw [colEmbed_lt_eq ht' j_row hi', rowEmbed_lt_eq htk j_row hi']

private lemma sectionRows_downDel_ge {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (j_row : Fin (t' + 1)) {M : Matrix (Fin k) (Fin (m' + 2)) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hpiv_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j)
    (hnp_j₀ : ¬ IsPivotCol M ⟨t' + 1, ht'⟩)
    (htk : t' + 1 ≤ k) (hM' : (downDel ht' htk j_row M).IsReducedRowEchelon)
    (hM'0 : ∀ i', downDel ht' htk j_row M i' ≠ 0)
    (hp_rel : ∀ i' : Fin (k - 1), colEmbed ht' j_row (matrixPivotCol hM'.isRowEchelon hM'0 i') =
      matrixPivotCol hM.isRowEchelon hM0 (rowEmbed htk j_row i'))
    (hp_lt' : ∀ i' : Fin (k - 1), (hi' : i'.val < t') →
      matrixPivotCol hM'.isRowEchelon hM'0 i' = ⟨i'.val, by omega⟩)
    {c' : Fin m'} (hc' : t' ≤ c'.val) :
    sectionRows M (colEmbed ht' j_row c') = sectionRows (downDel ht' htk j_row M) c' + 1 ∧
      t' ≤ sectionRows (downDel ht' htk j_row M) c' := by
  classical
  let M' := downDel ht' htk j_row M; let c := colEmbed ht' j_row c'
  let p := matrixPivotCol hM.isRowEchelon hM0; let p' := matrixPivotCol hM'.isRowEchelon hM'0
  let rj : Fin k := ⟨j_row.val, by have := j_row.isLt; omega⟩
  have hpref := (pivotCol_prefix_eq hM hM0 (by omega : t' + 1 ≤ m' + 2) hpiv_lt).2
  have hrj_le : p rj ≤ c := by
    have hp_rj := hpref rj (by change j_row.val < t' + 1; exact j_row.isLt)
    change p rj = _ at hp_rj; rw [hp_rj]; change j_row.val ≤ c.val
    rw [colEmbed_of_ge ht' j_row hc']; have := j_row.isLt; omega
  have hrj_mem : rj ∈ Finset.univ.filter fun r : Fin k ↦ p r ≤ c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj_le⟩
  rw [sectionRows_eq_card_le hM.isRowEchelon hM0 c,
    sectionRows_eq_card_le hM'.isRowEchelon hM'0 c', ← Finset.card_erase_add_one hrj_mem]
  have hcard_eq : (Finset.univ.filter fun i' : Fin (k - 1) ↦ p' i' ≤ c').card =
      ((Finset.univ.filter fun r : Fin k ↦ p r ≤ c).erase rj).card := by
    refine Finset.card_bij (fun i' _ ↦ rowEmbed htk j_row i') (fun i' hi' ↦ ?_)
      (fun _ _ _ _ h ↦ (rowEmbed_strictMono htk j_row).injective h) (fun r hr ↦ ?_)
    · rw [Finset.mem_filter] at hi'; rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨rowEmbed_ne htk j_row i', Finset.mem_univ _, ?_⟩
      change matrixPivotCol hM.isRowEchelon hM0 (rowEmbed htk j_row i') ≤ colEmbed ht' j_row c'
      rw [← hp_rel i']; exact (colEmbed_strictMono ht' j_row).monotone hi'.2
    · rw [Finset.mem_erase, Finset.mem_filter] at hr
      obtain ⟨i', rfl⟩ := exists_rowEmbed_eq htk j_row hr.1
      refine ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← (colEmbed_strictMono ht' j_row).le_iff_le, hp_rel i']; exact hr.2.2
  refine ⟨by rw [hcard_eq], ?_⟩
  rcases Nat.eq_zero_or_pos t' with rfl | ht'_pos
  · exact Nat.zero_le _
  · have hmem_last : p' ⟨t' - 1, by omega⟩ ≤ c' := by
      have hp_last := hp_lt' ⟨t' - 1, by omega⟩ (by simp; omega)
      change p' ⟨t' - 1, by omega⟩ = _ at hp_last; rw [hp_last]; change t' - 1 ≤ c'.val; omega
    have hlt_card :=
      (val_lt_sectionRows_iff hM'.isRowEchelon hM'0 c' ⟨t' - 1, by omega⟩).mpr hmem_last
    rw [sectionRows_eq_card_le hM'.isRowEchelon hM'0 c'] at hlt_card
    change t' - 1 < _ at hlt_card; omega

private lemma isEssential_of_linearIndependent_cols {F : Type*} [Field F] {k n t w : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (_hM : M.IsRowEchelon) (_hM0 : ∀ i, M i ≠ 0)
    {c : Fin n} (hpiv : IsPivotCol M c) (htk : t ≤ k) (hct : c.val < t)
    (hrows : sectionRows M c = c.val + 1) (cols : Fin w → Fin n) (hcols : ∀ d : Fin w, c < cols d)
    (hli : LinearIndependent F (Matrix.of fun (i : Fin t) (d : Fin w) ↦
      M ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk⟩ (cols d)).row) :
    IsEssential M c := by
  rw [isEssential_iff_of_isPivotCol hpiv]; intro hmem
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  let A : Matrix (Fin t) (Fin w) F := Matrix.of fun i d ↦
    M ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk⟩ (cols d)
  let g : Fin t → F := fun i ↦
    if i.val = c.val then -1 else if hi : i.val < c.val then β ⟨i.val, by omega⟩ else 0
  have hsum : ∑ i : Fin t, g i • A.row i = 0 := by
    ext d; obtain ⟨d₁, hd₁⟩ := (lt_iff_exists_tailCol c (cols d)).mp (hcols d)
    have hval := congrFun hβ d₁
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      A, Matrix.row_def, Matrix.of_apply] at hval ⊢
    have hlast : sectionLastRow M c d₁ = M ⟨c.val, Nat.lt_of_lt_of_le hct htk⟩ (cols d) := by
      rw [sectionLastRow_def, dite_eq_left (by omega), sectionMatrix_apply, hd₁]
      congr 1; exact Fin.ext (by simp [hrows])
    rw [hlast] at hval
    have hsum_lt : (∑ i : Fin t, g i * M ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk⟩ (cols d)) =
        (-1) * M ⟨c.val, Nat.lt_of_lt_of_le hct htk⟩ (cols d) + ∑ i : Fin (sectionRows M c - 1),
          β i * sectionMatrix M c ⟨i.val, by have := i.isLt; omega⟩ d₁ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨c.val, hct⟩ : Fin t))]
      congr 1
      · simp [g]
      · refine Finset.sum_bij_ne_zero (fun i hi hnz ↦ ⟨i.val, by
            have hne := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
            have hlt : i.val < c.val := by by_contra h; simp [g, hne, h] at hnz
            omega⟩) (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ hi ↦ by
            have hlt' : i.val < c.val := by have := i.isLt; omega
            refine ⟨⟨i.val, lt_trans hlt' hct⟩,
              Finset.mem_erase.mpr ⟨Fin.ne_of_lt hlt', Finset.mem_univ _⟩, fun h0 ↦ hi (by
                simpa [g, hlt'.ne, dite_eq_left hlt', sectionMatrix_apply, hd₁] using h0), rfl⟩)
          (fun i hi hnz ↦ by
            have hne := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
            have hlt : i.val < c.val := by by_contra h; simp [g, hne, h] at hnz
            simp only [g, hne, ↓reduceIte, dite_eq_left hlt, sectionMatrix_apply, hd₁]; rfl)
    rw [hsum_lt, ← hval]; ring
  have h0 := (Fintype.linearIndependent_iff.mp hli g hsum) ⟨c.val, hct⟩; simp [g] at h0

private lemma isEssential_downDel_lt {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (j_row : Fin (t' + 1)) {M : Matrix (Fin k) (Fin (m' + 2)) F}
    (_hM : M.IsReducedRowEchelon) (_hM0 : ∀ i, M i ≠ 0)
    (htk : t' + 1 ≤ k) (hM' : (downDel ht' htk j_row M).IsReducedRowEchelon)
    (hM'0 : ∀ i', downDel ht' htk j_row M i' ≠ 0)
    (hp_lt' : ∀ i' : Fin (k - 1), (hi' : i'.val < t') →
      matrixPivotCol hM'.isRowEchelon hM'0 i' = ⟨i'.val, by omega⟩)
    (hrows_j₀ : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1)
    (hrank_j₀ : (sectionMatrix M ⟨t' + 1, ht'⟩).rank = t')
    {a : NormalizedLastOne F (t' + 1)} (hj_row : lastOneIdx a = j_row)
    (ha_ker : ∀ d : Fin ((m' + 2) - 1 - (t' + 1)),
      ∑ r : Fin (t' + 1), a.1 r *
        sectionMatrix M ⟨t' + 1, ht'⟩ (r.cast hrows_j₀.symm) d = 0)
    {c' : Fin m'} (hc' : c'.val < t') :
    IsEssential (downDel ht' htk j_row M) c' := by
  subst hj_row
  let M' := downDel ht' htk (lastOneIdx a) M; let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩
  have hwidth : m' - t' = (m' + 2) - 1 - j₀.val := by simp [j₀]
  let S₀ : Matrix (Fin (t' + 1)) (Fin (m' - t')) F := (sectionMatrix M j₀).submatrix
    (Fin.castOrderIso hrows_j₀.symm).toEquiv (Fin.castOrderIso hwidth).toEquiv
  have hS₀_mem : S₀ (lastOneIdx a) ∈
      Submodule.span F (Set.range fun i : Fin t' ↦ S₀ ((lastOneIdx a).succAbove i)) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ -a.1 ((lastOneIdx a).succAbove i), funext fun d ↦ ?_⟩
    have ha_sum := ha_ker (d.cast hwidth)
    rw [Fin.sum_univ_succAbove _ (lastOneIdx a), lastOneIdx_apply, one_mul] at ha_sum
    have hrow_eq : S₀ (lastOneIdx a) d =
        sectionMatrix M j₀ ((lastOneIdx a).cast hrows_j₀.symm) (d.cast hwidth) := rfl
    rw [hrow_eq, eq_neg_of_add_eq_zero_left ha_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]; rfl
  let A_sub : Matrix (Fin t') (Fin (m' - t')) F :=
    Matrix.of fun i d ↦ M' ⟨i.val, by omega⟩ ⟨t' + d.val, by omega⟩
  have hA_eq : A_sub = S₀.submatrix (lastOneIdx a).succAbove id := by
    ext i d; dsimp only [A_sub, S₀, Matrix.of_apply, Matrix.submatrix_apply, id_eq, M', downDel]
    change M (rowEmbed htk (lastOneIdx a) ⟨i.val, _⟩)
        (colEmbed ht' (lastOneIdx a) ⟨t' + d.val, _⟩) =
      sectionMatrix M j₀ (((lastOneIdx a).succAbove i).cast hrows_j₀.symm) (d.cast hwidth)
    rw [sectionMatrix_apply]; congr 1
    · ext; exact rowEmbed_lt_eq htk (lastOneIdx a) i.isLt
    · have hge := colEmbed_of_ge ht' (lastOneIdx a) (c' := ⟨t' + d.val, by omega⟩) (by simp)
      ext; simp only [hge, tailCol_val, Fin.val_cast, j₀]; omega
  have hA_li : LinearIndependent F A_sub.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    change t' = Module.finrank F (Submodule.span F (Set.range A_sub.row))
    rw [← Matrix.rank_eq_finrank_span_row, hA_eq,
      rank_submatrix_succAbove_of_mem_span S₀ (lastOneIdx a) hS₀_mem,
      Matrix.rank_submatrix, hrank_j₀]
  have hp_c' : matrixPivotCol hM'.isRowEchelon hM'0 ⟨c'.val, by omega⟩ = c' :=
    Fin.ext (congrArg Fin.val (hp_lt' ⟨c'.val, by omega⟩ hc'))
  exact isEssential_of_linearIndependent_cols hM'.isRowEchelon hM'0
    ((isPivotCol_iff_mem_range hM'.isRowEchelon hM'0 c').mpr ⟨⟨c'.val, by omega⟩, hp_c'⟩)
    (by omega) hc' (sectionRows_eq_of_isLeadingEntry hM'.isRowEchelon hM'0 hp_c')
    (fun d : Fin (m' - t') ↦ ⟨t' + d.val, by omega⟩) (fun d ↦ Fin.mk_lt_mk.mpr (by omega)) hA_li

private lemma sum_alpha_mul {F : Type*} [Field F] {r₀ t' : ℕ} (htr : t' ≤ r₀)
    (α : Fin r₀ → F) (g : Fin t' → F)
    (hα_lt : ∀ i : Fin t', α ⟨i.val, lt_of_lt_of_le i.isLt htr⟩ = g i)
    (hα_ge : ∀ i : Fin r₀, ¬ i.val < t' → α i = 0) (f : Fin r₀ → F) :
    ∑ i : Fin r₀, α i * f i = ∑ i : Fin t', g i * f ⟨i.val, lt_of_lt_of_le i.isLt htr⟩ := by
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin r₀ ↦ i.val < t')
    (fun i _ hne ↦ by by_contra hnot; simp [hα_ge i hnot] at hne)]
  exact (Finset.sum_bij (fun (i : Fin t') _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt htr⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ by rw [hα_lt i])).symm

private lemma down_row_lin_comb {F : Type*} [Field F] {k m' r₀ t' : ℕ} (htr : t' ≤ r₀)
    (hrk : r₀ + 1 ≤ k) (M : Matrix (Fin k) (Fin (m' + 2)) F)
    (a : NormalizedLastOne F (t' + 1)) (col : Fin (m' + 2))
    (ha_col : M ⟨(lastOneIdx a).val, Nat.lt_of_lt_of_le (lastOneIdx a).isLt
        (le_trans (Nat.succ_le_succ htr) hrk)⟩ col =
      ∑ i : Fin t', (-a.1 ((lastOneIdx a).succAbove i)) * M ⟨((lastOneIdx a).succAbove i).val,
        Nat.lt_of_lt_of_le ((lastOneIdx a).succAbove i).isLt
          (le_trans (Nat.succ_le_succ htr) hrk)⟩ col)
    (r_del : Fin (r₀ + 1)) (hr_del : r_del.val = (lastOneIdx a).val) (f : Fin (r₀ + 1) → F)
    (hf : ∀ r : Fin (r₀ + 1), f r = M ⟨r.val, Nat.lt_of_lt_of_le r.isLt hrk⟩ col) :
    f r_del = ∑ i : Fin r₀,
      (if hi : i.val < t' then -a.1 ((lastOneIdx a).succAbove ⟨i.val, hi⟩) else 0) *
        f (r_del.succAbove i) := by
  rw [hf r_del, show M ⟨r_del.val, Nat.lt_of_lt_of_le r_del.isLt hrk⟩ col =
      M ⟨(lastOneIdx a).val, Nat.lt_of_lt_of_le (lastOneIdx a).isLt
        (le_trans (Nat.succ_le_succ htr) hrk)⟩ col from congrArg (fun x ↦ M x col) (Fin.ext hr_del),
    ha_col, sum_alpha_mul htr _ (fun i ↦ -a.1 ((lastOneIdx a).succAbove i))
      (fun i ↦ dite_eq_left i.isLt) (fun i hi ↦ dite_eq_right hi) (fun i ↦ f (r_del.succAbove i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf (r_del.succAbove ⟨i.val, lt_of_lt_of_le i.isLt htr⟩)]
  congr 1; exact congrArg (fun x ↦ M x col) (Fin.ext (succAbove_val_eq hr_del.symm rfl))

private lemma mem_range_mulVecLin_castCols {F : Type*} [Field F] {r w₁ w₂ : ℕ} (hw : w₁ = w₂)
    (M₁ : Matrix (Fin r) (Fin w₁) F) (M₂ : Matrix (Fin r) (Fin w₂) F)
    (hM : ∀ i d, M₁ i d = M₂ i (d.cast hw)) (v : Fin r → F) :
    v ∈ LinearMap.range M₁.mulVecLin ↔ v ∈ LinearMap.range M₂.mulVecLin := by
  subst hw; rw [show M₁ = M₂ from Matrix.ext fun i d ↦ by simpa using hM i d]

private lemma mem_span_range_castRowsCols {F : Type*} [Field F] {r₁ r₂ w₁ w₂ : ℕ}
    (hr : r₁ = r₂) (hw : w₁ = w₂) (f₁ : Fin r₁ → Fin w₁ → F) (f₂ : Fin r₂ → Fin w₂ → F)
    (hf : ∀ i d, f₁ i d = f₂ (i.cast hr) (d.cast hw))
    (v₁ : Fin w₁ → F) (v₂ : Fin w₂ → F) (hv : ∀ d, v₁ d = v₂ (d.cast hw)) :
    v₁ ∈ Submodule.span F (Set.range f₁) ↔ v₂ ∈ Submodule.span F (Set.range f₂) := by
  subst hr hw; rw [show f₁ = f₂ from funext₂ hf, show v₁ = v₂ from funext hv]

private lemma rank_sectionMatrix_cast {F : Type*} [Field F] {k n t : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) (hrows : sectionRows M j = t) :
    ((sectionMatrix M j).submatrix (Fin.cast hrows.symm) id).rank = (sectionMatrix M j).rank := by
  rw [show (sectionMatrix M j).submatrix (Fin.cast hrows.symm) id =
      (sectionMatrix M j).submatrix (Fin.castOrderIso hrows.symm).toEquiv (Equiv.refl _) from rfl,
    Matrix.rank_submatrix]

private lemma down_ha_col {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (M : Matrix (Fin k) (Fin (m' + 2)) F) (htk : t' + 1 ≤ k)
    (hrows_j₀ : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1) (a : NormalizedLastOne F (t' + 1))
    (ha_ker : ∀ d : Fin ((m' + 2) - 1 - (t' + 1)),
      ∑ r : Fin (t' + 1), a.1 r *
        sectionMatrix M ⟨t' + 1, ht'⟩ (r.cast hrows_j₀.symm) d = 0)
    (col : Fin (m' + 2)) (hcol : t' + 2 ≤ col.val) :
    M ⟨(lastOneIdx a).val, Nat.lt_of_lt_of_le (lastOneIdx a).isLt htk⟩ col =
      ∑ i : Fin t', (-a.1 ((lastOneIdx a).succAbove i)) *
        M ⟨((lastOneIdx a).succAbove i).val,
          Nat.lt_of_lt_of_le ((lastOneIdx a).succAbove i).isLt htk⟩ col := by
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩
  let d : Fin ((m' + 2) - 1 - j₀.val) :=
    ⟨col.val - (t' + 2), by have := col.isLt; dsimp [j₀]; omega⟩
  have hd : tailCol j₀ d = col := by ext; simp [tailCol_val, d, j₀]; omega
  have hsum := ha_ker d
  rw [Fin.sum_univ_succAbove _ (lastOneIdx a), lastOneIdx_apply, one_mul] at hsum
  simp only [sectionMatrix_apply] at hsum
  change M (((lastOneIdx a).cast hrows_j₀.symm).castLE _) (tailCol j₀ d) + _ = 0 at hsum
  rw [show ((lastOneIdx a).cast hrows_j₀.symm).castLE (sectionRows_le M j₀) =
      ⟨(lastOneIdx a).val, Nat.lt_of_lt_of_le (lastOneIdx a).isLt htk⟩ from Fin.ext rfl,
    hd] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [neg_mul, show (((lastOneIdx a).succAbove i).cast hrows_j₀.symm).castLE
      (sectionRows_le M j₀) = ⟨((lastOneIdx a).succAbove i).val,
        Nat.lt_of_lt_of_le ((lastOneIdx a).succAbove i).isLt htk⟩ from Fin.ext rfl]

private lemma isEssential_downDel_ge {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (j_row : Fin (t' + 1)) {M : Matrix (Fin k) (Fin (m' + 2)) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hpiv_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j)
    (hnp_j₀ : ¬ IsPivotCol M ⟨t' + 1, ht'⟩)
    (htk : t' + 1 ≤ k) (hM' : (downDel ht' htk j_row M).IsReducedRowEchelon)
    (hM'0 : ∀ i', downDel ht' htk j_row M i' ≠ 0)
    (hpiv_iff : ∀ c' : Fin m', IsPivotCol (downDel ht' htk j_row M) c' ↔
      IsPivotCol M (colEmbed ht' j_row c'))
    (hp_rel : ∀ i' : Fin (k - 1), colEmbed ht' j_row (matrixPivotCol hM'.isRowEchelon hM'0 i') =
      matrixPivotCol hM.isRowEchelon hM0 (rowEmbed htk j_row i'))
    (hp_lt' : ∀ i' : Fin (k - 1), (hi' : i'.val < t') →
      matrixPivotCol hM'.isRowEchelon hM'0 i' = ⟨i'.val, by omega⟩)
    (hrows_j₀ : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1)
    {a : NormalizedLastOne F (t' + 1)} (hj_row : lastOneIdx a = j_row)
    (ha_ker : ∀ d : Fin ((m' + 2) - 1 - (t' + 1)),
      ∑ r : Fin (t' + 1), a.1 r *
        sectionMatrix M ⟨t' + 1, ht'⟩ (r.cast hrows_j₀.symm) d = 0)
    {c' : Fin m'} (hc' : t' ≤ c'.val) :
    IsEssential (downDel ht' htk j_row M) c' ↔ IsEssential M (colEmbed ht' j_row c') := by
  subst hj_row; let M' := downDel ht' htk (lastOneIdx a) M
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩; let c := colEmbed ht' (lastOneIdx a) c'
  have hcc' : c.val = c'.val + 2 := colEmbed_of_ge ht' (lastOneIdx a) hc'
  have hwidth : m' - 1 - c'.val = (m' + 2) - 1 - c.val := by omega
  obtain ⟨hrows, ht'_le⟩ := sectionRows_downDel_ge ht' (lastOneIdx a) hM hM0 hpiv_lt hnp_j₀ htk
    hM' hM'0 hp_rel hp_lt' hc'
  have htail : ∀ d : Fin (m' - 1 - c'.val),
      colEmbed ht' (lastOneIdx a) (tailCol c' d) = tailCol c (d.cast hwidth) := fun d ↦ by
    ext; rw [colEmbed_of_ge ht' (lastOneIdx a) (by simp [tailCol_val]; omega)]
    simp [tailCol_val, hcc']; omega
  by_cases hp : IsPivotCol M' c'
  · have hp_c := (hpiv_iff c').mp hp
    rw [isEssential_iff_of_isPivotCol hp, isEssential_iff_of_isPivotCol hp_c]
    obtain ⟨i₀', hi₀'⟩ := hp
    have hpi₀' : matrixPivotCol hM'.isRowEchelon hM'0 i₀' = c' :=
      (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 i₀').unique hi₀'
    have hr'_eq : sectionRows M' c' = i₀'.val + 1 :=
      sectionRows_eq_of_isLeadingEntry hM'.isRowEchelon hM'0 hpi₀'
    have hi₀'_ge : t' ≤ i₀'.val := by
      by_contra! hlt
      have h1 := congrArg Fin.val (hp_lt' i₀' hlt)
      rw [hpi₀'] at h1; exact absurd (h1 ▸ hc') (not_le_of_gt hlt)
    let r₀' : ℕ := i₀'.val; have hr₀'2 : sectionRows M c = r₀' + 2 := by rw [hrows, hr'_eq]
    have hle_M := sectionRows_le M c; have hle_M' := sectionRows_le M' c'
    let S := (sectionMatrix M c).submatrix (Fin.cast hr₀'2.symm) id
    let r_del : Fin (r₀' + 1) :=
      ⟨(lastOneIdx a).val, Nat.lt_of_lt_of_le (lastOneIdx a).isLt (Nat.succ_le_succ hi₀'_ge)⟩
    let α : Fin r₀' → F :=
      fun i ↦ if hi : i.val < t' then -a.1 ((lastOneIdx a).succAbove ⟨i.val, hi⟩) else 0
    have hS_row : ∀ d : Fin ((m' + 2) - 1 - c.val), S r_del.castSucc d =
        ∑ i : Fin r₀', α i * S (r_del.succAbove i).castSucc d := fun d ↦
      down_row_lin_comb hi₀'_ge (by have := i₀'.isLt; omega : r₀' + 1 ≤ k) M a (tailCol c d)
        (down_ha_col ht' M htk hrows_j₀ a ha_ker _ (by simp [tailCol_val, hcc']; omega))
        r_del rfl (fun r ↦ S r.castSucc d) (fun r ↦ by
          dsimp only [S, Matrix.submatrix_apply, id_eq]; rw [sectionMatrix_apply]
          exact congrArg (fun x ↦ M x _) (Fin.ext rfl))
    have hmem_iff := mem_span_earlier_rows_deleteRow_iff S r_del α hS_row
    let S' := S.submatrix r_del.castSucc.succAbove id
    have hlast_M : S (Fin.last (r₀' + 1)) = sectionLastRow M c := by
      ext d; rw [sectionLastRow_def, dite_eq_left (by omega)]
      dsimp only [S, Matrix.submatrix_apply, id_eq]; rw [sectionMatrix_apply, sectionMatrix_apply]
      exact congrArg (fun r ↦ M r _) (Fin.ext (by simp [hr₀'2]))
    have hearly_M : (Set.range fun i : Fin (r₀' + 1) ↦ S i.castSucc) =
        Set.range fun i : Fin (sectionRows M c - 1) ↦
          sectionMatrix M c ⟨i.val, by have := i.isLt; omega⟩ := by
      ext w; exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩⟩
    have hmem_cast : sectionLastRow M' c' ∈ Submodule.span F (Set.range fun
        i : Fin (sectionRows M' c' - 1) ↦ sectionMatrix M' c' ⟨i.val, by have := i.isLt; omega⟩) ↔
        S' (Fin.last r₀') ∈ Submodule.span F (Set.range fun i : Fin r₀' ↦ S' i.castSucc) := by
      refine mem_span_range_castRowsCols (by omega : sectionRows M' c' - 1 = r₀') hwidth _ _
        (fun i d ↦ ?_) _ _ (fun d ↦ ?_)
      · dsimp only [S', Matrix.submatrix_apply, id_eq, S]
        rw [sectionMatrix_apply, sectionMatrix_apply, ← htail d]
        dsimp only [M', downDel, Matrix.of_apply, rowEmbed]
        exact congrArg (fun r ↦ M r _) (Fin.ext (by
          simp only [Fin.val_cast, Fin.val_castLE]
          exact (succAbove_val_eq (by simp [r_del]) (by simp only [Fin.val_castSucc]; rfl)).symm))
      · rw [sectionLastRow_def, dite_eq_left (by omega)]
        have hsub_last : r_del.castSucc.succAbove (Fin.last r₀') = Fin.last (r₀' + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Nat.le_of_lt_succ r_del.isLt))]; rfl
        dsimp only [S', Matrix.submatrix_apply, id_eq, S]
        rw [hsub_last, sectionMatrix_apply, sectionMatrix_apply, ← htail d]
        refine congrArg (fun r ↦ M r _) (Fin.ext ?_)
        dsimp only [M', downDel, Matrix.of_apply]
        rw [rowEmbed_of_ge htk (lastOneIdx a) (by change t' ≤ sectionRows M' c' - 1; omega)]
        change sectionRows M' c' - 1 + 1 = (Fin.last (r₀' + 1)).val; simp [hr'_eq, r₀']
    rw [hlast_M, hearly_M] at hmem_iff; exact not_iff_not.mpr (hmem_cast.trans hmem_iff.symm)
  · have hnp_c : ¬ IsPivotCol M c := (hpiv_iff c').not.mp hp
    rw [isEssential_iff_of_not_isPivotCol hp, isEssential_iff_of_not_isPivotCol hnp_c]
    let r₀ := sectionRows M' c'; have hr₀_k1 : r₀ + 1 ≤ k := by have := sectionRows_le M' c'; omega
    let S := (sectionMatrix M c).submatrix (Fin.cast hrows.symm) id
    let v := (sectionCol M c) ∘ Fin.cast hrows.symm
    let r_del : Fin (r₀ + 1) :=
      ⟨(lastOneIdx a).val, Nat.lt_of_lt_of_le (lastOneIdx a).isLt (Nat.succ_le_succ ht'_le)⟩
    let α : Fin r₀ → F :=
      fun i ↦ if hi : i.val < t' then -a.1 ((lastOneIdx a).succAbove ⟨i.val, hi⟩) else 0
    have hS_row : ∀ d : Fin ((m' + 2) - 1 - c.val), S r_del d =
        ∑ i : Fin r₀, α i * S (r_del.succAbove i) d := fun d ↦
      down_row_lin_comb ht'_le hr₀_k1 M a (tailCol c d)
        (down_ha_col ht' M htk hrows_j₀ a ha_ker _ (by simp [tailCol_val, hcc']; omega))
        r_del rfl (fun r ↦ S r d)
        (fun r ↦ by dsimp only [S, Matrix.submatrix_apply, id_eq]; rw [sectionMatrix_apply]; rfl)
    have hv_row : v r_del = ∑ i : Fin r₀, α i * v (r_del.succAbove i) :=
      down_row_lin_comb ht'_le hr₀_k1 M a c (down_ha_col ht' M htk hrows_j₀ a ha_ker _ (by omega))
        r_del rfl v (fun r ↦ by dsimp only [v, Function.comp_apply]; rw [sectionCol_apply]; rfl)
    have hmem_del := mem_range_mulVecLin_deleteRow_iff r_del S v α hS_row hv_row
    have hv_eq : v ∘ r_del.succAbove = sectionCol M' c' := by
      ext i; dsimp only [v, Function.comp_apply]; rw [sectionCol_apply, sectionCol_apply]
      exact congrArg (fun r ↦ M r _) (Fin.ext (succAbove_val_eq rfl rfl))
    have hrng_eq :
        (v ∘ r_del.succAbove) ∈ LinearMap.range (S.submatrix r_del.succAbove id).mulVecLin ↔
        sectionCol M' c' ∈ LinearMap.range (sectionMatrix M' c').mulVecLin := by
      rw [hv_eq]
      exact mem_range_mulVecLin_castCols hwidth.symm (S.submatrix r_del.succAbove id)
        (sectionMatrix M' c') (fun r d ↦ by
          dsimp only [Matrix.submatrix_apply, id_eq, S]; rw [sectionMatrix_apply,
            sectionMatrix_apply, show tailCol c d = colEmbed ht' (lastOneIdx a)
              (tailCol c' (d.cast hwidth.symm)) from (htail (d.cast hwidth.symm)).symm]
          exact congrArg (fun x ↦ M x _) (Fin.ext (succAbove_val_eq rfl rfl))) _
    have hM_range : sectionCol M c ∈ LinearMap.range (sectionMatrix M c).mulVecLin ↔
        v ∈ LinearMap.range S.mulVecLin :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨y, funext fun r ↦ congrFun hy (r.cast hrows.symm)⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, funext fun r ↦ congrFun hy (r.cast hrows)⟩⟩
    exact not_iff_not.mpr (hrng_eq.symm.trans (hmem_del.symm.trans hM_range.symm))

private lemma downDel_submatrix_finCast {F : Type*} {k₁ k₂ m' t' : ℕ} (hk : k₁ = k₂)
    (ht' : t' + 1 < m' + 2) (htk₁ : t' + 1 ≤ k₁) (htk₂ : t' + 1 ≤ k₂) (j_row : Fin (t' + 1))
    (M : Matrix (Fin k₂) (Fin (m' + 2)) F) : downDel ht' htk₁ j_row (M.submatrix (Fin.cast hk) id) =
    (downDel ht' htk₂ j_row M).submatrix (Fin.cast (congrArg (· - 1) hk)) id := by subst hk; rfl

private lemma downIns_submatrix_finCast {F : Type*} [Field F] {k₁ k₂ m' t' : ℕ} (hk : k₁ = k₂)
    (ht' : t' + 1 < m' + 2) (htk₁ : t' ≤ k₁) (htk₂ : t' ≤ k₂) (a : NormalizedLastOne F (t' + 1))
    (j_row : Fin (t' + 1)) (v : Fin (t' + 1) → F) (M' : Matrix (Fin k₂) (Fin m') F) :
    downIns ht' htk₁ a j_row v (M'.submatrix (Fin.cast hk) id) =
      (downIns ht' htk₂ a j_row v M').submatrix (Fin.cast (congrArg (· + 1) hk)) id := by
  subst hk; rfl

private lemma downIns_rref {F : Type*} [Field F] {k' m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (htk' : t' ≤ k') {M' : Matrix (Fin k') (Fin m') F}
    (hM' : M'.IsReducedRowEchelon) (hM'0 : ∀ i', M' i' ≠ 0)
    (hpiv'_lt : ∀ c' : Fin m', c'.val < t' → IsPivotCol M' c')
    (hess'_lt : ∀ c' : Fin m', c'.val < t' → IsEssential M' c')
    (a : NormalizedLastOne F (t' + 1)) (v : Fin (t' + 1) → F) (hv : dotProduct a.1 v ≠ 0) :
    let j_row := lastOneIdx a; let M := downIns ht' htk' a j_row v M'
    M.IsReducedRowEchelon ∧ (∀ r, M r ≠ 0) ∧
      (∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j) ∧ ¬ IsPivotCol M ⟨t' + 1, ht'⟩ ∧
      (∀ j : Fin (m' + 2), j.val < t' + 1 → IsEssential M j) ∧ IsEssential M ⟨t' + 1, ht'⟩ ∧
      (∃ hrows : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1,
        (sectionMatrix M ⟨t' + 1, ht'⟩).rank = t' ∧
        (∀ d, ∑ r : Fin (t' + 1), a.1 r * sectionMatrix M ⟨t' + 1, ht'⟩ (r.cast hrows.symm) d = 0) ∧
        ∀ r, sectionCol M ⟨t' + 1, ht'⟩ (r.cast hrows.symm) = v r) := by
  classical
  intro j_row M
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩; let r_ins : Fin (k' + 1) := ⟨j_row.val, by omega⟩
  let c_ins : Fin (m' + 2) := ⟨j_row.val, by omega⟩; let p' := matrixPivotCol hM'.isRowEchelon hM'0
  have hpref' := (pivotCol_prefix_eq hM' hM'0 (by omega : t' ≤ m') hpiv'_lt).2
  have hp'_ge : ∀ i' : Fin k', t' ≤ i'.val → t' ≤ (p' i').val := fun i' hi' ↦ by
    rcases Nat.eq_zero_or_pos t' with _ | _
    · omega
    · have hmono : (p' ⟨t' - 1, by omega⟩).val < (p' i').val :=
        strictMono_matrixPivotCol hM'.isRowEchelon hM'0 (Fin.mk_lt_mk.mpr (by omega))
      have hp0 := congrArg Fin.val (hpref' ⟨t' - 1, by omega⟩ (by simp; omega))
      change (p' ⟨t' - 1, by omega⟩).val = t' - 1 at hp0; omega
  let p : Fin (k' + 1) → Fin (m' + 2) := fun r ↦
    if hr : r = r_ins then c_ins else colEmbed ht' j_row (p' (predFin r_ins r hr))
  have hp_lt : ∀ (r : Fin (k' + 1)) (hr : r.val < t' + 1), p r = ⟨r.val, by omega⟩ := fun r hr ↦ by
    by_cases hrr : r = r_ins
    · subst hrr; simp [p, r_ins, c_ins]
    · simp only [p, dite_eq_right hrr]
      let i' := predFin r_ins r hrr; have hsucc := succAbove_predFin r_ins r hrr
      have hi'_lt : i'.val < t' := by
        by_contra! hge
        have hval : (r_ins.succAbove i').val = i'.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr
            (by change j_row.val ≤ i'.val; have := j_row.isLt; omega))]; rfl
        rw [hsucc] at hval; omega
      have hp_eq := hpref' i' hi'_lt; change p' i' = ⟨i'.val, by omega⟩ at hp_eq
      ext; rw [hp_eq, colEmbed_lt_eq ht' j_row (by simp; omega)]
      exact (succAbove_val_eq (p := j_row) (q := r_ins) rfl (i := ⟨i'.val, hi'_lt⟩)
        (j := i') rfl).trans (congrArg Fin.val hsucc)
  have hp_ge : ∀ r : Fin (k' + 1), t' + 1 ≤ r.val → t' + 2 ≤ (p r).val := fun r hr ↦ by
    have hrr : r ≠ r_ins := fun heq ↦ by rw [heq] at hr; exact absurd hr (not_le_of_gt j_row.isLt)
    simp only [p, dite_eq_right hrr]
    have hi'_ge : t' ≤ (predFin r_ins r hrr).val := by
      dsimp only [predFin]
      rw [dite_eq_right (by change ¬ r.val < j_row.val; have := j_row.isLt; omega)]; simp; omega
    rw [colEmbed_of_ge ht' j_row (hp'_ge _ hi'_ge)]; have := hp'_ge _ hi'_ge; omega
  have hp_mono : StrictMono p := fun r₁ r₂ hlt ↦ by
    by_cases hr₂ : r₂.val < t' + 1
    · rw [hp_lt r₁ (lt_trans hlt hr₂), hp_lt r₂ hr₂]; exact hlt
    · by_cases hr₁ : r₁.val < t' + 1
      · have h1 : (p r₁).val = r₁.val := congrArg Fin.val (hp_lt r₁ hr₁)
        have h2 := hp_ge r₂ (not_lt.mp hr₂); change (p r₁).val < (p r₂).val; omega
      · simp only [p, dite_eq_right (fun heq ↦ hr₁ (heq ▸ j_row.isLt) : r₁ ≠ r_ins),
          dite_eq_right (fun heq ↦ hr₂ (heq ▸ j_row.isLt) : r₂ ≠ r_ins)]
        refine colEmbed_strictMono ht' j_row (strictMono_matrixPivotCol hM'.isRowEchelon hM'0 ?_)
        rw [← r_ins.succAbove_lt_succAbove_iff, succAbove_predFin, succAbove_predFin]; exact hlt
  have hp_lead : ∀ r : Fin (k' + 1), M.IsLeadingEntry r (p r) := fun r ↦ by
    by_cases hrr : r = r_ins
    · subst hrr; simp only [p, dite_eq_left rfl]
      refine ⟨fun c hc ↦ ?_, by dsimp only [M]; rw [downIns_rins_cins]; exact one_ne_zero⟩
      dsimp only [M, downIns, Matrix.of_apply]
      rw [dite_eq_left rfl, ite_eq_right hc.ne, ite_eq_right (Fin.ne_of_lt (by
        change c.val < t' + 1; exact lt_trans hc j_row.isLt)),
        dite_eq_right (by have : c.val < j_row.val := hc; omega)]
    · simp only [p, dite_eq_right hrr]
      let i' := predFin r_ins r hrr; have hsucc := succAbove_predFin r_ins r hrr
      refine ⟨fun c hc ↦ ?_, ?_⟩
      · by_cases hc1 : c = c_ins
        · subst hc1; rw [← hsucc]; exact downIns_succAbove_cins ht' htk' a j_row v M' i'
        · by_cases hc2 : c = j₀
          · subst hc2
            have hr_ge : t' + 1 ≤ r.val := by
              by_contra! hlt
              have hval : (p r).val = r.val := congrArg Fin.val (hp_lt r hlt)
              have hltc : j₀.val < (p r).val := by simpa [p, dite_eq_right hrr] using hc
              change t' + 1 < (p r).val at hltc; omega
            dsimp only [M]
            rw [← hsucc, downIns_succAbove_j₀, hsucc, dite_eq_right (not_lt.mpr hr_ge)]
          · obtain ⟨c', rfl⟩ := exists_colEmbed_eq ht' j_row hc1 hc2
            dsimp only [M]; rw [← hsucc, downIns_succAbove_colEmbed]
            exact (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 i').1 c'
              ((colEmbed_strictMono ht' j_row).lt_iff_lt.mp hc)
      · rw [congrArg (fun x ↦ M x _) hsucc.symm]; dsimp only [M]; rw [downIns_succAbove_colEmbed]
        exact (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 i').2
  have hM : M.IsReducedRowEchelon := by
    refine isReducedRowEchelon_of_isLeadingEntry p hp_mono hp_lead (fun r ↦ ?_) (fun r₁ r₂ hlt ↦ ?_)
    · by_cases hrr : r = r_ins
      · subst hrr; simp only [p, dite_eq_left rfl]; exact downIns_rins_cins ht' htk' a j_row v M'
      · simp only [p, dite_eq_right hrr]; let i' := predFin r_ins r hrr
        rw [congrArg (fun x ↦ M x _) (succAbove_predFin r_ins r hrr).symm]
        dsimp only [M]; rw [downIns_succAbove_colEmbed]
        exact hM'.eq_one (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 i')
    · by_cases hr₂ : r₂ = r_ins
      · subst hr₂; simp only [p, dite_eq_left rfl]
        rw [congrArg (fun x ↦ M x c_ins) (succAbove_predFin r_ins r₁ hlt.ne).symm]
        exact downIns_succAbove_cins ht' htk' a j_row v M' _
      · simp only [p, dite_eq_right hr₂]; let i₂' := predFin r_ins r₂ hr₂
        by_cases hr₁ : r₁ = r_ins
        · subst hr₁; dsimp only [M]; rw [downIns_rins_colEmbed]
          split_ifs with hp2
          · rfl
          · refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hi₂'_ge : t' ≤ i₂'.val := by
              by_contra! hlt'; have hp_eq := hpref' i₂' hlt'
              change p' i₂' = ⟨i₂'.val, by omega⟩ at hp_eq; exact hp2 (by rw [hp_eq]; exact hlt')
            rw [hM'.eq_zero (Fin.mk_lt_mk.mpr (lt_of_lt_of_le i.isLt hi₂'_ge))
              (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 i₂'), mul_zero]
        · let i₁' := predFin r_ins r₁ hr₁; have hsucc₁ := succAbove_predFin r_ins r₁ hr₁
          rw [congrArg (fun x ↦ M x _) hsucc₁.symm]; dsimp only [M]; rw [downIns_succAbove_colEmbed]
          exact hM'.eq_zero (by
            rw [← r_ins.succAbove_lt_succAbove_iff, hsucc₁, succAbove_predFin]; exact hlt)
            (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 i₂')
  have hM0 : ∀ r, M r ≠ 0 := fun r ↦ (hp_lead r).row_ne_zero
  have hp_eq : matrixPivotCol hM.isRowEchelon hM0 = p :=
    (eq_matrixPivotCol_of_isLeadingEntry hM.isRowEchelon hM0 hp_lead).symm
  have hpiv_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j := fun j hj ↦
    ⟨⟨j.val, by omega⟩, Eq.mp (congrArg (M.IsLeadingEntry ⟨j.val, by omega⟩)
      (Fin.ext (by simpa using congrArg Fin.val (hp_lt ⟨j.val, by omega⟩ hj)))) (hp_lead _)⟩
  have hnp_j₀ : ¬ IsPivotCol M j₀ := by
    rintro ⟨r, hr⟩
    have hpr : p r = j₀ := by rw [← hp_eq]; exact (isLeadingEntry_matrixPivotCol _ _ r).unique hr
    by_cases hlt : r.val < t' + 1
    · have h1 := congrArg Fin.val (hpr.symm.trans (hp_lt r hlt)); change t' + 1 = r.val at h1; omega
    · have h2 := hp_ge r (not_lt.mp hlt); rw [hpr] at h2; change t' + 2 ≤ t' + 1 at h2; omega
  have hrows_j₀ : sectionRows M j₀ = t' + 1 :=
    (pivotCol_ge_lt_and_sectionRows_eq hM hM0 ht' hpiv_lt hnp_j₀).2.1
  have hsucc_rins : ∀ i : Fin t', (r_ins.succAbove ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk'⟩).val =
      (j_row.succAbove i).val := fun _ ↦ succAbove_val_eq rfl rfl
  have htail_eq : ∀ (d : Fin ((m' + 2) - 1 - j₀.val)) (hd : t' + d.val < m'),
      tailCol j₀ d = colEmbed ht' j_row ⟨t' + d.val, hd⟩ := fun d hd ↦ by
    ext; rw [colEmbed_of_ge ht' j_row (by simp)]; simp [tailCol_val, j₀]; omega
  have hrowi : ∀ i : Fin t', (((j_row.succAbove i).cast hrows_j₀.symm).castLE
      (sectionRows_le M j₀)) = r_ins.succAbove ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk'⟩ :=
    fun i ↦ Fin.ext (hsucc_rins i).symm
  have ha_ker : ∀ d : Fin ((m' + 2) - 1 - j₀.val),
      ∑ r : Fin (t' + 1), a.1 r * sectionMatrix M j₀ (r.cast hrows_j₀.symm) d = 0 := fun d ↦ by
    have htd : t' + d.val < m' := by
      have := d.isLt; change d.val < m' + 2 - 1 - (t' + 1) at this; omega
    rw [Fin.sum_univ_succAbove _ j_row, lastOneIdx_apply, one_mul]
    simp only [sectionMatrix_apply, htail_eq d htd]
    rw [show ((j_row.cast hrows_j₀.symm).castLE (sectionRows_le M j₀)) = r_ins from Fin.ext rfl]
    dsimp only [M]; rw [downIns_rins_colEmbed, ite_eq_right (by simp)]
    rw [show (∑ i : Fin t', a.1 (j_row.succAbove i) * downIns ht' htk' a j_row v M'
          (((j_row.succAbove i).cast hrows_j₀.symm).castLE (sectionRows_le M j₀))
          (colEmbed ht' j_row ⟨t' + d.val, htd⟩)) =
        ∑ i : Fin t', a.1 (j_row.succAbove i) * M' ⟨i.val, by omega⟩ ⟨t' + d.val, htd⟩ from
      Finset.sum_congr rfl fun i _ ↦ by rw [hrowi i, downIns_succAbove_colEmbed],
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  let S₀ : Matrix (Fin (t' + 1)) (Fin ((m' + 2) - 1 - j₀.val)) F :=
    (sectionMatrix M j₀).submatrix (Fin.cast hrows_j₀.symm) id
  have hS₀_mem : S₀ j_row ∈
      Submodule.span F (Set.range fun i : Fin t' ↦ S₀ (j_row.succAbove i)) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ -a.1 (j_row.succAbove i), funext fun d ↦ ?_⟩
    have hs := ha_ker d; rw [Fin.sum_univ_succAbove _ j_row, lastOneIdx_apply, one_mul] at hs
    change S₀ j_row d + ∑ i : Fin t', a.1 (j_row.succAbove i) * S₀ (j_row.succAbove i) d = 0 at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
  let S₀' := S₀.submatrix j_row.succAbove id
  have hS₀_rank : S₀.rank = t' := by
    rw [← rank_submatrix_succAbove_of_mem_span S₀ j_row hS₀_mem]; change S₀'.rank = t'
    have hS₀'_eq : ∀ (i : Fin t') (d : Fin ((m' + 2) - 1 - j₀.val)),
        S₀' i d = M' ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk'⟩ ⟨t' + d.val, by
          have hd := d.isLt; change d.val < m' + 2 - 1 - (t' + 1) at hd; omega⟩ := fun i d ↦ by
      have hd := d.isLt; change d.val < m' + 2 - 1 - (t' + 1) at hd
      dsimp only [S₀', S₀, Matrix.submatrix_apply, id_eq]
      rw [sectionMatrix_apply, htail_eq d (by omega), hrowi i]
      exact downIns_succAbove_colEmbed ht' htk' a j_row v M' _ _
    cases t' with
    | zero => have := S₀'.rank_le_height; omega
    | succ s =>
      let c'₀ : Fin m' := ⟨s, by omega⟩
      have hrows' : sectionRows M' c'₀ = s + 1 :=
        sectionRows_eq_of_isLeadingEntry hM'.isRowEchelon hM'0 (hpref' ⟨s, by omega⟩ (by simp))
      have hrank' : (sectionMatrix M' c'₀).rank = s + 1 := by
        rw [rank_sectionMatrix_span hM' hM'0 c'₀]
        simpa [c'₀] using height_eq_of_forall_lt_up (psiPath (Submodule.span F (Set.range M')))
          (s + 1) (by omega) fun j hj ↦ by
            rw [psiPath_step, psiStep_span_eq_up_iff hM' hM'0]; exact ⟨hess'_lt j hj, hpiv'_lt j hj⟩
      have hwidth' : (m' + 2) - 1 - j₀.val = m' - 1 - c'₀.val := by simp [c'₀, j₀]; omega
      have hmat : S₀' = (sectionMatrix M' c'₀).submatrix
          (Fin.castOrderIso hrows'.symm).toEquiv (Fin.castOrderIso hwidth').toEquiv := by
        ext i d; rw [hS₀'_eq i d, Matrix.submatrix_apply, sectionMatrix_apply]
        exact congrArg₂ M' (Fin.ext rfl) (Fin.ext (by simp [tailCol_val, c'₀]))
      rw [hmat, Matrix.rank_submatrix, hrank']
  have hrank_j₀ : (sectionMatrix M j₀).rank = t' :=
    (rank_sectionMatrix_cast M j₀ hrows_j₀).symm.trans hS₀_rank
  have ha_S₀ : (S₀ᵀ) *ᵥ a.1 = 0 := by
    ext d; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    simpa [S₀, mul_comm] using ha_ker d
  have hv_col : sectionCol M j₀ ∘ Fin.cast hrows_j₀.symm = v := by
    ext r; dsimp only [Function.comp_apply]; rw [sectionCol_apply]
    by_cases hrr : r = j_row
    · subst hrr
      rw [show (j_row.cast hrows_j₀.symm).castLE (sectionRows_le M j₀) = r_ins from Fin.ext rfl]
      exact downIns_rins_j₀ ht' htk' a j_row v M'
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hrr
      rw [hrowi i]; dsimp only [M]; rw [downIns_succAbove_j₀]
      have hlt : (r_ins.succAbove ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk'⟩).val < t' + 1 := by
        rw [hsucc_rins i]; exact (j_row.succAbove i).isLt
      rw [dite_eq_left hlt]; congr 1; exact Fin.ext (hsucc_rins i)
  have hess_j₀ : IsEssential M j₀ := by
    rw [isEssential_iff_of_not_isPivotCol hnp_j₀]
    have hnot := (notMem_range_mulVecLin_iff_dotProduct_ne_zero hS₀_rank a.2.1 ha_S₀ v).mpr hv
    intro ⟨y, hy⟩; apply hnot
    exact ⟨y, funext fun r ↦ by rw [← hv_col]; exact congrFun hy (r.cast hrows_j₀.symm)⟩
  have hess_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsEssential M j := by
    let w := (m' + 2) - (t' + 1)
    let cols : Fin w → Fin (m' + 2) := fun d ↦ ⟨t' + 1 + d.val, by omega⟩
    let B : Matrix (Fin (t' + 1)) (Fin w) F := Matrix.of fun i d ↦ M ⟨i.val, by omega⟩ (cols d)
    have hB_li : LinearIndependent F B.row := by
      rw [Fintype.linearIndependent_iff]; intro γ hγ
      have hker_γ : γ ∈ LinearMap.ker (S₀ᵀ).mulVecLin := by
        rw [LinearMap.mem_ker]; ext d
        have hval := congrFun hγ ⟨d.val + 1, by
          have := d.isLt; change d.val < m' + 2 - 1 - (t' + 1) at this; omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, B,
          Matrix.row_def, Matrix.of_apply] at hval
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply, S₀, Matrix.submatrix_apply, id_eq, sectionMatrix_apply]
        rw [← hval]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [mul_comm]
        exact congrArg (fun x ↦ γ r * x)
          (congrArg (fun c ↦ M _ c) (Fin.ext (by simp [cols, tailCol_val, j₀]; omega)))
      have hspan_eq : F ∙ a.1 = LinearMap.ker (S₀ᵀ).mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr ha_S₀))) ?_
        rw [finrank_span_singleton a.2.1, finrank_ker_transpose_mulVecLin hS₀_rank]
      obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ hker_γ)
      have hval0 := congrFun hγ ⟨0, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, B,
        Matrix.row_def, Matrix.of_apply] at hval0
      have hmul : κ * dotProduct a.1 v = 0 := by
        calc κ * dotProduct a.1 v
            = ∑ r : Fin (t' + 1), κ * (a.1 r * v r) := by rw [dotProduct, Finset.mul_sum]
          _ = ∑ r : Fin (t' + 1), γ r * M ⟨r.val, by omega⟩ (cols ⟨0, by omega⟩) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hvr : M ⟨r.val, by omega⟩ (cols ⟨0, by omega⟩) = v r := by
                have := congrFun hv_col r; dsimp only [Function.comp_apply] at this
                rw [← this, sectionCol_apply, show cols ⟨0, by omega⟩ = j₀ from
                  Fin.ext (by simp [cols, j₀])]; congr 1
              have hγr : γ r = κ * a.1 r := congrFun hκ.symm r
              rw [hγr, hvr, mul_assoc]
          _ = 0 := hval0
      rw [← hκ, (mul_eq_zero.mp hmul).resolve_right hv, zero_smul]; intro; rfl
    intro j hj
    have hpr : p ⟨j.val, by omega⟩ = j := hp_lt ⟨j.val, by omega⟩ hj
    have hlead_j : M.IsLeadingEntry ⟨j.val, by omega⟩ j := by
      convert hp_lead ⟨j.val, by omega⟩; exact hpr.symm
    exact isEssential_of_linearIndependent_cols hM.isRowEchelon hM0 ⟨⟨j.val, by omega⟩, hlead_j⟩
      (by omega) hj (sectionRows_eq_of_isLeadingEntry hM.isRowEchelon hM0 (hp_eq ▸ hpr))
      cols (fun d ↦ Fin.mk_lt_mk.mpr (by omega)) hB_li
  exact ⟨hM, hM0, hpiv_lt, hnp_j₀, hess_lt, hess_j₀, hrows_j₀, hrank_j₀, ha_ker,
    fun r ↦ congrFun hv_col r⟩

private lemma downIns_downDel_eq {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    {M : Matrix (Fin k) (Fin (m' + 2)) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hpiv_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j)
    (hnp_j₀ : ¬ IsPivotCol M ⟨t' + 1, ht'⟩) (htk : t' + 1 ≤ k)
    (hrows_j₀ : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1) (a : NormalizedLastOne F (t' + 1))
    (ha_ker : ∀ d : Fin ((m' + 2) - 1 - (t' + 1)),
      ∑ r : Fin (t' + 1), a.1 r * sectionMatrix M ⟨t' + 1, ht'⟩ (r.cast hrows_j₀.symm) d = 0) :
    let j_row := lastOneIdx a
    let v : Fin (t' + 1) → F := fun r ↦ sectionCol M ⟨t' + 1, ht'⟩ (r.cast hrows_j₀.symm)
    let M' := downDel ht' htk j_row M
    downIns ht' (by omega : t' ≤ k - 1) a j_row v M' = M.submatrix (Fin.cast (by omega)) id := by
  intro j_row v M'
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩; let r_ins : Fin ((k - 1) + 1) := ⟨j_row.val, by omega⟩
  let c_ins : Fin (m' + 2) := ⟨j_row.val, Nat.lt_trans j_row.isLt ht'⟩
  have hpref := (pivotCol_prefix_eq hM hM0 (by omega : t' + 1 ≤ m' + 2) hpiv_lt).2
  have hzero := (pivotCol_ge_lt_and_sectionRows_eq hM hM0 ht' hpiv_lt hnp_j₀).2.2
  ext r c; dsimp only [Matrix.submatrix_apply, id_eq]
  by_cases hrr : r = r_ins
  · subst hrr
    by_cases hc1 : c = c_ins
    · subst hc1; rw [downIns_rins_cins]
      have hp_eq : matrixPivotCol hM.isRowEchelon hM0 ⟨j_row.val, by omega⟩ = c_ins :=
        hpref _ j_row.isLt
      exact (hM.eq_one (hp_eq ▸ isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _)).symm
    · by_cases hc2 : c = j₀
      · subst hc2; rw [downIns_rins_j₀]; simp only [v, sectionCol_apply]
        exact congrArg (fun x ↦ M x j₀) (Fin.ext rfl)
      · dsimp only [downIns, Matrix.of_apply]
        rw [dite_eq_left rfl, ite_eq_right hc1, ite_eq_right hc2]
        split_ifs with hc
        · rw [show M (r_ins.cast (by omega)) c = M ⟨(lastOneIdx a).val, by omega⟩ c from
              congrArg (fun x ↦ M x c) (Fin.ext rfl),
            down_ha_col ht' M htk hrows_j₀ a ha_ker c hc]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; dsimp only [M', downDel, Matrix.of_apply]
          rw [show colEmbed ht' j_row ⟨c.val - 2, by have := c.isLt; have := hc; omega⟩ = c from
            Fin.ext (by rw [colEmbed_of_ge ht' j_row (by simp; omega)]; simp; omega)]
          exact congrArg (fun r ↦ M r c) (Fin.ext (by
            dsimp only; rw [rowEmbed_lt_eq htk j_row (i' := ⟨i.val, by omega⟩) i.isLt]))
        · have hc_lt : c.val < t' + 1 := by
            have := Fin.val_ne_of_ne hc2; change c.val ≠ t' + 1 at this; omega
          have hp_c : matrixPivotCol hM.isRowEchelon hM0 ⟨c.val, by omega⟩ = c :=
            Fin.ext (congrArg Fin.val (hpref ⟨c.val, by omega⟩ hc_lt))
          have hlead_c : M.IsLeadingEntry ⟨c.val, by omega⟩ c := Eq.mp
            (congrArg (M.IsLeadingEntry ⟨c.val, by omega⟩) hp_c)
            (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _)
          exact (hM.eq_zero_of_ne_of_isLeadingEntry
            (fun heq ↦ hc1 (Fin.ext (congrArg Fin.val heq).symm)) hlead_c).symm
  · let i' := predFin r_ins r hrr; have hsucc := succAbove_predFin r_ins r hrr
    have h_eq : ∀ col, downIns ht' (by omega : t' ≤ k - 1) a j_row v M' r col =
        downIns ht' (by omega : t' ≤ k - 1) a j_row v M' (r_ins.succAbove i') col := fun col ↦
      congrArg (fun x ↦ downIns ht' _ a j_row v M' x col) hsucc.symm
    by_cases hc1 : c = c_ins
    · subst hc1; rw [h_eq c_ins, downIns_succAbove_cins]
      have hp_eq : matrixPivotCol hM.isRowEchelon hM0 ⟨j_row.val, by omega⟩ = c_ins :=
        hpref ⟨j_row.val, by omega⟩ j_row.isLt
      have hlead_j : M.IsLeadingEntry ⟨j_row.val, by omega⟩ c_ins := by
        rw [← hp_eq]; exact isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _
      exact (hM.eq_zero_of_ne_of_isLeadingEntry
        (fun heq ↦ hrr (Fin.ext (by simpa using congrArg Fin.val heq))) hlead_j).symm
    · by_cases hc2 : c = j₀
      · subst hc2; rw [h_eq j₀, downIns_succAbove_j₀]
        have hval : (r_ins.succAbove i').val = r.val := congrArg Fin.val hsucc
        split_ifs with hlt
        · simp only [v, sectionCol_apply]; exact congrArg (fun x ↦ M x j₀) (Fin.ext hval)
        · exact (hzero (r.cast (by omega))
            (by change t' + 1 ≤ r.val; rw [← hval]; exact not_lt.mp hlt)).symm
      · obtain ⟨c', rfl⟩ := exists_colEmbed_eq ht' j_row hc1 hc2
        rw [h_eq _, downIns_succAbove_colEmbed]; dsimp only [M', downDel, Matrix.of_apply]
        rw [show rowEmbed htk j_row i' = r.cast (by omega) from
          Fin.ext (by dsimp [rowEmbed]; exact congrArg Fin.val hsucc)]

end DownStepRrefAndEssential

/-! ### Case (ii): Down-Step Bijection and Theorem 3.5 -/

section DownStepCase

private lemma sectionRows_submatrix_finCast {F : Type*} [Field F] {k₁ k₂ n : ℕ}
    (hk : k₁ = k₂) (M : Matrix (Fin k₂) (Fin n) F) (j : Fin n) :
    sectionRows (M.submatrix (Fin.cast hk) id) j = sectionRows M j := by subst hk; rfl

private lemma sectionMatrix_eq_submatrix_finCast_apply {F : Type*} [Field F] {k₁ k₂ n : ℕ}
    (hk : k₁ = k₂) {M₁ : Matrix (Fin k₁) (Fin n) F} {M₂ : Matrix (Fin k₂) (Fin n) F}
    (hM : M₁ = M₂.submatrix (Fin.cast hk) id) (j : Fin n) {t : ℕ} (h₁ : sectionRows M₁ j = t)
    (h₂ : sectionRows M₂ j = t) (r : Fin t) (d : Fin (n - 1 - j.val)) :
    sectionMatrix M₁ j (r.cast h₁.symm) d = sectionMatrix M₂ j (r.cast h₂.symm) d := by
  subst hM hk; rfl

private lemma sectionCol_eq_submatrix_finCast_apply {F : Type*} [Field F] {k₁ k₂ n : ℕ}
    (hk : k₁ = k₂) {M₁ : Matrix (Fin k₁) (Fin n) F} {M₂ : Matrix (Fin k₂) (Fin n) F}
    (hM : M₁ = M₂.submatrix (Fin.cast hk) id) (j : Fin n) {t : ℕ} (h₁ : sectionRows M₁ j = t)
    (h₂ : sectionRows M₂ j = t) (r : Fin t) :
    sectionCol M₁ j (r.cast h₁.symm) = sectionCol M₂ j (r.cast h₂.symm) := by subst hM hk; rfl

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop} {a₁ a₂ : α} {b₁ b₂ : β}
    {h₁ : P a₁ b₁} {h₂ : P a₂ b₂} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (⟨a₁, ⟨b₁, h₁⟩⟩ : Σ a : α, {b : β // P a b}) = ⟨a₂, ⟨b₂, h₂⟩⟩ := by subst ha hb; rfl

private noncomputable def downKernelVec {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (M : Matrix (Fin k) (Fin (m' + 2)) F) (hrows : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1)
    (hrank : (sectionMatrix M ⟨t' + 1, ht'⟩).rank = t') : NormalizedLastOne F (t' + 1) :=
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩
  (existsUnique_normalizedLastOne_of_finrank_eq_one (finrank_ker_transpose_mulVecLin
    ((rank_sectionMatrix_cast M j₀ hrows).trans hrank))).exists.choose

private lemma downKernelVec_mulVec {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (M : Matrix (Fin k) (Fin (m' + 2)) F) (hrows : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1)
    (hrank : (sectionMatrix M ⟨t' + 1, ht'⟩).rank = t') :
    let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩
    let S₀ : Matrix (Fin (t' + 1)) (Fin ((m' + 2) - 1 - j₀.val)) F :=
      (sectionMatrix M j₀).submatrix (Fin.cast hrows.symm) id
    (S₀ᵀ).mulVec (downKernelVec ht' M hrows hrank).1 = 0 ∧
      ∀ d : Fin ((m' + 2) - 1 - j₀.val), ∑ r : Fin (t' + 1),
        (downKernelVec ht' M hrows hrank).1 r * sectionMatrix M j₀ (r.cast hrows.symm) d = 0 := by
  intro j₀ S₀
  have hmul : (S₀ᵀ).mulVec (downKernelVec ht' M hrows hrank).1 = 0 := LinearMap.mem_ker.mp
    (existsUnique_normalizedLastOne_of_finrank_eq_one (finrank_ker_transpose_mulVecLin
      ((rank_sectionMatrix_cast M j₀ hrows).trans hrank))).exists.choose_spec
  exact ⟨hmul, fun d ↦ by simpa [S₀, mul_comm, Matrix.mulVec, dotProduct] using congrFun hmul d⟩

private lemma downKernelVec_unique {F : Type*} [Field F] {k m' t' : ℕ} (ht' : t' + 1 < m' + 2)
    (M : Matrix (Fin k) (Fin (m' + 2)) F) (hrows : sectionRows M ⟨t' + 1, ht'⟩ = t' + 1)
    (hrank : (sectionMatrix M ⟨t' + 1, ht'⟩).rank = t') {b : NormalizedLastOne F (t' + 1)}
    (hb : ∀ d : Fin ((m' + 2) - 1 - (t' + 1)),
      ∑ r : Fin (t' + 1), b.1 r * sectionMatrix M ⟨t' + 1, ht'⟩ (r.cast hrows.symm) d = 0) :
    downKernelVec ht' M hrows hrank = b := by
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩
  let S₀ := (sectionMatrix M j₀).submatrix (Fin.cast hrows.symm) id
  have hS₀_rank : S₀.rank = t' := (rank_sectionMatrix_cast M j₀ hrows).trans hrank
  have hker : b.1 ∈ LinearMap.ker (S₀ᵀ).mulVecLin := by
    rw [LinearMap.mem_ker]; ext d; simpa [S₀, mul_comm, Matrix.mulVec, dotProduct] using hb d
  exact (existsUnique_normalizedLastOne_of_finrank_eq_one
    (finrank_ker_transpose_mulVecLin hS₀_rank)).unique
    (existsUnique_normalizedLastOne_of_finrank_eq_one
      (finrank_ker_transpose_mulVecLin hS₀_rank)).exists.choose_spec hker

private lemma psiStep_span_colEmbed_eq {F : Type*} [Field F] {k k' m' : ℕ}
    {M : Matrix (Fin k) (Fin (m' + 2)) F} {M' : Matrix (Fin k') (Fin m') F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ r, M r ≠ 0)
    (hM' : M'.IsReducedRowEchelon) (hM'0 : ∀ r, M' r ≠ 0) {j : Fin (m' + 2)} {c' : Fin m'}
    (hess : IsEssential M' c' ↔ IsEssential M j) (hpiv : IsPivotCol M' c' ↔ IsPivotCol M j) :
    psiStep (Submodule.span F (Set.range M')) c' =
      psiStep (Submodule.span F (Set.range M)) j := by
  refine motzkinStep_eq_of_iff ?_ ?_
  · rw [psiStep_span_eq_up_iff hM' hM'0, psiStep_span_eq_up_iff hM hM0, hess, hpiv]
  · rw [psiStep_span_eq_down_iff hM' hM'0, psiStep_span_eq_down_iff hM hM0, hess, hpiv]

private lemma downStep_P'_up {m' t' : ℕ} (P : MotzkinPath (m' + 2)) (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up) :
    ∀ c' : Fin m', c'.val < t' → (deleteStepUpDown P t' ht' h1 h2).step c' = .up := fun c' hc' ↦ by
  rw [step_deleteStepUpDown, ite_eq_left hc']; exact hup ⟨c'.val, by omega⟩ (by simp; omega)

private lemma downStep_height_succ {m' t' : ℕ} (P : MotzkinPath (m' + 2)) (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up) :
    P.height (⟨t' + 1, ht'⟩ : Fin (m' + 2)).succ = t' := by
  have hht_t' := height_eq_of_forall_lt_up P t' (by omega) fun j hj ↦ hup j (by omega)
  have hs1 := P.nextHeight?_height_castSucc ⟨t', by omega⟩
  rw [h1, Combinatorics.MotzkinStep.nextHeight?_up,
    show (⟨t', by omega⟩ : Fin (m' + 2)).castSucc = ⟨t', by omega⟩ from rfl, hht_t'] at hs1
  have hht_j₀ : P.height (⟨t' + 1, ht'⟩ : Fin (m' + 2)).castSucc = t' + 1 := by
    rw [show (⟨t' + 1, ht'⟩ : Fin (m' + 2)).castSucc = (⟨t', by omega⟩ : Fin (m' + 2)).succ
      from Fin.ext rfl, ← Option.some.inj hs1]
  have hs2 := P.nextHeight?_height_castSucc ⟨t' + 1, ht'⟩
  rw [h2, hht_j₀, Combinatorics.MotzkinStep.nextHeight?_down_succ] at hs2
  exact (Option.some.inj hs2).symm

private noncomputable def downStepToFun {F : Type*} [Field F] {m' t' : ℕ}
    (P : MotzkinPath (m' + 2)) (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up) :
    {X : Submodule F (Fin (m' + 2) → F) // IsPrimary X ∧ psiPath X = P} →
      {X' : Submodule F (Fin m' → F) //
        IsPrimary X' ∧ psiPath X' = deleteStepUpDown P t' ht' h1 h2} ×
      (Σ a : NormalizedLastOne F (t' + 1), {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0}) :=
  fun ⟨X, hprim, hpath⟩ ↦
    let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩
    let M := rrefOfSubspace X; have hM := isReducedRowEchelon_rrefOfSubspace X
    have hM0 := row_ne_zero_rrefOfSubspace X
    have hspan : Submodule.span F (Set.range M) = X := span_range_rrefOfSubspace X
    have hpiv_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j := fun j hj ↦
      ((psiStep_eq_up_iff_isEssential_pivotal X j).mp
        (by rw [← psiPath_step X, hpath]; exact hup j hj)).2
    have hdown := (psiStep_eq_down_iff_isEssential_nonpivotal X j₀).mp
      (by rw [← psiPath_step X, hpath]; exact h2)
    have hrows_j₀ : sectionRows M j₀ = t' + 1 :=
      (pivotCol_ge_lt_and_sectionRows_eq hM hM0 ht' hpiv_lt hdown.2).2.1
    have hrank_j₀ : (sectionMatrix M j₀).rank = t' := by
      rw [← psiPath_height_succ X j₀, hpath, downStep_height_succ P ht' h1 h2 hup]
    let a := downKernelVec ht' M hrows_j₀ hrank_j₀; let j_row := lastOneIdx a
    have ha_ker := downKernelVec_mulVec ht' M hrows_j₀ hrank_j₀
    let v : Fin (t' + 1) → F := fun r ↦ sectionCol M j₀ (r.cast hrows_j₀.symm)
    have hv : dotProduct a.1 v ≠ 0 := by
      let S₀ := (sectionMatrix M j₀).submatrix (Fin.cast hrows_j₀.symm) id
      have hS₀_rank : S₀.rank = t' := (rank_sectionMatrix_cast M j₀ hrows_j₀).trans hrank_j₀
      have hnot : v ∉ LinearMap.range S₀.mulVecLin := fun ⟨y, hy⟩ ↦
        (isEssential_iff_of_not_isPivotCol hdown.2).mp hdown.1
          ⟨y, funext fun r ↦ congrFun hy (r.cast hrows_j₀)⟩
      exact (notMem_range_mulVecLin_iff_dotProduct_ne_zero hS₀_rank a.2.1 ha_ker.1 v).mp hnot
    have hdel := downDel_rref ht' j_row hM hM0 hpiv_lt hdown.2
    have htk : t' + 1 ≤ Module.finrank F X := hdel.1; let M' := downDel ht' htk j_row M
    have hM' := hdel.2.1; have hM'0 := hdel.2.2.1; have hpiv_iff := hdel.2.2.2.1
    have hess_lt' : ∀ c' : Fin m', c'.val < t' → IsEssential M' c' := fun c' hc' ↦
      isEssential_downDel_lt ht' j_row hM hM0 htk hM' hM'0 hdel.2.2.2.2.2 hrows_j₀
        hrank_j₀ rfl ha_ker.2 hc'
    have hess_ge' : ∀ c' : Fin m', t' ≤ c'.val →
        (IsEssential M' c' ↔ IsEssential M (colEmbed ht' j_row c')) := fun c' hc' ↦
      isEssential_downDel_ge ht' j_row hM hM0 hpiv_lt hdown.2 htk hM' hM'0 hpiv_iff
        hdel.2.2.2.2.1 hdel.2.2.2.2.2 hrows_j₀ rfl ha_ker.2 hc'
    have hprim' : IsPrimary (Submodule.span F (Set.range M')) := by
      rw [isPrimary_span_iff_isPrimaryMatrix hM' hM'0]; intro c' hness hpiv
      by_cases hc' : c'.val < t'
      · exact hness (hess_lt' c' hc')
      · rw [hess_ge' c' (not_lt.mp hc')] at hness; rw [hpiv_iff c'] at hpiv
        exact ((isPrimary_span_iff_isPrimaryMatrix hM hM0).mp (hspan.symm ▸ hprim)) _ hness hpiv
    have hpath' : psiPath (Submodule.span F (Set.range M')) = deleteStepUpDown P t' ht' h1 h2 := by
      apply Combinatorics.MotzkinPath.step_injective; ext c'; rw [psiPath_step]
      by_cases hc' : c'.val < t'
      · rw [downStep_P'_up P ht' h1 h2 hup c' hc', psiStep_span_eq_up_iff hM' hM'0]
        have hp_c' : matrixPivotCol hM'.isRowEchelon hM'0 ⟨c'.val, by omega⟩ = c' :=
          Fin.ext (congrArg Fin.val (hdel.2.2.2.2.2 ⟨c'.val, by omega⟩ hc'))
        exact ⟨hess_lt' c' hc', (isPivotCol_iff_mem_range _ _ _).mpr ⟨⟨c'.val, by omega⟩, hp_c'⟩⟩
      · rw [step_deleteStepUpDown, ite_eq_right hc', ← hpath, psiPath_step,
          show (⟨c'.val + 2, by omega⟩ : Fin (m' + 2)) = colEmbed ht' j_row c' from
            Fin.ext (colEmbed_of_ge ht' j_row (not_lt.mp hc')).symm]
        exact (psiStep_span_colEmbed_eq hM hM0 hM' hM'0
          (hess_ge' c' (not_lt.mp hc')) (hpiv_iff c')).trans
          (congrArg (fun S ↦ psiStep S (colEmbed ht' j_row c')) hspan)
    (⟨Submodule.span F (Set.range M'), hprim', hpath'⟩, ⟨a, ⟨v, hv⟩⟩)

private noncomputable def downStepInvFun {F : Type*} [Field F] {m' t' : ℕ}
    (P : MotzkinPath (m' + 2)) (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up) :
    {X' : Submodule F (Fin m' → F) //
        IsPrimary X' ∧ psiPath X' = deleteStepUpDown P t' ht' h1 h2} ×
      (Σ a : NormalizedLastOne F (t' + 1), {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0}) →
      {X : Submodule F (Fin (m' + 2) → F) // IsPrimary X ∧ psiPath X = P} :=
  fun ⟨⟨X', hprim', hpath'⟩, ⟨a, ⟨v, hv⟩⟩⟩ ↦
    let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩
    let M' := rrefOfSubspace X'; have hM' := isReducedRowEchelon_rrefOfSubspace X'
    have hM'0 := row_ne_zero_rrefOfSubspace X'
    have hspan' : Submodule.span F (Set.range M') = X' := span_range_rrefOfSubspace X'
    have hup' : ∀ c' : Fin m', c'.val < t' → IsEssential M' c' ∧ IsPivotCol M' c' :=
      fun c' hc' ↦ (psiStep_eq_up_iff_isEssential_pivotal X' c').mp
        (by rw [← psiPath_step X', hpath']; exact downStep_P'_up P ht' h1 h2 hup c' hc')
    have hpiv'_lt : ∀ c' : Fin m', c'.val < t' → IsPivotCol M' c' := fun c' hc' ↦ (hup' c' hc').2
    have htk' : t' ≤ Module.finrank F X' :=
      (pivotCol_prefix_eq hM' hM'0 (by omega : t' ≤ m') hpiv'_lt).1
    let j_row := lastOneIdx a; let M := downIns ht' htk' a j_row v M'
    have hres := downIns_rref ht' htk' hM' hM'0 hpiv'_lt (fun c' hc' ↦ (hup' c' hc').1) a v hv
    have hM := hres.1; have hM0 := hres.2.1; have hpiv_lt := hres.2.2.1
    have hnp_j₀ := hres.2.2.2.1; have hess_lt := hres.2.2.2.2.1; have hess_j₀ := hres.2.2.2.2.2.1
    have hdel_r := downDel_rref ht' j_row hM hM0 hpiv_lt hnp_j₀
    have hdel_eq : downDel ht' hdel_r.1 j_row M = M' := downDel_downIns ht' htk' a j_row v M'
    have hpiv_iff : ∀ c' : Fin m', IsPivotCol M' c' ↔ IsPivotCol M (colEmbed ht' j_row c') :=
      fun c' ↦ by have := hdel_r.2.2.2.1 c'; rwa [hdel_eq] at this
    have hess_ge : ∀ c' : Fin m', t' ≤ c'.val →
        (IsEssential M' c' ↔ IsEssential M (colEmbed ht' j_row c')) := fun c' hc' ↦ by
      obtain ⟨hrows_j₀, _, ha_ker, _⟩ := hres.2.2.2.2.2.2
      have := isEssential_downDel_ge ht' j_row hM hM0 hpiv_lt hnp_j₀ hdel_r.1 hdel_r.2.1
        hdel_r.2.2.1 hdel_r.2.2.2.1 hdel_r.2.2.2.2.1 hdel_r.2.2.2.2.2 hrows_j₀ rfl ha_ker hc'
      rwa [hdel_eq] at this
    have hprim : IsPrimary (Submodule.span F (Set.range M)) := by
      rw [isPrimary_span_iff_isPrimaryMatrix hM hM0]; intro j hness hpiv
      rcases lt_trichotomy j.val (t' + 1) with hj_lt | hj_eq | hj_gt
      · exact hness (hess_lt j hj_lt)
      · exact hnp_j₀ (by rwa [← (Fin.ext hj_eq : j = ⟨t' + 1, ht'⟩)])
      · let c' : Fin m' := ⟨j.val - 2, by omega⟩; have hc' : t' ≤ c'.val := by simp [c']; omega
        have hcol : colEmbed ht' j_row c' = j :=
          Fin.ext (by rw [colEmbed_of_ge ht' j_row hc']; simp [c']; omega)
        rw [← hcol, ← hess_ge c' hc'] at hness; rw [← hcol, ← hpiv_iff c'] at hpiv
        exact ((isPrimary_span_iff_isPrimaryMatrix hM' hM'0).mp (hspan'.symm ▸ hprim')) _ hness hpiv
    have hpath : psiPath (Submodule.span F (Set.range M)) = P := by
      apply Combinatorics.MotzkinPath.step_injective; ext j; rw [psiPath_step]
      rcases lt_trichotomy j.val (t' + 1) with hj_lt | hj_eq | hj_gt
      · rw [hup j hj_lt, psiStep_span_eq_up_iff hM hM0]; exact ⟨hess_lt j hj_lt, hpiv_lt j hj_lt⟩
      · have hjj₀ : j = j₀ := Fin.ext hj_eq; subst hjj₀
        rw [h2, psiStep_span_eq_down_iff hM hM0]; exact ⟨hess_j₀, hnp_j₀⟩
      · let c' : Fin m' := ⟨j.val - 2, by omega⟩; have hc' : t' ≤ c'.val := by simp [c']; omega
        have hcol : colEmbed ht' j_row c' = j :=
          Fin.ext (by rw [colEmbed_of_ge ht' j_row hc']; simp [c']; omega)
        have hstep : (deleteStepUpDown P t' ht' h1 h2).step c' = P.step j := by
          rw [step_deleteStepUpDown, ite_eq_right (not_lt.mpr hc')]
          exact congrArg P.step (Fin.ext (by simp [c']; omega))
        rw [← hstep, ← hpath', psiPath_step, ← hcol]
        exact ((psiStep_span_colEmbed_eq hM hM0 hM' hM'0
          (hess_ge c' hc') (hpiv_iff c')).symm).trans (congrArg (fun S ↦ psiStep S c') hspan')
    ⟨Submodule.span F (Set.range M), hprim, hpath⟩

private lemma downStep_left_inv {F : Type*} [Field F] {m' t' : ℕ} (P : MotzkinPath (m' + 2))
    (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up)
    (x : {X : Submodule F (Fin (m' + 2) → F) // IsPrimary X ∧ psiPath X = P}) :
    downStepInvFun P ht' h1 h2 hup (downStepToFun P ht' h1 h2 hup x) = x := by
  rcases x with ⟨X, hprim, hpath⟩; apply Subtype.ext; dsimp only [downStepToFun, downStepInvFun]
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩; let M := rrefOfSubspace X
  have hM := isReducedRowEchelon_rrefOfSubspace X; have hM0 := row_ne_zero_rrefOfSubspace X
  have hpiv_lt : ∀ j : Fin (m' + 2), j.val < t' + 1 → IsPivotCol M j := fun j hj ↦
    ((psiStep_eq_up_iff_isEssential_pivotal X j).mp
      (by rw [← psiPath_step X, hpath]; exact hup j hj)).2
  have hdown := (psiStep_eq_down_iff_isEssential_nonpivotal X j₀).mp
    (by rw [← psiPath_step X, hpath]; exact h2)
  have hrows_j₀ : sectionRows M j₀ = t' + 1 :=
    (pivotCol_ge_lt_and_sectionRows_eq hM hM0 ht' hpiv_lt hdown.2).2.1
  have hrank_j₀ : (sectionMatrix M j₀).rank = t' := by
    rw [← psiPath_height_succ X j₀, hpath, downStep_height_succ P ht' h1 h2 hup]
  let a := downKernelVec ht' M hrows_j₀ hrank_j₀; let j_row := lastOneIdx a
  have ha_ker := (downKernelVec_mulVec ht' M hrows_j₀ hrank_j₀).2
  have hdel := downDel_rref ht' j_row hM hM0 hpiv_lt hdown.2
  have htk : t' + 1 ≤ Module.finrank F X := hdel.1; let M' := downDel ht' htk j_row M
  have hfin' := hdel.2.1.finrank_span_range hdel.2.2.1
  have hM'_eq := rrefOfSubspace_span_eq hdel.2.1 hdel.2.2.1
  have hgoal_mat : ∀ (htk₁ : t' ≤ Module.finrank F (Submodule.span F (Set.range M'))),
      Submodule.span F (Set.range (downIns ht' htk₁ a j_row
        (fun r ↦ sectionCol M j₀ (r.cast hrows_j₀.symm))
        (rrefOfSubspace (Submodule.span F (Set.range M'))))) = X := fun htk₁ ↦ by
    rw [hM'_eq, downIns_submatrix_finCast hfin' ht' htk₁ (by omega), span_range_submatrix_finCast,
      downIns_downDel_eq ht' hM hM0 hpiv_lt hdown.2 htk hrows_j₀ a ha_ker,
      span_range_submatrix_finCast, span_range_rrefOfSubspace]
  exact hgoal_mat _

private lemma downStep_right_inv {F : Type*} [Field F] {m' t' : ℕ} (P : MotzkinPath (m' + 2))
    (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up)
    (y : {X' : Submodule F (Fin m' → F) //
        IsPrimary X' ∧ psiPath X' = deleteStepUpDown P t' ht' h1 h2} ×
      (Σ a : NormalizedLastOne F (t' + 1), {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0})) :
    downStepToFun P ht' h1 h2 hup (downStepInvFun P ht' h1 h2 hup y) = y := by
  rcases y with ⟨⟨X', hprim', hpath'⟩, ⟨a, ⟨v, hv⟩⟩⟩; dsimp only [downStepToFun, downStepInvFun]
  let j₀ : Fin (m' + 2) := ⟨t' + 1, ht'⟩; let M' := rrefOfSubspace X'
  have hM' := isReducedRowEchelon_rrefOfSubspace X'; have hM'0 := row_ne_zero_rrefOfSubspace X'
  have hup' : ∀ c' : Fin m', c'.val < t' → IsEssential M' c' ∧ IsPivotCol M' c' := fun c' hc' ↦
    (psiStep_eq_up_iff_isEssential_pivotal X' c').mp
      (by rw [← psiPath_step X', hpath']; exact downStep_P'_up P ht' h1 h2 hup c' hc')
  have htk' : t' ≤ Module.finrank F X' :=
    (pivotCol_prefix_eq hM' hM'0 (by omega : t' ≤ m') fun c' hc' ↦ (hup' c' hc').2).1
  let j_row := lastOneIdx a; let M := downIns ht' htk' a j_row v M'
  obtain ⟨hM, hM0, _, _, _, _, hrows_j₀, hrank_j₀, ha_ker, hv_col⟩ := downIns_rref ht' htk' hM' hM'0
    (fun c' hc' ↦ (hup' c' hc').2) (fun c' hc' ↦ (hup' c' hc').1) a v hv
  let X := Submodule.span F (Set.range M)
  have hfin : Module.finrank F X = Module.finrank F X' + 1 := hM.finrank_span_range hM0
  have hM₁ := rrefOfSubspace_span_eq hM hM0
  have hrows₁ : sectionRows (rrefOfSubspace X) j₀ = t' + 1 := by
    rw [hM₁, sectionRows_submatrix_finCast]; exact hrows_j₀
  have hrank₁ : (sectionMatrix (rrefOfSubspace X) j₀).rank = t' := by
    rw [hM₁, rank_sectionMatrix_submatrix_finCast]; exact hrank_j₀
  have ha_eq : downKernelVec ht' (rrefOfSubspace X) hrows₁ hrank₁ = a := by
    refine downKernelVec_unique ht' _ hrows₁ hrank₁ fun d ↦ ?_
    calc ∑ r : Fin (t' + 1), a.1 r * sectionMatrix (rrefOfSubspace X) j₀ (r.cast hrows₁.symm) d
        = ∑ r : Fin (t' + 1), a.1 r * sectionMatrix M j₀ (r.cast hrows_j₀.symm) d :=
          Finset.sum_congr rfl fun r _ ↦ congrArg (fun x ↦ a.1 r * x)
            (sectionMatrix_eq_submatrix_finCast_apply hfin hM₁ j₀ hrows₁ hrows_j₀ r d)
      _ = 0 := ha_ker d
  have hv_eq : (fun r : Fin (t' + 1) ↦
      sectionCol (rrefOfSubspace X) j₀ (r.cast hrows₁.symm)) = v := by
    ext r; rw [← hv_col r]
    exact sectionCol_eq_submatrix_finCast_apply hfin hM₁ j₀ hrows₁ hrows_j₀ r
  have htk_X : t' + 1 ≤ Module.finrank F X := by omega
  have hX'_eq : Submodule.span F (Set.range (downDel ht' htk_X
      (lastOneIdx (downKernelVec ht' (rrefOfSubspace X) hrows₁ hrank₁)) (rrefOfSubspace X))) =
      X' := by
    rw [ha_eq, hM₁, downDel_submatrix_finCast hfin ht' htk_X (by omega), downDel_downIns,
      span_range_submatrix_finCast, span_range_rrefOfSubspace]
  exact Prod.ext (Subtype.ext hX'_eq)
    (sigma_subtype_ext (P := fun a v ↦ dotProduct a.1 v ≠ 0) ha_eq hv_eq)

private noncomputable def downStepEquivSigma {F : Type*} [Field F] {m' t' : ℕ}
    (P : MotzkinPath (m' + 2)) (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up) :
    {X : Submodule F (Fin (m' + 2) → F) // IsPrimary X ∧ psiPath X = P} ≃
      {X' : Submodule F (Fin m' → F) //
        IsPrimary X' ∧ psiPath X' = deleteStepUpDown P t' ht' h1 h2} ×
      (Σ a : NormalizedLastOne F (t' + 1), {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0}) :=
  ⟨downStepToFun P ht' h1 h2 hup, downStepInvFun P ht' h1 h2 hup,
    downStep_left_inv P ht' h1 h2 hup, downStep_right_inv P ht' h1 h2 hup⟩

/-- Reduction of primary subspace counting at the first non-up step when that step is `.down`
(`s_{t+1} = D`). -/
theorem downStepCardEq {F : Type*} [Field F] [Fintype F] {m' t' : ℕ}
    (P : MotzkinPath (m' + 2)) (ht' : t' + 1 < m' + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down)
    (hup : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up)
    [DecidablePred fun X : Submodule F (Fin (m' + 2) → F) ↦ IsPrimary X ∧ psiPath X = P]
    [DecidablePred fun X' : Submodule F (Fin m' → F) ↦
      IsPrimary X' ∧ psiPath X' = deleteStepUpDown P t' ht' h1 h2] :
    (Finset.univ.filter fun X : Submodule F (Fin (m' + 2) → F) ↦ IsPrimary X ∧ psiPath X = P).card =
      (Fintype.card F - 1) * (∑ r ∈ Finset.range (t' + 1), Fintype.card F ^ (t' + r)) *
        (Finset.univ.filter fun X' : Submodule F (Fin m' → F) ↦
          IsPrimary X' ∧ psiPath X' = deleteStepUpDown P t' ht' h1 h2).card := by
  classical
  let : Fintype (NormalizedLastOne F (t' + 1)) :=
    Fintype.ofEquiv _ (Equiv.cast (normalizedLastOne_def F (t' + 1)).symm)
  rw [← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr (downStepEquivSigma P ht' h1 h2 hup), Fintype.card_prod, Fintype.card_sigma]
  simp_rw [card_dotProduct_ne_zero, Finset.sum_const, Finset.card_univ,
    card_normalizedLastOne, smul_eq_mul]
  have hsum : (∑ r ∈ Finset.range (t' + 1), Fintype.card F ^ r) * Fintype.card F ^ t' =
      ∑ r ∈ Finset.range (t' + 1), Fintype.card F ^ (t' + r) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_add, add_comm r t']
  rw [← hsum]; ring

/-- For any finite field `F` of cardinality `q = Fintype.card F` and any closed Motzkin path
`P : MotzkinPath n`, the number of primary subspaces `X ≤ (Fin n → F)` with `psiPath X = P`
equals `(q - 1) ^ downCount P * motzkinWeight q P`. -/
theorem card_primary_psiPath_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (P : MotzkinPath n)
    [DecidablePred fun X : Submodule F (Fin n → F) ↦ IsPrimary X ∧ psiPath X = P] :
    (Finset.univ.filter fun X : Submodule F (Fin n → F) ↦
        IsPrimary X ∧ psiPath X = P).card =
      (Fintype.card F - 1) ^ downCount P * motzkinWeight (Fintype.card F) P := by
  revert P
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _
    cases n with
    | zero =>
      have huniq : ∀ X : Submodule F (Fin 0 → F), X = ⊥ := fun X ↦ by
        ext x; rw [Subsingleton.elim x 0]; exact iff_of_true X.zero_mem (Submodule.zero_mem _)
      rw [Finset.filter_true_of_mem fun X _ ↦ ⟨fun j _ ↦ j.elim0,
        Combinatorics.MotzkinPath.step_injective (funext fun j ↦ j.elim0)⟩]
      trans 1
      · refine Finset.card_eq_one.mpr ⟨⊥, ?_⟩
        ext X; simp only [Finset.mem_singleton, Finset.mem_univ, true_iff]; exact huniq X
      · simp [downCount_zero, motzkinWeight_zero]
    | succ m =>
      classical
      obtain ⟨j₀, hj₀_ne, hup⟩ := exists_first_step_ne_up (Nat.succ_pos m) P
      cases hs : P.step j₀ with
      | up => exact absurd hs hj₀_ne
      | level =>
        let P' := deleteStepLevel P j₀ hs; have hih := ih m (Nat.lt_succ_self m) P'
        have hht : P.height j₀.castSucc = j₀.val :=
          height_eq_of_forall_lt_up P j₀.val (Nat.le_of_lt j₀.isLt) fun j hj ↦ hup j hj
        rw [levelStepCardEq P j₀ hs hup, hih, downCount_deleteStepLevel P j₀ hs,
          motzkinWeight_deleteStepLevel (Fintype.card F) P j₀ hs, hht]; ring
      | down =>
        have hj₀_pos : 0 < j₀.val := by
          by_contra h0
          have hj₀_zero : j₀ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
          have hnxt := P.nextHeight?_height_castSucc j₀; subst hj₀_zero
          rw [hs, Fin.castSucc_zero, P.height_zero,
            Combinatorics.MotzkinStep.nextHeight?_down_zero] at hnxt
          cases hnxt
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := j₀.isLt; omega : m ≠ 0)
        obtain ⟨t', ht'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₀.val ≠ 0)
        have ht' : t' + 1 < m' + 2 := by have := j₀.isLt; omega
        have h1 : P.step ⟨t', by omega⟩ = .up := hup ⟨t', by omega⟩ (by change t' < j₀.val; omega)
        have h2 : P.step ⟨t' + 1, ht'⟩ = .down := by
          rw [show (⟨t' + 1, ht'⟩ : Fin (m' + 2)) = j₀ from Fin.ext ht'_eq.symm, hs]
        have hup' : ∀ j : Fin (m' + 2), j.val < t' + 1 → P.step j = .up :=
          fun j hj ↦ hup j (by change j.val < j₀.val; omega)
        let P' := deleteStepUpDown P t' ht' h1 h2; have hih := ih m' (by omega) P'
        have hht : P.height ⟨t', by omega⟩ = t' :=
          height_eq_of_forall_lt_up P t' (by omega) fun j hj ↦ hup' j (by omega)
        rw [downStepCardEq P ht' h1 h2 hup', hih, downCount_deleteStepUpDown P t' ht' h1 h2,
          motzkinWeight_deleteStepUpDown (Fintype.card F) P t' ht' h1 h2, hht, pow_succ]; ring

/-- `Fintype.card` version of the primary-subspace count `(q - 1) ^ downCount P *
motzkinWeight q P` for subspaces with `psiPath X = P`. -/
theorem fintypeCard_primary_psiPath_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (P : MotzkinPath n)
    [Fintype {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P}] :
    Fintype.card {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P} =
      (Fintype.card F - 1) ^ downCount P * motzkinWeight (Fintype.card F) P := by
  classical
  exact (Fintype.card_congr (Equiv.refl _)).trans
    ((Fintype.card_subtype _).trans (card_primary_psiPath_eq P))

/-- `Nat.card` version of the primary-subspace count `(q - 1) ^ downCount P * motzkinWeight q P`
for subspaces with `psiPath X = P`. -/
theorem natCard_primary_psiPath_eq {F : Type*} [Field F] [Finite F] {n : ℕ}
    (P : MotzkinPath n) :
    Nat.card {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P} =
      (Nat.card F - 1) ^ downCount P * motzkinWeight (Nat.card F) P := by
  cases nonempty_fintype F; classical
  rw [Nat.card_eq_fintype_card, fintypeCard_primary_psiPath_eq P, Nat.card_eq_fintype_card]

end DownStepCase

end Papers.arxiv_2407_06559
