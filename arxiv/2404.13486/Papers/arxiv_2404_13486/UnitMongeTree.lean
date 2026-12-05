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

public import Papers.arxiv_2404_13486.SubgridSolver
public import Papers.arxiv_2404_13486.MPCSearch

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Block Compaction and 2-Query Tree Rank Identities

This module establishes the subproblem compaction identities (`main.tex:357-360`) and the unified
vertical/horizontal 2-query `rankLt` identities for $\delta_{q, r}$ (`main.tex:546-581`) of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`).

## Main definitions

- `rowEmbA`, `colEmbB`, `subPermA`, `subPermB`: order-preserving compaction of the $H$ block
  slices $P_{A, q}, P_{B, q}$ into $B \times B$ permutations.
- `rootKey`, `treeKey`: lexicographic search keys reducing every $\delta_{q, r}$ interval
  increment along both vertical and horizontal grid lines to two `rankLt` queries.

## Main results

- `unionPerm_rowEmbA`: `unionPerm` equals the lifted recursive `permBoxdot` of `subPermA` and
  `subPermB`.
- `sortRowsByColor_eq`, `sortColsByColor_eq`: exact sorted-list specifications for MPC compaction.
- `blockDelta_col_zero_eq`, `blockDelta_col_step_rankLt`, `blockDelta_row_zero_eq`,
  `blockDelta_row_step_rankLt`: unified 2-query `rankLt` identities for vertical and horizontal
  grid lines.
-/

public section

namespace Papers.arxiv_2404_13486

section BlockCompaction

variable {H B : ℕ}

/-- Cardinality of rows of color `q` equals `B`. -/
theorem card_rowColor_eq (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    (Finset.univ.filter fun r : Fin (H * B) ↦ rowColor σA r = q).card = B := by
  have hbij : Finset.card (Finset.univ.filter fun r : Fin (H * B) ↦ rowColor σA r = q) =
      Finset.card (Finset.univ : Finset (Fin B)) := by
    refine Finset.card_bij
      (fun r _ ↦ ⟨(σA r).val % B, Nat.mod_lt _ hB⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : (σA r₁).val / B = q.val := by
        rw [← rowColor_val]; exact congrArg Fin.val (Finset.mem_filter.mp hr₁).2
      have h2 : (σA r₂).val / B = q.val := by
        rw [← rowColor_val]; exact congrArg Fin.val (Finset.mem_filter.mp hr₂).2
      have hm : (σA r₁).val % B = (σA r₂).val % B := congrArg Fin.val heq
      have hval : (σA r₁).val = (σA r₂).val := by
        have d1 := Nat.div_add_mod' (σA r₁).val B
        have d2 := Nat.div_add_mod' (σA r₂).val B
        rw [h1] at d1; rw [h2] at d2; omega
      exact σA.injective (Fin.ext hval)
    · intro j _
      have hlt : q.val * B + j.val < H * B := by
        have hq : q.val + 1 ≤ H := q.isLt
        have hmul : (q.val + 1) * B ≤ H * B := Nat.mul_le_mul_right B hq
        have hadd : (q.val + 1) * B = q.val * B + B := Nat.succ_mul q.val B
        omega
      let x : Fin (H * B) := ⟨q.val * B + j.val, hlt⟩
      refine ⟨σA.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · apply Fin.ext
        rw [rowColor_val, Equiv.apply_symm_apply]
        change (q.val * B + j.val) / B = q.val
        rw [mul_comm q.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, add_zero]
      · apply Fin.ext
        change (σA (σA.symm x)).val % B = j.val
        rw [Equiv.apply_symm_apply]
        change (q.val * B + j.val) % B = j.val
        rw [mul_comm q.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simpa using hbij

/-- Column color of `σB` equals row color of `σB.symm`. -/
theorem colColor_eq_rowColor_symm (σB : Equiv.Perm (Fin (H * B))) (c : Fin (H * B)) :
    colColor σB c = rowColor σB.symm c :=
  Fin.ext (by rw [colColor_val, rowColor_val])

/-- Cardinality of columns of color `q` equals `B`. -/
theorem card_colColor_eq (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    (Finset.univ.filter fun c : Fin (H * B) ↦ colColor σB c = q).card = B := by
  have heq : (Finset.univ.filter fun c : Fin (H * B) ↦ colColor σB c = q) =
      (Finset.univ.filter fun c : Fin (H * B) ↦ rowColor σB.symm c = q) := by
    ext c; simp [colColor_eq_rowColor_symm]
  rw [heq]
  exact card_rowColor_eq hB σB.symm q

/-- Strictly increasing enumeration of the `B` rows of color `q` in `σA`. -/
def rowEmbA (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    Fin B ↪o Fin (H * B) :=
  (Finset.univ.filter fun r : Fin (H * B) ↦ rowColor σA r = q).orderEmbOfFin
    (card_rowColor_eq hB σA q)

/-- Strictly increasing enumeration of the `B` columns of color `q` in `σB`. -/
def colEmbB (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    Fin B ↪o Fin (H * B) :=
  (Finset.univ.filter fun c : Fin (H * B) ↦ colColor σB c = q).orderEmbOfFin
    (card_colColor_eq hB σB q)

/-- Every image of `rowEmbA hB σA q` has row color `q`. -/
theorem rowColor_rowEmbA (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H) (t : Fin B) :
    rowColor σA (rowEmbA hB σA q t) = q :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (card_rowColor_eq hB σA q) t)).2

/-- Every image of `colEmbB hB σB q` has column color `q`. -/
theorem colColor_colEmbB (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H) (t : Fin B) :
    colColor σB (colEmbB hB σB q t) = q :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (card_colColor_eq hB σB q) t)).2

/-- Exact range characterization of `rowEmbA`. -/
theorem mem_range_rowEmbA_iff (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (r : Fin (H * B)) :
    r ∈ Set.range (rowEmbA hB σA q) ↔ rowColor σA r = q := by
  have hr : Set.range (rowEmbA hB σA q) =
      ↑(Finset.univ.filter fun r' : Fin (H * B) ↦ rowColor σA r' = q) := by
    unfold rowEmbA
    exact Finset.range_orderEmbOfFin _ (card_rowColor_eq hB σA q)
  rw [hr]; simp

/-- Exact range characterization of `colEmbB`. -/
theorem mem_range_colEmbB_iff (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H)
    (c : Fin (H * B)) :
    c ∈ Set.range (colEmbB hB σB q) ↔ colColor σB c = q := by
  have hc : Set.range (colEmbB hB σB q) =
      ↑(Finset.univ.filter fun c' : Fin (H * B) ↦ colColor σB c' = q) := by
    unfold colEmbB
    exact Finset.range_orderEmbOfFin _ (card_colColor_eq hB σB q)
  rw [hc]; simp

/-- Compacted `B × B` permutation for the `q`-th block of `σA`. -/
noncomputable def subPermA (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    Equiv.Perm (Fin B) :=
  Equiv.ofBijective
    (fun t : Fin B ↦ ⟨(σA (rowEmbA hB σA q t)).val % B, Nat.mod_lt _ hB⟩)
    ((Finite.injective_iff_bijective).mp fun t₁ t₂ heq ↦ by
      have h1 : (σA (rowEmbA hB σA q t₁)).val / B = q.val := by
        rw [← rowColor_val]; exact congrArg Fin.val (rowColor_rowEmbA hB σA q t₁)
      have h2 : (σA (rowEmbA hB σA q t₂)).val / B = q.val := by
        rw [← rowColor_val]; exact congrArg Fin.val (rowColor_rowEmbA hB σA q t₂)
      have hm : (σA (rowEmbA hB σA q t₁)).val % B = (σA (rowEmbA hB σA q t₂)).val % B :=
        congrArg Fin.val heq
      have hval : (σA (rowEmbA hB σA q t₁)).val = (σA (rowEmbA hB σA q t₂)).val := by
        have d1 := Nat.div_add_mod' (σA (rowEmbA hB σA q t₁)).val B
        have d2 := Nat.div_add_mod' (σA (rowEmbA hB σA q t₂)).val B
        rw [h1] at d1; rw [h2] at d2; omega
      exact (rowEmbA hB σA q).injective (σA.injective (Fin.ext hval)))

/-- Value equation for `subPermA`. -/
theorem subPermA_val (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) (q : Fin H) (t : Fin B) :
    (subPermA hB σA q t).val = (σA (rowEmbA hB σA q t)).val % B := by
  rfl

/-- Inverse of the compacted `B × B` permutation for the `q`-th block of `σB`:
maps compacted column rank `t` to its local row index `(σB.symm (colEmbB q t)) % B`. -/
noncomputable def subPermBInv (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    Equiv.Perm (Fin B) :=
  Equiv.ofBijective
    (fun t : Fin B ↦ ⟨(σB.symm (colEmbB hB σB q t)).val % B, Nat.mod_lt _ hB⟩)
    ((Finite.injective_iff_bijective).mp fun t₁ t₂ heq ↦ by
      have h1 : (σB.symm (colEmbB hB σB q t₁)).val / B = q.val := by
        rw [← colColor_val]; exact congrArg Fin.val (colColor_colEmbB hB σB q t₁)
      have h2 : (σB.symm (colEmbB hB σB q t₂)).val / B = q.val := by
        rw [← colColor_val]; exact congrArg Fin.val (colColor_colEmbB hB σB q t₂)
      have hm : (σB.symm (colEmbB hB σB q t₁)).val % B =
          (σB.symm (colEmbB hB σB q t₂)).val % B := congrArg Fin.val heq
      have hval : (σB.symm (colEmbB hB σB q t₁)).val =
          (σB.symm (colEmbB hB σB q t₂)).val := by
        have d1 := Nat.div_add_mod' (σB.symm (colEmbB hB σB q t₁)).val B
        have d2 := Nat.div_add_mod' (σB.symm (colEmbB hB σB q t₂)).val B
        rw [h1] at d1; rw [h2] at d2; omega
      exact (colEmbB hB σB q).injective (σB.symm.injective (Fin.ext hval)))

/-- Compacted `B × B` permutation for the `q`-th block of `σB`. -/
noncomputable def subPermB (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    Equiv.Perm (Fin B) :=
  (subPermBInv hB σB q).symm

/-- Value equation for `(subPermB hB σB q).symm`. -/
theorem subPermB_symm_val (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) (q : Fin H) (t : Fin B) :
    ((subPermB hB σB q).symm t).val = (σB.symm (colEmbB hB σB q t)).val % B := by
  rfl

/-- `unionPerm` at `rowEmbA q t` equals `colEmbB q` applied to the recursive `permBoxdot` of
`subPermA q` and `subPermB q` (`main.tex:358-360, 544`). -/
theorem unionPerm_rowEmbA (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H) (t : Fin B) :
    unionPerm hB σA σB (rowEmbA hB σA q t) =
      colEmbB hB σB q (permBoxdot (subPermA hB σA q) (subPermB hB σB q) t) := by
  have hcomp := boxdot_compact
    (rowEmbA hB σA q) (colEmbB hB σB q)
    (blockA hB σA q) (blockB hB σB q)
    (subPermA hB σA q).toPEquiv (subPermB hB σB q).toPEquiv
    (fun r hr ↦ by
      cases h : blockA hB σA q r with
      | none => rfl
      | some j =>
        exfalso
        have hval := (blockA_eq_some_iff hB σA q r j).mp h
        have hcol : rowColor σA r = q := by
          apply Fin.ext; rw [rowColor_val, hval, mul_comm q.val B,
            Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, add_zero]
        exact hr ((mem_range_rowEmbA_iff hB σA q r).mpr hcol))
    (fun r' j ↦ by
      rw [blockA_eq_some_iff]
      simp only [Equiv.toPEquiv_apply, Option.some.injEq, Fin.ext_iff, subPermA_val]
      have hdiv : (σA (rowEmbA hB σA q r')).val / B = q.val := by
        rw [← rowColor_val]; exact congrArg Fin.val (rowColor_rowEmbA hB σA q r')
      have hdm := Nat.div_add_mod' (σA (rowEmbA hB σA q r')).val B
      rw [hdiv] at hdm
      constructor
      · intro h; omega
      · intro h; omega)
    (fun c hc ↦ by
      cases h : (blockB hB σB q).symm c with
      | none => rfl
      | some j =>
        exfalso
        have hval := (blockB_eq_some_iff hB σB q j c).mp ((blockB hB σB q).eq_some_iff.mp h)
        have hcol : colColor σB c = q := by
          apply Fin.ext; rw [colColor_val, hval, mul_comm q.val B,
            Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, add_zero]
        exact hc ((mem_range_colEmbB_iff hB σB q c).mpr hcol))
    (fun j c' ↦ by
      rw [blockB_eq_some_iff]
      simp only [Equiv.toPEquiv_apply, Option.some.injEq]
      rw [← Equiv.eq_symm_apply, Fin.ext_iff, subPermB_symm_val]
      have hdiv : (σB.symm (colEmbB hB σB q c')).val / B = q.val := by
        rw [← colColor_val]; exact congrArg Fin.val (colColor_colEmbB hB σB q c')
      have hdm := Nat.div_add_mod' (σB.symm (colEmbB hB σB q c')).val B
      rw [hdiv] at hdm
      constructor
      · intro h; omega
      · intro h; omega)
  set c' := permBoxdot (subPermA hB σA q) (subPermB hB σB q) t
  have hbd : boxdot (subPermA hB σA q).toPEquiv (subPermB hB σB q).toPEquiv t = some c' := by
    rw [← toPEquiv_permBoxdot]; rfl
  have hbc : blockC hB σA σB q (rowEmbA hB σA q t) = some (colEmbB hB σB q c') := by
    rw [blockC_eq_boxdot, hcomp]
    exact ⟨t, c', rfl, rfl, hbd⟩
  exact ((blockC_eq_some_iff hB σA σB q _ _).mp hbc).2

/-- Helper: two sorted lists that are permutations of each other are equal. -/
private lemma eq_of_perm_of_pairwise_le {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise' h1 h2

/-- Exact sorted-list specification for MPC compaction of `σA`: sorting
`[(rowColor σA r, r, (σA r) % B) | r : Fin (H * B)]` produces the exact concatenation over
`q : Fin H, t : Fin B` of `(q, rowEmbA q t, subPermA q t)`. -/
theorem sortRowsByColor_eq (hB : 0 < B) (σA : Equiv.Perm (Fin (H * B))) :
    (List.ofFn fun r : Fin (H * B) ↦
      toLex ((rowColor σA r).val, toLex (r.val, (σA r).val % B))).mergeSort
        (fun x y ↦ decide (x ≤ y)) =
    List.ofFn fun idx : Fin (H * B) ↦
      let q : Fin H := ⟨idx.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ idx.isLt)⟩
      let t : Fin B := ⟨idx.val % B, Nat.mod_lt _ hB⟩
      toLex (q.val, toLex ((rowEmbA hB σA q t).val, (subPermA hB σA q t).val)) := by
  let f : Fin (H * B) → Lex (ℕ × Lex (ℕ × ℕ)) := fun r ↦
    toLex ((rowColor σA r).val, toLex (r.val, (σA r).val % B))
  let g : Fin (H * B) → Lex (ℕ × Lex (ℕ × ℕ)) := fun idx ↦
    let q : Fin H := ⟨idx.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ idx.isLt)⟩
    let t : Fin B := ⟨idx.val % B, Nat.mod_lt _ hB⟩
    toLex (q.val, toLex ((rowEmbA hB σA q t).val, (subPermA hB σA q t).val))
  have hequiv : ∃ e : Fin (H * B) ≃ Fin (H * B), ∀ idx, g idx = f (e idx) := by
    let eFun : Fin (H * B) → Fin (H * B) := fun idx ↦
      rowEmbA hB σA ⟨idx.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ idx.isLt)⟩
        ⟨idx.val % B, Nat.mod_lt _ hB⟩
    have hinj : Function.Injective eFun := by
      intro i₁ i₂ heq
      have hcol := congrArg (rowColor σA) heq
      simp only [eFun, rowColor_rowEmbA] at hcol
      have hq : i₁.val / B = i₂.val / B := congrArg Fin.val hcol
      have hqFin : (⟨i₁.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ i₁.isLt)⟩ : Fin H) =
          ⟨i₂.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ i₂.isLt)⟩ := Fin.ext hq
      dsimp only [eFun] at heq
      rw [hqFin] at heq
      have ht : i₁.val % B = i₂.val % B := congrArg Fin.val ((rowEmbA hB σA _).injective heq)
      apply Fin.ext
      have d1 := Nat.div_add_mod' i₁.val B
      have d2 := Nat.div_add_mod' i₂.val B
      rw [hq] at d1; omega
    refine ⟨Equiv.ofBijective eFun ((Finite.injective_iff_bijective).mp hinj), fun idx ↦ ?_⟩
    change g idx = f (eFun idx)
    dsimp only [g, f, eFun]
    rw [rowColor_rowEmbA, subPermA_val]
  rcases hequiv with ⟨e, he⟩
  have hperm_fg : (List.ofFn g).Perm (List.ofFn f) := by
    have h1 : List.ofFn g = List.ofFn (f ∘ e) := congrArg List.ofFn (funext he)
    rw [h1, List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
    refine List.Perm.map f ?_
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).mpr fun x ↦ ?_
    · exact (List.nodup_finRange _).map e.injective
    · simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨e.symm x, Equiv.apply_symm_apply e x⟩
  have hperm : ((List.ofFn f).mergeSort (fun x y ↦ decide (x ≤ y))).Perm (List.ofFn g) :=
    (List.mergeSort_perm _ _).trans hperm_fg.symm
  have hpw1 : ((List.ofFn f).mergeSort (fun x y ↦ decide (x ≤ y))).Pairwise (· ≤ ·) :=
    List.Pairwise.imp (fun h ↦ of_decide_eq_true h)
      (List.pairwise_mergeSort (fun _ _ _ hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
        (fun a c ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a c) _)
  have hpw2 : (List.ofFn g).Pairwise (· ≤ ·) := by
    rw [List.ofFn_eq_map, List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {i₁ i₂} hlt ↦ ?_
    have hlt' : i₁.val < i₂.val := hlt
    dsimp only [g]
    have hq_le : i₁.val / B ≤ i₂.val / B := Nat.div_le_div_right (le_of_lt hlt')
    by_cases hq_eq : i₁.val / B = i₂.val / B
    · have ht_lt : i₁.val % B < i₂.val % B := by
        have d1 := Nat.div_add_mod' i₁.val B
        have d2 := Nat.div_add_mod' i₂.val B
        rw [hq_eq] at d1; omega
      let q₂ : Fin H := ⟨i₂.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ i₂.isLt)⟩
      have hqFin : (⟨i₁.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ i₁.isLt)⟩ : Fin H) = q₂ :=
        Fin.ext hq_eq
      rw [hqFin]
      have hr_lt : (rowEmbA hB σA q₂ ⟨i₁.val % B, Nat.mod_lt _ hB⟩).val <
          (rowEmbA hB σA q₂ ⟨i₂.val % B, Nat.mod_lt _ hB⟩).val :=
        (rowEmbA hB σA q₂).strictMono ht_lt
      rw [hq_eq]
      exact le_of_lt (Prod.Lex.right _ (Prod.Lex.left _ _ hr_lt))
    · have hq_lt : i₁.val / B < i₂.val / B := lt_of_le_of_ne hq_le hq_eq
      exact le_of_lt (Prod.Lex.left _ _ hq_lt)
  exact eq_of_perm_of_pairwise_le hperm hpw1 hpw2

/-- Exact sorted-list specification for MPC compaction of `σB`: sorting
`[(colColor σB c, c, (σB.symm c) % B) | c : Fin (H * B)]` produces the exact concatenation over
`q : Fin H, t : Fin B` of `(q, colEmbB q t, (subPermB q).symm t)`. -/
theorem sortColsByColor_eq (hB : 0 < B) (σB : Equiv.Perm (Fin (H * B))) :
    (List.ofFn fun c : Fin (H * B) ↦
      toLex ((colColor σB c).val, toLex (c.val, (σB.symm c).val % B))).mergeSort
        (fun x y ↦ decide (x ≤ y)) =
    List.ofFn fun idx : Fin (H * B) ↦
      let q : Fin H := ⟨idx.val / B, Nat.div_lt_of_lt_mul (mul_comm H B ▸ idx.isLt)⟩
      let t : Fin B := ⟨idx.val % B, Nat.mod_lt _ hB⟩
      toLex (q.val, toLex ((colEmbB hB σB q t).val, ((subPermB hB σB q).symm t).val)) := by
  have h := sortRowsByColor_eq hB σB.symm
  have hcol : ∀ c : Fin (H * B), colColor σB c = rowColor σB.symm c :=
    colColor_eq_rowColor_symm σB
  have hemb : ∀ q : Fin H, colEmbB hB σB q = rowEmbA hB σB.symm q := fun q ↦
    DFunLike.coe_injective <|
      Finset.orderEmbOfFin_unique (card_rowColor_eq hB σB.symm q)
        (fun t ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hcol _).symm.trans (colColor_colEmbB hB σB q t)⟩)
        (colEmbB hB σB q).strictMono
  have hperm : ∀ q : Fin H, ∀ t : Fin B,
      ((subPermB hB σB q).symm t).val = (subPermA hB σB.symm q t).val := fun q t ↦ by
    rw [subPermB_symm_val, subPermA_val, hemb]
  simpa [hcol, hemb, hperm] using h

end BlockCompaction

section TreeRankIdentities

variable {H B : ℕ}

/-- Root-level lexicographic key `(color x, perm x)` for initial `δ_{q, r}(0, j)` evaluation. -/
def rootKey {n : ℕ} (perm : Fin n → Fin n) (col : Fin n → Fin H) (x : Fin n) : Lex (ℕ × ℕ) :=
  toLex ((col x).val, (perm x).val)

/-- Tree-level lexicographic key `(x / s, color x, perm x)` for block size `s > 0`. -/
def treeKey {n : ℕ} (perm : Fin n → Fin n) (col : Fin n → Fin H) (s : ℕ) (x : Fin n) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (x.val / s, toLex ((col x).val, (perm x).val))

/-- Lexicographic comparison characterization for `rootKey`. -/
theorem rootKey_lt_iff {n : ℕ} (perm : Fin n → Fin n) (col : Fin n → Fin H) (x : Fin n)
    (c p : ℕ) :
    rootKey perm col x < toLex (c, p) ↔
      (col x).val < c ∨ (col x).val = c ∧ (perm x).val < p := by
  unfold rootKey
  simp only [Prod.Lex.lt_iff, ofLex_toLex]

/-- Lexicographic comparison characterization for `treeKey`. -/
theorem treeKey_lt_iff {n : ℕ} (perm : Fin n → Fin n) (col : Fin n → Fin H) (s : ℕ) (x : Fin n)
    (w c p : ℕ) :
    treeKey perm col s x < toLex (w, toLex (c, p)) ↔
      x.val / s < w ∨ x.val / s = w ∧ ((col x).val < c ∨ (col x).val = c ∧ (perm x).val < p) := by
  unfold treeKey
  simp only [Prod.Lex.lt_iff, ofLex_toLex]

/-- Helper: `blockDist q i j` equals the number of rows `r ≥ i` of color `q` with
`unionPerm r < j`. -/
theorem blockDist_eq_card_unionPerm (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (q : Fin H) (i j : Fin (H * B + 1)) :
    blockDist hB σA σB q i j =
      (Finset.univ.filter fun r : Fin (H * B) ↦
        i.val ≤ r.val ∧ rowColor σA r = q ∧ (unionPerm hB σA σB r).val < j.val).card := by
  rw [blockDist_eq_distMatrix, distMatrix_eq_sum]
  have hrow : ∀ r : Fin (H * B),
      (∑ c : Fin (H * B), if i.val ≤ r.val ∧ c.val < j.val then
        ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c else 0) =
      if i.val ≤ r.val ∧ rowColor σA r = q ∧ (unionPerm hB σA σB r).val < j.val then 1 else 0 := by
    intro r
    have h1 : ∀ c : Fin (H * B),
        (if i.val ≤ r.val ∧ c.val < j.val then
          ((blockC hB σA σB q).toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c else 0) =
        if c = unionPerm hB σA σB r then
          (if i.val ≤ r.val ∧ rowColor σA r = q ∧ (unionPerm hB σA σB r).val < j.val then 1 else 0)
        else 0 := by
      intro c
      simp only [PEquiv.toMatrix_apply, Option.mem_def, blockC_eq_some_iff]
      by_cases hc : c = unionPerm hB σA σB r
      · subst hc; by_cases hi : i.val ≤ r.val <;> by_cases hq : rowColor σA r = q <;>
          by_cases hj : (unionPerm hB σA σB r).val < j.val <;> simp [hi, hq, hj]
      · have hne : unionPerm hB σA σB r ≠ c := Ne.symm hc
        simp [hc, hne]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow, Finset.sum_boole, Nat.cast_id]

/-- Helper: `blockDist q i j` counted over columns `c < j` of color `q` with
`i ≤ (unionPerm)⁻¹ c`. -/
theorem blockDist_eq_card_unionPerm_symm (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (q : Fin H) (i j : Fin (H * B + 1)) :
    blockDist hB σA σB q i j =
      (Finset.univ.filter fun c : Fin (H * B) ↦
        c.val < j.val ∧ colColor σB c = q ∧ i.val ≤ ((unionPerm hB σA σB).symm c).val).card := by
  rw [blockDist_eq_card_unionPerm]
  refine Finset.card_bij (fun r _ ↦ unionPerm hB σA σB r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨hr.2.2, ?_, ?_⟩
    · rw [colColor_unionPerm]; exact hr.2.1
    · rw [Equiv.symm_apply_apply]; exact hr.1
  · intro r₁ _ r₂ _ heq; exact (unionPerm hB σA σB).injective heq
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨(unionPerm hB σA σB).symm c, ?_, Equiv.apply_symm_apply _ c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hc.2.2, ?_, by rw [Equiv.apply_symm_apply]; exact hc.1⟩
    have hcc := colColor_unionPerm hB σA σB ((unionPerm hB σA σB).symm c)
    rw [Equiv.apply_symm_apply] at hcc
    rw [← hcc]; exact hc.2.1

/-- `rankLt` of `(rowColor, unionPerm)` at `(x, j)` equals `x * B + blockDist x 0 j`. -/
theorem rankLt_rootKey_col (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (x : Fin H) (j : Fin (H * B + 1)) :
    rankLt (rootKey (unionPerm hB σA σB) (rowColor σA)) (toLex (x.val, j.val)) =
      x.val * B + blockDist hB σA σB x 0 j := by
  rw [rankLt_eq_card_filter, blockDist_eq_card_unionPerm]
  have hlt_iff : ∀ r : Fin (H * B),
      rootKey (unionPerm hB σA σB) (rowColor σA) r < toLex (x.val, j.val) ↔
        (rowColor σA r).val < x.val ∨
        (rowColor σA r = x ∧ (unionPerm hB σA σB r).val < j.val) := by
    intro r
    simp only [rootKey, Prod.Lex.lt_iff, ofLex_toLex]
    constructor
    · rintro (h | ⟨heq, hlt⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Fin.ext heq, hlt⟩
    · rintro (h | ⟨heq, hlt⟩)
      · exact Or.inl h
      · exact Or.inr ⟨congrArg Fin.val heq, hlt⟩
  have hsplit :
      (Finset.univ.filter fun r : Fin (H * B) ↦
        rootKey (unionPerm hB σA σB) (rowColor σA) r < toLex (x.val, j.val)) =
      (Finset.univ.filter fun r : Fin (H * B) ↦ (rowColor σA r).val < x.val) ∪
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (0 : Fin (H * B + 1)).val ≤ r.val ∧ rowColor σA r = x ∧
          (unionPerm hB σA σB r).val < j.val) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hlt_iff,
      Fin.val_zero, Nat.zero_le]
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Fin (H * B) ↦ (rowColor σA r).val < x.val)
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (0 : Fin (H * B + 1)).val ≤ r.val ∧ rowColor σA r = x ∧
          (unionPerm hB σA σB r).val < j.val) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := (Finset.mem_filter.mp hr1).2
    have h2 := (Finset.mem_filter.mp hr2).2.2.1
    rw [h2] at h1; exact lt_irrefl _ h1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  have hbiU : (Finset.univ.filter fun r : Fin (H * B) ↦ (rowColor σA r).val < x.val) =
      (Finset.univ.filter fun y : Fin H ↦ y.val < x.val).biUnion fun y ↦
        Finset.univ.filter fun r : Fin (H * B) ↦ rowColor σA r = y := by
    ext r; simp
  rw [hbiU, Finset.card_biUnion]
  · simp_rw [card_rowColor_eq hB σA]
    rw [Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun y : Fin H ↦ y.val < x.val).card = x.val := by
      have : (Finset.univ.filter fun y : Fin H ↦ y.val < x.val).card =
          (Finset.range x.val).card := by
        refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h; exact Fin.ext h
        · intro k hk
          have hlt := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_trans hlt x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [this, Finset.card_range]
    exact hcard
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)

/-- `rankLt` of `(colColor, unionPerm⁻¹)` at `(x, i)` equals
`(x + 1) * B - blockDist x i (H * B)`. -/
theorem rankLt_rootKey_row (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (x : Fin H) (i : Fin (H * B + 1)) :
    rankLt (rootKey (unionPerm hB σA σB).symm (colColor σB)) (toLex (x.val, i.val)) +
      blockDist hB σA σB x i (Fin.last (H * B)) = (x.val + 1) * B := by
  rw [rankLt_eq_card_filter, blockDist_eq_card_unionPerm_symm]
  have hlt_iff : ∀ c : Fin (H * B),
      rootKey (unionPerm hB σA σB).symm (colColor σB) c < toLex (x.val, i.val) ↔
        (colColor σB c).val < x.val ∨
        (colColor σB c = x ∧ ((unionPerm hB σA σB).symm c).val < i.val) := by
    intro c
    simp only [rootKey, Prod.Lex.lt_iff, ofLex_toLex]
    constructor
    · rintro (h | ⟨heq, hlt⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Fin.ext heq, hlt⟩
    · rintro (h | ⟨heq, hlt⟩)
      · exact Or.inl h
      · exact Or.inr ⟨congrArg Fin.val heq, hlt⟩
  have hS1 : (Finset.univ.filter fun c : Fin (H * B) ↦
      rootKey (unionPerm hB σA σB).symm (colColor σB) c < toLex (x.val, i.val)) =
      (Finset.univ.filter fun c : Fin (H * B) ↦ (colColor σB c).val < x.val) ∪
      (Finset.univ.filter fun c : Fin (H * B) ↦
        colColor σB c = x ∧ ((unionPerm hB σA σB).symm c).val < i.val) := by
    ext c; simp [hlt_iff]
  have hS2 : (Finset.univ.filter fun c : Fin (H * B) ↦
      c.val < (Fin.last (H * B)).val ∧ colColor σB c = x ∧
        i.val ≤ ((unionPerm hB σA σB).symm c).val) =
      (Finset.univ.filter fun c : Fin (H * B) ↦
        colColor σB c = x ∧ i.val ≤ ((unionPerm hB σA σB).symm c).val) := by
    ext c; simp [Fin.val_last]
  have hdisj1 : Disjoint
      (Finset.univ.filter fun c : Fin (H * B) ↦ (colColor σB c).val < x.val)
      (Finset.univ.filter fun c : Fin (H * B) ↦
        colColor σB c = x ∧ ((unionPerm hB σA σB).symm c).val < i.val) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2.1
    rw [b] at a; exact lt_irrefl _ a
  have hdisj2 : Disjoint
      (Finset.univ.filter fun c : Fin (H * B) ↦
        colColor σB c = x ∧ ((unionPerm hB σA σB).symm c).val < i.val)
      (Finset.univ.filter fun c : Fin (H * B) ↦
        colColor σB c = x ∧ i.val ≤ ((unionPerm hB σA σB).symm c).val) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2
    omega
  have hunion2 :
      (Finset.univ.filter fun c : Fin (H * B) ↦
        colColor σB c = x ∧ ((unionPerm hB σA σB).symm c).val < i.val) ∪
      (Finset.univ.filter fun c : Fin (H * B) ↦
        colColor σB c = x ∧ i.val ≤ ((unionPerm hB σA σB).symm c).val) =
      Finset.univ.filter fun c : Fin (H * B) ↦ colColor σB c = x := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hS1, hS2, Finset.card_union_of_disjoint hdisj1, add_assoc,
    ← Finset.card_union_of_disjoint hdisj2, hunion2, card_colColor_eq hB σB x]
  have hlt_card : (Finset.univ.filter fun c : Fin (H * B) ↦ (colColor σB c).val < x.val).card =
      x.val * B := by
    have hbiU : (Finset.univ.filter fun c : Fin (H * B) ↦ (colColor σB c).val < x.val) =
        (Finset.univ.filter fun y : Fin H ↦ y.val < x.val).biUnion fun y ↦
          Finset.univ.filter fun c : Fin (H * B) ↦ colColor σB c = y := by
      ext c; simp
    rw [hbiU, Finset.card_biUnion]
    · simp_rw [card_colColor_eq hB σB]
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      have : (Finset.univ.filter fun y : Fin H ↦ y.val < x.val).card =
          (Finset.range x.val).card := by
        refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h; exact Fin.ext h
        · intro k hk
          have hlt := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_trans hlt x.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [this, Finset.card_range]
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro c h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hlt_card]; ring

/-- Initial vertical-line value `δ_{q, r}(0, j)` expressed via root `rankLt` queries. -/
theorem blockDelta_col_zero_eq (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (j : Fin (H * B + 1)) :
    blockDelta hB σA σB q r 0 j =
      ∑ x : Fin H, if q ≤ x ∧ x < r then
        (rankLt (rootKey (unionPerm hB σA σB) (rowColor σA)) (toLex (x.val, j.val)) : ℤ) -
          (((x.val + 1) * B : ℕ) : ℤ)
      else 0 := by
  rw [blockDelta_explicit hB σA σB hqr 0 j]
  have hlast : ∀ x : Fin H, blockDist hB σA σB x 0 (Fin.last (H * B)) = B := fun x ↦ by
    rw [blockDist_eq_card_unionPerm]
    have : (Finset.univ.filter fun r₀ : Fin (H * B) ↦
        (0 : Fin (H * B + 1)).val ≤ r₀.val ∧ rowColor σA r₀ = x ∧
          (unionPerm hB σA σB r₀).val < (Fin.last (H * B)).val) =
        Finset.univ.filter fun r₀ : Fin (H * B) ↦ rowColor σA r₀ = x := by
      ext r₀; simp [Fin.val_last]
    rw [this, card_rowColor_eq hB σA x]
  have hshift :
      (blockDist hB σA σB q 0 j : ℤ) +
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) -
        (blockDist hB σA σB r 0 j : ℤ) =
      ∑ x : Fin H, if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0 := by
    have hsplit1 :
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
        (∑ x : Fin H, if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) +
          (blockDist hB σA σB r 0 j : ℤ) := by
      have h1 : ∀ x : Fin H,
          (if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
          (if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) +
            (if x = r then (blockDist hB σA σB x 0 j : ℤ) else 0) := by
        intro x
        by_cases hxr : x = r
        · subst hxr; simp [hqr]
        · have hle : (x ≤ r) ↔ (x < r) := ⟨fun h ↦ lt_of_le_of_ne h hxr, le_of_lt⟩
          simp [hxr, hle]
      simp_rw [h1, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsplit2 :
        (∑ x : Fin H, if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
        (blockDist hB σA σB q 0 j : ℤ) +
          (∑ x : Fin H, if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) := by
      have h1 : ∀ x : Fin H,
          (if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) =
          (if x = q then (blockDist hB σA σB x 0 j : ℤ) else 0) +
            (if q < x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) := by
        intro x
        by_cases hxq : x = q
        · subst hxq; simp [hqr]
        · have hle : (q ≤ x) ↔ (q < x) :=
            ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hxq), le_of_lt⟩
          simp [hxq, hle]
      simp_rw [h1, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hcomb :
      (blockDist hB σA σB q 0 j : ℤ) +
        (∑ x : Fin H, if q < x ∧ x ≤ r then (blockDist hB σA σB x 0 j : ℤ) else 0) -
        (∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x 0 (Fin.last (H * B)) : ℤ) else 0) -
        (blockDist hB σA σB r 0 j : ℤ) =
      ∑ x : Fin H, if q ≤ x ∧ x < r then ((blockDist hB σA σB x 0 j : ℤ) - (B : ℤ)) else 0 := by
    have : (∑ x : Fin H, if q ≤ x ∧ x < r then (blockDist hB σA σB x 0 j : ℤ) else 0) -
        (∑ x : Fin H, if q ≤ x ∧ x < r then
          (blockDist hB σA σB x 0 (Fin.last (H * B)) : ℤ) else 0) =
        ∑ x : Fin H, if q ≤ x ∧ x < r then ((blockDist hB σA σB x 0 j : ℤ) - (B : ℤ)) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp [hlast x]
    linarith
  rw [hcomb]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · have hr := rankLt_rootKey_col hB σA σB x j
    push_cast [hr, Nat.add_mul]
    ring
  · rfl

/-- Initial horizontal-line value `δ_{q, r}(i, 0)` expressed via the exact same root `rankLt`
formula on `(colColor, unionPerm⁻¹)`. -/
theorem blockDelta_row_zero_eq (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B + 1)) :
    blockDelta hB σA σB q r i 0 =
      ∑ x : Fin H, if q ≤ x ∧ x < r then
        (rankLt (rootKey (unionPerm hB σA σB).symm (colColor σB)) (toLex (x.val, i.val)) : ℤ) -
          (((x.val + 1) * B : ℕ) : ℤ)
      else 0 := by
  rw [blockDelta_explicit hB σA σB hqr i 0]
  have hzero : ∀ x : Fin H, ∀ i' : Fin (H * B + 1), blockDist hB σA σB x i' 0 = 0 := fun x i' ↦ by
    rw [blockDist_eq_card_unionPerm]; simp
  simp only [hzero, Nat.cast_zero, ite_self, Finset.sum_const_zero, add_zero, zero_sub, sub_zero]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · have hr := rankLt_rootKey_row hB σA σB x i
    omega
  · rfl

/-- Helper: integer increment `blockDelta q r p₂ j - blockDelta q r p₁ j` along a row range
`[p₁, p₂)` equals the cardinality of rows `r₀ ∈ [p₁, p₂)` with
`(q, j) ≤_lex (rowColor r₀, unionPerm r₀) <_lex (r, j)`. -/
private lemma blockDelta_col_diff_card (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) {p₁ p₂ : Fin (H * B + 1)} (hp : p₁ ≤ p₂)
    (j : Fin (H * B + 1)) :
    blockDelta hB σA σB q r p₂ j - blockDelta hB σA σB q r p₁ j =
      ((Finset.univ.filter fun r₀ : Fin (H * B) ↦
        p₁.val ≤ r₀.val ∧ r₀.val < p₂.val ∧
        toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
        rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)).card : ℤ) := by
  have hp_val : p₁.val ≤ p₂.val := hp
  have hp2_le : p₂.val ≤ H * B := Nat.le_of_lt_succ p₂.isLt
  have hstep : ∀ (k : ℕ) (hk : p₁.val + k ≤ p₂.val),
      blockDelta hB σA σB q r ⟨p₁.val + k, by omega⟩ j - blockDelta hB σA σB q r p₁ j =
      ((Finset.univ.filter fun r₀ : Fin (H * B) ↦
        p₁.val ≤ r₀.val ∧ r₀.val < p₁.val + k ∧
        toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
        rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)).card : ℤ) := by
    intro k hk
    induction k with
    | zero =>
      have hfin : (⟨p₁.val + 0, by omega⟩ : Fin (H * B + 1)) = p₁ := Fin.ext (by simp)
      rw [hfin, sub_self]
      have hemp : (Finset.univ.filter fun r₀ : Fin (H * B) ↦
          p₁.val ≤ r₀.val ∧ r₀.val < p₁.val + 0 ∧
          toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
          rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)) = ∅ := by
        ext r₀; simp; omega
      rw [hemp]; rfl
    | succ k ih =>
      have hlt : p₁.val + k < H * B := by omega
      let i₀ : Fin (H * B) := ⟨p₁.val + k, hlt⟩
      have hcs : i₀.castSucc = ⟨p₁.val + k, by omega⟩ := Fin.ext rfl
      have hsc : i₀.succ = ⟨p₁.val + (k + 1), by omega⟩ := Fin.ext (by simp [i₀]; omega)
      have hinc := blockDelta_row_step_eq hB σA σB hqr i₀ j
      rw [hcs, hsc] at hinc
      have hih := ih (by omega)
      have hset :
          (Finset.univ.filter fun r₀ : Fin (H * B) ↦
            p₁.val ≤ r₀.val ∧ r₀.val < p₁.val + (k + 1) ∧
            toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)) =
          (Finset.univ.filter fun r₀ : Fin (H * B) ↦
            p₁.val ≤ r₀.val ∧ r₀.val < p₁.val + k ∧
            toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)) ∪
          (Finset.univ.filter fun r₀ : Fin (H * B) ↦
            r₀ = i₀ ∧
            toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)) := by
        ext r₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff, i₀]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hlt' : r₀.val < p₁.val + k
          · exact Or.inl ⟨h1, hlt', h3, h4⟩
          · exact Or.inr ⟨by omega, h3, h4⟩
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩)
          · exact ⟨h1, by omega, h3, h4⟩
          · exact ⟨by omega, by omega, h3, h4⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun r₀ : Fin (H * B) ↦
            p₁.val ≤ r₀.val ∧ r₀.val < p₁.val + k ∧
            toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val))
          (Finset.univ.filter fun r₀ : Fin (H * B) ↦
            r₀ = i₀ ∧
            toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)) := by
        rw [Finset.disjoint_left]; intro r₀ h1 h2
        have a := (Finset.mem_filter.mp h1).2.2.1; have b := (Finset.mem_filter.mp h2).2.1
        subst b; simp [i₀] at a
      rw [hset, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hcond :
          (toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) i₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) i₀ < toLex (r.val, j.val)) ↔
          (rowColor σA i₀ = q ∧ j.val ≤ (unionPerm hB σA σB i₀).val) ∨
          (q < rowColor σA i₀ ∧ rowColor σA i₀ < r) ∨
          (rowColor σA i₀ = r ∧ (unionPerm hB σA σB i₀).val < j.val) := by
        simp only [rootKey, Prod.Lex.le_iff, Prod.Lex.lt_iff, ofLex_toLex, Fin.lt_def,
          Fin.ext_iff]
        have hqr' : q.val < r.val := hqr
        omega
      have hsing :
          ((Finset.univ.filter fun r₀ : Fin (H * B) ↦
            r₀ = i₀ ∧
            toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)).card : ℤ) =
          let s := rowColor σA i₀
          let v := (unionPerm hB σA σB i₀).val
          if s < q then 0
          else if s = q then (if j.val ≤ v then 1 else 0)
          else if s < r then 1
          else if s = r then (if v < j.val then 1 else 0)
          else 0 := by
        dsimp only
        by_cases hc :
            toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) i₀ ∧
            rootKey (unionPerm hB σA σB) (rowColor σA) i₀ < toLex (r.val, j.val)
        · have heq : (Finset.univ.filter fun r₀ : Fin (H * B) ↦
              r₀ = i₀ ∧
              toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
              rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)) = {i₀} := by
            ext r₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, hc⟩⟩
          rw [heq, Finset.card_singleton, Nat.cast_one]
          rcases hcond.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · have hnotlt : ¬ (rowColor σA i₀ < q) := not_lt_of_gt h1
            have hne1 : rowColor σA i₀ ≠ q := ne_of_gt h1
            simp [hnotlt, hne1, h2]
          · rw [h1]; simp [not_lt_of_gt hqr, ne_of_gt hqr, h2]
        · have heq : (Finset.univ.filter fun r₀ : Fin (H * B) ↦
              r₀ = i₀ ∧
              toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
              rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val)) = ∅ := by
            ext r₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; rintro ⟨rfl, h1, h2⟩; exact hc ⟨h1, h2⟩
          rw [heq, Finset.card_empty, Nat.cast_zero]
          have hnot := mt hcond.mpr hc
          push Not at hnot
          rcases hnot with ⟨h1, h2, h3⟩
          split_ifs with c0 c1 c2 c3 c4 c5
          · rfl
          · exact False.elim (not_lt_of_ge c2 (h1 c1))
          · rfl
          · have hgt : q < rowColor σA i₀ := lt_of_le_of_ne (not_lt.mp c0) (Ne.symm c1)
            exact False.elim (not_le_of_gt c3 (h2 hgt))
          · exact False.elim (not_le_of_gt c5 (h3 c4))
          · rfl
          · rfl
      linarith
  have hfin : (⟨p₁.val + (p₂.val - p₁.val), by omega⟩ : Fin (H * B + 1)) = p₂ :=
    Fin.ext (by dsimp only; omega)
  have h := hstep (p₂.val - p₁.val) (by omega)
  rw [hfin] at h
  have hadd : p₁.val + (p₂.val - p₁.val) = p₂.val := by omega
  simpa [hadd] using h

/-- **Vertical 2-query `rankLt` identity** (`main.tex:566-573`):
for any block size `s > 0`, node `w`, `q < r`, and column `j`, the increment of `δ_{q, r}(·, j)`
across the tree node interval `[min (w * s) n, min ((w + 1) * s) n)` equals
`rankLt (treeKey unionPerm rowColor s) (w, r, j) - rankLt (treeKey unionPerm rowColor s) (w, q, j)`.
-/
theorem blockDelta_col_step_rankLt (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) {s : ℕ} (hs : 0 < s) (w : ℕ) (j : Fin (H * B + 1)) :
    let p₁ : Fin (H * B + 1) := ⟨min (w * s) (H * B), Nat.lt_succ_of_le (min_le_right _ _)⟩
    let p₂ : Fin (H * B + 1) := ⟨min ((w + 1) * s) (H * B), Nat.lt_succ_of_le (min_le_right _ _)⟩
    blockDelta hB σA σB q r p₂ j - blockDelta hB σA σB q r p₁ j =
      (rankLt (treeKey (unionPerm hB σA σB) (rowColor σA) s) (toLex (w, toLex (r.val, j.val))) : ℤ)
      - (rankLt (treeKey (unionPerm hB σA σB) (rowColor σA) s)
          (toLex (w, toLex (q.val, j.val))) : ℤ) := by
  intro p₁ p₂
  have hp : p₁ ≤ p₂ := by
    change min (w * s) (H * B) ≤ min ((w + 1) * s) (H * B)
    exact min_le_min_right _ (Nat.mul_le_mul_right s (Nat.le_succ w))
  rw [blockDelta_col_diff_card hB σA σB hqr hp j, rankLt_eq_card_filter, rankLt_eq_card_filter]
  have hsub : (Finset.univ.filter fun r₀ : Fin (H * B) ↦
      treeKey (unionPerm hB σA σB) (rowColor σA) s r₀ < toLex (w, toLex (q.val, j.val))) ⊆
      (Finset.univ.filter fun r₀ : Fin (H * B) ↦
        treeKey (unionPerm hB σA σB) (rowColor σA) s r₀ < toLex (w, toLex (r.val, j.val))) := by
    intro r₀ hr₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₀ ⊢
    exact lt_trans hr₀ (Prod.Lex.right _ (Prod.Lex.left _ _ hqr))
  have hsdiff :
      (Finset.univ.filter fun r₀ : Fin (H * B) ↦
        treeKey (unionPerm hB σA σB) (rowColor σA) s r₀ < toLex (w, toLex (r.val, j.val))) \
      (Finset.univ.filter fun r₀ : Fin (H * B) ↦
        treeKey (unionPerm hB σA σB) (rowColor σA) s r₀ < toLex (w, toLex (q.val, j.val))) =
      Finset.univ.filter fun r₀ : Fin (H * B) ↦
        p₁.val ≤ r₀.val ∧ r₀.val < p₂.val ∧
        toLex (q.val, j.val) ≤ rootKey (unionPerm hB σA σB) (rowColor σA) r₀ ∧
        rootKey (unionPerm hB σA σB) (rowColor σA) r₀ < toLex (r.val, j.val) := by
    ext r₀
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [treeKey, rootKey]
    have hdiv_iff : r₀.val / s = w ↔ p₁.val ≤ r₀.val ∧ r₀.val < p₂.val := by
      have hrlt : r₀.val < H * B := r₀.isLt
      have hdm := Nat.div_add_mod' r₀.val s
      have hmod := Nat.mod_lt r₀.val hs
      change r₀.val / s = w ↔ min (w * s) (H * B) ≤ r₀.val ∧ r₀.val < min ((w + 1) * s) (H * B)
      constructor
      · intro h; rw [h] at hdm; have : (w + 1) * s = w * s + s := Nat.succ_mul w s; omega
      · rintro ⟨h1, h2⟩
        have h1' : w * s ≤ r₀.val := by omega
        have h2' : r₀.val < (w + 1) * s := by omega
        have hsucc : (w + 1) * s = w * s + s := Nat.succ_mul w s
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (r₀.val / s + 1) * s ≤ w * s := Nat.mul_le_mul_right s hlt
          have : (r₀.val / s + 1) * s = r₀.val / s * s + s := Nat.succ_mul _ s
          omega
        · have : (w + 1) * s ≤ r₀.val / s * s := Nat.mul_le_mul_right s hgt
          omega
    constructor
    · rintro ⟨hltR, hnotQ⟩
      rw [Prod.Lex.lt_iff] at hltR
      rw [not_lt, Prod.Lex.le_iff] at hnotQ
      simp only [ofLex_toLex] at hltR hnotQ
      rcases hltR with hltW | ⟨heqW, hltKey⟩
      · rcases hnotQ with hgtW | ⟨heqW, _⟩ <;> omega
      · rcases hnotQ with hgtW | ⟨_, hleKey⟩
        · omega
        · exact ⟨(hdiv_iff.mp heqW).1, (hdiv_iff.mp heqW).2, hleKey, hltKey⟩
    · rintro ⟨h1, h2, hleKey, hltKey⟩
      have heqW := hdiv_iff.mpr ⟨h1, h2⟩
      refine ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨heqW, hltKey⟩), ?_⟩
      rw [not_lt]
      exact Prod.Lex.le_iff.mpr (Or.inr ⟨heqW.symm, hleKey⟩)
  have hcard_sdiff := Finset.card_sdiff_of_subset hsub
  have hle_card := Finset.card_le_card hsub
  rw [← hsdiff, hcard_sdiff]
  omega

/-- Helper: integer increment `blockDelta q r i p₂ - blockDelta q r i p₁` along a column range
`[p₁, p₂)` equals the cardinality of columns `c₀ ∈ [p₁, p₂)` with
`(q, i) ≤_lex (colColor c₀, unionPerm⁻¹ c₀) <_lex (r, i)`. -/
private lemma blockDelta_row_diff_card (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) (i : Fin (H * B + 1)) {p₁ p₂ : Fin (H * B + 1)} (hp : p₁ ≤ p₂) :
    blockDelta hB σA σB q r i p₂ - blockDelta hB σA σB q r i p₁ =
      ((Finset.univ.filter fun c₀ : Fin (H * B) ↦
        p₁.val ≤ c₀.val ∧ c₀.val < p₂.val ∧
        toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
        rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)).card : ℤ) := by
  have hp_val : p₁.val ≤ p₂.val := hp
  have hp2_le : p₂.val ≤ H * B := Nat.le_of_lt_succ p₂.isLt
  have hstep : ∀ (k : ℕ) (hk : p₁.val + k ≤ p₂.val),
      blockDelta hB σA σB q r i ⟨p₁.val + k, by omega⟩ - blockDelta hB σA σB q r i p₁ =
      ((Finset.univ.filter fun c₀ : Fin (H * B) ↦
        p₁.val ≤ c₀.val ∧ c₀.val < p₁.val + k ∧
        toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
        rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)).card : ℤ) := by
    intro k hk
    induction k with
    | zero =>
      have hfin : (⟨p₁.val + 0, by omega⟩ : Fin (H * B + 1)) = p₁ := Fin.ext (by simp)
      rw [hfin, sub_self]
      have hemp : (Finset.univ.filter fun c₀ : Fin (H * B) ↦
          p₁.val ≤ c₀.val ∧ c₀.val < p₁.val + 0 ∧
          toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
          rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)) = ∅ := by
        ext c₀; simp; omega
      rw [hemp]; rfl
    | succ k ih =>
      have hlt : p₁.val + k < H * B := by omega
      let j₀ : Fin (H * B) := ⟨p₁.val + k, hlt⟩
      have hcs : j₀.castSucc = ⟨p₁.val + k, by omega⟩ := Fin.ext rfl
      have hsc : j₀.succ = ⟨p₁.val + (k + 1), by omega⟩ := Fin.ext (by simp [j₀]; omega)
      have hinc := blockDelta_col_step_eq hB σA σB hqr i j₀
      rw [hcs, hsc] at hinc
      have hih := ih (by omega)
      have hset :
          (Finset.univ.filter fun c₀ : Fin (H * B) ↦
            p₁.val ≤ c₀.val ∧ c₀.val < p₁.val + (k + 1) ∧
            toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)) =
          (Finset.univ.filter fun c₀ : Fin (H * B) ↦
            p₁.val ≤ c₀.val ∧ c₀.val < p₁.val + k ∧
            toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)) ∪
          (Finset.univ.filter fun c₀ : Fin (H * B) ↦
            c₀ = j₀ ∧
            toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)) := by
        ext c₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff, j₀]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hlt' : c₀.val < p₁.val + k
          · exact Or.inl ⟨h1, hlt', h3, h4⟩
          · exact Or.inr ⟨by omega, h3, h4⟩
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩)
          · exact ⟨h1, by omega, h3, h4⟩
          · exact ⟨by omega, by omega, h3, h4⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun c₀ : Fin (H * B) ↦
            p₁.val ≤ c₀.val ∧ c₀.val < p₁.val + k ∧
            toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val))
          (Finset.univ.filter fun c₀ : Fin (H * B) ↦
            c₀ = j₀ ∧
            toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)) := by
        rw [Finset.disjoint_left]; intro c₀ h1 h2
        have a := (Finset.mem_filter.mp h1).2.2.1; have b := (Finset.mem_filter.mp h2).2.1
        subst b; simp [j₀] at a
      rw [hset, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hcond :
          (toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) j₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) j₀ < toLex (r.val, i.val)) ↔
          (colColor σB j₀ = q ∧ i.val ≤ ((unionPerm hB σA σB).symm j₀).val) ∨
          (q < colColor σB j₀ ∧ colColor σB j₀ < r) ∨
          (colColor σB j₀ = r ∧ ((unionPerm hB σA σB).symm j₀).val < i.val) := by
        simp only [rootKey, Prod.Lex.le_iff, Prod.Lex.lt_iff, ofLex_toLex, Fin.lt_def,
          Fin.ext_iff]
        have hqr' : q.val < r.val := hqr
        omega
      have hsing :
          ((Finset.univ.filter fun c₀ : Fin (H * B) ↦
            c₀ = j₀ ∧
            toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)).card : ℤ) =
          let s := colColor σB j₀
          let u := ((unionPerm hB σA σB).symm j₀).val
          if s < q then 0
          else if s = q then (if i.val ≤ u then 1 else 0)
          else if s < r then 1
          else if s = r then (if u < i.val then 1 else 0)
          else 0 := by
        dsimp only
        by_cases hc :
            toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) j₀ ∧
            rootKey (unionPerm hB σA σB).symm (colColor σB) j₀ < toLex (r.val, i.val)
        · have heq : (Finset.univ.filter fun c₀ : Fin (H * B) ↦
              c₀ = j₀ ∧
              toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
              rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)) = {j₀} :=
            by
              ext c₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, hc⟩⟩
          rw [heq, Finset.card_singleton, Nat.cast_one]
          rcases hcond.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · have hnotlt : ¬ (colColor σB j₀ < q) := not_lt_of_gt h1
            have hne1 : colColor σB j₀ ≠ q := ne_of_gt h1
            simp [hnotlt, hne1, h2]
          · rw [h1]; simp [not_lt_of_gt hqr, ne_of_gt hqr, h2]
        · have heq : (Finset.univ.filter fun c₀ : Fin (H * B) ↦
              c₀ = j₀ ∧
              toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
              rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val)) = ∅ := by
            ext c₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; rintro ⟨rfl, h1, h2⟩; exact hc ⟨h1, h2⟩
          rw [heq, Finset.card_empty, Nat.cast_zero]
          have hnot := mt hcond.mpr hc
          push Not at hnot
          rcases hnot with ⟨h1, h2, h3⟩
          split_ifs with c0 c1 c2 c3 c4 c5
          · rfl
          · exact False.elim (not_lt_of_ge c2 (h1 c1))
          · rfl
          · have hgt : q < colColor σB j₀ := lt_of_le_of_ne (not_lt.mp c0) (Ne.symm c1)
            exact False.elim (not_le_of_gt c3 (h2 hgt))
          · exact False.elim (not_le_of_gt c5 (h3 c4))
          · rfl
          · rfl
      linarith
  have hfin : (⟨p₁.val + (p₂.val - p₁.val), by omega⟩ : Fin (H * B + 1)) = p₂ :=
    Fin.ext (by dsimp only; omega)
  have h := hstep (p₂.val - p₁.val) (by omega)
  rw [hfin] at h
  have hadd : p₁.val + (p₂.val - p₁.val) = p₂.val := by omega
  simpa [hadd] using h

/-- **Horizontal 2-query `rankLt` identity** (`main.tex:581`):
symmetric exact formula for `δ_{q, r}(i, ·)` across `[min (w * s) n, min ((w + 1) * s) n)`. -/
theorem blockDelta_row_step_rankLt (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {q r : Fin H} (hqr : q < r) {s : ℕ} (hs : 0 < s) (w : ℕ) (i : Fin (H * B + 1)) :
    let p₁ : Fin (H * B + 1) := ⟨min (w * s) (H * B), Nat.lt_succ_of_le (min_le_right _ _)⟩
    let p₂ : Fin (H * B + 1) := ⟨min ((w + 1) * s) (H * B), Nat.lt_succ_of_le (min_le_right _ _)⟩
    blockDelta hB σA σB q r i p₂ - blockDelta hB σA σB q r i p₁ =
      (rankLt (treeKey (unionPerm hB σA σB).symm (colColor σB) s)
          (toLex (w, toLex (r.val, i.val))) : ℤ)
      - (rankLt (treeKey (unionPerm hB σA σB).symm (colColor σB) s)
          (toLex (w, toLex (q.val, i.val))) : ℤ) := by
  intro p₁ p₂
  have hp : p₁ ≤ p₂ := by
    change min (w * s) (H * B) ≤ min ((w + 1) * s) (H * B)
    exact min_le_min_right _ (Nat.mul_le_mul_right s (Nat.le_succ w))
  rw [blockDelta_row_diff_card hB σA σB hqr i hp, rankLt_eq_card_filter, rankLt_eq_card_filter]
  have hsub : (Finset.univ.filter fun c₀ : Fin (H * B) ↦
      treeKey (unionPerm hB σA σB).symm (colColor σB) s c₀ < toLex (w, toLex (q.val, i.val))) ⊆
      (Finset.univ.filter fun c₀ : Fin (H * B) ↦
        treeKey (unionPerm hB σA σB).symm (colColor σB) s c₀ < toLex (w, toLex (r.val, i.val))) :=
    by
      intro c₀ hc₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₀ ⊢
      exact lt_trans hc₀ (Prod.Lex.right _ (Prod.Lex.left _ _ hqr))
  have hsdiff :
      (Finset.univ.filter fun c₀ : Fin (H * B) ↦
        treeKey (unionPerm hB σA σB).symm (colColor σB) s c₀ < toLex (w, toLex (r.val, i.val))) \
      (Finset.univ.filter fun c₀ : Fin (H * B) ↦
        treeKey (unionPerm hB σA σB).symm (colColor σB) s c₀ < toLex (w, toLex (q.val, i.val))) =
      Finset.univ.filter fun c₀ : Fin (H * B) ↦
        p₁.val ≤ c₀.val ∧ c₀.val < p₂.val ∧
        toLex (q.val, i.val) ≤ rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ ∧
        rootKey (unionPerm hB σA σB).symm (colColor σB) c₀ < toLex (r.val, i.val) := by
    ext c₀
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [treeKey, rootKey]
    have hdiv_iff : c₀.val / s = w ↔ p₁.val ≤ c₀.val ∧ c₀.val < p₂.val := by
      have hclt : c₀.val < H * B := c₀.isLt
      have hdm := Nat.div_add_mod' c₀.val s
      have hmod := Nat.mod_lt c₀.val hs
      change c₀.val / s = w ↔ min (w * s) (H * B) ≤ c₀.val ∧ c₀.val < min ((w + 1) * s) (H * B)
      constructor
      · intro h; rw [h] at hdm; have : (w + 1) * s = w * s + s := Nat.succ_mul w s; omega
      · rintro ⟨h1, h2⟩
        have h1' : w * s ≤ c₀.val := by omega
        have h2' : c₀.val < (w + 1) * s := by omega
        have hsucc : (w + 1) * s = w * s + s := Nat.succ_mul w s
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (c₀.val / s + 1) * s ≤ w * s := Nat.mul_le_mul_right s hlt
          have : (c₀.val / s + 1) * s = c₀.val / s * s + s := Nat.succ_mul _ s
          omega
        · have : (w + 1) * s ≤ c₀.val / s * s := Nat.mul_le_mul_right s hgt
          omega
    constructor
    · rintro ⟨hltR, hnotQ⟩
      rw [Prod.Lex.lt_iff] at hltR
      rw [not_lt, Prod.Lex.le_iff] at hnotQ
      simp only [ofLex_toLex] at hltR hnotQ
      rcases hltR with hltW | ⟨heqW, hltKey⟩
      · rcases hnotQ with hgtW | ⟨heqW, _⟩ <;> omega
      · rcases hnotQ with hgtW | ⟨_, hleKey⟩
        · omega
        · exact ⟨(hdiv_iff.mp heqW).1, (hdiv_iff.mp heqW).2, hleKey, hltKey⟩
    · rintro ⟨h1, h2, hleKey, hltKey⟩
      have heqW := hdiv_iff.mpr ⟨h1, h2⟩
      refine ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨heqW, hltKey⟩), ?_⟩
      rw [not_lt]
      exact Prod.Lex.le_iff.mpr (Or.inr ⟨heqW.symm, hleKey⟩)
  have hcard_sdiff := Finset.card_sdiff_of_subset hsub
  have hle_card := Finset.card_le_card hsub
  rw [← hsdiff, hcard_sdiff]
  omega

end TreeRankIdentities

end Papers.arxiv_2404_13486
