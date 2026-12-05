module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "In How
   Ways Can You Play Stanley Solitaire?", arXiv:2406.15980, https://arxiv.org/abs/2406.15980.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15980.Defs
public import TauCeti.GroupTheory.Perm.Coxeter
public import PaperLib.GroupTheory.Perm.LehmerCode
public import PaperLib.GroupTheory.Perm.LehmerSpectrum
public import PaperLib.Combinatorics.Young.EdelmanGreene.Insertion
public import PaperLib.Combinatorics.Young.EdelmanGreene.Dominant

/-!
# Lehmer Code Bijection Between Stanley Solitaire Trajectories and Reduced Words

This module formalizes the Lehmer code equivalence between legal move sequences in Stanley
Solitaire and reduced words in the type-`A_{n-1}` Coxeter system `TauCeti.permCoxeterSystem n`
on `Equiv.Perm (Fin n)` from Shalosh B. Ekhad and Doron Zeilberger,
*In How Ways Can You Play Stanley Solitaire?* (`arXiv:2406.15980v1`):

1. **Untrimmed move sum identity**: `solitaireCount_eq_sum_rawMoveAt` shows that for any board
   list `l` with `0 < l.sum`, `solitaireCount l` equals the sum of `solitaireCount (rawMoveAt l i)`
   over `i ∈ legalMoveIndices l`.
2. **Right-descent Lehmer code update**: `isRightDescent_iff_lehmerCode_gt` characterizes right
   descents of `σ : Equiv.Perm (Fin n)` via `σ.lehmerCode (strandSucc k) < σ.lehmerCode (strand k)`,
   and `lehmerCode_mul_simple_of_isRightDescent` proves that multiplying by a right-descent simple
   reflection performs the exact Stanley Solitaire pile update `rawMoveAt`.
3. **Trajectory count equals reduced-word count**:
   `solitaireCount_permLehmerList_eq_cardReducedWords` and
   `solitaireCount_permPosition_eq_cardReducedWords` identify `solitaireCount (permPosition σ)`
   with `cardReducedWords n σ`, and `solitaireCount_eq_cardReducedWords_permOfPosition` proves the
   converse for any bounded position `l` via `permOfPosition`.
4. **Preface staircase theorem** (`main.tex`, lines 43--52):
   `solitaireCount_staircasePosition_eq_cardReducedWords_revPerm` proves that the number of ways to
   play Stanley Solitaire from the staircase position `[n - 1, n - 2, ..., 1]` equals the number of
   reduced words of the reverse permutation `Fin.revPerm : Equiv.Perm (Fin n)`.
-/

public section

namespace Papers.arxiv_2406_15980

open Finset TauCeti TauCeti.BraidGroup

/-- Decidability of right descents in `TauCeti.permCoxeterSystem n`. -/
scoped instance instDecidableIsRightDescentPermCoxeterSystem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) : Decidable ((permCoxeterSystem n).IsRightDescent σ k) :=
  decidable_of_iff' (σ (strandSucc k) < σ (strand k)) isRightDescent_permCoxeterSystem_iff

/-- Decidability of left descents in `TauCeti.permCoxeterSystem n`. -/
scoped instance instDecidableIsLeftDescentPermCoxeterSystem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) : Decidable ((permCoxeterSystem n).IsLeftDescent σ k) :=
  decidable_of_iff' (σ⁻¹ (strandSucc k) < σ⁻¹ (strand k)) isLeftDescent_permCoxeterSystem_iff

/-! ### Untrimmed `rawMoveAt` Sum Formula for `solitaireCount` -/

private theorem legalMoveIndices_cons_zero (as : List ℕ) :
    legalMoveIndices (0 :: as) = (legalMoveIndices as).map (· + 1) := by
  rw [legalMoveIndices_def, List.length_cons, List.range_succ_eq_map, List.filter_cons,
    List.filter_map]
  simp [legalMoveIndices_def, Function.comp_def]

private theorem rawMoveAt_cons_zero (as : List ℕ) (j : ℕ) :
    rawMoveAt (0 :: as) (j + 1) = 0 :: rawMoveAt as j := by
  simp [rawMoveAt_def]

private theorem getD_append_zero (as : List ℕ) (k : ℕ) :
    (as ++ [0]).getD k 0 = as.getD k 0 := by
  induction as generalizing k with
  | nil =>
    cases k <;> rfl
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k' => simpa using ih k'

private theorem legalMoveIndices_append_zero (as : List ℕ) :
    legalMoveIndices (as ++ [0]) = legalMoveIndices as := by
  rw [legalMoveIndices_def, List.length_append, List.length_singleton, List.range_succ,
    List.filter_append]
  have hlast :
      ([as.length].filter fun i ↦
        decide ((as ++ [0]).getD (i + 1) 0 < (as ++ [0]).getD i 0)) = [] := by
    rw [List.filter_singleton, getD_append_zero, getD_append_zero]
    have h0 : as.getD as.length 0 = 0 := List.getD_eq_default as 0 le_rfl
    rw [h0]
    simp
  rw [hlast, List.append_nil, legalMoveIndices_def]
  refine List.filter_congr fun i _ ↦ ?_
  rw [getD_append_zero, getD_append_zero]

private theorem trim_rawMoveAt_append_zero {as : List ℕ} {i : ℕ} (hi : i < as.length) :
    trim (rawMoveAt (as ++ [0]) i) = trim (rawMoveAt as i) := by
  rw [rawMoveAt_def, rawMoveAt_def, getD_append_zero, getD_append_zero,
    List.take_append_of_le_length (Nat.le_of_lt hi)]
  by_cases h2 : i + 2 ≤ as.length
  · rw [List.drop_append_of_le_length h2, ← List.append_assoc, trim_append_zero]
  · have hdrop1 : (as ++ [0]).drop (i + 2) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    have hdrop2 : as.drop (i + 2) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hdrop1, hdrop2]

private theorem sum_map_solitaireCount_rawMoveAt_cons_zero (as : List ℕ) :
    ((legalMoveIndices (0 :: as)).map fun i ↦ solitaireCount (rawMoveAt (0 :: as) i)).sum =
      ((legalMoveIndices as).map fun i ↦ solitaireCount (rawMoveAt as i)).sum := by
  rw [legalMoveIndices_cons_zero, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, rawMoveAt_cons_zero]
  rw [← solitaireCount_trim (0 :: rawMoveAt as j), trim_cons_zero, solitaireCount_trim]

private theorem sum_map_solitaireCount_rawMoveAt_append_zero (as : List ℕ) :
    ((legalMoveIndices (as ++ [0])).map fun i ↦ solitaireCount (rawMoveAt (as ++ [0]) i)).sum =
      ((legalMoveIndices as).map fun i ↦ solitaireCount (rawMoveAt as i)).sum := by
  rw [legalMoveIndices_append_zero]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hlt : i < as.length := ((mem_legalMoveIndices_iff as i).mp hi).1
  rw [← solitaireCount_trim (rawMoveAt (as ++ [0]) i), trim_rawMoveAt_append_zero hlt,
    solitaireCount_trim]

private theorem sum_map_solitaireCount_rawMoveAt_trimLeft (l : List ℕ) :
    ((legalMoveIndices (trimLeft l)).map fun i ↦ solitaireCount (rawMoveAt (trimLeft l) i)).sum =
      ((legalMoveIndices l).map fun i ↦ solitaireCount (rawMoveAt l i)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha
      rw [trimLeft_cons_zero, ih, sum_map_solitaireCount_rawMoveAt_cons_zero]
    · rw [trimLeft_cons_of_ne_zero ha]

private theorem sum_map_solitaireCount_rawMoveAt_reverse_trimLeft (r : List ℕ) :
    ((legalMoveIndices (trimLeft r).reverse).map fun i ↦
        solitaireCount (rawMoveAt (trimLeft r).reverse i)).sum =
      ((legalMoveIndices r.reverse).map fun i ↦
        solitaireCount (rawMoveAt r.reverse i)).sum := by
  induction r with
  | nil => rfl
  | cons a rs ih =>
    by_cases ha : a = 0
    · subst ha
      rw [trimLeft_cons_zero, ih, List.reverse_cons,
        sum_map_solitaireCount_rawMoveAt_append_zero]
    · rw [trimLeft_cons_of_ne_zero ha]

private theorem sum_map_solitaireCount_rawMoveAt_trim (l : List ℕ) :
    ((legalMoveIndices (trim l)).map fun i ↦ solitaireCount (rawMoveAt (trim l) i)).sum =
      ((legalMoveIndices l).map fun i ↦ solitaireCount (rawMoveAt l i)).sum := by
  rw [trim_def, trimRight_def, sum_map_solitaireCount_rawMoveAt_reverse_trimLeft,
    List.reverse_reverse, sum_map_solitaireCount_rawMoveAt_trimLeft]

/-- For any board configuration `l` with at least one candy (`0 < l.sum`), `solitaireCount l` equals
the sum of `solitaireCount (rawMoveAt l i)` over all legal move indices `i ∈ legalMoveIndices l`. -/
theorem solitaireCount_eq_sum_rawMoveAt {l : List ℕ} (h : 0 < l.sum) :
    solitaireCount l =
      ((legalMoveIndices l).map fun i ↦ solitaireCount (rawMoveAt l i)).sum := by
  rw [solitaireCount_eq_sum_of_sum_pos h, ← sum_map_solitaireCount_rawMoveAt_trim l]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [moveAt_def, solitaireCount_trim]

/-! ### Right-Descent Lehmer Code Update -/

private theorem lehmerCode_le_of_lt {n : ℕ} {σ : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (h : σ (strand k) < σ (strandSucc k)) :
    σ.lehmerCode (strand k) ≤ σ.lehmerCode (strandSucc k) := by
  rw [Equiv.Perm.lehmerCode_def, Equiv.Perm.lehmerCode_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  refine ⟨?_, hj.2.trans h⟩
  have hne : j ≠ strandSucc k := by
    intro heq
    subst heq
    exact lt_asymm h hj.2
  rw [Fin.lt_def, val_strand] at hj
  rw [Fin.lt_def, val_strandSucc]
  have hne_val : j.val ≠ k.val + 1 := fun hv ↦ hne (Fin.ext (by simpa [val_strandSucc] using hv))
  omega

/-- Multiplying `σ : Equiv.Perm (Fin n)` on the right by a right-descent simple reflection `s k`
swaps the Lehmer code entries at `strand k` and `strandSucc k` while decrementing the entry
originally at `strand k` by `1` (`main.tex`, lines 100--105). -/
theorem lehmerCode_mul_simple_of_isRightDescent {n : ℕ} {σ : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent σ k) (x : Fin n) :
    (σ * (permCoxeterSystem n).simple k).lehmerCode x =
      if x = strand k then σ.lehmerCode (strandSucc k)
      else if x = strandSucc k then σ.lehmerCode (strand k) - 1
      else σ.lehmerCode x := by
  set σ' : Equiv.Perm (Fin n) := σ * (permCoxeterSystem n).simple k
  have hlt : σ' (strand k) < σ' (strandSucc k) := by
    have hnot : ¬ (permCoxeterSystem n).IsRightDescent σ' k :=
      (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp h
    rw [isRightDescent_permCoxeterSystem_iff] at hnot
    have hne : σ' (strand k) ≠ σ' (strandSucc k) :=
      σ'.injective.ne (Fin.ne_of_lt (by simp [Fin.lt_def]))
    exact lt_of_le_of_ne (not_lt.mp hnot) hne
  have hmul : σ' * (permCoxeterSystem n).simple k = σ :=
    (permCoxeterSystem n).simple_mul_simple_cancel_right k
  have hcode := fun y ↦ Equiv.Perm.lehmerCode_mul_simple_of_lt (σ := σ') (k := k) hlt y
  simp only [hmul] at hcode
  have hk : σ.lehmerCode (strand k) = σ'.lehmerCode (strandSucc k) + 1 := by
    simpa using hcode (strand k)
  have hks : σ.lehmerCode (strandSucc k) = σ'.lehmerCode (strand k) := by
    have hne : strandSucc k ≠ strand k := Fin.ne_of_gt (by simp [Fin.lt_def])
    simpa [hne] using hcode (strandSucc k)
  split_ifs with hxk hxks
  · subst hxk; exact hks.symm
  · subst hxks; omega
  · have hx : σ.lehmerCode x = σ'.lehmerCode x := by
      simpa [hxk, hxks] using hcode x
    exact hx.symm

/-- A simple generator `k : Fin (n - 1)` is a right descent of `σ : Equiv.Perm (Fin n)` if and only
if the Lehmer code entry at `strand k` is strictly greater than at `strandSucc k`. -/
theorem isRightDescent_iff_lehmerCode_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    (permCoxeterSystem n).IsRightDescent σ k ↔
      σ.lehmerCode (strandSucc k) < σ.lehmerCode (strand k) := by
  constructor
  · intro h
    set σ' : Equiv.Perm (Fin n) := σ * (permCoxeterSystem n).simple k
    have hlt : σ' (strand k) < σ' (strandSucc k) := by
      have hnot : ¬ (permCoxeterSystem n).IsRightDescent σ' k :=
        (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp h
      rw [isRightDescent_permCoxeterSystem_iff] at hnot
      have hne : σ' (strand k) ≠ σ' (strandSucc k) :=
        σ'.injective.ne (Fin.ne_of_lt (by simp [Fin.lt_def]))
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
    have hle := lehmerCode_le_of_lt hlt
    have hk := lehmerCode_mul_simple_of_isRightDescent h (strand k)
    have hks := lehmerCode_mul_simple_of_isRightDescent h (strandSucc k)
    have hne : strandSucc k ≠ strand k := Fin.ne_of_gt (by simp [Fin.lt_def])
    simp only [↓reduceIte] at hk
    simp only [hne, ↓reduceIte] at hks
    have hpos : 0 < σ.lehmerCode (strand k) := by
      rw [Equiv.Perm.lehmerCode_def, Finset.card_pos]
      exact ⟨strandSucc k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [Fin.lt_def], isRightDescent_permCoxeterSystem_iff.mp h⟩⟩
    change σ'.lehmerCode (strand k) = σ.lehmerCode (strandSucc k) at hk
    change σ'.lehmerCode (strandSucc k) = σ.lehmerCode (strand k) - 1 at hks
    omega
  · intro hgt
    by_contra hnot
    rw [isRightDescent_permCoxeterSystem_iff] at hnot
    have hne : σ (strand k) ≠ σ (strandSucc k) :=
      σ.injective.ne (Fin.ne_of_lt (by simp [Fin.lt_def]))
    have hlt : σ (strand k) < σ (strandSucc k) := lt_of_le_of_ne (not_lt.mp hnot) hne
    exact not_le_of_gt hgt (lehmerCode_le_of_lt hlt)

/-! ### Permutations, Lehmer Lists, and Reduced Words -/

/-- The full length-`n` Lehmer code list `[c₀, c₁, ..., c_{n-1}]` of a permutation
`σ : Equiv.Perm (Fin n)`. -/
@[expose] def permLehmerList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn σ.lehmerCode

/-- Defining equation for `permLehmerList`. -/
theorem permLehmerList_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permLehmerList σ = List.ofFn σ.lehmerCode := rfl

/-- The normalized Stanley Solitaire board position associated to `σ : Equiv.Perm (Fin n)` by
trimming leading and trailing zeroes from its Lehmer code list. -/
@[expose] def permPosition {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  trim (permLehmerList σ)

/-- Defining equation for `permPosition`. -/
theorem permPosition_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permPosition σ = trim (permLehmerList σ) := rfl

/-- The type of reduced words for `σ : Equiv.Perm (Fin n)` in the type-`A_{n-1}` Coxeter system
`TauCeti.permCoxeterSystem n`. -/
@[expose] def ReducedWord (n : ℕ) (σ : Equiv.Perm (Fin n)) : Type :=
  {ω : List (Fin (n - 1)) //
    (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ}

noncomputable instance instFintypeReducedWord (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fintype (ReducedWord n σ) :=
  EdelmanGreene.instFintypeReducedWord n σ

/-- The number of reduced words of `σ : Equiv.Perm (Fin n)` in `TauCeti.permCoxeterSystem n`. -/
@[expose] noncomputable def cardReducedWords (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card (ReducedWord n σ)

/-- Defining equation for `cardReducedWords`. -/
theorem cardReducedWords_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    cardReducedWords n σ = Fintype.card (ReducedWord n σ) := rfl

/-- The identity permutation `1 : Equiv.Perm (Fin n)` has a unique reduced word (the empty word). -/
@[simp, grind =]
theorem cardReducedWords_one (n : ℕ) : cardReducedWords n 1 = 1 := by
  rw [cardReducedWords_def]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨[], ?_⟩, fun ⟨ω, hred, hprod⟩ ↦ Subtype.ext ?_⟩
  · refine ⟨?_, (permCoxeterSystem n).wordProd_nil⟩
    change (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd []) = [].length
    rw [(permCoxeterSystem n).wordProd_nil, (permCoxeterSystem n).length_one, List.length_nil]
  · have hlen : ω.length = 0 := by
      have heq := hred.eq
      rw [hprod, (permCoxeterSystem n).length_one] at heq
      exact heq.symm
    exact List.eq_nil_of_length_eq_zero hlen

private def reducedWordRightDescentEquiv {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ReducedWord n σ ≃
      Σ k : {k : Fin (n - 1) // (permCoxeterSystem n).IsRightDescent σ k},
        ReducedWord n (σ * (permCoxeterSystem n).simple k.1) where
  toFun ω :=
    have hne : ω.1 ≠ [] := by
      intro hnil
      apply hσ
      rw [← ω.2.2, hnil, (permCoxeterSystem n).wordProd_nil]
    let k : Fin (n - 1) := ω.1.getLast hne
    let ω' : List (Fin (n - 1)) := ω.1.dropLast
    have hsplit : ω' ++ [k] = ω.1 := List.dropLast_append_getLast hne
    have hprod' : (permCoxeterSystem n).wordProd ω' =
        σ * (permCoxeterSystem n).simple k := by
      have hp := ω.2.2
      rw [← hsplit, (permCoxeterSystem n).wordProd_append,
        (permCoxeterSystem n).wordProd_singleton] at hp
      rw [← hp, (permCoxeterSystem n).simple_mul_simple_cancel_right]
    have hred' : (permCoxeterSystem n).IsReduced ω' := by
      have htake := ω.2.1.take ω'.length
      have heq : ω.1.take ω'.length = ω' := by
        conv_lhs => rw [← hsplit]
        exact List.take_left
      rwa [heq] at htake
    have hdesc : (permCoxeterSystem n).IsRightDescent σ k := by
      rw [(permCoxeterSystem n).isRightDescent_iff, ← hprod', hred'.eq, ← ω.2.2, ω.2.1.eq,
        ← hsplit, List.length_append, List.length_singleton]
    ⟨⟨k, hdesc⟩, ⟨ω', hred', hprod'⟩⟩
  invFun p :=
    let k := p.1.1
    let ω' := p.2.1
    have hprod : (permCoxeterSystem n).wordProd (ω' ++ [k]) = σ := by
      rw [(permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_singleton,
        p.2.2.2, (permCoxeterSystem n).simple_mul_simple_cancel_right]
    have hred : (permCoxeterSystem n).IsReduced (ω' ++ [k]) := by
      change (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd (ω' ++ [k])) =
        (ω' ++ [k]).length
      have hd := (permCoxeterSystem n).isRightDescent_iff.mp p.1.2
      have hlen' := p.2.2.1.eq
      rw [p.2.2.2] at hlen'
      rw [hprod, List.length_append, List.length_singleton, ← hlen', hd]
    ⟨ω' ++ [k], hred, hprod⟩
  left_inv ω := by
    apply Subtype.ext
    dsimp only
    exact List.dropLast_append_getLast _
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨ω', hred', hprod'⟩⟩
    ext
    · dsimp only
      simp
    · dsimp only
      simp

/-- For any non-identity permutation `σ ≠ 1`, the number of reduced words of `σ` equals the sum of
`cardReducedWords n (σ * s_k)` over all right descents `k` of `σ`. -/
theorem cardReducedWords_eq_sum_isRightDescent {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    cardReducedWords n σ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ (permCoxeterSystem n).IsRightDescent σ k),
        cardReducedWords n (σ * (permCoxeterSystem n).simple k) := by
  rw [cardReducedWords_def, Fintype.card_congr (reducedWordRightDescentEquiv hσ),
    Fintype.card_sigma,
    Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _)
      (fun k ↦ cardReducedWords n (σ * (permCoxeterSystem n).simple k))]
  rfl

private def reducedWordLeftDescentEquiv {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ReducedWord n σ ≃
      Σ k : {k : Fin (n - 1) // (permCoxeterSystem n).IsLeftDescent σ k},
        ReducedWord n ((permCoxeterSystem n).simple k.1 * σ) where
  toFun ω :=
    have hne : ω.1 ≠ [] := by
      intro hnil
      apply hσ
      rw [← ω.2.2, hnil, (permCoxeterSystem n).wordProd_nil]
    let k : Fin (n - 1) := ω.1.head hne
    let ω' : List (Fin (n - 1)) := ω.1.tail
    have hsplit : k :: ω' = ω.1 := List.cons_head_tail hne
    have hprod' : (permCoxeterSystem n).wordProd ω' =
        (permCoxeterSystem n).simple k * σ := by
      have hp := ω.2.2
      rw [← hsplit, (permCoxeterSystem n).wordProd_cons] at hp
      rw [← hp, (permCoxeterSystem n).simple_mul_simple_cancel_left]
    have hred' : (permCoxeterSystem n).IsReduced ω' := by
      have hdrop := ω.2.1.drop 1
      rwa [List.drop_one] at hdrop
    have hdesc : (permCoxeterSystem n).IsLeftDescent σ k := by
      rw [(permCoxeterSystem n).isLeftDescent_iff, ← hprod', hred'.eq, ← ω.2.2, ω.2.1.eq,
        ← hsplit, List.length_cons]
    ⟨⟨k, hdesc⟩, ⟨ω', hred', hprod'⟩⟩
  invFun p :=
    let k := p.1.1
    let ω' := p.2.1
    have hprod : (permCoxeterSystem n).wordProd (k :: ω') = σ := by
      rw [(permCoxeterSystem n).wordProd_cons, p.2.2.2,
        (permCoxeterSystem n).simple_mul_simple_cancel_left]
    have hred : (permCoxeterSystem n).IsReduced (k :: ω') := by
      change (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd (k :: ω')) =
        (k :: ω').length
      have hd := (permCoxeterSystem n).isLeftDescent_iff.mp p.1.2
      have hlen' := p.2.2.1.eq
      rw [p.2.2.2] at hlen'
      rw [hprod, List.length_cons, ← hlen', hd]
    ⟨k :: ω', hred, hprod⟩
  left_inv ω := by
    apply Subtype.ext
    dsimp only
    exact List.cons_head_tail _
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨ω', hred', hprod'⟩⟩
    rfl

/-- For any non-identity permutation `σ ≠ 1`, the number of reduced words of `σ` equals the sum of
`cardReducedWords n (s_k * σ)` over all left descents `k` of `σ`. -/
theorem cardReducedWords_eq_sum_isLeftDescent {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    cardReducedWords n σ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ (permCoxeterSystem n).IsLeftDescent σ k),
        cardReducedWords n ((permCoxeterSystem n).simple k * σ) := by
  rw [cardReducedWords_def, Fintype.card_congr (reducedWordLeftDescentEquiv hσ),
    Fintype.card_sigma,
    Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _)
      (fun k ↦ cardReducedWords n ((permCoxeterSystem n).simple k * σ))]
  rfl

private theorem getD_permLehmerList {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    (permLehmerList σ).getD i 0 = σ.lehmerCode ⟨i, hi⟩ := by
  simp [permLehmerList, List.getD_eq_getElem?_getD, hi]

/-- Performing the untrimmed Stanley Solitaire move `rawMoveAt` at a right-descent index `k.1` on
`permLehmerList σ` produces `permLehmerList (σ * (permCoxeterSystem n).simple k)`. -/
theorem rawMoveAt_permLehmerList_of_isRightDescent {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {k : Fin (n - 1)} (h : (permCoxeterSystem n).IsRightDescent σ k) :
    rawMoveAt (permLehmerList σ) k.1 =
      permLehmerList (σ * (permCoxeterSystem n).simple k) := by
  have hk1 : k.1 < n := by omega
  have hk2 : k.1 + 1 < n := by omega
  have hstrand : (⟨k.1, hk1⟩ : Fin n) = strand k := Fin.ext (by simp)
  have hstrandSucc : (⟨k.1 + 1, hk2⟩ : Fin n) = strandSucc k := Fin.ext (by simp)
  have htake_len : ((permLehmerList σ).take k.1).length = k.1 := by
    simp [permLehmerList, Nat.le_of_lt hk1]
  have hleft_len :
      ((permLehmerList σ).take k.1 ++
        [σ.lehmerCode ⟨k.1 + 1, hk2⟩, σ.lehmerCode ⟨k.1, hk1⟩ - 1]).length = k.1 + 2 := by
    simp [htake_len]
  rw [rawMoveAt_def, getD_permLehmerList σ hk2, getD_permLehmerList σ hk1]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp only [permLehmerList, List.length_append, List.length_take, List.length_ofFn,
      List.length_cons, List.length_nil, List.length_drop]
    omega
  · have hi_lt : i < n := by
      simpa [permLehmerList] using hi₂
    have hrhs : (permLehmerList (σ * (permCoxeterSystem n).simple k))[i] =
        (σ * (permCoxeterSystem n).simple k).lehmerCode ⟨i, hi_lt⟩ := by
      simp [permLehmerList]
    rw [hrhs, lehmerCode_mul_simple_of_isRightDescent h ⟨i, hi_lt⟩]
    by_cases hlt : i < k.1
    · rw [List.getElem_append_left (by rw [hleft_len]; omega),
        List.getElem_append_left (by rw [htake_len]; exact hlt), List.getElem_take]
      simp only [permLehmerList, List.getElem_ofFn]
      have hne1 : (⟨i, hi_lt⟩ : Fin n) ≠ strand k := Fin.ne_of_lt (by simp [Fin.lt_def, hlt])
      have hne2 : (⟨i, hi_lt⟩ : Fin n) ≠ strandSucc k :=
        Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
      simp [hne1, hne2]
    · by_cases heq1 : i = k.1
      · subst heq1
        rw [List.getElem_append_left (by rw [hleft_len]; omega),
          List.getElem_append_right (by rw [htake_len])]
        simp [htake_len, hstrand, hstrandSucc]
      · by_cases heq2 : i = k.1 + 1
        · subst heq2
          rw [List.getElem_append_left (by rw [hleft_len]; omega),
            List.getElem_append_right (by rw [htake_len]; omega)]
          have hne : strandSucc k ≠ strand k :=
            Fin.ne_of_gt (by simp [Fin.lt_def])
          simp [htake_len, hne, hstrand, hstrandSucc]
        · have hge : k.1 + 2 ≤ i := by omega
          rw [List.getElem_append_right (by rw [hleft_len]; exact hge), List.getElem_drop]
          have hne1 : (⟨i, hi_lt⟩ : Fin n) ≠ strand k :=
            Fin.ne_of_gt (by simp [Fin.lt_def]; omega)
          have hne2 : (⟨i, hi_lt⟩ : Fin n) ≠ strandSucc k :=
            Fin.ne_of_gt (by simp [Fin.lt_def]; omega)
          simp only [permLehmerList, List.getElem_ofFn, hne1, hne2, ↓reduceIte]
          congr 1
          ext
          simp only [List.length_append, List.length_take, List.length_ofFn, List.length_cons,
            List.length_nil]
          omega

/-- The legal move indices of `permLehmerList σ` are exactly the values `k.1` of the right descents
`k : Fin (n - 1)` of `σ`. -/
theorem legalMoveIndices_permLehmerList {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    legalMoveIndices (permLehmerList σ) =
      ((List.finRange (n - 1)).filter fun k ↦
        decide ((permCoxeterSystem n).IsRightDescent σ k)).map Fin.val := by
  cases n with
  | zero =>
    simp [legalMoveIndices_def, permLehmerList]
  | succ m =>
    rw [legalMoveIndices_def, permLehmerList_def, List.length_ofFn, List.range_succ,
      List.filter_append]
    have hlast :
        ([m].filter fun i ↦
          decide ((List.ofFn σ.lehmerCode).getD (i + 1) 0 <
            (List.ofFn σ.lehmerCode).getD i 0)) = [] := by
      rw [List.filter_singleton, ← permLehmerList_def,
        getD_permLehmerList σ (Nat.lt_succ_self m),
        σ.lehmerCode_eq_zero_of_eq_sub_one (by simp)]
      simp
    rw [hlast, List.append_nil, ← List.map_coe_finRange_eq_range, List.filter_map]
    congr 1
    refine List.filter_congr fun k _ ↦ decide_eq_decide.mpr ?_
    dsimp only [Function.comp_apply]
    have hk1 : k.1 < m + 1 := by omega
    have hk2 : k.1 + 1 < m + 1 := by omega
    rw [← permLehmerList_def, getD_permLehmerList σ hk2, getD_permLehmerList σ hk1,
      isRightDescent_iff_lehmerCode_gt]
    have hs1 : (⟨k.1, hk1⟩ : Fin (m + 1)) = strand (n := m + 1) k := Fin.ext (by simp)
    have hs2 : (⟨k.1 + 1, hk2⟩ : Fin (m + 1)) = strandSucc (n := m + 1) k := Fin.ext (by simp)
    rw [hs1, hs2]

private theorem sum_permLehmerList {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permLehmerList σ).sum = (permCoxeterSystem n).length σ := by
  rw [permLehmerList_def, List.sum_ofFn, Equiv.Perm.sum_lehmerCode_eq_permCoxeterSystem_length]

/-- The number of ways to play Stanley Solitaire starting from `permLehmerList σ` equals the number
of reduced words of `σ` (`main.tex`, lines 43--52 and 140--146). -/
theorem solitaireCount_permLehmerList_eq_cardReducedWords {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    solitaireCount (permLehmerList σ) = cardReducedWords n σ := by
  generalize hm : (permCoxeterSystem n).length σ = m
  induction m using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    by_cases hσ : σ = 1
    · subst hσ
      rw [solitaireCount_eq_one_of_sum_eq_zero
        (by rw [sum_permLehmerList, (permCoxeterSystem n).length_one]), cardReducedWords_one]
    · have hpos : 0 < (permLehmerList σ).sum := by
        rw [sum_permLehmerList]
        exact Nat.pos_of_ne_zero (mt (permCoxeterSystem n).length_eq_zero_iff.mp hσ)
      rw [solitaireCount_eq_sum_rawMoveAt hpos, legalMoveIndices_permLehmerList, List.map_map,
        cardReducedWords_eq_sum_isRightDescent hσ]
      have hstep :
          (((List.finRange (n - 1)).filter fun k ↦
              decide ((permCoxeterSystem n).IsRightDescent σ k)).map
            ((fun i ↦ solitaireCount (rawMoveAt (permLehmerList σ) i)) ∘ Fin.val)) =
          (((List.finRange (n - 1)).filter fun k ↦
              decide ((permCoxeterSystem n).IsRightDescent σ k)).map fun k ↦
            cardReducedWords n (σ * (permCoxeterSystem n).simple k)) := by
        refine List.map_congr_left fun k hk ↦ ?_
        have hdesc : (permCoxeterSystem n).IsRightDescent σ k :=
          of_decide_eq_true (List.mem_filter.mp hk).2
        change solitaireCount (rawMoveAt (permLehmerList σ) k.1) =
          cardReducedWords n (σ * (permCoxeterSystem n).simple k)
        rw [rawMoveAt_permLehmerList_of_isRightDescent hdesc]
        have hlen : (permCoxeterSystem n).length (σ * (permCoxeterSystem n).simple k) < m := by
          have hd := (permCoxeterSystem n).isRightDescent_iff.mp hdesc
          omega
        exact ih _ hlen _ rfl
      rw [hstep]
      have hfinset :
          Finset.univ.filter (fun k : Fin (n - 1) ↦ (permCoxeterSystem n).IsRightDescent σ k) =
            ((List.finRange (n - 1)).filter fun k ↦
              decide ((permCoxeterSystem n).IsRightDescent σ k)).toFinset := by
        ext k
        simp
      rw [hfinset, List.sum_toFinset _ ((List.nodup_finRange (n - 1)).filter _)]

/-- The number of ways to play Stanley Solitaire starting from the normalized position
`permPosition σ` equals the number of reduced words of `σ`. -/
theorem solitaireCount_permPosition_eq_cardReducedWords {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    solitaireCount (permPosition σ) = cardReducedWords n σ := by
  rw [permPosition_def, solitaireCount_trim, solitaireCount_permLehmerList_eq_cardReducedWords]

/-! ### Constructing a Permutation from a Position (`permOfPosition`) and Staircase Theorem -/

/-- Reconstruct the unique permutation in `Equiv.Perm (Fin n)` whose Lehmer code agrees with the
pile list `l` (padded with trailing zeroes to length `n`), given the Lehmer bound
`l.getD i 0 < n - i` for all `i < n`. -/
@[expose] noncomputable def permOfPosition (n : ℕ) (l : List ℕ)
    (hl : ∀ i : Fin n, l.getD i.1 0 < n - i.1) : Equiv.Perm (Fin n) :=
  (Equiv.Perm.lehmerCodeEquiv n).symm ⟨fun i ↦ l.getD i.1 0, hl⟩

/-- Defining equation for `permOfPosition`. -/
theorem permOfPosition_def (n : ℕ) (l : List ℕ) (hl : ∀ i : Fin n, l.getD i.1 0 < n - i.1) :
    permOfPosition n l hl = (Equiv.Perm.lehmerCodeEquiv n).symm ⟨fun i ↦ l.getD i.1 0, hl⟩ := rfl

@[simp, grind =]
theorem lehmerCode_permOfPosition (n : ℕ) (l : List ℕ)
    (hl : ∀ i : Fin n, l.getD i.1 0 < n - i.1) (i : Fin n) :
    (permOfPosition n l hl).lehmerCode i = l.getD i.1 0 :=
  congrFun (Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm ⟨fun i ↦ l.getD i.1 0, hl⟩) i

private theorem trim_append_replicate_zero (l : List ℕ) (m : ℕ) :
    trim (l ++ List.replicate m 0) = trim l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, trim_append_zero, ih]

/-- For any list `l` of length at most `n` satisfying the Lehmer code bound `l.getD i 0 < n - i`,
the normalized position of `permOfPosition n l hl` is `trim l`. -/
theorem permPosition_permOfPosition {n : ℕ} {l : List ℕ}
    (hl : ∀ i : Fin n, l.getD i.1 0 < n - i.1) (hlen : l.length ≤ n) :
    permPosition (permOfPosition n l hl) = trim l := by
  rw [permPosition_def, permLehmerList_def]
  have hofFn : List.ofFn (permOfPosition n l hl).lehmerCode =
      l ++ List.replicate (n - l.length) 0 := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_ofFn] at hi₁
    rw [List.getElem_ofFn, lehmerCode_permOfPosition]
    by_cases hlt : i < l.length
    · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · rw [List.getElem_append_right (not_lt.mp hlt), List.getElem_replicate,
        List.getD_eq_default l 0 (not_lt.mp hlt)]
  rw [hofFn, trim_append_replicate_zero]

/-- For any board configuration `l` of length at most `n` satisfying `l.getD i 0 < n - i`, the
number of ways to play Stanley Solitaire from `l` equals the number of reduced words of
`permOfPosition n l hl`. -/
theorem solitaireCount_eq_cardReducedWords_permOfPosition {n : ℕ} {l : List ℕ}
    (hl : ∀ i : Fin n, l.getD i.1 0 < n - i.1) (hlen : l.length ≤ n) :
    solitaireCount l = cardReducedWords n (permOfPosition n l hl) := by
  rw [← solitaireCount_trim, ← permPosition_permOfPosition hl hlen,
    solitaireCount_permPosition_eq_cardReducedWords]

/-- The staircase position `[n - 1, n - 2, ..., 1]` from the Preface (`main.tex`, lines 43--52). -/
@[expose] def staircasePosition (n : ℕ) : List ℕ :=
  ((List.range n).drop 1).reverse

/-- Defining equation for `staircasePosition`. -/
theorem staircasePosition_def (n : ℕ) :
    staircasePosition n = ((List.range n).drop 1).reverse := rfl

/-- The Lehmer code of the reverse permutation `Fin.revPerm : Equiv.Perm (Fin n)` is
`i ↦ n - 1 - i`. -/
@[simp, grind =]
theorem lehmerCode_revPerm (n : ℕ) (i : Fin n) :
    (Fin.revPerm : Equiv.Perm (Fin n)).lehmerCode i = n - 1 - i.1 := by
  rw [Equiv.Perm.lehmerCode_def]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ Fin.revPerm j < Fin.revPerm i) =
      Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
      Fin.revPerm_apply, Fin.rev_lt_rev, and_self]
  rw [hfilt, Fin.card_Ioi]

private theorem trimLeft_eq_self_of_forall_ne_zero {l : List ℕ} (h : ∀ x ∈ l, x ≠ 0) :
    trimLeft l = l := by
  cases l with
  | nil => rfl
  | cons a as =>
    exact trimLeft_cons_of_ne_zero (h a List.mem_cons_self) as

private theorem trim_eq_self_of_forall_ne_zero {l : List ℕ} (h : ∀ x ∈ l, x ≠ 0) :
    trim l = l := by
  rw [trim_def, trimLeft_eq_self_of_forall_ne_zero h, trimRight_def,
    trimLeft_eq_self_of_forall_ne_zero (fun x hx ↦ h x (List.mem_reverse.mp hx)),
    List.reverse_reverse]

/-- The normalized Stanley Solitaire position of the reverse permutation
`Fin.revPerm : Equiv.Perm (Fin n)` is the staircase position `[n - 1, n - 2, ..., 1]`. -/
theorem permPosition_revPerm (n : ℕ) :
    permPosition (Fin.revPerm : Equiv.Perm (Fin n)) = staircasePosition n := by
  cases n with
  | zero =>
    rfl
  | succ m =>
    rw [permPosition_def, permLehmerList_def]
    have hofFn : List.ofFn (Fin.revPerm : Equiv.Perm (Fin (m + 1))).lehmerCode =
        staircasePosition (m + 1) ++ [0] := by
      refine List.ext_getElem (by simp [staircasePosition]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_ofFn] at hi₁
      rw [List.getElem_ofFn, lehmerCode_revPerm]
      by_cases hlt : i < m
      · have hlen : (staircasePosition (m + 1)).length = m := by simp [staircasePosition]
        rw [List.getElem_append_left (by omega)]
        simp only [staircasePosition, List.getElem_reverse, List.length_drop, List.length_range,
          Nat.add_sub_cancel, List.getElem_drop, List.getElem_range]
        omega
      · have heq : i = m := by omega
        subst i
        have hlen : (staircasePosition (m + 1)).length = m := by simp [staircasePosition]
        rw [List.getElem_append_right (by omega)]
        simp
    rw [hofFn, trim_append_zero]
    refine trim_eq_self_of_forall_ne_zero fun x hx ↦ ?_
    simp only [staircasePosition, List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero,
      List.mem_reverse, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨a, _, rfl⟩
    omega

/-- Preface staircase theorem (`main.tex`, lines 43--52): the number of ways to play Stanley
Solitaire starting from the staircase position `[n - 1, n - 2, ..., 1]` equals the number of
reduced words of the reverse permutation `Fin.revPerm : Equiv.Perm (Fin n)`. -/
theorem solitaireCount_staircasePosition_eq_cardReducedWords_revPerm (n : ℕ) :
    solitaireCount (staircasePosition n) =
      cardReducedWords n (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [← permPosition_revPerm, solitaireCount_permPosition_eq_cardReducedWords]

/-- The Coxeter length of the longest permutation `Fin.revPerm : Equiv.Perm (Fin n)` in
`TauCeti.permCoxeterSystem n` is `n * (n - 1) / 2` (`main.tex`, lines 44--48). -/
theorem length_permCoxeterSystem_revPerm (n : ℕ) :
    (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) = n * (n - 1) / 2 := by
  rw [← Equiv.Perm.sum_lehmerCode_eq_permCoxeterSystem_length]
  have hsum :
      (∑ i : Fin n, (Fin.revPerm : Equiv.Perm (Fin n)).lehmerCode i) =
        ∑ i : Fin n, ((Fin.revPerm : Equiv.Perm (Fin n)) i).1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lehmerCode_revPerm, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hsum, Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun i : Fin n ↦ i.1),
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n, Finset.sum_range_id]

/-- Every reduced decomposition of `Fin.revPerm : Equiv.Perm (Fin n)` uses `n * (n - 1) / 2`
adjacent transpositions (`main.tex`, lines 44--48). -/
theorem length_reducedWord_revPerm (n : ℕ)
    (ω : ReducedWord n (Fin.revPerm : Equiv.Perm (Fin n))) :
    ω.1.length = n * (n - 1) / 2 := by
  rw [← ω.2.1.eq, ω.2.2, length_permCoxeterSystem_revPerm]

end Papers.arxiv_2406_15980
