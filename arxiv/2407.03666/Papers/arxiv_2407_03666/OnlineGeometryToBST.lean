module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03666.BlockTreeSim
public import Papers.arxiv_2407_03666.PreorderSequences
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Online Geometry-to-BST Reduction (`lem:bsttogeometry`)

This module proves **Lemma 1** (`lem:bsttogeometry`, `main.tex:795–798`, originally Lemma 2.3 of
Demaine, Harmon, Iacono, and Pătraşcu, SODA 2009) unconditionally under standard Lean axioms:
for every online geometric arborally satisfied set algorithm `A : OnlineGeomAlg n`, there exists
an online BST algorithm `onlineBSTOfGeom A : OnlineBSTAlg n` whose cost from any valid initial BST
`t₀` satisfies:
- `A.cost S ≤ (onlineBSTOfGeom A).cost t₀ S`,
- `(onlineBSTOfGeom A).cost t₀ S ≤ 2424 * A.cost S + 2425 * n`, and hence for every permutation
  search sequence `S : Equiv.Perm (Fin n)` (or any sequence with `n ≤ m`),
  `(onlineBSTOfGeom A).cost t₀ S ≤ 4849 * A.cost S`.

We also instantiate `OnlineGeomAlg n` with `Greedy` (`greedyOnlineGeomAlg n`) and connect its
cost directly to `greedyCost emptyInit S` and `greedyCost (flatInit Finset.univ) S`.

## Main definitions

- `geomTau`: last-touch timestamp map maintained from the chronological history of an
  `OnlineGeomAlg`.
- `GeomBSTState`, `geomBSTStep`, `onlineBSTOfGeom`: online BST simulation of an `OnlineGeomAlg`.
- `greedyRunList`, `greedyOnlineGeomAlg`: `OnlineGeomAlg` instance for the `Greedy` algorithm.
- `greedyOnlineBST`: online BST algorithm obtained by applying `onlineBSTOfGeom` to `Greedy`.

## Main results

- `onlineBSTOfGeom_cost_bounds`: general upper and lower cost bounds of `onlineBSTOfGeom A`
  starting from any valid initial BST `t₀`.
- `onlineBSTOfGeom_cost_equiv_of_le`, `onlineBSTOfGeom_cost_equiv_perm`: exact `Θ(Cost_A(S))`
  constant-factor equivalence for long and permutation search sequences (`lem:bsttogeometry`).
- `greedyOnlineGeomAlg_cost_eq_greedyCost`: exact equality between `(greedyOnlineGeomAlg n).cost`
  and `greedyCost (flatInit Finset.univ)`.
- `greedyOnlineBST_cost_equiv_perm`: `Θ(greedyCost (flatInit univ) S)` BST realization of `Greedy`
  on permutation sequences.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

section OnlineGeomToBST

variable {n : ℕ}

/-- Last-touch timestamp map `geomTau A hist`: `geomTau A [] = 0`, and appending `s` sets
`x ∈ A.row hist s` to `hist.length + 1`. -/
@[expose]
public def geomTau (A : OnlineGeomAlg n) (hist : List (Fin n)) (x : Fin n) : ℕ :=
  (List.range hist.length).foldl
    (fun acc i =>
      if h : i < hist.length then
        if x ∈ A.row (hist.take i) hist[i] then i + 1 else acc
      else acc)
    0

private theorem geomTau_nil (A : OnlineGeomAlg n) (x : Fin n) : geomTau A [] x = 0 := rfl

private theorem geomTau_append_singleton (A : OnlineGeomAlg n) (hist : List (Fin n)) (s x : Fin n) :
    geomTau A (hist ++ [s]) x =
      if x ∈ A.row hist s then hist.length + 1 else geomTau A hist x := by
  have hfold_congr : ∀ (L : List ℕ) (f₁ f₂ : ℕ → ℕ → ℕ) (init : ℕ),
      (∀ a ∈ L, ∀ acc, f₁ acc a = f₂ acc a) → L.foldl f₁ init = L.foldl f₂ init := by
    intro L f₁ f₂ init h
    induction L generalizing init with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldl_cons, h a List.mem_cons_self]
      exact ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))
  simp only [geomTau, List.length_append, List.length_singleton, List.range_succ,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlt : hist.length < hist.length + 1 := Nat.lt_succ_self _
  have htake : (hist ++ [s]).take hist.length = hist := by simp
  have hget : (hist ++ [s])[hist.length]'(by simp) = s := by simp
  have hprefix :
      (List.range hist.length).foldl
        (fun acc i =>
          if h : i < hist.length + 1 then
            if x ∈ A.row ((hist ++ [s]).take i) ((hist ++ [s])[i]'(by simp; omega)) then i + 1
            else acc
          else acc) 0 =
      (List.range hist.length).foldl
        (fun acc i =>
          if h : i < hist.length then
            if x ∈ A.row (hist.take i) hist[i] then i + 1 else acc
          else acc) 0 := by
    apply hfold_congr
    intro i hi acc
    have hi_lt : i < hist.length := List.mem_range.mp hi
    have hi_lt' : i < hist.length + 1 := Nat.lt_succ_of_lt hi_lt
    simp only [hi_lt, hi_lt', ↓reduceDIte, List.take_append_of_le_length (le_of_lt hi_lt),
      List.getElem_append_left hi_lt]
  rw [hprefix]
  simp only [hlt, ↓reduceDIte, htake, hget]

private theorem geomTau_le_length (A : OnlineGeomAlg n) (hist : List (Fin n)) (x : Fin n) :
    geomTau A hist x ≤ hist.length := by
  induction hist using List.reverseRecOn with
  | nil => simp [geomTau_nil]
  | append_singleton hist s ih =>
    rw [geomTau_append_singleton]
    split_ifs
    · simp
    · simp; omega

private theorem geomTau_spec (A : OnlineGeomAlg n) (hist : List (Fin n)) (x : Fin n) :
    (∀ t (ht : t < hist.length),
      x ∈ A.row (hist.take t) hist[t] → t + 1 ≤ geomTau A hist x) ∧
    (1 ≤ geomTau A hist x →
      ∃ ht : geomTau A hist x - 1 < hist.length,
        x ∈ A.row (hist.take (geomTau A hist x - 1)) hist[geomTau A hist x - 1]) := by
  induction hist using List.reverseRecOn with
  | nil =>
    exact ⟨fun t ht => by simp at ht, fun h => by simp [geomTau_nil] at h⟩
  | append_singleton hist s ih =>
    obtain ⟨ih_le, ih_ex⟩ := ih
    rw [geomTau_append_singleton]
    constructor
    · intro t ht hxmem
      have ht' : t < hist.length + 1 := by simpa using ht
      by_cases hteq : t = hist.length
      · subst hteq
        have hxmem' : x ∈ A.row hist s := by simpa using hxmem
        simp [hxmem']
      · have ht_lt : t < hist.length := by omega
        have hxmem' : x ∈ A.row (hist.take t) hist[t] := by
          simpa [List.take_append_of_le_length (le_of_lt ht_lt),
            List.getElem_append_left ht_lt] using hxmem
        have h1 := ih_le t ht_lt hxmem'
        split_ifs <;> omega
    · intro hpos
      by_cases hx : x ∈ A.row hist s
      · simp only [hx, ↓reduceIte]
        refine ⟨by simp, ?_⟩
        simpa [List.take_append_of_le_length] using hx
      · simp only [hx, ↓reduceIte] at hpos ⊢
        obtain ⟨ht, hxmem⟩ := ih_ex hpos
        refine ⟨by simp; omega, ?_⟩
        simpa [List.take_append_of_le_length (le_of_lt ht),
          List.getElem_append_left ht] using hxmem

/-- Every online row `A.row hist s` of an `OnlineGeomAlg` satisfies
`IsArboralRow (geomTau A hist)`. -/
private theorem isArboralRow_of_onlineGeomAlg (A : OnlineGeomAlg n) (hist : List (Fin n))
    (s : Fin n) : IsArboralRow (geomTau A hist) (A.row hist s) := by
  let S_pref : Fin (hist.length + 1) → Fin n := fun i =>
    (hist ++ [s])[i.val]'(by simp; omega)
  have hofFn : List.ofFn S_pref = hist ++ [s] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_ofFn]
  have harb := (isArborallySatisfied_iff _).mp (A.arborallySatisfied S_pref)
  set P := Finset.univ.biUnion fun i : Fin (hist.length + 1) =>
    (A.row ((List.ofFn S_pref).take i.val) (S_pref i)).image
      fun x => (⟨x, (i.val : ℤ) + 1⟩ : GridPoint (Fin n))
  have hmemP_last : ∀ x ∈ A.row hist s, (⟨x, (hist.length : ℤ) + 1⟩ : GridPoint (Fin n)) ∈ P := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨⟨hist.length, Nat.lt_succ_self _⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    rw [hofFn]
    simpa [S_pref] using hx
  have hmemP_tau : ∀ k, 1 ≤ geomTau A hist k →
      (⟨k, (geomTau A hist k : ℤ)⟩ : GridPoint (Fin n)) ∈ P := by
    intro k hk
    obtain ⟨ht, hxmem⟩ := (geomTau_spec A hist k).2 hk
    refine Finset.mem_biUnion.mpr ⟨⟨geomTau A hist k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
    · rw [hofFn]
      simpa [S_pref, List.take_append_of_le_length (le_of_lt ht),
        List.getElem_append_left ht] using hxmem
    · simp only [GridPoint.mk.injEq, true_and]; omega
  have hP_to_tau : ∀ (w : Fin n) (t : ℤ), (⟨w, t⟩ : GridPoint (Fin n)) ∈ P →
      (t = (hist.length : ℤ) + 1 ∧ w ∈ A.row hist s) ∨
      (1 ≤ t ∧ t ≤ (geomTau A hist w : ℤ)) := by
    intro w t hwt
    obtain ⟨i, _, himg⟩ := Finset.mem_biUnion.mp hwt
    obtain ⟨w', hw', heq⟩ := Finset.mem_image.mp himg
    have hweq : w' = w := congrArg GridPoint.key heq
    have hteq : (i.val : ℤ) + 1 = t := congrArg GridPoint.time heq
    rcases hweq with rfl
    rcases hteq with rfl
    rw [hofFn] at hw'
    by_cases hi : i.val = hist.length
    · refine Or.inl ⟨by omega, ?_⟩
      simpa [S_pref, hi] using hw'
    · have hi_lt : i.val < hist.length := by omega
      have hw_hist : w' ∈ A.row (hist.take i.val) hist[i.val] := by
        simpa [S_pref, List.take_append_of_le_length (le_of_lt hi_lt),
          List.getElem_append_left hi_lt] using hw'
      have hle := (geomTau_spec A hist w').1 i.val hi_lt hw_hist
      exact Or.inr ⟨by omega, by omega⟩
  constructor
  · intro k hi hk_pos ⟨v₀, hv₀X, hv₀I⟩ hgap_lt
    classical
    let C := (A.row hist s).filter (fun v => InOpenInterval (some k) hi v)
    have hCne : C.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀X, hv₀I⟩⟩
    let v := C.min' hCne
    have hvC : v ∈ C := Finset.min'_mem C hCne
    have hvX : v ∈ A.row hist s := (Finset.mem_filter.mp hvC).1
    have hvI : InOpenInterval (some k) hi v := (Finset.mem_filter.mp hvC).2
    have hkv : k < v := hvI.1 k rfl
    have htau_le : geomTau A hist k ≤ hist.length := geomTau_le_length A hist k
    have hsat := harb ⟨k, (geomTau A hist k : ℤ)⟩ (hmemP_tau k hk_pos)
      ⟨v, (hist.length : ℤ) + 1⟩ (hmemP_last v hvX)
    rcases hsat with hkey | htime | ⟨r, hrP, hrne1, hrne2, hrRect⟩
    · exact absurd hkey (ne_of_lt hkv)
    · dsimp only at htime; omega
    · rcases r with ⟨w, t⟩
      rw [inRect_iff] at hrRect
      have hkw : k ≤ w := by simpa [min_eq_left (le_of_lt hkv)] using hrRect.1
      have hwv : w ≤ v := by simpa [max_eq_right (le_of_lt hkv)] using hrRect.2.1
      have htk_t : (geomTau A hist k : ℤ) ≤ t := by
        simpa [min_eq_left (show (geomTau A hist k : ℤ) ≤ (hist.length : ℤ) + 1 by omega)]
          using hrRect.2.2.1
      rcases hP_to_tau w t hrP with ⟨hteq, hwX⟩ | ⟨_, ht_tau⟩
      · by_cases hwk : w = k
        · exact hwk ▸ hwX
        · have hkw' : k < w := lt_of_le_of_ne hkw (Ne.symm hwk)
          have hwv' : w < v := lt_of_le_of_ne hwv (fun h => hrne2 (by subst h; subst hteq; rfl))
          have hwI : InOpenInterval (some k) hi w :=
            ⟨fun u hu => by cases hu; exact hkw',
             fun z hz => lt_trans hwv' (hvI.2 z hz)⟩
          have hwC : w ∈ C := Finset.mem_filter.mpr ⟨hwX, hwI⟩
          exact absurd (Finset.min'_le C w hwC) (not_le.mpr hwv')
      · by_cases hwk : w = k
        · subst hwk
          have hteq : t = (geomTau A hist w : ℤ) := le_antisymm ht_tau htk_t
          exact absurd (by subst hteq; rfl) hrne1
        · have hkw' : k < w := lt_of_le_of_ne hkw (Ne.symm hwk)
          have hwI : InOpenInterval (some k) hi w :=
            ⟨fun u hu => by cases hu; exact hkw',
             fun z hz => lt_of_le_of_lt hwv (hvI.2 z hz)⟩
          have hlt := hgap_lt w hwI
          omega
  · intro lo k hk_pos ⟨v₀, hv₀X, hv₀I⟩ hgap_lt
    classical
    let C := (A.row hist s).filter (fun v => InOpenInterval lo (some k) v)
    have hCne : C.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀X, hv₀I⟩⟩
    let v := C.max' hCne
    have hvC : v ∈ C := Finset.max'_mem C hCne
    have hvX : v ∈ A.row hist s := (Finset.mem_filter.mp hvC).1
    have hvI : InOpenInterval lo (some k) v := (Finset.mem_filter.mp hvC).2
    have hvk : v < k := hvI.2 k rfl
    have htau_le : geomTau A hist k ≤ hist.length := geomTau_le_length A hist k
    have hsat := harb ⟨v, (hist.length : ℤ) + 1⟩ (hmemP_last v hvX)
      ⟨k, (geomTau A hist k : ℤ)⟩ (hmemP_tau k hk_pos)
    rcases hsat with hkey | htime | ⟨r, hrP, hrne1, hrne2, hrRect⟩
    · exact absurd hkey (ne_of_lt hvk)
    · dsimp only at htime; omega
    · rcases r with ⟨w, t⟩
      rw [inRect_iff] at hrRect
      have hvw : v ≤ w := by simpa [min_eq_left (le_of_lt hvk)] using hrRect.1
      have hwk : w ≤ k := by simpa [max_eq_right (le_of_lt hvk)] using hrRect.2.1
      have htk_t : (geomTau A hist k : ℤ) ≤ t := by
        simpa [min_eq_right (show (geomTau A hist k : ℤ) ≤ (hist.length : ℤ) + 1 by omega)]
          using hrRect.2.2.1
      rcases hP_to_tau w t hrP with ⟨hteq, hwX⟩ | ⟨_, ht_tau⟩
      · by_cases hwkeq : w = k
        · exact hwkeq ▸ hwX
        · have hwk' : w < k := lt_of_le_of_ne hwk hwkeq
          have hvw' : v < w := lt_of_le_of_ne hvw (fun h => hrne1 (by subst h; subst hteq; rfl))
          have hwI : InOpenInterval lo (some k) w :=
            ⟨fun z hz => lt_trans (hvI.1 z hz) hvw',
             fun u hu => by cases hu; exact hwk'⟩
          have hwC : w ∈ C := Finset.mem_filter.mpr ⟨hwX, hwI⟩
          exact absurd (Finset.le_max' C w hwC) (not_le.mpr hvw')
      · by_cases hwkeq : w = k
        · subst hwkeq
          have hteq : t = (geomTau A hist w : ℤ) := le_antisymm ht_tau htk_t
          exact absurd (by subst hteq; rfl) hrne2
        · have hwk' : w < k := lt_of_le_of_ne hwk hwkeq
          have hwI : InOpenInterval lo (some k) w :=
            ⟨fun z hz => lt_of_lt_of_le (hvI.1 z hz) hvw,
             fun u hu => by cases hu; exact hwk'⟩
          have hlt := hgap_lt w hwI
          omega

/-- Internal state of `onlineBSTOfGeom`: either before the first search (storing the arbitrary
initial valid BST `t₀`) or after `hist.length ≥ 1` searches (storing the current `BlockTree` and
chronological search history `hist`). -/
public inductive GeomBSTState (n : ℕ) : Type
  | initial (t₀ : BinaryTree (Fin n)) : GeomBSTState n
  | running (hist : List (Fin n)) (bt : BlockTree (Fin n)) : GeomBSTState n

/-- Extract the current BST from a `GeomBSTState`. -/
@[expose]
public def GeomBSTState.tree : GeomBSTState n → BinaryTree (Fin n)
  | .initial t₀ => t₀
  | .running _ bt => bt.toBT none none

/-- Invariant of `GeomBSTState` for online geometric algorithm `A`. -/
@[expose]
public def GeomBSTState.Inv (A : OnlineGeomAlg n) : GeomBSTState n → Prop
  | .initial t₀ => Ordered t₀ ∧ elements t₀ = Finset.univ
  | .running hist bt => bt.Valid none none (geomTau A hist)

private theorem geomStep0_exists (A : OnlineGeomAlg n) (s : Fin n) :
    ∃ (bt' : BlockTree (Fin n)) (U : Finset (Fin n)),
      bt'.Valid none none (geomTau A [s]) ∧
      A.row [] s ⊆ U ∧
      BSTReconfig ((initBlockTree n).toBT none none) (bt'.toBT none none) U ∧
      U.card + bt'.potential none none ≤
        (initBlockTree n).potential none none + 2424 * (A.row [] s).card := by
  obtain ⟨bt', U, hval, hsub, hrec, hpot⟩ :=
    BlockTree.step_spec (initBlockTree_valid n) (A.row [] s) ⟨s, A.mem_row [] s⟩ 1
      (isArboralRow_of_onlineGeomAlg A [] s) (fun _ => Nat.zero_lt_one)
  have htau : (fun x => if x ∈ A.row [] s then 1 else 0) = geomTau A [s] := by
    funext x
    simpa [geomTau_nil] using (geomTau_append_singleton A [] s x).symm
  exact ⟨bt', U, htau ▸ hval, hsub, hrec, hpot⟩

private noncomputable def geomStep0 (A : OnlineGeomAlg n) (s : Fin n) : BlockTree (Fin n) :=
  (geomStep0_exists A s).choose

private theorem geomStep0_spec (A : OnlineGeomAlg n) (s : Fin n) :
    (geomStep0 A s).Valid none none (geomTau A [s]) ∧
    (geomStep0 A s).potential none none ≤
      (initBlockTree n).potential none none + 2424 * (A.row [] s).card := by
  obtain ⟨U, hval, _, _, hpot⟩ := (geomStep0_exists A s).choose_spec
  dsimp only [geomStep0]
  exact ⟨hval, by omega⟩

private theorem geomStepNext_exists (A : OnlineGeomAlg n) (hist : List (Fin n))
    (bt : BlockTree (Fin n)) (hInv : bt.Valid none none (geomTau A hist)) (s : Fin n) :
    ∃ (bt' : BlockTree (Fin n)) (U : Finset (Fin n)),
      bt'.Valid none none (geomTau A (hist ++ [s])) ∧
      A.row hist s ⊆ U ∧
      BSTReconfig (bt.toBT none none) (bt'.toBT none none) U ∧
      U.card + bt'.potential none none ≤
        bt.potential none none + 2424 * (A.row hist s).card := by
  obtain ⟨bt', U, hval, hsub, hrec, hpot⟩ :=
    BlockTree.step_spec hInv (A.row hist s) ⟨s, A.mem_row hist s⟩ (hist.length + 1)
      (isArboralRow_of_onlineGeomAlg A hist s)
      (fun x => Nat.lt_succ_of_le (geomTau_le_length A hist x))
  have htau : (fun x => if x ∈ A.row hist s then hist.length + 1 else geomTau A hist x) =
      geomTau A (hist ++ [s]) := by
    funext x; exact (geomTau_append_singleton A hist s x).symm
  exact ⟨bt', U, htau ▸ hval, hsub, hrec, hpot⟩

private noncomputable def geomStepNext (A : OnlineGeomAlg n) (hist : List (Fin n))
    (bt : BlockTree (Fin n)) (s : Fin n) : BlockTree (Fin n) × Finset (Fin n) := by
  classical
  exact if hInv : bt.Valid none none (geomTau A hist) then
    ((geomStepNext_exists A hist bt hInv s).choose,
     (geomStepNext_exists A hist bt hInv s).choose_spec.choose)
  else
    (bt, Finset.univ)

private theorem geomStepNext_spec (A : OnlineGeomAlg n) (hist : List (Fin n))
    (bt : BlockTree (Fin n)) (hInv : bt.Valid none none (geomTau A hist)) (s : Fin n) :
    (geomStepNext A hist bt s).1.Valid none none (geomTau A (hist ++ [s])) ∧
    A.row hist s ⊆ (geomStepNext A hist bt s).2 ∧
    BSTReconfig (bt.toBT none none) ((geomStepNext A hist bt s).1.toBT none none)
      (geomStepNext A hist bt s).2 ∧
    (geomStepNext A hist bt s).2.card + (geomStepNext A hist bt s).1.potential none none ≤
      bt.potential none none + 2424 * (A.row hist s).card := by
  classical
  simpa only [geomStepNext, hInv, ↓reduceDIte] using
    (geomStepNext_exists A hist bt hInv s).choose_spec.choose_spec

/-- One online step of `onlineBSTOfGeom A`: strictly online (reads only `A.row hist s`, zero
lookahead). -/
public noncomputable def geomBSTStep (A : OnlineGeomAlg n) (st : GeomBSTState n) (s : Fin n) :
    GeomBSTState n × Finset (Fin n) :=
  match st with
  | .initial _ => (.running [s] (geomStep0 A s), Finset.univ)
  | .running hist bt =>
      let res := geomStepNext A hist bt s
      (.running (hist ++ [s]) res.1, res.2)

/-- **Online BST simulation of an `OnlineGeomAlg` (`lem:bsttogeometry`, Demaine et al. SODA 2009
Lemma 2.3)**: converts any online geometric arborally satisfied set algorithm `A` into an online
BST algorithm on `n` keys. -/
public noncomputable def onlineBSTOfGeom (A : OnlineGeomAlg n) : OnlineBSTAlg n where
  State := GeomBSTState n
  tree := GeomBSTState.tree
  init := GeomBSTState.initial
  tree_init := fun _ _ _ => rfl
  step := geomBSTStep A
  Inv := { st | GeomBSTState.Inv A st }
  inv_init := fun _ hord hel => ⟨hord, hel⟩
  step_valid := by
    intro st s hInv
    change GeomBSTState.Inv A st at hInv
    cases st with
    | initial t₀ =>
      obtain ⟨hord₀, hel₀⟩ := hInv
      dsimp only [geomBSTStep, GeomBSTState.Inv, GeomBSTState.tree]
      obtain ⟨hval₁, _⟩ := geomStep0_spec A s
      obtain ⟨hord₁, hel₁⟩ := BlockTree.toBT_spec hval₁
      have hel₁' : elements ((geomStep0 A s).toBT none none) = Finset.univ := by
        ext x; rw [hel₁ x]; simp
      refine ⟨hval₁, Finset.mem_univ s, ?_⟩
      rw [← hel₀]
      exact BSTReconfig.of_all_touched hord₀ hord₁ (hel₀.trans hel₁'.symm)
    | running hist bt =>
      dsimp only [GeomBSTState.Inv] at hInv
      dsimp only [geomBSTStep, GeomBSTState.Inv, GeomBSTState.tree]
      obtain ⟨hval', hXU, hrec, _⟩ := geomStepNext_spec A hist bt hInv s
      exact ⟨hval', hXU (A.mem_row hist s), hrec⟩

private def GeomBSTState.pot : GeomBSTState n → ℕ
  | .initial _ => 2424 * n
  | .running _ bt => bt.potential none none

private theorem onlineBSTOfGeom_runState_spec (A : OnlineGeomAlg n)
    {t₀ : BinaryTree (Fin n)} (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ)
    {m : ℕ} (S : Fin m → Fin n) (k : ℕ) (hk : k ≤ m) :
    (onlineBSTOfGeom A).runState t₀ S k hk ∈ (onlineBSTOfGeom A).Inv ∧
    (k = 0 ∨ ∃ bt, (onlineBSTOfGeom A).runState t₀ S k hk =
      .running ((List.ofFn S).take k) bt) ∧
    (∑ i : Fin k,
      (A.row ((List.ofFn S).take i.val) (S ⟨i.val, by omega⟩)).card) ≤
      (∑ i : Fin k,
        ((onlineBSTOfGeom A).step ((onlineBSTOfGeom A).runState t₀ S i.val (by omega))
          (S ⟨i.val, by omega⟩)).2.card) ∧
    (∑ i : Fin k,
      ((onlineBSTOfGeom A).step ((onlineBSTOfGeom A).runState t₀ S i.val (by omega))
        (S ⟨i.val, by omega⟩)).2.card) +
      ((onlineBSTOfGeom A).runState t₀ S k hk).pot ≤
      2424 * (∑ i : Fin k,
        (A.row ((List.ofFn S).take i.val) (S ⟨i.val, by omega⟩)).card) + 2425 * n := by
  induction k with
  | zero =>
    rw [OnlineBSTAlg.runState_zero]
    refine ⟨(onlineBSTOfGeom A).inv_init t₀ ht₀ he, Or.inl rfl, by simp, ?_⟩
    simp only [Fin.sum_univ_zero, zero_add, Nat.mul_zero, onlineBSTOfGeom, GeomBSTState.pot]
    omega
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    obtain ⟨hInv, hState, hLow, hUp⟩ := ih hk'
    have hInvNext : (onlineBSTOfGeom A).runState t₀ S (k + 1) hk ∈ (onlineBSTOfGeom A).Inv := by
      rw [OnlineBSTAlg.runState_succ]
      exact ((onlineBSTOfGeom A).step_valid _ _ hInv).1
    have htake_succ : (List.ofFn S).take (k + 1) = (List.ofFn S).take k ++ [S ⟨k, hk_lt⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn]
      simp [hk_lt]
    have hstep_ineq :
        (∃ bt', (onlineBSTOfGeom A).runState t₀ S (k + 1) hk =
          .running ((List.ofFn S).take (k + 1)) bt') ∧
        (A.row ((List.ofFn S).take k) (S ⟨k, hk_lt⟩)).card ≤
          ((onlineBSTOfGeom A).step ((onlineBSTOfGeom A).runState t₀ S k hk')
            (S ⟨k, hk_lt⟩)).2.card ∧
        ((onlineBSTOfGeom A).step ((onlineBSTOfGeom A).runState t₀ S k hk')
          (S ⟨k, hk_lt⟩)).2.card +
          ((onlineBSTOfGeom A).runState t₀ S (k + 1) hk).pot ≤
          ((onlineBSTOfGeom A).runState t₀ S k hk').pot +
            2424 * (A.row ((List.ofFn S).take k) (S ⟨k, hk_lt⟩)).card +
            if k = 0 then n else 0 := by
      rcases hState with rfl | ⟨bt, hbt⟩
      · rw [OnlineBSTAlg.runState_succ, OnlineBSTAlg.runState_zero]
        simp only [onlineBSTOfGeom, geomBSTStep, GeomBSTState.pot, List.take_zero, ↓reduceIte]
        have hpot0 := (geomStep0_spec A (S ⟨0, hk_lt⟩)).2
        have hinit_pot := initBlockTree_potential_le n
        refine ⟨⟨geomStep0 A (S ⟨0, hk_lt⟩), by rw [htake_succ]; simp⟩, ?_, ?_⟩
        · exact Finset.card_le_card (Finset.subset_univ _)
        · simp only [Finset.card_univ, Fintype.card_fin]; omega
      · have hInv_bt : bt.Valid none none (geomTau A ((List.ofFn S).take k)) := by
          rw [hbt] at hInv
          exact hInv
        rw [OnlineBSTAlg.runState_succ, hbt]
        simp only [onlineBSTOfGeom, geomBSTStep, GeomBSTState.pot]
        obtain ⟨_, hXU, _, hpot'⟩ :=
          geomStepNext_spec A ((List.ofFn S).take k) bt hInv_bt (S ⟨k, hk_lt⟩)
        refine ⟨⟨(geomStepNext A ((List.ofFn S).take k) bt (S ⟨k, hk_lt⟩)).1,
          by rw [htake_succ]⟩, Finset.card_le_card hXU, ?_⟩
        split_ifs <;> omega
    obtain ⟨hStNext, hStepLow, hStepUp⟩ := hstep_ineq
    refine ⟨hInvNext, Or.inr hStNext, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      omega
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Fin.sum_univ_zero, zero_add, ↓reduceIte] at hStepUp ⊢
        have hpot0 : ((onlineBSTOfGeom A).runState t₀ S 0 hk').pot = 2424 * n := by
          rw [OnlineBSTAlg.runState_zero]; rfl
        rw [hpot0] at hStepUp
        omega
      · simp only [hk0, ↓reduceIte, add_zero] at hStepUp
        omega

/-- **Lemma 1 (`lem:bsttogeometry`, general search sequences, Demaine et al. SODA 2009 Lemma 2.3)**:
for any online geometric arborally satisfied set algorithm `A : OnlineGeomAlg n`, any valid initial
BST `t₀` on `Fin n`, and any search sequence `S : Fin m → Fin n`, the online BST algorithm
`onlineBSTOfGeom A` satisfies
`A.cost S ≤ (onlineBSTOfGeom A).cost t₀ S ≤ 2424 * A.cost S + 2425 * n`. -/
public theorem onlineBSTOfGeom_cost_bounds (A : OnlineGeomAlg n)
    {t₀ : BinaryTree (Fin n)} (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ)
    {m : ℕ} (S : Fin m → Fin n) :
    A.cost S ≤ (onlineBSTOfGeom A).cost t₀ S ∧
    (onlineBSTOfGeom A).cost t₀ S ≤ 2424 * A.cost S + 2425 * n := by
  obtain ⟨_, _, hLow, hUp⟩ := onlineBSTOfGeom_runState_spec A ht₀ he S m le_rfl
  simp only [Fin.eta] at hLow hUp
  rw [OnlineGeomAlg.cost_eq_sum, OnlineBSTAlg.cost_eq_sum]
  exact ⟨hLow, by omega⟩

/-- **Lemma 1 (`lem:bsttogeometry`, exact `Θ(Cost_A(S))` equivalence for permutation / long search
sequences)**: whenever `n ≤ m` (in particular, for every permutation search sequence
`S : Equiv.Perm (Fin n)`), `onlineBSTOfGeom A` starting from any valid initial BST `t₀` has cost
within a universal constant factor of `A.cost S`:
`A.cost S ≤ (onlineBSTOfGeom A).cost t₀ S ≤ 4849 * A.cost S`. -/
public theorem onlineBSTOfGeom_cost_equiv_of_le (A : OnlineGeomAlg n)
    {t₀ : BinaryTree (Fin n)} (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ)
    {m : ℕ} (hnm : n ≤ m) (S : Fin m → Fin n) :
    A.cost S ≤ (onlineBSTOfGeom A).cost t₀ S ∧
    (onlineBSTOfGeom A).cost t₀ S ≤ 4849 * A.cost S := by
  obtain ⟨hLow, hUp⟩ := onlineBSTOfGeom_cost_bounds A ht₀ he S
  have hlen : m ≤ A.cost S := A.length_le_cost S
  exact ⟨hLow, by omega⟩

/-- **Lemma 1 (`lem:bsttogeometry`, permutation sequences)**: for every permutation search sequence
`S : Equiv.Perm (Fin n)` and every valid initial BST `t₀`, `onlineBSTOfGeom A` achieves
`A.cost S ≤ (onlineBSTOfGeom A).cost t₀ S ≤ 4849 * A.cost S`. -/
public theorem onlineBSTOfGeom_cost_equiv_perm (A : OnlineGeomAlg n)
    {t₀ : BinaryTree (Fin n)} (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ)
    (S : Equiv.Perm (Fin n)) :
    A.cost (fun i => S i) ≤ (onlineBSTOfGeom A).cost t₀ (fun i => S i) ∧
    (onlineBSTOfGeom A).cost t₀ (fun i => S i) ≤ 4849 * A.cost (fun i => S i) :=
  onlineBSTOfGeom_cost_equiv_of_le A ht₀ he le_rfl (fun i => S i)

end OnlineGeomToBST

section GreedyInstantiation

/-- Chronological fold executing `Greedy` on any prefix list `hist : List (Fin n)`. -/
@[expose]
public def greedyRunList {n : ℕ} (hist : List (Fin n)) : Finset (GridPoint (Fin n)) :=
  (List.range hist.length).foldl
    (fun P i =>
      if h : i < hist.length then
        greedyStep P hist[i] ((i : ℤ) + 1)
      else P)
    emptyInit

private theorem greedyRunList_eq_greedyStateAux {n m : ℕ} (S : Fin m → Fin n)
    (k : ℕ) (hk : k ≤ m) :
    greedyRunList ((List.ofFn S).take k) = greedyStateAux emptyInit S k hk := by
  induction k with
  | zero =>
    simp [greedyRunList, greedyStateAux_zero]
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    have htake : (List.ofFn S).take (k + 1) = (List.ofFn S).take k ++ [S ⟨k, hk_lt⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn]; simp [hk_lt]
    have hlen : ((List.ofFn S).take k).length = k := by simp [hk']
    have hfold_congr : ∀ (L : List ℕ) (f₁ f₂ : Finset (GridPoint (Fin n)) → ℕ →
        Finset (GridPoint (Fin n))) (init : Finset (GridPoint (Fin n))),
        (∀ a ∈ L, ∀ acc, f₁ acc a = f₂ acc a) → L.foldl f₁ init = L.foldl f₂ init := by
      intro L f₁ f₂ init h
      induction L generalizing init with
      | nil => rfl
      | cons a as ihL =>
        simp only [List.foldl_cons, h a List.mem_cons_self]
        exact ihL _ (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [htake, greedyStateAux_succ]
    simp only [greedyRunList, List.length_append, List.length_singleton, hlen, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpref :
        (List.range k).foldl
          (fun P i =>
            if h : i < k + 1 then
              greedyStep P
                (((List.ofFn S).take k ++ [S ⟨k, hk_lt⟩])[i]'(by
                  rw [List.length_append, List.length_singleton, hlen]; omega))
                ((i : ℤ) + 1)
            else P) emptyInit =
        (List.range k).foldl
          (fun P i =>
            if h : i < k then
              greedyStep P (((List.ofFn S).take k)[i]'(lt_of_lt_of_eq h hlen.symm)) ((i : ℤ) + 1)
            else P) emptyInit := by
      apply hfold_congr
      intro i hi acc
      have hi_lt : i < k := List.mem_range.mp hi
      have hi_lt' : i < k + 1 := Nat.lt_succ_of_lt hi_lt
      have hget_eq :
          (((List.ofFn S).take k ++ [S ⟨k, hk_lt⟩])[i]'(by
            rw [List.length_append, List.length_singleton, hlen]; omega)) =
          ((List.ofFn S).take k)[i]'(lt_of_lt_of_eq hi_lt hlen.symm) :=
        List.getElem_append_left (lt_of_lt_of_eq hi_lt hlen.symm)
      simp only [hi_lt, hi_lt', ↓reduceDIte, hget_eq]
    have hih :
        (List.range k).foldl
          (fun P i =>
            if h : i < k then
              greedyStep P (((List.ofFn S).take k)[i]'(lt_of_lt_of_eq h hlen.symm)) ((i : ℤ) + 1)
            else P) emptyInit =
        greedyStateAux emptyInit S k hk' := by
      simpa only [greedyRunList, hlen] using ih hk'
    rw [hpref, hih]
    have hlt : k < k + 1 := Nat.lt_succ_self k
    have hget : (((List.ofFn S).take k ++ [S ⟨k, hk_lt⟩])[k]'(by
        rw [List.length_append, List.length_singleton, hlen]; omega)) = S ⟨k, hk_lt⟩ := by
      simp [hlen]
    simp only [hlt, ↓reduceDIte, hget]

private theorem greedyStateAux_eq_biUnion_rows {n m : ℕ} (S : Fin m → Fin n)
    (k : ℕ) (hk : k ≤ m) :
    greedyStateAux emptyInit S k hk =
      Finset.univ.biUnion fun i : Fin k =>
        (insert (S ⟨i.val, by omega⟩)
          (greedyTouchedAt emptyInit S ⟨i.val, by omega⟩)).image fun x =>
          (⟨x, (i.val : ℤ) + 1⟩ : GridPoint (Fin n)) := by
  induction k with
  | zero =>
    simp [greedyStateAux_zero, emptyInit_eq_empty]
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    ext p
    rw [mem_greedyStateAux_succ_iff, ih hk']
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨i, x, hx, rfl⟩ | ⟨ht, hk_mem⟩)
      · exact ⟨Fin.last k, S ⟨k, hk_lt⟩, Or.inl rfl, rfl⟩
      · exact ⟨i.castSucc, x, hx, rfl⟩
      · exact ⟨Fin.last k, p.key, Or.inr hk_mem, GridPoint.ext rfl ht.symm⟩
    · rintro ⟨i, x, hx, rfl⟩
      by_cases hik : i.val = k
      · have hfin : (⟨i.val, by omega⟩ : Fin m) = ⟨k, hk_lt⟩ := Fin.ext hik
        rcases hx with rfl | hx
        · exact Or.inl (GridPoint.ext (by rw [hfin]) (by simp [hik]))
        · exact Or.inr (Or.inr ⟨by simp [hik], hfin ▸ hx⟩)
      · exact Or.inr (Or.inl ⟨⟨i.val, by omega⟩, x, hx, rfl⟩)

private theorem greedyTouchKeys_runList_eq {n m : ℕ} (S : Fin m → Fin n) (i : Fin m) :
    greedyTouchKeys (greedyRunList ((List.ofFn S).take i.val)) (S i)
      ((((List.ofFn S).take i.val).length : ℤ) + 1) =
    greedyTouchedAt emptyInit S i := by
  have hlen : ((List.ofFn S).take i.val).length = i.val := by simp [Nat.le_of_lt i.isLt]
  ext x
  rw [hlen, greedyRunList_eq_greedyStateAux S i.val (Nat.le_of_lt i.isLt),
    mem_greedyTouchKeys, mem_greedyTouchedAt]

/-- **`Greedy` as an `OnlineGeomAlg n`**: outputs
`insert s (greedyTouchKeys (greedyRunList hist) s ((hist.length : ℤ) + 1))` at each step, starting
from `emptyInit` (equivalently `flatInit Finset.univ`). -/
public def greedyOnlineGeomAlg (n : ℕ) : OnlineGeomAlg n where
  row := fun hist s =>
    insert s (greedyTouchKeys (greedyRunList hist) s ((hist.length : ℤ) + 1))
  mem_row := fun _ s => Finset.mem_insert_self s _
  arborallySatisfied := by
    intro m S
    have heq :
        (Finset.univ.biUnion fun i : Fin m =>
          (insert (S i)
            (greedyTouchKeys (greedyRunList ((List.ofFn S).take i.val)) (S i)
              ((((List.ofFn S).take i.val).length : ℤ) + 1))).image
            fun x => (⟨x, (i.val : ℤ) + 1⟩ : GridPoint (Fin n))) =
        greedyPoints emptyInit S := by
      rw [greedyPoints_eq_stateAux, greedyStateAux_eq_biUnion_rows S m le_rfl]
      congr 1; funext i
      simp only [Fin.eta]
      rw [greedyTouchKeys_runList_eq S i]
    rw [heq]
    exact isArborallySatisfied_greedyPoints
      (fun _ hp => absurd hp (notMem_emptyInit _)) isArborallySatisfied_emptyInit S

/-- The cost of `greedyOnlineGeomAlg n` on any sequence `S` equals `greedyCost emptyInit S` and
`greedyCost (flatInit Finset.univ) S`. -/
public theorem greedyOnlineGeomAlg_cost_eq_greedyCost {n m : ℕ} (S : Fin m → Fin n) :
    (greedyOnlineGeomAlg n).cost S = greedyCost emptyInit S ∧
    (greedyOnlineGeomAlg n).cost S = greedyCost (flatInit Finset.univ) S := by
  have h1 : (greedyOnlineGeomAlg n).cost S = greedyCost emptyInit S := by
    rw [OnlineGeomAlg.cost_eq_sum, greedyCost_eq_add_sum]
    have hcard : ∀ i : Fin m,
        ((greedyOnlineGeomAlg n).row ((List.ofFn S).take i.val) (S i)).card =
          (greedyTouchedAt emptyInit S i).card + 1 := by
      intro i
      simp only [greedyOnlineGeomAlg]
      rw [greedyTouchKeys_runList_eq S i,
        Finset.card_insert_of_notMem (self_notMem_greedyTouchedAt emptyInit S i)]
    calc
      ∑ i : Fin m, ((greedyOnlineGeomAlg n).row ((List.ofFn S).take i.val) (S i)).card
          = ∑ i : Fin m, ((greedyTouchedAt emptyInit S i).card + 1) :=
            Finset.sum_congr rfl fun i _ => hcard i
      _ = (∑ i : Fin m, (greedyTouchedAt emptyInit S i).card) + ∑ _i : Fin m, 1 :=
            Finset.sum_add_distrib
      _ = m + ∑ i : Fin m, (greedyTouchedAt emptyInit S i).card := by
            simp [Nat.add_comm]
  exact ⟨h1, h1.trans (greedyCost_flatInit_eq_emptyInit Finset.univ S
    (fun _ => Finset.mem_univ _)).symm⟩

/-- Online BST algorithm simulating `Greedy` via `onlineBSTOfGeom`. -/
public noncomputable def greedyOnlineBST (n : ℕ) : OnlineBSTAlg n :=
  onlineBSTOfGeom (greedyOnlineGeomAlg n)

/-- Applying Lemma 1 (`lem:bsttogeometry`) to `Greedy` on any permutation sequence `S` and any
valid initial BST `t₀` gives exact constant-factor equivalence with
`greedyCost (flatInit Finset.univ)`. -/
public theorem greedyOnlineBST_cost_equiv_perm {n : ℕ}
    {t₀ : BinaryTree (Fin n)} (ht₀ : Ordered t₀) (he : elements t₀ = Finset.univ)
    (S : Equiv.Perm (Fin n)) :
    greedyCost (flatInit Finset.univ) (fun i => S i) ≤
      (greedyOnlineBST n).cost t₀ (fun i => S i) ∧
    (greedyOnlineBST n).cost t₀ (fun i => S i) ≤
      4849 * greedyCost (flatInit Finset.univ) (fun i => S i) := by
  have h := onlineBSTOfGeom_cost_equiv_perm (greedyOnlineGeomAlg n) ht₀ he S
  rw [(greedyOnlineGeomAlg_cost_eq_greedyCost (fun i => S i)).2] at h
  exact h

end GreedyInstantiation

end Papers.arxiv_2407_03666
