module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.Gluability
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Leaf`, `Lonely`, `PPA^{dt}`, and the Separation `PPA^{dt} ⊈ PAP^{dt}`

This module formalizes the `PPA^{dt}` half of Section 6.1 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604, `main.tex:1470–1517`):

## Main definitions

* `leafRel`, `leafFamily`, `PPAdt`: the `Leaf_N` total search problem (`main.tex:1473`) and the
  query complexity class `PPA^{dt}`.
* `lonelyRel`, `lonelyFamily`: the canonical odd-matching problem `Lonely_{2m+1}` in `PPA^{dt}`.
* `lonelyPseudoExpectation`: exact degree-`D`, `0`-nonwitnessing odd-matching pseudoexpectation
  on `Lonely_{2m+1}` for `D + 2 ≤ m`.

## Main results

* `isTotal_leafRel`, `isTotal_lonelyRel`: totality of `Leaf_N` and `Lonely_{2m+1}`.
* `lonelyFamily_mem_PPAdt`: `Lonely ∈ PPA^{dt}` via a depth-`O(log n)` 2-copy reduction to `Leaf`.
* `lonelyFamily_not_mem_PPADSdt`, `leafFamily_not_mem_PPADSdt`: `Lonely ∉ PPADS^{dt}` and
  `Leaf ∉ PPADS^{dt}` (Beame et al. 1995), proved unconditionally via `lonelyPseudoExpectation`.
* `isGluable_lonelyRel`, `isPolyLogGluable_lonelyFamily`: `Lonely` is
  `(poly(log n), poly(log n))`-gluable via closed-matching completion.
* `leafOneHopComplete_not_gluable`: explicit disproof of the 1-hop completion construction for
  `Leaf_N` at `main.tex:1494` (for every `N ≥ 5`, two individually non-witnessing 1-hop completions
  merge consistently to witness a proper leaf).
* `lonelyFamily_not_mem_PAPdt`, `leafFamily_not_mem_PAPdt`, `not_PPAdt_subset_PAPdt`:
  **Corollary (`main.tex:1515`)**, `PPA^{dt} ⊈ PAP^{dt}`.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

/-! ### `Leaf_N` and `PPA^{dt}` (`main.tex:1473–1483`) -/

/-- Decode the first neighbor pointer of node `u : Fin N` in a `Leaf_N` instance. -/
@[expose] def decodeLeafPtr0 {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Fin N :=
  decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b)))

theorem decodeLeafPtr0_apply {N : ℕ} (hN : 0 < N) (x : Fin (N * (2 * bitWidth N)) → Bool)
    (u : Fin N) : decodeLeafPtr0 hN x u =
      decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((0 : Fin 2), b))) := rfl
/-- Decode the second neighbor pointer of node `u : Fin N` in a `Leaf_N` instance. -/
@[expose] def decodeLeafPtr1 {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Fin N :=
  decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b)))
theorem decodeLeafPtr1_apply {N : ℕ} (hN : 0 < N) (x : Fin (N * (2 * bitWidth N)) → Bool)
    (u : Fin N) : decodeLeafPtr1 hN x u =
      decodeFin N hN fun b => x (finProdFinEquiv (u, finProdFinEquiv ((1 : Fin 2), b))) := rfl
/-- Declared neighborhood `N(u) ⊆ Fin N \ {u}` of size `≤ 2` for node `u` in `Leaf_N`. -/
@[expose] def leafNbrs {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Finset (Fin N) :=
  ({decodeLeafPtr0 hN x u, decodeLeafPtr1 hN x u} : Finset (Fin N)).erase u
theorem leafNbrs_eq_erase {N : ℕ} (hN : 0 < N) (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) :
    leafNbrs hN x u = ({decodeLeafPtr0 hN x u, decodeLeafPtr1 hN x u} : Finset (Fin N)).erase u :=
  rfl
/-- Undirected edge `u ~ v` in `Leaf_N`: distinct nodes in each other's declared neighborhoods. -/
@[expose] def leafAdj {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u v : Fin N) : Prop :=
  u ≠ v ∧ v ∈ leafNbrs hN x u ∧ u ∈ leafNbrs hN x v
theorem leafAdj_iff {N : ℕ} (hN : 0 < N) (x : Fin (N * (2 * bitWidth N)) → Bool) (u v : Fin N) :
    leafAdj hN x u v ↔ u ≠ v ∧ v ∈ leafNbrs hN x u ∧ u ∈ leafNbrs hN x v := Iff.rfl
/-- Degree of node `u` in the undirected graph defined by `Leaf_N`. -/
@[expose] noncomputable def leafDeg {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : ℕ := by
  classical exact (Finset.univ.filter fun v => leafAdj hN x u v).card
theorem leafDeg_eq_card {N : ℕ} (hN : 0 < N) (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) :
    leafDeg hN x u = by classical exact (Finset.univ.filter fun v => leafAdj hN x u v).card := rfl
/-- Node `u` is a leaf in `Leaf_N` if its undirected degree equals `1`. -/
@[expose] def leafIsLeaf {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) : Prop := leafDeg hN x u = 1
theorem leafIsLeaf_iff {N : ℕ} (hN : 0 < N) (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) :
    leafIsLeaf hN x u ↔ leafDeg hN x u = 1 := Iff.rfl

/-- The `Leaf_N` query total search problem (`main.tex:1473`): output `0` if `0` is not a leaf,
or any proper leaf `u ≠ 0`. -/
@[expose] def leafRel (N : ℕ) (hN : 0 < N) :
    QueryRel (Fin (N * (2 * bitWidth N))) (Fin N) :=
  fun x u => (u = ⟨0, hN⟩ ∧ ¬ leafIsLeaf hN x ⟨0, hN⟩) ∨ (u ≠ ⟨0, hN⟩ ∧ leafIsLeaf hN x u)

theorem leafDeg_le_two {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) (u : Fin N) :
    leafDeg hN x u ≤ 2 := by
  classical
  unfold leafDeg
  have hsub : (Finset.univ.filter fun v => leafAdj hN x u v) ⊆ leafNbrs hN x u :=
    fun v hv => (Finset.mem_filter.mp hv).2.2.1
  calc (Finset.univ.filter fun v => leafAdj hN x u v).card
      ≤ (leafNbrs hN x u).card := Finset.card_le_card hsub
    _ ≤ ({decodeLeafPtr0 hN x u, decodeLeafPtr1 hN x u} : Finset (Fin N)).card :=
        Finset.card_erase_le
    _ ≤ 2 := Finset.card_le_two

theorem even_sum_leafDeg {N : ℕ} (hN : 0 < N)
    (x : Fin (N * (2 * bitWidth N)) → Bool) :
    Even (∑ u : Fin N, leafDeg hN x u) := by
  classical
  let E := Finset.univ.filter fun p : Fin N × Fin N => leafAdj hN x p.1 p.2
  let Elt := E.filter fun p => p.1 < p.2
  let Egt := E.filter fun p => p.2 < p.1
  have hsum_eq : ∑ u : Fin N, leafDeg hN x u = E.card := by
    simp only [leafDeg, E, Finset.card_filter, Fintype.sum_prod_type]
  have hdisj : Disjoint Elt Egt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : E = Elt ∪ Egt := by
    ext p
    simp only [Elt, Egt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hcard_eq : Elt.card = Egt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpE, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hne, h1, h2⟩ := (Finset.mem_filter.mp hpE).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, h2, h1⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hpE, hgt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hne, h1, h2⟩ := (Finset.mem_filter.mp hpE).2
      refine ⟨(p.2, p.1), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, h2, h1⟩, hgt⟩, Prod.ext rfl rfl⟩
  rw [hsum_eq, hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨Egt.card, rfl⟩

/-- Totality of `Leaf_N` for every `N ≥ 1` (by the handshaking lemma). -/
theorem isTotal_leafRel {N : ℕ} (hN : 0 < N) : IsTotal (leafRel N hN) := by
  classical
  intro x
  by_cases h0 : leafIsLeaf hN x ⟨0, hN⟩
  · by_contra hno
    push Not at hno
    have hno_other : ∀ u : Fin N, u ≠ ⟨0, hN⟩ → leafDeg hN x u ≠ 1 :=
      fun u hu h => hno u (Or.inr ⟨hu, h⟩)
    have hsum_even := even_sum_leafDeg hN x
    have hsplit : ∑ u : Fin N, leafDeg hN x u =
        1 + ∑ u ∈ Finset.univ.erase ⟨0, hN⟩, leafDeg hN x u := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hN⟩), h0]
    have hrest_even : Even (∑ u ∈ Finset.univ.erase ⟨0, hN⟩, leafDeg hN x u) := by
      have hall : ∀ u ∈ Finset.univ.erase ⟨0, hN⟩, Even (leafDeg hN x u) := by
        intro u hu
        have hne := (Finset.mem_erase.mp hu).1
        have hle := leafDeg_le_two hN x u
        have hne1 := hno_other u hne
        have hcases : leafDeg hN x u = 0 ∨ leafDeg hN x u = 2 := by omega
        rcases hcases with h | h <;> rw [h]
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      have hsum_even_set : ∀ s : Finset (Fin N), (∀ u ∈ s, Even (leafDeg hN x u)) →
          Even (∑ u ∈ s, leafDeg hN x u) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨0, rfl⟩
        | insert a s has ih =>
          intro hs
          rw [Finset.sum_insert has]
          exact (hs a (Finset.mem_insert_self a s)).add
            (ih fun u hu => hs u (Finset.mem_insert_of_mem hu))
      exact hsum_even_set _ hall
    obtain ⟨k, hk⟩ := hsum_even
    obtain ⟨m, hm⟩ := hrest_even
    omega
  · exact ⟨⟨0, hN⟩, Or.inl ⟨rfl, h0⟩⟩

/-- The `Leaf` query total search family on `2 ^ n` vertices. -/
@[expose] def leafFamily : SearchFamily where
  inputLen n := 2 ^ n * (2 * bitWidth (2 ^ n))
  Out n := Fin (2 ^ n)
  rel n := leafRel (2 ^ n) (Nat.two_pow_pos n)
  total n := isTotal_leafRel (Nat.two_pow_pos n)

/-- Complexity class `PPA^{dt}`: query total search problems `poly(log n)`-reducible to `Leaf`. -/
@[expose] def PPAdt : Set SearchFamily :=
  { R | PolyLogRed R leafFamily }

/-! ### `Lonely_{2m+1}` and Reduction to `Leaf` (`Lonely ∈ PPA^{dt}`) -/

/-- Decode the partner pointer `f(u)` of node `u : Fin M` in `Lonely_M`. -/
@[expose] def decodeLonelyPtr {M : ℕ} (hM : 0 < M)
    (x : Fin (M * bitWidth M) → Bool) (u : Fin M) : Fin M :=
  decodeFin M hM fun b => x (finProdFinEquiv (u, b))

theorem decodeLonelyPtr_apply {M : ℕ} (hM : 0 < M)
    (x : Fin (M * bitWidth M) → Bool) (u : Fin M) :
    decodeLonelyPtr hM x u = decodeFin M hM fun b => x (finProdFinEquiv (u, b)) := rfl

/-- Node `u` is properly matched in `Lonely_M`: `f(u) ≠ u` and `f(f(u)) = u`. -/
@[expose] def lonelyMatched {M : ℕ} (hM : 0 < M)
    (x : Fin (M * bitWidth M) → Bool) (u : Fin M) : Prop :=
  decodeLonelyPtr hM x u ≠ u ∧ decodeLonelyPtr hM x (decodeLonelyPtr hM x u) = u

theorem lonelyMatched_iff {M : ℕ} (hM : 0 < M) (x : Fin (M * bitWidth M) → Bool) (u : Fin M) :
    lonelyMatched hM x u ↔
      decodeLonelyPtr hM x u ≠ u ∧ decodeLonelyPtr hM x (decodeLonelyPtr hM x u) = u := Iff.rfl

/-- The `Lonely_M` query search problem: find a node `u` that is not properly matched. -/
@[expose] def lonelyRel (M : ℕ) (hM : 0 < M) :
    QueryRel (Fin (M * bitWidth M)) (Fin M) :=
  fun x u => ¬ lonelyMatched hM x u

/-- Totality of `Lonely_{2m+1}` for every `m : ℕ` (parity of an odd set). -/
theorem isTotal_lonelyRel (m : ℕ) : IsTotal (lonelyRel (2 * m + 1) (by omega)) := by
  classical
  intro x
  by_contra hno
  push Not at hno
  have hall : ∀ u : Fin (2 * m + 1), lonelyMatched (by omega) x u := fun u =>
    not_not.mp (hno u)
  let Slt := Finset.univ.filter fun u : Fin (2 * m + 1) => u < decodeLonelyPtr (by omega) x u
  let Sgt := Finset.univ.filter fun u : Fin (2 * m + 1) => decodeLonelyPtr (by omega) x u < u
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : Finset.univ = Slt ∪ Sgt := by
    ext u
    simp only [Slt, Sgt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_or_gt_of_ne (hall u).1.symm with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcard : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun u _ => decodeLonelyPtr (by omega) x u) ?_ ?_ ?_
    · intro u hu
      have hlt := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(hall u).2]; exact hlt
    · intro u₁ _ u₂ _ h
      have h1 := (hall u₁).2; have h2 := (hall u₂).2
      rw [h] at h1; exact h1.symm.trans h2
    · intro v hv
      have hgt := (Finset.mem_filter.mp hv).2
      refine ⟨decodeLonelyPtr (by omega) x v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (hall v).2⟩
      rw [(hall v).2]; exact hgt
  have htot : (Finset.univ : Finset (Fin (2 * m + 1))).card = 2 * m + 1 := Fintype.card_fin _
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard] at htot
  omega

/-- The `Lonely` query total search family on `2 * 2 ^ n + 1` vertices. -/
@[expose] def lonelyFamily : SearchFamily where
  inputLen n := (2 * 2 ^ n + 1) * bitWidth (2 * 2 ^ n + 1)
  Out n := Fin (2 * 2 ^ n + 1)
  rel n := lonelyRel (2 * 2 ^ n + 1) (by omega)
  total n := isTotal_lonelyRel (2 ^ n)

theorem lonelyFamily_inputLen (n : ℕ) :
    lonelyFamily.inputLen n = (2 * 2 ^ n + 1) * bitWidth (2 * 2 ^ n + 1) := rfl

/-- Static involution pairing nonzero vertices `1..2m` in pairs `{1,2}, {3,4}, ..., {2m-1, 2m}`. -/
private def staticMate (m : ℕ) (u : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h0 : u.val = 0 then u
  else if hodd : u.val % 2 = 1 then ⟨u.val + 1, by omega⟩
  else ⟨u.val - 1, by omega⟩

private theorem staticMate_ne {m : ℕ} {u : Fin (2 * m + 1)} (hu : u.val ≠ 0) :
    staticMate m u ≠ u := by
  unfold staticMate
  split_ifs with h0 hodd
  · exact absurd h0 hu
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem staticMate_invol {m : ℕ} (u : Fin (2 * m + 1)) :
    staticMate m (staticMate m u) = u := by
  ext
  by_cases h0 : u.val = 0
  · simp [staticMate, h0]
  · by_cases hodd : u.val % 2 = 1
    · simp only [staticMate, h0, hodd, ↓reduceDIte]
      have h1 : u.val + 1 ≠ 0 := by omega
      have h2 : (u.val + 1) % 2 ≠ 1 := by omega
      simp only [h1, h2, ↓reduceDIte]; omega
    · simp only [staticMate, h0, hodd, ↓reduceDIte]
      have h1 : u.val - 1 ≠ 0 := by omega
      have h2 : (u.val - 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceDIte]; omega

private theorem staticMate_val_ne_zero {m : ℕ} {u : Fin (2 * m + 1)} (hu : u.val ≠ 0) :
    (staticMate m u).val ≠ 0 := by
  unfold staticMate
  split_ifs <;> simp <;> omega

/-- 2-copy decision-tree reduction from `Lonely_{2m+1}` to `Leaf_{2^k}` (`2*(2m+1) ≤ 2^k`)
of depth `bitWidth (2*m + 1)`. -/
theorem lonely_reduces_to_leaf (m : ℕ) :
    let M := 2 * m + 1
    let k := Nat.clog 2 (2 * M)
    ∃ red : DTReduction (lonelyRel M (by omega)) (leafRel (2 ^ k) (Nat.two_pow_pos k)),
      red.IsDepthBounded (bitWidth M) := by
  intro M k
  have hM : 0 < M := by omega
  have hN : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2M_le : 2 * M ≤ 2 ^ k := Nat.le_pow_clog (by omega) (2 * M)
  let copy0 (u : Fin M) : Fin (2 ^ k) := ⟨u.val, by omega⟩
  let copy1 (u : Fin M) : Fin (2 ^ k) := ⟨u.val + M, by omega⟩
  let ptrOf (v : Fin (2 ^ k)) (side : Fin 2) (x : Fin (M * bitWidth M) → Bool) : Fin (2 ^ k) :=
    if hv0 : v.val < M then
      let u : Fin M := ⟨v.val, hv0⟩
      if u.val = 0 then copy0 (decodeLonelyPtr hM x u)
      else if side.val = 0 then copy1 u
      else copy0 (decodeLonelyPtr hM x u)
    else if hv1 : v.val < 2 * M then
      let u : Fin M := ⟨v.val - M, by omega⟩
      if u.val = 0 then v
      else if side.val = 0 then copy0 u
      else copy1 (staticMate m u)
    else v
  let red : DTReduction (lonelyRel M hM) (leafRel (2 ^ k) hN) :=
    { f := fun idx =>
        let p1 := finProdFinEquiv.symm idx
        let v := p1.1
        let p2 := finProdFinEquiv.symm p1.2
        let side := p2.1
        let bit := p2.2
        if hv0 : v.val < M then
          let u : Fin M := ⟨v.val, hv0⟩
          dtQueryList (fun vals => encodeFin (ptrOf v side vals) bit)
            ((List.finRange (bitWidth M)).map fun b => finProdFinEquiv (u, b))
            (fun _ => false)
        else
          .leaf (encodeFin (ptrOf v side (fun _ => false)) bit)
      g := fun v =>
        if hv0 : v.val < M then .leaf ⟨v.val, hv0⟩ else .leaf ⟨0, hM⟩
      correct := fun x v hv => by
        let y : Fin (2 ^ k * (2 * bitWidth (2 ^ k))) → Bool := fun idx =>
          (let p1 := finProdFinEquiv.symm idx
           let v' := p1.1
           let p2 := finProdFinEquiv.symm p1.2
           let side := p2.1
           let bit := p2.2
           if hv0 : v'.val < M then
             let u : Fin M := ⟨v'.val, hv0⟩
             dtQueryList (fun vals => encodeFin (ptrOf v' side vals) bit)
               ((List.finRange (bitWidth M)).map fun b => finProdFinEquiv (u, b))
               (fun _ => false)
           else
             .leaf (encodeFin (ptrOf v' side (fun _ => false)) bit)).eval x
        have hptr_eq : ∀ (w : Fin (2 ^ k)) (side : Fin 2),
            (if side.val = 0 then decodeLeafPtr0 hN y w else decodeLeafPtr1 hN y w) =
              ptrOf w side x := by
          intro w side
          have hside_bits : ∀ b : Fin (bitWidth (2 ^ k)),
              y (finProdFinEquiv (w, finProdFinEquiv (side, b))) =
                encodeFin (ptrOf w side x) b := by
            intro b
            simp only [y, Equiv.symm_apply_apply]
            by_cases hw0 : w.val < M
            · simp only [hw0, ↓reduceDIte, eval_dtQueryList]
              congr 1
              dsimp only [ptrOf]
              simp only [hw0, ↓reduceDIte]
              have hdec : decodeLonelyPtr hM
                  (fun j => if j ∈ (List.finRange (bitWidth M)).map
                    (fun b' => finProdFinEquiv (⟨w.val, hw0⟩, b')) then x j else false)
                  ⟨w.val, hw0⟩ = decodeLonelyPtr hM x ⟨w.val, hw0⟩ := by
                unfold decodeLonelyPtr
                congr 1; funext b'
                have hmem : finProdFinEquiv (⟨w.val, hw0⟩, b') ∈
                    (List.finRange (bitWidth M)).map
                      (fun b'' => finProdFinEquiv (⟨w.val, hw0⟩, b'')) :=
                  List.mem_map.mpr ⟨b', List.mem_finRange b', rfl⟩
                simp [hmem]
              rw [hdec]
            · simp only [hw0, ↓reduceDIte, DecisionTree.eval_leaf]
              congr 1; dsimp only [ptrOf]; simp only [hw0, ↓reduceDIte]
          by_cases hs : side.val = 0
          · have hs0 : side = (0 : Fin 2) := Fin.ext hs
            subst hs0
            simp only [hs, ↓reduceIte, decodeLeafPtr0]
            have hb : (fun b => y (finProdFinEquiv (w, finProdFinEquiv ((0 : Fin 2), b)))) =
                encodeFin (ptrOf w 0 x) := funext hside_bits
            rw [hb, decodeFin_encodeFin hN]
          · have hs1 : side = (1 : Fin 2) := Fin.ext (by omega)
            subst hs1
            simp only [Fin.val_one, one_ne_zero, ↓reduceIte, decodeLeafPtr1]
            have hb : (fun b => y (finProdFinEquiv (w, finProdFinEquiv ((1 : Fin 2), b)))) =
                encodeFin (ptrOf w 1 x) := funext hside_bits
            rw [hb, decodeFin_encodeFin hN]
        have hp0 : ∀ w, decodeLeafPtr0 hN y w = ptrOf w 0 x := fun w => by
          simpa using hptr_eq w 0
        have hp1 : ∀ w, decodeLeafPtr1 hN y w = ptrOf w 1 x := fun w => by
          simpa using hptr_eq w 1
        have hptr_c0_0 : ∀ (u : Fin M) (s : Fin 2), u.val = 0 →
            ptrOf (copy0 u) s x = copy0 (decodeLonelyPtr hM x u) := by
          intro u s hu0
          have hu_eq : u = ⟨0, hM⟩ := Fin.ext hu0
          subst hu_eq
          dsimp only [ptrOf, copy0]
          simp [hM]
        have hptr_c0_pos0 : ∀ u : Fin M, u.val ≠ 0 → ptrOf (copy0 u) 0 x = copy1 u := by
          intro u hu
          dsimp only [ptrOf, copy0]
          simp only [u.isLt, ↓reduceDIte, hu, ↓reduceIte, Fin.val_zero, Fin.eta]
        have hptr_c0_pos1 : ∀ u : Fin M, u.val ≠ 0 →
            ptrOf (copy0 u) 1 x = copy0 (decodeLonelyPtr hM x u) := by
          intro u hu
          dsimp only [ptrOf, copy0]
          simp only [u.isLt, ↓reduceDIte, hu, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.eta]
        have hptr_c1_pos0 : ∀ u : Fin M, u.val ≠ 0 → ptrOf (copy1 u) 0 x = copy0 u := by
          intro u hu
          dsimp only [ptrOf, copy1]
          have h1 : ¬ u.val + M < M := by omega
          have h2 : u.val + M < 2 * M := by omega
          simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel, hu, ↓reduceIte, Fin.val_zero, Fin.eta]
        have hptr_c1_pos1 : ∀ u : Fin M, u.val ≠ 0 →
            ptrOf (copy1 u) 1 x = copy1 (staticMate m u) := by
          intro u hu
          dsimp only [ptrOf, copy1]
          have h1 : ¬ u.val + M < M := by omega
          have h2 : u.val + M < 2 * M := by omega
          simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel, hu, ↓reduceIte, Fin.val_one,
            one_ne_zero, Fin.eta]
        -- Helper: characterize adjacency on `copy0`, `copy1`, and dummy vertices!
        have hdummy_deg : ∀ w : Fin (2 ^ k), 2 * M ≤ w.val → leafDeg hN y w = 0 := by
          intro w hw
          classical
          unfold leafDeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _ hadj
          have hz := hadj.2.1
          simp only [leafNbrs, hp0, hp1, ptrOf, show ¬ w.val < M by omega,
            show ¬ w.val < 2 * M by omega, ↓reduceDIte, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton] at hz
          omega
        have hcopy1_0_deg : leafDeg hN y (copy1 ⟨0, hM⟩) = 0 := by
          classical
          unfold leafDeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _ hadj
          have hz := hadj.2.1
          have h1 : ¬ (copy1 ⟨0, hM⟩).val < M := by dsimp [copy1]; omega
          have h2 : (copy1 ⟨0, hM⟩).val < 2 * M := by dsimp [copy1]; omega
          have h3 : (copy1 ⟨0, hM⟩).val - M = 0 := by dsimp [copy1]; omega
          simp only [leafNbrs, hp0, hp1, ptrOf, h1, h2, h3, ↓reduceDIte, ↓reduceIte,
            Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz.2 with h | h <;> exact hz.1 h
        have hcopy1_pos_deg : ∀ u : Fin M, u.val ≠ 0 → leafDeg hN y (copy1 u) = 2 := by
          intro u hu
          classical
          unfold leafDeg
          have hset : (Finset.univ.filter fun z => leafAdj hN y (copy1 u) z) =
              {copy0 u, copy1 (staticMate m u)} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            have hn_u : leafNbrs hN y (copy1 u) = {copy0 u, copy1 (staticMate m u)} := by
              simp only [leafNbrs, hp0, hp1, hptr_c1_pos0 u hu, hptr_c1_pos1 u hu]
              apply Finset.erase_eq_of_notMem
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h => by have := congrArg Fin.val h; dsimp [copy0, copy1] at this; omega,
                fun h => staticMate_ne hu (Fin.ext (by
                  have := congrArg Fin.val h; dsimp [copy1] at this; omega))⟩
            constructor
            · intro hadj
              have hz := hadj.2.1
              rw [hn_u] at hz
              simpa using hz
            · rintro (rfl | rfl)
              · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [copy0, copy1] at this; omega,
                  by rw [hn_u]; simp, ?_⟩
                simp only [leafNbrs, hp0, hp1, hptr_c0_pos0 u hu, hptr_c0_pos1 u hu,
                  Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by have := congrArg Fin.val h; dsimp [copy0, copy1] at this; omega,
                  Or.inl trivial⟩
              · refine ⟨fun h => staticMate_ne hu (Fin.ext (by
                  have := congrArg Fin.val h; dsimp [copy1] at this; omega)).symm,
                  by rw [hn_u]; simp, ?_⟩
                have hw0 : (staticMate m u).val ≠ 0 := staticMate_val_ne_zero hu
                simp only [leafNbrs, hp0, hp1, hptr_c1_pos0 (staticMate m u) hw0,
                  hptr_c1_pos1 (staticMate m u) hw0, Finset.mem_erase, Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨fun h => staticMate_ne hu (Fin.ext (by
                  have := congrArg Fin.val h; dsimp [copy1] at this; omega)).symm,
                  Or.inr (congrArg copy1 (staticMate_invol u).symm)⟩
          rw [hset, Finset.card_pair]
          intro h; have := congrArg Fin.val h; dsimp [copy0, copy1] at this; omega
        -- Check `v` is in `copy0`!
        have hv_lt_M : v.val < M := by
          rcases hv with ⟨rfl, _⟩ | ⟨_, hleaf⟩
          · exact hM
          · by_contra hge
            by_cases hlt2 : v.val < 2 * M
            · let u : Fin M := ⟨v.val - M, by omega⟩
              have hv_eq : v = copy1 u := Fin.ext (by dsimp [copy1, u]; omega)
              rw [hv_eq] at hleaf
              by_cases hu0 : u.val = 0
              · have hu_eq : u = ⟨0, hM⟩ := Fin.ext hu0
                rw [hu_eq] at hleaf; unfold leafIsLeaf at hleaf; rw [hcopy1_0_deg] at hleaf; omega
              · unfold leafIsLeaf at hleaf; rw [hcopy1_pos_deg u hu0] at hleaf; omega
            · unfold leafIsLeaf at hleaf; rw [hdummy_deg v (by omega)] at hleaf; omega
        -- Therefore `g v` evaluates to `u = ⟨v.val, hv_lt_M⟩`!
        let u : Fin M := ⟨v.val, hv_lt_M⟩
        have hg_eval : (if hv0 : v.val < M then DecisionTree.leaf (⟨v.val, hv0⟩ : Fin M)
            else DecisionTree.leaf ⟨0, hM⟩).eval x = u := by
          simp [hv_lt_M, u]
        rw [hg_eval]
        -- Helper: for any `w₁ w₂ : Fin M`, `copy0 w₁ ∈ leafNbrs (copy0 w₂) ↔ w₁ ≠ w₂ ∧ f(w₂) = w₁`!
        have hmem_copy0 : ∀ w₁ w₂ : Fin M,
            copy0 w₁ ∈ leafNbrs hN y (copy0 w₂) ↔ w₁ ≠ w₂ ∧ decodeLonelyPtr hM x w₂ = w₁ := by
          intro w₁ w₂
          by_cases h0 : w₂.val = 0
          · simp only [leafNbrs, hp0, hp1, hptr_c0_0 w₂ 0 h0, hptr_c0_0 w₂ 1 h0,
              Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, or_self]
            constructor
            · rintro ⟨hne, heq⟩
              exact ⟨fun h => hne (by rw [h]),
                Fin.ext (by have := congrArg Fin.val heq; dsimp [copy0] at this; exact this.symm)⟩
            · rintro ⟨hne, heq⟩
              exact ⟨fun h => hne (Fin.ext (by
                have hv := congrArg Fin.val h; dsimp [copy0] at hv; exact hv)),
                by rw [heq]⟩
          · simp only [leafNbrs, hp0, hp1, hptr_c0_pos0 w₂ h0, hptr_c0_pos1 w₂ h0,
              Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            have hne_c1 : copy0 w₁ ≠ copy1 w₂ := fun h => by
              have := congrArg Fin.val h; dsimp [copy0, copy1] at this; omega
            simp only [hne_c1, false_or]
            constructor
            · rintro ⟨hne, heq⟩
              exact ⟨fun h => hne (by rw [h]),
                Fin.ext (by have := congrArg Fin.val heq; dsimp [copy0] at this; exact this.symm)⟩
            · rintro ⟨hne, heq⟩
              exact ⟨fun h => hne (Fin.ext (by
                have hv := congrArg Fin.val h; dsimp [copy0] at hv; exact hv)),
                by rw [heq]⟩
        -- Show `¬ lonelyMatched hM x u`!
        intro hmat
        let f := decodeLonelyPtr hM x
        have hv_c0 : v = copy0 u := Fin.ext rfl
        rw [hv_c0] at hv
        rcases hv with ⟨hu0, hnotleaf⟩ | ⟨hu_ne0, hleaf⟩
        · have hu_eq : u = ⟨0, hM⟩ := Fin.ext (congrArg (Fin.val : Fin (2 ^ k) → ℕ) hu0)
          rw [hu_eq] at hmat
          apply hnotleaf
          unfold leafIsLeaf leafDeg
          classical
          have hset : (Finset.univ.filter fun z => leafAdj hN y (copy0 ⟨0, hM⟩) z) =
              {copy0 (f ⟨0, hM⟩)} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hnbr0 : leafNbrs hN y (copy0 ⟨0, hM⟩) = {copy0 (f ⟨0, hM⟩)} := by
              simp only [leafNbrs, hp0, hp1, hptr_c0_0 ⟨0, hM⟩ 0 rfl, hptr_c0_0 ⟨0, hM⟩ 1 rfl,
                Finset.pair_eq_singleton]
              apply Finset.erase_eq_of_notMem
              simp only [Finset.mem_singleton]
              intro h; exact hmat.1 (Fin.ext (congrArg Fin.val h).symm)
            constructor
            · intro hadj; have := hadj.2.1; rw [hnbr0] at this; simpa using this
            · rintro rfl
              refine ⟨fun h => hmat.1 (Fin.ext (congrArg Fin.val h).symm),
                by rw [hnbr0]; simp, (hmem_copy0 ⟨0, hM⟩ (f ⟨0, hM⟩)).mpr ⟨hmat.1.symm, hmat.2⟩⟩
          rw [hset, Finset.card_singleton]
        · have hu_val_ne : u.val ≠ 0 := fun h => hu_ne0 (Fin.ext h)
          have hdeg2 : leafDeg hN y (copy0 u) = 2 := by
            classical
            unfold leafDeg
            have hset : (Finset.univ.filter fun z => leafAdj hN y (copy0 u) z) =
                {copy1 u, copy0 (f u)} := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              have hnbru : leafNbrs hN y (copy0 u) = {copy1 u, copy0 (f u)} := by
                simp only [leafNbrs, hp0, hp1, hptr_c0_pos0 u hu_val_ne, hptr_c0_pos1 u hu_val_ne]
                apply Finset.erase_eq_of_notMem
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := congrArg Fin.val h; dsimp [copy0, copy1] at this; omega,
                  fun h => hmat.1 (Fin.ext (congrArg Fin.val h).symm)⟩
              constructor
              · intro hadj; have := hadj.2.1; rw [hnbru] at this; simpa using this
              · rintro (rfl | rfl)
                · refine ⟨fun h => by
                    have hv := congrArg Fin.val h; dsimp [copy0, copy1] at hv; omega,
                    by rw [hnbru]; simp, ?_⟩
                  simp only [leafNbrs, hp0, hp1, hptr_c1_pos0 u hu_val_ne,
                    hptr_c1_pos1 u hu_val_ne, Finset.mem_erase, Finset.mem_insert,
                    Finset.mem_singleton]
                  exact ⟨fun h => by
                    have hv := congrArg Fin.val h; dsimp [copy0, copy1] at hv; omega,
                    Or.inl trivial⟩
                · refine ⟨fun h => hmat.1 (Fin.ext (congrArg Fin.val h).symm),
                    by rw [hnbru]; simp, (hmem_copy0 u (f u)).mpr ⟨hmat.1.symm, hmat.2⟩⟩
            rw [hset, Finset.card_pair]
            intro h; have := congrArg Fin.val h; dsimp [copy0, copy1] at this; omega
          unfold leafIsLeaf at hleaf; rw [hdeg2] at hleaf; omega }
  refine ⟨red, fun idx => ?_, fun v => ?_⟩
  · dsimp only [red]
    split_ifs
    · rw [depth_dtQueryList, List.length_map, List.length_finRange]
    · simp
  · dsimp only [red]
    split_ifs <;> simp

/-- `Lonely ∈ PPA^{dt}`: `lonelyFamily` reduces in `poly(log n)` depth to `leafFamily`. -/
theorem lonelyFamily_mem_PPAdt : lonelyFamily ∈ PPAdt := by
  refine ⟨10, 1, fun n => ?_⟩
  set M := 2 * 2 ^ n + 1
  set k := Nat.clog 2 (2 * M)
  set L := logSize (lonelyFamily.inputLen n)
  have hL1 : 1 ≤ L := one_le_logSize _
  have hbw_le : bitWidth M ≤ L := by
    have h1 : M ≤ lonelyFamily.inputLen n := by
      dsimp only [lonelyFamily]
      exact Nat.le_mul_of_pos_right M (one_le_bitWidth M)
    have h2 : Nat.clog 2 M ≤ L := Nat.clog_mono_right 2 (by omega)
    rw [bitWidth_eq_max]; omega
  have hk_le : k ≤ L + 2 := by
    have h1 : 2 * M ≤ 2 ^ (L + 1) := by
      have hM : M + 2 ≤ 2 ^ L := by
        have hle : M ≤ lonelyFamily.inputLen n :=
          Nat.le_mul_of_pos_right M (one_le_bitWidth M)
        exact (by omega : M + 2 ≤ lonelyFamily.inputLen n + 2).trans (Nat.le_pow_clog (by omega) _)
      rw [pow_succ']; omega
    exact ((Nat.clog_mono_right 2 h1).trans (by rw [Nat.clog_pow 2 _ (by omega)])).trans
      (by omega)
  have hlog_leaf : logSize (leafFamily.inputLen k) ≤ 10 * L ^ 1 + 10 := by
    dsimp only [leafFamily]
    have hbwk : bitWidth (2 ^ k) ≤ k + 1 := by rw [bitWidth_two_pow]; omega
    have hpow : 2 ^ k * (2 * bitWidth (2 ^ k)) ≤ 2 ^ (2 * k + 3) := by
      have hk2 : 2 * (k + 1) ≤ 2 ^ (k + 3) := by
        have := Nat.lt_two_pow_self (n := k + 2)
        have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ']
        omega
      calc 2 ^ k * (2 * bitWidth (2 ^ k))
          ≤ 2 ^ k * (2 * (k + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ k * 2 ^ (k + 3) := Nat.mul_le_mul_left _ hk2
        _ = 2 ^ (2 * k + 3) := by rw [← pow_add]; congr 1; omega
    have h1 := (logSize_mono hpow).trans (logSize_two_pow_le _)
    simp only [pow_one]; omega
  obtain ⟨red, hred_d⟩ := lonely_reduces_to_leaf (2 ^ n)
  have hd_le : bitWidth M ≤ 10 * L ^ 1 + 10 := by simp only [pow_one]; omega
  exact ⟨k, hlog_leaf, red,
    fun j => (hred_d.1 j).trans hd_le, fun o => (hred_d.2 o).trans hd_le⟩

/-! ### Exact Odd-Matching `0`-Nonwitnessing Pseudoexpectation on `Lonely_{2m+1}` -/

/-- A partial partner assignment `σ : Fin M → Option (Fin M)` is a valid partial matching if it
has no fixed points, is injective, and is symmetric wherever both endpoints lie in its domain. -/
private def IsValidMatch {M : ℕ} (σ : Fin M → Option (Fin M)) : Prop :=
  (∀ u v, σ u = some v → v ≠ u) ∧
  (∀ u₁ u₂ v, σ u₁ = some v → σ u₂ = some v → u₁ = u₂) ∧
  (∀ u v w, σ u = some v → σ v = some w → w = u)

/-- Number of distinct undirected edges specified by a valid partial matching `σ`:
open edges `{u, v}` (`σ u = some v`, `σ v = none`) plus closed edges `{u, v}` (`u < v`). -/
private noncomputable def matchEdgeCount {M : ℕ} (σ : Fin M → Option (Fin M)) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun u : Fin M => ∃ v, σ u = some v ∧ σ v = none).card +
      (Finset.univ.filter fun u : Fin M => ∃ v, σ u = some v ∧ (σ v).isSome ∧ u < v).card

/-- Endpoints touched by `σ`: vertices in `dom σ` or targeted by some vertex in `dom σ`. -/
private noncomputable def matchEndpoints {M : ℕ} (σ : Fin M → Option (Fin M)) : Finset (Fin M) :=
  by
    classical
    exact Finset.univ.filter fun w : Fin M => (σ w).isSome ∨ ∃ u, σ u = some w

private theorem card_matchEndpoints {M : ℕ} {σ : Fin M → Option (Fin M)} (hσ : IsValidMatch σ) :
    (matchEndpoints σ).card = 2 * matchEdgeCount σ := by
  classical
  let A := Finset.univ.filter fun u : Fin M => ∃ v, σ u = some v ∧ σ v = none
  let B := Finset.univ.filter fun v : Fin M => σ v = none ∧ ∃ u, σ u = some v
  let C := Finset.univ.filter fun u : Fin M => ∃ v, σ u = some v ∧ (σ v).isSome ∧ u < v
  let D := Finset.univ.filter fun u : Fin M => ∃ v, σ u = some v ∧ (σ v).isSome ∧ v < u
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun u hu => (Finset.mem_filter.mp hu).2.choose) ?_ ?_ ?_
    · intro u hu
      have hspec := (Finset.mem_filter.mp hu).2.choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2, u, hspec.1⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (Finset.mem_filter.mp hu₁).2.choose_spec.1
      have h2 := (Finset.mem_filter.mp hu₂).2.choose_spec.1
      rw [heq] at h1; exact hσ.2.1 u₁ u₂ _ h1 h2
    · intro v hv
      obtain ⟨hnone, u, huv⟩ := (Finset.mem_filter.mp hv).2
      have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv, hnone⟩
      refine ⟨u, huA, ?_⟩
      have hspec := (Finset.mem_filter.mp huA).2.choose_spec.1
      exact Option.some.inj (hspec.symm.trans huv)
  have hCD : C.card = D.card := by
    refine Finset.card_bij (fun u hu => (Finset.mem_filter.mp hu).2.choose) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huv, hvS, hlt⟩ := (Finset.mem_filter.mp hu).2.choose_spec
      obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hvS
      have hwu : w = u := hσ.2.2 u _ w huv hvw
      rw [hwu] at hvw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, u, hvw, Option.isSome_iff_exists.mpr ⟨_, huv⟩, hlt⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (Finset.mem_filter.mp hu₁).2.choose_spec.1
      have h2 := (Finset.mem_filter.mp hu₂).2.choose_spec.1
      rw [heq] at h1; exact hσ.2.1 u₁ u₂ _ h1 h2
    · intro v hv
      obtain ⟨u, hvu, huS, hlt⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨w, huw⟩ := Option.isSome_iff_exists.mp huS
      have hwv : w = v := hσ.2.2 v u w hvu huw
      rw [hwv] at huw
      have huC : u ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, v, huw, Option.isSome_iff_exists.mpr ⟨_, hvu⟩, hlt⟩
      refine ⟨u, huC, ?_⟩
      have hspec := (Finset.mem_filter.mp huC).2.choose_spec.1
      exact Option.some.inj (hspec.symm.trans huw)
  have hunion : matchEndpoints σ = ((A ∪ B) ∪ C) ∪ D := by
    ext w
    simp only [matchEndpoints, A, B, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (hS | ⟨u, huw⟩)
      · obtain ⟨v, hwv⟩ := Option.isSome_iff_exists.mp hS
        cases hv : σ v with
        | none => exact Or.inl (Or.inl (Or.inl ⟨v, hwv, hv⟩))
        | some z =>
          have hne : v ≠ w := hσ.1 w v hwv
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨v, hwv, by simp [hv], hlt⟩
          · exact Or.inl (Or.inr ⟨v, hwv, by simp [hv], hgt⟩)
      · cases hw : σ w with
        | none => exact Or.inl (Or.inl (Or.inr ⟨rfl, u, huw⟩))
        | some v =>
          cases hv : σ v with
          | none => exact Or.inl (Or.inl (Or.inl ⟨v, rfl, hv⟩))
          | some z =>
            have hne : v ≠ w := hσ.1 w v hw
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inr ⟨v, rfl, by simp [hv], hlt⟩
            · exact Or.inl (Or.inr ⟨v, rfl, by simp [hv], hgt⟩)
    · rintro (((⟨v, hwv, _⟩ | ⟨_, u, huw⟩) | ⟨v, hwv, _, _⟩) | ⟨v, hwv, _, _⟩)
      · exact Or.inl (by simp [hwv])
      · exact Or.inr ⟨u, huw⟩
      · exact Or.inl (by simp [hwv])
      · exact Or.inl (by simp [hwv])
  have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨v, hwv, _⟩ := (Finset.mem_filter.mp h1).2
    have hnone := (Finset.mem_filter.mp h2).2.1
    rw [hnone] at hwv; cases hwv
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨v₂, hwv₂, hv₂S, _⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hA | hB
    · obtain ⟨v₁, hwv₁, hv₁N⟩ := (Finset.mem_filter.mp hA).2
      have hv_eq := Option.some.inj (hwv₁.symm.trans hwv₂)
      subst hv_eq; simp [hv₁N] at hv₂S
    · have hnone := (Finset.mem_filter.mp hB).2.1
      rw [hnone] at hwv₂; cases hwv₂
  have hdABCD : Disjoint ((A ∪ B) ∪ C) D := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨v₂, hwv₂, hv₂S, hlt₂⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hAB | hC
    · rcases Finset.mem_union.mp hAB with hA | hB
      · obtain ⟨v₁, hwv₁, hv₁N⟩ := (Finset.mem_filter.mp hA).2
        have hv_eq := Option.some.inj (hwv₁.symm.trans hwv₂)
        subst hv_eq; simp [hv₁N] at hv₂S
      · have hnone := (Finset.mem_filter.mp hB).2.1
        rw [hnone] at hwv₂; cases hwv₂
    · obtain ⟨v₁, hwv₁, _, hlt₁⟩ := (Finset.mem_filter.mp hC).2
      have hv_eq := Option.some.inj (hwv₁.symm.trans hwv₂)
      subst hv_eq; exact lt_asymm hlt₁ hlt₂
  rw [hunion, Finset.card_union_of_disjoint hdABCD, Finset.card_union_of_disjoint hdABC,
    Finset.card_union_of_disjoint hdAB, ← hAB, ← hCD]
  unfold matchEdgeCount; dsimp only [A, C]; omega

private theorem matchEdgeCount_le_dom_card {M : ℕ} {σ : Fin M → Option (Fin M)} :
    matchEdgeCount σ ≤ (Finset.univ.filter fun u : Fin M => (σ u).isSome).card := by
  classical
  unfold matchEdgeCount
  let A := Finset.univ.filter fun u : Fin M => ∃ v, σ u = some v ∧ σ v = none
  let C := Finset.univ.filter fun u : Fin M => ∃ v, σ u = some v ∧ (σ v).isSome ∧ u < v
  have hd : Disjoint A C := Finset.disjoint_left.mpr fun u hA hC => by
    obtain ⟨v₁, h1, h1N⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨v₂, h2, h2S, _⟩ := (Finset.mem_filter.mp hC).2
    have hv := Option.some.inj (h1.symm.trans h2); subst hv; simp [h1N] at h2S
  rw [← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases Finset.mem_union.mp hu with hA | hC
  · obtain ⟨v, h1, _⟩ := (Finset.mem_filter.mp hA).2; simp [h1]
  · obtain ⟨v, h2, _, _⟩ := (Finset.mem_filter.mp hC).2; simp [h2]

/-- Weight of a partial matching `σ` on `Fin (2*m + 1)`:
`1 / ∏_{j < e} (2*m - 2*j)` if `σ` is valid, else `0`. -/
private noncomputable def matchWeight (m : ℕ) (σ : Fin (2 * m + 1) → Option (Fin (2 * m + 1))) :
    ℝ :=
  by
    classical
    exact if IsValidMatch σ then
      1 / ∏ j ∈ Finset.range (matchEdgeCount σ), ((2 * m - 2 * j : ℕ) : ℝ)
    else 0

private theorem matchWeight_nonneg (m : ℕ)
    (σ : Fin (2 * m + 1) → Option (Fin (2 * m + 1))) :
    0 ≤ matchWeight m σ := by
  classical
  unfold matchWeight
  split_ifs
  · exact div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · exact le_rfl

private theorem matchWeight_pos {m : ℕ} {σ : Fin (2 * m + 1) → Option (Fin (2 * m + 1))}
    (hvalid : IsValidMatch σ) (he : matchEdgeCount σ ≤ m) :
    0 < matchWeight m σ := by
  classical
  unfold matchWeight
  simp only [hvalid, ↓reduceIte]
  refine one_div_pos.mpr (Finset.prod_pos fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  exact_mod_cast (by omega : 0 < 2 * m - 2 * j)

/-- Exact 1-step marginalization of `matchWeight`: summing `matchWeight m (update σ w (some v))`
over all `v : Fin (2*m + 1)` equals `matchWeight m σ` whenever `σ w =
  none` and `edgeCount σ < m`. -/
private theorem sum_matchWeight_update {m : ℕ}
    (σ : Fin (2 * m + 1) → Option (Fin (2 * m + 1))) (w : Fin (2 * m + 1))
    (hw : σ w = none) (he : matchEdgeCount σ < m) :
    ∑ v : Fin (2 * m + 1), matchWeight m (Function.update σ w (some v)) = matchWeight m σ := by
  classical
  let M := 2 * m + 1
  -- Helper: invalid `σ` has no valid extension.
  have hvalid_sub : ∀ v, IsValidMatch (Function.update σ w (some v)) → IsValidMatch σ := by
    intro v ⟨h1, h2, h3⟩
    refine ⟨fun u z huz => ?_, fun u₁ u₂ z h₁ h₂ => ?_, fun u z y huz hzy => ?_⟩
    · have huw : u ≠ w := fun h => by subst h; rw [hw] at huz; cases huz
      exact h1 u z (by rwa [Function.update_of_ne huw])
    · have hu1 : u₁ ≠ w := fun h => by subst h; rw [hw] at h₁; cases h₁
      have hu2 : u₂ ≠ w := fun h => by subst h; rw [hw] at h₂; cases h₂
      exact h2 u₁ u₂ z (by rwa [Function.update_of_ne hu1]) (by rwa [Function.update_of_ne hu2])
    · have huw : u ≠ w := fun h => by subst h; rw [hw] at huz; cases huz
      have hzw : z ≠ w := fun h => by subst h; rw [hw] at hzy; cases hzy
      exact h3 u z y (by rwa [Function.update_of_ne huw]) (by rwa [Function.update_of_ne hzw])
  by_cases hvalid : IsValidMatch σ
  · by_cases hhit : ∃ u : Fin M, σ u = some w
    · -- Case A: unique `u` already points to `w`; unique valid extension is `v = u`.
      obtain ⟨u₀, hu₀⟩ := hhit
      have hu₀w : u₀ ≠ w := fun h => by subst h; rw [hw] at hu₀; cases hu₀
      have hvalid_iff : ∀ v : Fin M, IsValidMatch (Function.update σ w (some v)) ↔ v = u₀ := by
        intro v
        constructor
        · intro hext
          have hsym := hext.2.2 u₀ w v (by rwa [Function.update_of_ne hu₀w])
            (Function.update_self w (some v) σ)
          exact hsym
        · intro hveq
          rw [hveq]
          refine ⟨fun a b hab => ?_, fun a₁ a₂ b h1 h2 => ?_, fun a b c hab hbc => ?_⟩
          · by_cases haw : a = w
            · subst haw; simp only [Function.update_self, Option.some.injEq] at hab
              subst hab; exact hu₀w
            · rw [Function.update_of_ne haw] at hab; exact hvalid.1 a b hab
          · by_cases h1w : a₁ = w <;> by_cases h2w : a₂ = w
            · rw [h1w, h2w]
            · rw [h1w, Function.update_self, Option.some.injEq] at h1
              rw [Function.update_of_ne h2w, ← h1] at h2
              exact h1w.trans (hvalid.2.2 a₂ u₀ w h2 hu₀)
            · rw [h2w, Function.update_self, Option.some.injEq] at h2
              rw [Function.update_of_ne h1w, ← h2] at h1
              exact (hvalid.2.2 a₁ u₀ w h1 hu₀).symm.trans h2w.symm
            · rw [Function.update_of_ne h1w] at h1; rw [Function.update_of_ne h2w] at h2
              exact hvalid.2.1 a₁ a₂ b h1 h2
          · by_cases haw : a = w
            · rw [haw, Function.update_self, Option.some.injEq] at hab
              rw [← hab, Function.update_of_ne hu₀w] at hbc
              exact (Option.some.inj (hbc.symm.trans hu₀)).trans haw.symm
            · rw [Function.update_of_ne haw] at hab
              by_cases hbw : b = w
              · rw [hbw, Function.update_self, Option.some.injEq] at hbc
                rw [hbw] at hab
                exact ((hvalid.2.1 a u₀ w hab hu₀).trans hbc).symm
              · rw [Function.update_of_ne hbw] at hbc
                exact hvalid.2.2 a b c hab hbc
      -- Edge count is unchanged when closing `{u₀, w}`!
      have hedge_eq : matchEdgeCount (Function.update σ w (some u₀)) = matchEdgeCount σ := by
        let τ := Function.update σ w (some u₀)
        have hτ : IsValidMatch τ := (hvalid_iff u₀).mpr rfl
        have hend : matchEndpoints τ = matchEndpoints σ := by
          ext z
          simp only [matchEndpoints, Finset.mem_filter, Finset.mem_univ, true_and, τ]
          constructor
          · rintro (hS | ⟨a, haz⟩)
            · by_cases hzw : z = w
              · subst hzw; exact Or.inr ⟨u₀, hu₀⟩
              · rw [Function.update_of_ne hzw] at hS; exact Or.inl hS
            · by_cases haw : a = w
              · subst haw; simp only [Function.update_self, Option.some.injEq] at haz
                subst haz; exact Or.inl (by simp [hu₀])
              · rw [Function.update_of_ne haw] at haz; exact Or.inr ⟨a, haz⟩
          · rintro (hS | ⟨a, haz⟩)
            · by_cases hzw : z = w
              · subst hzw; exact Or.inl (by simp)
              · exact Or.inl (by rwa [Function.update_of_ne hzw])
            · have haw : a ≠ w := fun h => by subst h; rw [hw] at haz; cases haz
              exact Or.inr ⟨a, by rwa [Function.update_of_ne haw]⟩
        have h2e1 := card_matchEndpoints hτ
        have h2e2 := card_matchEndpoints hvalid
        rw [hend] at h2e1; dsimp only [τ] at h2e1; omega
      rw [Finset.sum_eq_single u₀]
      · unfold matchWeight
        simp only [(hvalid_iff u₀).mpr rfl, hvalid, ↓reduceIte, hedge_eq]
      · intro v _ hne
        have hnv : ¬ IsValidMatch (Function.update σ w (some v)) := by
          rw [hvalid_iff v]; exact hne
        unfold matchWeight; simp [hnv]
      · intro h; exact False.elim (h (Finset.mem_univ u₀))
    · -- Case B: nobody in `σ` points to `w`; valid `v` are `Fin M \ insert w (matchEndpoints σ)`!
      push Not at hhit
      have hw_not_end : w ∉ matchEndpoints σ := by
        simp only [matchEndpoints, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨by simp [hw], fun ⟨u, hu⟩ => hhit u hu⟩
      have hvalid_iff : ∀ v : Fin M,
          IsValidMatch (Function.update σ w (some v)) ↔ v ∉ insert w (matchEndpoints σ) := by
        intro v
        simp only [Finset.mem_insert, matchEndpoints, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_exists]
        constructor
        · intro hext
          refine ⟨(hext.1 w v (Function.update_self w (some v) σ)), ⟨?_, ?_⟩⟩
          · by_contra hS
            obtain ⟨z, hvz⟩ := Option.isSome_iff_exists.mp hS
            have hvw : v ≠ w := hext.1 w v (Function.update_self w (some v) σ)
            have hzw : z = w := hext.2.2 w v z (Function.update_self w (some v) σ)
              (by rwa [Function.update_of_ne hvw])
            subst hzw; exact hhit v hvz
          · intro u huv
            have huw : u ≠ w := fun h => by subst h; rw [hw] at huv; cases huv
            exact huw (hext.2.1 u w v (by rwa [Function.update_of_ne huw])
              (Function.update_self w (some v) σ))
        · rintro ⟨hvw, hvN, hvNo⟩
          have hv_none : σ v = none := by
            cases h : σ v with | none => rfl | some z => exact False.elim (hvN (by simp [h]))
          refine ⟨fun a b hab => ?_, fun a₁ a₂ b h1 h2 => ?_, fun a b c hab hbc => ?_⟩
          · by_cases haw : a = w
            · subst haw; simp only [Function.update_self, Option.some.injEq] at hab
              subst hab; exact hvw
            · rw [Function.update_of_ne haw] at hab; exact hvalid.1 a b hab
          · by_cases h1w : a₁ = w <;> by_cases h2w : a₂ = w
            · rw [h1w, h2w]
            · subst h1w; simp only [Function.update_self, Option.some.injEq] at h1; subst h1
              rw [Function.update_of_ne h2w] at h2; exact False.elim (hvNo a₂ h2)
            · subst h2w; simp only [Function.update_self, Option.some.injEq] at h2; subst h2
              rw [Function.update_of_ne h1w] at h1; exact False.elim (hvNo a₁ h1)
            · rw [Function.update_of_ne h1w] at h1; rw [Function.update_of_ne h2w] at h2
              exact hvalid.2.1 a₁ a₂ b h1 h2
          · by_cases haw : a = w
            · subst haw; simp only [Function.update_self, Option.some.injEq] at hab; subst hab
              rw [Function.update_of_ne hvw, hv_none] at hbc; cases hbc
            · rw [Function.update_of_ne haw] at hab
              by_cases hbw : b = w
              · subst hbw; exact False.elim (hhit a hab)
              · rw [Function.update_of_ne hbw] at hbc; exact hvalid.2.2 a b c hab hbc
      -- For every valid `v`, `matchEdgeCount (update σ w (some v)) = matchEdgeCount σ + 1`!
      have hedge_succ : ∀ v : Fin M, v ∉ insert w (matchEndpoints σ) →
          matchEdgeCount (Function.update σ w (some v)) = matchEdgeCount σ + 1 := by
        intro v hv
        let τ := Function.update σ w (some v)
        have hτ : IsValidMatch τ := (hvalid_iff v).mpr hv
        have hvw : v ≠ w := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
        have hv_not_end : v ∉ matchEndpoints σ := fun h => hv (Finset.mem_insert_of_mem h)
        have hend : matchEndpoints τ = insert v (insert w (matchEndpoints σ)) := by
          ext z
          simp only [matchEndpoints, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and, τ]
          constructor
          · rintro (hS | ⟨a, haz⟩)
            · by_cases hzw : z = w
              · exact Or.inr (Or.inl hzw)
              · rw [Function.update_of_ne hzw] at hS; exact Or.inr (Or.inr (Or.inl hS))
            · by_cases haw : a = w
              · subst haw; simp only [Function.update_self, Option.some.injEq] at haz
                exact Or.inl haz.symm
              · rw [Function.update_of_ne haw] at haz; exact Or.inr (Or.inr (Or.inr ⟨a, haz⟩))
          · rintro (hzv | hzw | hS | ⟨a, haz⟩)
            · rw [hzv]; exact Or.inr ⟨w, Function.update_self w (some v) σ⟩
            · rw [hzw]; exact Or.inl (by simp)
            · by_cases hzw : z = w
              · exact Or.inl (by simp [hzw])
              · exact Or.inl (by rwa [Function.update_of_ne hzw])
            · have haw : a ≠ w := fun h => by subst h; rw [hw] at haz; cases haz
              exact Or.inr ⟨a, by rwa [Function.update_of_ne haw]⟩
        have h2e1 := card_matchEndpoints hτ
        have h2e2 := card_matchEndpoints hvalid
        rw [hend, Finset.card_insert_of_notMem hv,
          Finset.card_insert_of_notMem hw_not_end] at h2e1
        dsimp only [τ] at h2e1; omega
      let Sfree : Finset (Fin M) := Finset.univ.filter fun v => v ∉ insert w (matchEndpoints σ)
      have hcard_free : Sfree.card = 2 * m - 2 * matchEdgeCount σ := by
        have hcompl : Sfree = Finset.univ \ insert w (matchEndpoints σ) := by
          ext v; simp [Sfree]
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_insert_of_notMem hw_not_end, card_matchEndpoints hvalid]
        dsimp only [M]; omega
      rw [← Finset.sum_subset (Finset.subset_univ Sfree)]
      · have hconst : ∀ v ∈ Sfree,
            matchWeight m (Function.update σ w (some v)) =
              1 / (((2 * m - 2 * matchEdgeCount σ : ℕ) : ℝ) *
                ∏ j ∈ Finset.range (matchEdgeCount σ), ((2 * m - 2 * j : ℕ) : ℝ)) := by
          intro v hv
          have hv' : v ∉ insert w (matchEndpoints σ) := (Finset.mem_filter.mp hv).2
          have hval : IsValidMatch (Function.update σ w (some v)) := (hvalid_iff v).mpr hv'
          unfold matchWeight
          simp only [hval, ↓reduceIte, hedge_succ v hv', Finset.prod_range_succ, mul_comm]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_free]
        unfold matchWeight
        simp only [hvalid, ↓reduceIte]
        have hpos : ((2 * m - 2 * matchEdgeCount σ : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : 2 * m - 2 * matchEdgeCount σ ≠ 0)
        have hprod_ne : (∏ j ∈ Finset.range (matchEdgeCount σ),
            ((2 * m - 2 * j : ℕ) : ℝ)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          exact_mod_cast (by omega : 2 * m - 2 * j ≠ 0)
        field_simp
      · intro v _ hnot
        have hnv : ¬ IsValidMatch (Function.update σ w (some v)) := by
          rw [hvalid_iff v]
          intro hv; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        unfold matchWeight; simp [hnv]
  · unfold matchWeight
    simp only [hvalid, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hnv : ¬ IsValidMatch (Function.update σ w (some v)) := fun h => hvalid (hvalid_sub v h)
    simp [hnv]

/-- Partial matching supported on a finite vertex set `S ⊆ Fin (2*m + 1)`. -/
private def liftPartial {M : ℕ} (S : Finset (Fin M)) (τ : S → Fin M) : Fin M → Option (Fin M) :=
  fun u => if h : u ∈ S then some (τ ⟨u, h⟩) else none

/-- Total map obtained from `τ : S → Fin M` by defaulting outside `S` to `0`. -/
private def totalizePartial {M : ℕ} (hM : 0 < M) (S : Finset (Fin M)) (τ : S → Fin M) :
    Fin M → Fin M :=
  fun u => if h : u ∈ S then τ ⟨u, h⟩ else ⟨0, hM⟩

/-- Local expectation of a function `f : (Fin M → Fin M) → ℝ` on vertex set `S`. -/
private noncomputable def lonelyLocalExpect (m : ℕ) (S : Finset (Fin (2 * m + 1)))
    (f : (Fin (2 * m + 1) → Fin (2 * m + 1)) → ℝ) : ℝ :=
  ∑ τ : S → Fin (2 * m + 1), matchWeight m (liftPartial S τ) * f (totalizePartial (by omega) S τ)

private theorem lonelyLocalExpect_insert {m : ℕ} (S : Finset (Fin (2 * m + 1)))
    (w : Fin (2 * m + 1)) (hw : w ∉ S) (hcard : S.card < m)
    (f : (Fin (2 * m + 1) → Fin (2 * m + 1)) → ℝ)
    (hdep : ∀ g₁ g₂, (∀ u ∈ S, g₁ u = g₂ u) → f g₁ = f g₂) :
    lonelyLocalExpect m (insert w S) f = lonelyLocalExpect m S f := by
  classical
  let M := 2 * m + 1
  let e : (↥(insert w S) → Fin M) ≃ (↥S → Fin M) × Fin M :=
    { toFun := fun σ => (fun u => σ ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
        σ ⟨w, Finset.mem_insert_self w S⟩)
      invFun := fun p u =>
        if h : u.1 = w then p.2
        else p.1 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
      left_inv := fun σ => by
        funext ⟨u, hu⟩
        by_cases h : u = w
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨τ, v⟩ => Prod.ext (funext fun ⟨u, hu⟩ => by
        have huw : u ≠ w := fun h => hw (h ▸ hu)
        simp [huw]) (by simp) }
  unfold lonelyLocalExpect
  rw [Fintype.sum_equiv e _ (fun p =>
    matchWeight m (liftPartial (insert w S) (e.symm p)) *
      f (totalizePartial (by omega) (insert w S) (e.symm p)))
    (fun σ => by simp [e.symm_apply_apply]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hlift : ∀ v : Fin M,
      liftPartial (insert w S) (e.symm (τ, v)) = Function.update (liftPartial S τ) w (some v) := by
    intro v; funext u
    by_cases huw : u = w
    · subst huw; simp [liftPartial, e]
    · simp only [liftPartial, Finset.mem_insert, huw, false_or, Function.update_of_ne huw, e]
      by_cases huS : u ∈ S <;> simp [huS, huw]
  have hf_eq : ∀ v : Fin M,
      f (totalizePartial (by omega) (insert w S) (e.symm (τ, v))) =
        f (totalizePartial (by omega) S τ) := by
    intro v
    refine hdep _ _ fun u hu => ?_
    have huw : u ≠ w := fun h => hw (h ▸ hu)
    simp [totalizePartial, hu, huw, e]
  simp_rw [hlift, hf_eq]
  rw [← Finset.sum_mul]
  congr 1
  have hnone : liftPartial S τ w = none := by simp [liftPartial, hw]
  have hdom : (Finset.univ.filter fun u : Fin M => (liftPartial S τ u).isSome).card ≤ S.card := by
    refine (Finset.card_le_card fun u hu => ?_)
    have hS := (Finset.mem_filter.mp hu).2
    by_contra hnot; simp [liftPartial, hnot] at hS
  have he : matchEdgeCount (liftPartial S τ) < m :=
    lt_of_le_of_lt (matchEdgeCount_le_dom_card.trans hdom) hcard
  exact sum_matchWeight_update (liftPartial S τ) w hnone he

private theorem lonelyLocalExpect_subset {m : ℕ} {S₁ S₂ : Finset (Fin (2 * m + 1))}
    (hsub : S₁ ⊆ S₂) (hcard : S₂.card ≤ m)
    (f : (Fin (2 * m + 1) → Fin (2 * m + 1)) → ℝ)
    (hdep : ∀ g₁ g₂, (∀ u ∈ S₁, g₁ u = g₂ u) → f g₁ = f g₂) :
    lonelyLocalExpect m S₂ f = lonelyLocalExpect m S₁ f := by
  classical
  have haux : ∀ k, ∀ S₂ : Finset (Fin (2 * m + 1)),
      S₁ ⊆ S₂ → S₂.card ≤ m → (S₂ \ S₁).card = k →
      lonelyLocalExpect m S₂ f = lonelyLocalExpect m S₁ f := by
    intro k
    induction k with
    | zero =>
      intro S₂ hsub _ h0
      have heq : S₂ = S₁ := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)) hsub
      rw [heq]
    | succ k ih =>
      intro S₂ hsub hcard hk
      have hne : (S₂ \ S₁).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      obtain ⟨hwS2, hwS1⟩ := Finset.mem_sdiff.mp hw
      let S' := S₂.erase w
      have hsub' : S₁ ⊆ S' := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => hwS1 (h ▸ hu), hsub hu⟩
      have hcard' : S'.card < m := by
        have := Finset.card_erase_lt_of_mem hwS2; dsimp only [S']; omega
      have hins : insert w S' = S₂ := Finset.insert_erase hwS2
      have hdiff : (S' \ S₁).card = k := by
        have : S' \ S₁ = (S₂ \ S₁).erase w := by
          ext u; simp only [S', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem hw]; omega
      rw [← hins, lonelyLocalExpect_insert S' w (Finset.notMem_erase w S₂) hcard' f
        (fun g₁ g₂ hg => hdep g₁ g₂ fun u hu => hg u (hsub' hu))]
      exact ih S' hsub' hcard'.le hdiff
  exact haux (S₂ \ S₁).card S₂ hsub hcard rfl

/-- Vertices of `Lonely_M` touched by a set `T` of bit indices. -/
@[expose] def lonelyNodesOf {M : ℕ} (T : Finset (Fin (M * bitWidth M))) : Finset (Fin M) :=
  T.image fun idx => (finProdFinEquiv.symm idx).1

/-- Exact degree-`D`, `0`-nonwitnessing odd-matching pseudoexpectation on `Lonely_{2m+1}`
for every `D + 2 ≤ m`. -/
noncomputable def lonelyPseudoExpectation (m D : ℕ) (hD : D + 2 ≤ m) :
    PseudoExpectation (Fin ((2 * m + 1) * bitWidth (2 * m + 1))) D := by
  classical
  let M := 2 * m + 1
  have hM : 0 < M := by omega
  let Lmap : lowDegree ℝ (Fin (M * bitWidth M)) D →ₗ[ℝ] ℝ :=
    (monomialBasis D).constr ℝ fun T =>
      lonelyLocalExpect m (lonelyNodesOf T.1) fun g => monomial ℝ T.1 (encodeMap g)
  have hLmap_local : ∀ (S : Finset (Fin M)) (_hS : S.card ≤ m)
      (v : lowDegree ℝ (Fin (M * bitWidth M)) D),
      (∀ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
        (monomialBasis D).repr v T ≠ 0 → lonelyNodesOf T.1 ⊆ S) →
      Lmap v = lonelyLocalExpect m S fun g => v.1 (encodeMap g) := by
    intro S hS v hvS
    have hv_exp := ((monomialBasis D).sum_repr v).symm
    have h1 : Lmap v = ∑ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
        ((monomialBasis D).repr v T) *
          lonelyLocalExpect m (lonelyNodesOf T.1) fun g => monomial ℝ T.1 (encodeMap g) := by
      conv_lhs => rw [hv_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [map_smul, Module.Basis.constr_basis, smul_eq_mul]
    have h2 : ∀ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
        ((monomialBasis D).repr v T) *
          lonelyLocalExpect m (lonelyNodesOf T.1) (fun g => monomial ℝ T.1 (encodeMap g)) =
        ((monomialBasis D).repr v T) *
          lonelyLocalExpect m S (fun g => monomial ℝ T.1 (encodeMap g)) := by
      intro T
      by_cases h0 : (monomialBasis D).repr v T = 0
      · simp [h0]
      · congr 1
        symm
        refine lonelyLocalExpect_subset (hvS T h0) hS _ fun g₁ g₂ hg => ?_
        unfold monomial
        refine Finset.prod_congr rfl fun idx hidx => ?_
        have hnode : (finProdFinEquiv.symm idx).1 ∈ lonelyNodesOf T.1 :=
          Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
        have heq := hg _ hnode
        simp only [encodeMap_apply, heq]
    rw [h1, Finset.sum_congr rfl fun T _ => h2 T]
    unfold lonelyLocalExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hval : v.1 (encodeMap (totalizePartial hM S τ)) =
        ∑ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
          (monomialBasis D).repr v T * monomial ℝ T.1 (encodeMap (totalizePartial hM S τ)) := by
      have hpt := congrFun (congrArg Subtype.val hv_exp) (encodeMap (totalizePartial hM S τ))
      simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, monomialBasis_apply] using hpt
    rw [hval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  refine ⟨Lmap, ?_, ?_⟩
  · -- `Lmap 1 = 1`
    have h1 : (⟨1, one_mem_lowDegree D⟩ : lowDegree ℝ (Fin (M * bitWidth M)) D) =
        monomialBasis D ⟨∅, Nat.zero_le D⟩ := by
      ext x; simp [monomialBasis_apply, monomial_empty]
    rw [h1, Module.Basis.constr_basis]
    have hempty : lonelyNodesOf (∅ : Finset (Fin (M * bitWidth M))) = ∅ := by simp [lonelyNodesOf]
    rw [hempty]
    unfold lonelyLocalExpect
    rw [Fintype.sum_unique]
    have hval : ∀ τ : ↥(∅ : Finset (Fin (2 * m + 1))) → Fin (2 * m + 1),
        IsValidMatch (liftPartial ∅ τ) := fun τ => by
      refine ⟨fun u v h => ?_, fun u₁ u₂ v h => ?_, fun u v w h => ?_⟩ <;>
        simp [liftPartial] at h
    have hedge0 : ∀ τ : ↥(∅ : Finset (Fin (2 * m + 1))) → Fin (2 * m + 1),
        matchEdgeCount (liftPartial ∅ τ) = 0 := fun τ => by
      unfold matchEdgeCount; simp [liftPartial]
    unfold matchWeight
    simp only [hval, ↓reduceIte, hedge0, Finset.range_zero, Finset.prod_empty, div_one,
      monomial_empty, Pi.one_apply, mul_one]
  · -- `Lmap C ≥ 0` for all `C.deg ≤ D`
    intro C hC
    have hS : (lonelyNodesOf C.vars).card ≤ m := by
      calc (lonelyNodesOf C.vars).card ≤ C.vars.card := Finset.card_image_le
        _ = C.deg := C.card_vars
        _ ≤ D := hC
        _ ≤ m := by omega
    rw [hLmap_local (lonelyNodesOf C.vars) hS ⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩
      fun T hT => by
        rw [lowDegreeBasis_repr_conjunction C hC T] at hT
        have hsub : T.1 ⊆ C.vars := by
          by_contra hnot; simp [hnot] at hT
        exact Finset.image_subset_image hsub]
    refine Finset.sum_nonneg fun τ _ => mul_nonneg (matchWeight_nonneg m _) ?_
    dsimp only; rw [Conjunction.toPoly_eq_ite]; split_ifs <;> norm_num

/-- `lonelyPseudoExpectation m D` is `0`-nonwitnessing for `Lonely_{2m+1}` whenever `D + 2 ≤ m`. -/
theorem lonelyPseudoExpectation_zero_nonwitnessing (m D : ℕ) (hD : D + 2 ≤ m) :
    (lonelyPseudoExpectation m D hD).IsEpsNonwitnessing (lonelyRel (2 * m + 1) (by omega)) 0 := by
  classical
  let M := 2 * m + 1
  have hM : 0 < M := by omega
  intro C hC hWit
  obtain ⟨u₀, hu₀⟩ := hWit
  -- Express `evalConj C` as `lonelyLocalExpect` on `S₁ = insert u₀ (lonelyNodesOf C.vars)`!
  let S₀ := lonelyNodesOf C.vars
  let S₁ := insert u₀ S₀
  have hS₀_card : S₀.card ≤ D := by
    calc S₀.card ≤ C.vars.card := Finset.card_image_le
      _ = C.deg := C.card_vars
      _ ≤ D := hC
  have hS₁_card : S₁.card ≤ D + 1 := (Finset.card_insert_le u₀ S₀).trans (by omega)
  -- Check `evalConj C = lonelyLocalExpect m S₁ (fun g => C.toPoly (encodeMap g))`!
  have heval : (lonelyPseudoExpectation m D hD).evalConj C hC =
      lonelyLocalExpect m S₁ fun g => C.toPoly (encodeMap g) := by
    rw [PseudoExpectation.evalConj_eq]
    unfold lonelyPseudoExpectation
    dsimp only
    let v : lowDegree ℝ (Fin (M * bitWidth M)) D :=
      ⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩
    have hv_exp := ((monomialBasis D).sum_repr v).symm
    change ((monomialBasis D).constr ℝ fun T =>
      lonelyLocalExpect m (lonelyNodesOf T.1) fun g => monomial ℝ T.1 (encodeMap g)) v = _
    rw [hv_exp, map_sum]
    have hterm : ∀ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
        ((monomialBasis D).repr v T) *
          lonelyLocalExpect m (lonelyNodesOf T.1) (fun g => monomial ℝ T.1 (encodeMap g)) =
        ((monomialBasis D).repr v T) *
          lonelyLocalExpect m S₁ (fun g => monomial ℝ T.1 (encodeMap g)) := by
      intro T
      by_cases h0 : (monomialBasis D).repr v T = 0
      · simp [h0]
      · congr 1
        symm
        have hTsub : T.1 ⊆ C.vars := by
          rw [lowDegreeBasis_repr_conjunction C hC T] at h0
          by_contra hnot; simp [hnot] at h0
        refine lonelyLocalExpect_subset
          ((Finset.image_subset_image hTsub).trans (Finset.subset_insert u₀ S₀))
          (by dsimp only [S₁] at hS₁_card; omega) _ fun g₁ g₂ hg => ?_
        unfold monomial
        refine Finset.prod_congr rfl fun idx hidx => ?_
        have hnode : (finProdFinEquiv.symm idx).1 ∈ lonelyNodesOf T.1 :=
          Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
        simp only [encodeMap_apply, hg _ hnode]
    have hsum1 : ∑ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
        ((monomialBasis D).constr ℝ fun T =>
          lonelyLocalExpect m (lonelyNodesOf T.1) fun g => monomial ℝ T.1 (encodeMap g))
          (((monomialBasis D).repr v T) • monomialBasis D T) =
        ∑ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
          ((monomialBasis D).repr v T) *
            lonelyLocalExpect m S₁ (fun g => monomial ℝ T.1 (encodeMap g)) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [map_smul, Module.Basis.constr_basis, smul_eq_mul, hterm T]
    rw [hsum1]
    unfold lonelyLocalExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hval : C.toPoly (encodeMap (totalizePartial hM S₁ τ)) =
        ∑ T : { T : Finset (Fin (M * bitWidth M)) // T.card ≤ D },
          (monomialBasis D).repr v T * monomial ℝ T.1 (encodeMap (totalizePartial hM S₁ τ)) := by
      have hpt := congrFun (congrArg Subtype.val hv_exp) (encodeMap (totalizePartial hM S₁ τ))
      simpa only [v, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, monomialBasis_apply] using hpt
    rw [hval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [heval]
  -- Show EVERY term in `lonelyLocalExpect m S₁` is `0`!
  refine le_of_eq (Finset.sum_eq_zero fun τ _ => ?_)
  by_cases hvalid : IsValidMatch (liftPartial S₁ τ)
  · -- Construct a total map `g` agreeing with `τ` on `S₁` where `u₀` IS properly matched!
    let v₀ : Fin M := τ ⟨u₀, Finset.mem_insert_self u₀ S₀⟩
    have hv₀_ne : v₀ ≠ u₀ := hvalid.1 u₀ v₀ (by simp [liftPartial, S₁, v₀])
    let g : Fin M → Fin M := fun u =>
      if h : u ∈ S₁ then τ ⟨u, h⟩
      else if u = v₀ then u₀
      else ⟨0, hM⟩
    have hg_u0 : g u₀ = v₀ := by simp [g, S₁, v₀]
    have hg_v0 : g v₀ = u₀ := by
      dsimp only [g]
      by_cases hvS : v₀ ∈ S₁
      · simp only [hvS, ↓reduceDIte]
        exact hvalid.2.2 u₀ v₀ (τ ⟨v₀, hvS⟩) (by simp [liftPartial, S₁, v₀])
          (by simp [liftPartial, hvS])
      · simp [hvS]
    have hagree : ∀ idx ∈ C.vars,
        encodeMap g idx = encodeMap (totalizePartial hM S₁ τ) idx := by
      intro idx hidx
      have huS : (finProdFinEquiv.symm idx).1 ∈ S₁ :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨idx, hidx, rfl⟩)
      have huS' : idx.divNat ∈ S₁ := huS
      rw [encodeMap_apply, encodeMap_apply]
      simp only [g, totalizePartial, huS, ↓reduceDIte]
    have hnsat : ¬ C.Satisfies (encodeMap (totalizePartial hM S₁ τ)) := by
      intro hsat
      have hsat_g : C.Satisfies (encodeMap g) := by
        refine ⟨fun i hi => by rw [hagree i (Finset.mem_union_left _ hi)]; exact hsat.1 i hi,
          fun j hj => by rw [hagree j (Finset.mem_union_right _ hj)]; exact hsat.2 j hj⟩
      have hrel := hu₀ (encodeMap g) hsat_g
      apply hrel
      have hdec : ∀ u : Fin M, decodeLonelyPtr hM (encodeMap g) u = g u := fun u => by
        unfold decodeLonelyPtr
        have hb : (fun b => encodeMap g (finProdFinEquiv (u, b))) = encodeFin (g u) := by
          funext b; simp [encodeMap_apply]
        rw [hb, decodeFin_encodeFin hM]
      unfold lonelyMatched
      rw [hdec u₀, hg_u0, hdec v₀, hg_v0]
      exact ⟨hv₀_ne, rfl⟩
    dsimp only; rw [Conjunction.toPoly_eq_ite]; simp [hnsat]
  · simp [matchWeight, hvalid]

private theorem exists_mul_pow_lt_two_pow (A c : ℕ) :
    ∃ n ≥ 1, A * n ^ c < 2 ^ n := by
  have hkle : ∀ k ≥ 2, k + 2 ≤ 2 ^ k := fun k hk => by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 2
      · have : m = 1 := by omega
        subst this; decide
      · have := ih (by omega); rw [pow_succ']; omega
  have hlin : ∀ t : ℕ, ∃ k ≥ 2, t * k + 1 < 2 ^ k := fun t => by
    induction t with
    | zero => exact ⟨2, le_rfl, by decide⟩
    | succ t ih =>
      obtain ⟨k, hk2, hk⟩ := ih
      refine ⟨k + 2, by omega, ?_⟩
      have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      have h2t : 2 * t ≤ t * k := by rw [Nat.mul_comm 2 t]; exact Nat.mul_le_mul_left t hk2
      have hstep : (t + 1) * (k + 2) + 1 = (t * k + 1) + 2 * t + (k + 2) := by ring
      have := hkle k hk2; omega
  obtain ⟨k, hk2, hk⟩ := hlin (A + c + 1)
  have hbound : A + c * k + 1 < 2 ^ k := by nlinarith
  refine ⟨2 ^ k, Nat.one_le_two_pow, ?_⟩
  calc A * (2 ^ k) ^ c ≤ 2 ^ A * 2 ^ (k * c) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (A + k * c) := (pow_add 2 _ _).symm
    _ < 2 ^ (2 ^ k) := Nat.pow_lt_pow_right (by omega) (by rw [Nat.mul_comm]; omega)

/-- `Lonely ∉ PPADS^{dt}` (Beame et al. 1995): proved unconditionally from
`lonelyPseudoExpectation_zero_nonwitnessing`. -/
theorem lonelyFamily_not_mem_PPADSdt : lonelyFamily ∉ PPADSdt := by
  intro hmem
  rw [mem_PPADSdt_iff_hasPolyLogZSA] at hmem
  obtain ⟨C, c, hZ⟩ := hmem
  -- For large `n`, `d = C * L^c + C` satisfies `d + 2 ≤ 2^n`, contradicting
  -- `lonelyPseudoExpectation`!
  have hex : ∃ n : ℕ, C * (logSize (lonelyFamily.inputLen n)) ^ c + C + 2 ≤ 2 ^ n := by
    have hlog_le : ∀ n : ℕ, logSize (lonelyFamily.inputLen n) ≤ 2 * n + 8 := by
      intro n
      dsimp only [lonelyFamily]
      set M := 2 * 2 ^ n + 1
      have hM_le : M ≤ 2 ^ (n + 2) := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
        omega
      have hbw : bitWidth M ≤ n + 2 := by
        rw [bitWidth_eq_max]
        have : Nat.clog 2 M ≤ n + 2 :=
          (Nat.clog_mono_right 2 hM_le).trans (by rw [Nat.clog_pow 2 _ (by omega)])
        omega
      have hmul : M * bitWidth M ≤ 2 ^ (2 * n + 5) := by
        have hbw_pow : n + 2 ≤ 2 ^ (n + 3) := by
          have := Nat.lt_two_pow_self (n := n + 2)
          have : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [pow_succ']
          omega
        calc M * bitWidth M ≤ 2 ^ (n + 2) * (n + 2) := Nat.mul_le_mul hM_le hbw
          _ ≤ 2 ^ (n + 2) * 2 ^ (n + 3) := Nat.mul_le_mul_left _ hbw_pow
          _ = 2 ^ (2 * n + 5) := by rw [← pow_add]; congr 1; omega
      exact (logSize_mono hmul).trans ((logSize_two_pow_le _).trans (by omega))
    obtain ⟨n, hn1, hn⟩ := exists_mul_pow_lt_two_pow ((C + 1) * 10 ^ (c + 1) + C + 3) (c + 1)
    refine ⟨n, ?_⟩
    have hL : logSize (lonelyFamily.inputLen n) ≤ 10 * n := by
      have := hlog_le n; omega
    have hpow : (logSize (lonelyFamily.inputLen n)) ^ c ≤ 10 ^ c * n ^ c := by
      calc (logSize (lonelyFamily.inputLen n)) ^ c ≤ (10 * n) ^ c := Nat.pow_le_pow_left hL c
        _ = 10 ^ c * n ^ c := Nat.mul_pow 10 n c
    have hnc : n ^ c ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn1 (Nat.le_succ c)
    have h10 : 10 ^ c ≤ 10 ^ (c + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ c)
    have hterm : C * (logSize (lonelyFamily.inputLen n)) ^ c ≤
        (C + 1) * 10 ^ (c + 1) * n ^ (c + 1) := by
      calc C * (logSize (lonelyFamily.inputLen n)) ^ c
          ≤ C * (10 ^ c * n ^ c) := Nat.mul_le_mul_left C hpow
        _ ≤ (C + 1) * (10 ^ (c + 1) * n ^ (c + 1)) :=
            Nat.mul_le_mul (Nat.le_succ C) (Nat.mul_le_mul h10 hnc)
        _ = (C + 1) * 10 ^ (c + 1) * n ^ (c + 1) := by ring
    have hn_pow : 1 ≤ n ^ (c + 1) := Nat.one_le_pow _ _ hn1
    have : C * (logSize (lonelyFamily.inputLen n)) ^ c + C + 2 ≤
        ((C + 1) * 10 ^ (c + 1) + C + 3) * n ^ (c + 1) := by nlinarith
    omega
  obtain ⟨n, hn⟩ := hex
  set d := C * (logSize (lonelyFamily.inputLen n)) ^ c + C
  obtain ⟨P⟩ := hZ n
  let E : PseudoExpectation (Fin (lonelyFamily.inputLen n)) d :=
    lonelyPseudoExpectation (2 ^ n) d hn
  have hE0 : E.IsEpsNonwitnessing (lonelyFamily.rel n) 0 :=
    lonelyPseudoExpectation_zero_nonwitnessing (2 ^ n) d hn
  -- Apply `E.toLinearMap` to `P.identity`!
  let lhsVec : lowDegree ℝ (Fin (lonelyFamily.inputLen n)) d :=
    ⟨1, one_mem_lowDegree d⟩ +
      ∑ D : { C : Conjunction (Fin (lonelyFamily.inputLen n)) // C.deg ≤ d },
        (P.junta D : ℝ) • ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩
  let rhsVec : lowDegree ℝ (Fin (lonelyFamily.inputLen n)) d :=
    ∑ C : { C : Conjunction (Fin (lonelyFamily.inputLen n)) // C.deg ≤ d },
      (P.wit C : ℝ) • ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩
  have hvec : lhsVec = rhsVec := by
    ext x
    simp only [lhsVec, rhsVec, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    exact P.identity x
  have hEeq := congrArg E.toLinearMap hvec
  dsimp only [lhsVec, rhsVec] at hEeq
  simp only [map_add, map_sum, map_smul, smul_eq_mul, E.normalized] at hEeq
  have hlhs_ge : 1 ≤ 1 + ∑ D : { C : Conjunction (Fin (lonelyFamily.inputLen n)) // C.deg ≤ d },
      (P.junta D : ℝ) *
        E.toLinearMap ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ := by
    have hnn : 0 ≤ ∑ D : { C : Conjunction (Fin (lonelyFamily.inputLen n)) // C.deg ≤ d },
        (P.junta D : ℝ) *
          E.toLinearMap ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ :=
      Finset.sum_nonneg fun D _ => mul_nonneg (Nat.cast_nonneg _) (E.nonneg D.1 D.2)
    linarith
  have hrhs_le : ∑ C : { C : Conjunction (Fin (lonelyFamily.inputLen n)) // C.deg ≤ d },
      (P.wit C : ℝ) *
        E.toLinearMap ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ ≤ 0 := by
    refine Finset.sum_nonpos fun C _ => ?_
    by_cases h0 : P.wit C = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hE0 C.1 C.2 (P.wit_support C h0))
  linarith

/-- `Leaf ∉ PPADS^{dt}` (Beame et al. 1995): immediate from `Lonely ∈ PPA^{dt}` and
`Lonely ∉ PPADS^{dt}`. -/
theorem leafFamily_not_mem_PPADSdt : leafFamily ∉ PPADSdt :=
  fun h => lonelyFamily_not_mem_PPADSdt (polyLogRed_trans lonelyFamily_mem_PPAdt h)


end Papers.arxiv_2401_12604
