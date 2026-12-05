module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Brinkmann, "Generating Maps on
   Oriented Surfaces Using the Homomorphism Principle", arXiv:2408.16512,
   https://arxiv.org/abs/2408.16512, DOI: https://doi.org/10.1007/s00454-025-00734-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.ThomassenMinor
public import Papers.arxiv_2408_16512.Defs

import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarWhitney

/-!
# Canonical Map Strings, Canonical Representatives, and Orderly Generation

This module formalizes the canonical string encoding, isomorphism-rejection criterion, and orderly
generation principle for combinatorial maps on oriented surfaces over `Fin n` (`arXiv:2408.16512`),
proved under standard Lean axioms:

* **Vertex and map strings**: local cyclic neighbor lists `RotationScheme.vertexString R v`
  starting at the least neighbor, and global strings `RotationScheme.orientPresString R`,
  `RotationScheme.orientRevString R`, and `RotationScheme.mapString R`.
* **Canonical string**: `RotationScheme.canonicalString R` minimizes
  `RotationScheme.mapString (φ.mapRotationScheme R)` over all `φ : G ≃g G` and is a complete
  map-isomorphism invariant (`RotationScheme.canonicalString_eq_iff_isMapIso`).
* **Canonical representatives**: `RotationScheme.IsCanonicalRep R`
  (`RotationScheme.mapString R = RotationScheme.canonicalString R`), universal canonicity for
  trivial symmetry and 3-connected planar maps, and a connected `Fin 4` witness admitting a
  non-canonical embedding (`exists_connected_not_isCanonicalRep`).
* **Orderly generation**: fixing three-dart cyclic orientation
  (`RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃`) yields canonical bijections
  `orderlyGenerationEquiv`, `orderlyGenerationGenusEquiv`, and `orderlyGenerationFaceCountEquiv`
  onto map-isomorphism classes.

## Main declarations

* `Papers.arxiv_2408_16512.RotationScheme.vertexString`,
  `Papers.arxiv_2408_16512.RotationScheme.orientPresString`,
  `Papers.arxiv_2408_16512.RotationScheme.orientRevString`,
  `Papers.arxiv_2408_16512.RotationScheme.mapString`,
  `Papers.arxiv_2408_16512.RotationScheme.orientPresString_injective`,
  `Papers.arxiv_2408_16512.RotationScheme.mapString_eq_iff`.
* `Papers.arxiv_2408_16512.instFiniteIso`, `Papers.arxiv_2408_16512.instFintypeAut`,
  `Papers.arxiv_2408_16512.RotationScheme.canonicalString`,
  `Papers.arxiv_2408_16512.RotationScheme.canonicalString_eq_iff_isMapIso`.
* `Papers.arxiv_2408_16512.RotationScheme.IsCanonicalRep`,
  `Papers.arxiv_2408_16512.RotationScheme.isCanonicalRep_iff_forall_le`,
  `Papers.arxiv_2408_16512.RotationScheme.isCanonicalRep_of_subsingleton_aut`,
  `Papers.arxiv_2408_16512.IsPlanarMap.isCanonicalRep_of_threeConnected`,
  `Papers.arxiv_2408_16512.exists_connected_not_isCanonicalRep`.
* `Papers.arxiv_2408_16512.RotationScheme.RespectsThreeDartOrder`,
  `Papers.arxiv_2408_16512.RotationScheme.respectsThreeDartOrder_rev_iff`,
  `Papers.arxiv_2408_16512.ncard_isCanonicalRep_in_mapIsoClass`,
  `Papers.arxiv_2408_16512.orderlyGenerationEquiv`,
  `Papers.arxiv_2408_16512.orderlyGenerationGenusEquiv`,
  `Papers.arxiv_2408_16512.orderlyGenerationFaceCountEquiv`.

## Source correspondence

* Section 3 (`\label{def:aut}`, $s_M(v), S_p(M), S_r(M), S(M), S_{\mathrm{can}}(M)$):
  `RotationScheme.vertexString`, `RotationScheme.orientPresString`,
  `RotationScheme.orientRevString`, `RotationScheme.mapString`,
  `RotationScheme.canonicalString`, `RotationScheme.canonicalString_eq_iff_isMapIso`.
* Section 3 (`\label{def:canon}`, canonical representatives and orderly generation):
  `RotationScheme.IsCanonicalRep`, `RotationScheme.isCanonicalRep_iff_forall_le`,
  `RotationScheme.isCanonicalRep_of_subsingleton_aut`,
  `IsPlanarMap.isCanonicalRep_of_threeConnected`, `exists_connected_not_isCanonicalRep`,
  `ncard_isCanonicalRep_in_mapIsoClass`, `RotationScheme.RespectsThreeDartOrder`,
  `orderlyGenerationEquiv`, `orderlyGenerationGenusEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_16512

open SimpleGraph
open scoped Iso

/-! ### 1. Outgoing-Dart Orbit Periodicity -/

section OutgoingOrbit

private lemma fst_rot_pow {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart)
    (k : ℕ) : ((R.rot ^ k) d).fst = d.fst := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]

private def outgoingDartEquivNeighborSet {V : Type*} (G : SimpleGraph V) (v : V) :
    {d : G.Dart // d.fst = v} ≃ G.neighborSet v where
  toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, hd ▸ d.adj⟩
  invFun w := ⟨⟨(v, w.1), w.2⟩, rfl⟩
  left_inv := fun ⟨_, hd⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd.symm rfl))
  right_inv _ := rfl

/-- The cardinality of outgoing darts at `v` equals `Nat.card (G.neighborSet v)`. -/
theorem natCard_outgoingDart_eq_neighborSet {V : Type*} (G : SimpleGraph V) (v : V) :
    Nat.card {d : G.Dart // d.fst = v} = Nat.card (G.neighborSet v) :=
  Nat.card_congr (outgoingDartEquivNeighborSet G v)

private lemma outgoing_orbit_props {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₀ : G.Dart) :
    let L := Nat.card {d : G.Dart // d.fst = d₀.fst}
    (R.rot ^ L) d₀ = d₀ ∧
      (∀ ⦃i j : ℕ⦄, i < L → j < L → (R.rot ^ i) d₀ = (R.rot ^ j) d₀ → i = j) ∧
      (∀ d : G.Dart, d.fst = d₀.fst → ∃ k < L, (R.rot ^ k) d₀ = d) := by
  classical
  intro L
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hex : ∃ n : ℕ, 0 < n ∧ (R.rot ^ n) d₀ = d₀ :=
    ⟨orderOf R.rot, orderOf_pos R.rot, by rw [pow_orderOf_eq_one]; rfl⟩
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  have hm_min : ∀ {a b : ℕ}, a < b → b < m → (R.rot ^ a) d₀ = (R.rot ^ b) d₀ → False := by
    intro a b hab hbm heq
    refine Nat.find_min hex (m := b - a) (by omega) ⟨Nat.sub_pos_of_lt hab, ?_⟩
    exact (R.rot ^ a).injective
      (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, heq])
  have hinj : ∀ ⦃i j : ℕ⦄, i < m → j < m → (R.rot ^ i) d₀ = (R.rot ^ j) d₀ → i = j := by
    intro i j hi hj hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hm_min hlt hj hij).elim
    · rfl
    · exact (hm_min hgt hi hij.symm).elim
  have hmul : ∀ q : ℕ, (R.rot ^ (m * q)) d₀ = d₀ := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm_eq, ih]
  have hsurj : ∀ d : G.Dart, d.fst = d₀.fst → ∃ k < m, (R.rot ^ k) d₀ = d := fun d hd ↦ by
    obtain ⟨r, hr⟩ := (R.sameCycle_of_fst_eq hd.symm).exists_nat_pow_eq
    refine ⟨r % m, Nat.mod_lt r hm_pos, ?_⟩
    have hdiv : r = r % m + m * (r / m) := by have := Nat.div_add_mod r m; omega
    conv at hr => lhs; rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (r / m)]
    exact hr
  let f : Fin m → {d : G.Dart // d.fst = d₀.fst} :=
    fun k ↦ ⟨(R.rot ^ k.1) d₀, fst_rot_pow R d₀ k.1⟩
  have hbij : Function.Bijective f :=
    ⟨fun a b hab ↦ Fin.ext (hinj a.2 b.2 (congrArg Subtype.val hab)),
      fun ⟨d, hd⟩ ↦ let ⟨k, hk, heq⟩ := hsurj d hd; ⟨⟨k, hk⟩, Subtype.ext heq⟩⟩
  have hcard : m = L := by simpa [L] using Nat.card_congr (Equiv.ofBijective f hbij)
  exact hcard ▸ ⟨hm_eq, hinj, hsurj⟩

/-- Iterating `R.rot` at `d₀` by the outgoing degree `Nat.card {d : G.Dart // d.fst = d₀.fst}`
returns to `d₀`. -/
theorem RotationScheme.rot_pow_natCard_outgoing_eq_self {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₀ : G.Dart) :
    (R.rot ^ Nat.card {d : G.Dart // d.fst = d₀.fst}) d₀ = d₀ :=
  (outgoing_orbit_props R d₀).1

/-- Iterates `(R.rot ^ k) d₀` are pairwise distinct for `0 ≤ k < Nat.card {d // d.fst = d₀.fst}`. -/
theorem RotationScheme.rot_pow_injOn_outgoing {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₀ : G.Dart) {i j : ℕ}
    (hi : i < Nat.card {d : G.Dart // d.fst = d₀.fst})
    (hj : j < Nat.card {d : G.Dart // d.fst = d₀.fst})
    (heq : (R.rot ^ i) d₀ = (R.rot ^ j) d₀) : i = j :=
  (outgoing_orbit_props R d₀).2.1 hi hj heq

/-- Every dart `d` sharing its source vertex with `d₀` occurs at a unique orbit index
`k < Nat.card {e : G.Dart // e.fst = d₀.fst}` along positive powers of `R.rot`. -/
theorem RotationScheme.existsUnique_rot_pow_lt_outgoing {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {d₀ d : G.Dart} (hfst : d.fst = d₀.fst) :
    ∃! k : ℕ, k < Nat.card {e : G.Dart // e.fst = d₀.fst} ∧ (R.rot ^ k) d₀ = d := by
  obtain ⟨_, hinj, hsurj⟩ := outgoing_orbit_props R d₀
  obtain ⟨k, hk_lt, hk_eq⟩ := hsurj d hfst
  exact ⟨k, ⟨hk_lt, hk_eq⟩, fun y ⟨hy_lt, hy_eq⟩ ↦ hinj hy_lt hk_lt (hy_eq.trans hk_eq.symm)⟩

end OutgoingOrbit

/-! ### 2. Vertex and Map Strings -/

section MapStrings

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Local neighbor string `RotationScheme.vertexString R v` of a rotation system `R` on
`G : SimpleGraph (Fin n)` at vertex `v`: if `v` has at least one neighbor, it lists the terminal
vertices of the cyclic `R.rot`-orbit starting at the dart `(v, w₁)` to the smallest neighbor `w₁`
of `v`; if `v` is isolated, it is `[]`. -/
noncomputable def RotationScheme.vertexString (R : G.RotationScheme) (v : Fin n) :
    List (Fin n) :=
  if h : (G.neighborSet v).toFinite.toFinset.Nonempty then
    let w₁ := (G.neighborSet v).toFinite.toFinset.min' h
    let d₁ : G.Dart := ⟨(v, w₁), (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h)⟩
    (List.range (Nat.card (G.neighborSet v))).map fun k ↦ ((R.rot ^ k) d₁).snd
  else
    []

lemma RotationScheme.vertexString_def (R : G.RotationScheme) (v : Fin n) :
    RotationScheme.vertexString R v =
      if h : (G.neighborSet v).toFinite.toFinset.Nonempty then
        let w₁ := (G.neighborSet v).toFinite.toFinset.min' h
        let d₁ : G.Dart := ⟨(v, w₁), (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h)⟩
        (List.range (Nat.card (G.neighborSet v))).map fun k ↦ ((R.rot ^ k) d₁).snd
      else
        [] := rfl

private lemma toFinset_neighborSet_eq [DecidableRel G.Adj] (v : Fin n) :
    (G.neighborSet v).toFinite.toFinset = G.neighborFinset v := by
  ext w; simp

private lemma natCard_neighborSet_eq_degree [DecidableRel G.Adj] (v : Fin n) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card (G.neighborSet v) (G.neighborSet v).toFinite,
    toFinset_neighborSet_eq, G.card_neighborFinset_eq_degree]

/-- Characterization of `RotationScheme.vertexString R v` in terms of `G.neighborFinset v` and
`G.degree v` when `G.Adj` is decidable. -/
theorem RotationScheme.vertexString_eq_neighborFinset [DecidableRel G.Adj] (R : G.RotationScheme)
    (v : Fin n) :
    RotationScheme.vertexString R v =
      if h : (G.neighborFinset v).Nonempty then
        let w₁ := (G.neighborFinset v).min' h
        let d₁ : G.Dart := ⟨(v, w₁), (G.mem_neighborFinset v w₁).mp (Finset.min'_mem _ h)⟩
        (List.range (G.degree v)).map fun k ↦ ((R.rot ^ k) d₁).snd
      else
        [] := by
  rw [RotationScheme.vertexString_def]
  have hfs := toFinset_neighborSet_eq (G := G) v
  have hdeg := natCard_neighborSet_eq_degree (G := G) v
  by_cases h : (G.neighborFinset v).Nonempty
  · have h' : (G.neighborSet v).toFinite.toFinset.Nonempty := hfs ▸ h
    simp only [h', h, ↓reduceDIte, hdeg]
    have hw : (G.neighborSet v).toFinite.toFinset.min' h' = (G.neighborFinset v).min' h := by
      congr 1
    have hd : (⟨(v, (G.neighborSet v).toFinite.toFinset.min' h'),
        (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h')⟩ : G.Dart) =
        ⟨(v, (G.neighborFinset v).min' h), (G.mem_neighborFinset v _).mp (Finset.min'_mem _ h)⟩ :=
      Dart.ext _ _ (Prod.ext rfl hw)
    rw [hd]
  · have h' : ¬ (G.neighborSet v).toFinite.toFinset.Nonempty := hfs ▸ h
    simp only [h', h, ↓reduceDIte]

/-- The length of `RotationScheme.vertexString R v` equals `Nat.card (G.neighborSet v)`. -/
theorem RotationScheme.length_vertexString (R : G.RotationScheme) (v : Fin n) :
    (RotationScheme.vertexString R v).length = Nat.card (G.neighborSet v) := by
  rw [RotationScheme.vertexString_def]
  split_ifs with h
  · rw [List.length_map, List.length_range]
  · have hemp : G.neighborSet v = ∅ :=
      Set.Finite.toFinset_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    rw [List.length_nil, hemp]
    exact Nat.card_of_isEmpty.symm

@[simp, grind =] lemma RotationScheme.length_vertexString_degree [DecidableRel G.Adj]
    (R : G.RotationScheme) (v : Fin n) :
    (RotationScheme.vertexString R v).length = G.degree v := by
  rw [RotationScheme.length_vertexString, natCard_neighborSet_eq_degree]

@[simp, grind =] theorem RotationScheme.vertexString_eq_nil_iff (R : G.RotationScheme)
    (v : Fin n) : RotationScheme.vertexString R v = [] ↔ ∀ w, ¬ G.Adj v w := by
  rw [← List.length_eq_zero_iff, RotationScheme.length_vertexString]
  refine ⟨fun h0 w hadj ↦ ?_, fun hiso ↦ ?_⟩
  · have : 0 < Nat.card (G.neighborSet v) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨w, hadj⟩⟩, inferInstance⟩
    omega
  · have : IsEmpty (G.neighborSet v) := ⟨fun ⟨w, hw⟩ ↦ hiso w hw⟩
    exact Nat.card_of_isEmpty

/-- When `v` has at least one neighbor, the head of `RotationScheme.vertexString R v` is the
minimum neighbor of `v` in `Fin n`. -/
theorem RotationScheme.head?_vertexString (R : G.RotationScheme) {v : Fin n}
    (h : (G.neighborSet v).Nonempty) :
    (RotationScheme.vertexString R v).head? =
      some ((G.neighborSet v).toFinite.toFinset.min'
        ((Set.Finite.toFinset_nonempty _).mpr h)) := by
  have hfs : (G.neighborSet v).toFinite.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty _).mpr h
  have hpos : 0 < Nat.card (G.neighborSet v) :=
    Nat.card_pos_iff.mpr ⟨h.to_subtype, inferInstance⟩
  rw [RotationScheme.vertexString_def]
  simp only [hfs, ↓reduceDIte]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨m, hm⟩
  rw [hm, List.range_succ_eq_map, List.map_cons, List.head?_cons, pow_zero, Equiv.Perm.one_apply]

/-- `neighborFinset` form of `RotationScheme.head?_vertexString` when `G.Adj` is decidable. -/
theorem RotationScheme.head?_vertexString_neighborFinset [DecidableRel G.Adj]
    (R : G.RotationScheme) {v : Fin n} (h : (G.neighborFinset v).Nonempty) :
    (RotationScheme.vertexString R v).head? = some ((G.neighborFinset v).min' h) := by
  obtain ⟨w, hw⟩ := h
  rw [RotationScheme.head?_vertexString R ⟨w, (G.mem_neighborFinset v w).mp hw⟩]
  have hfs := toFinset_neighborSet_eq (G := G) v
  congr 2

/-- `(RotationScheme.vertexString R v).head? = some w₁` if and only if `w₁` is the least neighbor
of `v`. -/
theorem RotationScheme.head?_vertexString_eq_some_iff (R : G.RotationScheme) (v w₁ : Fin n) :
    (RotationScheme.vertexString R v).head? = some w₁ ↔ G.Adj v w₁ ∧ ∀ w, G.Adj v w → w₁ ≤ w := by
  by_cases h : (G.neighborSet v).Nonempty
  · rw [RotationScheme.head?_vertexString R h, Option.some.injEq]
    set s := (G.neighborSet v).toFinite.toFinset
    have hs : s.Nonempty := (Set.Finite.toFinset_nonempty _).mpr h
    exact ⟨by rintro rfl; exact ⟨(Set.Finite.mem_toFinset _).mp (s.min'_mem hs),
        fun w hw ↦ s.min'_le w ((Set.Finite.mem_toFinset _).mpr hw)⟩,
      fun ⟨hadj, hle⟩ ↦ le_antisymm (s.min'_le w₁ ((Set.Finite.mem_toFinset _).mpr hadj))
        (hle _ ((Set.Finite.mem_toFinset _).mp (s.min'_mem hs)))⟩
  · rw [(RotationScheme.vertexString_eq_nil_iff R v).mpr fun w hw ↦ h ⟨w, hw⟩, List.head?_nil]
    simp only [reduceCtorEq, false_iff]; exact fun ⟨hadj, _⟩ ↦ h ⟨w₁, hadj⟩

/-- Every vertex string `RotationScheme.vertexString R v` is duplicate-free. -/
theorem RotationScheme.nodup_vertexString (R : G.RotationScheme) (v : Fin n) :
    (RotationScheme.vertexString R v).Nodup := by
  rw [RotationScheme.vertexString_def]
  split_ifs with h
  · set w₁ := (G.neighborSet v).toFinite.toFinset.min' h
    set d₁ : G.Dart := ⟨(v, w₁), (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h)⟩
    have hcard : Nat.card {d : G.Dart // d.fst = d₁.fst} = Nat.card (G.neighborSet v) :=
      natCard_outgoingDart_eq_neighborSet G v
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro i hi j hj hij
    rw [List.mem_range, ← hcard] at hi hj
    refine RotationScheme.rot_pow_injOn_outgoing R d₁ hi hj ?_
    exact Dart.ext _ _ (Prod.ext ((fst_rot_pow R d₁ i).trans (fst_rot_pow R d₁ j).symm) hij)
  · exact List.nodup_nil

@[simp, grind =] theorem RotationScheme.mem_vertexString_iff (R : G.RotationScheme)
    (v w : Fin n) : w ∈ RotationScheme.vertexString R v ↔ G.Adj v w := by
  rw [RotationScheme.vertexString_def]
  split_ifs with h
  · set w₁ := (G.neighborSet v).toFinite.toFinset.min' h
    set d₁ : G.Dart := ⟨(v, w₁), (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ h)⟩
    have hcard : Nat.card {d : G.Dart // d.fst = d₁.fst} = Nat.card (G.neighborSet v) :=
      natCard_outgoingDart_eq_neighborSet G v
    rw [List.mem_map]
    constructor
    · rintro ⟨k, -, rfl⟩
      have hadj : G.Adj ((R.rot ^ k) d₁).fst ((R.rot ^ k) d₁).snd := ((R.rot ^ k) d₁).adj
      rwa [fst_rot_pow R d₁ k] at hadj
    · intro hadj
      let d : G.Dart := ⟨(v, w), hadj⟩
      obtain ⟨k, ⟨hk_lt, hk_eq⟩, -⟩ :=
        RotationScheme.existsUnique_rot_pow_lt_outgoing R (d₀ := d₁) (d := d) rfl
      exact ⟨k, List.mem_range.mpr (hcard ▸ hk_lt), congrArg (fun x : G.Dart ↦ x.snd) hk_eq⟩
  · simp only [List.not_mem_nil, false_iff]
    intro hadj
    exact h ⟨w, (Set.Finite.mem_toFinset _).mpr hadj⟩

/-- Two rotation systems on `G` have the same vertex string at `v` if and only if their rotation
permutations agree on every outgoing dart starting at `v`. -/
theorem RotationScheme.vertexString_eq_iff_rot_eq (R₁ R₂ : G.RotationScheme) (v : Fin n) :
    RotationScheme.vertexString R₁ v = RotationScheme.vertexString R₂ v ↔
      ∀ d : G.Dart, d.fst = v → R₁.rot d = R₂.rot d := by
  constructor
  · intro hstr d hd
    have hadj : G.Adj v d.snd := by rw [← hd]; exact d.adj
    have hmem : d.snd ∈ (G.neighborSet v).toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr hadj
    have hne : (G.neighborSet v).toFinite.toFinset.Nonempty := ⟨d.snd, hmem⟩
    rw [RotationScheme.vertexString_def, RotationScheme.vertexString_def] at hstr
    simp only [hne, ↓reduceDIte] at hstr
    set w₁ := (G.neighborSet v).toFinite.toFinset.min' hne
    set d₁ : G.Dart := ⟨(v, w₁), (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ hne)⟩
    set L := Nat.card (G.neighborSet v)
    have hcard : Nat.card {e : G.Dart // e.fst = d₁.fst} = L :=
      natCard_outgoingDart_eq_neighborSet G v
    have hpow_le : ∀ k ≤ L, (R₁.rot ^ k) d₁ = (R₂.rot ^ k) d₁ := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [← hcard, RotationScheme.rot_pow_natCard_outgoing_eq_self R₁,
          RotationScheme.rot_pow_natCard_outgoing_eq_self R₂]
      · have hget := congrArg (fun l : List (Fin n) ↦ l[k]?) hstr
        rw [List.getElem?_map, List.getElem?_map,
          List.getElem?_range hlt, Option.map_some, Option.map_some, Option.some.injEq] at hget
        exact Dart.ext _ _ (Prod.ext ((fst_rot_pow R₁ d₁ k).trans (fst_rot_pow R₂ d₁ k).symm) hget)
    obtain ⟨k, ⟨hk_lt, hk_eq⟩, -⟩ :=
      RotationScheme.existsUnique_rot_pow_lt_outgoing R₁ (d₀ := d₁) (d := d) hd
    rw [hcard] at hk_lt
    have hk_eq₂ : (R₂.rot ^ k) d₁ = d := (hpow_le k hk_lt.le).symm.trans hk_eq
    calc R₁.rot d = (R₁.rot ^ (k + 1)) d₁ := by
          rw [← hk_eq, pow_succ', Equiv.Perm.mul_apply]
      _ = (R₂.rot ^ (k + 1)) d₁ := hpow_le (k + 1) (Nat.succ_le_of_lt hk_lt)
      _ = R₂.rot d := by rw [pow_succ', Equiv.Perm.mul_apply, hk_eq₂]
  · intro hrot
    rw [RotationScheme.vertexString_def, RotationScheme.vertexString_def]
    split_ifs with hne
    · set w₁ := (G.neighborSet v).toFinite.toFinset.min' hne
      set d₁ : G.Dart := ⟨(v, w₁), (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ hne)⟩
      have hpow : ∀ k, (R₁.rot ^ k) d₁ = (R₂.rot ^ k) d₁ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
          exact hrot _ (fst_rot_pow R₁ d₁ k)
      exact List.map_congr_left fun k _ ↦ congrArg (fun x : G.Dart ↦ x.snd) (hpow k)
    · rfl

/-- Local determination of `RotationScheme.vertexString (φ.mapRotationScheme R) v` along a graph
automorphism `φ`: if `R₁` and `R₂` agree on all outgoing darts at `φ.symm v`, then
`φ.mapRotationScheme R₁` and `φ.mapRotationScheme R₂` have identical vertex strings at `v`. -/
theorem Iso.vertexString_mapRotationScheme_congr (φ : G ≃g G) {R₁ R₂ : G.RotationScheme}
    {v : Fin n} (h : ∀ d : G.Dart, d.fst = φ.symm v → R₁.rot d = R₂.rot d) :
    RotationScheme.vertexString (φ.mapRotationScheme R₁) v =
      RotationScheme.vertexString (φ.mapRotationScheme R₂) v := by
  rw [RotationScheme.vertexString_eq_iff_rot_eq]
  intro d hd
  rw [Iso.rot_mapRotationScheme_apply, Iso.rot_mapRotationScheme_apply]
  exact congrArg φ.dartEquiv
    (h (φ.symm.dartEquiv d) (by rw [SimpleGraph.Iso.dartEquiv_fst, hd]))

/-- Orientation-preserving map string `RotationScheme.orientPresString R`, obtained by
concatenating `RotationScheme.vertexString R v` across all vertices `v ∈ List.finRange n` in
increasing order. -/
noncomputable def RotationScheme.orientPresString (R : G.RotationScheme) : List (Fin n) :=
  (List.finRange n).flatMap (RotationScheme.vertexString R)

lemma RotationScheme.orientPresString_def (R : G.RotationScheme) :
    RotationScheme.orientPresString R =
      (List.finRange n).flatMap (RotationScheme.vertexString R) := rfl

/-- Orientation-reversing map string `RotationScheme.orientRevString R`, defined as the
orientation-preserving map string of the global mirror reversal `R.rev`. -/
noncomputable def RotationScheme.orientRevString (R : G.RotationScheme) : List (Fin n) :=
  RotationScheme.orientPresString R.rev

lemma RotationScheme.orientRevString_def (R : G.RotationScheme) :
    RotationScheme.orientRevString R = RotationScheme.orientPresString R.rev := rfl

@[simp, grind =] lemma RotationScheme.orientRevString_rev (R : G.RotationScheme) :
    RotationScheme.orientRevString R.rev = RotationScheme.orientPresString R := by
  rw [RotationScheme.orientRevString_def, R.rev_rev]

/-- Unoriented map string `RotationScheme.mapString R`, defined as the lexicographical minimum of
`RotationScheme.orientPresString R` and `RotationScheme.orientRevString R`. -/
noncomputable def RotationScheme.mapString (R : G.RotationScheme) : List (Fin n) :=
  min (RotationScheme.orientPresString R) (RotationScheme.orientRevString R)

lemma RotationScheme.mapString_def (R : G.RotationScheme) :
    RotationScheme.mapString R =
      min (RotationScheme.orientPresString R) (RotationScheme.orientRevString R) := rfl

@[simp, grind =] lemma RotationScheme.mapString_rev (R : G.RotationScheme) :
    RotationScheme.mapString R.rev = RotationScheme.mapString R := by
  rw [RotationScheme.mapString_def, RotationScheme.mapString_def,
    RotationScheme.orientRevString_rev, ← RotationScheme.orientRevString_def, min_comm]

/-- On `SimpleGraph (Fin n)`, the sum of `Nat.card (G.neighborSet v)` over `v ∈ List.finRange n`
equals `2 * Nat.card G.edgeSet`. -/
theorem sum_natCard_neighborSet_eq_two_mul_edgeSet (G : SimpleGraph (Fin n)) :
    ((List.finRange n).map fun v ↦ Nat.card (G.neighborSet v)).sum = 2 * Nat.card G.edgeSet := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hsum_univ : ((List.finRange n).map fun v ↦ Nat.card (G.neighborSet v)).sum =
      ∑ v : Fin n, Nat.card {d : G.Dart // d.fst = v} := by
    rw [Fin.sum_univ_def]
    simp_rw [natCard_outgoingDart_eq_neighborSet]
  have hdart_sum : ∑ v : Fin n, Nat.card {d : G.Dart // d.fst = v} = Nat.card G.Dart := by
    have eSigma : (Σ v : Fin n, {d : G.Dart // d.fst = v}) ≃ G.Dart :=
      { toFun := fun ⟨_, d, _⟩ ↦ d
        invFun := fun d ↦ ⟨d.fst, d, rfl⟩
        left_inv := fun ⟨_, d, hd⟩ ↦ by subst hd; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr eSigma, Nat.card_sigma]
  have hdart_two : Nat.card G.Dart = 2 * Nat.card G.edgeSet := by
    let f : G.Dart → G.edgeSet × Bool := fun d ↦ (⟨d.edge, d.edge_mem⟩, decide (d.fst < d.snd))
    have hbij : Function.Bijective f := by
      refine ⟨fun d₁ d₂ h ↦ ?_, fun ⟨⟨e, he⟩, b⟩ ↦ ?_⟩
      · rcases (dart_edge_eq_iff d₁ d₂).mp (congrArg (Subtype.val ∘ Prod.fst) h) with rfl | rfl
        · rfl
        · exfalso
          have hlt_eq : decide (d₂.snd < d₂.fst) = decide (d₂.fst < d₂.snd) := congrArg Prod.snd h
          rcases lt_or_gt_of_ne d₂.fst_ne_snd with hlt | hlt <;> simp [hlt, asymm hlt] at hlt_eq
      · induction e using Sym2.ind with
        | _ u v =>
          rcases lt_or_gt_of_ne (G.ne_of_adj he) with hlt | hgt <;> cases b
          · exact ⟨⟨(v, u), he.symm⟩,
              Prod.ext (Subtype.ext Sym2.eq_swap) (decide_eq_false (asymm hlt))⟩
          · exact ⟨⟨(u, v), he⟩, Prod.ext rfl (decide_eq_true hlt)⟩
          · exact ⟨⟨(u, v), he⟩, Prod.ext rfl (decide_eq_false (asymm hgt))⟩
          · exact ⟨⟨(v, u), he.symm⟩,
              Prod.ext (Subtype.ext Sym2.eq_swap) (decide_eq_true hgt)⟩
    have hbool : Nat.card Bool = 2 := by simp
    rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, hbool, Nat.mul_comm]
  rw [hsum_univ, hdart_sum, hdart_two]

/-- The length of `RotationScheme.orientPresString R` equals the sum of neighbor counts across
`Fin n`. -/
theorem RotationScheme.length_orientPresString_eq_sum (R : G.RotationScheme) :
    (RotationScheme.orientPresString R).length =
      ((List.finRange n).map fun v ↦ Nat.card (G.neighborSet v)).sum := by
  rw [RotationScheme.orientPresString_def, List.length_flatMap]
  simp_rw [RotationScheme.length_vertexString]

/-- The length of `RotationScheme.orientPresString R` equals `2 * Nat.card G.edgeSet`. -/
theorem RotationScheme.length_orientPresString (R : G.RotationScheme) :
    (RotationScheme.orientPresString R).length = 2 * Nat.card G.edgeSet := by
  rw [RotationScheme.length_orientPresString_eq_sum, sum_natCard_neighborSet_eq_two_mul_edgeSet]

/-- The length of `RotationScheme.orientRevString R` equals `2 * Nat.card G.edgeSet`. -/
theorem RotationScheme.length_orientRevString (R : G.RotationScheme) :
    (RotationScheme.orientRevString R).length = 2 * Nat.card G.edgeSet :=
  RotationScheme.length_orientPresString R.rev

/-- The length of `RotationScheme.mapString R` equals `2 * Nat.card G.edgeSet`. -/
theorem RotationScheme.length_mapString (R : G.RotationScheme) :
    (RotationScheme.mapString R).length = 2 * Nat.card G.edgeSet := by
  rw [RotationScheme.mapString_def]
  rcases min_choice (RotationScheme.orientPresString R) (RotationScheme.orientRevString R) with
    h | h <;> rw [h]
  · exact RotationScheme.length_orientPresString R
  · exact RotationScheme.length_orientRevString R

private lemma flatMap_eq_iff_of_length_eq {α β : Type*} {L : List α} {f g : α → List β}
    (hlen : ∀ x ∈ L, (f x).length = (g x).length) :
    L.flatMap f = L.flatMap g ↔ ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp] at hlen ⊢
    constructor
    · intro heq
      obtain ⟨hhead, htail⟩ := List.append_inj heq hlen.1
      exact ⟨hhead, (ih hlen.2).mp htail⟩
    · rintro ⟨hhead, htail⟩
      rw [hhead, (ih hlen.2).mpr htail]

/-- The orientation-preserving map string `RotationScheme.orientPresString` uniquely determines the
rotation system on `G`. -/
theorem RotationScheme.orientPresString_injective :
    Function.Injective (RotationScheme.orientPresString (G := G)) := by
  intro R₁ R₂ heq
  rw [RotationScheme.orientPresString_def, RotationScheme.orientPresString_def,
    flatMap_eq_iff_of_length_eq
      (fun v _ ↦ (RotationScheme.length_vertexString R₁ v).trans
        (RotationScheme.length_vertexString R₂ v).symm)] at heq
  apply SimpleGraph.RotationScheme.ext
  apply Equiv.ext
  intro d
  exact (RotationScheme.vertexString_eq_iff_rot_eq R₁ R₂ d.fst).mp
    (heq d.fst (List.mem_finRange d.fst)) d rfl

@[simp, grind =] lemma RotationScheme.orientPresString_eq_iff (R₁ R₂ : G.RotationScheme) :
    RotationScheme.orientPresString R₁ = RotationScheme.orientPresString R₂ ↔ R₁ = R₂ :=
  RotationScheme.orientPresString_injective.eq_iff

/-- Two rotation systems on `G` have the same unoriented map string `RotationScheme.mapString` if
and only if they are equal or global reversals of one another. -/
theorem RotationScheme.mapString_eq_iff (R₁ R₂ : G.RotationScheme) :
    RotationScheme.mapString R₁ = RotationScheme.mapString R₂ ↔ R₁ = R₂ ∨ R₁ = R₂.rev := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [RotationScheme.mapString_def, RotationScheme.mapString_def] at h
    rcases min_choice (RotationScheme.orientPresString R₁) (RotationScheme.orientRevString R₁) with
        h₁ | h₁ <;>
      rcases min_choice (RotationScheme.orientPresString R₂) (RotationScheme.orientRevString R₂)
        with h₂ | h₂ <;>
      rw [h₁, h₂] at h
    · exact Or.inl (RotationScheme.orientPresString_injective h)
    · exact Or.inr (RotationScheme.orientPresString_injective h)
    · refine Or.inr ?_
      have hrev : R₁.rev = R₂ := RotationScheme.orientPresString_injective h
      rw [← hrev, R₁.rev_rev]
    · refine Or.inl ?_
      have hrev : R₁.rev = R₂.rev := RotationScheme.orientPresString_injective h
      rw [← R₁.rev_rev, hrev, R₂.rev_rev]
  · rintro (rfl | rfl)
    · rfl
    · exact RotationScheme.mapString_rev R₂

end MapStrings

/-! ### 3. Canonical String and Complete Invariance -/

section CanonicalString

/-- Graph isomorphisms from a finite graph form a finite type. -/
scoped instance instFiniteIso {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} : Finite (G ≃g H) :=
  Finite.of_injective (fun φ : G ≃g H ↦ (φ : V ≃ W)) fun _ _ h ↦
    DFunLike.coe_injective (funext fun v ↦ Equiv.congr_fun h v)

/-- The automorphism group `G ≃g G` of a graph on `Fin n` is a `Fintype`. -/
noncomputable scoped instance instFintypeAut {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype (G ≃g G) :=
  Fintype.ofFinite (G ≃g G)

section FixedGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Canonical map string `RotationScheme.canonicalString R` of a rotation system `R` on
`G : SimpleGraph (Fin n)`, defined as the lexicographical minimum of
`RotationScheme.mapString (φ.mapRotationScheme R)` over all graph automorphisms `φ : G ≃g G`. -/
noncomputable def RotationScheme.canonicalString (R : G.RotationScheme) : List (Fin n) :=
  (Finset.univ.image fun φ : G ≃g G ↦ RotationScheme.mapString (φ.mapRotationScheme R)).min'
    (Finset.univ_nonempty.image _)

lemma RotationScheme.canonicalString_def (R : G.RotationScheme) :
    RotationScheme.canonicalString R =
      (Finset.univ.image fun φ : G ≃g G ↦ RotationScheme.mapString (φ.mapRotationScheme R)).min'
        (Finset.univ_nonempty.image _) := rfl

/-- `RotationScheme.canonicalString R` is bounded above by
`RotationScheme.mapString (φ.mapRotationScheme R)` for every graph automorphism `φ : G ≃g G`. -/
theorem RotationScheme.canonicalString_le_mapString_mapRotationScheme (R : G.RotationScheme)
    (φ : G ≃g G) :
    RotationScheme.canonicalString R ≤ RotationScheme.mapString (φ.mapRotationScheme R) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ φ))

/-- `RotationScheme.canonicalString R` is bounded above by `RotationScheme.mapString R`. -/
theorem RotationScheme.canonicalString_le_mapString (R : G.RotationScheme) :
    RotationScheme.canonicalString R ≤ RotationScheme.mapString R := by
  simpa using RotationScheme.canonicalString_le_mapString_mapRotationScheme R SimpleGraph.Iso.refl

/-- There exists a graph automorphism `φ : G ≃g G` attaining
`RotationScheme.mapString (φ.mapRotationScheme R) = RotationScheme.canonicalString R`. -/
theorem RotationScheme.exists_aut_mapString_eq_canonicalString (R : G.RotationScheme) :
    ∃ φ : G ≃g G,
      RotationScheme.mapString (φ.mapRotationScheme R) = RotationScheme.canonicalString R := by
  obtain ⟨φ, -, hφ⟩ := Finset.mem_image.mp (Finset.min'_mem
    (Finset.univ.image fun φ : G ≃g G ↦ RotationScheme.mapString (φ.mapRotationScheme R))
    (Finset.univ_nonempty.image _))
  exact ⟨φ, hφ⟩

/-- The length of `RotationScheme.canonicalString R` equals `2 * Nat.card G.edgeSet`. -/
theorem RotationScheme.length_canonicalString (R : G.RotationScheme) :
    (RotationScheme.canonicalString R).length = 2 * Nat.card G.edgeSet := by
  obtain ⟨φ, hφ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R
  rw [← hφ, RotationScheme.length_mapString (φ.mapRotationScheme R)]

@[simp, grind =] lemma RotationScheme.canonicalString_rev (R : G.RotationScheme) :
    RotationScheme.canonicalString R.rev = RotationScheme.canonicalString R := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R
    have hle := RotationScheme.canonicalString_le_mapString_mapRotationScheme R.rev φ
    rwa [← Iso.rev_mapRotationScheme, RotationScheme.mapString_rev, hφ] at hle
  · obtain ⟨φ, hφ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R.rev
    rw [← hφ, ← Iso.rev_mapRotationScheme, RotationScheme.mapString_rev]
    exact RotationScheme.canonicalString_le_mapString_mapRotationScheme R φ

@[simp, grind =] lemma Iso.canonicalString_mapRotationScheme (φ : G ≃g G) (R : G.RotationScheme) :
    RotationScheme.canonicalString (φ.mapRotationScheme R) = RotationScheme.canonicalString R := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ψ, hψ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R
    have hmul := RotationScheme.canonicalString_le_mapString_mapRotationScheme
      (φ.mapRotationScheme R) (ψ * φ⁻¹)
    rwa [← Iso.mul_mapRotationScheme, mul_assoc, inv_mul_cancel, mul_one, hψ] at hmul
  · obtain ⟨ψ, hψ⟩ :=
      RotationScheme.exists_aut_mapString_eq_canonicalString (φ.mapRotationScheme R)
    rw [← hψ, ← Iso.mul_mapRotationScheme]
    exact RotationScheme.canonicalString_le_mapString_mapRotationScheme R (ψ * φ)

/-- **Complete map-isomorphism invariance of the canonical string**: two rotation systems on the
same graph `G : SimpleGraph (Fin n)` have equal canonical strings if and only if they are
map-isomorphic. -/
theorem RotationScheme.canonicalString_eq_iff_isMapIso (R R' : G.RotationScheme) :
    RotationScheme.canonicalString R = RotationScheme.canonicalString R' ↔
      RotationScheme.IsMapIso R R' := by
  refine ⟨fun heq ↦ ?_, fun hiso ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R
    obtain ⟨ψ, hψ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R'
    have hR : RotationScheme.IsMapIso R (φ.mapRotationScheme R) :=
      ⟨φ, Or.inl (RotationScheme.IsOrientPresIso.mapRotationScheme_self φ R)⟩
    have hR' : RotationScheme.IsMapIso (ψ.mapRotationScheme R') R' := RotationScheme.IsMapIso.symm
      ⟨ψ, Or.inl (RotationScheme.IsOrientPresIso.mapRotationScheme_self ψ R')⟩
    rcases (RotationScheme.mapString_eq_iff (φ.mapRotationScheme R)
        (ψ.mapRotationScheme R')).mp (hφ.trans (heq.trans hψ.symm)) with hsame | hrev
    · exact hR.trans (hsame ▸ hR')
    · rw [hrev] at hR; exact (hR.trans (RotationScheme.IsMapIso.rev_self _).symm).trans hR'
  · obtain ⟨φ, rfl | rfl⟩ := (RotationScheme.isMapIso_iff_aut_orbit R R').mp hiso
    · exact (Iso.canonicalString_mapRotationScheme φ R).symm
    · rw [RotationScheme.canonicalString_rev, Iso.canonicalString_mapRotationScheme]
end FixedGraph
end CanonicalString

/-! ### 4. Canonical Representatives -/

section CanonicalRep

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A rotation system `R` on `G : SimpleGraph (Fin n)` is a *canonical representative* of its
map-isomorphism class if its unoriented map string equals its canonical string. -/
def RotationScheme.IsCanonicalRep (R : G.RotationScheme) : Prop :=
  RotationScheme.mapString R = RotationScheme.canonicalString R

lemma RotationScheme.isCanonicalRep_def (R : G.RotationScheme) :
    RotationScheme.IsCanonicalRep R ↔
      RotationScheme.mapString R = RotationScheme.canonicalString R := Iff.rfl

/-- `R` is a canonical representative of its map-isomorphism class if and only if no graph
automorphism `φ : G ≃g G` yields a lexicographically smaller map string than
`RotationScheme.mapString R`. -/
theorem RotationScheme.isCanonicalRep_iff_forall_le (R : G.RotationScheme) :
    RotationScheme.IsCanonicalRep R ↔
      ∀ φ : G ≃g G,
        RotationScheme.mapString R ≤ RotationScheme.mapString (φ.mapRotationScheme R) := by
  rw [RotationScheme.isCanonicalRep_def]
  refine ⟨fun h φ ↦ h ▸ RotationScheme.canonicalString_le_mapString_mapRotationScheme R φ,
    fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R
  exact le_antisymm (hφ ▸ h φ) (RotationScheme.canonicalString_le_mapString R)

@[simp, grind =] theorem RotationScheme.isCanonicalRep_rev_iff (R : G.RotationScheme) :
    RotationScheme.IsCanonicalRep R.rev ↔ RotationScheme.IsCanonicalRep R := by
  rw [RotationScheme.isCanonicalRep_def, RotationScheme.isCanonicalRep_def,
    RotationScheme.mapString_rev, RotationScheme.canonicalString_rev]

/-- Every map-isomorphism class on `G` contains a canonical representative. -/
theorem RotationScheme.exists_isCanonicalRep_isMapIso (R : G.RotationScheme) :
    ∃ R₀ : G.RotationScheme, RotationScheme.IsCanonicalRep R₀ ∧ RotationScheme.IsMapIso R R₀ := by
  obtain ⟨φ, hφ⟩ := RotationScheme.exists_aut_mapString_eq_canonicalString R
  exact ⟨φ.mapRotationScheme R,
    (Iso.canonicalString_mapRotationScheme φ R).trans hφ.symm |>.symm,
    ⟨φ, Or.inl (RotationScheme.IsOrientPresIso.mapRotationScheme_self φ R)⟩⟩

/-- Any two map-isomorphic canonical representatives on `G` are either equal or global mirror
reversals of one another. -/
theorem RotationScheme.IsCanonicalRep.eq_or_eq_rev_of_isMapIso {R₁ R₂ : G.RotationScheme}
    (h₁ : RotationScheme.IsCanonicalRep R₁) (h₂ : RotationScheme.IsCanonicalRep R₂)
    (hiso : RotationScheme.IsMapIso R₁ R₂) :
    R₁ = R₂ ∨ R₁ = R₂.rev :=
  (RotationScheme.mapString_eq_iff R₁ R₂).mp <| by
    rw [h₁, h₂, (RotationScheme.canonicalString_eq_iff_isMapIso R₁ R₂).mpr hiso]

/-- If a graph automorphism `φ : G ≃g G` is not a map automorphism of `R`, then `R` and
`φ.mapRotationScheme R` cannot both be canonical representatives. -/
theorem RotationScheme.not_isCanonicalRep_or_map_of_not_mem_mapAutSubgroup
    {R : G.RotationScheme} {φ : G ≃g G} (hφ : φ ∉ RotationScheme.mapAutSubgroup R) :
    ¬ RotationScheme.IsCanonicalRep R ∨
      ¬ RotationScheme.IsCanonicalRep (φ.mapRotationScheme R) := by
  by_contra hboth; push Not at hboth
  have hiso : RotationScheme.IsMapIso (φ.mapRotationScheme R) R :=
    RotationScheme.IsMapIso.symm ⟨φ, Or.inl (RotationScheme.IsOrientPresIso.mapRotationScheme_self
      φ R)⟩
  apply hφ
  rw [RotationScheme.mem_mapAutSubgroup_iff, RotationScheme.isMapIsoWith_iff_mapRotationScheme]
  rcases hboth.2.eq_or_eq_rev_of_isMapIso hboth.1 hiso with heq | hrev
  · exact Or.inl heq
  · exact Or.inr (by simpa using congrArg SimpleGraph.RotationScheme.rev hrev)

/-- If the underlying graph `G` has a trivial automorphism group (`Subsingleton (G ≃g G)`), then
every rotation system on `G` is a canonical representative of its map-isomorphism class. -/
theorem RotationScheme.isCanonicalRep_of_subsingleton_aut [Subsingleton (G ≃g G)]
    (R : G.RotationScheme) : RotationScheme.IsCanonicalRep R :=
  (RotationScheme.isCanonicalRep_iff_forall_le R).mpr fun φ ↦ by
    rw [Subsingleton.elim φ SimpleGraph.Iso.refl, Iso.mapRotationScheme_refl]

/-- Every genus-0 planar rotation system on a 3-connected graph `G : SimpleGraph (Fin n)` is a
canonical representative of its map-isomorphism class, because every graph automorphism of `G`
either preserves or globally reverses the unique planar embedding. -/
theorem IsPlanarMap.isCanonicalRep_of_threeConnected (h3 : G.IsVertexConnected 3)
    {R : G.RotationScheme} (hP : IsPlanarMap R) : RotationScheme.IsCanonicalRep R :=
  (RotationScheme.isCanonicalRep_iff_forall_le R).mpr fun φ ↦ by
    rcases hP.eq_or_eq_rev_of_threeConnected h3 (φ.isPlanarMap_mapRotationScheme.mpr hP) with
      heq | hrev
    · rw [heq]
    · rw [hrev, RotationScheme.mapString_rev]

private def k4SampleNext : Fin 4 → Fin 4 → Fin 4
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 2 | 1, 2 => 3 | 1, 3 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0
  | _, x => x

private lemma k4SampleNext_ne : ∀ v w : Fin 4, w ≠ v → k4SampleNext v w ≠ v := by decide
private lemma k4SampleNext_iter3 :
    ∀ v w : Fin 4, k4SampleNext v (k4SampleNext v (k4SampleNext v w)) = w := by decide
private lemma k4SampleNext_orbit : ∀ v w₁ w₂ : Fin 4, w₁ ≠ v → w₂ ≠ v →
    w₂ = w₁ ∨ w₂ = k4SampleNext v w₁ ∨ w₂ = k4SampleNext v (k4SampleNext v w₁) := by decide

private def k4SampleRot : (⊤ : SimpleGraph (Fin 4)).RotationScheme where
  rot :=
    { toFun := fun d ↦ ⟨(d.fst, k4SampleNext d.fst d.snd),
        (k4SampleNext_ne d.fst d.snd d.adj.symm).symm⟩
      invFun := fun d ↦ ⟨(d.fst, k4SampleNext d.fst (k4SampleNext d.fst d.snd)),
        (k4SampleNext_ne d.fst _ (k4SampleNext_ne d.fst d.snd d.adj.symm)).symm⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (k4SampleNext_iter3 d.fst d.snd))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (k4SampleNext_iter3 d.fst d.snd)) }
  fst_rot _ := rfl
  sameCycle_of_fst_eq {d₁ d₂} hfst := by
    rcases k4SampleNext_orbit d₁.fst d₁.snd d₂.snd d₁.adj.symm (hfst ▸ d₂.adj.symm) with
      heq | heq | heq
    · exact ⟨0, Dart.ext _ _ (Prod.ext hfst heq.symm)⟩
    · exact ⟨1, Dart.ext _ _ (Prod.ext hfst heq.symm)⟩
    · refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Equiv.Perm.mul_apply]; exact Dart.ext _ _ (Prod.ext hfst heq.symm)

/-- There exists a connected graph on `Fin 4` with nontrivial automorphism group admitting a
rotation system that is not a canonical representative of its map-isomorphism class. -/
theorem exists_connected_not_isCanonicalRep :
    ∃ (G : SimpleGraph (Fin 4)) (R : G.RotationScheme),
      G.Connected ∧ Nontrivial (G ≃g G) ∧ ¬ RotationScheme.IsCanonicalRep R := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hconn : G.Connected :=
    ⟨fun u v ↦ if huv : u = v then huv ▸ Reachable.rfl else Adj.reachable huv⟩
  let φ : G ≃g G := ⟨Equiv.swap (1 : Fin 4) 2, (Equiv.swap (1 : Fin 4) 2).injective.ne_iff⟩
  have hnt : Nontrivial (G ≃g G) := ⟨⟨φ, SimpleGraph.Iso.refl, fun h ↦ by
    have h1 : Equiv.swap (1 : Fin 4) 2 1 = 1 := DFunLike.congr_fun h 1
    revert h1; decide⟩⟩
  have hnot_aut : φ ∉ RotationScheme.mapAutSubgroup k4SampleRot := by
    rw [RotationScheme.mem_mapAutSubgroup_iff, RotationScheme.isMapIsoWith_def, not_or]
    refine ⟨fun hpres ↦ ?_, fun hrev ↦ ?_⟩
    · have hval : k4SampleNext 0 2 = Equiv.swap (1 : Fin 4) 2 (k4SampleNext 0 1) :=
        congrArg (·.snd) (hpres ⟨(0, 1), by decide⟩)
      revert hval; decide
    · have hval :
          k4SampleNext 2 0 = Equiv.swap (1 : Fin 4) 2 (k4SampleNext 1 (k4SampleNext 1 0)) :=
        congrArg (·.snd) (hrev ⟨(1, 0), by decide⟩)
      revert hval; decide
  rcases RotationScheme.not_isCanonicalRep_or_map_of_not_mem_mapAutSubgroup hnot_aut with h₀ | h₁
  · exact ⟨G, k4SampleRot, hconn, hnt, h₀⟩
  · exact ⟨G, φ.mapRotationScheme k4SampleRot, hconn, hnt, h₁⟩

end CanonicalRep

/-! ### 5. Three-Dart Initial Cyclic Orientation and Orderly Generation -/

section OrderlyGeneration

/-- `RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃` holds when `d₂` strictly precedes `d₃` among
positive iterates `(R.rot ^ k) d₁` (`0 < k₂ < k₃ < Nat.card {d : G.Dart // d.fst = d₁.fst}`). -/
def RotationScheme.RespectsThreeDartOrder {V : Type*} {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ d₂ d₃ : G.Dart) : Prop :=
  ∃ k₂ k₃ : ℕ, 0 < k₂ ∧ k₂ < k₃ ∧ k₃ < Nat.card {d : G.Dart // d.fst = d₁.fst} ∧
    (R.rot ^ k₂) d₁ = d₂ ∧ (R.rot ^ k₃) d₁ = d₃

lemma RotationScheme.respectsThreeDartOrder_def {V : Type*} {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ d₂ d₃ : G.Dart) :
    RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ↔
      ∃ k₂ k₃ : ℕ, 0 < k₂ ∧ k₂ < k₃ ∧ k₃ < Nat.card {d : G.Dart // d.fst = d₁.fst} ∧
        (R.rot ^ k₂) d₁ = d₂ ∧ (R.rot ^ k₃) d₁ = d₃ := Iff.rfl

/-- Characterization of `RotationScheme.RespectsThreeDartOrder` at any given orbit indices `k₂, k₃`
below the outgoing degree of `d₁.fst`. -/
theorem RotationScheme.respectsThreeDartOrder_iff_of_pow_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (R : G.RotationScheme) {d₁ d₂ d₃ : G.Dart} {k₂ k₃ : ℕ}
    (hk₂ : k₂ < Nat.card {d : G.Dart // d.fst = d₁.fst})
    (hk₃ : k₃ < Nat.card {d : G.Dart // d.fst = d₁.fst})
    (heq₂ : (R.rot ^ k₂) d₁ = d₂) (heq₃ : (R.rot ^ k₃) d₁ = d₃) :
    RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ↔ 0 < k₂ ∧ k₂ < k₃ := by
  rw [RotationScheme.respectsThreeDartOrder_def]
  refine ⟨?_, fun ⟨hk₂_pos, hlt⟩ ↦ ⟨k₂, k₃, hk₂_pos, hlt, hk₃, heq₂, heq₃⟩⟩
  rintro ⟨j₂, j₃, hj₂_pos, hj_lt, hj₃_lt, hj₂_eq, hj₃_eq⟩
  obtain rfl : j₂ = k₂ := RotationScheme.rot_pow_injOn_outgoing R d₁ (hj_lt.trans hj₃_lt) hk₂
    (hj₂_eq.trans heq₂.symm)
  obtain rfl : j₃ = k₃ := RotationScheme.rot_pow_injOn_outgoing R d₁ hj₃_lt hk₃
    (hj₃_eq.trans heq₃.symm)
  exact ⟨hj₂_pos, hj_lt⟩

/-- **Exact three-dart orientation dichotomy**: for three pairwise distinct outgoing darts
`d₁, d₂, d₃` sharing a common source vertex on a finite graph, `R.rev` respects the cyclic order
`(d₁, d₂, d₃)` if and only if `R` does not. -/
theorem RotationScheme.respectsThreeDartOrder_rev_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) :
    RotationScheme.RespectsThreeDartOrder R.rev d₁ d₂ d₃ ↔
      ¬ RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ := by
  set L := Nat.card {d : G.Dart // d.fst = d₁.fst}
  obtain ⟨k₂, ⟨hk₂_lt, hk₂_eq⟩, -⟩ :=
    RotationScheme.existsUnique_rot_pow_lt_outgoing R hfst₂.symm
  obtain ⟨k₃, ⟨hk₃_lt, hk₃_eq⟩, -⟩ :=
    RotationScheme.existsUnique_rot_pow_lt_outgoing R hfst₃.symm
  have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero fun h0 ↦ h₁₂ (by simpa [h0] using hk₂_eq)
  have hk₃_pos : 0 < k₃ := Nat.pos_of_ne_zero fun h0 ↦ h₁₃ (by simpa [h0] using hk₃_eq)
  have hk_ne : k₂ ≠ k₃ := fun h ↦ h₂₃ (hk₂_eq.symm.trans (h ▸ hk₃_eq))
  have hrev_pow : ∀ {k : ℕ} {d : G.Dart}, k ≤ L → (R.rot ^ k) d₁ = d →
      (R.rev.rot ^ (L - k)) d₁ = d := fun {k d} hk hd ↦ by
    rw [SimpleGraph.RotationScheme.rev_rot, inv_pow, Equiv.Perm.inv_def]
    exact (R.rot ^ (L - k)).injective (by
      rw [Equiv.apply_symm_apply, ← hd, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel hk, RotationScheme.rot_pow_natCard_outgoing_eq_self R])
  have hL₂_lt : L - k₂ < L := Nat.sub_lt (hk₂_pos.trans_le hk₂_lt.le) hk₂_pos
  have hL₃_lt : L - k₃ < L := Nat.sub_lt (hk₃_pos.trans_le hk₃_lt.le) hk₃_pos
  rw [RotationScheme.respectsThreeDartOrder_iff_of_pow_eq R hk₂_lt hk₃_lt hk₂_eq hk₃_eq,
    RotationScheme.respectsThreeDartOrder_iff_of_pow_eq R.rev hL₂_lt hL₃_lt
      (hrev_pow hk₂_lt.le hk₂_eq) (hrev_pow hk₃_lt.le hk₃_eq)]
  have := Nat.sub_pos_of_lt hk₂_lt; omega

/-- Whenever a finite graph has three pairwise distinct outgoing darts at a common vertex, no
rotation system equals its global reversal. -/
theorem RotationScheme.rev_ne_self_of_three_darts {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {d₁ d₂ d₃ : G.Dart} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) : R.rev ≠ R := fun heq ↦
  iff_not_self (heq ▸ RotationScheme.respectsThreeDartOrder_rev_iff R h₁₂ h₁₃ h₂₃ hfst₂ hfst₃)

/-- If `G : SimpleGraph (Fin n)` has a vertex of degree at least `3`, every map-isomorphism class
`c : MapIsoClass G` contains exactly `2` canonical representatives (a rotation system and its
mirror reversal). -/
theorem ncard_isCanonicalRep_in_mapIsoClass {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hdeg : ∃ v : Fin n, 3 ≤ G.degree v) (c : MapIsoClass G) :
    {R : G.RotationScheme | ⟦R⟧ = c ∧ RotationScheme.IsCanonicalRep R}.ncard = 2 := by
  obtain ⟨v, hv⟩ := hdeg
  rw [← G.card_neighborFinset_eq_degree] at hv
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < (G.neighborFinset v).card)
  let d₁ : G.Dart := ⟨(v, w₁), (G.mem_neighborFinset v w₁).mp hw₁⟩
  let d₂ : G.Dart := ⟨(v, w₂), (G.mem_neighborFinset v w₂).mp hw₂⟩
  let d₃ : G.Dart := ⟨(v, w₃), (G.mem_neighborFinset v w₃).mp hw₃⟩
  have hd₁₂ : d₁ ≠ d₂ := fun h ↦ h₁₂ (congrArg (·.snd) h)
  have hd₁₃ : d₁ ≠ d₃ := fun h ↦ h₁₃ (congrArg (·.snd) h)
  have hd₂₃ : d₂ ≠ d₃ := fun h ↦ h₂₃ (congrArg (·.snd) h)
  refine Quotient.inductionOn c fun R ↦ ?_
  obtain ⟨R₀, hR₀_can, hR₀_iso⟩ := RotationScheme.exists_isCanonicalRep_isMapIso R
  have hset : {R' : G.RotationScheme |
        (⟦R'⟧ : MapIsoClass G) = ⟦R⟧ ∧ RotationScheme.IsCanonicalRep R'} =
      {R₀, R₀.rev} := by
    ext R'; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hq, hcan⟩ ↦ hcan.eq_or_eq_rev_of_isMapIso hR₀_can ((Quotient.exact hq).trans
      hR₀_iso), by rintro (rfl | rfl); exacts [⟨Quotient.sound hR₀_iso.symm, hR₀_can⟩,
        ⟨Quotient.sound (hR₀_iso.trans (RotationScheme.IsMapIso.rev_self R₀)).symm,
          (RotationScheme.isCanonicalRep_rev_iff R₀).mpr hR₀_can⟩]⟩
  rw [hset]
  exact Set.ncard_pair (RotationScheme.rev_ne_self_of_three_darts R₀ hd₁₂ hd₁₃ hd₂₃ rfl rfl).symm

section FixedThreeDarts

variable {n : ℕ} {G : SimpleGraph (Fin n)} {d₁ d₂ d₃ : G.Dart}

/-- Quotient projection `R ↦ ⟦R.1⟧` is bijective from canonical representatives respecting a
three-dart initial cyclic order onto `MapIsoClass G`. -/
theorem bijective_quotientMk_orderlyGeneration (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) :
    Function.Bijective
      (fun R : {R : G.RotationScheme //
          RotationScheme.IsCanonicalRep R ∧ RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃} ↦
        (Quotient.mk (mapIsoSetoid G) R.1 : MapIsoClass G)) := by
  refine ⟨fun R₁ R₂ hq ↦ ?_, fun c ↦ Quotient.inductionOn c fun R ↦ ?_⟩
  · have hiso : RotationScheme.IsMapIso R₁.1 R₂.1 := Quotient.exact hq
    rcases R₁.2.1.eq_or_eq_rev_of_isMapIso R₂.2.1 hiso with heq | hrev
    · exact Subtype.ext heq
    · exfalso
      have hord := R₁.2.2
      rw [hrev, RotationScheme.respectsThreeDartOrder_rev_iff R₂.1 h₁₂ h₁₃ h₂₃ hfst₂ hfst₃] at hord
      exact hord R₂.2.2
  · obtain ⟨R₀, hcan, hiso⟩ := RotationScheme.exists_isCanonicalRep_isMapIso R
    by_cases hord : RotationScheme.RespectsThreeDartOrder R₀ d₁ d₂ d₃
    · exact ⟨⟨R₀, hcan, hord⟩, Quotient.sound hiso.symm⟩
    · have hord_rev : RotationScheme.RespectsThreeDartOrder R₀.rev d₁ d₂ d₃ :=
        (RotationScheme.respectsThreeDartOrder_rev_iff R₀ h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).mpr hord
      exact ⟨⟨R₀.rev, (RotationScheme.isCanonicalRep_rev_iff R₀).mpr hcan, hord_rev⟩,
        Quotient.sound (hiso.trans (RotationScheme.IsMapIso.rev_self R₀)).symm⟩

/-- **Orderly generation bijection**: fixing three pairwise distinct outgoing darts `d₁, d₂, d₃`
at a common vertex of `G : SimpleGraph (Fin n)`, canonical representatives respecting the initial
cyclic order `(d₁, d₂, d₃)` are in canonical bijection with map-isomorphism classes `MapIsoClass G`
via `R ↦ ⟦R.1⟧`. -/
noncomputable def orderlyGenerationEquiv (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) :
    {R : G.RotationScheme //
        RotationScheme.IsCanonicalRep R ∧ RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃} ≃
      MapIsoClass G :=
  Equiv.ofBijective (fun R ↦ Quotient.mk (mapIsoSetoid G) R.1)
    (bijective_quotientMk_orderlyGeneration h₁₂ h₁₃ h₂₃ hfst₂ hfst₃)

lemma orderlyGenerationEquiv_def (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) :
    orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ =
      Equiv.ofBijective (fun R ↦ Quotient.mk (mapIsoSetoid G) R.1)
        (bijective_quotientMk_orderlyGeneration h₁₂ h₁₃ h₂₃ hfst₂ hfst₃) := rfl

@[simp, grind =] lemma orderlyGenerationEquiv_apply (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃)
    (h₂₃ : d₂ ≠ d₃) (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst)
    (R : {R : G.RotationScheme //
      RotationScheme.IsCanonicalRep R ∧ RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃}) :
    orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ R = Quotient.mk (mapIsoSetoid G) R.1 := rfl

/-- Orderly generation bijection restricted to fibers of any map-isomorphism invariant
(`invC ⟦R⟧ = invR R`). -/
noncomputable def orderlyGenerationInvariantEquiv (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) {α : Type*}
    (invR : G.RotationScheme → α) (invC : MapIsoClass G → α)
    (hinv : ∀ R, invC (Quotient.mk (mapIsoSetoid G) R) = invR R) (a : α) :
    {R : G.RotationScheme // RotationScheme.IsCanonicalRep R ∧
        RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a} ≃
      {c : MapIsoClass G // invC c = a} where
  toFun R := ⟨orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ ⟨R.1, R.2.1, R.2.2.1⟩,
    (hinv R.1).trans R.2.2.2⟩
  invFun c := let R := (orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).symm c.1
    ⟨R.1, R.2.1, R.2.2, (hinv R.1).symm.trans <|
      (congrArg invC ((orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).apply_symm_apply c.1)).trans
        c.2⟩
  left_inv R := by
    have h : ((orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).symm
        (orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ ⟨R.1, R.2.1, R.2.2.1⟩)).1 = R.1 :=
      congrArg (·.1)
        ((orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).symm_apply_apply ⟨R.1, R.2.1, R.2.2.1⟩)
    exact Subtype.ext h
  right_inv c := Subtype.ext <|
    (orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).apply_symm_apply c.1

lemma orderlyGenerationInvariantEquiv_def (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) {α : Type*}
    (invR : G.RotationScheme → α) (invC : MapIsoClass G → α)
    (hinv : ∀ R, invC (Quotient.mk (mapIsoSetoid G) R) = invR R) (a : α)
    (R : {R : G.RotationScheme // RotationScheme.IsCanonicalRep R ∧
      RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ invR R = a}) :
    orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ invR invC hinv a R =
      ⟨Quotient.mk (mapIsoSetoid G) R.1, (hinv R.1).trans R.2.2.2⟩ := rfl

/-- **Prescribed-genus orderly generation bijection**: canonical representatives of genus `g`
respecting the initial cyclic order `(d₁, d₂, d₃)` are in canonical bijection with genus-`g`
map-isomorphism classes `{c : MapIsoClass G // c.genus = g}`. -/
noncomputable def orderlyGenerationGenusEquiv (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (g : ℕ) :
    {R : G.RotationScheme // RotationScheme.IsCanonicalRep R ∧
        RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ RotationScheme.genus R = g} ≃
      {c : MapIsoClass G // c.genus = g} :=
  orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃
    RotationScheme.genus MapIsoClass.genus MapIsoClass.genus_mk g

lemma orderlyGenerationGenusEquiv_def (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (g : ℕ) :
    orderlyGenerationGenusEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ g =
      orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃
        RotationScheme.genus MapIsoClass.genus MapIsoClass.genus_mk g := rfl

@[simp, grind =] lemma orderlyGenerationGenusEquiv_val (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃)
    (h₂₃ : d₂ ≠ d₃) (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (g : ℕ)
    (R : {R : G.RotationScheme // RotationScheme.IsCanonicalRep R ∧
      RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ RotationScheme.genus R = g}) :
    (orderlyGenerationGenusEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ g R).1 =
      Quotient.mk (mapIsoSetoid G) R.1 := rfl

@[simp, grind =] lemma orderlyGenerationGenusEquiv_symm_val (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃)
    (h₂₃ : d₂ ≠ d₃) (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (g : ℕ)
    (c : {c : MapIsoClass G // c.genus = g}) :
    ((orderlyGenerationGenusEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ g).symm c).1 =
      ((orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).symm c.1).1 := rfl

/-- **Prescribed-face-count orderly generation bijection**: canonical representatives with
`faceCount = f` respecting the initial cyclic order `(d₁, d₂, d₃)` are in canonical bijection with
`{c : MapIsoClass G // c.faceCount = f}`. -/
noncomputable def orderlyGenerationFaceCountEquiv (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (f : ℕ) :
    {R : G.RotationScheme // RotationScheme.IsCanonicalRep R ∧
        RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ R.faceCount = f} ≃
      {c : MapIsoClass G // c.faceCount = f} :=
  orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃
    SimpleGraph.RotationScheme.faceCount MapIsoClass.faceCount MapIsoClass.faceCount_mk f

lemma orderlyGenerationFaceCountEquiv_def (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (f : ℕ) :
    orderlyGenerationFaceCountEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ f =
      orderlyGenerationInvariantEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃
        SimpleGraph.RotationScheme.faceCount MapIsoClass.faceCount MapIsoClass.faceCount_mk f := rfl

@[simp, grind =] lemma orderlyGenerationFaceCountEquiv_val (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃)
    (h₂₃ : d₂ ≠ d₃) (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (f : ℕ)
    (R : {R : G.RotationScheme // RotationScheme.IsCanonicalRep R ∧
      RotationScheme.RespectsThreeDartOrder R d₁ d₂ d₃ ∧ R.faceCount = f}) :
    (orderlyGenerationFaceCountEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ f R).1 =
      Quotient.mk (mapIsoSetoid G) R.1 := rfl

@[simp, grind =] lemma orderlyGenerationFaceCountEquiv_symm_val (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃)
    (h₂₃ : d₂ ≠ d₃) (hfst₂ : d₁.fst = d₂.fst) (hfst₃ : d₁.fst = d₃.fst) (f : ℕ)
    (c : {c : MapIsoClass G // c.faceCount = f}) :
    ((orderlyGenerationFaceCountEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃ f).symm c).1 =
      ((orderlyGenerationEquiv h₁₂ h₁₃ h₂₃ hfst₂ hfst₃).symm c.1).1 := rfl
end FixedThreeDarts
end OrderlyGeneration
end Papers.arxiv_2408_16512
