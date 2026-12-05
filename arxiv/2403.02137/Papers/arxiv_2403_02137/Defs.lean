module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Algebra.BigOperators.Field

/-!
# Digraph Components and Ordered Strongly Connected Cluster Sizes

This module formalizes the core deterministic digraph component invariants underlying
`arXiv:2403.02137v1` (*Are giants in random digraphs `almost' local?* by Remco van der Hofstad
and Manish Pandey) on canonical `Digraph V` carriers:

1. **Strongly connected, in-, and out-components**:
   vertex sets `sccVertexSet`, `inCompSet`, `outCompSet` and induced subdigraphs
   `sccSubdigraph`, `inCompSubdigraph`, `outCompSubdigraph` (`def: vertex induced graph.`,
   `def: scc`, `def: out and in cc`), extended cardinalities `sccENatCard`, `inCompENatCard`,
   `outCompENatCard`, and SCC-level invariance (`rem: out and in same size in scc`).
2. **Finite SCC counts, largest and second-largest cluster sizes, and maximum SCC selectors**:
   total SCC count `sccCount` ($K_n$) and its reciprocal-size sum identity (`number-SCCs`),
   largest and second-largest cluster sizes `maxSCCSize` ($|\mathscr{C}_{\max}|$) and
   `secondSCCSize` ($|\mathscr{C}_{(2)}|$), plus `IsMaxSCCFinset` and canonical `maxSCCFinset`.

## Main declarations

- `Papers.«arxiv-2403.02137».sccVertexSet`, `Papers.«arxiv-2403.02137».inCompSet`,
  `Papers.«arxiv-2403.02137».outCompSet`, `Papers.«arxiv-2403.02137».sccSubdigraph`,
  `Papers.«arxiv-2403.02137».inCompSubdigraph`, `Papers.«arxiv-2403.02137».outCompSubdigraph`
- `Papers.«arxiv-2403.02137».sccCount`, `Papers.«arxiv-2403.02137».sum_inv_sccCard_eq_sccCount`,
  `Papers.«arxiv-2403.02137».maxSCCSize`, `Papers.«arxiv-2403.02137».secondSCCSize`,
  `Papers.«arxiv-2403.02137».IsMaxSCCFinset`, `Papers.«arxiv-2403.02137».maxSCCFinset`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `def: vertex induced graph.` (lines 228-231): `Digraph.induce`.
  - `def: scc` (lines 232-238): `sccVertexSet`, `sccSubdigraph`.
  - `def: out and in cc` (lines 240-246): `inCompSet`, `outCompSet`, `inCompSubdigraph`,
    `outCompSubdigraph`.
  - `rem: out and in same size in scc` (lines 604-607): `inCompSet_eq_of_toSCC_eq`,
    `outCompSet_eq_of_toSCC_eq`, `sccInCompSet`, `sccOutCompSet`.
  - `number-SCCs` (lines 833-840): `sum_inv_sccCard_eq_sccCount`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2403_02137

section Components
variable {V : Type*}

/-- Vertex set `{x : V | D.edist x v < ⊤ ∧ D.edist v x < ⊤}` of the strongly connected component of
`v` in `D`. -/
def sccVertexSet (D : Digraph V) (v : V) : Set V :=
  {x : V | D.edist x v < ⊤ ∧ D.edist v x < ⊤}

lemma sccVertexSet_def (D : Digraph V) (v : V) :
    sccVertexSet D v = {x : V | D.edist x v < ⊤ ∧ D.edist v x < ⊤} := by rfl

@[simp, grind =]
theorem mem_sccVertexSet_iff {D : Digraph V} {v x : V} :
    x ∈ sccVertexSet D v ↔ D.edist x v < ⊤ ∧ D.edist v x < ⊤ := by rfl

/-- Vertex set `{x : V | D.edist x v < ⊤}` of the in-component of `v` in `D`. -/
def inCompSet (D : Digraph V) (v : V) : Set V :=
  {x : V | D.edist x v < ⊤}

lemma inCompSet_def (D : Digraph V) (v : V) :
    inCompSet D v = {x : V | D.edist x v < ⊤} := by rfl

@[simp, grind =]
theorem mem_inCompSet_iff {D : Digraph V} {v x : V} :
    x ∈ inCompSet D v ↔ D.edist x v < ⊤ := by rfl

/-- Vertex set `{x : V | D.edist v x < ⊤}` of the out-component of `v` in `D`. -/
def outCompSet (D : Digraph V) (v : V) : Set V :=
  {x : V | D.edist v x < ⊤}

lemma outCompSet_def (D : Digraph V) (v : V) :
    outCompSet D v = {x : V | D.edist v x < ⊤} := by rfl

@[simp, grind =]
theorem mem_outCompSet_iff {D : Digraph V} {v x : V} :
    x ∈ outCompSet D v ↔ D.edist v x < ⊤ := by rfl

/-- Induced subdigraph on the strongly connected component of `v` in `D`. -/
abbrev sccSubdigraph (D : Digraph V) (v : V) : Digraph (sccVertexSet D v) :=
  D.induce (sccVertexSet D v)

/-- Induced subdigraph on the in-component of `v` in `D`. -/
abbrev inCompSubdigraph (D : Digraph V) (v : V) : Digraph (inCompSet D v) :=
  D.induce (inCompSet D v)

/-- Induced subdigraph on the out-component of `v` in `D`. -/
abbrev outCompSubdigraph (D : Digraph V) (v : V) : Digraph (outCompSet D v) :=
  D.induce (outCompSet D v)

/-- Membership in `inCompSet D v` is equivalent to directed reachability `ReflTransGen D.Adj x v`.
-/
theorem mem_inCompSet_iff_reflTransGen {D : Digraph V} {v x : V} :
    x ∈ inCompSet D v ↔ ReflTransGen D.Adj x v := by
  rw [mem_inCompSet_iff, lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen]

/-- Membership in `outCompSet D v` is equivalent to directed reachability `ReflTransGen D.Adj v x`.
-/
theorem mem_outCompSet_iff_reflTransGen {D : Digraph V} {v x : V} :
    x ∈ outCompSet D v ↔ ReflTransGen D.Adj v x := by
  rw [mem_outCompSet_iff, lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen]

/-- The metric strongly connected component `sccVertexSet D v` coincides with `(D.toSCC v).carrier`.
-/
theorem sccVertexSet_eq_carrier (D : Digraph V) (v : V) :
    sccVertexSet D v = (D.toSCC v).carrier := by
  ext x
  rw [mem_sccVertexSet_iff, lt_top_iff_ne_top, lt_top_iff_ne_top,
    Digraph.edist_ne_top_iff_reflTransGen, Digraph.edist_ne_top_iff_reflTransGen,
    Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff]

/-- Every vertex belongs to its own in-component. -/
theorem self_mem_inCompSet (D : Digraph V) (v : V) : v ∈ inCompSet D v := by
  simp

/-- Every vertex belongs to its own out-component. -/
theorem self_mem_outCompSet (D : Digraph V) (v : V) : v ∈ outCompSet D v := by
  simp

/-- Every vertex belongs to its own strongly connected component. -/
theorem self_mem_sccVertexSet (D : Digraph V) (v : V) : v ∈ sccVertexSet D v := by
  simp

/-- The strongly connected component of `v` is the intersection of its in- and out-components. -/
theorem sccVertexSet_eq_inCompSet_inter_outCompSet (D : Digraph V) (v : V) :
    sccVertexSet D v = inCompSet D v ∩ outCompSet D v := by rfl

theorem sccVertexSet_subset_inCompSet (D : Digraph V) (v : V) :
    sccVertexSet D v ⊆ inCompSet D v := fun _ hx ↦ hx.1

theorem sccVertexSet_subset_outCompSet (D : Digraph V) (v : V) :
    sccVertexSet D v ⊆ outCompSet D v := fun _ hx ↦ hx.2

@[simp]
theorem inCompSet_reverse (D : Digraph V) (v : V) :
    inCompSet D.reverse v = outCompSet D v := by
  ext x; simp [Digraph.edist_reverse]

@[simp]
theorem outCompSet_reverse (D : Digraph V) (v : V) :
    outCompSet D.reverse v = inCompSet D v := by
  ext x; simp [Digraph.edist_reverse]

/-- Extended cardinality (`ℕ∞`) of the strongly connected component of `v` in `D`. -/
noncomputable def sccENatCard (D : Digraph V) (v : V) : ℕ∞ :=
  (sccVertexSet D v).encard

lemma sccENatCard_def (D : Digraph V) (v : V) :
    sccENatCard D v = (sccVertexSet D v).encard := by rfl

/-- Extended cardinality (`ℕ∞`) of the in-component of `v` in `D`. -/
noncomputable def inCompENatCard (D : Digraph V) (v : V) : ℕ∞ :=
  (inCompSet D v).encard

lemma inCompENatCard_def (D : Digraph V) (v : V) :
    inCompENatCard D v = (inCompSet D v).encard := by rfl

/-- Extended cardinality (`ℕ∞`) of the out-component of `v` in `D`. -/
noncomputable def outCompENatCard (D : Digraph V) (v : V) : ℕ∞ :=
  (outCompSet D v).encard

lemma outCompENatCard_def (D : Digraph V) (v : V) :
    outCompENatCard D v = (outCompSet D v).encard := by rfl

theorem one_le_sccENatCard (D : Digraph V) (v : V) : 1 ≤ sccENatCard D v :=
  Set.one_le_encard_iff_nonempty.mpr ⟨v, self_mem_sccVertexSet D v⟩

theorem one_le_inCompENatCard (D : Digraph V) (v : V) : 1 ≤ inCompENatCard D v :=
  Set.one_le_encard_iff_nonempty.mpr ⟨v, self_mem_inCompSet D v⟩

theorem one_le_outCompENatCard (D : Digraph V) (v : V) : 1 ≤ outCompENatCard D v :=
  Set.one_le_encard_iff_nonempty.mpr ⟨v, self_mem_outCompSet D v⟩

theorem sccENatCard_le_inCompENatCard (D : Digraph V) (v : V) :
    sccENatCard D v ≤ inCompENatCard D v :=
  Set.encard_le_encard (sccVertexSet_subset_inCompSet D v)

theorem sccENatCard_le_outCompENatCard (D : Digraph V) (v : V) :
    sccENatCard D v ≤ outCompENatCard D v :=
  Set.encard_le_encard (sccVertexSet_subset_outCompSet D v)

/-- Vertices in the same strongly connected component share the same in-component. -/
theorem inCompSet_eq_of_toSCC_eq {D : Digraph V} {u v : V} (h : D.toSCC u = D.toSCC v) :
    inCompSet D u = inCompSet D v := by
  rw [Digraph.toSCC_eq_iff] at h
  ext x
  simp only [mem_inCompSet_iff_reflTransGen]
  exact ⟨fun hxu ↦ hxu.trans h.1, fun hxv ↦ hxv.trans h.2⟩

/-- Vertices in the same strongly connected component share the same out-component. -/
theorem outCompSet_eq_of_toSCC_eq {D : Digraph V} {u v : V} (h : D.toSCC u = D.toSCC v) :
    outCompSet D u = outCompSet D v := by
  rw [Digraph.toSCC_eq_iff] at h
  ext x
  simp only [mem_outCompSet_iff_reflTransGen]
  exact ⟨fun hux ↦ h.2.trans hux, fun hvx ↦ h.1.trans hvx⟩

/-- Well-defined in-component vertex set associated with a strongly connected component `C`. -/
def sccInCompSet {D : Digraph V} (C : D.SCC) : Set V :=
  Quotient.liftOn C (inCompSet D) fun _ _ h ↦
    inCompSet_eq_of_toSCC_eq (Quotient.sound h)

@[simp]
theorem sccInCompSet_toSCC (D : Digraph V) (v : V) :
    sccInCompSet (D.toSCC v) = inCompSet D v := by rfl

/-- Well-defined out-component vertex set associated with a strongly connected component `C`. -/
def sccOutCompSet {D : Digraph V} (C : D.SCC) : Set V :=
  Quotient.liftOn C (outCompSet D) fun _ _ h ↦
    outCompSet_eq_of_toSCC_eq (Quotient.sound h)

@[simp]
theorem sccOutCompSet_toSCC (D : Digraph V) (v : V) :
    sccOutCompSet (D.toSCC v) = outCompSet D v := by rfl

theorem carrier_subset_sccInCompSet {D : Digraph V} (C : D.SCC) :
    C.carrier ⊆ sccInCompSet C := by
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C
  rw [← sccVertexSet_eq_carrier, sccInCompSet_toSCC]
  exact sccVertexSet_subset_inCompSet D v

theorem carrier_subset_sccOutCompSet {D : Digraph V} (C : D.SCC) :
    C.carrier ⊆ sccOutCompSet C := by
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C
  rw [← sccVertexSet_eq_carrier, sccOutCompSet_toSCC]
  exact sccVertexSet_subset_outCompSet D v

/-- Natural-number cardinality `(inCompSet D v).ncard` of the in-component of `v` (`0` if
infinite). -/
noncomputable def inCompCard (D : Digraph V) (v : V) : ℕ :=
  (inCompSet D v).ncard

lemma inCompCard_def (D : Digraph V) (v : V) : inCompCard D v = (inCompSet D v).ncard := by rfl

/-- Natural-number cardinality `(outCompSet D v).ncard` of the out-component of `v` (`0` if
infinite). -/
noncomputable def outCompCard (D : Digraph V) (v : V) : ℕ :=
  (outCompSet D v).ncard

lemma outCompCard_def (D : Digraph V) (v : V) : outCompCard D v = (outCompSet D v).ncard := by rfl

/-- Total number `K_n = Nat.card D.SCC` of strongly connected components of `D` (`0` if infinitely
many). -/
noncomputable def sccCount (D : Digraph V) : ℕ :=
  Nat.card D.SCC

lemma sccCount_def (D : Digraph V) : sccCount D = Nat.card D.SCC := by rfl

@[simp]
theorem natCast_inCompCard_eq_inCompENatCard [Finite V] (D : Digraph V) (v : V) :
    (inCompCard D v : ℕ∞) = inCompENatCard D v :=
  (Set.toFinite (inCompSet D v)).cast_ncard_eq

@[simp]
theorem natCast_outCompCard_eq_outCompENatCard [Finite V] (D : Digraph V) (v : V) :
    (outCompCard D v : ℕ∞) = outCompENatCard D v :=
  (Set.toFinite (outCompSet D v)).cast_ncard_eq

end Components

section FiniteInvariants
variable {V : Type*} [Fintype V]

/-- Finite size `|\mathscr{C}_v|` of the strongly connected component of `v` in `D`. -/
noncomputable def sccCard (D : Digraph V) (v : V) : ℕ :=
  (D.toSCC v).finset.card

lemma sccCard_def (D : Digraph V) (v : V) : sccCard D v = (D.toSCC v).finset.card := by rfl

@[simp]
theorem natCast_sccCard_eq_sccENatCard (D : Digraph V) (v : V) :
    (sccCard D v : ℕ∞) = sccENatCard D v := by
  rw [sccCard_def, sccENatCard_def, sccVertexSet_eq_carrier, Digraph.SCC.card_finset_eq_ncard,
    (Set.toFinite _).cast_ncard_eq]

theorem sccCard_pos (D : Digraph V) (v : V) : 0 < sccCard D v :=
  (D.toSCC v).card_finset_pos

theorem sccCard_le_inCompCard (D : Digraph V) (v : V) : sccCard D v ≤ inCompCard D v := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_sccCard_eq_sccENatCard, natCast_inCompCard_eq_inCompENatCard]
  exact sccENatCard_le_inCompENatCard D v

theorem sccCard_le_outCompCard (D : Digraph V) (v : V) : sccCard D v ≤ outCompCard D v := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_sccCard_eq_sccENatCard,
    natCast_outCompCard_eq_outCompENatCard]
  exact sccENatCard_le_outCompENatCard D v

/-- Reciprocal component-size sum formula `K_n = ∑_{v ∈ V} 1 / |\mathscr{C}_v|`. -/
theorem sum_inv_sccCard_eq_sccCount (D : Digraph V) :
    (∑ v : V, (1 : ℝ) / (sccCard D v : ℝ)) = (sccCount D : ℝ) := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  have hpart : (Finset.univ : Finset V) =
      (Finset.univ : Finset D.SCC).biUnion Digraph.SCC.finset :=
    (Digraph.SCC.biUnion_finset (D := D)).symm
  rw [hpart, Finset.sum_biUnion]
  · have hinner : ∀ C ∈ (Finset.univ : Finset D.SCC),
        (∑ v ∈ C.finset, (1 : ℝ) / (sccCard D v : ℝ)) = 1 := by
      intro C _
      have heq : ∀ v ∈ C.finset, (1 : ℝ) / (sccCard D v : ℝ) = (1 : ℝ) / (C.finset.card : ℝ) := by
        intro v hv
        rw [sccCard_def, (Digraph.SCC.mem_finset.mp hv)]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr C.card_finset_pos.ne')]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_univ, nsmul_one, sccCount_def,
      Nat.card_eq_fintype_card]
  · intro C₁ _ C₂ _ hne
    exact Digraph.SCC.disjoint_finset_of_ne hne

/-- Size `|\mathscr{C}_{\max}| = |\mathscr{C}_{(1)}|` of a largest strongly connected component of
`D` (`0` when `V` is empty). -/
noncomputable def maxSCCSize (D : Digraph V) : ℕ := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  exact (Finset.univ : Finset D.SCC).sup fun C ↦ C.finset.card

/-- Size `|\mathscr{C}_{(2)}|` of a second-largest strongly connected component of `D`, defined
canonically as `sup_{C₁ ≠ C₂} min(|C₁|, |C₂|)` (`0` when `D` has at most one SCC). -/
noncomputable def secondSCCSize (D : Digraph V) : ℕ := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  exact ((Finset.univ : Finset (D.SCC × D.SCC)).filter fun p ↦ p.1 ≠ p.2).sup
    fun p ↦ min p.1.finset.card p.2.finset.card

theorem card_finset_le_maxSCCSize {D : Digraph V} (C : D.SCC) :
    C.finset.card ≤ maxSCCSize D := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  change C.finset.card ≤ (Finset.univ : Finset D.SCC).sup fun C' ↦ C'.finset.card
  exact Finset.le_sup (f := fun C' : D.SCC ↦ C'.finset.card) (Finset.mem_univ C)

theorem sccCard_le_maxSCCSize (D : Digraph V) (v : V) :
    sccCard D v ≤ maxSCCSize D :=
  card_finset_le_maxSCCSize (D.toSCC v)

theorem maxSCCSize_le_card (D : Digraph V) : maxSCCSize D ≤ Fintype.card V := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  change ((Finset.univ : Finset D.SCC).sup fun C ↦ C.finset.card) ≤ Fintype.card V
  exact Finset.sup_le fun C _ ↦ C.finset.card_le_univ

theorem exists_scc_card_eq_maxSCCSize [Nonempty V] (D : Digraph V) :
    ∃ C : D.SCC, C.finset.card = maxSCCSize D := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  have hne : (Finset.univ : Finset D.SCC).Nonempty :=
    ⟨D.toSCC (Classical.arbitrary V), Finset.mem_univ _⟩
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun C : D.SCC ↦ C.finset.card)
  exact ⟨C, hC.symm⟩

theorem maxSCCSize_pos [Nonempty V] (D : Digraph V) : 0 < maxSCCSize D := by
  obtain ⟨C, hC⟩ := exists_scc_card_eq_maxSCCSize D
  exact hC ▸ C.card_finset_pos

theorem min_card_le_secondSCCSize {D : Digraph V} {C₁ C₂ : D.SCC} (hne : C₁ ≠ C₂) :
    min C₁.finset.card C₂.finset.card ≤ secondSCCSize D := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  change min C₁.finset.card C₂.finset.card ≤
    ((Finset.univ : Finset (D.SCC × D.SCC)).filter fun p ↦ p.1 ≠ p.2).sup
      fun p ↦ min p.1.finset.card p.2.finset.card
  exact Finset.le_sup (f := fun p : D.SCC × D.SCC ↦ min p.1.finset.card p.2.finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (C₁, C₂), hne⟩)

theorem secondSCCSize_le_maxSCCSize (D : Digraph V) :
    secondSCCSize D ≤ maxSCCSize D := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  change ((Finset.univ : Finset (D.SCC × D.SCC)).filter fun p ↦ p.1 ≠ p.2).sup
      (fun p ↦ min p.1.finset.card p.2.finset.card) ≤ maxSCCSize D
  exact Finset.sup_le fun p _ ↦ (min_le_left _ _).trans (card_finset_le_maxSCCSize p.1)

/-- If `1 ≤ k` and `k ≤ secondSCCSize D`, then `D` contains two distinct SCCs each of size at least
`k`. -/
theorem exists_ne_scc_of_le_secondSCCSize {D : Digraph V} {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ secondSCCSize D) :
    ∃ C₁ C₂ : D.SCC, C₁ ≠ C₂ ∧ k ≤ C₁.finset.card ∧ k ≤ C₂.finset.card := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  let P : Finset (D.SCC × D.SCC) :=
    (Finset.univ : Finset (D.SCC × D.SCC)).filter fun p ↦ p.1 ≠ p.2
  have hpos : 0 < P.sup (fun p ↦ min p.1.finset.card p.2.finset.card) :=
    lt_of_lt_of_le hk1 hk2
  have hne : P.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hpos
  obtain ⟨⟨C₁, C₂⟩, hmem, hsup⟩ :=
    Finset.exists_mem_eq_sup P hne (fun p ↦ min p.1.finset.card p.2.finset.card)
  have hneC : C₁ ≠ C₂ := (Finset.mem_filter.mp hmem).2
  have hmin : k ≤ min C₁.finset.card C₂.finset.card := by
    change k ≤ P.sup (fun p ↦ min p.1.finset.card p.2.finset.card) at hk2
    simpa [← hsup] using hk2
  exact ⟨C₁, C₂, hneC, le_trans hmin (min_le_left _ _), le_trans hmin (min_le_right _ _)⟩

/-- Predicate stating that `S : Finset V` is the vertex set of a maximum-cardinality strongly
connected component of `D`. -/
def IsMaxSCCFinset (D : Digraph V) (S : Finset V) : Prop :=
  ∃ C : D.SCC, C.finset = S ∧ C.finset.card = maxSCCSize D

lemma isMaxSCCFinset_def (D : Digraph V) (S : Finset V) :
    IsMaxSCCFinset D S ↔ ∃ C : D.SCC, C.finset = S ∧ C.finset.card = maxSCCSize D := by rfl

theorem IsMaxSCCFinset.card_eq {D : Digraph V} {S : Finset V} (hS : IsMaxSCCFinset D S) :
    S.card = maxSCCSize D := by
  obtain ⟨C, rfl, hC⟩ := hS; exact hC

/-- Canonical choice of a largest strongly connected component's vertex `Finset` when `V` is
nonempty (`∅` when `V` is empty). -/
noncomputable def maxSCCFinset (D : Digraph V) : Finset V := by
  classical
  exact if h : Nonempty V then (Classical.choose (exists_scc_card_eq_maxSCCSize D)).finset else ∅

theorem isMaxSCCFinset_maxSCCFinset [Nonempty V] (D : Digraph V) :
    IsMaxSCCFinset D (maxSCCFinset D) := by
  classical
  have hNE : Nonempty V := inferInstance
  refine ⟨Classical.choose (exists_scc_card_eq_maxSCCSize D), ?_,
    Classical.choose_spec (exists_scc_card_eq_maxSCCSize D)⟩
  simp [maxSCCFinset, hNE]

@[simp]
theorem card_maxSCCFinset (D : Digraph V) :
    (maxSCCFinset D).card = maxSCCSize D := by
  classical
  by_cases h : Nonempty V
  · exact (@isMaxSCCFinset_maxSCCFinset V _ h D).card_eq
  · have hE : IsEmpty V := not_nonempty_iff.mp h
    let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
    have _ : IsEmpty D.SCC := ⟨fun C ↦ by
      obtain ⟨v, _⟩ := D.toSCC_surjective C; exact hE.false v⟩
    have hm : maxSCCSize D = 0 := by
      change (Finset.univ : Finset D.SCC).sup (fun C ↦ C.finset.card) = 0
      simp
    simp [maxSCCFinset, h, hm]

/-- When `secondSCCSize D < maxSCCSize D`, the maximum-cardinality strongly connected component of
`D` is unique. -/
theorem IsMaxSCCFinset.eq_of_secondSCCSize_lt {D : Digraph V} {S₁ S₂ : Finset V}
    (h₁ : IsMaxSCCFinset D S₁) (h₂ : IsMaxSCCFinset D S₂)
    (hlt : secondSCCSize D < maxSCCSize D) : S₁ = S₂ := by
  obtain ⟨C₁, rfl, hC₁⟩ := h₁
  obtain ⟨C₂, rfl, hC₂⟩ := h₂
  by_contra hne_set
  have hne : C₁ ≠ C₂ := fun h ↦ hne_set (congrArg Digraph.SCC.finset h)
  have hle := min_card_le_secondSCCSize hne
  rw [hC₁, hC₂, min_self] at hle
  omega

theorem maxSCCSize_le_iff {D : Digraph V} {m : ℕ} :
    maxSCCSize D ≤ m ↔ ∀ C : D.SCC, C.finset.card ≤ m := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  change (Finset.univ : Finset D.SCC).sup (fun C ↦ C.finset.card) ≤ m ↔ _
  simp [Finset.sup_le_iff]

@[simp]
theorem maxSCCSize_of_isEmpty [IsEmpty V] (D : Digraph V) : maxSCCSize D = 0 := by
  have _ : IsEmpty D.SCC := ⟨fun C ↦ by
    obtain ⟨v, _⟩ := D.toSCC_surjective C; exact isEmptyElim v⟩
  exact Nat.eq_zero_of_le_zero ((maxSCCSize_le_iff).mpr fun C ↦ isEmptyElim C)

theorem inCompCard_le_card (D : Digraph V) (v : V) : inCompCard D v ≤ Fintype.card V :=
  (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

theorem outCompCard_le_card (D : Digraph V) (v : V) : outCompCard D v ≤ Fintype.card V :=
  (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

end FiniteInvariants

end Papers.arxiv_2403_02137
