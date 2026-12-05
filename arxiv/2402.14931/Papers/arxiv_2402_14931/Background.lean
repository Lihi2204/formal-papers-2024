module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
"Notes on a short-cut to the proof of the M_3-N_5 Theorem", arXiv:2402.14931 (v1),
https://arxiv.org/abs/2402.14931v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.ForbiddenSublattice

/-!
# Background: Preliminaries and the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem

Formalization of Section 2 of M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
"Notes on a short-cut to the proof of the $\mathbf{M}_3$-$\mathbf{N}_5$ Theorem",
`arXiv:2402.14931v1`.

Subsection 2.1 establishes lattice notation for meet, join, order, and
isomorphism, introduces the diamond and pentagon models, and states
the Connecting Lemma and the half-way lemma.
Subsection 2.2 states the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem together with the explicit
five-element Dedekind pentagon and Birkhoff diamond sublattice constructions from its proof sketch.

## Main declarations

- `connecting_lemma_tfae`, `le_iff_sup_eq_and_inf_eq`: equivalence of `a ≤ b`, `a ⊔ b = b`, and
  `a ⊓ b = a` in a lattice.
- `half_way_sup_inf_le`, `half_way_inf_sup_le_of_le`: unconditional and comparable-element
  semi-distributive / semi-modular lattice inequalities.
- `lt_inf_sup_of_ne_of_le`, `lt_inf_sup_of_ne`: strict inequality consequences of non-modularity
  and non-distributivity witnesses.
- `pentagon_sublattice_sketch_properties`, `diamond_sublattice_sketch_properties`: explicit
  five-element sublattice, order, meet/join, and distinctness properties for the $\mathbf{N}_5$
  and $\mathbf{M}_3$ proof-sketch constructions.
- `m3_n5_nonmodular_iff`, `m3_n5_nondistrib_iff`, `m3_n5_nondistrib_iff_diamondM3`: the
  $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem characterizing non-modular and non-distributive lattices.
- `submodule_zmod2_prod_diamond_witness`: concrete vector-subspace witness instantiating the
  five-part Birkhoff diamond construction in `Submodule (ZMod 2) (ZMod 2 × ZMod 2)`.

## Source correspondence

Section 2 of `arXiv:2402.14931v1`:
- Subsection 2.1, Figures 1–2:
  reuses `DiamondM3`, `ModularM (Fin 3)`, `DiamondM3.orderIsoModularMFinThree`, and `PentagonN5`.
- Lemma 1 (`\label{connect-lemma}`, Connecting Lemma): `connecting_lemma_tfae`,
  `le_iff_sup_eq_and_inf_eq`.
- Lemma 2 (`\label{half-lemma}`, half-way lemma): `half_way_sup_inf_le`,
  `half_way_inf_sup_le_of_le`.
- Subsection 2.2, Theorem 3 (`\label{m3n5}`,
  $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem) and proof sketch: `lt_inf_sup_of_ne_of_le`,
  `lt_inf_sup_of_ne`, `pentagon_sublattice_sketch_properties`,
  `diamond_sublattice_sketch_properties`, `m3_n5_nonmodular_iff`, `m3_n5_nondistrib_iff`,
  `m3_n5_nondistrib_iff_diamondM3`, `submodule_zmod2_prod_diamond_witness`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### Subsection 2.1: Preliminaries -/

section Preliminaries

variable {L : Type*} [Lattice L]

/-- Connecting Lemma: in any lattice `L`, the order relation `a ≤ b`, the join absorption
identity `a ⊔ b = b`, and the meet absorption identity `a ⊓ b = a` are pairwise equivalent. -/
theorem connecting_lemma_tfae (a b : L) : List.TFAE [a ≤ b, a ⊔ b = b, a ⊓ b = a] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    sup_eq_right, inf_eq_left, iff_self, and_self]

/-- Pairwise biconditional form of the Connecting Lemma relating `a ≤ b`, `a ⊔ b = b`, and
`a ⊓ b = a` in a lattice `L`. -/
theorem le_iff_sup_eq_and_inf_eq (a b : L) :
    (a ≤ b ↔ a ⊔ b = b) ∧ (a ⊔ b = b ↔ a ⊓ b = a) ∧ (a ⊓ b = a ↔ a ≤ b) :=
  ⟨(connecting_lemma_tfae a b).out 1 2,
    (connecting_lemma_tfae a b).out 2 3,
    (connecting_lemma_tfae a b).out 3 1⟩

/-- Unconditional half-way inequality in a lattice `L`: `(a ⊓ b) ⊔ (a ⊓ c) ≤ a ⊓ (b ⊔ c)`. -/
theorem half_way_sup_inf_le (a b c : L) : (a ⊓ b) ⊔ (a ⊓ c) ≤ a ⊓ (b ⊔ c) :=
  sup_le (inf_le_inf_left a le_sup_left) (inf_le_inf_left a le_sup_right)

/-- Comparable half-way inequality in a lattice `L`: whenever `c ≤ a`, one has
`(a ⊓ b) ⊔ c ≤ a ⊓ (b ⊔ c)`. -/
theorem half_way_inf_sup_le_of_le {a c : L} (b : L) (hac : c ≤ a) :
    (a ⊓ b) ⊔ c ≤ a ⊓ (b ⊔ c) := by
  simpa only [inf_eq_right.mpr hac] using half_way_sup_inf_le a b c

end Preliminaries

/-! ### Subsection 2.2: The $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem and Proof-Sketch Constructions -/

section M3N5Helpers

private lemma nodup_swap_last_second {α : Type*} {x₁ x₂ x₃ x₄ x₅ : α}
    (h : [x₁, x₂, x₃, x₄, x₅].Nodup) : [x₁, x₅, x₂, x₃, x₄].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true] at h ⊢
  tauto

private lemma set_swap_last_second {α : Type*} (x₁ x₂ x₃ x₄ x₅ : α) :
    ({x₁, x₂, x₃, x₄, x₅} : Set α) = {x₁, x₅, x₂, x₃, x₄} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end M3N5Helpers

section M3N5ArbitraryLattice

variable {L : Type*} [Lattice L]

/-- When `f ≤ d` and `d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ f` in a lattice `L`, the half-way inequality
upgrades to the strict inequality `(d ⊓ e) ⊔ f < d ⊓ (e ⊔ f)`. -/
theorem lt_inf_sup_of_ne_of_le {d f : L} (e : L) (hfd : f ≤ d)
    (hne : d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ f) : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f) :=
  lt_of_le_of_ne (half_way_inf_sup_le_of_le e hfd) hne.symm

/-- When `d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ (d ⊓ f)` in a lattice `L`, the unconditional half-way
inequality upgrades to the strict inequality `(d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)`. -/
theorem lt_inf_sup_of_ne {d e f : L} (hne : d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ (d ⊓ f)) :
    (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f) :=
  lt_of_le_of_ne (half_way_sup_inf_le d e f) hne.symm

/-- Dedekind's pentagon sublattice construction from a non-modularity witness `f < d` and
`d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ f`: the chain elements `a = pentagonLower d e f` and
`b = pentagonUpper d e f` have identical meets and joins with `e`, all five elements
`p = pentagonBot d e f`, `q = pentagonTop d e f`, `a`, `b`, `e` are pairwise distinct, and
`{p, q, a, b, e}` forms a sublattice of `L` order-isomorphic to `PentagonN5`. -/
theorem pentagon_sublattice_sketch_properties {d e f : L} (hfd : f < d)
    (hne : d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ f) :
    pentagonLower d e f ⊓ e = pentagonUpper d e f ⊓ e ∧
      pentagonLower d e f ⊔ e = pentagonUpper d e f ⊔ e ∧
      [pentagonBot d e f, pentagonTop d e f, pentagonLower d e f, pentagonUpper d e f, e].Nodup ∧
      ∃ K : Sublattice L,
        (K : Set L) =
          {pentagonBot d e f, pentagonTop d e f, pentagonLower d e f, pentagonUpper d e f, e} ∧
        Nonempty (K ≃o PentagonN5) := by
  have hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f) := lt_inf_sup_of_ne_of_le e hfd.le hne
  refine ⟨?_, ?_, nodup_swap_last_second (nodup_pentagonElements hfd.le hlt),
    pentagonSublattice d e f hfd.le hlt, ?_, ⟨pentagonSublatticeOrderIso d e f hfd.le hlt⟩⟩
  · rw [← pentagonBot_def, pentagonUpper_inf_eq hfd.le]
  · rw [← pentagonTop_def, pentagonUpper_sup_eq hfd.le]
  · rw [coe_pentagonSublattice, set_swap_last_second]

/-- First part of the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem: a lattice `L` is non-modular if and
only if `L` contains a sublattice order-isomorphic to the pentagon lattice `PentagonN5`. -/
theorem m3_n5_nonmodular_iff :
    ¬ IsModularLattice L ↔ ∃ K : Sublattice L, Nonempty (K ≃o PentagonN5) := by
  constructor
  · intro hnot
    obtain ⟨d, e, f, hfd, hlt⟩ := not_isModularLattice_iff.mp hnot
    obtain ⟨K, _, hIso⟩ := (pentagon_sublattice_sketch_properties hfd hlt.ne').2.2.2
    exact ⟨K, hIso⟩
  · rintro ⟨K, ⟨iso⟩⟩ hmod
    exact PentagonN5.not_isModularLattice iso.isModularLattice

end M3N5ArbitraryLattice

section M3N5ModularLattice

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- Birkhoff's five-element diamond sublattice construction in a modular lattice `L` from a
non-distributivity witness `d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ (d ⊓ f)`: for `p = birkhoffBot d e f`,
`q = birkhoffTop d e f`, `u = birkhoffAtom₁ d e f`, `v = birkhoffAtom₂ d e f`, and
`w = birkhoffAtom₃ d e f`, one simultaneously has `p < q`, `p ≤ u, v, w ≤ q`, pairwise meets
equal to `p`, pairwise joins equal to `q`, pairwise distinctness of `[p, q, u, v, w]`, and a
sublattice `K` with carrier `{p, q, u, v, w}` order-isomorphic to `ModularM (Fin 3)`. -/
theorem diamond_sublattice_sketch_properties {d e f : L}
    (hne : d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ (d ⊓ f)) :
    birkhoffBot d e f < birkhoffTop d e f ∧
      (birkhoffBot d e f ≤ birkhoffAtom₁ d e f ∧ birkhoffAtom₁ d e f ≤ birkhoffTop d e f ∧
        birkhoffBot d e f ≤ birkhoffAtom₂ d e f ∧ birkhoffAtom₂ d e f ≤ birkhoffTop d e f ∧
        birkhoffBot d e f ≤ birkhoffAtom₃ d e f ∧ birkhoffAtom₃ d e f ≤ birkhoffTop d e f) ∧
      (birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f ∧
        birkhoffAtom₂ d e f ⊓ birkhoffAtom₃ d e f = birkhoffBot d e f ∧
        birkhoffAtom₃ d e f ⊓ birkhoffAtom₁ d e f = birkhoffBot d e f) ∧
      (birkhoffAtom₁ d e f ⊔ birkhoffAtom₂ d e f = birkhoffTop d e f ∧
        birkhoffAtom₂ d e f ⊔ birkhoffAtom₃ d e f = birkhoffTop d e f ∧
        birkhoffAtom₃ d e f ⊔ birkhoffAtom₁ d e f = birkhoffTop d e f) ∧
      [birkhoffBot d e f, birkhoffTop d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f,
        birkhoffAtom₃ d e f].Nodup ∧
      ∃ K : Sublattice L,
        (K : Set L) =
          {birkhoffBot d e f, birkhoffTop d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f,
            birkhoffAtom₃ d e f} ∧
        Nonempty (K ≃o ModularM (Fin 3)) := by
  have hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f) := lt_inf_sup_of_ne hne
  refine ⟨birkhoffBot_lt_birkhoffTop hlt,
    ⟨birkhoffBot_le_birkhoffAtom₁ d e f, birkhoffAtom₁_le_birkhoffTop d e f,
      birkhoffBot_le_birkhoffAtom₂ d e f, birkhoffAtom₂_le_birkhoffTop d e f,
      birkhoffBot_le_birkhoffAtom₃ d e f, birkhoffAtom₃_le_birkhoffTop d e f⟩,
    ⟨birkhoffAtom₁_inf_birkhoffAtom₂ d e f, birkhoffAtom₂_inf_birkhoffAtom₃ d e f,
      birkhoffAtom₃_inf_birkhoffAtom₁ d e f⟩,
    ⟨birkhoffAtom₁_sup_birkhoffAtom₂ d e f, birkhoffAtom₂_sup_birkhoffAtom₃ d e f,
      birkhoffAtom₃_sup_birkhoffAtom₁ d e f⟩,
    nodup_swap_last_second (nodup_birkhoffElements hlt),
    diamondSublattice d e f hlt, ?_, ⟨diamondSublatticeOrderIso d e f hlt⟩⟩
  rw [coe_diamondSublattice, set_swap_last_second]

end M3N5ModularLattice

section M3N5Distributive

open PaperLib (IsDistribLattice DiamondM3)

variable {L : Type*} [Lattice L]

/-- Second part of the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem: a lattice `L` is non-distributive
if and only if `L` contains a sublattice order-isomorphic to `PentagonN5` or
`ModularM (Fin 3)`. -/
theorem m3_n5_nondistrib_iff :
    ¬ IsDistribLattice L ↔
      (∃ K : Sublattice L, Nonempty (K ≃o PentagonN5)) ∨
        (∃ K : Sublattice L, Nonempty (K ≃o ModularM (Fin 3))) := by
  constructor
  · intro hnot
    by_cases hmod : IsModularLattice L
    · obtain ⟨d, e, f, hlt⟩ := not_isDistribLattice_iff.mp hnot
      obtain ⟨K, _, hIso⟩ := (diamond_sublattice_sketch_properties hlt.ne').2.2.2.2.2
      exact Or.inr ⟨K, hIso⟩
    · exact Or.inl (m3_n5_nonmodular_iff.mp hmod)
  · rintro (⟨K, ⟨iso⟩⟩ | ⟨K, ⟨iso⟩⟩) hdist
    · exact m3_n5_nonmodular_iff.mpr ⟨K, ⟨iso⟩⟩ hdist.toIsModularLattice
    · exact ModularM.not_isDistribLattice_fin_three (PaperLib.OrderIso.isDistribLattice iso)

/-- Variant of the second part of the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem formulated with the
concrete five-element inductive diamond model `DiamondM3` in place of `ModularM (Fin 3)`. -/
theorem m3_n5_nondistrib_iff_diamondM3 :
    ¬ IsDistribLattice L ↔
      (∃ K : Sublattice L, Nonempty (K ≃o PentagonN5)) ∨
        (∃ K : Sublattice L, Nonempty (K ≃o DiamondM3)) := by
  rw [m3_n5_nondistrib_iff]
  refine or_congr Iff.rfl (exists_congr fun K ↦ ⟨?_, ?_⟩)
  · rintro ⟨iso⟩
    exact ⟨iso.trans DiamondM3.orderIsoModularMFinThree.symm⟩
  · rintro ⟨iso⟩
    exact ⟨iso.trans DiamondM3.orderIsoModularMFinThree⟩

end M3N5Distributive

/-! ### Concrete Intended-Domain Non-Vacuity Witness -/

section SubmoduleWitness

/-- Concrete intended-domain witness in the modular subspace lattice
`Submodule (ZMod 2) (ZMod 2 × ZMod 2)`: the three $\mathbb{F}_2$-lines `d = span {(1, 1)}`,
`e = span {(1, 0)}`, and `f = span {(0, 1)}` satisfy `d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ (d ⊓ f)` and
instantiate all five properties of `diamond_sublattice_sketch_properties`. -/
theorem submodule_zmod2_prod_diamond_witness :
    let d : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.span (ZMod 2) {(1, 1)}
    let e : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.span (ZMod 2) {(1, 0)}
    let f : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.span (ZMod 2) {(0, 1)}
    (d ⊓ (e ⊔ f) ≠ (d ⊓ e) ⊔ (d ⊓ f)) ∧
      birkhoffBot d e f < birkhoffTop d e f ∧
      (birkhoffBot d e f ≤ birkhoffAtom₁ d e f ∧ birkhoffAtom₁ d e f ≤ birkhoffTop d e f ∧
        birkhoffBot d e f ≤ birkhoffAtom₂ d e f ∧ birkhoffAtom₂ d e f ≤ birkhoffTop d e f ∧
        birkhoffBot d e f ≤ birkhoffAtom₃ d e f ∧ birkhoffAtom₃ d e f ≤ birkhoffTop d e f) ∧
      (birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f ∧
        birkhoffAtom₂ d e f ⊓ birkhoffAtom₃ d e f = birkhoffBot d e f ∧
        birkhoffAtom₃ d e f ⊓ birkhoffAtom₁ d e f = birkhoffBot d e f) ∧
      (birkhoffAtom₁ d e f ⊔ birkhoffAtom₂ d e f = birkhoffTop d e f ∧
        birkhoffAtom₂ d e f ⊔ birkhoffAtom₃ d e f = birkhoffTop d e f ∧
        birkhoffAtom₃ d e f ⊔ birkhoffAtom₁ d e f = birkhoffTop d e f) ∧
      [birkhoffBot d e f, birkhoffTop d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f,
        birkhoffAtom₃ d e f].Nodup ∧
      ∃ K : Sublattice (Submodule (ZMod 2) (ZMod 2 × ZMod 2)),
        (K : Set (Submodule (ZMod 2) (ZMod 2 × ZMod 2))) =
          {birkhoffBot d e f, birkhoffTop d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f,
            birkhoffAtom₃ d e f} ∧
        Nonempty (K ≃o ModularM (Fin 3)) := by
  obtain ⟨_, _, _, hlt, _⟩ := submodule_zmod2_prod_lines_diamond
  exact ⟨hlt.ne', diamond_sublattice_sketch_properties hlt.ne'⟩

end SubmoduleWitness
