module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Erdős–Rogers Functions, Graph Blowups, `hom(G)`-Freeness, and Ramsey Upper Bounds

This module formalizes the foundational definitions, structural characterizations, monotonicity
laws, elementary lower bounds, and Ramsey upper bound from Section 1 of Dhruv Mubayi and
Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of graphs* (`arXiv:2407.03121v1`):

1. **Generalized Erdős–Rogers functions**: `erdosRogers F G n` ($f_{F,G}(n)$), the
   largest `m ≤ n` such that every `n`-vertex `G`-free simple graph contains an induced `F`-free
   subgraph on at least `m` vertices, together with its clique specialization
   `erdosRogersClique s t n` ($f_{s,t}(n) = f_{K_s, K_t}(n)$), threshold equivalences,
   isomorphism/containment monotonicity, general finite-type extraction, greedy degree lower
   bounds, and the elementary $\Omega(\sqrt{n})$ bound on $f_{K_2, K_3}(n)$.
2. **Ramsey upper bound**: `erdosRogers_ramsey_sub_one_lt`, proving
   $f_{F, G}(r(G, t) - 1) < r(F, t)$ for all nonempty finite graphs $F, G$ and $t \ge 1$.
3. **Graph blowups and `hom(G)`-freeness**: `IsHomFree F G` (no blowup of $F$ contains
   $G$, built on `IsBlowup`), equivalence between homomorphic images and containment in
   blowups (`nonempty_hom_iff_exists_isBlowup_isContained` and
   `isHomFree_iff_isEmpty_hom`), finite-blowup characterization, failure of
   `hom(G)`-freeness for bipartite $G$ when $F$ has an edge
   (`not_isHomFree_of_isBipartite`), and equivalence of `G`-freeness and
   `hom(G)`-freeness when $G$ is a clique (`isHomFree_top_iff_free`).

## Main declarations

- `IsBlowup`, `isBlowup_def`
- `erdosRogers`, `erdosRogers_def`,
  `erdosRogers_eq_sSup_of_exists_free`, `erdosRogersClique`,
  `erdosRogersClique_def`
- `le_erdosRogers_iff`, `erdosRogers_lt_iff`,
  `erdosRogers_lt_iff_card_eq`, `exists_free_induce_card_ge_erdosRogers`
- `erdosRogers_mono_left`, `erdosRogers_anti_right`,
  `erdosRogers_congr`, `exists_isIndepSet_card_mul_add_one_ge`,
  `le_two_mul_erdosRogers_completeGraph_two_three_sq`
- `erdosRogers_ramsey_sub_one_lt`
- `IsHomFree`, `isHomFree_def`,
  `nonempty_hom_iff_exists_isBlowup_isContained`,
  `isHomFree_iff_isEmpty_hom`, `isHomFree_iff_forall_fin_isBlowup`,
  `not_isHomFree_of_isBipartite`, `isHomFree_top_iff_free`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 1):
  - Lines 86–89 (definition of $f_{F,G}(n)$ and $f_{s,t}(n)$): `erdosRogers`,
    `erdosRogersClique`, `le_erdosRogers_iff`,
    `erdosRogers_lt_iff_card_eq`.
  - Proposition 1 (lines 127–130): `erdosRogers_ramsey_sub_one_lt`.
  - Lines 148–161 (blowups, $\mathrm{hom}(G)$-freeness, bipartite and clique specializations):
    `IsBlowup`, `IsHomFree`, `nonempty_hom_iff_exists_isBlowup_isContained`,
    `isHomFree_iff_isEmpty_hom`, `not_isHomFree_of_isBipartite`,
    `isHomFree_top_iff_free`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset SimpleGraph

universe u v w

/-- A simple graph `B` on `V` is a **blowup** of `F` on `W` if there exists a vertex map
`f : V → W` such that `B = F.comap f`. -/
def IsBlowup {V W : Type*} (B : SimpleGraph V) (F : SimpleGraph W) : Prop :=
  ∃ f : V → W, B = F.comap f

/-- Definitional unfolding of `IsBlowup`. -/
lemma isBlowup_def {V W : Type*} (B : SimpleGraph V) (F : SimpleGraph W) :
    IsBlowup B F = ∃ f : V → W, B = F.comap f := by rfl

/-! ### 1. Generalized Erdős–Rogers Function -/

section ErdosRogers

/-- The generalized **Erdős–Rogers function** $f_{F, G}(n)$: the largest natural number $m \le n$
such that every $n$-vertex $G$-free simple graph $H$ on `Fin n` contains an induced $F$-free
subgraph on at least $m$ vertices. Bounding $m \le n$ avoids unguarded `sSup` wraparound on `ℕ` in
the vacuous case where no $n$-vertex $G$-free graph exists; whenever at least one $n$-vertex
$G$-free graph exists, the bound $m \le n$ is automatic (`erdosRogers_eq_sSup_of_exists_free`). -/
noncomputable def erdosRogers {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁)
    (G : SimpleGraph W₂) (n : ℕ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ H : SimpleGraph (Fin n), G.Free H →
    ∃ S : Finset (Fin n), m ≤ #S ∧ F.Free (H.induce (S : Set (Fin n)))}

/-- Definitional unfolding of `erdosRogers`. -/
lemma erdosRogers_def {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁) (G : SimpleGraph W₂)
    (n : ℕ) :
    erdosRogers F G n =
      sSup {m : ℕ | m ≤ n ∧ ∀ H : SimpleGraph (Fin n), G.Free H →
        ∃ S : Finset (Fin n), m ≤ #S ∧ F.Free (H.induce (S : Set (Fin n)))} := by rfl

/-- The classical clique **Erdős–Rogers function** $f_{s, t}(n) = f_{K_s, K_t}(n)$. -/
noncomputable def erdosRogersClique (s t n : ℕ) : ℕ :=
  erdosRogers (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) n

/-- Definitional unfolding of `erdosRogersClique`. -/
lemma erdosRogersClique_def (s t n : ℕ) :
    erdosRogersClique s t n =
      erdosRogers (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) n := by rfl

private lemma bddAbove_erdosRogersSet {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁)
    (G : SimpleGraph W₂) (n : ℕ) :
    BddAbove {m : ℕ | m ≤ n ∧ ∀ H : SimpleGraph (Fin n), G.Free H →
      ∃ S : Finset (Fin n), m ≤ #S ∧ F.Free (H.induce (S : Set (Fin n)))} :=
  ⟨n, fun _ hm ↦ hm.1⟩

private lemma zero_mem_erdosRogersSet {W₁ : Type u} {W₂ : Type v} [Nonempty W₁]
    (F : SimpleGraph W₁) (G : SimpleGraph W₂) (n : ℕ) :
    0 ∈ {m : ℕ | m ≤ n ∧ ∀ H : SimpleGraph (Fin n), G.Free H →
      ∃ S : Finset (Fin n), m ≤ #S ∧ F.Free (H.induce (S : Set (Fin n)))} := by
  refine ⟨Nat.zero_le n, fun H _ ↦ ⟨∅, Nat.zero_le _, ?_⟩⟩
  rintro ⟨f⟩
  obtain ⟨x⟩ := ‹Nonempty W₁›
  simpa using (f x).2

/-- Upper bound `erdosRogers F G n ≤ n`. -/
theorem erdosRogers_le {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁) (G : SimpleGraph W₂)
    (n : ℕ) : erdosRogers F G n ≤ n := by
  rw [erdosRogers_def]
  exact csSup_le' fun _ hm ↦ hm.1

/-- On `0` vertices, `erdosRogers F G 0 = 0`. -/
@[simp]
theorem erdosRogers_zero {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁) (G : SimpleGraph W₂) :
    erdosRogers F G 0 = 0 :=
  Nat.eq_zero_of_le_zero (erdosRogers_le F G 0)

/-- Whenever at least one `n`-vertex `G`-free graph exists, `erdosRogers F G n` coincides with the
unrestricted supremum over `m : ℕ`. -/
theorem erdosRogers_eq_sSup_of_exists_free {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁)
    (G : SimpleGraph W₂) {n : ℕ} (hex : ∃ H : SimpleGraph (Fin n), G.Free H) :
    erdosRogers F G n =
      sSup {m : ℕ | ∀ H : SimpleGraph (Fin n), G.Free H →
        ∃ S : Finset (Fin n), m ≤ #S ∧ F.Free (H.induce (S : Set (Fin n)))} := by
  rw [erdosRogers_def]
  congr 1
  ext m
  refine ⟨fun hm ↦ hm.2, fun hm ↦ ⟨?_, hm⟩⟩
  obtain ⟨H, hH⟩ := hex
  obtain ⟨S, hmS, -⟩ := hm H hH
  exact hmS.trans ((S.card_le_univ).trans_eq (Fintype.card_fin n))

/-- Attainment of `erdosRogers F G n` when `W₁` is nonempty: every `n`-vertex `G`-free graph on
`Fin n` contains an induced `F`-free subgraph on at least `erdosRogers F G n` vertices. -/
theorem exists_free_induce_fin_card_ge_erdosRogers {W₁ : Type u} [Nonempty W₁] {W₂ : Type v}
    (F : SimpleGraph W₁) (G : SimpleGraph W₂) {n : ℕ} {H : SimpleGraph (Fin n)} (hH : G.Free H) :
    ∃ S : Finset (Fin n), erdosRogers F G n ≤ #S ∧ F.Free (H.induce (S : Set (Fin n))) := by
  have hmem := Nat.sSup_mem ⟨0, zero_mem_erdosRogersSet F G n⟩ (bddAbove_erdosRogersSet F G n)
  exact hmem.2 H hH

/-- Threshold characterization `m ≤ erdosRogers F G n` when `W₁` is nonempty. -/
theorem le_erdosRogers_iff {W₁ : Type u} [Nonempty W₁] {W₂ : Type v} {F : SimpleGraph W₁}
    {G : SimpleGraph W₂} {n m : ℕ} :
    m ≤ erdosRogers F G n ↔
      m ≤ n ∧ ∀ H : SimpleGraph (Fin n), G.Free H →
        ∃ S : Finset (Fin n), m ≤ #S ∧ F.Free (H.induce (S : Set (Fin n))) := by
  refine ⟨fun hle ↦ ⟨hle.trans (erdosRogers_le F G n), fun H hH ↦ ?_⟩,
    fun hm ↦ le_csSup (bddAbove_erdosRogersSet F G n) hm⟩
  obtain ⟨S, hS, hF⟩ := exists_free_induce_fin_card_ge_erdosRogers F G hH
  exact ⟨S, hle.trans hS, hF⟩

/-- Strict upper-bound characterization `erdosRogers F G n < b` when `W₁` is nonempty. -/
theorem erdosRogers_lt_iff {W₁ : Type u} [Nonempty W₁] {W₂ : Type v} {F : SimpleGraph W₁}
    {G : SimpleGraph W₂} {n b : ℕ} :
    erdosRogers F G n < b ↔
      n < b ∨ ∃ H : SimpleGraph (Fin n), G.Free H ∧
        ∀ S : Finset (Fin n), b ≤ #S → F ⊑ H.induce (S : Set (Fin n)) := by
  rw [← not_le, le_erdosRogers_iff]
  constructor
  · intro h
    by_cases hbn : b ≤ n
    · refine Or.inr ?_
      have h' : ¬ ∀ H : SimpleGraph (Fin n), G.Free H →
          ∃ S : Finset (Fin n), b ≤ #S ∧ F.Free (H.induce (S : Set (Fin n))) :=
        fun hall ↦ h ⟨hbn, hall⟩
      push Not at h'
      obtain ⟨H, hH, hall⟩ := h'
      exact ⟨H, fun hc ↦ hH.false hc.some, fun S hS ↦ hall S hS⟩
    · exact Or.inl (Nat.lt_of_not_ge hbn)
  · rintro (hnb | ⟨H, hH, hall⟩) ⟨hbn, hall'⟩
    · omega
    · obtain ⟨S, hS, hF⟩ := hall' H hH
      exact hF (hall S hS)

/-- Exact subset-size form of `erdosRogers F G n < b` for `b ≤ n`: there exists an `n`-vertex
`G`-free graph `H` in which every vertex subset of size `b` induces a copy of `F`. -/
theorem erdosRogers_lt_iff_card_eq {W₁ : Type u} [Nonempty W₁] {W₂ : Type v}
    {F : SimpleGraph W₁} {G : SimpleGraph W₂} {n b : ℕ} (hbn : b ≤ n) :
    erdosRogers F G n < b ↔
      ∃ H : SimpleGraph (Fin n), G.Free H ∧
        ∀ S : Finset (Fin n), #S = b → F ⊑ H.induce (S : Set (Fin n)) := by
  rw [erdosRogers_lt_iff]
  refine ⟨?_, fun ⟨H, hH, hall⟩ ↦ Or.inr ⟨H, hH, fun S hS ↦ ?_⟩⟩
  · rintro (hnb | ⟨H, hH, hall⟩)
    · omega
    · exact ⟨H, hH, fun S hS ↦ hall S hS.ge⟩
  · obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hS
    have hemb : H.induce (T : Set (Fin n)) ↪g H.induce (S : Set (Fin n)) :=
      { toFun := fun x ↦ ⟨x.1, hTS x.2⟩
        inj' := fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
        map_rel_iff' := Iff.rfl }
    exact (hall T hTcard).trans ⟨hemb.toCopy⟩

/-- General finite-vertex-type extraction: every `G`-free graph `H` on a finite type `V` contains an
induced `F`-free subgraph on at least `erdosRogers F G (Fintype.card V)` vertices. -/
theorem exists_free_induce_card_ge_erdosRogers {W₁ : Type u} [Nonempty W₁] {W₂ : Type v}
    {V : Type w} [Fintype V] (F : SimpleGraph W₁) (G : SimpleGraph W₂) {H : SimpleGraph V}
    (hH : G.Free H) :
    ∃ S : Finset V, erdosRogers F G (Fintype.card V) ≤ #S ∧ F.Free (H.induce (S : Set V)) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : SimpleGraph (Fin (Fintype.card V)) := H.map e.toEmbedding
  have hH' : G.Free H' := fun h ↦ hH (h.trans ⟨(Iso.map e H).symm.toCopy⟩)
  obtain ⟨S', hS'card, hF'⟩ := exists_free_induce_fin_card_ge_erdosRogers F G hH'
  refine ⟨S'.map e.symm.toEmbedding, by simpa using hS'card, ?_⟩
  rintro ⟨f⟩
  apply hF'
  refine ⟨⟨⟨fun x ↦ ⟨e (f x).1, ?_⟩, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨z, hz, hzeq⟩ := mem_map.mp (f x).2
    simpa [← hzeq] using hz
  · have hadj : H.Adj (f x).1 (f y).1 := f.toHom.map_adj hxy
    exact comap_adj.mpr ((Iso.map e H).map_rel_iff.mpr hadj)
  · apply f.injective
    apply Subtype.ext
    exact e.injective (Subtype.mk.inj hxy)

/-- If `F` has at least one edge and `1 ≤ n`, then `1 ≤ erdosRogers F G n`. -/
theorem one_le_erdosRogers_of_edge {W₁ : Type u} {W₂ : Type v} {F : SimpleGraph W₁}
    (G : SimpleGraph W₂) (hF : F.edgeSet.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ erdosRogers F G n := by
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.ind with
  | _ u v =>
    have : Nonempty W₁ := ⟨u⟩
    rw [le_erdosRogers_iff]
    refine ⟨hn, fun H _ ↦ ⟨{⟨0, hn⟩}, by simp, ?_⟩⟩
    rintro ⟨f⟩
    have hadjF : F.Adj u v := by simpa using he
    have huv : u ≠ v := F.ne_of_adj hadjF
    have hfu : (f u).1 = ⟨0, hn⟩ := mem_singleton.mp (f u).2
    have hfv : (f v).1 = ⟨0, hn⟩ := mem_singleton.mp (f v).2
    exact huv (f.injective (Subtype.ext (hfu.trans hfv.symm)))

/-- Monotonicity of `erdosRogers F G n` in `F` under subgraph containment `F₁ ⊑ F₂`: forbidding a
larger graph `F₂` permits at least as large induced subgraphs. -/
theorem erdosRogers_mono_left {W₁ : Type u} [Nonempty W₁] {W₁' : Type*} [Nonempty W₁']
    {W₂ : Type v} {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} (G : SimpleGraph W₂)
    (hF : F₁ ⊑ F₂) (n : ℕ) :
    erdosRogers F₁ G n ≤ erdosRogers F₂ G n := by
  rw [le_erdosRogers_iff]
  refine ⟨erdosRogers_le F₁ G n, fun H hH ↦ ?_⟩
  obtain ⟨S, hS, hfree⟩ := exists_free_induce_fin_card_ge_erdosRogers F₁ G hH
  exact ⟨S, hS, fun hcont ↦ hfree (hF.trans hcont)⟩

/-- Antitonicity of `erdosRogers F G n` in `G` under subgraph containment `G₁ ⊑ G₂`: a stronger
host-graph restriction `G₁`-free yields a larger minimum guaranteed `F`-free subset. -/
theorem erdosRogers_anti_right {W₁ : Type u} [Nonempty W₁] {W₂ : Type v} {W₂' : Type*}
    (F : SimpleGraph W₁) {G₁ : SimpleGraph W₂} {G₂ : SimpleGraph W₂'} (hG : G₁ ⊑ G₂) (n : ℕ) :
    erdosRogers F G₂ n ≤ erdosRogers F G₁ n := by
  rw [le_erdosRogers_iff]
  refine ⟨erdosRogers_le F G₂ n, fun H hH ↦ ?_⟩
  exact exists_free_induce_fin_card_ge_erdosRogers F G₂ (fun h ↦ hH (hG.trans h))

/-- Isomorphism invariance of `erdosRogers` in both graph arguments. -/
theorem erdosRogers_congr {W₁ : Type u} [Nonempty W₁] {W₁' : Type*} {W₂ : Type v} {W₂' : Type*}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} {G₁ : SimpleGraph W₂} {G₂ : SimpleGraph W₂'}
    (eF : F₁ ≃g F₂) (eG : G₁ ≃g G₂) (n : ℕ) :
    erdosRogers F₁ G₁ n = erdosRogers F₂ G₂ n := by
  have : Nonempty W₁' := eF.toEquiv.symm.nonempty
  apply le_antisymm
  · exact (erdosRogers_mono_left G₁ ⟨eF.toCopy⟩ n).trans
      (erdosRogers_anti_right F₂ ⟨eG.symm.toCopy⟩ n)
  · exact (erdosRogers_mono_left G₂ ⟨eF.symm.toCopy⟩ n).trans
      (erdosRogers_anti_right F₁ ⟨eG.toCopy⟩ n)

end ErdosRogers

/-! ### 2. Greedy Independent-Set Lower Bound & $f_{K_2, K_3}(n) = \Omega(\sqrt{n})$ -/

section ElementaryBounds

/-- Greedy independent-set bound: every finite graph `H` on `V` whose vertex degrees are all at most
`d` contains an independent set `I : Finset V` satisfying `Fintype.card V ≤ #I * (d + 1)`. -/
theorem exists_isIndepSet_card_mul_add_one_ge {V : Type u} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hd : ∀ v : V, H.degree v ≤ d) :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧ Fintype.card V ≤ #I * (d + 1) := by
  classical
  suffices ∀ U : Finset V, ∃ I ⊆ U, H.IsIndepSet (I : Set V) ∧ #U ≤ #I * (d + 1) by
    obtain ⟨I, -, hInd, hle⟩ := this univ
    exact ⟨I, hInd, by simpa using hle⟩
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    · let Nv : Finset V := insert v (H.neighborFinset v)
      have hNv_card : #Nv ≤ d + 1 := by
        calc #Nv ≤ #(H.neighborFinset v) + 1 := card_insert_le v (H.neighborFinset v)
          _ = H.degree v + 1 := by rw [card_neighborFinset_eq_degree]
          _ ≤ d + 1 := Nat.add_le_add_right (hd v) 1
      let U' : Finset V := U \ Nv
      have hU'_ssub : U' ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦ ?_⟩
        have hvU' : v ∈ U' := hEq ▸ hv
        exact (mem_sdiff.mp hvU').2 (mem_insert_self v _)
      obtain ⟨I', hI'U', hI'ind, hI'card⟩ := ih U' hU'_ssub
      refine ⟨insert v I', insert_subset_iff.mpr ⟨hv, hI'U'.trans sdiff_subset⟩, ?_, ?_⟩
      · intro x hx y hy hxy hadj
        rw [coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxI'
        · rcases hy with rfl | hyI'
          · exact hxy rfl
          · exact (mem_sdiff.mp (hI'U' hyI')).2
              (mem_insert_of_mem ((mem_neighborFinset H x y).mpr hadj))
        · rcases hy with rfl | hyI'
          · exact (mem_sdiff.mp (hI'U' hxI')).2
              (mem_insert_of_mem ((mem_neighborFinset H y x).mpr hadj.symm))
          · exact hI'ind hxI' hyI' hxy hadj
      · have hv_notMem : v ∉ I' :=
          fun hm' ↦ (mem_sdiff.mp (hI'U' hm')).2 (mem_insert_self v _)
        rw [card_insert_of_notMem hv_notMem, Nat.succ_mul]
        have hU_le : #U ≤ #U' + #Nv := by
          have hinter : #(U ∩ Nv) ≤ #Nv := card_le_card inter_subset_right
          have hsum : #U' + #(U ∩ Nv) = #U := card_sdiff_add_card_inter U Nv
          omega
        exact hU_le.trans (Nat.add_le_add hI'card hNv_card)

/-- An independent set `I : Finset V` in `H` induces an `F`-free subgraph whenever `F` has at least
one edge. -/
theorem free_induce_of_edge {W₁ : Type u} {V : Type v} {F : SimpleGraph W₁}
    {H : SimpleGraph V} {I : Finset V} (hI : H.IsIndepSet (I : Set V))
    (hF : F.edgeSet.Nonempty) :
    F.Free (H.induce (I : Set V)) := by
  rintro ⟨f⟩
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.ind with
  | _ u v =>
    have hadjF : F.Adj u v := by simpa using he
    have hadj : (H.induce (I : Set V)).Adj (f u) (f v) := f.toHom.map_adj hadjF
    exact hI (f u).2 (f v).2 (fun h ↦ F.ne_of_adj hadjF (f.injective (Subtype.ext h))) hadj

/-- Elementary quadratic bound $n \le 2 \cdot f_{K_2, K_3}(n)^2$ (equivalently
$f_{K_2, K_3}(n) \ge \sqrt{n / 2}$) for every $n \in \mathbb{N}$. -/
theorem le_two_mul_erdosRogers_completeGraph_two_three_sq (n : ℕ) :
    n ≤ 2 * (erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) n) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let s : ℕ := Nat.sqrt ((n - 1) / 2)
  let k : ℕ := s + 1
  suffices hk : k ≤ erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) n by
    have hsqrt : (n - 1) / 2 < k ^ 2 := by
      dsimp [k, s]
      simpa [pow_two] using Nat.lt_succ_sqrt ((n - 1) / 2)
    have hpow : k ^ 2 ≤ (erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) n) ^ 2 :=
      Nat.pow_le_pow_left hk 2
    omega
  have hk_le_n : k ≤ n := by
    have hs_le : s ≤ (n - 1) / 2 := Nat.sqrt_le_self ((n - 1) / 2)
    omega
  rw [le_erdosRogers_iff]
  refine ⟨hk_le_n, fun H hH ↦ ?_⟩
  have hK2edge : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty := ⟨s(0, 1), by simp⟩
  by_cases hex : ∃ v : Fin n, k ≤ H.degree v
  · obtain ⟨v, hv⟩ := hex
    have hInd : H.IsIndepSet (H.neighborFinset v : Set (Fin n)) := by
      intro x hx y hy hxy hadj
      rw [mem_coe, mem_neighborFinset] at hx hy
      apply hH
      let g : Fin 3 → Fin n := fun i ↦ if i = 0 then v else if i = 1 then x else y
      have hg_inj : Function.Injective g := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [g] at hij
        · rfl
        · exact absurd hij (H.ne_of_adj hx)
        · exact absurd hij (H.ne_of_adj hy)
        · exact absurd hij.symm (H.ne_of_adj hx)
        · rfl
        · exact absurd hij hxy
        · exact absurd hij.symm (H.ne_of_adj hy)
        · exact absurd hij.symm hxy
        · rfl
      refine ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, hg_inj⟩⟩
      fin_cases i <;> fin_cases j <;> simp only [top_adj, ne_eq, not_true_eq_false] at hij
      · exact hx
      · exact hy
      · exact hx.symm
      · exact hadj
      · exact hy.symm
      · exact hadj.symm
    exact ⟨H.neighborFinset v, by rwa [card_neighborFinset_eq_degree],
      free_induce_of_edge hInd hK2edge⟩
  · push Not at hex
    have hd : ∀ v : Fin n, H.degree v ≤ s := fun v ↦ by have := hex v; omega
    obtain ⟨I, hI, hIcard⟩ := exists_isIndepSet_card_mul_add_one_ge H hd
    rw [Fintype.card_fin] at hIcard
    refine ⟨I, ?_, free_induce_of_edge hI hK2edge⟩
    by_contra! hlt
    have hle_prod : #I * (s + 1) ≤ s * (s + 1) :=
      Nat.mul_le_mul_right (s + 1) (Nat.le_of_lt_succ hlt)
    have hs_sq : s * s ≤ (n - 1) / 2 := Nat.sqrt_le ((n - 1) / 2)
    have hlt_n : s * (s + 1) < n := by
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · simp [hs0, hn]
      · have hle2 : s * (s + 1) ≤ 2 * (s * s) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.two_mul]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left s hspos) (s * s)
        omega
    omega

end ElementaryBounds

/-! ### 3. Proposition 1: Ramsey Upper Bound on $f_{F, G}$ -/

section Proposition1

/-- Every graph Ramsey number `edgeRamseyNumber₂ G K_t` with nonempty `W` and `1 ≤ t` is at least
`1`. -/
theorem one_le_edgeRamseyNumber₂_completeGraph {W : Type u} [Finite W] [Nonempty W]
    (G : SimpleGraph W) {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin t)) := by
  by_contra! hlt
  have h0 : edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin t)) = 0 := by omega
  have hram : (⊤ : SimpleGraph (Fin 0)).IsEdgeRamsey₂ G (⊤ : SimpleGraph (Fin t)) := by
    rw [← edgeRamseyNumber₂_le_iff, h0]
  let C₀ : (⊤ : SimpleGraph (Fin 0)).EdgeLabeling (Fin 2) := fun e ↦ Fin.elim0 e.1.out.1
  rcases isEdgeRamsey₂_iff.mp hram C₀ with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · obtain ⟨w⟩ := ‹Nonempty W›
    exact Fin.elim0 (f w)
  · exact Fin.elim0 (g ⟨0, ht⟩)

/-- **Proposition 1**: for any nonempty finite graphs `F` and `G` and any `1 ≤ t`,
$$f_{F, G}(r(G, t) - 1) < r(F, t),$$
where $r(H, t) = \mathrm{edgeRamseyNumber₂}(H, K_t)$. -/
theorem erdosRogers_ramsey_sub_one_lt {W₁ : Type u} [Finite W₁] [Nonempty W₁]
    {W₂ : Type v} [Finite W₂] [Nonempty W₂] (F : SimpleGraph W₁) (G : SimpleGraph W₂)
    {t : ℕ} (ht : 1 ≤ t) :
    erdosRogers F G (edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin t)) - 1) <
      edgeRamseyNumber₂ F (⊤ : SimpleGraph (Fin t)) := by
  classical
  set N : ℕ := edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin t)) - 1
  set m : ℕ := edgeRamseyNumber₂ F (⊤ : SimpleGraph (Fin t))
  have hposG : 1 ≤ edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin t)) :=
    one_le_edgeRamseyNumber₂_completeGraph G ht
  have hN_lt : N < edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin t)) := by omega
  have hnotRam : ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ G (⊤ : SimpleGraph (Fin t)) := by
    rwa [← edgeRamseyNumber₂_le_iff, not_le]
  rw [isEdgeRamsey₂_iff] at hnotRam
  push Not at hnotRam
  obtain ⟨C, hGfree, hKtfree⟩ := hnotRam
  have hGfree' : G.Free (C.labelGraph 0) := fun ⟨f⟩ ↦ hGfree.false f
  have hKtfree' : (⊤ : SimpleGraph (Fin t)).Free (C.labelGraph 1) := fun ⟨f⟩ ↦ hKtfree.false f
  rw [erdosRogers_lt_iff]
  by_cases hNm : N < m
  · exact Or.inl hNm
  · refine Or.inr ⟨C.labelGraph 0, hGfree', fun S hS ↦ ?_⟩
    obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hS
    let eT : Fin m ≃ T :=
      (Equiv.cast (by rw [Fintype.card_coe, hTcard])).trans (Fintype.equivFin T).symm
    let eEmb : Fin m ↪ Fin N := eT.toEmbedding.trans (Function.Embedding.subtype _)
    let g : Copy (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin N)) :=
      ⟨⟨eEmb, fun {i j} hij ↦ (top_adj _ _).mpr (eEmb.injective.ne ((top_adj _ _).mp hij))⟩,
        eEmb.injective⟩
    have hmRam : (⊤ : SimpleGraph (Fin m)).IsEdgeRamsey₂ F (⊤ : SimpleGraph (Fin t)) :=
      isEdgeRamsey₂_top_edgeRamseyNumber₂ F (⊤ : SimpleGraph (Fin t))
    rcases isEdgeRamsey₂_iff.mp hmRam (C.pullback g.toHom) with h₀ | h₁
    · have hsub : (C.pullback g.toHom).labelGraph 0 ⊑
          (C.labelGraph 0).induce (S : Set (Fin N)) := by
        refine ⟨⟨⟨fun i ↦ ⟨eEmb i, hTS (eT i).2⟩, fun {i j} hij ↦ ?_⟩,
          fun i j hij ↦ eEmb.injective (Subtype.mk.inj hij)⟩⟩
        rw [EdgeLabeling.labelGraph_adj] at hij
        exact comap_adj.mpr ((EdgeLabeling.labelGraph_adj (C := C) (x := eEmb i) (y := eEmb j)).mpr
          ⟨g.toHom.map_adj hij.1, hij.2⟩)
      exact h₀.trans hsub
    · exfalso
      exact hKtfree' (h₁.trans (g.isContained_labelGraph_pullback C 1))

end Proposition1

/-! ### 4. Graph Blowups and $\mathrm{hom}(G)$-Freeness -/

section HomFree

/-- A graph `F` on `W₁` is **$\mathrm{hom}(G)$-free** (`IsHomFree F G`) if no blowup
`B` of `F` contains a copy of `G`. -/
def IsHomFree {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁) (G : SimpleGraph W₂) : Prop :=
  ∀ ⦃V : Type v⦄ (B : SimpleGraph V), IsBlowup B F → G.Free B

/-- Definitional unfolding of `IsHomFree`. -/
lemma isHomFree_def {W₁ : Type u} {W₂ : Type v} (F : SimpleGraph W₁) (G : SimpleGraph W₂) :
    IsHomFree F G = ∀ ⦃V : Type v⦄ (B : SimpleGraph V), IsBlowup B F → G.Free B := by rfl

/-- A graph `G` admits a homomorphism into `F` if and only if some blowup of `F` contains `G`. -/
theorem nonempty_hom_iff_exists_isBlowup_isContained {W₁ : Type u} {W₂ : Type v}
    {F : SimpleGraph W₁} {G : SimpleGraph W₂} :
    Nonempty (G →g F) ↔ ∃ (V : Type v) (B : SimpleGraph V), IsBlowup B F ∧ G ⊑ B := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨W₂, F.comap φ, ⟨φ, rfl⟩, ?_⟩, fun ⟨_, B, ⟨f, hf⟩, ⟨c⟩⟩ ↦ ?_⟩
  · exact ⟨Copy.ofLE G (F.comap φ) fun _ _ hadj ↦ φ.map_adj hadj⟩
  · exact ⟨(RelHom.mk f fun hadj ↦ by rw [hf] at hadj; exact hadj).comp c.toHom⟩

/-- `F` is $\mathrm{hom}(G)$-free if and only if there is no graph homomorphism `G →g F`. -/
@[simp, grind =]
theorem isHomFree_iff_isEmpty_hom {W₁ : Type u} {W₂ : Type v} {F : SimpleGraph W₁}
    {G : SimpleGraph W₂} :
    IsHomFree F G ↔ IsEmpty (G →g F) := by
  rw [← not_nonempty_iff, nonempty_hom_iff_exists_isBlowup_isContained, isHomFree_def]
  push Not
  rfl

/-- Every $\mathrm{hom}(G)$-free graph `F` is `G`-free (`G.Free F`). -/
theorem free_of_isHomFree {W₁ : Type u} {W₂ : Type v} {F : SimpleGraph W₁} {G : SimpleGraph W₂}
    (h : IsHomFree F G) : G.Free F := by
  rintro ⟨c⟩
  exact (isHomFree_iff_isEmpty_hom.mp h).false c.toHom

/-- Isomorphism invariance of `IsHomFree` in both graph arguments. -/
theorem isHomFree_congr {W₁ : Type u} {W₁' : Type*} {W₂ : Type v} {W₂' : Type*}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} {G₁ : SimpleGraph W₂} {G₂ : SimpleGraph W₂'}
    (eF : F₁ ≃g F₂) (eG : G₁ ≃g G₂) :
    IsHomFree F₁ G₁ ↔ IsHomFree F₂ G₂ := by
  simp only [isHomFree_iff_isEmpty_hom, ← not_nonempty_iff]
  exact not_congr ⟨fun ⟨φ⟩ ↦ ⟨eF.toHom.comp (φ.comp eG.symm.toHom)⟩,
    fun ⟨ψ⟩ ↦ ⟨eF.symm.toHom.comp (ψ.comp eG.toHom)⟩⟩

/-- Downward monotonicity of `IsHomFree` in `F` (`F₁ ⊑ F₂`) and upward monotonicity in `G`
(`G₁ ⊑ G₂`). -/
theorem isHomFree_mono {W₁ : Type u} {W₁' : Type*} {W₂ : Type v} {W₂' : Type*}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} {G₁ : SimpleGraph W₂} {G₂ : SimpleGraph W₂'}
    (h : IsHomFree F₂ G₁) (hF : F₁ ⊑ F₂) (hG : G₁ ⊑ G₂) :
    IsHomFree F₁ G₂ := by
  rw [isHomFree_iff_isEmpty_hom] at h ⊢
  obtain ⟨cF⟩ := hF
  obtain ⟨cG⟩ := hG
  exact ⟨fun φ ↦ h.false (cF.toHom.comp (φ.comp cG.toHom))⟩

/-- For finite `G`, `F` is $\mathrm{hom}(G)$-free if and only if no finite blowup of `F` on `Fin m`
contains `G`. -/
theorem isHomFree_iff_forall_fin_isBlowup {W₁ : Type u} {W₂ : Type v} [Finite W₂]
    {F : SimpleGraph W₁} {G : SimpleGraph W₂} :
    IsHomFree F G ↔ ∀ (m : ℕ) (B : SimpleGraph (Fin m)), IsBlowup B F → G.Free B := by
  rw [isHomFree_iff_isEmpty_hom]
  refine ⟨fun h m B ⟨f, hf⟩ ⟨c⟩ ↦
      h.false ((RelHom.mk f fun hadj ↦ by rw [hf] at hadj; exact hadj).comp c.toHom),
    fun h ↦ ⟨fun φ ↦ ?_⟩⟩
  cases nonempty_fintype W₂
  let e : W₂ ≃ Fin (Fintype.card W₂) := Fintype.equivFin W₂
  let B : SimpleGraph (Fin (Fintype.card W₂)) := F.comap (φ ∘ e.symm)
  apply h (Fintype.card W₂) B ⟨φ ∘ e.symm, rfl⟩
  refine ⟨⟨⟨e, fun {x y} hxy ↦ ?_⟩, e.injective⟩⟩
  change F.Adj (φ (e.symm (e x))) (φ (e.symm (e y)))
  simpa using φ.map_adj hxy

/-- If `G` is bipartite (`G.IsBipartite`) and `F` contains at least one edge, then `F` is not
$\mathrm{hom}(G)$-free (some blowup of `F` contains `G`). -/
theorem not_isHomFree_of_isBipartite {W₁ : Type u} {W₂ : Type v} {F : SimpleGraph W₁}
    {G : SimpleGraph W₂} (hG : G.IsBipartite) (hF : F.edgeSet.Nonempty) :
    ¬ IsHomFree F G := by
  rw [isHomFree_iff_isEmpty_hom, not_isEmpty_iff]
  obtain ⟨c⟩ := hG
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.ind with
  | _ u₀ u₁ =>
    have hadjF : F.Adj u₀ u₁ := by simpa using he
    refine ⟨⟨fun x ↦ if c x = 0 then u₀ else u₁, fun {x y} hxy ↦ ?_⟩⟩
    have hne : c x ≠ c y := c.valid hxy
    have hc0 : c x = 0 ∨ c x = 1 := by have := (c x).2; omega
    have hc1 : c y = 0 ∨ c y = 1 := by have := (c y).2; omega
    rcases hc0 with hx | hx <;> rcases hc1 with hy | hy
    · exact absurd (hx.trans hy.symm) hne
    · simp [hx, hy, hadjF]
    · simp [hx, hy, hadjF.symm]
    · exact absurd (hx.trans hy.symm) hne

/-- If `G` is a complete graph (`⊤ : SimpleGraph W₂`), then `F` is $\mathrm{hom}(G)$-free if and
only if `F` is `G`-free: every homomorphism out of a clique is injective. -/
theorem isHomFree_top_iff_free {W₁ : Type u} {W₂ : Type v} {F : SimpleGraph W₁} :
    IsHomFree F (⊤ : SimpleGraph W₂) ↔ (⊤ : SimpleGraph W₂).Free F := by
  rw [isHomFree_iff_isEmpty_hom]
  refine ⟨fun h ⟨c⟩ ↦ h.false c.toHom, fun h ↦ ⟨fun φ ↦ h ⟨⟨φ, fun x y hxy ↦ ?_⟩⟩⟩⟩
  by_contra hne
  have hadj : F.Adj (φ x) (φ y) := φ.map_adj ((top_adj x y).mpr hne)
  rw [hxy] at hadj
  exact F.loopless.irrefl (φ y) hadj

end HomFree

/-! ### 5. Concrete Non-Vacuity Benchmarks -/

section Benchmarks

/-- Concrete benchmark on `Fin 2`, `Fin 3`, and `Fin 5`: `K₂` is $\mathrm{hom}(K_3)$-free (since
`K₂` is triangle-free), `K₂` is not $\mathrm{hom}(\overline{K_3})$-free, and
$2 \le f_{K_2, K_3}(5)$. -/
theorem erdosRogers_and_isHomFree_benchmarks :
    IsHomFree (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ IsHomFree (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 3)) ∧
      2 ≤ erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isHomFree_top_iff_free]
    rintro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle
  · apply not_isHomFree_of_isBipartite
    · exact ⟨Coloring.mk (fun _ ↦ 0) fun hadj ↦ False.elim hadj⟩
    · exact ⟨s(0, 1), by simp⟩
  · have h := le_two_mul_erdosRogers_completeGraph_two_three_sq 5
    by_contra! hlt
    have hk : erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) 5 ≤ 1 := by omega
    have hsq : (erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) 5) ^ 2 ≤ 1 := by
      simpa using Nat.pow_le_pow_left hk 2
    omega

end Benchmarks

end Papers.arxiv_2407_03121
