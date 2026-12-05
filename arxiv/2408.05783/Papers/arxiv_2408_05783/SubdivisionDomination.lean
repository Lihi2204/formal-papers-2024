module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import Papers.arxiv_2408_05783.SubdivisionVertexBound

/-!
# Characterization of Exact Double Domination in Subdivision Graphs

Formalization of the subdivision-partition and $\mathcal{G}$-family characterizations of finite
simple graphs whose 1-subdivision $S(G)$ admits an exact doubly dominating set, together with the
cardinality formula $|D| = 4 |V(G)| / 3$, the triangle-free equivalence with $G \in \mathcal{G}$,
and the $C_3$ counterexample to the literal simple-graph edge-contraction converse, corresponding
to `main.tex`, lines 209–256, of Ali Behtoei and Rozhin Zarifian, *Exact double
domination in subdivision, Mycielskian and middle graphs* (arXiv:2408.05783v1).

## Main declarations

- **Characterization of exact double domination in $S(G)$** (`Papers.arxiv_2408_05783`):
  - `isSubdivisionPartition_notMem_inl_of_isExactDoubleDominatingSet_subdivision`,
    `three_mul_ncard_of_isExactDoubleDominatingSet_subdivision`,
    `three_dvd_natCard_of_isExactDoubleDominatingSet_subdivision`,
    `ncard_of_isExactDoubleDominatingSet_subdivision`,
    `exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition`,
    `inSubdivisionFamily_imp_hasSubdivisionPartition`,
    `inSubdivisionFamily_imp_exists_isExactDoubleDominatingSet_subdivision`,
    `inSubdivisionFamily_iff_exists_isSubdivisionPartition_triangleFree`,
    `inSubdivisionFamily_iff_exists_chordedSubdivision`,
    `exists_isExactDoubleDominatingSet_subdivision_iff_exists_chordedSubdivision`,
    `exists_isExactDoubleDominatingSet_subdivision_iff_inSubdivisionFamily_of_cliqueFree`,
    `not_inSubdivisionFamily_cycleGraph_three`.

## Source correspondence

- `\label{S(G)}` (`main.tex`, lines 209–256):
  `three_mul_ncard_of_isExactDoubleDominatingSet_subdivision`,
  `ncard_of_isExactDoubleDominatingSet_subdivision`,
  `exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition`,
  `inSubdivisionFamily_imp_exists_isExactDoubleDominatingSet_subdivision`,
  `exists_isExactDoubleDominatingSet_subdivision_iff_exists_chordedSubdivision`,
  `exists_isExactDoubleDominatingSet_subdivision_iff_inSubdivisionFamily_of_cliqueFree`,
  `not_inSubdivisionFamily_cycleGraph_three`.

## Formalization Notes

In `main.tex`, lines 209–213 and 254–255, the reverse implication states that if
$S(G)$ admits an exact doubly dominating set $D$, then $G \in \mathcal{G}$ (obtained by contracting
one incident edge of each $v_i \in \Omega = V(G) \setminus D$). When the two neighbors of a vertex
in $\Omega$ are already adjacent in $G$, edge contraction produces a parallel edge (a multigraph)
rather than a simple graph in $\Gamma$: specifically, $G = C_3$ (`cycleGraph 3`) satisfies
`isExactDoubleDominatingSet_subdivision_cycleGraph_three`, yet
`not_inSubdivisionFamily_cycleGraph_three` proves $C_3 \notin \mathcal{G}$. Replacing
$G \in \mathcal{G}$ by `HasSubdivisionPartition G`
(`exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition`) — or equivalently by
chorded subdivisions $S_{M, C}(H)$ with $C \le M$ retaining chords parallel to subdivided matching
edges (`exists_isExactDoubleDominatingSet_subdivision_iff_exists_chordedSubdivision`) — gives the
exact characterization for all finite simple graphs, and equivalence with $G \in \mathcal{G}$ holds
whenever no $\Omega$-vertex lies in a triangle (in particular for all triangle-free graphs,
`exists_isExactDoubleDominatingSet_subdivision_iff_inSubdivisionFamily_of_cliqueFree`).
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

section SubdivisionCharacterization

universe u
variable {V : Type u} {W : Type*}

private lemma iso_isSubdivisionPartition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (Ω : Set V) :
    IsSubdivisionPartition H (e '' Ω) ↔ IsSubdivisionPartition G Ω := by
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine ⟨fun h u hu v hv huv hadj ↦
      h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne huv) (e.map_adj_iff.mpr hadj), ?_⟩
    rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
    exact h hu hv (fun h' ↦ huv (congrArg e h')) (e.map_adj_iff.mp hadj)
  · refine ⟨fun h u hu ↦ ?_, ?_⟩
    · have hc := h (e u) ⟨u, hu, rfl⟩
      have himg : H.neighborSet (e u) = e '' G.neighborSet u := by
        ext z; constructor
        · intro hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          exact e.map_adj_iff.mp (by simpa using hz)
        · rintro ⟨w, hw, rfl⟩; exact e.map_adj_iff.mpr hw
      rwa [himg, Set.ncard_image_of_injective _ e.injective] at hc
    · rintro h _ ⟨u, hu, rfl⟩
      have himg : H.neighborSet (e u) = e '' G.neighborSet u := by
        ext z; constructor
        · intro hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          exact e.map_adj_iff.mp (by simpa using hz)
        · rintro ⟨w, hw, rfl⟩; exact e.map_adj_iff.mpr hw
      rw [himg, Set.ncard_image_of_injective _ e.injective]; exact h u hu
  · refine ⟨fun h w hw ↦ ?_, fun h z hz ↦ ?_⟩
    · have hew : e w ∉ e '' Ω := fun ⟨u, hu, heu⟩ ↦ hw (e.injective heu ▸ hu)
      obtain ⟨_, ⟨⟨u, hu, rfl⟩, hadj⟩, huniq⟩ := h (e w) hew
      refine ⟨u, ⟨hu, e.map_adj_iff.mp hadj⟩, fun u' ⟨hu', hadj'⟩ ↦ ?_⟩
      exact e.injective (huniq (e u') ⟨⟨u', hu', rfl⟩, e.map_adj_iff.mpr hadj'⟩)
    · obtain ⟨w, rfl⟩ := e.surjective z
      have hw : w ∉ Ω := fun hw ↦ hz ⟨w, hw, rfl⟩
      obtain ⟨u, ⟨hu, hadj⟩, huniq⟩ := h w hw
      refine ⟨e u, ⟨⟨u, hu, rfl⟩, e.map_adj_iff.mpr hadj⟩, ?_⟩
      rintro _ ⟨⟨u', hu', rfl⟩, hadj'⟩
      exact congrArg e (huniq u' ⟨hu', e.map_adj_iff.mp hadj'⟩)

private lemma iso_hasSubdivisionPartition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasSubdivisionPartition G ↔ HasSubdivisionPartition H :=
  ⟨fun ⟨Ω, hΩ⟩ ↦ ⟨e '' Ω, (iso_isSubdivisionPartition_iff e Ω).mpr hΩ⟩,
    fun ⟨Ω', hΩ'⟩ ↦ ⟨e ⁻¹' Ω', (iso_isSubdivisionPartition_iff e (e ⁻¹' Ω')).mp
      (by rwa [e.surjective.image_preimage])⟩⟩

private lemma adj_inr_mem_of_notMem_inl [Finite V] {G : SimpleGraph V}
    {D : Set (V ⊕ G.edgeSet)} (hD : IsExactDoubleDominatingSet (subdivision G) D)
    {u : V} (hu : Sum.inl u ∉ D) {e : G.edgeSet} (hue : u ∈ (e : Sym2 V)) :
    Sum.inr e ∈ D ∧ Sum.inl (Sym2.Mem.other hue) ∈ D := by
  let w := Sym2.Mem.other hue
  have he_spec : s(u, w) = (e : Sym2 V) := Sym2.other_spec hue
  have huw : u ≠ w := G.ne_of_adj (G.mem_edgeSet.mp (he_spec ▸ e.2))
  have hsub : (subdivision G).closedNeighborSet (Sum.inr e) ∩ D ⊆ {Sum.inr e, Sum.inl w} := by
    rintro z ⟨hzN, hzD⟩
    rw [mem_closedNeighborSet] at hzN
    rcases hzN with rfl | hadj
    · exact Set.mem_insert _ _
    · cases z with
      | inr _ => simp at hadj
      | inl v =>
        have hv : v ∈ s(u, w) := he_spec.symm ▸ hadj
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact absurd hzD hu
        · exact Set.mem_insert_of_mem _ rfl
  have heq : (subdivision G).closedNeighborSet (Sum.inr e) ∩ D = {Sum.inr e, Sum.inl w} :=
    Set.eq_of_subset_of_ncard_le hsub
      (by rw [hD.ncard_closedNeighborSet_inter, Set.ncard_pair (by simp)])
  have hmem1 : Sum.inr e ∈ (subdivision G).closedNeighborSet (Sum.inr e) ∩ D := by
    rw [heq]; exact Set.mem_insert _ _
  have hmem2 : Sum.inl w ∈ (subdivision G).closedNeighborSet (Sum.inr e) ∩ D := by
    rw [heq]; exact Set.mem_insert_of_mem _ rfl
  exact ⟨hmem1.2, hmem2.2⟩

/-- If `D` is an exact doubly dominating set of `subdivision G`, then the omitted original
vertices `{v : V | Sum.inl v ∉ D}` form a subdivision partition of `G`. -/
theorem isSubdivisionPartition_notMem_inl_of_isExactDoubleDominatingSet_subdivision [Finite V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D) :
    IsSubdivisionPartition G {v : V | Sum.inl v ∉ D} := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu w hw huw hadj
    let e : G.edgeSet := ⟨s(u, w), hadj⟩
    have hsub : (subdivision G).closedNeighborSet (Sum.inr e) ∩ D ⊆ {Sum.inr e} := by
      rintro z ⟨hzN, hzD⟩
      rw [mem_closedNeighborSet] at hzN
      rcases hzN with rfl | hadj_z
      · exact Set.mem_singleton _
      · cases z with
        | inr _ => simp at hadj_z
        | inl v =>
          rcases Sym2.mem_iff.mp hadj_z with rfl | rfl
          · exact absurd hzD hu
          · exact absurd hzD hw
    have hle := (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)
    have hc := hD.ncard_closedNeighborSet_inter (Sum.inr e)
    omega
  · intro u hu
    have hsub_all : (subdivision G).neighborSet (Sum.inl u) ⊆ D := by
      rintro z hadj
      cases z with
      | inl _ => simp at hadj
      | inr e => exact (adj_inr_mem_of_notMem_inl hD hu hadj).1
    have heq : (subdivision G).neighborSet (Sum.inl u) ∩ D =
        (subdivision G).neighborSet (Sum.inl u) := Set.inter_eq_left.mpr hsub_all
    rw [← ncard_neighborSet_subdivision_inl G u, ← heq]
    exact hD.ncard_neighborSet_inter_of_notMem hu
  · intro w hw
    have hwD : Sum.inl w ∈ D := not_not.mp hw
    obtain ⟨z, ⟨hzD, hadjz⟩, huniq⟩ := hD.existsUnique_adj_mem hwD
    cases z with
    | inl _ => simp at hadjz
    | inr e =>
      let u := Sym2.Mem.other hadjz
      have he_spec : s(w, u) = (e : Sym2 V) := Sym2.other_spec hadjz
      have hadj_uw : G.Adj u w :=
        (by rw [← G.mem_edgeSet, he_spec]; exact e.2 : G.Adj w u).symm
      have hu_notD : Sum.inl u ∉ D := fun huD ↦
        hD.not_mem_subdivision_and_endpoints_mem he_spec.symm hwD huD hzD
      refine ⟨u, ⟨hu_notD, hadj_uw⟩, fun u' ⟨hu'_notD, hadj'⟩ ↦ ?_⟩
      let e' : G.edgeSet := ⟨s(u', w), hadj'⟩
      have he'_mem : u' ∈ (e' : Sym2 V) := Sym2.mem_mk_left u' w
      have he'_D : Sum.inr e' ∈ D := (adj_inr_mem_of_notMem_inl hD hu'_notD he'_mem).1
      have he'_adj : (subdivision G).Adj (Sum.inl w) (Sum.inr e') := Sym2.mem_mk_right u' w
      have he_eq : e' = e := Sum.inr.inj (huniq (Sum.inr e') ⟨he'_D, he'_adj⟩)
      have hs_eq : s(w, u') = s(w, u) := by
        calc s(w, u') = s(u', w) := Sym2.eq_swap
          _ = (e' : Sym2 V) := rfl
          _ = (e : Sym2 V) := congrArg Subtype.val he_eq
          _ = s(w, u) := he_spec.symm
      exact Sym2.congr_right.mp hs_eq

private lemma natCard_eq_three_mul_ncard_of_isSubdivisionPartition [Finite V]
    {G : SimpleGraph V} {Ω : Set V} (hΩ : IsSubdivisionPartition G Ω) :
    Nat.card V = 3 * Ω.ncard ∧ (Set.univ \ Ω).ncard = 2 * Ω.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hindep, hdeg, huniq⟩ := hΩ
  let f : (Set.univ \ Ω : Set V) → Ω := fun w ↦
    ⟨(huniq w.1 w.2.2).choose, (huniq w.1 w.2.2).choose_spec.1.1⟩
  have hfib : ∀ u : Ω, Fintype.card {w : (Set.univ \ Ω : Set V) // f w = u} = 2 := by
    intro u
    let g : {w : (Set.univ \ Ω : Set V) // f w = u} → G.neighborSet u.1 := fun w ↦
      ⟨w.1.1, by
        have hfu : (huniq w.1.1 w.1.2.2).choose = u.1 := congrArg Subtype.val w.2
        exact hfu ▸ (huniq w.1.1 w.1.2.2).choose_spec.1.2⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun w₁ w₂ h ↦ ?_, ?_⟩
      · have hval := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext hval)
      rintro ⟨v, hv⟩
      have hv_notΩ : v ∉ Ω := fun hvΩ ↦ hindep u.2 hvΩ (G.ne_of_adj hv) hv
      have hchoose : (huniq v hv_notΩ).choose = u.1 :=
        ((huniq v hv_notΩ).choose_spec.2 u.1 ⟨u.2, hv⟩).symm
      exact ⟨⟨⟨v, trivial, hv_notΩ⟩, Subtype.ext hchoose⟩, rfl⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective g hg_bij),
      Nat.card_coe_set_eq]
    exact hdeg u.1 u.2
  have hsdiff : (Set.univ \ Ω).ncard = 2 * Ω.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv f),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have htot : (Set.univ \ Ω).ncard + Ω.ncard = Nat.card V := by
    rw [Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ Ω), Set.ncard_univ]
  exact ⟨by omega, hsdiff⟩

/-- Every exact doubly dominating set `D` of `subdivision G` satisfies `3 * |D| = 4 * |V(G)|`. -/
theorem three_mul_ncard_of_isExactDoubleDominatingSet_subdivision [Finite V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D) :
    3 * D.ncard = 4 * Nat.card V := by
  let Ω : Set V := {v : V | Sum.inl v ∉ D}
  have hΩ : IsSubdivisionPartition G Ω :=
    isSubdivisionPartition_notMem_inl_of_isExactDoubleDominatingSet_subdivision hD
  obtain ⟨hV, hsdiff⟩ := natCard_eq_three_mul_ncard_of_isSubdivisionPartition hΩ
  have hinl_eq : D ∩ Set.range Sum.inl = Sum.inl '' (Set.univ \ Ω) := by
    ext x; cases x with
    | inl v => simp [Ω]
    | inr e => simp
  have hinl_card : (D ∩ Set.range Sum.inl).ncard = 2 * Ω.ncard := by
    rw [hinl_eq, Set.ncard_image_of_injective _ Sum.inl_injective, hsdiff]
  have hD_card := hD.ncard_subdivision_eq_two_mul_inter_range_inl
  omega

/-- If `subdivision G` admits an exact doubly dominating set, then `3 ∣ |V(G)|`. -/
theorem three_dvd_natCard_of_isExactDoubleDominatingSet_subdivision [Finite V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D) : 3 ∣ Nat.card V := by
  have h := three_mul_ncard_of_isExactDoubleDominatingSet_subdivision hD
  omega

/-- Every exact doubly dominating set `D` of `subdivision G` has cardinality `4 * |V(G)| / 3`. -/
theorem ncard_of_isExactDoubleDominatingSet_subdivision [Finite V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D) :
    D.ncard = 4 * Nat.card V / 3 := by
  have h := three_mul_ncard_of_isExactDoubleDominatingSet_subdivision hD
  omega

private lemma isExactDoubleDominatingSet_subdivision_of_isSubdivisionPartition
    {G : SimpleGraph V} {Ω : Set V} (hΩ : IsSubdivisionPartition G Ω) :
    IsExactDoubleDominatingSet (subdivision G)
      ((Sum.inl '' (Set.univ \ Ω)) ∪
        (Sum.inr '' {e : G.edgeSet | ∃ u ∈ Ω, u ∈ (e : Sym2 V)})) := by
  let D : Set (V ⊕ G.edgeSet) :=
    (Sum.inl '' (Set.univ \ Ω)) ∪ (Sum.inr '' {e : G.edgeSet | ∃ u ∈ Ω, u ∈ (e : Sym2 V)})
  rw [isExactDoubleDominatingSet_iff_mem_and_notMem]
  refine ⟨?_, ?_⟩
  · intro x hxD
    rcases hxD with ⟨w, ⟨_, hwΩ⟩, rfl⟩ | ⟨e, ⟨u, huΩ, hue⟩, rfl⟩
    · obtain ⟨u, ⟨huΩ, hadj⟩, huniq⟩ := hΩ.2.2 w hwΩ
      let e₀ : G.edgeSet := ⟨s(u, w), hadj⟩
      have he₀_D : Sum.inr e₀ ∈ D :=
        Or.inr ⟨e₀, ⟨u, huΩ, Sym2.mem_mk_left u w⟩, rfl⟩
      have he₀_adj : (subdivision G).Adj (Sum.inl w) (Sum.inr e₀) := Sym2.mem_mk_right u w
      refine ⟨Sum.inr e₀, ⟨he₀_D, he₀_adj⟩, ?_⟩
      rintro z ⟨hzD, hadjz⟩
      cases z with
      | inl _ => simp at hadjz
      | inr e' =>
        rcases hzD with ⟨_, _, h⟩ | ⟨_, ⟨u', hu'Ω, hu'e'⟩, he'_eq⟩
        · cases h
        · cases he'_eq
          rcases e' with ⟨e_val, he_mem⟩
          induction e_val using Sym2.ind with
          | _ a b =>
            have hu'_ne_w : u' ≠ w := fun h ↦ hwΩ (h ▸ hu'Ω)
            simp only [subdivision_adj_inl_inr, Sym2.mem_iff] at hu'e' hadjz
            have hadj_u'w : G.Adj u' w := by
              rcases hu'e' with rfl | rfl <;> rcases hadjz with rfl | rfl
              · exact absurd rfl hu'_ne_w
              · exact he_mem
              · exact he_mem.symm
              · exact absurd rfl hu'_ne_w
            have hu'_eq : u' = u := huniq u' ⟨hu'Ω, hadj_u'w⟩
            subst hu'_eq
            congr 1; ext1
            rcases hu'e' with rfl | rfl <;> rcases hadjz with rfl | rfl
            · exact absurd rfl hu'_ne_w
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hu'_ne_w
    · let w := Sym2.Mem.other hue
      have he_spec : s(u, w) = (e : Sym2 V) := Sym2.other_spec hue
      have hadj_uw : G.Adj u w := G.mem_edgeSet.mp (he_spec ▸ e.2)
      have huw : u ≠ w := G.ne_of_adj hadj_uw
      have hwΩ : w ∉ Ω := fun hw ↦ hΩ.1 huΩ hw huw hadj_uw
      have hw_D : Sum.inl w ∈ D := Or.inl ⟨w, ⟨trivial, hwΩ⟩, rfl⟩
      have hw_adj : (subdivision G).Adj (Sum.inr e) (Sum.inl w) := by
        rw [subdivision_adj_inr_inl, ← he_spec]; exact Sym2.mem_mk_right u w
      refine ⟨Sum.inl w, ⟨hw_D, hw_adj⟩, ?_⟩
      rintro z ⟨hzD, hadjz⟩
      cases z with
      | inr _ => simp at hadjz
      | inl v =>
        have hv_notΩ : v ∉ Ω := by
          rcases hzD with ⟨v', ⟨_, hv'Ω⟩, hv'eq⟩ | ⟨_, _, h⟩
          · cases hv'eq; exact hv'Ω
          · cases h
        have hv_mem : v ∈ s(u, w) := he_spec.symm ▸ hadjz
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · exact absurd huΩ hv_notΩ
        · rfl
  · intro x hxD
    cases x with
    | inl u =>
      have huΩ : u ∈ Ω := by
        by_contra hu_notΩ
        exact hxD (Or.inl ⟨u, ⟨trivial, hu_notΩ⟩, rfl⟩)
      have hsub : (subdivision G).neighborSet (Sum.inl u) ⊆ D := by
        rintro z hadj
        cases z with
        | inl _ => simp at hadj
        | inr e => exact Or.inr ⟨e, ⟨u, huΩ, hadj⟩, rfl⟩
      rw [Set.inter_eq_left.mpr hsub]
      let f : G.neighborSet u → {e : G.edgeSet | u ∈ (e : Sym2 V)} :=
        fun w ↦ ⟨⟨s(u, w.1), w.2⟩, Sym2.mem_mk_left u w.1⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun w₁ w₂ h ↦ Subtype.ext (Sym2.congr_right.mp
          (congrArg (fun d ↦ (d.1 : Sym2 V)) h)), fun ⟨e, hue⟩ ↦ ?_⟩
        have hspec : s(u, Sym2.Mem.other hue) = (e : Sym2 V) := Sym2.other_spec hue
        have hadj : G.Adj u (Sym2.Mem.other hue) := by rw [← G.mem_edgeSet, hspec]; exact e.2
        exact ⟨⟨Sym2.Mem.other hue, hadj⟩, Subtype.ext (Subtype.ext hspec)⟩
      rw [neighborSet_subdivision_inl, Sum.inr_injective.encard_image]
      have hcard_eq : ({e : G.edgeSet | u ∈ (e : Sym2 V)} : Set G.edgeSet).encard =
          (G.neighborSet u).encard :=
        Set.encard_congr (Equiv.ofBijective f hf_bij).symm
      rw [hcard_eq]
      have hfin : (G.neighborSet u).Finite := by
        by_contra hinf
        have h0 := hΩ.2.1 u huΩ
        rw [Set.Infinite.ncard hinf] at h0
        omega
      rw [← hfin.cast_ncard_eq, hΩ.2.1 u huΩ]; norm_cast
    | inr e =>
      rcases e with ⟨e_val, he_mem⟩
      induction e_val using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj he_mem
        have haΩ : a ∉ Ω := fun ha ↦
          hxD (Or.inr ⟨⟨s(a, b), he_mem⟩, ⟨a, ha, Sym2.mem_mk_left a b⟩, rfl⟩)
        have hbΩ : b ∉ Ω := fun hb ↦
          hxD (Or.inr ⟨⟨s(a, b), he_mem⟩, ⟨b, hb, Sym2.mem_mk_right a b⟩, rfl⟩)
        have heq : (subdivision G).neighborSet (Sum.inr ⟨s(a, b), he_mem⟩) ∩ D =
            {Sum.inl a, Sum.inl b} := by
          ext z; cases z with
          | inl v =>
            simp only [Set.mem_inter_iff, mem_neighborSet, subdivision_adj_inr_inl, Sym2.mem_iff,
              Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
            refine ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, ?_⟩⟩
            rcases hv with rfl | rfl
            · exact Or.inl ⟨v, ⟨trivial, haΩ⟩, rfl⟩
            · exact Or.inl ⟨v, ⟨trivial, hbΩ⟩, rfl⟩
          | inr _ => simp
        rw [heq, Set.encard_pair (Sum.inl_injective.ne hab)]

/-- Exact characterization of when `subdivision G` admits an exact doubly dominating set:
for any finite simple graph `G`, `subdivision G` has an exact doubly dominating set if and only
if `G` admits a subdivision partition. -/
theorem exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition [Finite V]
    (G : SimpleGraph V) :
    (∃ D, IsExactDoubleDominatingSet (subdivision G) D) ↔ HasSubdivisionPartition G :=
  ⟨fun ⟨_, hD⟩ ↦
      ⟨_, isSubdivisionPartition_notMem_inl_of_isExactDoubleDominatingSet_subdivision hD⟩,
    fun ⟨_, hΩ⟩ ↦ ⟨_, isExactDoubleDominatingSet_subdivision_of_isSubdivisionPartition hΩ⟩⟩

private lemma isSubdivisionPartition_range_inr_chordedSubdivision
    (H : SimpleGraph W) {M : H.Subgraph} (C : H.Subgraph) (hM : M.IsPerfectMatching) :
    IsSubdivisionPartition (chordedSubdivision H M C) (Set.range Sum.inr) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ _ hadj; exact hadj
  · rintro _ ⟨e, rfl⟩
    have hN : (chordedSubdivision H M C).neighborSet (Sum.inr e) =
        Sum.inl '' ((e : Sym2 W) : Set W) := by
      ext x; cases x <;> simp [eq_comm]
    rw [hN, Set.ncard_image_of_injective _ Sum.inl_injective,
      show ((e : Sym2 W) : Set W) = (e : Sym2 W).toFinset by ext; simp, Set.ncard_coe_finset]
    exact Sym2.card_toFinset_of_not_isDiag (e : Sym2 W)
      (H.not_isDiag_of_mem_edgeSet (M.edgeSet_subset e.2))
  · intro x hx
    cases x with
    | inr e => exact absurd ⟨e, rfl⟩ hx
    | inl w =>
      obtain ⟨hmatch, hspan⟩ := hM
      obtain ⟨v, hvw, huniq_v⟩ := hmatch (hspan w)
      let e : M.edgeSet := ⟨s(w, v), hvw⟩
      refine ⟨Sum.inr e, ⟨⟨e, rfl⟩, Sym2.mem_mk_left w v⟩, ?_⟩
      rintro _ ⟨⟨e', rfl⟩, hwe'⟩
      congr 1; ext1
      rcases e' with ⟨e'_val, he'_mem⟩
      induction e'_val using Sym2.ind with
      | _ a b =>
        simp only [chordedSubdivision_adj_inr_inl, Sym2.mem_iff] at hwe'
        rcases hwe' with rfl | rfl
        · have hv : b = v := huniq_v b he'_mem
          subst hv; rfl
        · have hv : a = v := huniq_v a he'_mem.symm
          subst hv; exact Sym2.eq_swap

private lemma isSubdivisionPartition_range_inr_partialSubdivision
    (H : SimpleGraph W) {M : H.Subgraph} (hM : M.IsPerfectMatching) :
    IsSubdivisionPartition (partialSubdivision H M) (Set.range Sum.inr) := by
  rw [← chordedSubdivision_bot]
  exact isSubdivisionPartition_range_inr_chordedSubdivision H ⊥ hM

/-- Every graph `G` in the subdivision family $\mathcal{G}$ admits a subdivision partition. -/
theorem inSubdivisionFamily_imp_hasSubdivisionPartition {G : SimpleGraph V}
    (hG : InSubdivisionFamily G) : HasSubdivisionPartition G := by
  obtain ⟨W, hW, H, M, hM, ⟨e⟩⟩ := hG
  exact (iso_hasSubdivisionPartition_iff e).mpr
    ⟨Set.range Sum.inr, isSubdivisionPartition_range_inr_partialSubdivision H hM⟩

/-- Every finite graph `G` in the subdivision family $\mathcal{G}$ has an exact doubly dominating
set in its subdivision graph $S(G)$. -/
theorem inSubdivisionFamily_imp_exists_isExactDoubleDominatingSet_subdivision [Finite V]
    {G : SimpleGraph V} (hG : InSubdivisionFamily G) :
    ∃ D, IsExactDoubleDominatingSet (subdivision G) D :=
  (exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition G).mpr
    (inSubdivisionFamily_imp_hasSubdivisionPartition hG)

private lemma exists_chordedSubdivision_of_isSubdivisionPartition [Finite V]
    {G : SimpleGraph V} {Ω : Set V} (hΩ : IsSubdivisionPartition G Ω) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (M C : H.Subgraph),
      M.IsPerfectMatching ∧ C ≤ M ∧
        (C = ⊥ ↔ ∀ u ∈ Ω, ∀ x y, G.Adj u x → G.Adj u y → x ≠ y → ¬ G.Adj x y) ∧
        Nonempty (G ≃g chordedSubdivision H M C) := by
  classical
  let W : Type u := {w : V // w ∉ Ω}
  let MRel : W → W → Prop := fun x y ↦ ∃ u ∈ Ω, G.Adj u x.1 ∧ G.Adj u y.1 ∧ x ≠ y
  let H : SimpleGraph W :=
    { Adj := fun x y ↦ G.Adj x.1 y.1 ∨ MRel x y
      symm := ⟨fun x y h ↦ h.imp Adj.symm fun ⟨u, hu, hx, hy, hne⟩ ↦ ⟨u, hu, hy, hx, hne.symm⟩⟩
      loopless := ⟨fun x h ↦ h.elim (fun h' ↦ G.loopless.irrefl _ h')
        fun ⟨_, _, _, _, hne⟩ ↦ hne rfl⟩ }
  let M : H.Subgraph :=
    { verts := Set.univ
      Adj := MRel
      adj_sub := Or.inr
      edge_vert := fun _ ↦ trivial
      symm.symm := fun _ _ ⟨u, hu, hx, hy, hne⟩ ↦ ⟨u, hu, hy, hx, hne.symm⟩ }
  let C : H.Subgraph :=
    { verts := {x : W | ∃ y : W, G.Adj x.1 y.1 ∧ MRel x y}
      Adj := fun x y ↦ G.Adj x.1 y.1 ∧ MRel x y
      adj_sub := fun h ↦ Or.inl h.1
      edge_vert := fun {x y} h ↦ ⟨y, h⟩
      symm.symm := fun _ _ ⟨hg, u, hu, hx, hy, hne⟩ ↦ ⟨hg.symm, u, hu, hy, hx, hne.symm⟩ }
  have hCM : C ≤ M := ⟨Set.subset_univ _, fun _ _ h ↦ h.2⟩
  have hC_bot : C = ⊥ ↔ ∀ u ∈ Ω, ∀ x y, G.Adj u x → G.Adj u y → x ≠ y → ¬ G.Adj x y := by
    refine ⟨fun hbot u huΩ x y hux huy hxy hadj ↦ ?_, fun hnotri ↦ ?_⟩
    · have hxΩ : x ∉ Ω := fun hx ↦ hΩ.1 huΩ hx (G.ne_of_adj hux) hux
      have hyΩ : y ∉ Ω := fun hy ↦ hΩ.1 huΩ hy (G.ne_of_adj huy) huy
      have hmem : C.Adj ⟨x, hxΩ⟩ ⟨y, hyΩ⟩ :=
        ⟨hadj, u, huΩ, hux, huy, Subtype.ext_iff.ne.mpr hxy⟩
      rw [hbot] at hmem; exact hmem
    · rw [← le_bot_iff]
      refine ⟨fun x ⟨y, hadj, u, huΩ, hux, huy, hxy⟩ ↦ ?_,
        fun x y ⟨hadj, u, huΩ, hux, huy, hxy⟩ ↦ ?_⟩
      · exact hnotri u huΩ x.1 y.1 hux huy (Subtype.ext_iff.ne.mp hxy) hadj
      · exact hnotri u huΩ x.1 y.1 hux huy (Subtype.ext_iff.ne.mp hxy) hadj
  have hM_edge_to_Ω : ∀ e : M.edgeSet, ∃! u ∈ Ω,
      ∀ x : W, x ∈ (e : Sym2 W) ↔ G.Adj u x.1 := by
    rintro ⟨e_val, he_mem⟩
    induction e_val using Sym2.ind with
    | _ x y =>
      obtain ⟨u, huΩ, hux, huy, hxy⟩ := he_mem
      refine ⟨u, ⟨huΩ, fun z ↦ ?_⟩, fun u' ⟨hu'Ω, hz'⟩ ↦ ?_⟩
      · simp only [Sym2.mem_iff]
        refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hux) (fun h ↦ h ▸ huy), fun huz ↦ ?_⟩
        by_contra hnot
        push Not at hnot
        have hxyV : x.1 ≠ y.1 := Subtype.ext_iff.ne.mp hxy
        have hxzV : x.1 ≠ z.1 := Subtype.ext_iff.ne.mp hnot.1.symm
        have hyzV : y.1 ≠ z.1 := Subtype.ext_iff.ne.mp hnot.2.symm
        have hcard3 : ({x.1, y.1, z.1} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hxyV, hxzV]), Set.ncard_pair hyzV]
        have hsub3 : ({x.1, y.1, z.1} : Set V) ⊆ G.neighborSet u := by
          rintro v (rfl | rfl | rfl) <;> assumption
        have hle := (Set.ncard_le_ncard hsub3).trans_eq (hΩ.2.1 u huΩ)
        omega
      · exact (hΩ.2.2 x.1 x.2).unique ⟨hu'Ω, (hz' x).mp (Sym2.mem_mk_left x y)⟩ ⟨huΩ, hux⟩
  have hΩ_to_M_edge : ∀ u : Ω, ∃ e : M.edgeSet, ∀ x : W, x ∈ (e : Sym2 W) ↔ G.Adj u.1 x.1 := by
    intro u
    obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp (hΩ.2.1 u.1 u.2)
    have ha_adj : G.Adj u.1 a := show a ∈ G.neighborSet u.1 from hN ▸ Set.mem_insert a {b}
    have hb_adj : G.Adj u.1 b :=
      show b ∈ G.neighborSet u.1 from hN ▸ Set.mem_insert_of_mem a rfl
    have ha_notΩ : a ∉ Ω := fun haΩ ↦ hΩ.1 u.2 haΩ (G.ne_of_adj ha_adj) ha_adj
    have hb_notΩ : b ∉ Ω := fun hbΩ ↦ hΩ.1 u.2 hbΩ (G.ne_of_adj hb_adj) hb_adj
    let x : W := ⟨a, ha_notΩ⟩
    let y : W := ⟨b, hb_notΩ⟩
    have hxy : x ≠ y := Subtype.ext_iff.ne.mpr hab
    refine ⟨⟨s(x, y), u.1, u.2, ha_adj, hb_adj, hxy⟩, fun z ↦ ?_⟩
    simp only [Sym2.mem_iff]
    have hzN : z.1 ∈ G.neighborSet u.1 ↔ z.1 = a ∨ z.1 = b := by rw [hN]; simp
    refine ⟨fun h ↦ hzN.mpr (h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
      (fun h ↦ Or.inr (congrArg Subtype.val h))), fun h ↦ ?_⟩
    rcases hzN.mp h with hza | hzb
    · exact Or.inl (Subtype.ext hza)
    · exact Or.inr (Subtype.ext hzb)
  have hM_pm : M.IsPerfectMatching := by
    refine ⟨fun x _ ↦ ?_, fun _ ↦ trivial⟩
    obtain ⟨u, ⟨huΩ, hux⟩, huniq_u⟩ := hΩ.2.2 x.1 x.2
    obtain ⟨e, he_spec⟩ := hΩ_to_M_edge ⟨u, huΩ⟩
    have hxe : x ∈ (e : Sym2 W) := (he_spec x).mpr hux
    let y : W := Sym2.Mem.other hxe
    have he_eq : s(x, y) = (e : Sym2 W) := Sym2.other_spec hxe
    have hxy_adj : M.Adj x y := by rw [← M.mem_edgeSet, he_eq]; exact e.2
    refine ⟨y, hxy_adj, fun y' hy' ↦ ?_⟩
    obtain ⟨u', hu'Ω, hux', huy', hxy'⟩ := hy'
    have hu'_eq : u' = u := huniq_u u' ⟨hu'Ω, hux'⟩
    subst hu'_eq
    have hy'_mem : y' ∈ (e : Sym2 W) := (he_spec y').mpr huy'
    rw [← he_eq, Sym2.mem_iff] at hy'_mem
    exact hy'_mem.resolve_left (fun h ↦ hxy' h.symm)
  let f_Ω : M.edgeSet → Ω := fun e ↦
    ⟨(hM_edge_to_Ω e).choose, (hM_edge_to_Ω e).choose_spec.1.1⟩
  have hf_Ω_bij : Function.Bijective f_Ω := by
    refine ⟨fun e₁ e₂ h ↦ ?_, fun u ↦ ?_⟩
    · have hu_eq : (hM_edge_to_Ω e₁).choose = (hM_edge_to_Ω e₂).choose :=
        congrArg Subtype.val h
      ext1
      rcases e₁ with ⟨e₁_val, he₁⟩; rcases e₂ with ⟨e₂_val, he₂⟩
      induction e₁_val using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂_val using Sym2.ind with
        | _ x₂ y₂ =>
          have h1 := (hM_edge_to_Ω ⟨s(x₁, y₁), he₁⟩).choose_spec.1.2
          have h2 := (hM_edge_to_Ω ⟨s(x₂, y₂), he₂⟩).choose_spec.1.2
          rw [hu_eq] at h1
          have hx1 : x₁ ∈ s(x₂, y₂) := (h2 x₁).mpr ((h1 x₁).mp (Sym2.mem_mk_left x₁ y₁))
          have hy1 : y₁ ∈ s(x₂, y₂) := (h2 y₁).mpr ((h1 y₁).mp (Sym2.mem_mk_right x₁ y₁))
          obtain ⟨_, _, _, _, hne1⟩ := he₁
          rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hy1 with rfl | rfl
          · exact absurd rfl hne1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne1
    · obtain ⟨e, he_spec⟩ := hΩ_to_M_edge u
      exact ⟨e, Subtype.ext ((hM_edge_to_Ω e).choose_spec.2 u.1 ⟨u.2, he_spec⟩).symm⟩
  let φ_Ω : M.edgeSet ≃ Ω := Equiv.ofBijective f_Ω hf_Ω_bij
  have hφ_Ω_adj : ∀ (e : M.edgeSet) (x : W), x ∈ (e : Sym2 W) ↔ G.Adj (φ_Ω e).1 x.1 :=
    fun e x ↦ (hM_edge_to_Ω e).choose_spec.1.2 x
  let ψ : W ⊕ M.edgeSet ≃ V :=
    { toFun := fun z ↦ match z with | Sum.inl x => x.1 | Sum.inr e => (φ_Ω e).1
      invFun := fun v ↦
        if hv : v ∈ Ω then Sum.inr (φ_Ω.symm ⟨v, hv⟩) else Sum.inl ⟨v, hv⟩
      left_inv := fun z ↦ by
        cases z with
        | inl x => simp [x.2]
        | inr e => simp
      right_inv := fun v ↦ by
        by_cases hv : v ∈ Ω <;> simp [hv] }
  refine ⟨W, inferInstance, H, M, C, hM_pm, hCM, hC_bot, ⟨RelIso.symm ⟨ψ, ?_⟩⟩⟩
  intro a b
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      simp only [Equiv.coe_fn_mk, chordedSubdivision_adj_inl_inl, ψ]
      dsimp only [H, M, C, MRel]
      refine ⟨fun hadj ↦ ⟨Or.inl hadj, ?_⟩, ?_⟩
      · by_cases hm : ∃ u ∈ Ω, G.Adj u x.1 ∧ G.Adj u y.1 ∧ x ≠ y
        · exact Or.inr ⟨hadj, hm⟩
        · exact Or.inl hm
      · rintro ⟨hadj | hm, hnotm | ⟨hadj, _⟩⟩
        · exact hadj
        · exact hadj
        · exact absurd hm hnotm
        · exact hadj
    | inr e =>
      simp only [Equiv.coe_fn_mk, chordedSubdivision_adj_inl_inr, ψ]
      exact (G.adj_comm _ _).trans (hφ_Ω_adj e x).symm
  | inr e =>
    cases b with
    | inl y =>
      simp only [Equiv.coe_fn_mk, chordedSubdivision_adj_inr_inl, ψ]
      exact (hφ_Ω_adj e y).symm
    | inr e' =>
      simp only [Equiv.coe_fn_mk, chordedSubdivision_adj_inr_inr, ψ]
      exact iff_false_intro fun hadj ↦ hΩ.1 (φ_Ω e).2 (φ_Ω e').2 (G.ne_of_adj hadj) hadj

/-- `subdivision G` admits an exact doubly dominating set if and only if `G` is isomorphic to a
chorded subdivision $S_{M, C}(H)$ of a finite graph $H$ along a perfect matching $M$ with chord
subgraph $C \le M$. -/
theorem exists_isExactDoubleDominatingSet_subdivision_iff_exists_chordedSubdivision [Finite V]
    (G : SimpleGraph V) :
    (∃ D, IsExactDoubleDominatingSet (subdivision G) D) ↔
      ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (M C : H.Subgraph),
        M.IsPerfectMatching ∧ C ≤ M ∧ Nonempty (G ≃g chordedSubdivision H M C) := by
  rw [exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition]
  refine ⟨fun ⟨Ω, hΩ⟩ ↦ ?_, fun ⟨W, hW, H, M, C, hM, _, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨W, hW, H, M, C, hM, hCM, _, hiso⟩ :=
      exists_chordedSubdivision_of_isSubdivisionPartition hΩ
    exact ⟨W, hW, H, M, C, hM, hCM, hiso⟩
  · exact (iso_hasSubdivisionPartition_iff e).mpr
      ⟨Set.range Sum.inr, isSubdivisionPartition_range_inr_chordedSubdivision H C hM⟩

/-- Membership in `InSubdivisionFamily G` holds iff `G` is isomorphic to `chordedSubdivision H M ⊥`
for a perfect matching `M` on a finite graph `H`. -/
theorem inSubdivisionFamily_iff_exists_chordedSubdivision (G : SimpleGraph V) :
    InSubdivisionFamily G ↔
      ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (M : H.Subgraph),
        M.IsPerfectMatching ∧ Nonempty (G ≃g chordedSubdivision H M ⊥) := by
  simp [inSubdivisionFamily_iff]

/-- A finite simple graph `G` belongs to the subdivision family $\mathcal{G}$ if and only if `G`
admits a subdivision partition $\Omega$ such that no vertex of $\Omega$ has two adjacent
neighbors in `G`. -/
theorem inSubdivisionFamily_iff_exists_isSubdivisionPartition_triangleFree [Finite V]
    (G : SimpleGraph V) :
    InSubdivisionFamily G ↔
      ∃ Ω : Set V, IsSubdivisionPartition G Ω ∧
        ∀ u ∈ Ω, ∀ x y, G.Adj u x → G.Adj u y → x ≠ y → ¬ G.Adj x y := by
  constructor
  · rintro ⟨W, hW, H, M, hM, ⟨e⟩⟩
    refine ⟨e.symm '' Set.range Sum.inr,
      (iso_isSubdivisionPartition_iff e.symm _).mpr
        (isSubdivisionPartition_range_inr_partialSubdivision H hM), ?_⟩
    rintro u ⟨_, ⟨m, rfl⟩, rfl⟩ x y hux huy hxy hadj_xy
    have hux' : (partialSubdivision H M).Adj (Sum.inr m) (e x) := by
      rw [← e.apply_symm_apply (Sum.inr m)]; exact e.map_adj_iff.mpr hux
    have huy' : (partialSubdivision H M).Adj (Sum.inr m) (e y) := by
      rw [← e.apply_symm_apply (Sum.inr m)]; exact e.map_adj_iff.mpr huy
    have hxy' : (partialSubdivision H M).Adj (e x) (e y) := e.map_adj_iff.mpr hadj_xy
    cases hex : e x with
    | inr _ => rw [hex] at hux'; exact hux'
    | inl a =>
      cases hey : e y with
      | inr _ => rw [hey] at huy'; exact huy'
      | inl b =>
        rw [hex] at hux'; rw [hey] at huy'; rw [hex, hey] at hxy'
        have hab : a ≠ b :=
          fun h ↦ hxy (e.injective (hex.trans ((congrArg Sum.inl h).trans hey.symm)))
        have hm_eq : (m : Sym2 W) = s(a, b) := by
          rcases m with ⟨m_val, hm_mem⟩
          induction m_val using Sym2.ind with
          | _ p q =>
            simp only [partialSubdivision_adj_inr_inl, Sym2.mem_iff] at hux' huy'
            rcases hux' with rfl | rfl <;> rcases huy' with rfl | rfl
            · exact absurd rfl hab
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hab
        have hMadj : M.Adj a b := M.mem_edgeSet.mp (hm_eq ▸ m.2)
        exact hxy'.2 hMadj
  · rintro ⟨Ω, hΩ, hnotri⟩
    obtain ⟨W, hW, H, M, C, hM, _, hC_bot, ⟨e⟩⟩ :=
      exists_chordedSubdivision_of_isSubdivisionPartition hΩ
    have hC : C = ⊥ := hC_bot.mpr hnotri
    subst hC
    rw [chordedSubdivision_bot] at e
    exact ⟨W, hW, H, M, hM, ⟨e⟩⟩

/-- On any finite triangle-free graph `G` (`G.CliqueFree 3`), `subdivision G` admits an exact
doubly dominating set if and only if `G ∈ \mathcal{G}` (`InSubdivisionFamily G`). -/
theorem exists_isExactDoubleDominatingSet_subdivision_iff_inSubdivisionFamily_of_cliqueFree
    [Finite V] {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    (∃ D, IsExactDoubleDominatingSet (subdivision G) D) ↔ InSubdivisionFamily G := by
  rw [exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition,
    inSubdivisionFamily_iff_exists_isSubdivisionPartition_triangleFree]
  refine ⟨fun ⟨Ω, hΩ⟩ ↦ ⟨Ω, hΩ, fun u _ x y hux huy hxy hadj ↦ ?_⟩, fun ⟨Ω, hΩ, _⟩ ↦ ⟨Ω, hΩ⟩⟩
  classical
  exact hG {u, x, y} (is3Clique_triple_iff.mpr ⟨hux, huy, hadj⟩)

/-- Counterexample showing that $C_3 \notin \mathcal{G}$ (`¬ InSubdivisionFamily (cycleGraph 3)`),
even though `subdivision (cycleGraph 3)` admits an exact doubly dominating set
(`isExactDoubleDominatingSet_subdivision_cycleGraph_three`). -/
theorem not_inSubdivisionFamily_cycleGraph_three : ¬ InSubdivisionFamily (cycleGraph 3) := by
  rintro ⟨W, hW, H, M, hM, ⟨e⟩⟩
  have hcardV : Nat.card (W ⊕ M.edgeSet) = 3 := by
    simpa [Nat.card_fin] using (Nat.card_congr e.toEquiv).symm
  have hM_card : M.edgeSet.ncard = 1 := by
    have h3 := natCard_partialSubdivision_verts hM
    omega
  have hW_card : Nat.card W = 2 := by
    rw [natCard_eq_two_mul_ncard_edgeSet_of_isPerfectMatching hM, hM_card]
  have hH_le : H.edgeSet.ncard ≤ 1 := by
    have hsub : H.edgeSet ⊆ (⊤ : SimpleGraph W).edgeSet := edgeSet_mono le_top
    have htop : (⊤ : SimpleGraph W).edgeSet.ncard = (Nat.card W).choose 2 := by
      classical
      have : Fintype W := Fintype.ofFinite W
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
        card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card]
    calc H.edgeSet.ncard ≤ (⊤ : SimpleGraph W).edgeSet.ncard := Set.ncard_le_ncard hsub
      _ = 1 := by rw [htop, hW_card]; decide
  have hsub_edge : (partialSubdivision H M).edgeSet.ncard ≤ 2 := by
    rw [ncard_edgeSet_partialSubdivision]; omega
  have hc3_edge : (cycleGraph 3).edgeSet.ncard = 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card]
    decide
  have he_edge : (cycleGraph 3).edgeSet.ncard = (partialSubdivision H M).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.mapEdgeSet
  omega

end SubdivisionCharacterization

end Papers.arxiv_2408_05783
