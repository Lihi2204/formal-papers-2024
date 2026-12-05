module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11296.ExtremalDefs

/-!
# Combinatorial and Analytic Helpers for the Almost-Regularization Reduction

Induced-subgraph edge decompositions, crossing-edge averaging, density-maximizing subsets,
high-degree vertex peeling, and vertex-count bounds supporting the Jiang--Seiver /
Erdős--Simonovits almost-regularization reduction in *"Induced Turán problem in bipartite graphs"*
by Maria Axenovich and Jakob Zimmermann (`arXiv:2401.11296`, Section 2, lines 229--234).

## Main declarations

* `two_mul_card_edgeFinset_induce_le_sq`: handshake upper bound
  `2 * #(G.induce S).edgeFinset ≤ #S ^ 2`.
* `le_rpow_of_ceil_rpow_inv_le`: ceiling-threshold real power bound
  `⌈X ^ (1 / p)⌉₊ ≤ n → X ≤ n ^ p`.
* `degree_induce_le_of_subset`: monotonicity of induced vertex degree under vertex-set inclusion.
* `exists_subset_induce_degree_ge_and_edges_ge`: iterative low-degree vertex peeling with minimum
  degree `≥ d` and controlled edge loss.
* `reduction_exists_maximizer`: existence and density properties of a subset `A` maximizing
  `#E(G[B]) / #B ^ (1 + ε / 2)` among subsets of size at least `2`.
* `reduction_split_high_degree`: removal of high-degree vertices from the density maximizer `A`
  retaining at least `49 / 50` of the edges.
* `reduction_vertex_count_lb`: real-exponent algebraic lower bound on the final induced vertex
  count.

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2:
* Reduction Lemma (, lines 229--234): auxiliary averaging,
  density-maximizer, and degree-pruning steps used in `Reduction.lean`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Induced subgraph edge decomposition, averaging, and low-degree peeling -/

section CombinatorialHelpers

variable {V : Type*}

/-- Twice the number of edges in `G[S]` is at most `#S ^ 2`. -/
theorem two_mul_card_edgeFinset_induce_le_sq
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * #(G.induce (S : Set V)).edgeFinset ≤ #S ^ 2 := by
  let H : SimpleGraph S := G.induce (S : Set V)
  have hch : #H.edgeFinset ≤ (Fintype.card S).choose 2 := H.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_coe] at hch
  have htwo : 2 * (#S).choose 2 ≤ #S * (#S - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_le _ 2
  calc 2 * #(G.induce (S : Set V)).edgeFinset
      ≤ 2 * (#S).choose 2 := Nat.mul_le_mul_left 2 hch
    _ ≤ #S * (#S - 1) := htwo
    _ ≤ #S * #S := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    _ = #S ^ 2 := (sq _).symm

/-- If `⌈X ^ (1 / p)⌉₊ ≤ n` for `0 ≤ X` and `0 < p`, then `X ≤ (n : ℝ) ^ p`. -/
theorem le_rpow_of_ceil_rpow_inv_le {X p : ℝ} {n : ℕ}
    (hX : 0 ≤ X) (hp : 0 < p) (hn : ⌈X ^ (1 / p)⌉₊ ≤ n) :
    X ≤ (n : ℝ) ^ p := by
  have hle : X ^ (1 / p) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  calc X = (X ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hX, one_div_mul_cancel hp.ne', Real.rpow_one]
    _ ≤ (n : ℝ) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hX _) hle hp.le

private lemma mem_image_sym2_induce_iff [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    s(u, v) ∈ (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) ↔
      G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hadj, heq⟩
    change s(a, b) = s(u, v) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, ha, hb⟩
    · exact ⟨hadj.symm, hb, ha⟩
  · rintro ⟨hadj, hu, hv⟩
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩

private lemma card_edgeFinset_induce_union_disjoint [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V} (hdisj : Disjoint B S) :
    #(G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset =
      #(G.induce (B : Set V)).edgeFinset +
      #(G.induce (S : Set V)).edgeFinset +
      #((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2) := by
  let imgU := (G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgB := (G.induce (B : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgS := (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgC := ((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2)
  have hcU : #imgU = #(G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcB : #imgB = #(G.induce (B : Set V)).edgeFinset :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcS : #imgS = #(G.induce (S : Set V)).edgeFinset :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcC : #imgC = #((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2) := by
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    simp only [mem_coe, mem_filter, mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1.1 (h1 ▸ hp₂.1.2))
  have hd_BS : Disjoint imgB imgS := Finset.disjoint_left.mpr fun e heB heS ↦ by
    rcases e with ⟨u, v⟩; rw [mem_image_sym2_induce_iff] at heB heS
    exact Finset.disjoint_left.mp hdisj heB.2.1 heS.2.1
  have hd_BC : Disjoint imgB imgC := Finset.disjoint_left.mpr fun e heB heC ↦ by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp heC
    rw [mem_image_sym2_induce_iff] at heB
    exact Finset.disjoint_left.mp hdisj heB.2.2 (mem_product.mp (mem_filter.mp huv).1).2
  have hd_SC : Disjoint imgS imgC := Finset.disjoint_left.mpr fun e heS heC ↦ by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp heC
    rw [mem_image_sym2_induce_iff] at heS
    exact Finset.disjoint_left.mp hdisj (mem_product.mp (mem_filter.mp huv).1).1 heS.2.1
  have hunion : imgU = imgB ∪ imgS ∪ imgC := by
    ext e; rcases e with ⟨u, v⟩
    dsimp only [imgU, imgB, imgS, imgC]
    rw [mem_union, mem_union, mem_image_sym2_induce_iff, mem_image_sym2_induce_iff,
      mem_image_sym2_induce_iff]
    simp only [mem_union, mem_image, mem_filter, mem_product]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      rcases hu with huB | huS <;> rcases hv with hvB | hvS
      · exact Or.inl (Or.inl ⟨hadj, huB, hvB⟩)
      · exact Or.inr ⟨(u, v), ⟨⟨huB, hvS⟩, hadj⟩, rfl⟩
      · exact Or.inr ⟨(v, u), ⟨⟨hvB, huS⟩, hadj.symm⟩, Sym2.eq_swap⟩
      · exact Or.inl (Or.inr ⟨hadj, huS, hvS⟩)
    · rintro ((⟨hadj, hu, hv⟩ | ⟨hadj, hu, hv⟩) | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hadj⟩, heq⟩)
      · exact ⟨hadj, Or.inl hu, Or.inl hv⟩
      · exact ⟨hadj, Or.inr hu, Or.inr hv⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl ha, Or.inr hb⟩
        · exact ⟨hadj.symm, Or.inr hb, Or.inl ha⟩
  rw [← hcU, ← hcB, ← hcS, ← hcC, hunion,
    card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_BC, hd_SC⟩),
    card_union_of_disjoint hd_BS]

/-- Vertex degree in `G[S]` is bounded above by vertex degree in `G[A]` when `S ⊆ A`. -/
theorem degree_induce_le_of_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] {S A : Finset V} (hSA : S ⊆ A)
    {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ (G.induce (A : Set V)).degree ⟨v, hSA hv⟩ := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun w ↦ ⟨w.1, hSA w.2⟩)
    (fun w hw ↦ by simpa [mem_neighborFinset] using hw)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private lemma exists_subset_powersetCard_crossing_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V}
    (hBpos : 1 ≤ #B) (hBS : #B ≤ #S) :
    ∃ T' ∈ S.powersetCard #B,
      #B * #((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2) ≤
        #S * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) := by
  classical
  let P := S.powersetCard #B
  let E := (B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2
  have hPpos : 0 < #P := by rw [card_powersetCard]; exact Nat.choose_pos hBS
  have hsum : ∑ T' ∈ P, #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) =
      #E * (#S - 1).choose (#B - 1) := by
    have hstep : ∀ T' ∈ P, #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) =
        ∑ p ∈ E, if p.2 ∈ T' then 1 else 0 := fun T' hT' ↦ by
      have hT'S : T' ⊆ S := (mem_powersetCard.mp hT').1
      rw [← card_filter]; congr 1; ext ⟨u, w⟩; simp only [E, mem_filter, mem_product]
      exact ⟨fun ⟨⟨hu, hw⟩, hadj⟩ ↦ ⟨⟨⟨hu, hT'S hw⟩, hadj⟩, hw⟩,
        fun ⟨⟨⟨hu, _⟩, hadj⟩, hw⟩ ↦ ⟨⟨hu, hw⟩, hadj⟩⟩
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hcnt : ∀ p ∈ E, (∑ T' ∈ P, if p.2 ∈ T' then 1 else 0) =
        (#S - 1).choose (#B - 1) := fun p hp ↦ by
      have hpS : p.2 ∈ S := (mem_product.mp (mem_filter.mp hp).1).2
      rw [← card_filter]
      have hbij : #(P.filter fun T' ↦ p.2 ∈ T') =
          #((S.erase p.2).powersetCard (#B - 1)) :=
        card_bij (fun T' _ ↦ T'.erase p.2)
          (fun T' hT' ↦ by
            rw [mem_filter, mem_powersetCard] at hT'
            exact mem_powersetCard.mpr ⟨erase_subset_erase p.2 hT'.1.1,
              by rw [card_erase_of_mem hT'.2, hT'.1.2]⟩)
          (fun T₁ hT₁ T₂ hT₂ heq ↦ by
            rw [mem_filter] at hT₁ hT₂; rw [← insert_erase hT₁.2, ← insert_erase hT₂.2, heq])
          (fun U hU ↦ by
            rw [mem_powersetCard] at hU
            have hpU : p.2 ∉ U := fun h ↦ (mem_erase.mp (hU.1 h)).1 rfl
            refine ⟨insert p.2 U, mem_filter.mpr ⟨mem_powersetCard.mpr
              ⟨insert_subset hpS (hU.1.trans (erase_subset _ _)),
                by rw [card_insert_of_notMem hpU, hU.2, Nat.sub_add_cancel hBpos]⟩,
              mem_insert_self _ _⟩, erase_insert hpU⟩)
      rw [hbij, card_powersetCard, card_erase_of_mem hpS]
    rw [Finset.sum_congr rfl hcnt, sum_const, smul_eq_mul]
  obtain ⟨T', hT'P, hT'max⟩ :=
    exists_max_image P (fun T' ↦ #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) (card_pos.mp hPpos)
  have havg : #E * (#S - 1).choose (#B - 1) ≤
      #P * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) := by
    rw [← hsum]
    calc ∑ U ∈ P, #((B ×ˢ U).filter fun p ↦ G.Adj p.1 p.2)
        ≤ ∑ _U ∈ P, #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) :=
          Finset.sum_le_sum fun U hU ↦ hT'max U hU
      _ = #P * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) := by simp
  have hbinom : #S * (#S - 1).choose (#B - 1) = (#S).choose #B * #B := by
    have h := Nat.add_one_mul_choose_eq (#S - 1) (#B - 1)
    rwa [Nat.sub_add_cancel (hBpos.trans hBS), Nat.sub_add_cancel hBpos] at h
  have hmul : (#S).choose #B * (#B * #E) ≤
      (#S).choose #B * (#S * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) := by
    calc (#S).choose #B * (#B * #E)
        = #E * ((#S).choose #B * #B) := by ring
      _ = #S * (#E * (#S - 1).choose (#B - 1)) := by rw [← hbinom]; ring
      _ ≤ #S * (#P * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) := Nat.mul_le_mul_left #S havg
      _ = (#S).choose #B * (#S * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) := by
          rw [card_powersetCard]; ring
  exact ⟨T', hT'P, Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hBS)⟩

private lemma card_edgeFinset_induce_erase_add_degree [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    #(G.induce ((S.erase x : Finset V) : Set V)).edgeFinset +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = #(G.induce (S : Set V)).edgeFinset := by
  let e : (G.induce ((S.erase x : Finset V) : Set V)) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_mem_erase hy⟩, by
        simpa [Subtype.ext_iff] using ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ ↦
        ⟨y, mem_erase.mpr ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1' : #(G.induce ((S.erase x : Finset V) : Set V)).edgeFinset =
      #((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset := by
    rw [e.card_edgeFinset_eq,
      ← card_edgeFinset_induce_compl_singleton (G.induce (S : Set V)) ⟨x, hx⟩]
    exact congrArg Finset.card (by ext a; simp only [mem_edgeFinset]; rfl)
  rw [h1', card_edgeFinset_deleteIncidenceSet]
  refine Nat.sub_add_cancel ?_
  rw [← card_incidenceFinset_eq_degree]
  exact card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)

/-- Iterative peeling of vertices of degree `< d` from `U` produces a nonempty subset `S ⊆ U`
whose induced subgraph has minimum degree `≥ d` and loses at most `d * (#U - #S)` edges. -/
theorem exists_subset_induce_degree_ge_and_edges_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (U : Finset V)
    (h : d * #U < #(G.induce (U : Set V)).edgeFinset) :
    ∃ S ⊆ U, S.Nonempty ∧
      (∀ v : S, d ≤ (G.induce (S : Set V)).degree v) ∧
      #(G.induce (U : Set V)).edgeFinset ≤
        #(G.induce (S : Set V)).edgeFinset + d * (#U - #S) := by
  classical
  induction hn : #U using Nat.strongRecOn generalizing U with
  | ind n ih =>
    by_cases hU : U.Nonempty
    · by_cases hall : ∀ v : U, d ≤ (G.induce (U : Set V)).degree v
      · exact ⟨U, Subset.rfl, hU, hall, by simp [← hn]⟩
      · push Not at hall
        obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
        have hcard : #(U.erase v) = #U - 1 := card_erase_of_mem hv
        have hpos : 1 ≤ #U := card_pos.mpr hU
        have hsplit := card_edgeFinset_induce_erase_add_degree G U hv
        have hmul : d * #U = d * #(U.erase v) + d := by
          rw [hcard, ← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        have hstrict : d * #(U.erase v) <
            #(G.induce ((U.erase v : Finset V) : Set V)).edgeFinset := by omega
        obtain ⟨S, hSU', hSne, hSdeg, hSedge⟩ :=
          ih #(U.erase v) (by omega) (U.erase v) hstrict rfl
        have hScard : #S ≤ #(U.erase v) := card_le_card hSU'
        have hsub : #U - #S = (#(U.erase v) - #S) + 1 := by omega
        refine ⟨S, hSU'.trans (erase_subset v U), hSne, hSdeg, ?_⟩
        rw [← hn, hsub, Nat.mul_add_one, ← hsplit]; omega
    · rw [not_nonempty_iff_eq_empty] at hU; subst hU
      have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
        ext e; rcases e with ⟨⟨_, ha⟩, _⟩; simp at ha
      simp [hempty] at h

end CombinatorialHelpers

/-! ### 2. Density maximizer, high-degree splitting, and general reduction lemma -/

section GeneralReduction

variable {V : Type*}

/-- Existence of a subset `A` of size at least `2` maximizing `#E(G[B]) / #B ^ (1 + ε / 2)`,
together with lower bounds on `#A` and `#E(G[A])`. -/
theorem reduction_exists_maximizer [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) (hn2 : 2 ≤ Fintype.card V)
    (hE : c * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ)) :
    ∃ A : Finset V, 2 ≤ #A ∧
      (2 * c) ^ (2 / (2 - ε)) * (Fintype.card V : ℝ) ^ (ε / (2 - ε)) ≤ (#A : ℝ) ∧
      c * (Fintype.card V : ℝ) ^ (ε / 2) * (#A : ℝ) ^ (1 + ε / 2) ≤
        (#(G.induce (A : Set V)).edgeFinset : ℝ) ∧
      c * (#A : ℝ) ^ (1 + ε) ≤ (#(G.induce (A : Set V)).edgeFinset : ℝ) ∧
      ∀ B : Finset V, 2 ≤ #B →
        (#(G.induce (B : Set V)).edgeFinset : ℝ) / (#B : ℝ) ^ (1 + ε / 2) ≤
        (#(G.induce (A : Set V)).edgeFinset : ℝ) / (#A : ℝ) ^ (1 + ε / 2) := by
  classical
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let cand : Finset (Finset V) := Finset.univ.filter fun A : Finset V ↦ 2 ≤ #A
  let Ψ : Finset V → ℝ := fun A ↦
    (#(G.induce (A : Set V)).edgeFinset : ℝ) / (#A : ℝ) ^ (1 + ε / 2)
  have huniv_mem : (Finset.univ : Finset V) ∈ cand :=
    mem_filter.mpr ⟨mem_univ _, by simpa [n] using hn2⟩
  obtain ⟨A, hA_mem, hA_max⟩ := exists_max_image cand Ψ ⟨Finset.univ, huniv_mem⟩
  have hA2 : 2 ≤ #A := (mem_filter.mp hA_mem).2
  let a : ℕ := #A
  let m : ℕ := #(G.induce (A : Set V)).edgeFinset
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hΨ_univ : c * (n : ℝ) ^ (ε / 2) ≤ Ψ Finset.univ := by
    let eU : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    dsimp only [Ψ]
    rw [eU.card_edgeFinset_eq, card_univ,
      le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ (1 + ε / 2))]
    calc c * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + ε / 2)
        = c * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + ε / 2)) := by ring
      _ = c * (n : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ (#G.edgeFinset : ℝ) := hE
  have hΨA : c * (n : ℝ) ^ (ε / 2) ≤ (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) :=
    hΨ_univ.trans (hA_max Finset.univ huniv_mem)
  have hm_na : c * (n : ℝ) ^ (ε / 2) * (a : ℝ) ^ (1 + ε / 2) ≤ (m : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) ^ (1 + ε / 2))).mp hΨA
  have ha_lb : (2 * c) ^ (2 / (2 - ε)) * (n : ℝ) ^ (ε / (2 - ε)) ≤ (a : ℝ) := by
    have h2m : 2 * (m : ℝ) ≤ (a : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact_mod_cast two_mul_card_edgeFinset_induce_le_sq G A
    have hΨ_ub : (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) ≤ (1 / 2) * (a : ℝ) ^ ((2 - ε) / 2) := by
      calc (m : ℝ) / (a : ℝ) ^ (1 + ε / 2)
          ≤ ((1 / 2) * (a : ℝ) ^ (2 : ℝ)) / (a : ℝ) ^ (1 + ε / 2) := by gcongr; linarith
        _ = (1 / 2) * ((a : ℝ) ^ (2 : ℝ) / (a : ℝ) ^ (1 + ε / 2)) := by ring
        _ = (1 / 2) * (a : ℝ) ^ ((2 - ε) / 2) := by
            rw [← Real.rpow_sub ha_pos]; congr 2; ring
    have ha_pow : (2 * c) * (n : ℝ) ^ (ε / 2) ≤ (a : ℝ) ^ ((2 - ε) / 2) := by
      linarith [hΨA.trans hΨ_ub]
    have h2e : 0 < 2 - ε := by linarith
    have hpow := Real.rpow_le_rpow (by positivity) ha_pow (by positivity : 0 ≤ 2 / (2 - ε))
    calc (2 * c) ^ (2 / (2 - ε)) * (n : ℝ) ^ (ε / (2 - ε))
        = (2 * c) ^ (2 / (2 - ε)) * ((n : ℝ) ^ (ε / 2)) ^ (2 / (2 - ε)) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 2; field_simp
      _ = ((2 * c) * (n : ℝ) ^ (ε / 2)) ^ (2 / (2 - ε)) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ ((a : ℝ) ^ ((2 - ε) / 2)) ^ (2 / (2 - ε)) := hpow
      _ = (a : ℝ) := by
            rw [← Real.rpow_mul ha_pos.le, show (2 - ε) / 2 * (2 / (2 - ε)) = 1 by field_simp,
              Real.rpow_one]
  have hm_lb : c * (a : ℝ) ^ (1 + ε) ≤ (m : ℝ) := by
    have hna : (a : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow ha_pos.le (by exact_mod_cast card_le_univ A) (by positivity)
    calc c * (a : ℝ) ^ (1 + ε)
        = c * ((a : ℝ) ^ (ε / 2) * (a : ℝ) ^ (1 + ε / 2)) := by
            rw [← Real.rpow_add ha_pos]; congr 2; ring
      _ = c * (a : ℝ) ^ (ε / 2) * (a : ℝ) ^ (1 + ε / 2) := by ring
      _ ≤ c * (n : ℝ) ^ (ε / 2) * (a : ℝ) ^ (1 + ε / 2) := by gcongr
      _ ≤ (m : ℝ) := hm_na
  exact ⟨A, hA2, ha_lb, hm_na, hm_lb, fun B hB ↦ hA_max B (mem_filter.mpr ⟨mem_univ _, hB⟩)⟩

private lemma reduction_crossing_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K₀ : ℕ} (hK₀_pos : (0 : ℝ) < (K₀ : ℝ)) (hK₀_pow : (400 : ℝ) ≤ (K₀ : ℝ) ^ (ε / 2))
    {A Big Small : Finset V} (hA_pos : (0 : ℝ) < (#A : ℝ)) (hSmall_sub : Small ⊆ A)
    (hdisj : Disjoint Big Small) (hBig_le_Small : #Big ≤ #Small)
    (hBig_ratio : (#Big : ℝ) / (#A : ℝ) ≤ 1 / (K₀ : ℝ))
    (hA_max : ∀ B : Finset V, 2 ≤ #B →
      (#(G.induce (B : Set V)).edgeFinset : ℝ) / (#B : ℝ) ^ (1 + ε / 2) ≤
      (#(G.induce (A : Set V)).edgeFinset : ℝ) / (#A : ℝ) ^ (1 + ε / 2)) :
    (#((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ) ≤
      (#(G.induce (A : Set V)).edgeFinset : ℝ) / 100 := by
  classical
  let m : ℕ := #(G.induce (A : Set V)).edgeFinset
  let a : ℕ := #A
  let eCross : ℕ := #((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2)
  change (eCross : ℝ) ≤ (m : ℝ) / 100
  by_cases hB0 : #Big = 0
  · have hc0 : eCross = 0 := by simp [eCross, card_eq_zero.mp hB0]
    rw [hc0, Nat.cast_zero]; positivity
  · have hB1 : 1 ≤ #Big := by omega
    have hBpos : (0 : ℝ) < (#Big : ℝ) := by exact_mod_cast hB1
    obtain ⟨T', hT'P, hT'avg⟩ := exists_subset_powersetCard_crossing_ge G hB1 hBig_le_Small
    obtain ⟨hT'S, hT'card⟩ := mem_powersetCard.mp hT'P
    have hdisj_BT : Disjoint Big T' := hdisj.mono_right hT'S
    have hBT_card : #(Big ∪ T') = 2 * #Big := by
      rw [card_union_of_disjoint hdisj_BT, hT'card, two_mul]
    have hBT_edges : #((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) ≤
        #(G.induce ((Big ∪ T' : Finset V) : Set V)).edgeFinset := by
      rw [card_edgeFinset_induce_union_disjoint G hdisj_BT]; omega
    have hBT_max := hA_max (Big ∪ T') (by omega)
    rw [hBT_card] at hBT_max
    have hBT_ub : (#((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) : ℝ) ≤
        (2 : ℝ) ^ (1 + ε / 2) * ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2) * (m : ℝ) := by
      have h1 : (#((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) : ℝ) ≤
          (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) * ((2 * #Big : ℕ) : ℝ) ^ (1 + ε / 2) :=
        (by exact_mod_cast hBT_edges : _ ≤ _).trans
          ((div_le_iff₀
            (by positivity : (0 : ℝ) < ((2 * #Big : ℕ) : ℝ) ^ (1 + ε / 2))).mp hBT_max)
      have hcast : ((2 * #Big : ℕ) : ℝ) ^ (1 + ε / 2) =
          (2 : ℝ) ^ (1 + ε / 2) * (#Big : ℝ) ^ (1 + ε / 2) := by
        push_cast; exact Real.mul_rpow (by norm_num) hBpos.le
      rw [hcast] at h1
      rw [Real.div_rpow hBpos.le hA_pos.le]
      linarith [show (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) *
          ((2 : ℝ) ^ (1 + ε / 2) * (#Big : ℝ) ^ (1 + ε / 2)) =
          (2 : ℝ) ^ (1 + ε / 2) * ((#Big : ℝ) ^ (1 + ε / 2) / (a : ℝ) ^ (1 + ε / 2)) *
            (m : ℝ) by ring]
    have havgR : (#Big : ℝ) * (eCross : ℝ) ≤
        (a : ℝ) * (#((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) : ℝ) :=
      (by exact_mod_cast hT'avg : _ ≤ (#Small : ℝ) * _).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hSmall_sub) (Nat.cast_nonneg _))
    have hsplit_pow : (a : ℝ) * ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2) =
        (#Big : ℝ) * ((#Big : ℝ) / (a : ℝ)) ^ (ε / 2) := by
      have ha_ne : (a : ℝ) ≠ 0 := hA_pos.ne'
      rw [Real.rpow_add (by positivity : (0 : ℝ) < (#Big : ℝ) / (a : ℝ)), Real.rpow_one]
      field_simp [ha_ne]
    have heC1 : (eCross : ℝ) ≤
        (2 : ℝ) ^ (1 + ε / 2) * ((#Big : ℝ) / (a : ℝ)) ^ (ε / 2) * (m : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hBpos
      calc (#Big : ℝ) * (eCross : ℝ)
          ≤ (a : ℝ) * ((2 : ℝ) ^ (1 + ε / 2) * ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2) *
              (m : ℝ)) := havgR.trans (mul_le_mul_of_nonneg_left hBT_ub hA_pos.le)
        _ = (2 : ℝ) ^ (1 + ε / 2) * ((a : ℝ) * ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2)) *
              (m : ℝ) := by ring
        _ = (#Big : ℝ) * ((2 : ℝ) ^ (1 + ε / 2) * ((#Big : ℝ) / (a : ℝ)) ^ (ε / 2) *
              (m : ℝ)) := by rw [hsplit_pow]; ring
    have h2pow : (2 : ℝ) ^ (1 + ε / 2) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 + ε / 2 ≤ 2)).trans
        (by norm_num)
    have hKpow : ((#Big : ℝ) / (a : ℝ)) ^ (ε / 2) ≤ 1 / 400 := by
      calc ((#Big : ℝ) / (a : ℝ)) ^ (ε / 2)
          ≤ (1 / (K₀ : ℝ)) ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) hBig_ratio (by positivity)
        _ = 1 / (K₀ : ℝ) ^ (ε / 2) := by
            rw [Real.div_rpow (by norm_num) hK₀_pos.le, Real.one_rpow]
        _ ≤ 1 / 400 := by
            rw [one_div_le_one_div (by positivity) (by norm_num : (0 : ℝ) < 400)]; exact hK₀_pow
    calc (eCross : ℝ)
        ≤ (2 : ℝ) ^ (1 + ε / 2) * ((#Big : ℝ) / (a : ℝ)) ^ (ε / 2) * (m : ℝ) := heC1
      _ ≤ 4 * (1 / 400) * (m : ℝ) := by gcongr
      _ = (m : ℝ) / 100 := by ring

/-- Removing vertices of degree exceeding `K₀ * (2 * #E(G[A]) / #A)` from the density maximizer `A`
leaves a nonempty subset `Small ⊆ A` retaining at least `49 / 50` of the edges of `G[A]`. -/
theorem reduction_split_high_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K₀ : ℕ} (hK₀_100 : 100 ≤ K₀) (hK₀_pow : (400 : ℝ) ≤ (K₀ : ℝ) ^ (ε / 2))
    {A : Finset V} (hA2 : 2 ≤ #A) (hm_pos : 0 < #(G.induce (A : Set V)).edgeFinset)
    (hA_max : ∀ B : Finset V, 2 ≤ #B →
      (#(G.induce (B : Set V)).edgeFinset : ℝ) / (#B : ℝ) ^ (1 + ε / 2) ≤
      (#(G.induce (A : Set V)).edgeFinset : ℝ) / (#A : ℝ) ^ (1 + ε / 2)) :
    ∃ (Small : Finset V) (hSmall : Small ⊆ A), 0 < #Small ∧
      49 * #(G.induce (A : Set V)).edgeFinset ≤
        50 * #(G.induce (Small : Set V)).edgeFinset ∧
      ∀ (v : V) (hv : v ∈ Small),
        ((G.induce (A : Set V)).degree ⟨v, hSmall hv⟩ : ℝ) ≤
          (K₀ : ℝ) * (2 * (#(G.induce (A : Set V)).edgeFinset : ℝ) / (#A : ℝ)) := by
  classical
  let a : ℕ := #A
  let H : SimpleGraph A := G.induce (A : Set V)
  let m : ℕ := #H.edgeFinset
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  let avg : ℝ := 2 * (m : ℝ) / (a : ℝ)
  have havg_pos : 0 < avg := by positivity
  let Big : Finset V := A.filter fun v ↦ ∃ hv : v ∈ A, (K₀ : ℝ) * avg < (H.degree ⟨v, hv⟩ : ℝ)
  let Small : Finset V := A \ Big
  have hBig_sub : Big ⊆ A := filter_subset _ _
  have hSmall_sub : Small ⊆ A := sdiff_subset
  have hdisj_BS : Disjoint Big Small := disjoint_sdiff
  have hunion_BS : Big ∪ Small = A := union_sdiff_of_subset hBig_sub
  have hBig_card : (#Big : ℝ) * (K₀ : ℝ) ≤ (a : ℝ) := by
    let BigA : Finset A := Finset.univ.filter fun v : A ↦ v.1 ∈ Big
    have hcard_eq : #BigA = #Big :=
      card_bij (fun v _ ↦ v.1) (fun v hv ↦ (mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hBig_sub hv⟩, by simp [BigA, hv], rfl⟩)
    have hsum_lb : (#Big : ℝ) * ((K₀ : ℝ) * avg) ≤ ∑ v : A, (H.degree v : ℝ) :=
      calc (#Big : ℝ) * ((K₀ : ℝ) * avg)
          = ∑ _v ∈ BigA, ((K₀ : ℝ) * avg) := by rw [sum_const, nsmul_eq_mul, hcard_eq]
        _ ≤ ∑ v ∈ BigA, (H.degree v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ ((mem_filter.mp (mem_filter.mp hv).2).2).choose_spec.le
        _ ≤ ∑ v : A, (H.degree v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hhand : ∑ v : A, (H.degree v : ℝ) = (a : ℝ) * avg := by
      have hsR : ∑ v : A, (H.degree v : ℝ) = 2 * (m : ℝ) := by
        exact_mod_cast H.sum_degrees_eq_twice_card_edges
      rw [hsR]; dsimp only [avg]; field_simp [ha_pos.ne']
    rw [hhand] at hsum_lb
    exact le_of_mul_le_mul_right (by linarith : (#Big : ℝ) * (K₀ : ℝ) * avg ≤ (a : ℝ) * avg)
      havg_pos
  have h100Big : 100 * #Big ≤ a :=
    (Nat.mul_le_mul_right _ hK₀_100).trans (by
      have : ((K₀ * #Big : ℕ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
      exact_mod_cast this)
  have hsum_BS : #Big + #Small = a := by
    rw [← card_union_of_disjoint hdisj_BS, hunion_BS]
  have hBig_ratio : (#Big : ℝ) / (a : ℝ) ≤ 1 / (K₀ : ℝ) := by
    rw [div_le_div_iff₀ ha_pos hK₀_pos, one_mul]; exact hBig_card
  have heBig : (#(G.induce (Big : Set V)).edgeFinset : ℝ) ≤ (m : ℝ) / 100 := by
    by_cases hB2 : 2 ≤ #Big
    · have hmax := hA_max Big hB2
      have hBpos : (0 : ℝ) < (#Big : ℝ) := by exact_mod_cast (by omega : 0 < #Big)
      have hle1 : (#(G.induce (Big : Set V)).edgeFinset : ℝ) ≤
          (m : ℝ) * ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (#Big : ℝ) ^ (1 + ε / 2))] at hmax
        rw [Real.div_rpow hBpos.le ha_pos.le]
        linarith [show (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) * (#Big : ℝ) ^ (1 + ε / 2) =
          (m : ℝ) * ((#Big : ℝ) ^ (1 + ε / 2) / (a : ℝ) ^ (1 + ε / 2)) by ring]
      have hratio_le1 : (#Big : ℝ) / (a : ℝ) ≤ 1 :=
        hBig_ratio.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K₀)) hK₀_pos.le)
      have hpow_le : ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2) ≤ 1 / 100 :=
        calc ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2)
            ≤ ((#Big : ℝ) / (a : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio_le1 (by linarith)
          _ = (#Big : ℝ) / (a : ℝ) := Real.rpow_one _
          _ ≤ 1 / (K₀ : ℝ) := hBig_ratio
          _ ≤ 1 / 100 := by
              rw [one_div_le_one_div hK₀_pos (by norm_num : (0 : ℝ) < 100)]
              exact_mod_cast hK₀_100
      calc (#(G.induce (Big : Set V)).edgeFinset : ℝ)
          ≤ (m : ℝ) * ((#Big : ℝ) / (a : ℝ)) ^ (1 + ε / 2) := hle1
        _ ≤ (m : ℝ) * (1 / 100) := by gcongr
        _ = (m : ℝ) / 100 := by ring
    · have hzero : #(G.induce (Big : Set V)).edgeFinset = 0 := by
        have hch : #(G.induce (Big : Set V)).edgeFinset ≤ (Fintype.card Big).choose 2 :=
          (G.induce (Big : Set V)).card_edgeFinset_le_card_choose_two
        rw [Fintype.card_coe] at hch
        have : (#Big).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        omega
      rw [hzero, Nat.cast_zero]; positivity
  have heCross := reduction_crossing_bound G hε0 hε1 hK₀_pos hK₀_pow ha_pos hSmall_sub
    hdisj_BS (by omega) hBig_ratio hA_max
  have hm_split : m = #(G.induce (Big : Set V)).edgeFinset +
      #(G.induce (Small : Set V)).edgeFinset +
      #((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) := by
    have := card_edgeFinset_induce_union_disjoint G hdisj_BS
    rwa [hunion_BS] at this
  have hm₁_nat : 49 * m ≤ 50 * #(G.induce (Small : Set V)).edgeFinset := by
    have hm_splitR : (m : ℝ) = (#(G.induce (Big : Set V)).edgeFinset : ℝ) +
        (#(G.induce (Small : Set V)).edgeFinset : ℝ) +
        (#((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by exact_mod_cast hm_split
    exact_mod_cast (by push_cast; linarith :
      ((49 * m : ℕ) : ℝ) ≤ ((50 * #(G.induce (Small : Set V)).edgeFinset : ℕ) : ℝ))
  refine ⟨Small, hSmall_sub, by omega, hm₁_nat, fun v hvSmall ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact (mem_sdiff.mp hvSmall).2 (mem_filter.mpr ⟨hSmall_sub hvSmall, hSmall_sub hvSmall, hgt⟩)

/-- Real-exponent lower bound `n ^ ((ε / 2) * ((1 - ε) / (1 + ε))) ≤ s` deduced from the
edge-density and vertex-cardinality inequalities of the reduction. -/
theorem reduction_vertex_count_lb {ε c n a m s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) (hn : 0 < n) (hs : 0 ≤ s)
    (ha_lb : (2 * c) ^ (2 / (2 - ε)) * n ^ (ε / (2 - ε)) ≤ a)
    (hm_na : c * n ^ (ε / 2) * a ^ (1 + ε / 2) ≤ m)
    (hs_sq : (4 / 5) * m ≤ s ^ 2)
    (hgap : 1 ≤ (4 / 5) * c * ((2 * c) ^ (2 / (2 - ε))) ^ (1 + ε / 2) *
      n ^ (2 * (ε / (2 - ε)) - 2 * ((ε / 2) * ((1 - ε) / (1 + ε))))) :
    n ^ ((ε / 2) * ((1 - ε) / (1 + ε))) ≤ s := by
  let α : ℝ := ε / (2 - ε)
  let β : ℝ := (ε / 2) * ((1 - ε) / (1 + ε))
  let C₁ : ℝ := (2 * c) ^ (2 / (2 - ε))
  have h2e : (2 - ε) ≠ 0 := by linarith
  have hC₁_pos : 0 < C₁ := by positivity
  have ha_pow : C₁ ^ (1 + ε / 2) * n ^ (α * (1 + ε / 2)) ≤ a ^ (1 + ε / 2) := by
    calc C₁ ^ (1 + ε / 2) * n ^ (α * (1 + ε / 2))
        = C₁ ^ (1 + ε / 2) * (n ^ α) ^ (1 + ε / 2) := by rw [← Real.rpow_mul hn.le]
      _ = (C₁ * n ^ α) ^ (1 + ε / 2) := (Real.mul_rpow hC₁_pos.le (by positivity)).symm
      _ ≤ a ^ (1 + ε / 2) := Real.rpow_le_rpow (by positivity) ha_lb (by positivity)
  have hm_pow : c * C₁ ^ (1 + ε / 2) * n ^ (2 * α) ≤ m := by
    have hexp : ε / 2 + α * (1 + ε / 2) = 2 * α := by dsimp only [α]; field_simp; ring
    calc c * C₁ ^ (1 + ε / 2) * n ^ (2 * α)
        = c * C₁ ^ (1 + ε / 2) * (n ^ (ε / 2) * n ^ (α * (1 + ε / 2))) := by
            rw [← Real.rpow_add hn, hexp]
      _ = c * n ^ (ε / 2) * (C₁ ^ (1 + ε / 2) * n ^ (α * (1 + ε / 2))) := by ring
      _ ≤ c * n ^ (ε / 2) * a ^ (1 + ε / 2) := by gcongr
      _ ≤ m := hm_na
  have hsq_le : (n ^ β) ^ 2 ≤ s ^ 2 := by
    calc (n ^ β) ^ 2
        = (n ^ β) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ = n ^ (2 * β) := by rw [← Real.rpow_mul hn.le]; congr 1; ring
      _ = 1 * n ^ (2 * β) := (one_mul _).symm
      _ ≤ ((4 / 5) * c * C₁ ^ (1 + ε / 2) * n ^ (2 * α - 2 * β)) * n ^ (2 * β) := by gcongr
      _ = (4 / 5) * (c * C₁ ^ (1 + ε / 2) * (n ^ (2 * α - 2 * β) * n ^ (2 * β))) := by ring
      _ = (4 / 5) * (c * C₁ ^ (1 + ε / 2) * n ^ (2 * α)) := by
            rw [← Real.rpow_add hn, sub_add_cancel]
      _ ≤ (4 / 5) * m := by gcongr
      _ ≤ s ^ 2 := hs_sq
  have hnβ_nonneg : 0 ≤ n ^ β := by positivity
  nlinarith

end GeneralReduction

end Papers.arxiv_2401_11296
