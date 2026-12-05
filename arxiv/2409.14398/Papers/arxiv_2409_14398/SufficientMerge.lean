module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14398.SufficientSprinkling

/-!
# Core $k$-Connectivity and Partition Union Bound (Diskin–Geisler, Section 3)

Deterministic core-connectivity deduction and the union bound over vertex cuts $K$ ($|K| < k$) and
component-respecting partitions $A \sqcup B$ of $C_1 \setminus K$
(`main.tex`, lines 231–249) for Sahar Diskin and Anna Geisler,
*Minimum degree $k$ and $k$-connectedness usually arrive together* (`arXiv:2409.14398`):

1. **`isVertexConnected_highDeg_of_bridges`**: deducing $k$-vertex-connectivity of the
   high-degree core $C_2 = \{v \mid \deg_{G_2}(v) \ge k\}$ from the absence of adjacent
   low-degree vertices in $G_1$ and the existence of high-degree bridges in $G_2$ across every
   component-respecting partition of $C_1 \setminus K$ ($|K| < k$).
2. **`isVertexConnected_subset_highDeg`**: every $k$-vertex-connected induced subgraph lies inside
   the high-degree core $\{v \mid \deg_H(v) \ge k\}$.
3. **`bondMeasure_real_sprinkling_merge_bad_le`**: summing
   `bondMeasure_real_no_highDeg_bridge_le` over all $|K| < k$ and all unions of $t$ connected
   components of $G_1[C_1 \setminus K]$, bounding the failure probability by $2(k + 1) / |V|$.

## Main declarations

- `Papers.arxiv_2409_14398.isVertexConnected_highDeg_of_bridges`,
  `Papers.arxiv_2409_14398.isVertexConnected_subset_highDeg`,
  `Papers.arxiv_2409_14398.bondMeasure_real_sprinkling_merge_bad_le`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `l.231–249` (partition extension $A', B'$, union bound over $K$ and component partitions,
    and merging of all large components into a unique $k$-connected core):
    `isVertexConnected_highDeg_of_bridges`, `bondMeasure_real_sprinkling_merge_bad_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Finset Topology ENNReal

section CoreConnectivity

/-- Deterministic $k$-vertex-connectivity deduction for the high-degree core
`C₂ = {v | k ≤ deg_{G₂}(v)}`: if `G₁ ≤ G₂ ≤ G`, no two vertices of degree `< k + 1` in `G₁` are
adjacent in `G`, and for every `K` with `#K < k` and every component-respecting partition
`A ∪ B = C₁ \ K` there is a bridge in `G₂ \ K` whose endpoints either lie in `A`/`B` or have at
least `k` `G₂`-neighbors in `A`/`B`, then `G₂[C₂]` is `k`-vertex-connected. -/
theorem isVertexConnected_highDeg_of_bridges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d k : ℕ} (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree d)
    (hkd : k + 1 ≤ d) (hkn : k + 1 ≤ Fintype.card V)
    {G₁ G₂ : SimpleGraph V} (h12 : G₁ ≤ G₂) (h2G : G₂ ≤ G)
    (hdist₁ : ∀ u v : V, G.Adj u v →
      ¬ ((G₁.neighborSet u).ncard < k + 1 ∧ (G₁.neighborSet v).ncard < k + 1))
    (hbridge : ∀ K : Finset V, #K < k →
      ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B → #A ≤ #B →
        (A : Set V) ∪ (B : Set V) =
          {v : V | k ≤ (G₁.neighborSet v).ncard} \ (K : Set V) →
        (∀ a ∈ A, ∀ b ∈ B, ¬ G₁.Adj a b) →
        ∃ a b : V, a ∉ K ∧ b ∉ K ∧ G₂.Adj a b ∧
          (a ∈ A ∨ k ≤ (G₂.neighborSet a ∩ (A : Set V)).ncard) ∧
          (b ∈ B ∨ k ≤ (G₂.neighborSet b ∩ (B : Set V)).ncard)) :
    (G₂.induce {v : V | k ≤ (G₂.neighborSet v).ncard}).IsVertexConnected k := by
  classical
  set C₁ : Set V := {v : V | k ≤ (G₁.neighborSet v).ncard}
  set C₂ : Set V := {v : V | k ≤ (G₂.neighborSet v).ncard}
  have hC₁₂ : C₁ ⊆ C₂ := fun v hv ↦
    hv.trans (Set.ncard_le_ncard (fun _ hw ↦ h12 hw) (Set.toFinite _))
  have hcardC₂ : k + 1 ≤ C₂.ncard := by
    by_cases hall : C₁ = Set.univ
    · have : Fintype.card V = C₁.ncard := by
        rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card]
      exact hkn.trans (this.le.trans (Set.ncard_le_ncard hC₁₂ (Set.toFinite _)))
    · obtain ⟨v, hv⟩ : ∃ v : V, v ∉ C₁ := by
        by_contra h; push Not at h; exact hall (Set.eq_univ_iff_forall.mpr h)
      have hsub : G.neighborSet v ⊆ C₁ := fun w hw ↦ by
        have hlt : (G₁.neighborSet v).ncard < k + 1 := by
          have : ¬ k ≤ (G₁.neighborSet v).ncard := hv; omega
        by_contra hnot
        exact hdist₁ v w hw ⟨hlt, by have : ¬ k ≤ (G₁.neighborSet w).ncard := hnot; omega⟩
      have hd_eq : (G.neighborSet v).ncard = d := by
        rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree, hreg.degree_eq v]
      exact hkd.trans (hd_eq.symm.trans_le
        (Set.ncard_le_ncard (hsub.trans hC₁₂) (Set.toFinite _)))
  rw [isVertexConnected_iff]
  refine ⟨by
      rw [ENat.card_coe_set_eq, ← (Set.toFinite C₂).cast_ncard_eq]; exact_mod_cast hcardC₂,
    fun s hs ↦ ?_⟩
  let K : Finset V := (Set.toFinite (Subtype.val '' s)).toFinset
  have hKcoe : (K : Set V) = Subtype.val '' s := Set.Finite.coe_toFinset _
  have hKlt : #K < k := by
    have : (#K : ℕ∞) < (k : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hKcoe, Subtype.val_injective.encard_image]; exact hs
    exact_mod_cast this
  let H₂ := G₂.induce (C₂ \ (K : Set V))
  let iso : ((G₂.induce C₂).induce sᶜ) ≃g H₂ :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun hxK ↦ by
        obtain ⟨y, hys, hyx⟩ := hKcoe ▸ hxK; exact x.2 (Subtype.ext hyx ▸ hys)⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun hys ↦
        y.2.2 ((Set.ext_iff.mp hKcoe y.1).mpr ⟨⟨y.1, y.2.1⟩, hys, rfl⟩)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  suffices hpre : H₂.Preconnected by
    intro x y; exact (hpre (iso x) (iso y)).map iso.symm.toHom
  have hjoinC₁ : ∀ u : (C₂ \ (K : Set V) : Set V),
      ∃ w : (C₂ \ (K : Set V) : Set V), w.1 ∈ C₁ ∧ H₂.Reachable u w := by
    intro u
    by_cases hu₁ : u.1 ∈ C₁
    · exact ⟨u, hu₁, Reachable.refl u⟩
    · have hnsub : ¬ G₂.neighborSet u.1 ⊆ (K : Set V) := fun hsub ↦ by
        have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset K)
        have : k ≤ (G₂.neighborSet u.1).ncard := u.2.1; omega
      obtain ⟨w, huw, hwK⟩ := Set.not_subset.mp hnsub
      have hw₁ : w ∈ C₁ := by
        have hlt : (G₁.neighborSet u.1).ncard < k + 1 := by
          have : ¬ k ≤ (G₁.neighborSet u.1).ncard := hu₁; omega
        by_contra hnot
        exact hdist₁ u.1 w (h2G huw)
          ⟨hlt, by have : ¬ k ≤ (G₁.neighborSet w).ncard := hnot; omega⟩
      exact ⟨⟨w, hC₁₂ hw₁, hwK⟩, hw₁, (show H₂.Adj u ⟨w, hC₁₂ hw₁, hwK⟩ from huw).reachable⟩
  have hC₁_reach : ∀ x y : (C₂ \ (K : Set V) : Set V),
      x.1 ∈ C₁ → y.1 ∈ C₁ → H₂.Reachable x y := by
    intro x y hx₁ hy₁
    by_contra hnot
    let A₀ : Finset V := Finset.univ.filter fun z ↦
      ∃ hz : z ∈ C₂ \ (K : Set V), z ∈ C₁ ∧ H₂.Reachable x ⟨z, hz⟩
    let B₀ : Finset V := Finset.univ.filter fun z ↦
      ∃ hz : z ∈ C₂ \ (K : Set V), z ∈ C₁ ∧ ¬ H₂.Reachable x ⟨z, hz⟩
    have hA₀_ne : A₀.Nonempty :=
      ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx₁, Reachable.refl x⟩⟩
    have hB₀_ne : B₀.Nonempty :=
      ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, hy₁, hnot⟩⟩
    have hAB₀_disj : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun z hA hB ↦ by
      obtain ⟨_, _, _, hr⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, _, _, hnr⟩ := Finset.mem_filter.mp hB
      exact hnr hr
    have hAB₀_union : (A₀ : Set V) ∪ (B₀ : Set V) = C₁ \ (K : Set V) := by
      ext z; simp only [Set.mem_union, Finset.mem_coe, A₀, B₀, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun ⟨hz, hz₁, _⟩ ↦ ⟨hz₁, hz.2⟩) (fun ⟨hz, hz₁, _⟩ ↦ ⟨hz₁, hz.2⟩),
        fun ⟨hz₁, hzK⟩ ↦ by
          by_cases hr : H₂.Reachable x ⟨z, hC₁₂ hz₁, hzK⟩
          · exact Or.inl ⟨⟨hC₁₂ hz₁, hzK⟩, hz₁, hr⟩
          · exact Or.inr ⟨⟨hC₁₂ hz₁, hzK⟩, hz₁, hr⟩⟩
    have hno_H₂ : ∀ a ∈ A₀, ∀ b ∈ B₀, ∀ ha : a ∈ C₂ \ (K : Set V), ∀ hb : b ∈ C₂ \ (K : Set V),
        ¬ H₂.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun a haA b hbB ha hb hrab ↦ by
      obtain ⟨_, _, _, hra⟩ := Finset.mem_filter.mp haA
      obtain ⟨_, _, _, hnrb⟩ := Finset.mem_filter.mp hbB
      exact hnrb (hra.trans hrab)
    let A : Finset V := if #A₀ ≤ #B₀ then A₀ else B₀
    let B : Finset V := if #A₀ ≤ #B₀ then B₀ else A₀
    have hAB_union : (A : Set V) ∪ (B : Set V) = C₁ \ (K : Set V) := by
      dsimp only [A, B]; split_ifs
      · exact hAB₀_union
      · rw [Set.union_comm]; exact hAB₀_union
    have hAB_no_G₁ : ∀ a ∈ A, ∀ b ∈ B, ¬ G₁.Adj a b := fun a ha b hb hadj ↦ by
      dsimp only [A, B] at ha hb; split_ifs at ha hb
      · exact hno_H₂ a ha b hb (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
          (show H₂.Adj ⟨a, _⟩ ⟨b, _⟩ from h12 hadj).reachable
      · exact hno_H₂ b hb a ha (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2.1
          (show H₂.Adj ⟨b, _⟩ ⟨a, _⟩ from h12 hadj.symm).reachable
    obtain ⟨a, b, haK, hbK, hab, ha_ok, hb_ok⟩ := hbridge K hKlt A B
      (by dsimp only [A]; split_ifs <;> assumption) (by dsimp only [B]; split_ifs <;> assumption)
      (by dsimp only [A, B]; split_ifs; exacts [hAB₀_disj, hAB₀_disj.symm])
      (by dsimp only [A, B]; split_ifs with h <;> omega)
      hAB_union hAB_no_G₁
    have haC₂ : a ∈ C₂ := ha_ok.elim
      (fun haA ↦ hC₁₂ (by have : a ∈ (A : Set V) ∪ (B : Set V) := Or.inl haA
                          rw [hAB_union] at this; exact this.1))
      (fun hge ↦ hge.trans (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)))
    have hbC₂ : b ∈ C₂ := hb_ok.elim
      (fun hbB ↦ hC₁₂ (by have : b ∈ (A : Set V) ∪ (B : Set V) := Or.inr hbB
                          rw [hAB_union] at this; exact this.1))
      (fun hge ↦ hge.trans (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)))
    have ha_reach :
        ∃ a₀ ∈ A, ∃ ha₀ : a₀ ∈ C₂ \ (K : Set V), H₂.Reachable ⟨a₀, ha₀⟩ ⟨a, haC₂, haK⟩ := by
      rcases ha_ok with haA | hge
      · exact ⟨a, haA, ⟨haC₂, haK⟩, Reachable.refl _⟩
      · have hpos : 0 < (G₂.neighborSet a ∩ (A : Set V)).ncard := by omega
        obtain ⟨a₀, haa₀, ha₀A⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        have ha₀_mem : a₀ ∈ C₁ \ (K : Set V) := by
          rw [← hAB_union]; exact Or.inl ha₀A
        exact ⟨a₀, ha₀A, ⟨hC₁₂ ha₀_mem.1, ha₀_mem.2⟩,
          (show H₂.Adj ⟨a₀, _⟩ ⟨a, haC₂, haK⟩ from haa₀.symm).reachable⟩
    have hb_reach :
        ∃ b₀ ∈ B, ∃ hb₀ : b₀ ∈ C₂ \ (K : Set V), H₂.Reachable ⟨b, hbC₂, hbK⟩ ⟨b₀, hb₀⟩ := by
      rcases hb_ok with hbB | hge
      · exact ⟨b, hbB, ⟨hbC₂, hbK⟩, Reachable.refl _⟩
      · have hpos : 0 < (G₂.neighborSet b ∩ (B : Set V)).ncard := by omega
        obtain ⟨b₀, hbb₀, hb₀B⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        have hb₀_mem : b₀ ∈ C₁ \ (K : Set V) := by
          rw [← hAB_union]; exact Or.inr hb₀B
        exact ⟨b₀, hb₀B, ⟨hC₁₂ hb₀_mem.1, hb₀_mem.2⟩,
          (show H₂.Adj ⟨b, hbC₂, hbK⟩ ⟨b₀, _⟩ from hbb₀).reachable⟩
    obtain ⟨a₀, ha₀A, ha₀_mem, hra⟩ := ha_reach
    obtain ⟨b₀, hb₀B, hb₀_mem, hrb⟩ := hb_reach
    have hrab : H₂.Reachable ⟨a₀, ha₀_mem⟩ ⟨b₀, hb₀_mem⟩ :=
      hra.trans ((show H₂.Adj ⟨a, haC₂, haK⟩ ⟨b, hbC₂, hbK⟩ from hab).reachable.trans hrb)
    dsimp only [A, B] at ha₀A hb₀B; split_ifs at ha₀A hb₀B
    · exact hno_H₂ a₀ ha₀A b₀ hb₀B ha₀_mem hb₀_mem hrab
    · exact hno_H₂ b₀ hb₀B a₀ ha₀A hb₀_mem ha₀_mem hrab.symm
  intro u v
  obtain ⟨wu, hwu₁, hru⟩ := hjoinC₁ u
  obtain ⟨wv, hwv₁, hrv⟩ := hjoinC₁ v
  exact hru.trans ((hC₁_reach wu wv hwu₁ hwv₁).trans hrv.symm)

/-- Every `k`-vertex-connected induced subgraph of `H` lies inside the high-degree core
`{v | k ≤ (H.neighborSet v).ncard}`. -/
theorem isVertexConnected_subset_highDeg {V : Type*} [Finite V] {H : SimpleGraph V}
    {k : ℕ} {D : Set V} (hD : (H.induce D).IsVertexConnected k) :
    D ⊆ {v : V | k ≤ (H.neighborSet v).ncard} := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro _ _; exact Nat.zero_le _
  · intro v hv
    have h2 : (2 : ℕ∞) ≤ ENat.card D :=
      le_trans (by exact_mod_cast (by omega : 2 ≤ k + 1)) hD.add_one_le_card
    have _ : Nontrivial D :=
      (ENat.one_lt_card_iff_nontrivial D).mp (lt_of_lt_of_le (by norm_num) h2)
    have hmin : k ≤ (H.induce D).minDegree := by exact_mod_cast hD.isEdgeConnected.le_minDegree
    have hdeg : k ≤ (H.induce D).degree ⟨v, hv⟩ :=
      hmin.trans ((H.induce D).minDegree_le_degree _)
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hdeg
    have hsub : Subtype.val '' (H.induce D).neighborSet ⟨v, hv⟩ ⊆ H.neighborSet v := by
      rintro _ ⟨w, hw, rfl⟩; exact hw
    exact hdeg.trans ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
      (Set.ncard_le_ncard hsub (Set.toFinite _)))

/-- Union bound over all vertex cuts `K` (`#K < k`) and all component-respecting partitions
`A ∪ B = C₁ \ K`: conditionally on `ω₁` having no adjacent `< k + 1`-degree vertices and every
component of `G₁[C₁ \ K]` of order `> C d log n`, the probability under sprinkling at density
`1 / d` that some `(K, A, B)` lacks a high-degree bridge is at most `2 * (k + 1) / |V|`. -/
theorem bondMeasure_real_sprinkling_merge_bad_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d k : ℕ} {c C : ℝ} (hk : 1 ≤ k)
    (hreg : G.IsRegularOfDegree d) (hn2 : 2 ≤ Fintype.card V) (hd2 : 2 ≤ d) (h6k : 6 * k ≤ d)
    (hc : 0 < c) (hC : sufficientC c k ≤ C)
    (hlog_big : 2 * (k : ℝ) ≤ c * C * Real.log (Fintype.card V))
    (hglob : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V →
      c * (U.ncard : ℝ) ≤ ((G.edgeBoundarySet U).ncard : ℝ))
    {p₂ : unitInterval} (hp₂ : (p₂ : ℝ) = 1 / (d : ℝ)) (ω₁ : G.edgeSet → Bool)
    (hdist₁ : ∀ u v : V, G.Adj u v →
      ¬ ((((G.bondOpenGraph ω₁).neighborSet u).ncard < k + 1) ∧
        (((G.bondOpenGraph ω₁).neighborSet v).ncard < k + 1)))
    (hcomp₁ : ∀ K : Finset V, #K < k →
      ∀ comp : (((G.bondOpenGraph ω₁).induce
        ({v : V | k ≤ (((G.bondOpenGraph ω₁).neighborSet v).ncard)} \
          (K : Set V)))).ConnectedComponent,
        C * (d : ℝ) * Real.log (Fintype.card V) < (comp.supp.ncard : ℝ)) :
    (G.bondMeasure p₂).real
        {ω₂ | ¬ ∃ K : Finset V, #K < k ∧
          ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ #A ≤ #B ∧
            (A : Set V) ∪ (B : Set V) =
              {v : V | k ≤ (((G.bondOpenGraph ω₁).neighborSet v).ncard)} \ (K : Set V) ∧
            (∀ a ∈ A, ∀ b ∈ B, ¬ (G.bondOpenGraph ω₁).Adj a b) ∧
            ¬ ∃ a b : V, a ∉ K ∧ b ∉ K ∧ (G.bondOpenGraph ω₂).Adj a b ∧
              (a ∈ A ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet a ∩ (A : Set V)).ncard) ∧
              (b ∈ B ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet b ∩ (B : Set V)).ncard)}ᶜ ≤
      2 * ((k : ℝ) + 1) / (Fintype.card V : ℝ) := by
  classical
  have _ : Fintype G.edgeSet := Fintype.ofFinite _
  set n := Fintype.card V
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hC_pos : 0 < C := (sufficientC_pos hc k).trans_le hC
  set C₁ : Set V := {v : V | k ≤ (((G.bondOpenGraph ω₁).neighborSet v).ncard)}
  set Ks : Finset (Finset V) := Finset.univ.filter fun K ↦ #K < k
  have hKs_card : (#Ks : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) ^ k := by
    have hKs_nat : #Ks ≤ (k + 1) * n ^ k :=
      (Finset.card_le_card (t := (Finset.range (k + 1)).biUnion fun j ↦
        Finset.powersetCard j (Finset.univ : Finset V)) fun K hK ↦
        Finset.mem_biUnion.mpr ⟨#K,
          Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_filter.mp hK).2),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, rfl⟩⟩).trans <|
      Finset.card_biUnion_le.trans <| by
        simpa using Finset.sum_le_sum fun j hj ↦ (Nat.choose_le_pow n j).trans
          (Nat.pow_le_pow_right (by omega : 1 ≤ n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    exact_mod_cast hKs_nat
  let BadK : Finset V → Set (G.edgeSet → Bool) := fun K ↦
    {ω₂ | ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ #A ≤ #B ∧
      (A : Set V) ∪ (B : Set V) = C₁ \ (K : Set V) ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ (G.bondOpenGraph ω₁).Adj a b) ∧
      ¬ ∃ a b : V, a ∉ K ∧ b ∉ K ∧ (G.bondOpenGraph ω₂).Adj a b ∧
        (a ∈ A ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet a ∩ (A : Set V)).ncard) ∧
        (b ∈ B ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet b ∩ (B : Set V)).ncard)}
  have hcompl_eq : {ω₂ : G.edgeSet → Bool | ¬ ∃ K : Finset V, #K < k ∧ ω₂ ∈ BadK K}ᶜ =
      ⋃ K ∈ Ks, BadK K := by
    ext ω₂; simp [Ks, BadK]
  have hBadK_le : ∀ K ∈ Ks, (G.bondMeasure p₂).real (BadK K) ≤
      2 * (n : ℝ) ^ (-((k : ℝ) + 1)) := by
    intro K hK
    have hKlt : #K < k := (Finset.mem_filter.mp hK).2
    let H₁ := (G.bondOpenGraph ω₁).induce (C₁ \ (K : Set V))
    let Comps : Finset H₁.ConnectedComponent := Finset.univ
    have hT_le_n : #Comps ≤ n := by
      have hne : ∀ c : H₁.ConnectedComponent, ∃ v : V, ∃ hv : v ∈ C₁ \ (K : Set V),
          H₁.connectedComponentMk ⟨v, hv⟩ = c := fun c ↦
        let ⟨⟨v, hv⟩, hvc⟩ := c.exists_rep; ⟨v, hv, hvc⟩
      refine (Finset.card_le_card_of_injOn (fun c ↦ Classical.choose (hne c))
        (fun _ _ ↦ Finset.mem_univ _) fun c₁ _ c₂ _ heq ↦ ?_).trans (by simp [n])
      obtain ⟨hv₁, h₁⟩ := Classical.choose_spec (hne c₁)
      obtain ⟨hv₂, h₂⟩ := Classical.choose_spec (hne c₂)
      rw [← h₁, ← h₂]; congr 1; exact Subtype.ext heq
    let Aof : Finset H₁.ConnectedComponent → Finset V := fun I ↦
      Finset.univ.filter fun v ↦
        ∃ hv : v ∈ C₁ \ (K : Set V), H₁.connectedComponentMk ⟨v, hv⟩ ∈ I
    let Bof : Finset H₁.ConnectedComponent → Finset V := fun I ↦
      Finset.univ.filter fun v ↦
        ∃ hv : v ∈ C₁ \ (K : Set V), H₁.connectedComponentMk ⟨v, hv⟩ ∉ I
    let EvI : Finset H₁.ConnectedComponent → Set (G.edgeSet → Bool) := fun I ↦
      if _ : (Aof I).Nonempty ∧ (Bof I).Nonempty ∧ #(Aof I) ≤ #(Bof I) then
        {ω₂ | ¬ ∃ a b : V, a ∉ K ∧ b ∉ K ∧ (G.bondOpenGraph ω₂).Adj a b ∧
          (a ∈ Aof I ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet a ∩ (Aof I : Set V)).ncard) ∧
          (b ∈ Bof I ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet b ∩ (Bof I : Set V)).ncard)}
      else ∅
    have hBadK_sub : BadK K ⊆ ⋃ t ∈ Finset.Icc 1 #Comps,
        ⋃ I ∈ Comps.powersetCard t, EvI I :=
      fun ω₂ ⟨A, B, hAne, hBne, hABd, hABle, hABu, hno, hnob⟩ ↦ by
      let I : Finset H₁.ConnectedComponent := Comps.filter fun comp ↦
        ∃ v ∈ A, ∃ hv : v ∈ C₁ \ (K : Set V), H₁.connectedComponentMk ⟨v, hv⟩ = comp
      have hA_eq : Aof I = A := by
        ext v; simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and, I, Comps]
        constructor
        · rintro ⟨hv, a, haA, ha, hr⟩
          by_contra hvA
          have hvB : v ∈ B := (hABu.symm ▸ hv : v ∈ (A : Set V) ∪ (B : Set V)).resolve_left hvA
          obtain ⟨p⟩ := ConnectedComponent.exact hr
          have hwalk : ∀ {x y : (C₁ \ (K : Set V) : Set V)},
              H₁.Walk x y → x.1 ∈ A → y.1 ∈ B → False := by
            intro x y q; induction q with
            | nil => intro hxA hxB; exact Finset.disjoint_left.mp hABd hxA hxB
            | @cons x z y hxz q' ih =>
              intro hxA hyB
              by_cases hzA : z.1 ∈ A
              · exact ih hzA hyB
              · have hzB : z.1 ∈ B :=
                  (hABu.symm ▸ z.2 : z.1 ∈ (A : Set V) ∪ (B : Set V)).resolve_left hzA
                exact hno x.1 hxA z.1 hzB hxz
          exact hwalk p haA hvB
        · intro hvA
          have hv : v ∈ C₁ \ (K : Set V) := by rw [← hABu]; exact Or.inl hvA
          exact ⟨hv, v, hvA, hv, rfl⟩
      have hB_eq : Bof I = B := by
        ext v; simp only [Bof, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, hnotI⟩
          have hvAB : v ∈ (A : Set V) ∪ (B : Set V) := hABu.symm ▸ hv
          refine hvAB.resolve_left fun hvA ↦ hnotI ?_
          have : v ∈ Aof I := hA_eq ▸ hvA
          exact (Finset.mem_filter.mp this).2.choose_spec
        · intro hvB
          have hv : v ∈ C₁ \ (K : Set V) := by rw [← hABu]; exact Or.inr hvB
          refine ⟨hv, fun hI ↦ Finset.disjoint_left.mp hABd ?_ hvB⟩
          rw [← hA_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hI⟩
      have hI_pos : 1 ≤ #I := Finset.card_pos.mpr <| by
        obtain ⟨a, haA⟩ := hAne
        have ha : a ∈ C₁ \ (K : Set V) := by rw [← hABu]; exact Or.inl haA
        exact ⟨H₁.connectedComponentMk ⟨a, ha⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, ha, rfl⟩⟩
      refine Set.mem_biUnion
        (Finset.mem_Icc.mpr ⟨hI_pos, Finset.card_le_card (Finset.filter_subset _ _)⟩)
        (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩) ?_)
      have hcond : (Aof I).Nonempty ∧ (Bof I).Nonempty ∧ #(Aof I) ≤ #(Bof I) := by
        rw [hA_eq, hB_eq]; exact ⟨hAne, hBne, hABle⟩
      change ω₂ ∈ EvI I
      dsimp only [EvI]; split_ifs
      simpa only [Set.mem_ofPred_eq, hA_eq, hB_eq] using hnob
    have hEvI_le : ∀ t ∈ Finset.Icc 1 #Comps, ∀ I ∈ Comps.powersetCard t,
        (G.bondMeasure p₂).real (EvI I) ≤ 2 * ((n : ℝ) ^ (-((k : ℝ) + 3))) ^ t := by
      intro t ht I hI
      dsimp only [EvI]; split_ifs with hcond
      · set A := Aof I; set B := Bof I
        have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hA hB ↦
          (Finset.mem_filter.mp hB).2.choose_spec (Finset.mem_filter.mp hA).2.choose_spec
        have hAB_union : (A : Set V) ∪ (B : Set V) = C₁ \ (K : Set V) := by
          ext v; simp only [Set.mem_union, Finset.mem_coe, A, B, Aof, Bof,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.elim (fun ⟨hv, _⟩ ↦ hv) (fun ⟨hv, _⟩ ↦ hv),
            fun hv ↦ by
              by_cases h : H₁.connectedComponentMk ⟨v, hv⟩ ∈ I
              · exact Or.inl ⟨hv, h⟩
              · exact Or.inr ⟨hv, h⟩⟩
        have hA_size : (t : ℝ) * (C * (d : ℝ) * Real.log (n : ℝ)) ≤ (#A : ℝ) := by
          have hdisj_supp : (I : Set H₁.ConnectedComponent).PairwiseDisjoint
              fun comp ↦ (Set.toFinite (Subtype.val '' comp.supp)).toFinset :=
            fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun v h₁ h₂ ↦ by
              obtain ⟨⟨w₁, hw₁⟩, hwc₁, rfl⟩ := (Set.Finite.mem_toFinset _).mp h₁
              obtain ⟨⟨w₂, hw₂⟩, hwc₂, heq⟩ := (Set.Finite.mem_toFinset _).mp h₂
              have hsub_eq : (⟨w₂, hw₂⟩ : (C₁ \ (K : Set V) : Set V)) = ⟨w₁, hw₁⟩ :=
                Subtype.ext heq
              rw [hsub_eq] at hwc₂
              rw [ConnectedComponent.mem_supp_iff] at hwc₁ hwc₂
              exact hne (hwc₁.symm.trans hwc₂)
          have hsub_A :
              I.biUnion (fun comp ↦ (Set.toFinite (Subtype.val '' comp.supp)).toFinset) ⊆ A :=
            Finset.biUnion_subset.mpr fun comp hcomp v hv ↦ by
              obtain ⟨⟨w, hw⟩, hwc, rfl⟩ := (Set.Finite.mem_toFinset _).mp hv
              rw [ConnectedComponent.mem_supp_iff] at hwc
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hwc ▸ hcomp⟩
          have hcard_ge : ∑ comp ∈ I, comp.supp.ncard ≤ #A := by
            calc ∑ comp ∈ I, comp.supp.ncard
                = ∑ comp ∈ I, #((Set.toFinite (Subtype.val '' comp.supp)).toFinset) :=
                  Finset.sum_congr rfl fun comp _ ↦ by
                    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
                      Set.ncard_image_of_injective _ Subtype.val_injective]
              _ = #(I.biUnion fun comp ↦ (Set.toFinite (Subtype.val '' comp.supp)).toFinset) :=
                  (Finset.card_biUnion hdisj_supp).symm
              _ ≤ #A := Finset.card_le_card hsub_A
          have hsum_r : ∑ _comp ∈ I, (C * (d : ℝ) * Real.log (n : ℝ)) ≤ (#A : ℝ) :=
            (Finset.sum_le_sum fun comp _ ↦ (hcomp₁ K hKlt comp).le).trans
              (by exact_mod_cast hcard_ge)
          rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hI).2] at hsum_r
          exact hsum_r
        let Wc : Finset V := Finset.univ.filter fun v ↦ v ∉ K ∧ v ∉ A ∧ v ∉ B
        let A' : Finset V := A ∪ Wc.filter fun v ↦ (d : ℝ) / 3 ≤ (degIn G v (A : Set V) : ℝ)
        let B' : Finset V := B ∪ (Wc.filter fun v ↦ ¬ (d : ℝ) / 3 ≤ (degIn G v (A : Set V) : ℝ))
        have hAA' : A ⊆ A' := Finset.subset_union_left
        have hBB' : B ⊆ B' := Finset.subset_union_left
        have hA'_disj_K : Disjoint A' K := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun v hvA hvK ↦ by
              have : v ∈ (A : Set V) ∪ (B : Set V) := Or.inl hvA
              rw [hAB_union] at this; exact this.2 hvK,
            Finset.disjoint_left.mpr fun v hv hvK ↦
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1 hvK⟩
        have hB'_disj_K : Disjoint B' K := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun v hvB hvK ↦ by
              have : v ∈ (A : Set V) ∪ (B : Set V) := Or.inr hvB
              rw [hAB_union] at this; exact this.2 hvK,
            Finset.disjoint_left.mpr fun v hv hvK ↦
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1 hvK⟩
        have hdisjA'B' : Disjoint A' B' := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hAB_disj, Finset.disjoint_left.mpr fun v hvA hv ↦
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.1 hvA⟩,
            Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun v hv hvB ↦
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.2 hvB,
              Finset.disjoint_left.mpr fun v h1 h2 ↦
                (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2⟩⟩
        have hcoverA'B' : ∀ v : V, v ∉ K → v ∈ A' ∨ v ∈ B' := fun v hvK ↦ by
          by_cases hvA : v ∈ A
          · exact Or.inl (hAA' hvA)
          · by_cases hvB : v ∈ B
            · exact Or.inr (hBB' hvB)
            · have hvW : v ∈ Wc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, hvA, hvB⟩
              by_cases hdeg : (d : ℝ) / 3 ≤ (degIn G v (A : Set V) : ℝ)
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, hdeg⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, hdeg⟩))
        have hdegA' : ∀ a ∈ A', a ∉ A → (d : ℝ) / 3 ≤ (degIn G a (A : Set V) : ℝ) :=
          fun a haA' haA ↦ (Finset.mem_filter.mp ((Finset.mem_union.mp haA').resolve_left haA)).2
        have hdegB' : ∀ b ∈ B', b ∉ B → (d : ℝ) / 3 ≤ (degIn G b (B : Set V) : ℝ) :=
          fun b hbB' hbB ↦ by
          obtain ⟨hbW, hnotA⟩ := Finset.mem_filter.mp ((Finset.mem_union.mp hbB').resolve_left hbB)
          obtain ⟨_, hbK, hbA, _⟩ := Finset.mem_filter.mp hbW
          have hb_notC₁ : b ∉ C₁ := fun hbC₁ ↦ by
            have hb_in : b ∈ C₁ \ (K : Set V) := ⟨hbC₁, hbK⟩
            rw [← hAB_union] at hb_in
            rcases hb_in with h | h <;> [exact hbA h; exact hbB h]
          have hnbr_sub : G.neighborSet b ⊆ (A : Set V) ∪ (B : Set V) ∪ (K : Set V) :=
            fun w hw ↦ by
            by_cases hwK : w ∈ K
            · exact Or.inr hwK
            · left; rw [hAB_union]; refine ⟨?_, hwK⟩
              by_contra hnot
              exact hdist₁ b w hw
                ⟨by have : ¬ k ≤ _ := hb_notC₁; omega, by have : ¬ k ≤ _ := hnot; omega⟩
          exact (exists_degIn_ge_div_three_of_subset hreg (Set.toFinite _)
            (by rw [Set.ncard_coe_finset]; omega : (K : Set V).ncard ≤ k) (by omega : 3 * k ≤ d)
            (Finset.disjoint_coe.mpr hAB_disj) hnbr_sub).resolve_left hnotA
        have hbdry_ge : c * (#A : ℝ) ≤ ((G.edgeBoundarySet (A' : Set V)).ncard : ℝ) := by
          by_cases hhalf : 2 * #A' ≤ n
          · have hgl := hglob (A' : Set V) (by rw [Set.ncard_coe_finset]; exact hhalf)
            rw [Set.ncard_coe_finset] at hgl
            exact (mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (Finset.card_le_card hAA')) hc.le).trans hgl
          · have hcompl_le : 2 * ((A' : Set V)ᶜ).ncard ≤ n := by
              rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]; omega
            have hB_sub : (B : Set V) ⊆ (A' : Set V)ᶜ :=
              Set.subset_compl_iff_disjoint_left.mpr
                (Finset.disjoint_coe.mpr (hdisjA'B'.mono_right hBB'))
            have hA_le_c : (#A : ℝ) ≤ (((A' : Set V)ᶜ).ncard : ℝ) := by
              exact_mod_cast hcond.2.2.trans ((Set.ncard_coe_finset B).symm.trans_le
                (Set.ncard_le_ncard hB_sub (Set.toFinite _)))
            rw [← edgeBoundarySet_compl]
            exact (mul_le_mul_of_nonneg_left hA_le_c hc.le).trans (hglob _ hcompl_le)
        have hcross_ge : (c / 2) * (#A : ℝ) ≤ (#(crossEdges G A' B') : ℝ) := by
          have hbd_le :
              (G.edgeBoundarySet (A' : Set V)).ncard ≤ #(crossEdges G A' B') + #K * d := by
            have hB_eq : #(Finset.univ.filter fun e : G.edgeSet ↦
                (e : Sym2 V).Crosses (A' : Set V)) = (G.edgeBoundarySet (A' : Set V)).ncard := by
              rw [G.edgeBoundarySet_def]
              exact card_filter_edgeSet_eq_ncard G (·.Crosses (A' : Set V))
            have hsub_bd : (Finset.univ.filter fun e : G.edgeSet ↦
                (e : Sym2 V).Crosses (A' : Set V)) ⊆
                crossEdges G A' B' ∪ K.biUnion (incEdges G) := by
              intro ⟨e, heG⟩ he
              have hcr := (Finset.mem_filter.mp he).2
              induction e using Sym2.ind with
              | _ u v =>
                rcases Sym2.crosses_mk_iff.mp hcr with ⟨hu, hv⟩ | ⟨hv, hu⟩
                · by_cases hvK : v ∈ K
                  · exact Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨v, hvK,
                        (mem_incEdges G v _).mpr (Sym2.mem_mk_right u v)⟩)
                  · exact Finset.mem_union_left _ ((mem_crossEdges G A' B' _).mpr
                      ⟨u, hu, v, (hcoverA'B' v hvK).resolve_left hv, rfl⟩)
                · by_cases huK : u ∈ K
                  · exact Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨u, huK,
                        (mem_incEdges G u _).mpr (Sym2.mem_mk_left u v)⟩)
                  · exact Finset.mem_union_left _ ((mem_crossEdges G A' B' _).mpr
                      ⟨v, hv, u, (hcoverA'B' u huK).resolve_left hu, Sym2.eq_swap⟩)
            refine hB_eq ▸ ((Finset.card_le_card hsub_bd).trans
              (Finset.card_union_le _ _)).trans <| Nat.add_le_add_left
                (Finset.card_biUnion_le.trans_eq
                  (by simp [card_incEdges_eq_degree, hreg.degree_eq])) _
          have hbd_r : ((G.edgeBoundarySet (A' : Set V)).ncard : ℝ) ≤
              (#(crossEdges G A' B') : ℝ) + (#K : ℝ) * (d : ℝ) := by exact_mod_cast hbd_le
          have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
          have hA_ge_C : C * (d : ℝ) * Real.log (n : ℝ) ≤ (#A : ℝ) :=
            (le_mul_of_one_le_left (by positivity) ht1).trans hA_size
          have hKd : (#K : ℝ) * (d : ℝ) ≤ (c / 2) * (#A : ℝ) := by
            have hK_r : (#K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKlt.le
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith [mul_le_mul_of_nonneg_right hlog_big hd0,
              mul_le_mul_of_nonneg_left hA_ge_C (by positivity : 0 ≤ c / 2)]
          linarith
        have hsub_ev :
            {ω₂ : G.edgeSet → Bool | ¬ ∃ a b : V, a ∉ K ∧ b ∉ K ∧
              (G.bondOpenGraph ω₂).Adj a b ∧
              (a ∈ A ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet a ∩ (A : Set V)).ncard) ∧
              (b ∈ B ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet b ∩ (B : Set V)).ncard)} ⊆
            {ω₂ | ¬ ∃ (a b : V), a ∈ A' ∧ b ∈ B' ∧ (G.bondOpenGraph ω₂).Adj a b ∧
              (a ∈ A ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet a ∩ (A : Set V)).ncard) ∧
              (b ∈ B ∨ k ≤ ((G.bondOpenGraph ω₂).neighborSet b ∩ (B : Set V)).ncard)} := by
          intro ω₂ hω₂ ⟨a, b, haA', hbB', hadj, haok, hbok⟩
          exact hω₂ ⟨a, b, Finset.disjoint_left.mp hA'_disj_K haA',
            Finset.disjoint_left.mp hB'_disj_K hbB', hadj, haok, hbok⟩
        refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
          ((bondMeasure_real_no_highDeg_bridge_le G hd2 h6k hreg hp₂ hAA' hBB' hdisjA'B' hdegA'
            hdegB' (by positivity : 0 < c / 2) hcross_ge).trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le, Real.rpow_def_of_pos hn0]
        refine Real.exp_le_exp.mpr ?_
        have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hC_ge : (k : ℝ) + 3 ≤ (starOpenConst k) ^ 2 * (c / 2) / 24 * C := by
          have h1 := mul_le_mul_of_nonneg_left hC
            (by positivity : 0 ≤ (starOpenConst k) ^ 2 * c / 48)
          rw [sufficientC_def] at h1
          have hne : (starOpenConst k) ^ 2 * c ≠ 0 :=
            (mul_pos (pow_pos (starOpenConst_pos k) 2) hc).ne'
          have heq : (starOpenConst k) ^ 2 * c / 48 *
              (48 * ((k : ℝ) + 3) / ((starOpenConst k) ^ 2 * c)) = (k : ℝ) + 3 := by
            field_simp [hne, (starOpenConst_pos k).ne', hc.ne']
          linarith
        have hdiv_ge : (t : ℝ) * (C * Real.log (n : ℝ)) ≤ (#A : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd0]; linarith
        have hmul_ge := mul_le_mul_of_nonneg_left hdiv_ge
          (by positivity : 0 ≤ (starOpenConst k) ^ 2 * (c / 2) / 24)
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) * Real.log (n : ℝ) := by positivity
        have hmul2 := mul_le_mul_of_nonneg_right hC_ge ht_nn
        have heq1 : (starOpenConst k) ^ 2 * (c / 2) / 24 * (#A : ℝ) / (d : ℝ) =
            (starOpenConst k) ^ 2 * (c / 2) / 24 * ((#A : ℝ) / (d : ℝ)) := by ring
        linarith
      · simp only [measureReal_empty]; positivity
    calc (G.bondMeasure p₂).real (BadK K)
        ≤ ∑ t ∈ Finset.Icc 1 #Comps, ∑ I ∈ Comps.powersetCard t,
            (G.bondMeasure p₂).real (EvI I) :=
          (measureReal_mono hBadK_sub (measure_ne_top _ _)).trans <|
          (measureReal_biUnion_finset_le _ _).trans <|
          Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 #Comps,
            ((#Comps).choose t : ℝ) * (2 * ((n : ℝ) ^ (-((k : ℝ) + 3))) ^ t) :=
          Finset.sum_le_sum fun t ht ↦ (Finset.sum_le_sum fun I hI ↦ hEvI_le t ht I hI).trans_eq
            (by simp [Finset.card_powersetCard])
      _ ≤ ∑ _t ∈ Finset.Icc 1 #Comps, (2 * (n : ℝ) ^ (-((k : ℝ) + 2))) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hch : ((#Comps).choose t : ℝ) ≤ (n : ℝ) ^ t := by
            exact_mod_cast (Nat.choose_le_pow #Comps t).trans (Nat.pow_le_pow_left hT_le_n t)
          have hprod : (n : ℝ) ^ t * ((n : ℝ) ^ (-((k : ℝ) + 3))) ^ t =
              ((n : ℝ) ^ (-((k : ℝ) + 2))) ^ t := by
            rw [← mul_pow]; congr 1
            nth_rw 1 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn0]; congr 1; ring
          have hle1 : (n : ℝ) ^ (-((k : ℝ) + 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
              (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have hpow_le : ((n : ℝ) ^ (-((k : ℝ) + 2))) ^ t ≤ (n : ℝ) ^ (-((k : ℝ) + 2)) :=
            (pow_le_pow_of_le_one (Real.rpow_nonneg hn0.le _) hle1 ht1).trans_eq (pow_one _)
          calc ((#Comps).choose t : ℝ) * (2 * ((n : ℝ) ^ (-((k : ℝ) + 3))) ^ t)
              ≤ (n : ℝ) ^ t * (2 * ((n : ℝ) ^ (-((k : ℝ) + 3))) ^ t) :=
                mul_le_mul_of_nonneg_right hch (by positivity)
            _ = 2 * ((n : ℝ) ^ t * ((n : ℝ) ^ (-((k : ℝ) + 3))) ^ t) := by ring
            _ = 2 * ((n : ℝ) ^ (-((k : ℝ) + 2))) ^ t := by rw [hprod]
            _ ≤ 2 * (n : ℝ) ^ (-((k : ℝ) + 2)) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ ≤ 2 * (n : ℝ) ^ (-((k : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard_le : ((#Comps + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hT_le_n
          calc ((#Comps + 1 - 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ (-((k : ℝ) + 2)))
              ≤ (n : ℝ) * (2 * (n : ℝ) ^ (-((k : ℝ) + 2))) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = 2 * (n : ℝ) ^ (-((k : ℝ) + 1)) := by
                rw [mul_left_comm]; congr 1
                nth_rw 1 [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn0]; congr 1; ring
  change (G.bondMeasure p₂).real {ω₂ | ¬ ∃ K : Finset V, #K < k ∧ ω₂ ∈ BadK K}ᶜ ≤ _
  rw [hcompl_eq]
  calc (G.bondMeasure p₂).real (⋃ K ∈ Ks, BadK K)
      ≤ ∑ K ∈ Ks, (G.bondMeasure p₂).real (BadK K) := measureReal_biUnion_finset_le _ _
    _ ≤ (#Ks : ℝ) * (2 * (n : ℝ) ^ (-((k : ℝ) + 1))) :=
        (Finset.sum_le_sum hBadK_le).trans_eq (by simp)
    _ ≤ (((k : ℝ) + 1) * (n : ℝ) ^ k) * (2 * (n : ℝ) ^ (-((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hKs_card (by positivity)
    _ = 2 * ((k : ℝ) + 1) / (n : ℝ) := by
        rw [show (((k : ℝ) + 1) * (n : ℝ) ^ k) * (2 * (n : ℝ) ^ (-((k : ℝ) + 1))) =
            2 * ((k : ℝ) + 1) * ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ (-((k : ℝ) + 1))) by
              rw [Real.rpow_natCast]; ring,
          ← Real.rpow_add hn0, show (k : ℝ) + -((k : ℝ) + 1) = -1 by ring, Real.rpow_neg_one,
          div_eq_mul_inv]

end CoreConnectivity

end Papers.arxiv_2409_14398
