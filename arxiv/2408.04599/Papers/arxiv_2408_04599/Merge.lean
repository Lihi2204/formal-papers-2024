module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs

import PaperLib.Probability.Percolation.ThinningSprinkling
import Papers.arxiv_2408_04599.ComponentGap

/-!
# Sprinkling Merger of Large Components

This module formalizes Lemma `\label{l: merge}` of
Diskin--Krivelevich (`arXiv:2408.04599`):

1. **Deterministic edge-disjoint path packing across well-spread partitions**:
   - `Papers.arxiv_2408_04599.exists_greedy_independent_finset`: greedy independent-set bound
     `S.card ≤ (Δ + 1) * I.card` in symmetric conflict graphs of maximum degree `≤ Δ`.
   - `Papers.arxiv_2408_04599.exists_edgeDisjoint_paths_between_wellSpread_partition`: extending a
     partition `W = A ∪ B` of an `R₀`-dense vertex set `W` to a global cut `V = A' ∪ B'`, applying
     global edge expansion `(P1)`, and extracting at least
     `⌈b * min |A| |B| / ((2 * R₀ + 1) * d * (d + 1) ^ (2 * R₀ + 1) + 1)⌉₊` pairwise
     edge-disjoint walks of length `≤ 2 * R₀ + 1` between `A` and `B`.
2. **Sprinkling connectivity probability for a fixed base configuration `ω₁`**:
   - `Papers.arxiv_2408_04599.sprinkling_disconnection_prob_le_of_gap_and_wellSpread`: when `ω₁`
     has no clusters in `[thresh, (log |V|)^C]` and every vertex lies within distance `R₀` of `W`,
     a union bound over all `ω₁`-cluster-respecting bipartitions `(A, B)` of `W` bounds the
     `G.bondMeasure p₂`-probability that `W` fails to merge in `ω₁ ∨ ω₂`.
3. **High-probability merger of large components**:
   - `Papers.arxiv_2408_04599.large_components_merge`: for sufficiently large `C ≥ C₀(d, p₂)`
     and `n ≥ N₀`, under `(G.bondMeasure p₁).prod (G.bondMeasure p₂)`, with probability at least
     `1 - ε`, all vertices in `largeComponentVertices G z.1 (5 * lam * log |V| / (lam₁ - 1)^2)`
     belong to a single connected component of `G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)`.

## Main declarations

- `Papers.arxiv_2408_04599.exists_greedy_independent_finset`
- `Papers.arxiv_2408_04599.exists_edgeDisjoint_paths_between_wellSpread_partition`
- `Papers.arxiv_2408_04599.sprinkling_disconnection_prob_le_of_gap_and_wellSpread`
- `Papers.arxiv_2408_04599.large_components_merge`

## Source correspondence

- `main.tex`, Lemma `\label{l: merge}` (lines 236–249):
  `exists_greedy_independent_finset`, `exists_edgeDisjoint_paths_between_wellSpread_partition`,
  `sprinkling_disconnection_prob_le_of_gap_and_wellSpread`, `large_components_merge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

/-! ### 1. Deterministic Path-Packing Between Well-Spread Cut Partitions -/

section DeterministicPathPacking

/-- **Greedy independent set in bounded-degree conflict graphs**: if `conflict` is symmetric on a
finite set `S` and every `x ∈ S` conflicts with at most `Δ` elements of `S`, then `S` contains a
pairwise non-conflicting subset `I ⊆ S` with `S.card ≤ (Δ + 1) * I.card`. -/
theorem exists_greedy_independent_finset {α : Type*} (S : Finset α)
    (conflict : α → α → Prop) [DecidableRel conflict]
    (hsym : ∀ x y, conflict x y → conflict y x)
    (Δ : ℕ) (hdeg : ∀ x ∈ S, (S.filter (conflict x)).card ≤ Δ) :
    ∃ I : Finset α, I ⊆ S ∧ (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ conflict x y) ∧
      S.card ≤ (Δ + 1) * I.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp [← hcard]⟩
    · have := Classical.decEq α
      let N : Finset α := S.filter fun y ↦ y = x ∨ conflict x y
      have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hxS, Or.inl rfl⟩
      have hNS : N ⊆ S := Finset.filter_subset _ _
      have hN_sub : N ⊆ insert x (S.filter (conflict x)) := by
        intro y hy
        obtain ⟨hyS, hyc | hyc⟩ := Finset.mem_filter.mp hy
        · exact Finset.mem_insert.mpr (Or.inl hyc)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyS, hyc⟩))
      have hN_card : N.card ≤ Δ + 1 := by
        calc N.card ≤ (insert x (S.filter (conflict x))).card := Finset.card_le_card hN_sub
          _ ≤ (S.filter (conflict x)).card + 1 := Finset.card_insert_le _ _
          _ ≤ Δ + 1 := Nat.add_le_add_right (hdeg x hxS) 1
      let S' : Finset α := S \ N
      have hS'_lt : S'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hNS ⟨x, hxN⟩)
      have hdeg' : ∀ z ∈ S', (S'.filter (conflict z)).card ≤ Δ := by
        intro z hz
        have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
        refine (Finset.card_le_card fun y hy ↦ ?_).trans (hdeg z hzS)
        obtain ⟨hyS', hyc⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyS').1, hyc⟩
      obtain ⟨I', hI'S', hI'ind, hI'card⟩ := ih S'.card hS'_lt S' hdeg' rfl
      refine ⟨insert x I', Finset.insert_subset hxS (hI'S'.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro u hu v hv huv hconf
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact huv rfl
        · have hvN : v ∉ N := (Finset.mem_sdiff.mp (hI'S' hv')).2
          exact hvN (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hI'S' hv')).1, Or.inr hconf⟩)
        · have huN : u ∉ N := (Finset.mem_sdiff.mp (hI'S' hu')).2
          exact huN (Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (hI'S' hu')).1, Or.inr (hsym u v hconf)⟩)
        · exact hI'ind u hu' v hv' huv hconf
      · have hx_not_I' : x ∉ I' := fun hxI' ↦ (Finset.mem_sdiff.mp (hI'S' hxI')).2 hxN
        have hS_eq : S.card = S'.card + N.card := (Finset.card_sdiff_add_card_eq_card hNS).symm
        calc m = S.card := hcard.symm
          _ = S'.card + N.card := hS_eq
          _ ≤ (Δ + 1) * I'.card + (Δ + 1) := Nat.add_le_add hI'card hN_card
          _ = (Δ + 1) * (I'.card + 1) := by ring
          _ = (Δ + 1) * (insert x I').card := by rw [Finset.card_insert_of_notMem hx_not_I']

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) (hx : x ∈ e) : x ∈ p.support := by
  induction p with
  | nil => simp at he
  | cons hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rw [Walk.support_cons, List.mem_cons]
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr q.start_mem_support
    · exact Or.inr (ih he)

private lemma edist_le_length_of_mem_support {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (hx : x ∈ p.support) (hy : y ∈ p.support) :
    G.edist x y ≤ p.length := by
  induction p generalizing x y with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx hy
    subst hx; subst hy; simp
  | @cons _ b _ hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hx hy
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · simp
    · have h1 : G.edist x b ≤ 1 := by rw [G.edist_eq_one_iff_adj.mpr hadj]
      calc G.edist x y ≤ G.edist x b + G.edist b y := G.edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add h1 (ih q.start_mem_support hy)
        _ = (q.length : ℕ∞) + 1 := add_comm _ _
    · have h1 : G.edist y b ≤ 1 := by rw [G.edist_eq_one_iff_adj.mpr hadj]
      calc G.edist x y ≤ G.edist x b + G.edist b y := G.edist_triangle
        _ = G.edist b x + G.edist y b := by rw [G.edist_comm, G.edist_comm (u := y)]
        _ ≤ (q.length : ℕ∞) + 1 := add_le_add (ih q.start_mem_support hx) h1
    · exact (ih hx hy).trans le_self_add

private noncomputable def walkEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ p.edges

private lemma mem_walkEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : G.edgeSet) : e ∈ walkEdgeFinset p ↔ e.1 ∈ p.edges := by
  classical simp [walkEdgeFinset]

private lemma card_walkEdgeFinset_le_length {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : (walkEdgeFinset p).card ≤ p.length := by
  classical
  have hsub : (walkEdgeFinset p).image Subtype.val ⊆ p.edges.toFinset := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact List.mem_toFinset.mpr ((mem_walkEdgeFinset p f).mp hf)
  have hinj : Set.InjOn (Subtype.val : G.edgeSet → Sym2 V) (walkEdgeFinset p) :=
    fun _ _ _ _ h ↦ Subtype.ext h
  calc (walkEdgeFinset p).card
      = ((walkEdgeFinset p).image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ p.edges.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.edges.length := List.toFinset_card_le _
    _ = p.length := p.length_edges

private lemma sym2_eq_of_mem_of_ne {α : Type*} {e : Sym2 α} {x y : α} (hx : x ∈ e)
    (hy : y ∈ e) (hxy : x ≠ y) : s(x, y) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy

private lemma bondOpenGraph_reachable_of_walk {V : Type*} {G : SimpleGraph V}
    (ω : G.edgeSet → Bool) {u v : V} (p : G.Walk u v)
    (hopen : ∀ e ∈ p.edges, (he : e ∈ G.edgeSet) → ω ⟨e, he⟩ = true) :
    (G.bondOpenGraph ω).Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj q ih =>
    have he0 : s(_, _) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    have h0 : ω ⟨s(_, _), he0⟩ = true :=
      hopen _ (by rw [Walk.edges_cons]; exact List.mem_cons_self ..) he0
    exact ((G.bondOpenGraph_adj ω _ _).mpr ⟨hadj, h0⟩).reachable.trans
      (ih fun e he heG ↦
        hopen e (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he) heG)

/-- **Deterministic edge-disjoint path packing across a well-spread cut partition**:
given a finite graph `G` with maximum degree `≤ d` and global edge expansion `b > 0`, a radius
`R₀`, and a partition `W = A ∪ B` of an `R₀`-dense vertex set `W`, there exists a pairwise
disjoint family of at least `⌈b * min |A| |B| / ((2 * R₀ + 1) * d * (d + 1) ^ (2 * R₀ + 1) + 1)⌉₊`
edge sets `F i : Finset G.edgeSet`, each containing a walk of length `≤ 2 * R₀ + 1` from `A` to `B`.
In particular, if all edges of some `F i` are open in `ω`, then `A` and `B` are connected in
`G.bondOpenGraph ω`. -/
theorem exists_edgeDisjoint_paths_between_wellSpread_partition
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hΔ : ∀ v : V, G.degree v ≤ d)
    {b : ℝ} (hb : 0 < b) (hexp : HasGlobalEdgeExpansion G b) (R₀ : ℕ)
    {W A B : Finset V} (hW_eq : A ∪ B = W) (hAB_disj : Disjoint A B)
    (hW_spread : ∀ v : V, ∃ w ∈ W, G.edist v w ≤ R₀) :
    ∃ (I : Finset (Sym2 V)) (F : Sym2 V → Finset G.edgeSet),
      (I : Set (Sym2 V)).PairwiseDisjoint F ∧
      ⌈b * min (A.card : ℝ) (B.card : ℝ) /
          (((2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) : ℕ) + 1 : ℝ)⌉₊ ≤ I.card ∧
      (∀ i ∈ I, (F i).card ≤ 2 * R₀ + 1) ∧
      (∀ i ∈ I, ∀ ω : G.edgeSet → Bool, (∀ e ∈ F i, ω e = true) →
        ∃ a ∈ A, ∃ b' ∈ B, (G.bondOpenGraph ω).Reachable a b') := by
  classical
  let A' : Finset V := (Finset.univ \ B).filter fun v ↦ ∃ a ∈ A, G.edist v a ≤ R₀
  let B' : Finset V := Finset.univ \ A'
  have hAA' : A ⊆ A' := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩, a, ha, by simp⟩
    exact Finset.disjoint_left.mp hAB_disj ha
  have hBB' : B ⊆ B' := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxA' ↦ ?_⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA').1).2 hx
  have hA'_prop : ∀ u ∈ A', ∃ a ∈ A, G.edist u a ≤ R₀ :=
    fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hB'_prop : ∀ v ∈ B', ∃ y ∈ B, G.edist v y ≤ R₀ := by
    intro v hv
    have hv_not_A' : v ∉ A' := (Finset.mem_sdiff.mp hv).2
    by_cases hvB : v ∈ B
    · exact ⟨v, hvB, by simp⟩
    · obtain ⟨w, hwW, hvw⟩ := hW_spread v
      rw [← hW_eq, Finset.mem_union] at hwW
      rcases hwW with hwA | hwB
      · exact False.elim (hv_not_A' (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩, w, hwA, hvw⟩))
      · exact ⟨w, hwB, hvw⟩
  let E_cut : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ A') ∧ (∃ y ∈ e, y ∉ A')
  have hE_cut_card : E_cut.card = cutEdgeCount G A' := by
    rw [cutEdgeCount_def]
  have hcut_ge : b * min (A.card : ℝ) (B.card : ℝ) ≤ (E_cut.card : ℝ) := by
    have hA_le : (A.card : ℝ) ≤ (A'.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAA')
    have hB'_eq : (B'.card : ℝ) = (Fintype.card V : ℝ) - (A'.card : ℝ) := by
      have hsum : A'.card + B'.card = Fintype.card V := by
        dsimp only [B']
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A'), Finset.card_univ]
      have hsumR : (A'.card : ℝ) + (B'.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hsum
      linarith
    have hB_le : (B.card : ℝ) ≤ (Fintype.card V : ℝ) - (A'.card : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hBB')).trans hB'_eq.le
    calc b * min (A.card : ℝ) (B.card : ℝ)
        ≤ b * min (A'.card : ℝ) ((Fintype.card V : ℝ) - (A'.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_min hA_le hB_le) hb.le
      _ ≤ (cutEdgeCount G A' : ℝ) := cutEdgeCount_ge_min_of_hasGlobalEdgeExpansion hexp A'
      _ = (E_cut.card : ℝ) := by exact_mod_cast hE_cut_card.symm
  have hex_walk : ∀ e ∈ E_cut,
      ∃ (a : V) (y : V) (q : G.Walk a y),
        a ∈ A ∧ y ∈ B ∧ q.length ≤ 2 * R₀ + 1 ∧ e ∈ q.edges := by
    intro e he
    obtain ⟨heG, ⟨u, hue, huA'⟩, ⟨v, hve, hv_not_A'⟩⟩ := Finset.mem_filter.mp he
    have hvB' : v ∈ B' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_A'⟩
    have huv_ne : u ≠ v := fun h ↦ hv_not_A' (h ▸ huA')
    have he_eq : s(u, v) = e := sym2_eq_of_mem_of_ne hue hve huv_ne
    have hadj : G.Adj u v := G.mem_edgeSet.mp (he_eq.symm ▸ G.mem_edgeFinset.mp heG)
    obtain ⟨a, haA, hua⟩ := hA'_prop u huA'
    obtain ⟨y, hyB, hvy⟩ := hB'_prop v hvB'
    obtain ⟨p₁, hp₁⟩ := mem_metricBall_iff_exists_walk.mp
      (mem_metricBall_iff.mpr (G.edist_comm ▸ hua))
    obtain ⟨p₂, hp₂⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr hvy)
    let q : G.Walk a y := p₁.append (Walk.cons hadj p₂)
    refine ⟨a, y, q, haA, hyB, ?_, ?_⟩
    · dsimp only [q]
      rw [Walk.length_append, Walk.length_cons]
      have := hp₁
      have := hp₂
      omega
    · dsimp only [q]
      rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons]
      exact Or.inr (Or.inl he_eq.symm)
  let F : Sym2 V → Finset G.edgeSet := fun e ↦
    if he : e ∈ E_cut then
      walkEdgeFinset (hex_walk e he).choose_spec.choose_spec.choose
    else ∅
  have hF_prop : ∀ e ∈ E_cut,
      (F e).card ≤ 2 * R₀ + 1 ∧
      (∀ f ∈ F e, ∀ z ∈ f.1, ∀ w ∈ e, G.edist z w ≤ 2 * R₀ + 1) ∧
      (∀ ω : G.edgeSet → Bool, (∀ f ∈ F e, ω f = true) →
        ∃ a ∈ A, ∃ y ∈ B, (G.bondOpenGraph ω).Reachable a y) := by
    intro e he
    have hF_eq : F e = walkEdgeFinset (hex_walk e he).choose_spec.choose_spec.choose := by
      simp [F, he]
    obtain ⟨haA, hyB, hq_len, he_edges⟩ :=
      (hex_walk e he).choose_spec.choose_spec.choose_spec
    set q := (hex_walk e he).choose_spec.choose_spec.choose
    refine ⟨?_, ?_, ?_⟩
    · rw [hF_eq]
      exact (card_walkEdgeFinset_le_length q).trans hq_len
    · intro f hf z hzf w hwe
      rw [hF_eq] at hf
      have hf_edges : f.1 ∈ q.edges := (mem_walkEdgeFinset q f).mp hf
      have hz_supp : z ∈ q.support := mem_support_of_mem_edges q hf_edges hzf
      have hw_supp : w ∈ q.support := mem_support_of_mem_edges q he_edges hwe
      calc G.edist z w ≤ (q.length : ℕ∞) := edist_le_length_of_mem_support q hz_supp hw_supp
        _ ≤ ((2 * R₀ + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hq_len
    · intro ω hω
      refine ⟨_, haA, _, hyB, bondOpenGraph_reachable_of_walk ω q fun g hg hgG ↦ ?_⟩
      apply hω ⟨g, hgG⟩
      rw [hF_eq]
      exact (mem_walkEdgeFinset q ⟨g, hgG⟩).mpr hg
  let Δ_conf : ℕ := (2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1))
  have hdeg_conf : ∀ e₁ ∈ E_cut,
      (E_cut.filter fun e₂ ↦ ¬ Disjoint (F e₁) (F e₂)).card ≤ Δ_conf := by
    intro e₁ he₁
    let zOf : Sym2 V → V := fun e ↦ (Quot.out e).1
    have hzOf_mem : ∀ e : Sym2 V, zOf e ∈ e := fun e ↦ by
      have hout : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      have hmem : zOf e ∈ s((Quot.out e).1, (Quot.out e).2) := Sym2.mem_mk_left _ _
      rwa [hout] at hmem
    let B_edge : G.edgeSet → Finset (Sym2 V) := fun f ↦
      G.edgeFinset.filter fun e₂ ↦ ∃ u ∈ e₂, u ∈ G.metricBall (zOf f.1) (2 * R₀ + 1)
    have hB_card : ∀ f : G.edgeSet, (B_edge f).card ≤ d * (d + 1) ^ (2 * R₀ + 1) := by
      intro f
      have hset_eq : ({e ∈ G.edgeSet | ∃ u ∈ e, u ∈ G.metricBall (zOf f.1) (2 * R₀ + 1)} :
          Set (Sym2 V)) = ↑(B_edge f) := by
        ext e; simp [B_edge]
      rw [← Set.ncard_coe_finset, ← hset_eq]
      exact G.ncard_edgeSet_metricBall_le hΔ (zOf f.1) (2 * R₀ + 1)
    have hsub : E_cut.filter (fun e₂ ↦ ¬ Disjoint (F e₁) (F e₂)) ⊆ (F e₁).biUnion B_edge := by
      intro e₂ he₂
      obtain ⟨he₂_cut, hnd⟩ := Finset.mem_filter.mp he₂
      obtain ⟨f, hf₁, hf₂⟩ := Finset.not_disjoint_iff.mp hnd
      refine Finset.mem_biUnion.mpr ⟨f, hf₁, Finset.mem_filter.mpr ?_⟩
      have he₂G : e₂ ∈ G.edgeFinset := (Finset.mem_filter.mp he₂_cut).1
      refine ⟨he₂G, zOf e₂, hzOf_mem e₂, ?_⟩
      rw [mem_metricBall_iff]
      exact (hF_prop e₂ he₂_cut).2.1 f hf₂ (zOf f.1) (hzOf_mem f.1) (zOf e₂) (hzOf_mem e₂)
    calc (E_cut.filter fun e₂ ↦ ¬ Disjoint (F e₁) (F e₂)).card
        ≤ ((F e₁).biUnion B_edge).card := Finset.card_le_card hsub
      _ ≤ ∑ f ∈ F e₁, (B_edge f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ F e₁, d * (d + 1) ^ (2 * R₀ + 1) := Finset.sum_le_sum fun f _ ↦ hB_card f
      _ = (F e₁).card * (d * (d + 1) ^ (2 * R₀ + 1)) := by simp
      _ ≤ (2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) :=
          Nat.mul_le_mul_right _ (hF_prop e₁ he₁).1
  obtain ⟨I, hIE, hindep, hIcard⟩ := exists_greedy_independent_finset E_cut
    (fun e₁ e₂ ↦ ¬ Disjoint (F e₁) (F e₂)) (fun _ _ h hd ↦ h hd.symm) Δ_conf hdeg_conf
  refine ⟨I, F, ?_, ?_, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    by_contra hnd
    exact hindep e₁ he₁ e₂ he₂ hne hnd
  · refine Nat.ceil_le.mpr ?_
    have hIcardR : (E_cut.card : ℝ) ≤ ((Δ_conf : ℝ) + 1) * (I.card : ℝ) := by
      exact_mod_cast hIcard
    have hden_pos : (0 : ℝ) < (Δ_conf : ℝ) + 1 := by positivity
    exact (div_le_iff₀' hden_pos).mpr (hcut_ge.trans hIcardR)
  · intro i hi
    exact (hF_prop i (hIE hi)).1
  · intro i hi ω hω
    exact (hF_prop i (hIE hi)).2.2 ω hω

end DeterministicPathPacking

/-! ### 2. Sprinkling Connectivity Probability for a Fixed Base Configuration `ω₁` -/

section SprinklingFixedBase

private lemma bernoulliHomMeasure_real_forall_not_all_true {α ι : Type*}
    (r : unitInterval) (I : Finset ι) (F : ι → Finset α)
    (hdisj : (I : Set ι).PairwiseDisjoint F) :
    (bernoulliHomMeasure α r).real {ω | ∀ i ∈ I, ¬ ∀ e ∈ F i, ω e = true} =
      ∏ i ∈ I, (1 - (r : ℝ) ^ (F i).card) := by
  classical
  induction I using Finset.induction generalizing α F with
  | empty =>
    have huniv : {ω : α → Bool | ∀ i ∈ (∅ : Finset ι), ¬ ∀ e ∈ F i, ω e = true} = Set.univ := by
      ext ω; simp
    rw [huniv, Finset.prod_empty, probReal_univ]
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint F :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    let S : Set α := (F a : Set α)
    have hF_sub_compl : ∀ i ∈ s, ∀ e ∈ F i, e ∈ Sᶜ := by
      intro i hi e he hei
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have hd := hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) hne
      exact Finset.disjoint_left.mp hd hei he
    let F' : ι → Finset (Sᶜ : Set α) := fun i ↦ (F i).subtype (· ∈ Sᶜ)
    have hF'_card : ∀ i ∈ s, (F' i).card = (F i).card := by
      intro i hi
      dsimp only [F']
      rw [Finset.card_subtype]
      exact Finset.card_filter_eq_iff.mpr fun e he ↦ hF_sub_compl i hi e he
    have hdisj' : (s : Set ι).PairwiseDisjoint F' := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact Finset.disjoint_left.mp (hdisj_s hi hj hij)
        (Finset.mem_subtype.mp hxi) (Finset.mem_subtype.mp hxj)
    let Ea : Set (S → Bool) := {ω₁ | ¬ ∀ e ∈ (Finset.univ : Finset S), ω₁ e = true}
    let Es : Set ((Sᶜ : Set α) → Bool) := {ω₂ | ∀ i ∈ s, ¬ ∀ e ∈ F' i, ω₂ e = true}
    have hEa_meas : MeasurableSet Ea := by
      have hc : Eaᶜ = ⋂ e : S, {ω₁ : S → Bool | ω₁ e = true} := by
        ext ω₁; simp [Ea]
      rw [← MeasurableSet.compl_iff, hc]
      exact MeasurableSet.iInter fun e ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply e)
    have hEs_meas : MeasurableSet Es := by
      have heq : Es = ⋂ i ∈ s, (⋂ e ∈ F' i, {ω₂ : (Sᶜ : Set α) → Bool | ω₂ e = true})ᶜ := by
        ext ω₂; simp [Es]
      rw [heq]
      exact Finset.measurableSet_biInter s fun i _ ↦ MeasurableSet.compl
        (Finset.measurableSet_biInter (F' i) fun e _ ↦
          (measurableSet_singleton true).preimage (measurable_pi_apply e))
    have hpre : {ω : α → Bool | ∀ i ∈ insert a s, ¬ ∀ e ∈ F i, ω e = true} =
        (splitSetMeasurableEquiv S) ⁻¹' (Ea ×ˢ Es) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, Set.mem_preimage,
        Set.mem_prod, Ea, Es, splitSetMeasurableEquiv_apply, Finset.mem_univ, forall_true_left,
        Set.domRestrict_apply, Subtype.forall, F', Finset.mem_subtype]
      refine and_congr Iff.rfl (forall₂_congr fun i hi ↦ not_congr ?_)
      exact ⟨fun h e _ heF ↦ h e heF, fun h e heF ↦ h e (hF_sub_compl i hi e heF) heF⟩
    have hmp := measurePreserving_splitSetMeasurableEquiv (fun _ : α ↦ r) S
    have hmap_eq : (bernoulliHomMeasure α r).map (splitSetMeasurableEquiv S) =
        (bernoulliHomMeasure S r).prod (bernoulliHomMeasure (Sᶜ : Set α) r) :=
      hmp.map_eq
    have hreal_prod :
        (bernoulliHomMeasure α r).real {ω | ∀ i ∈ insert a s, ¬ ∀ e ∈ F i, ω e = true} =
          (bernoulliHomMeasure S r).real Ea * (bernoulliHomMeasure (Sᶜ : Set α) r).real Es := by
      rw [hpre,
        ← map_measureReal_apply (splitSetMeasurableEquiv S).measurable (hEa_meas.prod hEs_meas),
        hmap_eq, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def,
        measureReal_def]
    have hEa_val : (bernoulliHomMeasure S r).real Ea = 1 - (r : ℝ) ^ (F a).card := by
      let EaCompl : Set (S → Bool) := {ω₁ | ∀ e ∈ (Finset.univ : Finset S), ω₁ e = true}
      have hcompl : Eaᶜ = EaCompl := by ext ω₁; simp [Ea, EaCompl]
      have hcardS : (Finset.univ : Finset S).card = (F a).card := by simp [S]
      have hsum1 : (bernoulliHomMeasure S r).real Ea +
          (bernoulliHomMeasure S r).real EaCompl = 1 := by
        rw [← hcompl]
        have h := measureReal_union_add_inter (μ := bernoulliHomMeasure S r) (s := Ea)
          hEa_meas.compl (measure_ne_top _ _) (measure_ne_top _ _)
        rw [Set.union_compl_self, probReal_univ, Set.inter_compl_self, measureReal_empty,
          add_zero] at h
        exact h.symm
      have hcomp_val : (bernoulliHomMeasure S r).real EaCompl = (r : ℝ) ^ (F a).card := by
        rw [bernoulliHomMeasure_real_forall_true, hcardS]
      linarith
    rw [hreal_prod, hEa_val, ih F' hdisj', Finset.prod_insert ha,
      Finset.prod_congr rfl fun i hi ↦ by rw [hF'_card i hi]]

private lemma prod_one_sub_pow_le {ι : Type*} (r : unitInterval) (I : Finset ι)
    (f : ι → ℕ) (k : ℕ) (hf : ∀ i ∈ I, f i ≤ k) :
    ∏ i ∈ I, (1 - (r : ℝ) ^ f i) ≤ ∏ _i ∈ I, (1 - (r : ℝ) ^ k) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hnonneg : 0 ≤ 1 - (r : ℝ) ^ k := sub_nonneg.mpr (pow_le_one₀ r.2.1 r.2.2)
    have hle : 1 - (r : ℝ) ^ f i ≤ 1 - (r : ℝ) ^ k :=
      sub_le_sub_left (pow_le_pow_of_le_one r.2.1 r.2.2 (hf i (Finset.mem_insert_self i s))) 1
    have hprod_nonneg : 0 ≤ ∏ x ∈ s, (1 - (r : ℝ) ^ f x) :=
      Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ r.2.1 r.2.2)
    exact mul_le_mul hle (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hprod_nonneg hnonneg

private lemma choose_le_pow (n j : ℕ) : n.choose j ≤ n ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : n.choose (j + 1) ≤ n.choose (j + 1) * (j + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    have h2 : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
      Nat.choose_succ_right_eq n j
    have h3 : n.choose j * (n - j) ≤ n ^ j * n :=
      Nat.mul_le_mul ih (Nat.sub_le n j)
    calc n.choose (j + 1) ≤ n ^ j * n := (h1.trans_eq h2).trans h3
      _ = n ^ (j + 1) := (pow_succ n j).symm

/-- **Sprinkling connectivity bound for a fixed base configuration `ω₁`**:
suppose `G` is a `d`-regular graph on `n = Fintype.card V` vertices satisfying global edge
expansion `HasGlobalEdgeExpansion G b` (`0 < b`), `16 ≤ n`, `1 ≤ (log n)^C`, and `ω₁` has:
1. no open clusters of cardinality in `[thresh, (log n)^C]`, and
2. every vertex within distance `R₀ = ⌊2 * log (log n)⌋` of
   `W = largeComponentVertices G ω₁ thresh`.
If in addition `3 * log n` is at most
`⌈(log n)^C⌉₊ * b * p₂ ^ (2 * R₀ + 1) / ((2 * R₀ + 1) * d * (d + 1) ^ (2 * R₀ + 1) + 1)`,
then the `G.bondMeasure p₂`-probability that `W` fails to be contained in a single connected
component of `G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)` is at most `1 / n`. -/
theorem sprinkling_disconnection_prob_le_of_gap_and_wellSpread {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {b C thresh : ℝ} (hb : 0 < b) (hexp : HasGlobalEdgeExpansion G b) (p₂ : unitInterval)
    (hcard16 : 16 ≤ Fintype.card V)
    (hpow1 : 1 ≤ (Real.log (Fintype.card V)) ^ C)
    {ω₁ : G.edgeSet → Bool}
    (hgap : ∀ v : V,
      ¬ (thresh ≤ (bondClusterCard G ω₁ v : ℝ) ∧
          (bondClusterCard G ω₁ v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C))
    (hspread : ∀ v : V,
      ∃ w ∈ largeComponentVertices G ω₁ thresh,
        G.edist v w ≤ ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊)
    (hcrit :
      3 * Real.log (Fintype.card V) ≤
        (⌈(Real.log (Fintype.card V)) ^ C⌉₊ : ℝ) * b *
          (p₂ : ℝ) ^ (2 * ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊ + 1) /
          ((((2 * ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊ + 1) *
              (d * (d + 1) ^ (2 * ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊ + 1)) : ℕ) : ℝ) +
            1)) :
    (G.bondMeasure p₂).real
        {ω₂ | ¬ ∃ w₀ ∈ largeComponentVertices G ω₁ thresh,
          ∀ w ∈ largeComponentVertices G ω₁ thresh,
            (G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)).Reachable w₀ w} ≤
      1 / (Fintype.card V : ℝ) := by
  classical
  let nR : ℝ := (Fintype.card V : ℝ)
  let R₀ : ℕ := ⌊2 * Real.log (Real.log nR)⌋₊
  let k₀ : ℕ := ⌈(Real.log nR) ^ C⌉₊
  let Δ_conf : ℕ := (2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1))
  let W : Finset V := largeComponentVertices G ω₁ thresh
  have hn_pos : 0 < nR := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log nR := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hk₀_pos : 1 ≤ k₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hW_large : ∀ w ∈ W, k₀ ≤ bondClusterCard G ω₁ w := by
    intro w hw
    have hw_th : thresh ≤ (bondClusterCard G ω₁ w : ℝ) :=
      (mem_largeComponentVertices G ω₁ thresh w).mp hw
    have hgt : (Real.log nR) ^ C < (bondClusterCard G ω₁ w : ℝ) := by
      by_contra hle; push Not at hle
      exact hgap w ⟨hw_th, hle⟩
    exact Nat.ceil_le.mpr hgt.le
  have hcluster_sub_W : ∀ w ∈ W, bondClusterFinset G ω₁ w ⊆ W := by
    intro w hw u hu
    rw [mem_largeComponentVertices] at hw ⊢
    have hreach : (G.bondOpenGraph ω₁).Reachable w u :=
      (mem_bondClusterFinset G ω₁ w u).mp hu
    rwa [bondClusterCard_eq_of_reachable hreach]
  let 𝒞 : Finset (Finset V) := W.image (bondClusterFinset G ω₁)
  have h𝒞_disj : (𝒞 : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((bondClusterFinset_eq_of_mem hu₁).symm.trans (bondClusterFinset_eq_of_mem hu₂))
  have h𝒞_card_ge : ∀ C ∈ 𝒞, k₀ ≤ C.card := by
    intro C hC
    obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hC
    exact hW_large w hwW
  have h𝒞_card_le : 𝒞.card ≤ Fintype.card V / k₀ := by
    have hsub : 𝒞.biUnion id ⊆ W := by
      intro u hu
      obtain ⟨C, hC, huC⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hC
      exact hcluster_sub_W w hwW huC
    have hsum : 𝒞.card * k₀ ≤ Fintype.card V := by
      calc 𝒞.card * k₀ = ∑ _C ∈ 𝒞, k₀ := by simp
        _ ≤ ∑ C ∈ 𝒞, C.card := Finset.sum_le_sum h𝒞_card_ge
        _ = (𝒞.biUnion id).card := (Finset.card_biUnion h𝒞_disj).symm
        _ ≤ W.card := Finset.card_le_card hsub
        _ ≤ Fintype.card V := Finset.card_le_univ W
    exact Nat.le_div_iff_mul_le hk₀_pos |>.mpr hsum
  let parts : Finset (Finset (Finset V)) :=
    𝒞.powerset.filter fun 𝒮 ↦
      1 ≤ 𝒮.card ∧ (𝒮.biUnion id).card ≤ (W \ 𝒮.biUnion id).card
  let BadCut : Finset (Finset V) → Set (G.edgeSet → Bool) := fun 𝒮 ↦
    {ω₂ | ∀ a ∈ 𝒮.biUnion id, ∀ y ∈ W \ 𝒮.biUnion id,
      ¬ (G.bondOpenGraph ω₂).Reachable a y}
  have hbad_sub :
      {ω₂ : G.edgeSet → Bool | ¬ ∃ w₀ ∈ W, ∀ w ∈ W,
        (G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)).Reachable w₀ w} ⊆
        ⋃ 𝒮 ∈ parts, BadCut 𝒮 := by
    intro ω₂ hω₂
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω₂ ⊢
    have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hV_ne
    obtain ⟨w_any, hw_any, _⟩ := hspread v₀
    have hW_ne : W.Nonempty := ⟨w_any, hw_any⟩
    let ω₁₂ : G.edgeSet → Bool := fun e ↦ ω₁ e || ω₂ e
    let K : V → Finset V := fun w ↦ W.filter fun u ↦ (G.bondOpenGraph ω₁₂).Reachable w u
    obtain ⟨w₀, hw₀W, hw₀_min⟩ := Finset.exists_min_image W (fun w ↦ (K w).card) hW_ne
    let A : Finset V := K w₀
    let B : Finset V := W \ A
    have hAW : A ⊆ W := Finset.filter_subset _ _
    have hB_ne : B.Nonempty := by
      by_contra hB_emp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hB_emp
      exact hω₂ ⟨w₀, hw₀W, fun u hu ↦ (Finset.mem_filter.mp (hB_emp hu)).2⟩
    obtain ⟨u₀, hu₀B⟩ := hB_ne
    obtain ⟨hu₀W, hu₀_not_A⟩ := Finset.mem_sdiff.mp hu₀B
    have hu₀_not_reach : ¬ (G.bondOpenGraph ω₁₂).Reachable w₀ u₀ :=
      fun hr ↦ hu₀_not_A (Finset.mem_filter.mpr ⟨hu₀W, hr⟩)
    have hKu₀_sub_B : K u₀ ⊆ B := by
      intro z hz
      obtain ⟨hzW, hzu₀⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_sdiff.mpr ⟨hzW, fun hzA ↦ ?_⟩
      exact hu₀_not_reach ((Finset.mem_filter.mp hzA).2.trans hzu₀.symm)
    have hAB_le : A.card ≤ B.card :=
      (hw₀_min u₀ hu₀W).trans (Finset.card_le_card hKu₀_sub_B)
    have hA_closed : ∀ u ∈ A, bondClusterFinset G ω₁ u ⊆ A := by
      intro u hu z hz
      obtain ⟨huW, hw₀u⟩ := Finset.mem_filter.mp hu
      have huz₁ : (G.bondOpenGraph ω₁).Reachable u z := (mem_bondClusterFinset G ω₁ u z).mp hz
      have huz₁₂ : (G.bondOpenGraph ω₁₂).Reachable u z :=
        huz₁.mono (G.bondOpenGraph_mono fun e ↦ by cases h1 : ω₁ e <;> simp [ω₁₂, h1])
      exact Finset.mem_filter.mpr ⟨hcluster_sub_W u huW hz, hw₀u.trans huz₁₂⟩
    let 𝒮 : Finset (Finset V) := 𝒞.filter fun C ↦ C ⊆ A
    have h𝒮_eq : 𝒮.biUnion id = A := by
      ext u
      simp only [Finset.mem_biUnion, id_eq, 𝒮, Finset.mem_filter]
      refine ⟨fun ⟨C, ⟨_, hCA⟩, huC⟩ ↦ hCA huC, fun huA ↦ ?_⟩
      refine ⟨bondClusterFinset G ω₁ u, ⟨Finset.mem_image.mpr ⟨u, hAW huA, rfl⟩, hA_closed u huA⟩,
        self_mem_bondClusterFinset G ω₁ u⟩
    have h𝒮_pos : 1 ≤ 𝒮.card := by
      rw [Finset.one_le_card]
      refine ⟨bondClusterFinset G ω₁ w₀, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨w₀, hw₀W, rfl⟩,
          hA_closed w₀ (Finset.mem_filter.mpr ⟨hw₀W, Reachable.refl w₀⟩)⟩⟩
    refine ⟨𝒮, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), h𝒮_pos, by simpa [h𝒮_eq] using hAB_le⟩,
      ?_⟩
    intro a ha y hy hreach₂
    rw [h𝒮_eq] at ha hy
    obtain ⟨_, hw₀a⟩ := Finset.mem_filter.mp ha
    obtain ⟨hyW, hy_not_A⟩ := Finset.mem_sdiff.mp hy
    have hreach₁₂ : (G.bondOpenGraph ω₁₂).Reachable a y :=
      hreach₂.mono (G.bondOpenGraph_mono fun e ↦ by cases h2 : ω₂ e <;> simp [ω₁₂, h2])
    exact hy_not_A (Finset.mem_filter.mpr ⟨hyW, hw₀a.trans hreach₁₂⟩)
  let M : ℝ := (k₀ : ℝ) * b * (p₂ : ℝ) ^ (2 * R₀ + 1) / ((Δ_conf : ℝ) + 1)
  have hterm : ∀ 𝒮 ∈ parts,
      (G.bondMeasure p₂).real (BadCut 𝒮) ≤ Real.exp (-(𝒮.card : ℝ) * M) := by
    intro 𝒮 h𝒮
    obtain ⟨h𝒮_pow, _, hAB_card⟩ := Finset.mem_filter.mp h𝒮
    have h𝒮_sub : 𝒮 ⊆ 𝒞 := Finset.mem_powerset.mp h𝒮_pow
    let A : Finset V := 𝒮.biUnion id
    let B : Finset V := W \ A
    have hAW : A ⊆ W := by
      intro u hu
      obtain ⟨C, hC, huC⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp (h𝒮_sub hC)
      exact hcluster_sub_W w hwW huC
    have hA_card : 𝒮.card * k₀ ≤ A.card := by
      have hdisj_𝒮 : (𝒮 : Set (Finset V)).PairwiseDisjoint id :=
        h𝒞_disj.subset (Finset.coe_subset.mpr h𝒮_sub)
      calc 𝒮.card * k₀ = ∑ _C ∈ 𝒮, k₀ := by simp
        _ ≤ ∑ C ∈ 𝒮, C.card := Finset.sum_le_sum fun C hC ↦ h𝒞_card_ge C (h𝒮_sub hC)
        _ = A.card := (Finset.card_biUnion hdisj_𝒮).symm
    obtain ⟨I, F, hF_disj, hI_ge, hF_len, hF_conn⟩ :=
      exists_edgeDisjoint_paths_between_wellSpread_partition G (fun v ↦ (hreg v).le) hb hexp R₀
        (Finset.union_sdiff_of_subset hAW) Finset.disjoint_sdiff hspread
    have hBad_sub_I : BadCut 𝒮 ⊆
        {ω₂ : G.edgeSet → Bool | ∀ i ∈ I, ¬ ∀ e ∈ F i, ω₂ e = true} := by
      intro ω₂ hω₂ i hi hopen
      obtain ⟨a, ha, y, hy, hreach⟩ := hF_conn i hi ω₂ hopen
      exact hω₂ a ha y hy hreach
    have hprob_I : (G.bondMeasure p₂).real (BadCut 𝒮) ≤
        (1 - (p₂ : ℝ) ^ (2 * R₀ + 1)) ^ I.card := by
      calc (G.bondMeasure p₂).real (BadCut 𝒮)
          ≤ (G.bondMeasure p₂).real {ω₂ | ∀ i ∈ I, ¬ ∀ e ∈ F i, ω₂ e = true} :=
            measureReal_mono hBad_sub_I (measure_ne_top _ _)
        _ = ∏ i ∈ I, (1 - (p₂ : ℝ) ^ (F i).card) := by
            rw [G.bondMeasure_def]
            exact bernoulliHomMeasure_real_forall_not_all_true p₂ I F hF_disj
        _ ≤ ∏ _i ∈ I, (1 - (p₂ : ℝ) ^ (2 * R₀ + 1)) :=
            prod_one_sub_pow_le p₂ I (fun i ↦ (F i).card) (2 * R₀ + 1) hF_len
        _ = (1 - (p₂ : ℝ) ^ (2 * R₀ + 1)) ^ I.card := by simp
    have hexp_I : (1 - (p₂ : ℝ) ^ (2 * R₀ + 1)) ^ I.card ≤
        Real.exp (-(I.card : ℝ) * (p₂ : ℝ) ^ (2 * R₀ + 1)) := by
      have h1 : 1 - (p₂ : ℝ) ^ (2 * R₀ + 1) ≤ Real.exp (-((p₂ : ℝ) ^ (2 * R₀ + 1))) := by
        linarith [Real.add_one_le_exp (-((p₂ : ℝ) ^ (2 * R₀ + 1)))]
      calc (1 - (p₂ : ℝ) ^ (2 * R₀ + 1)) ^ I.card
          ≤ (Real.exp (-((p₂ : ℝ) ^ (2 * R₀ + 1)))) ^ I.card :=
            pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ p₂.2.1 p₂.2.2)) h1 I.card
        _ = Real.exp (-(I.card : ℝ) * (p₂ : ℝ) ^ (2 * R₀ + 1)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    have hI_lower : (𝒮.card : ℝ) * M ≤ (I.card : ℝ) * (p₂ : ℝ) ^ (2 * R₀ + 1) := by
      have hmin_eq : min (A.card : ℝ) (B.card : ℝ) = (A.card : ℝ) :=
        min_eq_left (Nat.cast_le.mpr hAB_card)
      have hI_geR : b * (A.card : ℝ) / ((Δ_conf : ℝ) + 1) ≤ (I.card : ℝ) := by
        have h := Nat.ceil_le.mp hI_ge
        rwa [hmin_eq] at h
      have hA_cardR : (𝒮.card : ℝ) * (k₀ : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_card
      have hden_pos : (0 : ℝ) < (Δ_conf : ℝ) + 1 := by positivity
      have hp₂_pow_nonneg : 0 ≤ (p₂ : ℝ) ^ (2 * R₀ + 1) := pow_nonneg p₂.2.1 _
      calc (𝒮.card : ℝ) * M
          = ((𝒮.card : ℝ) * (k₀ : ℝ)) * b / ((Δ_conf : ℝ) + 1) * (p₂ : ℝ) ^ (2 * R₀ + 1) := by
            dsimp only [M]; ring
        _ ≤ (A.card : ℝ) * b / ((Δ_conf : ℝ) + 1) * (p₂ : ℝ) ^ (2 * R₀ + 1) := by gcongr
        _ = (b * (A.card : ℝ) / ((Δ_conf : ℝ) + 1)) * (p₂ : ℝ) ^ (2 * R₀ + 1) := by ring
        _ ≤ (I.card : ℝ) * (p₂ : ℝ) ^ (2 * R₀ + 1) := by gcongr
    exact hprob_I.trans (hexp_I.trans (Real.exp_le_exp.mpr (by linarith)))
  let mHi : ℕ := Fintype.card V / k₀
  have hparts_part : parts ⊆ (Finset.Icc 1 mHi).biUnion fun j ↦ 𝒞.powersetCard j := by
    intro 𝒮 h𝒮
    obtain ⟨h𝒮_pow, h𝒮_pos, _⟩ := Finset.mem_filter.mp h𝒮
    have h𝒮_sub : 𝒮 ⊆ 𝒞 := Finset.mem_powerset.mp h𝒮_pow
    have h𝒮_le : 𝒮.card ≤ mHi := (Finset.card_le_card h𝒮_sub).trans h𝒞_card_le
    exact Finset.mem_biUnion.mpr ⟨𝒮.card, Finset.mem_Icc.mpr ⟨h𝒮_pos, h𝒮_le⟩,
      Finset.mem_powersetCard.mpr ⟨h𝒮_sub, rfl⟩⟩
  have hlevel : ∀ j ∈ Finset.Icc 1 mHi,
      ∑ 𝒮 ∈ 𝒞.powersetCard j, Real.exp (-(𝒮.card : ℝ) * M) ≤
        Real.exp (-2 * Real.log nR) := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hcard_choose : ((𝒞.powersetCard j).card : ℝ) ≤ Real.exp ((j : ℝ) * Real.log nR) := by
      have h1 : (𝒞.powersetCard j).card ≤ (Fintype.card V) ^ j := by
        rw [Finset.card_powersetCard]
        exact (Nat.choose_le_choose j (h𝒞_card_le.trans (Nat.div_le_self _ _))).trans
          (choose_le_pow (Fintype.card V) j)
      have h2 : ((Fintype.card V : ℝ)) ^ j ≤ Real.exp ((j : ℝ) * Real.log nR) := by
        rw [← Real.rpow_natCast nR j, Real.rpow_def_of_pos hn_pos, mul_comm]
      exact ((Nat.cast_le.mpr h1).trans_eq (Nat.cast_pow _ _)).trans h2
    calc ∑ 𝒮 ∈ 𝒞.powersetCard j, Real.exp (-(𝒮.card : ℝ) * M)
        = ∑ _𝒮 ∈ 𝒞.powersetCard j, Real.exp (-(j : ℝ) * M) := by
          refine Finset.sum_congr rfl fun 𝒮 h𝒮 ↦ ?_
          rw [(Finset.mem_powersetCard.mp h𝒮).2]
      _ = ((𝒞.powersetCard j).card : ℝ) * Real.exp (-(j : ℝ) * M) := by simp [nsmul_eq_mul]
      _ ≤ Real.exp ((j : ℝ) * Real.log nR) * Real.exp (-(j : ℝ) * M) := by gcongr
      _ = Real.exp ((j : ℝ) * (Real.log nR - M)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * Real.log nR) := by
          refine Real.exp_le_exp.mpr ?_
          have hsub_le : Real.log nR - M ≤ -2 * Real.log nR := by
            linarith [show 3 * Real.log nR ≤ M from hcrit]
          have hmul : (j : ℝ) * (Real.log nR - M) ≤ 1 * (-2 * Real.log nR) := by
            nlinarith [show 0 ≤ (j : ℝ) - 1 by linarith]
          linarith
  have hmHi_le : (mHi : ℝ) ≤ nR := by
    dsimp only [mHi, nR]
    exact_mod_cast Nat.div_le_self (Fintype.card V) k₀
  have hsum_biUnion :
      ∑ 𝒮 ∈ (Finset.Icc 1 mHi).biUnion (fun j ↦ 𝒞.powersetCard j),
          Real.exp (-(𝒮.card : ℝ) * M) ≤
        ∑ j ∈ Finset.Icc 1 mHi, ∑ 𝒮 ∈ 𝒞.powersetCard j, Real.exp (-(𝒮.card : ℝ) * M) := by
    induction Finset.Icc 1 mHi using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj, ← Finset.sdiff_union_self_eq_union,
        Finset.sum_union Finset.sdiff_disjoint]
      exact add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ Real.exp_nonneg _) ih
  have hexp_neg2 : nR * Real.exp (-2 * Real.log nR) = 1 / nR := by
    have hrpow : Real.exp (-2 * Real.log nR) = nR ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    rw [hrpow, Real.rpow_neg hn_pos.le, Real.rpow_two]
    field_simp [hn_pos.ne']
  calc (G.bondMeasure p₂).real
        {ω₂ | ¬ ∃ w₀ ∈ W, ∀ w ∈ W, (G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)).Reachable w₀ w}
      ≤ (G.bondMeasure p₂).real (⋃ 𝒮 ∈ parts, BadCut 𝒮) :=
        measureReal_mono hbad_sub (measure_ne_top _ _)
    _ ≤ ∑ 𝒮 ∈ parts, (G.bondMeasure p₂).real (BadCut 𝒮) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ 𝒮 ∈ parts, Real.exp (-(𝒮.card : ℝ) * M) := Finset.sum_le_sum hterm
    _ ≤ ∑ 𝒮 ∈ (Finset.Icc 1 mHi).biUnion (fun j ↦ 𝒞.powersetCard j),
          Real.exp (-(𝒮.card : ℝ) * M) :=
        Finset.sum_le_sum_of_subset_of_nonneg hparts_part fun _ _ _ ↦ Real.exp_nonneg _
    _ ≤ ∑ j ∈ Finset.Icc 1 mHi, ∑ 𝒮 ∈ 𝒞.powersetCard j, Real.exp (-(𝒮.card : ℝ) * M) :=
        hsum_biUnion
    _ ≤ ∑ _j ∈ Finset.Icc 1 mHi, Real.exp (-2 * Real.log nR) := Finset.sum_le_sum hlevel
    _ = ((Finset.Icc 1 mHi).card : ℝ) * Real.exp (-2 * Real.log nR) := by simp [nsmul_eq_mul]
    _ ≤ nR * Real.exp (-2 * Real.log nR) := by
        have hcard_icc : ((Finset.Icc 1 mHi).card : ℝ) ≤ nR := by
          rw [Nat.card_Icc]; exact (Nat.cast_le.mpr (by omega)).trans hmHi_le
        gcongr
    _ = 1 / nR := hexp_neg2

end SprinklingFixedBase

/-! ### 3. High-Probability Merger of Large Components -/

section LargeComponentsMerge

private lemma two_mul_add_one_le_pow {d : ℕ} (hd : 3 ≤ d) (r : ℕ) :
    2 * r + 1 ≤ (d + 1) ^ (2 * r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h4 : 4 ≤ d + 1 := by omega
    have hpow : (d + 1) ^ (2 * (r + 1) + 1) = (d + 1) ^ (2 * r + 1) * (d + 1) ^ 2 := by
      rw [← pow_add]
      congr 1
    have hsq : 16 ≤ (d + 1) ^ 2 := by nlinarith
    rw [hpow]
    nlinarith

private lemma delta_conf_add_one_le_pow {d : ℕ} (hd : 3 ≤ d) (R₀ : ℕ) :
    (((2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) : ℕ) : ℝ) + 1 ≤
      ((d : ℝ) + 1) ^ (4 * R₀ + 4) := by
  have h1 : (2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) + 1 ≤ (d + 1) ^ (4 * R₀ + 4) := by
    have h2r := two_mul_add_one_le_pow hd R₀
    have hd1 : d ≤ d + 1 := Nat.le_succ d
    have hmul : (2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) ≤
        (d + 1) ^ (2 * R₀ + 1) * ((d + 1) * (d + 1) ^ (2 * R₀ + 1)) :=
      Nat.mul_le_mul h2r (Nat.mul_le_mul_right _ hd1)
    have hpow_eq : (d + 1) ^ (2 * R₀ + 1) * ((d + 1) * (d + 1) ^ (2 * R₀ + 1)) =
        (d + 1) ^ (4 * R₀ + 3) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have hpow_succ : (d + 1) ^ (4 * R₀ + 3) + 1 ≤ (d + 1) ^ (4 * R₀ + 4) := by
      have hpos : 1 ≤ (d + 1) ^ (4 * R₀ + 3) := Nat.one_le_pow _ _ (by omega)
      have hge4 : 4 ≤ d + 1 := by omega
      have hstep : (d + 1) ^ (4 * R₀ + 4) = (d + 1) ^ (4 * R₀ + 3) * (d + 1) := pow_succ _ _
      nlinarith
    omega
  exact_mod_cast h1

private lemma crit_bound_of_log_ge {d : ℕ} (hd : 3 ≤ d) (p₂ : unitInterval) (hp₂_pos : 0 < (p₂ : ℝ))
    {b C nR : ℝ} (hb : 0 < b) (hlog1 : 1 ≤ Real.log nR) (hll1 : 1 ≤ Real.log (Real.log nR))
    (hCK : 3 ≤ C - 17 * (-Real.log (min (p₂ : ℝ) (1 / ((d : ℝ) + 1)))))
    (hcrit_sq : 3 ≤ b * (Real.log nR) ^ 2) :
    3 * Real.log nR ≤
      (⌈(Real.log nR) ^ C⌉₊ : ℝ) * b * (p₂ : ℝ) ^ (2 * ⌊2 * Real.log (Real.log nR)⌋₊ + 1) /
        ((((2 * ⌊2 * Real.log (Real.log nR)⌋₊ + 1) *
            (d * (d + 1) ^ (2 * ⌊2 * Real.log (Real.log nR)⌋₊ + 1)) : ℕ) : ℝ) + 1) := by
  let q_min : ℝ := min (p₂ : ℝ) (1 / ((d : ℝ) + 1))
  let K₀ : ℝ := 17 * (-Real.log q_min)
  let R₀ : ℕ := ⌊2 * Real.log (Real.log nR)⌋₊
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hq_pos : 0 < q_min := lt_min hp₂_pos (one_div_pos.mpr hd_pos)
  have hq_le1 : q_min ≤ 1 := (min_le_left _ _).trans p₂.2.2
  have hlog_q_nonpos : Real.log q_min ≤ 0 := Real.log_nonpos hq_pos.le hq_le1
  have hlog_pos : 0 < Real.log nR := by linarith
  have hR₀_le : (R₀ : ℝ) ≤ 2 * Real.log (Real.log nR) := Nat.floor_le (by linarith)
  have h6R : (6 * R₀ + 5 : ℝ) ≤ 17 * Real.log (Real.log nR) := by linarith
  have hden_le : (((2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) : ℕ) : ℝ) + 1 ≤
      ((d : ℝ) + 1) ^ (4 * R₀ + 4) := delta_conf_add_one_le_pow hd R₀
  have hden_pos : (0 : ℝ) <
      (((2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) : ℕ) : ℝ) + 1 := by positivity
  have hq_inv : (d : ℝ) + 1 ≤ q_min⁻¹ := by
    rw [le_inv_comm₀ hd_pos hq_pos, inv_eq_one_div]
    exact min_le_right _ _
  have hratio1 : q_min ^ (2 * R₀ + 1) / ((d : ℝ) + 1) ^ (4 * R₀ + 4) ≤
      (p₂ : ℝ) ^ (2 * R₀ + 1) /
        ((((2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) : ℕ) : ℝ) + 1) :=
    div_le_div₀ (pow_nonneg p₂.2.1 _)
      (pow_le_pow_left₀ hq_pos.le (min_le_left _ _) _) hden_pos hden_le
  have hratio2 : q_min ^ (6 * R₀ + 5) ≤
      q_min ^ (2 * R₀ + 1) / ((d : ℝ) + 1) ^ (4 * R₀ + 4) := by
    have hpow_d : ((d : ℝ) + 1) ^ (4 * R₀ + 4) ≤ (q_min⁻¹) ^ (4 * R₀ + 4) :=
      pow_le_pow_left₀ hd_pos.le hq_inv _
    calc q_min ^ (6 * R₀ + 5)
        = q_min ^ (2 * R₀ + 1) * q_min ^ (4 * R₀ + 4) := by rw [← pow_add]; congr 1; omega
      _ = q_min ^ (2 * R₀ + 1) / (q_min⁻¹) ^ (4 * R₀ + 4) := by rw [inv_pow, div_inv_eq_mul]
      _ ≤ q_min ^ (2 * R₀ + 1) / ((d : ℝ) + 1) ^ (4 * R₀ + 4) :=
          div_le_div_of_nonneg_left (pow_nonneg hq_pos.le _) (pow_pos hd_pos _) hpow_d
  have hq_rpow : (Real.log nR) ^ (-K₀) ≤ q_min ^ (6 * R₀ + 5) := by
    rw [← Real.rpow_natCast q_min (6 * R₀ + 5), Real.rpow_def_of_pos hq_pos,
      Real.rpow_def_of_pos hlog_pos]
    refine Real.exp_le_exp.mpr ?_
    have hexp_le : -K₀ * Real.log (Real.log nR) ≤ Real.log q_min * ((6 * R₀ + 5 : ℕ) : ℝ) := by
      have hcast : ((6 * R₀ + 5 : ℕ) : ℝ) = 6 * (R₀ : ℝ) + 5 := by push_cast; ring
      rw [hcast]
      dsimp only [K₀]
      nlinarith [show 0 ≤ -Real.log q_min by linarith]
    linarith
  have hk_rpow : (Real.log nR) ^ C ≤ (⌈(Real.log nR) ^ C⌉₊ : ℝ) := Nat.le_ceil _
  have hprod_rpow :
      (Real.log nR) ^ (C - K₀) ≤ (⌈(Real.log nR) ^ C⌉₊ : ℝ) * q_min ^ (6 * R₀ + 5) := by
    rw [sub_eq_add_neg, Real.rpow_add hlog_pos]
    exact mul_le_mul hk_rpow hq_rpow (Real.rpow_nonneg hlog_pos.le _) (Nat.cast_nonneg _)
  have hcube : (Real.log nR) ^ 3 ≤ (Real.log nR) ^ (C - K₀) := by
    rw [← Real.rpow_natCast (Real.log nR) 3]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hCK
  have hstep1 : 3 * Real.log nR ≤ b * (Real.log nR) ^ 3 := by
    have h3 : 3 * Real.log nR ≤ (b * (Real.log nR) ^ 2) * Real.log nR :=
      mul_le_mul_of_nonneg_right hcrit_sq hlog_pos.le
    linarith [show (b * (Real.log nR) ^ 2) * Real.log nR = b * (Real.log nR) ^ 3 by ring]
  calc 3 * Real.log nR ≤ b * (Real.log nR) ^ 3 := hstep1
    _ ≤ b * ((⌈(Real.log nR) ^ C⌉₊ : ℝ) * q_min ^ (6 * R₀ + 5)) :=
        mul_le_mul_of_nonneg_left (hcube.trans hprod_rpow) hb.le
    _ ≤ b * ((⌈(Real.log nR) ^ C⌉₊ : ℝ) *
          ((p₂ : ℝ) ^ (2 * R₀ + 1) /
            ((((2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) : ℕ) : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hratio2.trans hratio1) (Nat.cast_nonneg _)) hb.le
    _ = (⌈(Real.log nR) ^ C⌉₊ : ℝ) * b * (p₂ : ℝ) ^ (2 * R₀ + 1) /
          ((((2 * R₀ + 1) * (d * (d + 1) ^ (2 * R₀ + 1)) : ℕ) : ℝ) + 1) := by ring

private lemma prod_measureReal_le_add_of_section_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (Bad : Set (α × β)) (hBad : MeasurableSet Bad)
    (Bad₁ : Set α) (hBad₁ : MeasurableSet Bad₁) {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hsec : ∀ x ∉ Bad₁, ν.real {y | (x, y) ∈ Bad} ≤ δ₂) :
    (μ.prod ν).real Bad ≤ μ.real Bad₁ + δ₂ := by
  let S₁ : Set (α × β) := Bad₁ ×ˢ Set.univ
  let S₂ : Set (α × β) := Bad \ S₁
  have hS₁ : MeasurableSet S₁ := hBad₁.prod MeasurableSet.univ
  have hS₂ : MeasurableSet S₂ := hBad.diff hS₁
  have hsub : Bad ⊆ S₁ ∪ S₂ := fun z hz ↦ by
    by_cases hz₁ : z ∈ S₁
    · exact Or.inl hz₁
    · exact Or.inr ⟨hz, hz₁⟩
  have hm₁ : (μ.prod ν).real S₁ = μ.real Bad₁ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
  have hm₂ : (μ.prod ν).real S₂ ≤ δ₂ := by
    rw [measureReal_def, Measure.prod_apply hS₂]
    have hlint : ∫⁻ x, ν (Prod.mk x ⁻¹' S₂) ∂μ ≤ ∫⁻ _x, ENNReal.ofReal δ₂ ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ Bad₁
      · have hemp : Prod.mk x ⁻¹' S₂ = ∅ := by
          ext y; simp [S₂, S₁, hx]
        rw [hemp, measure_empty]
        exact bot_le
      · have hsub_sec : Prod.mk x ⁻¹' S₂ ⊆ {y | (x, y) ∈ Bad} := fun _ hy ↦ hy.1
        calc ν (Prod.mk x ⁻¹' S₂) ≤ ν {y | (x, y) ∈ Bad} := measure_mono hsub_sec
          _ = ENNReal.ofReal (ν.real {y | (x, y) ∈ Bad}) :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal δ₂ := ENNReal.ofReal_le_ofReal (hsec x hx)
    have hconst : ∫⁻ _x, ENNReal.ofReal δ₂ ∂μ = ENNReal.ofReal δ₂ := by
      rw [lintegral_const, measure_univ, mul_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlint.trans hconst.le)).trans_eq
      (ENNReal.toReal_ofReal hδ₂)
  calc (μ.prod ν).real Bad ≤ (μ.prod ν).real (S₁ ∪ S₂) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (μ.prod ν).real S₁ + (μ.prod ν).real S₂ := measureReal_union_le S₁ S₂
    _ ≤ μ.real Bad₁ + δ₂ := add_le_add hm₁.le hm₂

private theorem large_components_merge_aux.{u} {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ}
    (p₁ p₂ : unitInterval) (hp₂_pos : 0 < (p₂ : ℝ)) {b c : ℝ} (hb : 0 < b) :
    ∃ C₀ : ℝ, 3 < C₀ ∧ ∀ {C ε : ℝ}, C₀ ≤ C → 0 < ε →
      (∃ N₁ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        N₁ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
        (G.bondMeasure p₁).real
            {ω | ∃ v : V,
              5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2 ≤
                  (bondClusterCard G ω v : ℝ) ∧
                (bondClusterCard G ω v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C} ≤
          ε / 3) →
      (∃ N₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        N₂ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
        1 - ε / 3 ≤ (G.bondMeasure p₁).real
          {ω | ∀ v : V, ∃ w ∈ largeComponentVertices G ω
              (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
            G.edist v w ≤ ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊}) →
      ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        N₀ ≤ Fintype.card V → G.IsRegularOfDegree d →
        HasGlobalEdgeExpansion G b → HasLocalEdgeSparsity G c C →
        1 - ε ≤ ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real
          {z | ∃ w₀ ∈ largeComponentVertices G z.1
              (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
            ∀ w ∈ largeComponentVertices G z.1
                (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
              (G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)).Reachable w₀ w} := by
  let q_min : ℝ := min (p₂ : ℝ) (1 / ((d : ℝ) + 1))
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hq_pos : 0 < q_min := lt_min hp₂_pos (one_div_pos.mpr hd_pos)
  have hq_le1 : q_min ≤ 1 := (min_le_left _ _).trans p₂.2.2
  have hlog_q_nonpos : Real.log q_min ≤ 0 := Real.log_nonpos hq_pos.le hq_le1
  let K₀ : ℝ := 17 * (-Real.log q_min)
  have hK₀_nonneg : 0 ≤ K₀ := by dsimp only [K₀]; linarith
  refine ⟨max 4 (K₀ + 3), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro C ε hC_ge hε ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
  have hC_gt3 : 3 < C := lt_of_lt_of_le (by norm_num) ((le_max_left 4 _).trans hC_ge)
  have hCK : 3 ≤ C - K₀ := by linarith [(le_max_right 4 (K₀ + 3)).trans hC_ge]
  have hε3 : 0 < ε / 3 := by linarith
  have hlim_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim_loglog :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlim_log
  have hev_ll : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (Real.log (n : ℝ)) :=
    Filter.tendsto_atTop.mp hlim_loglog 1
  have hev_log1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    Filter.tendsto_atTop.mp hlim_log 1
  have hev_crit : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ b * (Real.log (n : ℝ)) ^ 2 := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ b * (Real.log (n : ℝ)) ^ 2)
        Filter.atTop Filter.atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlim_log).const_mul_atTop hb
    exact Filter.tendsto_atTop.mp hlim 3
  have hev_inv : ∀ᶠ n : ℕ in Filter.atTop, 1 / (n : ℝ) ≤ ε / 3 := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    exact hlim.eventually (Iic_mem_nhds hε3)
  have hev_all := (Filter.eventually_ge_atTop (max N₁ (max N₂ 16))).and
    (hev_ll.and (hev_log1.and (hev_crit.and hev_inv)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N₀, fun {V} _ G _ hn hreg hexp hsp ↦ ?_⟩
  classical
  obtain ⟨hn_max, hll1, hlog1, hcrit_sq, hinv_eps⟩ := hN₀ (Fintype.card V) hn
  have hn1 : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hn_max
  have hn2 : N₂ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hn_max)
  have hn16 : 16 ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_right _ _).trans hn_max)
  have hpow1 : 1 ≤ (Real.log (Fintype.card V : ℝ)) ^ C :=
    Real.one_le_rpow hlog1 (by linarith)
  have hcrit := crit_bound_of_log_ge hd p₂ hp₂_pos hb hlog1 hll1 hCK hcrit_sq
  have hBadGap_le : (G.bondMeasure p₁).real
      {ω₁ | ∃ v : V,
        5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2 ≤
          (bondClusterCard G ω₁ v : ℝ) ∧
        (bondClusterCard G ω₁ v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C} ≤ ε / 3 :=
    hN₁ G hn1 hreg hsp
  have hGoodSpread_ge : 1 - ε / 3 ≤ (G.bondMeasure p₁).real
      {ω₁ | ∀ v : V, ∃ w ∈ largeComponentVertices G ω₁
          (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
        G.edist v w ≤ ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊} :=
    hN₂ G hn2 hreg hsp
  obtain ⟨BadGap, hBadGap_eq⟩ : ∃ S : Set (G.edgeSet → Bool), S =
      {ω₁ | ∃ v : V,
        5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2 ≤
          (bondClusterCard G ω₁ v : ℝ) ∧
        (bondClusterCard G ω₁ v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C} := ⟨_, rfl⟩
  obtain ⟨GoodSpread, hGoodSpread_eq⟩ : ∃ S : Set (G.edgeSet → Bool), S =
      {ω₁ | ∀ v : V, ∃ w ∈ largeComponentVertices G ω₁
          (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
        G.edist v w ≤ ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊} := ⟨_, rfl⟩
  obtain ⟨Good, hGood_eq⟩ : ∃ S : Set ((G.edgeSet → Bool) × (G.edgeSet → Bool)), S =
      {z | ∃ w₀ ∈ largeComponentVertices G z.1
          (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
        ∀ w ∈ largeComponentVertices G z.1
            (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
          (G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)).Reachable w₀ w} := ⟨_, rfl⟩
  rw [← hBadGap_eq] at hBadGap_le
  rw [← hGoodSpread_eq] at hGoodSpread_ge
  rw [← hGood_eq]
  have hmeas_pi : ∀ S : Set (G.edgeSet → Bool), MeasurableSet S := fun S ↦ by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hSpreadCompl_le : (G.bondMeasure p₁).real GoodSpreadᶜ ≤ ε / 3 := by
    have h1 : (G.bondMeasure p₁).real Set.univ = 1 := probReal_univ
    have h2 := measureReal_union_add_inter (μ := G.bondMeasure p₁) (s := GoodSpread)
      (hmeas_pi GoodSpreadᶜ) (measure_ne_top _ _) (measure_ne_top _ _)
    rw [Set.union_compl_self, h1, Set.inter_compl_self, measureReal_empty, add_zero] at h2
    linarith only [hGoodSpread_ge, h2]
  have hBad₁_le : (G.bondMeasure p₁).real (BadGap ∪ GoodSpreadᶜ) ≤ ε / 3 + ε / 3 :=
    (measureReal_union_le BadGap GoodSpreadᶜ).trans (add_le_add hBadGap_le hSpreadCompl_le)
  have hBad₁_meas : MeasurableSet (BadGap ∪ GoodSpreadᶜ) := hmeas_pi _
  have hBad_meas : MeasurableSet Goodᶜ := by
    have heq : Goodᶜ =
        ⋃ p ∈ Finset.univ.filter (· ∈ Goodᶜ), ({p.1} : Set _) ×ˢ ({p.2} : Set _) := by
      ext ⟨x, y⟩
      simp [Prod.ext_iff, eq_comm]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun p _ ↦
      (hmeas_pi {p.1}).prod (hmeas_pi {p.2})
  have hBad_le : ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Goodᶜ ≤ ε := by
    have hsec := prod_measureReal_le_add_of_section_le (G.bondMeasure p₁) (G.bondMeasure p₂)
      Goodᶜ hBad_meas (BadGap ∪ GoodSpreadᶜ) hBad₁_meas hε3.le fun ω₁ hω₁ ↦ ?_
    · linarith only [hsec, hBad₁_le]
    · rw [hBadGap_eq, hGoodSpread_eq] at hω₁
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq,
        not_exists] at hω₁
      have hsec_eq : {ω₂ | (ω₁, ω₂) ∈ Goodᶜ} =
          {ω₂ | ¬ ∃ w₀ ∈ largeComponentVertices G ω₁
              (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
            ∀ w ∈ largeComponentVertices G ω₁
                (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
              (G.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)).Reachable w₀ w} := by
        rw [hGood_eq]; rfl
      rw [hsec_eq]
      exact (sprinkling_disconnection_prob_le_of_gap_and_wellSpread G hreg hb hexp p₂ hn16
        hpow1 hω₁.1 hω₁.2 hcrit).trans hinv_eps
  have huniv : (1 : ℝ) ≤ ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Good +
      ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Goodᶜ := by
    have h1 : ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real Set.univ = 1 := probReal_univ
    rw [← h1, ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  linarith only [huniv, hBad_le]

/-- **Merger of large components after sprinkling**:
for `3 ≤ d`, `1 < lam₁ ≤ lam < d - 1`, `lam₁ / (d - 1) ≤ p₁ ≤ lam / (d - 1)`, `0 < p₂`,
`0 < b`, and `0 < c ≤ min (1 / 9) ((lam₁ - 1) / 8)`, there exists a threshold `C₀ > 3` such that
for every `C ≥ C₀` and `0 < ε`, there exists `N₀ : ℕ` such that for every `d`-regular graph `G`
on `n ≥ N₀` vertices satisfying `HasGlobalEdgeExpansion G b` and `HasLocalEdgeSparsity G c C`,
with `((G.bondMeasure p₁).prod (G.bondMeasure p₂))`-probability at least `1 - ε`, all vertices in
`largeComponentVertices G z.1 (5 * lam * log n / (lam₁ - 1)^2)` belong to a single connected
component of `G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)`. -/
theorem large_components_merge {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p₁ p₂ : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p₁ : ℝ)) (hp_hi : (p₁ : ℝ) ≤ lam / ((d : ℝ) - 1))
    (hp₂_pos : 0 < (p₂ : ℝ)) {b c : ℝ} (hb : 0 < b) (hc0 : 0 < c)
    (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8)) :
    ∃ C₀ : ℝ, 3 < C₀ ∧ ∀ {C ε : ℝ}, C₀ ≤ C → 0 < ε →
      ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        N₀ ≤ Fintype.card V → G.IsRegularOfDegree d →
        HasGlobalEdgeExpansion G b → HasLocalEdgeSparsity G c C →
        1 - ε ≤ ((G.bondMeasure p₁).prod (G.bondMeasure p₂)).real
          {z | ∃ w₀ ∈ largeComponentVertices G z.1
              (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
            ∀ w ∈ largeComponentVertices G z.1
                (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
              (G.bondOpenGraph (fun e ↦ z.1 e || z.2 e)).Reachable w₀ w} := by
  obtain ⟨C₀, hC₀_gt3, haux⟩ := large_components_merge_aux hd p₁ p₂ hp₂_pos hb
  refine ⟨C₀, hC₀_gt3, fun {C ε} hC_ge hε ↦ ?_⟩
  have hC_gt3 : 3 < C := lt_of_lt_of_le hC₀_gt3 hC_ge
  have hε3 : 0 < ε / 3 := by linarith
  exact haux hC_ge hε
    (by
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) * (Real.log n) ^ C * Real.exp (-(5 / 4 * Real.log n)) ≤ ε / 3 :=
        (tendsto_card_mul_log_rpow_mul_exp_neg C).eventually (Iic_mem_nhds hε3)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
      exact ⟨N₁, fun {V} _ G _ hn hreg hsp ↦
        (bondMeasure_exists_intermediate_cluster_le G hd hlam₁ hlam_le hlam_hi p₁ hp_lo hp_hi
          hc0 hc_le hreg hsp).trans (hN₁ (Fintype.card V) hn)⟩)
    (large_components_well_spread hd hlam₁ hlam_le hlam_hi p₁ hp_lo hp_hi
      hC_gt3 hc0 hc_le hε3)

end LargeComponentsMerge

end Papers.arxiv_2408_04599
