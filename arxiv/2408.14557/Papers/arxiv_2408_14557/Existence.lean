module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthFamilies
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthMaps
public import Papers.arxiv_2408_14557.Prop1

import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth

/-!
# Existence Results for Vertex-Girth-Regular Graphs

Section 3 of `arXiv:2408.14557v1`: generalized truncation and Proposition 2 (degree lifting by `+1`
with infinitely many orders), vertex–edge cycle double counting and Observation 2
(`egr(v, k, g, λ) → vgr(v, k, g, kλ / 2)`), cited `[JKM18]` Theorems 1–3, and Theorem 4 across
`λ = 1`, `λ = 2`, and `λ ≥ 3` (`k ≥ λ`, `g ≥ 3`, `g ∉ {4, 5}`).

## Main declarations

- **Generalized truncation & Proposition 2**: `generalizedTruncation`,
  `isVGRWith_generalizedTruncation`, `connected_generalizedTruncation`,
  `prop_generalizedTruncation`, `prop_generalizedTruncation_infinite`, `existsVGR_add_degree`,
  `existsVGR_of_le_degree`.
- **Double counting & Observation 2**: `sum_edgeCycleCount_incidenceFinset`,
  `sum_edgeCycleCount_neighborFinset`, `even_mul_of_isEdgeGirthRegular`, `obs_egr_to_vgr`.
- **Cited `[JKM18]` theorems & Theorem 4**: `thm1_jkm_egr_girth_ge_six`, `thm2_jkm_egr_boxProd`,
  `thm3_jkm_egr_pow_two`, `exists_egr_girth_three_two`, `exists_vgr_girth_three_self`,
  `thm4_existence_one`, `thm4_infinite_one`, `thm4_existence_two`, `thm4_infinite_two`,
  `thm4_existence_ge_three_girth_three`, `thm4_infinite_ge_three_girth_three`,
  `thm4_existence_ge_three`, `thm4_infinite_ge_three`,
  `eq_four_of_isVGRWith_three_three_three_connected`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

/-! ### 1. Generalized Truncation Construction and Proposition 2 -/

section GeneralizedTruncation

/-- The **generalized truncation** of `G'` by `G` along local neighborhood bijections `π`:
each vertex `w : W` of `G'` is replaced by `{w} × V`, and each edge `{w₁, w₂}` of `G'` connects
`(w₁, π w₁ ⟨w₂, h⟩)` to `(w₂, π w₂ ⟨w₁, h.symm⟩)`. -/
@[expose] def generalizedTruncation {W V : Type*} (G' : SimpleGraph W) (G : SimpleGraph V)
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) : SimpleGraph (W × V) where
  Adj p q := (p.1 = q.1 ∧ G.Adj p.2 q.2) ∨
    ∃ h : G'.Adj p.1 q.1, π p.1 ⟨q.1, h⟩ = p.2 ∧ π q.1 ⟨p.1, h.symm⟩ = q.2
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨ha, h1, h2⟩ ↦ .inr ⟨ha.symm, h2, h1⟩)⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, h2⟩ ↦ G.loopless.irrefl p.2 h2)
    (fun ⟨ha, _, _⟩ ↦ G'.loopless.irrefl p.1 ha)⟩

/-- Definitional unfolding of adjacency in `generalizedTruncation`. -/
theorem generalizedTruncation_def {W V : Type*} (G' : SimpleGraph W) (G : SimpleGraph V)
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) (p q : W × V) :
    (generalizedTruncation G' G π).Adj p q = ((p.1 = q.1 ∧ G.Adj p.2 q.2) ∨
      ∃ h : G'.Adj p.1 q.1, π p.1 ⟨q.1, h⟩ = p.2 ∧ π q.1 ⟨p.1, h.symm⟩ = q.2) := rfl

/-- Adjacency characterization for `generalizedTruncation`. -/
@[simp, grind =]
theorem generalizedTruncation_adj {W V : Type*} (G' : SimpleGraph W) (G : SimpleGraph V)
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) (p q : W × V) :
    (generalizedTruncation G' G π).Adj p q ↔ (p.1 = q.1 ∧ G.Adj p.2 q.2) ∨
      ∃ h : G'.Adj p.1 q.1, π p.1 ⟨q.1, h⟩ = p.2 ∧ π q.1 ⟨p.1, h.symm⟩ = q.2 := Iff.rfl

private def crossNeighbor {W V : Type*} (G' : SimpleGraph W)
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) (p : W × V) : W × V :=
  let u := (π p.1).symm p.2; (u.1, π u.1 ⟨p.1, u.2.symm⟩)

private lemma adj_crossNeighbor {W V : Type*} (G' : SimpleGraph W) (G : SimpleGraph V)
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) (p : W × V) :
    (generalizedTruncation G' G π).Adj p (crossNeighbor G' π p) := by
  refine .inr ⟨((π p.1).symm p.2).2, ?_, rfl⟩; simp [crossNeighbor]

private lemma fst_crossNeighbor_ne {W V : Type*} (G' : SimpleGraph W)
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) (p : W × V) :
    (crossNeighbor G' π p).1 ≠ p.1 := (((π p.1).symm p.2).2.ne).symm

private lemma eq_crossNeighbor_of_adj_of_ne {W V : Type*} {G' : SimpleGraph W} {G : SimpleGraph V}
    {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} {p q : W × V}
    (hadj : (generalizedTruncation G' G π).Adj p q) (hne : p.1 ≠ q.1) :
    q = crossNeighbor G' π p := by
  rcases hadj with ⟨h1, _⟩ | ⟨h, h1, h2⟩
  · exact (hne h1).elim
  · rcases q with ⟨w₂, x₂⟩; dsimp only at h h1 h2; rw [← h2]
    exact congrArg (fun u : {w' : W // G'.Adj p.1 w'} ↦ (u.1, π u.1 ⟨p.1, u.2.symm⟩))
      ((π p.1).symm_apply_eq.mpr h1.symm).symm

private lemma crossNeighbor_fst_ne_of_snd_ne {W V : Type*} {G' : SimpleGraph W}
    {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} {p q : W × V}
    (hfst : p.1 = q.1) (hsnd : p.2 ≠ q.2) :
    (crossNeighbor G' π p).1 ≠ (crossNeighbor G' π q).1 := by
  rcases p with ⟨w, x⟩; rcases q with ⟨w', y⟩; dsimp only at hfst hsnd; subst hfst
  exact fun h ↦ hsnd ((π w).symm.injective (Subtype.ext h))

private lemma generalizedTruncation_isRegularOfDegree {W V : Type*} (G' : SimpleGraph W)
    {G : SimpleGraph V} (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) [G.LocallyFinite]
    [(generalizedTruncation G' G π).LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (generalizedTruncation G' G π).IsRegularOfDegree (k + 1) := by
  classical
  intro ⟨w, x⟩; let emb : V ↪ W × V := ⟨(w, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hnb : (generalizedTruncation G' G π).neighborFinset (w, x) =
      insert (crossNeighbor G' π (w, x)) ((G.neighborFinset x).map emb) := by
    ext ⟨w', y⟩; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, emb]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ adj_crossNeighbor G' G π (w, x))
      (fun ⟨_, hz, heq⟩ ↦ heq ▸ .inl ⟨rfl, hz⟩)⟩
    by_cases h1 : w = w'
    · subst h1
      exact hadj.elim (fun ⟨_, h2⟩ ↦ .inr ⟨y, h2, rfl⟩)
        (fun ⟨h', _, _⟩ ↦ (G'.loopless.irrefl w h').elim)
    · exact .inl (eq_crossNeighbor_of_adj_of_ne hadj h1)
  have hnot : crossNeighbor G' π (w, x) ∉ (G.neighborFinset x).map emb := by
    simp only [Finset.mem_map, emb, not_exists, not_and]
    exact fun _ _ heq ↦ fst_crossNeighbor_ne G' π (w, x) (congrArg Prod.fst heq).symm
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnot, Finset.card_map,
    card_neighborFinset_eq_degree, hreg x, Nat.add_comm]

private def walkOfSeq {W : Type*} (G' : SimpleGraph W) :
    ∀ (n : ℕ) (f : ℕ → W), (∀ j < n, G'.Adj (f j) (f (j + 1))) → G'.Walk (f 0) (f n)
  | 0, _, _ => .nil
  | n + 1, f, h => .cons (h 0 (Nat.zero_lt_succ n))
      (walkOfSeq G' n (fun j ↦ f (j + 1)) fun j hj ↦ h (j + 1) (by omega))

private lemma walkOfSeq_props {W : Type*} (G' : SimpleGraph W) :
    ∀ (n : ℕ) (f : ℕ → W) (h : ∀ j < n, G'.Adj (f j) (f (j + 1))),
      (walkOfSeq G' n f h).length = n ∧
      (walkOfSeq G' n f h).support.tail = (List.range n).map (fun j ↦ f (j + 1)) ∧
      (walkOfSeq G' n f h).edges = (List.range n).map (fun j ↦ s(f j, f (j + 1)))
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, f, h => by
    obtain ⟨hl, hs, he⟩ := walkOfSeq_props G' n (fun j ↦ f (j + 1)) fun j hj ↦ h (j + 1) (by omega)
    refine ⟨by simp [walkOfSeq, hl], ?_, ?_⟩
    · rw [walkOfSeq, Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support, hs,
        List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    · rw [walkOfSeq, Walk.edges_cons, he, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

private lemma egirth_le_of_nonbacktracking_seq {W : Type*} (G' : SimpleGraph W) {m : ℕ}
    (hm : 0 < m) (f : ℕ → W) (hclose : f 0 = f m)
    (hadj : ∀ i < m, G'.Adj (f i) (f (i + 1))) (hnb : ∀ i, i + 2 ≤ m → f i ≠ f (i + 2)) :
    G'.egirth ≤ (m : ℕ∞) := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ i, i + d ≤ m ∧ f i = f (i + d) :=
    ⟨m, hm, 0, by omega, by simpa using hclose⟩
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ i, i + d ≤ m ∧ f i = f (i + d) := Nat.find_spec hex
  have hd_le : d ≤ m := Nat.find_min' hex ⟨hm, 0, by omega, by simpa using hclose⟩
  obtain ⟨i₀, hi₀m, hi₀eq⟩ := hd_spec.2
  have hd_ne1 : d ≠ 1 := fun h1 ↦ (hadj i₀ (by omega)).ne (by simpa [h1] using hi₀eq)
  have hd_ne2 : d ≠ 2 := fun h2 ↦ hnb i₀ (by omega) (by simpa [h2] using hi₀eq)
  let g : ℕ → W := fun j ↦ f (i₀ + j)
  have hg_adj : ∀ j < d, G'.Adj (g j) (g (j + 1)) := fun j hj ↦ by
    simpa [g, Nat.add_assoc] using hadj (i₀ + j) (by omega)
  have hg_close : g d = g 0 := by simpa [g] using hi₀eq.symm
  have hg_inj : ∀ a < d, ∀ b < d, g a = g b → a = b := fun a ha b hb heq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.find_min hex (show b - a < d by omega) ⟨by omega, i₀ + a, by omega,
        by simpa [g, show i₀ + a + (b - a) = i₀ + b by omega] using heq⟩
    · exact Nat.find_min hex (show a - b < d by omega) ⟨by omega, i₀ + b, by omega,
        by simpa [g, show i₀ + b + (a - b) = i₀ + a by omega] using heq.symm⟩
  let c : G'.Walk (g 0) (g 0) := (walkOfSeq G' d g hg_adj).copy rfl hg_close
  obtain ⟨hwl, hws, hwe⟩ := walkOfSeq_props G' d g hg_adj
  have hclen : c.length = d := (Walk.length_copy _ _ _).trans hwl
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_def]; refine ⟨⟨?_⟩, fun h ↦ by rw [h, Walk.length_nil] at hclen; omega, ?_⟩
    · rw [Walk.edges_copy, hwe, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq; rw [List.mem_range] at ha hb
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hg_inj a ha b hb h1
      · by_cases hb1 : b + 1 < d
        · have hab := hg_inj a ha (b + 1) hb1 h1
          by_cases ha1 : a + 1 < d
          · have := hg_inj (a + 1) ha1 b hb h2; omega
          · have := hg_inj 0 (by omega) b hb (by rw [← hg_close, show d = a + 1 by omega, h2])
            omega
        · have ha0 := hg_inj a ha 0 (by omega) (by rw [← hg_close, show d = b + 1 by omega, h1])
          have := hg_inj 1 (by omega) b hb (by simpa [ha0] using h2); omega
    · rw [Walk.support_copy, hws, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq; rw [List.mem_range] at ha hb
      by_cases ha1 : a + 1 < d <;> by_cases hb1 : b + 1 < d
      · exact Nat.succ.inj (hg_inj (a + 1) ha1 (b + 1) hb1 heq)
      · have := hg_inj (a + 1) ha1 0 (by omega) (by rw [← hg_close, show d = b + 1 by omega, heq])
        omega
      · have := hg_inj 0 (by omega) (b + 1) hb1 (by rw [← hg_close, show d = a + 1 by omega, heq])
        omega
      · omega
  exact hc_cyc.egirth_le_length.trans (Nat.cast_le.mpr (hclen.trans_le hd_le))

private lemma getElem_edges_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (i : ℕ) (hi : i < p.edges.length),
      p.edges[i] = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ q, 0, _ => by cases q <;> rfl
  | _, _, .cons _ q, i + 1, hi =>
    getElem_edges_walk q i (by simp only [Walk.edges_cons, List.length_cons] at hi; omega)

private lemma getElem_support_tail_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (i : ℕ) (hi : i < p.support.tail.length),
      p.support.tail[i] = p.getVert (i + 1)
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ q, 0, _ => by cases q <;> rfl
  | _, _, .cons _ q, i + 1, hi => by
    have hqlen : q.support.tail.length = q.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hiq : i < q.support.tail.length := by
      simp only [Walk.support_cons, List.tail_cons, Walk.length_support] at hi; omega
    simpa [Walk.support_cons, Walk.getVert_cons_succ, List.getElem_tail] using
      getElem_support_tail_walk q i hiq

private lemma getVert_inj_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {i j : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ c.length)
    (hj1 : 1 ≤ j) (hj : j ≤ c.length) (heq : c.getVert i = c.getVert j) : i = j := by
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have h : i - 1 = j - 1 := (hc.support_nodup.getElem_inj_iff (i := i - 1) (j := j - 1)
    (hi := by omega) (hj := by omega)).mp (by
      rw [getElem_support_tail_walk c (i - 1) (by omega),
        getElem_support_tail_walk c (j - 1) (by omega),
        show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega, heq])
  omega

private lemma gt_length_of_isCycle_crossStart {W V : Type*} {G' : SimpleGraph W}
    {G : SimpleGraph V} {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} {g : ℕ}
    (hg' : ((g / 2 + 1 : ℕ) : ℕ∞) ≤ G'.egirth) {p₀ : W × V}
    {c : (generalizedTruncation G' G π).Walk p₀ p₀} (hc : c.IsCycle)
    (h0 : (c.getVert 0).1 ≠ (c.getVert 1).1) : g < c.length := by
  classical
  let L := c.length; have hL3 : 3 ≤ L := hc.three_le_length
  let isCross : ℕ → Prop := fun i ↦ (c.getVert i).1 ≠ (c.getVert (i + 1)).1
  let xs : List ℕ := (List.range L).filter fun i ↦ decide (isCross i)
  have hxs_mem : ∀ i, i ∈ xs ↔ i < L ∧ isCross i := fun i ↦ by simp [xs]
  have hxs_mono : ∀ {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length),
      a < b → xs[a] < xs[b] := fun ha hb hab ↦
    List.pairwise_iff_getElem.mp (List.pairwise_lt_range.filter _) _ _ ha hb hab
  have h0_mem : 0 ∈ xs := (hxs_mem 0).mpr ⟨by omega, h0⟩
  have hm_pos : 0 < xs.length := List.length_pos_of_mem h0_mem
  have hxs_zero : xs[0] = 0 := by
    obtain ⟨r, hr, hxr⟩ := List.mem_iff_getElem.mp h0_mem
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact hxr
    · have := hxs_mono hm_pos hr hrpos; omega
  have hedge_ne : ∀ i < L, ∀ j < L, i ≠ j →
      s(c.getVert i, c.getVert (i + 1)) ≠ s(c.getVert j, c.getVert (j + 1)) :=
    fun i hi j hj hne h ↦ hne ((hc.isTrail.edges_nodup.getElem_inj_iff (i := i) (j := j)
      (hi := by rw [Walk.length_edges]; exact hi) (hj := by rw [Walk.length_edges]; exact hj)).mp
        (by rw [getElem_edges_walk, getElem_edges_walk]; exact h))
  have hgap : ∀ i < L, isCross i → i + 1 < L ∧ ¬ isCross (i + 1) := fun i hi hic ↦ by
    have hi1_lt : i + 1 < L := by
      by_contra hge
      have hlast : c.getVert (i + 1) = c.getVert 0 := by
        rw [show i + 1 = L by omega, Walk.getVert_length, Walk.getVert_zero]
      have ha1 := eq_crossNeighbor_of_adj_of_ne (c.adj_getVert_succ hi).symm hic.symm
      rw [hlast] at ha1
      have ha0 := eq_crossNeighbor_of_adj_of_ne (c.adj_getVert_succ (by omega : 0 < L)) h0
      exact hedge_ne i hi 0 (by omega) (by omega) (by rw [hlast, ha1, ← ha0, Sym2.eq_swap])
    refine ⟨hi1_lt, fun hi1c ↦ ?_⟩
    have ha1 := eq_crossNeighbor_of_adj_of_ne (c.adj_getVert_succ hi).symm hic.symm
    have ha2 := eq_crossNeighbor_of_adj_of_ne (c.adj_getVert_succ hi1_lt) hi1c
    exact hedge_ne i hi (i + 1) hi1_lt (by omega) (by rw [ha1, ← ha2, Sym2.eq_swap])
  let pos : ℕ → ℕ := fun k ↦ if h : k < xs.length then xs[k] else L
  have hpos_mem : ∀ k < xs.length, pos k < L ∧ isCross (pos k) := fun k hk ↦ by
    simpa [pos, hk] using (hxs_mem xs[k]).mp (List.getElem_mem hk)
  have hpos_step : ∀ k < xs.length, pos k + 2 ≤ pos (k + 1) := fun k hk ↦ by
    obtain ⟨hlt, hcr⟩ := hpos_mem k hk; obtain ⟨hi1, hncr⟩ := hgap (pos k) hlt hcr
    by_cases hk1 : k + 1 < xs.length
    · have hlt' : pos k < pos (k + 1) := by
        simpa [pos, hk, hk1] using hxs_mono hk hk1 (Nat.lt_succ_self k)
      have hne : pos (k + 1) ≠ pos k + 1 := fun h ↦ hncr (h ▸ (hpos_mem (k + 1) hk1).2); omega
    · have hp1 : pos (k + 1) = L := by simp [pos, hk1]
      omega
  have htwo_le : ∀ k ≤ xs.length, 2 * k ≤ pos k := fun k hk ↦ by
    induction k with
    | zero => simp [pos, hm_pos, hxs_zero]
    | succ k ih => have := hpos_step k (by omega); have := ih (by omega); omega
  have hno_between : ∀ k < xs.length, ∀ t, pos k < t → t < pos (k + 1) → ¬ isCross t := by
    intro k hk t hlt1 hlt2 hcrt
    have htL : t < L := lt_of_lt_of_le hlt2 (by
      by_cases hk1 : k + 1 < xs.length <;> [exact (hpos_mem (k + 1) hk1).1.le; simp [pos, hk1]])
    obtain ⟨r, hr, hxr⟩ := List.mem_iff_getElem.mp ((hxs_mem t).mpr ⟨htL, hcrt⟩)
    rcases le_or_gt r k with hrk | hrk
    · rcases eq_or_lt_of_le hrk with rfl | hrk'
      · simp [pos, hk] at hlt1; omega
      · have := hxs_mono hr hk hrk'; simp [pos, hk] at hlt1; omega
    · have hk1 : k + 1 < xs.length := by omega
      rcases eq_or_lt_of_le (show k + 1 ≤ r by omega) with rfl | hkr'
      · simp [pos, hk1] at hlt2; omega
      · have := hxs_mono hk1 hr hkr'; simp [pos, hk1] at hlt2; omega
  have hfst_const : ∀ k < xs.length, ∀ j, pos k + 1 ≤ j → j ≤ pos (k + 1) →
      (c.getVert j).1 = (c.getVert (pos k + 1)).1 := fun k hk j hj1 hj2 ↦ by
    induction j with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le hj1 with heq | hlt
      · rw [heq]
      · have hnt := hno_between k hk t (by omega) (by omega)
        dsimp only [isCross] at hnt; push Not at hnt; rw [← hnt, ih (by omega) (by omega)]
  let f : ℕ → W := fun k ↦ (c.getVert (pos k)).1
  have hclose : f 0 = f xs.length := by
    simp [f, pos, hm_pos, hxs_zero, L, Walk.getVert_length, Walk.getVert_zero]
  have hadj_f : ∀ k < xs.length, G'.Adj (f k) (f (k + 1)) := fun k hk ↦ by
    obtain ⟨hlt, hcr⟩ := hpos_mem k hk
    have heq := hfst_const k hk (pos (k + 1)) (by have := hpos_step k hk; omega) le_rfl
    exact (c.adj_getVert_succ hlt).elim (fun ⟨h1, _⟩ ↦ (hcr h1).elim)
      (fun ⟨hadj', _, _⟩ ↦ by simpa [f, heq] using hadj')
  have hnb_f : ∀ k, k + 2 ≤ xs.length → f k ≠ f (k + 2) := fun k hk ↦ by
    have hk0 : k < xs.length := by omega
    have hk1 : k + 1 < xs.length := by omega
    obtain ⟨hlt0, hcr0⟩ := hpos_mem k hk0; obtain ⟨hlt1, hcr1⟩ := hpos_mem (k + 1) hk1
    have hstep0 := hpos_step k hk0; have hstep1 := hpos_step (k + 1) hk1
    have hp_fst := hfst_const k hk0 (pos (k + 1)) (by omega) le_rfl
    have hsnd_ne : (c.getVert (pos k + 1)).2 ≠ (c.getVert (pos (k + 1))).2 := fun hsnd ↦ by
      have := getVert_inj_of_isCycle hc (by omega) (by omega) (by omega) (by omega)
        (Prod.ext hp_fst.symm hsnd); omega
    have hcn0 := eq_crossNeighbor_of_adj_of_ne (c.adj_getVert_succ hlt0).symm hcr0.symm
    have hcn1 := eq_crossNeighbor_of_adj_of_ne (c.adj_getVert_succ hlt1) hcr1
    have hstep1' : pos (k + 1) + 1 ≤ pos (k + 2) := by
      have : pos (k + 1) + 2 ≤ pos (k + 2) := by simpa [Nat.add_assoc] using hstep1
      omega
    have hfst2 := hfst_const (k + 1) hk1 (pos (k + 2)) hstep1' le_rfl
    change (c.getVert (pos k)).1 ≠ (c.getVert (pos (k + 2))).1
    rw [hfst2, hcn0, hcn1]; exact crossNeighbor_fst_ne_of_snd_ne hp_fst.symm hsnd_ne
  have hle_m : g / 2 + 1 ≤ xs.length :=
    Nat.cast_le.mp (hg'.trans (egirth_le_of_nonbacktracking_seq G' hm_pos f hclose hadj_f hnb_f))
  have h2m : 2 * xs.length ≤ L := by simpa [pos] using htwo_le xs.length le_rfl
  omega

private lemma gt_length_of_isCycle_exists_cross {W V : Type*} {G' : SimpleGraph W}
    {G : SimpleGraph V} {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} {g : ℕ}
    (hg' : ((g / 2 + 1 : ℕ) : ℕ∞) ≤ G'.egirth) {p : W × V}
    {c : (generalizedTruncation G' G π).Walk p p} (hc : c.IsCycle)
    (hcross : ∃ i < c.length, (c.getVert i).1 ≠ (c.getVert (i + 1)).1) : g < c.length := by
  classical
  obtain ⟨i, hi, hne⟩ := hcross; let u := c.getVert i; let v := c.getVert (i + 1)
  have huv_ne : u ≠ v := (c.adj_getVert_succ hi).ne
  have huv : s(u, v) ∈ c.edges := getVert_mem_edges hi
  have hu : u ∈ c.support := c.fst_mem_support_of_mem_edges huv
  let c₁ := c.rotate u hu; have hc₁ : c₁.IsCycle := hc.rotate hu
  have hlen₁ : c₁.length = c.length := Walk.length_rotate c u hu
  have huv₁ : s(u, v) ∈ c₁.edges := (c.rotate_edges u hu).mem_iff.mpr huv
  obtain ⟨j, hj, hej⟩ := mem_edges_iff_exists_getVert.mp huv₁
  have hcl3 := hc₁.three_le_length
  rcases Sym2.mem_iff.mp (hej ▸ Sym2.mem_mk_left u v) with hju | hj1u
  · have hj0 : j = 0 := by
      by_contra hne0
      have := getVert_inj_of_isCycle hc₁ (i := j) (j := c₁.length) (by omega) (by omega)
        (by omega) le_rfl (by rw [Walk.getVert_length]; exact hju.symm); omega
    subst hj0
    have hv1 : v = c₁.getVert 1 := (Sym2.eq_iff.mp hej).elim And.right (fun h ↦
      ((c₁.adj_getVert_succ (by omega : 0 < c₁.length)).ne
        (by rw [Walk.getVert_zero]; exact h.1)).elim)
    exact hlen₁ ▸ gt_length_of_isCycle_crossStart hg' hc₁
      (by rw [Walk.getVert_zero, ← hv1]; exact hne)
  · have hjlast : j + 1 = c₁.length := by
      by_contra hnel
      have := getVert_inj_of_isCycle hc₁ (i := j + 1) (j := c₁.length) (by omega) (by omega)
        (by omega) le_rfl (by rw [Walk.getVert_length]; exact hj1u.symm); omega
    have hvj : v = c₁.getVert j := (Sym2.eq_iff.mp hej).elim
      (fun h ↦ (huv_ne (h.2.trans hj1u.symm).symm).elim) And.right
    have hrev1 : c₁.reverse.getVert 1 = v := by
      rw [Walk.getVert_reverse, show c₁.length - 1 = j by omega, ← hvj]
    have hlt := gt_length_of_isCycle_crossStart hg' hc₁.reverse
      (by rw [Walk.getVert_zero, hrev1]; exact hne)
    rwa [Walk.length_reverse, hlen₁] at hlt

private def walkOfFiber {W V : Type*} {G' : SimpleGraph W} {G : SimpleGraph V}
    {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} (w₀ : W) :
    ∀ {p q : W × V} (r : (generalizedTruncation G' G π).Walk p q),
      (∀ z ∈ r.support, z.1 = w₀) → G.Walk p.2 q.2
  | _, _, .nil, _ => .nil
  | p, _, .cons (v := r) hadj q, hsupp =>
    .cons (hadj.elim And.right (fun ⟨ha, _, _⟩ ↦
      (G'.ne_of_adj ha ((hsupp p (by simp)).trans (hsupp r (by simp)).symm)).elim))
      (walkOfFiber w₀ q fun z hz ↦ hsupp z (by simp [hz]))

private lemma walkOfFiber_props {W V : Type*} {G' : SimpleGraph W} {G : SimpleGraph V}
    {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} (w₀ : W) :
    ∀ {p q : W × V} (r : (generalizedTruncation G' G π).Walk p q)
      (hsupp : ∀ z ∈ r.support, z.1 = w₀),
      (walkOfFiber w₀ r hsupp).length = r.length ∧
      (walkOfFiber w₀ r hsupp).support.map (w₀, ·) = r.support ∧
      (walkOfFiber w₀ r hsupp).edges.map (Sym2.map (w₀, ·)) = r.edges
  | ⟨pw, px⟩, _, .nil, hsupp => by
    have hp : pw = w₀ := hsupp (pw, px) (by simp); subst hp; exact ⟨rfl, rfl, rfl⟩
  | ⟨pw, px⟩, _, .cons (v := ⟨rw', rx⟩) _ q, hsupp => by
    have hp : pw = w₀ := hsupp (pw, px) (by simp)
    have hr : rw' = w₀ := hsupp (rw', rx) (by simp); subst hp; subst hr
    obtain ⟨hl, hs, he⟩ := walkOfFiber_props rw' q fun z hz ↦ hsupp z (by simp [hz])
    refine ⟨by simp [walkOfFiber, hl], ?_, ?_⟩
    · rw [walkOfFiber, Walk.support_cons, List.map_cons, Walk.support_cons, hs]
    · rw [walkOfFiber, Walk.edges_cons, List.map_cons, Walk.edges_cons, he]; rfl

private lemma walkOfFiber_isCycle {W V : Type*} {G' : SimpleGraph W} {G : SimpleGraph V}
    {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} (w₀ : W) {p : W × V}
    {c : (generalizedTruncation G' G π).Walk p p} (hc : c.IsCycle)
    (hsupp : ∀ z ∈ c.support, z.1 = w₀) : (walkOfFiber w₀ c hsupp).IsCycle := by
  have hinj : Function.Injective (fun x : V ↦ (w₀, x)) := fun _ _ h ↦ (Prod.mk.inj h).2
  obtain ⟨hl, hs, he⟩ := walkOfFiber_props w₀ c hsupp; rw [Walk.isCycle_def]
  have htail : (walkOfFiber w₀ c hsupp).support.tail.map (w₀, ·) = c.support.tail := by
    simpa using congrArg List.tail hs
  refine ⟨⟨(List.nodup_map_iff (Sym2.map.injective hinj)).mp (he ▸ hc.isTrail.edges_nodup)⟩,
    fun h ↦ ?_, (List.nodup_map_iff hinj).mp (htail ▸ hc.support_nodup)⟩
  rw [h, Walk.length_nil] at hl; exact hc.ne_nil (Walk.length_eq_zero_iff.mp hl.symm).eq_nil

private lemma support_fst_eq_of_no_cross {W V : Type*} {G' : SimpleGraph W} {G : SimpleGraph V}
    {π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V} {p q : W × V}
    (r : (generalizedTruncation G' G π).Walk p q)
    (hno : ∀ i < r.length, (r.getVert i).1 = (r.getVert (i + 1)).1) :
    ∀ z ∈ r.support, z.1 = p.1 := by
  induction r with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
  | @cons a b c hadj q ih =>
    intro z hz; have hab : a.1 = b.1 := by simpa using hno 0 (by simp)
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ rfl) fun hzq ↦
      (ih (fun i hi ↦ by simpa [Walk.getVert_cons_succ] using hno (i + 1) (by simp [hi]))
        z hzq).trans hab.symm

private def fiberEmb {W V : Type*} (G' : SimpleGraph W) (G : SimpleGraph V)
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) (w₀ : W) :
    G ↪g generalizedTruncation G' G π where
  toFun x := (w₀, x)
  inj' _ _ h := (Prod.mk.inj h).2
  map_rel_iff' := ⟨fun h ↦ h.elim And.right (fun ⟨h', _, _⟩ ↦ (G'.loopless.irrefl w₀ h').elim),
    fun h ↦ .inl ⟨rfl, h⟩⟩

/-- **Generalized truncation preserves girth and cycle count while lifting degree by `1`**:
if `W` is nonempty of cardinality `M`, `G'` has extended girth at least `g / 2 + 1`, `π` bijects
each `G'`-neighborhood with `V`, and `G` is `vgr(v, k, g, lam)`, then
`generalizedTruncation G' G π` is `vgr(M * v, k + 1, g, lam)`. -/
theorem isVGRWith_generalizedTruncation {W V : Type*} [Fintype W] [Fintype V]
    {G' : SimpleGraph W} {G : SimpleGraph V}
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) {M v k g lam : ℕ}
    (hW : Nonempty W) (hM : Fintype.card W = M)
    (hg' : ((g / 2 + 1 : ℕ) : ℕ∞) ≤ G'.egirth) (hG : IsVGRWith G v k g lam) :
    IsVGRWith (generalizedTruncation G' G π) (M * v) (k + 1) g lam := by
  classical
  rw [isVGRWith_iff]; refine ⟨by rw [Fintype.card_prod, hM, hG.card_eq],
    generalizedTruncation_isRegularOfDegree G' π hG.isRegularOfDegree, ?_, ?_⟩
  · refine le_antisymm ?_ (le_egirth.mpr fun p c hc ↦ ?_)
    · obtain ⟨w₀⟩ := hW
      have hcont : G ⊑ generalizedTruncation G' G π :=
        ⟨⟨(fiberEmb G' G π w₀).toHom, (fiberEmb G' G π w₀).injective⟩⟩
      exact hcont.egirth_le.trans_eq hG.egirth_eq
    · by_cases hcross : ∃ i < c.length, (c.getVert i).1 ≠ (c.getVert (i + 1)).1
      · exact Nat.cast_le.mpr (gt_length_of_isCycle_exists_cross hg' hc hcross).le
      · push Not at hcross; have hsupp := support_fst_eq_of_no_cross c hcross
        rw [← hG.egirth_eq, ← (walkOfFiber_props p.1 c hsupp).1]
        exact (walkOfFiber_isCycle p.1 hc hsupp).egirth_le_length
  · intro ⟨w₀, x₀⟩
    rw [← hG.vertexCycleCount_eq x₀, vertexCycleCount_def, vertexCycleCount_def, eq_comm]
    have hinj : Function.Injective (fun x : V ↦ (w₀, x)) := fun _ _ h ↦ (Prod.mk.inj h).2
    let f : Sym2 V ↪ Sym2 (W × V) := ⟨Sym2.map (w₀, ·), Sym2.map.injective hinj⟩
    have hcyc : ∀ s : Finset (Sym2 V), G.IsSimpleCycleEdgeSet s →
        (generalizedTruncation G' G π).IsSimpleCycleEdgeSet (s.map f) := fun s ⟨u₀, c, hc, hmem⟩ ↦
      ⟨(fiberEmb G' G π w₀).toHom u₀, c.map (fiberEmb G' G π w₀).toHom, hc.map hinj, fun e ↦ by
        rw [Finset.mem_map, Walk.edges_map, List.mem_map]
        have hto : ∀ y, (fiberEmb G' G π w₀).toHom y = (w₀, y) := fun _ ↦ rfl
        simp only [f, Function.Embedding.coeFn_mk, hto]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mp hy, hyx⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mpr hy, hyx⟩⟩⟩
    let mapC : SimpleCycle G → SimpleCycle (generalizedTruncation G' G π) :=
      fun γ ↦ ⟨γ.edges.map f, hcyc _ γ.isSimpleCycleEdgeSet⟩
    refine Finset.card_bij (fun γ _ ↦ mapC γ) ?_ ?_ ?_
    · intro γ hγ; rw [mem_vertexCyclesOfLength] at hγ ⊢; obtain ⟨e, he, hxe⟩ := hγ.2
      refine ⟨by rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ.1],
        f e, Finset.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      induction e using Sym2.ind with | _ a b =>
      change (w₀, x₀) ∈ s((w₀, a), (w₀, b)); simp only [Sym2.mem_iff] at hxe ⊢
      rcases hxe with rfl | rfl <;> [exact .inl rfl; exact .inr rfl]
    · intro γ₁ _ γ₂ _ heq; apply SimpleCycle.ext; ext e
      have := congrArg (fun s : Finset (Sym2 (W × V)) ↦ f e ∈ s) (congrArg SimpleCycle.edges heq)
      simpa [mapC, Finset.mem_map] using this
    · intro γ' hγ'; obtain ⟨c, hc, hlen, rfl⟩ := exists_walk_at_of_mem_vertexCyclesOfLength hγ'
      have hno : ∀ i < c.length, (c.getVert i).1 = (c.getVert (i + 1)).1 := fun i hi ↦ by
        by_contra hne
        exact absurd (gt_length_of_isCycle_exists_cross hg' hc ⟨i, hi, hne⟩) (by omega)
      have hsupp := support_fst_eq_of_no_cross c hno; have hcG := walkOfFiber_isCycle w₀ hc hsupp
      obtain ⟨hl, _, he⟩ := walkOfFiber_props w₀ c hsupp
      let γ := SimpleCycle.ofWalk (walkOfFiber w₀ c hsupp) hcG
      obtain ⟨e₀, he₀, hx₀⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hcG.not_nil).mp
        (Walk.start_mem_support _)
      refine ⟨γ, (mem_vertexCyclesOfLength G g x₀ γ).mpr ⟨by
          rw [SimpleCycle.length_ofWalk, hl, hlen],
          e₀, (SimpleCycle.mem_edges_ofWalk_iff _ hcG e₀).mpr he₀, hx₀⟩, ?_⟩
      apply SimpleCycle.ext; ext e
      simp only [mapC, SimpleCycle.edges_mk, Finset.mem_map, f, Function.Embedding.coeFn_mk,
        SimpleCycle.mem_edges_ofWalk_iff]
      rw [← he]; simp [γ, List.mem_map]

/-- If both `G'` and `G` are connected, then `generalizedTruncation G' G π` is connected. -/
theorem connected_generalizedTruncation {W V : Type*} {G' : SimpleGraph W} {G : SimpleGraph V}
    (π : ∀ w : W, {w' : W // G'.Adj w w'} ≃ V) (hG' : G'.Connected) (hG : G.Connected) :
    (generalizedTruncation G' G π).Connected := by
  have : Nonempty (W × V) := ⟨(hG'.nonempty.some, hG.nonempty.some)⟩
  refine Connected.mk fun ⟨w₁, x₁⟩ ⟨w₂, x₂⟩ ↦ ?_; obtain ⟨p⟩ := hG' w₁ w₂
  induction p generalizing x₁ with
  | nil => obtain ⟨q⟩ := hG x₁ x₂; exact ⟨q.map (fiberEmb G' G π _).toHom⟩
  | @cons a b c hadj q ih =>
    obtain ⟨r₁⟩ := hG x₁ (π a ⟨b, hadj⟩); obtain ⟨r₂⟩ := ih (π b ⟨a, hadj.symm⟩)
    have hstep : (generalizedTruncation G' G π).Adj (a, π a ⟨b, hadj⟩) (b, π b ⟨a, hadj.symm⟩) :=
      .inr ⟨hadj, rfl, rfl⟩
    exact ⟨(r₁.map (fiberEmb G' G π a).toHom).append (.cons hstep r₂)⟩

/-- **Proposition 2**: if a `vgr(v, k, g, lam)`-graph exists, then for every `n₀ : ℕ` there exists
`v' ≥ n₀` admitting a `vgr(v', k + 1, g, lam)`-graph. -/
theorem prop_generalizedTruncation {v k g lam : ℕ} (h : ExistsVGR v k g lam) (n₀ : ℕ) :
    ∃ v' ≥ n₀, ExistsVGR v' (k + 1) g lam := by
  classical
  obtain ⟨G, hG⟩ := h
  have hv3 : 3 ≤ v := by
    obtain ⟨_, c, hc, _⟩ := exists_egirth_eq_length.mpr
      (egirth_eq_top.not.mp (hG.egirth_eq ▸ ENat.natCast_ne_top g))
    have h1 := (SimpleCycle.ofWalk c hc).three_le_length
    have h2 := (SimpleCycle.ofWalk c hc).length_le_card; rw [Fintype.card_fin] at h2; omega
  let ℓ := max 3 (g / 2 + 1); let M := 2 * max (erdosSachsBound v ℓ) (max n₀ 1)
  have hEven : Even (v * M) := ⟨v * max (erdosSachsBound v ℓ) (max n₀ 1), by dsimp [M]; ring⟩
  obtain ⟨G', _, hreg', hgirth'⟩ := exists_isRegularOfDegree_and_le_egirth (k := v) (ℓ := ℓ)
    (n := M) (by omega) (le_max_left 3 _) hEven (by omega)
  let π : ∀ w : Fin M, {w' : Fin M // G'.Adj w w'} ≃ Fin v := fun w ↦ Fintype.equivOfCardEq (by
    change Fintype.card (G'.neighborSet w) = Fintype.card (Fin v)
    rw [card_neighborSet_eq_degree, hreg' w, Fintype.card_fin])
  have hH := isVGRWith_generalizedTruncation π ⟨⟨0, by omega⟩⟩ (Fintype.card_fin M)
    ((Nat.cast_le.mpr (le_max_right 3 _)).trans hgirth') hG
  exact ⟨M * v, le_trans (by omega : n₀ ≤ M) (Nat.le_mul_of_pos_right M (by omega)), hH.existsVGR⟩

private lemma infinite_of_exists_ge {P : ℕ → Prop} (h : ∀ n₀, ∃ v ≥ n₀, P v) :
    Set.Infinite {v : ℕ | P v} :=
  Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ by
    obtain ⟨v, hv, hex⟩ := h (B + 1); have := hB hex; omega

/-- Infinite-set formulation of Proposition 2: `{v' | ExistsVGR v' (k + 1) g lam}` is infinite. -/
theorem prop_generalizedTruncation_infinite {v k g lam : ℕ} (h : ExistsVGR v k g lam) :
    Set.Infinite {v' : ℕ | ExistsVGR v' (k + 1) g lam} :=
  infinite_of_exists_ge (prop_generalizedTruncation h)

/-- Recursive degree lifting via Proposition 2 (`k ↦ k + d` for `d ≥ 1`). -/
theorem existsVGR_add_degree {v k g lam : ℕ} (h : ExistsVGR v k g lam) {d : ℕ}
    (hd : 1 ≤ d) (n₀ : ℕ) : ∃ v' ≥ n₀, ExistsVGR v' (k + d) g lam := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact prop_generalizedTruncation h n₀
    · obtain ⟨_, _, hv₁⟩ := ih (by omega)
      obtain ⟨v', hv', hex⟩ := prop_generalizedTruncation hv₁ n₀
      exact ⟨v', hv', by simpa [Nat.add_assoc] using hex⟩

/-- Degree-lifting corollary of Proposition 2 (`k₀ < k`). -/
theorem existsVGR_of_le_degree {v k₀ k g lam : ℕ} (h : ExistsVGR v k₀ g lam)
    (hk : k₀ < k) (n₀ : ℕ) : ∃ v' ≥ n₀, ExistsVGR v' k g lam := by
  obtain ⟨v', hv', hex⟩ := existsVGR_add_degree h (d := k - k₀) (by omega) n₀
  exact ⟨v', hv', by rwa [Nat.add_sub_cancel' (by omega)] at hex⟩

end GeneralizedTruncation

/-! ### 2. Vertex–Edge Cycle Double Counting and Observation 2 -/

section Observation2

/-- Double counting of `g`-cycles over edges incident to `u`:
`∑ e ∈ G.incidenceFinset u, G.edgeCycleCountOfLength g e = 2 * vertexCycleCount G g u`. -/
theorem sum_edgeCycleCount_incidenceFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (g : ℕ) (u : V) [Fintype (G.incidenceSet u)] :
    ∑ e ∈ G.incidenceFinset u, G.edgeCycleCountOfLength g e = 2 * vertexCycleCount G g u := by
  classical
  simp only [edgeCycleCountOfLength_def, vertexCycleCount_def]
  have h1 : ∑ e ∈ G.incidenceFinset u, #(G.edgeCyclesOfLength g e) =
      ∑ e ∈ G.incidenceFinset u,
        ∑ γ ∈ vertexCyclesOfLength G g u, if e ∈ γ.edges then 1 else 0 :=
    Finset.sum_congr rfl fun e he ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext γ
      simp only [mem_edgeCyclesOfLength, Finset.mem_filter, mem_vertexCyclesOfLength]
      exact ⟨fun ⟨hlen, heγ⟩ ↦ ⟨⟨hlen, e, heγ, (mem_incidenceFinset.mp he).2⟩, heγ⟩,
        fun ⟨⟨hlen, _⟩, heγ⟩ ↦ ⟨hlen, heγ⟩⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∀ γ ∈ vertexCyclesOfLength G g u,
      ∑ e ∈ G.incidenceFinset u, (if e ∈ γ.edges then 1 else 0) = 2 := fun γ hγ ↦ by
    rw [Finset.sum_boole, Nat.cast_id,
      show (G.incidenceFinset u).filter (fun e ↦ e ∈ γ.edges) = γ.edges.filter (fun e ↦ u ∈ e) by
        ext e; simp only [Finset.mem_filter, mem_incidenceFinset]
        exact ⟨fun ⟨⟨_, hue⟩, heγ⟩ ↦ ⟨heγ, hue⟩,
          fun ⟨heγ, hue⟩ ↦ ⟨⟨γ.edges_subset_edgeSet heγ, hue⟩, heγ⟩⟩]
    exact γ.card_edges_incident_of_mem ((mem_vertexCyclesOfLength G g u γ).mp hγ).2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double counting of `g`-cycles over neighbors `w ∈ G.neighborFinset u`:
`∑ w ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, w) = 2 * vertexCycleCount G g u`. -/
theorem sum_edgeCycleCount_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (g : ℕ) (u : V) [Fintype (G.neighborSet u)] :
    ∑ w ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, w) =
      2 * vertexCycleCount G g u := by
  classical
  rw [← sum_edgeCycleCount_incidenceFinset G g u]
  refine Finset.sum_nbij (fun w ↦ s(u, w))
    (fun w hw ↦ mem_incidenceFinset.mpr ⟨(mem_neighborFinset G u w).mp hw, Sym2.mem_mk_left u w⟩)
    (fun _ _ w₂ hw₂ heq ↦ (Sym2.eq_iff.mp heq).elim And.right
      (fun h ↦ (((mem_neighborFinset G u w₂).mp hw₂).ne h.1).elim))
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨hadj, hu⟩ := mem_incidenceFinset.mp he
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact ⟨b, (mem_neighborFinset G u b).mpr hadj, rfl⟩
  · exact ⟨a, (mem_neighborFinset G u a).mpr hadj.symm, Sym2.eq_swap⟩

/-- Parity condition for edge-girth-regular graphs: `Even (k * lam)`. -/
theorem even_mul_of_isEdgeGirthRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v k g lam : ℕ} (h : G.IsEdgeGirthRegular v k g lam) : Even (k * lam) := by
  classical
  obtain ⟨u⟩ := h.nonempty; have hsum := sum_edgeCycleCount_incidenceFinset G g u
  rw [Finset.sum_congr rfl fun e he ↦ h.edgeCycleCountOfLength_eq (mem_incidenceFinset.mp he).1,
    Finset.sum_const, card_incidenceFinset_eq_degree, h.degree_eq u, smul_eq_mul] at hsum
  exact ⟨vertexCycleCount G g u, by omega⟩

/-- **Observation 2**: every `egr(v, k, g, lam)`-graph is a `vgr(v, k, g, (k * lam) / 2)`-graph. -/
theorem obs_egr_to_vgr {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : G.IsEdgeGirthRegular v k g lam) : IsVGRWith G v k g ((k * lam) / 2) := by
  classical
  rw [isVGRWith_iff]; refine ⟨h.card_eq, h.isRegularOfDegree, h.egirth_eq, fun u ↦ ?_⟩
  have hsum := sum_edgeCycleCount_incidenceFinset G g u
  rw [Finset.sum_congr rfl fun e he ↦ h.edgeCycleCountOfLength_eq (mem_incidenceFinset.mp he).1,
    Finset.sum_const, card_incidenceFinset_eq_degree, h.degree_eq u, smul_eq_mul] at hsum; omega

end Observation2

/-! ### 3. Cited `[JKM18]` Theorems 1–3 and Theorem 4 -/

section Theorem4

/-- Existence of `egr(v, k, g, 2)`-graphs of arbitrarily large order for `k ≥ 3` and `g ≥ 6`
(Jajcay–Kiss–Miklavič, *European J. Combin.* 72, 2018, Theorem 3.4). -/
theorem thm1_jkm_egr_girth_ge_six {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) (n₀ : ℕ) :
    ∃ v ≥ n₀, ∃ G : SimpleGraph (Fin v), G.IsEdgeGirthRegular v k g 2 :=
  exists_isEdgeGirthRegular_two_of_six_le_girth k g n₀ hk hg

/-- The Cartesian box product of `egr(v₁, k₁, 3, lam)` and `egr(v₂, k₂, 3, lam)` is
`egr(v₁ * v₂, k₁ + k₂, 3, lam)` (Jajcay–Kiss–Miklavič 2018, Theorem 4.1). -/
theorem thm2_jkm_egr_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {v₁ v₂ k₁ k₂ lam : ℕ}
    (h₁ : G₁.IsEdgeGirthRegular v₁ k₁ 3 lam) (h₂ : G₂.IsEdgeGirthRegular v₂ k₂ 3 lam) :
    (G₁ □ G₂).IsEdgeGirthRegular (v₁ * v₂) (k₁ + k₂) 3 lam := h₁.boxProd h₂

/-- Existence of `egr(v, 2 ^ r, g, 1)`-graphs of arbitrarily large order for `r ≥ 2` and `g ≥ 3`
(Jajcay–Kiss–Miklavič 2018, Theorem 4.3). -/
theorem thm3_jkm_egr_pow_two {r g : ℕ} (hr : 2 ≤ r) (hg : 3 ≤ g) (n₀ : ℕ) :
    ∃ v ≥ n₀, ∃ G : SimpleGraph (Fin v), G.IsEdgeGirthRegular v (2 ^ r) g 1 :=
  exists_isEdgeGirthRegular_pow_two_one r g n₀ hr hg

/-- Taking `m ≥ 1` disjoint copies of `vgr(v₀, k, g, lam)` yields `vgr(m * v₀, k, g, lam)`. -/
theorem exists_mul_of_existsVGR {v₀ k g lam : ℕ} (h : ExistsVGR v₀ k g lam) {m : ℕ}
    (hm : 1 ≤ m) : ExistsVGR (m * v₀) k g lam := by
  obtain ⟨G, hG⟩ := h; induction m with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simpa using hG.existsVGR
    · obtain ⟨H, hH⟩ := ih (by omega); simpa [Nat.succ_mul] using (hH.sum hG).existsVGR

/-- Any `vgr(v₀, k, g, lam)`-graph yields orders `v ≥ n₀` via disjoint union. -/
theorem exists_infinite_of_existsVGR {v₀ k g lam : ℕ} (h : ExistsVGR v₀ k g lam) (n₀ : ℕ) :
    ∃ v ≥ n₀, ExistsVGR v k g lam := by
  have hv0 : 0 < v₀ := by
    obtain ⟨G, hG⟩ := h; exact hG.card_eq ▸ Fintype.card_pos_iff.mpr hG.nonempty
  exact ⟨max n₀ 1 * v₀, le_trans (le_max_left n₀ 1) (Nat.le_mul_of_pos_right _ hv0),
    exists_mul_of_existsVGR h (le_max_right n₀ 1)⟩

/-- **Theorem 4(i)**: for `k ≥ 3`, `g ≥ 3`, and `n₀`, there exists `v ≥ n₀` admitting a
`vgr(v, k, g, 1)`-graph. -/
theorem thm4_existence_one {k g : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g) (n₀ : ℕ) :
    ∃ v ≥ n₀, ExistsVGR v k g 1 :=
  existsVGR_of_le_degree (isVGRWith_cycleGraph hg).existsVGR (by omega) n₀

/-- Infinite-set form of Theorem 4(i): `{v | ExistsVGR v k g 1}` is infinite (`k, g ≥ 3`). -/
theorem thm4_infinite_one {k g : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g) :
    Set.Infinite {v : ℕ | ExistsVGR v k g 1} :=
  infinite_of_exists_ge (thm4_existence_one hk hg)

/-- **Theorem 4(ii)**: for `k ≥ 4`, `g ≥ 3`, and `n₀`, there exists `v ≥ n₀` admitting a
`vgr(v, k, g, 2)`-graph. -/
theorem thm4_existence_two {k g : ℕ} (hk : 4 ≤ k) (hg : 3 ≤ g) (n₀ : ℕ) :
    ∃ v ≥ n₀, ExistsVGR v k g 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · obtain ⟨v, hv, G, hG⟩ := thm3_jkm_egr_pow_two (r := 2) le_rfl hg n₀
    exact ⟨v, hv, (obs_egr_to_vgr hG).existsVGR⟩
  · obtain ⟨_, _, G₀, hG₀⟩ := thm3_jkm_egr_pow_two (r := 2) le_rfl hg 0
    exact existsVGR_of_le_degree (obs_egr_to_vgr hG₀).existsVGR hk4 n₀

/-- Infinite-set form of Theorem 4(ii): `{v | ExistsVGR v k g 2}` is infinite (`k ≥ 4`). -/
theorem thm4_infinite_two {k g : ℕ} (hk : 4 ≤ k) (hg : 3 ≤ g) :
    Set.Infinite {v : ℕ | ExistsVGR v k g 2} :=
  infinite_of_exists_ge (thm4_existence_two hk hg)

/-- Existence of an `egr(v, d, 3, 2)`-graph for every `d ≥ 3` under standard Lean axioms, built
from `K_4`, the octahedron `K_{2,2,2}`, the icosahedron, and iterated box products with `K_4`. -/
theorem exists_egr_girth_three_two :
    ∀ d : ℕ, 3 ≤ d → ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), G.IsEdgeGirthRegular v d 3 2 := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro hd
  by_cases h3 : d = 3
  · subst h3; exact ⟨4, completeGraph (Fin 4), isEdgeGirthRegular_completeGraph_fin_four⟩
  · by_cases h4 : d = 4
    · subst h4; have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
      exact ⟨6, (completeEquipartiteGraph 3 2).overFin hcard,
        ((completeEquipartiteGraph 3 2).overFinIso hcard |>.isEdgeGirthRegular_iff 6 4 3 2).mp
          isEdgeGirthRegular_completeEquipartiteGraph_three_two⟩
    · by_cases h5 : d = 5
      · subst h5; exact ⟨12, icosahedronGraph, isEdgeGirthRegular_icosahedronGraph⟩
      · obtain ⟨v₀, G₀, hG₀⟩ := ih (d - 3) (by omega) (by omega)
        have hprod := thm2_jkm_egr_boxProd isEdgeGirthRegular_completeGraph_fin_four hG₀
        have hcard : Fintype.card (Fin 4 × Fin v₀) = 4 * v₀ := by simp
        exact ⟨4 * v₀, (completeGraph (Fin 4) □ G₀).overFin hcard,
          (((completeGraph (Fin 4) □ G₀).overFinIso hcard).isEdgeGirthRegular_iff
            (4 * v₀) d 3 2).mp ((show 3 + (d - 3) = d by omega) ▸ hprod)⟩

/-- Existence of a `vgr(v, lam, 3, lam)`-graph for every `lam ≥ 3` under standard Lean axioms. -/
theorem exists_vgr_girth_three_self {lam : ℕ} (hlam : 3 ≤ lam) :
    ∃ v : ℕ, ExistsVGR v lam 3 lam := by
  obtain ⟨v, G, hG⟩ := exists_egr_girth_three_two lam hlam
  exact ⟨v, by simpa [show (lam * 2) / 2 = lam by omega] using (obs_egr_to_vgr hG).existsVGR⟩

/-- **Theorem 4(iii) at girth `3`** (under standard Lean axioms): for `lam ≥ 3`, `k ≥ lam`, and
`n₀`, there exists `v ≥ n₀` admitting a `vgr(v, k, 3, lam)`-graph. -/
theorem thm4_existence_ge_three_girth_three {k lam : ℕ} (hlam : 3 ≤ lam) (hk : lam ≤ k) (n₀ : ℕ) :
    ∃ v ≥ n₀, ExistsVGR v k 3 lam := by
  obtain ⟨_, hv₀⟩ := exists_vgr_girth_three_self hlam
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact exists_infinite_of_existsVGR hv₀ n₀
  · exact existsVGR_of_le_degree hv₀ hlt n₀

/-- Infinite-set form of Theorem 4(iii) at girth `3` (under standard Lean axioms). -/
theorem thm4_infinite_ge_three_girth_three {k lam : ℕ} (hlam : 3 ≤ lam) (hk : lam ≤ k) :
    Set.Infinite {v : ℕ | ExistsVGR v k 3 lam} :=
  infinite_of_exists_ge (thm4_existence_ge_three_girth_three hlam hk)

/-- **Theorem 4(iii)**: for `lam ≥ 3`, `k ≥ lam`, `g ≥ 3` with `g ∉ {4, 5}`, and `n₀`, there exists
`v ≥ n₀` admitting a `vgr(v, k, g, lam)`-graph. -/
theorem thm4_existence_ge_three {k g lam : ℕ} (hlam : 3 ≤ lam) (hk : lam ≤ k) (hg : 3 ≤ g)
    (hg4 : g ≠ 4) (hg5 : g ≠ 5) (n₀ : ℕ) : ∃ v ≥ n₀, ExistsVGR v k g lam := by
  by_cases hg3 : g = 3
  · subst hg3; exact thm4_existence_ge_three_girth_three hlam hk n₀
  · have hg6 : 6 ≤ g := by omega
    rcases eq_or_lt_of_le hk with rfl | hlt
    · obtain ⟨v, hv, G, hG⟩ := thm1_jkm_egr_girth_ge_six hlam hg6 n₀
      exact ⟨v, hv, by
        simpa [show (lam * 2) / 2 = lam by omega] using (obs_egr_to_vgr hG).existsVGR⟩
    · obtain ⟨v₀, _, G₀, hG₀⟩ := thm1_jkm_egr_girth_ge_six hlam hg6 0
      exact existsVGR_of_le_degree
        (by simpa [show (lam * 2) / 2 = lam by omega] using (obs_egr_to_vgr hG₀).existsVGR) hlt n₀

/-- Infinite-set form of Theorem 4(iii): `{v | ExistsVGR v k g lam}` is infinite for
`lam ≥ 3`, `k ≥ lam`, `g ≥ 3`, `g ∉ {4, 5}`. -/
theorem thm4_infinite_ge_three {k g lam : ℕ} (hlam : 3 ≤ lam) (hk : lam ≤ k) (hg : 3 ≤ g)
    (hg4 : g ≠ 4) (hg5 : g ≠ 5) : Set.Infinite {v : ℕ | ExistsVGR v k g lam} :=
  infinite_of_exists_ge (thm4_existence_ge_three hlam hk hg hg4 hg5)

/-- Every connected `vgr(v, 3, 3, 3)`-graph is a `(3, 3)`-Moore graph and has order `v = 4`, so
infinitely many orders at `(3, 3, 3)` exist only when disconnected graphs are permitted. -/
theorem eq_four_of_isVGRWith_three_three_three_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : ℕ} (h : IsVGRWith G v 3 3 3) (hconn : G.Connected) : v = 4 := by
  have hm := (prop1_eq_nc_iff_isMooreGraph_of_connected h hconn).mp nc_three_three.symm
  simpa [mooreBound_three] using h.card_eq.symm.trans hm.card_eq

end Theorem4

end Papers.arxiv_2408_14557
