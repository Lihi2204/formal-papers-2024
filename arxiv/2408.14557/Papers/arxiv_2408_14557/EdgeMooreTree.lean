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

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthRegular
public import Papers.arxiv_2408_14557.SpectralBounds

/-!
# Signature Average Bounds, Closed-Form Moore Identities, and Edge Moore Trees

Formalization of the signature average inequalities (Eq. `(1)`), closed-form Moore prefix
identities, and edge-rooted Moore tree structure from Section 4 of `arXiv:2408.14557v1`
(lines 483–549). All results are proved under standard Lean axioms.

## Main declarations

- **Signature sum & Eq. `(1)`**:
  `Papers.arxiv_2408_14557.two_mul_vertexCycleCount_eq_sum_edgeCycleCount`,
  `Papers.arxiv_2408_14557.nat_div_eq_int_floor_div`,
  `Papers.arxiv_2408_14557.nat_ceil_div_eq_int_ceil_div`,
  `Papers.arxiv_2408_14557.exists_edge_edgeCycleCount_le_floor`,
  `Papers.arxiv_2408_14557.exists_mem_edgeSet_edgeCycleCount_le_floor`,
  `Papers.arxiv_2408_14557.exists_edge_ceil_le_edgeCycleCount`.
- **Closed-form Moore identities**:
  `Papers.arxiv_2408_14557.sub_two_dvd_two_mul_pow_sub_one`,
  `Papers.arxiv_2408_14557.mooreBound_even_closed_eq`,
  `Papers.arxiv_2408_14557.sub_two_dvd_mul_pow_sub_two`,
  `Papers.arxiv_2408_14557.mooreBound_odd_closed_eq`.
- **Edge Moore tree & shared neighborhood helpers**:
  `Papers.arxiv_2408_14557.sum_card_inter_comm`,
  `Papers.arxiv_2408_14557.edist_symm_layer`,
  `Papers.arxiv_2408_14557.edge_moore_tree_even`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Section 4,
lines 483–549. Source discrepancies: closed forms with denominator `k - 2` require `3 ≤ k` (the
`mooreBound` forms hold for all `k ≥ 2`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

/-! ### 1. Signature Sum, Floor/Ceiling Bridges, and Closed-Form Moore Identities -/

section SignatureAndMoore

/-- Double counting incident edges of `g`-cycles at `u`: twice the number of `g`-cycles through
`u` equals the sum of `G.edgeCycleCountOfLength g s(u, w)` over all neighbors `w` of `u`. -/
theorem two_mul_vertexCycleCount_eq_sum_edgeCycleCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (g : ℕ) (u : V) :
    2 * vertexCycleCount G g u =
      ∑ w ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, w) := by
  classical
  have hrow : ∑ γ ∈ vertexCyclesOfLength G g u,
      ∑ w ∈ G.neighborFinset u, (if s(u, w) ∈ γ.edges then (1 : ℕ) else 0) =
      2 * vertexCycleCount G g u := by
    have hγ : ∀ γ ∈ vertexCyclesOfLength G g u,
        ∑ w ∈ G.neighborFinset u, (if s(u, w) ∈ γ.edges then (1 : ℕ) else 0) = 2 := by
      intro γ hγ
      rw [← Finset.card_filter,
        ← γ.card_edges_incident_of_mem ((mem_vertexCyclesOfLength G g u γ).mp hγ).2]
      refine Finset.card_bij (fun w _ ↦ s(u, w))
        (fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left u w⟩)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ (Sym2.eq_iff.mp heq).elim And.right fun ⟨huw, _⟩ ↦
          absurd huw ((mem_neighborFinset G u w₂).mp (Finset.mem_filter.mp hw₂).1).ne)
        (fun e he ↦ ?_)
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := (G.mem_edgeSet (v := a) (w := b)).mp (γ.edges_subset_edgeSet he.1)
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨b, Finset.mem_filter.mpr ⟨(mem_neighborFinset G u b).mpr hadj, he.1⟩, rfl⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨(mem_neighborFinset G u a).mpr hadj.symm,
          Sym2.eq_swap ▸ he.1⟩, Sym2.eq_swap⟩
    rw [Finset.sum_congr rfl hγ, Finset.sum_const, smul_eq_mul, mul_comm, ← vertexCycleCount_def]
  have hcol : ∑ w ∈ G.neighborFinset u,
      ∑ γ ∈ vertexCyclesOfLength G g u, (if s(u, w) ∈ γ.edges then (1 : ℕ) else 0) =
      ∑ w ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, w) :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [← Finset.card_filter, edgeCycleCountOfLength_def]; congr 1; ext γ
      simp only [Finset.mem_filter, mem_vertexCyclesOfLength, mem_edgeCyclesOfLength]
      exact ⟨fun ⟨⟨hlen, _⟩, hm⟩ ↦ ⟨hlen, hm⟩,
        fun ⟨hlen, hm⟩ ↦ ⟨⟨hlen, s(u, w), hm, Sym2.mem_mk_left u w⟩, hm⟩⟩
  rw [← hrow, Finset.sum_comm, hcol]

/-- Integer floor bridge: `((a / b : ℕ) : ℤ) = ⌊(a : ℚ) / (b : ℚ)⌋` for `0 < b`. -/
theorem nat_div_eq_int_floor_div {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℤ) = ⌊(a : ℚ) / (b : ℚ)⌋ := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  symm; rw [Int.floor_eq_iff, le_div_iff₀ hbQ, div_lt_iff₀ hbQ]
  have hlt : a < (a / b + 1) * b := by
    simpa [add_one_mul] using Nat.lt_div_mul_add (a := a) hb
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b, by exact_mod_cast hlt⟩

/-- Integer ceiling bridge: `(((a + b - 1) / b : ℕ) : ℤ) = ⌈(a : ℚ) / (b : ℚ)⌉` for `0 < b`. -/
theorem nat_ceil_div_eq_int_ceil_div {a b : ℕ} (hb : 0 < b) :
    (((a + b - 1) / b : ℕ) : ℤ) = ⌈(a : ℚ) / (b : ℚ)⌉ := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  symm; rw [Int.ceil_eq_iff, div_le_iff₀ hbQ, lt_div_iff₀ hbQ]
  have hle : a ≤ ((a + b - 1) / b) * b := by
    have := Nat.lt_div_mul_add (a := a + b - 1) hb; omega
  have hcast : (((((a + b - 1) / b : ℕ) : ℤ) - 1) * (b : ℤ)) < (a : ℤ) := by
    have hdm : ((a + b - 1) / b) * b ≤ a + b - 1 := Nat.div_mul_le_self _ b
    have h1 : (((a + b - 1) / b : ℕ) : ℤ) * (b : ℤ) ≤ (a : ℤ) + (b : ℤ) - 1 := by
      have : (((a + b - 1) / b * b : ℕ) : ℤ) ≤ ((a + b - 1 : ℕ) : ℤ) := by exact_mod_cast hdm
      rw [Nat.cast_mul] at this; omega
    linarith
  exact ⟨by exact_mod_cast hcast, by exact_mod_cast hle⟩

/-- In any `vgr(n, k, g, lam)`-graph, every vertex `u` has a neighbor `v` whose incident edge
`s(u, v)` lies on at most `⌊2 * lam / k⌋` girth-cycles. -/
theorem exists_edge_edgeCycleCount_le_floor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (u : V) :
    ∃ v ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, v) ≤ (2 * lam) / k := by
  have hk2 : 2 ≤ k := hG.two_le_degree
  have hcard : (G.neighborFinset u).card = k := by
    rw [card_neighborFinset_eq_degree, hG.isRegularOfDegree u]
  have hsum : ∑ w ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, w) = 2 * lam := by
    rw [← two_mul_vertexCycleCount_eq_sum_edgeCycleCount G g u, hG.vertexCycleCount_eq u]
  by_contra hno; push Not at hno
  have hge := Finset.sum_le_sum fun w hw ↦ Nat.succ_le_of_lt (hno w hw)
  rw [Finset.sum_const, hcard, smul_eq_mul, hsum, Nat.succ_eq_add_one, mul_add_one,
    mul_comm k] at hge
  have hlt := Nat.lt_div_mul_add (a := 2 * lam) (by omega : 0 < k)
  omega

/-- In any `vgr(n, k, g, lam)`-graph, there exists an edge `e ∈ G.edgeSet` lying on at most
`⌊2 * lam / k⌋` girth-cycles. -/
theorem exists_mem_edgeSet_edgeCycleCount_le_floor {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) :
    ∃ e ∈ G.edgeSet, G.edgeCycleCountOfLength g e ≤ (2 * lam) / k := by
  classical
  obtain ⟨u⟩ := hG.nonempty; obtain ⟨v, hv, hle⟩ := exists_edge_edgeCycleCount_le_floor hG u
  exact ⟨s(u, v), (mem_neighborFinset G u v).mp hv, hle⟩

/-- In any `vgr(n, k, g, lam)`-graph, every vertex `u` has a neighbor `v` whose incident edge
`s(u, v)` lies on at least `⌈2 * lam / k⌉` girth-cycles. -/
theorem exists_edge_ceil_le_edgeCycleCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (u : V) :
    ∃ v ∈ G.neighborFinset u, (2 * lam + k - 1) / k ≤ G.edgeCycleCountOfLength g s(u, v) := by
  have hk2 : 2 ≤ k := hG.two_le_degree
  have hcard : (G.neighborFinset u).card = k := by
    rw [card_neighborFinset_eq_degree, hG.isRegularOfDegree u]
  have hsum : ∑ w ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, w) = 2 * lam := by
    rw [← two_mul_vertexCycleCount_eq_sum_edgeCycleCount G g u, hG.vertexCycleCount_eq u]
  by_contra hno; push Not at hno
  have hle : ∑ w ∈ G.neighborFinset u, (G.edgeCycleCountOfLength g s(u, w) + 1) ≤
      ∑ _w ∈ G.neighborFinset u, ((2 * lam + k - 1) / k) :=
    Finset.sum_le_sum fun w hw ↦ Nat.succ_le_of_lt (hno w hw)
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, hcard, smul_eq_mul,
    smul_eq_mul, mul_one] at hle
  have hdm : k * ((2 * lam + k - 1) / k) ≤ 2 * lam + k - 1 := Nat.mul_div_le _ k
  omega

private lemma sub_two_mul_geom_sum {k h : ℕ} (hk : 3 ≤ k) :
    (k - 2) * ∑ i ∈ Finset.range h, (k - 1) ^ i = (k - 1) ^ h - 1 := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ (k - 1) ^ n := Nat.one_le_pow n (k - 1) (by omega)
    have h1 : (k - 2) * (k - 1) ^ n + (k - 1) ^ n = (k - 1) ^ (n + 1) := by
      rw [pow_succ', ← add_one_mul]; congr 1; omega
    omega

/-- Exact divisibility `k - 2 ∣ 2 * ((k - 1) ^ h - 1)` for `3 ≤ k`. -/
theorem sub_two_dvd_two_mul_pow_sub_one {k h : ℕ} (hk : 3 ≤ k) :
    k - 2 ∣ 2 * ((k - 1) ^ h - 1) :=
  ⟨2 * ∑ i ∈ Finset.range h, (k - 1) ^ i, by rw [← mul_left_comm, sub_two_mul_geom_sum hk]⟩

/-- Closed-form identity `mooreBound k (2 * h) = 2 * ((k - 1) ^ h - 1) / (k - 2)` for `3 ≤ k`. -/
theorem mooreBound_even_closed_eq {k h : ℕ} (hk : 3 ≤ k) :
    mooreBound k (2 * h) = 2 * ((k - 1) ^ h - 1) / (k - 2) := by
  rw [mooreBound_of_even k ⟨h, by ring⟩, mooreBoundEven_def,
    Nat.mul_div_right _ (by decide : 0 < 2)]
  have hmul : (k - 2) * (2 * ∑ i ∈ Finset.range h, (k - 1) ^ i) = 2 * ((k - 1) ^ h - 1) := by
    rw [← mul_left_comm, sub_two_mul_geom_sum hk]
  exact (Nat.div_eq_of_eq_mul_right (by omega : 0 < k - 2) hmul.symm).symm

/-- Exact divisibility `k - 2 ∣ k * (k - 1) ^ h - 2` for `3 ≤ k`. -/
theorem sub_two_dvd_mul_pow_sub_two {k h : ℕ} (hk : 3 ≤ k) :
    k - 2 ∣ k * (k - 1) ^ h - 2 := by
  refine ⟨1 + k * ∑ i ∈ Finset.range h, (k - 1) ^ i, ?_⟩
  rw [mul_add, mul_one, ← mul_left_comm, sub_two_mul_geom_sum hk,
    Nat.mul_sub_left_distrib, mul_one]
  have hk_le : k ≤ k * (k - 1) ^ h :=
    Nat.le_mul_of_pos_right k (Nat.one_le_pow h (k - 1) (by omega))
  omega

/-- Closed-form identity `mooreBound k (2 * h + 1) = (k * (k - 1) ^ h - 2) / (k - 2)` for
`3 ≤ k`. -/
theorem mooreBound_odd_closed_eq {k h : ℕ} (hk : 3 ≤ k) :
    mooreBound k (2 * h + 1) = (k * (k - 1) ^ h - 2) / (k - 2) := by
  rw [mooreBound_of_odd k ⟨h, rfl⟩, mooreBoundOdd_def, show (2 * h + 1 - 1) / 2 = h by omega]
  have hmul : (k - 2) * (1 + k * ∑ i ∈ Finset.range h, (k - 1) ^ i) = k * (k - 1) ^ h - 2 := by
    rw [mul_add, mul_one, ← mul_left_comm, sub_two_mul_geom_sum hk, Nat.mul_sub_left_distrib,
      mul_one]
    have hk_le : k ≤ k * (k - 1) ^ h :=
      Nat.le_mul_of_pos_right k (Nat.one_le_pow h (k - 1) (by omega))
    omega
  exact (Nat.div_eq_of_eq_mul_right (by omega : 0 < k - 2) hmul.symm).symm

end SignatureAndMoore

/-! ### 2. Edge-Rooted Moore Tree Structure at Even Girth -/

section EdgeMooreTree

/-- Double counting of edges between two finite vertex sets `s` and `t` in a locally finite simple
graph `G`. -/
theorem sum_card_inter_comm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (s t : Finset V) :
    ∑ x ∈ s, (G.neighborFinset x ∩ t).card = ∑ y ∈ t, (G.neighborFinset y ∩ s).card := by
  classical
  have hL : ∀ s' t' : Finset V, ∑ x ∈ s', (G.neighborFinset x ∩ t').card =
      ∑ x ∈ s', ∑ y ∈ t', (if G.Adj x y then 1 else 0) := fun s' t' ↦
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      exact Finset.sum_congr (by ext y; simp [Finset.mem_inter, mem_neighborFinset, and_comm])
        fun _ _ ↦ rfl
  rw [hL, hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]

/-- Along an edge `G.Adj u v` in a graph of even extended girth `2 * h`, any vertex `w` at
distance `d ≤ h - 1` from `u` has distance either `d + 1` or (when `1 ≤ d`) `d - 1` from `v`. -/
theorem edist_symm_layer {V : Type*} {G : SimpleGraph V} {u v w : V} {d h : ℕ}
    (hadj : G.Adj u v) (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) (hd : d ≤ h - 1)
    (hed : G.edist u w = (d : ℕ)) :
    G.edist v w = ((d + 1 : ℕ) : ℕ∞) ∨ (1 ≤ d ∧ G.edist v w = ((d - 1 : ℕ) : ℕ∞)) := by
  classical
  obtain ⟨p, hp, hplen⟩ := exists_path_of_edist_eq hed
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · left; have hwu : u = w := G.edist_eq_zero_iff.mp (by simpa using hed)
    rw [← hwu]; simpa using edist_eq_one_iff_adj.mpr hadj.symm
  · by_cases hsnd : p.snd = v
    · right; refine ⟨hdpos, le_antisymm ?_ ?_⟩
      · have := (p.tail.copy hsnd rfl).edist_le
        rwa [Walk.length_copy, Walk.length_tail, hplen] at this
      · have htri := G.edist_triangle (u := u) (v := v) (w := w)
        rw [hed, edist_eq_one_iff_adj.mpr hadj] at htri
        cases hv : G.edist v w with
        | top => exact le_top
        | coe m =>
          rw [hv] at htri
          exact Nat.cast_le.mpr (by
            have := Nat.cast_le.mp (htri.trans_eq (Nat.cast_add 1 m).symm); omega)
    · left; refine le_antisymm ?_ ?_
      · have htri := G.edist_triangle (u := v) (v := u) (w := w)
        rw [hed, edist_eq_one_iff_adj.mpr hadj.symm] at htri
        exact htri.trans_eq (by exact_mod_cast add_comm 1 d)
      · by_contra! hlt
        obtain ⟨r, _⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt (lt_of_lt_of_le hlt le_top))
        obtain ⟨q, hq, hqdist⟩ := r.reachable.exists_path_of_dist
        have hqlen : q.length ≤ d := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by
          rwa [hqdist, r.reachable.coe_dist_eq_edist]))
        have hu_not : u ∉ q.support := fun huq ↦ by
          have hpos : 0 < (q.takeUntil u huq).length :=
            Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hadj.ne')
          have hsum := congrArg Walk.length (q.take_spec huq); rw [Walk.length_append] at hsum
          have hle : d ≤ (q.dropUntil u huq).length :=
            Nat.cast_le.mp (hed ▸ (q.dropUntil u huq).edist_le)
          omega
        have heq := eq_of_isPath_of_add_lt ((Walk.cons_isPath_iff hadj q).mpr ⟨hq, hu_not⟩)
          hp hg (by rw [Walk.length_cons, hplen]; omega)
        exact hsnd (by simpa using congrArg Walk.snd heq.symm)

private lemma sphere_prev_nbrs_even {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k h : ℕ} (hh : 2 ≤ h)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) (u : V) :
    let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u x = m
    ∀ a ∈ S (h - 1), ∃ p ∈ S (h - 2), G.Adj a p ∧
      G.neighborFinset a ∩ S h = (G.neighborFinset a).erase p := by
  intro S a ha
  obtain ⟨_, _, _, hpar⟩ := sphere_structure (t := h - 1) (by omega) (by omega) hreg hg u
  have hno_adj : ∀ x ∈ S (h - 1), ∀ z ∈ S (h - 1), ¬ G.Adj x z := fun x hx z hz hadj ↦ by
    obtain ⟨px, hpx, hpxl⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp hx).2
    obtain ⟨pz, hpz, hpzl⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp hz).2
    have hc := cycle_of_disjoint_adj_paths hpx hpz (hpxl.trans hpzl.symm) hadj hg
      (by rw [hpxl]; omega) (by omega)
    have hlt : (px.append (Walk.cons hadj pz.reverse)).length < 2 * h := by
      simp [Walk.length_append, Walk.length_cons, Walk.length_reverse, hpxl, hpzl]; omega
    exact not_lt_of_ge (Nat.cast_le.mp (hg ▸ hc.egirth_le_length)) hlt
  obtain ⟨p, hp, hadj, hun⟩ := hpar a ha
  have hp_mem : p ∈ S (h - 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa [show h - 1 - 1 = h - 2 by omega] using (Finset.mem_filter.mp hp).2⟩
  refine ⟨p, hp_mem, hadj, ?_⟩
  ext w; simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
  refine ⟨fun ⟨hw, hwS⟩ ↦ ⟨fun hwp ↦ ?_, hw⟩, fun ⟨hne, hw⟩ ↦ ⟨hw, ?_⟩⟩
  · have h1 := (Finset.mem_filter.mp hp_mem).2; have h2 := (Finset.mem_filter.mp hwS).2
    rw [← hwp, h2] at h1; exact absurd (Nat.cast_injective h1) (by omega)
  · have htri := G.edist_triangle (u := u) (v := a) (w := w)
    rw [(Finset.mem_filter.mp ha).2, edist_eq_one_iff_adj.mpr hw] at htri
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm
      (htri.trans_eq (by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ h))) ?_⟩
    by_contra! hlt
    have hle' : G.edist u w ≤ ((h - 1 : ℕ) : ℕ∞) := by
      cases h1 : G.edist u w with
      | top => rw [h1] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe d => rw [h1] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
    rcases lt_or_eq_of_le hle' with hlt' | heq'
    · exact hne (hun w hw hlt')
    · exact hno_adj a ha w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'⟩) hw

private lemma edgeCycleCount_even_eq_card_crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℕ} (hh : 2 ≤ h)
    (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) {u v : V} (hadj : G.Adj u v) :
    let Du := Finset.univ.filter fun w : V ↦
      G.edist u w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v w = (h : ℕ)
    let Dv := Finset.univ.filter fun w : V ↦
      G.edist v w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u w = (h : ℕ)
    G.edgeCycleCountOfLength (2 * h) s(u, v) = ∑ a ∈ Du, (G.neighborFinset a ∩ Dv).card := by
  intro Du Dv
  let E : Finset (V × V) := (Du ×ˢ Dv).filter fun p ↦ G.Adj p.1 p.2
  have hE_sum : #E = ∑ a ∈ Du, (G.neighborFinset a ∩ Dv).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext b
    simp [Finset.mem_inter, mem_neighborFinset, and_comm]
  let R : SimpleCycle G → V × V → Prop := fun γ p ↦ s(p.1, p.2) ∈ γ.edges
  have hrot : ∀ γ ∈ G.edgeCyclesOfLength (2 * h) s(u, v),
      ∃ (c : G.Walk u u) (hc : c.IsCycle), c.length = 2 * h ∧ c.getVert 1 = v ∧
        SimpleCycle.ofWalk c hc = γ := fun γ hγ ↦ by
    obtain ⟨hlen, huv⟩ := (mem_edgeCyclesOfLength G (2 * h) s(u, v) γ).mp hγ
    obtain ⟨c₀, hc₀, hlen₀, rfl⟩ := exists_walk_at_of_mem_vertexCyclesOfLength
      ((mem_vertexCyclesOfLength G (2 * h) u γ).mpr ⟨hlen, s(u, v), huv, Sym2.mem_mk_left u v⟩)
    rw [SimpleCycle.mem_edges_ofWalk_iff] at huv
    obtain ⟨i, hi, hei⟩ := mem_edges_iff_exists_getVert.mp huv
    have hp := hc₀.isPath_take (n := 2 * h - 1) (by omega)
    rcases Sym2.mem_iff.mp (hei ▸ Sym2.mem_mk_left u v) with hi0 | hi1
    · have hi_eq : i = 0 := (hp.getVert_eq_start_iff (by rw [Walk.take_length, hlen₀]; omega)).mp
        (by rw [Walk.take_getVert, Nat.min_eq_right (by omega)]; exact hi0.symm)
      subst hi_eq; rw [Walk.getVert_zero] at hei
      exact ⟨c₀, hc₀, hlen₀, (Sym2.eq_iff.mp hei).elim (fun h' ↦ h'.2.symm)
        (fun h' ↦ absurd h'.2 hadj.ne'), rfl⟩
    · have hi_eq : i + 1 = 2 * h := by
        by_contra hne
        have hlt : i + 1 ≤ 2 * h - 1 := by omega
        have := (hp.getVert_eq_start_iff (i := i + 1)
          (by rw [Walk.take_length, hlen₀]; omega)).mp
          (by rw [Walk.take_getVert, Nat.min_eq_right hlt]; exact hi1.symm)
        omega
      have hi_val : i = 2 * h - 1 := by omega
      have hgv : c₀.getVert (i + 1) = u := by rw [hi_eq, ← hlen₀, Walk.getVert_length]
      rw [hgv, hi_val] at hei
      refine ⟨c₀.reverse, hc₀.reverse, by rw [Walk.length_reverse, hlen₀], ?_,
        SimpleCycle.ofWalk_reverse c₀ hc₀⟩
      rw [Walk.getVert_reverse, hlen₀]
      exact (Sym2.eq_iff.mp hei).elim (fun h' ↦ absurd h'.2 hadj.ne') (fun h' ↦ h'.2.symm)
  have hc_edist : ∀ {c : G.Walk u u} (hc : c.IsCycle), c.length = 2 * h → c.getVert 1 = v →
      ∀ j ≤ 2 * h, G.edist u (c.getVert j) = ((min j (2 * h - j) : ℕ) : ℕ∞) ∧
        (1 ≤ j → G.edist v (c.getVert j) = ((min (j - 1) (2 * h + 1 - j) : ℕ) : ℕ∞)) := by
    intro c hc hlen hv1 j hj
    refine ⟨?_, fun hj1 ↦ ?_⟩
    · by_cases hjh : j ≤ h
      · rw [Nat.min_eq_left (by omega)]; exact edist_getVert_eq_of_isCycle hc hlen hg (by omega)
      · rw [Nat.min_eq_right (by omega),
          show c.getVert j = c.getVert (2 * h - (2 * h - j)) by congr 1; omega]
        exact edist_getVert_sub_eq_of_isCycle hc hlen hg (by omega)
    · cases hc_eq : c with
      | nil => exact (hc.ne_nil hc_eq).elim
      | @cons _ w _ hadj_uw q =>
        have hwv : w = v := by simpa [hc_eq] using hv1
        subst hwv
        have hqlen : q.length = 2 * h - 1 := by
          have := congrArg Walk.length hc_eq; rw [Walk.length_cons] at this; omega
        have hvc : w ∈ (Walk.cons hadj_uw q).support := by simp [Walk.support_cons]
        let c' : G.Walk w w := q.append (Walk.cons hadj_uw .nil)
        have hc'_rot : c' = (Walk.cons hadj_uw q).rotate w hvc := by
          have htake : (Walk.cons hadj_uw q).takeUntil w hvc = Walk.cons hadj_uw .nil := by
            simp [Walk.takeUntil_cons, hadj_uw.ne]
          have hdrop : (Walk.cons hadj_uw q).dropUntil w hvc = q := by
            simp [Walk.dropUntil, hadj_uw.ne]
          dsimp only [c']; rw [Walk.rotate, hdrop, htake]
        have hc' : c'.IsCycle := hc'_rot ▸ (hc_eq ▸ hc).rotate hvc
        have hlen' : c'.length = 2 * h := by
          simp [c', Walk.length_append, Walk.length_cons, hqlen]; omega
        have hrot_gv : ∀ t ≤ 2 * h - 1, c'.getVert t = (Walk.cons hadj_uw q).getVert (t + 1) := by
          intro t ht; rw [Walk.getVert_cons_succ]; dsimp only [c']; rw [Walk.getVert_append]
          by_cases htq : t < q.length
          · simp [htq]
          · have ht_eq : t = q.length := by omega
            simp [ht_eq, Walk.getVert_length]
        by_cases hjh : j ≤ h + 1
        · rw [Nat.min_eq_left (by omega),
            show (Walk.cons hadj_uw q).getVert j = c'.getVert (j - 1) by
              rw [hrot_gv (j - 1) (by omega), show j - 1 + 1 = j by omega]]
          exact edist_getVert_eq_of_isCycle hc' hlen' hg (by omega)
        · rw [Nat.min_eq_right (by omega), show (Walk.cons hadj_uw q).getVert j =
              c'.getVert (2 * h - (2 * h + 1 - j)) by
            rw [hrot_gv (2 * h - (2 * h + 1 - j)) (by omega)]; congr 1; omega]
          exact edist_getVert_sub_eq_of_isCycle hc' hlen' hg (by omega)
  have huniq_edge : ∀ {c : G.Walk u u} (hc : c.IsCycle), c.length = 2 * h → c.getVert 1 = v →
      ∀ p ∈ E, R (SimpleCycle.ofWalk c hc) p → p = (c.getVert (h + 1), c.getVert h) := by
    rintro c hc hlen hv1 ⟨a, b⟩ hp hR
    dsimp only [R] at hR; rw [SimpleCycle.mem_edges_ofWalk_iff] at hR
    obtain ⟨j, hj, hej⟩ := mem_edges_iff_exists_getVert.mp hR
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
    have hfind : ∀ k ≤ 2 * h,
        (G.edist u (c.getVert k) = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v (c.getVert k) = (h : ℕ) →
          k = h + 1) ∧
        (G.edist v (c.getVert k) = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u (c.getVert k) = (h : ℕ) →
          k = h) := fun k hk ↦ by
      obtain ⟨hdu, hdv⟩ := hc_edist hc hlen hv1 k hk
      have hk1 : G.edist u (c.getVert k) ≠ 0 → 1 ≤ k := fun hne ↦ by
        by_contra hk0; have rfl' : k = 0 := by omega
        exact hne (by rw [rfl', Walk.getVert_zero, SimpleGraph.edist_self])
      refine ⟨fun ⟨hu', hv'⟩ ↦ ?_, fun ⟨hv', hu'⟩ ↦ ?_⟩
      · have h1 := Nat.cast_injective (hdu.symm.trans hu')
        have h2 := Nat.cast_injective
          ((hdv (hk1 (by rw [hu']; exact_mod_cast (by omega : h - 1 ≠ 0)))).symm.trans hv')
        omega
      · have h1 := Nat.cast_injective (hdu.symm.trans hu')
        have h2 := Nat.cast_injective
          ((hdv (hk1 (by rw [hu']; exact_mod_cast (by omega : h ≠ 0)))).symm.trans hv')
        omega
    have ha_eq : a = c.getVert (h + 1) := by
      rcases Sym2.mem_iff.mp (hej ▸ Sym2.mem_mk_left a b) with rfl | rfl
      · rw [(hfind j (by omega)).1 ha]
      · rw [(hfind (j + 1) (by omega)).1 ha]
    have hb_eq : b = c.getVert h := by
      rcases Sym2.mem_iff.mp (hej ▸ Sym2.mem_mk_right a b) with rfl | rfl
      · rw [(hfind j (by omega)).2 hb]
      · rw [(hfind (j + 1) (by omega)).2 hb]
    exact Prod.ext ha_eq hb_eq
  rw [edgeCycleCountOfLength_def, ← hE_sum]
  refine card_eq_of_unique_rel (G.edgeCyclesOfLength (2 * h) s(u, v)) E R ?_ ?_
  · intro γ hγ; obtain ⟨c, hc, hlen, hv1, rfl⟩ := hrot γ hγ
    obtain ⟨hdu1, hdv1⟩ := hc_edist hc hlen hv1 (h + 1) (by omega)
    obtain ⟨hdu2, hdv2⟩ := hc_edist hc hlen hv1 h (by omega)
    refine ⟨(c.getVert (h + 1), c.getVert h), ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdu1]; congr 1; omega,
        by rw [hdv1 (by omega)]; congr 1; omega⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdv2 (by omega)]; congr 1; omega,
        by rw [hdu2]; congr 1; omega⟩⟩, (c.adj_getVert_succ (by omega)).symm⟩,
      (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (by
        simpa [Sym2.eq_swap] using getVert_mem_edges (p := c) (i := h) (by omega))⟩,
      fun p ⟨hpE, hpR⟩ ↦ huniq_edge hc hlen hv1 p hpE hpR⟩
  · rintro ⟨a, b⟩ hp
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
    have hadj_ab : G.Adj a b := (Finset.mem_filter.mp hp).2
    obtain ⟨p, hp_path, hplen⟩ := exists_path_of_edist_eq ha.1
    obtain ⟨q, hq_path, hqlen⟩ := exists_path_of_edist_eq hb.1
    have hdisj : p.support.Disjoint q.support := by
      rw [List.disjoint_left]; intro z hzp hzq
      have hu_not_q : u ∉ (q.takeUntil z hzq).support := fun huq ↦ by
        have huq' : u ∈ q.support := (q.isSubwalk_takeUntil hzq).support_subset huq
        have hsum := congrArg Walk.length (q.take_spec huq'); rw [Walk.length_append] at hsum
        have hpos' : 0 < (q.takeUntil u huq').length :=
          Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hadj.ne')
        have hle : h ≤ (q.dropUntil u huq').length :=
          Nat.cast_le.mp (hb.2 ▸ (q.dropUntil u huq').edist_le)
        omega
      have heq := eq_of_isPath_of_add_lt ((Walk.cons_isPath_iff hadj _).mpr
        ⟨hq_path.takeUntil hzq, hu_not_q⟩) (hp_path.takeUntil hzp) hg (by
          have := p.length_takeUntil_le_length hzp; have := q.length_takeUntil_le_length hzq
          rw [Walk.length_cons]; omega)
      have hv_in_p : v ∈ p.support := (p.isSubwalk_takeUntil hzp).support_subset
        (heq ▸ by simp [Walk.support_cons])
      have hsum := congrArg Walk.length (p.take_spec hv_in_p); rw [Walk.length_append] at hsum
      have hpos' : 0 < (p.takeUntil v hv_in_p).length :=
        Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hadj.ne)
      have hle : h ≤ (p.dropUntil v hv_in_p).length :=
        Nat.cast_le.mp (ha.2 ▸ (p.dropUntil v hv_in_p).edist_le)
      omega
    let w1 : G.Walk u b := Walk.cons hadj q
    let w2 : G.Walk b u := Walk.cons hadj_ab.symm p.reverse
    have hw1 : w1.IsPath := (Walk.cons_isPath_iff hadj q).mpr
      ⟨hq_path, fun huq ↦ hdisj p.start_mem_support huq⟩
    have hw2 : w2.IsPath := (Walk.cons_isPath_iff hadj_ab.symm p.reverse).mpr
      ⟨hp_path.reverse, fun hbp ↦
        hdisj (List.mem_reverse.mp (Walk.support_reverse p ▸ hbp)) q.end_mem_support⟩
    have htail_disj : w1.support.tail.Disjoint w2.support.tail := by
      rw [List.disjoint_left]; intro z hz1 hz2
      simp only [w1, w2, Walk.support_cons, List.tail_cons, Walk.support_reverse,
        List.mem_reverse] at hz1 hz2
      exact hdisj hz2 hz1
    have hc : (w1.append w2).IsCycle := hw1.isCycle_append hw2 htail_disj
      (Or.inl (by simp [w1, hqlen]; omega))
    have hclen : (w1.append w2).length = 2 * h := by
      simp [w1, w2, Walk.length_append, Walk.length_cons, Walk.length_reverse, hplen, hqlen]; omega
    let γ := SimpleCycle.ofWalk (w1.append w2) hc
    have hγ : γ ∈ G.edgeCyclesOfLength (2 * h) s(u, v) :=
      (mem_edgeCyclesOfLength G (2 * h) s(u, v) γ).mpr ⟨by rw [SimpleCycle.length_ofWalk, hclen],
        (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (by simp [w1])⟩
    have hR : R γ (a, b) := (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (by
      simp [w2, Walk.edges_append, Sym2.eq_swap])
    refine ⟨γ, ⟨hγ, hR⟩, fun γ' ⟨hγ', hR'⟩ ↦ ?_⟩
    obtain ⟨c₁, hc₁, hlen₁, hv₁, rfl⟩ := hrot γ' hγ'
    obtain ⟨c₂, hc₂, hlen₂, hv₂, hγ_eq⟩ := hrot γ hγ
    have hp₁ := huniq_edge hc₁ hlen₁ hv₁ (a, b) hp hR'
    have hp₂ := huniq_edge hc₂ hlen₂ hv₂ (a, b) hp (hγ_eq.symm ▸ hR)
    have ha_eq : c₁.getVert (h + 1) = c₂.getVert (h + 1) :=
      (Prod.mk.inj hp₁).1.symm.trans (Prod.mk.inj hp₂).1
    have hb_eq : c₁.getVert h = c₂.getVert h :=
      (Prod.mk.inj hp₁).2.symm.trans (Prod.mk.inj hp₂).2
    have hce : c₁ = c₂ := by
      have hmid : ∀ j, 1 < j → j < 2 * h - (h - 1) → c₁.getVert j = c₂.getVert j := by
        intro j hj1 hj2
        by_cases hjh : j ≤ h
        · have hsnd1 : c₁.getVert 1 = c₂.getVert 1 := hv₁.trans hv₂.symm
          have hd1 := (hc₁.isPath_take (n := h) (by omega)).drop 1
          have hd2 := (hc₂.isPath_take (n := h) (by omega)).drop 1
          have hst : (c₁.take h).getVert 1 = (c₂.take h).getVert 1 := by
            rw [Walk.take_getVert, Walk.take_getVert, Nat.min_eq_right (by omega)]; exact hsnd1
          have hdrop := eq_of_isPath_of_add_lt ((Walk.isPath_copy _ hst hb_eq).mpr hd1) hd2 hg (by
            rw [Walk.length_copy, Walk.drop_length, Walk.drop_length, Walk.take_length,
              Walk.take_length, hlen₁, hlen₂]; omega)
          have hcp : ∀ {x y x' y' : V} (r : G.Walk x y) (hx : x = x') (hy : y = y') (k : ℕ),
              (r.copy hx hy).getVert k = r.getVert k := fun _ hx hy _ ↦ by subst hx hy; rfl
          have h1 := congrArg (fun r : G.Walk ((c₂.take h).getVert 1) (c₂.getVert h) ↦
            r.getVert (j - 1)) hdrop
          simpa only [hcp, Walk.drop_getVert, show 1 + (j - 1) = j by omega,
            Walk.take_getVert, Nat.min_eq_right hjh] using h1
        · omega
      exact eq_of_isCycle_getVert_mid hc₁ hc₂ hlen₁ hlen₂ hg (r := 1) (s := h - 1)
        (by omega) (by omega) (by omega) (hv₁.trans hv₂.symm)
        (by simpa [show 2 * h - (h - 1) = h + 1 by omega] using ha_eq) hmid
    rw [← hγ_eq]; subst hce; rfl

/-- Edge-rooted Moore tree structure for a finite `k`-regular graph `G` of even girth `2 * h`
(`2 ≤ h`) along an edge `G.Adj u v`: layer sizes, disjoint tree `T` of size `mooreBound k (2 * h)`,
cross-edge count equal to `G.edgeCycleCountOfLength (2 * h) s(u, v)`, and exact boundary degree
equations into `Finset.univ \ T` and `M := S_h(u) \ D_v(h - 1)`. -/
theorem edge_moore_tree_even {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k h : ℕ} (hh : 2 ≤ h)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = ((2 * h : ℕ) : ℕ∞))
    {u v : V} (hadj : G.Adj u v) :
    let Du := fun d : ℕ ↦ Finset.univ.filter fun w : V ↦
      G.edist u w = (d : ℕ) ∧ G.edist v w = ((d + 1 : ℕ) : ℕ∞)
    let Dv := fun d : ℕ ↦ Finset.univ.filter fun w : V ↦
      G.edist v w = (d : ℕ) ∧ G.edist u w = ((d + 1 : ℕ) : ℕ∞)
    let T := (Finset.range h).biUnion Du ∪ (Finset.range h).biUnion Dv
    let M := (Finset.univ.filter fun w : V ↦ G.edist u w = (h : ℕ)) \ Dv (h - 1)
    (∀ d < h, #(Du d) = (k - 1) ^ d ∧ #(Dv d) = (k - 1) ^ d) ∧
    #T = mooreBound k (2 * h) ∧
    M ⊆ Finset.univ \ T ∧
    (∀ a ∈ Du (h - 1),
      (G.neighborFinset a ∩ Dv (h - 1)).card + (G.neighborFinset a ∩ (Finset.univ \ T)).card =
        k - 1 ∧
      G.neighborFinset a ∩ (Finset.univ \ T) = G.neighborFinset a ∩ M) ∧
    (∀ b ∈ Dv (h - 1),
      (G.neighborFinset b ∩ Du (h - 1)).card + (G.neighborFinset b ∩ (Finset.univ \ T)).card =
        k - 1) ∧
    G.edgeCycleCountOfLength (2 * h) s(u, v) =
      ∑ a ∈ Du (h - 1), (G.neighborFinset a ∩ Dv (h - 1)).card := by
  intro Du Dv T M
  have hk2 : 2 ≤ k := (obs_mooreBound hreg hg).2.1
  let Su := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u x = m
  let Sv := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist v x = m
  obtain ⟨_, hSu_card, _, _⟩ := sphere_structure (t := h - 1) (by omega) (by omega) hreg hg u
  obtain ⟨_, hSv_card, _, _⟩ := sphere_structure (t := h - 1) (by omega) (by omega) hreg hg v
  have hpart : ∀ {x y : V} (hxy : G.Adj x y) (d : ℕ), 1 ≤ d → d ≤ h - 1 →
      (Finset.univ.filter fun w : V ↦ G.edist x w = (d : ℕ)) =
        (Finset.univ.filter fun w : V ↦
          G.edist x w = (d : ℕ) ∧ G.edist y w = ((d + 1 : ℕ) : ℕ∞)) ∪
        (Finset.univ.filter fun w : V ↦
          G.edist y w = ((d - 1 : ℕ) : ℕ∞) ∧ G.edist x w = ((d - 1 + 1 : ℕ) : ℕ∞)) ∧
      Disjoint (Finset.univ.filter fun w : V ↦
          G.edist x w = (d : ℕ) ∧ G.edist y w = ((d + 1 : ℕ) : ℕ∞))
        (Finset.univ.filter fun w : V ↦
          G.edist y w = ((d - 1 : ℕ) : ℕ∞) ∧ G.edist x w = ((d - 1 + 1 : ℕ) : ℕ∞)) :=
    fun hxy d hd1 hdh ↦ ⟨by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        show d - 1 + 1 = d by omega]
      refine ⟨fun hed ↦ ?_, fun h' ↦ h'.elim And.left And.right⟩
      rcases edist_symm_layer hxy hg hdh hed with h1 | ⟨_, h2⟩
      · exact Or.inl ⟨hed, h1⟩
      · exact Or.inr ⟨h2, hed⟩,
      Finset.disjoint_left.mpr fun w h1 h2 ↦ by
        have := Nat.cast_injective
          ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.1); omega⟩
  have hD_card : ∀ d < h, #(Du d) = (k - 1) ^ d ∧ #(Dv d) = (k - 1) ^ d := by
    intro d; induction d with
    | zero =>
      intro _
      have h0 : ∀ {x y : V} (hxy : G.Adj x y),
          (Finset.univ.filter fun w : V ↦
            G.edist x w = ((0 : ℕ) : ℕ∞) ∧ G.edist y w = ((0 + 1 : ℕ) : ℕ∞)) = {x} :=
        fun hxy ↦ by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
            edist_eq_zero_iff, Finset.mem_singleton]
          exact ⟨fun h' ↦ h'.1.symm, fun h' ↦ ⟨h'.symm, by
            subst h'; simpa using edist_eq_one_iff_adj.mpr hxy.symm⟩⟩
      exact ⟨by dsimp only [Du]; rw [h0 hadj, Finset.card_singleton, pow_zero],
        by dsimp only [Dv]; rw [h0 hadj.symm, Finset.card_singleton, pow_zero]⟩
    | succ d ih =>
      intro hd; obtain ⟨ihu, ihv⟩ := ih (by omega)
      obtain ⟨hpu, hdu⟩ := hpart hadj (d + 1) (Nat.succ_pos d) (by omega)
      obtain ⟨hpv, hdv⟩ := hpart hadj.symm (d + 1) (Nat.succ_pos d) (by omega)
      have hcu := congrArg Finset.card hpu
      rw [Finset.card_union_of_disjoint hdu, show d + 1 - 1 = d by omega] at hcu
      change #(Su (d + 1)) = #(Du (d + 1)) + #(Dv d) at hcu
      rw [hSu_card (d + 1) (Nat.succ_pos d) (by omega), Nat.add_sub_cancel, ihv] at hcu
      have hcv := congrArg Finset.card hpv
      rw [Finset.card_union_of_disjoint hdv, show d + 1 - 1 = d by omega] at hcv
      change #(Sv (d + 1)) = #(Dv (d + 1)) + #(Du d) at hcv
      rw [hSv_card (d + 1) (Nat.succ_pos d) (by omega), Nat.add_sub_cancel, ihu] at hcv
      have hmul : k * (k - 1) ^ d = (k - 1) ^ (d + 1) + (k - 1) ^ d := by
        rw [pow_succ', ← add_one_mul]; congr 1; omega
      exact ⟨by omega, by omega⟩
  have hT_card : #T = mooreBound k (2 * h) := by
    have hdisj_u : (Finset.range h : Set ℕ).PairwiseDisjoint Du := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
      exact hij (Nat.cast_injective ((Finset.mem_filter.mp h1).2.1.symm.trans
        (Finset.mem_filter.mp h2).2.1))
    have hdisj_v : (Finset.range h : Set ℕ).PairwiseDisjoint Dv := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
      exact hij (Nat.cast_injective ((Finset.mem_filter.mp h1).2.1.symm.trans
        (Finset.mem_filter.mp h2).2.1))
    have hdisj_uv : Disjoint ((Finset.range h).biUnion Du) ((Finset.range h).biUnion Dv) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      have h12 := Nat.cast_injective
        ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.2)
      have h21 := Nat.cast_injective
        ((Finset.mem_filter.mp hi).2.2.symm.trans (Finset.mem_filter.mp hj).2.1); omega
    rw [Finset.card_union_of_disjoint hdisj_uv, Finset.card_biUnion hdisj_u,
      Finset.card_biUnion hdisj_v,
      Finset.sum_congr rfl (fun i hi ↦ (hD_card i (Finset.mem_range.mp hi)).1),
      Finset.sum_congr rfl (fun i hi ↦ (hD_card i (Finset.mem_range.mp hi)).2),
      mooreBound_of_even k ⟨h, by ring⟩, mooreBoundEven_def,
      Nat.mul_div_right _ (by decide : 0 < 2), two_mul]
  have hM_sub : M ⊆ Finset.univ \ T := fun w hw ↦ by
    rw [Finset.mem_sdiff] at hw ⊢; refine ⟨Finset.mem_univ w, fun hwT ↦ ?_⟩
    have hedw : G.edist u w = (h : ℕ) := (Finset.mem_filter.mp hw.1).2
    rcases Finset.mem_union.mp hwT with h1 | h2
    · obtain ⟨d, hd, hwd⟩ := Finset.mem_biUnion.mp h1
      have := Nat.cast_injective ((Finset.mem_filter.mp hwd).2.1.symm.trans hedw)
      have := Finset.mem_range.mp hd; omega
    · obtain ⟨d, _, hwd⟩ := Finset.mem_biUnion.mp h2
      have := Nat.cast_injective ((Finset.mem_filter.mp hwd).2.2.symm.trans hedw)
      exact hw.2 ((by omega : d = h - 1) ▸ hwd)
  have hside : ∀ {u' v' : V} (hadj' : G.Adj u' v'),
      let Du' := fun d : ℕ ↦ Finset.univ.filter fun w : V ↦
        G.edist u' w = (d : ℕ) ∧ G.edist v' w = ((d + 1 : ℕ) : ℕ∞)
      let Dv' := fun d : ℕ ↦ Finset.univ.filter fun w : V ↦
        G.edist v' w = (d : ℕ) ∧ G.edist u' w = ((d + 1 : ℕ) : ℕ∞)
      let T' := (Finset.range h).biUnion Du' ∪ (Finset.range h).biUnion Dv'
      let M' := (Finset.univ.filter fun w : V ↦ G.edist u' w = (h : ℕ)) \ Dv' (h - 1)
      ∀ a ∈ Du' (h - 1),
        (G.neighborFinset a ∩ Dv' (h - 1)).card +
          (G.neighborFinset a ∩ (Finset.univ \ T')).card = k - 1 ∧
        G.neighborFinset a ∩ (Finset.univ \ T') = G.neighborFinset a ∩ M' := by
    intro u' v' hadj' Du' Dv' T' M' a ha
    have haS : a ∈ Finset.univ.filter fun x : V ↦ G.edist u' x = ((h - 1 : ℕ) : ℕ∞) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
    obtain ⟨p, hp, hadjp, hnbr⟩ := sphere_prev_nbrs_even hh hreg hg u' a haS
    have hSh_eq : (Finset.univ.filter fun w : V ↦ G.edist u' w = (h : ℕ)) = Dv' (h - 1) ∪ M' := by
      ext w; simp only [M', Dv', Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, show h - 1 + 1 = h by omega]; tauto
    have heq_M : G.neighborFinset a ∩ (Finset.univ \ T') = G.neighborFinset a ∩ M' := by
      ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hw, hwT⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hwM⟩ ↦ ⟨hw, fun hwT ↦ ?_⟩⟩
      · have hwp : w ≠ p := fun hEq ↦ hwT <| by
          have hp_ed := (Finset.mem_filter.mp hp).2
          rcases Nat.eq_zero_or_pos (h - 2) with h0 | hpos
          · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr
              (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩)
            · rw [hEq, hp_ed, h0]
            · have hpu' : u' = p := G.edist_eq_zero_iff.mp (by simpa [h0] using hp_ed)
              rw [hEq, ← hpu']; simpa using edist_eq_one_iff_adj.mpr hadj'.symm
          · rcases edist_symm_layer hadj' hg (d := h - 2) (by omega) hp_ed with h1 | ⟨_, h2⟩
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨h - 2, Finset.mem_range.mpr
                (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hp_ed, hEq ▸ h1⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h - 2 - 1,
                Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hEq ▸ h2, by rw [hEq, hp_ed]; congr 1; omega⟩⟩)
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hnbr.symm ▸
          Finset.mem_erase.mpr ⟨hwp, hw⟩)).2, fun hwDv ↦ hwT (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨h - 1, Finset.mem_range.mpr (by omega), hwDv⟩))⟩
      · have hedw : G.edist u' w = (h : ℕ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwM).1).2
        rcases Finset.mem_union.mp hwT with h1 | h2
        · obtain ⟨d, hd, hwd⟩ := Finset.mem_biUnion.mp h1
          have := Nat.cast_injective ((Finset.mem_filter.mp hwd).2.1.symm.trans hedw)
          have := Finset.mem_range.mp hd; omega
        · obtain ⟨d, _, hwd⟩ := Finset.mem_biUnion.mp h2
          have := Nat.cast_injective ((Finset.mem_filter.mp hwd).2.2.symm.trans hedw)
          exact (Finset.mem_sdiff.mp hwM).2 ((by omega : d = h - 1) ▸ hwd)
    refine ⟨?_, heq_M⟩
    rw [heq_M, ← Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, ← hSh_eq, hnbr,
      Finset.card_erase_of_mem ((mem_neighborFinset G a p).mpr hadjp),
      card_neighborFinset_eq_degree, hreg a]
  have hT_symm : (Finset.range h).biUnion Dv ∪ (Finset.range h).biUnion Du = T :=
    Finset.union_comm _ _
  have hlam : G.edgeCycleCountOfLength (2 * h) s(u, v) =
      ∑ a ∈ Du (h - 1), (G.neighborFinset a ∩ Dv (h - 1)).card := by
    simpa only [Du, Dv, show h - 1 + 1 = h by omega] using
      edgeCycleCount_even_eq_card_crossEdges hh hg hadj
  refine ⟨hD_card, hT_card, hM_sub, hside hadj, fun b hb ↦ ?_, hlam⟩
  have h := (hside hadj.symm b hb).1
  rwa [hT_symm] at h

end EdgeMooreTree

end Papers.arxiv_2408_14557
