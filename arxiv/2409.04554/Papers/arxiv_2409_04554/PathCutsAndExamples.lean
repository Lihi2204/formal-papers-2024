module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2409_04554.Network

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Simple-Path Consecutive-Ones Structure and Section 2 Examples

Consecutive-ones interval ordering of node cuts along simple paths, and Section 2 worked examples
(Example 1 and Example 3) for `arXiv:2409.04554v2` (*The Strength of Flow Refueling Location
Problem Formulations and an Extension to Cyclic Routing*) under standard Lean axioms. All
declarations reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `Network.exists_equiv_fin_ordConnected_walkCutFamily`,
  `FRLPDemand.exists_equiv_fin_ordConnected_aggCutFamily`: consecutive-ones interval ordering of
  node cuts along simple paths.
- `example1Network`, `example1_walkCutFamily_dest5`, `example2_aggCutFamily_dest5`,
  `example2_minimalCutFamily_dest5`, `example2InstanceDest5`,
  `example1_disaggIPFeasible_iff`, `example2_aggIPFeasible_iff`,
  `erratum_example1_dest_four_cut_mismatch`, `erratum_example2_card_strict_lt_prod`:
  5-node worked examples, explicit MIP constraint specializations, minimal cut reduction, and
  destination-4 / cut-cardinality counterexamples.

## Source correspondence

Formalizes simple-path cut structure and Section 2 examples from
`main.tex` (`arXiv:2409.04554v2`):

- Section 2: Example 1
  (`\label{example_disagg_node_cut_set}`, `main.tex:296-341`), Example 3
  (`\label{example_agg_node_cut_set}`, `main.tex:407-442`), minimal cut reduction
  (`main.tex:450-455`), and cut cardinality bound (`main.tex:446`).
- Section 2 (`main.tex:607-609`): simple-path consecutive-ones cut structure used in Lemma 7.

## Formalization Notes

See `README.md#formalization-notes` for the Example 1 destination-4 cut mismatch and the
Example 3 strict cut cardinality inequality `10 < 12`.
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Consecutive-ones structure of simple-path cut families -/

section SimplePathConsecutiveOnes

private lemma discrete_ivt_interval {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) ≤ f t + 1 ∧ f t ≤ f (t + 1) + 1)
    {y t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (hlo : min (f t₁) (f t₂) ≤ y) (hhi : y ≤ max (f t₁) (f t₂)) :
    ∃ t ∈ Set.Icc t₁ t₂, f t = y := by
  have hrec : ∀ k a b, a ≤ b → k = b - a → min (f a) (f b) ≤ y → y ≤ max (f a) (f b) →
      ∃ t ∈ Set.Icc a b, f t = y := by
    intro k
    induction k with
    | zero =>
      intro a b hab _ h1 h2
      rcases (by omega : a = b) with rfl
      simp only [min_self, max_self] at h1 h2
      exact ⟨a, ⟨le_rfl, le_rfl⟩, le_antisymm h1 h2⟩
    | succ k ih =>
      intro a b hab hk h1 h2
      rcases eq_or_ne (f a) y with rfl | hfa
      · exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩
      · rcases eq_or_ne (f (a + 1)) y with hy | hne
        · exact ⟨a + 1, ⟨by omega, by omega⟩, hy⟩
        · have hs := hstep a
          simp only [min_le_iff, le_max_iff] at h1 h2
          obtain ⟨t, ⟨ht1, ht2⟩, hft⟩ := ih (a + 1) b (by omega) (by omega)
            (by rw [min_le_iff]; omega) (by rw [le_max_iff]; omega)
          exact ⟨t, ⟨by omega, ht2⟩, hft⟩
  exact hrec (t₂ - t₁) t₁ t₂ h12 rfl hlo hhi

private lemma discrete_ivt_image_Icc {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) ≤ f t + 1 ∧ f t ≤ f (t + 1) + 1) {a b : ℕ} (hab : a ≤ b) :
    ∃ p₁ p₂ : ℕ, p₁ ≤ p₂ ∧ f '' Set.Icc a b = Set.Icc p₁ p₂ := by
  classical
  let img : Finset ℕ := (Finset.Icc a b).image f
  have himg_ne : img.Nonempty := ⟨f a, Finset.mem_image_of_mem f (Finset.left_mem_Icc.mpr hab)⟩
  refine ⟨img.min' himg_ne, img.max' himg_ne, img.min'_le _ (img.max'_mem _),
    Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    have hy : f t ∈ img := Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ht)
    exact ⟨img.min'_le _ hy, img.le_max' _ hy⟩
  · intro y hy
    obtain ⟨t₁, ht₁, hft₁⟩ := Finset.mem_image.mp (img.min'_mem himg_ne)
    obtain ⟨t₂, ht₂, hft₂⟩ := Finset.mem_image.mp (img.max'_mem himg_ne)
    rw [Finset.mem_Icc] at ht₁ ht₂
    rcases le_total t₁ t₂ with h12 | h21
    · have hlo : min (f t₁) (f t₂) ≤ y := by rw [hft₁]; exact min_le_of_left_le hy.1
      have hhi : y ≤ max (f t₁) (f t₂) := by rw [hft₂]; exact le_max_of_le_right hy.2
      obtain ⟨t, ht, hft⟩ := discrete_ivt_interval hstep h12 hlo hhi
      exact ⟨t, ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩, hft⟩
    · have hlo : min (f t₂) (f t₁) ≤ y := by rw [hft₁]; exact min_le_of_right_le hy.1
      have hhi : y ≤ max (f t₂) (f t₁) := by rw [hft₂]; exact le_max_of_le_left hy.2
      obtain ⟨t, ht, hft⟩ := discrete_ivt_interval hstep h21 hlo hhi
      exact ⟨t, ⟨le_trans ht₂.1 ht.1, le_trans ht.2 ht₁.2⟩, hft⟩

private def walkIdx (L t : ℕ) : ℕ :=
  if L = 0 then 0 else let p := t % (2 * L); if p ≤ L then p else 2 * L - p

private lemma walkIdx_le (L t : ℕ) : walkIdx L t ≤ L := by
  dsimp [walkIdx]; split_ifs with h0 hle
  · exact Nat.zero_le L
  · exact hle
  · have := Nat.mod_lt t (by omega : 0 < 2 * L); omega

private lemma walkIdx_step (L t : ℕ) :
    walkIdx L (t + 1) ≤ walkIdx L t + 1 ∧ walkIdx L t ≤ walkIdx L (t + 1) + 1 := by
  dsimp [walkIdx]
  by_cases h0 : L = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hmod_t := Nat.mod_lt t (by omega : 0 < 2 * L)
    have hm : (t + 1) % (2 * L) = (t % (2 * L) + 1) % (2 * L) := by simp [Nat.add_mod]
    by_cases hwrap : t % (2 * L) + 1 < 2 * L
    · rw [hm, Nat.mod_eq_of_lt hwrap]; split_ifs <;> omega
    · have htop : t % (2 * L) = 2 * L - 1 := by omega
      rw [hm, htop, show 2 * L - 1 + 1 = 2 * L by omega, Nat.mod_self]; split_ifs <;> omega

private lemma cyclicVert_roundTripArrowWalk_eq_walkIdx {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) (t : ℕ) :
    cyclicVert (net.roundTripArrowWalk w) t = w.getVert (walkIdx w.length t) := by
  by_cases h0 : w.length = 0
  · have hlen : (net.roundTripArrowWalk w).length = 0 := by
      rw [net.roundTripArrowWalk_length, h0, mul_zero]
    simp only [cyclicVert_def, walkIdx, hlen, h0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte,
      SimpleGraph.Walk.getVert_zero]
  · have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
    rw [← cyclicVert_mod_length, hcl]; simp only [walkIdx, h0, ↓reduceIte]
    split_ifs with hle
    · exact cyclicVert_roundTripArrowWalk_le net w hle
    · have hlt := Nat.mod_lt t (by omega : 0 < 2 * w.length)
      rw [show t % (2 * w.length) = w.length + (t % (2 * w.length) - w.length) by omega,
        cyclicVert_roundTripArrowWalk_add net w (by omega)]
      congr 1; omega

private lemma cycleCut_roundTrip_eq_image_Icc {V : Type*} (net : Network V) (d : ℝ)
    {o dest : V} (w : net.graph.Walk o dest) (i : Fin (net.roundTripArrowWalk w).length) :
    ∃ a b : ℕ, a ≤ b ∧
      ((cycleCut net.toDigraphNetwork d (net.roundTripArrowWalk w) i : Set V) =
        (fun t ↦ w.getVert (walkIdx w.length t)) '' Set.Icc a b ∨
      cycleCut net.toDigraphNetwork d (net.roundTripArrowWalk w) i = ∅) := by
  classical
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  let good : Finset ℕ := (Finset.range (2 * w.length)).filter fun m ↦
    cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w) (2 * w.length + i.1 - m)
      (2 * w.length + i.1 + 1) ≤ d
  by_cases hne : good.Nonempty
  · let M := good.max' hne
    have hM_mem := good.max'_mem hne
    have hM_lt : M < 2 * w.length := Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1
    have hM_le : cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w)
        (2 * w.length + i.1 - M) (2 * w.length + i.1 + 1) ≤ d :=
      (Finset.mem_filter.mp hM_mem).2
    have hgood_eq : ∀ m, m ∈ good ↔ m ≤ M := fun m ↦
      ⟨fun hm ↦ good.le_max' m hm, fun hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt hm hM_lt),
         (cyclicSegLen_mono_left net.toDigraphNetwork _ (by omega)).trans hM_le⟩⟩
    refine ⟨2 * w.length + i.1 - M, 2 * w.length + i.1, by omega, Or.inl ?_⟩
    ext v; simp only [Finset.mem_coe, mem_cycleCut_iff, Set.mem_image, Set.mem_Icc, hcl]
    constructor
    · rintro ⟨m, hm_lt, hm_le, rfl⟩
      have hmM := (hgood_eq m).mp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_le⟩)
      exact ⟨2 * w.length + i.1 - m, ⟨by omega, by omega⟩,
        (cyclicVert_roundTripArrowWalk_eq_walkIdx net w _).symm⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hm_good := (hgood_eq (2 * w.length + i.1 - t)).mpr (by omega)
      refine ⟨2 * w.length + i.1 - t, Finset.mem_range.mp (Finset.mem_filter.mp hm_good).1,
        (Finset.mem_filter.mp hm_good).2, ?_⟩
      rw [show 2 * w.length + i.1 - (2 * w.length + i.1 - t) = t by omega]
      exact cyclicVert_roundTripArrowWalk_eq_walkIdx net w t
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, 0, le_rfl, Or.inr ?_⟩
    ext v; simp only [mem_cycleCut_iff, Finset.notMem_empty, iff_false, hcl]
    rintro ⟨m, hm_lt, hm_le, -⟩
    have hm_mem : m ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_le⟩
    rw [hne] at hm_mem; exact Finset.notMem_empty m hm_mem

private lemma exists_fin_equiv_path {V : Type*} [Fintype V] {G : SimpleGraph V} {o dest : V}
    (w : G.Walk o dest) (hw : w.IsPath) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ k (_ : k ≤ w.length), (e (w.getVert k)).1 = k := by
  classical
  let f : Fin (w.length + 1) → V := fun k ↦ w.getVert k.1
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have h1 := w.getVert_eq_support_getElem (Nat.lt_succ_iff.mp k₁.2)
    have h2 := w.getVert_eq_support_getElem (Nat.lt_succ_iff.mp k₂.2)
    have hget : w.support[k₁.1]'(by rw [SimpleGraph.Walk.length_support]; exact k₁.2) =
        w.support[k₂.1]'(by rw [SimpleGraph.Walk.length_support]; exact k₂.2) :=
      h1.symm.trans (heq.trans h2)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw.support_nodup).mp hget)
  have hcard : w.length + 1 + Fintype.card ↥(Set.range f)ᶜ = Fintype.card V := by
    have hsum := Fintype.card_congr (Equiv.Set.sumCompl (Set.range f))
    rw [Fintype.card_sum, Fintype.card_congr (Equiv.ofInjective f hf_inj).symm,
      Fintype.card_fin] at hsum
    exact hsum
  let e : V ≃ Fin (Fintype.card V) :=
    ((Equiv.Set.sumCompl (Set.range f)).symm.trans
      ((Equiv.ofInjective f hf_inj).symm.sumCongr (Fintype.equivFin _))).trans
        (finSumFinEquiv.trans (finCongr hcard))
  refine ⟨e, fun k hk ↦ ?_⟩
  let kf : Fin (w.length + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hmem : w.getVert k ∈ Set.range f := ⟨kf, rfl⟩
  have hkf : (⟨w.getVert k, hmem⟩ : Set.range f) = (Equiv.ofInjective f hf_inj) kf := rfl
  simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hmem, Equiv.sumCongr_apply,
    Sum.map_inl]
  rw [hkf, Equiv.symm_apply_apply, finSumFinEquiv_apply_left]; rfl

/-- Along a simple path `w`, there is a linear relabeling `e : V ≃ Fin |V|` sending every cut
in `net.walkCutFamily d w` to an order-connected interval. -/
theorem Network.exists_equiv_fin_ordConnected_walkCutFamily {V : Type*} [Fintype V]
    (net : Network V) (d : ℝ) {o dest : V} (w : net.graph.Walk o dest) (hw : w.IsPath) :
    ∃ e : V ≃ Fin (Fintype.card V),
      ∀ T ∈ net.walkCutFamily d w, (e '' (T : Set V)).OrdConnected := by
  classical
  obtain ⟨e, he⟩ := exists_fin_equiv_path w hw
  refine ⟨e, fun T hT ↦ ?_⟩
  rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff] at hT
  rcases hT with ⟨_, rfl⟩ | ⟨_, i, rfl⟩
  · simpa using Set.ordConnected_singleton
  · obtain ⟨a, b, hab, hcut⟩ := cycleCut_roundTrip_eq_image_Icc net d w i
    rcases hcut with hcut | hcut
    · rw [hcut, Set.image_image]
      obtain ⟨p₁, p₂, _, himg⟩ := discrete_ivt_image_Icc (walkIdx_step w.length) hab
      have he_eq : ((fun t ↦ e (w.getVert (walkIdx w.length t))) '' Set.Icc a b) =
          (fun p ↦ e (w.getVert p)) '' Set.Icc p₁ p₂ := by
        rw [← himg, Set.image_image]
      rw [he_eq]
      have hp₂_le : p₂ ≤ w.length := by
        have hmem : p₂ ∈ Set.Icc p₁ p₂ := ⟨by omega, le_rfl⟩
        rw [← himg] at hmem
        obtain ⟨t, _, rfl⟩ := hmem
        exact walkIdx_le w.length t
      have hp_ord {p : ℕ} (h : p ∈ Set.Icc p₁ p₂) : p ≤ w.length := le_trans h.2 hp₂_le
      refine ⟨fun x hx y hy z hz ↦ ?_⟩
      obtain ⟨px, hpx, rfl⟩ := hx
      obtain ⟨py, hpy, rfl⟩ := hy
      dsimp only at hz
      have hz1 : px ≤ z.1 := by
        have h' := Fin.le_def.mp hz.1; rwa [he px (hp_ord hpx)] at h'
      have hz2 : z.1 ≤ py := by
        have h' := Fin.le_def.mp hz.2; rwa [he py (hp_ord hpy)] at h'
      refine ⟨z.1, ⟨le_trans hpx.1 hz1, le_trans hz2 hpy.2⟩, ?_⟩
      exact Fin.ext (he z.1 (le_trans hz2 (hp_ord hpy)))
    · rw [hcut]; simp [Set.ordConnected_empty]

/-- For a singleton simple-path demand (`q.paths = {r}`, `r.IsPath`), there is a linear
relabeling `e : V ≃ Fin |V|` making every cut in `q.aggCutFamily d` order-connected. -/
theorem FRLPDemand.exists_equiv_fin_ordConnected_aggCutFamily {V : Type*} [Fintype V]
    {net : Network V} (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest}
    (hq : q.paths = {r}) (hr : r.IsPath) :
    ∃ e : V ≃ Fin (Fintype.card V),
      ∀ T ∈ q.aggCutFamily d, (e '' (T : Set V)).OrdConnected := by
  rw [q.aggCutFamily_singleton d hq, FRLPDemand.disaggCutFamily_def]
  exact net.exists_equiv_fin_ordConnected_walkCutFamily d r hr

end SimplePathConsecutiveOnes

/-! ### 5-Node Worked Examples, Minimal Cuts, and MIP Specializations -/

section Examples12

/-- Boolean adjacency predicate for the 5-node diamond-tail network. -/
def example1Adj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3)

/-- Underlying 5-node undirected graph with diamond `{0, 1, 2, 3}` and tail `{3, 4}`. -/
def example1Graph : SimpleGraph (Fin 5) where
  Adj u v := example1Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Weighted 5-node network where all edges have length `d / 2`. -/
noncomputable def example1Network (d : ℝ) (hd : 0 ≤ d) : Network (Fin 5) where
  graph := example1Graph
  edgeLen u v := if example1Adj u v then d / 2 else 0
  edgeLen_symm := by
    have h : ∀ u v : Fin 5, example1Adj u v = example1Adj v u := by decide
    intro u v; simp only [h u v]
  edgeLen_nonneg := by intro u v; split_ifs <;> linarith

/-- Path `r₁ = (1, 2, 4, 5)` (`0 → 1 → 3 → 4` in 0-based `Fin 5`). -/
def example1Path1Dest5 (d : ℝ) (hd : 0 ≤ d) : (example1Network d hd).graph.Walk 0 4 :=
  .cons (v := 1) (by decide : example1Adj 0 1 = true)
    (.cons (v := 3) (by decide : example1Adj 1 3 = true)
      (.cons (v := 4) (by decide : example1Adj 3 4 = true) .nil))

/-- Path `r₂ = (1, 2, 3, 4, 5)` (`0 → 1 → 2 → 3 → 4` in 0-based `Fin 5`). -/
def example1Path2Dest5 (d : ℝ) (hd : 0 ≤ d) : (example1Network d hd).graph.Walk 0 4 :=
  .cons (v := 1) (by decide : example1Adj 0 1 = true)
    (.cons (v := 2) (by decide : example1Adj 1 2 = true)
      (.cons (v := 3) (by decide : example1Adj 2 3 = true)
        (.cons (v := 4) (by decide : example1Adj 3 4 = true) .nil)))

/-- Literal destination-4 path `r₁ = (1, 2, 4)` (`0 → 1 → 3` in 0-based `Fin 5`). -/
def example1Path1Dest4 (d : ℝ) (hd : 0 ≤ d) : (example1Network d hd).graph.Walk 0 3 :=
  .cons (v := 1) (by decide : example1Adj 0 1 = true)
    (.cons (v := 3) (by decide : example1Adj 1 3 = true) .nil)

private lemma roundTrip_vert_mem_of_walkCut {V : Type*} (net : Network V) {d : ℝ}
    {o dest : V} (w : net.graph.Walk o dest) {T : Finset V}
    (hT : T ∈ net.walkCutFamily d w) {v : V} (hv : v ∈ T) :
    v ∈ w.support := by
  rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff] at hT
  rcases hT with ⟨_, rfl⟩ | ⟨_, i, rfl⟩
  · rw [Finset.mem_singleton.mp hv]; exact w.start_mem_support
  · obtain ⟨m, _, _, rfl⟩ := mem_cycleCut_iff.mp hv
    have hm := cyclicVert_mem_vertices (net.roundTripArrowWalk w)
      ((net.roundTripArrowWalk w).length + i.1 - m)
    rw [net.roundTripArrowWalk_vertices, SimpleGraph.Walk.support_append] at hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact h1
    · exact List.mem_reverse.mp (SimpleGraph.Walk.support_reverse w ▸ List.mem_of_mem_tail h2)

/-- With literal destination 4 (`3 : Fin 5`) on path `(1, 2, 4)`, the node set `{4, 5}` (`{3, 4}`)
never appears in `walkCutFamily`. -/
theorem erratum_example1_dest_four_cut_mismatch {d : ℝ} (hd : 0 ≤ d) :
    ({3, 4} : Finset (Fin 5)) ∉
      (example1Network d hd).walkCutFamily d (example1Path1Dest4 d hd) := by
  intro hmem
  have h4 : (4 : Fin 5) ∈ (example1Path1Dest4 d hd).support :=
    roundTrip_vert_mem_of_walkCut _ _ hmem (by decide)
  have hsup : (example1Path1Dest4 d hd).support = [0, 1, 3] := rfl
  rw [hsup] at h4
  revert h4; decide

private lemma cyclicSegLen_eq_mul_half {V : Type*} {net : Network V} {d : ℝ}
    {o dest : V} (w : net.graph.Walk o dest) (hw : 0 < w.length)
    (hstep : ∀ k < w.length, net.edgeLen (w.getVert k) (w.getVert (k + 1)) = d / 2)
    (a b : ℕ) :
    cyclicSegLen net.toDigraphNetwork (net.roundTripArrowWalk w) a b =
      ((b - a : ℕ) : ℝ) * (d / 2) := by
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  have hall (t : ℕ) : cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) t = d / 2 := by
    rw [← cyclicStepLen_mod_length, hcl]
    have hlt := Nat.mod_lt t (by omega : 0 < 2 * w.length)
    by_cases hfwd : t % (2 * w.length) < w.length
    · rw [cyclicStepLen_roundTripArrowWalk_lt net w hfwd]; exact hstep _ hfwd
    · have hsub : t % (2 * w.length) - w.length < w.length := by omega
      rw [show t % (2 * w.length) = w.length + (t % (2 * w.length) - w.length) by omega,
        cyclicStepLen_roundTripArrowWalk_add_lt net w hsub,
        show w.length - (t % (2 * w.length) - w.length) =
          w.length - (t % (2 * w.length) - w.length) - 1 + 1 by omega]
      exact hstep _ (by omega)
  rw [cyclicSegLen_def]; simp_rw [hall]; rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private lemma cycleCut_eq_pair_of_half {V : Type*} [DecidableEq V] {net : Network V}
    {d : ℝ} (hd : 0 < d) {o dest : V} (w : net.graph.Walk o dest) (hw : 1 ≤ w.length)
    (hstep : ∀ k < w.length, net.edgeLen (w.getVert k) (w.getVert (k + 1)) = d / 2)
    (i : Fin (net.roundTripArrowWalk w).length) :
    cycleCut net.toDigraphNetwork d (net.roundTripArrowWalk w) i =
      {cyclicVert (net.roundTripArrowWalk w) ((net.roundTripArrowWalk w).length + i.1),
       cyclicVert (net.roundTripArrowWalk w) ((net.roundTripArrowWalk w).length + i.1 - 1)} := by
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  ext v; simp only [mem_cycleCut_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, _, hseg, rfl⟩
    rw [cyclicSegLen_eq_mul_half w (by omega) hstep,
      show (net.roundTripArrowWalk w).length + i.1 + 1 -
        ((net.roundTripArrowWalk w).length + i.1 - m) = m + 1 by omega] at hseg
    have hm1 : m ≤ 1 := by
      by_contra hgt
      have hm2 : (3 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
      linarith [show d + d / 2 ≤ ((m + 1 : ℕ) : ℝ) * (d / 2) by nlinarith]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨0, by omega, ?_, by simp⟩
      rw [cyclicSegLen_eq_mul_half w (by omega) hstep,
        show (net.roundTripArrowWalk w).length + i.1 + 1 -
          ((net.roundTripArrowWalk w).length + i.1 - 0) = 1 by omega]
      push_cast; linarith
    · refine ⟨1, by omega, ?_, rfl⟩
      rw [cyclicSegLen_eq_mul_half w (by omega) hstep,
        show (net.roundTripArrowWalk w).length + i.1 + 1 -
          ((net.roundTripArrowWalk w).length + i.1 - 1) = 2 by omega]
      push_cast; linarith

private lemma walkCutFamily_eq_image_of_half {V : Type*} [DecidableEq V] {net : Network V}
    {d : ℝ} (hd : 0 < d) {o dest : V} (w : net.graph.Walk o dest) (hw : 1 ≤ w.length)
    (hstep : ∀ k < w.length, net.edgeLen (w.getVert k) (w.getVert (k + 1)) = d / 2) :
    net.walkCutFamily d w = (Finset.range (2 * w.length)).image fun i ↦
      {w.getVert (walkIdx w.length (2 * w.length + i)),
       w.getVert (walkIdx w.length (2 * w.length + i - 1))} := by
  have hcl : (net.roundTripArrowWalk w).length = 2 * w.length := net.roundTripArrowWalk_length w
  ext S; rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff, Finset.mem_image]
  have hc0 : (net.roundTripArrowWalk w).length ≠ 0 := by omega
  have hcpos : 0 < (net.roundTripArrowWalk w).length := by omega
  simp only [hc0, false_and, hcpos, true_and, false_or, Finset.mem_range]
  constructor
  · rintro ⟨⟨m, hm_lt⟩, rfl⟩
    refine ⟨m, hcl ▸ hm_lt, ?_⟩
    rw [cycleCut_eq_pair_of_half hd w hw hstep ⟨m, hm_lt⟩]; dsimp only
    rw [hcl, cyclicVert_roundTripArrowWalk_eq_walkIdx net w,
      cyclicVert_roundTripArrowWalk_eq_walkIdx net w]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, by omega⟩, ?_⟩
    rw [cycleCut_eq_pair_of_half hd w hw hstep ⟨k, by omega⟩]; dsimp only
    rw [hcl, cyclicVert_roundTripArrowWalk_eq_walkIdx net w,
      cyclicVert_roundTripArrowWalk_eq_walkIdx net w]

/-- On `example1Network` with destination node 5 (`4 : Fin 5`) and `0 < d`, path `(1, 2, 4, 5)`
has disaggregated cut family `{ {1, 2}, {2, 4}, {4, 5} }` (`{ {0, 1}, {1, 3}, {3, 4} }`). -/
theorem example1_walkCutFamily_dest5 {d : ℝ} (hd : 0 < d) :
    (example1Network d hd.le).walkCutFamily d (example1Path1Dest5 d hd.le) =
      {{0, 1}, {1, 3}, {3, 4}} := by
  let net := example1Network d hd.le; let w := example1Path1Dest5 d hd.le
  have hverts : ∀ k, w.getVert k = match k with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4 := fun k ↦ by
    rcases k with _ | _ | _ | k <;> rfl
  have hstep : ∀ k < w.length, net.edgeLen (w.getVert k) (w.getVert (k + 1)) = d / 2 := by
    intro k hk; change k < 3 at hk
    have hadj : example1Adj (w.getVert k) (w.getVert (k + 1)) = true := by
      rw [hverts, hverts]; interval_cases k <;> decide
    exact by dsimp [net, example1Network]; exact ite_eq_left hadj
  have hr6 : Finset.range (2 * 3) = {0, 1, 2, 3, 4, 5} := by decide
  rw [walkCutFamily_eq_image_of_half hd w (by rw [show w.length = 3 from rfl]; omega) hstep,
    show w.length = 3 from rfl, hr6]
  simp only [Finset.image_insert, Finset.image_singleton, hverts, walkIdx]; decide

/-- On `example1Network` with destination node 5 (`4 : Fin 5`) and `0 < d`, path
`(1, 2, 3, 4, 5)` has disaggregated cut family `{ {1, 2}, {2, 3}, {3, 4}, {4, 5} }`. -/
theorem example1_walkCutFamily_path2_dest5 {d : ℝ} (hd : 0 < d) :
    (example1Network d hd.le).walkCutFamily d (example1Path2Dest5 d hd.le) =
      {{0, 1}, {1, 2}, {2, 3}, {3, 4}} := by
  let net := example1Network d hd.le; let w := example1Path2Dest5 d hd.le
  have hverts : ∀ k, w.getVert k =
      match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4 := fun k ↦ by
    rcases k with _ | _ | _ | _ | k <;> rfl
  have hstep : ∀ k < w.length, net.edgeLen (w.getVert k) (w.getVert (k + 1)) = d / 2 := by
    intro k hk; change k < 4 at hk
    have hadj : example1Adj (w.getVert k) (w.getVert (k + 1)) = true := by
      rw [hverts, hverts]; interval_cases k <;> decide
    exact by dsimp [net, example1Network]; exact ite_eq_left hadj
  have hr8 : Finset.range (2 * 4) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [walkCutFamily_eq_image_of_half hd w (by rw [show w.length = 4 from rfl]; omega) hstep,
    show w.length = 4 from rfl, hr8]
  simp only [Finset.image_insert, Finset.image_singleton, hverts, walkIdx]; decide

/-- Single OD demand `q₁` from node 1 (`0`) to node 5 (`4`) on `example1Network` with paths
`{example1Path1Dest5, example1Path2Dest5}`. -/
noncomputable def example2DemandDest5 (d : ℝ) (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    FRLPDemand (example1Network d hd) where
  origin := 0
  dest := 4
  flow := flow
  flow_nonneg := hflow
  paths := {example1Path1Dest5 d hd, example1Path2Dest5 d hd}
  paths_nonempty := Finset.insert_nonempty _ _

private lemma example1Paths_ne {d : ℝ} (hd : 0 ≤ d) :
    example1Path1Dest5 d hd ≠ example1Path2Dest5 d hd := fun h ↦ by
  have hl := congrArg SimpleGraph.Walk.length h
  have h3 : (example1Path1Dest5 d hd).length = 3 := rfl
  have h4 : (example1Path2Dest5 d hd).length = 4 := rfl
  omega

private lemma aggCutFamilyOf_pair {V α : Type*} [DecidableEq V] [DecidableEq α] {a b : α}
    (hab : a ≠ b) (C : α → Finset (Finset V)) :
    aggCutFamilyOf {a, b} C = (C a).biUnion fun A ↦ (C b).image fun B ↦ A ∪ B := by
  classical
  ext S; rw [mem_aggCutFamilyOf_iff_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f a (Finset.mem_insert_self a {b}), hf a _, Finset.mem_image.mpr
      ⟨f b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hf b _, ?_⟩⟩
    ext v; simp
  · rintro ⟨A, hA, hB_ex⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB_ex
    refine ⟨fun r _ ↦ if r = a then A else B, fun r hr ↦ ?_, by ext v; simp [hab.symm]⟩
    rcases Finset.mem_insert.mp hr with rfl | hr2
    · simpa using hA
    · rcases Finset.mem_singleton.mp hr2 with rfl; simpa [hab.symm] using hB

/-- Exact 10-cut aggregated cut family of `example2DemandDest5`. -/
theorem example2_aggCutFamily_dest5 {d : ℝ} (hd : 0 < d) (flow : ℝ) (hflow : 0 ≤ flow) :
    (example2DemandDest5 d hd.le flow hflow).aggCutFamily d =
      {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 3},
       {1, 2, 3}, {1, 3, 4}, {1, 2, 3, 4}, {2, 3, 4}, {3, 4}} := by
  classical
  have hdis : (example2DemandDest5 d hd.le flow hflow).disaggCutFamily d =
      fun r ↦ (example1Network d hd.le).walkCutFamily d r :=
    funext fun r ↦ FRLPDemand.disaggCutFamily_def _ d r
  rw [FRLPDemand.aggCutFamily_def, hdis]; dsimp only [example2DemandDest5]
  rw [aggCutFamilyOf_pair (example1Paths_ne hd.le),
    example1_walkCutFamily_dest5 hd, example1_walkCutFamily_path2_dest5 hd]
  decide

/-- Inclusion-minimal cuts of `example2DemandDest5.aggCutFamily d` are precisely
`{ {0, 1}, {1, 2, 3}, {3, 4} }` (`{ {1, 2}, {2, 3, 4}, {4, 5} }` in 1-based indexing). -/
theorem example2_minimalCutFamily_dest5 {d : ℝ} (hd : 0 < d) (flow : ℝ) (hflow : 0 ≤ flow) :
    minimalCutFamily
        (((example2DemandDest5 d hd.le flow hflow).aggCutFamily d : Finset (Finset (Fin 5))) :
          Set (Finset (Fin 5))) =
      (({{0, 1}, {1, 2, 3}, {3, 4}} : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
  rw [example2_aggCutFamily_dest5 hd flow hflow]
  let C : Finset (Finset (Fin 5)) :=
    {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 3},
     {1, 2, 3}, {1, 3, 4}, {1, 2, 3, 4}, {2, 3, 4}, {3, 4}}
  have hfilt : C.filter (fun S ↦ ∀ T ∈ C, T ⊆ S → T = S) = {{0, 1}, {1, 2, 3}, {3, 4}} := by
    decide
  ext S
  rw [← hfilt, Finset.mem_coe, Finset.mem_filter, mem_minimalCutFamily_iff]
  simp [C]

/-- Duplicates in pairwise unions strictly reduce the aggregated cut count below the product on
`example2DemandDest5`: `|C^{agg}_q| = 10 < 12 = 3 * 4`. -/
theorem erratum_example2_card_strict_lt_prod {d : ℝ} (hd : 0 < d) (flow : ℝ) (hflow : 0 ≤ flow) :
    ((example2DemandDest5 d hd.le flow hflow).aggCutFamily d).card <
      ∏ r ∈ (example2DemandDest5 d hd.le flow hflow).paths,
        ((example2DemandDest5 d hd.le flow hflow).disaggCutFamily d r).card := by
  rw [example2_aggCutFamily_dest5 hd flow hflow]
  simp only [FRLPDemand.disaggCutFamily_def]; dsimp only [example2DemandDest5]
  rw [Finset.prod_pair (example1Paths_ne hd.le),
    example1_walkCutFamily_dest5 hd, example1_walkCutFamily_path2_dest5 hd]
  decide

/-- Single-demand `FRLPInstance` built from `example1Network` and `example2DemandDest5` over an
arbitrary station polytope `lpFeas ⊆ unitBox (Fin 5)`. -/
noncomputable def example2InstanceDest5 {d : ℝ} (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow)
    (lpFeas : Set (Fin 5 → ℝ)) (hlp : Convex.IsPolytope lpFeas)
    (hsub : lpFeas ⊆ unitBox (Fin 5)) : FRLPInstance (Fin 5) Unit where
  net := example1Network d hd
  travelRange := d
  travelRange_nonneg := hd
  adj_edgeLen_le := by
    intro u v hadj
    change (if example1Adj u v then d / 2 else 0) ≤ d
    split_ifs <;> linarith
  demand := fun _ ↦ example2DemandDest5 d hd flow hflow
  lpFeasible := lpFeas
  lpFeasible_polytope := hlp
  lpFeasible_subset_unitBox := hsub

private lemma sum_pair_fin5 (x : Fin 5 → ℝ) {a b : Fin 5} (h : a ≠ b) :
    ∑ j ∈ ({a, b} : Finset (Fin 5)), x j = x a + x b :=
  Finset.sum_pair h

private lemma sum_triple_fin5 (x : Fin 5 → ℝ) {a b c : Fin 5}
    (ha : a ∉ ({b, c} : Finset (Fin 5))) (hbc : b ≠ c) :
    ∑ j ∈ ({a, b, c} : Finset (Fin 5)), x j = x a + x b + x c := by
  rw [Finset.sum_insert ha, Finset.sum_pair hbc, add_assoc]

private lemma sum_quad_fin5 (x : Fin 5 → ℝ) {a b c d : Fin 5}
    (ha : a ∉ ({b, c, d} : Finset (Fin 5))) (hb : b ∉ ({c, d} : Finset (Fin 5))) (hcd : c ≠ d) :
    ∑ j ∈ ({a, b, c, d} : Finset (Fin 5)), x j = x a + x b + x c + x d := by
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_pair hcd]
  ring

/-- Explicit coordinate characterization of disaggregated MIP feasibility and objective on
`example2InstanceDest5`. -/
theorem example1_disaggIPFeasible_iff {d : ℝ} (hd : 0 < d) (flow : ℝ) (hflow : 0 ≤ flow)
    (lpFeas : Set (Fin 5 → ℝ)) (hlp : Convex.IsPolytope lpFeas)
    (hsub : lpFeas ⊆ unitBox (Fin 5)) (x : Fin 5 → ℝ)
    (z : ∀ q : Unit,
      ((example2InstanceDest5 hd.le flow hflow lpFeas hlp hsub).demand q).paths → ℝ) :
    let inst := example2InstanceDest5 hd.le flow hflow lpFeas hlp hsub
    let r₁ : (inst.demand ()).paths :=
      ⟨example1Path1Dest5 d hd.le, Finset.mem_insert_self _ _⟩
    let r₂ : (inst.demand ()).paths :=
      ⟨example1Path2Dest5 d hd.le, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    (inst.IsDisaggIPFeasible x z ↔
      x ∈ inst.feasiblePlacements ∧
      (z () r₁ = 0 ∨ z () r₁ = 1) ∧ (z () r₂ = 0 ∨ z () r₂ = 1) ∧
      z () r₁ + z () r₂ ≤ 1 ∧
      z () r₁ ≤ x 0 + x 1 ∧ z () r₁ ≤ x 1 + x 3 ∧ z () r₁ ≤ x 3 + x 4 ∧
      z () r₂ ≤ x 0 + x 1 ∧ z () r₂ ≤ x 1 + x 2 ∧ z () r₂ ≤ x 2 + x 3 ∧ z () r₂ ≤ x 3 + x 4) ∧
    inst.disaggObj z = flow * z () r₁ + flow * z () r₂ := by
  classical
  let inst := example2InstanceDest5 hd.le flow hflow lpFeas hlp hsub
  let r₁ : (inst.demand ()).paths :=
    ⟨example1Path1Dest5 d hd.le, Finset.mem_insert_self _ _⟩
  let r₂ : (inst.demand ()).paths :=
    ⟨example1Path2Dest5 d hd.le, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hr_ne : r₁ ≠ r₂ := fun h ↦ example1Paths_ne hd.le (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset (inst.demand ()).paths) = {r₁, r₂} := by
    ext ⟨r, hr⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · left; rfl
    · rcases Finset.mem_singleton.mp hr' with rfl
      right; rfl
  have hsum_z : ∑ r : (inst.demand ()).paths, z () r = z () r₁ + z () r₂ := by
    rw [huniv, Finset.sum_pair hr_ne]
  have hobj : inst.disaggObj z = flow * z () r₁ + flow * z () r₂ := by
    rw [FRLPInstance.disaggObj_def, Fintype.sum_unique, huniv, Finset.sum_pair hr_ne]
    rfl
  refine ⟨?_, hobj⟩
  rw [FRLPInstance.isDisaggIPFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  have hbin : (∀ q r, z q r = 0 ∨ z q r = 1) ↔
      (z () r₁ = 0 ∨ z () r₁ = 1) ∧ (z () r₂ = 0 ∨ z () r₂ = 1) := by
    constructor
    · intro h; exact ⟨h () r₁, h () r₂⟩
    · rintro ⟨h1, h2⟩ ⟨⟩ r
      have hr : r ∈ ({r₁, r₂} : Finset (inst.demand ()).paths) := huniv ▸ Finset.mem_univ r
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact h1
      · rcases Finset.mem_singleton.mp hr' with rfl; exact h2
  have hle1 : (∀ q, ∑ r : (inst.demand q).paths, z q r ≤ 1) ↔ z () r₁ + z () r₂ ≤ 1 := by
    rw [Unique.forall_iff, hsum_z]
  have hcuts1 : (∀ S ∈ (inst.demand ()).disaggCutFamily inst.travelRange r₁.1,
      z () r₁ ≤ ∑ j ∈ S, x j) ↔
      z () r₁ ≤ x 0 + x 1 ∧ z () r₁ ≤ x 1 + x 3 ∧ z () r₁ ≤ x 3 + x 4 := by
    change (∀ S ∈ (example1Network d hd.le).walkCutFamily d (example1Path1Dest5 d hd.le),
        z () r₁ ≤ ∑ j ∈ S, x j) ↔ _
    rw [example1_walkCutFamily_dest5 hd]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      sum_pair_fin5 x (by decide : (0 : Fin 5) ≠ 1),
      sum_pair_fin5 x (by decide : (1 : Fin 5) ≠ 3),
      sum_pair_fin5 x (by decide : (3 : Fin 5) ≠ 4)]
  have hcuts2 : (∀ S ∈ (inst.demand ()).disaggCutFamily inst.travelRange r₂.1,
      z () r₂ ≤ ∑ j ∈ S, x j) ↔
      z () r₂ ≤ x 0 + x 1 ∧ z () r₂ ≤ x 1 + x 2 ∧ z () r₂ ≤ x 2 + x 3 ∧ z () r₂ ≤ x 3 + x 4 := by
    change (∀ S ∈ (example1Network d hd.le).walkCutFamily d (example1Path2Dest5 d hd.le),
        z () r₂ ≤ ∑ j ∈ S, x j) ↔ _
    rw [example1_walkCutFamily_path2_dest5 hd]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      sum_pair_fin5 x (by decide : (0 : Fin 5) ≠ 1),
      sum_pair_fin5 x (by decide : (1 : Fin 5) ≠ 2),
      sum_pair_fin5 x (by decide : (2 : Fin 5) ≠ 3),
      sum_pair_fin5 x (by decide : (3 : Fin 5) ≠ 4)]
  have hcuts : (∀ q (r : (inst.demand q).paths),
      ∀ S ∈ (inst.demand q).disaggCutFamily inst.travelRange r.1, z q r ≤ ∑ j ∈ S, x j) ↔
      (z () r₁ ≤ x 0 + x 1 ∧ z () r₁ ≤ x 1 + x 3 ∧ z () r₁ ≤ x 3 + x 4) ∧
      (z () r₂ ≤ x 0 + x 1 ∧ z () r₂ ≤ x 1 + x 2 ∧ z () r₂ ≤ x 2 + x 3 ∧ z () r₂ ≤ x 3 + x 4) := by
    constructor
    · intro h
      exact ⟨hcuts1.mp (h () r₁), hcuts2.mp (h () r₂)⟩
    · rintro ⟨hc1, hc2⟩ ⟨⟩ r
      have hr : r ∈ ({r₁, r₂} : Finset (inst.demand ()).paths) := huniv ▸ Finset.mem_univ r
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hcuts1.mpr hc1
      · rcases Finset.mem_singleton.mp hr' with rfl; exact hcuts2.mpr hc2
  rw [hbin, hle1, hcuts]
  simp only [and_assoc]
  exact Iff.rfl

/-- Explicit coordinate characterization of aggregated MIP feasibility and objective on
`example2InstanceDest5` via all ten aggregated cuts, and its equivalence with the three minimal
cuts `{0, 1}`, `{1, 2, 3}`, `{3, 4}`. -/
theorem example2_aggIPFeasible_iff {d : ℝ} (hd : 0 < d) (flow : ℝ) (hflow : 0 ≤ flow)
    (lpFeas : Set (Fin 5 → ℝ)) (hlp : Convex.IsPolytope lpFeas)
    (hsub : lpFeas ⊆ unitBox (Fin 5)) (x : Fin 5 → ℝ) (y : Unit → ℝ) :
    let inst := example2InstanceDest5 hd.le flow hflow lpFeas hlp hsub
    (inst.IsAggIPFeasible x y ↔
      x ∈ inst.feasiblePlacements ∧
      (y () = 0 ∨ y () = 1) ∧
      y () ≤ x 0 + x 1 ∧
      y () ≤ x 0 + x 1 + x 2 ∧
      y () ≤ x 0 + x 1 + x 2 + x 3 ∧
      y () ≤ x 0 + x 1 + x 3 + x 4 ∧
      y () ≤ x 0 + x 1 + x 3 ∧
      y () ≤ x 1 + x 2 + x 3 ∧
      y () ≤ x 1 + x 3 + x 4 ∧
      y () ≤ x 1 + x 2 + x 3 + x 4 ∧
      y () ≤ x 2 + x 3 + x 4 ∧
      y () ≤ x 3 + x 4) ∧
    (inst.IsAggIPFeasible x y ↔
      x ∈ inst.feasiblePlacements ∧
      (y () = 0 ∨ y () = 1) ∧
      y () ≤ x 0 + x 1 ∧
      y () ≤ x 1 + x 2 + x 3 ∧
      y () ≤ x 3 + x 4) ∧
    inst.aggObj y = flow * y () := by
  let inst := example2InstanceDest5 hd.le flow hflow lpFeas hlp hsub
  have hobj : inst.aggObj y = flow * y () := by
    rw [FRLPInstance.aggObj_def, Fintype.sum_unique]
    rfl
  have hfull : inst.IsAggIPFeasible x y ↔
      x ∈ inst.feasiblePlacements ∧
      (y () = 0 ∨ y () = 1) ∧
      y () ≤ x 0 + x 1 ∧
      y () ≤ x 0 + x 1 + x 2 ∧
      y () ≤ x 0 + x 1 + x 2 + x 3 ∧
      y () ≤ x 0 + x 1 + x 3 + x 4 ∧
      y () ≤ x 0 + x 1 + x 3 ∧
      y () ≤ x 1 + x 2 + x 3 ∧
      y () ≤ x 1 + x 3 + x 4 ∧
      y () ≤ x 1 + x 2 + x 3 + x 4 ∧
      y () ≤ x 2 + x 3 + x 4 ∧
      y () ≤ x 3 + x 4 := by
    rw [FRLPInstance.isAggIPFeasible_iff]
    refine and_congr_right fun _ ↦ ?_
    have hy : (∀ q : Unit, y q = 0 ∨ y q = 1) ↔ (y () = 0 ∨ y () = 1) := Unique.forall_iff
    have hcuts : (∀ q : Unit, ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange,
        y q ≤ ∑ j ∈ S, x j) ↔
        y () ≤ x 0 + x 1 ∧
        y () ≤ x 0 + x 1 + x 2 ∧
        y () ≤ x 0 + x 1 + x 2 + x 3 ∧
        y () ≤ x 0 + x 1 + x 3 + x 4 ∧
        y () ≤ x 0 + x 1 + x 3 ∧
        y () ≤ x 1 + x 2 + x 3 ∧
        y () ≤ x 1 + x 3 + x 4 ∧
        y () ≤ x 1 + x 2 + x 3 + x 4 ∧
        y () ≤ x 2 + x 3 + x 4 ∧
        y () ≤ x 3 + x 4 := by
      rw [Unique.forall_iff]
      change (∀ S ∈ (example2DemandDest5 d hd.le flow hflow).aggCutFamily d,
          y () ≤ ∑ j ∈ S, x j) ↔ _
      rw [example2_aggCutFamily_dest5 hd flow hflow]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        sum_pair_fin5 x (by decide : (0 : Fin 5) ≠ 1),
        sum_triple_fin5 x (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5)))
          (by decide : (1 : Fin 5) ≠ 2),
        sum_quad_fin5 x (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5)))
          (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))) (by decide : (2 : Fin 5) ≠ 3),
        sum_quad_fin5 x (by decide : (0 : Fin 5) ∉ ({1, 3, 4} : Finset (Fin 5)))
          (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (by decide : (3 : Fin 5) ≠ 4),
        sum_triple_fin5 x (by decide : (0 : Fin 5) ∉ ({1, 3} : Finset (Fin 5)))
          (by decide : (1 : Fin 5) ≠ 3),
        sum_triple_fin5 x (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5)))
          (by decide : (2 : Fin 5) ≠ 3),
        sum_triple_fin5 x (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)))
          (by decide : (3 : Fin 5) ≠ 4),
        sum_quad_fin5 x (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5)))
          (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) (by decide : (3 : Fin 5) ≠ 4),
        sum_triple_fin5 x (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)))
          (by decide : (3 : Fin 5) ≠ 4),
        sum_pair_fin5 x (by decide : (3 : Fin 5) ≠ 4)]
    rw [hy, hcuts]
  refine ⟨hfull, ?_, hobj⟩
  rw [hfull]
  constructor
  · rintro ⟨hx, hy, c1, _, _, _, _, c6, _, _, _, c10⟩
    exact ⟨hx, hy, c1, c6, c10⟩
  · rintro ⟨hx, hy, c1, c6, c10⟩
    have hbox := hsub hx.1
    have hx0 : 0 ≤ x 0 := (mem_unitBox_iff.mp hbox 0).1
    have hx1 : 0 ≤ x 1 := (mem_unitBox_iff.mp hbox 1).1
    have hx2 : 0 ≤ x 2 := (mem_unitBox_iff.mp hbox 2).1
    have hx3 : 0 ≤ x 3 := (mem_unitBox_iff.mp hbox 3).1
    have hx4 : 0 ≤ x 4 := (mem_unitBox_iff.mp hbox 4).1
    refine ⟨hx, hy, c1, ?_, ?_, ?_, ?_, c6, ?_, ?_, ?_, c10⟩ <;> linarith

end Examples12

end Papers.arxiv_2409_04554
