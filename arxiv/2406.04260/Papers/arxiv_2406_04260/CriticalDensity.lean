module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04260.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of $d$-Critical Sets

Formalization of the density bounds for $d$-critical bootstrap percolation sets $C_d(X)$ in
Girão and Hurley (arXiv:2406.04260):

- **Finite case**: If $d \ge 2$, $G[X]$ is connected, and $C_d(X)$ contains a finite superset
  of $X$ of size at least $2|X|$, then there exists a nonempty finite subset $S \subseteq V$ of
  size at most $(2d + 2)|X|$ with induced average degree at least $2 + (d - 2)/(2d + 2)$.
- **Sharpness at $d = 1$**: An explicit counterexample on $K_2$ showing the finite bound fails
  for $d = 1$.
- **Unbounded case**: If $d \ge 1$ and $C_d(X)$ is infinite, then $G$ contains nonempty finite
  subgraphs whose induced average degree exceeds $3(1 - 1/(d + 1))$ (and hence approaches it).

All results are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph

/-! ### Helper Accounting for Induced Edge Counts and the Unbounded Case -/

section UnboundedCase

variable {V : Type*}

private def twoEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, (S.filter (G.Adj v)).card

private lemma inducedAverageDegree_eq_twoEdgeCount_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    G.inducedAverageDegree S = (twoEdgeCount G S : ℝ) / (S.card : ℝ) := by
  rw [SimpleGraph.inducedAverageDegree_def, twoEdgeCount]
  push_cast
  rfl

private lemma twoEdgeCount_insert [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {w : V} (hw : w ∉ S) :
    twoEdgeCount G (insert w S) = twoEdgeCount G S + 2 * (S.filter (G.Adj w)).card := by
  unfold twoEdgeCount
  rw [Finset.sum_insert hw]
  have hw_filt : (insert w S).filter (G.Adj w) = S.filter (G.Adj w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hu, hwu⟩
      · exact (G.ne_of_adj hwu rfl).elim
      · exact ⟨hu, hwu⟩
    · rintro ⟨hu, hwu⟩
      exact ⟨Or.inr hu, hwu⟩
  rw [hw_filt]
  have hsum :
      ∑ v ∈ S, ((insert w S).filter (G.Adj v)).card =
        ∑ v ∈ S, ((S.filter (G.Adj v)).card + if G.Adj w v then 1 else 0) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hG : G.Adj w v
    · have hfilt : (insert w S).filter (G.Adj v) = insert w (S.filter (G.Adj v)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, hvu⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, hvu⟩
        · rintro (rfl | ⟨hu, hvu⟩)
          · exact ⟨Or.inl rfl, hG.symm⟩
          · exact ⟨Or.inr hu, hvu⟩
      have hnotmem : w ∉ S.filter (G.Adj v) := fun h ↦ hw (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.card_insert_of_notMem hnotmem, ite_eq_left_iff.mpr (fun h ↦ (h hG).elim)]
    · have hfilt : (insert w S).filter (G.Adj v) = S.filter (G.Adj v) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, hvu⟩
          · exact (hG hvu.symm).elim
          · exact ⟨hu, hvu⟩
        · rintro ⟨hu, hvu⟩
          exact ⟨Or.inr hu, hvu⟩
      rw [hfilt, ite_eq_right_iff.mpr (fun h ↦ (hG h).elim), add_zero]
  rw [hsum, Finset.sum_add_distrib]
  have hind : ∑ v ∈ S, (if G.Adj w v then 1 else 0) = (S.filter (G.Adj w)).card := by
    rw [Finset.card_filter]
  rw [hind]
  omega

private lemma add_withinDistTwo_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {v u : V} (hv : v ∉ S) (hu : WithinDistTwoWithout G v (S : Set V) u) :
    ∃ S' : Finset V, S ⊆ S' ∧ v ∉ S' ∧ u ∈ S' ∧ S'.card ≤ S.card + 2 ∧
      twoEdgeCount G S + 2 * (S'.card - S.card) ≤ twoEdgeCount G S' := by
  classical
  rcases withinDistTwoWithout_iff.mp hu with ⟨huv, hu_cases⟩
  by_cases huS : u ∈ S
  · exact ⟨S, Finset.Subset.rfl, hv, huS, by omega, by omega⟩
  · by_cases h1 : ∃ a ∈ S, G.Adj u a
    · rcases h1 with ⟨a, haS, hua⟩
      refine ⟨insert u S, Finset.subset_insert u S, ?_, Finset.mem_insert_self u S, ?_, ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨huv.symm, hv⟩
      · rw [Finset.card_insert_of_notMem huS]
        omega
      · rw [twoEdgeCount_insert G huS, Finset.card_insert_of_notMem huS]
        have hpos : 1 ≤ (S.filter (G.Adj u)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, hua⟩⟩
        omega
    · rcases hu_cases with hu0 | ⟨a, haS, _, hua⟩ | ⟨a, haS, b, _, hbv, hub, hba⟩
      · exact (huS hu0).elim
      · exact (h1 ⟨a, haS, hua⟩).elim
      · have hbS : b ∉ S := fun hb ↦ h1 ⟨b, hb, hub⟩
        have hub_ne : u ≠ b := G.ne_of_adj hub
        let B₁ : Finset V := insert b S
        have huB₁ : u ∉ B₁ := by
          simp only [B₁, Finset.mem_insert, not_or]
          exact ⟨hub_ne, huS⟩
        refine ⟨insert u B₁, (Finset.subset_insert b S).trans (Finset.subset_insert u B₁),
          ?_, Finset.mem_insert_self u B₁, ?_, ?_⟩
        · simp only [B₁, Finset.mem_insert, not_or]
          exact ⟨huv.symm, hbv.symm, hv⟩
        · rw [Finset.card_insert_of_notMem huB₁, Finset.card_insert_of_notMem hbS]
        · rw [twoEdgeCount_insert G huB₁, twoEdgeCount_insert G hbS,
            Finset.card_insert_of_notMem huB₁, Finset.card_insert_of_notMem hbS]
          have hpos1 : 1 ≤ (S.filter (G.Adj b)).card :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, hba⟩⟩
          have hpos2 : 1 ≤ (B₁.filter (G.Adj u)).card :=
            Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_self b S, hub⟩⟩
          omega

private lemma add_withinDistTwo_finset {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∉ S) (T : Finset V)
    (hT : ∀ u ∈ T, WithinDistTwoWithout G v (S : Set V) u) :
    ∃ B : Finset V, S ⊆ B ∧ v ∉ B ∧ T ⊆ B ∧ B.card ≤ S.card + 2 * T.card ∧
      twoEdgeCount G S + 2 * (B.card - S.card) ≤ twoEdgeCount G B := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨S, Finset.Subset.rfl, hv, Finset.empty_subset S, by simp, by simp⟩
  | @insert u T' huT' ih =>
    have hT' : ∀ w ∈ T', WithinDistTwoWithout G v (S : Set V) w :=
      fun w hw ↦ hT w (Finset.mem_insert_of_mem hw)
    rcases ih hT' with ⟨B₁, hSB₁, hvB₁, hT'B₁, hcard₁, hedge₁⟩
    have huB₁ : WithinDistTwoWithout G v (B₁ : Set V) u :=
      (hT u (Finset.mem_insert_self u T')).mono (Finset.coe_subset.mpr hSB₁)
    rcases add_withinDistTwo_step hvB₁ huB₁ with ⟨B₂, hB₁B₂, hvB₂, huB₂, hcard₂, hedge₂⟩
    have hSB₁_card : S.card ≤ B₁.card := Finset.card_le_card hSB₁
    have hB₁B₂_card : B₁.card ≤ B₂.card := Finset.card_le_card hB₁B₂
    refine ⟨B₂, hSB₁.trans hB₁B₂, hvB₂, Finset.insert_subset huB₂ (hT'B₁.trans hB₁B₂), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem huT']
      omega
    · omega

private lemma infinite_criticalSet_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {d : ℕ} (hd : 1 ≤ d)
    (hinf : (criticalSet G d (X : Set V)).Infinite)
    (S : Finset V) (hXS : X ⊆ S) :
    ∃ S' : Finset V, S ⊆ S' ∧ S.card + 1 ≤ S'.card ∧
      twoEdgeCount G S ≤ twoEdgeCount G S' ∧
      6 * d * (S'.card - S.card) ≤ (2 * d + 1) * (twoEdgeCount G S' - twoEdgeCount G S) := by
  classical
  have hex_r : ∃ r : ℕ, ¬ (criticalIter G d (X : Set V) r ⊆ (S : Set V)) := by
    by_contra h
    push Not at h
    have hsub : criticalSet G d (X : Set V) ⊆ (S : Set V) := by
      intro w hw
      rcases mem_criticalSet_iff.mp hw with ⟨r, hr⟩
      exact h r hr
    exact hinf (S.finite_toSet.subset hsub)
  let r := Nat.find hex_r
  have hr_spec : ¬ (criticalIter G d (X : Set V) r ⊆ (S : Set V)) := Nat.find_spec hex_r
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, criticalIter_zero] at hr_spec
    exact hr_spec (Finset.coe_subset.mpr hXS)
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hprev : criticalIter G d (X : Set V) r' ⊆ (S : Set V) := by
    by_contra hlt
    exact Nat.find_min hex_r (show r' < r by omega) hlt
  have hex_v : ∃ v, v ∈ criticalIter G d (X : Set V) (r' + 1) ∧ v ∉ S := by
    rw [hr'] at hr_spec
    exact Set.not_subset.mp hr_spec
  rcases hex_v with ⟨v, hv_iter, hvS⟩
  have hv_not_prev : v ∉ criticalIter G d (X : Set V) r' := fun h ↦ hvS (hprev h)
  rw [criticalIter_succ, mem_criticalStep_iff] at hv_iter
  rcases hv_iter with hv_prev | ⟨T₀, hdT₀, hT₀⟩
  · exact (hv_not_prev hv_prev).elim
  · obtain ⟨T, hTT₀, hTcard⟩ := Finset.exists_subset_card_eq hdT₀
    have hT_dist : ∀ u ∈ T, WithinDistTwoWithout G v (S : Set V) u :=
      fun u hu ↦ (hT₀ u (hTT₀ hu)).2.mono hprev
    rcases add_withinDistTwo_finset hvS T hT_dist with ⟨B, hSB, hvB, hTB, hBcard, hBedge⟩
    let S' : Finset V := insert v B
    have hSS' : S ⊆ S' := hSB.trans (Finset.subset_insert v B)
    have hSB_card : S.card ≤ B.card := Finset.card_le_card hSB
    have hS'card : S'.card = B.card + 1 := Finset.card_insert_of_notMem hvB
    have hS'edge : twoEdgeCount G S' = twoEdgeCount G B + 2 * (B.filter (G.Adj v)).card :=
      twoEdgeCount_insert G hvB
    have hdeg_v : d ≤ (B.filter (G.Adj v)).card := by
      rw [← hTcard]
      exact Finset.card_le_card fun u hu ↦
        Finset.mem_filter.mpr ⟨hTB hu, (hT₀ u (hTT₀ hu)).1⟩
    set M := B.card - S.card
    have hM_le : M ≤ 2 * d := by omega
    have hS'_diff : S'.card - S.card = M + 1 := by omega
    have hE_diff : 2 * (M + d) ≤ twoEdgeCount G S' - twoEdgeCount G S := by omega
    refine ⟨S', hSS', by omega, by omega, ?_⟩
    rw [hS'_diff]
    have hkey : 6 * d * (M + 1) ≤ (2 * d + 1) * (2 * (M + d)) := by
      have h1 : 2 * (2 * d - M) * (d - 1) ≥ 0 := Nat.zero_le _
      zify [hM_le, hd] at h1 ⊢
      nlinarith
    exact hkey.trans (Nat.mul_le_mul_left (2 * d + 1) hE_diff)

/-- Unbounded case of the density lemma for $d$-critical sets (strong form): if $d \ge 1$ and
$C_d(X)$ is infinite, then $G$ contains a nonempty finite vertex set $S$ with induced average
degree strictly greater than $3(1 - 1/(d + 1))$. -/
theorem exists_dense_subgraph_of_infinite_criticalSet_strict
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {d : ℕ}
    (hd : 1 ≤ d)
    (hinf : (criticalSet G d (X : Set V)).Infinite) :
    ∃ S : Finset V, S.Nonempty ∧
      3 * (1 - 1 / ((d : ℝ) + 1)) < G.inducedAverageDegree S := by
  have hiter : ∀ k : ℕ, ∃ S : Finset V, X ⊆ S ∧ X.card + k ≤ S.card ∧
      6 * d * (S.card - X.card) ≤ (2 * d + 1) * twoEdgeCount G S := by
    intro k
    induction k with
    | zero =>
      exact ⟨X, Finset.Subset.rfl, by omega, by simp⟩
    | succ k ih =>
      rcases ih with ⟨S, hXS, hScard, hSedge⟩
      rcases infinite_criticalSet_step hd hinf S hXS with
        ⟨S', hSS', hS'card, hEmono, hS'step⟩
      have hXS_card : X.card ≤ S.card := Finset.card_le_card hXS
      have hSS'_card : S.card ≤ S'.card := Finset.card_le_card hSS'
      refine ⟨S', hXS.trans hSS', by omega, ?_⟩
      have hsplit_v : S'.card - X.card = (S.card - X.card) + (S'.card - S.card) := by omega
      have hsplit_e : twoEdgeCount G S' =
          twoEdgeCount G S + (twoEdgeCount G S' - twoEdgeCount G S) := by omega
      rw [hsplit_v, mul_add, hsplit_e, mul_add]
      exact Nat.add_le_add hSedge hS'step
  let k := 2 * (d + 1) * X.card + 1
  rcases hiter k with ⟨S, hXS, hScard, hSedge⟩
  have hXS_card : X.card ≤ S.card := Finset.card_le_card hXS
  have hS_big : 2 * (d + 1) * X.card < S.card := by omega
  have hS_pos : 0 < S.card := by omega
  refine ⟨S, Finset.card_pos.mp hS_pos, ?_⟩
  rw [inducedAverageDegree_eq_twoEdgeCount_div]
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have h2d1_pos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  have hS_big_r : 2 * ((d : ℝ) + 1) * (X.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_big
  have hSedge_r : 6 * (d : ℝ) * ((S.card : ℝ) - (X.card : ℝ)) ≤
      (2 * (d : ℝ) + 1) * (twoEdgeCount G S : ℝ) := by
    have hnat : 6 * d * (S.card - X.card) ≤ (2 * d + 1) * twoEdgeCount G S := hSedge
    have hcast : ((6 * d * (S.card - X.card) : ℕ) : ℝ) ≤
        (((2 * d + 1) * twoEdgeCount G S : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub hXS_card] at hcast
    exact hcast
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hstrict : 3 * (d : ℝ) * (2 * (d : ℝ) + 1) * (S.card : ℝ) <
      6 * (d : ℝ) * ((d : ℝ) + 1) * ((S.card : ℝ) - (X.card : ℝ)) := by
    nlinarith
  have hcomb : 3 * (d : ℝ) * (2 * (d : ℝ) + 1) * (S.card : ℝ) <
      ((d : ℝ) + 1) * ((2 * (d : ℝ) + 1) * (twoEdgeCount G S : ℝ)) := by
    nlinarith
  have hcancel : 3 * (d : ℝ) * (S.card : ℝ) < ((d : ℝ) + 1) * (twoEdgeCount G S : ℝ) := by
    nlinarith
  have hrew : 3 * (1 - 1 / ((d : ℝ) + 1)) = 3 * (d : ℝ) / ((d : ℝ) + 1) := by
    field_simp
    ring
  rw [hrew, div_lt_div_iff₀ hd_pos hS_pos_r]
  linarith

/-- Unbounded case of the density lemma for $d$-critical sets: if $d \ge 1$ and $C_d(X)$ is
infinite, then for every $\varepsilon > 0$ there exists a nonempty finite subset $S \subseteq V$
with induced average degree at least $3(1 - 1/(d + 1)) - \varepsilon$. -/
theorem exists_dense_subgraph_of_infinite_criticalSet
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {d : ℕ}
    (hd : 1 ≤ d)
    (hinf : (criticalSet G d (X : Set V)).Infinite) :
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset V, S.Nonempty ∧
      3 * (1 - 1 / ((d : ℝ) + 1)) - ε ≤ G.inducedAverageDegree S := by
  intro ε hε
  rcases exists_dense_subgraph_of_infinite_criticalSet_strict hd hinf with ⟨S, hSne, hSavg⟩
  exact ⟨S, hSne, by linarith⟩

end UnboundedCase

/-! ### Finite Percolation Sequences, Witness Subgraph, and 2-Core Peeling -/

section FiniteCase

variable {V : Type*}

private def IsPercolationSeq (G : SimpleGraph V) (d : ℕ) (X : Finset V) (L : List V) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∉ X) ∧
    ∀ (i : ℕ) (hi : i < L.length),
      L[i] ∈ criticalStep G d ((X : Set V) ∪ {w : V | w ∈ L.take i})

private lemma isPercolationSeq_nil (G : SimpleGraph V) (d : ℕ) (X : Finset V) :
    IsPercolationSeq G d X [] := by
  refine ⟨List.nodup_nil, by simp, fun i hi ↦ ?_⟩
  simp at hi

private lemma isPercolationSeq_append_singleton {G : SimpleGraph V} {d : ℕ} {X : Finset V}
    {L : List V} {v : V} (hL : IsPercolationSeq G d X L) (hvX : v ∉ X) (hvL : v ∉ L)
    (hstep : v ∈ criticalStep G d ((X : Set V) ∪ {w : V | w ∈ L})) :
    IsPercolationSeq G d X (L ++ [v]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hL.1, List.nodup_singleton v, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb
    exact hvL (hab ▸ ha)
  · intro w hw
    rw [List.mem_append, List.mem_singleton] at hw
    rcases hw with hwL | rfl
    · exact hL.2.1 w hwL
    · exact hvX
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < L.length
    · rw [List.getElem_append_left hilt, List.take_append_of_le_length (Nat.le_of_lt hilt)]
      exact hL.2.2 i hilt
    · have hi_eq : i = L.length := by omega
      subst hi_eq
      simp only [List.getElem_append_right (le_refl L.length), Nat.sub_self,
        List.getElem_cons_zero, List.take_append_of_le_length (le_refl L.length),
        List.take_length]
      exact hstep

private lemma isPercolationSeq_take {G : SimpleGraph V} {d : ℕ} {X : Finset V}
    {L : List V} (hL : IsPercolationSeq G d X L) (m : ℕ) :
    IsPercolationSeq G d X (L.take m) := by
  refine ⟨hL.1.sublist (List.take_sublist m L),
    fun v hv ↦ hL.2.1 v (List.mem_of_mem_take hv), ?_⟩
  intro i hi
  rw [List.length_take] at hi
  have hilt : i < L.length := lt_of_lt_of_le hi (Nat.min_le_right m L.length)
  have him : i < m := lt_of_lt_of_le hi (Nat.min_le_left m L.length)
  rw [List.getElem_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt him)]
  exact hL.2.2 i hilt

private lemma exists_percolationSeq_extend_mem {G : SimpleGraph V} {d : ℕ} {X : Finset V} :
    ∀ (n : ℕ) (L : List V), IsPercolationSeq G d X L →
      ∀ v ∈ criticalIter G d (X : Set V) n,
        ∃ L' : List V, IsPercolationSeq G d X L' ∧
          (∀ w ∈ L, w ∈ L') ∧ (v ∈ X ∨ v ∈ L') := by
  intro n
  induction n with
  | zero =>
    intro L hL v hv
    rw [criticalIter_zero] at hv
    exact ⟨L, hL, fun _ hw ↦ hw, Or.inl hv⟩
  | succ n ih =>
    intro L hL v hv
    rw [criticalIter_succ, mem_criticalStep_iff] at hv
    rcases hv with hv_prev | ⟨T, hdT, hT⟩
    · exact ih L hL v hv_prev
    · classical
      have hex_anc : ∀ u ∈ T,
          ∃ a ∈ criticalIter G d (X : Set V) n, WithinDistTwoWithout G v ({a} : Set V) u := by
        intro u hu
        rcases withinDistTwoWithout_iff.mp (hT u hu).2 with
          ⟨huv, h0 | ⟨a, ha, hav, hua⟩ | ⟨a, ha, b, hav, hbv, hub, hba⟩⟩
        · exact ⟨u, h0, withinDistTwoWithout_iff.mpr ⟨huv, Or.inl rfl⟩⟩
        · exact ⟨a, ha, withinDistTwoWithout_iff.mpr ⟨huv, Or.inr (Or.inl ⟨a, rfl, hav, hua⟩)⟩⟩
        · exact ⟨a, ha,
            withinDistTwoWithout_iff.mpr ⟨huv, Or.inr (Or.inr ⟨a, rfl, b, hav, hbv, hub, hba⟩)⟩⟩
      choose anc hanc_mem hanc_dist using hex_anc
      let A : Finset V := T.attach.image fun u ↦ anc u.1 u.2
      have hA_sub : ∀ a ∈ A, a ∈ criticalIter G d (X : Set V) n := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
        exact hanc_mem u.1 u.2
      have hex_A : ∀ (F : Finset V), (∀ a ∈ F, a ∈ criticalIter G d (X : Set V) n) →
          ∃ L₁ : List V, IsPercolationSeq G d X L₁ ∧
            (∀ w ∈ L, w ∈ L₁) ∧ (∀ a ∈ F, a ∈ X ∨ a ∈ L₁) := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨L, hL, fun _ hw ↦ hw, by simp⟩
        | @insert a F' haF' ihF =>
          intro hF
          rcases ihF (fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)) with
            ⟨L₁, hL₁, hLL₁, hF'L₁⟩
          rcases ih L₁ hL₁ a (hF a (Finset.mem_insert_self a F')) with ⟨L₂, hL₂, hL₁L₂, haL₂⟩
          refine ⟨L₂, hL₂, fun w hw ↦ hL₁L₂ w (hLL₁ w hw), ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxF'
          · exact haL₂
          · rcases hF'L₁ x hxF' with hxX | hxL₁
            · exact Or.inl hxX
            · exact Or.inr (hL₁L₂ x hxL₁)
      rcases hex_A A hA_sub with ⟨L₁, hL₁, hLL₁, hAL₁⟩
      by_cases hv_done : v ∈ X ∨ v ∈ L₁
      · exact ⟨L₁, hL₁, hLL₁, hv_done⟩
      · push Not at hv_done
        have hstep : v ∈ criticalStep G d ((X : Set V) ∪ {w : V | w ∈ L₁}) := by
          rw [mem_criticalStep_iff]
          refine Or.inr ⟨T, hdT, fun u hu ↦ ⟨(hT u hu).1, ?_⟩⟩
          have ha_mem : anc u hu ∈ A :=
            Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach T ⟨u, hu⟩, rfl⟩
          have ha_in : anc u hu ∈ (X : Set V) ∪ {w : V | w ∈ L₁} := hAL₁ (anc u hu) ha_mem
          exact (hanc_dist u hu).mono (Set.singleton_subset_iff.mpr ha_in)
        refine ⟨L₁ ++ [v], isPercolationSeq_append_singleton hL₁ hv_done.1 hv_done.2 hstep,
          fun w hw ↦ List.mem_append_left [v] (hLL₁ w hw),
          Or.inr (List.mem_append_right L₁ (List.mem_singleton_self v))⟩

private lemma exists_percolationSeq_covering {G : SimpleGraph V} {d : ℕ} {X C' : Finset V}
    (hC' : (C' : Set V) ⊆ criticalSet G d (X : Set V)) :
    ∃ L : List V, IsPercolationSeq G d X L ∧ ∀ w ∈ C', w ∈ X ∨ w ∈ L := by
  classical
  induction C' using Finset.induction_on with
  | empty =>
    exact ⟨[], isPercolationSeq_nil G d X, by simp⟩
  | @insert a C₀ haC₀ ih =>
    have hC₀ : (C₀ : Set V) ⊆ criticalSet G d (X : Set V) :=
      (Finset.coe_subset.mpr (Finset.subset_insert a C₀)).trans hC'
    rcases ih hC₀ with ⟨L₁, hL₁, hcov₁⟩
    have ha_crit : a ∈ criticalSet G d (X : Set V) :=
      hC' (Finset.mem_coe.mpr (Finset.mem_insert_self a C₀))
    rcases mem_criticalSet_iff.mp ha_crit with ⟨n, hn⟩
    rcases exists_percolationSeq_extend_mem n L₁ hL₁ a hn with ⟨L₂, hL₂, hL₁L₂, haL₂⟩
    refine ⟨L₂, hL₂, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwC₀
    · exact haL₂
    · rcases hcov₁ w hwC₀ with hwX | hwL₁
      · exact Or.inl hwX
      · exact Or.inr (hL₁L₂ w hwL₁)

private lemma exists_witness_edgeGraph {G : SimpleGraph V} {v u : V} {P : Set V}
    (hvu : G.Adj v u) (hdist : WithinDistTwoWithout G v P u) :
    ∃ (A : Finset V) (K : SimpleGraph V),
      A.card ≤ 2 ∧ K ≤ G ∧ K.Adj v u ∧
      (∀ x y, K.Adj x y → (x ∈ A ∨ x = v ∨ x ∈ P) ∧ (y ∈ A ∨ y = v ∨ y ∈ P)) ∧
      ∃ a ∈ P, ∃ p : K.Walk u a, p.length ≤ 2 ∧ v ∉ p.support := by
  classical
  rcases withinDistTwoWithout_iff.mp hdist with
    ⟨huv, h0 | ⟨a, haP, hav, hua⟩ | ⟨a, haP, b, hav, hbv, hub, hba⟩⟩
  · let K : SimpleGraph V := SimpleGraph.fromEdgeSet {s(v, u)}
    have hKG : K ≤ G := by
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvu
      · exact hvu.symm
    have hKvu : K.Adj v u := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Set.mem_singleton _, huv.symm⟩
    refine ⟨∅, K, by simp, hKG, hKvu, ?_, u, h0, Walk.nil, by simp, by simp [huv.symm]⟩
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr h0)⟩
    · exact ⟨Or.inr (Or.inr h0), Or.inr (Or.inl rfl)⟩
  · let K : SimpleGraph V := SimpleGraph.fromEdgeSet {s(v, u), s(u, a)}
    have hKG : K ≤ G := by
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      rcases hxy.1 with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvu
        · exact hvu.symm
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hua
        · exact hua.symm
    have hKvu : K.Adj v u := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Or.inl rfl, huv.symm⟩
    have hKua : K.Adj u a := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Or.inr rfl, G.ne_of_adj hua⟩
    refine ⟨{u}, K, by simp, hKG, hKvu, ?_, a, haP, Walk.cons hKua Walk.nil, by simp, ?_⟩
    · intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      rcases hxy.1 with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl (Finset.mem_singleton_self _)⟩
        · exact ⟨Or.inl (Finset.mem_singleton_self _), Or.inr (Or.inl rfl)⟩
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (Finset.mem_singleton_self _), Or.inr (Or.inr haP)⟩
        · exact ⟨Or.inr (Or.inr haP), Or.inl (Finset.mem_singleton_self _)⟩
    · simp [huv.symm, hav.symm]
  · let K : SimpleGraph V := SimpleGraph.fromEdgeSet {s(v, u), s(u, b), s(b, a)}
    have hKG : K ≤ G := by
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      rcases hxy.1 with h1 | h2 | h3
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvu
        · exact hvu.symm
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hub
        · exact hub.symm
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hba
        · exact hba.symm
    have hKvu : K.Adj v u := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Or.inl rfl, huv.symm⟩
    have hKub : K.Adj u b := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Or.inr (Or.inl rfl), G.ne_of_adj hub⟩
    have hKba : K.Adj b a := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Or.inr (Or.inr rfl), G.ne_of_adj hba⟩
    refine ⟨{u, b}, K, Finset.card_le_two, hKG, hKvu, ?_, a, haP,
      Walk.cons hKub (Walk.cons hKba Walk.nil), by simp, ?_⟩
    · intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      rcases hxy.1 with h1 | h2 | h3
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl (by simp)⟩
        · exact ⟨Or.inl (by simp), Or.inr (Or.inl rfl)⟩
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (by simp), Or.inl (by simp)⟩
        · exact ⟨Or.inl (by simp), Or.inl (by simp)⟩
      · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (by simp), Or.inr (Or.inr haP)⟩
        · exact ⟨Or.inr (Or.inr haP), Or.inl (by simp)⟩
    · simp [huv.symm, hbv.symm, hav.symm]

private lemma exists_twoCore_peeling (H' : SimpleGraph V) [DecidableRel H'.Adj] :
    ∀ W : Finset V, ∃ (S : Finset V) (time : V → ℕ) (T : ℕ),
      S ⊆ W ∧
      (∀ x ∈ S, 2 ≤ (S.filter (H'.Adj x)).card) ∧
      (∀ x ∈ W, x ∈ S ↔ time x = T) ∧
      (∀ x ∈ W, time x ≤ T) ∧
      (∀ x ∈ W, x ∉ S → ∀ y ∈ W, ∀ z ∈ W,
        H'.Adj x y → H'.Adj x z → time x < time y → time x < time z → y = z) ∧
      (∀ x ∈ W, x ∉ S → ∀ y ∈ W, y ∉ S → time x = time y → x = y) := by
  classical
  intro W
  induction hN : W.card using Nat.strong_induction_on generalizing W with
  | _ N ih =>
    by_cases hmin : ∀ x ∈ W, 2 ≤ (W.filter (H'.Adj x)).card
    · refine ⟨W, fun _ ↦ 0, 0, Finset.Subset.rfl, hmin, fun x hx ↦ by simp [hx],
        fun _ _ ↦ le_refl 0, fun x hx hnx ↦ (hnx hx).elim, fun x hx hnx ↦ (hnx hx).elim⟩
    · push Not at hmin
      rcases hmin with ⟨w, hwW, hwdeg⟩
      have hcard_lt : (W.erase w).card < N := by
        rw [← hN]
        exact Finset.card_erase_lt_of_mem hwW
      rcases ih (W.erase w).card hcard_lt (W.erase w) rfl with
        ⟨S, time', T', hSW', hSdeg, hSiff, hle', huniq', hinj'⟩
      let time : V → ℕ := fun x ↦ if x = w then 0 else time' x + 1
      let T : ℕ := T' + 1
      have hwS : w ∉ S := fun hwS ↦ (Finset.notMem_erase w W) (hSW' hwS)
      refine ⟨S, time, T, hSW'.trans (Finset.erase_subset w W), hSdeg, ?_, ?_, ?_, ?_⟩
      · intro x hxW
        by_cases hxw : x = w
        · rw [hxw]
          simp [time, T, hwS]
        · have hxW' : x ∈ W.erase w := Finset.mem_erase.mpr ⟨hxw, hxW⟩
          simp [time, T, hxw, hSiff x hxW']
      · intro x hxW
        by_cases hxw : x = w
        · simp [time, T, hxw]
        · have hxW' : x ∈ W.erase w := Finset.mem_erase.mpr ⟨hxw, hxW⟩
          have h := hle' x hxW'
          simp [time, T, hxw, h]
      · intro x hxW hxS y hyW z hzW hxy hxz htxy htxz
        by_cases hxw : x = w
        · rw [hxw] at hxy hxz
          have hy_mem : y ∈ W.filter (H'.Adj w) := Finset.mem_filter.mpr ⟨hyW, hxy⟩
          have hz_mem : z ∈ W.filter (H'.Adj w) := Finset.mem_filter.mpr ⟨hzW, hxz⟩
          have hsub : (W.filter (H'.Adj w)).card ≤ 1 := by omega
          exact Finset.card_le_one.mp hsub y hy_mem z hz_mem
        · have hyw : y ≠ w := by
            intro hyw
            rw [hyw] at htxy
            simp [time, hxw] at htxy
          have hzw : z ≠ w := by
            intro hzw
            rw [hzw] at htxz
            simp [time, hxw] at htxz
          have hxW' : x ∈ W.erase w := Finset.mem_erase.mpr ⟨hxw, hxW⟩
          have hyW' : y ∈ W.erase w := Finset.mem_erase.mpr ⟨hyw, hyW⟩
          have hzW' : z ∈ W.erase w := Finset.mem_erase.mpr ⟨hzw, hzW⟩
          have htx : time x = time' x + 1 := by simp [time, hxw]
          have hty : time y = time' y + 1 := by simp [time, hyw]
          have htz : time z = time' z + 1 := by simp [time, hzw]
          exact huniq' x hxW' hxS y hyW' z hzW' hxy hxz (by omega) (by omega)
      · intro x hxW hxS y hyW hyS htxy
        by_cases hxw : x = w
        · by_cases hyw : y = w
          · exact hxw.trans hyw.symm
          · rw [hxw] at htxy
            simp [time, hyw] at htxy
        · by_cases hyw : y = w
          · rw [hyw] at htxy
            simp [time, hxw] at htxy
          · have htx : time x = time' x + 1 := by simp [time, hxw]
            have hty : time y = time' y + 1 := by simp [time, hyw]
            have hxW' : x ∈ W.erase w := Finset.mem_erase.mpr ⟨hxw, hxW⟩
            have hyW' : y ∈ W.erase w := Finset.mem_erase.mpr ⟨hyw, hyW⟩
            exact hinj' x hxW' hxS y hyW' hyS (by omega)

section SubtreeForest

variable {H' : SimpleGraph V} {W S : Finset V} {time : V → ℕ} {T : ℕ}

private def ParentStep (H' : SimpleGraph V) (W S : Finset V) (time : V → ℕ) (x y : V) : Prop :=
  x ∈ W ∧ x ∉ S ∧ y ∈ W ∧ H'.Adj x y ∧ time x < time y

private def InSubtree (H' : SimpleGraph V) (W S : Finset V) (time : V → ℕ) (u y : V) : Prop :=
  Relation.ReflTransGen (ParentStep H' W S time) y u

private lemma inSubtree_time_le {u y : V} (hy : InSubtree H' W S time u y) :
    time y ≤ time u := by
  induction hy with
  | refl => exact le_refl _
  | tail _ hstep ih => exact le_trans ih (le_of_lt hstep.2.2.2.2)

private lemma parentStep_functional
    (huniq : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, ∀ z ∈ W,
      H'.Adj x y → H'.Adj x z → time x < time y → time x < time z → y = z)
    {x y z : V} (hxy : ParentStep H' W S time x y) (hxz : ParentStep H' W S time x z) :
    y = z :=
  huniq x hxy.1 hxy.2.1 y hxy.2.2.1 z hxz.2.2.1 hxy.2.2.2.1 hxz.2.2.2.1 hxy.2.2.2.2 hxz.2.2.2.2

private lemma inSubtree_total
    (huniq : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, ∀ z ∈ W,
      H'.Adj x y → H'.Adj x z → time x < time y → time x < time z → y = z)
    {u₁ u₂ y : V}
    (h1 : InSubtree H' W S time u₁ y) (h2 : InSubtree H' W S time u₂ y) :
    InSubtree H' W S time u₁ u₂ ∨ InSubtree H' W S time u₂ u₁ := by
  induction h1 with
  | refl => exact Or.inr h2
  | @tail a b _ hab ih =>
    rcases ih with hba | hbu₂
    · exact Or.inl (Relation.ReflTransGen.tail hba hab)
    · rcases Relation.ReflTransGen.cases_head hbu₂ with rfl | ⟨c, hbc, hcu₂⟩
      · exact Or.inl (Relation.ReflTransGen.single hab)
      · have hca : c = b := parentStep_functional huniq hbc hab
        exact Or.inr (hca ▸ hcu₂)

private lemma subtree_separation
    (hSiff : ∀ x ∈ W, x ∈ S ↔ time x = T)
    (hle : ∀ x ∈ W, time x ≤ T)
    (huniq : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, ∀ z ∈ W,
      H'.Adj x y → H'.Adj x z → time x < time y → time x < time z → y = z)
    (hinj : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, y ∉ S → time x = time y → x = y)
    {u x y z : V}
    (hux : ParentStep H' W S time u x)
    (hyW : y ∈ W) (hzW : z ∈ W) (hyz : H'.Adj y z)
    (hy : InSubtree H' W S time u y) (hz : ¬ InSubtree H' W S time u z) :
    y = u ∧ z = x := by
  have hty_le : time y ≤ time u := inSubtree_time_le hy
  have htu_lt : time u < T := lt_of_lt_of_le hux.2.2.2.2 (hle x hux.2.2.1)
  have hty_lt : time y < T := lt_of_le_of_lt hty_le htu_lt
  have hyS : y ∉ S := fun hyS ↦ (ne_of_lt hty_lt) ((hSiff y hyW).mp hyS)
  have hne_time : time y ≠ time z := by
    intro hteq
    by_cases hzS : z ∈ S
    · exact (ne_of_lt hty_lt) (hteq.trans ((hSiff z hzW).mp hzS))
    · exact H'.ne_of_adj hyz (hinj y hyW hyS z hzW hzS hteq)
  rcases lt_or_gt_of_ne hne_time with hlt | hgt
  · have hstep : ParentStep H' W S time y z := ⟨hyW, hyS, hzW, hyz, hlt⟩
    rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨w, hyw, hwu⟩
    · exact ⟨rfl, parentStep_functional huniq hstep hux⟩
    · have hwz : w = z := parentStep_functional huniq hyw hstep
      exact (hz (hwz ▸ hwu)).elim
  · have hz_lt : time z < T := lt_trans hgt hty_lt
    have hzS : z ∉ S := fun hzS ↦ (ne_of_lt hz_lt) ((hSiff z hzW).mp hzS)
    have hstep : ParentStep H' W S time z y := ⟨hzW, hzS, hyW, hyz.symm, hgt⟩
    exact (hz (Relation.ReflTransGen.head hstep hy)).elim

private lemma walk_inSubtree_of_not_mem_support
    (hEdgeW : ∀ a b, H'.Adj a b → a ∈ W ∧ b ∈ W)
    (hSiff : ∀ x ∈ W, x ∈ S ↔ time x = T)
    (hle : ∀ x ∈ W, time x ≤ T)
    (huniq : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, ∀ z ∈ W,
      H'.Adj x y → H'.Adj x z → time x < time y → time x < time z → y = z)
    (hinj : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, y ∉ S → time x = time y → x = y)
    {u x y z : V} (hux : ParentStep H' W S time u x)
    (p : H'.Walk y z) (hy : InSubtree H' W S time u y) (hx : x ∉ p.support) :
    InSubtree H' W S time u z := by
  induction p with
  | nil => exact hy
  | @cons a b c hab p' ih =>
    have hx_b : x ≠ b := fun h ↦ hx (by simp [h])
    have hx_p' : x ∉ p'.support := fun h ↦ hx (List.mem_cons_of_mem a h)
    have hb : InSubtree H' W S time u b := by
      by_contra hnb
      have ⟨haW, hbW⟩ := hEdgeW a b hab
      have hsep := subtree_separation hSiff hle huniq hinj hux haW hbW hab hy hnb
      exact hx_b hsep.2.symm
    exact ih hb hx_p'

private lemma not_inSubtree_of_parentStep_ne
    (huniq : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, ∀ z ∈ W,
      H'.Adj x y → H'.Adj x z → time x < time y → time x < time z → y = z)
    {u₁ u₂ x y : V}
    (h1 : ParentStep H' W S time u₁ x) (h2 : ParentStep H' W S time u₂ x) (hne : u₁ ≠ u₂)
    (hy1 : InSubtree H' W S time u₁ y) (hy2 : InSubtree H' W S time u₂ y) :
    False := by
  rcases inSubtree_total huniq hy1 hy2 with h21 | h12
  · rcases Relation.ReflTransGen.cases_head h21 with heq | ⟨w, hu₂w, hwu₁⟩
    · exact hne heq.symm
    · have hwx : w = x := parentStep_functional huniq hu₂w h2
      have htx : time x ≤ time u₁ := inSubtree_time_le (hwx ▸ hwu₁)
      exact lt_irrefl _ (lt_of_lt_of_le h1.2.2.2.2 htx)
  · rcases Relation.ReflTransGen.cases_head h12 with heq | ⟨w, hu₁w, hwu₂⟩
    · exact hne heq
    · have hwx : w = x := parentStep_functional huniq hu₁w h1
      have htx : time x ≤ time u₂ := inSubtree_time_le (hwx ▸ hwu₂)
      exact lt_irrefl _ (lt_of_lt_of_le h2.2.2.2.2 htx)

private lemma eq_or_adj_of_walk_le_two
    (hEdgeW : ∀ a b, H'.Adj a b → a ∈ W ∧ b ∈ W)
    (hSiff : ∀ x ∈ W, x ∈ S ↔ time x = T)
    (hle : ∀ x ∈ W, time x ≤ T)
    (huniq : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, ∀ z ∈ W,
      H'.Adj x y → H'.Adj x z → time x < time y → time x < time z → y = z)
    (hinj : ∀ x ∈ W, x ∉ S → ∀ y ∈ W, y ∉ S → time x = time y → x = y)
    {u x w a : V} (hux : ParentStep H' W S time u x)
    (p : H'.Walk w a) (hlen : p.length ≤ 2)
    (hw : ¬ InSubtree H' W S time u w) (ha : InSubtree H' W S time u a) :
    w = x ∨ H'.Adj x w := by
  match p with
  | .nil => exact (hw ha).elim
  | .cons (v := b) hwb .nil =>
    have ⟨hwW, hbW⟩ := hEdgeW w b hwb
    have hsep := subtree_separation hSiff hle huniq hinj hux hbW hwW hwb.symm ha hw
    exact Or.inl hsep.2
  | .cons (v := b) hwb (.cons (v := c) hbc .nil) =>
    by_cases hb : InSubtree H' W S time u b
    · have ⟨hwW, hbW⟩ := hEdgeW w b hwb
      have hsep := subtree_separation hSiff hle huniq hinj hux hbW hwW hwb.symm hb hw
      exact Or.inl hsep.2
    · have ⟨hbW, hcW⟩ := hEdgeW b c hbc
      have hsep := subtree_separation hSiff hle huniq hinj hux hcW hbW hbc.symm ha hb
      exact Or.inr (hsep.2 ▸ hwb.symm)
  | .cons _ (.cons _ (.cons _ _)) =>
    simp only [Walk.length_cons] at hlen
    omega

end SubtreeForest

private lemma exists_dense_twoCore_of_witness
    {H' G : SimpleGraph V} [DecidableRel G.Adj] {X W : Finset V} {d : ℕ}
    (hd : 2 ≤ d) (hX_pos : 0 < X.card)
    (v : Fin X.card → V) (hv_inj : Function.Injective v)
    (hv_notX : ∀ j, v j ∉ X) (hv_memW : ∀ j, v j ∈ W)
    (Y : Fin X.card → Finset V) (hYcard : ∀ j, (Y j).card = d)
    (hW_card : W.card ≤ (2 * d + 2) * X.card)
    (hH'G : H' ≤ G) (hH'_edgeW : ∀ x y, H'.Adj x y → x ∈ W ∧ y ∈ W)
    (hX_walk : ∀ x ∈ X, ∀ y ∈ X, ∃ p : H'.Walk x y, ∀ z ∈ p.support, z ∈ X)
    (hY_walk : ∀ (j : Fin X.card) (u : V), u ∈ Y j →
      H'.Adj (v j) u ∧
        ∃ a, (a ∈ X ∨ ∃ i : Fin X.card, i < j ∧ v i = a) ∧
          ∃ p : H'.Walk u a, p.length ≤ 2 ∧ v j ∉ p.support) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ (2 * d + 2) * X.card ∧
      2 + ((d : ℝ) - 2) / (2 * (d : ℝ) + 2) ≤ G.inducedAverageDegree S := by
  classical
  let m : ℕ := X.card
  rcases exists_twoCore_peeling H' W with ⟨S, time, T, hSW, hSdeg, hSiff, hle, huniq, hinj⟩
  have hX_not_two_subtrees : ∀ {j : Fin m} {u₁ u₂ : V},
      ParentStep H' W S time u₁ (v j) → ParentStep H' W S time u₂ (v j) → u₁ ≠ u₂ →
      ∀ a₁ ∈ X, ∀ a₂ ∈ X,
        InSubtree H' W S time u₁ a₁ → InSubtree H' W S time u₂ a₂ → False := by
    intro j u₁ u₂ h1 h2 hne a₁ ha₁ a₂ ha₂ hsub1 hsub2
    rcases hX_walk a₁ ha₁ a₂ ha₂ with ⟨q, hqX⟩
    have hno : v j ∉ q.support := fun h ↦ hv_notX j (hqX (v j) h)
    have ha₂_in1 : InSubtree H' W S time u₁ a₂ :=
      walk_inSubtree_of_not_mem_support hH'_edgeW hSiff hle huniq hinj h1 q hsub1 hno
    exact not_inSubtree_of_parentStep_ne huniq h1 h2 hne ha₂_in1 hsub2
  have hS_ne : S.Nonempty := by
    by_contra hSempty
    rw [Finset.not_nonempty_iff_eq_empty] at hSempty
    let j0 : Fin m := ⟨0, hX_pos⟩
    have hY0_card : (Y j0).card = d := hYcard j0
    rcases Finset.one_lt_card.mp (show 1 < (Y j0).card by omega) with ⟨u₁, hu₁, u₂, hu₂, hne12⟩
    rcases hY_walk j0 u₁ hu₁ with ⟨hadj1, a₁, ha₁P, p₁, _, hp₁no⟩
    rcases hY_walk j0 u₂ hu₂ with ⟨hadj2, a₂, ha₂P, p₂, _, hp₂no⟩
    have ha₁X : a₁ ∈ X := by
      rcases ha₁P with ha₁X | ⟨i, hi, _⟩
      · exact ha₁X
      · exact (Nat.not_lt_zero i.1 hi).elim
    have ha₂X : a₂ ∈ X := by
      rcases ha₂P with ha₂X | ⟨i, hi, _⟩
      · exact ha₂X
      · exact (Nat.not_lt_zero i.1 hi).elim
    rcases hX_walk a₁ ha₁X a₂ ha₂X with ⟨q, hqX⟩
    have hqno : v j0 ∉ q.support := fun h ↦ hv_notX j0 (hqX (v j0) h)
    have hmem_app : ∀ {x y z : V} (w₁ : H'.Walk x y) (w₂ : H'.Walk y z) (u : V),
        u ∈ (w₁.append w₂).support → u ∈ w₁.support ∨ u ∈ w₂.support := by
      intro x y z w₁ w₂ u hu
      induction w₁ with
      | nil => exact Or.inr hu
      | cons _ p' ih =>
        simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hu ⊢
        rcases hu with rfl | hu'
        · exact Or.inl (Or.inl rfl)
        · rcases ih w₂ hu' with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
    let p12 : H'.Walk u₁ u₂ := (p₁.append q).append p₂.reverse
    have hp12no : v j0 ∉ p12.support := by
      intro hmem
      rcases hmem_app (p₁.append q) p₂.reverse (v j0) hmem with h1' | h2'
      · rcases hmem_app p₁ q (v j0) h1' with h | h
        · exact hp₁no h
        · exact hqno h
      · rw [Walk.support_reverse, List.mem_reverse] at h2'
        exact hp₂no h2'
    have hv0W : v j0 ∈ W := (hH'_edgeW _ _ hadj1).1
    have hu1W : u₁ ∈ W := (hH'_edgeW _ _ hadj1).2
    have hu2W : u₂ ∈ W := (hH'_edgeW _ _ hadj2).2
    have hv0S : v j0 ∉ S := by simp [hSempty]
    have hu1S : u₁ ∉ S := by simp [hSempty]
    have hu2S : u₂ ∉ S := by simp [hSempty]
    have htne1 : time (v j0) ≠ time u₁ :=
      fun heq ↦ H'.ne_of_adj hadj1 (hinj _ hv0W hv0S _ hu1W hu1S heq)
    have htne2 : time (v j0) ≠ time u₂ :=
      fun heq ↦ H'.ne_of_adj hadj2 (hinj _ hv0W hv0S _ hu2W hu2S heq)
    have hnot_both_gt : ¬ (time (v j0) < time u₁ ∧ time (v j0) < time u₂) := by
      rintro ⟨hgt1, hgt2⟩
      exact hne12 (huniq (v j0) hv0W hv0S u₁ hu1W u₂ hu2W hadj1 hadj2 hgt1 hgt2)
    have hcase : time u₁ < time (v j0) ∨ time u₂ < time (v j0) := by
      rcases lt_or_gt_of_ne htne1 with h1 | h1
      · rcases lt_or_gt_of_ne htne2 with h2 | h2
        · exact (hnot_both_gt ⟨h1, h2⟩).elim
        · exact Or.inr h2
      · exact Or.inl h1
    have hcontra : ∀ {x₁ x₂ : V} (hx1W : x₁ ∈ W) (hx2W : x₂ ∈ W)
        (hx1S : x₁ ∉ S) (hx2S : x₂ ∉ S)
        (ha1 : H'.Adj (v j0) x₁) (ha2 : H'.Adj (v j0) x₂) (hne : x₁ ≠ x₂)
        (w : H'.Walk x₁ x₂) (hwno : v j0 ∉ w.support),
        time x₁ < time (v j0) → False := by
      intro x₁ x₂ hx1W hx2W hx1S hx2S ha1 ha2 hne w hwno hlt1
      have hps1 : ParentStep H' W S time x₁ (v j0) := ⟨hx1W, hx1S, hv0W, ha1.symm, hlt1⟩
      have hx2_sub : InSubtree H' W S time x₁ x₂ :=
        walk_inSubtree_of_not_mem_support hH'_edgeW hSiff hle huniq hinj hps1 w
          Relation.ReflTransGen.refl hwno
      have ht2_le : time x₂ ≤ time x₁ := inSubtree_time_le hx2_sub
      have hps2 : ParentStep H' W S time x₂ (v j0) :=
        ⟨hx2W, hx2S, hv0W, ha2.symm, lt_of_le_of_lt ht2_le hlt1⟩
      exact not_inSubtree_of_parentStep_ne huniq hps1 hps2 hne hx2_sub
        Relation.ReflTransGen.refl
    rcases hcase with hlt1 | hlt2
    · exact hcontra hu1W hu2W hu1S hu2S hadj1 hadj2 hne12 p12 hp12no hlt1
    · have hp21no : v j0 ∉ p12.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        exact hp12no
      exact hcontra hu2W hu1W hu2S hu1S hadj2 hadj1 hne12.symm p12.reverse hp21no hlt2
  by_cases hd2 : d = 2
  · refine ⟨S, hS_ne, (Finset.card_le_card hSW).trans hW_card, ?_⟩
    have hH'_avg : (2 : ℝ) ≤ H'.inducedAverageDegree S := by
      rw [inducedAverageDegree_eq_twoEdgeCount_div]
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
      rw [le_div_iff₀ hS_pos]
      have hsum : 2 * S.card ≤ twoEdgeCount H' S := by
        unfold twoEdgeCount
        calc 2 * S.card = ∑ _x ∈ S, 2 := by simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ x ∈ S, (S.filter (H'.Adj x)).card :=
              Finset.sum_le_sum fun x hx ↦ hSdeg x hx
      exact_mod_cast hsum
    have htarget : 2 + ((d : ℝ) - 2) / (2 * (d : ℝ) + 2) = 2 := by
      subst hd2
      norm_num
    rw [htarget]
    exact hH'_avg.trans (SimpleGraph.inducedAverageDegree_mono hH'G S)
  · have hd3 : 3 ≤ d := by omega
    have hv_in_S : ∀ j : Fin m, v j ∈ S := by
      intro j
      induction hj : j.1 using Nat.strong_induction_on generalizing j with
      | _ idx ih =>
        by_contra hvjS
        have hvjW : v j ∈ W := hv_memW j
        let Ylt := (Y j).filter fun u ↦ time u < time (v j)
        have hYge : ((Y j).filter fun u ↦ ¬ time u < time (v j)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
          have hu1Y : u₁ ∈ Y j := (Finset.mem_filter.mp hu₁).1
          have hu2Y : u₂ ∈ Y j := (Finset.mem_filter.mp hu₂).1
          have hnot1 : ¬ time u₁ < time (v j) := (Finset.mem_filter.mp hu₁).2
          have hnot2 : ¬ time u₂ < time (v j) := (Finset.mem_filter.mp hu₂).2
          have hadj1 : H'.Adj (v j) u₁ := (hY_walk j u₁ hu1Y).1
          have hadj2 : H'.Adj (v j) u₂ := (hY_walk j u₂ hu2Y).1
          have hu1W : u₁ ∈ W := (hH'_edgeW _ _ hadj1).2
          have hu2W : u₂ ∈ W := (hH'_edgeW _ _ hadj2).2
          have hgt1 : time (v j) < time u₁ := by
            by_contra hle1
            have hteq : time (v j) = time u₁ := by omega
            have hvj_lt : time (v j) < T :=
              lt_of_le_of_ne (hle _ hvjW) fun h ↦ hvjS ((hSiff _ hvjW).mpr h)
            have hu1S : u₁ ∉ S :=
              fun h ↦ (ne_of_lt hvj_lt) (hteq.trans ((hSiff _ hu1W).mp h))
            exact H'.ne_of_adj hadj1 (hinj _ hvjW hvjS _ hu1W hu1S hteq)
          have hgt2 : time (v j) < time u₂ := by
            by_contra hle2
            have hteq : time (v j) = time u₂ := by omega
            have hvj_lt : time (v j) < T :=
              lt_of_le_of_ne (hle _ hvjW) fun h ↦ hvjS ((hSiff _ hvjW).mpr h)
            have hu2S : u₂ ∉ S :=
              fun h ↦ (ne_of_lt hvj_lt) (hteq.trans ((hSiff _ hu2W).mp h))
            exact H'.ne_of_adj hadj2 (hinj _ hvjW hvjS _ hu2W hu2S hteq)
          exact huniq (v j) hvjW hvjS u₁ hu1W u₂ hu2W hadj1 hadj2 hgt1 hgt2
        have hYlt_card : 2 ≤ Ylt.card := by
          have hpart := Finset.card_filter_add_card_filter_not (s := Y j)
            (p := fun u ↦ time u < time (v j))
          have hYc : (Y j).card = d := hYcard j
          dsimp only [Ylt]
          omega
        rcases Finset.one_lt_card.mp (show 1 < Ylt.card by omega) with
          ⟨u₁, hu₁, u₂, hu₂, hne12⟩
        have hreach_X : ∀ u ∈ Ylt, ParentStep H' W S time u (v j) ∧
            ∃ a ∈ X, InSubtree H' W S time u a := by
          intro u hu
          have huY : u ∈ Y j := (Finset.mem_filter.mp hu).1
          have htu : time u < time (v j) := (Finset.mem_filter.mp hu).2
          rcases hY_walk j u huY with ⟨hadj, a, haP, p, _, hpno⟩
          have huW : u ∈ W := (hH'_edgeW _ _ hadj).2
          have hu_ltT : time u < T := lt_of_lt_of_le htu (hle _ hvjW)
          have huS : u ∉ S := fun h ↦ (ne_of_lt hu_ltT) ((hSiff _ huW).mp h)
          have hps : ParentStep H' W S time u (v j) := ⟨huW, huS, hvjW, hadj.symm, htu⟩
          have ha_sub : InSubtree H' W S time u a :=
            walk_inSubtree_of_not_mem_support hH'_edgeW hSiff hle huniq hinj hps p
              Relation.ReflTransGen.refl hpno
          have haX : a ∈ X := by
            rcases haP with haX | ⟨i, hi, rfl⟩
            · exact haX
            · have hviS : v i ∈ S := ih i.1 (hj ▸ hi) i rfl
              have hviW : v i ∈ W := hSW hviS
              have hti : time (v i) = T := (hSiff _ hviW).mp hviS
              have hle_u : time (v i) ≤ time u := inSubtree_time_le ha_sub
              omega
          exact ⟨hps, a, haX, ha_sub⟩
        rcases hreach_X u₁ hu₁ with ⟨hps1, a₁, ha₁X, ha₁sub⟩
        rcases hreach_X u₂ hu₂ with ⟨hps2, a₂, ha₂X, ha₂sub⟩
        exact hX_not_two_subtrees hps1 hps2 hne12 a₁ ha₁X a₂ ha₂X ha₁sub ha₂sub
    have hv_deg : ∀ k : Fin m, d ≤ (S.filter (H'.Adj (v k))).card := by
      intro k
      by_cases hall : ∀ u ∈ Y k, u ∈ S
      · rw [← hYcard k]
        exact Finset.card_le_card fun u hu ↦
          Finset.mem_filter.mpr ⟨hall u hu, (hY_walk k u hu).1⟩
      · push Not at hall
        rcases hall with ⟨u, huY, huS⟩
        rcases hY_walk k u huY with ⟨hvk_u, a, haP, p, _, hpno⟩
        have hvkS : v k ∈ S := hv_in_S k
        have hvkW : v k ∈ W := hSW hvkS
        have huW : u ∈ W := (hH'_edgeW _ _ hvk_u).2
        have htu_lt : time u < time (v k) := by
          have htvk : time (v k) = T := (hSiff _ hvkW).mp hvkS
          have htu_le : time u ≤ T := hle _ huW
          have htu_ne : time u ≠ T := fun h ↦ huS ((hSiff _ huW).mpr h)
          omega
        have hps_u : ParentStep H' W S time u (v k) := ⟨huW, huS, hvkW, hvk_u.symm, htu_lt⟩
        have ha_sub : InSubtree H' W S time u a :=
          walk_inSubtree_of_not_mem_support hH'_edgeW hSiff hle huniq hinj hps_u p
            Relation.ReflTransGen.refl hpno
        have haX : a ∈ X := by
          rcases haP with haX | ⟨i, _, rfl⟩
          · exact haX
          · have hti : time (v i) = T := (hSiff _ (hSW (hv_in_S i))).mp (hv_in_S i)
            have hle_u : time (v i) ≤ time u := inSubtree_time_le ha_sub
            have htvk : time (v k) = T := (hSiff _ hvkW).mp hvkS
            omega
        have hX_sub : ∀ x ∈ X, InSubtree H' W S time u x := by
          intro x hx
          rcases hX_walk a haX x hx with ⟨q, hqX⟩
          have hqno : v k ∉ q.support := fun h ↦ hv_notX k (hqX (v k) h)
          exact walk_inSubtree_of_not_mem_support hH'_edgeW hSiff hle huniq hinj hps_u q
            ha_sub hqno
        by_cases hk0 : k.1 = 0
        · have hYk_card : (Y k).card = d := hYcard k
          have hY_gt1 : 1 < (Y k).card := by omega
          rcases Finset.exists_mem_ne hY_gt1 u with ⟨u', hu'Y, hu'ne⟩
          rcases hY_walk k u' hu'Y with ⟨hvk_u', a', ha'P, p', _, hp'no⟩
          have ha'X : a' ∈ X := by
            rcases ha'P with ha'X | ⟨i, hi, _⟩
            · exact ha'X
            · omega
          have ha'_sub : InSubtree H' W S time u a' := hX_sub a' ha'X
          have hp'rev_no : v k ∉ p'.reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]
            exact hp'no
          have hu'_sub : InSubtree H' W S time u u' :=
            walk_inSubtree_of_not_mem_support hH'_edgeW hSiff hle huniq hinj hps_u
              p'.reverse ha'_sub hp'rev_no
          have hu'W : u' ∈ W := (hH'_edgeW _ _ hvk_u').2
          have htu'_lt : time u' < time (v k) :=
            lt_of_le_of_lt (inSubtree_time_le hu'_sub) htu_lt
          have hu'S : u' ∉ S := by
            intro h
            have h1 : time u' = T := (hSiff _ hu'W).mp h
            have h2 : time (v k) = T := (hSiff _ hvkW).mp hvkS
            omega
          have hps_u' : ParentStep H' W S time u' (v k) := ⟨hu'W, hu'S, hvkW, hvk_u'.symm, htu'_lt⟩
          exact (not_inSubtree_of_parentStep_ne huniq hps_u hps_u' hu'ne.symm hu'_sub
            Relation.ReflTransGen.refl).elim
        · let j0 : Fin m := ⟨0, hX_pos⟩
          have hj0_ne_k : j0 ≠ k := fun h ↦ hk0 (congrArg Fin.val h).symm
          have hv0_ne_vk : v j0 ≠ v k := fun h ↦ hj0_ne_k (hv_inj h)
          have hv0S : v j0 ∈ S := hv_in_S j0
          have hv0W : v j0 ∈ W := hSW hv0S
          let φ : V → V := fun w ↦ if w = v k then v j0 else w
          have hφ_inj : Set.InjOn φ (Y j0 : Set V) := by
            intro w₁ hw₁ w₂ hw₂ hfeq
            have hw1_ne : w₁ ≠ v j0 := (H'.ne_of_adj (hY_walk j0 w₁ hw₁).1).symm
            have hw2_ne : w₂ ≠ v j0 := (H'.ne_of_adj (hY_walk j0 w₂ hw₂).1).symm
            by_cases h1 : w₁ = v k <;> by_cases h2 : w₂ = v k
            · exact h1.trans h2.symm
            · have hfeq' : v j0 = w₂ := by simpa [φ, h1, h2] using hfeq
              exact (hw2_ne hfeq'.symm).elim
            · have hfeq' : w₁ = v j0 := by simpa [φ, h1, h2] using hfeq
              exact (hw1_ne hfeq').elim
            · simpa [φ, h1, h2] using hfeq
          have hφ_mem : ∀ w ∈ Y j0, φ w ∈ S.filter (H'.Adj (v k)) := by
            intro w hwY
            rcases hY_walk j0 w hwY with ⟨hv0_w, aw, hawP, pw, hpw_len, _⟩
            by_cases hwk : w = v k
            · simp only [φ, ite_eq_left_iff.mpr (fun h ↦ (h hwk).elim)]
              refine Finset.mem_filter.mpr ⟨hv0S, ?_⟩
              exact hwk ▸ hv0_w.symm
            · simp only [φ, ite_eq_right_iff.mpr (fun h ↦ (hwk h).elim)]
              have hawX : aw ∈ X := by
                rcases hawP with hawX | ⟨i, hi, _⟩
                · exact hawX
                · exact (Nat.not_lt_zero i.1 hi).elim
              have haw_sub : InSubtree H' W S time u aw := hX_sub aw hawX
              have hw_not_sub : ¬ InSubtree H' W S time u w := by
                intro hw_sub
                have hv0_not_sub : ¬ InSubtree H' W S time u (v j0) := by
                  intro hsub
                  have h1 : time (v j0) ≤ time u := inSubtree_time_le hsub
                  have h2 : time (v j0) = T := (hSiff _ hv0W).mp hv0S
                  have h3 : time (v k) = T := (hSiff _ hvkW).mp hvkS
                  omega
                have hwW : w ∈ W := (hH'_edgeW _ _ hv0_w).2
                have hsep := subtree_separation hSiff hle huniq hinj hps_u hwW hv0W
                  hv0_w.symm hw_sub hv0_not_sub
                exact hv0_ne_vk hsep.2
              have hadj_vk_w : H'.Adj (v k) w := by
                rcases eq_or_adj_of_walk_le_two hH'_edgeW hSiff hle huniq hinj hps_u
                    pw hpw_len hw_not_sub haw_sub with rfl | hadj
                · exact (hwk rfl).elim
                · exact hadj
              have hwS : w ∈ S := by
                by_contra hwS
                have hwW : w ∈ W := (hH'_edgeW _ _ hv0_w).2
                have htw_lt : time w < T :=
                  lt_of_le_of_ne (hle _ hwW) fun h ↦ hwS ((hSiff _ hwW).mpr h)
                have ht0 : time (v j0) = T := (hSiff _ hv0W).mp hv0S
                have htk : time (v k) = T := (hSiff _ hvkW).mp hvkS
                exact hv0_ne_vk (huniq w hwW hwS (v j0) hv0W (v k) hvkW
                  hv0_w.symm hadj_vk_w.symm (by omega) (by omega))
              exact Finset.mem_filter.mpr ⟨hwS, hadj_vk_w⟩
          have hcard_img : ((Y j0).image φ).card = d := by
            rw [Finset.card_image_of_injOn hφ_inj, hYcard j0]
          rw [← hcard_img]
          exact Finset.card_le_card fun z hz ↦ by
            rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
            exact hφ_mem w hw
    let Vnew : Finset V := Finset.univ.image v
    have hVnew_sub_S : Vnew ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hv_in_S j
    have hVnew_card : Vnew.card = X.card := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    have hX_le_S : X.card ≤ S.card := by
      rw [← hVnew_card]
      exact Finset.card_le_card hVnew_sub_S
    have hS_le_W : S.card ≤ (2 * d + 2) * X.card := (Finset.card_le_card hSW).trans hW_card
    refine ⟨S, hS_ne, hS_le_W, ?_⟩
    have hH'_avg : 2 + ((d : ℝ) - 2) / (2 * (d : ℝ) + 2) ≤ H'.inducedAverageDegree S := by
      rw [inducedAverageDegree_eq_twoEdgeCount_div]
      have hsum_nat : 2 * S.card + (d - 2) * X.card ≤ twoEdgeCount H' S := by
        unfold twoEdgeCount
        rw [← Finset.sum_sdiff hVnew_sub_S]
        have h1 : d * Vnew.card ≤ ∑ x ∈ Vnew, (S.filter (H'.Adj x)).card := by
          calc d * Vnew.card = ∑ _x ∈ Vnew, d := by simp [Finset.sum_const, mul_comm]
            _ ≤ ∑ x ∈ Vnew, (S.filter (H'.Adj x)).card := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
                exact hv_deg k
        have h2 : 2 * (S \ Vnew).card ≤ ∑ x ∈ S \ Vnew, (S.filter (H'.Adj x)).card := by
          calc 2 * (S \ Vnew).card = ∑ _x ∈ S \ Vnew, 2 := by simp [Finset.sum_const, mul_comm]
            _ ≤ ∑ x ∈ S \ Vnew, (S.filter (H'.Adj x)).card :=
                Finset.sum_le_sum fun x hx ↦ hSdeg x (Finset.mem_sdiff.mp hx).1
        have hcard_sdiff : (S \ Vnew).card = S.card - Vnew.card :=
          Finset.card_sdiff_of_subset hVnew_sub_S
        rw [hVnew_card] at h1 hcard_sdiff
        have hlin : 2 * S.card + (d - 2) * X.card =
            2 * (S.card - X.card) + d * X.card := by
          zify [hX_le_S, hd]
          ring
        omega
      have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
      have hden_pos : (0 : ℝ) < 2 * (d : ℝ) + 2 := by positivity
      have hsum_r : 2 * (S.card : ℝ) + ((d : ℝ) - 2) * (X.card : ℝ) ≤
          (twoEdgeCount H' S : ℝ) := by
        have hcast : ((2 * S.card + (d - 2) * X.card : ℕ) : ℝ) ≤
            (twoEdgeCount H' S : ℝ) := Nat.cast_le.mpr hsum_nat
        push_cast [Nat.cast_sub hd] at hcast
        exact hcast
      have hS_le_r : (S.card : ℝ) ≤ (2 * (d : ℝ) + 2) * (X.card : ℝ) := by
        exact_mod_cast hS_le_W
      have hd_sub_nonneg : (0 : ℝ) ≤ (d : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hfrac_le : ((d : ℝ) - 2) / (2 * (d : ℝ) + 2) ≤
          ((d : ℝ) - 2) * (X.card : ℝ) / (S.card : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hS_pos_r]
        nlinarith
      have hstep1 : 2 + ((d : ℝ) - 2) * (X.card : ℝ) / (S.card : ℝ) ≤
          (twoEdgeCount H' S : ℝ) / (S.card : ℝ) := by
        have heq : (2 * (S.card : ℝ) + ((d : ℝ) - 2) * (X.card : ℝ)) / (S.card : ℝ) =
            2 + ((d : ℝ) - 2) * (X.card : ℝ) / (S.card : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ (2 : ℝ) (ne_of_gt hS_pos_r)]
        rw [← heq]
        exact div_le_div_of_nonneg_right hsum_r (le_of_lt hS_pos_r)
      linarith
    exact hH'_avg.trans (SimpleGraph.inducedAverageDegree_mono hH'G S)

/-- Finite case of the density lemma for $d$-critical sets: if $d \ge 2$, $G[X]$ is connected,
and $C_d(X)$ contains a finite superset $C'$ of $X$ with $|C'| \ge 2|X|$, then there exists a
nonempty finite subset $S \subseteq V$ of size at most $(2d + 2)|X|$ whose induced average
degree is at least $2 + (d - 2)/(2d + 2)$. -/
theorem exists_dense_subgraph_of_card_criticalSet_ge_two_mul
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {d : ℕ}
    (hd : 2 ≤ d)
    (hconn : (G.induce (X : Set V)).Connected)
    (hbig : ∃ C' : Finset V, (X : Set V) ⊆ C' ∧ (C' : Set V) ⊆ criticalSet G d (X : Set V) ∧
      2 * X.card ≤ C'.card) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ (2 * d + 2) * X.card ∧
      2 + ((d : ℝ) - 2) / (2 * (d : ℝ) + 2) ≤ G.inducedAverageDegree S := by
  classical
  have hX_ne : X.Nonempty := by
    rcases hconn.nonempty with ⟨⟨x, hx⟩⟩
    exact ⟨x, hx⟩
  have hX_pos : 0 < X.card := hX_ne.card_pos
  rcases hbig with ⟨C', hXC', hC'crit, hC'card⟩
  rcases exists_percolationSeq_covering hC'crit with ⟨L₀, hL₀, hL₀cov⟩
  have hL₀len : X.card ≤ L₀.length := by
    have hsub : C' ⊆ X ∪ L₀.toFinset := by
      intro w hw
      rcases hL₀cov w hw with hwX | hwL
      · exact Finset.mem_union_left _ hwX
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hwL)
    have hle1 : C'.card ≤ (X ∪ L₀.toFinset).card := Finset.card_le_card hsub
    have hle2 : (X ∪ L₀.toFinset).card ≤ X.card + L₀.toFinset.card := Finset.card_union_le _ _
    have hle3 : L₀.toFinset.card ≤ L₀.length := List.toFinset_card_le L₀
    omega
  let m : ℕ := X.card
  let L : List V := L₀.take m
  have hL : IsPercolationSeq G d X L := isPercolationSeq_take hL₀ m
  have hLlen : L.length = m := List.length_take_of_le hL₀len
  let v : Fin m → V := fun j ↦ L[j.1]'(by omega)
  have hv_inj : Function.Injective v := by
    intro i j hij
    ext
    have hi : i.1 < L.length := by omega
    have hj : j.1 < L.length := by omega
    exact (List.Nodup.getElem_inj_iff hL.1).mp hij
  have hv_notX : ∀ j : Fin m, v j ∉ X :=
    fun j ↦ hL.2.1 (v j) (List.getElem_mem _)
  let P : Fin m → Set V := fun j ↦ (X : Set V) ∪ {w : V | ∃ i : Fin m, i < j ∧ v i = w}
  have hex_Y : ∀ j : Fin m, ∃ Y : Finset V, Y.card = d ∧
      ∀ u ∈ Y, G.Adj (v j) u ∧ WithinDistTwoWithout G (v j) (P j) u := by
    intro j
    have hj_lt : j.1 < L.length := by omega
    have hstep := hL.2.2 j.1 hj_lt
    rw [mem_criticalStep_iff] at hstep
    rcases hstep with hv_in | ⟨T₀, hdT₀, hT₀⟩
    · rcases hv_in with hvX | hv_take
      · exact (hv_notX j hvX).elim
      · rcases List.mem_iff_getElem.mp hv_take with ⟨i, hi_len, hi_eq⟩
        rw [List.length_take] at hi_len
        have hi_lt : i < j.1 := lt_of_lt_of_le hi_len (Nat.min_le_left _ _)
        rw [List.getElem_take] at hi_eq
        have heq_idx : i = j.1 := (List.Nodup.getElem_inj_iff hL.1).mp hi_eq
        omega
    · obtain ⟨Y, hYT₀, hYcard⟩ := Finset.exists_subset_card_eq hdT₀
      refine ⟨Y, hYcard, fun u hu ↦ ⟨(hT₀ u (hYT₀ hu)).1, (hT₀ u (hYT₀ hu)).2.mono ?_⟩⟩
      rintro w (hwX | hw_take)
      · exact Or.inl hwX
      · rcases List.mem_iff_getElem.mp hw_take with ⟨i, hi_len, hi_eq⟩
        rw [List.length_take] at hi_len
        have hi_lt : i < j.1 := lt_of_lt_of_le hi_len (Nat.min_le_left _ _)
        rw [List.getElem_take] at hi_eq
        exact Or.inr ⟨⟨i, lt_trans hi_lt j.2⟩, hi_lt, hi_eq⟩
  choose Y hYcard hYprop using hex_Y
  have hex_wit : ∀ (j : Fin m) (u : {u // u ∈ Y j}),
      ∃ (A : Finset V) (K : SimpleGraph V),
        A.card ≤ 2 ∧ K ≤ G ∧ K.Adj (v j) u.1 ∧
        (∀ x y, K.Adj x y → (x ∈ A ∨ x = v j ∨ x ∈ P j) ∧ (y ∈ A ∨ y = v j ∨ y ∈ P j)) ∧
        ∃ a ∈ P j, ∃ p : K.Walk u.1 a, p.length ≤ 2 ∧ v j ∉ p.support :=
    fun j u ↦ exists_witness_edgeGraph (hYprop j u.1 u.2).1 (hYprop j u.1 u.2).2
  choose A K hAcard hKG hKvu hKverts hKwalk using hex_wit
  let Vnew : Finset V := Finset.univ.image v
  let Aall : Finset V := Finset.univ.biUnion fun j : Fin m ↦
    (Y j).attach.biUnion fun u ↦ A j u
  let W : Finset V := X ∪ Vnew ∪ Aall
  have hW_card : W.card ≤ (2 * d + 2) * X.card := by
    have hVnew_card : Vnew.card = m := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    have hAall_card : Aall.card ≤ 2 * d * m := by
      calc Aall.card
          ≤ ∑ j : Fin m, ((Y j).attach.biUnion fun u ↦ A j u).card := Finset.card_biUnion_le
        _ ≤ ∑ j : Fin m, ∑ u ∈ (Y j).attach, (A j u).card :=
            Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ j : Fin m, ∑ _u ∈ (Y j).attach, 2 :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦ hAcard j u
        _ = ∑ j : Fin m, (Y j).card * 2 := by
            simp [Finset.sum_const, Finset.card_attach]
        _ = ∑ _j : Fin m, d * 2 := by simp [hYcard]
        _ = 2 * d * m := by
            simp [Finset.sum_const, Fintype.card_fin]
            ring
    have h1 : W.card ≤ (X ∪ Vnew).card + Aall.card := Finset.card_union_le _ _
    have h2 : (X ∪ Vnew).card ≤ X.card + Vnew.card := Finset.card_union_le _ _
    have hm_eq : m = X.card := rfl
    nlinarith
  let GX : SimpleGraph V := SimpleGraph.fromRel fun x y ↦ x ∈ X ∧ y ∈ X ∧ G.Adj x y
  let H' : SimpleGraph V := GX ⊔ ⨆ j : Fin m, ⨆ u : {u // u ∈ Y j}, K j u
  have hH'G : H' ≤ G := by
    refine sup_le ?_ (iSup_le fun j ↦ iSup_le fun u ↦ hKG j u)
    intro x y hxy
    simp only [GX, SimpleGraph.fromRel_adj] at hxy
    rcases hxy.2 with ⟨_, _, hGxy⟩ | ⟨_, _, hGyx⟩
    · exact hGxy
    · exact hGyx.symm
  have hK_le_H' : ∀ (j : Fin m) (u : {u // u ∈ Y j}), K j u ≤ H' :=
    fun j u ↦ (le_iSup (fun u' ↦ K j u') u).trans
      ((le_iSup (fun j' ↦ ⨆ u', K j' u') j).trans le_sup_right)
  have hH'_edgeW : ∀ x y, H'.Adj x y → x ∈ W ∧ y ∈ W := by
    have hmemP : ∀ (j : Fin m) (z : V), z ∈ P j → z ∈ W := by
      intro j z hz
      rcases hz with hzX | ⟨i, _, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzX)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))
    intro x y hxy
    rcases hxy with hGX | hKsup
    · simp only [GX, SimpleGraph.fromRel_adj] at hGX
      rcases hGX.2 with ⟨hxX, hyX, _⟩ | ⟨hyX, hxX, _⟩
      · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hxX),
          Finset.mem_union_left _ (Finset.mem_union_left _ hyX)⟩
      · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hxX),
          Finset.mem_union_left _ (Finset.mem_union_left _ hyX)⟩
    · rw [SimpleGraph.iSup_adj] at hKsup
      rcases hKsup with ⟨j, hKsup'⟩
      rw [SimpleGraph.iSup_adj] at hKsup'
      rcases hKsup' with ⟨u, hKxy⟩
      have hv_in : ∀ z, z ∈ A j u ∨ z = v j ∨ z ∈ P j → z ∈ W := by
        rintro z (hzA | rfl | hzP)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_biUnion.mpr ⟨u, Finset.mem_attach _ u, hzA⟩⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j)))
        · exact hmemP j z hzP
      have hxy' := hKverts j u x y hKxy
      exact ⟨hv_in x hxy'.1, hv_in y hxy'.2⟩
  have hX_walk : ∀ x ∈ X, ∀ y ∈ X, ∃ p : H'.Walk x y, ∀ z ∈ p.support, z ∈ X := by
    intro x hx y hy
    obtain ⟨q⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
    let f : G.induce (X : Set V) →g H' :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b hab
          refine Or.inl ?_
          simp only [GX, SimpleGraph.fromRel_adj]
          exact ⟨G.ne_of_adj hab, Or.inl ⟨a.2, b.2, hab⟩⟩ }
    refine ⟨q.map f, ?_⟩
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨a, _, rfl⟩
    exact a.2
  have hY_walk : ∀ (j : Fin m) (u : V), u ∈ Y j →
      H'.Adj (v j) u ∧
        ∃ a, (a ∈ X ∨ ∃ i : Fin m, i < j ∧ v i = a) ∧
          ∃ p : H'.Walk u a, p.length ≤ 2 ∧ v j ∉ p.support := by
    intro j u hu
    let u' : {u // u ∈ Y j} := ⟨u, hu⟩
    refine ⟨hK_le_H' j u' (hKvu j u'), ?_⟩
    rcases hKwalk j u' with ⟨a, haP, p, hplen, hpno⟩
    refine ⟨a, haP, p.map (Hom.ofLE (hK_le_H' j u')), by simpa using hplen, ?_⟩
    simpa [Walk.support_map] using hpno
  have hv_memW : ∀ j : Fin m, v j ∈ W := fun j ↦
    Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j)))
  exact exists_dense_twoCore_of_witness hd hX_pos v hv_inj hv_notX hv_memW Y hYcard hW_card
    hH'G hH'_edgeW hX_walk hY_walk

/-- Finite-vertex specialization of `exists_dense_subgraph_of_card_criticalSet_ge_two_mul`:
when `V` is finite and `2 * X.card ≤ (criticalSet G d X).ncard`, there exists a nonempty
`S : Finset V` of size at most `(2 * d + 2) * X.card` with induced average degree at least
`2 + (d - 2) / (2 * d + 2)`. -/
theorem exists_dense_subgraph_of_ncard_criticalSet_ge_two_mul
    [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {d : ℕ}
    (hd : 2 ≤ d)
    (hconn : (G.induce (X : Set V)).Connected)
    (hbig : 2 * X.card ≤ (criticalSet G d (X : Set V)).ncard) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ (2 * d + 2) * X.card ∧
      2 + ((d : ℝ) - 2) / (2 * (d : ℝ) + 2) ≤ G.inducedAverageDegree S := by
  classical
  have hfin : (criticalSet G d (X : Set V)).Finite := Set.toFinite _
  refine exists_dense_subgraph_of_card_criticalSet_ge_two_mul hd hconn ?_
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact subset_criticalSet G d (X : Set V) hx
  · intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    exact hx
  · rwa [Set.ncard_eq_toFinset_card _ hfin] at hbig

/-- Sharpness counterexample at $d = 1$: on the complete graph $K_2$ with $X = \{0\}$, $G[X]$ is
connected and $|C_1(X)| = 2 = 2|X|$, yet every subset $S$ has induced average degree strictly
less than $2 + (1 - 2)/(2 \cdot 1 + 2) = 7/4$. -/
theorem exists_counterexample_density_of_critical_d_one :
    ∃ (G : SimpleGraph (Fin 2)) (X : Finset (Fin 2)),
      (G.induce (X : Set (Fin 2))).Connected ∧
      2 * X.card ≤ (criticalSet G 1 (X : Set (Fin 2))).ncard ∧
      ∀ [DecidableRel G.Adj] (S : Finset (Fin 2)),
        G.inducedAverageDegree S < 2 + ((1 : ℝ) - 2) / (2 * (1 : ℝ) + 2) := by
  refine ⟨⊤, {0}, ?_, ?_, ?_⟩
  · have : Nonempty (({0} : Finset (Fin 2)) : Set (Fin 2)) := ⟨⟨0, by simp⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : a.1 = 0 := Finset.mem_singleton.mp a.2
    have hb : b.1 = 0 := Finset.mem_singleton.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    rw [hab]
  · have hcrit : criticalSet (⊤ : SimpleGraph (Fin 2)) 1 (({0} : Finset (Fin 2)) : Set (Fin 2)) =
        Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      fin_cases x
      · exact subset_criticalSet _ _ _ (by simp)
      · refine mem_criticalSet_iff.mpr ⟨1, ?_⟩
        rw [criticalIter_succ, criticalIter_zero, mem_criticalStep_iff]
        refine Or.inr ⟨{0}, by simp, ?_⟩
        intro u hu
        rw [Finset.mem_singleton] at hu
        subst hu
        exact ⟨by decide, withinDistTwoWithout_iff.mpr ⟨by decide, Or.inl (by simp)⟩⟩
    rw [hcrit, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    simp
  · intro _ S
    have hle1 : (⊤ : SimpleGraph (Fin 2)).inducedAverageDegree S ≤ 1 := by
      rw [inducedAverageDegree_eq_twoEdgeCount_div]
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp [twoEdgeCount]
      · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
        rw [div_le_one hSpos]
        have hsum : twoEdgeCount (⊤ : SimpleGraph (Fin 2)) S ≤ S.card := by
          unfold twoEdgeCount
          calc ∑ v ∈ S, (S.filter ((⊤ : SimpleGraph (Fin 2)).Adj v)).card
              ≤ ∑ _v ∈ S, 1 := by
                refine Finset.sum_le_sum fun v _ ↦ ?_
                have hsub : S.filter ((⊤ : SimpleGraph (Fin 2)).Adj v) ⊆ Finset.univ.erase v := by
                  intro u hu
                  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj v u := (Finset.mem_filter.mp hu).2
                  exact Finset.mem_erase.mpr ⟨hadj.symm, Finset.mem_univ u⟩
                have hcard := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
                  Fintype.card_fin] at hcard
                exact hcard
            _ = S.card := by simp
        exact_mod_cast hsum
    linarith

end FiniteCase

end Papers.arxiv_2406_04260
