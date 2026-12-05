module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.SixVertexClassify

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 5 Relations, Part 1: Local Motif Predicates and Isomorphism Invariance

This module defines the local 6-vertex motif counts `localRelSetCard` and `localRelCount` for
Proposition 5 (`\label{relations}`, lines 302--333) of Reimbay Reimbayev, *"The Lower Bound for
Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"*
(`arXiv:2409.10620v1`), together with degree-2 characterizations of induced `C₄` and `C₅` subgraphs
and invariance of the local motif counts under graph isomorphisms.

## Main declarations

- `isTriSub`, `isTriSub_def`, `isQuadSub`, `isQuadSub_def`, `isPentSub`, `isPentSub_def`:
  predicates for 3-, 4-, and 5-vertex induced cycles and their definitional unfoldings.
- `isQuadSub_iff_deg_two`, `isPentSub_iff_deg_two`: induced `2`-regularity characterizations.
- `localRelSetCard`, `localRelSetCard_def`, `localRelCount`, `localRelCount_def`: per-6-subset
  and global motif counts for each of the seven relations `r : Fin 7`.
- `isTriSub_map`, `isQuadSub_map`, `isPentSub_map`: isomorphism invariance of cycle predicates.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Proposition 5 (`\label{relations}`, lines 302--333): local motif definitions for the seven
    double-counting identities.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

section LocalMotifs

variable {V : Type*}

/-- Predicate on 3-element vertex subsets inducing a triangle `K₃`. -/
def isTriSub (G : SimpleGraph V) (T : Finset V) : Prop :=
  T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v

/-- Definitional unfolding of `isTriSub`. -/
theorem isTriSub_def (G : SimpleGraph V) (T : Finset V) :
    isTriSub G T = (T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) := by
  unfold isTriSub
  rfl

/-- Equivalence between `isTriSub` and inducing `cycleGraph 3`. -/
theorem isTriSub_iff_iso_cycleThree {G : SimpleGraph V} {T : Finset V} :
    isTriSub G T ↔ T.card = 3 ∧ Nonempty (cycleGraph 3 ≃g G.induce (T : Set V)) := by
  classical
  constructor
  · rintro ⟨hc3, hcliq⟩
    refine ⟨hc3, ?_⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hc3
    have e : (⊤ : SimpleGraph (Fin 3)) ≃g G.induce (({u, v, w} : Finset V) : Set V) :=
      { toFun := ![⟨u, by simp⟩, ⟨v, by simp⟩, ⟨w, by simp⟩]
        invFun := fun x ↦ if x.1 = u then 0 else if x.1 = v then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> simp [huv.symm, huw.symm, hvw.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [huv.symm, huw.symm, hvw.symm]
        map_rel_iff' := by
          intro i j
          have h1 : G.Adj u v := hcliq u (by simp) v (by simp) huv
          have h2 : G.Adj u w := hcliq u (by simp) w (by simp) huw
          have h3 : G.Adj v w := hcliq v (by simp) w (by simp) hvw
          fin_cases i <;> fin_cases j <;> dsimp only <;>
            first
            | exact iff_of_true (by
                simp only [comap_adj, Function.Embedding.coe_subtype]
                first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 |
                  exact h3.symm) (by decide)
            | exact iff_of_false (by simp) (by decide) }
    rw [cycleGraph_three_eq_top]
    exact ⟨e⟩
  · rintro ⟨hc3, ⟨φ⟩⟩
    refine ⟨hc3, fun x hx y hy hxy ↦ ?_⟩
    have hij : φ.symm ⟨x, hx⟩ ≠ φ.symm ⟨y, hy⟩ :=
      fun h ↦ hxy (congrArg Subtype.val (φ.symm.injective h))
    have htop : (⊤ : SimpleGraph (Fin 3)).Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) := hij
    rw [← cycleGraph_three_eq_top] at htop
    simpa using φ.map_adj_iff.mpr htop

/-- Predicate on 4-element vertex subsets inducing a 4-cycle `C₄`. -/
def isQuadSub (G : SimpleGraph V) (Q : Finset V) : Prop :=
  Q.card = 4 ∧ Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V))

/-- Definitional unfolding of `isQuadSub`. -/
theorem isQuadSub_def (G : SimpleGraph V) (Q : Finset V) :
    isQuadSub G Q = (Q.card = 4 ∧ Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V))) := by
  unfold isQuadSub
  rfl

/-- Degree-2 characterization of `isQuadSub`. -/
theorem isQuadSub_iff_deg_two {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Finset V} :
    isQuadSub G Q ↔ Q.card = 4 ∧ ∀ u ∈ Q, (Q.filter fun v ↦ G.Adj u v).card = 2 := by
  classical
  constructor
  · rintro ⟨hc4, ⟨φ⟩⟩
    refine ⟨hc4, fun u hu ↦ ?_⟩
    have hinj : Function.Injective (fun i : Fin 4 ↦ (φ i).1) :=
      Subtype.val_injective.comp φ.injective
    have hQ : Q = Finset.univ.image (fun i : Fin 4 ↦ (φ i).1) := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hc4]
    obtain ⟨iu, hiu⟩ : ∃ iu : Fin 4, φ iu = ⟨u, hu⟩ := ⟨φ.symm ⟨u, hu⟩, φ.apply_symm_apply _⟩
    have hfilt : (Q.filter fun v ↦ G.Adj u v) =
        (Finset.univ.filter fun j : Fin 4 ↦ (cycleGraph 4).Adj iu j).image
          (fun j ↦ (φ j).1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvQ, huv⟩
        rw [hQ, Finset.mem_image] at hvQ
        obtain ⟨j, _, rfl⟩ := hvQ
        refine ⟨j, ?_, rfl⟩
        have hadj : (G.induce (Q : Set V)).Adj (φ iu) (φ j) := by
          change G.Adj (φ iu).1 (φ j).1
          rw [hiu]
          exact huv
        exact φ.map_adj_iff.mp hadj
      · rintro ⟨j, hij, rfl⟩
        have hadj : (G.induce (Q : Set V)).Adj (φ iu) (φ j) := φ.map_adj_iff.mpr hij
        change G.Adj (φ iu).1 (φ j).1 at hadj
        rw [hiu] at hadj
        exact ⟨(φ j).2, hadj⟩
    rw [hfilt, Finset.card_image_of_injective _ hinj]
    clear hfilt hiu
    fin_cases iu <;> decide
  · rintro ⟨hc4, hdeg⟩
    refine ⟨hc4, ?_⟩
    obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, rfl⟩ :=
      Finset.card_eq_four.mp hc4
    have hadj2 : ∀ a ∈ ({v₀, v₁, v₂, v₃} : Finset V),
        ∃ x ∈ ({v₀, v₁, v₂, v₃} : Finset V),
        ∃ y ∈ ({v₀, v₁, v₂, v₃} : Finset V), x ≠ y ∧ G.Adj a x ∧ G.Adj a y := fun a ha ↦ by
      obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp (hdeg a ha)
      have hx : x ∈ ({v₀, v₁, v₂, v₃} : Finset V).filter fun v ↦ G.Adj a v := by
        rw [hEq]; simp
      have hy : y ∈ ({v₀, v₁, v₂, v₃} : Finset V).filter fun v ↦ G.Adj a v := by
        rw [hEq]; simp
      rw [Finset.mem_filter] at hx hy
      exact ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
    have hna2 : ∀ a ∈ ({v₀, v₁, v₂, v₃} : Finset V),
        ∃ z ∈ ({v₀, v₁, v₂, v₃} : Finset V), z ≠ a ∧ ¬ G.Adj a z := fun a ha ↦ by
      let S₀ : Finset V := {v₀, v₁, v₂, v₃}
      let A := S₀.filter fun v ↦ G.Adj a v
      have hc4' : S₀.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hcA : A.card = 2 := hdeg a ha
      have hne_rem : ((S₀.erase a) \ A).Nonempty := by
        rw [← Finset.card_pos]
        have hsubA : A ⊆ S₀.erase a := by
          intro v hv
          rw [Finset.mem_filter] at hv
          exact Finset.mem_erase.mpr ⟨hv.2.ne.symm, hv.1⟩
        rw [Finset.card_sdiff_of_subset hsubA, Finset.card_erase_of_mem ha, hc4', hcA]
        omega
      obtain ⟨z, hz⟩ := hne_rem
      rw [Finset.mem_sdiff, Finset.mem_erase] at hz
      refine ⟨z, hz.1.2, hz.1.1, fun haz ↦ hz.2 ?_⟩
      exact Finset.mem_filter.mpr ⟨hz.1.2, haz⟩
    obtain ⟨c, hcS, hc0, hna0c⟩ := hna2 v₀ (by simp)
    obtain ⟨w₁, hw1S, w₂, hw2S, hw12, h0w1, h0w2⟩ := hadj2 v₀ (by simp)
    have hcw1 : c ≠ w₁ := fun h ↦ hna0c (h ▸ h0w1)
    have hcw2 : c ≠ w₂ := fun h ↦ hna0c (h ▸ h0w2)
    have hcw1_adj : G.Adj c w₁ ∧ G.Adj c w₂ := by
      obtain ⟨p, hpS, q, hqS, hpq, hcp, hcq⟩ := hadj2 c hcS
      have hne_c : ∀ z ∈ ({v₀, v₁, v₂, v₃} : Finset V),
          z = v₀ ∨ z = c ∨ z = w₁ ∨ z = w₂ := by
        intro z hz
        have hsub : ({v₀, c, w₁, w₂} : Finset V) ⊆ {v₀, v₁, v₂, v₃} := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with h | h | h | h <;> simp [h, hcS, hw1S, hw2S]
        have hc4_new : ({v₀, c, w₁, w₂} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hc0.symm, h0w1.ne, h0w2.ne]),
            Finset.card_insert_of_notMem (by simp [hcw1, hcw2]), Finset.card_pair hw12]
        have hc4' : ({v₀, v₁, v₂, v₃} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [← heq] at hz
        simpa using hz
      have hp' : p = w₁ ∨ p = w₂ := by
        rcases hne_c p hpS with hp0 | hpc | hp1 | hp2
        · exact absurd (hp0 ▸ hcp).symm hna0c
        · exact absurd (hpc ▸ hcp) G.irrefl
        · exact Or.inl hp1
        · exact Or.inr hp2
      have hq' : q = w₁ ∨ q = w₂ := by
        rcases hne_c q hqS with hq0 | hqc | hq1 | hq2
        · exact absurd (hq0 ▸ hcq).symm hna0c
        · exact absurd (hqc ▸ hcq) G.irrefl
        · exact Or.inl hq1
        · exact Or.inr hq2
      rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact absurd rfl hpq
      · exact ⟨hcp, hcq⟩
      · exact ⟨hcq, hcp⟩
      · exact absurd rfl hpq
    have hna12 : ¬ G.Adj w₁ w₂ := fun h12' ↦ by
      have hw1_sub : ({v₀, c, w₂} : Finset V) ⊆
          ({v₀, v₁, v₂, v₃} : Finset V).filter fun v ↦ G.Adj w₁ v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨by simp, h0w1.symm⟩
        · exact Finset.mem_filter.mpr ⟨hcS, hcw1_adj.1.symm⟩
        · exact Finset.mem_filter.mpr ⟨hw2S, h12'⟩
      have hc3 : ({v₀, c, w₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc0.symm, h0w2.ne]),
          Finset.card_pair hcw2]
      have hle := hc3 ▸ Finset.card_le_card hw1_sub
      rw [hdeg w₁ hw1S] at hle
      omega
    have hSet : ({v₀, v₁, v₂, v₃} : Finset V) = {v₀, w₁, c, w₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h <;> simp [h, hw1S, hcS, hw2S]
      · have hc4_new : ({v₀, w₁, c, w₂} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h0w1.ne, hc0.symm, h0w2.ne]),
            Finset.card_insert_of_notMem (by simp [hcw1.symm, hw12]),
            Finset.card_pair hcw2]
        have hc4' : ({v₀, v₁, v₂, v₃} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        omega
    rw [hSet]
    let f : Fin 4 ≃ (({v₀, w₁, c, w₂} : Finset V) : Set V) :=
      { toFun := ![⟨v₀, by simp⟩, ⟨w₁, by simp⟩, ⟨c, by simp⟩, ⟨w₂, by simp⟩]
        invFun := fun x ↦
          if x.1 = v₀ then 0 else if x.1 = w₁ then 1 else if x.1 = c then 2 else 3
        left_inv := fun i ↦ by
          fin_cases i <;>
            simp [h0w1.ne.symm, hc0, h0w2.ne.symm, hcw1, hw12.symm, hcw2.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            simp [h0w1.ne.symm, hc0, h0w2.ne.symm, hcw1, hw12.symm, hcw2.symm] }
    refine ⟨f, fun {i j} ↦ ?_⟩
    have hna_c0 : ¬ G.Adj c v₀ := fun h ↦ hna0c h.symm
    have hna_21 : ¬ G.Adj w₂ w₁ := fun h ↦ hna12 h.symm
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | exact iff_of_true (by
          simp only [comap_adj, Function.Embedding.coe_subtype, f, Equiv.coe_fn_mk]
          first | exact h0w1 | exact h0w1.symm | exact h0w2 | exact h0w2.symm |
            exact hcw1_adj.1 | exact hcw1_adj.1.symm | exact hcw1_adj.2 | exact hcw1_adj.2.symm)
          (by decide)
      | exact iff_of_false (by
          simp only [comap_adj, Function.Embedding.coe_subtype, f, Equiv.coe_fn_mk]
          first | exact G.irrefl | exact hna0c | exact hna_c0 | exact hna12 | exact hna_21)
          (by decide)

/-- Predicate on 5-element vertex subsets inducing a 5-cycle `C₅`. -/
def isPentSub (G : SimpleGraph V) (P : Finset V) : Prop :=
  P.card = 5 ∧ Nonempty (cycleGraph 5 ≃g G.induce (P : Set V))

/-- Definitional unfolding of `isPentSub`. -/
theorem isPentSub_def (G : SimpleGraph V) (P : Finset V) :
    isPentSub G P = (P.card = 5 ∧ Nonempty (cycleGraph 5 ≃g G.induce (P : Set V))) := by
  unfold isPentSub
  rfl

private lemma deg2_five_no_tri {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hc5 : P.card = 5)
    (hdeg : ∀ u ∈ P, (P.filter fun v ↦ G.Adj u v).card = 2)
    {a b c : V} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ P := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc.ne]
  have hrem : (P \ {a, b, c}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hc3, hc5]
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hrem
  have hxP : x ∈ P := (Finset.mem_sdiff.mp (hEq ▸ Finset.mem_insert_self x _)).1
  have hx_not : x ∉ ({a, b, c} : Finset V) :=
    (Finset.mem_sdiff.mp (hEq ▸ Finset.mem_insert_self x _)).2
  have hfull_a : P.filter (fun v ↦ G.Adj a v) = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hb, hab⟩
      · exact Finset.mem_filter.mpr ⟨hc, hac⟩
    · rw [Finset.card_pair hbc.ne, hdeg a ha]
  have hfull_b : P.filter (fun v ↦ G.Adj b v) = {a, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, hab.symm⟩
      · exact Finset.mem_filter.mpr ⟨hc, hbc⟩
    · rw [Finset.card_pair hac.ne, hdeg b hb]
  have hfull_c : P.filter (fun v ↦ G.Adj c v) = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, hac.symm⟩
      · exact Finset.mem_filter.mpr ⟨hb, hbc.symm⟩
    · rw [Finset.card_pair hab.ne, hdeg c hc]
  have hx_sub : P.filter (fun v ↦ G.Adj x v) ⊆ {y} := by
    intro z hz
    rw [Finset.mem_filter] at hz
    by_contra hzy
    rw [Finset.mem_singleton] at hzy
    have hz_in3 : z ∈ ({a, b, c} : Finset V) := by
      by_contra hnz
      have hz_rem : z ∈ P \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hz.1, hnz⟩
      rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hz_rem
      rcases hz_rem with rfl | rfl
      · exact G.irrefl hz.2
      · exact hzy rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in3
    rcases hz_in3 with hz_eq | hz_eq | hz_eq
    · have hmem : x ∈ P.filter (fun v ↦ G.Adj z v) := Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
      rw [hz_eq, hfull_a] at hmem
      exact hx_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
    · have hmem : x ∈ P.filter (fun v ↦ G.Adj z v) := Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
      rw [hz_eq, hfull_b] at hmem
      exact hx_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
    · have hmem : x ∈ P.filter (fun v ↦ G.Adj z v) := Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
      rw [hz_eq, hfull_c] at hmem
      exact hx_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
  have hle := Finset.card_le_card hx_sub
  rw [hdeg x hxP, Finset.card_singleton] at hle
  omega

private lemma deg2_five_no_c4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hc5 : P.card = 5)
    (hdeg : ∀ u ∈ P, (P.filter fun v ↦ G.Adj u v).card = 2)
    {a b c d : V} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  classical
  have hsub : ({a, b, c, d} : Finset V) ⊆ P := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hc4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac, hda.ne.symm]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd]),
      Finset.card_pair hcd.ne]
  have hrem : (P \ {a, b, c, d}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hc4, hc5]
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hrem
  have hxP : x ∈ P := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).1
  have hx_not : x ∉ ({a, b, c, d} : Finset V) :=
    (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
  have hfull_a : P.filter (fun v ↦ G.Adj a v) = {b, d} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hb, hab⟩
      · exact Finset.mem_filter.mpr ⟨hd, hda.symm⟩
    · rw [Finset.card_pair hbd, hdeg a ha]
  have hfull_b : P.filter (fun v ↦ G.Adj b v) = {a, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, hab.symm⟩
      · exact Finset.mem_filter.mpr ⟨hc, hbc⟩
    · rw [Finset.card_pair hac, hdeg b hb]
  have hfull_c : P.filter (fun v ↦ G.Adj c v) = {b, d} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hb, hbc.symm⟩
      · exact Finset.mem_filter.mpr ⟨hd, hcd⟩
    · rw [Finset.card_pair hbd, hdeg c hc]
  have hfull_d : P.filter (fun v ↦ G.Adj d v) = {a, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, hda⟩
      · exact Finset.mem_filter.mpr ⟨hc, hcd.symm⟩
    · rw [Finset.card_pair hac, hdeg d hd]
  have hx_empty : (P.filter fun v ↦ G.Adj x v) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [Finset.mem_filter] at hz
    have hz4 : z ∈ ({a, b, c, d} : Finset V) := by
      by_contra hnz
      have hmem : z ∈ P \ {a, b, c, d} := Finset.mem_sdiff.mpr ⟨hz.1, hnz⟩
      rw [hxEq, Finset.mem_singleton] at hmem
      exact G.irrefl (hmem ▸ hz.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
    rcases hz4 with hz_eq | hz_eq | hz_eq | hz_eq
    · have hmem : x ∈ P.filter (fun v ↦ G.Adj z v) := Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
      rw [hz_eq, hfull_a] at hmem
      exact hx_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
    · have hmem : x ∈ P.filter (fun v ↦ G.Adj z v) := Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
      rw [hz_eq, hfull_b] at hmem
      exact hx_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
    · have hmem : x ∈ P.filter (fun v ↦ G.Adj z v) := Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
      rw [hz_eq, hfull_c] at hmem
      exact hx_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
    · have hmem : x ∈ P.filter (fun v ↦ G.Adj z v) := Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
      rw [hz_eq, hfull_d] at hmem
      exact hx_not (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
  have hc0 := congrArg Finset.card hx_empty
  rw [hdeg x hxP, Finset.card_empty] at hc0
  omega

private lemma cycleFive_exists_from_deg2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hc5 : P.card = 5)
    (hdeg : ∀ u ∈ P, (P.filter fun v ↦ G.Adj u v).card = 2) :
    Nonempty (cycleGraph 5 ≃g G.induce (P : Set V)) := by
  classical
  have hadj2 : ∀ a ∈ P, ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ G.Adj a x ∧ G.Adj a y := fun a ha ↦ by
    obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp (hdeg a ha)
    have hx : x ∈ P.filter fun v ↦ G.Adj a v := by rw [hEq]; simp
    have hy : y ∈ P.filter fun v ↦ G.Adj a v := by rw [hEq]; simp
    rw [Finset.mem_filter] at hx hy
    exact ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
  have hadj_pair : ∀ a ∈ P, ∀ b ∈ P, G.Adj a b →
      ∃ c ∈ P, c ≠ a ∧ G.Adj b c := fun a ha b hb hab ↦ by
    obtain ⟨x, hx, y, hy, hxy, hbx, hby⟩ := hadj2 b hb
    by_cases hxa : x = a
    · exact ⟨y, hy, fun hy' ↦ hxy (hxa.trans hy'.symm), hby⟩
    · exact ⟨x, hx, hxa, hbx⟩
  have huniq_nbr : ∀ a ∈ P, ∀ x y z, x ∈ P → y ∈ P → z ∈ P →
      G.Adj a x → G.Adj a y → G.Adj a z → z = x ∨ z = y ∨ x = y :=
    fun a ha x y z hx hy hz hax hay haz ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : ({x, y, z} : Finset V) ⊆ P.filter fun v ↦ G.Adj a v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have hc3 : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.2.2, hnot.1.symm]),
        Finset.card_pair hnot.2.1.symm]
    have hle := hc3 ▸ Finset.card_le_card hsub
    rw [hdeg a ha] at hle
    omega
  obtain ⟨v₀, hv0⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  obtain ⟨v₁, hv1, v₄, hv4, h14, h01, h04⟩ := hadj2 v₀ hv0
  obtain ⟨v₂, hv2, h20, h12⟩ := hadj_pair v₀ hv0 v₁ hv1 h01
  have h21 : v₂ ≠ v₁ := h12.ne.symm
  have hv4' : v₄ ≠ v₀ := h04.ne.symm
  have h_impossible_tri : ¬ G.Adj v₁ v₄ :=
    fun h14a ↦ deg2_five_no_tri hc5 hdeg hv0 hv1 hv4 h01 h04 h14a
  have h24 : v₂ ≠ v₄ := fun hEq ↦
    deg2_five_no_tri hc5 hdeg hv0 hv1 hv2 h01 (hEq ▸ h04) h12
  have hna02 : ¬ G.Adj v₀ v₂ := fun h02 ↦ by
    rcases huniq_nbr v₀ hv0 v₁ v₄ v₂ hv1 hv4 hv2 h01 h04 h02 with h | h | h
    · exact h21 h
    · exact h24 h
    · exact h14 h
  obtain ⟨v₃, hv3, h31, h23⟩ := hadj_pair v₁ hv1 v₂ hv2 h12
  have h30 : v₃ ≠ v₀ := fun h ↦ hna02 (h ▸ h23.symm)
  have h32 : v₃ ≠ v₂ := h23.ne.symm
  have h34 : v₃ ≠ v₄ := fun hEq ↦
    deg2_five_no_c4 hc5 hdeg hv0 hv1 hv2 hv3 h20.symm h31.symm h01 h12 h23 (hEq ▸ h04.symm)
  have hP_eq : P = {v₀, v₁, v₂, v₃, v₄} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.symm, h30.symm, h04.ne]),
        Finset.card_insert_of_notMem (by simp [h12.ne, h31.symm, h14]),
        Finset.card_insert_of_notMem (by simp [h23.ne, h24]),
        Finset.card_pair h34, hc5]
  have h34_adj : G.Adj v₃ v₄ := by
    obtain ⟨a, haP, b, hbP, hab, h4a, h4b⟩ := hadj2 v₄ hv4
    have ha_in : a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a = v₃ ∨ a = v₄ := by
      rw [hP_eq] at haP; simpa using haP
    have hb_in : b = v₀ ∨ b = v₁ ∨ b = v₂ ∨ b = v₃ ∨ b = v₄ := by
      rw [hP_eq] at hbP; simpa using hbP
    have hno1 : ¬ G.Adj v₄ v₁ := fun h ↦ h_impossible_tri h.symm
    have hno2 : ¬ G.Adj v₄ v₂ := fun h ↦ by
      rcases huniq_nbr v₂ hv2 v₁ v₃ v₄ hv1 hv3 hv4 h12.symm h23 h.symm with hEq | hEq | hEq
      · exact h14 hEq.symm
      · exact h34 hEq.symm
      · exact h31 hEq.symm
    rcases ha_in with rfl | rfl | rfl | rfl | rfl
    · rcases hb_in with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact absurd h4b hno1
      · exact absurd h4b hno2
      · exact h4b.symm
      · exact absurd h4b G.irrefl
    · exact absurd h4a hno1
    · exact absurd h4a hno2
    · exact h4a.symm
    · exact absurd h4a G.irrefl
  have hna03 : ¬ G.Adj v₀ v₃ := fun h ↦ by
    rcases huniq_nbr v₀ hv0 v₁ v₄ v₃ hv1 hv4 hv3 h01 h04 h with hEq | hEq | hEq
    · exact h31 hEq
    · exact h34 hEq
    · exact h14 hEq
  have hna13 : ¬ G.Adj v₁ v₃ := fun h ↦ by
    rcases huniq_nbr v₁ hv1 v₀ v₂ v₃ hv0 hv2 hv3 h01.symm h12 h with hEq | hEq | hEq
    · exact h30 hEq
    · exact h32 hEq
    · exact h20 hEq.symm
  have hna24 : ¬ G.Adj v₂ v₄ := fun h ↦ by
    rcases huniq_nbr v₂ hv2 v₁ v₃ v₄ hv1 hv3 hv4 h12.symm h23 h with hEq | hEq | hEq
    · exact h14 hEq.symm
    · exact h34 hEq.symm
    · exact h31 hEq.symm
  rw [hP_eq]
  let f : Fin 5 ≃ (({v₀, v₁, v₂, v₃, v₄} : Finset V) : Set V) :=
    { toFun := ![⟨v₀, by simp⟩, ⟨v₁, by simp⟩, ⟨v₂, by simp⟩, ⟨v₃, by simp⟩, ⟨v₄, by simp⟩]
      invFun := fun x ↦
        if x.1 = v₀ then 0 else if x.1 = v₁ then 1 else if x.1 = v₂ then 2 else
        if x.1 = v₃ then 3 else 4
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [h01.ne.symm, h20, h30, hv4', h12.ne.symm, h31, h14.symm, h23.ne.symm,
            h24.symm, h34.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp [h01.ne.symm, h20, h30, hv4', h12.ne.symm, h31, h14.symm, h23.ne.symm,
            h24.symm, h34.symm] }
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna20 : ¬ G.Adj v₂ v₀ := fun h ↦ hna02 h.symm
  have hna30 : ¬ G.Adj v₃ v₀ := fun h ↦ hna03 h.symm
  have hna31 : ¬ G.Adj v₃ v₁ := fun h ↦ hna13 h.symm
  have hna41 : ¬ G.Adj v₄ v₁ := fun h ↦ h_impossible_tri h.symm
  have hna42 : ¬ G.Adj v₄ v₂ := fun h ↦ hna24 h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp only [comap_adj, Function.Embedding.coe_subtype, f, Equiv.coe_fn_mk]
        first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 |
          exact h23.symm | exact h34_adj | exact h34_adj.symm | exact h04 | exact h04.symm)
        (by decide)
    | exact iff_of_false (by
        simp only [comap_adj, Function.Embedding.coe_subtype, f, Equiv.coe_fn_mk]
        first | exact G.irrefl | exact hna02 | exact hna20 | exact hna03 | exact hna30 |
          exact hna13 | exact hna31 | exact h_impossible_tri | exact hna41 | exact hna24 |
          exact hna42) (by decide)

/-- Degree-2 characterization of `isPentSub`. -/
theorem isPentSub_iff_deg_two {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V} :
    isPentSub G P ↔ P.card = 5 ∧ ∀ u ∈ P, (P.filter fun v ↦ G.Adj u v).card = 2 := by
  classical
  constructor
  · rintro ⟨hc5, ⟨φ⟩⟩
    refine ⟨hc5, fun u hu ↦ ?_⟩
    have hinj : Function.Injective (fun i : Fin 5 ↦ (φ i).1) :=
      Subtype.val_injective.comp φ.injective
    have hP : P = Finset.univ.image (fun i : Fin 5 ↦ (φ i).1) := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hc5]
    obtain ⟨iu, hiu⟩ : ∃ iu : Fin 5, φ iu = ⟨u, hu⟩ := ⟨φ.symm ⟨u, hu⟩, φ.apply_symm_apply _⟩
    have hfilt : (P.filter fun v ↦ G.Adj u v) =
        (Finset.univ.filter fun j : Fin 5 ↦ (cycleGraph 5).Adj iu j).image
          (fun j ↦ (φ j).1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvP, huv⟩
        rw [hP, Finset.mem_image] at hvP
        obtain ⟨j, _, rfl⟩ := hvP
        refine ⟨j, ?_, rfl⟩
        have hadj : (G.induce (P : Set V)).Adj (φ iu) (φ j) := by
          change G.Adj (φ iu).1 (φ j).1
          rw [hiu]
          exact huv
        exact φ.map_adj_iff.mp hadj
      · rintro ⟨j, hij, rfl⟩
        have hadj : (G.induce (P : Set V)).Adj (φ iu) (φ j) := φ.map_adj_iff.mpr hij
        change G.Adj (φ iu).1 (φ j).1 at hadj
        rw [hiu] at hadj
        exact ⟨(φ j).2, hadj⟩
    rw [hfilt, Finset.card_image_of_injective _ hinj]
    clear hfilt hiu
    fin_cases iu <;> decide
  · rintro ⟨hc5, hdeg⟩
    exact ⟨hc5, cycleFive_exists_from_deg2 hc5 hdeg⟩

/-- Per-6-subset local motif count for each of the seven relations `r : Fin 7` on a graph `G`. -/
noncomputable def localRelSetCard (r : Fin 7) (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact match r with
  | 0 => (((S.powersetCard 4).filter (isQuadSub G)).biUnion fun Q ↦
      (Q.filter fun b ↦
        let nbrs := Q.filter fun x ↦ G.Adj b x
        let rest := S \ Q
        ∃ a ∈ nbrs, ∃ c ∈ nbrs, a ≠ c ∧
          ∃ u ∈ rest, ∃ v ∈ rest, u ≠ v ∧
            G.Adj u a ∧ G.Adj u b ∧ G.Adj v b ∧ G.Adj v c).image
        fun b ↦ (Q, b)).card
  | 1 => (((S.powersetCard 5).filter (isPentSub G)).biUnion fun P ↦
      ((P.sym2.filter fun e ↦ ¬ e.IsDiag ∧
          ∀ a b, e = s(a, b) → G.Adj a b ∧
            ∃ z ∈ S \ P, G.Adj z a ∧ G.Adj z b)).image
        fun e ↦ (P, e)).card
  | 2 => (((S.powersetCard 3).filter (isTriSub G)).biUnion fun T ↦
      T.biUnion fun a ↦
        ((S \ T).filter fun d ↦
          G.Adj a d ∧
          ∃ b ∈ T.erase a, ∃ c ∈ T.erase a, b ≠ c ∧
            ∃ x ∈ (S \ T).erase d, ∃ y ∈ (S \ T).erase d, x ≠ y ∧
              G.Adj x b ∧ G.Adj x d ∧ G.Adj y c ∧ G.Adj y d).image
          fun d ↦ (T, a, d)).card
  | 3 => (((S.powersetCard 4).filter (isQuadSub G)).biUnion fun Q ↦
      ((Q.sym2.powersetCard 2).filter fun op ↦
        let rest := S \ Q
        ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, ∃ d ∈ Q,
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
          op = {s(a, b), s(c, d)} ∧
          ∃ u ∈ rest, ∃ v ∈ rest, u ≠ v ∧
            G.Adj u a ∧ G.Adj u b ∧ G.Adj v c ∧ G.Adj v d).image
        fun op ↦ (Q, op)).card
  | 4 => ((((S.powersetCard 4).filter (isQuadSub G)).powersetCard 2).filter fun P ↦
      ∃ Q₁ ∈ P, ∃ Q₂ ∈ P, Q₁ ≠ Q₂ ∧
        (Q₁ ∩ Q₂).card = 2 ∧
        ∃ x ∈ Q₁ ∩ Q₂, ∃ y ∈ Q₁ ∩ Q₂, x ≠ y ∧ G.Adj x y).card
  | 5 => ((((S.powersetCard 3).filter (isTriSub G)).powersetCard 2).filter fun P ↦
      ∃ T₁ ∈ P, ∃ T₂ ∈ P, T₁ ≠ T₂ ∧ Disjoint T₁ T₂).card
  | 6 => (((S.powersetCard 4).filter (isQuadSub G)).filter fun Q ↦
      ∃ u ∈ S \ Q, ∃ v ∈ S \ Q, u ≠ v ∧ G.Adj u v).card

/-- Sum over all 6-element vertex subsets of `G` of the local motif counts for relation `r`. -/
noncomputable def localRelCount [Fintype V] (r : Fin 7) (G : SimpleGraph V) : ℕ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset V).powersetCard 6, localRelSetCard r G S

/-- Definitional unfolding of `localRelCount`. -/
theorem localRelCount_def [Fintype V] (r : Fin 7) (G : SimpleGraph V) :
    localRelCount r G =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard 6, localRelSetCard r G S := by
  unfold localRelCount
  congr!

/-- Definitional unfolding of `localRelSetCard`. -/
theorem localRelSetCard_def (r : Fin 7) (G : SimpleGraph V) (S : Finset V) :
    localRelSetCard r G S = by
      classical
      exact match r with
      | 0 => (((S.powersetCard 4).filter (isQuadSub G)).biUnion fun Q ↦
          (Q.filter fun b ↦
            let nbrs := Q.filter fun x ↦ G.Adj b x
            let rest := S \ Q
            ∃ a ∈ nbrs, ∃ c ∈ nbrs, a ≠ c ∧
              ∃ u ∈ rest, ∃ v ∈ rest, u ≠ v ∧
                G.Adj u a ∧ G.Adj u b ∧ G.Adj v b ∧ G.Adj v c).image
            fun b ↦ (Q, b)).card
      | 1 => (((S.powersetCard 5).filter (isPentSub G)).biUnion fun P ↦
          ((P.sym2.filter fun e ↦ ¬ e.IsDiag ∧
              ∀ a b, e = s(a, b) → G.Adj a b ∧
                ∃ z ∈ S \ P, G.Adj z a ∧ G.Adj z b)).image
            fun e ↦ (P, e)).card
      | 2 => (((S.powersetCard 3).filter (isTriSub G)).biUnion fun T ↦
          T.biUnion fun a ↦
            ((S \ T).filter fun d ↦
              G.Adj a d ∧
              ∃ b ∈ T.erase a, ∃ c ∈ T.erase a, b ≠ c ∧
                ∃ x ∈ (S \ T).erase d, ∃ y ∈ (S \ T).erase d, x ≠ y ∧
                  G.Adj x b ∧ G.Adj x d ∧ G.Adj y c ∧ G.Adj y d).image
              fun d ↦ (T, a, d)).card
      | 3 => (((S.powersetCard 4).filter (isQuadSub G)).biUnion fun Q ↦
          ((Q.sym2.powersetCard 2).filter fun op ↦
            let rest := S \ Q
            ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, ∃ d ∈ Q,
              a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
              G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
              op = {s(a, b), s(c, d)} ∧
              ∃ u ∈ rest, ∃ v ∈ rest, u ≠ v ∧
                G.Adj u a ∧ G.Adj u b ∧ G.Adj v c ∧ G.Adj v d).image
            fun op ↦ (Q, op)).card
      | 4 => ((((S.powersetCard 4).filter (isQuadSub G)).powersetCard 2).filter fun P ↦
          ∃ Q₁ ∈ P, ∃ Q₂ ∈ P, Q₁ ≠ Q₂ ∧
            (Q₁ ∩ Q₂).card = 2 ∧
            ∃ x ∈ Q₁ ∩ Q₂, ∃ y ∈ Q₁ ∩ Q₂, x ≠ y ∧ G.Adj x y).card
      | 5 => ((((S.powersetCard 3).filter (isTriSub G)).powersetCard 2).filter fun P ↦
          ∃ T₁ ∈ P, ∃ T₂ ∈ P, T₁ ≠ T₂ ∧ Disjoint T₁ T₂).card
      | 6 => (((S.powersetCard 4).filter (isQuadSub G)).filter fun Q ↦
          ∃ u ∈ S \ Q, ∃ v ∈ S \ Q, u ≠ v ∧ G.Adj u v).card := by
  unfold localRelSetCard
  rfl

/-- Preservation of `isTriSub` under graph isomorphism. -/
theorem isTriSub_map {W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {T : Finset V} : isTriSub H (T.image φ) ↔ isTriSub G T := by
  simp only [isTriSub, Finset.card_image_of_injective _ φ.injective, and_congr_right_iff]
  intro _
  constructor
  · intro h x hx y hy hxy
    exact φ.map_adj_iff.mp (h _ (Finset.mem_image_of_mem φ hx) _
      (Finset.mem_image_of_mem φ hy) (φ.injective.ne hxy))
  · intro h u hu v hv huv
    rw [Finset.mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact φ.map_adj_iff.mpr (h x hx y hy (fun hEq ↦ huv (congrArg φ hEq)))

/-- Preservation of `isQuadSub` under graph isomorphism. -/
theorem isQuadSub_map {W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {Q : Finset V} : isQuadSub H (Q.image φ) ↔ isQuadSub G Q := by
  simp only [isQuadSub, Finset.card_image_of_injective _ φ.injective, and_congr_right_iff]
  intro _
  let eQ : G.induce (Q : Set V) ≃g H.induce ((Q.image φ : Finset W) : Set W) :=
    { toFun := fun x ↦ ⟨φ x.1, by simp⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        have hy := y.2
        simp only [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨x, hx, hxEq⟩ := hy
        simpa [← hxEq] using hx⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} ↦ φ.map_adj_iff }
  exact ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans eQ.symm⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans eQ⟩⟩

/-- Preservation of `isPentSub` under graph isomorphism. -/
theorem isPentSub_map {W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {P : Finset V} : isPentSub H (P.image φ) ↔ isPentSub G P := by
  simp only [isPentSub, Finset.card_image_of_injective _ φ.injective, and_congr_right_iff]
  intro _
  let eP : G.induce (P : Set V) ≃g H.induce ((P.image φ : Finset W) : Set W) :=
    { toFun := fun x ↦ ⟨φ x.1, by simp⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        have hy := y.2
        simp only [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨x, hx, hxEq⟩ := hy
        simpa [← hxEq] using hx⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} ↦ φ.map_adj_iff }
  exact ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans eP.symm⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans eP⟩⟩

end LocalMotifs

end Papers.arxiv_2409_10620
