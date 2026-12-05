module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Giovanne Santos,
   Mathias Schacht, "Canonical Ramsey numbers for partite hypergraphs", arXiv:2411.16218,
   https://arxiv.org/abs/2411.16218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16218.Defs
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public import TauCeti.Probability.Distributions.Uniform.Finite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Bounded Colourings, Obstruction Pairs, and Independent Subset Sampling

Obstruction pair counts for $(\delta, J)$-bounded colourings, independent uniform $m$-subset
sampling on product spaces `∀ i : Fin k, Finset (α i)`, expectation bounds for obstruction counts
in random induced subhypergraphs, and rainbow extraction in bounded colourings of complete partite
hypergraphs formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2411_16218.PartiteHypergraph.exactObstructionPairs`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.card_exactObstructionPairs_le`: unordered
  monochromatic pairs `{e₁, e₂}` agreeing on `J` and upper bound via $(\delta, J)$-boundedness.
- `Papers.arxiv_2411_16218.SampleProbability.sampleFamily`,
  `Papers.arxiv_2411_16218.SampleProbability.sampleMeasure`,
  `Papers.arxiv_2411_16218.SampleProbability.sampleMeasure_eq_uniformOn`,
  `Papers.arxiv_2411_16218.SampleProbability.sampleMeasure_real_subset_eq`,
  `Papers.arxiv_2411_16218.SampleProbability.integral_edgeIndicator_sampleMeasure`,
  `Papers.arxiv_2411_16218.SampleProbability.integral_pairIndicator_sampleMeasure`:
  independent uniform $m$-subset product measure and edge/pair indicator expectations.
- `Papers.arxiv_2411_16218.PartiteHypergraph.obstructionCount`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.integral_obstructionCount_le`: obstruction counts
  in random induced subhypergraphs and their expectation bound.
- `Papers.arxiv_2411_16218.completePartite_hasRainbowCopy_of_isBoundedColoringOn`,
  `Papers.arxiv_2411_16218.completePartite_hasRainbowCopy_of_isBoundedColoring`,
  `Papers.arxiv_2411_16218.exists_completePartite_rainbow_of_isBoundedColoring`: rainbow copy
  extraction for bounded colourings of $K^{(k)}_{V_1,\dots,V_k}$.

## Source correspondence

Corresponds to `canonical-partite.tex`, Section 2.2 (lines
584–628):
- Equation (2.6) (`\label{eq:bddJ}`, lines 585–590):
  `PartiteHypergraph.card_exactObstructionPairs_le`.
- Proposition 2.3 (`\label{prop:simplebdd}`, eq `\label{eq:aSimplerain}`, lines 594–628):
  `completePartite_hasRainbowCopy_of_isBoundedColoringOn`,
  `completePartite_hasRainbowCopy_of_isBoundedColoring`,
  `exists_completePartite_rainbow_of_isBoundedColoring`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2411_16218

/-! ### 1. Exact Obstruction Pairs and Boundedness Counting Inequality -/

namespace PartiteHypergraph

section ExactObstructionPairs

variable {k : ℕ} {α : Fin k → Type*} {C : Type*} {V : ∀ i : Fin k, Finset (α i)}

/-- Unordered pairs `{e₁, e₂}` of distinct hyperedges in `H` agreeing on exactly `J` and
receiving the same colour under `ϕ`. -/
noncomputable def exactObstructionPairs (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (ϕ : (∀ i : Fin k, α i) → C) : Finset (Finset (∀ i : Fin k, α i)) :=
  @Finset.filter _
    (fun p ↦ ∃ e₁ ∈ p, ∃ e₂ ∈ p, e₁ ≠ e₂ ∧ AgreesExactlyOn J e₁ e₂ ∧ ϕ e₁ = ϕ e₂)
    (fun _ ↦ Classical.propDecidable _) (H.edges.powersetCard 2)

/-- Definitional unfolding of `PartiteHypergraph.exactObstructionPairs`. -/
lemma exactObstructionPairs_def (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.exactObstructionPairs J ϕ =
      @Finset.filter _
        (fun p ↦ ∃ e₁ ∈ p, ∃ e₂ ∈ p, e₁ ≠ e₂ ∧ AgreesExactlyOn J e₁ e₂ ∧ ϕ e₁ = ϕ e₂)
        (fun _ ↦ Classical.propDecidable _) (H.edges.powersetCard 2) := by
  rfl

/-- Membership characterization for `PartiteHypergraph.exactObstructionPairs`. -/
@[simp, grind =] theorem mem_exactObstructionPairs_iff (H : PartiteHypergraph k V)
    {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C} {p : Finset (∀ i : Fin k, α i)} :
    p ∈ H.exactObstructionPairs J ϕ ↔
      p ⊆ H.edges ∧ #p = 2 ∧
        ∃ e₁ ∈ p, ∃ e₂ ∈ p, e₁ ≠ e₂ ∧ AgreesExactlyOn J e₁ e₂ ∧ ϕ e₁ = ϕ e₂ := by
  rw [exactObstructionPairs_def,
    @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _),
    Finset.mem_powersetCard, and_assoc]

private lemma agreesExactlyOn_symm {J : Finset (Fin k)} {e₁ e₂ : ∀ i : Fin k, α i}
    (h : AgreesExactlyOn J e₁ e₂) : AgreesExactlyOn J e₂ e₁ := by
  rw [agreesExactlyOn_iff] at h ⊢
  intro i
  rw [eq_comm]
  exact h i

/-- Characterization of 2-element sets `{e₁, e₂}` belonging to `H.exactObstructionPairs J ϕ`. -/
theorem pair_mem_exactObstructionPairs_iff [∀ i, DecidableEq (α i)]
    (H : PartiteHypergraph k V) {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C}
    {e₁ e₂ : ∀ i : Fin k, α i} :
    ({e₁, e₂} : Finset (∀ i : Fin k, α i)) ∈ H.exactObstructionPairs J ϕ ↔
      e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₁ ≠ e₂ ∧ AgreesExactlyOn J e₁ e₂ ∧ ϕ e₁ = ϕ e₂ := by
  rw [H.mem_exactObstructionPairs_iff]
  constructor
  · rintro ⟨hsub, hcard, a, ha, b, hb, hab, hagree, hcol⟩
    have he₁ : e₁ ∈ H.edges := hsub (Finset.mem_insert_self e₁ _)
    have he₂ : e₂ ∈ H.edges := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    have hne : e₁ ≠ e₂ := by
      intro h
      subst h
      simp at hcard
    refine ⟨he₁, he₂, hne, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨hagree, hcol⟩
    · rcases hb with rfl | rfl
      · exact ⟨agreesExactlyOn_symm hagree, hcol.symm⟩
      · exact (hab rfl).elim
  · rintro ⟨he₁, he₂, hne, hagree, hcol⟩
    refine ⟨?_, Finset.card_pair hne, e₁, Finset.mem_insert_self _ _, e₂,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hagree, hcol⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he₁
    · exact he₂

private lemma exists_pair_eq_of_mem_exactObstructionPairs [∀ i, DecidableEq (α i)]
    {H : PartiteHypergraph k V} {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C}
    {p : Finset (∀ i : Fin k, α i)} (hp : p ∈ H.exactObstructionPairs J ϕ) :
    ∃ e₁ e₂ : ∀ i : Fin k, α i,
      p = {e₁, e₂} ∧ e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₁ ≠ e₂ ∧
        AgreesExactlyOn J e₁ e₂ ∧ ϕ e₁ = ϕ e₂ := by
  obtain ⟨_, hcard, _⟩ := (H.mem_exactObstructionPairs_iff).mp hp
  obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨he₁, he₂, _, hagree, hcol⟩ := (H.pair_mem_exactObstructionPairs_iff).mp hp
  exact ⟨e₁, e₂, rfl, he₁, he₂, hne, hagree, hcol⟩

/-- Exact obstruction pairs of an induced subhypergraph `H.inducedSub W`. -/
theorem exactObstructionPairs_inducedSub [∀ i, DecidableEq (α i)]
    (H : PartiteHypergraph k V) (J : Finset (Fin k)) (ϕ : (∀ i : Fin k, α i) → C)
    (W : ∀ i : Fin k, Finset (α i)) :
    (H.inducedSub W).exactObstructionPairs J ϕ =
      (H.exactObstructionPairs J ϕ).filter fun p ↦ ∀ e ∈ p, ∀ i : Fin k, e i ∈ W i := by
  ext p
  rw [Finset.mem_filter, mem_exactObstructionPairs_iff, mem_exactObstructionPairs_iff]
  constructor
  · rintro ⟨hsub, hcard, hpair⟩
    have hsubH : p ⊆ H.edges := fun e he ↦ ((H.mem_inducedSub_edges_iff W).mp (hsub he)).1
    have hW : ∀ e ∈ p, ∀ i : Fin k, e i ∈ W i :=
      fun e he ↦ ((H.mem_inducedSub_edges_iff W).mp (hsub he)).2
    exact ⟨⟨hsubH, hcard, hpair⟩, hW⟩
  · rintro ⟨⟨hsubH, hcard, hpair⟩, hW⟩
    refine ⟨fun e he ↦ (H.mem_inducedSub_edges_iff W).mpr ⟨hsubH he, hW e he⟩, hcard, hpair⟩

private lemma real_choose_two_le_sq_div_two (m : ℕ) :
    (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
  rw [Nat.choose_two_right]
  have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (m * (m - 1) : ℕ) / (2 : ℝ) := by
    have h2 : 0 < (2 : ℝ) := by positivity
    rw [le_div_iff₀ h2]
    exact_mod_cast Nat.div_mul_le_self (m * (m - 1)) 2
  refine hcast.trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

private lemma real_choose_two_le_mul_div_two {c : ℕ} {b : ℝ} (hb : (c : ℝ) ≤ b) :
    (c.choose 2 : ℝ) ≤ b * (c : ℝ) / 2 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · rw [Nat.choose_two_right]
    have hcast : ((c * (c - 1) / 2 : ℕ) : ℝ) ≤ (c * (c - 1) : ℕ) / (2 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (c * (c - 1)) 2
    refine hcast.trans ?_
    rw [Nat.cast_mul, Nat.cast_sub hc, Nat.cast_one]
    have hcm : (c : ℝ) - 1 ≤ b := by linarith
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hmul : (c : ℝ) * ((c : ℝ) - 1) ≤ (c : ℝ) * b :=
      mul_le_mul_of_nonneg_left hcm hc0
    linarith

/-- Upper bound on the number of exact obstruction pairs for a `(δ, J)`-bounded colouring. -/
theorem card_exactObstructionPairs_le (H : PartiteHypergraph k V) {δ : ℝ}
    {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C}
    (hbdd : H.IsDeltaJBoundedOn δ J ϕ) :
    (#(H.exactObstructionPairs J ϕ) : ℝ) ≤
      δ * (#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2 := by
  classical
  by_cases hV : ∀ i : Fin k, (V i).Nonempty
  · have hVJ_pos : (0 : ℝ) < (#(tupleSet V J) : ℝ) := by
      rw [card_tupleSet, Nat.cast_prod]
      exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV i).card_pos
    let badPred : (∀ j : J, α j.1) → Prop := fun S ↦
      ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤ δ * (#(tupleSet V Jᶜ) : ℝ)
    let badS : Finset (∀ j : J, α j.1) := (tupleSet V J).filter badPred
    let goodS : Finset (∀ j : J, α j.1) := (tupleSet V J).filter fun S ↦ ¬ badPred S
    have hbad_coe : (badS : Set (∀ j : J, α j.1)) =
        {S ∈ (tupleSet V J : Set (∀ j : J, α j.1)) | badPred S} := by
      ext S
      simp [badS]
    have hbad_le : (#badS : ℝ) ≤ δ * (#(tupleSet V J) : ℝ) := by
      rw [isDeltaJBoundedOn_def] at hbdd
      rwa [← Set.ncard_coe_finset badS, hbad_coe]
    have hδ_nonneg : 0 ≤ δ := by
      have h0 : (0 : ℝ) ≤ δ * (#(tupleSet V J) : ℝ) := (Nat.cast_nonneg #badS).trans hbad_le
      exact nonneg_of_mul_nonneg_left h0 hVJ_pos
    let P : (∀ j : J, α j.1) → Finset (Finset (∀ i : Fin k, α i)) := fun S ↦
      (H.exactObstructionPairs J ϕ).filter fun p ↦ ∀ e ∈ p, edgeRestrict J e = S
    have hpart : (H.exactObstructionPairs J ϕ) = (tupleSet V J).biUnion P := by
      ext p
      rw [Finset.mem_biUnion]
      constructor
      · intro hp
        obtain ⟨e₁, e₂, rfl, he₁, _, _, hagree, _⟩ :=
          exists_pair_eq_of_mem_exactObstructionPairs hp
        refine ⟨edgeRestrict J e₁, H.edgeRestrict_mem_tupleSet he₁ J, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨hp, fun e he ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · rfl
        · rw [edgeRestrict_eq_iff]
          intro j hj
          exact ((agreesExactlyOn_iff.mp hagree) j).mpr hj |>.symm
      · rintro ⟨S, _, hp⟩
        exact (Finset.mem_filter.mp hp).1
    have hcard_eq : #(H.exactObstructionPairs J ϕ) = ∑ S ∈ tupleSet V J, #(P S) := by
      rw [hpart, Finset.card_biUnion]
      intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hp_mem : p ∈ H.exactObstructionPairs J ϕ := (Finset.mem_filter.mp hp₁).1
      obtain ⟨e₁, _, rfl, _⟩ := exists_pair_eq_of_mem_exactObstructionPairs hp_mem
      have h1 := (Finset.mem_filter.mp hp₁).2 e₁ (Finset.mem_insert_self _ _)
      have h2 := (Finset.mem_filter.mp hp₂).2 e₁ (Finset.mem_insert_self _ _)
      exact hne (h1.symm.trans h2)
    have hsplit : ∑ S ∈ tupleSet V J, (#(P S) : ℝ) =
        ∑ S ∈ badS, (#(P S) : ℝ) + ∑ S ∈ goodS, (#(P S) : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (tupleSet V J) badPred]
    let M : ℕ := #(tupleSet V Jᶜ)
    have hbad_term : ∀ S ∈ badS, (#(P S) : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
      intro S _
      let E_S : Finset (∀ i : Fin k, α i) := H.edges.filter fun e ↦ edgeRestrict J e = S
      have hsub : P S ⊆ E_S.powersetCard 2 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hsubH, hcard, _⟩ := (H.mem_exactObstructionPairs_iff).mp hp.1
        rw [Finset.mem_powersetCard]
        refine ⟨fun e he ↦ Finset.mem_filter.mpr ⟨hsubH he, hp.2 e he⟩, hcard⟩
      have hcard_le : #(P S) ≤ M.choose 2 := by
        calc #(P S) ≤ #(E_S.powersetCard 2) := Finset.card_le_card hsub
          _ = (#E_S).choose 2 := Finset.card_powersetCard _ _
          _ ≤ M.choose 2 := Nat.choose_le_choose 2 (H.card_filter_edgeRestrict_le J S)
      exact (Nat.cast_le.mpr hcard_le).trans (real_choose_two_le_sq_div_two M)
    have hgood_term : ∀ S ∈ goodS, (#(P S) : ℝ) ≤ δ * (M : ℝ) ^ 2 / 2 := by
      intro S hS
      have hgood : ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤ δ * (M : ℝ) := by
        have h := (Finset.mem_filter.mp hS).2
        push Not at h
        exact h
      let E_S : Finset (∀ i : Fin k, α i) := H.edges.filter fun e ↦ edgeRestrict J e = S
      let cols : Finset C := E_S.image ϕ
      let E_Sc : C → Finset (∀ i : Fin k, α i) := fun ℓ ↦ E_S.filter fun e ↦ ϕ e = ℓ
      have hsub : P S ⊆ cols.biUnion fun ℓ ↦ (E_Sc ℓ).powersetCard 2 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨e₁, e₂, rfl, he₁, he₂, hne, _, hcol⟩ :=
          exists_pair_eq_of_mem_exactObstructionPairs hp.1
        rw [Finset.mem_biUnion]
        refine ⟨ϕ e₁,
          Finset.mem_image_of_mem ϕ
            (Finset.mem_filter.mpr ⟨he₁, hp.2 e₁ (Finset.mem_insert_self _ _)⟩),
          ?_⟩
        rw [Finset.mem_powersetCard]
        refine ⟨fun e he ↦ ?_, Finset.card_pair hne⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨?_, hp.2 e he⟩, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact he₁
          · exact he₂
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · rfl
          · exact hcol.symm
      have hcard_le : (#(P S) : ℝ) ≤
          ∑ ℓ ∈ cols, ((H.colorExtensionCount J S ϕ ℓ).choose 2 : ℝ) := by
        have h1 : #(P S) ≤ ∑ ℓ ∈ cols, #((E_Sc ℓ).powersetCard 2) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have h1R : (#(P S) : ℝ) ≤ ∑ ℓ ∈ cols, (#((E_Sc ℓ).powersetCard 2) : ℝ) := by
          exact_mod_cast h1
        refine h1R.trans_eq (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
        rw [Finset.card_powersetCard]
        refine congrArg (fun n : ℕ ↦ (n.choose 2 : ℝ)) ?_
        rw [H.colorExtensionCount_eq_card_filter]
        congr 1
        ext e
        simp only [E_Sc, E_S, Finset.mem_filter, and_assoc]
      refine hcard_le.trans ?_
      have hsum_terms : ∑ ℓ ∈ cols, ((H.colorExtensionCount J S ϕ ℓ).choose 2 : ℝ) ≤
          ∑ ℓ ∈ cols, (δ * (M : ℝ) * (H.colorExtensionCount J S ϕ ℓ : ℝ) / 2) :=
        Finset.sum_le_sum fun ℓ _ ↦ real_choose_two_le_mul_div_two (hgood ℓ)
      refine hsum_terms.trans ?_
      have hsum_factor :
          ∑ ℓ ∈ cols, (δ * (M : ℝ) * (H.colorExtensionCount J S ϕ ℓ : ℝ) / 2) =
            (δ * (M : ℝ) / 2) * ∑ ℓ ∈ cols, (H.colorExtensionCount J S ϕ ℓ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      rw [hsum_factor]
      have hsum_c : ∑ ℓ ∈ cols, H.colorExtensionCount J S ϕ ℓ ≤ M := by
        have hpart_c : ∑ ℓ ∈ cols, #(E_Sc ℓ) = #E_S := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext e
            simp only [Finset.mem_biUnion, E_Sc, cols, Finset.mem_image, Finset.mem_filter]
            exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨ϕ e, ⟨e, he, rfl⟩, he, rfl⟩⟩
          · intro ℓ₁ _ ℓ₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcast_eq : ∑ ℓ ∈ cols, H.colorExtensionCount J S ϕ ℓ = #E_S := by
          rw [← hpart_c]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [H.colorExtensionCount_eq_card_filter]
          congr 1
          ext e
          simp only [E_Sc, E_S, Finset.mem_filter, and_assoc]
        rw [hcast_eq]
        exact H.card_filter_edgeRestrict_le J S
      have hsum_cR : ∑ ℓ ∈ cols, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hsum_c
      have hnonneg : 0 ≤ δ * (M : ℝ) / 2 :=
        div_nonneg (mul_nonneg hδ_nonneg (Nat.cast_nonneg M)) (by norm_num)
      calc (δ * (M : ℝ) / 2) * ∑ ℓ ∈ cols, (H.colorExtensionCount J S ϕ ℓ : ℝ)
          ≤ (δ * (M : ℝ) / 2) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum_cR hnonneg
        _ = δ * (M : ℝ) ^ 2 / 2 := by ring
    have hbad_sum : ∑ S ∈ badS, (#(P S) : ℝ) ≤
        δ * (#(tupleSet V J) : ℝ) * (M : ℝ) ^ 2 / 2 := by
      have hM_nonneg : 0 ≤ (M : ℝ) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
      calc ∑ S ∈ badS, (#(P S) : ℝ)
          ≤ ∑ _S ∈ badS, ((M : ℝ) ^ 2 / 2) := Finset.sum_le_sum hbad_term
        _ = (#badS : ℝ) * ((M : ℝ) ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (δ * (#(tupleSet V J) : ℝ)) * ((M : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hbad_le hM_nonneg
        _ = δ * (#(tupleSet V J) : ℝ) * (M : ℝ) ^ 2 / 2 := by ring
    have hgood_card : (#goodS : ℝ) ≤ (#(tupleSet V J) : ℝ) := by
      exact_mod_cast Finset.card_filter_le (tupleSet V J) _
    have hgood_sum : ∑ S ∈ goodS, (#(P S) : ℝ) ≤
        δ * (#(tupleSet V J) : ℝ) * (M : ℝ) ^ 2 / 2 := by
      have hδM_nonneg : 0 ≤ δ * (M : ℝ) ^ 2 / 2 :=
        div_nonneg (mul_nonneg hδ_nonneg (sq_nonneg _)) (by norm_num)
      calc ∑ S ∈ goodS, (#(P S) : ℝ)
          ≤ ∑ _S ∈ goodS, (δ * (M : ℝ) ^ 2 / 2) := Finset.sum_le_sum hgood_term
        _ = (#goodS : ℝ) * (δ * (M : ℝ) ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (#(tupleSet V J) : ℝ) * (δ * (M : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hgood_card hδM_nonneg
        _ = δ * (#(tupleSet V J) : ℝ) * (M : ℝ) ^ 2 / 2 := by ring
    calc (#(H.exactObstructionPairs J ϕ) : ℝ)
        = ∑ S ∈ tupleSet V J, (#(P S) : ℝ) := by exact_mod_cast hcard_eq
      _ = ∑ S ∈ badS, (#(P S) : ℝ) + ∑ S ∈ goodS, (#(P S) : ℝ) := hsplit
      _ ≤ δ * (#(tupleSet V J) : ℝ) * (M : ℝ) ^ 2 / 2 +
            δ * (#(tupleSet V J) : ℝ) * (M : ℝ) ^ 2 / 2 := add_le_add hbad_sum hgood_sum
      _ = δ * (#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2 := by ring
  · push Not at hV
    obtain ⟨i, hi⟩ := hV
    have hE : H.edges = ∅ := H.edges_eq_empty_of_part_eq_empty hi
    have hP : H.exactObstructionPairs J ϕ = ∅ := by
      ext p
      simp only [H.mem_exactObstructionPairs_iff, hE, Finset.subset_empty, Finset.notMem_empty,
        iff_false]
      rintro ⟨rfl, hc, _⟩
      simp at hc
    have hprod0 : (#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) = 0 := by
      rw [← Nat.cast_mul, card_tupleSet_mul_card_tupleSet_compl, Nat.cast_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hrhs0 : δ * (#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2 = 0 := by
      calc δ * (#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2
          = δ * ((#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ)) * (#(tupleSet V Jᶜ) : ℝ) := by
              ring
        _ = 0 := by
            rw [hprod0]
            ring
    rw [hP, hrhs0, Finset.card_empty, Nat.cast_zero]

end ExactObstructionPairs

end PartiteHypergraph

/-! ### 2. Independent Uniform $m$-Subset Sampling (`SampleProbability`) -/

namespace SampleProbability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Discrete measurable space on `Finset β`. -/
scoped instance instMeasurableSpaceFinset (β : Type*) : MeasurableSpace (Finset β) := ⊤

/-- Every subset of `Finset β` is measurable under `instMeasurableSpaceFinset`. -/
scoped instance instDiscreteMeasurableSpaceFinset (β : Type*) :
    DiscreteMeasurableSpace (Finset β) := ⟨fun _ ↦ trivial⟩

section Sampling

variable {k : ℕ} {α : Fin k → Type*}

/-- Product family `∏ i, (V i).powersetCard m` of `m`-element subsets of each `V i`. -/
def sampleFamily (V : ∀ i : Fin k, Finset (α i)) (m : ℕ) :
    Finset (∀ i : Fin k, Finset (α i)) :=
  Fintype.piFinset fun i ↦ (V i).powersetCard m

/-- Definitional unfolding of `sampleFamily`. -/
lemma sampleFamily_def (V : ∀ i : Fin k, Finset (α i)) (m : ℕ) :
    sampleFamily V m = Fintype.piFinset fun i ↦ (V i).powersetCard m := by
  rfl

/-- Membership characterization for `sampleFamily V m`. -/
@[simp, grind =] theorem mem_sampleFamily_iff {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    {W : ∀ i : Fin k, Finset (α i)} :
    W ∈ sampleFamily V m ↔ ∀ i : Fin k, W i ⊆ V i ∧ #(W i) = m := by
  rw [sampleFamily_def, Fintype.mem_piFinset]
  simp only [Finset.mem_powersetCard]

/-- Cardinality of `sampleFamily V m`. -/
@[simp, grind =] theorem card_sampleFamily (V : ∀ i : Fin k, Finset (α i)) (m : ℕ) :
    #(sampleFamily V m) = ∏ i : Fin k, (#(V i)).choose m := by
  simp [sampleFamily_def, Fintype.card_piFinset]

/-- Nonemptiness of `sampleFamily V m` when `∀ i, m ≤ #(V i)`. -/
theorem sampleFamily_nonempty_of_le {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    (hm : ∀ i : Fin k, m ≤ #(V i)) : (sampleFamily V m).Nonempty := by
  rw [← Finset.card_pos, card_sampleFamily]
  exact Finset.prod_pos fun i _ ↦ Nat.choose_pos (hm i)

/-- Product measure choosing `W i ⊆ V i` of size `m` independently and uniformly for each `i`. -/
noncomputable def sampleMeasure (V : ∀ i : Fin k, Finset (α i)) (m : ℕ) :
    Measure (∀ i : Fin k, Finset (α i)) :=
  Measure.pi fun i ↦ uniformOn (((V i).powersetCard m : Finset (Finset (α i))) : Set _)

/-- Definitional unfolding of `sampleMeasure`. -/
lemma sampleMeasure_def (V : ∀ i : Fin k, Finset (α i)) (m : ℕ) :
    sampleMeasure V m =
      Measure.pi fun i ↦ uniformOn (((V i).powersetCard m : Finset (Finset (α i))) : Set _) := by
  rfl

private lemma isProbabilityMeasure_uniformOn_powersetCard {β : Type*}
    (U : Finset β) {m : ℕ} (hm : m ≤ #U) :
    IsProbabilityMeasure
      (uniformOn ((U.powersetCard m : Finset (Finset β)) : Set (Finset β))) := by
  have hfin : ((U.powersetCard m : Finset (Finset β)) : Set (Finset β)).Finite :=
    (U.powersetCard m).finite_toSet
  have hne_fin : (U.powersetCard m).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos hm)
  have hne : ((U.powersetCard m : Finset (Finset β)) : Set (Finset β)).Nonempty :=
    Finset.coe_nonempty.mpr hne_fin
  exact isProbabilityMeasure_uniformOn' hfin hne trivial

/-- `sampleMeasure V m` is a probability measure whenever `∀ i, m ≤ #(V i)`. -/
theorem isProbabilityMeasure_sampleMeasure {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    (hm : ∀ i : Fin k, m ≤ #(V i)) : IsProbabilityMeasure (sampleMeasure V m) := by
  have hi : ∀ i : Fin k,
      IsProbabilityMeasure
        (uniformOn (((V i).powersetCard m : Finset (Finset (α i))) : Set (Finset (α i)))) :=
    fun i ↦ isProbabilityMeasure_uniformOn_powersetCard (V i) (hm i)
  rw [sampleMeasure_def]
  infer_instance

/-- `sampleMeasure V m` coincides with `uniformOn (sampleFamily V m : Set _)` when
`∀ i, m ≤ #(V i)`. -/
theorem sampleMeasure_eq_uniformOn {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    (hm : ∀ i : Fin k, m ≤ #(V i)) :
    sampleMeasure V m = uniformOn (sampleFamily V m : Set (∀ i : Fin k, Finset (α i))) := by
  classical
  have _ : ∀ i : Fin k,
      IsProbabilityMeasure
        (uniformOn (((V i).powersetCard m : Finset (Finset (α i))) : Set (Finset (α i)))) :=
    fun i ↦ isProbabilityMeasure_uniformOn_powersetCard (V i) (hm i)
  rw [sampleMeasure_def]
  refine Measure.pi_eq fun s _ ↦ ?_
  let T : ∀ i : Fin k, Finset (Finset (α i)) := fun i ↦ (V i).powersetCard m
  let F : ∀ i : Fin k, Finset (Finset (α i)) := fun i ↦ (T i).filter fun X ↦ X ∈ s i
  have hinter :
      (sampleFamily V m : Set (∀ i : Fin k, Finset (α i))) ∩ Set.univ.pi s =
        ((Fintype.piFinset F : Finset (∀ i : Fin k, Finset (α i))) : Set _) := by
    ext W
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_sampleFamily_iff, Fintype.mem_piFinset, F, T, Finset.mem_filter,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hW, hs⟩ i ↦ ⟨hW i, hs i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  have hsub_fam : Fintype.piFinset F ⊆ sampleFamily V m := by
    intro W hW
    rw [Fintype.mem_piFinset] at hW
    rw [mem_sampleFamily_iff]
    intro i
    exact Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hW i)).1
  rw [← uniformOn_inter_self (sampleFamily V m).finite_toSet, hinter,
    uniformOn_apply_finset, Finset.inter_eq_right.mpr hsub_fam]
  have hpart : ∀ i : Fin k,
      uniformOn ((T i : Finset (Finset (α i))) : Set (Finset (α i))) (s i) =
        (#(F i) : ℝ≥0∞) / (#(T i) : ℝ≥0∞) := by
    intro i
    have hinter_i : (T i : Set (Finset (α i))) ∩ s i = (F i : Set (Finset (α i))) := by
      ext X
      simp [F]
    rw [← uniformOn_inter_self (T i).finite_toSet, hinter_i,
      uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  change (#(Fintype.piFinset F) : ℝ≥0∞) / (#(sampleFamily V m) : ℝ≥0∞) =
    ∏ i : Fin k, uniformOn ((T i : Finset (Finset (α i))) : Set (Finset (α i))) (s i)
  simp_rw [hpart]
  rw [Fintype.card_piFinset, card_sampleFamily, Nat.cast_prod, Nat.cast_prod]
  simp_rw [div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) rfl ?_
  rw [ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [T, Finset.card_powersetCard]

/-- Any real-valued function on `∀ i : Fin k, Finset (α i)` is integrable against
`sampleMeasure V m` when `∀ i, m ≤ #(V i)`. -/
theorem integrable_sampleMeasure {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    (hm : ∀ i : Fin k, m ≤ #(V i)) (f : (∀ i : Fin k, Finset (α i)) → ℝ) :
    Integrable f (sampleMeasure V m) := by
  rw [sampleMeasure_eq_uniformOn hm]
  exact Finset.integrable_uniformOn_finset (sampleFamily V m) f

/-- Integration against `sampleMeasure V m` is the average over `sampleFamily V m` when
`∀ i, m ≤ #(V i)`. -/
theorem integral_sampleMeasure {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    (hm : ∀ i : Fin k, m ≤ #(V i)) (f : (∀ i : Fin k, Finset (α i)) → ℝ) :
    ∫ W, f W ∂sampleMeasure V m =
      (#(sampleFamily V m) : ℝ)⁻¹ * ∑ W ∈ sampleFamily V m, f W := by
  rw [sampleMeasure_eq_uniformOn hm, Finset.integral_uniformOn_finset, smul_eq_mul]

private lemma card_powersetCard_filter_subset {β : Type*} [DecidableEq β] (V A : Finset β)
    (m : ℕ) (hAV : A ⊆ V) (hm : m ≤ #V) :
    (#((V.powersetCard m).filter fun S ↦ A ⊆ S) : ℝ) / (#(V.powersetCard m) : ℝ) =
      ∏ j ∈ Finset.range #A, ((m : ℝ) - j) / ((#V : ℝ) - j) := by
  have hbij : ∀ B : Finset β, B ⊆ V →
      #((V.powersetCard m).filter fun S ↦ B ⊆ S) =
        if #B ≤ m then (#V - #B).choose (m - #B) else 0 := by
    intro B hBV
    split_ifs with hBm
    · exact Finset.card_filter_powersetCard_subset B V m hBV hBm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hBS
      have hSm : #S = m := (Finset.mem_powersetCard.mp hS).2
      exact hBm (hSm ▸ Finset.card_le_card hBS)
  rw [hbij A hAV, Finset.card_powersetCard]
  have hden_pos : (0 : ℝ) < ((#V).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hformula : ∀ r : ℕ, r ≤ #V →
      ((if r ≤ m then (#V - r).choose (m - r) else 0 : ℕ) : ℝ) / ((#V).choose m : ℝ) =
        ∏ j ∈ Finset.range r, ((m : ℝ) - j) / ((#V : ℝ) - j) := by
    intro r
    induction r with
    | zero =>
        intro _
        simp [hden_pos.ne']
    | succ r ih =>
        intro hr1
        have hr : r ≤ #V := Nat.le_of_succ_le hr1
        rw [Finset.prod_range_succ, ← ih hr]
        by_cases hrm1 : r + 1 ≤ m
        · have hrm : r ≤ m := Nat.le_of_succ_le hrm1
          simp only [hrm1, hrm, ↓reduceIte]
          have hchoose : (#V - r).choose (m - r) * (m - r) =
              (#V - r) * (#V - (r + 1)).choose (m - (r + 1)) := by
            have hV_eq : #V - r = (#V - (r + 1)) + 1 := by omega
            have hm_eq : m - r = (m - (r + 1)) + 1 := by omega
            rw [hV_eq, hm_eq, ← Nat.add_one_mul_choose_eq]
          have hchooseR : ((#V - r).choose (m - r) : ℝ) * ((m : ℝ) - r) =
              ((#V : ℝ) - r) * ((#V - (r + 1)).choose (m - (r + 1)) : ℝ) := by
            have h1 : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := by rw [Nat.cast_sub hrm]
            have h2 : ((#V - r : ℕ) : ℝ) = (#V : ℝ) - r := by rw [Nat.cast_sub hr]
            rw [← h1, ← h2]
            exact_mod_cast hchoose
          have hVr_ne : ((#V : ℝ) - r) ≠ 0 := by
            have : (r : ℝ) < (#V : ℝ) := Nat.cast_lt.mpr hr1
            linarith
          have hden_ne : ((#V).choose m : ℝ) ≠ 0 := hden_pos.ne'
          calc ((#V - (r + 1)).choose (m - (r + 1)) : ℝ) / ((#V).choose m : ℝ)
              = (((#V : ℝ) - r) * ((#V - (r + 1)).choose (m - (r + 1)) : ℝ)) /
                  (((#V : ℝ) - r) * ((#V).choose m : ℝ)) := by
                  field_simp [hVr_ne, hden_ne]
            _ = (((#V - r).choose (m - r) : ℝ) * ((m : ℝ) - r)) /
                  (((#V : ℝ) - r) * ((#V).choose m : ℝ)) := by
                  rw [hchooseR]
            _ = ((#V - r).choose (m - r) : ℝ) / ((#V).choose m : ℝ) *
                  (((m : ℝ) - r) / ((#V : ℝ) - r)) := by
                  field_simp [hVr_ne, hden_ne]
        · have hnot : ¬ (r + 1 ≤ m) := hrm1
          simp only [hnot, ↓reduceIte, Nat.cast_zero, zero_div]
          by_cases hrm : r ≤ m
          · have hmr_eq : m = r := by omega
            simp [hmr_eq]
          · simp only [hrm, ↓reduceIte, Nat.cast_zero, zero_div, zero_mul]
  exact hformula #A (Finset.card_le_card hAV)

/-- Closed-form probability under `sampleMeasure V m` that every `W i` contains `A i`. -/
theorem sampleMeasure_real_subset_eq {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    (hm : ∀ i : Fin k, m ≤ #(V i)) {A : ∀ i : Fin k, Finset (α i)}
    (hA : ∀ i : Fin k, A i ⊆ V i) :
    (sampleMeasure V m).real {W : ∀ i : Fin k, Finset (α i) | ∀ i : Fin k, A i ⊆ W i} =
      ∏ i : Fin k, ∏ j ∈ Finset.range #(A i), ((m : ℝ) - j) / ((#(V i) : ℝ) - j) := by
  classical
  have hset : {W : ∀ i : Fin k, Finset (α i) | ∀ i : Fin k, A i ⊆ W i} =
      Set.univ.pi fun i ↦ {S : Finset (α i) | A i ⊆ S} := by
    ext W
    simp
  have hi : ∀ i : Fin k,
      IsProbabilityMeasure
        (uniformOn (((V i).powersetCard m : Finset (Finset (α i))) : Set (Finset (α i)))) :=
    fun i ↦ isProbabilityMeasure_uniformOn_powersetCard (V i) (hm i)
  rw [hset, measureReal_def, sampleMeasure_def,
    Measure.pi_pi (fun i ↦ uniformOn (((V i).powersetCard m : Finset (Finset (α i))) : Set _))
      (fun i ↦ {S : Finset (α i) | A i ⊆ S}),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let T := (V i).powersetCard m
  let F := T.filter fun S ↦ A i ⊆ S
  have hinter : (T : Set (Finset (α i))) ∩ {S | A i ⊆ S} = (F : Set (Finset (α i))) := by
    ext S
    simp [F]
  rw [← measureReal_def, measureReal_def, ← uniformOn_inter_self T.finite_toSet, hinter,
    uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact card_powersetCard_filter_subset (V i) (A i) m (hA i) (hm i)

private lemma measurableSet_pi_subset (A : ∀ i : Fin k, Finset (α i)) :
    MeasurableSet {W : ∀ i : Fin k, Finset (α i) | ∀ i : Fin k, A i ⊆ W i} := by
  have hset : {W : ∀ i : Fin k, Finset (α i) | ∀ i : Fin k, A i ⊆ W i} =
      Set.univ.pi fun i ↦ {S : Finset (α i) | A i ⊆ S} := by
    ext W
    simp
  rw [hset]
  exact MeasurableSet.univ_pi fun _ ↦ trivial

/-- Expected indicator of a single hyperedge `e` belonging to the random induced subhypergraph. -/
theorem integral_edgeIndicator_sampleMeasure [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} {m : ℕ}
    (hm : ∀ i : Fin k, m ≤ #(V i)) {e : ∀ i : Fin k, α i} (he : ∀ i : Fin k, e i ∈ V i) :
    ∫ W, (if ∀ i : Fin k, e i ∈ W i then (1 : ℝ) else 0) ∂sampleMeasure V m =
      ∏ i : Fin k, (m : ℝ) / (#(V i) : ℝ) := by
  let A : ∀ i : Fin k, Finset (α i) := fun i ↦ {e i}
  have hind : (fun W : ∀ i : Fin k, Finset (α i) ↦
      if ∀ i : Fin k, e i ∈ W i then (1 : ℝ) else 0) =
      Set.indicator {W : ∀ i : Fin k, Finset (α i) | ∀ i : Fin k, A i ⊆ W i} 1 := by
    ext W
    simp only [A, Set.indicator, Set.mem_ofPred_eq, Finset.singleton_subset_iff, Pi.one_apply]
  rw [hind, integral_indicator_one (measurableSet_pi_subset A),
    sampleMeasure_real_subset_eq hm (fun i ↦ Finset.singleton_subset_iff.mpr (he i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Finset.card_singleton, Finset.prod_range_one, Nat.cast_zero, sub_zero]

/-- Expected joint indicator of two hyperedges `e₁, e₂` belonging to the random induced
subhypergraph, factored over `J := agreeFinset e₁ e₂` and `Jᶜ`. -/
theorem integral_pairIndicator_sampleMeasure [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} {m : ℕ} (hm : ∀ i : Fin k, m ≤ #(V i))
    {e₁ e₂ : ∀ i : Fin k, α i} (he₁ : ∀ i : Fin k, e₁ i ∈ V i)
    (he₂ : ∀ i : Fin k, e₂ i ∈ V i) :
    ∫ W, (if ∀ i : Fin k, e₁ i ∈ W i ∧ e₂ i ∈ W i then (1 : ℝ) else 0) ∂sampleMeasure V m =
      (∏ j ∈ agreeFinset e₁ e₂, (m : ℝ) / (#(V j) : ℝ)) *
        ∏ j ∈ (agreeFinset e₁ e₂)ᶜ,
          ((m : ℝ) * ((m : ℝ) - 1)) / ((#(V j) : ℝ) * ((#(V j) : ℝ) - 1)) := by
  let A : ∀ i : Fin k, Finset (α i) := fun i ↦ {e₁ i, e₂ i}
  have hind : (fun W : ∀ i : Fin k, Finset (α i) ↦
      if ∀ i : Fin k, e₁ i ∈ W i ∧ e₂ i ∈ W i then (1 : ℝ) else 0) =
      Set.indicator {W : ∀ i : Fin k, Finset (α i) | ∀ i : Fin k, A i ⊆ W i} 1 := by
    ext W
    simp only [A, Set.indicator, Set.mem_ofPred_eq, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Pi.one_apply]
  have hA : ∀ i : Fin k, A i ⊆ V i := fun i ↦
    Finset.insert_subset_iff.mpr ⟨he₁ i, Finset.singleton_subset_iff.mpr (he₂ i)⟩
  rw [hind, integral_indicator_one (measurableSet_pi_subset A),
    sampleMeasure_real_subset_eq hm hA, ← Finset.prod_mul_prod_compl (agreeFinset e₁ e₂)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have heq : e₁ j = e₂ j := mem_agreeFinset_iff.mp hj
    have hcard : #(A j) = 1 := by simp [A, heq]
    simp only [hcard, Finset.prod_range_one, Nat.cast_zero, sub_zero]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : e₁ j ≠ e₂ j := by
      rw [Finset.mem_compl, mem_agreeFinset_iff] at hj
      exact hj
    have hcard : #(A j) = 2 := Finset.card_pair hne
    rw [hcard, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, div_mul_div_comm]

end Sampling

end SampleProbability

/-! ### 3. Obstruction Count Expectation and Rainbow Extraction -/

namespace PartiteHypergraph

section ObstructionCount

open scoped SampleProbability

variable {k : ℕ} {α : Fin k → Type*} {C : Type*} {V : ∀ i : Fin k, Finset (α i)}

/-- Number of exact obstruction pairs for `J` and `ϕ` remaining in the induced subhypergraph
`H.inducedSub W`. -/
noncomputable def obstructionCount [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    (J : Finset (Fin k)) (ϕ : (∀ i : Fin k, α i) → C) (W : ∀ i : Fin k, Finset (α i)) : ℕ :=
  #((H.inducedSub W).exactObstructionPairs J ϕ)

/-- Definitional unfolding of `PartiteHypergraph.obstructionCount`. -/
lemma obstructionCount_def [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    (J : Finset (Fin k)) (ϕ : (∀ i : Fin k, α i) → C) (W : ∀ i : Fin k, Finset (α i)) :
    H.obstructionCount J ϕ W = #((H.inducedSub W).exactObstructionPairs J ϕ) := by
  rfl

/-- Filter characterization of `PartiteHypergraph.obstructionCount`. -/
theorem obstructionCount_eq_card_filter [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    (J : Finset (Fin k)) (ϕ : (∀ i : Fin k, α i) → C) (W : ∀ i : Fin k, Finset (α i)) :
    H.obstructionCount J ϕ W =
      #((H.exactObstructionPairs J ϕ).filter fun p ↦ ∀ e ∈ p, ∀ i : Fin k, e i ∈ W i) := by
  rw [obstructionCount_def, exactObstructionPairs_inducedSub]

private lemma mul_sub_one_div_le_sq_div {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hn2 : 2 ≤ n) :
    ((m : ℝ) * ((m : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  rw [div_le_div_iff₀ (mul_pos hn0 hn1) (sq_pos_of_pos hn0)]
  have hdiff : (m : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
      (m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) ^ 2 = (m : ℝ) * (n : ℝ) * ((n : ℝ) - (m : ℝ)) := by
    ring
  have hnonneg : 0 ≤ (m : ℝ) * (n : ℝ) * ((n : ℝ) - (m : ℝ)) :=
    mul_nonneg (mul_nonneg hm0.le hn0.le) (by linarith)
  linarith

/-- Expected number of `J`-obstruction pairs in a random induced subhypergraph `H[W]`. -/
theorem integral_obstructionCount_le [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    {δ : ℝ} {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C}
    (hbdd : H.IsDeltaJBoundedOn δ J ϕ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : ∀ i : Fin k, m ≤ #(V i)) :
    ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂SampleProbability.sampleMeasure V m ≤
      δ * (m : ℝ) ^ (2 * k - #J) := by
  let ind : Finset (∀ i : Fin k, α i) → (∀ i : Fin k, Finset (α i)) → ℝ := fun p W ↦
    if ∀ e ∈ p, ∀ i : Fin k, e i ∈ W i then (1 : ℝ) else 0
  have hfun : (fun W ↦ (H.obstructionCount J ϕ W : ℝ)) =
      fun W ↦ ∑ p ∈ H.exactObstructionPairs J ϕ, ind p W := by
    ext W
    rw [H.obstructionCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [ind]
    split_ifs
    · simp
    · simp
  rw [hfun, MeasureTheory.integral_finsetSum _
    fun p _ ↦ SampleProbability.integrable_sampleMeasure hm_le (ind p)]
  have hV1 : ∀ i : Fin k, 1 ≤ #(V i) := fun i ↦ hm1.trans (hm_le i)
  have hVJ_pos : (0 : ℝ) < (#(tupleSet V J) : ℝ) := by
    rw [card_tupleSet, Nat.cast_prod]
    exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV1 i)
  have hVJc_pos : (0 : ℝ) < (#(tupleSet V Jᶜ) : ℝ) := by
    rw [card_tupleSet, Nat.cast_prod]
    exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV1 i)
  have hterm : ∀ p ∈ H.exactObstructionPairs J ϕ,
      ∫ W, ind p W ∂SampleProbability.sampleMeasure V m ≤
        (m : ℝ) ^ (2 * k - #J) /
          ((#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨e₁, e₂, rfl, he₁, he₂, _, hagree, _⟩ :=
      exists_pair_eq_of_mem_exactObstructionPairs hp
    have hind_eq : ind {e₁, e₂} =
        fun W ↦ if ∀ i : Fin k, e₁ i ∈ W i ∧ e₂ i ∈ W i then (1 : ℝ) else 0 := by
      ext W
      dsimp only [ind]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        ← forall_and]
    rw [hind_eq, SampleProbability.integral_pairIndicator_sampleMeasure hm_le
      (H.edges_subset he₁) (H.edges_subset he₂),
      agreesExactlyOn_iff_agreeFinset_eq.mp hagree]
    have hV2 : ∀ j ∈ Jᶜ, 2 ≤ #(V j) := by
      intro j hj
      rw [Finset.mem_compl] at hj
      have hne_j : e₁ j ≠ e₂ j := fun heq ↦ hj (((agreesExactlyOn_iff.mp hagree) j).mp heq)
      exact Finset.one_lt_card.mpr ⟨e₁ j, H.edges_subset he₁ j, e₂ j, H.edges_subset he₂ j, hne_j⟩
    have hcompl_le :
        ∏ j ∈ Jᶜ, ((m : ℝ) * ((m : ℝ) - 1)) / ((#(V j) : ℝ) * ((#(V j) : ℝ) - 1)) ≤
          ∏ j ∈ Jᶜ, (m : ℝ) ^ 2 / (#(V j) : ℝ) ^ 2 := by
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hm1R : (0 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have hV2R : (0 : ℝ) < (#(V j) : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (#(V j) : ℝ) := by exact_mod_cast hV2 j hj
          linarith
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) hm1R)
          (mul_nonneg (Nat.cast_nonneg _) hV2R.le)
      · exact mul_sub_one_div_le_sq_div hm1 (hm_le j) (hV2 j hj)
    have hJ_nonneg : 0 ≤ ∏ j ∈ J, (m : ℝ) / (#(V j) : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg _)
    have hprod_bound :
        (∏ j ∈ J, (m : ℝ) / (#(V j) : ℝ)) *
            ∏ j ∈ Jᶜ, ((m : ℝ) * ((m : ℝ) - 1)) / ((#(V j) : ℝ) * ((#(V j) : ℝ) - 1)) ≤
          (∏ j ∈ J, (m : ℝ) / (#(V j) : ℝ)) *
            ∏ j ∈ Jᶜ, (m : ℝ) ^ 2 / (#(V j) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hcompl_le hJ_nonneg
    refine hprod_bound.trans_eq ?_
    have hexp : #J + 2 * #Jᶜ = 2 * k - #J := by
      have hJle : #J ≤ k := (Finset.card_le_univ J).trans_eq (Fintype.card_fin k)
      have hcard_sum : #J + #Jᶜ = k := by
        rw [Finset.card_compl, Fintype.card_fin]
        exact Nat.add_sub_cancel' hJle
      omega
    have hVJ_eq : ∏ j ∈ J, (#(V j) : ℝ) = (#(tupleSet V J) : ℝ) := by
      rw [card_tupleSet, Nat.cast_prod]
    have hVJc_eq : ∏ j ∈ Jᶜ, (#(V j) : ℝ) ^ 2 = (#(tupleSet V Jᶜ) : ℝ) ^ 2 := by
      rw [card_tupleSet, Nat.cast_prod, Finset.prod_pow]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.prod_const, ← pow_mul, hVJ_eq, hVJc_eq, div_mul_div_comm, ← pow_add, hexp]
  have hsum_le : ∑ p ∈ H.exactObstructionPairs J ϕ,
      ∫ W, ind p W ∂SampleProbability.sampleMeasure V m ≤
      (#(H.exactObstructionPairs J ϕ) : ℝ) *
        ((m : ℝ) ^ (2 * k - #J) /
          ((#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2)) := by
    calc ∑ p ∈ H.exactObstructionPairs J ϕ,
          ∫ W, ind p W ∂SampleProbability.sampleMeasure V m
        ≤ ∑ _p ∈ H.exactObstructionPairs J ϕ,
            (m : ℝ) ^ (2 * k - #J) /
              ((#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (#(H.exactObstructionPairs J ϕ) : ℝ) *
            ((m : ℝ) ^ (2 * k - #J) /
              ((#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine hsum_le.trans ?_
  have hden_pos : (0 : ℝ) < (#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2 :=
    mul_pos hVJ_pos (sq_pos_of_pos hVJc_pos)
  have hcard_bdd := H.card_exactObstructionPairs_le hbdd
  calc (#(H.exactObstructionPairs J ϕ) : ℝ) *
        ((m : ℝ) ^ (2 * k - #J) /
          ((#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2))
      ≤ (δ * (#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2) *
          ((m : ℝ) ^ (2 * k - #J) /
            ((#(tupleSet V J) : ℝ) * (#(tupleSet V Jᶜ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard_bdd (by positivity)
    _ = δ * (m : ℝ) ^ (2 * k - #J) := by
        field_simp [hVJ_pos.ne', hVJc_pos.ne']

end ObstructionCount

end PartiteHypergraph

/-! ### 4. Rainbow Subhypergraphs in Bounded Colourings of $K^{(k)}_{V_1,\dots,V_k}$ -/

section RainbowExtraction

open scoped SampleProbability

/-- A `δ`-bounded ambient colouring of `completePartite V` (`2 ≤ k`) with sufficiently small
`δ j` yields a rainbow copy of $K^{(k)}_{t,\dots,t}$. -/
theorem completePartite_hasRainbowCopy_of_isBoundedColoringOn {k : ℕ} {α : Fin k → Type*}
    {C : Type*} {V : ∀ i : Fin k, Finset (α i)} {δ : Fin k → ℝ}
    {ϕ : (∀ i : Fin k, α i) → C} (hk : 2 ≤ k) {t : ℕ} (ht : 1 ≤ t)
    (hV : ∀ i : Fin k, 2 * t ≤ #(V i))
    (hbdd : (completePartite V).IsBoundedColoringOn δ ϕ)
    (hδ : ∀ j : Fin k, δ j ≤ 1 / ((2 : ℝ) ^ (3 * k - j.1) * (t : ℝ) ^ (2 * k - j.1 - 1))) :
    (completePartite V).HasRainbowCopy (fun _ ↦ t) ϕ := by
  classical
  let H := completePartite V
  let m : ℕ := 2 * t
  have hm1 : 1 ≤ m := by omega
  let S_proper : Finset (Finset (Fin k)) := Finset.univ.erase Finset.univ
  let μ := SampleProbability.sampleMeasure V m
  let X : (∀ i : Fin k, Finset (α i)) → ℝ := fun W ↦
    ∑ J ∈ S_proper, (H.obstructionCount J ϕ W : ℝ)
  have hJ_int : ∀ J ∈ S_proper,
      ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ ≤ (t : ℝ) / (2 : ℝ) ^ k := by
    intro J hJ
    have hJne : J ≠ Finset.univ := (Finset.mem_erase.mp hJ).1
    have hJk : #J < k := lt_of_le_of_ne ((Finset.card_le_univ J).trans_eq (Fintype.card_fin k))
      fun heq ↦ hJne (Finset.eq_univ_of_card J (heq.trans (Fintype.card_fin k).symm))
    let j : Fin k := ⟨#J, hJk⟩
    have hJbdd : H.IsDeltaJBoundedOn (δ j) J ϕ := hbdd.isDeltaJBoundedOn hJne
    have hint := H.integral_obstructionCount_le hJbdd hm1 hV
    refine hint.trans ?_
    have hm_cast : (m : ℝ) = 2 * (t : ℝ) := by simp [m]
    rw [hm_cast, mul_pow]
    have h2_pow : (2 : ℝ) ^ (2 * k - #J) / (2 : ℝ) ^ (3 * k - j.1) = 1 / (2 : ℝ) ^ k := by
      have h2_split : 3 * k - j.1 = (2 * k - #J) + k := by
        change 3 * k - #J = (2 * k - #J) + k
        omega
      rw [h2_split, pow_add]
      have h2ne : (2 : ℝ) ^ (2 * k - #J) ≠ 0 := by positivity
      field_simp [h2ne]
    have ht_pow : (t : ℝ) ^ (2 * k - #J) / (t : ℝ) ^ (2 * k - j.1 - 1) = (t : ℝ) := by
      have ht_split : 2 * k - #J = (2 * k - #J - 1) + 1 := by omega
      have htne : (t : ℝ) ^ (2 * k - j.1 - 1) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      calc (t : ℝ) ^ (2 * k - #J) / (t : ℝ) ^ (2 * k - j.1 - 1)
          = (t : ℝ) ^ ((2 * k - j.1 - 1) + 1) / (t : ℝ) ^ (2 * k - j.1 - 1) := by
              change (t : ℝ) ^ (2 * k - #J) / _ = (t : ℝ) ^ ((2 * k - #J - 1) + 1) / _
              rw [← ht_split]
        _ = ((t : ℝ) ^ (2 * k - j.1 - 1) * (t : ℝ)) / (t : ℝ) ^ (2 * k - j.1 - 1) := by
              rw [pow_succ]
        _ = (t : ℝ) := by field_simp [htne]
    calc δ j * ((2 : ℝ) ^ (2 * k - #J) * (t : ℝ) ^ (2 * k - #J))
        ≤ (1 / ((2 : ℝ) ^ (3 * k - j.1) * (t : ℝ) ^ (2 * k - j.1 - 1))) *
            ((2 : ℝ) ^ (2 * k - #J) * (t : ℝ) ^ (2 * k - #J)) :=
          mul_le_mul_of_nonneg_right (hδ j) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k - #J) / (2 : ℝ) ^ (3 * k - j.1)) *
            ((t : ℝ) ^ (2 * k - #J) / (t : ℝ) ^ (2 * k - j.1 - 1)) := by ring
      _ = (1 / (2 : ℝ) ^ k) * (t : ℝ) := by rw [h2_pow, ht_pow]
      _ = (t : ℝ) / (2 : ℝ) ^ k := by ring
  have hX_int : ∫ W, X W ∂μ < (t : ℝ) := by
    have hint_eq : ∫ W, X W ∂μ =
        ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ := by
      dsimp only [X]
      exact MeasureTheory.integral_finsetSum S_proper
        fun J _ ↦ SampleProbability.integrable_sampleMeasure hV _
    have hsum_le : ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ ≤
        (#S_proper : ℝ) * ((t : ℝ) / (2 : ℝ) ^ k) := by
      calc ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ
          ≤ ∑ _J ∈ S_proper, (t : ℝ) / (2 : ℝ) ^ k := Finset.sum_le_sum hJ_int
        _ = (#S_proper : ℝ) * ((t : ℝ) / (2 : ℝ) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_lt : (#S_proper : ℝ) < (2 : ℝ) ^ k := by
      have hcard_S : #S_proper = 2 ^ k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin]
      have h2k_pos : 0 < 2 ^ k := by positivity
      have hnat : #S_proper < 2 ^ k := by omega
      exact_mod_cast hnat
    have ht_div_pos : (0 : ℝ) < (t : ℝ) / (2 : ℝ) ^ k :=
      div_pos (Nat.cast_pos.mpr ht) (by positivity)
    calc ∫ W, X W ∂μ
        = ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ := hint_eq
      _ ≤ (#S_proper : ℝ) * ((t : ℝ) / (2 : ℝ) ^ k) := hsum_le
      _ < (2 : ℝ) ^ k * ((t : ℝ) / (2 : ℝ) ^ k) := mul_lt_mul_of_pos_right hcard_lt ht_div_pos
      _ = (t : ℝ) := by field_simp
  have hfam_ne : (SampleProbability.sampleFamily V m).Nonempty :=
    SampleProbability.sampleFamily_nonempty_of_le hV
  have hfam_pos : (0 : ℝ) < (#(SampleProbability.sampleFamily V m) : ℝ) :=
    Nat.cast_pos.mpr hfam_ne.card_pos
  have hex_W : ∃ W ∈ SampleProbability.sampleFamily V m, X W < (t : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsum_ge : (t : ℝ) * (#(SampleProbability.sampleFamily V m) : ℝ) ≤
        ∑ W ∈ SampleProbability.sampleFamily V m, X W := by
      calc (t : ℝ) * (#(SampleProbability.sampleFamily V m) : ℝ)
          = (#(SampleProbability.sampleFamily V m) : ℝ) * (t : ℝ) := mul_comm _ _
        _ = ∑ _W ∈ SampleProbability.sampleFamily V m, (t : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ W ∈ SampleProbability.sampleFamily V m, X W := Finset.sum_le_sum hnone
    have hint_ge : (t : ℝ) ≤ ∫ W, X W ∂μ := by
      rw [SampleProbability.integral_sampleMeasure hV, mul_comm]
      exact (le_mul_inv_iff₀ hfam_pos).mpr hsum_ge
    linarith
  obtain ⟨W, hW_mem, hXW⟩ := hex_W
  have hW_mem' := SampleProbability.mem_sampleFamily_iff.mp hW_mem
  have hWV : ∀ i : Fin k, W i ⊆ V i := fun i ↦ (hW_mem' i).1
  have hWcard : ∀ i : Fin k, #(W i) = m := fun i ↦ (hW_mem' i).2
  have hobs_nat : ∑ J ∈ S_proper, H.obstructionCount J ϕ W < t := by
    have : ((∑ J ∈ S_proper, H.obstructionCount J ϕ W : ℕ) : ℝ) < (t : ℝ) := by
      simpa [X] using hXW
    exact_mod_cast this
  have hk0 : 0 < k := by omega
  let i₀ : Fin k := ⟨0, hk0⟩
  have hW0_ne : (W i₀).Nonempty :=
    Finset.card_pos.mp (by
      rw [hWcard i₀]
      omega)
  let v₀ : α i₀ := hW0_ne.choose
  let allPairs : Finset (Finset (∀ i : Fin k, α i)) :=
    S_proper.biUnion fun J ↦ (H.inducedSub W).exactObstructionPairs J ϕ
  let badVerts : Finset (α i₀) :=
    allPairs.image fun p ↦ if hp : p.Nonempty then hp.choose i₀ else v₀
  have hbad_lt : #badVerts < t := by
    calc #badVerts ≤ #allPairs := Finset.card_image_le
      _ ≤ ∑ J ∈ S_proper, #((H.inducedSub W).exactObstructionPairs J ϕ) := Finset.card_biUnion_le
      _ < t := hobs_nat
  let U' : ∀ i : Fin k, Finset (α i) :=
    fun i ↦ if h : i = i₀ then h ▸ (W i₀ \ badVerts) else W i
  have hU'_sub : ∀ i : Fin k, U' i ⊆ W i := fun i ↦ by
    dsimp only [U']
    split_ifs with hi
    · subst hi
      exact Finset.sdiff_subset
    · exact le_rfl
  have hU'_card : ∀ i : Fin k, t ≤ #(U' i) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have hU'eq : U' i₀ = W i₀ \ badVerts := dite_eq_left rfl
      rw [hU'eq]
      have hsd : #(W i₀) ≤ #(W i₀ \ badVerts) + #badVerts := Finset.card_le_card_sdiff_add_card
      have hWi : #(W i₀) = 2 * t := hWcard i₀
      omega
    · have hU'eq : U' i = W i := dite_eq_right hi
      rw [hU'eq, hWcard i]
      omega
  have hU_ex : ∀ i : Fin k, ∃ s : Finset (α i), s ⊆ U' i ∧ #s = t :=
    fun i ↦ Finset.exists_subset_card_eq (hU'_card i)
  choose U hUU' hUcard using hU_ex
  have hUV : ∀ i : Fin k, U i ⊆ V i := fun i ↦ (hUU' i).trans ((hU'_sub i).trans (hWV i))
  rw [PartiteHypergraph.hasRainbowCopy_iff, PartiteHypergraph.hasJCanonicalCopy_iff]
  refine ⟨U, hUV, hUcard, fun e he ↦ (mem_completePartite_edges_iff).mpr fun i ↦ hUV i (he i), ?_⟩
  rw [PartiteHypergraph.isJCanonicalOn_univ_iff, PartiteHypergraph.isRainbowOn_iff]
  intro e₁ he₁ e₂ he₂ hcol
  rw [mem_completePartite_edges_iff] at he₁ he₂
  by_contra hne
  let J := agreeFinset e₁ e₂
  have hJne : J ≠ Finset.univ := by
    intro hJu
    apply hne
    funext i
    apply mem_agreeFinset_iff.mp
    change i ∈ J
    rw [hJu]
    exact Finset.mem_univ i
  have hJS : J ∈ S_proper := Finset.mem_erase.mpr ⟨hJne, Finset.mem_univ J⟩
  have he₁W : e₁ ∈ (H.inducedSub W).edges :=
    (H.mem_inducedSub_edges_iff W).mpr
      ⟨(mem_completePartite_edges_iff).mpr fun i ↦ hUV i (he₁ i),
        fun i ↦ (hU'_sub i) (hUU' i (he₁ i))⟩
  have he₂W : e₂ ∈ (H.inducedSub W).edges :=
    (H.mem_inducedSub_edges_iff W).mpr
      ⟨(mem_completePartite_edges_iff).mpr fun i ↦ hUV i (he₂ i),
        fun i ↦ (hU'_sub i) (hUU' i (he₂ i))⟩
  have hpair_mem : ({e₁, e₂} : Finset (∀ i : Fin k, α i)) ∈
      (H.inducedSub W).exactObstructionPairs J ϕ :=
    ((H.inducedSub W).pair_mem_exactObstructionPairs_iff).mpr
      ⟨he₁W, he₂W, hne, agreesExactlyOn_iff_agreeFinset_eq.mpr rfl, hcol⟩
  have hall_mem : ({e₁, e₂} : Finset (∀ i : Fin k, α i)) ∈ allPairs :=
    Finset.mem_biUnion.mpr ⟨J, hJS, hpair_mem⟩
  have hne_pair : ({e₁, e₂} : Finset (∀ i : Fin k, α i)).Nonempty :=
    ⟨e₁, Finset.mem_insert_self _ _⟩
  have hbad_mem : hne_pair.choose i₀ ∈ badVerts := by
    rw [Finset.mem_image]
    refine ⟨{e₁, e₂}, hall_mem, ?_⟩
    simp [hne_pair]
  have hchoose_mem : hne_pair.choose ∈ ({e₁, e₂} : Finset (∀ i : Fin k, α i)) :=
    hne_pair.choose_spec
  have hnot_bad : hne_pair.choose i₀ ∈ W i₀ \ badVerts := by
    have hUi₀ : hne_pair.choose i₀ ∈ U i₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hchoose_mem
      rcases hchoose_mem with h1 | h2
      · rw [h1]
        exact he₁ i₀
      · rw [h2]
        exact he₂ i₀
    have hU'i₀ : hne_pair.choose i₀ ∈ U' i₀ := hUU' i₀ hUi₀
    have hU'eq : U' i₀ = W i₀ \ badVerts := dite_eq_left rfl
    rwa [← hU'eq]
  exact (Finset.mem_sdiff.mp hnot_bad).2 hbad_mem

/-- Edge-colouring version of rainbow extraction for `[Inhabited C]` via
`PartiteHypergraph.extendColoring`. -/
theorem completePartite_hasRainbowCopy_of_isBoundedColoring {k : ℕ} {α : Fin k → Type*}
    {C : Type*} [Inhabited C] {V : ∀ i : Fin k, Finset (α i)} {δ : Fin k → ℝ}
    {ϕ : (completePartite V).edges → C} (hk : 2 ≤ k) {t : ℕ} (ht : 1 ≤ t)
    (hV : ∀ i : Fin k, 2 * t ≤ #(V i))
    (hbdd : (completePartite V).IsBoundedColoring δ ϕ)
    (hδ : ∀ j : Fin k, δ j ≤ 1 / ((2 : ℝ) ^ (3 * k - j.1) * (t : ℝ) ^ (2 * k - j.1 - 1))) :
    (completePartite V).HasRainbowCopy (fun _ ↦ t) ((completePartite V).extendColoring ϕ) :=
  completePartite_hasRainbowCopy_of_isBoundedColoringOn hk ht hV
    ((PartiteHypergraph.isBoundedColoringOn_extendColoring_iff _ _ _).mpr hbdd) hδ

/-- Typeclass-free edge-colouring version of rainbow extraction for
`ϕ : (completePartite V).edges → C`. -/
theorem exists_completePartite_rainbow_of_isBoundedColoring {k : ℕ} {α : Fin k → Type*}
    {C : Type*} {V : ∀ i : Fin k, Finset (α i)} {δ : Fin k → ℝ}
    {ϕ : (completePartite V).edges → C} (hk : 2 ≤ k) {t : ℕ} (ht : 1 ≤ t)
    (hV : ∀ i : Fin k, 2 * t ≤ #(V i))
    (hbdd : (completePartite V).IsBoundedColoring δ ϕ)
    (hδ : ∀ j : Fin k, δ j ≤ 1 / ((2 : ℝ) ^ (3 * k - j.1) * (t : ℝ) ^ (2 * k - j.1 - 1))) :
    ∃ U : ∀ i : Fin k, Finset (α i),
      (∀ i : Fin k, U i ⊆ V i) ∧ (∀ i : Fin k, #(U i) = t) ∧
        ∀ ⦃e₁ e₂ : (completePartite V).edges⦄,
          (∀ i : Fin k, e₁.1 i ∈ U i) → (∀ i : Fin k, e₂.1 i ∈ U i) →
            ϕ e₁ = ϕ e₂ → e₁ = e₂ := by
  classical
  have hVne : ∀ i : Fin k, (V i).Nonempty := fun i ↦
    Finset.card_pos.mp (by
      have := hV i
      omega)
  choose v hv using hVne
  have he₀ : v ∈ (completePartite V).edges := (mem_completePartite_edges_iff).mpr hv
  let c₀ : C := ϕ ⟨v, he₀⟩
  let ϕ' : (∀ i : Fin k, α i) → C := fun e ↦
    if h : e ∈ (completePartite V).edges then ϕ ⟨e, h⟩ else c₀
  have hrestr : (fun e : (completePartite V).edges ↦ ϕ' e.1) = ϕ := by
    funext e
    dsimp only [ϕ']
    split_ifs with h
    · rfl
    · exact (h e.2).elim
  have hbdd' : (completePartite V).IsBoundedColoringOn δ ϕ' := by
    rw [← PartiteHypergraph.isBoundedColoring_restrict_iff, hrestr]
    exact hbdd
  have hcopy := completePartite_hasRainbowCopy_of_isBoundedColoringOn hk ht hV hbdd' hδ
  rw [PartiteHypergraph.hasRainbowCopy_iff, PartiteHypergraph.hasJCanonicalCopy_iff] at hcopy
  obtain ⟨U, hUV, hUcard, _, hcan⟩ := hcopy
  rw [PartiteHypergraph.isJCanonicalOn_univ_iff, PartiteHypergraph.isRainbowOn_iff] at hcan
  refine ⟨U, hUV, hUcard, fun e₁ e₂ he₁ he₂ hcol ↦ Subtype.ext ?_⟩
  have h1 : ϕ' e₁.1 = ϕ' e₂.1 := by
    have h1eq : ϕ' e₁.1 = ϕ e₁ := congrFun hrestr e₁
    have h2eq : ϕ' e₂.1 = ϕ e₂ := congrFun hrestr e₂
    rw [h1eq, h2eq, hcol]
  exact hcan ((mem_completePartite_edges_iff).mpr he₁)
    ((mem_completePartite_edges_iff).mpr he₂) h1

end RainbowExtraction

end Papers.arxiv_2411_16218
