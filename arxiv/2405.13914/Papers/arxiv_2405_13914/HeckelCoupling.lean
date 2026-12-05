module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import Papers.arxiv_2405_13914.Asymptotics

import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2405_13914.SubgraphCentralLimit
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Heckel Planted-Triangle Coupling for Triangle-Matching Non-Concentration

This module formalizes the planted-triangle total-variation coupling method (adapted from Heckel
and Riordan) connecting `maxTriangleMatchingSize` in `G(Fin n, q)` and `G(Fin (n + α(n)), q)` at
equal edge probability (`arXiv:2405.13914v1`, Section 7.1) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.13914».finsetCliqueGraph`: spanning clique graph on `s : Finset V`.
- `Papers.«arxiv-2405.13914».plantedTriangleMeasure`,
  `Papers.«arxiv-2405.13914».exists_isCoupling_plantedTriangleMeasure`: planted-triangle law on
  `SimpleGraph (Fin (n + 3))` and exact `+1` triangle-matching coupling with `G(Fin n, q)`.
- `Papers.«arxiv-2405.13914».plantedTriangleMeasure_real_singleton`,
  `Papers.«arxiv-2405.13914».half_tvDist_plantedTriangleMeasure_le`: exact PMF ratio and
  `𝔼[K₃]^{-1/2}` total-variation bound relative to `G(Fin (n + 3), q)`.
- `Papers.«arxiv-2405.13914».exists_isCoupling_add_three_binomialRandom`: single-step `3`-vertex
  Heckel coupling.
- `Papers.«arxiv-2405.13914».stepAlpha`, `Papers.«arxiv-2405.13914».nextVertCount`,
  `Papers.«arxiv-2405.13914».exists_isCoupling_nextVertCount_binomialRandom`: step size `α(n)`,
  shifted vertex count `n' = n + α(n)`, and multi-step coupling across `α(n) / 3` steps.

## Source correspondence

- Section 7 (`\label{section6}`, `\label{lem:coupling1}`): `stepAlpha`, `nextVertCount`,
  `exists_isCoupling_nextVertCount_binomialRandom`.
- Subsection 7.1 (`\label{sec:pf:lem:coupling1}`, `\label{coupling1}`, `\label{eq:sqsqt}`,
  Claim 7.5, `\label{eq:pqh}`): `plantedTriangleMeasure`,
  `exists_isCoupling_plantedTriangleMeasure`, `plantedTriangleMeasure_real_singleton`,
  `half_tvDist_plantedTriangleMeasure_le`, `exists_isCoupling_add_three_binomialRandom`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Finite discrete coupling gluing and finite-space `tvDist` -/

private noncomputable def glueTerm {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (γ₁ : Measure (A × B)) (μ_B : Measure B) (γ₂ : Measure (B × C)) (b : B) : Measure (A × C) := by
  classical
  exact if μ_B {b} = 0 then 0 else
    (μ_B {b})⁻¹ • ((γ₁.restrict (Set.univ ×ˢ {b})).fst).prod ((γ₂.restrict ({b} ×ˢ Set.univ)).snd)

private lemma glueTerm_prod_univ {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [DiscreteMeasurableSpace B]
    {γ₁ : Measure (A × B)} {γ₂ : Measure (B × C)}
    {μ_A : Measure A} {μ_B : Measure B} {μ_C : Measure C} [IsFiniteMeasure μ_B]
    (h₁ : IsCoupling γ₁ μ_A μ_B) (h₂ : IsCoupling γ₂ μ_B μ_C)
    (b : B) {S : Set A} (hS : MeasurableSet S) :
    glueTerm γ₁ μ_B γ₂ b (S ×ˢ Set.univ) = γ₁ (S ×ˢ {b}) := by
  have _ : IsFiniteMeasure γ₂ := h₂.isFiniteMeasure
  have _ : IsFiniteMeasure (γ₂.restrict ({b} ×ˢ Set.univ)).snd := by
    rw [Measure.snd]; infer_instance
  classical
  dsimp only [glueTerm]; split_ifs with hb
  · simp only [FunLike.coe_zero, Pi.zero_apply]
    exact (le_antisymm ((measure_mono (Set.prod_mono (Set.subset_univ S) Set.Subset.rfl)).trans
      ((h₁.measure_univ_prod (measurableSet_singleton b)).trans hb).le) zero_le).symm
  · have hf : (γ₁.restrict (Set.univ ×ˢ {b})).fst S = γ₁ (S ×ˢ {b}) := by
      rw [Measure.fst_apply hS, Measure.restrict_apply (hS.preimage measurable_fst)]
      congr 1; ext ⟨a, b'⟩; simp
    have hs : (γ₂.restrict ({b} ×ˢ Set.univ)).snd Set.univ = γ₂ ({b} ×ˢ Set.univ) := by
      rw [Measure.snd_apply .univ, Set.preimage_univ, Measure.restrict_apply .univ]
      congr 1; ext ⟨b', c⟩; simp
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, hf, hs,
      h₂.measure_prod_univ (measurableSet_singleton b), mul_comm (γ₁ _), ← mul_assoc,
      ENNReal.inv_mul_cancel hb (measure_ne_top μ_B {b}), one_mul]

private lemma glueTerm_univ_prod {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [DiscreteMeasurableSpace B]
    {γ₁ : Measure (A × B)} {γ₂ : Measure (B × C)}
    {μ_A : Measure A} {μ_B : Measure B} {μ_C : Measure C} [IsFiniteMeasure μ_B]
    (h₁ : IsCoupling γ₁ μ_A μ_B) (h₂ : IsCoupling γ₂ μ_B μ_C)
    (b : B) {U : Set C} (hU : MeasurableSet U) :
    glueTerm γ₁ μ_B γ₂ b (Set.univ ×ˢ U) = γ₂ ({b} ×ˢ U) := by
  have _ : IsFiniteMeasure γ₂ := h₂.isFiniteMeasure
  have _ : IsFiniteMeasure (γ₂.restrict ({b} ×ˢ Set.univ)).snd := by
    rw [Measure.snd]; infer_instance
  classical
  dsimp only [glueTerm]; split_ifs with hb
  · simp only [FunLike.coe_zero, Pi.zero_apply]
    exact (le_antisymm ((measure_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ U))).trans
      ((h₂.measure_prod_univ (measurableSet_singleton b)).trans hb).le) zero_le).symm
  · have hf : (γ₁.restrict (Set.univ ×ˢ {b})).fst Set.univ = γ₁ (Set.univ ×ˢ {b}) := by
      rw [Measure.fst_apply .univ, Set.preimage_univ, Measure.restrict_apply .univ]
      congr 1; ext ⟨a, b'⟩; simp
    have hs : (γ₂.restrict ({b} ×ˢ Set.univ)).snd U = γ₂ ({b} ×ˢ U) := by
      rw [Measure.snd_apply hU, Measure.restrict_apply (hU.preimage measurable_snd)]
      congr 1; ext ⟨b', c⟩; simp [and_comm]
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, hf, hs,
      h₁.measure_univ_prod (measurableSet_singleton b), ← mul_assoc,
      ENNReal.inv_mul_cancel hb (measure_ne_top μ_B {b}), one_mul]

private lemma exists_isCoupling_trans {A B C : Type*} [Finite A] [Finite B] [Finite C]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] [DiscreteMeasurableSpace C]
    {μ_A : Measure A} {μ_B : Measure B} {μ_C : Measure C} [IsProbabilityMeasure μ_B]
    {γ₁ : Measure (A × B)} {γ₂ : Measure (B × C)}
    (h₁ : IsCoupling γ₁ μ_A μ_B) (h₂ : IsCoupling γ₂ μ_B μ_C)
    {R₁ : A → B → Prop} {R₂ : B → C → Prop} {R₃ : A → C → Prop}
    (htrans : ∀ a b c, R₁ a b → R₂ b c → R₃ a c) :
    ∃ γ : Measure (A × C), IsCoupling γ μ_A μ_C ∧
      γ₁.real {p | R₁ p.1 p.2} + γ₂.real {p | R₂ p.1 p.2} - 1 ≤ γ.real {p | R₃ p.1 p.2} := by
  let _ := Fintype.ofFinite B
  have _ : IsProbabilityMeasure γ₁ := h₁.isProbabilityMeasure_of_right
  have _ : IsProbabilityMeasure γ₂ := h₂.isProbabilityMeasure
  have _ : IsProbabilityMeasure μ_A :=
    ⟨by rw [← h₁.measure_prod_univ .univ, Set.univ_prod_univ, measure_univ]⟩
  let γ : Measure (A × C) := ∑ b : B, glueTerm γ₁ μ_B γ₂ b
  have hγ : IsCoupling γ μ_A μ_C := by
    refine isCoupling_of_measure_prod_univ_of_measure_univ_prod (fun S hS ↦ ?_) (fun U hU ↦ ?_)
    · rw [sum_apply, Finset.sum_congr rfl fun b _ ↦ glueTerm_prod_univ h₁ h₂ b hS,
        ← measure_biUnion_finset
          (fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (hp₁.2.symm ▸ hp₂.2))
          (fun b _ ↦ hS.prod (measurableSet_singleton b))]
      have hu : (⋃ b ∈ (Finset.univ : Finset B), S ×ˢ ({b} : Set B)) = S ×ˢ Set.univ := by
        ext ⟨a, b⟩; simp
      rw [hu, h₁.measure_prod_univ hS]
    · rw [sum_apply, Finset.sum_congr rfl fun b _ ↦ glueTerm_univ_prod h₁ h₂ b hU,
        ← measure_biUnion_finset
          (fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (hp₁.1.symm ▸ hp₂.1))
          (fun b _ ↦ (measurableSet_singleton b).prod hU)]
      have hu : (⋃ b ∈ (Finset.univ : Finset B), ({b} : Set B) ×ˢ U) = Set.univ ×ˢ U := by
        ext ⟨b, c⟩; simp
      rw [hu, h₂.measure_univ_prod hU]
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  refine ⟨γ, hγ, ?_⟩
  have hterm_le : ∀ b : B, glueTerm γ₁ μ_B γ₂ b {p : A × C | ¬ R₃ p.1 p.2} ≤
      γ₁ ({a : A | ¬ R₁ a b} ×ˢ {b}) + γ₂ ({b} ×ˢ {c : C | ¬ R₂ b c}) := fun b ↦ by
    have hsub : {p : A × C | ¬ R₃ p.1 p.2} ⊆
        {a : A | ¬ R₁ a b} ×ˢ Set.univ ∪ Set.univ ×ˢ {c : C | ¬ R₂ b c} := fun p hp ↦ by
      by_cases hr1 : R₁ p.1 b
      · exact Or.inr ⟨trivial, fun hr2 ↦ hp (htrans p.1 b p.2 hr1 hr2)⟩
      · exact Or.inl ⟨hr1, trivial⟩
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by
      rw [glueTerm_prod_univ h₁ h₂ b MeasurableSet.of_discrete,
        glueTerm_univ_prod h₁ h₂ b MeasurableSet.of_discrete])
  have hbad_le : γ {p : A × C | ¬ R₃ p.1 p.2} ≤
      γ₁ {p : A × B | ¬ R₁ p.1 p.2} + γ₂ {p : B × C | ¬ R₂ p.1 p.2} := by
    dsimp only [γ]; rw [sum_apply]
    refine ((Finset.sum_le_sum fun b _ ↦ hterm_le b).trans_eq Finset.sum_add_distrib).trans_eq ?_
    congr 1
    · rw [← measure_biUnion_finset
        (fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (hp₁.2.symm ▸ hp₂.2))
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      congr 1; ext ⟨a, b⟩; simp
    · rw [← measure_biUnion_finset
        (fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (hp₁.1.symm ▸ hp₂.1))
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      congr 1; ext ⟨b, c⟩; simp
  have hreal_bad : γ.real {p : A × C | ¬ R₃ p.1 p.2} ≤
      γ₁.real {p : A × B | ¬ R₁ p.1 p.2} + γ₂.real {p : B × C | ¬ R₂ p.1 p.2} := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hbad_le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def, ← measureReal_def] at htr
  have hc3 : ({p : A × C | R₃ p.1 p.2})ᶜ = {p | ¬ R₃ p.1 p.2} := by ext; simp
  have hc1 : ({p : A × B | R₁ p.1 p.2})ᶜ = {p | ¬ R₁ p.1 p.2} := by ext; simp
  have hc2 : ({p : B × C | R₂ p.1 p.2})ᶜ = {p | ¬ R₂ p.1 p.2} := by ext; simp
  rw [← hc3, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    ← hc1, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    ← hc2, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hreal_bad
  linarith

private lemma tvDist_le_sum_abs_sub {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν ≤ ∑ x : X, |μ.real {x} - ν.real {x}| := by
  classical
  have hA_eq : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] (A : Set X),
      ρ.real A = ∑ x ∈ A.toFinset, ρ.real {x} := fun ρ _ A ↦ by
    have hAu : A = ⋃ x ∈ A.toFinset, ({x} : Set X) := by ext x; simp
    nth_rw 1 [hAu]
    exact measureReal_biUnion_finset
      (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne) (fun x _ ↦ measurableSet_singleton x)
  have hsum_one : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], ∑ x : X, ρ.real {x} = 1 :=
    fun ρ _ ↦ by
      have hu : (Set.univ : Set X) = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) := by
        ext x; simp
      rw [← probReal_univ (μ := ρ), hu]
      exact (measureReal_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun x _ ↦ measurableSet_singleton x)).symm
  have hsum_zero : ∑ x : X, (μ.real {x} - ν.real {x}) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_one μ, hsum_one ν, sub_self]
  let S : ℝ := ∑ x : X, |μ.real {x} - ν.real {x}|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal (S / 2) := by
    rw [etvDist_le_two_mul_iff (by simp)]; intro A _
    have hA_diff : 2 * (μ.real A - ν.real A) ≤ S := by
      rw [hA_eq μ A, hA_eq ν A, ← Finset.sum_sub_distrib]
      have hpart := Finset.sum_add_sum_compl A.toFinset (fun x ↦ μ.real {x} - ν.real {x})
      rw [hsum_zero] at hpart
      have hle1 := Finset.sum_le_sum fun x (_ : x ∈ A.toFinset) ↦
        le_abs_self (μ.real {x} - ν.real {x})
      have hle2 : -(∑ x ∈ A.toFinsetᶜ, (μ.real {x} - ν.real {x})) ≤
          ∑ x ∈ A.toFinsetᶜ, |μ.real {x} - ν.real {x}| := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun x _ ↦ neg_le_abs _
      linarith [Finset.sum_add_sum_compl A.toFinset (fun x ↦ |μ.real {x} - ν.real {x}|)]
    rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
      ← ENNReal.ofReal_add measureReal_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity),
    ← tvDist] at htr
  linarith

/-! ### 2. Planted-triangle distribution and exact coupling with `G(Fin n, q)` -/

/-- Spanning simple graph on `V` whose edges are all pairs of distinct vertices in `s`. -/
def finsetCliqueGraph {V : Type*} (s : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ s ∧ v ∈ s
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `finsetCliqueGraph`. -/
@[simp, grind =]
theorem finsetCliqueGraph_adj {V : Type*} (s : Finset V) (u v : V) :
    (finsetCliqueGraph s).Adj u v ↔ u ≠ v ∧ u ∈ s ∧ v ∈ s := Iff.rfl

/-- `finsetCliqueGraph s ≤ G` iff `s` is a clique in `G`. -/
@[simp]
theorem finsetCliqueGraph_le_iff {V : Type*} {s : Finset V} {G : SimpleGraph V} :
    finsetCliqueGraph s ≤ G ↔ G.IsClique (s : Set V) :=
  ⟨fun hle _ hu _ hv huv ↦ hle ⟨huv, hu, hv⟩, fun hcl _ _ ⟨huv, hu, hv⟩ ↦ hcl hu hv huv⟩

/-- Number of edges in `finsetCliqueGraph s` equals `(#s).choose 2`. -/
@[simp]
theorem edgeSet_finsetCliqueGraph_ncard {V : Type*} (s : Finset V) :
    (finsetCliqueGraph s).edgeSet.ncard = (#s).choose 2 := by
  classical
  let emb : Sym2 s ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have heq : (finsetCliqueGraph s).edgeSet = emb '' {e : Sym2 s | ¬ e.IsDiag} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, finsetCliqueGraph_adj, Set.mem_image, Sym2.exists, Subtype.exists,
      Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, emb, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨huv, hu, hv⟩ ↦ ⟨u, hu, v, hv, Subtype.coe_ne_coe.mp huv, rfl⟩, ?_⟩
    rintro ⟨a, ha, b, hb, hab, heq'⟩
    change (s(a, b) : Sym2 V) = s(u, v) at heq'
    rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Subtype.coe_ne_coe.mpr hab, ha, hb⟩
    · exact ⟨(Subtype.coe_ne_coe.mpr hab).symm, hb, ha⟩
  rw [heq, Set.ncard_image_of_injective _ emb.injective]
  have hfin : {e : Sym2 s | ¬ e.IsDiag} =
      ((Finset.univ.filter fun e : Sym2 s ↦ ¬ e.IsDiag) : Set _) := by ext e; simp
  rw [hfin, Set.ncard_coe_finset,
    ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 s)).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp),
    Sym2.card_subtype_not_diag, Fintype.card_coe]

/-- **Planted-triangle distribution** `Q` on `SimpleGraph (Fin (n + 3))`: choose a `3`-element
subset `T ⊆ Fin (n + 3)` uniformly at random, sample `G ~ G(Fin (n + 3), q)` independently, and
output `G ⊔ finsetCliqueGraph T`. -/
noncomputable def plantedTriangleMeasure (n : ℕ) (q : unitInterval) :
    Measure (SimpleGraph (Fin (n + 3))) :=
  (((n + 3).choose 3 : ℝ≥0∞))⁻¹ •
    ∑ T ∈ (Finset.univ : Finset (Fin (n + 3))).powersetCard 3,
      (G(Fin (n + 3), q)).map (fun G ↦ G ⊔ finsetCliqueGraph T)

/-- Unfolding lemma for `plantedTriangleMeasure`. -/
theorem plantedTriangleMeasure_def (n : ℕ) (q : unitInterval) :
    plantedTriangleMeasure n q =
      (((n + 3).choose 3 : ℝ≥0∞))⁻¹ •
        ∑ T ∈ (Finset.univ : Finset (Fin (n + 3))).powersetCard 3,
          (G(Fin (n + 3), q)).map (fun G ↦ G ⊔ finsetCliqueGraph T) := by rfl

/-- `plantedTriangleMeasure n q` is a probability measure for all `n : ℕ` and `q : unitInterval`. -/
instance instIsProbabilityMeasurePlantedTriangleMeasure (n : ℕ) (q : unitInterval) :
    IsProbabilityMeasure (plantedTriangleMeasure n q) := by
  constructor
  rw [plantedTriangleMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin (n + 3))).powersetCard 3,
      ((G(Fin (n + 3), q)).map (fun G ↦ G ⊔ finsetCliqueGraph T)) Set.univ = 1 := fun T _ ↦ by
    rw [Measure.map_apply (measurable_of_fintype_simpleGraph _) .univ, Set.preimage_univ,
      measure_univ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (ENNReal.natCast_ne_top _)

/-- Exact coupling between `G(Fin n, q)` and `plantedTriangleMeasure n q` under which
`maxTriangleMatchingSize G₁ + 1 ≤ maxTriangleMatchingSize Q` holds with probability `1`. -/
theorem exists_isCoupling_plantedTriangleMeasure (n : ℕ) (q : unitInterval) :
    ∃ γ : Measure (SimpleGraph (Fin n) × SimpleGraph (Fin (n + 3))),
      IsCoupling γ G(Fin n, q) (plantedTriangleMeasure n q) ∧
        γ.real {p | maxTriangleMatchingSize p.1 + 1 ≤ maxTriangleMatchingSize p.2} = 1 := by
  let U := (Finset.univ : Finset (Fin (n + 3))).powersetCard 3
  have hcard_compl : ∀ T ∈ U, Fintype.card {v : Fin (n + 3) // v ∉ T} = n := fun T hT ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      (Finset.mem_powersetCard.mp hT).2]; omega
  let emb (T : Finset (Fin (n + 3))) (hT : T ∈ U) : Fin n ↪ Fin (n + 3) :=
    ((Fintype.equivFinOfCardEq (hcard_compl T hT)).symm.toEmbedding).trans
      (Function.Embedding.subtype _)
  have hemb_notMem : ∀ (T : Finset (Fin (n + 3))) (hT : T ∈ U) (i : Fin n),
      emb T hT i ∉ T := fun T hT i ↦ ((Fintype.equivFinOfCardEq (hcard_compl T hT)).symm i).2
  let planT (T : Finset (Fin (n + 3))) :
      Measure (SimpleGraph (Fin n) × SimpleGraph (Fin (n + 3))) :=
    if hT : T ∈ U then
      (G(Fin (n + 3), q)).map (fun G ↦ (G.comap (emb T hT), G ⊔ finsetCliqueGraph T))
    else 0
  let γ : Measure (SimpleGraph (Fin n) × SimpleGraph (Fin (n + 3))) :=
    (((n + 3).choose 3 : ℝ≥0∞))⁻¹ • ∑ T ∈ U, planT T
  have hplan_coupling : ∀ T ∈ U, IsCoupling (planT T) G(Fin n, q)
      ((G(Fin (n + 3), q)).map (fun G ↦ G ⊔ finsetCliqueGraph T)) := fun T hT ↦ by
    simp only [planT, hT, ↓reduceDIte]
    exact isCoupling_map_prodMk_of_aemeasurable
      (measurable_of_fintype_simpleGraph _).aemeasurable
      (measurable_of_fintype_simpleGraph _).aemeasurable
      (map_comap_binomialRandom (emb T hT).injective q) rfl
  have hγ_coupling : IsCoupling γ G(Fin n, q) (plantedTriangleMeasure n q) := by
    have hsum : IsCoupling (∑ T ∈ U, planT T) (∑ _ ∈ U, G(Fin n, q))
        (∑ T ∈ U, (G(Fin (n + 3), q)).map (fun G ↦ G ⊔ finsetCliqueGraph T)) :=
      ⟨by rw [Measure.fst, Measure.map_finset_sum measurable_fst.aemeasurable]
          exact Finset.sum_congr rfl fun T hT ↦ (hplan_coupling T hT).fst_eq,
       by rw [Measure.snd, Measure.map_finset_sum measurable_snd.aemeasurable]
          exact Finset.sum_congr rfl fun T hT ↦ (hplan_coupling T hT).snd_eq⟩
    have hsmul := hsum.smul (((n + 3).choose 3 : ℝ≥0∞))⁻¹
    have hch_ne : ((n + 3).choose 3 : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 3 ≤ n + 3)).ne'
    have hconst : (((n + 3).choose 3 : ℝ≥0∞))⁻¹ • (∑ _ ∈ U, G(Fin n, q)) = G(Fin n, q) := by
      ext s _
      simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_apply,
        nsmul_eq_mul, smul_eq_mul, ← mul_assoc, U]
      rw [ENNReal.inv_mul_cancel hch_ne (ENNReal.natCast_ne_top _), one_mul]
    rwa [hconst, ← plantedTriangleMeasure_def] at hsmul
  have _ : IsProbabilityMeasure γ := hγ_coupling.isProbabilityMeasure
  refine ⟨γ, hγ_coupling, ?_⟩
  have hdet : ∀ (T : Finset (Fin (n + 3))) (hT : T ∈ U) (G : SimpleGraph (Fin (n + 3))),
      maxTriangleMatchingSize (G.comap (emb T hT)) + 1 ≤
        maxTriangleMatchingSize (G ⊔ finsetCliqueGraph T) := fun T hT G ↦ by
    obtain ⟨M, hM, hMcard⟩ :=
      exists_isTriangleMatching_card_eq_maxTriangleMatchingSize (G.comap (emb T hT))
    let fEmb : Finset (Fin n) ↪ Finset (Fin (n + 3)) :=
      ⟨Finset.map (emb T hT), Finset.map_injective _⟩
    have hdisj_T : ∀ s ∈ M, Disjoint (fEmb s) T := fun s _ ↦
      Finset.disjoint_left.mpr fun _ hx hxT ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
        exact hemb_notMem T hT i (hi ▸ hxT)
    have hT_notMem : T ∉ M.map fEmb := fun hmem ↦ by
      obtain ⟨s, hs, hse⟩ := Finset.mem_map.mp hmem
      have hd : T = ∅ := disjoint_self.mp (hse ▸ hdisj_T s hs)
      have hc := (Finset.mem_powersetCard.mp hT).2
      rw [hd, Finset.card_empty] at hc; omega
    have hM' : IsTriangleMatching (G ⊔ finsetCliqueGraph T) (insert T (M.map fEmb)) := by
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [Finset.coe_insert]
        refine Set.PairwiseDisjoint.insert (fun s₁ hs₁ s₂ hs₂ hne ↦ ?_) fun s hs _ ↦ ?_
        · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hs₁
          obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp hs₂
          have hdisj := hM.1 ha₁ ha₂ (fun h ↦ hne (congrArg fEmb h))
          refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
          obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp hx₂
          exact Finset.disjoint_left.mp hdisj hi₁ ((emb T hT).injective heq ▸ hi₂)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs; exact (hdisj_T a ha).symm
      · rcases Finset.mem_insert.mp ht with rfl | htM
        · exact ⟨finsetCliqueGraph_le_iff.mp le_sup_right, (Finset.mem_powersetCard.mp hT).2⟩
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp htM
          have hcl := hM.2 s hs
          refine ⟨fun x hx y hy hxy ↦ ?_, by simp [fEmb, hcl.card_eq]⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
          exact (le_sup_left : G ≤ G ⊔ finsetCliqueGraph T)
            (hcl.isClique hi hj (fun hij ↦ hxy (congrArg (emb T hT) hij)))
    have hle := hM'.card_le_maxTriangleMatchingSize
    rw [Finset.card_insert_of_notMem hT_notMem, Finset.card_map, hMcard] at hle; omega
  have hbad_zero : γ {p | ¬ (maxTriangleMatchingSize p.1 + 1 ≤ maxTriangleMatchingSize p.2)} =
      0 := by
    rw [smul_apply, sum_apply, smul_eq_mul]
    have hterm0 : ∀ T ∈ U,
        planT T {p | ¬ (maxTriangleMatchingSize p.1 + 1 ≤ maxTriangleMatchingSize p.2)} = 0 :=
      fun T hT ↦ by
        simp only [planT, hT, ↓reduceDIte]
        rw [Measure.map_apply (measurable_of_fintype_simpleGraph _) MeasurableSet.of_discrete]
        have hemp : (fun G ↦ (G.comap (emb T hT), G ⊔ finsetCliqueGraph T)) ⁻¹'
            {p | ¬ (maxTriangleMatchingSize p.1 + 1 ≤ maxTriangleMatchingSize p.2)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun G hG ↦ hG (hdet T hT G)
        rw [hemp, measure_empty]
    rw [Finset.sum_congr rfl hterm0, Finset.sum_const_zero, mul_zero]
  have hc : ({p : SimpleGraph (Fin n) × SimpleGraph (Fin (n + 3)) |
      maxTriangleMatchingSize p.1 + 1 ≤ maxTriangleMatchingSize p.2})ᶜ =
      {p | ¬ (maxTriangleMatchingSize p.1 + 1 ≤ maxTriangleMatchingSize p.2)} := by ext; simp
  have hcompl_real : γ.real {p | ¬ (maxTriangleMatchingSize p.1 + 1 ≤
      maxTriangleMatchingSize p.2)} = 0 := by rw [measureReal_def, hbad_zero, ENNReal.toReal_zero]
  rw [← hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hcompl_real
  linarith

/-! ### 3. Pointwise PMF ratio and Claim 7.5 total-variation bound -/

/-- Exact pointwise PMF ratio between `plantedTriangleMeasure n q` and `G(Fin (n + 3), q)` for
`0 < (q : ℝ)`: `(plantedTriangleMeasure n q).real {H} = (K₃(H) / (C(n+3, 3) q³)) * P(G = H)`. -/
theorem plantedTriangleMeasure_real_singleton (n : ℕ) {q : unitInterval} (hq : 0 < (q : ℝ))
    (H : SimpleGraph (Fin (n + 3))) :
    (plantedTriangleMeasure n q).real {H} =
      ((cliqueNum 3 H : ℝ) / (((n + 3).choose 3 : ℝ) * (q : ℝ) ^ 3)) *
        (G(Fin (n + 3), q)).real {H} := by
  classical
  let U := (Finset.univ : Finset (Fin (n + 3))).powersetCard 3
  have hdisj_Hc : Disjoint H.edgeSet Hᶜ.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at h1; rw [mem_edgeSet, compl_adj] at h2; exact h2.2 h1
  have hprob_H : (G(Fin (n + 3), q)).real {H} =
      (q : ℝ) ^ H.edgeSet.ncard * (1 - (q : ℝ)) ^ Hᶜ.edgeSet.ncard := by
    have hset : ({H} : Set (SimpleGraph (Fin (n + 3)))) =
        {G | H ≤ G ∧ Disjoint Hᶜ.edgeSet G.edgeSet} := by
      ext G; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨by rintro rfl; exact ⟨le_rfl, hdisj_Hc.symm⟩, fun ⟨hle, hdisj⟩ ↦ ?_⟩
      ext u v; refine ⟨fun hadj ↦ ?_, fun hadj ↦ hle hadj⟩
      by_contra hna
      have he : s(u, v) ∈ Hᶜ.edgeSet := by rw [mem_edgeSet, compl_adj]; exact ⟨hadj.ne, hna⟩
      exact Set.disjoint_left.mp hdisj he ((mem_edgeSet G).mpr hadj)
    rw [hset, binomialRandom_real_le_inter_disjoint (H₁ := H) (H₂ := Hᶜ) q
      (Set.toFinite _) (Set.toFinite _) hdisj_Hc]
  have hterm : ∀ T ∈ U,
      ((G(Fin (n + 3), q)).map (fun G ↦ G ⊔ finsetCliqueGraph T)).real {H} =
        if T ∈ H.cliqueFinset 3 then (G(Fin (n + 3), q)).real {H} / (q : ℝ) ^ 3 else 0 := by
    intro T hT
    have hT3 : #T = 3 := (Finset.mem_powersetCard.mp hT).2
    rw [map_measureReal_apply (measurable_of_fintype_simpleGraph _) (measurableSet_singleton H)]
    by_cases hTH : T ∈ H.cliqueFinset 3
    · simp only [hTH, ↓reduceIte]
      have hcl : finsetCliqueGraph T ≤ H :=
        finsetCliqueGraph_le_iff.mpr (H.mem_cliqueFinset_iff.mp hTH).1
      let H₁ := H \ finsetCliqueGraph T
      have hpre : (fun G ↦ G ⊔ finsetCliqueGraph T) ⁻¹' {H} =
          {G | H₁ ≤ G ∧ Disjoint Hᶜ.edgeSet G.edgeSet} := by
        ext G; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro rfl; refine ⟨fun u v hadj ↦ ?_, Set.disjoint_left.mpr fun e he_c he_G ↦ ?_⟩
          · rw [sdiff_adj] at hadj; exact hadj.1.resolve_right hadj.2
          · induction e using Sym2.ind with | _ u v =>
            rw [mem_edgeSet, compl_adj] at he_c; rw [mem_edgeSet] at he_G
            exact he_c.2 (Or.inl he_G)
        · rintro ⟨hle, hdisj⟩; ext u v; rw [sup_adj]; constructor
          · rintro (hG | hK)
            · by_contra hna
              have he : s(u, v) ∈ Hᶜ.edgeSet := by rw [mem_edgeSet, compl_adj]; exact ⟨hG.ne, hna⟩
              exact Set.disjoint_left.mp hdisj he ((mem_edgeSet G).mpr hG)
            · exact hcl hK
          · intro hH_adj
            by_cases hK : (finsetCliqueGraph T).Adj u v
            · exact Or.inr hK
            · exact Or.inl (hle ((sdiff_adj H (finsetCliqueGraph T) u v).mpr ⟨hH_adj, hK⟩))
      have hdisj₁₂ : Disjoint H₁.edgeSet Hᶜ.edgeSet :=
        hdisj_Hc.mono_left (edgeSet_subset_edgeSet.mpr sdiff_le)
      have hT_edges : (finsetCliqueGraph T).edgeSet.ncard = 3 := by
        rw [edgeSet_finsetCliqueGraph_ncard, hT3]; decide
      have hH₁_edges : H₁.edgeSet.ncard + 3 = H.edgeSet.ncard := by
        have hnc := Set.ncard_sdiff_add_ncard_of_subset
          (edgeSet_subset_edgeSet.mpr hcl) (Set.toFinite _)
        rwa [← edgeSet_sdiff H (finsetCliqueGraph T), hT_edges] at hnc
      rw [hpre, binomialRandom_real_le_inter_disjoint (H₁ := H₁) (H₂ := Hᶜ) q
          (Set.toFinite _) (Set.toFinite _) hdisj₁₂,
        hprob_H, ← hH₁_edges, pow_add, mul_right_comm,
        mul_div_cancel_right₀ _ (pow_ne_zero 3 hq.ne')]
    · simp only [hTH, ↓reduceIte]
      have hemp : (fun G ↦ G ⊔ finsetCliqueGraph T) ⁻¹' {H} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun G heq ↦
          hTH (H.mem_cliqueFinset_iff.mpr ⟨finsetCliqueGraph_le_iff.mp (heq ▸ le_sup_right), hT3⟩)
      rw [hemp, measureReal_empty]
  rw [plantedTriangleMeasure_def, measureReal_def, smul_apply, sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp_rw [← measureReal_def]
  rw [Finset.sum_congr rfl hterm]
  have hfilt : U.filter (· ∈ H.cliqueFinset 3) = H.cliqueFinset 3 := by
    ext T; simp only [Finset.mem_filter, U, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      H.mem_cliqueFinset_iff, isNClique_iff]; tauto
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, ← cliqueNum_def]; ring

private lemma abs_integral_le_sqrt_integral_sq {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) :
    ∫ x, |f x| ∂μ ≤ √(∫ x, (f x) ^ 2 ∂μ) := by
  let c : ℝ := ∫ x, |f x| ∂μ
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have hexp : (fun x : X ↦ (|f x| - c) ^ 2) = fun x ↦ ((f x) ^ 2 - 2 * c * |f x|) + c ^ 2 := by
    ext x; have hsq : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x); nlinarith
  have hint := integral_nonneg (μ := μ) (fun x : X ↦ sq_nonneg (|f x| - c))
  rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  change 0 ≤ (∫ x, (f x) ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hint
  exact (Real.le_sqrt hc_nn (integral_nonneg fun _ ↦ sq_nonneg _)).mpr (by linarith)

/-- **Total-variation bound for the planted-triangle distribution**: whenever `0 < (q : ℝ)` and
`(n : ℝ) * (q : ℝ) ^ 2 ≤ 1`, half of `tvDist (G(Fin (n + 3), q)) (plantedTriangleMeasure n q)` is
at most `(𝔼[cliqueNum 3 G]) ^ (-1 / 2)`. -/
theorem half_tvDist_plantedTriangleMeasure_le (n : ℕ) {q : unitInterval}
    (hq : 0 < (q : ℝ)) (hnq : (n : ℝ) * (q : ℝ) ^ 2 ≤ 1) :
    (1 / 2 : ℝ) * tvDist G(Fin (n + 3), q) (plantedTriangleMeasure n q) ≤
      (∫ G, (cliqueNum 3 G : ℝ) ∂G(Fin (n + 3), q)) ^ (-(1 / 2 : ℝ)) := by
  classical
  let μ := G(Fin (n + 3), q)
  let m3 : ℝ := ∫ G, (cliqueNum 3 G : ℝ) ∂μ
  have hm3_eq : m3 = ((n + 3).choose 3 : ℝ) * (q : ℝ) ^ 3 := by
    simpa [m3, show (3 : ℕ).choose 2 = 3 by decide] using
      integral_card_cliqueFinset_binomialRandom (n + 3) 3 q
  have hch_pos : (0 : ℝ) < ((n + 3).choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm3_pos : 0 < m3 := by rw [hm3_eq]; positivity
  have htv_le : tvDist μ (plantedTriangleMeasure n q) ≤
      (∫ H, |(cliqueNum 3 H : ℝ) - m3| ∂μ) / m3 := by
    refine (tvDist_le_sum_abs_sub μ (plantedTriangleMeasure n q)).trans_eq ?_
    have hterm : ∀ H : SimpleGraph (Fin (n + 3)),
        |μ.real {H} - (plantedTriangleMeasure n q).real {H}| =
          (μ.real {H} * |(cliqueNum 3 H : ℝ) - m3|) / m3 := fun H ↦ by
      rw [plantedTriangleMeasure_real_singleton n hq H, ← hm3_eq]
      rw [show μ.real {H} - (cliqueNum 3 H : ℝ) / m3 * μ.real {H} =
          (μ.real {H} * (m3 - (cliqueNum 3 H : ℝ))) / m3 by field_simp [hm3_pos.ne'],
        abs_div, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_pos hm3_pos, abs_sub_comm]
    rw [Finset.sum_congr rfl fun H _ ↦ hterm H, ← Finset.sum_div, ← integral_binomialRandom_eq_sum]
  have hvar_eq : ∫ H, ((cliqueNum 3 H : ℝ) - m3) ^ 2 ∂μ =
      Var[fun G : SimpleGraph (Fin (n + 3)) ↦ (G.triangleCount : ℝ); μ] := by
    have htri : (fun G : SimpleGraph (Fin (n + 3)) ↦ (G.triangleCount : ℝ)) =
        fun G ↦ (cliqueNum 3 G : ℝ) := by ext G; rw [G.triangleCount_def, cliqueNum_def]
    rw [htri, variance_eq_integral (measurable_of_fintype_simpleGraph _).aemeasurable]
  have hvar_le : Var[fun G : SimpleGraph (Fin (n + 3)) ↦ (G.triangleCount : ℝ); μ] ≤ 4 * m3 := by
    rw [variance_triangleCount_binomialRandom (n + 3) q, hm3_eq]
    have hchoose4 : 12 * ((n + 3).choose 4 : ℝ) = 3 * (n : ℝ) * ((n + 3).choose 3 : ℝ) := by
      have hcast : (((n + 3).choose 4 : ℝ)) * 4 = (((n + 3).choose 3 : ℝ)) * (n : ℝ) := by
        exact_mod_cast (by simpa using Nat.choose_succ_right_eq (n + 3) 3 :
          (n + 3).choose 4 * 4 = (n + 3).choose 3 * n)
      linarith
    rw [hchoose4]
    have h1 : ((n + 3).choose 3 : ℝ) * ((q : ℝ) ^ 3 - (q : ℝ) ^ 6) ≤
        ((n + 3).choose 3 : ℝ) * (q : ℝ) ^ 3 := by nlinarith [pow_nonneg q.2.1 6]
    have hsub : (q : ℝ) ^ 5 - (q : ℝ) ^ 6 ≤ (q : ℝ) ^ 5 := by linarith [pow_nonneg q.2.1 6]
    have h2 : 3 * (n : ℝ) * ((n + 3).choose 3 : ℝ) * ((q : ℝ) ^ 5 - (q : ℝ) ^ 6) ≤
        3 * (((n + 3).choose 3 : ℝ) * (q : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 3 * ((n : ℝ) * (q : ℝ) ^ 2) ≤ 3)
          (by positivity))
    linarith
  have hcs : ∫ H, |(cliqueNum 3 H : ℝ) - m3| ∂μ ≤ 2 * √m3 := by
    have h1 := (abs_integral_le_sqrt_integral_sq μ _).trans (hvar_eq ▸ Real.sqrt_le_sqrt hvar_le)
    rwa [Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have hrpow : m3 ^ (-(1 / 2 : ℝ)) = √m3 / m3 := by
    rw [rpow_neg hm3_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_pos : 0 < √m3 := Real.sqrt_pos.mpr hm3_pos
    field_simp [hm3_pos.ne', hsqrt_pos.ne']; nlinarith [Real.mul_self_sqrt hm3_pos.le]
  rw [hrpow]
  exact (mul_le_mul_of_nonneg_left
    (htv_le.trans (div_le_div_of_nonneg_right hcs hm3_pos.le)) (by norm_num)).trans_eq (by ring)

/-! ### 4. Single-step Heckel coupling between `G(Fin n, q₀)` and `G(Fin (n + 3), q₀)` -/

/-- **Single-step Heckel coupling**: whenever `0 < (q₀ : ℝ)` and `(n : ℝ) * (q₀ : ℝ) ^ 2 ≤ 1`,
there exists a coupling `γ` of `G(Fin n, q₀)` and `G(Fin (n + 3), q₀)` such that
`1 - 𝔼[cliqueNum 3 G] ^ (-1 / 2) ≤ γ.real {p | s(p.1) + 1 ≤ s(p.2)}`. -/
theorem exists_isCoupling_add_three_binomialRandom (n : ℕ) {q₀ : unitInterval}
    (hq : 0 < (q₀ : ℝ)) (hnq : (n : ℝ) * (q₀ : ℝ) ^ 2 ≤ 1) :
    ∃ γ : Measure (SimpleGraph (Fin n) × SimpleGraph (Fin (n + 3))),
      IsCoupling γ G(Fin n, q₀) G(Fin (n + 3), q₀) ∧
        1 - (∫ G, (cliqueNum 3 G : ℝ) ∂G(Fin (n + 3), q₀)) ^ (-(1 / 2 : ℝ)) ≤
          γ.real {p | maxTriangleMatchingSize p.1 + 1 ≤ maxTriangleMatchingSize p.2} := by
  obtain ⟨γ₁, hγ₁, hprob₁⟩ := exists_isCoupling_plantedTriangleMeasure n q₀
  let δ₀ := dobrushinCoupling G(Fin (n + 3), q₀) (plantedTriangleMeasure n q₀)
  have hδ₀ : IsCoupling δ₀ G(Fin (n + 3), q₀) (plantedTriangleMeasure n q₀) :=
    isCoupling_dobrushinCoupling (by simp)
  have _ : IsProbabilityMeasure δ₀ := hδ₀.isProbabilityMeasure
  let γ₂ := δ₀.map Prod.swap
  have hγ₂ : IsCoupling γ₂ (plantedTriangleMeasure n q₀) G(Fin (n + 3), q₀) := hδ₀.swap
  have hdob_eq : γ₂.real {p | p.1 = p.2} =
      1 - (1 / 2 : ℝ) * tvDist G(Fin (n + 3), q₀) (plantedTriangleMeasure n q₀) := by
    have hswap_diag : γ₂.real {p | p.1 = p.2} =
        δ₀.real (Set.diagonal (SimpleGraph (Fin (n + 3)))) := by
      rw [map_measureReal_apply measurable_swap MeasurableSet.of_discrete]
      congr 1; ext ⟨a, b⟩; simp [eq_comm]
    have h2 := two_mul_dobrushinCoupling_real_compl_diagonal
      (μ := G(Fin (n + 3), q₀)) (ν := plantedTriangleMeasure n q₀) (by simp)
    have hcompl := probReal_compl_eq_one_sub (μ := δ₀)
      (s := Set.diagonal (SimpleGraph (Fin (n + 3)))) MeasurableSet.of_discrete
    rw [hswap_diag]; linarith
  obtain ⟨γ, hγ, hle⟩ := exists_isCoupling_trans hγ₁ hγ₂
    (R₁ := fun G₁ Q ↦ maxTriangleMatchingSize G₁ + 1 ≤ maxTriangleMatchingSize Q)
    (R₂ := fun Q G₂ ↦ Q = G₂)
    (R₃ := fun G₁ G₂ ↦ maxTriangleMatchingSize G₁ + 1 ≤ maxTriangleMatchingSize G₂)
    (fun _ _ _ h1 h2 ↦ h2 ▸ h1)
  exact ⟨γ, hγ, by linarith [half_tvDist_plantedTriangleMeasure_le n hq hnq]⟩

/-! ### 5. Step size `stepAlpha` (`α(n)`) and multi-step Heckel coupling -/

/-- `3`-divisible vertex increment `α(n) = 3 * ⌊ε * n ^ (3 / 2) * q(n) ^ (3 / 2)⌋₊`. -/
noncomputable def stepAlpha (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) : ℕ :=
  3 * ⌊ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)⌋₊

/-- Unfolding lemma for `stepAlpha`. -/
theorem stepAlpha_def (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) :
    stepAlpha ε q n = 3 * ⌊ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ := by rfl

/-- `stepAlpha ε q n` is always a multiple of `3`. -/
theorem three_dvd_stepAlpha (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) :
    3 ∣ stepAlpha ε q n := dvd_mul_right 3 _

/-- Exact reconstruction `3 * (stepAlpha ε q n / 3) = stepAlpha ε q n`. -/
@[simp] theorem three_mul_stepAlpha_div_three (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) :
    3 * (stepAlpha ε q n / 3) = stepAlpha ε q n :=
  Nat.mul_div_cancel' (three_dvd_stepAlpha ε q n)

/-- Upper bound `(stepAlpha ε q n : ℝ) ≤ 3 * ε * n ^ (3 / 2) * q(n) ^ (3 / 2)` for `0 ≤ ε`. -/
theorem stepAlpha_le_three_mul {ε : ℝ} (hε : 0 ≤ ε) (q : ℕ → unitInterval) (n : ℕ) :
    (stepAlpha ε q n : ℝ) ≤ 3 * ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [stepAlpha_def, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.floor_le (mul_nonneg (mul_nonneg hε (rpow_nonneg (Nat.cast_nonneg n) ((3 : ℝ) / 2)))
    (rpow_nonneg (q n).2.1 ((3 : ℝ) / 2)))]

/-- Shifted vertex count `n' = n + stepAlpha ε q n`. -/
noncomputable def nextVertCount (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) : ℕ := n + stepAlpha ε q n

/-- Unfolding lemma for `nextVertCount`. -/
theorem nextVertCount_def (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) :
    nextVertCount ε q n = n + stepAlpha ε q n := by rfl

/-- `n ≤ nextVertCount ε q n`. -/
@[simp] theorem le_nextVertCount (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) :
    n ≤ nextVertCount ε q n := by rw [nextVertCount_def]; exact Nat.le_add_right n _

/-- `nextVertCount ε q n - n = stepAlpha ε q n`. -/
@[simp] theorem nextVertCount_sub_self (ε : ℝ) (q : ℕ → unitInterval) (n : ℕ) :
    nextVertCount ε q n - n = stepAlpha ε q n := by
  rw [nextVertCount_def]; exact Nat.add_sub_cancel_left n _

/-- When `q n = o(n ^ (-2 / 3))`, `(stepAlpha ε q n : ℝ) = o(n)` for every `ε : ℝ`. -/
theorem stepAlpha_isLittleO_natCast (ε : ℝ) {q : ℕ → unitInterval}
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    (fun n : ℕ ↦ (stepAlpha ε q n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  by_cases hε : ε ≤ 0
  · have hzero : ∀ n : ℕ, (stepAlpha ε q n : ℝ) = 0 := fun n ↦ by
      rw [stepAlpha_def, Nat.floor_eq_zero.mpr, mul_zero, Nat.cast_zero]
      have h1 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) _) (rpow_nonneg (q n).2.1 _)
      linarith [mul_nonpos_of_nonpos_of_nonneg hε h1]
    simp [hzero]
  · push Not at hε; rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [hq_hi.bound (by positivity : 0 < (c / (3 * ε)) ^ ((2 : ℝ) / 3)),
      eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (q n).2.1, abs_of_pos (rpow_pos_of_pos hn_pos _)] at hn ⊢
    have hpow := rpow_le_rpow (q n).2.1 hn (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      ← rpow_mul hn_pos.le, show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num, rpow_one,
      show (-(2 / 3 : ℝ)) * (3 / 2) = -1 by norm_num] at hpow
    have hrle : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    rw [rpow_one] at hrle
    calc
      (stepAlpha ε q n : ℝ)
        ≤ 3 * ε * (n : ℝ) ^ ((3 : ℝ) / 2) * ((c / (3 * ε)) * (n : ℝ) ^ (-1 : ℝ)) :=
          (stepAlpha_le_three_mul hε.le q n).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = c * ((n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ)) := by field_simp [hε.ne']
      _ = c * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [← rpow_add hn_pos]; congr 2; norm_num
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left hrle hc.le

private lemma exists_isCoupling_finCongr_right {a b₁ b₂ : ℕ} (k : ℕ) (heq : b₁ = b₂)
    {q₀ : unitInterval} (c : ℝ) {γ₀ : Measure (SimpleGraph (Fin a) × SimpleGraph (Fin b₁))}
    (hγ₀ : IsCoupling γ₀ G(Fin a, q₀) G(Fin b₁, q₀))
    (hc : c ≤ γ₀.real {p | maxTriangleMatchingSize p.1 + k ≤ maxTriangleMatchingSize p.2}) :
    ∃ γ : Measure (SimpleGraph (Fin a) × SimpleGraph (Fin b₂)),
      IsCoupling γ G(Fin a, q₀) G(Fin b₂, q₀) ∧
        c ≤ γ.real {p | maxTriangleMatchingSize p.1 + k ≤ maxTriangleMatchingSize p.2} := by
  subst heq; exact ⟨γ₀, hγ₀, hc⟩

/-- **Multi-step Heckel coupling**: if `n⁻¹ log n = o(q n)`, `q n = o(n ^ (-2 / 3))`, and
`0 < ε ≤ 1 / 5`, then eventually there exists a coupling `γ` of `G(Fin n, q n)` and
`G(Fin (nextVertCount ε q n), q n)` under which
`maxTriangleMatchingSize G₁ + stepAlpha ε q n / 3 ≤ maxTriangleMatchingSize G₂` holds with
probability at least `1 / 2`. -/
theorem exists_isCoupling_nextVertCount_binomialRandom {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 5) :
    ∀ᶠ n : ℕ in atTop,
      ∃ γ : Measure (SimpleGraph (Fin n) × SimpleGraph (Fin (nextVertCount ε q n))),
        IsCoupling γ G(Fin n, q n) G(Fin (nextVertCount ε q n), q n) ∧
          (1 / 2 : ℝ) ≤
            γ.real {p | maxTriangleMatchingSize p.1 + stepAlpha ε q n / 3 ≤
              maxTriangleMatchingSize p.2} := by
  have hstep_o := (stepAlpha_isLittleO_natCast ε hq_hi).bound one_pos
  have hq2_small : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * (q n : ℝ) ^ 2 ≤ 1 := by
    filter_upwards [hq_hi.bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1]
      with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    simp only [Real.norm_eq_abs, abs_of_nonneg (q n).2.1,
      abs_of_pos (rpow_pos_of_pos hn_pos _)] at hn
    have hsq : (q n : ℝ) ^ 2 ≤ (1 / 4) * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
      have h1 := pow_le_pow_left₀ (q n).2.1 hn 2
      rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn_pos.le] at h1
      convert h1 using 2 <;> norm_num
    have hmul := (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (n : ℝ))).trans_eq (by
      rw [show (2 : ℝ) * n * (1 / 4 * (n : ℝ) ^ (-(4 / 3 : ℝ))) =
        (1 / 2) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ))) by rw [rpow_one]; ring,
        ← rpow_add hn_pos]
      congr 2; norm_num : _ = (1 / 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)))
    linarith [rpow_le_one_of_one_le_of_nonpos (x := (n : ℝ)) (z := -(1 / 3 : ℝ))
      (by exact_mod_cast hn1) (by norm_num)]
  have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < (q n : ℝ) := by
    filter_upwards [hq_lo.bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 2]
      with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlhs_pos : 0 < (n : ℝ)⁻¹ * Real.log (n : ℝ) :=
      mul_pos (inv_pos.mpr hn_pos) (Real.log_pos (by exact_mod_cast hn2))
    simp only [Real.norm_eq_abs, abs_of_pos hlhs_pos, abs_of_nonneg (q n).2.1] at hn; linarith
  filter_upwards [hstep_o, hq2_small, hq_pos, eventually_ge_atTop 1] with n hstep hq2 hqn_pos hn1
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hstep
  have hstep_nat : stepAlpha ε q n ≤ n := by exact_mod_cast hstep
  let K : ℕ := stepAlpha ε q n / 3
  let δ : ℝ := √6 / ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hind : ∀ k ≤ K,
      ∃ γ : Measure (SimpleGraph (Fin n) × SimpleGraph (Fin (n + 3 * k))),
        IsCoupling γ G(Fin n, q n) G(Fin (n + 3 * k), q n) ∧
          1 - (k : ℝ) * δ ≤
            γ.real {p | maxTriangleMatchingSize p.1 + k ≤ maxTriangleMatchingSize p.2} := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨(G(Fin n, q n)).diagonalCoupling, (G(Fin n, q n)).isCoupling_diagonalCoupling, ?_⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
      have huniv : Set.diagonal (SimpleGraph (Fin n)) ⊆
          {p | maxTriangleMatchingSize p.1 ≤ maxTriangleMatchingSize p.2} :=
        fun p hp ↦ by simp only [Set.mem_ofPred_eq]; rw [Set.mem_diagonal_iff.mp hp]
      have hdiag1 : ((G(Fin n, q n)).diagonalCoupling).real
          (Set.diagonal (SimpleGraph (Fin n))) = 1 := by
        rw [measureReal_def, Measure.diagonalCoupling_apply _ MeasurableSet.of_discrete]; simp
      exact hdiag1 ▸ measureReal_mono huniv (measure_ne_top _ _)
    | succ j ih =>
      obtain ⟨γ_j, hγ_j, hprob_j⟩ := ih (Nat.le_of_succ_le hk)
      let m := n + 3 * j
      have hm_le : m ≤ 2 * n := by have := three_mul_stepAlpha_div_three ε q n; omega
      have hmq2 : (m : ℝ) * (q n : ℝ) ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (sq_nonneg _)).trans hq2
      obtain ⟨γ_step0, hγ_step0, hprob_step0⟩ :=
        exists_isCoupling_add_three_binomialRandom m hqn_pos hmq2
      have hm3_ge : (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 / 6 ≤
          ∫ G, (cliqueNum 3 G : ℝ) ∂G(Fin (m + 3), q n) := by
        rw [integral_card_cliqueFinset_binomialRandom (m + 3) 3 (q n),
          show (3 : ℕ).choose 2 = 3 by decide]
        have hch : n ^ 3 ≤ 6 * (m + 3).choose 3 := by
          have hdesc := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
          have hd3 : (m + 3).descFactorial 3 = (m + 3) * (m + 2) * (m + 1) := by
            simp [Nat.descFactorial_succ]; ring
          rw [show (3 : ℕ).factorial = 6 by decide, hd3] at hdesc
          exact (show n ^ 3 = n * n * n by ring) ▸
            (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)).trans_eq hdesc
        have hch_real : (n : ℝ) ^ 3 / 6 ≤ ((m + 3).choose 3 : ℝ) := by
          have hc : (n : ℝ) ^ 3 ≤ 6 * ((m + 3).choose 3 : ℝ) := by exact_mod_cast hch
          linarith
        exact (show (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 / 6 = ((n : ℝ) ^ 3 / 6) * (q n : ℝ) ^ 3 by ring) ▸
          mul_le_mul_of_nonneg_right hch_real (pow_nonneg (q n).2.1 3)
      have hrpow_le : (∫ G, (cliqueNum 3 G : ℝ) ∂G(Fin (m + 3), q n)) ^ (-(1 / 2 : ℝ)) ≤ δ := by
        refine (rpow_le_rpow_of_nonpos (by positivity) hm3_ge (by norm_num)).trans_eq ?_
        rw [div_rpow (by positivity) (by norm_num), mul_rpow (by positivity) (by positivity),
          ← rpow_natCast (n : ℝ), ← rpow_natCast (q n : ℝ),
          ← rpow_mul hn_pos.le, ← rpow_mul (q n).2.1,
          show ((3 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -((3 : ℝ) / 2) by norm_num,
          rpow_neg hn_pos.le, rpow_neg (q n).2.1, rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
          ← Real.sqrt_eq_rpow]
        dsimp only [δ]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
      obtain ⟨γ_step, hγ_step, hprob_step⟩ := exists_isCoupling_finCongr_right
        (b₁ := m + 3) (b₂ := n + 3 * (j + 1)) 1 (by omega) (1 - δ) hγ_step0 (by linarith)
      obtain ⟨γ_next, hγ_next, hle_next⟩ := exists_isCoupling_trans hγ_j hγ_step
        (R₁ := fun G₁ G₂ ↦ maxTriangleMatchingSize G₁ + j ≤ maxTriangleMatchingSize G₂)
        (R₂ := fun G₂ G₃ ↦ maxTriangleMatchingSize G₂ + 1 ≤ maxTriangleMatchingSize G₃)
        (R₃ := fun G₁ G₃ ↦ maxTriangleMatchingSize G₁ + (j + 1) ≤ maxTriangleMatchingSize G₃)
        (fun _ _ _ h1 h2 ↦ by omega)
      exact ⟨γ_next, hγ_next, by push_cast; linarith⟩
  obtain ⟨γK, hγK, hprobK⟩ := hind K le_rfl
  have hKδ_le : (K : ℝ) * δ ≤ 1 / 2 := by
    have hK_le : (K : ℝ) ≤ ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show K = ⌊ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ by
        dsimp only [K]; rw [stepAlpha_def, Nat.mul_div_cancel_left _ (by decide)]]
      exact Nat.floor_le (by positivity)
    have hden_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) :=
      mul_pos (rpow_pos_of_pos hn_pos _) (rpow_pos_of_pos hqn_pos _)
    have h1 : (K : ℝ) * δ ≤ ε * √6 :=
      (mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq
        (by dsimp only [δ]; field_simp [hden_pos.ne'])
    have hs6 : √6 ≤ (5 : ℝ) / 2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    exact h1.trans ((mul_le_mul hε_hi hs6 (sqrt_nonneg 6) (by norm_num)).trans_eq (by norm_num))
  exact exists_isCoupling_finCongr_right K
    (by rw [nextVertCount_def, three_mul_stepAlpha_div_three]) (1 / 2) hγK (by linarith)

end Papers.arxiv_2405_13914
