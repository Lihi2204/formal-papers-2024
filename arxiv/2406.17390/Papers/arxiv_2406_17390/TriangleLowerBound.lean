module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.Defs
public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.Percolation.CorrelationInequality

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Harris-Inequality Lower Bounds for Triangle Vertex Counts

Proves lower bounds for `(erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = q}` and
`{G | q ≤ triangleVertexCount G}` for arbitrary `p : unitInterval` using only standard Lean
axioms:

1. **Conditional Harris bound** (`erdosRenyiMeasure_exactTrianglesEvent_ge`): splitting edges into
   the edge set `B` of a fixed graph `H₀` and its complement `Bᶜ`, and applying the finite-family
   FKG/Harris survival inequality to the increasing events that non-`H₀` triangles appear.
2. **Pushforward pattern framework** (`erdosRenyiMeasure_triangleVertexCount_eq_ge_of_pattern`):
   summing disjoint exact-triangle events over copies of a pattern graph `P`.
3. **Base cases `q = 0` and `q = 3k`** (`erdosRenyiMeasure_triangleVertexCount_eq_zero_ge`,
   `erdosRenyiMeasure_triangleVertexCount_eq_three_mul_ge`,
   `erdosRenyiMeasure_triangleVertexCount_ge_three_mul_ge`).

The residue cases `q = 3k + 1`, `q = 3k + 2`, and unified bounds for all `3 ≤ q ≤ n` are proved in
`Papers.arxiv_2406_17390.TriangleLowerBoundResidues`.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal NNReal

/-! ### 1. Conditional Harris Lower Bound for Exact Triangle Events -/

section HarrisLowerBound

/-- The set of edges of a 3-element vertex set `t`. -/
private def triangleEdges {V : Type*} [DecidableEq V] (t : Finset V) : Finset (Sym2 V) :=
  t.offDiag.image fun x ↦ s(x.1, x.2)

/-- The edges of a vertex subset `t` that are missing from a simple graph `H₀`. -/
noncomputable def missingTriangleEdges {V : Type*} [DecidableEq V]
    (H₀ : SimpleGraph V) (t : Finset V) : Finset (Sym2 V) := by
  classical
  exact (triangleEdges t).filter (· ∉ H₀.edgeSet)

/-- The finset of 3-element vertex subsets of `V` that are not triangles in `H₀` and are missing
exactly `r` edges from `H₀`. -/
noncomputable def missingTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) (r : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun t : Finset V ↦
    t.card = 3 ∧ ¬H₀.IsNClique 3 t ∧ (missingTriangleEdges H₀ t).card = r

private lemma mem_triangleEdges_iff {V : Type*} [DecidableEq V] {t : Finset V} {e : Sym2 V} :
    e ∈ triangleEdges t ↔ ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ s(u, v) = e := by
  simp only [triangleEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩

/-- Membership characterization for `missingTriangleEdges`. -/
@[simp]
theorem mem_missingTriangleEdges_iff {V : Type*} [DecidableEq V]
    {H₀ : SimpleGraph V} {t : Finset V} {e : Sym2 V} :
    e ∈ missingTriangleEdges H₀ t ↔
      (∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ s(u, v) = e) ∧ e ∉ H₀.edgeSet := by
  classical
  simp [missingTriangleEdges, mem_triangleEdges_iff]

/-- Membership characterization for `missingTriangles`. -/
@[simp]
theorem mem_missingTriangles_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H₀ : SimpleGraph V} {r : ℕ} {t : Finset V} :
    t ∈ missingTriangles H₀ r ↔
      t.card = 3 ∧ ¬H₀.IsNClique 3 t ∧ (missingTriangleEdges H₀ t).card = r := by
  classical
  simp [missingTriangles]

private lemma not_isDiag_of_mem_triangleEdges {V : Type*} [DecidableEq V] {t : Finset V}
    {e : Sym2 V} (he : e ∈ triangleEdges t) : ¬e.IsDiag := by
  rcases mem_triangleEdges_iff.mp he with ⟨u, _, v, _, huv, rfl⟩
  exact Sym2.mk_isDiag_iff.not.mpr huv

private lemma card_triangleEdges_of_card_three {V : Type*} [DecidableEq V] {t : Finset V}
    (ht : t.card = 3) : (triangleEdges t).card = 3 := by
  rw [Finset.card_eq_three] at ht
  rcases ht with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hEq : triangleEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
    ext e
    simp only [mem_triangleEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, v, hv, huv, rfl⟩
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl huv
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact absurd rfl huv
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, Or.inl rfl, b, Or.inr (Or.inl rfl), hab, rfl⟩
      · exact ⟨a, Or.inl rfl, c, Or.inr (Or.inr rfl), hac, rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl), c, Or.inr (Or.inr rfl), hbc, rfl⟩
  rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hab, hac, hbc.symm]
  · simp [hab, hac, hbc, hab.symm]

private lemma card_missingTriangleEdges_pos {V : Type*} [DecidableEq V]
    {H₀ : SimpleGraph V} {t : Finset V} (ht : t.card = 3) (hn : ¬H₀.IsNClique 3 t) :
    0 < (missingTriangleEdges H₀ t).card := by
  classical
  by_contra h0
  push Not at h0
  have hempty : missingTriangleEdges H₀ t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
  apply hn
  refine ⟨?_, ht⟩
  intro u hu v hv huv
  by_contra hnot
  have hmem : s(u, v) ∈ missingTriangleEdges H₀ t :=
    mem_missingTriangleEdges_iff.mpr ⟨⟨u, hu, v, hv, huv, rfl⟩,
      by simpa [SimpleGraph.mem_edgeSet] using hnot⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

private lemma card_missingTriangleEdges_le_three {V : Type*} [DecidableEq V]
    {H₀ : SimpleGraph V} {t : Finset V} (ht : t.card = 3) :
    (missingTriangleEdges H₀ t).card ≤ 3 := by
  classical
  calc
    (missingTriangleEdges H₀ t).card ≤ (triangleEdges t).card := Finset.card_filter_le _ _
    _ = 3 := card_triangleEdges_of_card_three ht

private lemma bernoulliProdMeasure_real_all_true {ι : Type*} [Finite ι] (p : unitInterval)
    (F : Finset ι) :
    (bernoulliProdMeasure (fun _ : ι ↦ p)).real {ω : ι → Bool | ∀ i ∈ F, ω i = true} =
      (p : ℝ) ^ F.card := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hset : {ω : ι → Bool | ∀ i ∈ F, ω i = true} =
      Set.univ.pi fun i : ι ↦ if i ∈ F then ({true} : Set Bool) else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · split_ifs with hi
      · exact Set.mem_singleton_iff.mpr (h i hi)
      · exact Set.mem_univ _
    · have hi' := h i
      split_ifs at hi'
      exact Set.mem_singleton_iff.mp hi'
  have htrue : (bernoulliMeasure true false p {true}).toReal = (p : ℝ) := by
    have h1 := bernoulliProdMeasure_real_eval_true (fun _ : Unit ↦ p) ()
    have h2 : (bernoulliProdMeasure (fun _ : Unit ↦ p)).map (fun ω ↦ ω ()) =
        bernoulliMeasure true false p := map_eval_bernoulliProdMeasure (fun _ : Unit ↦ p) ()
    rw [← h2, Measure.map_apply (measurable_pi_apply ()) (measurableSet_singleton true)]
    rw [← measureReal_def]
    exact h1
  rw [hset, measureReal_def, bernoulliProdMeasure_eq_pi, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : ∀ i : ι,
      (bernoulliMeasure true false p (if i ∈ F then ({true} : Set Bool) else Set.univ)).toReal =
        if i ∈ F then (p : ℝ) else 1 := by
    intro i
    split_ifs with hi
    · exact htrue
    · simp
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma measurableSet_pi_bool_of_finite {ι : Type*} [Finite ι] (s : Set (ι → Bool)) :
    MeasurableSet s := by
  change MeasurableSpace.MeasurableSet' MeasurableSpace.pi s
  rw [measurableSpace_pi_bool_eq_top]
  trivial

/-- Conditional Harris-inequality lower bound for the event that a random graph `G ~ G(n, p)`
contains a fixed base graph `H₀` and contains no triangles other than those already in `H₀`. -/
theorem erdosRenyiMeasure_exactTrianglesEvent_ge (n : ℕ) (p : unitInterval)
    (H₀ : SimpleGraph (Fin n)) (k₁ k₂ k₃ : ℕ)
    (hk₁ : (missingTriangles H₀ 1).card ≤ k₁)
    (hk₂ : (missingTriangles H₀ 2).card ≤ k₂)
    (hk₃ : (missingTriangles H₀ 3).card ≤ k₃) :
    (p : ℝ) ^ edgeCount H₀ * (1 - (p : ℝ)) ^ k₁ * (1 - (p : ℝ) ^ 2) ^ k₂ *
      (1 - (p : ℝ) ^ 3) ^ k₃ ≤
      (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | H₀ ≤ G ∧
          ∀ t : Finset (Fin n), G.IsNClique 3 t → H₀.IsNClique 3 t} := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬e.IsDiag}
  let B : Set ι := {e : ι | e.1 ∈ H₀.edgeSet}
  let eB := splitSetMeasurableEquiv B
  let μ₁ := bernoulliProdMeasure (fun _ : B ↦ p)
  let μ₂ := bernoulliProdMeasure (fun _ : (Bᶜ : Set ι) ↦ p)
  let E : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | H₀ ≤ G ∧
      ∀ t : Finset (Fin n), G.IsNClique 3 t → H₀.IsNClique 3 t}
  let Tmiss : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun t : Finset (Fin n) ↦ t.card = 3 ∧ ¬H₀.IsNClique 3 t
  let Fset : Finset (Fin n) → Finset (Bᶜ : Set ι) := fun t ↦
    Finset.univ.filter fun e : (Bᶜ : Set ι) ↦ e.1.1 ∈ triangleEdges t
  let A : Finset (Fin n) → Set ((Bᶜ : Set ι) → Bool) := fun t ↦
    {ω₂ : (Bᶜ : Set ι) → Bool | ∀ e ∈ Fset t, ω₂ e = true}
  let E₁ : Set (B → Bool) := {ω₁ : B → Bool | ∀ e : B, ω₁ e = true}
  let E₂ : Set ((Bᶜ : Set ι) → Bool) := (⋃ t ∈ Tmiss, A t)ᶜ
  have hFset_card : ∀ t : Finset (Fin n), (Fset t).card = (missingTriangleEdges H₀ t).card := by
    intro t
    refine Finset.card_bij (fun (e : (Bᶜ : Set ι)) _ ↦ e.1.1) ?_ ?_ ?_
    · intro e he
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact mem_missingTriangleEdges_iff.mpr ⟨mem_triangleEdges_iff.mp he, e.2⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext (Subtype.ext h)
    · intro e he
      rcases mem_missingTriangleEdges_iff.mp he with ⟨hte, hnot⟩
      have hte' : e ∈ triangleEdges t := mem_triangleEdges_iff.mpr hte
      have hnd : ¬e.IsDiag := not_isDiag_of_mem_triangleEdges hte'
      refine ⟨⟨⟨e, hnd⟩, hnot⟩, ?_, rfl⟩
      simp [Fset, hte']
  have hcardB : Fintype.card B = edgeCount H₀ := by
    rw [edgeCount_eq_card_edgeFinset H₀, ← Finset.card_univ]
    refine Finset.card_bij (fun (e : B) _ ↦ e.1.1) ?_ ?_ ?_
    · intro e _
      exact SimpleGraph.mem_edgeFinset.mpr e.2
    · intro e₁ _ e₂ _ h
      exact Subtype.ext (Subtype.ext h)
    · intro e he
      have he' : e ∈ H₀.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      exact ⟨⟨⟨e, SimpleGraph.not_isDiag_of_mem_edgeSet _ he'⟩, he'⟩, Finset.mem_univ _, rfl⟩
  have hpre : eB.symm ⁻¹' ((edgeBoolEquiv (Fin n)) ⁻¹' E) = E₁ ×ˢ E₂ := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, Set.mem_prod, E, E₁, E₂, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_iUnion, not_exists]
    let ω : ι → Bool := eB.symm (ω₁, ω₂)
    let G : SimpleGraph (Fin n) := edgeBoolEquiv (Fin n) ω
    have hH0_iff : H₀ ≤ G ↔ ∀ e : B, ω₁ e = true := by
      constructor
      · intro hle e
        have hmem : e.1.1 ∈ G.edgeSet := SimpleGraph.edgeSet_mono hle e.2
        have hω : ω e.1 = true := (edgeBoolEquiv_mem_edgeSet (Fin n) ω e.1).mp hmem
        simpa [ω, eB, splitSetMeasurableEquiv_symm_apply_of_mem B (ω₁, ω₂) e.2] using hω
      · intro hω₁ u v huv
        have hnd : ¬(s(u, v) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr (H₀.ne_of_adj huv)
        have hmemB : (⟨s(u, v), hnd⟩ : ι) ∈ B := by
          change s(u, v) ∈ H₀.edgeSet
          rwa [SimpleGraph.mem_edgeSet]
        have hω : ω ⟨s(u, v), hnd⟩ = true := by
          simpa [ω, eB, splitSetMeasurableEquiv_symm_apply_of_mem B (ω₁, ω₂) hmemB] using
            hω₁ ⟨⟨s(u, v), hnd⟩, hmemB⟩
        have hedge : s(u, v) ∈ G.edgeSet :=
          (edgeBoolEquiv_mem_edgeSet (Fin n) ω ⟨s(u, v), hnd⟩).mpr hω
        rwa [SimpleGraph.mem_edgeSet] at hedge
    constructor
    · rintro ⟨hle, htri⟩
      have hω₁ : ∀ e : B, ω₁ e = true := hH0_iff.mp hle
      refine ⟨hω₁, fun t ht hAt ↦ ?_⟩
      simp only [Tmiss, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      apply ht.2
      apply htri t
      refine ⟨?_, ht.1⟩
      intro u hu v hv huv
      have hnd : ¬(s(u, v) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
      have hω : ω ⟨s(u, v), hnd⟩ = true := by
        by_cases hmemB : (⟨s(u, v), hnd⟩ : ι) ∈ B
        · simpa [ω, eB, splitSetMeasurableEquiv_symm_apply_of_mem B (ω₁, ω₂) hmemB] using
            hω₁ ⟨⟨s(u, v), hnd⟩, hmemB⟩
        · have hte : s(u, v) ∈ triangleEdges t :=
            mem_triangleEdges_iff.mpr ⟨u, hu, v, hv, huv, rfl⟩
          have hmemF : (⟨⟨s(u, v), hnd⟩, hmemB⟩ : (Bᶜ : Set ι)) ∈ Fset t := by
            simp [Fset, hte]
          simpa [ω, eB, splitSetMeasurableEquiv_symm_apply_of_notMem B (ω₁, ω₂) hmemB] using
            hAt ⟨⟨s(u, v), hnd⟩, hmemB⟩ hmemF
      have hedge : s(u, v) ∈ G.edgeSet :=
        (edgeBoolEquiv_mem_edgeSet (Fin n) ω ⟨s(u, v), hnd⟩).mpr hω
      rwa [SimpleGraph.mem_edgeSet] at hedge
    · rintro ⟨hω₁, hnotA⟩
      refine ⟨hH0_iff.mpr hω₁, fun t hGt ↦ ?_⟩
      by_contra hnotH
      have ht : t ∈ Tmiss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGt.card_eq, hnotH⟩
      apply hnotA t ht
      intro e he
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases mem_triangleEdges_iff.mp he with ⟨u, hu, v, hv, huv, huv_eq⟩
      have hadj : G.Adj u v := hGt.1 hu hv huv
      have hedge : e.1.1 ∈ G.edgeSet := by
        rw [← huv_eq, SimpleGraph.mem_edgeSet]
        exact hadj
      have hω : ω e.1 = true := (edgeBoolEquiv_mem_edgeSet (Fin n) ω e.1).mp hedge
      simpa [ω, eB, splitSetMeasurableEquiv_symm_apply_of_notMem B (ω₁, ω₂) e.2] using hω
  have hsplit : (erdosRenyiMeasure (Fin n) p).real E = μ₁.real E₁ * μ₂.real E₂ := by
    rw [erdosRenyiMeasure_real_apply, bernoulliHomMeasure_def]
    have hmp := measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ p) B
    have hEq : bernoulliProdMeasure (fun _ : ι ↦ p) ((edgeBoolEquiv (Fin n)) ⁻¹' E) =
        (μ₁.prod μ₂) (E₁ ×ˢ E₂) := by
      have hm : MeasurableSet (eB.symm ⁻¹' ((edgeBoolEquiv (Fin n)) ⁻¹' E)) :=
        (measurableSet_pi_bool_of_finite _).preimage eB.symm.measurable
      rw [← hpre, ← hmp.map_eq, Measure.map_apply eB.measurable hm]
      congr 1
      ext ω
      simp only [Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
    rw [measureReal_def, hEq, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hμ₁ : μ₁.real E₁ = (p : ℝ) ^ edgeCount H₀ := by
    have hE₁ : E₁ = {ω₁ : B → Bool | ∀ e ∈ (Finset.univ : Finset B), ω₁ e = true} := by
      ext ω₁; simp [E₁]
    rw [hE₁, bernoulliProdMeasure_real_all_true, Finset.card_univ, hcardB]
  have hA_upper : ∀ t ∈ Tmiss, IsUpperSet (A t) := by
    intro t _ ω₂ ω₂' hle hω₂ e he
    have h1 := hle e
    rw [hω₂ e he] at h1
    exact Bool.eq_true_of_true_le h1
  have hA_meas : ∀ t ∈ Tmiss, MeasurableSet (A t) := fun t _ ↦ measurableSet_pi_bool_of_finite (A t)
  have hμ₂_ge : ∏ t ∈ Tmiss, (1 - μ₂.real (A t)) ≤ μ₂.real E₂ := by
    have hmeasU : MeasurableSet (⋃ t ∈ Tmiss, A t) := Tmiss.measurableSet_biUnion hA_meas
    rw [show μ₂.real E₂ = 1 - μ₂.real (⋃ t ∈ Tmiss, A t) from
      probReal_compl_eq_one_sub hmeasU]
    exact prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet
      (fun _ : (Bᶜ : Set ι) ↦ p) Tmiss hA_upper hA_meas
  have hA_prob : ∀ t ∈ Tmiss, μ₂.real (A t) = (p : ℝ) ^ (missingTriangleEdges H₀ t).card := by
    intro t _
    rw [bernoulliProdMeasure_real_all_true, hFset_card]
  have hprod_eq : ∏ t ∈ Tmiss, (1 - μ₂.real (A t)) =
      ∏ t ∈ Tmiss, (1 - (p : ℝ) ^ (missingTriangleEdges H₀ t).card) :=
    Finset.prod_congr rfl fun t ht ↦ by rw [hA_prob t ht]
  let T₁ := Tmiss.filter fun t ↦ (missingTriangleEdges H₀ t).card = 1
  let T₂ := Tmiss.filter fun t ↦ (missingTriangleEdges H₀ t).card = 2
  let T₃ := Tmiss.filter fun t ↦ (missingTriangleEdges H₀ t).card = 3
  have hpart : Tmiss = T₁ ∪ (T₂ ∪ T₃) := by
    ext t
    simp only [T₁, T₂, T₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      have hpos := card_missingTriangleEdges_pos
        (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      have hle3 := card_missingTriangleEdges_le_three (H₀ := H₀) (Finset.mem_filter.mp ht).2.1
      have h123 : (missingTriangleEdges H₀ t).card = 1 ∨
          (missingTriangleEdges H₀ t).card = 2 ∨ (missingTriangleEdges H₀ t).card = 3 := by omega
      rcases h123 with h | h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (Or.inl ⟨ht, h⟩)
      · exact Or.inr (Or.inr ⟨ht, h⟩)
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hd23 : Disjoint T₂ T₃ := Finset.disjoint_left.mpr fun t h2 h3 ↦ by
    have := (Finset.mem_filter.mp h2).2
    have := (Finset.mem_filter.mp h3).2
    omega
  have hd123 : Disjoint T₁ (T₂ ∪ T₃) := Finset.disjoint_left.mpr fun t h1 h23 ↦ by
    have := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · have := (Finset.mem_filter.mp h2).2; omega
    · have := (Finset.mem_filter.mp h3).2; omega
  have hT₁_le : T₁.card ≤ k₁ := by
    have hEq : T₁ = missingTriangles H₀ 1 := by
      ext t; simp [T₁, Tmiss, and_assoc]
    rwa [hEq]
  have hT₂_le : T₂.card ≤ k₂ := by
    have hEq : T₂ = missingTriangles H₀ 2 := by
      ext t; simp [T₂, Tmiss, and_assoc]
    rwa [hEq]
  have hT₃_le : T₃.card ≤ k₃ := by
    have hEq : T₃ = missingTriangles H₀ 3 := by
      ext t; simp [T₃, Tmiss, and_assoc]
    rwa [hEq]
  have h01 : ∀ r : ℕ, 0 ≤ 1 - (p : ℝ) ^ r ∧ 1 - (p : ℝ) ^ r ≤ 1 := fun r ↦
    ⟨sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2),
      sub_le_self 1 (pow_nonneg p.2.1 r)⟩
  have hprod_split : ∏ t ∈ Tmiss, (1 - (p : ℝ) ^ (missingTriangleEdges H₀ t).card) =
      (1 - (p : ℝ)) ^ T₁.card * (1 - (p : ℝ) ^ 2) ^ T₂.card * (1 - (p : ℝ) ^ 3) ^ T₃.card := by
    rw [hpart, Finset.prod_union hd123, Finset.prod_union hd23]
    have h1 : ∏ t ∈ T₁, (1 - (p : ℝ) ^ (missingTriangleEdges H₀ t).card) =
        (1 - (p : ℝ)) ^ T₁.card := by
      rw [Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2, pow_one],
        Finset.prod_const]
    have h2 : ∏ t ∈ T₂, (1 - (p : ℝ) ^ (missingTriangleEdges H₀ t).card) =
        (1 - (p : ℝ) ^ 2) ^ T₂.card := by
      rw [Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
        Finset.prod_const]
    have h3 : ∏ t ∈ T₃, (1 - (p : ℝ) ^ (missingTriangleEdges H₀ t).card) =
        (1 - (p : ℝ) ^ 3) ^ T₃.card := by
      rw [Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
        Finset.prod_const]
    rw [h1, h2, h3, mul_assoc]
  have hbound_prod :
      (1 - (p : ℝ)) ^ k₁ * (1 - (p : ℝ) ^ 2) ^ k₂ * (1 - (p : ℝ) ^ 3) ^ k₃ ≤ μ₂.real E₂ := by
    have hp1 : (1 - (p : ℝ)) ^ k₁ ≤ (1 - (p : ℝ)) ^ T₁.card :=
      pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1) hT₁_le
    have hp2 : (1 - (p : ℝ) ^ 2) ^ k₂ ≤ (1 - (p : ℝ) ^ 2) ^ T₂.card :=
      pow_le_pow_of_le_one (h01 2).1 (h01 2).2 hT₂_le
    have hp3 : (1 - (p : ℝ) ^ 3) ^ k₃ ≤ (1 - (p : ℝ) ^ 3) ^ T₃.card :=
      pow_le_pow_of_le_one (h01 3).1 (h01 3).2 hT₃_le
    calc
      (1 - (p : ℝ)) ^ k₁ * (1 - (p : ℝ) ^ 2) ^ k₂ * (1 - (p : ℝ) ^ 3) ^ k₃
        ≤ (1 - (p : ℝ)) ^ T₁.card * (1 - (p : ℝ) ^ 2) ^ T₂.card * (1 - (p : ℝ) ^ 3) ^ T₃.card :=
          mul_le_mul
            (mul_le_mul hp1 hp2 (pow_nonneg (h01 2).1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
            hp3 (pow_nonneg (h01 3).1 _)
            (mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) (pow_nonneg (h01 2).1 _))
      _ = ∏ t ∈ Tmiss, (1 - μ₂.real (A t)) := by rw [hprod_eq, hprod_split]
      _ ≤ μ₂.real E₂ := hμ₂_ge
  rw [hsplit, hμ₁]
  calc
    (p : ℝ) ^ edgeCount H₀ * (1 - (p : ℝ)) ^ k₁ * (1 - (p : ℝ) ^ 2) ^ k₂ *
        (1 - (p : ℝ) ^ 3) ^ k₃
      = (p : ℝ) ^ edgeCount H₀ *
          ((1 - (p : ℝ)) ^ k₁ * (1 - (p : ℝ) ^ 2) ^ k₂ * (1 - (p : ℝ) ^ 3) ^ k₃) := by ring
    _ ≤ (p : ℝ) ^ edgeCount H₀ * μ₂.real E₂ :=
        mul_le_mul_of_nonneg_left hbound_prod (pow_nonneg p.2.1 _)

private lemma card_missingThree_le_choose_three (n : ℕ) (H₀ : SimpleGraph (Fin n)) :
    (missingTriangles H₀ 3).card ≤ n.choose 3 := by
  have hsub : missingTriangles H₀ 3 ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)) := by
    intro t ht
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (mem_missingTriangles_iff.mp ht).1⟩
  calc
    _ ≤ (Finset.powersetCard 3 (Finset.univ : Finset (Fin n))).card := Finset.card_le_card hsub
    _ = n.choose 3 := by simp

private lemma card_missingTwo_le_mul_edgeCount (n : ℕ) (H₀ : SimpleGraph (Fin n)) :
    (missingTriangles H₀ 2).card ≤ n * edgeCount H₀ := by
  classical
  let f : Sym2 (Fin n) × Fin n → Finset (Fin n) := fun ev ↦ insert ev.2 ev.1.toFinset
  have hsub : missingTriangles H₀ 2 ⊆
      (H₀.edgeFinset ×ˢ (Finset.univ : Finset (Fin n))).image f := by
    intro t ht
    rcases mem_missingTriangles_iff.mp ht with ⟨ht3, _, hmiss2⟩
    have hcard_in : ((triangleEdges t).filter (· ∈ H₀.edgeSet)).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := triangleEdges t)
        (p := fun e ↦ e ∈ H₀.edgeSet)
      rw [card_triangleEdges_of_card_three ht3] at hsum
      have hmiss : ((triangleEdges t).filter (· ∉ H₀.edgeSet)).card = 2 := by
        simpa [missingTriangleEdges] using hmiss2
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < ((triangleEdges t).filter
      (· ∈ H₀.edgeSet)).card)
    rw [Finset.mem_filter] at he
    rcases mem_triangleEdges_iff.mp he.1 with ⟨a, ha, b, hb, hab, rfl⟩
    have hne : (t \ {a, b}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub2 : t ⊆ {a, b} := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle2 : t.card ≤ 2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
      omega
    obtain ⟨c, hc⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have ht_eq : t = insert c (s(a, b) : Sym2 (Fin n)).toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hsub3 : ({a, b, c} : Finset (Fin n)) ⊆ t := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc.1
        have h4 : (insert x {a, b, c} : Finset (Fin n)) ⊆ t := Finset.insert_subset hx hsub3
        have hxnot : x ∉ ({a, b, c} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl) <;> apply hnot <;> simp
        have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hc.2.2]
          · simp [hab, Ne.symm hc.2.1]
        have hle4 := Finset.card_le_card h4
        rw [Finset.card_insert_of_notMem hxnot, hcard3, ht3] at hle4
        omega
      · rw [ht3]
        have hcard_ab : (s(a, b) : Sym2 (Fin n)).toFinset.card = 2 := by
          rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
        rw [Finset.card_insert_of_notMem]
        · omega
        · simp [Sym2.mem_toFinset, hc.2.1, hc.2.2]
    refine Finset.mem_image.mpr ⟨(s(a, b), c), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.2, Finset.mem_univ c⟩
    · exact ht_eq.symm
  calc
    (missingTriangles H₀ 2).card
      ≤ ((H₀.edgeFinset ×ˢ (Finset.univ : Finset (Fin n))).image f).card :=
        Finset.card_le_card hsub
    _ ≤ (H₀.edgeFinset ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
    _ = edgeCount H₀ * n := by
      rw [Finset.card_product, edgeCount_eq_card_edgeFinset, Finset.card_univ, Fintype.card_fin]
    _ = n * edgeCount H₀ := mul_comm _ _

/-- Base case `q = 0`: lower bound for the triangle-free probability in `G(n, p)`. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_zero_ge (n : ℕ) (p : unitInterval) :
    (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
      (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | triangleVertexCount G = 0} := by
  classical
  have hk₁ : (missingTriangles (⊥ : SimpleGraph (Fin n)) 1).card ≤ 0 := by
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_))
    intro t ht
    rcases mem_missingTriangles_iff.mp ht with ⟨ht3, _, hmiss⟩
    have hfilt : missingTriangleEdges (⊥ : SimpleGraph (Fin n)) t = triangleEdges t := by
      ext e
      simp [mem_triangleEdges_iff]
    rw [hfilt, card_triangleEdges_of_card_three ht3] at hmiss
    omega
  have hk₂ : (missingTriangles (⊥ : SimpleGraph (Fin n)) 2).card ≤ 0 := by
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_))
    intro t ht
    rcases mem_missingTriangles_iff.mp ht with ⟨ht3, _, hmiss⟩
    have hfilt : missingTriangleEdges (⊥ : SimpleGraph (Fin n)) t = triangleEdges t := by
      ext e
      simp [mem_triangleEdges_iff]
    rw [hfilt, card_triangleEdges_of_card_three ht3] at hmiss
    omega
  have hk₃ : (missingTriangles (⊥ : SimpleGraph (Fin n)) 3).card ≤ n.choose 3 :=
    card_missingThree_le_choose_three n ⊥
  have hHarris := erdosRenyiMeasure_exactTrianglesEvent_ge n p ⊥ 0 0 (n.choose 3) hk₁ hk₂ hk₃
  have hbot_edge : edgeCount (⊥ : SimpleGraph (Fin n)) = 0 := by
    rw [edgeCount_eq_card_edgeFinset]
    simp
  rw [hbot_edge] at hHarris
  simp only [pow_zero, one_mul, mul_one] at hHarris
  refine hHarris.trans (measureReal_mono ?_)
  intro G hG
  simp only [Set.mem_ofPred_eq] at hG ⊢
  rw [triangleVertexCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_triangleVertices_iff, inTriangle_iff_exists_isNClique] at hv
  rcases hv with ⟨t, hGt, _⟩
  have hbt := hG.2 t hGt
  rcases Finset.card_eq_three.mp hbt.2 with ⟨a, b, c, hab, _, _, hteq⟩
  have ha : a ∈ t := by simp [hteq]
  have hb : b ∈ t := by simp [hteq]
  exact hbt.1 ha hb hab

end HarrisLowerBound

/-! ### 2. Pushforward Pattern Framework -/

section PatternPushforward

/-- Pushforward of a pattern graph `P` on `Fin q` along an embedding `f : Fin q ↪ Fin n`. -/
private def pushGraph {n q : ℕ} (P : SimpleGraph (Fin q)) (f : Fin q ↪ Fin n) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ i j : Fin q, f i = u ∧ f j = v ∧ P.Adj i j
  symm := ⟨by
    rintro u v ⟨i, j, rfl, rfl, hij⟩
    exact ⟨j, i, rfl, rfl, hij.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨i, j, h1, h2, hij⟩
    have : i = j := f.injective (h1.trans h2.symm)
    subst this
    exact P.loopless.irrefl i hij⟩

private lemma pushGraph_adj_iff {n q : ℕ} (P : SimpleGraph (Fin q)) (f : Fin q ↪ Fin n)
    (i j : Fin q) : (pushGraph P f).Adj (f i) (f j) ↔ P.Adj i j := by
  constructor
  · rintro ⟨i', j', hi, hj, hij⟩
    rw [← f.injective hi, ← f.injective hj]
    exact hij
  · intro hij
    exact ⟨i, j, rfl, rfl, hij⟩

private lemma edgeCount_pushGraph {n q : ℕ} (P : SimpleGraph (Fin q)) (f : Fin q ↪ Fin n) :
    edgeCount (pushGraph P f) = edgeCount P := by
  classical
  rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he ⊢
      exact (pushGraph_adj_iff P f i j).mpr he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective f.injective h
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨i, j, rfl, rfl, hij⟩
      exact ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hij, rfl⟩

private lemma triangleVertexCount_pushGraph_of_all {n q : ℕ} (P : SimpleGraph (Fin q))
    (f : Fin q ↪ Fin n) (h_vtx : ∀ i : Fin q, inTriangle P i) :
    triangleVertexCount (pushGraph P f) = q := by
  rw [triangleVertexCount_def]
  have hEq : triangleVertices (pushGraph P f) = Finset.univ.map f := by
    ext u
    simp only [mem_triangleVertices_iff, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, ⟨i, j, hi, _, _⟩, _, _⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      rcases h_vtx i with ⟨j, k, hij, hik, hjk⟩
      exact ⟨f j, f k, (pushGraph_adj_iff P f i j).mpr hij,
        (pushGraph_adj_iff P f i k).mpr hik, (pushGraph_adj_iff P f j k).mpr hjk⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma everyEdgeInTriangle_pushGraph {n q : ℕ} (P : SimpleGraph (Fin q))
    (f : Fin q ↪ Fin n)
    (h_edge : ∀ u v : Fin q, P.Adj u v → ∃ w : Fin q, P.Adj u w ∧ P.Adj v w) :
    ∀ u v : Fin n, (pushGraph P f).Adj u v →
      ∃ w : Fin n, (pushGraph P f).Adj u w ∧ (pushGraph P f).Adj v w := by
  rintro u v ⟨i, j, rfl, rfl, hij⟩
  obtain ⟨w, hiw, hjw⟩ := h_edge i j hij
  exact ⟨f w, (pushGraph_adj_iff P f i w).mpr hiw, (pushGraph_adj_iff P f j w).mpr hjw⟩

private lemma card_missingOne_pushGraph {n q : ℕ} (P : SimpleGraph (Fin q)) (f : Fin q ↪ Fin n) :
    (missingTriangles (pushGraph P f) 1).card = (missingTriangles P 1).card := by
  classical
  symm
  refine Finset.card_bij (fun s _ ↦ s.map f) ?_ ?_ ?_
  · intro s hs
    rcases mem_missingTriangles_iff.mp hs with ⟨hs3, hnotcl, hmiss1⟩
    rw [mem_missingTriangles_iff]
    refine ⟨by rw [Finset.card_map, hs3], ?_, ?_⟩
    · intro hcl
      apply hnotcl
      refine ⟨fun i hi j hj hij ↦ ?_, hs3⟩
      have hadj := hcl.1 (Finset.mem_map_of_mem f hi) (Finset.mem_map_of_mem f hj)
        (f.injective.ne hij)
      exact (pushGraph_adj_iff P f i j).mp hadj
    · rw [← hmiss1]
      symm
      refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
      · intro e he
        rcases mem_missingTriangleEdges_iff.mp he with ⟨⟨i, hi, j, hj, hij, rfl⟩, hnot⟩
        refine mem_missingTriangleEdges_iff.mpr
          ⟨⟨f i, Finset.mem_map_of_mem f hi, f j, Finset.mem_map_of_mem f hj,
            f.injective.ne hij, rfl⟩, ?_⟩
        simpa [Sym2.map_mk, SimpleGraph.mem_edgeSet, pushGraph_adj_iff] using hnot
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective f.injective h
      · intro e he
        rcases mem_missingTriangleEdges_iff.mp he with ⟨⟨u, hu, v, hv, huv, rfl⟩, hnot⟩
        rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
        refine ⟨s(i, j), mem_missingTriangleEdges_iff.mpr
          ⟨⟨i, hi, j, hj, fun h ↦ huv (congrArg f h), rfl⟩, ?_⟩, rfl⟩
        simpa [SimpleGraph.mem_edgeSet, pushGraph_adj_iff] using hnot
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective f h
  · intro t ht
    rcases mem_missingTriangles_iff.mp ht with ⟨ht3, hnotcl, hmiss1⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have hcard_in : ((triangleEdges ({a, b, c} : Finset (Fin n))).filter
        (· ∈ (pushGraph P f).edgeSet)).card = 2 := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := triangleEdges ({a, b, c} : Finset (Fin n)))
        (p := fun e ↦ e ∈ (pushGraph P f).edgeSet)
      rw [card_triangleEdges_of_card_three ht3] at hsum
      have h1 : ((triangleEdges ({a, b, c} : Finset (Fin n))).filter
          (· ∉ (pushGraph P f).edgeSet)).card = 1 := by
        simpa [missingTriangleEdges] using hmiss1
      omega
    have hmem_range : ∀ x ∈ ({a, b, c} : Finset (Fin n)), x ∈ Set.range f := by
      have htwo : ((pushGraph P f).Adj a b ∧ (pushGraph P f).Adj a c) ∨
          ((pushGraph P f).Adj a b ∧ (pushGraph P f).Adj b c) ∨
          ((pushGraph P f).Adj a c ∧ (pushGraph P f).Adj b c) := by
        by_contra hnot
        have hsub1 : (triangleEdges ({a, b, c} : Finset (Fin n))).filter
            (· ∈ (pushGraph P f).edgeSet) ⊆ {s(a, b), s(a, c), s(b, c)} := by
          intro e he
          rcases mem_triangleEdges_iff.mp (Finset.mem_filter.mp he).1 with
            ⟨u, hu, v, hv, huv, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
          · exact absurd rfl huv
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact absurd rfl huv
        by_cases h1 : (pushGraph P f).Adj a b <;>
          by_cases h2 : (pushGraph P f).Adj a c <;>
          by_cases h3 : (pushGraph P f).Adj b c
        · exact hnot (Or.inl ⟨h1, h2⟩)
        · exact hnot (Or.inl ⟨h1, h2⟩)
        · exact hnot (Or.inr (Or.inl ⟨h1, h3⟩))
        · have hle : ((triangleEdges ({a, b, c} : Finset (Fin n))).filter
              (· ∈ (pushGraph P f).edgeSet)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {s(a, b)}) ?_).trans (by simp)
            intro e he
            have he3 := hsub1 he
            have heG : e ∈ (pushGraph P f).edgeSet := (Finset.mem_filter.mp he).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at he3 ⊢
            rcases he3 with rfl | rfl | rfl
            · rfl
            · exact absurd heG h2
            · exact absurd heG h3
          omega
        · exact hnot (Or.inr (Or.inr ⟨h2, h3⟩))
        · have hle : ((triangleEdges ({a, b, c} : Finset (Fin n))).filter
              (· ∈ (pushGraph P f).edgeSet)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {s(a, c)}) ?_).trans (by simp)
            intro e he
            have he3 := hsub1 he
            have heG : e ∈ (pushGraph P f).edgeSet := (Finset.mem_filter.mp he).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at he3 ⊢
            rcases he3 with rfl | rfl | rfl
            · exact absurd heG h1
            · rfl
            · exact absurd heG h3
          omega
        · have hle : ((triangleEdges ({a, b, c} : Finset (Fin n))).filter
              (· ∈ (pushGraph P f).edgeSet)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {s(b, c)}) ?_).trans (by simp)
            intro e he
            have he3 := hsub1 he
            have heG : e ∈ (pushGraph P f).edgeSet := (Finset.mem_filter.mp he).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at he3 ⊢
            rcases he3 with rfl | rfl | rfl
            · exact absurd heG h1
            · exact absurd heG h2
            · rfl
          omega
        · have hle : ((triangleEdges ({a, b, c} : Finset (Fin n))).filter
              (· ∈ (pushGraph P f).edgeSet)).card ≤ 0 := by
            refine (Finset.card_le_card (t := ∅) ?_).trans (by simp)
            intro e he
            have he3 := hsub1 he
            have heG : e ∈ (pushGraph P f).edgeSet := (Finset.mem_filter.mp he).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at he3
            rcases he3 with rfl | rfl | rfl
            · exact absurd heG h1
            · exact absurd heG h2
            · exact absurd heG h3
          omega
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases htwo with ⟨⟨i, j, hi, hj, _⟩, ⟨i', k, hi', hk, _⟩⟩ |
          ⟨⟨i, j, hi, hj, _⟩, ⟨j', k, hj', hk, _⟩⟩ |
          ⟨⟨i, k, hi, hk, _⟩, ⟨j, k', hj, hk', _⟩⟩
      · rcases hx with rfl | rfl | rfl
        · exact ⟨i, hi⟩
        · exact ⟨j, hj⟩
        · exact ⟨k, hk⟩
      · rcases hx with rfl | rfl | rfl
        · exact ⟨i, hi⟩
        · exact ⟨j, hj⟩
        · exact ⟨k, hk⟩
      · rcases hx with rfl | rfl | rfl
        · exact ⟨i, hi⟩
        · exact ⟨j, hj⟩
        · exact ⟨k, hk⟩
    obtain ⟨ia, hia⟩ := hmem_range a (by simp)
    obtain ⟨ib, hib⟩ := hmem_range b (by simp)
    obtain ⟨ic, hic⟩ := hmem_range c (by simp)
    let s : Finset (Fin q) := {ia, ib, ic}
    have hsmap : s.map f = {a, b, c} := by
      ext x
      simp [s, hia, hib, hic]
    have hscard : s.card = 3 := by
      rw [← Finset.card_map f, hsmap, ht3]
    refine ⟨s, mem_missingTriangles_iff.mpr ⟨hscard, ?_, ?_⟩, hsmap⟩
    · intro hcl
      apply hnotcl
      rw [← hsmap]
      refine ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_map, hscard]⟩
      rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
      exact (pushGraph_adj_iff P f i j).mpr (hcl.1 hi hj fun h ↦ huv (congrArg f h))
    · rw [← hmiss1, ← hsmap]
      refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
      · intro e he
        rcases mem_missingTriangleEdges_iff.mp he with ⟨⟨i, hi, j, hj, hij, rfl⟩, hnot⟩
        refine mem_missingTriangleEdges_iff.mpr
          ⟨⟨f i, Finset.mem_map_of_mem f hi, f j, Finset.mem_map_of_mem f hj,
            f.injective.ne hij, rfl⟩, ?_⟩
        simpa [Sym2.map_mk, SimpleGraph.mem_edgeSet, pushGraph_adj_iff] using hnot
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective f.injective h
      · intro e he
        rcases mem_missingTriangleEdges_iff.mp he with ⟨⟨u, hu, v, hv, huv, rfl⟩, hnot⟩
        rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
        refine ⟨s(i, j), mem_missingTriangleEdges_iff.mpr
          ⟨⟨i, hi, j, hj, fun h ↦ huv (congrArg f h), rfl⟩, ?_⟩, rfl⟩
        simpa [SimpleGraph.mem_edgeSet, pushGraph_adj_iff] using hnot

private lemma isoOfPushGraphEq {n q : ℕ} (P : SimpleGraph (Fin q))
    (h_noiso : ∀ i : Fin q, ∃ j : Fin q, P.Adj i j)
    {f g : Fin q ↪ Fin n} (hfg : pushGraph P g = pushGraph P f) :
    ∃ σ : P ≃g P, ∀ i : Fin q, f (σ i) = g i := by
  have hmem : ∀ i : Fin q, ∃ j : Fin q, f j = g i := by
    intro i
    obtain ⟨k, hik⟩ := h_noiso i
    have hadj : (pushGraph P f).Adj (g i) (g k) := by
      rw [← hfg]
      exact (pushGraph_adj_iff P g i k).mpr hik
    rcases hadj with ⟨j, _, hj, _, _⟩
    exact ⟨j, hj⟩
  choose σ hσ using hmem
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ h
    exact g.injective (by rw [← hσ i₁, ← hσ i₂, h])
  let e : Fin q ≃ Fin q := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨⟨e, ?_⟩, hσ⟩
  intro i j
  change P.Adj (σ i) (σ j) ↔ P.Adj i j
  rw [← pushGraph_adj_iff P f (σ i) (σ j), hσ i, hσ j, ← hfg, pushGraph_adj_iff P g i j]

private lemma card_image_pushGraph_mul_ge {n q D : ℕ} [DecidableEq (SimpleGraph (Fin n))]
    (P : SimpleGraph (Fin q))
    (h_noiso : ∀ i : Fin q, ∃ j : Fin q, P.Adj i j)
    {α : Type*} [Fintype α] (enc : (P ≃g P) → α) (henc : Function.Injective enc)
    (hα : Fintype.card α ≤ D) :
    n.descFactorial q ≤ (Finset.univ.image (pushGraph P : (Fin q ↪ Fin n) → _)).card * D := by
  classical
  let ℱ := Finset.univ.image (pushGraph P : (Fin q ↪ Fin n) → _)
  have htot : (Finset.univ : Finset (Fin q ↪ Fin n)).card = n.descFactorial q := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [← htot]
  have hfib : ∀ H₀ ∈ ℱ,
      ((Finset.univ : Finset (Fin q ↪ Fin n)).filter fun g ↦ pushGraph P g = H₀).card ≤ D := by
    intro H₀ hH₀
    rcases Finset.mem_image.mp hH₀ with ⟨f, _, rfl⟩
    let S := (Finset.univ : Finset (Fin q ↪ Fin n)).filter fun g ↦ pushGraph P g = pushGraph P f
    have hmap : ∀ g ∈ S, ∃ σ : P ≃g P, ∀ i : Fin q, f (σ i) = g i := fun g hg ↦
      isoOfPushGraphEq P h_noiso (Finset.mem_filter.mp hg).2
    let φ : (Fin q ↪ Fin n) → α := fun g ↦
      if h : g ∈ S then enc (Classical.choose (hmap g h)) else
        enc SimpleGraph.Iso.refl
    have hφ_inj : Set.InjOn φ S := by
      intro g₁ hg₁ g₂ hg₂ hEq
      have hg₁' : g₁ ∈ S := Finset.mem_coe.mp hg₁
      have hg₂' : g₂ ∈ S := Finset.mem_coe.mp hg₂
      simp only [φ, dite_eq_left hg₁', dite_eq_left hg₂'] at hEq
      have hiso := henc hEq
      ext i
      have h1 := Classical.choose_spec (hmap g₁ hg₁') i
      have h2 := Classical.choose_spec (hmap g₂ hg₂') i
      rw [← h1, ← h2, hiso]
    calc
      S.card ≤ (Finset.univ : Finset α).card :=
        Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hφ_inj
      _ = Fintype.card α := Finset.card_univ
      _ ≤ D := hα
  calc
    (Finset.univ : Finset (Fin q ↪ Fin n)).card
      = ∑ H₀ ∈ ℱ, ((Finset.univ : Finset (Fin q ↪ Fin n)).filter
          fun g ↦ pushGraph P g = H₀).card :=
        Finset.card_eq_sum_card_fiberwise fun g _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ g)
    _ ≤ ∑ _H₀ ∈ ℱ, D := Finset.sum_le_sum hfib
    _ = ℱ.card * D := by simp

/-- Master lower bound from any pattern graph `P` on `Fin q` whose every edge and vertex lies in a
triangle, with automorphism group encoded injectively into a finite type of size `≤ D`. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_ge_of_pattern {n q D k₁ : ℕ}
    (P : SimpleGraph (Fin q)) (p : unitInterval) (hD : 0 < D)
    (h_edge : ∀ u v : Fin q, P.Adj u v → ∃ w : Fin q, P.Adj u w ∧ P.Adj v w)
    (h_vtx : ∀ u : Fin q, inTriangle P u)
    {α : Type*} [Fintype α] (enc : (P ≃g P) → α) (henc : Function.Injective enc)
    (hα : Fintype.card α ≤ D)
    (h_k₁ : (missingTriangles P 1).card ≤ k₁) :
    (n.descFactorial q : ℝ) / (D : ℝ) *
      (p : ℝ) ^ edgeCount P * (1 - (p : ℝ)) ^ k₁ *
      (1 - (p : ℝ) ^ 2) ^ (n * edgeCount P) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
    (erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  classical
  let ℱ := Finset.univ.image (pushGraph P : (Fin q ↪ Fin n) → _)
  let ev : SimpleGraph (Fin n) → Set (SimpleGraph (Fin n)) := fun H₀ ↦
    {G : SimpleGraph (Fin n) | H₀ ≤ G ∧
      ∀ t : Finset (Fin n), G.IsNClique 3 t → H₀.IsNClique 3 t}
  have h_noiso : ∀ i : Fin q, ∃ j : Fin q, P.Adj i j := fun i ↦ by
    rcases h_vtx i with ⟨j, _, hij, _, _⟩
    exact ⟨j, hij⟩
  have hsub : (⋃ H₀ ∈ ℱ, ev H₀) ⊆ {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
    intro G hG
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ev] at hG ⊢
    rcases hG with ⟨H₀, hH₀, hle, htri⟩
    rcases Finset.mem_image.mp hH₀ with ⟨f, _, rfl⟩
    have hVTeq : triangleVertices G = triangleVertices (pushGraph P f) := by
      ext v
      simp only [mem_triangleVertices_iff, inTriangle_iff_exists_isNClique]
      exact ⟨fun ⟨t, ht, hv⟩ ↦ ⟨t, htri t ht, hv⟩, fun ⟨t, ht, hv⟩ ↦ ⟨t, ht.mono hle, hv⟩⟩
    rw [triangleVertexCount_def, hVTeq, ← triangleVertexCount_def]
    exact triangleVertexCount_pushGraph_of_all P f h_vtx
  have hdisj : (ℱ : Set (SimpleGraph (Fin n))).PairwiseDisjoint ev := by
    intro H₁ hH₁ H₂ hH₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro G hG₁ hG₂
    apply hne
    rcases Finset.mem_image.mp hH₁ with ⟨f₁, _, rfl⟩
    rcases Finset.mem_image.mp hH₂ with ⟨f₂, _, rfl⟩
    ext u v
    constructor
    · intro huv
      obtain ⟨w, huw, hvw⟩ := everyEdgeInTriangle_pushGraph P f₁ h_edge u v huv
      have hcl₁ : (pushGraph P f₁).IsNClique 3 {u, v, w} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩
      have hcl₂ : (pushGraph P f₂).IsNClique 3 {u, v, w} := hG₂.2 _ (hcl₁.mono hG₁.1)
      exact hcl₂.1 (by simp) (by simp) ((pushGraph P f₁).ne_of_adj huv)
    · intro huv
      obtain ⟨w, huw, hvw⟩ := everyEdgeInTriangle_pushGraph P f₂ h_edge u v huv
      have hcl₂ : (pushGraph P f₂).IsNClique 3 {u, v, w} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩
      have hcl₁ : (pushGraph P f₁).IsNClique 3 {u, v, w} := hG₁.2 _ (hcl₂.mono hG₂.1)
      exact hcl₁.1 (by simp) (by simp) ((pushGraph P f₂).ne_of_adj huv)
  have hmeas : ∀ H₀ ∈ ℱ, MeasurableSet (ev H₀) := fun H₀ _ ↦ by
    change MeasurableSpace.MeasurableSet' inferInstance (ev H₀)
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
    trivial
  let W : ℝ := (p : ℝ) ^ edgeCount P * (1 - (p : ℝ)) ^ k₁ *
    (1 - (p : ℝ) ^ 2) ^ (n * edgeCount P) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3)
  have hW_nonneg : 0 ≤ W := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg p.2.1 _) ?_) ?_) ?_
    · exact pow_nonneg (sub_nonneg.mpr p.2.2) _
    · exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)) _
    · exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)) _
  have hterm : ∀ H₀ ∈ ℱ, W ≤ (erdosRenyiMeasure (Fin n) p).real (ev H₀) := by
    intro H₀ hH₀
    rcases Finset.mem_image.mp hH₀ with ⟨f, _, rfl⟩
    have hedge := edgeCount_pushGraph P f
    have hk₁' : (missingTriangles (pushGraph P f) 1).card ≤ k₁ := by
      rw [card_missingOne_pushGraph P f]
      exact h_k₁
    have hk₂' : (missingTriangles (pushGraph P f) 2).card ≤ n * edgeCount P := by
      rw [← hedge]
      exact card_missingTwo_le_mul_edgeCount n (pushGraph P f)
    have hk₃' : (missingTriangles (pushGraph P f) 3).card ≤ n.choose 3 :=
      card_missingThree_le_choose_three n (pushGraph P f)
    simpa [W, hedge, ev] using
      erdosRenyiMeasure_exactTrianglesEvent_ge n p (pushGraph P f) k₁ (n * edgeCount P)
        (n.choose 3) hk₁' hk₂' hk₃'
  have hcard_ℱ : (n.descFactorial q : ℝ) / (D : ℝ) ≤ (ℱ.card : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hD)]
    exact_mod_cast card_image_pushGraph_mul_ge P h_noiso enc henc hα
  calc
    (n.descFactorial q : ℝ) / (D : ℝ) *
        (p : ℝ) ^ edgeCount P * (1 - (p : ℝ)) ^ k₁ *
        (1 - (p : ℝ) ^ 2) ^ (n * edgeCount P) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3)
      = ((n.descFactorial q : ℝ) / (D : ℝ)) * W := by ring
    _ ≤ (ℱ.card : ℝ) * W := mul_le_mul_of_nonneg_right hcard_ℱ hW_nonneg
    _ = ∑ _H₀ ∈ ℱ, W := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ H₀ ∈ ℱ, (erdosRenyiMeasure (Fin n) p).real (ev H₀) := Finset.sum_le_sum hterm
    _ = (erdosRenyiMeasure (Fin n) p).real (⋃ H₀ ∈ ℱ, ev H₀) :=
        (measureReal_biUnion_finset hdisj hmeas).symm
    _ ≤ (erdosRenyiMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := measureReal_mono hsub

/-- The edge count of a graph `P` on `Fin q` equals the number of ordered adjacent pairs
`x.1 < x.2`. -/
theorem edgeCount_eq_card_ordered_pairs {q : ℕ} (P : SimpleGraph (Fin q))
    [DecidableRel P.Adj] :
    edgeCount P =
      (Finset.univ.filter fun x : Fin q × Fin q ↦ x.1 < x.2 ∧ P.Adj x.1 x.2).card := by
  classical
  rw [edgeCount_eq_card_edgeFinset]
  symm
  refine Finset.card_bij (fun x _ ↦ s(x.1, x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact SimpleGraph.mem_edgeFinset.mpr hx.2
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have : x₁.1 < x₁.1 := by rw [← h1] at hx₂; exact hx₁.1.trans (h2 ▸ hx₂.1)
      exact lt_irrefl _ this
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne (P.ne_of_adj he) with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, he.symm⟩, Sym2.eq_swap⟩

/-- Extracts a wedge `a - b - c` with non-edge `{a, c}` from any 3-vertex set missing exactly
one edge in `P`. -/
theorem exists_wedge_of_card_missingOne {V : Type*} [DecidableEq V] {P : SimpleGraph V}
    {s : Finset V} (hs : s.card = 3) (hmiss : (missingTriangleEdges P s).card = 1) :
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      P.Adj a b ∧ P.Adj b c ∧ ¬P.Adj a c := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs
  have h1 : ∀ x y : V, x ∈ ({u, v, w} : Finset V) → y ∈ ({u, v, w} : Finset V) → x ≠ y →
      s(x, y) ∈ triangleEdges ({u, v, w} : Finset V) :=
    fun x y hx hy hxy ↦ mem_triangleEdges_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩
  by_cases hab : P.Adj u v <;> by_cases hac : P.Adj u w <;> by_cases hbc : P.Adj v w
  · exfalso
    have : missingTriangleEdges P ({u, v, w} : Finset V) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases mem_missingTriangleEdges_iff.mp he with ⟨⟨x, hx, y, hy, hxy, rfl⟩, hnot⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact hnot hab
      · exact hnot hac
      · exact hnot hab.symm
      · exact hxy rfl
      · exact hnot hbc
      · exact hnot hac.symm
      · exact hnot hbc.symm
      · exact hxy rfl
    rw [this, Finset.card_empty] at hmiss
    omega
  · exact ⟨v, u, w, by ext x; simp; tauto, huv.symm, hvw, huw, hab.symm, hac, hbc⟩
  · exact ⟨u, v, w, rfl, huv, huw, hvw, hab, hbc, hac⟩
  · exfalso
    have hge : 2 ≤ (missingTriangleEdges P ({u, v, w} : Finset V)).card := by
      have hsub : ({s(u, w), s(v, w)} : Finset (Sym2 V)) ⊆
          missingTriangleEdges P ({u, v, w} : Finset V) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 u w (by simp) (by simp) huw), hac⟩
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 v w (by simp) (by simp) hvw), hbc⟩
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_pair]
      simp [huv, huw]
    omega
  · exact ⟨u, w, v, by ext x; simp; tauto, huw, huv, hvw.symm, hac, hbc.symm, hab⟩
  · exfalso
    have hge : 2 ≤ (missingTriangleEdges P ({u, v, w} : Finset V)).card := by
      have hsub : ({s(u, v), s(v, w)} : Finset (Sym2 V)) ⊆
          missingTriangleEdges P ({u, v, w} : Finset V) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 u v (by simp) (by simp) huv), hab⟩
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 v w (by simp) (by simp) hvw), hbc⟩
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_pair]
      simp [huv, huw, hvw]
    omega
  · exfalso
    have hge : 2 ≤ (missingTriangleEdges P ({u, v, w} : Finset V)).card := by
      have hsub : ({s(u, v), s(u, w)} : Finset (Sym2 V)) ⊆
          missingTriangleEdges P ({u, v, w} : Finset V) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 u v (by simp) (by simp) huv), hab⟩
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 u w (by simp) (by simp) huw), hac⟩
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_pair]
      simp [huw, hvw]
    omega
  · exfalso
    have hge : 2 ≤ (missingTriangleEdges P ({u, v, w} : Finset V)).card := by
      have hsub : ({s(u, v), s(u, w)} : Finset (Sym2 V)) ⊆
          missingTriangleEdges P ({u, v, w} : Finset V) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 u v (by simp) (by simp) huv), hab⟩
        · exact mem_missingTriangleEdges_iff.mpr
            ⟨mem_triangleEdges_iff.mp (h1 u w (by simp) (by simp) huw), hac⟩
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_pair]
      simp [huw, hvw]
    omega

end PatternPushforward

/-! ### 3. Case `q = 3k`: Disjoint Triangles -/

section CaseZeroModThree

/-- Pattern graph on `Fin (3 * k)` consisting of `k` vertex-disjoint triangles. -/
private def disjointTrianglesGraph (k : ℕ) : SimpleGraph (Fin (3 * k)) where
  Adj u v := u.1 / 3 = v.1 / 3 ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Count of ordered adjacent pairs inside `k` vertex-disjoint triangles on `Fin (3 * k)`. -/
theorem card_ordered_pairs_disjointTriangles (k : ℕ) :
    (Finset.univ.filter fun x : Fin (3 * k) × Fin (3 * k) ↦
      x.1 < x.2 ∧ x.1.1 / 3 = x.2.1 / 3 ∧ x.1 ≠ x.2).card = 3 * k := by
  have hcard : (Finset.univ : Finset (Fin k × Fin 3)).card = 3 * k := by
    simp [mul_comm]
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun (p : Fin k × Fin 3) _ ↦
      if p.2.1 = 0 then (⟨3 * p.1.1, by omega⟩, ⟨3 * p.1.1 + 1, by omega⟩)
      else if p.2.1 = 1 then (⟨3 * p.1.1, by omega⟩, ⟨3 * p.1.1 + 2, by omega⟩)
      else (⟨3 * p.1.1 + 1, by omega⟩, ⟨3 * p.1.1 + 2, by omega⟩)) ?_ ?_ ?_
  · rintro ⟨i, r⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, ne_eq] <;> omega
  · rintro ⟨i₁, r₁⟩ _ ⟨i₂, r₂⟩ _ h
    dsimp only at h
    have hr₁ := r₁.2
    have hr₂ := r₂.2
    split_ifs at h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢ <;>
      exact ⟨by omega, by omega⟩
  · rintro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at huv
    have hdiv : u.1 / 3 = v.1 / 3 := huv.2.1
    have hlt : u.1 < v.1 := huv.1
    let i : Fin k := ⟨u.1 / 3, by omega⟩
    have hu_mod : u.1 % 3 < v.1 % 3 := by omega
    by_cases h0 : u.1 % 3 = 0
    · by_cases h1 : v.1 % 3 = 1
      · refine ⟨(i, 0), Finset.mem_univ _, ?_⟩
        ext <;> simp [i] <;> omega
      · refine ⟨(i, 1), Finset.mem_univ _, ?_⟩
        ext <;> simp [i] <;> omega
    · refine ⟨(i, 2), Finset.mem_univ _, ?_⟩
      ext <;> simp [i] <;> omega

private lemma edgeCount_disjointTrianglesGraph (k : ℕ) :
    edgeCount (disjointTrianglesGraph k) = 3 * k := by
  classical
  rw [edgeCount_eq_card_ordered_pairs]
  refine Eq.trans ?_ (card_ordered_pairs_disjointTriangles k)
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [disjointTrianglesGraph]

private lemma disjointTrianglesGraph_aut_encode (k : ℕ) :
    ∃ enc : (disjointTrianglesGraph k ≃g disjointTrianglesGraph k) →
        Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin 3)),
      Function.Injective enc := by
  have hblock : ∀ (σ : disjointTrianglesGraph k ≃g disjointTrianglesGraph k)
      (u v : Fin (3 * k)), u.1 / 3 = v.1 / 3 → (σ u).1 / 3 = (σ v).1 / 3 := by
    intro σ u v huv
    by_cases hEq : u = v
    · rw [hEq]
    · exact (σ.map_adj_iff.mpr ⟨huv, hEq⟩).1
  let τfn : (disjointTrianglesGraph k ≃g disjointTrianglesGraph k) → Fin k → Fin k :=
    fun σ i ↦ ⟨(σ ⟨3 * i.1, by omega⟩).1 / 3, by omega⟩
  have hτ_inj : ∀ σ, Function.Injective (τfn σ) := by
    intro σ i j hij
    have hdiv : (σ ⟨3 * i.1, by omega⟩).1 / 3 = (σ ⟨3 * j.1, by omega⟩).1 / 3 :=
      congrArg Fin.val hij
    by_cases hEq : i = j
    · exact hEq
    · exfalso
      have hne : σ ⟨3 * i.1, by omega⟩ ≠ σ ⟨3 * j.1, by omega⟩ :=
        fun h ↦ hEq (Fin.ext (by have := congrArg Fin.val (σ.injective h); simp at this; omega))
      have hadj := σ.map_adj_iff.mp ⟨hdiv, hne⟩
      have := hadj.1
      simp at this
      exact hEq (Fin.ext (by omega))
  let ρfn : (disjointTrianglesGraph k ≃g disjointTrianglesGraph k) → Fin k → Fin 3 → Fin 3 :=
    fun σ i r ↦ ⟨(σ ⟨3 * i.1 + r.1, by omega⟩).1 % 3, by omega⟩
  have hρ_inj : ∀ σ i, Function.Injective (ρfn σ i) := by
    intro σ i r₁ r₂ h
    have hmod : (σ ⟨3 * i.1 + r₁.1, by omega⟩).1 % 3 = (σ ⟨3 * i.1 + r₂.1, by omega⟩).1 % 3 :=
      congrArg Fin.val h
    have hdiv : (σ ⟨3 * i.1 + r₁.1, by omega⟩).1 / 3 = (σ ⟨3 * i.1 + r₂.1, by omega⟩).1 / 3 :=
      hblock σ _ _ (by simp; omega)
    have heq : σ ⟨3 * i.1 + r₁.1, by omega⟩ = σ ⟨3 * i.1 + r₂.1, by omega⟩ :=
      Fin.ext (by omega)
    have := congrArg Fin.val (σ.injective heq)
    simp at this
    exact Fin.ext (by omega)
  refine ⟨fun σ ↦ (Equiv.ofBijective (τfn σ) (Finite.injective_iff_bijective.mp (hτ_inj σ)),
      fun i ↦ Equiv.ofBijective (ρfn σ i) (Finite.injective_iff_bijective.mp (hρ_inj σ i))), ?_⟩
  intro σ₁ σ₂ hEq
  rcases Prod.mk.inj hEq with ⟨hτ, hρ⟩
  ext u
  let i : Fin k := ⟨u.1 / 3, by omega⟩
  let r : Fin 3 := ⟨u.1 % 3, by omega⟩
  have hu : u = ⟨3 * i.1 + r.1, by omega⟩ := Fin.ext (by simp [i, r]; omega)
  have hτi : (σ₁ ⟨3 * i.1, by omega⟩).1 / 3 = (σ₂ ⟨3 * i.1, by omega⟩).1 / 3 :=
    congrArg Fin.val (Equiv.congr_fun hτ i)
  have hdiv1 : (σ₁ u).1 / 3 = (σ₁ ⟨3 * i.1, by omega⟩).1 / 3 :=
    hblock σ₁ u ⟨3 * i.1, by omega⟩ (by simp [i])
  have hdiv2 : (σ₂ u).1 / 3 = (σ₂ ⟨3 * i.1, by omega⟩).1 / 3 :=
    hblock σ₂ u ⟨3 * i.1, by omega⟩ (by simp [i])
  have hρir : (σ₁ ⟨3 * i.1 + r.1, by omega⟩).1 % 3 = (σ₂ ⟨3 * i.1 + r.1, by omega⟩).1 % 3 :=
    congrArg Fin.val (Equiv.congr_fun (congrFun hρ i) r)
  rw [← hu] at hρir
  omega

/-- Lower bound for `(erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = 3 * k}`
from the family of `k` vertex-disjoint triangles. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_three_mul_ge (n k : ℕ) (_hk : 3 * k ≤ n)
    (p : unitInterval) :
    (n.descFactorial (3 * k) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ)) *
      (p : ℝ) ^ (3 * k) * (1 - (p : ℝ) ^ 2) ^ (n * (3 * k)) *
      (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
    (erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | triangleVertexCount G = 3 * k} := by
  let P := disjointTrianglesGraph k
  have hD : 0 < 6 ^ k * k.factorial := Nat.mul_pos (pow_pos (by decide) k) (Nat.factorial_pos k)
  have h_edge : ∀ u v : Fin (3 * k), P.Adj u v → ∃ w : Fin (3 * k), P.Adj u w ∧ P.Adj v w := by
    intro u v huv
    have hdiv : u.1 / 3 = v.1 / 3 := huv.1
    have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv.2
    refine ⟨⟨3 * (u.1 / 3) + (3 - u.1 % 3 - v.1 % 3), by omega⟩, ?_, ?_⟩
    · refine ⟨by dsimp; omega, fun h ↦ ?_⟩
      have := congrArg Fin.val h; dsimp at this; omega
    · refine ⟨by dsimp; omega, fun h ↦ ?_⟩
      have := congrArg Fin.val h; dsimp at this; omega
  have h_vtx : ∀ u : Fin (3 * k), inTriangle P u := by
    intro u
    let b := 3 * (u.1 / 3)
    have h0 : b + 2 < 3 * k := by omega
    by_cases hmod0 : u.1 % 3 = 0
    · exact ⟨⟨b + 1, by omega⟩, ⟨b + 2, by omega⟩,
        ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
        ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
        ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]⟩⟩
    · by_cases hmod1 : u.1 % 3 = 1
      · exact ⟨⟨b, by omega⟩, ⟨b + 2, by omega⟩,
          ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]⟩⟩
      · exact ⟨⟨b, by omega⟩, ⟨b + 1, by omega⟩,
          ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          ⟨by dsimp [b]; omega, by simp [Fin.ext_iff, b]⟩⟩
  obtain ⟨enc, henc⟩ := disjointTrianglesGraph_aut_encode k
  have hα : Fintype.card (Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin 3))) ≤
      6 ^ k * k.factorial := by
    simp [Fintype.card_perm, Nat.factorial, mul_comm]
  have hk₁ : (missingTriangles P 1).card ≤ 0 := by
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_))
    intro s hs
    rcases mem_missingTriangles_iff.mp hs with ⟨hs3, _, hmiss1⟩
    obtain ⟨a, b, c, _, _, hac, _, hab, hbc, hnot⟩ := exists_wedge_of_card_missingOne hs3 hmiss1
    exact hnot ⟨hab.1.trans hbc.1, hac⟩
  have hmain := erdosRenyiMeasure_triangleVertexCount_eq_ge_of_pattern
    (n := n) (D := 6 ^ k * k.factorial) (k₁ := 0) P p hD h_edge h_vtx enc henc hα hk₁
  rw [edgeCount_disjointTrianglesGraph k, pow_zero, mul_one] at hmain
  simpa [Nat.cast_mul, Nat.cast_pow] using hmain

/-- Lower bound for `(erdosRenyiMeasure (Fin n) p).real {G | 3 * k ≤ triangleVertexCount G}`. -/
theorem erdosRenyiMeasure_triangleVertexCount_ge_three_mul_ge (n k : ℕ) (hk : 3 * k ≤ n)
    (p : unitInterval) :
    (n.descFactorial (3 * k) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ)) *
      (p : ℝ) ^ (3 * k) * (1 - (p : ℝ) ^ 2) ^ (n * (3 * k)) *
      (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
    (erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | 3 * k ≤ triangleVertexCount G} :=
  (erdosRenyiMeasure_triangleVertexCount_eq_three_mul_ge n k hk p).trans
    (measureReal_mono fun _ hG ↦ le_of_eq hG.symm)

end CaseZeroModThree

end Papers.arxiv_2406_17390
