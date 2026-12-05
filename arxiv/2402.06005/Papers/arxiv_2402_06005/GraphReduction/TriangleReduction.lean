module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.GraphReduction.Combinatorial

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle-to-Network Reduction & Energy Separation (`arXiv:2402.06005v1`)

Formalization of Supplementary Corollaries 2.1 and 3.1 and Supplementary Lemmas 3 and 4
(`main.tex:259-266, 992-1057`):

- **Supplementary Corollary 2.1**: convergence in probability on triangles implies convergence in
  probability on every finite network `G` (`supp_corollary2_1_tendsto_one_of_triangle`, strict
  variants under vanishing ties or `|V| ≤ 3`).
- **Supplementary Lemma 3 & Repaired Corollary 3.1**: triangular HHD norm criterion
  `‖F_c‖^2 ≤ (1/3) ‖F‖^2` implies strict transitivity (`supp_lemma3_triangle_strict`) and
  non-strict transitivity under no-ties (`supp_lemma3_triangle_of_ne_zero`), plus repaired union
  bounds (`supp_corollary3_1_repaired_union_bound`, strict variant).
- **Supplementary Lemma 4**: cyclic-energy separation `Pr{‖F_c‖^2 < α(κ)} → 1` and
  `Pr{‖F‖^2 > 3 α(κ)} → 1` forces tie probability `Pr{f(X, Y) = 0} → 0` and
  `Pr{G transitive} → 1` (`supp_lemma4_prob_transitive_of_separator`, strict variant).
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory SimpleGraph Topology
open scoped BigOperators ENNReal

section SuppCorollary2_1

theorem tendsto_toReal_one_iff_compl_zero {α : Type*} [MeasurableSpace α]
    (μ : ℝ → Measure α) (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (μ κ))
    (S : Set α) (hS : MeasurableSet S) :
    Tendsto (fun κ ↦ (μ κ S).toReal) (𝓝[>] 0) (𝓝 1) ↔
      Tendsto (fun κ ↦ (μ κ Sᶜ).toReal) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun κ ↦ (μ κ Sᶜ).toReal) =ᶠ[𝓝[>] 0] (fun κ ↦ 1 - (μ κ S).toReal) := by
    filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hprob κ hκ
    rw [measure_compl hS (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  have heq2 : (fun κ ↦ (μ κ S).toReal) =ᶠ[𝓝[>] 0] (fun κ ↦ 1 - (μ κ Sᶜ).toReal) :=
    heq.mono fun κ hκ ↦ by linarith
  constructor
  · intro h
    have h1 : Tendsto (fun κ ↦ 1 - (μ κ S).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    exact h1.congr' heq.symm
  · intro h
    have h2 : Tendsto (fun κ ↦ 1 - (μ κ Sᶜ).toReal) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    exact h2.congr' heq2.symm

theorem tendsto_toReal_le_zero {α : Type*} [MeasurableSpace α]
    (μ : ℝ → Measure α) {S : ℝ → Set α} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hle : ∀ κ, 0 < κ → (μ κ (S κ)).toReal ≤ g κ) :
    Tendsto (fun κ ↦ (μ κ (S κ)).toReal) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eventually_nhdsWithin_of_forall fun κ hκ ↦ hle κ hκ)

/-- **Supplementary Corollary 2.1** (`main.tex:993-996`): `Pr{△ transitive} → 1` implies
`Pr{G transitive} → 1` for every finite graph `G`. -/
theorem supp_corollary2_1_tendsto_one_of_triangle {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (G : SimpleGraph V) (π : ℝ → Measure Ω) (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (htri : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}).toReal) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ) {X | IsTransitiveNetwork G X f}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have htri0 := (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) _
    (measurableSet_isTransitiveNetwork ⊤ hf_meas)).mp htri
  refine (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) _
    (measurableSet_isTransitiveNetwork G hf_meas)).mpr ?_
  by_cases hcard1 : Fintype.card V ≤ 1
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun κ _ ↦ ?_)
    have hemp : ({X : V → Ω | IsTransitiveNetwork G X f}ᶜ) = ∅ :=
      Set.compl_empty_iff.mpr (Set.eq_univ_iff_forall.mpr
        fun X ↦ isTransitiveNetwork_of_card_le_one hcard1 G X f)
    dsimp only; rw [hemp, measure_empty, ENNReal.toReal_zero]
  · by_cases hcard2 : Fintype.card V = 2
    · refine tendsto_toReal_le_zero _ htri0 fun κ hκ ↦ ?_
      have := hprob κ hκ
      simpa [Set.compl_ofPred] using ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_pi_not_isTransitive_card_eq_two (π κ) hcard2 G hf_skew hf_meas)
    · have hcard3 : 3 ≤ Fintype.card V := by omega
      have hmul : Tendsto (fun κ ↦ (Nat.choose (Fintype.card V) 3 : ℝ) *
          (Measure.pi (fun _ : Fin 3 ↦ π κ)
            {Y | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}ᶜ).toReal)
          (𝓝[>] 0) (𝓝 0) := by simpa using tendsto_const_nhds.mul htri0
      refine tendsto_toReal_le_zero _ hmul fun κ hκ ↦ ?_
      have := hprob κ hκ
      have hsub : {X : V → Ω | IsTransitiveNetwork G X f}ᶜ ⊆
          {X : V → Ω | ¬ IsTransitiveNetwork (⊤ : SimpleGraph V) X f} :=
        fun X hnot htop ↦ hnot (isTransitiveNetwork_of_top G htop)
      have hle := (measure_mono hsub).trans
        (supp_lemma2_union_bound_repair (π κ) hcard3 hf_skew)
      have hne : ((Nat.choose (Fintype.card V) 3 : ℝ≥0∞) * (Measure.pi fun _ : Fin 3 ↦ π κ)
          {Y | ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
      simpa [Set.compl_ofPred, ENNReal.toReal_mul] using ENNReal.toReal_mono hne hle

/-- **Supplementary Corollary 2.1 (strict variant under vanishing ties)**. -/
theorem supp_corollary2_1_tendsto_one_of_triangle_strict_of_tendsto_tie_zero {V Ω : Type*}
    [Fintype V] [MeasurableSpace Ω] (G : SimpleGraph V) (π : ℝ → Measure Ω)
    (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) {f : Ω → Ω → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (htie : Tendsto (fun κ ↦ ((π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}).toReal)
      (𝓝[>] 0) (𝓝 0))
    (htri : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ)
      {X | IsStrictTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1) := by
  have htri0 := (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) _
    (measurableSet_isStrictTransitiveNetwork ⊤ hf_meas)).mp htri
  refine (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) _
    (measurableSet_isStrictTransitiveNetwork G hf_meas)).mpr ?_
  by_cases hcard2 : Fintype.card V ≤ 2
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun κ _ ↦ ?_)
    have hemp : ({X : V → Ω | IsStrictTransitiveNetwork G X f}ᶜ) = ∅ :=
      Set.compl_empty_iff.mpr (Set.eq_univ_iff_forall.mpr
        fun X ↦ isStrictTransitiveNetwork_of_card_le_two hcard2 G X hf_skew)
    dsimp only; rw [hemp, measure_empty, ENNReal.toReal_zero]
  · have hsum : Tendsto (fun κ ↦ (Nat.choose (Fintype.card V) 3 : ℝ) *
        (Measure.pi (fun _ : Fin 3 ↦ π κ)
          {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}ᶜ).toReal +
        (Nat.choose (Fintype.card V) 2 : ℝ) *
          ((π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul htri0).add (tendsto_const_nhds.mul htie)
    refine tendsto_toReal_le_zero _ hsum fun κ hκ ↦ ?_
    have := hprob κ hκ
    have hsub : {X : V → Ω | IsStrictTransitiveNetwork G X f}ᶜ ⊆
        {X : V → Ω | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} :=
      fun X hnot htop ↦ hnot (isStrictTransitiveNetwork_of_top G htop)
    have hle := (measure_mono hsub).trans
      (supp_lemma2_union_bound_repair_strict (π κ) hf_skew)
    have hne1 : ((Nat.choose (Fintype.card V) 3 : ℝ≥0∞) * (Measure.pi fun _ : Fin 3 ↦ π κ)
        {Y | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    have hne2 : ((Nat.choose (Fintype.card V) 2 : ℝ≥0∞) *
        (π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hle
    rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hle'
    simpa only [Set.compl_ofPred, isStrictTransitiveNetwork_iff] using hle'

/-- **Supplementary Corollary 2.1 (strict variant under a.e. no ties)**. -/
theorem supp_corollary2_1_tendsto_one_of_triangle_strict_of_ae_ne_zero {V Ω : Type*}
    [Fintype V] [MeasurableSpace Ω] (G : SimpleGraph V) (π : ℝ → Measure Ω)
    (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) {f : Ω → Ω → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hno_tie : ∀ κ, 0 < κ → (π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0} = 0)
    (htri : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ)
      {X | IsStrictTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1) := by
  refine supp_corollary2_1_tendsto_one_of_triangle_strict_of_tendsto_tie_zero
    G π hprob hf_skew hf_meas (tendsto_const_nhds.congr' ?_) htri
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ); simp [hno_tie κ hκ]

/-- **Supplementary Corollary 2.1 (strict variant for `|V| ≤ 3`, unconditional)**. -/
theorem supp_corollary2_1_tendsto_one_of_triangle_strict_of_card_le_three {V Ω : Type*}
    [Fintype V] [MeasurableSpace Ω] (hcard : Fintype.card V ≤ 3) (G : SimpleGraph V)
    (π : ℝ → Measure Ω) (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) {f : Ω → Ω → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (htri : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ)
      {X | IsStrictTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1) := by
  by_cases hle2 : Fintype.card V ≤ 2
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun κ (hκ : 0 < κ) ↦ ?_)
    have := hprob κ hκ
    have huniv : {X : V → Ω | IsStrictTransitiveNetwork G X f} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun X ↦ isStrictTransitiveNetwork_of_card_le_two hle2 G X hf_skew
    dsimp only; rw [huniv, measure_univ, ENNReal.toReal_one]
  · have hcard3 : Fintype.card V = 3 := by omega
    let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard3).symm
    have heq : (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
          {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}).toReal) =ᶠ[𝓝[>] 0]
        fun κ ↦ (Measure.pi (fun _ : V ↦ π κ)
          {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f}).toReal := by
      filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
      have := hprob κ hκ
      have hm3 := measurableSet_isStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) hf_meas
      have hpre : {X : V → Ω | IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} =
          (fun (X : V → Ω) (i : Fin 3) ↦ X (e.toEmbedding i)) ⁻¹'
            {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} := by
        ext X
        refine ⟨fun h ↦ isStrictTransitiveNetwork_top_comp_embedding e.toEmbedding h, fun h ↦ ?_⟩
        refine (isStrictTransitiveNetwork_top_iff_triangles_of_card_eq_three hcard3).mpr fun ι ↦ ?_
        have hcmp : IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3))
            (fun i ↦ X (e.toEmbedding ((ι.trans e.symm.toEmbedding) i))) f :=
          isStrictTransitiveNetwork_top_comp_embedding (ι.trans e.symm.toEmbedding) h
        have heq_fn : (fun i ↦ X (e.toEmbedding ((ι.trans e.symm.toEmbedding) i))) = X ∘ ι := by
          ext i; simp
        rwa [heq_fn] at hcmp
      rw [hpre, (measurePreserving_pi_comp_embedding (π κ) e.toEmbedding).measure_preimage
        hm3.nullMeasurableSet]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (htri.congr' heq) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
      have := hprob κ hκ
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (supp_lemma1_prob_strictTransitive_ge_complete (π κ) G f)
    · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
      have := hprob κ hκ; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])

end SuppCorollary2_1

section SuppLemma3AndCorollary3_1

private theorem sum_finThree_darts (g : (⊤ : SimpleGraph (Fin 3)).Dart → ℝ) :
    ∑ d : (⊤ : SimpleGraph (Fin 3)).Dart, g d =
      g ⟨(0, 1), by decide⟩ + g ⟨(1, 0), by decide⟩ +
        (g ⟨(1, 2), by decide⟩ + g ⟨(2, 1), by decide⟩) +
        (g ⟨(2, 0), by decide⟩ + g ⟨(0, 2), by decide⟩) := by
  let d01 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
  let d10 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(1, 0), by decide⟩
  let d12 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(1, 2), by decide⟩
  let d21 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(2, 1), by decide⟩
  let d20 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(2, 0), by decide⟩
  let d02 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(0, 2), by decide⟩
  have huniv : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 3)).Dart) =
      {d01, d10, d12, d21, d20, d02} := by
    ext ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
    rw [top_adj, ne_eq, Fin.ext_iff] at hij
    interval_cases i <;> interval_cases j <;> simp_all [d01, d10, d12, d21, d20, d02]
  rw [huniv,
    Finset.sum_insert (by simp [d01, d10, d12, d21, d20, d02, Dart.ext_iff]),
    Finset.sum_insert (by simp [d10, d12, d21, d20, d02, Dart.ext_iff]),
    Finset.sum_insert (by simp [d12, d21, d20, d02, Dart.ext_iff]),
    Finset.sum_insert (by simp [d21, d20, d02, Dart.ext_iff]),
    Finset.sum_insert (by simp [d20, d02, Dart.ext_iff]), Finset.sum_singleton]
  ring

theorem norm_sq_competitiveEdgeFlow_finThree {Ω : Type*} (Y : Fin 3 → Ω)
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) :
    ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 =
      2 * (f (Y 0) (Y 1) ^ 2 + f (Y 1) (Y 2) ^ 2 + f (Y 2) (Y 0) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs, competitiveEdgeFlow_apply]
  rw [sum_finThree_darts, hf.neg_swap (Y 0) (Y 1), hf.neg_swap (Y 1) (Y 2),
    hf.neg_swap (Y 2) (Y 0)]; ring

theorem norm_sq_edgeFlowCyclic_competitiveEdgeFlow_finThree {Ω : Type*} (Y : Fin 3 → Ω)
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) :
    ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 =
      2 / 3 * (f (Y 0) (Y 1) + f (Y 1) (Y 2) + f (Y 2) (Y 0)) ^ 2 := by
  rw [norm_sq_edgeFlowCyclic_finThree_eq (competitiveEdgeFlow_mem_edgeFlowSpace ⊤ Y hf)]
  simp only [competitiveEdgeFlow_apply]

theorem norm_sq_edgeFlowCyclic_le_third_iff {Ω : Type*} (Y : Fin 3 → Ω)
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) :
    ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 ↔
      f (Y 0) (Y 1) * f (Y 1) (Y 2) + f (Y 1) (Y 2) * f (Y 2) (Y 0) +
        f (Y 2) (Y 0) * f (Y 0) (Y 1) ≤ 0 := by
  rw [norm_sq_edgeFlowCyclic_competitiveEdgeFlow_finThree Y hf,
    norm_sq_competitiveEdgeFlow_finThree Y hf]
  constructor <;> intro h <;> nlinarith

theorem norm_sq_edgeFlowCyclic_lt_third_iff {Ω : Type*} (Y : Fin 3 → Ω) {f : Ω → Ω → ℝ}
    (hf : IsSkewSymmetric f) :
    ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 <
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 ↔
      f (Y 0) (Y 1) * f (Y 1) (Y 2) + f (Y 1) (Y 2) * f (Y 2) (Y 0) +
        f (Y 2) (Y 0) * f (Y 0) (Y 1) < 0 := by
  rw [norm_sq_edgeFlowCyclic_competitiveEdgeFlow_finThree Y hf,
    norm_sq_competitiveEdgeFlow_finThree Y hf]
  constructor <;> intro h <;> nlinarith

/-- **Supplementary Lemma 3 (strict variant)** (`main.tex:1021-1022`): `‖F_c‖^2 ≤ (1/3) ‖F‖^2`
implies strict transitivity on `Fin 3`. -/
theorem supp_lemma3_triangle_strict {Ω : Type*} (Y : Fin 3 → Ω) {f : Ω → Ω → ℝ}
    (hf : IsSkewSymmetric f)
    (hle : ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2) :
    IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f := by
  rw [isStrictTransitiveNetwork_iff, competitiveStrictDigraph_eq_edgeFlowToStrictDigraph]
  exact isAcyclic_edgeFlowToStrictDigraph_finThree_of_norm_sq_le
    (competitiveEdgeFlow_mem_edgeFlowSpace ⊤ Y hf) hle

/-- **Supplementary Lemma 3 (non-strict under no ties)**. -/
theorem supp_lemma3_triangle_of_ne_zero {Ω : Type*} (Y : Fin 3 → Ω) {f : Ω → Ω → ℝ}
    (hf : IsSkewSymmetric f) (hne : ∀ i j : Fin 3, i ≠ j → f (Y i) (Y j) ≠ 0)
    (hle : ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2) :
    IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f := by
  rw [isTransitiveNetwork_iff, competitiveDigraph_eq_edgeFlowToDigraph]
  refine isAcyclic_edgeFlowToDigraph_finThree_of_ne_zero
    (competitiveEdgeFlow_mem_edgeFlowSpace ⊤ Y hf) (fun d ↦ ?_) hle
  rw [competitiveEdgeFlow_apply]; exact hne d.fst d.snd d.fst_ne_snd

/-- **Repaired Supplementary Corollary 3.1 (non-strict)** (`main.tex:1027`). -/
theorem supp_corollary3_1_repaired_union_bound {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (hcard : 3 ≤ Fintype.card V) (G : SimpleGraph V)
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) :
    (Measure.pi fun _ : V ↦ π) {X | ¬ IsTransitiveNetwork G X f} ≤
      (Nat.choose (Fintype.card V) 3 : ℝ≥0∞) *
        ((Measure.pi fun _ : Fin 3 ↦ π)
          {Y | 1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 <
            ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
              (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2} +
          3 * (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0}) := by
  have hle1 : (Measure.pi fun _ : V ↦ π) {X | ¬ IsTransitiveNetwork G X f} ≤
      (Measure.pi fun _ : V ↦ π) {X | ¬ IsTransitiveNetwork (⊤ : SimpleGraph V) X f} :=
    measure_mono fun X hnot htop ↦ hnot (isTransitiveNetwork_of_top G htop)
  refine hle1.trans ((supp_lemma2_union_bound_repair π hcard hf).trans (mul_le_mul_right ?_ _))
  let E01 : Set (Fin 3 → Ω) := {Y | f (Y 0) (Y 1) = 0}
  let E12 : Set (Fin 3 → Ω) := {Y | f (Y 1) (Y 2) = 0}
  let E20 : Set (Fin 3 → Ω) := {Y | f (Y 2) (Y 0) = 0}
  let B : Set (Fin 3 → Ω) :=
    {Y | 1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 <
      ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2}
  have hsub : {Y : Fin 3 → Ω | ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} ⊆
      B ∪ (E01 ∪ (E12 ∪ E20)) := by
    intro Y hnot
    by_cases h01 : f (Y 0) (Y 1) = 0; · exact .inr (.inl h01)
    by_cases h12 : f (Y 1) (Y 2) = 0; · exact .inr (.inr (.inl h12))
    by_cases h20 : f (Y 2) (Y 0) = 0; · exact .inr (.inr (.inr h20))
    left; by_contra hle
    simp only [B, Set.mem_ofPred_eq, not_lt] at hle
    refine hnot (supp_lemma3_triangle_of_ne_zero Y hf (fun i j hij ↦ ?_) hle)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact h01 | exact h12 | exact h20
      | exact fun hz ↦ h01 (by simpa [hf.neg_swap (Y 0) (Y 1)] using hz)
      | exact fun hz ↦ h12 (by simpa [hf.neg_swap (Y 1) (Y 2)] using hz)
      | exact fun hz ↦ h20 (by simpa [hf.neg_swap (Y 2) (Y 0)] using hz)
  have hp_bd : ∀ a b : Fin 3, a ≠ b → (Measure.pi fun _ : Fin 3 ↦ π)
      {Y | f (Y a) (Y b) = 0} ≤ (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0} := fun a b hab ↦ by
    rw [← measure_pair_eq_zero_pi_finTwo π f]
    let ι : Fin 2 ↪ Fin 3 := ⟨![a, b], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
    exact (measurePreserving_pi_comp_embedding π ι).measure_preimage_le
      {Z : Fin 2 → Ω | f (Z 0) (Z 1) = 0}
  refine (measure_mono hsub).trans ((measure_union_le B _).trans (add_le_add le_rfl ?_))
  calc (Measure.pi fun _ : Fin 3 ↦ π) (E01 ∪ (E12 ∪ E20))
      ≤ (Measure.pi fun _ : Fin 3 ↦ π) E01 +
          ((Measure.pi fun _ : Fin 3 ↦ π) E12 + (Measure.pi fun _ : Fin 3 ↦ π) E20) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ (π.prod π) {p | f p.1 p.2 = 0} +
          ((π.prod π) {p | f p.1 p.2 = 0} + (π.prod π) {p | f p.1 p.2 = 0}) :=
        add_le_add (hp_bd 0 1 (by decide))
          (add_le_add (hp_bd 1 2 (by decide)) (hp_bd 2 0 (by decide)))
    _ = 3 * (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0} := by ring

/-- **Repaired Supplementary Corollary 3.1 (strict variant)**. -/
theorem supp_corollary3_1_repaired_union_bound_strict {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    (G : SimpleGraph V) {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) :
    (Measure.pi fun _ : V ↦ π) {X | ¬ IsStrictTransitiveNetwork G X f} ≤
      (Nat.choose (Fintype.card V) 3 : ℝ≥0∞) *
        (Measure.pi fun _ : Fin 3 ↦ π)
          {Y | 1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 <
            ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
              (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2} +
      (Nat.choose (Fintype.card V) 2 : ℝ≥0∞) * (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0} := by
  have hle1 : (Measure.pi fun _ : V ↦ π) {X | ¬ IsStrictTransitiveNetwork G X f} ≤
      (Measure.pi fun _ : V ↦ π) {X | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} :=
    measure_mono fun X hnot htop ↦ hnot (isStrictTransitiveNetwork_of_top G htop)
  have hB_le : (Measure.pi fun _ : Fin 3 ↦ π)
        {Y | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} ≤
      (Measure.pi fun _ : Fin 3 ↦ π)
        {Y | 1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 <
          ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
            (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2} :=
    measure_mono fun Y hnot ↦ by
      simp only [Set.mem_ofPred_eq] at hnot ⊢
      by_contra hle; push Not at hle; exact hnot (supp_lemma3_triangle_strict Y hf hle)
  exact hle1.trans ((supp_lemma2_union_bound_repair_strict π hf).trans (by gcongr))

end SuppLemma3AndCorollary3_1

section SuppLemma4

private theorem measurable_norm_sq_competitiveEdgeFlow_finThree {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f)) :
    Measurable fun Y : Fin 3 → Ω ↦ ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 := by
  rw [show (fun Y : Fin 3 → Ω ↦ ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2) =
      fun Y ↦ 2 * (f (Y 0) (Y 1) ^ 2 + f (Y 1) (Y 2) ^ 2 + f (Y 2) (Y 0) ^ 2) from
    funext fun Y ↦ norm_sq_competitiveEdgeFlow_finThree Y hf]
  have hm : ∀ i j : Fin 3, Measurable fun Y : Fin 3 → Ω ↦ f (Y i) (Y j) := fun i j ↦
    let hpair : Measurable fun Y : Fin 3 → Ω ↦ (Y i, Y j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    hf_meas.comp hpair
  exact ((((hm 0 1).pow_const 2).add ((hm 1 2).pow_const 2)).add
    ((hm 2 0).pow_const 2)).const_mul 2

private theorem measurable_norm_sq_edgeFlowCyclic_finThree {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f)) :
    Measurable fun Y : Fin 3 → Ω ↦ ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 := by
  rw [show (fun Y : Fin 3 → Ω ↦ ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
      (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2) =
      fun Y ↦ 2 / 3 * (f (Y 0) (Y 1) + f (Y 1) (Y 2) + f (Y 2) (Y 0)) ^ 2 from
    funext fun Y ↦ norm_sq_edgeFlowCyclic_competitiveEdgeFlow_finThree Y hf]
  have hm : ∀ i j : Fin 3, Measurable fun Y : Fin 3 → Ω ↦ f (Y i) (Y j) := fun i j ↦
    let hpair : Measurable fun Y : Fin 3 → Ω ↦ (Y i, Y j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    hf_meas.comp hpair
  exact ((((hm 0 1).add (hm 1 2)).add (hm 2 0)).pow_const 2).const_mul (2 / 3)

/-- **Supplementary Lemma 4 (cyclic-energy bridge)** (`main.tex:1051-1056`):
`Pr{‖F_c‖^2 < (1/3) ‖F‖^2} → 1`. -/
theorem supp_lemma4_norm_sq_cyclic_lt_third {Ω : Type*} [MeasurableSpace Ω]
    (π : ℝ → Measure Ω) (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (α : ℝ → ℝ)
    (hFc : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 < α κ}).toReal)
      (𝓝[>] 0) (𝓝 1))
    (hF : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
          (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 <
        1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  let mc := measurable_norm_sq_edgeFlowCyclic_finThree hf_skew hf_meas
  let mf := measurable_norm_sq_competitiveEdgeFlow_finThree hf_skew hf_meas
  let C : Set (Fin 3 → Ω) :=
    {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 <
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}
  let A : ℝ → Set (Fin 3 → Ω) := fun κ ↦
    {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
      (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 < α κ}
  let B : ℝ → Set (Fin 3 → Ω) := fun κ ↦
    {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}
  have hsum : Tendsto (fun κ ↦ (1 - (Measure.pi (fun _ : Fin 3 ↦ π κ) (A κ)).toReal) +
      (1 - (Measure.pi (fun _ : Fin 3 ↦ π κ) (B κ)).toReal)) (𝓝[>] 0) (𝓝 0) := by
    simpa [A, B] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hFc).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hF)
  refine (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) C
    (measurableSet_lt mc (mf.const_mul (1 / 3)))).mpr
    (tendsto_toReal_le_zero _ hsum fun κ hκ ↦ ?_)
  have := hprob κ hκ
  let μ := Measure.pi fun _ : Fin 3 ↦ π κ
  have hsub : Cᶜ ⊆ (A κ)ᶜ ∪ (B κ)ᶜ := fun Y hY ↦ by
    by_contra hmem
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq, A, B] at hmem
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, C] at hY
    linarith [hmem.1, hmem.2]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
    ((measure_mono hsub).trans (measure_union_le (A κ)ᶜ (B κ)ᶜ))
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    measure_compl (measurableSet_lt mc measurable_const) (measure_ne_top μ _),
    measure_compl (measurableSet_lt measurable_const mf) (measure_ne_top μ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp),
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one] at hreal
  exact hreal

/-- **Supplementary Lemma 4 (non-strict cyclic-energy bridge)**:
`Pr{‖F_c‖^2 ≤ (1/3) ‖F‖^2} → 1`. -/
theorem supp_lemma4_norm_sq_cyclic_le_third {Ω : Type*} [MeasurableSpace Ω]
    (π : ℝ → Measure Ω) (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (α : ℝ → ℝ)
    (hFc : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 < α κ}).toReal)
      (𝓝[>] 0) (𝓝 1))
    (hF : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
          (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
        1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (supp_lemma4_norm_sq_cyclic_lt_third π hprob hf_skew hf_meas α hFc hF) tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun κ hκ ↦ by
      have := hprob κ hκ
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun _ h ↦ le_of_lt (by simpa only [Set.mem_ofPred_eq] using h)))
    (eventually_nhdsWithin_of_forall fun κ hκ ↦ by
      have := hprob κ hκ; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one]))

private theorem sq_integral_le_integral_sq_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] {q : Ω → ℝ}
    (hq_meas : Measurable q) (hq_bd : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    (∫ x, q x ∂π) ^ 2 ≤ ∫ x, q x ^ 2 ∂π := by
  let c : ℝ := ∫ x, q x ∂π
  have hq_int : Integrable q π := Integrable.of_bound hq_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq_bd x).1]; exact (hq_bd x).2)
  have hq2_int : Integrable (fun x ↦ q x ^ 2) π :=
    Integrable.of_bound (hq_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [(hq_bd x).1, (hq_bd x).2])
  have hnonneg : 0 ≤ ∫ x, (q x - c) ^ 2 ∂π := integral_nonneg fun x ↦ sq_nonneg _
  have hfun : (fun x ↦ (q x - c) ^ 2) = fun x ↦ (q x ^ 2 - (2 * c) * q x) + c ^ 2 :=
    funext fun _ ↦ by ring
  have hint_sub : Integrable (fun x ↦ q x ^ 2 - (2 * c) * q x) π :=
    hq2_int.sub (hq_int.const_mul (2 * c))
  rw [hfun, integral_add hint_sub (integrable_const _), integral_sub hq2_int (hq_int.const_mul _),
    integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hnonneg
  change 0 ≤ (∫ x, q x ^ 2 ∂π) - (2 * c) * c + c ^ 2 at hnonneg; linarith

/-- **Tie-vanishing consequence of Supplementary Lemma 4**: `Pr{‖F_c‖^2 < α(κ)} → 1` and
`Pr{‖F‖^2 > 3 α(κ)} → 1` force `Pr{f(X, Y) = 0} → 0` via Fubini and Cauchy–Schwarz. -/
theorem supp_lemma4_tendsto_tie_zero {Ω : Type*} [MeasurableSpace Ω]
    (π : ℝ → Measure Ω) (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (α : ℝ → ℝ)
    (hFc : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 < α κ}).toReal)
      (𝓝[>] 0) (𝓝 1))
    (hF : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ ((π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}).toReal) (𝓝[>] 0) (𝓝 0) := by
  let C : Set (Fin 3 → Ω) :=
    {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 <
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}
  have hmC : MeasurableSet C := measurableSet_lt
    (measurable_norm_sq_edgeFlowCyclic_finThree hf_skew hf_meas)
    ((measurable_norm_sq_competitiveEdgeFlow_finThree hf_skew hf_meas).const_mul (1 / 3))
  have hC_compl := (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) C hmC).mp
    (supp_lemma4_norm_sq_cyclic_lt_third π hprob hf_skew hf_meas α hFc hF)
  have hm_tie : MeasurableSet {p : Ω × Ω | f p.1 p.2 = 0} :=
    (measurableSet_singleton 0).preimage hf_meas
  have hsq_tend : Tendsto
      (fun κ ↦ ((π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}).toReal ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_compl
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (eventually_nhdsWithin_of_forall fun κ hκ ↦ ?_)
    have := hprob κ hκ
    let q : Ω → ℝ := fun x ↦ (π κ (Prod.mk x ⁻¹' {p : Ω × Ω | f p.1 p.2 = 0})).toReal
    have hq_meas : Measurable q := (measurable_measure_prodMk_left hm_tie).ennreal_toReal
    have hq_bd : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := fun x ↦
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])⟩
    have hq_int : Integrable q (π κ) := Integrable.of_bound hq_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hq_bd x).1]; exact (hq_bd x).2)
    have hq2_int : Integrable (fun x ↦ q x ^ 2) (π κ) :=
      Integrable.of_bound (hq_meas.pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [(hq_bd x).1, (hq_bd x).2])
    have hp0_eq : ((π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}).toReal = ∫ x, q x ∂(π κ) := by
      rw [Measure.prod_apply hm_tie,
        show ∫⁻ x, π κ (Prod.mk x ⁻¹' {p : Ω × Ω | f p.1 p.2 = 0}) ∂(π κ) =
          ∫⁻ x, ENNReal.ofReal (q x) ∂(π κ) from
          lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm,
        ← ofReal_integral_eq_lintegral_ofReal hq_int (Eventually.of_forall fun x ↦ (hq_bd x).1),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hq_bd x).1)]
    let E : Set (Fin 3 → Ω) := {Y | f (Y 0) (Y 1) = 0 ∧ f (Y 0) (Y 2) = 0}
    have hE_sub : E ⊆ Cᶜ := fun Y ⟨h01, h02⟩ hC ↦ by
      have hlt := (norm_sq_edgeFlowCyclic_lt_third_iff Y hf_skew).mp hC
      have h20 : f (Y 2) (Y 0) = 0 := by rw [hf_skew.neg_swap (Y 0) (Y 2), h02, neg_zero]
      rw [h01, h20] at hlt; linarith
    have hE_eq : (Measure.pi (fun _ : Fin 3 ↦ π κ) E).toReal = ∫ x, q x ^ 2 ∂(π κ) := by
      let φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Ω) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ π κ) 0
      let E' : Set (Ω × (Fin 2 → Ω)) := φ.symm ⁻¹' E
      have hE'_eq : E' = {p : Ω × (Fin 2 → Ω) | f p.1 (p.2 0) = 0 ∧ f p.1 (p.2 1) = 0} := by
        ext ⟨x, Z⟩
        simp only [E', E, φ, Set.mem_preimage, Set.mem_ofPred_eq,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        rfl
      have hE'_meas : MeasurableSet E' := by
        rw [hE'_eq]
        exact ((measurableSet_singleton 0).preimage (hf_meas.comp
            (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))).inter
          ((measurableSet_singleton 0).preimage (hf_meas.comp
            (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd))))
      have hme : Measure.pi (fun _ : Fin 3 ↦ π κ) E =
          ((π κ).prod (Measure.pi fun _ : Fin 2 ↦ π κ)) E' :=
        (hmp.symm.measure_preimage_equiv E).symm
      rw [hme, Measure.prod_apply hE'_meas]
      have hslice : ∀ x, (Measure.pi fun _ : Fin 2 ↦ π κ) (Prod.mk x ⁻¹' E') =
          ENNReal.ofReal (q x ^ 2) := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' E' =
            Set.univ.pi fun _ : Fin 2 ↦ Prod.mk x ⁻¹' {p : Ω × Ω | f p.1 p.2 = 0} := by
          ext Z; rw [hE'_eq]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
          exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
        rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      simp_rw [hslice]
      rw [← ofReal_integral_eq_lintegral_ofReal hq2_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [hp0_eq]
    exact (sq_integral_le_integral_sq_of_prob (π κ) hq_meas hq_bd).trans
      (hE_eq ▸ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hE_sub))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun κ ↦ Real.sqrt_sq ENNReal.toReal_nonneg

/-- **Supplementary Lemma 4 (non-strict)** (`main.tex:1035-1056`): without extra no-ties
assumptions, `Pr{‖F_c‖^2 < α(κ)} → 1` and `Pr{‖F‖^2 > 3 α(κ)} → 1` imply
`Pr{G(X,f,E) transitive} → 1`. -/
theorem supp_lemma4_prob_transitive_of_separator {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (G : SimpleGraph V) (π : ℝ → Measure Ω) (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (α : ℝ → ℝ)
    (hFc : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 < α κ}).toReal)
      (𝓝[>] 0) (𝓝 1))
    (hF : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ) {X | IsTransitiveNetwork G X f}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  refine supp_corollary2_1_tendsto_one_of_triangle G π hprob hf_skew hf_meas ?_
  refine (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) _
    (measurableSet_isTransitiveNetwork ⊤ hf_meas)).mpr ?_
  let C : Set (Fin 3 → Ω) :=
    {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}
  have hmC : MeasurableSet C := measurableSet_le
    (measurable_norm_sq_edgeFlowCyclic_finThree hf_skew hf_meas)
    ((measurable_norm_sq_competitiveEdgeFlow_finThree hf_skew hf_meas).const_mul (1 / 3))
  have hle3 := (tendsto_toReal_one_iff_compl_zero _
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance) C hmC).mp
    (supp_lemma4_norm_sq_cyclic_le_third π hprob hf_skew hf_meas α hFc hF)
  have hC_compl : Cᶜ =
      {Y | 1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 <
        ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
          (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2} := by
    ext Y; simp [C, not_le]
  rw [hC_compl] at hle3
  have hsum : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | 1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 <
        ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
          (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2}).toReal +
      3 * ((π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using hle3.add ((tendsto_const_nhds (x := (3 : ℝ))).mul
      (supp_lemma4_tendsto_tie_zero π hprob hf_skew hf_meas α hFc hF))
  refine tendsto_toReal_le_zero _ hsum fun κ hκ ↦ ?_
  have := hprob κ hκ
  have hbd := supp_corollary3_1_repaired_union_bound (π κ) (by decide)
    (⊤ : SimpleGraph (Fin 3)) hf_skew
  rw [Fintype.card_fin, Nat.choose_self, Nat.cast_one, one_mul] at hbd
  have hne2 : (3 * (π κ).prod (π κ) {p : Ω × Ω | f p.1 p.2 = 0}) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  simpa [Set.compl_ofPred, ENNReal.toReal_add (measure_ne_top _ _) hne2, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hne2⟩) hbd

/-- **Supplementary Lemma 4 (strict)** (`main.tex:1035-1056`): `Pr{‖F_c‖^2 < α(κ)} → 1` and
`Pr{‖F‖^2 > 3 α(κ)} → 1` imply `Pr{G(X,f,E) strictly transitive} → 1`. -/
theorem supp_lemma4_prob_transitive_of_separator_strict {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] (G : SimpleGraph V) (π : ℝ → Measure Ω)
    (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) {f : Ω → Ω → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f)) (α : ℝ → ℝ)
    (hFc : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 < α κ}).toReal)
      (𝓝[>] 0) (𝓝 1))
    (hF : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ)
      {X | IsStrictTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (supp_lemma4_prob_transitive_of_separator G π hprob hf_skew hf_meas α hFc hF)
    tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun κ hκ ↦ by
      have := hprob κ hκ
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun _ h ↦ h.isStrictTransitiveNetwork))
    (eventually_nhdsWithin_of_forall fun κ hκ ↦ by
      have := hprob κ hκ; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one]))

end SuppLemma4

end Papers.arxiv_2402_06005
