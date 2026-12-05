module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, Shay Sadovsky,
   "A refinement of the \v{S}id\'ak-Khatri inequality and a strong Gaussian correlation
   conjecture", arXiv:2407.15684, https://arxiv.org/abs/2407.15684. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, and Shay Sadovsky,
"A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture",
arXiv:2407.15684 (v1), https://arxiv.org/abs/2407.15684. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_15684/README.md.
-/

public import PaperLib.Probability.GaussianCorrelation.Tehranchi
public import Papers.arxiv_2407_15684.Defs

import PaperLib.Probability.GaussianCorrelation.Anderson
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Product-Space Lifting and the Geometric Refined Šidák–Khatri Inequality

Formalization of Section 1 (`Theorem 3`) and Section 3.1 (`Lemma 9`, `Remarks 11`) of Assouline,
Chor, and Sadovsky, *A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation
conjecture* (`arXiv:2407.15684v1`):

1. **Product-space lifting lemma (`\label{lem:lift}` and Remarks 11)**:
   proves via Tonelli's theorem and the layer-cake representation on `(E₁ × E₂, μ₁.prod μ₂)` that
   if every positive superlevel set `{s | z ≤ μ₂ (Prod.mk s ⁻¹' K)}` (`0 < z`) satisfies either the
   convex-hull Šidák inequality or Tehranchi's Minkowski-sum inequality with `T₁`, then `K` and
   `T₁ ×ˢ Set.univ` satisfy the corresponding inequality in `E₁ × E₂`, and specializes to
   `stdGaussian (EuclideanSpace ℝ (Fin d))` via canonical orthogonal splitting. Also records the
   boundary witness `not_convexHull_product_eq_disk_slab` showing why
   `closure (convexHull ℝ (K ∪ T))` rather than literal `convexHull ℝ (K ∪ T)` equals the product
   with `E₂`.
2. **Geometric refined Šidák–Khatri inequality**:
   proves via Prékopa–Leindler log-concavity of Gaussian fiber measures
   (`Convex.logConcave_measure_preimage_prodMk`) and the one-dimensional base case that for any
   origin-symmetric convex set `K` (and in particular any compact origin-symmetric convex body) and
   any symmetric slab `T = {x | |⟪x, u⟫| ≤ 1}` in `EuclideanSpace ℝ (Fin d)` or any
   finite-dimensional real inner product space `E`,
   `γ(K) * γ(T) ≤ γ(convexHull ℝ (K ∪ T)) * γ(K ∩ T)`.

## Main declarations

- `lift_convexHull_of_prodMeasure`, `lift_add_of_prodMeasure`,
  `stdGaussian_lift_convexHull_slab`, `stdGaussian_lift_add_slab`,
  `not_convexHull_product_eq_disk_slab`
- `stdGaussian_mul_le_convexHull_union_mul_inter_slab`,
  `stdGaussian_mul_le_convexHull_union_mul_inter_slab_of_isCompact`,
  `stdGaussian_mul_le_convexHull_union_mul_inter_slab_inner`

## Source correspondence

- Source file: `Arxiv-Note.tex` (`arXiv:2407.15684v1`)
  - Lemma 9 (`\label{lem:lift}`, lines 383–389 and 431–448) and Remarks 11 (lines 450–456):
    `lift_convexHull_of_prodMeasure`, `lift_add_of_prodMeasure`,
    `stdGaussian_lift_convexHull_slab`, `stdGaussian_lift_add_slab`
  - Theorem 3 (`\label{thm:slab}`, lines 278–283 and 391–393):
    `stdGaussian_mul_le_convexHull_union_mul_inter_slab`,
    `stdGaussian_mul_le_convexHull_union_mul_inter_slab_of_isCompact`,
    `stdGaussian_mul_le_convexHull_union_mul_inter_slab_inner`

## Formalization Notes

- In `Arxiv-Note.tex` (`arXiv:2407.15684v1`), line 432 (within the
  proof of Lemma 9), the proof writes
  `\conv\{K \cup T\} = \pi_1(\conv\{K \cup T\}) \times \RR^{d_2}` as an equality of sets for
  $T = T_1 \times \RR^{d_2}$. As witnessed in `not_convexHull_product_eq_disk_slab` (for the unit
  disk $K = \overline{B}(0, 1) \subseteq \mathbb{R}^2$ and slab
  $T = [-1/2, 1/2] \times \mathbb{R}$),
  boundary fibers over $\partial(\conv(\pi_1(K) \cup T_1))$ can be proper subsets of
  $\mathbb{R}^{d_2}$; however, their topological closures coincide,
  $\overline{\conv(K \cup T)} =
    \overline{\conv(\pi_1(K) \cup T_1)} \times \mathbb{R}^{d_2}$,
  so their Gaussian measures $\gamma_d$ are identical by convex frontier regularity.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2407_15684

/-! ### 1. Product-Space Lifting Lemma (`\label{lem:lift}` and Remarks 10) -/

section ProductLifting

private lemma closure_convexHull_union_prod_univ
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (K : Set (E₁ × E₂)) {T₁ : Set E₁} (hT₁_ne : T₁.Nonempty) :
    closure (convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂)))) =
      closure (convexHull ℝ (Prod.fst '' K ∪ T₁)) ×ˢ (Set.univ : Set E₂) := by
  apply Subset.antisymm
  · have hsub : K ∪ (T₁ ×ˢ (Set.univ : Set E₂)) ⊆
        closure (convexHull ℝ (Prod.fst '' K ∪ T₁)) ×ˢ (Set.univ : Set E₂) := by
      rintro ⟨s, y⟩ (hK | ⟨hs, _⟩)
      · exact ⟨subset_closure (subset_convexHull ℝ _ (Or.inl ⟨(s, y), hK, rfl⟩)), trivial⟩
      · exact ⟨subset_closure (subset_convexHull ℝ _ (Or.inr hs)), trivial⟩
    have hcl : IsClosed (closure (convexHull ℝ (Prod.fst '' K ∪ T₁)) ×ˢ (Set.univ : Set E₂)) :=
      isClosed_closure.prod isClosed_univ
    have hconv : Convex ℝ (closure (convexHull ℝ (Prod.fst '' K ∪ T₁)) ×ˢ (Set.univ : Set E₂)) :=
      (convex_convexHull ℝ _).closure.prod convex_univ
    exact hcl.closure_subset_iff.mpr (convexHull_min hsub hconv)
  · have hinner : ∀ (s₀ : E₁) (y : E₂), s₀ ∈ convexHull ℝ (Prod.fst '' K ∪ T₁) →
        (s₀, y) ∈ closure (convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂)))) := by
      intro s₀ y hs₀
      rw [convexHull_eq] at hs₀
      rcases hs₀ with ⟨ι, t, w, z, hw₀, hw₁, hz, rfl⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁]
      have hex : ∀ i : ι, ∃ p : E₁ × E₂,
          p.1 = z i ∧ (i ∈ t → p ∈ K ∪ (T₁ ×ˢ (Set.univ : Set E₂))) := by
        intro i
        by_cases hi : i ∈ t
        · rcases hz i hi with ⟨p, hpK, hpfst⟩ | hzT
          · exact ⟨p, hpfst, fun _ ↦ Or.inl hpK⟩
          · exact ⟨(z i, 0), rfl, fun _ ↦ Or.inr ⟨hzT, trivial⟩⟩
        · exact ⟨(z i, 0), rfl, fun h ↦ absurd h hi⟩
      choose p hp_fst hp_mem using hex
      let base : E₁ × E₂ := ∑ i ∈ t, w i • p i
      have hbase_mem : base ∈ convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂))) := by
        rw [convexHull_eq]
        exact ⟨ι, t, w, p, hw₀, hw₁, hp_mem, Finset.centerMass_eq_of_sum_1 _ _ hw₁⟩
      have hbase_fst : base.1 = ∑ i ∈ t, w i • z i := by
        simp only [base, Prod.fst_sum, Prod.smul_fst, hp_fst]
      obtain ⟨t₀, ht₀⟩ := hT₁_ne
      rw [mem_closure_iff_seq_limit]
      let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by
        dsimp only [ε]
        positivity
      have hε_lt : ∀ n : ℕ, ε n < 1 := fun n ↦ by
        dsimp only [ε]
        rw [div_lt_one (by positivity)]
        linarith
      let seq : ℕ → E₁ × E₂ := fun n ↦
        ((1 - ε n) • (∑ i ∈ t, w i • z i) + ε n • t₀, y)
      refine ⟨seq, fun n ↦ ?_, ?_⟩
      · let q : E₁ × E₂ := (t₀, (ε n)⁻¹ • (y - (1 - ε n) • base.2))
        have hq_mem : q ∈ convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂))) :=
          subset_convexHull ℝ _ (Or.inr ⟨ht₀, trivial⟩)
        have hcomb : (1 - ε n) • base + ε n • q = seq n := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, hbase_fst, q, seq]
          · simp only [Prod.snd_add, Prod.smul_snd, q, seq]
            have hne : ε n ≠ 0 := (hε_pos n).ne'
            rw [smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
        rw [← hcomb]
        exact (convex_convexHull ℝ _).starConvex hbase_mem hq_mem
          (sub_nonneg.mpr (hε_lt n).le) (hε_pos n).le (sub_add_cancel 1 (ε n))
      · have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
          have hcomp : ε = (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
            ext n
            simp only [ε, Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          rw [hcomp]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun n ↦ (1 - ε n) • (∑ i ∈ t, w i • z i) + ε n • t₀)
            atTop (𝓝 ((1 - (0 : ℝ)) • (∑ i ∈ t, w i • z i) + (0 : ℝ) • t₀)) :=
          ((tendsto_const_nhds.sub hε_tendsto).smul tendsto_const_nhds).add
            (hε_tendsto.smul tendsto_const_nhds)
        have h1' : Tendsto (fun n ↦ (1 - ε n) • (∑ i ∈ t, w i • z i) + ε n • t₀)
            atTop (𝓝 (∑ i ∈ t, w i • z i)) := by
          simpa [one_smul, zero_smul] using h1
        exact h1'.prodMk_nhds tendsto_const_nhds
    rintro ⟨s, y⟩ ⟨hs, _⟩
    let S_y : Set E₁ :=
      {s₀ : E₁ | (s₀, y) ∈ closure (convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂))))}
    have hSy_closed : IsClosed S_y :=
      isClosed_closure.preimage (continuous_id.prodMk continuous_const)
    have hSy_sub : convexHull ℝ (Prod.fst '' K ∪ T₁) ⊆ S_y := fun s₀ hs₀ ↦ hinner s₀ y hs₀
    exact hSy_closed.closure_subset_iff.mpr hSy_sub hs

private lemma lintegral_eq_lintegral_Ioi_meas_le_of_le_one
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf_meas : Measurable f) (hf_le : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ = ∫⁻ z in Ioi (0 : ℝ), μ {x | ENNReal.ofReal z ≤ f x} := by
  have hfin : ∀ x, f x ≠ ⊤ := fun x ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hf_le x)
  have heq : f = fun x ↦ ENNReal.ofReal (f x).toReal := by
    ext x
    exact (ENNReal.ofReal_toReal (hfin x)).symm
  conv_lhs => rw [heq]
  rw [lintegral_eq_lintegral_meas_le μ (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hf_meas.ennreal_toReal.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  exact (ENNReal.ofReal_le_iff_le_toReal (hfin x)).symm

/-- **Product-space convex-hull lifting lemma** (`\label{lem:lift}` and `Remarks` at lines 450–456):
for any product probability measure `μ₁.prod μ₂` on `E₁ × E₂`, measurable `K : Set (E₁ × E₂)`, and
measurable convex `T₁ : Set E₁` whose convex-hull unions have null frontiers, if every positive
superlevel set `{s | z ≤ μ₂ (Prod.mk s ⁻¹' K)}` (`0 < z`) satisfies the geometric Šidák inequality
with `T₁` under `μ₁`, then `K` and `T₁ ×ˢ Set.univ` satisfy it under `μ₁.prod μ₂`. -/
theorem lift_convexHull_of_prodMeasure
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [MeasurableSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [MeasurableSpace E₂]
    (μ₁ : Measure E₁) (μ₂ : Measure E₂)
    [IsProbabilityMeasure μ₂]
    {K : Set (E₁ × E₂)} (hK_meas : MeasurableSet K)
    {T₁ : Set E₁} (hT₁_meas : MeasurableSet T₁) (_hT₁_conv : Convex ℝ T₁)
    (hfront₁ : μ₁ (frontier (convexHull ℝ (Prod.fst '' K ∪ T₁))) = 0)
    (hfront : (μ₁.prod μ₂) (frontier (convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂))))) = 0)
    (hslice : ∀ z : NNReal, 0 < z →
      let Sz : Set E₁ := {s | (z : ℝ≥0∞) ≤ μ₂ (Prod.mk s ⁻¹' K)}
      μ₁ Sz * μ₁ T₁ ≤ μ₁ (convexHull ℝ (Sz ∪ T₁)) * μ₁ (Sz ∩ T₁)) :
    (μ₁.prod μ₂) K * (μ₁.prod μ₂) (T₁ ×ˢ (Set.univ : Set E₂)) ≤
      (μ₁.prod μ₂) (convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂)))) *
        (μ₁.prod μ₂) (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) := by
  by_cases hT₁_ne : T₁.Nonempty
  · let f : E₁ → ℝ≥0∞ := fun s ↦ μ₂ (Prod.mk s ⁻¹' K)
    have hf_meas : Measurable f := measurable_measure_prodMk_left hK_meas
    have hf_le : ∀ s, f s ≤ 1 := fun _ ↦ prob_le_one
    have hμT : (μ₁.prod μ₂) (T₁ ×ˢ (Set.univ : Set E₂)) = μ₁ T₁ := by
      rw [Measure.prod_prod, measure_univ, mul_one]
    have hμHull : (μ₁.prod μ₂) (convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set E₂)))) =
        μ₁ (convexHull ℝ (Prod.fst '' K ∪ T₁)) := by
      rw [← measure_closure_of_null_frontier hfront,
        closure_convexHull_union_prod_univ K hT₁_ne, Measure.prod_prod,
        measure_univ, mul_one, measure_closure_of_null_frontier hfront₁]
    have hμK : (μ₁.prod μ₂) K = ∫⁻ z in Ioi (0 : ℝ), μ₁ {s | ENNReal.ofReal z ≤ f s} := by
      rw [Measure.prod_apply hK_meas]
      exact lintegral_eq_lintegral_Ioi_meas_le_of_le_one μ₁ hf_meas hf_le
    have hμKT : (μ₁.prod μ₂) (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) =
        ∫⁻ z in Ioi (0 : ℝ), μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁) := by
      have hmeas : MeasurableSet (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) :=
        hK_meas.inter (hT₁_meas.prod MeasurableSet.univ)
      have hsec : ∀ s : E₁, μ₂ (Prod.mk s ⁻¹' (K ∩ (T₁ ×ˢ (Set.univ : Set E₂)))) =
          T₁.indicator f s := fun s ↦ by
        by_cases hs : s ∈ T₁
        · have hpre : Prod.mk s ⁻¹' (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) = Prod.mk s ⁻¹' K := by
            ext y
            simp [hs]
          simp [hs, f, hpre]
        · have hpre : Prod.mk s ⁻¹' (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) = ∅ := by
            ext y
            simp [hs]
          simp [hs, hpre]
      rw [Measure.prod_apply hmeas]
      simp_rw [hsec]
      rw [lintegral_eq_lintegral_Ioi_meas_le_of_le_one μ₁ (hf_meas.indicator hT₁_meas)
        (fun s ↦ (Set.indicator_le_self T₁ f s).trans (hf_le s))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      congr 1
      ext s
      simp only [mem_ofPred_eq, mem_inter_iff]
      by_cases hs : s ∈ T₁ <;> simp [hs, (ENNReal.ofReal_pos.mpr hz).not_ge]
    have hmeas_sup : Measurable (fun z : ℝ ↦ μ₁ {s | ENNReal.ofReal z ≤ f s}) := by
      have heq : (fun z : ℝ ↦ μ₁ {s | ENNReal.ofReal z ≤ f s}) =
          fun z : ℝ ↦ μ₁ {s | z ≤ (f s).toReal} := by
        ext z
        by_cases hz : 0 ≤ z
        · congr 1
          ext s
          have hfin : f s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf_le s)
          simp only [mem_ofPred_eq]
          exact ENNReal.ofReal_le_iff_le_toReal hfin
        · push Not at hz
          have h1 : {s | ENNReal.ofReal z ≤ f s} = Set.univ := by
            ext s
            simp [ENNReal.ofReal_of_nonpos hz.le]
          have h2 : {s | z ≤ (f s).toReal} = Set.univ := by
            ext s
            simp [hz.le.trans ENNReal.toReal_nonneg]
          rw [h1, h2]
      rw [heq]
      exact Antitone.measurable fun a b hab ↦ measure_mono fun s hs ↦ hab.trans hs
    have hmeas_inter : Measurable (fun z : ℝ ↦ μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁)) := by
      have heq : (fun z : ℝ ↦ μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁)) =
          fun z : ℝ ↦ (μ₁.restrict T₁) {s | ENNReal.ofReal z ≤ f s} := funext fun z ↦ by
        rw [Measure.restrict_apply' hT₁_meas]
      rw [heq]
      have heq2 : (fun z : ℝ ↦ (μ₁.restrict T₁) {s | ENNReal.ofReal z ≤ f s}) =
          fun z : ℝ ↦ (μ₁.restrict T₁) {s | z ≤ (f s).toReal} := by
        ext z
        by_cases hz : 0 ≤ z
        · congr 1
          ext s
          have hfin : f s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf_le s)
          simp only [mem_ofPred_eq]
          exact ENNReal.ofReal_le_iff_le_toReal hfin
        · push Not at hz
          have h1 : {s | ENNReal.ofReal z ≤ f s} = Set.univ := by
            ext s
            simp [ENNReal.ofReal_of_nonpos hz.le]
          have h2 : {s | z ≤ (f s).toReal} = Set.univ := by
            ext s
            simp [hz.le.trans ENNReal.toReal_nonneg]
          rw [h1, h2]
      rw [heq2]
      exact Antitone.measurable fun a b hab ↦ measure_mono fun s hs ↦ hab.trans hs
    rw [hμT, hμHull, hμK, hμKT, ← lintegral_mul_const _ hmeas_sup,
      ← lintegral_const_mul _ hmeas_inter]
    refine setLIntegral_mono' measurableSet_Ioi fun z hz ↦ ?_
    have hz_pos : 0 < Real.toNNReal z := Real.toNNReal_pos.mpr hz
    have hSz_eq : {s | ENNReal.ofReal z ≤ f s} =
        {s | ((Real.toNNReal z : NNReal) : ℝ≥0∞) ≤ f s} := rfl
    have hSz_sub : {s | ENNReal.ofReal z ≤ f s} ⊆ Prod.fst '' K := by
      intro s hs
      by_contra hnot
      have hempty : Prod.mk s ⁻¹' K = ∅ := by
        ext y
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hy
        exact hnot ⟨(s, y), hy, rfl⟩
      have hf0 : f s = 0 := by simp [f, hempty]
      rw [mem_ofPred_eq, hf0] at hs
      exact not_lt_of_ge hs (ENNReal.ofReal_pos.mpr hz)
    have hhull_mono : μ₁ (convexHull ℝ ({s | ENNReal.ofReal z ≤ f s} ∪ T₁)) ≤
        μ₁ (convexHull ℝ (Prod.fst '' K ∪ T₁)) :=
      measure_mono (convexHull_mono (Set.union_subset_union_left (t := T₁) hSz_sub))
    calc
      μ₁ {s | ENNReal.ofReal z ≤ f s} * μ₁ T₁
          ≤ μ₁ (convexHull ℝ ({s | ENNReal.ofReal z ≤ f s} ∪ T₁)) *
              μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁) := by
            simpa only [hSz_eq] using hslice (Real.toNNReal z) hz_pos
      _ ≤ μ₁ (convexHull ℝ (Prod.fst '' K ∪ T₁)) *
            μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁) :=
          mul_le_mul_left hhull_mono _
  · rw [Set.not_nonempty_iff_eq_empty] at hT₁_ne
    simp [hT₁_ne]

/-- **Product-space Minkowski-sum lifting lemma** (`Remarks` at lines 450–456, second bullet):
if every positive superlevel set `{s | z ≤ μ₂ (Prod.mk s ⁻¹' K)}` (`0 < z`) satisfies Tehranchi's
Minkowski-sum inequality with `T₁` under `μ₁`, then `K` and `T₁ ×ˢ Set.univ` satisfy Tehranchi's
inequality under `μ₁.prod μ₂` (without requiring measurability of `K + (T₁ ×ˢ Set.univ)`). -/
theorem lift_add_of_prodMeasure
    {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ₁ : Measure E₁) (μ₂ : Measure E₂)
    [IsProbabilityMeasure μ₂]
    {K : Set (E₁ × E₂)} (hK_meas : MeasurableSet K)
    {T₁ : Set E₁} (hT₁_meas : MeasurableSet T₁)
    (hslice : ∀ z : NNReal, 0 < z →
      let Sz : Set E₁ := {s | (z : ℝ≥0∞) ≤ μ₂ (Prod.mk s ⁻¹' K)}
      μ₁ Sz * μ₁ T₁ ≤ μ₁ (Sz + T₁) * μ₁ (Sz ∩ T₁)) :
    (μ₁.prod μ₂) K * (μ₁.prod μ₂) (T₁ ×ˢ (Set.univ : Set E₂)) ≤
      (μ₁.prod μ₂) (K + (T₁ ×ˢ (Set.univ : Set E₂))) *
        (μ₁.prod μ₂) (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) := by
  by_cases hT₁_ne : T₁.Nonempty
  · let f : E₁ → ℝ≥0∞ := fun s ↦ μ₂ (Prod.mk s ⁻¹' K)
    have hf_meas : Measurable f := measurable_measure_prodMk_left hK_meas
    have hf_le : ∀ s, f s ≤ 1 := fun _ ↦ prob_le_one
    have hμT : (μ₁.prod μ₂) (T₁ ×ˢ (Set.univ : Set E₂)) = μ₁ T₁ := by
      rw [Measure.prod_prod, measure_univ, mul_one]
    have hadd_eq : K + (T₁ ×ˢ (Set.univ : Set E₂)) =
        (Prod.fst '' K + T₁) ×ˢ (Set.univ : Set E₂) := by
      ext ⟨s, y⟩
      simp only [Set.mem_add, Set.mem_prod, Set.mem_univ, and_true, Set.mem_image, Prod.exists]
      constructor
      · rintro ⟨x₁, x₂, hxK, t₁, t₂, ht₁, hsum⟩
        have hs : x₁ + t₁ = s := congrArg Prod.fst hsum
        exact ⟨x₁, ⟨x₁, x₂, hxK, rfl⟩, t₁, ht₁, hs⟩
      · rintro ⟨x₁, ⟨a, b, habK, rfl⟩, t₁, ht₁, rfl⟩
        exact ⟨a, b, habK, t₁, y - b, ht₁, Prod.ext rfl (add_sub_cancel b y)⟩
    have hμK : (μ₁.prod μ₂) K = ∫⁻ z in Ioi (0 : ℝ), μ₁ {s | ENNReal.ofReal z ≤ f s} := by
      rw [Measure.prod_apply hK_meas]
      exact lintegral_eq_lintegral_Ioi_meas_le_of_le_one μ₁ hf_meas hf_le
    have hμKT : (μ₁.prod μ₂) (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) =
        ∫⁻ z in Ioi (0 : ℝ), μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁) := by
      have hmeas : MeasurableSet (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) :=
        hK_meas.inter (hT₁_meas.prod MeasurableSet.univ)
      have hsec : ∀ s : E₁, μ₂ (Prod.mk s ⁻¹' (K ∩ (T₁ ×ˢ (Set.univ : Set E₂)))) =
          T₁.indicator f s := fun s ↦ by
        by_cases hs : s ∈ T₁
        · have hpre : Prod.mk s ⁻¹' (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) = Prod.mk s ⁻¹' K := by
            ext y
            simp [hs]
          simp [hs, f, hpre]
        · have hpre : Prod.mk s ⁻¹' (K ∩ (T₁ ×ˢ (Set.univ : Set E₂))) = ∅ := by
            ext y
            simp [hs]
          simp [hs, hpre]
      rw [Measure.prod_apply hmeas]
      simp_rw [hsec]
      rw [lintegral_eq_lintegral_Ioi_meas_le_of_le_one μ₁ (hf_meas.indicator hT₁_meas)
        (fun s ↦ (Set.indicator_le_self T₁ f s).trans (hf_le s))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      congr 1
      ext s
      simp only [mem_ofPred_eq, mem_inter_iff]
      by_cases hs : s ∈ T₁ <;> simp [hs, (ENNReal.ofReal_pos.mpr hz).not_ge]
    have hmeas_sup : Measurable (fun z : ℝ ↦ μ₁ {s | ENNReal.ofReal z ≤ f s}) := by
      have heq : (fun z : ℝ ↦ μ₁ {s | ENNReal.ofReal z ≤ f s}) =
          fun z : ℝ ↦ μ₁ {s | z ≤ (f s).toReal} := by
        ext z
        by_cases hz : 0 ≤ z
        · congr 1
          ext s
          have hfin : f s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf_le s)
          simp only [mem_ofPred_eq]
          exact ENNReal.ofReal_le_iff_le_toReal hfin
        · push Not at hz
          have h1 : {s | ENNReal.ofReal z ≤ f s} = Set.univ := by
            ext s
            simp [ENNReal.ofReal_of_nonpos hz.le]
          have h2 : {s | z ≤ (f s).toReal} = Set.univ := by
            ext s
            simp [hz.le.trans ENNReal.toReal_nonneg]
          rw [h1, h2]
      rw [heq]
      exact Antitone.measurable fun a b hab ↦ measure_mono fun s hs ↦ hab.trans hs
    have hmeas_inter : Measurable (fun z : ℝ ↦ μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁)) := by
      have heq : (fun z : ℝ ↦ μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁)) =
          fun z : ℝ ↦ (μ₁.restrict T₁) {s | ENNReal.ofReal z ≤ f s} := funext fun z ↦ by
        rw [Measure.restrict_apply' hT₁_meas]
      rw [heq]
      have heq2 : (fun z : ℝ ↦ (μ₁.restrict T₁) {s | ENNReal.ofReal z ≤ f s}) =
          fun z : ℝ ↦ (μ₁.restrict T₁) {s | z ≤ (f s).toReal} := by
        ext z
        by_cases hz : 0 ≤ z
        · congr 1
          ext s
          have hfin : f s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf_le s)
          simp only [mem_ofPred_eq]
          exact ENNReal.ofReal_le_iff_le_toReal hfin
        · push Not at hz
          have h1 : {s | ENNReal.ofReal z ≤ f s} = Set.univ := by
            ext s
            simp [ENNReal.ofReal_of_nonpos hz.le]
          have h2 : {s | z ≤ (f s).toReal} = Set.univ := by
            ext s
            simp [hz.le.trans ENNReal.toReal_nonneg]
          rw [h1, h2]
      rw [heq2]
      exact Antitone.measurable fun a b hab ↦ measure_mono fun s hs ↦ hab.trans hs
    rw [hμT, hadd_eq, Measure.prod_prod, measure_univ, mul_one, hμK, hμKT,
      ← lintegral_mul_const _ hmeas_sup, ← lintegral_const_mul _ hmeas_inter]
    refine setLIntegral_mono' measurableSet_Ioi fun z hz ↦ ?_
    have hz_pos : 0 < Real.toNNReal z := Real.toNNReal_pos.mpr hz
    have hSz_eq : {s | ENNReal.ofReal z ≤ f s} =
        {s | ((Real.toNNReal z : NNReal) : ℝ≥0∞) ≤ f s} := rfl
    have hSz_sub : {s | ENNReal.ofReal z ≤ f s} ⊆ Prod.fst '' K := by
      intro s hs
      by_contra hnot
      have hempty : Prod.mk s ⁻¹' K = ∅ := by
        ext y
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hy
        exact hnot ⟨(s, y), hy, rfl⟩
      have hf0 : f s = 0 := by simp [f, hempty]
      rw [mem_ofPred_eq, hf0] at hs
      exact not_lt_of_ge hs (ENNReal.ofReal_pos.mpr hz)
    have hadd_mono : μ₁ ({s | ENNReal.ofReal z ≤ f s} + T₁) ≤ μ₁ (Prod.fst '' K + T₁) :=
      measure_mono (Set.add_subset_add_right hSz_sub)
    calc
      μ₁ {s | ENNReal.ofReal z ≤ f s} * μ₁ T₁
          ≤ μ₁ ({s | ENNReal.ofReal z ≤ f s} + T₁) *
              μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁) := by
            simpa only [hSz_eq] using hslice (Real.toNNReal z) hz_pos
      _ ≤ μ₁ (Prod.fst '' K + T₁) * μ₁ ({s | ENNReal.ofReal z ≤ f s} ∩ T₁) :=
          mul_le_mul_left hadd_mono _
  · rw [Set.not_nonempty_iff_eq_empty] at hT₁_ne
    simp [hT₁_ne]

/-- **Standard Gaussian Euclidean lifting lemma for convex hulls**: on
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)` equipped with `γ_{d₁} ⊗ γ_{d₂}`, if
`K` and `T₁` are convex and for every `z > 0` the superlevel set
`{s ∈ Prod.fst '' closure K | z ≤ γ_{d₂}(Prod.mk s ⁻¹' closure K)}` and `T₁` satisfy the
convex-hull Šidák inequality under `γ_{d₁}`, then `K` and `T₁ ×ˢ Set.univ` satisfy it. -/
private def splitLin (d₁ d₂ : ℕ) : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) where
  toFun z :=
    (WithLp.toLp 2 fun j : Fin d₁ ↦ z (Fin.castAdd d₂ j),
     WithLp.toLp 2 fun j : Fin d₂ ↦ z (Fin.natAdd d₁ j))
  map_add' _ _ := by ext j <;> rfl
  map_smul' _ _ := by ext j <;> rfl
  invFun p := WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
  left_inv z := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext j
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma continuous_splitLin (d₁ d₂ : ℕ) : Continuous (splitLin d₁ d₂) := by
  refine Continuous.prodMk ?_ ?_
  · exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Fin.castAdd d₂ j))
  · exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Fin.natAdd d₁ j))

private lemma continuous_splitLin_symm (d₁ d₂ : ℕ) : Continuous (splitLin d₁ d₂).symm := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]
    exact (PiLp.continuous_apply 2 _ j).comp continuous_fst
  · simp only [Fin.append_right]
    exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

private def splitMeas (d₁ d₂ : ℕ) : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ᵐ
    EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) where
  toEquiv := (splitLin d₁ d₂).toEquiv
  measurable_toFun := (continuous_splitLin d₁ d₂).measurable
  measurable_invFun := (continuous_splitLin_symm d₁ d₂).measurable

private lemma measurePreserving_finAppend_gaussian (d₁ d₂ : ℕ) :
    MeasurePreserving (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Fin.append p.1 p.2)
      ((Measure.pi fun _ : Fin d₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d₂ ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Fin (d₁ + d₂) ↦ gaussianReal 0 1) := by
  have hmeas : Measurable (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Fin.append p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i.1 < d₁
    · let j : Fin d₁ := ⟨i.1, hi⟩
      have hij : i = Fin.castAdd d₂ j := Fin.ext rfl
      have heq : (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Fin.append p.1 p.2 i) =
          (fun f : Fin d₁ → ℝ ↦ f j) ∘ Prod.fst := by
        ext p
        rw [hij]
        exact Fin.append_left p.1 p.2 j
      rw [heq]
      exact (measurable_pi_apply j).comp measurable_fst
    · let j : Fin d₂ := ⟨i.1 - d₁, by omega⟩
      have hij : i = Fin.natAdd d₁ j :=
        Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp hi)).symm
      have heq : (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Fin.append p.1 p.2 i) =
          (fun f : Fin d₂ → ℝ ↦ f j) ∘ Prod.snd := by
        ext p
        rw [hij]
        exact Fin.append_right p.1 p.2 j
      rw [heq]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Fin.append p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : Fin d₁ ↦ s (Fin.castAdd d₂ j)) ×ˢ
        (Set.univ.pi fun j : Fin d₂ ↦ s (Fin.natAdd d₁ j)) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · simpa [Fin.append_left] using h (Fin.castAdd d₂ j)
      · simpa [Fin.append_right] using h (Fin.natAdd d₁ j)
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa [Fin.append_left] using h1 j
      · simpa [Fin.append_right] using h2 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private lemma measurePreserving_splitMeas_symm (d₁ d₂ : ℕ) :
    MeasurePreserving (splitMeas d₁ d₂).symm
      ((stdGaussian (EuclideanSpace ℝ (Fin d₁))).prod (stdGaussian (EuclideanSpace ℝ (Fin d₂))))
      (stdGaussian (EuclideanSpace ℝ (Fin (d₁ + d₂)))) := by
  let γ₁ := stdGaussian (EuclideanSpace ℝ (Fin d₁))
  let γ₂ := stdGaussian (EuclideanSpace ℝ (Fin d₂))
  have h1 : γ₁ = (Measure.pi fun _ : Fin d₁ ↦ gaussianReal 0 1).map
      (WithLp.toLp 2 : (Fin d₁ → ℝ) → EuclideanSpace ℝ (Fin d₁)) :=
    map_pi_eq_stdGaussian.symm
  have h2 : γ₂ = (Measure.pi fun _ : Fin d₂ ↦ gaussianReal 0 1).map
      (WithLp.toLp 2 : (Fin d₂ → ℝ) → EuclideanSpace ℝ (Fin d₂)) :=
    map_pi_eq_stdGaussian.symm
  have hprod_map : (γ₁.prod γ₂) =
      ((Measure.pi fun _ : Fin d₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d₂ ↦ gaussianReal 0 1)).map
        (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) := by
    rw [h1, h2, Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)]
  have happend_mp := measurePreserving_finAppend_gaussian d₁ d₂
  have hcomp : ((splitMeas d₁ d₂).symm : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →
        EuclideanSpace ℝ (Fin (d₁ + d₂))) ∘
      Prod.map (WithLp.toLp 2) (WithLp.toLp 2) =
      (WithLp.toLp 2 : (Fin (d₁ + d₂) → ℝ) → EuclideanSpace ℝ (Fin (d₁ + d₂))) ∘
      (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Fin.append p.1 p.2) := by
    ext p i
    rfl
  refine ⟨(splitMeas d₁ d₂).symm.measurable, ?_⟩
  rw [hprod_map, Measure.map_map (splitMeas d₁ d₂).symm.measurable
    ((WithLp.measurable_toLp 2 _).prodMap (WithLp.measurable_toLp 2 _)), hcomp,
    ← Measure.map_map (WithLp.measurable_toLp 2 _) happend_mp.measurable,
    happend_mp.map_eq, map_pi_eq_stdGaussian]

private lemma measurePreserving_splitMeas (d₁ d₂ : ℕ) :
    MeasurePreserving (splitMeas d₁ d₂)
      (stdGaussian (EuclideanSpace ℝ (Fin (d₁ + d₂))))
      ((stdGaussian (EuclideanSpace ℝ (Fin d₁))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d₂)))) := by
  refine ⟨(splitMeas d₁ d₂).measurable, ?_⟩
  rw [← (measurePreserving_splitMeas_symm d₁ d₂).map_eq,
    Measure.map_map (splitMeas d₁ d₂).measurable (splitMeas d₁ d₂).symm.measurable]
  have hid : ((splitMeas d₁ d₂ : _ → _) ∘ ((splitMeas d₁ d₂).symm : _ → _)) = id := by
    ext p <;> simp [splitMeas, splitLin]
  rw [hid, Measure.map_id]

private lemma stdGaussian_prod_eq_image_symm (d₁ d₂ : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d₁))).prod (stdGaussian (EuclideanSpace ℝ (Fin d₂)))) S =
      stdGaussian (EuclideanSpace ℝ (Fin (d₁ + d₂))) ((splitLin d₁ d₂).symm '' S) := by
  have hpre : (splitMeas d₁ d₂).symm ⁻¹' ((splitLin d₁ d₂).symm '' S) = S :=
    (splitLin d₁ d₂).symm.toEquiv.preimage_image S
  have hmap : Measure.map (splitMeas d₁ d₂).symm
      ((stdGaussian (EuclideanSpace ℝ (Fin d₁))).prod (stdGaussian (EuclideanSpace ℝ (Fin d₂)))) =
      stdGaussian (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
    (measurePreserving_splitMeas_symm d₁ d₂).map_eq
  calc
    ((stdGaussian (EuclideanSpace ℝ (Fin d₁))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d₂)))) S
        = ((stdGaussian (EuclideanSpace ℝ (Fin d₁))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d₂))))
            ((splitMeas d₁ d₂).symm ⁻¹' ((splitLin d₁ d₂).symm '' S)) := by rw [hpre]
    _ = (Measure.map (splitMeas d₁ d₂).symm
          ((stdGaussian (EuclideanSpace ℝ (Fin d₁))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d₂)))))
          ((splitLin d₁ d₂).symm '' S) :=
        (MeasurableEquiv.map_apply (splitMeas d₁ d₂).symm ((splitLin d₁ d₂).symm '' S)).symm
    _ = stdGaussian (EuclideanSpace ℝ (Fin (d₁ + d₂))) ((splitLin d₁ d₂).symm '' S) := by
        rw [hmap]

private lemma image_closure_splitLin_symm (d₁ d₂ : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))) :
    (splitLin d₁ d₂).symm '' closure S = closure ((splitLin d₁ d₂).symm '' S) := by
  let h : (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₜ
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    { toEquiv := (splitLin d₁ d₂).symm.toEquiv
      continuous_toFun := continuous_splitLin_symm d₁ d₂
      continuous_invFun := continuous_splitLin d₁ d₂ }
  exact h.image_closure S

private lemma image_frontier_splitLin_symm (d₁ d₂ : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))) :
    (splitLin d₁ d₂).symm '' frontier S = frontier ((splitLin d₁ d₂).symm '' S) := by
  let h : (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₜ
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    { toEquiv := (splitLin d₁ d₂).symm.toEquiv
      continuous_toFun := continuous_splitLin_symm d₁ d₂
      continuous_invFun := continuous_splitLin d₁ d₂ }
  exact h.image_frontier S

theorem stdGaussian_lift_convexHull_slab {d₁ d₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))}
    (hK_conv : Convex ℝ K)
    {T₁ : Set (EuclideanSpace ℝ (Fin d₁))} (hT₁_conv : Convex ℝ T₁)
    (hslice : ∀ z : NNReal, 0 < z →
      let f : EuclideanSpace ℝ (Fin d₁) → ℝ≥0∞ :=
        fun s ↦ stdGaussian (EuclideanSpace ℝ (Fin d₂)) (Prod.mk s ⁻¹' closure K)
      let Sz : Set (EuclideanSpace ℝ (Fin d₁)) := {s ∈ Prod.fst '' closure K | (z : ℝ≥0∞) ≤ f s}
      stdGaussian (EuclideanSpace ℝ (Fin d₁)) Sz *
          stdGaussian (EuclideanSpace ℝ (Fin d₁)) T₁ ≤
        stdGaussian (EuclideanSpace ℝ (Fin d₁)) (convexHull ℝ (Sz ∪ T₁)) *
          stdGaussian (EuclideanSpace ℝ (Fin d₁)) (Sz ∩ T₁)) :
    let γ₁ := stdGaussian (EuclideanSpace ℝ (Fin d₁))
    let γ₂ := stdGaussian (EuclideanSpace ℝ (Fin d₂))
    let T := T₁ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d₂)))
    (γ₁.prod γ₂) K * (γ₁.prod γ₂) T ≤
      (γ₁.prod γ₂) (convexHull ℝ (K ∪ T)) * (γ₁.prod γ₂) (K ∩ T) := by
  intro γ₁ γ₂ T
  let E := EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)
  let e := (splitLin d₁ d₂).symm
  let Tcl : Set E := closure T₁ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d₂)))
  have hTcl_eq : Tcl = closure T := by
    simp only [Tcl, T, closure_prod_eq, closure_univ]
  have hT_conv : Convex ℝ T := hT₁_conv.prod convex_univ
  have hfront₁ : γ₁ (frontier (convexHull ℝ (Prod.fst '' closure K ∪ closure T₁))) = 0 :=
    stdGaussian_frontier_eq_zero_of_convex (convex_convexHull ℝ _)
  have hfront : (γ₁.prod γ₂) (frontier (convexHull ℝ (closure K ∪ Tcl))) = 0 := by
    rw [stdGaussian_prod_eq_image_symm, image_frontier_splitLin_symm]
    exact stdGaussian_frontier_eq_zero_of_convex
      ((convex_convexHull ℝ _).linear_image e.toLinearMap)
  have hslice' : ∀ z : NNReal, 0 < z →
      let Sz : Set (EuclideanSpace ℝ (Fin d₁)) :=
        {s | (z : ℝ≥0∞) ≤ γ₂ (Prod.mk s ⁻¹' closure K)}
      γ₁ Sz * γ₁ (closure T₁) ≤
        γ₁ (convexHull ℝ (Sz ∪ closure T₁)) * γ₁ (Sz ∩ closure T₁) := by
    intro z hz Sz
    have hSz_eq : Sz = {s ∈ Prod.fst '' closure K | (z : ℝ≥0∞) ≤ γ₂ (Prod.mk s ⁻¹' closure K)} := by
      ext s
      simp only [Sz, mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
      by_contra hnot
      have hempty : Prod.mk s ⁻¹' closure K = ∅ := by
        ext y
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hy
        exact hnot ⟨(s, y), hy, rfl⟩
      rw [hempty, measure_empty] at h
      exact not_lt_of_ge h (ENNReal.coe_pos.mpr hz)
    have hlc : TauCeti.LogConcave fun s : EuclideanSpace ℝ (Fin d₁) ↦
        γ₂ (Prod.mk s ⁻¹' closure K) :=
      Convex.logConcave_measure_preimage_prodMk
        (fun _ hθ₀ hθ₁ ↦ ProbabilityTheory.hasPrekopaLeindler_stdGaussian _ hθ₀ hθ₁)
        isClosed_closure.measurableSet hK_conv.closure
    have hSz_conv : Convex ℝ Sz := hlc.convex_ge z
    have hT₁_cl : γ₁ (closure T₁) = γ₁ T₁ := stdGaussian_closure_eq_of_convex hT₁_conv
    have hHull_cl : γ₁ (convexHull ℝ (Sz ∪ closure T₁)) = γ₁ (convexHull ℝ (Sz ∪ T₁)) := by
      have hsub₁ : convexHull ℝ (Sz ∪ T₁) ⊆ convexHull ℝ (Sz ∪ closure T₁) :=
        convexHull_mono (Set.union_subset_union_right (s := Sz) subset_closure)
      have hsub₂ : convexHull ℝ (Sz ∪ closure T₁) ⊆ closure (convexHull ℝ (Sz ∪ T₁)) := by
        refine convexHull_min (Set.union_subset ?_ ?_) (convex_convexHull ℝ _).closure
        · exact Set.subset_union_left.trans ((subset_convexHull ℝ _).trans subset_closure)
        · exact closure_mono (Set.subset_union_right.trans (subset_convexHull ℝ _))
      exact le_antisymm
        ((measure_mono hsub₂).trans_eq (stdGaussian_closure_eq_of_convex (convex_convexHull ℝ _)))
        (measure_mono hsub₁)
    have hInter_cl : γ₁ (Sz ∩ closure T₁) = γ₁ (Sz ∩ T₁) := by
      have hsub₁ : Sz ∩ T₁ ⊆ Sz ∩ closure T₁ := Set.inter_subset_inter_right _ subset_closure
      have hsub₂ : Sz ∩ closure T₁ ⊆ closure Sz ∩ closure T₁ :=
        Set.inter_subset_inter_left _ subset_closure
      exact le_antisymm
        ((measure_mono hsub₂).trans_eq
          (stdGaussian_closure_inter_closure_eq_of_convex hSz_conv hT₁_conv))
        (measure_mono hsub₁)
    rw [hT₁_cl, hHull_cl, hInter_cl, hSz_eq]
    exact hslice z hz
  have hlift := lift_convexHull_of_prodMeasure γ₁ γ₂ (isClosed_closure (s := K)).measurableSet
    (isClosed_closure (s := T₁)).measurableSet hT₁_conv.closure hfront₁ hfront hslice'
  have hmK : (γ₁.prod γ₂) (closure K) = (γ₁.prod γ₂) K := by
    rw [stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm, image_closure_splitLin_symm]
    exact stdGaussian_closure_eq_of_convex (hK_conv.linear_image e.toLinearMap)
  have hmT : (γ₁.prod γ₂) Tcl = (γ₁.prod γ₂) T := by
    rw [hTcl_eq, stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm,
      image_closure_splitLin_symm]
    exact stdGaussian_closure_eq_of_convex (hT_conv.linear_image e.toLinearMap)
  have hmInter : (γ₁.prod γ₂) (closure K ∩ Tcl) = (γ₁.prod γ₂) (K ∩ T) := by
    rw [hTcl_eq, stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm,
      Set.image_inter (splitLin d₁ d₂).symm.injective,
      Set.image_inter (splitLin d₁ d₂).symm.injective,
      image_closure_splitLin_symm, image_closure_splitLin_symm]
    exact stdGaussian_closure_inter_closure_eq_of_convex
      (hK_conv.linear_image e.toLinearMap) (hT_conv.linear_image e.toLinearMap)
  have hmHull : (γ₁.prod γ₂) (convexHull ℝ (closure K ∪ Tcl)) =
      (γ₁.prod γ₂) (convexHull ℝ (K ∪ T)) := by
    rw [hTcl_eq, stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm]
    change stdGaussian _ (e.toLinearMap '' convexHull ℝ (closure K ∪ closure T)) =
      stdGaussian _ (e.toLinearMap '' convexHull ℝ (K ∪ T))
    rw [e.toLinearMap.image_convexHull (closure K ∪ closure T),
      e.toLinearMap.image_convexHull (K ∪ T),
      Set.image_union, Set.image_union]
    change stdGaussian _ (convexHull ℝ (((splitLin d₁ d₂).symm '' closure K) ∪
      ((splitLin d₁ d₂).symm '' closure T))) =
      stdGaussian _ (convexHull ℝ (((splitLin d₁ d₂).symm '' K) ∪
        ((splitLin d₁ d₂).symm '' T)))
    rw [image_closure_splitLin_symm, image_closure_splitLin_symm]
    exact stdGaussian_convexHull_closure_union_eq
      ((splitLin d₁ d₂).symm '' K) ((splitLin d₁ d₂).symm '' T)
  rwa [hmK, hmT, hmHull, hmInter] at hlift

/-- **Standard Gaussian Euclidean lifting lemma for Minkowski sums** (`Remarks` at lines 450–456,
second bullet): on `EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)` equipped with
`γ_{d₁} ⊗ γ_{d₂}`, if `K` and `T₁` are convex and every positive superlevel set
`{s | z ≤ γ_{d₂}(Prod.mk s ⁻¹' closure K)}` (`0 < z`) satisfies Tehranchi's Minkowski-sum
inequality with `T₁` under `γ_{d₁}`, then `K` and `T₁ ×ˢ Set.univ` satisfy it. -/
theorem stdGaussian_lift_add_slab {d₁ d₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))}
    (hK_conv : Convex ℝ K)
    {T₁ : Set (EuclideanSpace ℝ (Fin d₁))} (hT₁_conv : Convex ℝ T₁)
    (hslice : ∀ z : NNReal, 0 < z →
      let f : EuclideanSpace ℝ (Fin d₁) → ℝ≥0∞ :=
        fun s ↦ stdGaussian (EuclideanSpace ℝ (Fin d₂)) (Prod.mk s ⁻¹' closure K)
      let Sz : Set (EuclideanSpace ℝ (Fin d₁)) := {s | (z : ℝ≥0∞) ≤ f s}
      stdGaussian (EuclideanSpace ℝ (Fin d₁)) Sz *
          stdGaussian (EuclideanSpace ℝ (Fin d₁)) T₁ ≤
        stdGaussian (EuclideanSpace ℝ (Fin d₁)) (Sz + T₁) *
          stdGaussian (EuclideanSpace ℝ (Fin d₁)) (Sz ∩ T₁)) :
    let γ₁ := stdGaussian (EuclideanSpace ℝ (Fin d₁))
    let γ₂ := stdGaussian (EuclideanSpace ℝ (Fin d₂))
    let T := T₁ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d₂)))
    (γ₁.prod γ₂) K * (γ₁.prod γ₂) T ≤
      (γ₁.prod γ₂) (K + T) * (γ₁.prod γ₂) (K ∩ T) := by
  intro γ₁ γ₂ T
  let E := EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)
  let e := (splitLin d₁ d₂).symm
  let Tcl : Set E := closure T₁ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d₂)))
  have hTcl_eq : Tcl = closure T := by
    simp only [Tcl, T, closure_prod_eq, closure_univ]
  have hT_conv : Convex ℝ T := hT₁_conv.prod convex_univ
  have hslice' : ∀ z : NNReal, 0 < z →
      let Sz : Set (EuclideanSpace ℝ (Fin d₁)) :=
        {s | (z : ℝ≥0∞) ≤ γ₂ (Prod.mk s ⁻¹' closure K)}
      γ₁ Sz * γ₁ (closure T₁) ≤
        γ₁ (Sz + closure T₁) * γ₁ (Sz ∩ closure T₁) := by
    intro z hz Sz
    have hlc : TauCeti.LogConcave fun s : EuclideanSpace ℝ (Fin d₁) ↦
        γ₂ (Prod.mk s ⁻¹' closure K) :=
      Convex.logConcave_measure_preimage_prodMk
        (fun _ hθ₀ hθ₁ ↦ ProbabilityTheory.hasPrekopaLeindler_stdGaussian _ hθ₀ hθ₁)
        isClosed_closure.measurableSet hK_conv.closure
    have hSz_conv : Convex ℝ Sz := hlc.convex_ge z
    have hT₁_cl : γ₁ (closure T₁) = γ₁ T₁ := stdGaussian_closure_eq_of_convex hT₁_conv
    have hAdd_cl : γ₁ (Sz + closure T₁) = γ₁ (Sz + T₁) := by
      have hsub₁ : Sz + T₁ ⊆ Sz + closure T₁ := Set.add_subset_add_left subset_closure
      have hsub₂ : Sz + closure T₁ ⊆ closure Sz + closure T₁ :=
        Set.add_subset_add_right subset_closure
      exact le_antisymm
        ((measure_mono hsub₂).trans_eq
          (stdGaussian_closure_add_closure_eq_of_convex hSz_conv hT₁_conv))
        (measure_mono hsub₁)
    have hInter_cl : γ₁ (Sz ∩ closure T₁) = γ₁ (Sz ∩ T₁) := by
      have hsub₁ : Sz ∩ T₁ ⊆ Sz ∩ closure T₁ := Set.inter_subset_inter_right _ subset_closure
      have hsub₂ : Sz ∩ closure T₁ ⊆ closure Sz ∩ closure T₁ :=
        Set.inter_subset_inter_left _ subset_closure
      exact le_antisymm
        ((measure_mono hsub₂).trans_eq
          (stdGaussian_closure_inter_closure_eq_of_convex hSz_conv hT₁_conv))
        (measure_mono hsub₁)
    rw [hT₁_cl, hAdd_cl, hInter_cl]
    exact hslice z hz
  have hlift := lift_add_of_prodMeasure γ₁ γ₂ (isClosed_closure (s := K)).measurableSet
    (isClosed_closure (s := T₁)).measurableSet hslice'
  have hmK : (γ₁.prod γ₂) (closure K) = (γ₁.prod γ₂) K := by
    rw [stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm, image_closure_splitLin_symm]
    exact stdGaussian_closure_eq_of_convex (hK_conv.linear_image e.toLinearMap)
  have hmT : (γ₁.prod γ₂) Tcl = (γ₁.prod γ₂) T := by
    rw [hTcl_eq, stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm,
      image_closure_splitLin_symm]
    exact stdGaussian_closure_eq_of_convex (hT_conv.linear_image e.toLinearMap)
  have hmInter : (γ₁.prod γ₂) (closure K ∩ Tcl) = (γ₁.prod γ₂) (K ∩ T) := by
    rw [hTcl_eq, stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm,
      Set.image_inter (splitLin d₁ d₂).symm.injective,
      Set.image_inter (splitLin d₁ d₂).symm.injective,
      image_closure_splitLin_symm, image_closure_splitLin_symm]
    exact stdGaussian_closure_inter_closure_eq_of_convex
      (hK_conv.linear_image e.toLinearMap) (hT_conv.linear_image e.toLinearMap)
  have hmAdd : (γ₁.prod γ₂) (closure K + Tcl) = (γ₁.prod γ₂) (K + T) := by
    have himg_add : ∀ A B : Set E, e '' (A + B) = e '' A + e '' B := by
      intro A B
      ext z
      simp only [Set.mem_image, Set.mem_add]
      constructor
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (map_add e x y).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, map_add e x y⟩
    rw [hTcl_eq, stdGaussian_prod_eq_image_symm, stdGaussian_prod_eq_image_symm,
      himg_add (closure K) (closure T), himg_add K T,
      image_closure_splitLin_symm, image_closure_splitLin_symm]
    exact stdGaussian_closure_add_closure_eq_of_convex
      (hK_conv.linear_image e.toLinearMap) (hT_conv.linear_image e.toLinearMap)
  rwa [hmK, hmT, hmAdd, hmInter] at hlift

/-- **Boundary-fiber counterexample to literal set product equality in product-space lifting**:
for the closed Euclidean unit disk `K = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}`
and slab `T = [-1/2, 1/2] ×ˢ Set.univ`, `(1, 1)` lies in
`(Prod.fst '' convexHull ℝ (K ∪ T)) ×ˢ Set.univ` (since `(1, 0) ∈ K`) but not in
`convexHull ℝ (K ∪ T)`. -/
theorem not_convexHull_product_eq_disk_slab :
    ∃ (K : Set (ℝ × ℝ)) (T₁ : Set ℝ),
      Convex ℝ K ∧ IsCompact K ∧ (∀ p ∈ K, -p ∈ K) ∧
      Convex ℝ T₁ ∧ IsCompact T₁ ∧ (∀ s ∈ T₁, -s ∈ T₁) ∧
      convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set ℝ))) ≠
        (Prod.fst '' convexHull ℝ (K ∪ (T₁ ×ˢ (Set.univ : Set ℝ)))) ×ˢ (Set.univ : Set ℝ) := by
  let K : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
  let T₁ : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hK_conv : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    change (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ 1
    have hp_sq : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    have hq_sq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq
    have hcross : 2 * (p.1 * q.1 + p.2 * q.2) ≤ (p.1 ^ 2 + p.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2) := by
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hident : (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 =
        a ^ 2 * (p.1 ^ 2 + p.2 ^ 2) + b ^ 2 * (q.1 ^ 2 + q.2 ^ 2) +
          a * b * (2 * (p.1 * q.1 + p.2 * q.2)) := by ring
    have hab_sq : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    nlinarith [mul_nonneg ha hb]
  have hK_cpt : IsCompact K := by
    have hclosed : IsClosed K :=
      isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    refine (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hclosed ?_
    rintro ⟨x, y⟩ hxy
    change x ^ 2 + y ^ 2 ≤ 1 at hxy
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff]
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨K, T₁, hK_conv, hK_cpt, ?_, convex_Icc _ _, isCompact_Icc, ?_, ?_⟩
  · intro p hp
    have hp_sq : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    change (-p.1) ^ 2 + (-p.2) ^ 2 ≤ 1
    calc
      (-p.1) ^ 2 + (-p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by ring
      _ ≤ 1 := hp_sq
  · intro s hs
    simp only [T₁, Set.mem_Icc] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · let T : Set (ℝ × ℝ) := T₁ ×ˢ (Set.univ : Set ℝ)
    let H : Set (ℝ × ℝ) := {p | p.1 < 1 ∨ (p.1 = 1 ∧ p.2 = 0)}
    have hH_conv : Convex ℝ H := by
      intro p hp q hq a b ha hb hab
      change a * p.1 + b * q.1 < 1 ∨ (a * p.1 + b * q.1 = 1 ∧ a * p.2 + b * q.2 = 0)
      have hp1 : p.1 ≤ 1 := by
        rcases hp with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      have hq1 : q.1 ≤ 1 := by
        rcases hq with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      have hle : a * p.1 + b * q.1 ≤ 1 := by
        calc
          a * p.1 + b * q.1 ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
          _ = 1 := by linear_combination hab
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simp only [zero_mul, one_mul, zero_add] at heq ⊢
          rcases hq with h | ⟨_, h2⟩
          · linarith
          · exact h2
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simp only [zero_mul, one_mul, add_zero] at heq ⊢
            rcases hp with h | ⟨_, h2⟩
            · linarith
            · exact h2
          · have hp_eq : p.1 = 1 := by nlinarith
            have hq_eq : q.1 = 1 := by nlinarith
            have hp2 : p.2 = 0 := by
              rcases hp with h | ⟨_, h2⟩
              · linarith
              · exact h2
            have hq2 : q.2 = 0 := by
              rcases hq with h | ⟨_, h2⟩
              · linarith
              · exact h2
            simp [hp2, hq2]
    have hsub : K ∪ T ⊆ H := by
      rintro ⟨x, y⟩ (hK | ⟨hxT, _⟩)
      · change x ^ 2 + y ^ 2 ≤ 1 at hK
        have hx1 : x ≤ 1 := by nlinarith
        rcases lt_or_eq_of_le hx1 with hlt | rfl
        · exact Or.inl hlt
        · refine Or.inr ⟨rfl, ?_⟩
          nlinarith [sq_nonneg y]
      · simp only [T₁, Set.mem_Icc] at hxT
        exact Or.inl (by linarith [hxT.2])
    have hhull_sub : convexHull ℝ (K ∪ T) ⊆ H := convexHull_min hsub hH_conv
    have h10_mem : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (K ∪ T) :=
      subset_convexHull ℝ _ (Or.inl (by change (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1; norm_num))
    have h11_rhs : ((1 : ℝ), (1 : ℝ)) ∈ (Prod.fst '' convexHull ℝ (K ∪ T)) ×ˢ (Set.univ : Set ℝ) :=
      ⟨⟨((1 : ℝ), (0 : ℝ)), h10_mem, rfl⟩, trivial⟩
    have h11_not_lhs : ((1 : ℝ), (1 : ℝ)) ∉ convexHull ℝ (K ∪ T) := by
      intro hmem
      rcases hhull_sub hmem with h | ⟨_, h2⟩
      · linarith
      · norm_num at h2
    intro heq
    rw [heq] at h11_not_lhs
    exact h11_not_lhs h11_rhs

end ProductLifting

/-! ### 2. Geometric Refined Šidák–Khatri Inequality -/

section GeometricRefinedSidak

private lemma stdGaussian_mul_le_convexHull_union_mul_inter_fin_one
    {K T : Set (EuclideanSpace ℝ (Fin 1))}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hT_conv : Convex ℝ T) (hT_sym : ∀ x ∈ T, -x ∈ T) :
    stdGaussian (EuclideanSpace ℝ (Fin 1)) K * stdGaussian (EuclideanSpace ℝ (Fin 1)) T ≤
      stdGaussian (EuclideanSpace ℝ (Fin 1)) (convexHull ℝ (K ∪ T)) *
        stdGaussian (EuclideanSpace ℝ (Fin 1)) (K ∩ T) := by
  have hmem_of_abs : ∀ {S : Set (EuclideanSpace ℝ (Fin 1))},
      Convex ℝ S → (∀ x ∈ S, -x ∈ S) →
      ∀ {z w : EuclideanSpace ℝ (Fin 1)}, z ∈ S → |w 0| ≤ |z 0| → w ∈ S := by
    intro S hS_conv hS_sym z w hz hwz
    by_cases hz0 : z 0 = 0
    · have hw0 : w 0 = 0 := abs_nonpos_iff.mp (by simpa [hz0] using hwz)
      have hweq : w = z := by
        ext i
        rw [Fin.eq_zero i, hw0, hz0]
      rwa [hweq]
    · have habs : |w 0 / z 0| ≤ 1 := by
        rw [abs_div]
        exact (div_le_one (abs_pos.mpr hz0)).mpr hwz
      obtain ⟨hge, hle⟩ := abs_le.mp habs
      have ha : 0 ≤ (1 + w 0 / z 0) / 2 := by linarith
      have hb : 0 ≤ (1 - w 0 / z 0) / 2 := by linarith
      have hab : (1 + w 0 / z 0) / 2 + (1 - w 0 / z 0) / 2 = 1 := by ring
      have hcomb : ((1 + w 0 / z 0) / 2) • z + ((1 - w 0 / z 0) / 2) • (-z) = w := by
        ext i
        rw [Fin.eq_zero i]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        calc
          (1 + w 0 / z 0) / 2 * z 0 + (1 - w 0 / z 0) / 2 * -z 0
              = (w 0 / z 0) * z 0 := by ring
          _ = w 0 := div_mul_cancel₀ (w 0) hz0
      rw [← hcomb]
      exact hS_conv hz (hS_sym z hz) ha hb hab
  have hor : K ⊆ T ∨ T ⊆ K := by
    by_cases hKT : K ⊆ T
    · exact Or.inl hKT
    · refine Or.inr fun y hy ↦ ?_
      obtain ⟨x, hxK, hxT⟩ := Set.not_subset.mp hKT
      rcases le_total |x 0| |y 0| with hxy | hyx
      · exact False.elim (hxT (hmem_of_abs hT_conv hT_sym hy hxy))
      · exact hmem_of_abs hK_conv hK_sym hxK hyx
  rcases hor with hKT | hTK
  · rw [Set.union_eq_right.mpr hKT, convexHull_eq_self.mpr hT_conv,
      Set.inter_eq_self_of_subset_left hKT, mul_comm]
  · rw [Set.union_eq_left.mpr hTK, convexHull_eq_self.mpr hK_conv,
      Set.inter_eq_self_of_subset_right hTK]

/-- **Geometric refined Šidák–Khatri inequality**: for any origin-symmetric
convex set `K ⊆ EuclideanSpace ℝ (Fin d)` (with no measurability or boundedness assumptions) and any
symmetric slab `T = {x | |⟪x, u⟫| ≤ 1}`,
`γ_d(K) * γ_d(T) ≤ γ_d(convexHull ℝ (K ∪ T)) * γ_d(K ∩ T)`. -/
theorem stdGaussian_mul_le_convexHull_union_mul_inter_slab {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (u : EuclideanSpace ℝ (Fin d)) :
    let T : Set (EuclideanSpace ℝ (Fin d)) := {x | |⟪x, u⟫| ≤ 1}
    stdGaussian (EuclideanSpace ℝ (Fin d)) K * stdGaussian (EuclideanSpace ℝ (Fin d)) T ≤
      stdGaussian (EuclideanSpace ℝ (Fin d)) (convexHull ℝ (K ∪ T)) *
        stdGaussian (EuclideanSpace ℝ (Fin d)) (K ∩ T) := by
  intro T
  by_cases hu : u = 0
  · subst hu
    have hT_univ : T = Set.univ := by
      ext x
      simp [T]
    have hhull_univ : convexHull ℝ (K ∪ T) = Set.univ := by
      rw [hT_univ, Set.union_univ, convexHull_univ]
    rw [hhull_univ, hT_univ, Set.inter_univ, mul_comm]
  · have hd_pos : 0 < d := by
      by_contra h0
      push Not at h0
      interval_cases d
      exact hu (Subsingleton.elim u 0)
    let d' : ℕ := d - 1
    have hdd' : 1 + d' = d := by omega
    let e₀ : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
    have he₀_norm : ‖e₀‖ = 1 := norm_smul_inv_norm hu
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin (1 + d')) := by
      simp [hdd']
    let v : Fin (1 + d') → EuclideanSpace ℝ (Fin d) := fun i ↦ if i = 0 then e₀ else 0
    have hv : Orthonormal ℝ (({(0 : Fin (1 + d'))} : Set (Fin (1 + d'))).domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simp [v, he₀_norm]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
    have hb0 : b 0 = e₀ := by
      simpa [v] using hb 0 (Set.mem_singleton 0)
    let Φ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d') :=
      b.repr.toLinearEquiv.trans (splitLin 1 d')
    let ΦMeas : EuclideanSpace ℝ (Fin d) ≃ᵐ
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d') :=
      b.repr.toMeasurableEquiv.trans (splitMeas 1 d')
    let γ₁ := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let γ₂ := stdGaussian (EuclideanSpace ℝ (Fin d'))
    have hΦ_mp : MeasurePreserving ΦMeas (stdGaussian (EuclideanSpace ℝ (Fin d))) (γ₁.prod γ₂) := by
      have hb_mp : MeasurePreserving b.repr.toMeasurableEquiv
          (stdGaussian (EuclideanSpace ℝ (Fin d)))
          (stdGaussian (EuclideanSpace ℝ (Fin (1 + d')))) :=
        ⟨b.repr.toMeasurableEquiv.measurable, by
          rw [b.repr.coe_toMeasurableEquiv]
          exact stdGaussian_map b.repr⟩
      exact (measurePreserving_splitMeas 1 d').comp hb_mp
    have hΦ_eq : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        stdGaussian (EuclideanSpace ℝ (Fin d)) S = (γ₁.prod γ₂) (Φ '' S) := fun S ↦ by
      have hpre : ΦMeas ⁻¹' (Φ '' S) = S := Φ.toEquiv.preimage_image S
      have hcoe : (ΦMeas : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d')) = Φ := rfl
      calc
        stdGaussian (EuclideanSpace ℝ (Fin d)) S
            = stdGaussian (EuclideanSpace ℝ (Fin d)) (ΦMeas ⁻¹' (Φ '' S)) := by rw [hpre]
        _ = (Measure.map ΦMeas (stdGaussian (EuclideanSpace ℝ (Fin d)))) (Φ '' S) := by
              rw [MeasurableEquiv.map_apply ΦMeas, hcoe]
        _ = (γ₁.prod γ₂) (Φ '' S) := by rw [hΦ_mp.map_eq]
    have hΦ_coord0 : ∀ x : EuclideanSpace ℝ (Fin d), (Φ x).1 0 = ‖u‖⁻¹ * ⟪x, u⟫ := by
      intro x
      change b.repr x (Fin.castAdd d' 0) = ‖u‖⁻¹ * ⟪x, u⟫
      have hcast : (Fin.castAdd d' (0 : Fin 1) : Fin (1 + d')) = 0 := rfl
      rw [hcast, OrthonormalBasis.repr_apply_apply, hb0]
      simp only [e₀, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm]
    let T₁ : Set (EuclideanSpace ℝ (Fin 1)) := {s | |s 0| ≤ ‖u‖⁻¹}
    have hT₁_conv : Convex ℝ T₁ := by
      intro s hs t ht a b ha hb hab
      change |a * s 0 + b * t 0| ≤ ‖u‖⁻¹
      have hs0 : |s 0| ≤ ‖u‖⁻¹ := hs
      have ht0 : |t 0| ≤ ‖u‖⁻¹ := ht
      calc
        |a * s 0 + b * t 0| ≤ |a * s 0| + |b * t 0| := abs_add_le _ _
        _ = a * |s 0| + b * |t 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ‖u‖⁻¹ + b * ‖u‖⁻¹ :=
              add_le_add (mul_le_mul_of_nonneg_left hs0 ha) (mul_le_mul_of_nonneg_left ht0 hb)
        _ = ‖u‖⁻¹ := by linear_combination ‖u‖⁻¹ * hab
    have hT₁_sym : ∀ s ∈ T₁, -s ∈ T₁ := fun s hs ↦ by
      have hs0 : |s 0| ≤ ‖u‖⁻¹ := hs
      change |(-s) 0| ≤ ‖u‖⁻¹
      simpa [PiLp.neg_apply, abs_neg] using hs0
    have hΦ_T : Φ '' T = T₁ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d'))) := by
      ext p
      simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, T, T₁, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hΦ_coord0, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),
          inv_mul_le_iff₀ (norm_pos_iff.mpr hu)]
        have hx' : |⟪x, u⟫| ≤ 1 := hx
        exact hx'.trans_eq (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)).symm
      · intro hp
        refine ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩
        have h0 : (Φ (Φ.symm p)).1 0 = p.1 0 := by rw [Φ.apply_symm_apply]
        rw [hΦ_coord0] at h0
        have hp' : ‖u‖⁻¹ * |⟪Φ.symm p, u⟫| ≤ ‖u‖⁻¹ := by
          conv_lhs =>
            rw [← abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)), ← abs_mul, h0]
          exact hp
        rwa [inv_mul_le_iff₀ (norm_pos_iff.mpr hu),
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)] at hp'
    let K' : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d')) := Φ '' K
    have hK'_conv : Convex ℝ K' := hK_conv.linear_image Φ.toLinearMap
    have hK'_sym : ∀ p ∈ K', -p ∈ K' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, hK_sym x hx, map_neg Φ x⟩
    have hslice : ∀ z : NNReal, 0 < z →
        let f : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
          fun s ↦ γ₂ (Prod.mk s ⁻¹' closure K')
        let Sz : Set (EuclideanSpace ℝ (Fin 1)) := {s ∈ Prod.fst '' closure K' | (z : ℝ≥0∞) ≤ f s}
        γ₁ Sz * γ₁ T₁ ≤ γ₁ (convexHull ℝ (Sz ∪ T₁)) * γ₁ (Sz ∩ T₁) := by
      intro z hz f Sz
      have hSz_eq : Sz = {s | (z : ℝ≥0∞) ≤ f s} := by
        ext s
        simp only [Sz, mem_ofPred_eq, and_iff_right_iff_imp]
        intro h
        by_contra hnot
        have hempty : Prod.mk s ⁻¹' closure K' = ∅ := by
          ext y
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          intro hy
          exact hnot ⟨(s, y), hy, rfl⟩
        have hf0 : f s = 0 := by simp [f, hempty]
        rw [hf0] at h
        exact not_lt_of_ge h (ENNReal.coe_pos.mpr hz)
      have hlc : TauCeti.LogConcave f :=
        Convex.logConcave_measure_preimage_prodMk
          (fun _ hθ₀ hθ₁ ↦ ProbabilityTheory.hasPrekopaLeindler_stdGaussian _ hθ₀ hθ₁)
          isClosed_closure.measurableSet hK'_conv.closure
      have hSz_conv : Convex ℝ Sz := by
        rw [hSz_eq]
        exact hlc.convex_ge z
      have hSz_sym : ∀ s ∈ Sz, -s ∈ Sz := by
        rw [hSz_eq]
        intro s hs
        change (z : ℝ≥0∞) ≤ γ₂ (Prod.mk (-s) ⁻¹' closure K')
        have hcl_sym : ∀ p ∈ closure K', -p ∈ closure K' := closure_neg_mem_of_neg_mem hK'_sym
        let negIso : EuclideanSpace ℝ (Fin d') ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d') :=
          LinearIsometryEquiv.neg ℝ
        have hpre_neg : Prod.mk (-s) ⁻¹' closure K' =
            negIso ⁻¹' (Prod.mk s ⁻¹' closure K') := by
          ext y
          simp only [mem_preimage, negIso, LinearIsometryEquiv.coe_neg]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have hneg := hcl_sym (-s, y) h
            simpa using hneg
          · have hneg := hcl_sym (s, -y) h
            simpa using hneg
        have hmap_neg : γ₂ (negIso ⁻¹' (Prod.mk s ⁻¹' closure K')) = f s := by
          have hcoe : (negIso.toMeasurableEquiv : EuclideanSpace ℝ (Fin d') →
              EuclideanSpace ℝ (Fin d')) = negIso := negIso.coe_toMeasurableEquiv
          calc
            γ₂ (negIso ⁻¹' (Prod.mk s ⁻¹' closure K'))
                = γ₂ (negIso.toMeasurableEquiv ⁻¹' (Prod.mk s ⁻¹' closure K')) := by rw [hcoe]
            _ = (Measure.map negIso.toMeasurableEquiv γ₂) (Prod.mk s ⁻¹' closure K') :=
                  (MeasurableEquiv.map_apply negIso.toMeasurableEquiv _).symm
            _ = γ₂ (Prod.mk s ⁻¹' closure K') := by rw [hcoe, stdGaussian_map negIso]
        rwa [hpre_neg, hmap_neg]
      exact stdGaussian_mul_le_convexHull_union_mul_inter_fin_one hSz_conv hSz_sym hT₁_conv hT₁_sym
    have hlift := stdGaussian_lift_convexHull_slab hK'_conv hT₁_conv hslice
    dsimp only at hlift
    rw [hΦ_eq K, hΦ_eq T, hΦ_eq (convexHull ℝ (K ∪ T)), hΦ_eq (K ∩ T)]
    change (γ₁.prod γ₂) (Φ '' K) * (γ₁.prod γ₂) (Φ '' T) ≤
      (γ₁.prod γ₂) (Φ.toLinearMap '' convexHull ℝ (K ∪ T)) * (γ₁.prod γ₂) (Φ '' (K ∩ T))
    rw [Φ.toLinearMap.image_convexHull (K ∪ T), Set.image_union,
      Set.image_inter Φ.injective, LinearEquiv.coe_coe, hΦ_T]
    exact hlift

/-- Compact-body specialization of `stdGaussian_mul_le_convexHull_union_mul_inter_slab`
for compact origin-symmetric convex bodies. -/
theorem stdGaussian_mul_le_convexHull_union_mul_inter_slab_of_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (_hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (u : EuclideanSpace ℝ (Fin d)) :
    let T : Set (EuclideanSpace ℝ (Fin d)) := {x | |⟪x, u⟫| ≤ 1}
    stdGaussian (EuclideanSpace ℝ (Fin d)) K * stdGaussian (EuclideanSpace ℝ (Fin d)) T ≤
      stdGaussian (EuclideanSpace ℝ (Fin d)) (convexHull ℝ (K ∪ T)) *
        stdGaussian (EuclideanSpace ℝ (Fin d)) (K ∩ T) :=
  stdGaussian_mul_le_convexHull_union_mul_inter_slab hK_conv hK_sym u

/-- Coordinate-free geometric refined Šidák–Khatri inequality on any
finite-dimensional real inner product space `E`: for every origin-symmetric convex set `K : Set E`
and symmetric slab `T = {x : E | |⟪x, u⟫| ≤ 1}`,
`stdGaussian E K * stdGaussian E T ≤`
`stdGaussian E (convexHull ℝ (K ∪ T)) * stdGaussian E (K ∩ T)`. -/
theorem stdGaussian_mul_le_convexHull_union_mul_inter_slab_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (u : E) :
    let T : Set E := {x | |⟪x, u⟫| ≤ 1}
    stdGaussian E K * stdGaussian E T ≤
      stdGaussian E (convexHull ℝ (K ∪ T)) * stdGaussian E (K ∩ T) := by
  intro T
  let d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have hmap : ∀ S : Set E,
      stdGaussian E S = stdGaussian (EuclideanSpace ℝ (Fin d)) (e ⁻¹' S) := fun S ↦ by
    have hcoe : (e.toMeasurableEquiv : EuclideanSpace ℝ (Fin d) → E) = e := e.coe_toMeasurableEquiv
    calc
      stdGaussian E S = (Measure.map e (stdGaussian (EuclideanSpace ℝ (Fin d)))) S := by
        rw [stdGaussian_map e]
      _ = (Measure.map e.toMeasurableEquiv (stdGaussian (EuclideanSpace ℝ (Fin d)))) S := by
        rw [hcoe]
      _ = stdGaussian (EuclideanSpace ℝ (Fin d)) (e.toMeasurableEquiv ⁻¹' S) :=
        MeasurableEquiv.map_apply e.toMeasurableEquiv _
      _ = stdGaussian (EuclideanSpace ℝ (Fin d)) (e ⁻¹' S) := by rw [hcoe]
  have hpre_T : e ⁻¹' T = {z : EuclideanSpace ℝ (Fin d) | |⟪z, e.symm u⟫| ≤ 1} := by
    ext z
    simp only [T, mem_preimage, mem_ofPred_eq, LinearIsometryEquiv.inner_map_eq_flip]
  have hpre_inter : e ⁻¹' (K ∩ T) = e ⁻¹' K ∩ e ⁻¹' T := Set.preimage_inter
  have hpre_hull : e ⁻¹' convexHull ℝ (K ∪ T) = convexHull ℝ (e ⁻¹' K ∪ e ⁻¹' T) := by
    have himg : ∀ A : Set E, e.symm.toLinearEquiv.toLinearMap '' A = e ⁻¹' A := by
      intro A
      ext z
      simp only [Set.mem_image, mem_preimage, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv]
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩⟩
    rw [← himg (convexHull ℝ (K ∪ T)),
      e.symm.toLinearEquiv.toLinearMap.image_convexHull (K ∪ T),
      Set.image_union, himg K, himg T]
  rw [hmap K, hmap T, hmap (convexHull ℝ (K ∪ T)), hmap (K ∩ T),
    hpre_hull, hpre_inter, hpre_T]
  exact stdGaussian_mul_le_convexHull_union_mul_inter_slab
    (hK_conv.linear_preimage e.toLinearMap)
    (fun z hz ↦ by simpa [map_neg] using hK_sym (e z) hz)
    (e.symm u)

end GeometricRefinedSidak

end Papers.arxiv_2407_15684

end
