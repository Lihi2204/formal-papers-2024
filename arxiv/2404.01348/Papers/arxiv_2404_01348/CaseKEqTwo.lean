module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David J. Aldous and Shi Feng,
"Markov chains and mappings of distributions on compact spaces", arXiv:2404.01348 (v1),
https://arxiv.org/abs/2404.01348v1. Original paper copyright (c) 2024 David J. Aldous and Shi Feng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_01348.Kernel

/-!
# Equality of Invariant Distributions for $k = 2$

This module formalizes Section 4 (Theorem `\ref{P:k=2}`) of David J. Aldous and Shi Feng, *Markov
chains and mappings of distributions on compact spaces* (`arXiv:2404.01348v1`): for every compact
metric space $S$, a probability distribution $\theta \in \mathcal{P}(S)$ is invariant under
$K^{\theta, 1, 2}$ ($\pi_{1,2}(\theta) = \theta$) if and only if it is invariant under
$K^{\theta, 2, 2}$ ($\pi_{2,2}(\theta) = \theta$).

## Main declarations

- `Papers.arxiv_2404_01348.nearestOrderKernel_finTwo_zero_invariant_iff_ae`: characterization of
  $\pi_{1,2}$-invariance via $\int (2 \theta\{z : d(x, z) > d(x, y)\} +
  \theta\{z : d(x, z) = d(x, y)\})\,\theta(dx) = 1$ for $\theta$-a.e. $y$.
- `Papers.arxiv_2404_01348.nearestOrderKernel_finTwo_one_invariant_iff_ae`: analogous
  characterization of $\pi_{2,2}$-invariance.
- `Papers.arxiv_2404_01348.nearestOrderKernel_finTwo_zero_invariant_iff_one`: Theorem (`P:k=2`),
  showing $\pi_{1,2}$-invariance is equivalent to $\pi_{2,2}$-invariance on every compact metric
  space $S$.

## Source correspondence

`main.tex` (Section 4):
- Lines 427–462 (, Eqs. `\eqref{1222}`, `\eqref{1223}`, `\eqref{1224}`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_01348

section CaseKEqTwo

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
private lemma prod_measure_eval_finTwo (θ : Measure S) [IsProbabilityMeasure θ]
    {A : Set (S × S)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin 2 ↦ θ) {y : Fin 2 → S | (y 0, y 1) ∈ A} =
      (θ.prod θ) A := by
  let e : (Fin 2 → S) ≃ᵐ S × S := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ θ) (θ.prod θ) :=
    measurePreserving_finTwoArrow θ
  rw [← hmp.measure_preimage hA.nullMeasurableSet]
  rfl

private lemma measurable_theta_lt (θ : Measure S) [IsProbabilityMeasure θ] :
    Measurable (fun y : S ↦ ∫⁻ x, θ {z | dist x y < dist x z} ∂θ) := by
  have hms : MeasurableSet {q : (S × S) × S | dist q.1.2 q.1.1 < dist q.1.2 q.2} := by
    refine measurableSet_lt ?_ ?_
    · exact measurable_dist.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
    · exact measurable_dist.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hf : Measurable (fun p : S × S ↦ θ {z | dist p.2 p.1 < dist p.2 z}) := by
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  exact hf.lintegral_prod_right'

private lemma measurable_theta_gt (θ : Measure S) [IsProbabilityMeasure θ] :
    Measurable (fun y : S ↦ ∫⁻ x, θ {z | dist x z < dist x y} ∂θ) := by
  have hms : MeasurableSet {q : (S × S) × S | dist q.1.2 q.2 < dist q.1.2 q.1.1} := by
    refine measurableSet_lt ?_ ?_
    · exact measurable_dist.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_dist.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
  have hf : Measurable (fun p : S × S ↦ θ {z | dist p.2 z < dist p.2 p.1}) := by
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  exact hf.lintegral_prod_right'

private lemma measurable_theta_eq (θ : Measure S) [IsProbabilityMeasure θ] :
    Measurable (fun y : S ↦ ∫⁻ x, θ {z | dist x z = dist x y} ∂θ) := by
  have hms : MeasurableSet {q : (S × S) × S | dist q.1.2 q.2 = dist q.1.2 q.1.1} := by
    refine measurableSet_eq_fun ?_ ?_
    · exact measurable_dist.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_dist.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
  have hf : Measurable (fun p : S × S ↦ θ {z | dist p.2 z = dist p.2 p.1}) := by
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  exact hf.lintegral_prod_right'

private lemma nearestOrderKernel_finTwo_zero_eq_lintegral (θ : Measure S) [IsProbabilityMeasure θ]
    {A : Set S} (hA : MeasurableSet A) :
    (nearestOrderKernel θ (0 : Fin 2) ∘ₘ θ) A =
      ∫⁻ y in A, ∫⁻ x,
        (2 * θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ ∂θ := by
  rw [comp_nearestOrderKernel_apply θ θ (0 : Fin 2) hA]
  have heval : ∀ s : S,
      (Measure.pi fun _ : Fin 2 ↦ θ) {y : Fin 2 → S | nthNearest (0 : Fin 2) s y ∈ A} =
        ∫⁻ y in A, (2 * θ {z | dist s y < dist s z} + θ {z | dist s z = dist s y}) ∂θ := by
    intro s
    have hset : {y : Fin 2 → S | nthNearest (0 : Fin 2) s y ∈ A} =
        {y : Fin 2 → S | (y 0, y 1) ∈
          ({p : S × S | p.1 ∈ A ∧ dist s p.1 ≤ dist s p.2} ∪
           {p : S × S | p.2 ∈ A ∧ dist s p.2 < dist s p.1})} := by
      ext y
      simp only [Set.mem_ofPred_eq, nthNearest_finTwo_zero, Set.mem_union]
      split_ifs with h
      · exact ⟨fun hA0 ↦ Or.inl ⟨hA0, h⟩,
          fun h01 ↦ h01.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h h2.2.not_ge)⟩
      · have hlt : dist s (y 1) < dist s (y 0) := lt_of_not_ge h
        exact ⟨fun hA1 ↦ Or.inr ⟨hA1, hlt⟩,
          fun h01 ↦ h01.elim (fun h1 ↦ absurd h1.2 h) (fun h2 ↦ h2.1)⟩
    have hm1 : MeasurableSet {p : S × S | p.1 ∈ A ∧ dist s p.1 ≤ dist s p.2} :=
      (measurable_fst hA).inter (measurableSet_le
        (measurable_dist.comp (measurable_const.prodMk measurable_fst))
        (measurable_dist.comp (measurable_const.prodMk measurable_snd)))
    have hm2 : MeasurableSet {p : S × S | p.2 ∈ A ∧ dist s p.2 < dist s p.1} :=
      (measurable_snd hA).inter (measurableSet_lt
        (measurable_dist.comp (measurable_const.prodMk measurable_snd))
        (measurable_dist.comp (measurable_const.prodMk measurable_fst)))
    have hdisj : Disjoint {p : S × S | p.1 ∈ A ∧ dist s p.1 ≤ dist s p.2}
        {p : S × S | p.2 ∈ A ∧ dist s p.2 < dist s p.1} := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      exact hp2.2.not_ge hp1.2
    rw [hset, prod_measure_eval_finTwo θ (hm1.union hm2), measure_union hdisj hm2]
    have hterm1 : (θ.prod θ) {p : S × S | p.1 ∈ A ∧ dist s p.1 ≤ dist s p.2} =
        ∫⁻ y in A, θ {z | dist s y ≤ dist s z} ∂θ := by
      rw [Measure.prod_apply hm1]
      have hfn : (fun y : S ↦ θ (Prod.mk y ⁻¹' {p : S × S | p.1 ∈ A ∧ dist s p.1 ≤ dist s p.2})) =
          A.indicator (fun y ↦ θ {z | dist s y ≤ dist s z}) := by
        ext y
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
          congr 1
          ext z
          simp [hy]
        · rw [Set.indicator_of_notMem hy]
          have h0 : Prod.mk y ⁻¹' {p : S × S | p.1 ∈ A ∧ dist s p.1 ≤ dist s p.2} = ∅ := by
            ext z
            simp [hy]
          rw [h0, measure_empty]
      rw [hfn, lintegral_indicator hA]
    have hterm2 : (θ.prod θ) {p : S × S | p.2 ∈ A ∧ dist s p.2 < dist s p.1} =
        ∫⁻ y in A, θ {z | dist s y < dist s z} ∂θ := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm2,
        Measure.prod_apply (hm2.preimage measurable_swap)]
      have hfn :
          (fun y : S ↦
            θ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' {p : S × S | p.2 ∈ A ∧ dist s p.2 < dist s p.1}))) =
            A.indicator (fun y ↦ θ {z | dist s y < dist s z}) := by
        ext y
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
          congr 1
          ext z
          simp [hy]
        · rw [Set.indicator_of_notMem hy]
          have h0 : Prod.mk y ⁻¹'
              (Prod.swap ⁻¹' {p : S × S | p.2 ∈ A ∧ dist s p.2 < dist s p.1}) = ∅ := by
            ext z
            simp [hy]
          rw [h0, measure_empty]
      rw [hfn, lintegral_indicator hA]
    rw [hterm1, hterm2]
    have hsplit_le : ∀ y : S, θ {z | dist s y ≤ dist s z} =
        θ {z | dist s y < dist s z} + θ {z | dist s z = dist s y} := by
      intro y
      have hset_le : {z | dist s y ≤ dist s z} =
          {z | dist s y < dist s z} ∪ {z | dist s z = dist s y} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun h ↦ (lt_or_eq_of_le h).imp id Eq.symm,
          fun h ↦ h.elim le_of_lt (fun e ↦ e ▸ le_rfl)⟩
      have hdisj_le : Disjoint {z | dist s y < dist s z} {z | dist s z = dist s y} := by
        rw [Set.disjoint_left]
        intro z hlt heq
        exact hlt.ne' heq
      have hmeq : MeasurableSet {z | dist s z = dist s y} :=
        measurableSet_eq_fun (measurable_dist.comp (measurable_const.prodMk measurable_id))
          measurable_const
      rw [hset_le, measure_union hdisj_le hmeq]
    have hm_lt_y : Measurable (fun y : S ↦ θ {z | dist s y < dist s z}) := by
      have hm_set : MeasurableSet {p : S × S | dist s p.1 < dist s p.2} :=
        measurableSet_lt (measurable_dist.comp (measurable_const.prodMk measurable_fst))
          (measurable_dist.comp (measurable_const.prodMk measurable_snd))
      simpa [Set.preimage] using measurable_measure_prodMk_left hm_set
    have hm_eq_y : Measurable (fun y : S ↦ θ {z | dist s z = dist s y}) := by
      have hm_set : MeasurableSet {p : S × S | dist s p.2 = dist s p.1} :=
        measurableSet_eq_fun (measurable_dist.comp (measurable_const.prodMk measurable_snd))
          (measurable_dist.comp (measurable_const.prodMk measurable_fst))
      simpa [Set.preimage] using measurable_measure_prodMk_left hm_set
    have hm_le_y : Measurable (fun y : S ↦ θ {z | dist s y ≤ dist s z}) := by
      simp_rw [hsplit_le]
      exact hm_lt_y.add hm_eq_y
    rw [← lintegral_add_left hm_le_y]
    refine lintegral_congr fun y ↦ ?_
    rw [hsplit_le y, two_mul, add_assoc, add_comm (θ {z | dist s z = dist s y}), ← add_assoc]
  simp_rw [heval]
  have hf1 : Measurable (fun p : S × S ↦ θ {z | dist p.1 p.2 < dist p.1 z}) := by
    have hms : MeasurableSet {q : (S × S) × S | dist q.1.1 q.1.2 < dist q.1.1 q.2} := by
      refine measurableSet_lt ?_ ?_
      · exact measurable_dist.comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
      · exact measurable_dist.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have hf2 : Measurable (fun p : S × S ↦ θ {z | dist p.1 z = dist p.1 p.2}) := by
    have hms : MeasurableSet {q : (S × S) × S | dist q.1.1 q.2 = dist q.1.1 q.1.2} := by
      refine measurableSet_eq_fun ?_ ?_
      · exact measurable_dist.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · exact measurable_dist.comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have hmeas_int : Measurable (fun p : S × S ↦
      2 * θ {z | dist p.1 p.2 < dist p.1 z} + θ {z | dist p.1 z = dist p.1 p.2}) :=
    (measurable_const.mul hf1).add hf2
  have hdir := setLIntegral_prod (μ := θ) (ν := θ) (s := Set.univ) (t := A)
    (fun p : S × S ↦ 2 * θ {z | dist p.1 p.2 < dist p.1 z} +
      θ {z | dist p.1 z = dist p.1 p.2})
    hmeas_int.aemeasurable
  have hswap := setLIntegral_prod_symm (μ := θ) (ν := θ) (s := Set.univ) (t := A)
    (fun p : S × S ↦ 2 * θ {z | dist p.1 p.2 < dist p.1 z} +
      θ {z | dist p.1 z = dist p.1 p.2})
    hmeas_int.aemeasurable
  have hres := hdir.symm.trans hswap
  simpa only [Measure.restrict_univ] using hres

private lemma nearestOrderKernel_finTwo_one_eq_lintegral (θ : Measure S) [IsProbabilityMeasure θ]
    {A : Set S} (hA : MeasurableSet A) :
    (nearestOrderKernel θ (1 : Fin 2) ∘ₘ θ) A =
      ∫⁻ y in A, ∫⁻ x,
        (2 * θ {z | dist x z < dist x y} + θ {z | dist x z = dist x y}) ∂θ ∂θ := by
  rw [comp_nearestOrderKernel_apply θ θ (1 : Fin 2) hA]
  have heval : ∀ s : S,
      (Measure.pi fun _ : Fin 2 ↦ θ) {y : Fin 2 → S | nthNearest (1 : Fin 2) s y ∈ A} =
        ∫⁻ y in A, (2 * θ {z | dist s z < dist s y} + θ {z | dist s z = dist s y}) ∂θ := by
    intro s
    have hset : {y : Fin 2 → S | nthNearest (1 : Fin 2) s y ∈ A} =
        {y : Fin 2 → S | (y 0, y 1) ∈
          ({p : S × S | p.2 ∈ A ∧ dist s p.1 ≤ dist s p.2} ∪
           {p : S × S | p.1 ∈ A ∧ dist s p.2 < dist s p.1})} := by
      ext y
      simp only [Set.mem_ofPred_eq, nthNearest_finTwo_one, Set.mem_union]
      split_ifs with h
      · exact ⟨fun hA1 ↦ Or.inl ⟨hA1, h⟩,
          fun h01 ↦ h01.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h h2.2.not_ge)⟩
      · have hlt : dist s (y 1) < dist s (y 0) := lt_of_not_ge h
        exact ⟨fun hA0 ↦ Or.inr ⟨hA0, hlt⟩,
          fun h01 ↦ h01.elim (fun h1 ↦ absurd h1.2 h) (fun h2 ↦ h2.1)⟩
    have hm1 : MeasurableSet {p : S × S | p.2 ∈ A ∧ dist s p.1 ≤ dist s p.2} :=
      (measurable_snd hA).inter (measurableSet_le
        (measurable_dist.comp (measurable_const.prodMk measurable_fst))
        (measurable_dist.comp (measurable_const.prodMk measurable_snd)))
    have hm2 : MeasurableSet {p : S × S | p.1 ∈ A ∧ dist s p.2 < dist s p.1} :=
      (measurable_fst hA).inter (measurableSet_lt
        (measurable_dist.comp (measurable_const.prodMk measurable_snd))
        (measurable_dist.comp (measurable_const.prodMk measurable_fst)))
    have hdisj : Disjoint {p : S × S | p.2 ∈ A ∧ dist s p.1 ≤ dist s p.2}
        {p : S × S | p.1 ∈ A ∧ dist s p.2 < dist s p.1} := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      exact hp2.2.not_ge hp1.2
    rw [hset, prod_measure_eval_finTwo θ (hm1.union hm2), measure_union hdisj hm2]
    have hterm1 : (θ.prod θ) {p : S × S | p.2 ∈ A ∧ dist s p.1 ≤ dist s p.2} =
        ∫⁻ y in A, θ {z | dist s z ≤ dist s y} ∂θ := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm1,
        Measure.prod_apply (hm1.preimage measurable_swap)]
      have hfn :
          (fun y : S ↦
            θ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' {p : S × S | p.2 ∈ A ∧ dist s p.1 ≤ dist s p.2}))) =
            A.indicator (fun y ↦ θ {z | dist s z ≤ dist s y}) := by
        ext y
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
          congr 1
          ext z
          simp [hy]
        · rw [Set.indicator_of_notMem hy]
          have h0 : Prod.mk y ⁻¹'
              (Prod.swap ⁻¹' {p : S × S | p.2 ∈ A ∧ dist s p.1 ≤ dist s p.2}) = ∅ := by
            ext z
            simp [hy]
          rw [h0, measure_empty]
      rw [hfn, lintegral_indicator hA]
    have hterm2 : (θ.prod θ) {p : S × S | p.1 ∈ A ∧ dist s p.2 < dist s p.1} =
        ∫⁻ y in A, θ {z | dist s z < dist s y} ∂θ := by
      rw [Measure.prod_apply hm2]
      have hfn : (fun y : S ↦ θ (Prod.mk y ⁻¹' {p : S × S | p.1 ∈ A ∧ dist s p.2 < dist s p.1})) =
          A.indicator (fun y ↦ θ {z | dist s z < dist s y}) := by
        ext y
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
          congr 1
          ext z
          simp [hy]
        · rw [Set.indicator_of_notMem hy]
          have h0 : Prod.mk y ⁻¹' {p : S × S | p.1 ∈ A ∧ dist s p.2 < dist s p.1} = ∅ := by
            ext z
            simp [hy]
          rw [h0, measure_empty]
      rw [hfn, lintegral_indicator hA]
    rw [hterm1, hterm2]
    have hsplit_le : ∀ y : S, θ {z | dist s z ≤ dist s y} =
        θ {z | dist s z < dist s y} + θ {z | dist s z = dist s y} := by
      intro y
      have hset_le : {z | dist s z ≤ dist s y} =
          {z | dist s z < dist s y} ∪ {z | dist s z = dist s y} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun h ↦ lt_or_eq_of_le h, fun h ↦ h.elim le_of_lt le_of_eq⟩
      have hdisj_le : Disjoint {z | dist s z < dist s y} {z | dist s z = dist s y} := by
        rw [Set.disjoint_left]
        intro z hlt heq
        exact hlt.ne heq
      have hmeq : MeasurableSet {z | dist s z = dist s y} :=
        measurableSet_eq_fun (measurable_dist.comp (measurable_const.prodMk measurable_id))
          measurable_const
      rw [hset_le, measure_union hdisj_le hmeq]
    have hm_lt_y : Measurable (fun y : S ↦ θ {z | dist s z < dist s y}) := by
      have hm_set : MeasurableSet {p : S × S | dist s p.2 < dist s p.1} :=
        measurableSet_lt (measurable_dist.comp (measurable_const.prodMk measurable_snd))
          (measurable_dist.comp (measurable_const.prodMk measurable_fst))
      simpa [Set.preimage] using measurable_measure_prodMk_left hm_set
    have hm_eq_y : Measurable (fun y : S ↦ θ {z | dist s z = dist s y}) := by
      have hm_set : MeasurableSet {p : S × S | dist s p.2 = dist s p.1} :=
        measurableSet_eq_fun (measurable_dist.comp (measurable_const.prodMk measurable_snd))
          (measurable_dist.comp (measurable_const.prodMk measurable_fst))
      simpa [Set.preimage] using measurable_measure_prodMk_left hm_set
    have hm_le_y : Measurable (fun y : S ↦ θ {z | dist s z ≤ dist s y}) := by
      simp_rw [hsplit_le]
      exact hm_lt_y.add hm_eq_y
    rw [← lintegral_add_left hm_le_y]
    refine lintegral_congr fun y ↦ ?_
    rw [hsplit_le y, two_mul, add_assoc, add_comm (θ {z | dist s z = dist s y}), ← add_assoc]
  simp_rw [heval]
  have hf1 : Measurable (fun p : S × S ↦ θ {z | dist p.1 z < dist p.1 p.2}) := by
    have hms : MeasurableSet {q : (S × S) × S | dist q.1.1 q.2 < dist q.1.1 q.1.2} := by
      refine measurableSet_lt ?_ ?_
      · exact measurable_dist.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · exact measurable_dist.comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have hf2 : Measurable (fun p : S × S ↦ θ {z | dist p.1 z = dist p.1 p.2}) := by
    have hms : MeasurableSet {q : (S × S) × S | dist q.1.1 q.2 = dist q.1.1 q.1.2} := by
      refine measurableSet_eq_fun ?_ ?_
      · exact measurable_dist.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · exact measurable_dist.comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have hmeas_int : Measurable (fun p : S × S ↦
      2 * θ {z | dist p.1 z < dist p.1 p.2} + θ {z | dist p.1 z = dist p.1 p.2}) :=
    (measurable_const.mul hf1).add hf2
  have hdir := setLIntegral_prod (μ := θ) (ν := θ) (s := Set.univ) (t := A)
    (fun p : S × S ↦ 2 * θ {z | dist p.1 z < dist p.1 p.2} +
      θ {z | dist p.1 z = dist p.1 p.2})
    hmeas_int.aemeasurable
  have hswap := setLIntegral_prod_symm (μ := θ) (ν := θ) (s := Set.univ) (t := A)
    (fun p : S × S ↦ 2 * θ {z | dist p.1 z < dist p.1 p.2} +
      θ {z | dist p.1 z = dist p.1 p.2})
    hmeas_int.aemeasurable
  have hres := hdir.symm.trans hswap
  simpa only [Measure.restrict_univ] using hres

private lemma lintegral_trichotomy_dist (θ : Measure S) [IsProbabilityMeasure θ] (y : S) :
    (∫⁻ x, θ {z | dist x y < dist x z} ∂θ) +
      (∫⁻ x, θ {z | dist x z = dist x y} ∂θ) +
      (∫⁻ x, θ {z | dist x z < dist x y} ∂θ) = 1 := by
  have hm_gt : Measurable (fun x : S ↦ θ {z | dist x y < dist x z}) := by
    have hms : MeasurableSet {p : S × S | dist p.1 y < dist p.1 p.2} :=
      measurableSet_lt (measurable_dist.comp (measurable_fst.prodMk measurable_const))
        (measurable_dist.comp (measurable_fst.prodMk measurable_snd))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have hm_eq : Measurable (fun x : S ↦ θ {z | dist x z = dist x y}) := by
    have hms : MeasurableSet {p : S × S | dist p.1 p.2 = dist p.1 y} :=
      measurableSet_eq_fun (measurable_dist.comp (measurable_fst.prodMk measurable_snd))
        (measurable_dist.comp (measurable_fst.prodMk measurable_const))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have hm_lt : Measurable (fun x : S ↦ θ {z | dist x z < dist x y}) := by
    have hms : MeasurableSet {p : S × S | dist p.1 p.2 < dist p.1 y} :=
      measurableSet_lt (measurable_dist.comp (measurable_fst.prodMk measurable_snd))
        (measurable_dist.comp (measurable_fst.prodMk measurable_const))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have h12 :
      (∫⁻ x, θ {z | dist x y < dist x z} ∂θ) + (∫⁻ x, θ {z | dist x z = dist x y} ∂θ) =
        ∫⁻ x, (θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ :=
    (lintegral_add_left hm_gt _).symm
  have h123 :
      (∫⁻ x, (θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ) +
          (∫⁻ x, θ {z | dist x z < dist x y} ∂θ) =
        ∫⁻ x,
          (θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y} +
            θ {z | dist x z < dist x y}) ∂θ :=
    (lintegral_add_left (hm_gt.add hm_eq) _).symm
  rw [h12, h123]
  have hpt : ∀ x : S,
      θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y} + θ {z | dist x z < dist x y} =
        1 := by
    intro x
    have hm1 : MeasurableSet {z : S | dist x y < dist x z} :=
      measurableSet_lt measurable_const
        (measurable_dist.comp (measurable_const.prodMk measurable_id))
    have hm2 : MeasurableSet {z : S | dist x z = dist x y} :=
      measurableSet_eq_fun (measurable_dist.comp (measurable_const.prodMk measurable_id))
        measurable_const
    have hm3 : MeasurableSet {z : S | dist x z < dist x y} :=
      measurableSet_lt (measurable_dist.comp (measurable_const.prodMk measurable_id))
        measurable_const
    have hd12 : Disjoint {z | dist x y < dist x z} {z | dist x z = dist x y} :=
      Set.disjoint_left.mpr fun z (h1 : dist x y < dist x z) (h2 : dist x z = dist x y) ↦
        h1.ne' h2
    have hd123 : Disjoint ({z | dist x y < dist x z} ∪ {z | dist x z = dist x y})
        {z | dist x z < dist x y} :=
      Set.disjoint_left.mpr fun z h12 (h3 : dist x z < dist x y) ↦
        h12.elim (fun (h : dist x y < dist x z) ↦ h.asymm h3)
          (fun (h : dist x z = dist x y) ↦ h3.ne h)
    have huniv : {z | dist x y < dist x z} ∪ {z | dist x z = dist x y} ∪
        {z | dist x z < dist x y} = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_trichotomy (dist x y) (dist x z) |> fun h ↦ by
        rcases h with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr heq.symm)
        · exact Or.inr hgt
    rw [← measure_union hd12 hm2, ← measure_union hd123 hm3, huniv, measure_univ]
  simp_rw [hpt]
  simp

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
private lemma lintegral_two_mul_add {θ : Measure S} (f g : S → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ x, (2 * f x + g x) ∂θ = 2 * (∫⁻ x, f x ∂θ) + ∫⁻ x, g x ∂θ := by
  have h1 := lintegral_add_left (μ := θ) (hf.const_mul 2) g
  have h2 := lintegral_const_mul (μ := θ) 2 hf
  exact h1.trans (congrArg (· + ∫⁻ x, g x ∂θ) h2)

/-- **Equation `(1222)` (Section 4)**: `θ` is invariant under `nearestOrderKernel θ (0 : Fin 2)`
if and only if the conditional Radon–Nikodym density
`∫ (2 * θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ` equals `1` for `θ`-a.e. `y`.
-/
theorem nearestOrderKernel_finTwo_zero_invariant_iff_ae (θ : Measure S) [IsProbabilityMeasure θ] :
    (nearestOrderKernel θ (0 : Fin 2)).Invariant θ ↔
      ∀ᵐ y ∂θ,
        ∫⁻ x, (2 * θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ = 1 := by
  have hm_gt := measurable_theta_lt θ
  have hm_eq := measurable_theta_eq θ
  have hm_sum : Measurable (fun y : S ↦
      ∫⁻ x, (2 * θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ) := by
    have heq_fn : (fun y : S ↦
        ∫⁻ x, (2 * θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ) =
        fun y ↦ 2 * (∫⁻ x, θ {z | dist x y < dist x z} ∂θ) +
          (∫⁻ x, θ {z | dist x z = dist x y} ∂θ) := by
      ext y
      have hg : Measurable (fun x : S ↦ θ {z | dist x y < dist x z}) := by
        have hms : MeasurableSet {p : S × S | dist p.1 y < dist p.1 p.2} :=
          measurableSet_lt (measurable_dist.comp (measurable_fst.prodMk measurable_const))
            (measurable_dist.comp (measurable_fst.prodMk measurable_snd))
        simpa [Set.preimage] using measurable_measure_prodMk_left hms
      exact lintegral_two_mul_add _ _ hg
    rw [heq_fn]
    exact (measurable_const.mul hm_gt).add hm_eq
  constructor
  · intro hinv
    have hseteq : ∀ A : Set S, MeasurableSet A →
        ∫⁻ y in A,
          ∫⁻ x, (2 * θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ ∂θ =
          ∫⁻ _ in A, (1 : ℝ≥0∞) ∂θ := by
      intro A hA
      rw [← nearestOrderKernel_finTwo_zero_eq_lintegral θ hA, hinv.def, setLIntegral_one]
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm_sum measurable_const
      (fun A hA _ ↦ hseteq A hA)
  · intro hae
    rw [Kernel.Invariant]
    ext A hA
    rw [nearestOrderKernel_finTwo_zero_eq_lintegral θ hA]
    have hres : (fun y : S ↦
        ∫⁻ x, (2 * θ {z | dist x y < dist x z} + θ {z | dist x z = dist x y}) ∂θ) =ᵐ[θ.restrict A]
        fun _ ↦ (1 : ℝ≥0∞) := ae_restrict_of_ae hae
    rw [lintegral_congr_ae hres, setLIntegral_one]

/-- **Equation `(1224)` (Section 4)**: `θ` is invariant under `nearestOrderKernel θ (1 : Fin 2)`
if and only if the conditional Radon–Nikodym density
`∫ (2 * θ {z | dist x z < dist x y} + θ {z | dist x z = dist x y}) ∂θ` equals `1` for `θ`-a.e. `y`.
-/
theorem nearestOrderKernel_finTwo_one_invariant_iff_ae (θ : Measure S) [IsProbabilityMeasure θ] :
    (nearestOrderKernel θ (1 : Fin 2)).Invariant θ ↔
      ∀ᵐ y ∂θ,
        ∫⁻ x, (2 * θ {z | dist x z < dist x y} + θ {z | dist x z = dist x y}) ∂θ = 1 := by
  have hm_lt := measurable_theta_gt θ
  have hm_eq := measurable_theta_eq θ
  have hm_sum : Measurable (fun y : S ↦
      ∫⁻ x, (2 * θ {z | dist x z < dist x y} + θ {z | dist x z = dist x y}) ∂θ) := by
    have heq_fn : (fun y : S ↦
        ∫⁻ x, (2 * θ {z | dist x z < dist x y} + θ {z | dist x z = dist x y}) ∂θ) =
        fun y ↦ 2 * (∫⁻ x, θ {z | dist x z < dist x y} ∂θ) +
          (∫⁻ x, θ {z | dist x z = dist x y} ∂θ) := by
      ext y
      have hl : Measurable (fun x : S ↦ θ {z | dist x z < dist x y}) := by
        have hms : MeasurableSet {p : S × S | dist p.1 p.2 < dist p.1 y} :=
          measurableSet_lt (measurable_dist.comp (measurable_fst.prodMk measurable_snd))
            (measurable_dist.comp (measurable_fst.prodMk measurable_const))
        simpa [Set.preimage] using measurable_measure_prodMk_left hms
      exact lintegral_two_mul_add _ _ hl
    rw [heq_fn]
    exact (measurable_const.mul hm_lt).add hm_eq
  constructor
  · intro hinv
    have hseteq : ∀ A : Set S, MeasurableSet A →
        ∫⁻ y in A,
          ∫⁻ x, (2 * θ {z | dist x z < dist x y} + θ {z | dist x z = dist x y}) ∂θ ∂θ =
          ∫⁻ _ in A, (1 : ℝ≥0∞) ∂θ := by
      intro A hA
      rw [← nearestOrderKernel_finTwo_one_eq_lintegral θ hA, hinv.def, setLIntegral_one]
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm_sum measurable_const
      (fun A hA _ ↦ hseteq A hA)
  · intro hae
    rw [Kernel.Invariant]
    ext A hA
    rw [nearestOrderKernel_finTwo_one_eq_lintegral θ hA]
    have hres : (fun y : S ↦
        ∫⁻ x, (2 * θ {z | dist x z < dist x y} + θ {z | dist x z = dist x y}) ∂θ) =ᵐ[θ.restrict A]
        fun _ ↦ (1 : ℝ≥0∞) := ae_restrict_of_ae hae
    rw [lintegral_congr_ae hres, setLIntegral_one]

/-- **Theorem (`\ref{P:k=2}`, Section 4)**: For every compact metric space `S`, the set of
invariant probability distributions for `π_{1,2}` equals the set of invariant probability
distributions for `π_{2,2}`: `(nearestOrderKernel θ 0).Invariant θ ↔
(nearestOrderKernel θ 1).Invariant θ`. -/
theorem nearestOrderKernel_finTwo_zero_invariant_iff_one (θ : Measure S)
    [IsProbabilityMeasure θ] :
    (nearestOrderKernel θ (0 : Fin 2)).Invariant θ ↔
      (nearestOrderKernel θ (1 : Fin 2)).Invariant θ := by
  rw [nearestOrderKernel_finTwo_zero_invariant_iff_ae,
    nearestOrderKernel_finTwo_one_invariant_iff_ae]
  refine eventually_congr (Eventually.of_forall fun y ↦ ?_)
  have hf_gt : Measurable (fun x : S ↦ θ {z | dist x y < dist x z}) := by
    have hms : MeasurableSet {p : S × S | dist p.1 y < dist p.1 p.2} :=
      measurableSet_lt (measurable_dist.comp (measurable_fst.prodMk measurable_const))
        (measurable_dist.comp (measurable_fst.prodMk measurable_snd))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  have hf_lt : Measurable (fun x : S ↦ θ {z | dist x z < dist x y}) := by
    have hms : MeasurableSet {p : S × S | dist p.1 p.2 < dist p.1 y} :=
      measurableSet_lt (measurable_dist.comp (measurable_fst.prodMk measurable_snd))
        (measurable_dist.comp (measurable_fst.prodMk measurable_const))
    simpa [Set.preimage] using measurable_measure_prodMk_left hms
  rw [lintegral_two_mul_add _ _ hf_gt, lintegral_two_mul_add _ _ hf_lt]
  have htri := lintegral_trichotomy_dist θ y
  let a := ∫⁻ x, θ {z | dist x y < dist x z} ∂θ
  let b := ∫⁻ x, θ {z | dist x z = dist x y} ∂θ
  let c := ∫⁻ x, θ {z | dist x z < dist x y} ∂θ
  have ha_ne : a ≠ ⊤ := by
    have hle : a ≤ 1 := (lintegral_mono (μ := θ) fun _ ↦ prob_le_one).trans_eq (by simp)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hb_ne : b ≠ ⊤ := by
    have hle : b ≤ 1 := (lintegral_mono (μ := θ) fun _ ↦ prob_le_one).trans_eq (by simp)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hc_ne : c ≠ ⊤ := by
    have hle : c ≤ 1 := (lintegral_mono (μ := θ) fun _ ↦ prob_le_one).trans_eq (by simp)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have ha_2ne : (2 * a + b) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_ne, hb_ne⟩
  have hc_2ne : (2 * c + b) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc_ne, hb_ne⟩
  have htri_r : a.toReal + b.toReal + c.toReal = 1 := by
    have h := congrArg ENNReal.toReal htri
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha_ne, hb_ne⟩) hc_ne,
      ENNReal.toReal_add ha_ne hb_ne, ENNReal.toReal_one] at h
  change 2 * a + b = 1 ↔ 2 * c + b = 1
  constructor <;> intro heq
  · have hr := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_ne) hb_ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at hr
    have hcr : 2 * c.toReal + b.toReal = 1 := by linarith
    rw [← ENNReal.toReal_eq_toReal_iff' hc_2ne ENNReal.one_ne_top,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc_ne) hb_ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    exact hcr
  · have hr := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc_ne) hb_ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at hr
    have har : 2 * a.toReal + b.toReal = 1 := by linarith
    rw [← ENNReal.toReal_eq_toReal_iff' ha_2ne ENNReal.one_ne_top,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_ne) hb_ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    exact har

end CaseKEqTwo

end Papers.arxiv_2404_01348

