/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Dylan Zhang, Hanning Zhang,
   Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang, "ScaleBiO:
   Scalable Bilevel Optimization for LLM Data Reweighting", arXiv:2406.19976 (v1),
   https://arxiv.org/abs/2406.19976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation

/-!
# Orthogonal Block Coordinate Partitions and Stochastic Variance Bounds

Orthogonal block coordinate embeddings and projections on real inner product spaces, concrete
Euclidean coordinate-assignment partitions, conditional expectation identities for uniformly
sampled blocks, and minibatch/minimax conditional variance bounds.

## Main declarations

* `Papers.arxiv_2406_19976.OrthogonalBlockPartition`: orthogonal block coordinate embedding and
  projection maps `U_j` and `U_j^T`, with norm and inner-product identities.
* `Papers.arxiv_2406_19976.blockPartitionOfMap`: explicit instantiation of
  `OrthogonalBlockPartition` on `EuclideanSpace ℝ (Fin d)` induced by `blockOf : Fin d → Fin J`.
* `Papers.arxiv_2406_19976.condExp_embed_proj_ae_eq`,
  `Papers.arxiv_2406_19976.condExp_norm_embed_proj_sq_ae_eq`,
  `Papers.arxiv_2406_19976.condExp_embed_proj_sub_ae_eq`,
  `Papers.arxiv_2406_19976.condExp_norm_embed_proj_sq_sub_ae_eq`:
  conditional expectation identities for uniformly sampled independent blocks.
* `Papers.arxiv_2406_19976.condExp_norm_avg_sub_sq_le`,
  `Papers.arxiv_2406_19976.condExp_minimax_noise_sq_le`,
  `Papers.arxiv_2406_19976.condExp_minimax_noise_sq_le_sharedBatch`:
  minibatch `1 / B` variance reduction and minimax outer gradient noise bounds.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v1`):

* Block partition notation (`acl_latex.tex:374-377`): `OrthogonalBlockPartition`,
  `blockPartitionOfMap`.
* Appendix D (`acl_latex.tex:813-829`, `880-888`): minibatch variance decomposition and randomized
  block conditional expectations.
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section BlockPartitions

/-- Orthogonal block coordinate partition of a real inner product space `H₂` into `J` subspaces
`B j`, abstracting column-slice embeddings `U_j : B j →L[ℝ] H₂` and transposed projections
`U_j^T : H₂ →L[ℝ] B j` satisfying `U_j^T U_j = I`, `U_i^T U_j = 0` (`i ≠ j`), and
`∑ j, U_j U_j^T = I`. -/
structure OrthogonalBlockPartition
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (J : ℕ) (B : Fin J → Type*)
    [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℝ (B j)] where
  /-- Isometric block embedding `U_j : B j →L[ℝ] H₂`. -/
  embed : ∀ j : Fin J, B j →L[ℝ] H₂
  /-- Orthogonal block coordinate projection `U_j^T : H₂ →L[ℝ] B j`. -/
  proj : ∀ j : Fin J, H₂ →L[ℝ] B j
  /-- Left-inverse property `U_j^T (U_j v) = v`. -/
  proj_embed_self : ∀ (j : Fin J) (v : B j), proj j (embed j v) = v
  /-- Mutual orthogonality of distinct embedded blocks. -/
  inner_embed_ne : ∀ {i j : Fin J}, i ≠ j → ∀ (u : B i) (v : B j),
    ⟪embed i u, embed j v⟫ = 0
  /-- Adjoint identity `⟪U_j^T x, v⟫ = ⟪x, U_j v⟫`. -/
  proj_adjoint : ∀ (j : Fin J) (x : H₂) (v : B j), ⟪proj j x, v⟫ = ⟪x, embed j v⟫
  /-- Resolution of the identity `∑ j, U_j (U_j^T x) = x`. -/
  sum_embed_proj : ∀ x : H₂, (∑ j : Fin J, embed j (proj j x)) = x

namespace OrthogonalBlockPartition

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  {J : ℕ} {B : Fin J → Type*}
  [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℝ (B j)]
  (part : OrthogonalBlockPartition H₂ J B)

/-- Each block embedding `U_j` preserves norms: `‖U_j v‖ = ‖v‖`. -/
theorem norm_embed (j : Fin J) (v : B j) : ‖part.embed j v‖ = ‖v‖ := by
  have hsq : ‖part.embed j v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← part.proj_adjoint j (part.embed j v) v, part.proj_embed_self]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Pythagorean decomposition over blocks: `∑ j, ‖U_j^T x‖^2 = ‖x‖^2`. -/
theorem sum_norm_proj_sq (x : H₂) : (∑ j : Fin J, ‖part.proj j x‖ ^ 2) = ‖x‖ ^ 2 := by
  have hdecomp : ‖x‖ ^ 2 = ∑ i : Fin J, ∑ j : Fin J,
      ⟪part.embed i (part.proj i x), part.embed j (part.proj j x)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← part.sum_embed_proj x]
    simp_rw [sum_inner, inner_sum]
  rw [hdecomp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, part.norm_embed]
  · intro j _ hji
    exact part.inner_embed_ne hji.symm (part.proj i x) (part.proj j x)
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Each block projection is nonexpansive: `‖U_j^T x‖ ≤ ‖x‖`. -/
theorem norm_proj_le (j : Fin J) (x : H₂) : ‖part.proj j x‖ ≤ ‖x‖ := by
  have hsq : ‖part.proj j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← part.sum_norm_proj_sq x]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖part.proj i x‖)) (Finset.mem_univ j)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Inner product with a block-projected vector satisfies
`⟪x, U_j U_j^T y⟫ = ⟪U_j^T x, U_j^T y⟫`. -/
theorem inner_embed_proj_eq (j : Fin J) (x y : H₂) :
    ⟪x, part.embed j (part.proj j y)⟫ = ⟪part.proj j x, part.proj j y⟫ :=
  (part.proj_adjoint j x (part.proj j y)).symm

/-- Summing block inner products recovers the ambient inner product. -/
theorem sum_embed_proj_inner (x y : H₂) :
    (∑ j : Fin J, ⟪x, part.embed j (part.proj j y)⟫) = ⟪x, y⟫ := by
  rw [← inner_sum, part.sum_embed_proj]

end OrthogonalBlockPartition

private lemma sum_dite_eq_subtype {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (f : {a : α // P a} → ℝ) :
    (∑ a : α, if h : P a then f ⟨a, h⟩ else 0) = ∑ a : {a : α // P a}, f a := by
  let g : α → ℝ := fun a ↦ if h : P a then f ⟨a, h⟩ else 0
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) P g).symm
  have hzero : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), g a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hna : ¬ P a := (Finset.mem_filter.1 ha).2
    simp [g, hna]
  have hbij : ∑ a ∈ Finset.univ.filter P, g a = ∑ a : {a : α // P a}, f a := by
    refine (Finset.sum_bij (fun a _ ↦ a.1) ?_ ?_ ?_ ?_).symm
    · intro a _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ a.1, a.2⟩
    · intro a₁ _ a₂ _ h
      exact Subtype.ext h
    · intro k hk
      exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩
    · intro a _
      simp [g, a.2]
  change ∑ a : α, g a = _
  rw [hsplit, hzero, add_zero, hbij]

/-- Concrete permutation-block instantiation of `OrthogonalBlockPartition` on
`EuclideanSpace ℝ (Fin d)` induced by an assignment `blockOf : Fin d → Fin J`. -/
def blockPartitionOfMap {d J : ℕ} (blockOf : Fin d → Fin J) :
    OrthogonalBlockPartition (EuclideanSpace ℝ (Fin d)) J
      (fun j ↦ EuclideanSpace ℝ {i : Fin d // blockOf i = j}) where
  embed j := by
    refine LinearMap.mkContinuous
      { toFun := fun v ↦ WithLp.toLp 2 (fun k : Fin d ↦
          if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0)
        map_add' := fun u v ↦ by
          apply (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
          ext k
          change (if h : blockOf k = j then (u.ofLp + v.ofLp) ⟨k, h⟩ else 0) =
            (if h : blockOf k = j then u.ofLp ⟨k, h⟩ else 0) +
              (if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0)
          by_cases hk : blockOf k = j <;> simp [hk]
        map_smul' := fun c v ↦ by
          apply (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
          ext k
          change (if h : blockOf k = j then (c • v.ofLp) ⟨k, h⟩ else 0) =
            c * (if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0)
          by_cases hk : blockOf k = j <;> simp [hk] }
      1 fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ∀ k : Fin d,
        ((WithLp.toLp 2 (fun k' : Fin d ↦
          if h : blockOf k' = j then v.ofLp ⟨k', h⟩ else 0)).ofLp k) ^ 2 =
          if h : blockOf k = j then (v.ofLp ⟨k, h⟩) ^ 2 else 0 := by
      intro k
      change (if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0) ^ 2 = _
      by_cases hk : blockOf k = j <;> simp [hk]
    simp_rw [hsq]
    rw [sum_dite_eq_subtype (fun k ↦ blockOf k = j) (fun a ↦ (v.ofLp a) ^ 2)]
  proj j := by
    refine LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : {i : Fin d // blockOf i = j} ↦ x.ofLp i.1)
        map_add' := fun x y ↦ by
          apply (WithLp.linearEquiv 2 ℝ ({i : Fin d // blockOf i = j} → ℝ)).injective
          ext i
          rfl
        map_smul' := fun c x ↦ by
          apply (WithLp.linearEquiv 2 ℝ ({i : Fin d // blockOf i = j} → ℝ)).injective
          ext i
          rfl }
      1 fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change ∑ a : {i : Fin d // blockOf i = j}, (x.ofLp a.1) ^ 2 ≤ ∑ k : Fin d, (x.ofLp k) ^ 2
    rw [← sum_dite_eq_subtype (fun k ↦ blockOf k = j) (fun a ↦ (x.ofLp a.1) ^ 2)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg (x.ofLp k)
  proj_embed_self j v := by
    apply (WithLp.linearEquiv 2 ℝ ({i : Fin d // blockOf i = j} → ℝ)).injective
    ext i
    change (if h : blockOf i.1 = j then v.ofLp ⟨i.1, h⟩ else 0) = v.ofLp i
    simp [i.2]
  inner_embed_ne {i j} hij u v := by
    simp only [PiLp.inner_apply, Real.inner_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change (if h : blockOf k = i then u.ofLp ⟨k, h⟩ else 0) *
      (if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0) = 0
    by_cases hi : blockOf k = i <;> by_cases hj : blockOf k = j
    · exact False.elim (hij (hi.symm.trans hj))
    · simp [hj]
    · simp [hi]
    · simp [hi]
  proj_adjoint j x v := by
    simp only [PiLp.inner_apply, Real.inner_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : ∀ k : Fin d,
        x.ofLp k * (if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0) =
          if h : blockOf k = j then x.ofLp k * v.ofLp ⟨k, h⟩ else 0 := by
      intro k
      by_cases hk : blockOf k = j <;> simp [hk]
    change (∑ a : {i : Fin d // blockOf i = j}, x.ofLp a.1 * v.ofLp a) =
      ∑ k : Fin d, x.ofLp k * (if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0)
    simp_rw [hmul]
    exact (sum_dite_eq_subtype (fun k ↦ blockOf k = j) (fun a ↦ x.ofLp a.1 * v.ofLp a)).symm
  sum_embed_proj x := by
    apply (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
    rw [map_sum]
    ext k
    simp only [Finset.sum_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    change (∑ j : Fin J, if blockOf k = j then x.ofLp k else 0) = x.ofLp k
    simp [Finset.sum_ite_eq]

/-- Coordinate evaluation of `blockPartitionOfMap.proj`. -/
@[simp]
theorem blockPartitionOfMap_proj_apply {d J : ℕ} (blockOf : Fin d → Fin J) (j : Fin J)
    (x : EuclideanSpace ℝ (Fin d)) (i : {i : Fin d // blockOf i = j}) :
    ((blockPartitionOfMap blockOf).proj j x).ofLp i = x.ofLp i.1 := by rfl

/-- Coordinate evaluation of `blockPartitionOfMap.embed`. -/
@[simp]
theorem blockPartitionOfMap_embed_apply {d J : ℕ} (blockOf : Fin d → Fin J) (j : Fin J)
    (v : EuclideanSpace ℝ {i : Fin d // blockOf i = j}) (k : Fin d) :
    ((blockPartitionOfMap blockOf).embed j v).ofLp k =
      if h : blockOf k = j then v.ofLp ⟨k, h⟩ else 0 := by rfl

end BlockPartitions

section RandomizedBlockExpectations

private lemma integrable_inner_of_memLp_two {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := by
  have hfsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hgsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine (hfsq.add hgsq).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with ω
  have h1 : ‖⟪f ω, g ω⟫‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le_norm (f ω) (g ω)
  have h2 : ‖f ω‖ * ‖g ω‖ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
    have hsq := two_mul_le_add_sq ‖f ω‖ ‖g ω‖
    nlinarith [norm_nonneg (f ω), norm_nonneg (g ω)]
  exact h1.trans h2

private lemma eventuallyEq_finset_sum {Ω H ι : Type*} [AddCommMonoid H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (s : Finset ι) {f g : ι → Ω → H}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma condExp_indicator_uniform_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {J : ℕ} {j : Ω → Fin J}
    (hj : Measurable j) (hjunif : ∀ c : Fin J, μ.real {ω | j ω = c} = 1 / (J : ℝ))
    (hindep : Indep (MeasurableSpace.comap j ⊤) m μ) (c : Fin J) :
    μ[{ω | j ω = c}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun _ ↦ (1 / (J : ℝ)) := by
  let χ : Ω → ℝ := {ω | j ω = c}.indicator (fun _ ↦ 1)
  have hmeas_comap : MeasurableSet[MeasurableSpace.comap j ⊤] {ω | j ω = c} :=
    ⟨{c}, trivial, rfl⟩
  have hχ_sm : StronglyMeasurable[MeasurableSpace.comap j ⊤] χ :=
    stronglyMeasurable_const.indicator hmeas_comap
  have hcond := condExp_indep_eq hj.comap_le hm hχ_sm hindep
  have hint_χ : ∫ ω, χ ω ∂μ = 1 / (J : ℝ) := by
    have hset : MeasurableSet {ω | j ω = c} := hj (measurableSet_singleton c)
    rw [integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one, hjunif c]
  filter_upwards [hcond] with ω hω
  exact hω.trans hint_χ

/-- Conditional expectation of a uniformly sampled orthogonal block projection equals `1 / J`
times the ambient vector. -/
theorem condExp_embed_proj_ae_eq {H₂ Ω : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ} {B : Fin J → Type*}
    [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℝ (B j)]
    (part : OrthogonalBlockPartition H₂ J B) (hm : m ≤ mΩ)
    {j : Ω → Fin J} (hj : Measurable j)
    (hjunif : ∀ c : Fin J, μ.real {ω | j ω = c} = 1 / (J : ℝ))
    (hindep : Indep (MeasurableSpace.comap j ⊤) m μ)
    {G : Ω → H₂} (hGm : StronglyMeasurable[m] G) (hGint : Integrable G μ) :
    μ[fun ω ↦ part.embed (j ω) (part.proj (j ω) (G ω)) | m] =ᵐ[μ]
      fun ω ↦ (1 / (J : ℝ)) • G ω := by
  let χ : Fin J → Ω → ℝ := fun c ↦ {ω | j ω = c}.indicator (fun _ ↦ 1)
  let T : Fin J → H₂ →L[ℝ] H₂ := fun c ↦ (part.embed c).comp (part.proj c)
  have hdecomp : (fun ω ↦ part.embed (j ω) (part.proj (j ω) (G ω))) =
      ∑ c : Fin J, fun ω ↦ χ c ω • T c (G ω) := by
    ext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (j ω)]
    · simp [χ, T]
    · intro c _ hne
      have hnot : ω ∉ {ω' | j ω' = c} := fun hmem ↦ hne (Eq.symm hmem)
      simp [χ, hnot]
    · intro hjmem
      exact False.elim (hjmem (Finset.mem_univ (j ω)))
  have hterm_int : ∀ c ∈ (Finset.univ : Finset (Fin J)),
      Integrable (fun ω ↦ χ c ω • T c (G ω)) μ := by
    intro c _
    have hset : MeasurableSet {ω | j ω = c} := hj (measurableSet_singleton c)
    have heq : (fun ω ↦ χ c ω • T c (G ω)) =
        {ω | j ω = c}.indicator (fun ω ↦ T c (G ω)) := by
      ext ω
      by_cases hω : j ω = c <;> simp [χ, hω]
    rw [heq]
    exact ((T c).integrable_comp hGint).indicator hset
  have hterm_ce : ∀ c : Fin J,
      μ[fun ω ↦ χ c ω • T c (G ω) | m] =ᵐ[μ] fun ω ↦ (1 / (J : ℝ)) • T c (G ω) := by
    intro c
    have hχ_int : Integrable (χ c) μ :=
      (integrable_const (1 : ℝ)).indicator (hj (measurableSet_singleton c))
    have hTG_meas : AEStronglyMeasurable[m] (fun ω ↦ T c (G ω)) μ :=
      ((T c).continuous.comp_stronglyMeasurable hGm).aestronglyMeasurable
    have hpull := condExp_smul_of_aestronglyMeasurable_right hχ_int
      (hterm_int c (Finset.mem_univ c)) hTG_meas
    have hunif := condExp_indicator_uniform_eq hm hj hjunif hindep c
    filter_upwards [hpull, hunif] with ω hω₁ hω₂
    change μ[χ c • fun ω' ↦ T c (G ω') | m] ω = _
    rw [hω₁]
    change μ[χ c | m] ω • T c (G ω) = _
    rw [hω₂]
  have hsum_ce := condExp_finsetSum hterm_int m
  have hae_sum := eventuallyEq_finset_sum Finset.univ fun c _ ↦ hterm_ce c
  rw [hdecomp]
  refine hsum_ce.trans ?_
  filter_upwards [hae_sum] with ω hω
  simp only [Finset.sum_apply] at hω ⊢
  rw [hω, ← Finset.smul_sum]
  congr 1
  exact part.sum_embed_proj (G ω)

/-- Conditional expectation of the squared norm of a uniformly sampled orthogonal block projection
equals `1 / J` times the ambient squared norm. -/
theorem condExp_norm_embed_proj_sq_ae_eq {H₂ Ω : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ} {B : Fin J → Type*}
    [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℝ (B j)]
    (part : OrthogonalBlockPartition H₂ J B) (hm : m ≤ mΩ)
    {j : Ω → Fin J} (hj : Measurable j)
    (hjunif : ∀ c : Fin J, μ.real {ω | j ω = c} = 1 / (J : ℝ))
    (hindep : Indep (MeasurableSpace.comap j ⊤) m μ)
    {G : Ω → H₂} (hGm : StronglyMeasurable[m] G)
    (hGsq : Integrable (fun ω ↦ ‖G ω‖ ^ 2) μ) :
    μ[fun ω ↦ ‖part.embed (j ω) (part.proj (j ω) (G ω))‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ (1 / (J : ℝ)) * ‖G ω‖ ^ 2 := by
  let χ : Fin J → Ω → ℝ := fun c ↦ {ω | j ω = c}.indicator (fun _ ↦ 1)
  let N : Fin J → Ω → ℝ := fun c ω ↦ ‖part.proj c (G ω)‖ ^ 2
  have hdecomp : (fun ω ↦ ‖part.embed (j ω) (part.proj (j ω) (G ω))‖ ^ 2) =
      ∑ c : Fin J, fun ω ↦ χ c ω * N c ω := by
    ext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (j ω)]
    · simp [χ, N, part.norm_embed]
    · intro c _ hne
      have hnot : ω ∉ {ω' | j ω' = c} := fun hmem ↦ hne (Eq.symm hmem)
      simp [χ, hnot]
    · intro hjmem
      exact False.elim (hjmem (Finset.mem_univ (j ω)))
  have hN_sm : ∀ c : Fin J, StronglyMeasurable[m] (N c) := fun c ↦
    ((continuous_pow 2).comp
      (continuous_norm.comp (part.proj c).continuous)).comp_stronglyMeasurable hGm
  have hN_int : ∀ c : Fin J, Integrable (N c) μ := by
    intro c
    refine hGsq.mono' ((hN_sm c).mono hm).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (part.norm_proj_le c (G ω)) 2
  have hterm_int : ∀ c ∈ (Finset.univ : Finset (Fin J)),
      Integrable (fun ω ↦ χ c ω * N c ω) μ := by
    intro c _
    have hset : MeasurableSet {ω | j ω = c} := hj (measurableSet_singleton c)
    have heq : (fun ω ↦ χ c ω * N c ω) = {ω | j ω = c}.indicator (N c) := by
      ext ω
      by_cases hω : j ω = c <;> simp [χ, hω]
    rw [heq]
    exact (hN_int c).indicator hset
  have hterm_ce : ∀ c : Fin J,
      μ[fun ω ↦ χ c ω * N c ω | m] =ᵐ[μ] fun ω ↦ (1 / (J : ℝ)) * N c ω := by
    intro c
    have hχ_int : Integrable (χ c) μ :=
      (integrable_const (1 : ℝ)).indicator (hj (measurableSet_singleton c))
    have hpull := condExp_mul_of_stronglyMeasurable_right (hN_sm c)
      (hterm_int c (Finset.mem_univ c)) hχ_int
    have hunif := condExp_indicator_uniform_eq hm hj hjunif hindep c
    filter_upwards [hpull, hunif] with ω hω₁ hω₂
    change μ[χ c * N c | m] ω = _
    rw [hω₁, Pi.mul_apply, hω₂]
  have hsum_ce := condExp_finsetSum hterm_int m
  have hae_sum := eventuallyEq_finset_sum Finset.univ fun c _ ↦ hterm_ce c
  rw [hdecomp]
  refine hsum_ce.trans ?_
  filter_upwards [hae_sum] with ω hω
  simp only [Finset.sum_apply] at hω ⊢
  rw [hω, ← Finset.mul_sum]
  congr 1
  exact part.sum_norm_proj_sq (G ω)

/-- Tower version of `condExp_embed_proj_ae_eq` for a sub-`σ`-algebra `m₀ ≤ m`. -/
theorem condExp_embed_proj_sub_ae_eq {H₂ Ω : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {m₀ m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ} {B : Fin J → Type*}
    [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℝ (B j)]
    (part : OrthogonalBlockPartition H₂ J B) (hm₀ : m₀ ≤ m) (hm : m ≤ mΩ)
    {j : Ω → Fin J} (hj : Measurable j)
    (hjunif : ∀ c : Fin J, μ.real {ω | j ω = c} = 1 / (J : ℝ))
    (hindep : Indep (MeasurableSpace.comap j ⊤) m μ)
    {G : Ω → H₂} (hGm : StronglyMeasurable[m] G) (hGint : Integrable G μ) :
    μ[fun ω ↦ part.embed (j ω) (part.proj (j ω) (G ω)) | m₀] =ᵐ[μ]
      fun ω ↦ (1 / (J : ℝ)) • μ[G | m₀] ω := by
  have htower := condExp_condExp_of_le (μ := μ)
    (f := fun ω ↦ part.embed (j ω) (part.proj (j ω) (G ω))) hm₀ hm
  have hinner := condExp_embed_proj_ae_eq part hm hj hjunif hindep hGm hGint
  exact htower.symm.trans ((condExp_congr_ae hinner).trans
    (condExp_smul (μ := μ) (1 / (J : ℝ)) G m₀))

/-- Tower version of `condExp_norm_embed_proj_sq_sub_ae_eq` for a sub-`σ`-algebra `m₀ ≤ m`. -/
theorem condExp_norm_embed_proj_sq_sub_ae_eq {H₂ Ω : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {m₀ m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ} {B : Fin J → Type*}
    [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℝ (B j)]
    (part : OrthogonalBlockPartition H₂ J B) (hm₀ : m₀ ≤ m) (hm : m ≤ mΩ)
    {j : Ω → Fin J} (hj : Measurable j)
    (hjunif : ∀ c : Fin J, μ.real {ω | j ω = c} = 1 / (J : ℝ))
    (hindep : Indep (MeasurableSpace.comap j ⊤) m μ)
    {G : Ω → H₂} (hGm : StronglyMeasurable[m] G)
    (hGsq : Integrable (fun ω ↦ ‖G ω‖ ^ 2) μ) :
    μ[fun ω ↦ ‖part.embed (j ω) (part.proj (j ω) (G ω))‖ ^ 2 | m₀] =ᵐ[μ]
      fun ω ↦ (1 / (J : ℝ)) * μ[fun ω' ↦ ‖G ω'‖ ^ 2 | m₀] ω := by
  have htower := condExp_condExp_of_le (μ := μ)
    (f := fun ω ↦ ‖part.embed (j ω) (part.proj (j ω) (G ω))‖ ^ 2) hm₀ hm
  have hinner := condExp_norm_embed_proj_sq_ae_eq part hm hj hjunif hindep hGm hGsq
  exact htower.symm.trans ((condExp_congr_ae hinner).trans
    (condExp_smul (μ := μ) (1 / (J : ℝ)) (fun ω ↦ ‖G ω‖ ^ 2) m₀))

end RandomizedBlockExpectations

section VarianceReduction

/-- Bias-variance decomposition for conditional second moments: if `f` is `m`-measurable and `g`
has conditional expectation `0` given `m`, then `𝔼[‖f + g‖^2 | m] = 𝔼[‖g‖^2 | m] + ‖f‖^2` a.e. -/
theorem condExp_norm_add_sq_of_condExp_eq_zero {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {f g : Ω → H}
    (hf_meas : AEStronglyMeasurable[m] f μ) (hf_lp : MemLp f 2 μ) (hg_lp : MemLp g 2 μ)
    (hg_zero : μ[g | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖f ω + g ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖g ω'‖ ^ 2 | m] ω + ‖f ω‖ ^ 2 := by
  have hfsq := (memLp_two_iff_integrable_sq_norm hf_lp.aestronglyMeasurable).1 hf_lp
  have hgsq := (memLp_two_iff_integrable_sq_norm hg_lp.aestronglyMeasurable).1 hg_lp
  have hinner_int := integrable_inner_of_memLp_two hf_lp hg_lp
  have htwo_int : Integrable (fun ω ↦ 2 * ⟪f ω, g ω⟫) μ := hinner_int.const_mul 2
  have hg_int : Integrable g μ := memLp_one_iff_integrable.1 (hg_lp.mono_exponent one_le_two)
  have hexp : (fun ω ↦ ‖f ω + g ω‖ ^ 2) =
      (fun ω ↦ ‖g ω‖ ^ 2 + (‖f ω‖ ^ 2 + 2 * ⟪f ω, g ω⟫)) := by
    ext ω
    rw [norm_add_sq_real]
    ring
  have hce_sum1 := condExp_add hgsq (hfsq.add htwo_int) m
  have hce_sum2 := condExp_add hfsq htwo_int m
  have hf_sq_meas : AEStronglyMeasurable[m] (fun ω ↦ ‖f ω‖ ^ 2) μ := by
    have hsm : StronglyMeasurable[m] (fun ω ↦ ‖hf_meas.mk f ω‖ ^ 2) :=
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
        hf_meas.stronglyMeasurable_mk
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hf_meas.ae_eq_mk] with ω hω
    rw [hω]
  have hce_f := condExp_of_aestronglyMeasurable' hm hf_sq_meas hfsq
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hf_meas hinner_int hg_int
  have hce_cross : μ[fun ω ↦ 2 * ⟪f ω, g ω⟫ | m] =ᵐ[μ] 0 := by
    have hsmul := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ⟪f ω, g ω⟫) m
    filter_upwards [hsmul, hpull, hg_zero] with ω hω₁ hω₂ hω₃
    have hω₂' : μ[fun ω' ↦ ⟪f ω', g ω'⟫ | m] ω = ⟪f ω, μ[g | m] ω⟫ := hω₂
    change μ[(2 : ℝ) • fun ω' ↦ ⟪f ω', g ω'⟫ | m] ω = 0
    rw [hω₁, Pi.smul_apply, smul_eq_mul, hω₂', hω₃, Pi.zero_apply, inner_zero_right, mul_zero]
  rw [hexp]
  refine hce_sum1.trans ?_
  filter_upwards [hce_sum2, hce_f, hce_cross] with ω hω₁ hω₂ hω₃
  simp only [Pi.add_apply] at hω₁ ⊢
  rw [hω₁, hω₂, hω₃, Pi.zero_apply, add_zero]

/-- Conditional Pythagorean identity for conditionally uncorrelated `L²` random vectors. -/
theorem condExp_norm_add_sq_of_uncorr {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → H} (hf_lp : MemLp f 2 μ) (hg_lp : MemLp g 2 μ)
    (huncorr : μ[fun ω ↦ ⟪f ω, g ω⟫ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖f ω + g ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖f ω'‖ ^ 2 | m] ω + μ[fun ω' ↦ ‖g ω'‖ ^ 2 | m] ω := by
  have hfsq := (memLp_two_iff_integrable_sq_norm hf_lp.aestronglyMeasurable).1 hf_lp
  have hgsq := (memLp_two_iff_integrable_sq_norm hg_lp.aestronglyMeasurable).1 hg_lp
  have htwo_int : Integrable (fun ω ↦ 2 * ⟪f ω, g ω⟫) μ :=
    (integrable_inner_of_memLp_two hf_lp hg_lp).const_mul 2
  have hexp : (fun ω ↦ ‖f ω + g ω‖ ^ 2) =
      (fun ω ↦ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) + 2 * ⟪f ω, g ω⟫) := by
    ext ω
    rw [norm_add_sq_real]
    ring
  have hce_sum1 := condExp_add (hfsq.add hgsq) htwo_int m
  have hce_sum2 := condExp_add hfsq hgsq m
  have hsmul := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ⟪f ω, g ω⟫) m
  rw [hexp]
  refine hce_sum1.trans ?_
  filter_upwards [hce_sum2, hsmul, huncorr] with ω hω₁ hω₂ hω₃
  simp only [Pi.add_apply] at hω₁ ⊢
  rw [hω₁]
  change _ + μ[(2 : ℝ) • fun ω' ↦ ⟪f ω', g ω'⟫ | m] ω = _
  rw [hω₂, Pi.smul_apply, smul_eq_mul, hω₃, Pi.zero_apply, mul_zero, add_zero]

/-- Minibatch variance reduction: the average of `B` conditionally uncorrelated `L²` vectors each
having conditional second moment at most `σ ^ 2` has conditional second moment at most
`σ ^ 2 / B`. -/
theorem condExp_norm_avg_sub_sq_le {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {B : ℕ} (hB : 0 < B) {X : Fin B → Ω → H}
    (hX_lp : ∀ b, MemLp (X b) 2 μ)
    (hX_uncorr : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ →
      μ[fun ω ↦ ⟪X b₁ ω, X b₂ ω⟫ | m] =ᵐ[μ] 0)
    {σ : ℝ} (hX_var : ∀ b : Fin B, μ[fun ω ↦ ‖X b ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    μ[fun ω ↦ ‖((1 : ℝ) / (B : ℝ)) • ∑ b : Fin B, X b ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun _ ↦ σ ^ 2 / (B : ℝ) := by
  classical
  have hinner_int : ∀ p ∈ (Finset.univ : Finset (Fin B × Fin B)),
      Integrable (fun ω ↦ ⟪X p.1 ω, X p.2 ω⟫) μ := fun p _ ↦
    integrable_inner_of_memLp_two (hX_lp p.1) (hX_lp p.2)
  have hexp : (fun ω ↦ ‖((1 : ℝ) / (B : ℝ)) • ∑ b : Fin B, X b ω‖ ^ 2) =
      (((1 : ℝ) / (B : ℝ)) ^ 2) • (∑ p : Fin B × Fin B, fun ω ↦ ⟪X p.1 ω, X p.2 ω⟫) := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rw [Fintype.sum_prod_type]
  have hsum_ce := condExp_finsetSum hinner_int m
  have hsmul := condExp_smul (μ := μ) (((1 : ℝ) / (B : ℝ)) ^ 2)
    (∑ p : Fin B × Fin B, fun ω ↦ ⟪X p.1 ω, X p.2 ω⟫) m
  have hterm_le : ∀ p : Fin B × Fin B,
      μ[fun ω ↦ ⟪X p.1 ω, X p.2 ω⟫ | m] ≤ᵐ[μ]
        fun _ ↦ if p.1 = p.2 then σ ^ 2 else 0 := by
    intro p
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte]
      simp_rw [real_inner_self_eq_norm_sq]
      exact hX_var p.2
    · simp only [hp, ↓reduceIte]
      exact (hX_uncorr p.1 p.2 hp).le
  have hsum_le : (∑ p : Fin B × Fin B, μ[fun ω ↦ ⟪X p.1 ω, X p.2 ω⟫ | m]) ≤ᵐ[μ]
      fun _ ↦ (B : ℝ) * σ ^ 2 := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ p : Fin B × Fin B,
        μ[fun ω' ↦ ⟪X p.1 ω', X p.2 ω'⟫ | m] ω ≤ if p.1 = p.2 then σ ^ 2 else 0 :=
      ae_all_iff.2 hterm_le
    filter_upwards [hae_all] with ω hω
    simp only [Finset.sum_apply]
    calc ∑ p : Fin B × Fin B, μ[fun ω' ↦ ⟪X p.1 ω', X p.2 ω'⟫ | m] ω
        ≤ ∑ p : Fin B × Fin B, (if p.1 = p.2 then σ ^ 2 else 0) :=
          Finset.sum_le_sum fun p _ ↦ hω p
      _ = ∑ b₁ : Fin B, ∑ b₂ : Fin B, (if b₁ = b₂ then σ ^ 2 else 0) :=
          Fintype.sum_prod_type _
      _ = (B : ℝ) * σ ^ 2 := by simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
  have hB_ne : (B : ℝ) ≠ 0 := (Nat.cast_pos.2 hB).ne'
  rw [hexp]
  filter_upwards [hsmul, hsum_ce, hsum_le] with ω hω₁ hω₂ hω₃
  rw [hω₁, Pi.smul_apply, smul_eq_mul, hω₂]
  have hmul : ((1 : ℝ) / (B : ℝ)) ^ 2 *
      (∑ p : Fin B × Fin B, μ[fun ω' ↦ ⟪X p.1 ω', X p.2 ω'⟫ | m]) ω ≤
      ((1 : ℝ) / (B : ℝ)) ^ 2 * ((B : ℝ) * σ ^ 2) :=
    mul_le_mul_of_nonneg_left hω₃ (sq_nonneg _)
  refine hmul.trans_eq ?_
  field_simp [hB_ne]

private lemma condExp_inner_smul_sub_eq_zero {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (α : ℝ) {e₁ e₂w e₂u : Ω → H₁}
    (he₁_lp : MemLp e₁ 2 μ) (he₂w_lp : MemLp e₂w 2 μ) (he₂u_lp : MemLp e₂u 2 μ)
    (h1w : μ[fun ω ↦ ⟪e₁ ω, e₂w ω⟫ | m] =ᵐ[μ] 0)
    (h1u : μ[fun ω ↦ ⟪e₁ ω, e₂u ω⟫ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪e₁ ω, α • (e₂w ω - e₂u ω)⟫ | m] =ᵐ[μ] 0 := by
  have h1w_int := integrable_inner_of_memLp_two he₁_lp he₂w_lp
  have h1u_int := integrable_inner_of_memLp_two he₁_lp he₂u_lp
  have hrewrite : (fun ω ↦ ⟪e₁ ω, α • (e₂w ω - e₂u ω)⟫) =
      α • ((fun ω' ↦ ⟪e₁ ω', e₂w ω'⟫) - (fun ω' ↦ ⟪e₁ ω', e₂u ω'⟫)) := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, inner_smul_right, inner_sub_right]
  rw [hrewrite]
  have hsmul := condExp_smul (μ := μ) α
    ((fun ω ↦ ⟪e₁ ω, e₂w ω⟫) - (fun ω ↦ ⟪e₁ ω, e₂u ω⟫)) m
  have hsub := condExp_sub h1w_int h1u_int m
  filter_upwards [hsmul, hsub, h1w, h1u] with ω hω₁ hω₂ hωw hωu
  change _ = (0 : ℝ)
  rw [hω₁, Pi.smul_apply, smul_eq_mul, hω₂, Pi.sub_apply, hωw, hωu, Pi.zero_apply,
    sub_self, mul_zero]

/-- Conditional variance bound for the combined minimax outer gradient noise `e₁ + α • (e₂w - e₂u)`
when all three error components are pairwise conditionally uncorrelated given `m`. -/
theorem condExp_minimax_noise_sq_le {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {B : ℕ} {α σ₁ σ₂ : ℝ} {e₁ e₂w e₂u : Ω → H₁}
    (he₁_lp : MemLp e₁ 2 μ) (he₂w_lp : MemLp e₂w 2 μ) (he₂u_lp : MemLp e₂u 2 μ)
    (he₁_var : μ[fun ω ↦ ‖e₁ ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2 / (B : ℝ))
    (he₂w_var : μ[fun ω ↦ ‖e₂w ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (he₂u_var : μ[fun ω ↦ ‖e₂u ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (h1w : μ[fun ω ↦ ⟪e₁ ω, e₂w ω⟫ | m] =ᵐ[μ] 0)
    (h1u : μ[fun ω ↦ ⟪e₁ ω, e₂u ω⟫ | m] =ᵐ[μ] 0)
    (h2wu : μ[fun ω ↦ ⟪e₂w ω, e₂u ω⟫ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖e₁ ω + α • (e₂w ω - e₂u ω)‖ ^ 2 | m] ≤ᵐ[μ]
      fun _ ↦ (σ₁ ^ 2 + 2 * α ^ 2 * σ₂ ^ 2) / (B : ℝ) := by
  have he₂_diff_lp : MemLp (fun ω ↦ α • (e₂w ω - e₂u ω)) 2 μ :=
    (he₂w_lp.sub he₂u_lp).const_smul α
  have h1_diff_uncorr := condExp_inner_smul_sub_eq_zero α he₁_lp he₂w_lp he₂u_lp h1w h1u
  have h2_neg_uncorr : μ[fun ω ↦ ⟪e₂w ω, (-e₂u) ω⟫ | m] =ᵐ[μ] 0 := by
    have hneg : (fun ω ↦ ⟪e₂w ω, (-e₂u) ω⟫) = -(fun ω ↦ ⟪e₂w ω, e₂u ω⟫) := by
      ext ω
      rw [Pi.neg_apply, Pi.neg_apply, inner_neg_right]
    rw [hneg]
    filter_upwards [condExp_neg (fun ω ↦ ⟪e₂w ω, e₂u ω⟫) m, h2wu] with ω hω₁ hω₂
    change _ = (0 : ℝ)
    rw [hω₁, Pi.neg_apply, hω₂, Pi.zero_apply, neg_zero]
  have hsplit1 := condExp_norm_add_sq_of_uncorr he₁_lp he₂_diff_lp h1_diff_uncorr
  have hsplit2 := condExp_norm_add_sq_of_uncorr he₂w_lp he₂u_lp.neg h2_neg_uncorr
  have hscale : (fun ω ↦ ‖α • (e₂w ω - e₂u ω)‖ ^ 2) =
      (α ^ 2) • fun ω ↦ ‖e₂w ω + (-e₂u) ω‖ ^ 2 := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sub_eq_add_neg]
  have hce_scale : μ[fun ω ↦ ‖α • (e₂w ω - e₂u ω)‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ α ^ 2 * μ[fun ω' ↦ ‖e₂w ω' + (-e₂u) ω'‖ ^ 2 | m] ω := by
    rw [hscale]
    exact condExp_smul (μ := μ) (α ^ 2) (fun ω ↦ ‖e₂w ω + (-e₂u) ω‖ ^ 2) m
  have he₂u_neg_var : μ[fun ω ↦ ‖(-e₂u) ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ) := by
    simpa only [Pi.neg_apply, norm_neg] using he₂u_var
  filter_upwards [hsplit1, hce_scale, hsplit2, he₁_var, he₂w_var, he₂u_neg_var] with
    ω hω₁ hω₂ hω₃ h₁ h₂ h₃
  rw [hω₁, hω₂, hω₃]
  have htot : μ[fun ω' ↦ ‖e₁ ω'‖ ^ 2 | m] ω +
      α ^ 2 * (μ[fun ω' ↦ ‖e₂w ω'‖ ^ 2 | m] ω + μ[fun ω' ↦ ‖(-e₂u) ω'‖ ^ 2 | m] ω) ≤
      σ₁ ^ 2 / (B : ℝ) + α ^ 2 * (σ₂ ^ 2 / (B : ℝ) + σ₂ ^ 2 / (B : ℝ)) :=
    add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (sq_nonneg α))
  refine htot.trans_eq ?_
  ring

/-- Conditional variance bound for the minimax outer gradient noise `e₁ + α • (e₂w - e₂u)` when
validation noise `e₁` is conditionally uncorrelated with training noise `(e₂w, e₂u)` and the two
training gradient evaluations may share the same minibatch, yielding `(σ₁² + 4 * α² * σ₂²) / B`. -/
theorem condExp_minimax_noise_sq_le_sharedBatch {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {B : ℕ} {α σ₁ σ₂ : ℝ} {e₁ e₂w e₂u : Ω → H₁}
    (he₁_lp : MemLp e₁ 2 μ) (he₂w_lp : MemLp e₂w 2 μ) (he₂u_lp : MemLp e₂u 2 μ)
    (he₁_var : μ[fun ω ↦ ‖e₁ ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2 / (B : ℝ))
    (he₂w_var : μ[fun ω ↦ ‖e₂w ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (he₂u_var : μ[fun ω ↦ ‖e₂u ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (h1w : μ[fun ω ↦ ⟪e₁ ω, e₂w ω⟫ | m] =ᵐ[μ] 0)
    (h1u : μ[fun ω ↦ ⟪e₁ ω, e₂u ω⟫ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖e₁ ω + α • (e₂w ω - e₂u ω)‖ ^ 2 | m] ≤ᵐ[μ]
      fun _ ↦ (σ₁ ^ 2 + 4 * α ^ 2 * σ₂ ^ 2) / (B : ℝ) := by
  have he₂_diff_lp : MemLp (fun ω ↦ α • (e₂w ω - e₂u ω)) 2 μ :=
    (he₂w_lp.sub he₂u_lp).const_smul α
  have h1_diff_uncorr := condExp_inner_smul_sub_eq_zero α he₁_lp he₂w_lp he₂u_lp h1w h1u
  have hsplit1 := condExp_norm_add_sq_of_uncorr he₁_lp he₂_diff_lp h1_diff_uncorr
  have hdiff_sq_int : Integrable (fun ω ↦ ‖e₂w ω - e₂u ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (he₂w_lp.sub he₂u_lp).aestronglyMeasurable).1
      (he₂w_lp.sub he₂u_lp)
  have hw_sq_int := (memLp_two_iff_integrable_sq_norm he₂w_lp.aestronglyMeasurable).1 he₂w_lp
  have hu_sq_int := (memLp_two_iff_integrable_sq_norm he₂u_lp.aestronglyMeasurable).1 he₂u_lp
  have hpt : (fun ω ↦ ‖e₂w ω - e₂u ω‖ ^ 2) ≤ᵐ[μ]
      ((2 : ℝ) • fun ω ↦ ‖e₂w ω‖ ^ 2) + ((2 : ℝ) • fun ω ↦ ‖e₂u ω‖ ^ 2) := by
    filter_upwards with ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq1 : ‖e₂w ω - e₂u ω‖ ^ 2 ≤ (‖e₂w ω‖ + ‖e₂u ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    have hsq2 : (‖e₂w ω‖ + ‖e₂u ω‖) ^ 2 ≤ 2 * ‖e₂w ω‖ ^ 2 + 2 * ‖e₂u ω‖ ^ 2 := by
      linarith [sq_nonneg (‖e₂w ω‖ - ‖e₂u ω‖)]
    exact hsq1.trans hsq2
  have hmono := condExp_mono (m := m) hdiff_sq_int
    ((hw_sq_int.smul (2 : ℝ)).add (hu_sq_int.smul (2 : ℝ))) hpt
  have hadd := condExp_add (hw_sq_int.smul (2 : ℝ)) (hu_sq_int.smul (2 : ℝ)) m
  have hsw := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ‖e₂w ω‖ ^ 2) m
  have hsu := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ‖e₂u ω‖ ^ 2) m
  have hce_scale : μ[fun ω ↦ ‖α • (e₂w ω - e₂u ω)‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ α ^ 2 * μ[fun ω' ↦ ‖e₂w ω' - e₂u ω'‖ ^ 2 | m] ω := by
    have hsc : (fun ω ↦ ‖α • (e₂w ω - e₂u ω)‖ ^ 2) =
        (α ^ 2) • fun ω ↦ ‖e₂w ω - e₂u ω‖ ^ 2 := by
      ext ω
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsc]
    exact condExp_smul (μ := μ) (α ^ 2) (fun ω ↦ ‖e₂w ω - e₂u ω‖ ^ 2) m
  filter_upwards [hsplit1, hce_scale, hmono, hadd, hsw, hsu, he₁_var, he₂w_var, he₂u_var] with
    ω hω₁ hω₂ hωm hωa hωsw hωsu h₁ h₂ h₃
  rw [hω₁, hω₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hωa hωsw hωsu
  have hdiff_le : μ[fun ω' ↦ ‖e₂w ω' - e₂u ω'‖ ^ 2 | m] ω ≤
      2 * (σ₂ ^ 2 / (B : ℝ)) + 2 * (σ₂ ^ 2 / (B : ℝ)) := by
    calc μ[fun ω' ↦ ‖e₂w ω' - e₂u ω'‖ ^ 2 | m] ω
        ≤ μ[((2 : ℝ) • fun ω' ↦ ‖e₂w ω'‖ ^ 2) + ((2 : ℝ) • fun ω' ↦ ‖e₂u ω'‖ ^ 2) | m] ω := hωm
      _ = 2 * μ[fun ω' ↦ ‖e₂w ω'‖ ^ 2 | m] ω + 2 * μ[fun ω' ↦ ‖e₂u ω'‖ ^ 2 | m] ω := by
          rw [hωa, hωsw, hωsu]
      _ ≤ 2 * (σ₂ ^ 2 / (B : ℝ)) + 2 * (σ₂ ^ 2 / (B : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₂ zero_le_two)
            (mul_le_mul_of_nonneg_left h₃ zero_le_two)
  have htot := add_le_add h₁ (mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg α))
  refine htot.trans_eq ?_
  ring

end VarianceReduction

end Papers.arxiv_2406_19976
