/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita Dimpho Ramabulana, "On the Existence
   of an Extremal Function for the Delsarte Extremal Problem", arXiv:2407.04410,
   https://arxiv.org/abs/2407.04410v5. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04410.DelsarteClass
public import Papers.arxiv_2407_04410.SigmaCompactExistence
public import Papers.arxiv_2407_04410.SubgroupReduction

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Main Existence Theorem for the Delsarte Extremal Problem on General LCA Groups

This module formalizes Theorem 9 from Mita Dimpho Ramabulana, *On the
Existence of an Extremal Function for the Delsarte Extremal Problem* (`arXiv:2407.04410`,
lines 445–464), together with a concrete instantiation on $(\mathbb{R}, \mathrm{vol}, [-1, 1])$
demonstrating non-vacuity on an intended locally compact abelian group:

1. **Existence and compact-uniform approximation on general LCA groups (`exists_extremal`)**:
   for any locally compact abelian group $G$ with regular Haar measure $\mu$ and any closed
   neighborhood $\Omega \subseteq G$ of $0$ with $\mu(\Omega) < \infty$, there exists an extremal
   function $f \in \mathcal{G}_G(\Omega)$ satisfying
   $\int_G f \, \mathrm{d}\mu = \mathcal{D}_G(\Omega)$, and $f$ is the uniform limit on compact
   subsets of $G$ of a $\mathcal{D}_G(\Omega)$-extremal sequence $(f_n)_{n \in \mathbb{N}}$.
2. **Concrete non-vacuity witness on $(\mathbb{R}, \mathrm{vol}, [-1, 1])$
   (`exists_extremal_real_Icc`)**: instantiates `exists_extremal` on $\mathbb{R}$ with Lebesgue
   measure and $\Omega = [-1, 1]$, establishing $0 < \mathcal{D}_{\mathbb{R}}([-1, 1]) \le 2$
   and the existence of an extremal function and compact-uniformly convergent extremal sequence.

## Main declarations

* `Papers.arxiv_2407_04410.exists_extremal`.
* `Papers.arxiv_2407_04410.exists_extremal_real_Icc`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.04410`, lines 445–464):
* Theorem 9: `exists_extremal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04410

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Theorem 9: General LCA group existence and compact-uniform approximation -/

section GeneralCase

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- **Theorem 9 (`\label{generalcase}`, main theorem).** Let `G` be a locally compact abelian
group with regular Haar measure `μ`, and let `Ω : Set G` be a closed neighborhood of `0` with
finite Haar measure (`μ Ω < ∞`). Then there exists an extremal function `f : G → ℝ` for
`delsarteConstant μ Ω` (`IsExtremalFunction μ Ω f`), and `f` is approximated uniformly on every
compact subset of `G` by a `delsarteConstant μ Ω`-extremal sequence `(f_seq n)_{n ∈ ℕ}`. -/
theorem exists_extremal
    {Ω : Set G} (hΩ_closed : IsClosed Ω) (hΩ_nhds : Ω ∈ 𝓝 (0 : G)) (hΩ_top : μ Ω < ∞) :
    ∃ f : G → ℝ, IsExtremalFunction μ Ω f ∧
      ∃ f_seq : ℕ → G → ℝ, IsExtremalSequence μ Ω f_seq ∧
        ∀ K : Set G, IsCompact K → TendstoUniformlyOn f_seq f atTop K := by
  obtain ⟨H, hH_open, hH_sigma, hΩH, hD_eq⟩ :=
    exists_isOpen_isSigmaCompact_addSubgroup_delsarteConstant_eq (μ := μ) hΩ_top
  let μ_H : Measure H := μ.comap (Subtype.val : H → G)
  let Ω_H : Set H := Subtype.val ⁻¹' Ω
  have : μ_H.IsAddHaarMeasure := PaperLib.AddSubgroup.isAddHaarMeasure_comap μ hH_open
  have : μ_H.Regular := PaperLib.AddSubgroup.regular_comap μ hH_open
  have : SigmaCompactSpace H := hH_sigma
  have : LocallyCompactSpace H :=
    (H.isClosed_of_isOpen hH_open).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hΩ_H_closed : IsClosed Ω_H := hΩ_closed.preimage continuous_subtype_val
  have hΩ_H_nhds : Ω_H ∈ 𝓝 (0 : H) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hΩ_nhds)
  have hΩ_H_top : μ_H Ω_H < ∞ := by
    have hemb : MeasurableEmbedding (Subtype.val : H → G) :=
      hH_open.isOpenEmbedding_subtypeVal.measurableEmbedding
    dsimp only [μ_H]
    rw [hemb.comap_apply μ Ω_H]
    exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt hΩ_top
  obtain ⟨f_H, ⟨hf_H_mem, hf_H_int⟩, seq_H, ⟨hseq_H_mem, hseq_H_lim⟩, hseq_H_unif⟩ :=
    exists_extremal_of_sigmaCompact (μ := μ_H) hΩ_H_closed hΩ_H_nhds hΩ_H_top
  let f : G → ℝ := H.extendZero f_H
  let f_seq : ℕ → G → ℝ := fun n ↦ H.extendZero (seq_H n)
  have hf_mem : f ∈ delsarteClass μ Ω :=
    extendZero_mem_delsarteClass_preimage_of_isOpen hH_open hΩH hf_H_mem
  have hf_ext : IsExtremalFunction μ Ω f := by
    refine ⟨hf_mem, ?_⟩
    rw [PaperLib.AddSubgroup.integral_extendZero hH_open f_H, hf_H_int, ← hD_eq]
  have hf_seq_mem : ∀ n, f_seq n ∈ delsarteClass μ Ω := fun n ↦
    extendZero_mem_delsarteClass_preimage_of_isOpen hH_open hΩH (hseq_H_mem n)
  have hf_seq_lim : Tendsto (fun n ↦ ∫ g, f_seq n g ∂μ) atTop (𝓝 (delsarteConstant μ Ω)) := by
    have heq : (fun n ↦ ∫ g, f_seq n g ∂μ) = fun n ↦ ∫ h : H, seq_H n h ∂μ_H := funext fun n ↦
      PaperLib.AddSubgroup.integral_extendZero hH_open (seq_H n)
    rw [heq, hD_eq]
    exact hseq_H_lim
  refine ⟨f, hf_ext, f_seq, ⟨hf_seq_mem, hf_seq_lim⟩, fun K hK ↦ ?_⟩
  let K_H : Set H := Subtype.val ⁻¹' K
  have hK_H_cpt : IsCompact K_H :=
    (H.isClosed_of_isOpen hH_open).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hunif_H := hseq_H_unif K_H hK_H_cpt
  rw [Metric.tendstoUniformlyOn_iff] at hunif_H ⊢
  intro ε hε
  filter_upwards [hunif_H ε hε] with n hn x hxK
  by_cases hxH : x ∈ H
  · simpa [f_seq, f, hxH] using hn ⟨x, hxH⟩ hxK
  · simp [f_seq, f, hxH, hε]

end GeneralCase

/-! ### 2. Concrete non-vacuity witness on $(\mathbb{R}, \mathrm{vol}, [-1, 1])$ -/

section ConcreteWitness

/-- **Concrete non-vacuity check on $(\mathbb{R}, \mathrm{vol}, [-1, 1])$.** For the locally
compact abelian group `ℝ` with Lebesgue measure `volume` and the closed interval `[-1, 1]`,
`0 < delsarteConstant volume (Set.Icc (-1 : ℝ) 1) ≤ 2` and there exists an extremal function
approximated uniformly on compact subsets of `ℝ` by a `delsarteConstant`-extremal sequence. -/
theorem exists_extremal_real_Icc :
    0 < delsarteConstant (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ∧
    delsarteConstant (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ≤ 2 ∧
    ∃ f : ℝ → ℝ, IsExtremalFunction (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) f ∧
      ∃ f_seq : ℕ → ℝ → ℝ,
        IsExtremalSequence (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) f_seq ∧
        ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn f_seq f atTop K := by
  let Ω : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hΩ_closed : IsClosed Ω := isClosed_Icc
  have hΩ_nhds : Ω ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hΩ_top : (volume : Measure ℝ) Ω < ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have h0 : (0 : ℝ) ∈ interior Ω := mem_interior_iff_mem_nhds.mpr hΩ_nhds
  refine ⟨delsarteConstant_pos_of_zero_mem_interior hΩ_closed.measurableSet hΩ_top h0, ?_,
    exists_extremal hΩ_closed hΩ_nhds hΩ_top⟩
  refine (delsarteConstant_le_measureReal hΩ_closed.measurableSet hΩ_top).trans ?_
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end ConcreteWitness

end Papers.arxiv_2407_04410
