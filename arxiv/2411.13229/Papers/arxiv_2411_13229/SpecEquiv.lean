module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hladký, Daniel Iľkovič, Jared León,
   Xichao Shu, "On Cospectral Graphons", arXiv:2411.13229v1, https://arxiv.org/abs/2411.13229v1,
   DOI: https://doi.org/10.37236/13768. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13229.Defs
public import PaperLib.Combinatorics.DenseGraphLimits.Spectrum.Cospectral

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Equivalent Characterizations of Cospectral Graphons

This module formalizes Section 3 (`\label{thm:spec_equiv}` and its proof) of
*On cospectral graphons* (`arXiv:2411.13229`, 2026-01-09, EJC DOI `10.37236/13768`), together with
the repaired full characterization and the explicit counterexample showing that spectral
multiplicity equality does not imply full-space unitary conjugacy without kernel isometry.

## Main declarations

- `Papers.«arxiv-2411.13229».thm_spec_equiv_three_way`: unconditional equivalence on
  $(I, \mathrm{volume})$ between cycle density equality for $k > 3$, cycle density equality on
  infinitely many odd and even $k$, equality of `specMult`, `AreCospectral U W`, and
  orthogonal-complement unitary intertwining
  $(\ker T_W)^\perp \simeq_{\mathrm{li}} (\ker T_U)^\perp$.
- `Papers.«arxiv-2411.13229».thm_spec_equiv_unconditional_four_to_three`: unconditional
  implication from full-space unitary intertwining (`IsUnitary T`) to
  `U.toSymmKernel.specMult = W.toSymmKernel.specMult`.
- `Papers.«arxiv-2411.13229».thm_spec_equiv_repaired`,
  `Papers.«arxiv-2411.13229».thm_spec_equiv_repaired_linearIsometryEquiv`: repaired four-way
  characterization under the explicit kernel-isometry hypothesis
  `Nonempty (ker T_W ≃ₗᵢ[ℝ] ker T_U)`, in both `IsUnitary` and `≃ₗᵢ[ℝ]` forms.
- `Papers.«arxiv-2411.13229».counterexampleW`, `Papers.«arxiv-2411.13229».counterexampleW_apply`,
  `Papers.«arxiv-2411.13229».counterexampleU`, `Papers.«arxiv-2411.13229».counterexampleU_apply`:
  the explicit $[0, 1]^2$ kernels $W(x, y) = \frac{1}{2}\min(x, y)$ and
  $U(x, y) = \mathbf{1}_{[0, 1/2]^2}(x, y)\min(2x, 2y)$.
- `Papers.«arxiv-2411.13229».counterexampleU_specMult_eq`,
  `Papers.«arxiv-2411.13229».counterexample_areCospectral`,
  `Papers.«arxiv-2411.13229».ker_integralCLM_counterexampleW_eq_bot`,
  `Papers.«arxiv-2411.13229».ker_integralCLM_counterexampleU_ne_bot`,
  `Papers.«arxiv-2411.13229».thm_spec_equiv_iii_not_implies_iv`: verification that
  `(counterexampleU, counterexampleW)` satisfy conditions (i), (ii), and (iii) while having
  non-isometric kernels ($\ker T_W = \bot$ vs. $\ker T_U \neq \bot$) and therefore admitting no
  full-space unitary operator intertwining $T_W$ and $T_U$.

## Source correspondence

- `main.tex` (`arXiv:2411.13229`, 2026-01-09):
  - Section 3, Definition (`\label{sec:Preliminaries}` / Section 3 cospectrality) and
    Theorem `\label{thm:spec_equiv}`, items `\label{stm:1}`--`\label{stm:4}`:
    `thm_spec_equiv_three_way`, `thm_spec_equiv_unconditional_four_to_three`,
    `thm_spec_equiv_repaired`, `thm_spec_equiv_repaired_linearIsometryEquiv`.

## Formalization notes

In `main.tex`, Theorem `\label{thm:spec_equiv}` states that
`(iii)` $Spec(U) = Spec(W)$ is equivalent to `(iv)` existence of a unitary operator
$T : L^2([0, 1]) \to L^2([0, 1])$ satisfying $T \circ T_W = T_U \circ T$. Because $Spec(W)$
counts nonzero eigenvalues with finite multiplicity and ignores $\dim \ker T_W$, the proof of
`(iii) → (iv)` only constructs a unitary intertwining $(\ker T_W)^\perp \simeq_{\mathrm{li}}
(\ker T_U)^\perp$; extending it to $L^2([0, 1])$ requires the additional condition
`Nonempty (ker T_W ≃ₗᵢ[ℝ] ker T_U)`. The explicit pair `counterexampleW` and `counterexampleU` on
$[0, 1]^2$ satisfies `(i)`, `(ii)`, and `(iii)` while failing `(iv)` because $\ker T_W = \{0\}$
and $\ker T_U \neq \{0\}$.
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti.DenseGraphLimits DenseGraphLimits

open scoped ENNReal InnerProductSpace unitInterval

namespace Papers.arxiv_2411_13229

/-! ### Unconditional equivalences and repaired Theorem 3.1 -/

section SpecEquivTheorems

/-- Unconditional characterization of graphon cospectrality on $(I, \mathrm{volume})$:
equivalence between cycle densities for $k > 3$, cycle densities for infinitely many odd and even
$k$, equal nonzero spectral multiplicities `specMult`, `AreCospectral U W`, and unitary
intertwining on $(\ker T_W)^\perp \simeq_{\mathrm{li}} (\ker T_U)^\perp$. -/
theorem thm_spec_equiv_three_way (U W : Graphon I (volume : Measure I)) :
    List.TFAE
      [∀ k : ℕ, 3 < k →
          homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W,
        {k : ℕ | Odd k ∧
            homDensity (SimpleGraph.cycleGraph k) U =
              homDensity (SimpleGraph.cycleGraph k) W}.Infinite ∧
          {k : ℕ | Even k ∧
              homDensity (SimpleGraph.cycleGraph k) U =
                homDensity (SimpleGraph.cycleGraph k) W}.Infinite,
        U.toSymmKernel.specMult = W.toSymmKernel.specMult,
        AreCospectral U W,
        ∃ T : (LinearMap.ker (W.toSymmKernel.integralCLM :
              Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)))ᗮ ≃ₗᵢ[ℝ]
            (LinearMap.ker (U.toSymmKernel.integralCLM :
              Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)))ᗮ,
          ∀ v, (T ⟨W.toSymmKernel.integralCLM v.1,
              W.toSymmKernel.integralCLM_mem_ker_orthogonal v.1⟩ : Lp ℝ 2 (volume : Measure I)) =
            U.toSymmKernel.integralCLM (T v : Lp ℝ 2 (volume : Measure I))] := by
  have hc := cospectral_tfae U W
  tfae_have 1 ↔ 4 := (areCospectral_iff_forall_gt_three U W).symm
  tfae_have 2 ↔ 4 := hc.out 3 2
  tfae_have 3 ↔ 4 := (areCospectral_iff_specMult_eq U W).symm
  tfae_have 4 ↔ 5 := hc.out 2 5
  tfae_finish

/-- Unconditional implication `(iv) → (iii)`: if a unitary bounded linear operator
`T : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume` intertwines $T_W$ and $T_U$, then `U` and `W` have
identical nonzero spectral multiplicities `specMult`. -/
theorem thm_spec_equiv_unconditional_four_to_three (U W : Graphon I (volume : Measure I))
    (h : ∃ T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I),
      IsUnitary T ∧
        T ∘L W.toSymmKernel.integralCLM = U.toSymmKernel.integralCLM ∘L T) :
    U.toSymmKernel.specMult = W.toSymmKernel.specMult := by
  obtain ⟨T, hT, hconj⟩ := h
  obtain ⟨hsurj, hiso⟩ := (isUnitary_iff T).1 hT
  exact SymmKernel.specMult_eq_of_surjective_isometry_conj
    U.toSymmKernel W.toSymmKernel T hsurj hiso hconj

/-- Helper equivalence between `IsUnitary` operator intertwining and `≃ₗᵢ[ℝ]` intertwining. -/
private theorem exists_isUnitary_conj_iff_exists_lie_conj
    (U W : Graphon I (volume : Measure I)) :
    (∃ T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I),
        IsUnitary T ∧
          T ∘L W.toSymmKernel.integralCLM = U.toSymmKernel.integralCLM ∘L T) ↔
      ∃ T : Lp ℝ 2 (volume : Measure I) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure I),
        (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)) ∘L
            W.toSymmKernel.integralCLM =
          U.toSymmKernel.integralCLM ∘L
            (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)) := by
  constructor
  · rintro ⟨T, hT, hconj⟩
    obtain ⟨E, rfl⟩ := (isUnitary_iff_exists_linearIsometryEquiv T).1 hT
    exact ⟨E, hconj⟩
  · rintro ⟨E, hconj⟩
    exact ⟨(E : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)),
      isUnitary_of_linearIsometryEquiv E, hconj⟩

/-- Repaired full Theorem 3.1 (`IsUnitary` formulation): when $\ker T_W$ and $\ker T_U$ are
linearly isometric, statements `(i)`--`(iv)` are all equivalent for graphons `U, W` on
$(I, \mathrm{volume})$. -/
theorem thm_spec_equiv_repaired (U W : Graphon I (volume : Measure I))
    (hker : Nonempty
      (LinearMap.ker (W.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)) ≃ₗᵢ[ℝ]
        LinearMap.ker (U.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)))) :
    List.TFAE
      [∀ k : ℕ, 3 < k →
          homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W,
        {k : ℕ | Odd k ∧
            homDensity (SimpleGraph.cycleGraph k) U =
              homDensity (SimpleGraph.cycleGraph k) W}.Infinite ∧
          {k : ℕ | Even k ∧
              homDensity (SimpleGraph.cycleGraph k) U =
                homDensity (SimpleGraph.cycleGraph k) W}.Infinite,
        U.toSymmKernel.specMult = W.toSymmKernel.specMult,
        ∃ T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I),
          IsUnitary T ∧
            T ∘L W.toSymmKernel.integralCLM = U.toSymmKernel.integralCLM ∘L T] := by
  have h3 := thm_spec_equiv_three_way U W
  tfae_have 1 ↔ 3 := h3.out 1 3
  tfae_have 2 ↔ 3 := h3.out 2 3
  tfae_have 3 ↔ 4 := by
    rw [← areCospectral_iff_specMult_eq U W, cospectral_iff_unitary_conj_of_ker_iso hker,
      ← exists_isUnitary_conj_iff_exists_lie_conj U W]
  tfae_finish

/-- Repaired full Theorem 3.1 (`≃ₗᵢ[ℝ]` formulation): when $\ker T_W$ and $\ker T_U$ are linearly
isometric, statements `(i)`--`(iii)` and full-space `LinearIsometryEquiv` intertwining are all
equivalent. -/
theorem thm_spec_equiv_repaired_linearIsometryEquiv (U W : Graphon I (volume : Measure I))
    (hker : Nonempty
      (LinearMap.ker (W.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)) ≃ₗᵢ[ℝ]
        LinearMap.ker (U.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)))) :
    List.TFAE
      [∀ k : ℕ, 3 < k →
          homDensity (SimpleGraph.cycleGraph k) U = homDensity (SimpleGraph.cycleGraph k) W,
        {k : ℕ | Odd k ∧
            homDensity (SimpleGraph.cycleGraph k) U =
              homDensity (SimpleGraph.cycleGraph k) W}.Infinite ∧
          {k : ℕ | Even k ∧
              homDensity (SimpleGraph.cycleGraph k) U =
                homDensity (SimpleGraph.cycleGraph k) W}.Infinite,
        U.toSymmKernel.specMult = W.toSymmKernel.specMult,
        ∃ T : Lp ℝ 2 (volume : Measure I) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure I),
          (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)) ∘L
              W.toSymmKernel.integralCLM =
            U.toSymmKernel.integralCLM ∘L
              (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I))] := by
  have hr := thm_spec_equiv_repaired U W hker
  tfae_have 1 ↔ 3 := hr.out 1 3
  tfae_have 2 ↔ 3 := hr.out 2 3
  tfae_have 3 ↔ 4 := by
    rw [← exists_isUnitary_conj_iff_exists_lie_conj U W]
    exact hr.out 3 4
  tfae_finish

end SpecEquivTheorems

/-! ### Explicit `[0, 1]^2` Erratum 1 counterexample -/

section CounterexampleDefs

/-- First counterexample graphon $W(x, y) = \frac{1}{2}\min(x, y)$ on
$([0, 1]^2, \mathrm{volume})$. -/
def counterexampleW : Graphon I (volume : Measure I) where
  toFun x y := (1 / 2 : ℝ) * min (x : ℝ) (y : ℝ)
  symm' x y := by rw [min_comm]
  meas' := measurable_const.mul
    ((measurable_subtype_coe.comp measurable_fst).min
      (measurable_subtype_coe.comp measurable_snd))
  bdd' := ⟨1, fun x y ↦ by
    have h0 : 0 ≤ (1 / 2 : ℝ) * min (x : ℝ) (y : ℝ) :=
      mul_nonneg (by norm_num) (le_min x.2.1 y.2.1)
    have h1 : (1 / 2 : ℝ) * min (x : ℝ) (y : ℝ) ≤ 1 := by
      have hm : min (x : ℝ) (y : ℝ) ≤ 1 := (min_le_left _ _).trans x.2.2
      linarith
    rw [abs_of_nonneg h0]
    exact h1⟩
  mem01' x y :=
    ⟨mul_nonneg (by norm_num) (le_min x.2.1 y.2.1),
      by have hm : min (x : ℝ) (y : ℝ) ≤ 1 := (min_le_left _ _).trans x.2.2; linarith⟩

/-- Pointwise evaluation of `counterexampleW`. -/
@[simp]
theorem counterexampleW_apply (x y : I) :
    counterexampleW x y = (1 / 2 : ℝ) * min (x : ℝ) (y : ℝ) := by
  rw [counterexampleW]
  rfl

/-- Second counterexample graphon
$U(x, y) = \mathbf{1}_{[0, 1/2]^2}(x, y)\,\min(2x, 2y)$ on $([0, 1]^2, \mathrm{volume})$. -/
def counterexampleU : Graphon I (volume : Measure I) where
  toFun x y :=
    if (x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2 then min (2 * (x : ℝ)) (2 * (y : ℝ)) else 0
  symm' x y := by simp only [and_comm, min_comm]
  meas' := by
    have hs : MeasurableSet {p : I × I | (p.1 : ℝ) ≤ 1 / 2 ∧ (p.2 : ℝ) ≤ 1 / 2} :=
      (measurable_subtype_coe.comp measurable_fst measurableSet_Iic).inter
        (measurable_subtype_coe.comp measurable_snd measurableSet_Iic)
    exact Measurable.ite hs
      ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).min
        (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)))
      measurable_const
  bdd' := ⟨1, fun x y ↦ by
    split_ifs with h
    · have h0 : 0 ≤ min (2 * (x : ℝ)) (2 * (y : ℝ)) :=
        le_min (mul_nonneg (by norm_num) x.2.1) (mul_nonneg (by norm_num) y.2.1)
      have h1 : min (2 * (x : ℝ)) (2 * (y : ℝ)) ≤ 1 :=
        (min_le_left _ _).trans (by linarith [h.1])
      rw [abs_of_nonneg h0]
      exact h1
    · norm_num⟩
  mem01' x y := by
    split_ifs with h
    · exact ⟨le_min (mul_nonneg (by norm_num) x.2.1) (mul_nonneg (by norm_num) y.2.1),
        (min_le_left _ _).trans (by linarith [h.1])⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- Pointwise evaluation of `counterexampleU`. -/
@[simp]
theorem counterexampleU_apply (x y : I) :
    counterexampleU x y =
      if (x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2 then min (2 * (x : ℝ)) (2 * (y : ℝ)) else 0 := by
  rw [counterexampleU]
  rfl

end CounterexampleDefs

section ScalingIsometry

private def halfInterval : Set I := {x : I | (x : ℝ) ≤ 1 / 2}

private lemma measurableSet_halfInterval : MeasurableSet halfInterval :=
  measurable_subtype_coe measurableSet_Iic

private def doubleMap (x : I) : I := Set.projIcc 0 1 zero_le_one (2 * (x : ℝ))

private def halfMap (y : I) : I := ⟨(y : ℝ) / 2, by linarith [y.2.1], by linarith [y.2.2]⟩

private lemma measurable_doubleMap : Measurable doubleMap :=
  continuous_projIcc.measurable.comp (measurable_const.mul measurable_subtype_coe)

private lemma measurable_halfMap : Measurable halfMap :=
  (measurable_subtype_coe.div_const 2).subtype_mk

private lemma coe_doubleMap_of_mem {x : I} (hx : x ∈ halfInterval) :
    (doubleMap x : ℝ) = 2 * (x : ℝ) := by
  have hx' : (x : ℝ) ≤ 1 / 2 := hx
  have hmem : 2 * (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [x.2.1], by linarith [hx']⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma halfMap_doubleMap_of_mem {x : I} (hx : x ∈ halfInterval) :
    halfMap (doubleMap x) = x := by
  ext
  change (doubleMap x : ℝ) / 2 = (x : ℝ)
  rw [coe_doubleMap_of_mem hx]
  ring

private lemma map_restrict_doubleMap :
    ((volume : Measure I).restrict halfInterval).map doubleMap =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I) := by
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply measurable_doubleMap hB,
    Measure.restrict_apply (measurable_doubleMap hB), unitInterval.volume_apply]
  have himg : Subtype.val '' (doubleMap ⁻¹' B ∩ halfInterval) =
      (fun t : ℝ ↦ 2 * t) ⁻¹' (Subtype.val '' B) := by
    ext t
    constructor
    · rintro ⟨x, ⟨hxB, hxH⟩, rfl⟩
      refine ⟨doubleMap x, hxB, ?_⟩
      exact coe_doubleMap_of_mem hxH
    · rintro ⟨y, hyB, hy_eq⟩
      have ht0 : 0 ≤ t := by linarith [y.2.1]
      have ht1 : t ≤ 1 := by linarith [y.2.2]
      have hxH : (⟨t, ht0, ht1⟩ : I) ∈ halfInterval := by
        change t ≤ 1 / 2
        linarith [y.2.2]
      have hdx : doubleMap ⟨t, ht0, ht1⟩ = y := by
        ext
        rw [coe_doubleMap_of_mem hxH]
        exact hy_eq.symm
      refine ⟨⟨t, ht0, ht1⟩, ⟨?_, hxH⟩, rfl⟩
      simpa [Set.mem_preimage, hdx] using hyB
  rw [himg, Real.volume_preimage_mul_left two_ne_zero, ← unitInterval.volume_apply]
  have hhalf : ENNReal.ofReal |(2 : ℝ)⁻¹| = (2 : ℝ≥0∞)⁻¹ := by
    rw [abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_ofNat]
  rw [hhalf, smul_apply, smul_eq_mul]

private lemma quasiMeasurePreserving_doubleMap :
    QuasiMeasurePreserving doubleMap ((volume : Measure I).restrict halfInterval)
      (volume : Measure I) :=
  ⟨measurable_doubleMap.aemeasurable, by
    rw [map_restrict_doubleMap]
    exact Measure.smul_absolutelyContinuous⟩

private lemma memLp_doubleMap (f : Lp ℝ 2 (volume : Measure I)) :
    MemLp (fun x ↦ f (doubleMap x)) 2 ((volume : Measure I).restrict halfInterval) := by
  have hf_map : MemLp f 2 (((volume : Measure I).restrict halfInterval).map doubleMap) := by
    rw [map_restrict_doubleMap]
    exact (Lp.memLp f).smul_measure (by simp)
  have hf_aesm : AEStronglyMeasurable f
      (((volume : Measure I).restrict halfInterval).map doubleMap) := by
    rw [map_restrict_doubleMap]
    exact (Lp.aestronglyMeasurable f).smul_measure _
  exact (memLp_map_measure_iff hf_aesm measurable_doubleMap.aemeasurable).1 hf_map

private lemma memLp_halfScaleFun (f : Lp ℝ 2 (volume : Measure I)) :
    MemLp (halfInterval.indicator (fun x ↦ √2 * f (doubleMap x))) 2 (volume : Measure I) :=
  (memLp_indicator_iff_restrict measurableSet_halfInterval.nullMeasurableSet).2
    ((memLp_doubleMap f).const_smul √2)

private def halfScaleFun (f : Lp ℝ 2 (volume : Measure I)) : Lp ℝ 2 (volume : Measure I) :=
  (memLp_halfScaleFun f).toLp (halfInterval.indicator (fun x ↦ √2 * f (doubleMap x)))

private lemma coeFn_halfScaleFun (f : Lp ℝ 2 (volume : Measure I)) :
    (halfScaleFun f : I → ℝ) =ᵐ[volume]
      halfInterval.indicator (fun x ↦ √2 * f (doubleMap x)) :=
  MemLp.coeFn_toLp (memLp_halfScaleFun f)

private lemma norm_halfScaleFun (f : Lp ℝ 2 (volume : Measure I)) : ‖halfScaleFun f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  have hleft :
      (∫ x : I, ⟪(halfScaleFun f) x, (halfScaleFun f) x⟫_ℝ ∂volume) =
        ∫ x : I, halfInterval.indicator (fun x ↦ 2 * (f (doubleMap x)) ^ 2) x ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_halfScaleFun f] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    by_cases hmem : x ∈ halfInterval
    · simp only [Set.indicator_of_mem hmem, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [Set.indicator_of_notMem hmem]
  have hf_sq_aesm : AEStronglyMeasurable (fun y : I ↦ (f y) ^ 2)
      (((volume : Measure I).restrict halfInterval).map doubleMap) := by
    rw [map_restrict_doubleMap]
    exact ((Lp.aestronglyMeasurable f).pow 2).smul_measure _
  have hright : (∫ y : I, (f y) ^ 2 ∂volume) = ∫ y : I, ⟪f y, f y⟫_ℝ ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  calc (∫ x : I, ⟪(halfScaleFun f) x, (halfScaleFun f) x⟫_ℝ ∂volume)
      = ∫ x : I, halfInterval.indicator (fun x ↦ 2 * (f (doubleMap x)) ^ 2) x ∂volume := hleft
    _ = ∫ x in halfInterval, 2 * (f (doubleMap x)) ^ 2 ∂volume :=
        integral_indicator measurableSet_halfInterval
    _ = 2 * ∫ x, (f (doubleMap x)) ^ 2
          ∂((volume : Measure I).restrict halfInterval) := integral_const_mul _ _
    _ = 2 * ∫ y : I, (f y) ^ 2
          ∂(((volume : Measure I).restrict halfInterval).map doubleMap) := by
        rw [integral_map measurable_doubleMap.aemeasurable hf_sq_aesm]
    _ = 2 * ((2 : ℝ≥0∞)⁻¹.toReal * ∫ y : I, (f y) ^ 2 ∂volume) := by
        rw [map_restrict_doubleMap, integral_smul_measure, smul_eq_mul]
    _ = ∫ y : I, ⟪f y, f y⟫_ℝ ∂volume := by
        have hinv : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by simp [one_div]
        rw [hinv, ← mul_assoc, hright]
        norm_num

private def halfScaleIsometry :
    Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure I) where
  toFun := halfScaleFun
  map_add' f g := by
    refine Lp.ext ?_
    have hcomp := (ae_restrict_iff' measurableSet_halfInterval).1
      (quasiMeasurePreserving_doubleMap.ae_eq_comp (Lp.coeFn_add f g))
    filter_upwards [coeFn_halfScaleFun (f + g), coeFn_halfScaleFun f, coeFn_halfScaleFun g,
      Lp.coeFn_add (halfScaleFun f) (halfScaleFun g), hcomp] with x hfg hf hg hadd hc
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ halfInterval
    · dsimp only [Function.comp_def, Pi.add_apply] at hc
      simp only [Set.indicator_of_mem hx, hc hx]
      ring
    · simp [Set.indicator_of_notMem hx]
  map_smul' c f := by
    refine Lp.ext ?_
    have hcomp := (ae_restrict_iff' measurableSet_halfInterval).1
      (quasiMeasurePreserving_doubleMap.ae_eq_comp (Lp.coeFn_smul c f))
    filter_upwards [coeFn_halfScaleFun (c • f), coeFn_halfScaleFun f,
      Lp.coeFn_smul c (halfScaleFun f), hcomp] with x hcf hf hsm hc
    simp only [RingHom.id_apply]
    rw [hcf, hsm, Pi.smul_apply, hf]
    by_cases hx : x ∈ halfInterval
    · dsimp only [Function.comp_def, Pi.smul_apply, smul_eq_mul] at hc
      simp only [Set.indicator_of_mem hx, hc hx, smul_eq_mul]
      ring
    · simp [Set.indicator_of_notMem hx]
  norm_map' := norm_halfScaleFun

@[simp]
private lemma halfScaleIsometry_apply (f : Lp ℝ 2 (volume : Measure I)) :
    halfScaleIsometry f = halfScaleFun f :=
  rfl

private lemma halfScaleIsometry_conj (f : Lp ℝ 2 (volume : Measure I)) :
    counterexampleU.toSymmKernel.integralCLM (halfScaleIsometry f) =
      halfScaleIsometry (counterexampleW.toSymmKernel.integralCLM f) := by
  refine Lp.ext ?_
  have hTW_comp := (ae_restrict_iff' measurableSet_halfInterval).1
    (quasiMeasurePreserving_doubleMap.ae_eq_comp
      (counterexampleW.toSymmKernel.coeFn_integralCLM f))
  filter_upwards [counterexampleU.toSymmKernel.coeFn_integralCLM (halfScaleIsometry f),
    coeFn_halfScaleFun (counterexampleW.toSymmKernel.integralCLM f), hTW_comp]
    with x hxU hxJ hxTW
  rw [hxU]
  conv_rhs => rw [halfScaleIsometry_apply, hxJ]
  by_cases hx : x ∈ halfInterval
  · dsimp only [Function.comp_def] at hxTW
    rw [Set.indicator_of_mem hx, hxTW hx]
    have hx_le : (x : ℝ) ≤ 1 / 2 := hx
    have hintegrand :
        (fun y : I ↦ counterexampleU.toSymmKernel x y * (halfScaleIsometry f) y) =ᵐ[volume]
          halfInterval.indicator (fun y ↦
            (2 * √2) * (counterexampleW (doubleMap x) (doubleMap y) * f (doubleMap y))) := by
      filter_upwards [coeFn_halfScaleFun f] with y hy
      rw [halfScaleIsometry_apply, hy]
      by_cases hy_mem : y ∈ halfInterval
      · have hy_le : (y : ℝ) ≤ 1 / 2 := hy_mem
        simp only [Set.indicator_of_mem hy_mem, Graphon.coe_toSymmKernel, counterexampleU_apply,
          counterexampleW_apply, coe_doubleMap_of_mem hx, coe_doubleMap_of_mem hy_mem,
          ite_eq_left (And.intro hx_le hy_le)]
        ring
      · rw [Set.indicator_of_notMem hy_mem, mul_zero, Set.indicator_of_notMem hy_mem]
    have hmap_aesm : AEStronglyMeasurable (fun w : I ↦ counterexampleW (doubleMap x) w * f w)
        (((volume : Measure I).restrict halfInterval).map doubleMap) := by
      rw [map_restrict_doubleMap]
      have hmeas : Measurable (fun w : I ↦ counterexampleW (doubleMap x) w) :=
        counterexampleW.measurable.comp (measurable_const.prodMk measurable_id)
      exact (hmeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).smul_measure _
    calc ∫ y : I, counterexampleU.toSymmKernel x y * (halfScaleIsometry f) y ∂volume
        = ∫ y : I, halfInterval.indicator (fun y ↦
            (2 * √2) * (counterexampleW (doubleMap x) (doubleMap y) * f (doubleMap y))) y
            ∂volume := integral_congr_ae hintegrand
      _ = ∫ y in halfInterval,
            (2 * √2) * (counterexampleW (doubleMap x) (doubleMap y) * f (doubleMap y)) ∂volume :=
          integral_indicator measurableSet_halfInterval
      _ = (2 * √2) * ∫ y, counterexampleW (doubleMap x) (doubleMap y) * f (doubleMap y)
            ∂((volume : Measure I).restrict halfInterval) := integral_const_mul _ _
      _ = (2 * √2) * ∫ w : I, counterexampleW (doubleMap x) w * f w
            ∂(((volume : Measure I).restrict halfInterval).map doubleMap) := by
          rw [integral_map measurable_doubleMap.aemeasurable hmap_aesm]
      _ = (2 * √2) * ((2 : ℝ≥0∞)⁻¹.toReal *
            ∫ w : I, counterexampleW (doubleMap x) w * f w ∂volume) := by
          rw [map_restrict_doubleMap, integral_smul_measure, smul_eq_mul]
      _ = √2 * ∫ w : I, counterexampleW (doubleMap x) w * f w ∂volume := by
          have hinv : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by simp [one_div]
          rw [hinv]
          ring
  · rw [Set.indicator_of_notMem hx]
    have hx_not : ¬ ((x : ℝ) ≤ 1 / 2) := hx
    have hzero : ∀ y : I, counterexampleU.toSymmKernel x y * (halfScaleIsometry f) y = 0 := by
      intro y
      have hnot : ¬ ((x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2) := fun h ↦ hx_not h.1
      rw [Graphon.coe_toSymmKernel, counterexampleU_apply, ite_eq_right (fun h ↦ (hnot h).elim),
        zero_mul]
    simp_rw [hzero, integral_zero]

private lemma range_counterexampleU_subset_halfScaleIsometry :
    Set.range (counterexampleU.toSymmKernel.integralCLM :
        Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)) ⊆
      Set.range halfScaleIsometry := by
  rintro _ ⟨g, rfl⟩
  let g_mk : I → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hg_ae : (g : I → ℝ) =ᵐ[volume] g_mk := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg_int : Integrable g_mk (volume : Measure I) :=
    ((Lp.memLp g).ae_eq hg_ae).integrable one_le_two
  let f₀ : I → ℝ := fun z ↦ (√2)⁻¹ * ∫ y : I, counterexampleU (halfMap z) y * g_mk y ∂volume
  have hprod_sm : StronglyMeasurable
      (fun p : I × I ↦ counterexampleU (halfMap p.1) p.2 * g_mk p.2) :=
    ((counterexampleU.measurable.comp
        (measurable_halfMap.prodMap measurable_id)).stronglyMeasurable).mul
      ((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.comp_measurable measurable_snd)
  have hf₀_sm : StronglyMeasurable f₀ :=
    hprod_sm.integral_prod_right'.const_smul (√2)⁻¹
  have hf₀_bdd : ∀ z : I, ‖f₀ z‖ ≤ (√2)⁻¹ * ∫ y : I, ‖g_mk y‖ ∂volume := fun z ↦ by
    have hnorm_le : ∀ y : I, ‖counterexampleU (halfMap z) y * g_mk y‖ ≤ ‖g_mk y‖ := fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (counterexampleU.nonneg (halfMap z) y)]
      exact mul_le_of_le_one_left (norm_nonneg _) (counterexampleU.le_one (halfMap z) y)
    have hmeas_z : AEStronglyMeasurable (fun y : I ↦ counterexampleU (halfMap z) y * g_mk y)
        (volume : Measure I) :=
      (counterexampleU.measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable
    have hint_z : Integrable (fun y : I ↦ counterexampleU (halfMap z) y * g_mk y)
        (volume : Measure I) :=
      hg_int.norm.mono' hmeas_z (ae_of_all _ hnorm_le)
    rw [show f₀ z = (√2)⁻¹ * ∫ y : I, counterexampleU (halfMap z) y * g_mk y ∂volume from rfl,
      norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans (integral_mono hint_z.norm hg_int.norm hnorm_le))
      (by positivity)
  have hf₀_mem : MemLp f₀ 2 (volume : Measure I) :=
    MemLp.of_bound hf₀_sm.aestronglyMeasurable _ (ae_of_all _ hf₀_bdd)
  let f : Lp ℝ 2 (volume : Measure I) := hf₀_mem.toLp f₀
  refine ⟨f, Lp.ext ?_⟩
  have hf_comp := (ae_restrict_iff' measurableSet_halfInterval).1
    (quasiMeasurePreserving_doubleMap.ae_eq_comp hf₀_mem.coeFn_toLp)
  filter_upwards [coeFn_halfScaleFun f, counterexampleU.toSymmKernel.coeFn_integralCLM g,
    hf_comp] with x hxJ hxU hfx
  rw [halfScaleIsometry_apply, hxJ, hxU]
  by_cases hx : x ∈ halfInterval
  · dsimp only [Function.comp_def] at hfx
    rw [Set.indicator_of_mem hx, hfx hx]
    have hsqrt2 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hint_eq :
        ∫ y : I, counterexampleU.toSymmKernel x y * g y ∂volume =
          ∫ y : I, counterexampleU x y * g_mk y ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with y hy
      rw [Graphon.coe_toSymmKernel, hy]
    rw [hint_eq]
    change √2 * ((√2)⁻¹ * ∫ y : I, counterexampleU (halfMap (doubleMap x)) y * g_mk y ∂volume) =
      ∫ y : I, counterexampleU x y * g_mk y ∂volume
    rw [halfMap_doubleMap_of_mem hx, ← mul_assoc, mul_inv_cancel₀ hsqrt2, one_mul]
  · rw [Set.indicator_of_notMem hx]
    have hx_not : ¬ ((x : ℝ) ≤ 1 / 2) := hx
    have hzero : ∀ y : I, counterexampleU.toSymmKernel x y * g y = 0 := fun y ↦ by
      have hnot : ¬ ((x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2) := fun h ↦ hx_not h.1
      rw [Graphon.coe_toSymmKernel, counterexampleU_apply, ite_eq_right (fun h ↦ (hnot h).elim),
        zero_mul]
    simp_rw [hzero, integral_zero]

end ScalingIsometry

section CounterexampleTheorems

/-- The Erratum 1 graphons `counterexampleU` and `counterexampleW` have identical nonzero spectral
multiplicity functions `specMult`, proved via the isometric scaling embedding
`halfScaleIsometry`. -/
theorem counterexampleU_specMult_eq :
    counterexampleU.toSymmKernel.specMult = counterexampleW.toSymmKernel.specMult := by
  funext lam
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · rw [counterexampleU.toSymmKernel.specMult_of_ne_zero hlam,
      counterexampleW.toSymmKernel.specMult_of_ne_zero hlam]
    exact (ContinuousLinearMap.finrank_eigenspace_eq_of_isometry_conj
      halfScaleIsometry halfScaleIsometry_conj
      range_counterexampleU_subset_halfScaleIsometry hlam).symm

/-- `counterexampleU` and `counterexampleW` are cospectral (`AreCospectral`). -/
theorem counterexample_areCospectral : AreCospectral counterexampleU counterexampleW :=
  (areCospectral_iff_specMult_eq counterexampleU counterexampleW).2 counterexampleU_specMult_eq

private lemma eq_zero_of_continuous_nonneg_integral_eq_zero {g : I → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t : I, 0 ≤ g t)
    (hg_int : ∫ t : I, g t ∂(volume : Measure I) = 0) :
    ∀ t : I, g t = 0 := by
  have hg_intbl : Integrable g (volume : Measure I) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_intbl).1 hg_int
  intro t₀
  by_contra ht₀
  have hopen : IsOpen {t : I | g t ≠ 0} := hg_cont.isOpen_preimage _ isOpen_ne
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.1 hopen t₀ ht₀
  let aR : ℝ := max 0 ((t₀ : ℝ) - ε / 2)
  let bR : ℝ := min 1 ((t₀ : ℝ) + ε / 2)
  have ha_mem : aR ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith [t₀.2.2])⟩
  have hb_mem : bR ∈ I := ⟨le_min zero_le_one (by linarith [t₀.2.1]), min_le_left _ _⟩
  let a : I := ⟨aR, ha_mem⟩
  let b : I := ⟨bR, hb_mem⟩
  have hab : a < b := by
    change aR < bR
    dsimp only [aR, bR]
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨zero_lt_one, by linarith [t₀.2.2, hε_pos]⟩,
      ⟨by linarith [t₀.2.1, hε_pos], by linarith [hε_pos]⟩⟩
  have hsub : Set.Ioo a b ⊆ {t : I | g t ≠ 0} := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hax : aR < (x : ℝ) := hx.1
    have hxb : (x : ℝ) < bR := hx.2
    have ha_ge : (t₀ : ℝ) - ε / 2 ≤ aR := le_max_right _ _
    have hb_le : bR ≤ (t₀ : ℝ) + ε / 2 := min_le_right _ _
    constructor <;> linarith
  have hmeas0 : (volume : Measure I) {t : I | g t ≠ 0} = 0 := ae_iff.1 hae
  have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.2 hab
  exact hpos.not_ge ((measure_mono hsub).trans hmeas0.le)

private lemma min_eq_integral_indicator (x y : I) :
    min (x : ℝ) (y : ℝ) =
      ∫ t : I, (if t ≤ x then (1 : ℝ) else 0) * (if t ≤ y then (1 : ℝ) else 0) ∂volume := by
  have hfun : (fun t : I ↦ (if t ≤ x then (1 : ℝ) else 0) * (if t ≤ y then (1 : ℝ) else 0)) =
      (Set.Iic (min x y)).indicator (1 : I → ℝ) := by
    ext t
    by_cases htx : t ≤ x <;> by_cases hty : t ≤ y
    · simp [htx, hty, le_min htx hty]
    · have hnot : ¬ (t ≤ min x y) := fun h ↦ hty (h.trans (min_le_right x y))
      simp [htx, hty, hnot]
    · have hnot : ¬ (t ≤ min x y) := fun h ↦ htx (h.trans (min_le_left x y))
      simp [htx, hty, hnot]
    · have hnot : ¬ (t ≤ min x y) := fun h ↦ htx (h.trans (min_le_left x y))
      simp [htx, hty, hnot]
  have hcoe : ((min x y : I) : ℝ) = min (x : ℝ) (y : ℝ) := by
    rcases le_total x y with h | h <;> simp [h]
  rw [hfun, integral_indicator_one measurableSet_Iic, measureReal_def, unitInterval.volume_Iic,
    hcoe, ENNReal.toReal_ofReal (le_min x.2.1 y.2.1)]

/-- The kernel of `counterexampleW.toSymmKernel.integralCLM` is trivial (`⊥`):
$T_W f = 0 \implies \int_0^1 (\int_t^1 f(x)\,dx)^2\,dt = 0 \implies f = 0$ in $L^2(I)$. -/
theorem ker_integralCLM_counterexampleW_eq_bot :
    LinearMap.ker (counterexampleW.toSymmKernel.integralCLM :
      Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hTW : counterexampleW.toSymmKernel.integralCLM f = 0 := LinearMap.mem_ker.1 hf
  let f_mk : I → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hf_ae : (f : I → ℝ) =ᵐ[volume] f_mk := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf_sm : StronglyMeasurable f_mk := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hf_int : Integrable f_mk (volume : Measure I) :=
    ((Lp.memLp f).ae_eq hf_ae).integrable one_le_two
  let ind : I → I → ℝ := fun t x ↦ if t ≤ x then 1 else 0
  have hind_meas : Measurable (fun p : I × I ↦ ind p.1 p.2) := by
    change Measurable ({p : I × I | p.1 ≤ p.2}.indicator (fun _ ↦ (1 : ℝ)))
    exact measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
  let F : I × (I × I) → ℝ := fun q ↦ (ind q.1 q.2.1 * f_mk q.2.1) * (ind q.1 q.2.2 * f_mk q.2.2)
  have hF_sm : StronglyMeasurable F :=
    (((hind_meas.comp
          ((measurable_fst : Measurable (fun q : I × (I × I) ↦ q.1)).prodMk
            (measurable_fst.comp measurable_snd))).stronglyMeasurable.mul
        (hf_sm.comp_measurable (measurable_fst.comp measurable_snd)))).mul
      (((hind_meas.comp
          ((measurable_fst : Measurable (fun q : I × (I × I) ↦ q.1)).prodMk
            (measurable_snd.comp measurable_snd))).stronglyMeasurable.mul
        (hf_sm.comp_measurable (measurable_snd.comp measurable_snd))))
  have hF_bound : Integrable (fun q : I × (I × I) ↦ |f_mk q.2.1| * |f_mk q.2.2|)
      ((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))) := by
    have h1 : Integrable (fun _ : I ↦ (1 : ℝ)) (volume : Measure I) := integrable_const 1
    have h2 : Integrable (fun p : I × I ↦ |f_mk p.1| * |f_mk p.2|)
        ((volume : Measure I).prod (volume : Measure I)) :=
      hf_int.abs.mul_prod hf_int.abs
    simpa only [one_mul] using h1.mul_prod h2
  have hF_norm : ∀ q : I × (I × I), ‖F q‖ ≤ |f_mk q.2.1| * |f_mk q.2.2| := fun q ↦ by
    have h01 : ∀ a b : I, |ind a b| ≤ 1 := fun a b ↦ by
      dsimp only [ind]
      split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc (|ind q.1 q.2.1| * |f_mk q.2.1|) * (|ind q.1 q.2.2| * |f_mk q.2.2|)
        ≤ (1 * |f_mk q.2.1|) * (1 * |f_mk q.2.2|) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (h01 q.1 q.2.1) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (h01 q.1 q.2.2) (abs_nonneg _))
            (by positivity) (by positivity)
      _ = |f_mk q.2.1| * |f_mk q.2.2| := by ring
  have hF_int : Integrable F
      ((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))) :=
    hF_bound.mono' hF_sm.aestronglyMeasurable (ae_of_all _ hF_norm)
  have hinner0 : (0 : ℝ) = ⟪f, counterexampleW.toSymmKernel.integralCLM f⟫_ℝ := by
    rw [hTW, inner_zero_right]
  have hinner_eq : ⟪f, counterexampleW.toSymmKernel.integralCLM f⟫_ℝ =
      (1 / 2 : ℝ) * ∫ p : I × I, f_mk p.1 * min (p.1 : ℝ) (p.2 : ℝ) * f_mk p.2
        ∂((volume : Measure I).prod (volume : Measure I)) := by
    rw [counterexampleW.toSymmKernel.inner_integralCLM_right]
    have hp1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure I))
      (ν := (volume : Measure I))).ae_eq_comp hf_ae
    have hp2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))
      (ν := (volume : Measure I))).ae_eq_comp hf_ae
    calc ∫ p : I × I, f p.1 * counterexampleW.toSymmKernel p.1 p.2 * f p.2
          ∂((volume : Measure I).prod (volume : Measure I))
        = ∫ p : I × I, (1 / 2 : ℝ) * (f_mk p.1 * min (p.1 : ℝ) (p.2 : ℝ) * f_mk p.2)
            ∂((volume : Measure I).prod (volume : Measure I)) := by
          refine integral_congr_ae ?_
          filter_upwards [hp1, hp2] with p h1 h2
          dsimp only [Function.comp_def, Graphon.coe_toSymmKernel] at h1 h2 ⊢
          rw [counterexampleW_apply, h1, h2]
          ring
      _ = (1 / 2 : ℝ) * ∫ p : I × I, f_mk p.1 * min (p.1 : ℝ) (p.2 : ℝ) * f_mk p.2
            ∂((volume : Measure I).prod (volume : Measure I)) := integral_const_mul _ _
  have hfubini :
      (∫ p : I × I, f_mk p.1 * min (p.1 : ℝ) (p.2 : ℝ) * f_mk p.2
          ∂((volume : Measure I).prod (volume : Measure I))) =
        ∫ t : I, (∫ x in Set.Ici t, f_mk x ∂volume) ^ 2 ∂volume := by
    have hL :
        (∫ p : I × I, f_mk p.1 * min (p.1 : ℝ) (p.2 : ℝ) * f_mk p.2
            ∂((volume : Measure I).prod (volume : Measure I))) =
          ∫ p : I × I, (∫ t : I, F (t, p) ∂volume)
            ∂((volume : Measure I).prod (volume : Measure I)) := by
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      have hmin := min_eq_integral_indicator p.1 p.2
      have hF_p : ∀ t : I, F (t, p) =
          (f_mk p.1 * f_mk p.2) * (ind t p.1 * ind t p.2) := fun t ↦ by
        dsimp only [F, ind]
        ring
      simp_rw [hF_p, integral_const_mul]
      rw [← hmin]
      ring
    have hR :
        (∫ t : I, (∫ p : I × I, F (t, p) ∂((volume : Measure I).prod (volume : Measure I)))
            ∂volume) =
          ∫ t : I, (∫ x in Set.Ici t, f_mk x ∂volume) ^ 2 ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hprod_t := integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
        (fun x : I ↦ ind t x * f_mk x) (fun y : I ↦ ind t y * f_mk y)
      change (∫ p : I × I, (ind t p.1 * f_mk p.1) * (ind t p.2 * f_mk p.2)
          ∂((volume : Measure I).prod (volume : Measure I))) = _
      rw [hprod_t, ← sq]
      have hind_eq : (fun x : I ↦ ind t x * f_mk x) = (Set.Ici t).indicator f_mk := by
        ext x
        by_cases hx : t ≤ x <;> simp [ind, Set.mem_Ici, hx]
      rw [hind_eq, integral_indicator measurableSet_Ici]
    exact hL.trans ((integral_prod_symm F hF_int).symm.trans ((integral_prod F hF_int).trans hR))
  have hsq_int0 : ∫ t : I, (∫ x in Set.Ici t, f_mk x ∂volume) ^ 2 ∂volume = 0 := by
    linarith
  have hcont : Continuous (fun t : I ↦ ∫ x in Set.Ici t, f_mk x ∂volume) := by
    have hfun_eq : (fun t : I ↦ ∫ x in Set.Ici t, f_mk x ∂volume) =
        fun t : I ↦ ∫ x : I, (Set.Ici t).indicator f_mk x ∂volume := by
      ext t
      rw [← integral_indicator measurableSet_Ici]
    rw [hfun_eq, continuous_iff_continuousAt]
    intro t₀
    refine continuousAt_of_dominated
      (Eventually.of_forall fun t ↦ hf_sm.aestronglyMeasurable.indicator measurableSet_Ici)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _)
      hf_int.norm ?_
    have hne : ∀ᵐ x : I ∂volume, x ≠ t₀ := by
      rw [ae_iff, show {x : I | ¬ x ≠ t₀} = {t₀} by ext; simp]
      exact measure_singleton t₀
    refine hne.mono fun x hx_ne ↦ ?_
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : I ↦ (0 : ℝ)) t₀).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hlt] with t ht
      have hnot : x ∉ Set.Ici t := not_le.2 ht
      rw [Set.indicator_of_notMem hnot]
    · refine (continuousAt_const : ContinuousAt (fun _ : I ↦ f_mk x) t₀).congr ?_
      filter_upwards [isOpen_Iio.mem_nhds hgt] with t ht
      have hmem : x ∈ Set.Ici t := ht.le
      rw [Set.indicator_of_mem hmem]
  have hici_zero : ∀ t : I, ∫ x in Set.Ici t, f_mk x ∂volume = 0 := fun t ↦ by
    have hsq0 := eq_zero_of_continuous_nonneg_integral_eq_zero (hcont.pow 2)
      (fun u ↦ sq_nonneg _) hsq_int0 t
    exact sq_eq_zero_iff.1 hsq0
  have huniv_zero : ∫ x : I, f_mk x ∂volume = 0 := by
    have h0 := hici_zero 0
    have hset : Set.Ici (0 : I) = Set.univ := Set.eq_univ_of_forall fun x ↦ x.2.1
    simpa [hset] using h0
  have hall_zero : ∀ s : Set I, MeasurableSet s → ∫ x in s, f_mk x ∂volume = 0 := by
    intro s hs
    induction s, hs using
      MeasurableSpace.induction_on_inter
        (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici I)) isPiSystem_Ici with
    | empty => simp
    | basic s hs_mem =>
      obtain ⟨t, rfl⟩ := hs_mem
      exact hici_zero t
    | compl s hs_m ih =>
      have hadd := integral_add_compl hs_m hf_int
      linarith
    | iUnion g hg_disj hg_m ih =>
      rw [integral_iUnion hg_m hg_disj hf_int.integrableOn]
      simp [ih]
  have hf_mk_zero : f_mk =ᵐ[volume] 0 :=
    hf_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall_zero s hs
  exact Lp.ext (hf_ae.trans (hf_mk_zero.trans (Lp.coeFn_zero ℝ 2 (volume : Measure I)).symm))

/-- The kernel of `counterexampleU.toSymmKernel.integralCLM` is nontrivial (`≠ ⊥`), witnessed by
$\mathbf{1}_{(1/2, 1]} \in L^2(I)$. -/
theorem ker_integralCLM_counterexampleU_ne_bot :
    LinearMap.ker (counterexampleU.toSymmKernel.integralCLM :
      Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)) ≠ ⊥ := by
  let halfPt : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let upperHalf : Set I := Set.Ioi halfPt
  let u_fun : I → ℝ := upperHalf.indicator (1 : I → ℝ)
  have hm_u : Measurable u_fun := measurable_const.indicator measurableSet_Ioi
  have hmem_u : MemLp u_fun 2 (volume : Measure I) :=
    MemLp.of_bound hm_u.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      dsimp only [u_fun]
      by_cases hx : x ∈ upperHalf <;> simp [hx])
  let u₀ : Lp ℝ 2 (volume : Measure I) := hmem_u.toLp u_fun
  have hu₀_ker : u₀ ∈
      LinearMap.ker (counterexampleU.toSymmKernel.integralCLM :
        Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)) := by
    rw [LinearMap.mem_ker]
    refine counterexampleU.toSymmKernel.integralCLM_eq_iff.2 ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx0
    rw [hx0, Pi.zero_apply]
    have hae_x : (fun y : I ↦ counterexampleU.toSymmKernel x y * u₀ y) =ᵐ[volume] 0 := by
      filter_upwards [hmem_u.coeFn_toLp] with y hy
      rw [hy, Pi.zero_apply, Graphon.coe_toSymmKernel, counterexampleU_apply]
      by_cases hy_gt : (1 / 2 : ℝ) < (y : ℝ)
      · have hnot : ¬ ((x : ℝ) ≤ 1 / 2 ∧ (y : ℝ) ≤ 1 / 2) := fun h ↦ hy_gt.not_ge h.2
        rw [ite_eq_right (fun h ↦ (hnot h).elim), zero_mul]
      · have hy_not : y ∉ upperHalf := by
          simpa [upperHalf, Set.mem_Ioi, ← Subtype.coe_lt_coe, halfPt] using hy_gt
        simp [u_fun, hy_not]
    rw [integral_congr_ae hae_x]
    simp
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hint0 : ∫ x : I, u₀ x ∂(volume : Measure I) = 0 := by
      rw [h0]
      refine (integral_congr_ae (Lp.coeFn_zero ℝ 2 (volume : Measure I))).trans ?_
      simp
    have hint_half : ∫ x : I, u₀ x ∂(volume : Measure I) = 1 / 2 := by
      refine (integral_congr_ae hmem_u.coeFn_toLp).trans ?_
      rw [integral_indicator_one measurableSet_Ioi, measureReal_def, unitInterval.volume_Ioi]
      norm_num [halfPt]
    linarith
  intro hbot
  rw [hbot, Submodule.mem_bot] at hu₀_ker
  exact hu₀_ne hu₀_ker

/-- Erratum 1 counterexample theorem: for `(counterexampleU, counterexampleW)` on
$([0, 1]^2, \mathrm{volume})$, statements `(i)`, `(ii)`, `(iii)`, and `AreCospectral` all hold,
while $\ker T_W = \bot$ and $\ker T_U \neq \bot$ (so their zero eigenspaces differ and their
kernels are not linearly isometric), and therefore **no** full-space unitary operator
$T \colon L^2([0, 1]) \to L^2([0, 1])$ (whether `IsUnitary` or `≃ₗᵢ[ℝ]`) satisfies
$T \circ T_W = T_U \circ T$. -/
theorem thm_spec_equiv_iii_not_implies_iv :
    (∀ k : ℕ, 3 < k →
      homDensity (SimpleGraph.cycleGraph k) counterexampleU =
        homDensity (SimpleGraph.cycleGraph k) counterexampleW) ∧
    ({k : ℕ | Odd k ∧
        homDensity (SimpleGraph.cycleGraph k) counterexampleU =
          homDensity (SimpleGraph.cycleGraph k) counterexampleW}.Infinite ∧
      {k : ℕ | Even k ∧
          homDensity (SimpleGraph.cycleGraph k) counterexampleU =
            homDensity (SimpleGraph.cycleGraph k) counterexampleW}.Infinite) ∧
    counterexampleU.toSymmKernel.specMult = counterexampleW.toSymmKernel.specMult ∧
    AreCospectral counterexampleU counterexampleW ∧
    Module.End.eigenspace
      (counterexampleW.toSymmKernel.integralCLM :
        Module.End ℝ (Lp ℝ 2 (volume : Measure I))) 0 = ⊥ ∧
    Module.End.eigenspace
      (counterexampleU.toSymmKernel.integralCLM :
        Module.End ℝ (Lp ℝ 2 (volume : Measure I))) 0 ≠ ⊥ ∧
    ¬ Nonempty
        (LinearMap.ker (counterexampleW.toSymmKernel.integralCLM :
            Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)) ≃ₗᵢ[ℝ]
          LinearMap.ker (counterexampleU.toSymmKernel.integralCLM :
            Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I))) ∧
    ¬ (∃ T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I),
        IsUnitary T ∧
          T ∘L counterexampleW.toSymmKernel.integralCLM =
            counterexampleU.toSymmKernel.integralCLM ∘L T) ∧
    ¬ (∃ T : Lp ℝ 2 (volume : Measure I) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure I),
        (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)) ∘L
            counterexampleW.toSymmKernel.integralCLM =
          counterexampleU.toSymmKernel.integralCLM ∘L
            (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I))) := by
  have h3 := thm_spec_equiv_three_way counterexampleU counterexampleW
  have hcos : AreCospectral counterexampleU counterexampleW := counterexample_areCospectral
  have hi : ∀ k : ℕ, 3 < k →
      homDensity (SimpleGraph.cycleGraph k) counterexampleU =
        homDensity (SimpleGraph.cycleGraph k) counterexampleW :=
    (h3.out 4 1).1 hcos
  have hii := (h3.out 4 2).1 hcos
  have heigW : Module.End.eigenspace
      (counterexampleW.toSymmKernel.integralCLM :
        Module.End ℝ (Lp ℝ 2 (volume : Measure I))) 0 = ⊥ := by
    rw [Module.End.eigenspace_zero]
    exact ker_integralCLM_counterexampleW_eq_bot
  have heigU : Module.End.eigenspace
      (counterexampleU.toSymmKernel.integralCLM :
        Module.End ℝ (Lp ℝ 2 (volume : Measure I))) 0 ≠ ⊥ := by
    rw [Module.End.eigenspace_zero]
    exact ker_integralCLM_counterexampleU_ne_bot
  have hnot_ker : ¬ Nonempty
      (LinearMap.ker (counterexampleW.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I)) ≃ₗᵢ[ℝ]
        LinearMap.ker (counterexampleU.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I))) := by
    rintro ⟨e⟩
    have hsubW : Subsingleton
        (LinearMap.ker (counterexampleW.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I))) := by
      rw [ker_integralCLM_counterexampleW_eq_bot]
      infer_instance
    have hsubU : Subsingleton
        (LinearMap.ker (counterexampleU.toSymmKernel.integralCLM :
          Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I))) :=
      e.symm.toEquiv.subsingleton
    exact ker_integralCLM_counterexampleU_ne_bot (Submodule.subsingleton_iff_eq_bot.1 hsubU)
  have hnot_lie : ¬ (∃ T : Lp ℝ 2 (volume : Measure I) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure I),
      (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)) ∘L
          counterexampleW.toSymmKernel.integralCLM =
        counterexampleU.toSymmKernel.integralCLM ∘L
          (T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I))) := fun h ↦
    hnot_ker (areCospectral_of_unitary_conj h).2.2
  have hnot_unitary : ¬ (∃ T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I),
      IsUnitary T ∧
        T ∘L counterexampleW.toSymmKernel.integralCLM =
          counterexampleU.toSymmKernel.integralCLM ∘L T) := fun h ↦
    hnot_lie ((exists_isUnitary_conj_iff_exists_lie_conj counterexampleU counterexampleW).1 h)
  exact ⟨hi, hii, counterexampleU_specMult_eq, hcos, heigW, heigU, hnot_ker, hnot_unitary,
    hnot_lie⟩

end CounterexampleTheorems

end Papers.arxiv_2411_13229
