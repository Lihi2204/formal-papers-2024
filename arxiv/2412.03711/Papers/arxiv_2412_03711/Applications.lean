module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Gołębiowski, "Remetrizing
   dynamical systems to control distances of points in time", arXiv:2412.03711,
   https://arxiv.org/abs/2412.03711. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_03711.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Dynamical Remetrization Applications, Compact and Finite Families, and Non-Vacuity Witnesses

Applications of the main remetrization theorem to prescribed Lipschitz-constant sequences, finite
families of continuous maps, compact spaces, the equivalence between finite equicontinuity,
uniform equicontinuity, and modulus remetrizability, logarithmic Lipschitz bounds for iterates of
a continuous map, integer powers of a homeomorphism, and finitely generated transformation groups,
together with concrete noncompact non-abelian non-vacuity witnesses on `ℝ`, for Krzysztof
Gołębiowski, *Remetrizing dynamical systems to control distances of points in time*
(`arXiv:2412.03711`, 2025-03-19), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03711.exists_compatible_lipschitzWith_familyPow_of_tendsto_atTop`:
  remetrization making `𝓕^n` `a_n`-Lipschitz for any sequence `1 < a_n → +∞`.
* `Papers.arxiv_2412_03711.equicontinuous_of_finite_continuous`,
  `Papers.arxiv_2412_03711.isFinitelyEquicontinuous_of_finite_continuous`: finite families of
  continuous maps are equicontinuous and finitely equicontinuous in every compatible metric.
* `Papers.arxiv_2412_03711.uniformEquicontinuous_of_compactSpace_of_equicontinuous`,
  `Papers.arxiv_2412_03711.isFinitelyEquicontinuous_of_compactSpace_of_equicontinuous`,
  `Papers.arxiv_2412_03711.exists_compatible_familyAdmitsModulus_of_compactSpace`:
  equicontinuity implies uniform and finite equicontinuity on compact spaces.
* `Papers.arxiv_2412_03711.tfae_finitelyEquicontinuous_uniformEquicontinuous_admitsModulus`:
  three-way equivalence between compatible finite equicontinuity, uniform equicontinuity, and
  modulus remetrizability, with finite continuous family specializations.
* `Papers.arxiv_2412_03711.exists_compatible_lipschitzWith_log_iterate`,
  `Papers.arxiv_2412_03711.exists_compatible_lipschitzWith_log_zpow`,
  `Papers.arxiv_2412_03711.exists_compatible_lipschitzWith_log_wordLength`:
  logarithmic Lipschitz remetrizations for continuous maps, homeomorphisms, and finitely
  generated homeomorphism groups.
* `Papers.arxiv_2412_03711.doubleHomeomorph`,
  `Papers.arxiv_2412_03711.shiftOneHomeomorph`,
  `Papers.arxiv_2412_03711.affineDyadicGroup`:
  non-abelian finitely generated group of homeomorphisms on the noncompact space `ℝ` witnessing
  joint satisfiability of the remetrization theorems.

## Source correspondence

* Abstract and general Lipschitz-sequence corollary (`main.tex`,
  lines 35–37, 67, 270): `exists_compatible_lipschitzWith_familyPow_of_tendsto_atTop`.
* `\label{zwarta}` (`main.tex`, lines 262–264):
  `uniformEquicontinuous_of_compactSpace_of_equicontinuous`,
  `isFinitelyEquicontinuous_of_compactSpace_of_equicontinuous`,
  `exists_compatible_familyAdmitsModulus_of_compactSpace`.
* Equivalence of finite equicontinuity, uniform equicontinuity, and remetrizability, plus finite
  continuous families (`main.tex`, lines 272–281):
  `equicontinuous_of_finite_continuous`, `isFinitelyEquicontinuous_of_finite_continuous`,
  `tfae_finitelyEquicontinuous_uniformEquicontinuous_admitsModulus`,
  `exists_compatible_uniformEquicontinuous_of_finite_continuous`,
  `exists_compatible_familyAdmitsModulus_of_finite_continuous`,
  `exists_compatible_lipschitzWith_familyPow_of_finite_continuous`.
* Introductory logarithmic Lipschitz theorems (`main.tex`,
  lines 55–65, 270): `exists_compatible_lipschitzWith_log_iterate`,
  `exists_compatible_dist_le_log_iterate`, `exists_compatible_lipschitzWith_log_zpow`,
  `exists_compatible_dist_le_log_zpow`,
  `exists_compatible_lipschitzWith_log_wordLength_of_finite`,
  `exists_compatible_lipschitzWith_log_wordLength`,
  `exists_compatible_dist_le_log_wordLength`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_03711

open Filter Set Topology
open scoped NNReal ENNReal

/-! ### General Lipschitz-sequence remetrization -/

/-- If `𝓕 ⊆ X^X` is finitely equicontinuous with respect to some compatible metric on a metrizable
space `X`, and `(a_n)_{n ≥ 1}` is any real sequence with `1 < a_n` for `n > 0` and
`a_n → +∞`, then there exists a compatible metric `d` on `X` with respect to which every
`g ∈ 𝓕^n` is `a_n`-Lipschitz for all `n > 0`. -/
theorem exists_compatible_lipschitzWith_familyPow_of_tendsto_atTop
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {F : Set (X → X)}
    (hF : ∃ d₀ : MetricSpace X, IsCompatibleMetric d₀ ∧ IsFinitelyEquicontinuous d₀ F)
    {a : ℕ → ℝ} (ha_gt : ∀ n > 0, 1 < a n) (ha_top : Tendsto a atTop atTop) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ n > 0, ∀ g ∈ familyPow F n,
        @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace
          (Real.toNNReal (a n)) g := by
  let ω : ℕ → ModulusOfContinuity :=
    fun n ↦ ModulusOfContinuity.linearModulus (Real.toNNReal (a n))
  have hlim : ∃ c : ℝ≥0, 0 < c ∧
      ∀ t : ℝ≥0, 0 < t →
        (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop := by
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hev : ∀ᶠ n in atTop, (2 : ℝ≥0∞) ≤ ((ω n t : ℝ≥0) : ℝ≥0∞) := by
      filter_upwards [tendsto_atTop.mp ha_top (2 / (t : ℝ))] with n hn
      have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
      have ha_nonneg : 0 ≤ a n := (div_pos two_pos ht_pos).le.trans hn
      have h2_le : 2 ≤ Real.toNNReal (a n) * t := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal (a n) ha_nonneg,
          NNReal.coe_ofNat]
        exact (div_le_iff₀ ht_pos).mp hn
      simpa [ω, ModulusOfContinuity.linearModulus_apply] using ENNReal.coe_le_coe.mpr h2_le
    exact (ENNReal.coe_lt_coe.mpr one_lt_two).trans_le (Filter.le_liminf_of_le (h := hev))
  have hderiv : ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero := fun n hn ↦ by
    rw [ModulusOfContinuity.derivAtZero_linearModulus, ← ENNReal.coe_one, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, NNReal.coe_one,
      Real.coe_toNNReal _ (zero_le_one.trans (ha_gt n hn).le)]
    exact ha_gt n hn
  obtain ⟨d, hd, hadm⟩ := exists_compatible_familyAdmitsModulus_of_liminf hF hlim hderiv
  exact ⟨d, hd, fun n hn g hg ↦
    (admitsModulus_linearModulus_iff_lipschitzWith d d g _).mp
      (familyAdmitsModulus_iff.mp (hadm n hn) g hg)⟩

/-! ### Finite continuous families, compact spaces, and equivalent conditions -/

private lemma equicontinuous_singleton_of_continuous {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {g : X → X} (hg : Continuous g) :
    @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace {g} := by
  rw [equicontinuous_iff_ediam d {g}]
  intro x ε hε
  have hopen_ball : IsOpen {z : X | d.dist z (g x) < ε / 2} := (hd.isOpen_iff _).mpr
    fun z (hz : d.dist z (g x) < ε / 2) ↦ ⟨ε / 2 - d.dist z (g x), sub_pos.mpr hz, fun y hy ↦ by
      change d.dist y (g x) < ε / 2
      linarith [@dist_triangle X d.toPseudoMetricSpace y z (g x)]⟩
  let U : Set X := g ⁻¹' {z : X | d.dist z (g x) < ε / 2}
  have hxU : x ∈ U := by
    change d.dist (g x) (g x) < ε / 2
    rw [@dist_self X d.toPseudoMetricSpace]
    exact half_pos hε
  refine ⟨U, (hg.isOpen_preimage _ hopen_ball).mem_nhds hxU, fun f hf ↦ ?_⟩
  rw [mem_singleton_iff] at hf
  subst hf
  refine @Metric.ediam_le X (f '' U) d.toUniformSpace.toTopologicalSpace
    d.toPseudoEMetricSpace.toWeakPseudoEMetricSpace _ ?_
  rintro _ ⟨a, ha : d.dist (f a) (f x) < ε / 2, rfl⟩
    _ ⟨b, hb : d.dist (f b) (f x) < ε / 2, rfl⟩
  rw [@edist_dist X d.toPseudoMetricSpace]
  exact ENNReal.ofReal_le_ofReal
    (by linarith [@dist_triangle_right X d.toPseudoMetricSpace (f a) (f b) (f x)])

/-- Any finite family of continuous maps `𝓕 ⊆ X^X` is equicontinuous with respect to every
compatible metric on `X`. -/
theorem equicontinuous_of_finite_continuous {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {F : Set (X → X)}
    (hFin : F.Finite) (hCont : ∀ f ∈ F, Continuous f) :
    @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace F := by
  have hEqUnion : @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace
      (⋃ g ∈ hFin.toFinset, ({g} : Set (X → X))) :=
    equicontinuous_biUnion_finset hFin.toFinset fun g hg ↦
      equicontinuous_singleton_of_continuous hd (hCont g (hFin.mem_toFinset.mp hg))
  have hEq_set : (⋃ g ∈ hFin.toFinset, ({g} : Set (X → X))) = F := by
    ext g
    simp [hFin.mem_toFinset]
  rwa [hEq_set] at hEqUnion

/-- Any finite family of continuous maps `𝓕 ⊆ X^X` is finitely equicontinuous with respect to
every compatible metric on `X`. -/
theorem isFinitelyEquicontinuous_of_finite_continuous {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {F : Set (X → X)}
    (hFin : F.Finite) (hCont : ∀ f ∈ F, Continuous f) :
    IsFinitelyEquicontinuous d F :=
  isFinitelyEquicontinuous_iff.mpr fun n _ ↦
    equicontinuous_of_finite_continuous hd (finite_familyPow hFin n)
      fun _ hg ↦ continuous_of_mem_familyPow hCont hg

/-- On a compact space `X`, any family `𝓕 ⊆ X^X` equicontinuous with respect to a compatible
metric `d` is uniformly equicontinuous with respect to `d`. -/
theorem uniformEquicontinuous_of_compactSpace_of_equicontinuous
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {F : Set (X → X)}
    (hEq : @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace F) :
    @Set.UniformEquicontinuous X X d.toUniformSpace d.toUniformSpace F := by
  have hd_top : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› :=
    (isCompatibleMetric_iff d).mp hd
  have _ : @CompactSpace X d.toUniformSpace.toTopologicalSpace :=
    hd_top ▸ ‹CompactSpace X›
  have hEq' : @Set.Equicontinuous X X d.toUniformSpace.toTopologicalSpace d.toUniformSpace F := by
    rwa [hd_top]
  exact @CompactSpace.uniformEquicontinuous_of_equicontinuous
    X X d.toUniformSpace d.toUniformSpace (↥F) Subtype.val ‹_› hEq'

/-- On a compact space `X`, any family `𝓕 ⊆ X^X` equicontinuous with respect to a compatible
metric `d` is finitely equicontinuous with respect to `d`. -/
theorem isFinitelyEquicontinuous_of_compactSpace_of_equicontinuous
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {F : Set (X → X)}
    (hEq : @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace F) :
    IsFinitelyEquicontinuous d F :=
  isFinitelyEquicontinuous_of_uniformEquicontinuous hd
    (uniformEquicontinuous_of_compactSpace_of_equicontinuous hd hEq)

/-- On a compact metrizable space `X`, mere equicontinuity of `𝓕 ⊆ X^X` with respect to some
compatible metric suffices to remetrize `X` so that `𝓕^n` admits `ω_n` for all `n > 0` whenever
`1 < ω_n'(0)` and `liminf_{n → ∞} ω_n(t)` is uniformly bounded below on `(0, +∞)`. -/
theorem exists_compatible_familyAdmitsModulus_of_compactSpace
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    {F : Set (X → X)}
    (hF : ∃ d₀ : MetricSpace X, IsCompatibleMetric d₀ ∧
      @Set.Equicontinuous X X ‹TopologicalSpace X› d₀.toUniformSpace F)
    {ω : ℕ → ModulusOfContinuity}
    (hlim : ∃ c : ℝ≥0, 0 < c ∧
      ∀ t : ℝ≥0, 0 < t →
        (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop)
    (hderiv : ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ n > 0, FamilyAdmitsModulus d d (familyPow F n) (ω n) := by
  rcases hF with ⟨d₀, hd₀, hEq⟩
  exact exists_compatible_familyAdmitsModulus_of_liminf
    ⟨d₀, hd₀, isFinitelyEquicontinuous_of_compactSpace_of_equicontinuous hd₀ hEq⟩ hlim hderiv

/-- On a metrizable space `X`, existence of a compatible metric making `𝓕` finitely
equicontinuous, existence of a compatible metric making `𝓕` uniformly equicontinuous, and
remetrizability of `𝓕^n` for every admissible sequence `(ω_n)_{n ≥ 1}` of moduli of continuity
are all equivalent. -/
theorem tfae_finitelyEquicontinuous_uniformEquicontinuous_admitsModulus
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (F : Set (X → X)) :
    List.TFAE
      [ ∃ d : MetricSpace X, IsCompatibleMetric d ∧ IsFinitelyEquicontinuous d F,
        ∃ d : MetricSpace X, IsCompatibleMetric d ∧
          @Set.UniformEquicontinuous X X d.toUniformSpace d.toUniformSpace F,
        ∀ ω : ℕ → ModulusOfContinuity,
          ((∃ c : ℝ≥0, 0 < c ∧
              ∀ t : ℝ≥0, 0 < t →
                (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop) ∧
            ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero) →
          ∃ d : MetricSpace X, IsCompatibleMetric d ∧
            ∀ n > 0, FamilyAdmitsModulus d d (familyPow F n) (ω n) ] := by
  tfae_have 1 → 3 := fun hF ω ⟨hlim, hderiv⟩ ↦
    exists_compatible_familyAdmitsModulus_of_liminf hF hlim hderiv
  tfae_have 3 → 2 := fun h3 ↦ by
    let ω : ℕ → ModulusOfContinuity := fun n ↦ ModulusOfContinuity.linearModulus (n + 2)
    have hlim : ∃ c : ℝ≥0, 0 < c ∧
        ∀ t : ℝ≥0, 0 < t →
          (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop := by
      refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (t : ℝ))
      have hev : ∀ᶠ n in atTop, (2 : ℝ≥0∞) ≤ ((ω n t : ℝ≥0) : ℝ≥0∞) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
        have h2_le : (2 : ℝ≥0) ≤ ((n : ℝ≥0) + 2) * t := by
          rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast]
          have hN_le : (2 : ℝ) / t ≤ (n : ℝ) + 2 := by
            linarith [hN.le, (Nat.cast_le (α := ℝ)).mpr hn]
          simpa using (div_le_iff₀ ht_pos).mp hN_le
        simpa [ω, ModulusOfContinuity.linearModulus_apply] using ENNReal.coe_le_coe.mpr h2_le
      exact (ENNReal.coe_lt_coe.mpr one_lt_two).trans_le (Filter.le_liminf_of_le (h := hev))
    have hderiv : ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero := fun n _ ↦ by
      rw [ModulusOfContinuity.derivAtZero_linearModulus, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact_mod_cast (by omega : 1 < n + 2)
    obtain ⟨d, hd, hadm⟩ := h3 ω ⟨hlim, hderiv⟩
    refine ⟨d, hd, ?_⟩
    have h1 := hadm 1 one_pos
    rw [familyPow_one] at h1
    exact h1.uniformEquicontinuous
  tfae_have 2 → 1 := fun ⟨d, hd, hUEq⟩ ↦
    ⟨d, hd, isFinitelyEquicontinuous_of_uniformEquicontinuous hd hUEq⟩
  tfae_finish

/-- Any finite family of continuous maps on a metrizable space `X` is uniformly equicontinuous
with respect to some compatible metric on `X`. -/
theorem exists_compatible_uniformEquicontinuous_of_finite_continuous
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {F : Set (X → X)} (hFin : F.Finite) (hCont : ∀ f ∈ F, Continuous f) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      @Set.UniformEquicontinuous X X d.toUniformSpace d.toUniformSpace F := by
  refine ((tfae_finitelyEquicontinuous_uniformEquicontinuous_admitsModulus F).out 1 2).mp ?_
  exact ⟨TopologicalSpace.metrizableSpaceMetric X, isCompatibleMetric_metrizableSpaceMetric X,
    isFinitelyEquicontinuous_of_finite_continuous
      (isCompatibleMetric_metrizableSpaceMetric X) hFin hCont⟩

/-- Any finite family of continuous maps `𝓕 ⊆ X^X` on a metrizable space `X` admits a compatible
metric making `𝓕^n` admit `ω_n` for all `n > 0` whenever `(ω_n)` satisfies `1 < ω_n'(0)` and
`c < liminf_{n → ∞} ω_n(t)` on `(0, +∞)`. -/
theorem exists_compatible_familyAdmitsModulus_of_finite_continuous
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {F : Set (X → X)} (hFin : F.Finite) (hCont : ∀ f ∈ F, Continuous f)
    {ω : ℕ → ModulusOfContinuity}
    (hlim : ∃ c : ℝ≥0, 0 < c ∧
      ∀ t : ℝ≥0, 0 < t →
        (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop)
    (hderiv : ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ n > 0, FamilyAdmitsModulus d d (familyPow F n) (ω n) :=
  exists_compatible_familyAdmitsModulus_of_liminf
    ⟨TopologicalSpace.metrizableSpaceMetric X, isCompatibleMetric_metrizableSpaceMetric X,
      isFinitelyEquicontinuous_of_finite_continuous
        (isCompatibleMetric_metrizableSpaceMetric X) hFin hCont⟩
    hlim hderiv

/-- Any finite family of continuous maps `𝓕 ⊆ X^X` on a metrizable space `X` admits a compatible
metric making `𝓕^n` `a_n`-Lipschitz for any sequence `1 < a_n → +∞`. -/
theorem exists_compatible_lipschitzWith_familyPow_of_finite_continuous
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {F : Set (X → X)} (hFin : F.Finite) (hCont : ∀ f ∈ F, Continuous f)
    {a : ℕ → ℝ} (ha_gt : ∀ n > 0, 1 < a n) (ha_top : Tendsto a atTop atTop) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ n > 0, ∀ g ∈ familyPow F n,
        @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace
          (Real.toNNReal (a n)) g :=
  exists_compatible_lipschitzWith_familyPow_of_tendsto_atTop
    ⟨TopologicalSpace.metrizableSpaceMetric X, isCompatibleMetric_metrizableSpaceMetric X,
      isFinitelyEquicontinuous_of_finite_continuous
        (isCompatibleMetric_metrizableSpaceMetric X) hFin hCont⟩
    ha_gt ha_top

/-! ### Logarithmic Lipschitz remetrizations for single maps, homeomorphisms, and groups -/

private lemma one_lt_log_nat_add_two {n : ℕ} (hn : 0 < n) : 1 < Real.log ((n : ℝ) + 2) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp

private lemma tendsto_log_nat_add_two_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- For any continuous map `f : X → X` on a metrizable space `X`, there exists a compatible
metric `d` on `X` such that `f^[n]` is `log (n + 2)`-Lipschitz for every `n > 0`. -/
theorem exists_compatible_lipschitzWith_log_iterate
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {f : X → X} (hf : Continuous f) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ n : ℕ, 0 < n →
        @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace
          (Real.toNNReal (Real.log ((n : ℝ) + 2))) (f^[n]) := by
  obtain ⟨d, hd, hlip⟩ := exists_compatible_lipschitzWith_familyPow_of_finite_continuous
    (Set.finite_singleton f) (by simpa using hf)
    (fun _ hn ↦ one_lt_log_nat_add_two hn) tendsto_log_nat_add_two_atTop
  refine ⟨d, hd, fun n hn ↦ hlip n hn (f^[n]) ?_⟩
  rw [familyPow_singleton]
  exact mem_singleton _

/-- Explicit metric-distance form: for any continuous map `f : X → X` on a metrizable space `X`,
there exists a compatible metric `d` with `d(f^[n] x, f^[n] y) ≤ log (n + 2) * d(x, y)` for all
`n > 0` and `x, y ∈ X`. -/
theorem exists_compatible_dist_le_log_iterate
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {f : X → X} (hf : Continuous f) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ n : ℕ, 0 < n → ∀ x y : X,
        d.dist (f^[n] x) (f^[n] y) ≤ Real.log ((n : ℝ) + 2) * d.dist x y := by
  obtain ⟨d, hd, hlip⟩ := exists_compatible_lipschitzWith_log_iterate hf
  refine ⟨d, hd, fun n hn x y ↦ ?_⟩
  have hle := (@lipschitzWith_iff_dist_le_mul X X d.toPseudoMetricSpace d.toPseudoMetricSpace
    (Real.toNNReal (Real.log ((n : ℝ) + 2))) (f^[n])).mp (hlip n hn) x y
  rwa [Real.coe_toNNReal _ (zero_le_one.trans (one_lt_log_nat_add_two hn).le)] at hle

private lemma coe_homeomorph_pow {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) :
    ∀ n : ℕ, ⇑(h ^ n) = (⇑h)^[n]
  | 0 => rfl
  | n + 1 => by
    ext x
    rw [pow_succ', Homeomorph.mul_apply, coe_homeomorph_pow h n, Function.iterate_succ_apply']

private lemma coe_homeomorph_zpow_mem_familyPow {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ X) {k : ℤ} :
    ⇑(h ^ k) ∈ familyPow ({(⇑h : X → X), (⇑h.symm : X → X)} : Set (X → X)) k.natAbs := by
  let F : Set (X → X) := {(⇑h : X → X), (⇑h.symm : X → X)}
  cases k with
  | ofNat n =>
    change ⇑(h ^ n) ∈ familyPow F n
    rw [coe_homeomorph_pow]
    exact familyPow_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) n
      (by rw [familyPow_singleton]; exact mem_singleton _)
  | negSucc m =>
    have hpow_eq : h ^ Int.negSucc m = h.symm ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    change ⇑(h ^ Int.negSucc m) ∈ familyPow F (m + 1)
    rw [hpow_eq, coe_homeomorph_pow]
    exact familyPow_mono (subset_insert _ _) (m + 1)
      (by rw [familyPow_singleton]; exact mem_singleton _)

/-- For any homeomorphism `h : X ≃ₜ X` on a metrizable space `X`, there exists a compatible metric
`d` on `X` such that `h ^ k` is `log (|k| + 2)`-Lipschitz for every nonzero integer `k`. -/
theorem exists_compatible_lipschitzWith_log_zpow
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (h : X ≃ₜ X) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ k : ℤ, k ≠ 0 →
        @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace
          (Real.toNNReal (Real.log (|(k : ℝ)| + 2))) ⇑(h ^ k) := by
  let F : Set (X → X) := {(⇑h : X → X), (⇑h.symm : X → X)}
  have hFin : F.Finite := (Set.finite_singleton _).insert _
  have hCont : ∀ f ∈ F, Continuous f := by
    rintro f (rfl | rfl)
    · exact h.continuous
    · exact h.symm.continuous
  obtain ⟨d, hd, hlip⟩ := exists_compatible_lipschitzWith_familyPow_of_finite_continuous
    hFin hCont (fun _ hn ↦ one_lt_log_nat_add_two hn) tendsto_log_nat_add_two_atTop
  refine ⟨d, hd, fun k hk ↦ ?_⟩
  have hnat_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hcast]
  exact hlip k.natAbs hnat_pos ⇑(h ^ k) (coe_homeomorph_zpow_mem_familyPow h)

/-- Explicit metric-distance form: for any homeomorphism `h : X ≃ₜ X` on a metrizable space
`X`, there exists a compatible metric `d` with
`d((h ^ k) x, (h ^ k) y) ≤ log (|k| + 2) * d(x, y)` for all nonzero `k : ℤ` and `x, y ∈ X`. -/
theorem exists_compatible_dist_le_log_zpow
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (h : X ≃ₜ X) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ k : ℤ, k ≠ 0 → ∀ x y : X,
        d.dist ((h ^ k) x) ((h ^ k) y) ≤ Real.log (|(k : ℝ)| + 2) * d.dist x y := by
  obtain ⟨d, hd, hlip⟩ := exists_compatible_lipschitzWith_log_zpow h
  refine ⟨d, hd, fun k hk x y ↦ ?_⟩
  have hle := (@lipschitzWith_iff_dist_le_mul X X d.toPseudoMetricSpace d.toPseudoMetricSpace
    (Real.toNNReal (Real.log (|(k : ℝ)| + 2))) ⇑(h ^ k)).mp (hlip k hk) x y
  have hpos : 1 < Real.log (|(k : ℝ)| + 2) := by
    have hcast : |(k : ℝ)| = ((k.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hcast]
    exact one_lt_log_nat_add_two (Int.natAbs_pos.mpr hk)
  rwa [Real.coe_toNNReal _ (zero_le_one.trans hpos.le)] at hle

private lemma coe_mem_familyPow_of_isWordOver {X : Type*} [TopologicalSpace X]
    {G : Subgroup (X ≃ₜ X)} {S : Set G} :
    ∀ {w : List G} {g : G}, Monoid.IsWordOver S w g →
      ⇑(g : X ≃ₜ X) ∈ familyPow ((fun s : G ↦ (⇑(s : X ≃ₜ X) : X → X)) '' S) w.length
  | [], g, hw => by
    have hg : g = 1 := by simpa using hw.2.symm
    subst hg
    rw [show (⇑((1 : G) : X ≃ₜ X) : X → X) = id from rfl, List.length_nil, familyPow_zero]
    exact mem_singleton _
  | s :: w', g, hw => by
    have hs : s ∈ S := hw.1 s List.mem_cons_self
    have hw' : Monoid.IsWordOver S w' w'.prod :=
      ⟨fun a ha ↦ hw.1 a (List.mem_cons_of_mem s ha), rfl⟩
    have hg_prod : g = s * w'.prod := hw.2.symm
    have hcoe : (⇑(g : X ≃ₜ X) : X → X) = ⇑(s : X ≃ₜ X) ∘ ⇑(w'.prod : X ≃ₜ X) := by
      ext x
      rw [hg_prod, Subgroup.coe_mul, Homeomorph.mul_apply, Function.comp_apply]
    rw [hcoe, List.length_cons, familyPow_succ]
    exact ⟨⇑(s : X ≃ₜ X), ⟨s, hs, rfl⟩, ⇑(w'.prod : X ≃ₜ X),
      coe_mem_familyPow_of_isWordOver hw', rfl⟩

/-- For any subgroup `G ≤ Homeomorph X X` generated by a finite subset `A ⊆ G` on a metrizable
space `X`, there exists a compatible metric `d` on `X` such that every non-identity `g ∈ G` is
`log (wordLength A g + 2)`-Lipschitz. -/
theorem exists_compatible_lipschitzWith_log_wordLength_of_finite
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (G : Subgroup (X ≃ₜ X)) {A : Set G} (hA_fin : A.Finite)
    (hgen : Subgroup.closure A = ⊤) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ g : G, g ≠ 1 →
        @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace
          (Real.toNNReal (Real.log ((Group.wordLength A g : ℝ) + 2)))
          (g : X ≃ₜ X) := by
  let S : Set G := Group.symmUnit A
  have hS_fin : S.Finite := (hA_fin.union hA_fin.inv).union (Set.finite_singleton 1)
  let F : Set (X → X) := (fun s : G ↦ (⇑(s : X ≃ₜ X) : X → X)) '' S
  have hFin : F.Finite := hS_fin.image _
  have hCont : ∀ f ∈ F, Continuous f := by
    rintro _ ⟨s, _, rfl⟩
    exact (s : X ≃ₜ X).continuous
  obtain ⟨d, hd, hlip⟩ := exists_compatible_lipschitzWith_familyPow_of_finite_continuous
    hFin hCont (fun _ hn ↦ one_lt_log_nat_add_two hn) tendsto_log_nat_add_two_atTop
  refine ⟨d, hd, fun g hg ↦ ?_⟩
  have hlen_pos : 0 < Group.wordLength A g := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Group.wordLength_eq_zero_iff (hgen ▸ Subgroup.mem_top g)]
    exact hg
  obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp
    (Group.mem_symmUnit_pow_wordLength hgen g)
  have hmem : (⇑(g : X ≃ₜ X) : X → X) ∈ familyPow F (Group.wordLength A g) :=
    hlen ▸ coe_mem_familyPow_of_isWordOver hw
  exact hlip (Group.wordLength A g) hlen_pos (g : X ≃ₜ X) hmem

/-- For any finitely generated transformation group `G ≤ Homeomorph X X` with generators
`h : Fin p → G` on a metrizable space `X`, there exists a compatible metric `d` on `X` such that
every `g ∈ G \ {1}` is `log (wordLength (Set.range h) g + 2)`-Lipschitz. -/
theorem exists_compatible_lipschitzWith_log_wordLength
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (G : Subgroup (X ≃ₜ X)) {p : ℕ} (h : Fin p → G)
    (hgen : Subgroup.closure (Set.range h) = ⊤) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ g : G, g ≠ 1 →
        @LipschitzWith X X d.toPseudoEMetricSpace d.toPseudoEMetricSpace
          (Real.toNNReal (Real.log ((Group.wordLength (Set.range h) g : ℝ) + 2)))
          (g : X ≃ₜ X) :=
  exists_compatible_lipschitzWith_log_wordLength_of_finite G (Set.finite_range h) hgen

/-- Explicit metric-distance form: for any finitely generated transformation group
`G ≤ Homeomorph X X` with generators `h : Fin p → G` on a metrizable space `X`, there exists a
compatible metric `d` with `d(g x, g y) ≤ log (wordLength (Set.range h) g + 2) * d(x, y)` for
all `g ∈ G \ {1}` and `x, y ∈ X`. -/
theorem exists_compatible_dist_le_log_wordLength
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (G : Subgroup (X ≃ₜ X)) {p : ℕ} (h : Fin p → G)
    (hgen : Subgroup.closure (Set.range h) = ⊤) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ g : G, g ≠ 1 → ∀ x y : X,
        d.dist ((g : X ≃ₜ X) x) ((g : X ≃ₜ X) y) ≤
          Real.log ((Group.wordLength (Set.range h) g : ℝ) + 2) * d.dist x y := by
  obtain ⟨d, hd, hlip⟩ := exists_compatible_lipschitzWith_log_wordLength G h hgen
  refine ⟨d, hd, fun g hg x y ↦ ?_⟩
  have hle := (@lipschitzWith_iff_dist_le_mul X X d.toPseudoMetricSpace d.toPseudoMetricSpace
    (Real.toNNReal (Real.log ((Group.wordLength (Set.range h) g : ℝ) + 2)))
    (g : X ≃ₜ X)).mp (hlip g hg) x y
  have hnonneg : 0 ≤ Real.log ((Group.wordLength (Set.range h) g : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Group.wordLength (Set.range h) g)])
  rwa [Real.coe_toNNReal _ hnonneg] at hle

/-! ### Noncompact non-abelian joint non-vacuity witnesses on `ℝ` -/

/-- Scaling homeomorphism `x ↦ 2 * x` on `ℝ`. -/
noncomputable def doubleHomeomorph : ℝ ≃ₜ ℝ where
  toFun x := 2 * x
  invFun x := x / 2
  left_inv x := by ring
  right_inv x := by ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_id.div_const 2

/-- Pointwise evaluation of `doubleHomeomorph`. -/
@[simp, grind =]
theorem doubleHomeomorph_apply (x : ℝ) : doubleHomeomorph x = 2 * x := by
  rfl

/-- Pointwise evaluation of the inverse of `doubleHomeomorph`. -/
@[simp, grind =]
theorem doubleHomeomorph_symm_apply (x : ℝ) : doubleHomeomorph.symm x = x / 2 := by
  rfl

/-- Translation homeomorphism `x ↦ x + 1` on `ℝ`. -/
def shiftOneHomeomorph : ℝ ≃ₜ ℝ where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by ring
  right_inv x := by ring
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

/-- Pointwise evaluation of `shiftOneHomeomorph`. -/
@[simp, grind =]
theorem shiftOneHomeomorph_apply (x : ℝ) : shiftOneHomeomorph x = x + 1 := by
  rfl

/-- Pointwise evaluation of the inverse of `shiftOneHomeomorph`. -/
@[simp, grind =]
theorem shiftOneHomeomorph_symm_apply (x : ℝ) : shiftOneHomeomorph.symm x = x - 1 := by
  rfl

/-- The scaling and shift homeomorphisms on `ℝ` do not commute. -/
theorem doubleHomeomorph_mul_shiftOneHomeomorph_ne :
    doubleHomeomorph * shiftOneHomeomorph ≠ shiftOneHomeomorph * doubleHomeomorph := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp [Homeomorph.mul_apply] at h0

/-- The finitely generated non-abelian affine dyadic group of homeomorphisms on `ℝ` generated by
`x ↦ 2 * x` and `x ↦ x + 1`. -/
noncomputable def affineDyadicGroup : Subgroup (ℝ ≃ₜ ℝ) :=
  Subgroup.closure {doubleHomeomorph, shiftOneHomeomorph}

/-- Definitional unfolding of `affineDyadicGroup`. -/
theorem affineDyadicGroup_def :
    affineDyadicGroup = Subgroup.closure {doubleHomeomorph, shiftOneHomeomorph} := by
  rfl

/-- `affineDyadicGroup` is nontrivial. -/
theorem nontrivial_affineDyadicGroup : Nontrivial affineDyadicGroup := by
  have hmem : doubleHomeomorph ∈ affineDyadicGroup :=
    affineDyadicGroup_def ▸ Subgroup.subset_closure (by simp)
  have hne : (⟨doubleHomeomorph, hmem⟩ : affineDyadicGroup) ≠ 1 := by
    intro h1
    have hval := DFunLike.congr_fun (congrArg Subtype.val h1) 1
    simp at hval
  exact ⟨⟨⟨doubleHomeomorph, hmem⟩, 1, hne⟩⟩

/-- `affineDyadicGroup` is non-abelian. -/
theorem not_commutative_affineDyadicGroup :
    ∃ a b : affineDyadicGroup, a * b ≠ b * a := by
  let a : affineDyadicGroup :=
    ⟨doubleHomeomorph, affineDyadicGroup_def ▸ Subgroup.subset_closure (by simp)⟩
  let b : affineDyadicGroup :=
    ⟨shiftOneHomeomorph, affineDyadicGroup_def ▸ Subgroup.subset_closure (by simp)⟩
  exact ⟨a, b, fun hab ↦ doubleHomeomorph_mul_shiftOneHomeomorph_ne (congrArg Subtype.val hab)⟩

/-- Two-element generating family `![x ↦ 2 * x, x ↦ x + 1]` for `affineDyadicGroup`. -/
noncomputable def affineDyadicGen : Fin 2 → affineDyadicGroup :=
  ![⟨doubleHomeomorph, affineDyadicGroup_def ▸ Subgroup.subset_closure (by simp)⟩,
    ⟨shiftOneHomeomorph, affineDyadicGroup_def ▸ Subgroup.subset_closure (by simp)⟩]

/-- Value of `affineDyadicGen` at index `0`. -/
@[simp, grind =]
theorem affineDyadicGen_zero :
    (affineDyadicGen 0 : ℝ ≃ₜ ℝ) = doubleHomeomorph := by
  rfl

/-- Value of `affineDyadicGen` at index `1`. -/
@[simp, grind =]
theorem affineDyadicGen_one :
    (affineDyadicGen 1 : ℝ ≃ₜ ℝ) = shiftOneHomeomorph := by
  rfl

/-- `affineDyadicGen` generates `affineDyadicGroup`. -/
theorem closure_range_affineDyadicGen : Subgroup.closure (Set.range affineDyadicGen) = ⊤ := by
  refine eq_top_iff.mpr fun ⟨g, hg⟩ _ ↦ ?_
  have hsub : {doubleHomeomorph, shiftOneHomeomorph} ⊆
      (affineDyadicGroup.subtype '' Set.range affineDyadicGen) := by
    rintro f (rfl | rfl)
    · exact ⟨affineDyadicGen 0, ⟨0, rfl⟩, rfl⟩
    · exact ⟨affineDyadicGen 1, ⟨1, rfl⟩, rfl⟩
  have hmem_map : g ∈ Subgroup.map affineDyadicGroup.subtype
      (Subgroup.closure (Set.range affineDyadicGen)) := by
    rw [MonoidHom.map_closure]
    exact Subgroup.closure_mono hsub (affineDyadicGroup_def ▸ hg)
  rcases hmem_map with ⟨⟨y, hy⟩, hycl, rfl⟩
  exact hycl

/-- Joint non-vacuity witness: on the noncompact metrizable space `ℝ`, the nontrivial non-abelian
group `affineDyadicGroup` admits a compatible metric realizing logarithmic word-length Lipschitz
bounds as well as a compatible metric for a concrete sequence `(ω_n)` of simple moduli of
continuity satisfying the `liminf` and derivative hypotheses. -/
theorem exists_compatible_witness_affineDyadicGroup :
    ¬ CompactSpace ℝ ∧
    Nontrivial affineDyadicGroup ∧
    (∃ a b : affineDyadicGroup, a * b ≠ b * a) ∧
    (∃ d : MetricSpace ℝ, IsCompatibleMetric d ∧
      ∀ g : affineDyadicGroup, g ≠ 1 →
        @LipschitzWith ℝ ℝ d.toPseudoEMetricSpace d.toPseudoEMetricSpace
          (Real.toNNReal (Real.log ((Group.wordLength (Set.range affineDyadicGen) g : ℝ) + 2)))
          (g : ℝ ≃ₜ ℝ)) ∧
    (∃ d : MetricSpace ℝ, IsCompatibleMetric d ∧
      ∀ n > 0,
        FamilyAdmitsModulus d d
          (familyPow ((fun s : affineDyadicGroup ↦ (⇑(s : ℝ ≃ₜ ℝ) : ℝ → ℝ)) ''
            Group.symmUnit (Set.range affineDyadicGen)) n)
          (ModulusOfContinuity.simpleModulus (n + 2) 1)) := by
  refine ⟨fun hc ↦ noncompact_univ ℝ (@isCompact_univ ℝ _ hc), nontrivial_affineDyadicGroup,
    not_commutative_affineDyadicGroup, ?_, ?_⟩
  · exact exists_compatible_lipschitzWith_log_wordLength affineDyadicGroup affineDyadicGen
      closure_range_affineDyadicGen
  · let S := Group.symmUnit (Set.range affineDyadicGen)
    let F : Set (ℝ → ℝ) := (fun s : affineDyadicGroup ↦ (⇑(s : ℝ ≃ₜ ℝ) : ℝ → ℝ)) '' S
    have hS_fin : S.Finite :=
      ((Set.finite_range affineDyadicGen).union (Set.finite_range affineDyadicGen).inv).union
        (Set.finite_singleton 1)
    have hFin : F.Finite := hS_fin.image _
    have hCont : ∀ f ∈ F, Continuous f := by
      rintro _ ⟨s, _, rfl⟩
      exact (s : ℝ ≃ₜ ℝ).continuous
    let d₀ : MetricSpace ℝ := TopologicalSpace.metrizableSpaceMetric ℝ
    have hd₀ : IsCompatibleMetric d₀ := isCompatibleMetric_metrizableSpaceMetric ℝ
    have hFEq : IsFinitelyEquicontinuous d₀ F :=
      isFinitelyEquicontinuous_of_finite_continuous hd₀ hFin hCont
    let ω : ℕ → ModulusOfContinuity := fun n ↦ ModulusOfContinuity.simpleModulus (n + 2) 1
    have hlim : ∃ c : ℝ≥0, 0 < c ∧
        ∀ t : ℝ≥0, 0 < t →
          (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop := by
      refine ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t : ℝ))
      have hev : ∀ᶠ n in atTop, (1 : ℝ≥0∞) ≤ ((ω n t : ℝ≥0) : ℝ≥0∞) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
        have h1_le : (1 : ℝ≥0) ≤ ((n : ℝ≥0) + 2) * t := by
          rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
            NNReal.coe_one]
          have hN_le : (1 : ℝ) / t ≤ (n : ℝ) + 2 := by
            linarith [hN.le, (Nat.cast_le (α := ℝ)).mpr hn]
          simpa using (div_le_iff₀ ht_pos).mp hN_le
        simpa [ω, ModulusOfContinuity.coe_simpleModulus_apply] using ENNReal.coe_le_coe.mpr h1_le
      exact (ENNReal.coe_lt_coe.mpr (by norm_num : (1 / 2 : ℝ≥0) < 1)).trans_le
        (Filter.le_liminf_of_le (h := hev))
    have hderiv : ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero := fun n _ ↦ by
      rw [ModulusOfContinuity.derivAtZero_simpleModulus_of_pos _ zero_lt_one,
        ← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact_mod_cast (by omega : 1 < n + 2)
    exact exists_compatible_familyAdmitsModulus_of_liminf ⟨d₀, hd₀, hFEq⟩ hlim hderiv

end Papers.arxiv_2412_03711
