module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2408_08240.GaussianInequalities.SudakovDudley

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2408_08240.GaussianInequalities.BorellConcentration
import Papers.arxiv_2408_08240.GaussianInequalities.SlepianComparison
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Separable Gaussian Process Bounds and Non-Separable Sharpness Counterexample

This module formalizes the full separable, almost-surely bounded Adler–Taylor generality of the
Appendix Gaussian supremum inequalities in `main.tex`
(arXiv:2408.08240v1) under standard Lean axioms, removing sample-path continuity assumptions and
separate finite-variance hypotheses:

1. **Separability of stochastic processes (`IsSeparableOn`)**: defines Doob separability on an
   index set `S`, proves automatic separability on countable sets (`isSeparableOn_of_countable`),
   separability from almost-sure continuity along countable dense subsets
   (`isSeparableOn_of_ae_continuousOn`), and separability on `[0, T]` via dyadic grids
   (`isSeparableOn_Icc_of_ae_continuousOn`).
2. **Monotone finite exhaustion, measurability, and automatic variance boundedness**: proves that
   for any separable process on a nonempty index set `S` whose paths are a.s. bounded above,
   `sSup ((X · ω) '' S)` is the monotone a.s. limit of finite maxima along `D ⊆ S` and is
   `AEMeasurable` (`aemeasurable_sSup_of_isSeparableOn`), and that for any centered separable a.s.
   bounded Gaussian process, the marginal variances `{∫ (X_t)^2 dP : t ∈ S}` are automatically
   bounded above (`bddAbove_integral_sq_of_isSeparableOn`).
3. **Separable a.s.-bounded Borell–TIS, Slepian, Pisier, Sudakov–Dudley, and Dębicki–Tomanek
   theorems**: establishes `borell_tis_aSBounded` (`\label{des-Bor}`), `slepian_aSBounded` (using
   joint finite index unions `F_X n ∪ F_Y n`), `pisier_l2_of_isSeparableOn` and
   `pisier_subgaussian_of_isSeparableOn` (`\label{Pisier}`), `sudakov_dudley_of_isSeparableOn` and
   `sudakov_dudley_of_isSeparableOn_sSup` (`\label{D_S_D}`), and
   `debicki_tomanek_of_isSeparableOn` (`\label{estimative_RfBm}`) without assuming sample-path
   continuity.
4. **Sharpness of separability (`exists_nonseparable_isGaussianProcess_not_borell_slepian`)**:
   constructs an everywhere bounded, centered Gaussian process `X` on `(ℝ, gaussianReal 0 1)` with
   unit marginal variances and zero increment variances that violates both the Borell–TIS tail
   inequality and Slepian's inequality against a continuous Gaussian process `Y`, showing that
   separability cannot be omitted.

## Main declarations

* `Papers.«arxiv-2408.08240».IsSeparableOn`,
  `Papers.«arxiv-2408.08240».isSeparableOn_def`,
  `Papers.«arxiv-2408.08240».isSeparableOn_iff`,
  `Papers.«arxiv-2408.08240».isSeparableOn_of_countable`,
  `Papers.«arxiv-2408.08240».isSeparableOn_of_ae_continuousOn`,
  `Papers.«arxiv-2408.08240».isSeparableOn_Icc_of_ae_continuousOn`.
* `Papers.«arxiv-2408.08240».exists_monotone_finset_tendsto_sSup_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».aemeasurable_sSup_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».aemeasurable_processRunningMax_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».bddAbove_integral_sq_of_isSeparableOn`.
* `Papers.«arxiv-2408.08240».borell_tis_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».borell_tis_aSBounded`,
  `Papers.«arxiv-2408.08240».slepian_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».slepian_aSBounded`,
  `Papers.«arxiv-2408.08240».pisier_l2_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».pisier_subgaussian_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».sudakov_dudley_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».sudakov_dudley_of_isSeparableOn_sSup`,
  `Papers.«arxiv-2408.08240».debicki_tomanek_subadditive_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».debicki_tomanek_superadditive_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».debicki_tomanek_of_isSeparableOn`,
  `Papers.«arxiv-2408.08240».debicki_tomanek_of_hasLaw_sub_isSeparableOn`.
* `Papers.«arxiv-2408.08240».exists_nonseparable_isGaussianProcess_not_borell_slepian`.

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * `\label{D_S_D}` (lines 562–566): `sudakov_dudley_of_isSeparableOn`,
    `sudakov_dudley_of_isSeparableOn_sSup`.
  * `\label{Pisier}` (lines 578–582): `pisier_l2_of_isSeparableOn`,
    `pisier_subgaussian_of_isSeparableOn`.
  * `\label{des-Bor}` (lines 659–668): `bddAbove_integral_sq_of_isSeparableOn`,
    `borell_tis_of_isSeparableOn`, `borell_tis_aSBounded`.
  * Slepian inequality (lines 679–684): `slepian_of_isSeparableOn`, `slepian_aSBounded`.
  * `\label{estimative_RfBm}` (lines 706–724): `debicki_tomanek_subadditive_of_isSeparableOn`,
    `debicki_tomanek_superadditive_of_isSeparableOn`, `debicki_tomanek_of_isSeparableOn`,
    `debicki_tomanek_of_hasLaw_sub_isSeparableOn`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Doob Separability, Monotone Finite Exhaustion, and Measurability -/

section Separability

/-- A real stochastic process `X : ι → Ω → ℝ` is **separable** on `S : Set ι` under `P` if there
exists a countable subset `D ⊆ S` (nonempty whenever `S` is nonempty) such that for `P`-almost
every `ω` whose sample path is bounded above on `S`, `sSup ((X · ω) '' S) = sSup ((X · ω) '' D)`. -/
@[expose] def IsSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] (X : ι → Ω → ℝ) (S : Set ι)
    (P : Measure Ω) : Prop :=
  ∃ D : Set ι, D ⊆ S ∧ D.Countable ∧ (S.Nonempty → D.Nonempty) ∧
    ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S) → sSup ((X · ω) '' S) = sSup ((X · ω) '' D)

/-- Definitional unfolding of `IsSeparableOn`. -/
theorem isSeparableOn_def {ι Ω : Type*} [MeasurableSpace Ω] (X : ι → Ω → ℝ) (S : Set ι)
    (P : Measure Ω) :
    IsSeparableOn X S P =
      ∃ D : Set ι, D ⊆ S ∧ D.Countable ∧ (S.Nonempty → D.Nonempty) ∧
        ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S) → sSup ((X · ω) '' S) = sSup ((X · ω) '' D) :=
  rfl

/-- Logical equivalence characterizing `IsSeparableOn`. -/
@[simp, grind =]
theorem isSeparableOn_iff {ι Ω : Type*} [MeasurableSpace Ω] {X : ι → Ω → ℝ} {S : Set ι}
    {P : Measure Ω} :
    IsSeparableOn X S P ↔
      ∃ D : Set ι, D ⊆ S ∧ D.Countable ∧ (S.Nonempty → D.Nonempty) ∧
        ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S) → sSup ((X · ω) '' S) = sSup ((X · ω) '' D) :=
  Iff.rfl

/-- Any process indexed by a countable set `S` is automatically separable on `S`. -/
theorem isSeparableOn_of_countable {ι Ω : Type*} [MeasurableSpace Ω] (X : ι → Ω → ℝ)
    {S : Set ι} (hS : S.Countable) (P : Measure Ω) :
    IsSeparableOn X S P :=
  ⟨S, Subset.rfl, hS, id, .of_forall fun _ _ ↦ rfl⟩

/-- Any process with almost-surely continuous paths on `S` and a countable subset `D ⊆ S` with
`S ⊆ closure D` is separable on `S`. -/
theorem isSeparableOn_of_ae_continuousOn {ι Ω : Type*} [TopologicalSpace ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {S D : Set ι}
    (hD_sub : D ⊆ S) (hD_cnt : D.Countable) (hD_dense : S ⊆ closure D)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) S) :
    IsSeparableOn X S P := by
  have hD_ne : S.Nonempty → D.Nonempty := fun ⟨s, hs⟩ ↦ by
    by_contra hD_empty
    rw [Set.not_nonempty_iff_eq_empty.mp hD_empty, closure_empty] at hD_dense
    exact Set.notMem_empty s (hD_dense hs)
  refine ⟨D, hD_sub, hD_cnt, hD_ne, ?_⟩
  filter_upwards [hcont] with ω hω hbdd
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [Set.subset_empty_iff.mp hD_sub]
  · have hD_bdd : BddAbove ((X · ω) '' D) := hbdd.mono (image_mono hD_sub)
    refine le_antisymm (csSup_le (hS_ne.image _) ?_)
      (csSup_le_csSup hbdd ((hD_ne hS_ne).image _) (image_mono hD_sub))
    rintro _ ⟨t, ht, rfl⟩
    have : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD_dense ht)
    exact le_of_tendsto ((hω t ht).tendsto.mono_left (nhdsWithin_mono t hD_sub))
      (eventually_nhdsWithin_of_forall fun q hq ↦ le_csSup hD_bdd ⟨q, hq, rfl⟩)

/-- Any process on `ℝ≥0` whose sample paths are `P`-almost-surely continuous on `[0, T]` satisfies
`IsSeparableOn X (Icc 0 T) P` via the union of dyadic grids `⋃ n : ℕ, dyadicGrid T n`. -/
theorem isSeparableOn_Icc_of_ae_continuousOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T)) :
    IsSeparableOn X (Icc (0 : ℝ≥0) T) P := by
  let D : Set ℝ≥0 := ⋃ n : ℕ, (dyadicGrid T n : Set ℝ≥0)
  have hD_sub : D ⊆ Icc (0 : ℝ≥0) T := iUnion_subset fun n ↦ dyadicGrid_subset_Icc n
  have hD_cnt : D.Countable := countable_iUnion fun n ↦ (dyadicGrid T n).countable_toSet
  have hD_ne : D.Nonempty := ⟨0, mem_iUnion.mpr ⟨0, zero_mem_dyadicGrid T 0⟩⟩
  refine ⟨D, hD_sub, hD_cnt, fun _ ↦ hD_ne, ?_⟩
  filter_upwards [hcont] with ω hω hbdd
  have hD_bdd : BddAbove ((X · ω) '' D) := hbdd.mono (image_mono hD_sub)
  have htend := tendsto_sup'_dyadicGrid_processRunningMax hω
  rw [processRunningMax_def] at htend
  have hle_D (n : ℕ) : (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (X · ω) ≤
      sSup ((X · ω) '' D) :=
    Finset.sup'_le _ _ fun q hq ↦ le_csSup hD_bdd ⟨q, mem_iUnion.mpr ⟨n, hq⟩, rfl⟩
  exact le_antisymm (le_of_tendsto htend (.of_forall hle_D))
    (csSup_le_csSup hbdd (hD_ne.image _) (image_mono hD_sub))

private lemma tendsto_sup'_of_exhaustion {ι : Type*} {S D : Set ι} (hD_ne : D.Nonempty)
    {F G : ℕ → Finset ι} (hG_ne : ∀ n, (G n).Nonempty) (hG_mono : Monotone G)
    (hFG : ∀ n, F n ⊆ G n) (hG_sub : ∀ n, (G n : Set ι) ⊆ S)
    (hD_cov : ∀ d ∈ D, ∃ n, d ∈ F n) {f : ι → ℝ}
    (hbdd : BddAbove (f '' S)) (heq : sSup (f '' S) = sSup (f '' D)) :
    (∀ n, (G n).sup' (hG_ne n) f ≤ sSup (f '' S)) ∧
      Tendsto (fun n ↦ (G n).sup' (hG_ne n) f) atTop (𝓝 (sSup (f '' S))) := by
  have hle (n : ℕ) : (G n).sup' (hG_ne n) f ≤ sSup (f '' S) :=
    Finset.sup'_le (hG_ne n) f fun t ht ↦ le_csSup hbdd ⟨t, hG_sub n ht, rfl⟩
  refine ⟨hle, tendsto_atTop_isLUB (fun m n hmn ↦ Finset.sup'_mono f (hG_mono hmn) (hG_ne m))
    ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ hle n, fun b hb ↦ ?_⟩⟩
  rw [heq]
  refine csSup_le (hD_ne.image f) ?_
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨n, hdn⟩ := hD_cov d hd
  exact (Finset.le_sup' f (hFG n hdn)).trans (hb ⟨n, rfl⟩)

private lemma exists_finset_exhaustion_core {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {S : Set ι} (hS : S.Nonempty) (hsep : IsSeparableOn X S P) :
    ∃ (D : Set ι) (_ : D.Nonempty) (F : ℕ → Finset ι),
      D ⊆ S ∧ Monotone F ∧ (∀ n, (F n).Nonempty) ∧ (∀ n, (F n : Set ι) ⊆ S) ∧
      (∀ d ∈ D, ∃ n, d ∈ F n) ∧
      ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S) → sSup ((X · ω) '' S) = sSup ((X · ω) '' D) := by
  classical
  obtain ⟨D, hDS, hD_cnt, hD_ne_imp, hae⟩ := hsep
  have hD_ne : D.Nonempty := hD_ne_imp hS
  have : Nonempty D := hD_ne.to_subtype
  have : Countable D := hD_cnt.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat D
  let F : ℕ → Finset ι := fun n ↦ (Finset.range (n + 1)).image fun k ↦ (e k).1
  have hF_mono : Monotone F :=
    fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono (by omega))
  have hF_ne (n : ℕ) : (F n).Nonempty :=
    ⟨(e 0).1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
  have hF_sub (n : ℕ) : (F n : Set ι) ⊆ S := fun t ht ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact hDS (e k).2
  have hD_cov (d : ι) (hd : d ∈ D) : ∃ n, d ∈ F n := by
    obtain ⟨n, hn⟩ := he ⟨d, hd⟩
    exact ⟨n, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
      congrArg Subtype.val hn⟩⟩
  exact ⟨D, hD_ne, F, hDS, hF_mono, hF_ne, hF_sub, hD_cov, hae⟩

/-- **Monotone finite exhaustion of a separable process**: if `S` is nonempty and
`IsSeparableOn X S P` holds, there exists an increasing sequence of nonempty finite subsets
`F n ⊆ S` such that whenever sample paths are a.s. bounded above on `S`, the finite maxima
`(F n).sup' (hF_ne n) (X · ω)` converge monotonically `P`-a.s. to `sSup ((X · ω) '' S)`. -/
theorem exists_monotone_finset_tendsto_sSup_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {S : Set ι} (hS : S.Nonempty)
    (hsep : IsSeparableOn X S P) (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S)) :
    ∃ (F : ℕ → Finset ι) (hF_ne : ∀ n, (F n).Nonempty),
      Monotone F ∧ (∀ n, (F n : Set ι) ⊆ S) ∧
      (∀ᵐ ω ∂P, ∀ n, (F n).sup' (hF_ne n) (X · ω) ≤ sSup ((X · ω) '' S)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (F n).sup' (hF_ne n) (X · ω)) atTop
        (𝓝 (sSup ((X · ω) '' S))) := by
  obtain ⟨D, hD_ne, F, _, hF_mono, hF_ne, hF_sub, hD_cov, hae⟩ :=
    exists_finset_exhaustion_core hS hsep
  refine ⟨F, hF_ne, hF_mono, hF_sub, ?_, ?_⟩
  · filter_upwards [hbdd, hae] with ω hω_bdd hω_eq
    exact (tendsto_sup'_of_exhaustion hD_ne hF_ne hF_mono (fun _ ↦ Subset.rfl) hF_sub hD_cov
      hω_bdd (hω_eq hω_bdd)).1
  · filter_upwards [hbdd, hae] with ω hω_bdd hω_eq
    exact (tendsto_sup'_of_exhaustion hD_ne hF_ne hF_mono (fun _ ↦ Subset.rfl) hF_sub hD_cov
      hω_bdd (hω_eq hω_bdd)).2

/-- **Automatic `AEMeasurable` of `sSup`** for any separable process on a nonempty index set `S`
with a.e. measurable marginals and a.s. bounded-above sample paths. -/
theorem aemeasurable_sSup_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {S : Set ι} (hS : S.Nonempty)
    (hX_meas : ∀ t ∈ S, AEMeasurable (X t) P) (hsep : IsSeparableOn X S P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S)) :
    AEMeasurable (fun ω ↦ sSup ((X · ω) '' S)) P := by
  obtain ⟨F, hF_ne, _, hF_sub, _, htend⟩ :=
    exists_monotone_finset_tendsto_sSup_of_isSeparableOn hS hsep hbdd
  exact aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ aemeasurable_sup' (hF_ne n) fun t ht ↦ hX_meas t (hF_sub n ht)) htend

/-- **Automatic `AEMeasurable` of `processRunningMax X T`** for any separable a.s. bounded-above
process on `[0, T]` with a.e. measurable marginals. -/
theorem aemeasurable_processRunningMax_of_isSeparableOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_meas : ∀ t ∈ Icc (0 : ℝ≥0) T, AEMeasurable (X t) P)
    (hsep : IsSeparableOn X (Icc (0 : ℝ≥0) T) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T)) :
    AEMeasurable (processRunningMax X T) P := by
  have heq : processRunningMax X T = fun ω ↦ sSup ((X · ω) '' Icc (0 : ℝ≥0) T) :=
    funext (processRunningMax_def X T)
  rw [heq]
  exact aemeasurable_sSup_of_isSeparableOn ⟨0, le_rfl, zero_le⟩ hX_meas hsep hbdd

private lemma tendsto_integral_sSup_of_exhaustion_bdd {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {S : Set ι}
    {F : ℕ → Finset ι} (hF_ne : ∀ n, (F n).Nonempty) (hF_mono : Monotone F)
    (hF_sub : ∀ n, (F n : Set ι) ⊆ S)
    (hX_int : ∀ t ∈ S, Integrable (X t) P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hbdd_S : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (F n).sup' (hF_ne n) (X · ω)) atTop
      (𝓝 (sSup ((X · ω) '' S))))
    {B : ℝ} (hbdd_int : ∀ n, ∫ ω, (F n).sup' (hF_ne n) (X · ω) ∂P ≤ B) :
    Integrable (fun ω ↦ sSup ((X · ω) '' S)) P ∧
      Tendsto (fun n ↦ ∫ ω, (F n).sup' (hF_ne n) (X · ω) ∂P) atTop
        (𝓝 (∫ ω, sSup ((X · ω) '' S) ∂P)) ∧
      ∫ ω, sSup ((X · ω) '' S) ∂P ≤ B := by
  let M_n : ℕ → Ω → ℝ := fun n ω ↦ (F n).sup' (hF_ne n) (X · ω)
  let M : Ω → ℝ := fun ω ↦ sSup ((X · ω) '' S)
  have hint_n (n : ℕ) : Integrable (M_n n) P :=
    integrable_sup'_of_integrable (hF_ne n) fun t ht ↦ hX_int t (hF_sub n ht)
  have hM_meas : AEMeasurable M P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hint_n n).aemeasurable) htend
  let t₀ : ι := (hF_ne 0).choose
  have ht₀_F0 : t₀ ∈ F 0 := (hF_ne 0).choose_spec
  have ht₀_S : t₀ ∈ S := hF_sub 0 ht₀_F0
  have hX0_int : Integrable (X t₀) P := hX_int t₀ ht₀_S
  have hsub_nn (n : ℕ) (ω : Ω) : 0 ≤ M_n n ω - X t₀ ω :=
    sub_nonneg.mpr (Finset.le_sup' (X · ω) (hF_mono (Nat.zero_le n) ht₀_F0))
  have hM_sub_nn : ∀ᵐ ω ∂P, 0 ≤ M ω - X t₀ ω := by
    filter_upwards [hbdd_S] with ω hω
    exact sub_nonneg.mpr (le_csSup hω ⟨t₀, ht₀_S, rfl⟩)
  have hlin_tend : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (M_n n ω - X t₀ ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (M ω - X t₀ ω) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ((hint_n n).aemeasurable.sub hX0_int.aemeasurable).ennreal_ofReal)
      (.of_forall fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (Finset.sup'_mono _ (hF_mono hmn) _) _))
      (by filter_upwards [htend] with ω hω
          exact (ENNReal.continuous_ofReal.tendsto _).comp (hω.sub_const _))
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (M ω - X t₀ ω) ∂P ≤ ENNReal.ofReal B := by
    refine le_of_tendsto hlin_tend (.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ M_n n ω - X t₀ ω)
        ((hint_n n).sub hX0_int) (.of_forall (hsub_nn n)),
      integral_sub (hint_n n) hX0_int, hX_mean t₀ ht₀_S, sub_zero]
    exact ENNReal.ofReal_le_ofReal (hbdd_int n)
  have hsub_int : Integrable (fun ω ↦ M ω - X t₀ ω) P := by
    refine ⟨(hM_meas.sub hX0_int.aemeasurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun ω ↦ (‖M ω - X t₀ ω‖ₑ : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (M ω - X t₀ ω) := by
      filter_upwards [hM_sub_nn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
    rw [lintegral_congr_ae heq]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  have hM_int : Integrable M P :=
    (hsub_int.add hX0_int).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  have htend_int : Tendsto (fun n ↦ ∫ ω, M_n n ω ∂P) atTop (𝓝 (∫ ω, M ω ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hint_n hM_int
      (.of_forall fun ω m n hmn ↦ Finset.sup'_mono _ (hF_mono hmn) _) htend
  exact ⟨hM_int, htend_int, le_of_tendsto htend_int (.of_forall hbdd_int)⟩

end Separability

/-! ### 2. Automatic Uniform Variance Bound for Separable a.s. Bounded Gaussian Processes -/

section AutomaticVarianceBound

private lemma three_div_ten_le_gaussianQ_half_aux :
    (3 / 10 : ℝ) ≤ ProbabilityTheory.gaussianQ (1 / 2) := by
  rw [ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral]
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ (Real.exp_pos _).le
  have hint_le : ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) ≤ 1 / 2 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
      fun u _ ↦ Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) zero_le_two)
    simpa using h
  have h52 : (5 / 2 : ℝ) ≤ √(2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
  have hinv_le : (√(2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    linarith
  have hprod : (√(2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) ≤ 1 / 5 :=
    (mul_le_mul hinv_le hint_le hint_nn (by norm_num)).trans_eq (by norm_num)
  linarith

/-- **Automatic uniform variance bound**: if `X` is a centered Gaussian process separable on `S`
with sample paths `P`-almost-surely bounded above on `S`, then the set of marginal variances
`{∫ (X t)^2 dP : t ∈ S}` is automatically bounded above. -/
theorem bddAbove_integral_sq_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {S : Set ι} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X S P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S)) :
    BddAbove ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have := hX.isProbabilityMeasure
    let M : Ω → ℝ := fun ω ↦ sSup ((X · ω) '' S)
    have hM_meas : AEMeasurable M P :=
      aemeasurable_sSup_of_isSeparableOn hS (fun t _ ↦ (hX.hasGaussianLaw_eval t).aemeasurable)
        hsep hbdd
    let M_mk : Ω → ℝ := hM_meas.mk M
    have hM_ae : M =ᵐ[P] M_mk := hM_meas.ae_eq_mk
    have hA_tend : Tendsto (fun k : ℕ ↦ P {ω | M_mk ω ≤ (k : ℝ)})
        atTop (𝓝 (P (⋃ k : ℕ, {ω | M_mk ω ≤ (k : ℝ)}))) :=
      tendsto_measure_iUnion_atTop fun m n hmn ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans (Nat.cast_le.mpr hmn)
    have hA_univ : (⋃ k : ℕ, {ω | M_mk ω ≤ (k : ℝ)}) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (M_mk ω)
    rw [hA_univ, measure_univ] at hA_tend
    have hA_real : Tendsto (fun k : ℕ ↦ P.real {ω | M_mk ω ≤ (k : ℝ)}) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hA_tend
    obtain ⟨k₀, hk₀⟩ :=
      (hA_real.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).exists
    let K : ℝ := (k₀ : ℝ) + 1
    have hK_pos : 0 < K := by positivity
    have hMK_meas : MeasurableSet {ω | M_mk ω ≤ K} :=
      measurableSet_le hM_meas.measurable_mk measurable_const
    have hMK_gt : 3 / 4 < P.real {ω | M_mk ω ≤ K} :=
      hk₀.trans_le (measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; dsimp [K]; linarith)
    have hcompl_lt : P.real ({ω | M_mk ω ≤ K}ᶜ) < 1 / 4 := by
      have hsum : P.real {ω | M_mk ω ≤ K} + P.real ({ω | M_mk ω ≤ K}ᶜ) = 1 := by
        simp only [Measure.real]
        rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
          measure_add_measure_compl hMK_meas, measure_univ, ENNReal.toReal_one]
      linarith
    refine ⟨4 * K ^ 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    let v : ℝ := ∫ ω, (X t ω) ^ 2 ∂P
    change v ≤ 4 * K ^ 2
    by_contra! hv_gt
    have hv_pos : 0 < v := lt_of_le_of_lt (by positivity) hv_gt
    have hsv_pos : 0 < √v := Real.sqrt_pos.mpr hv_pos
    have h2K_lt : 2 * K < √v := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * K)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hrat_lt : K / √v < 1 / 2 := by
      rw [div_lt_iff₀ hsv_pos]; linarith
    have hg : HasGaussianLaw (X t) P := hX.hasGaussianLaw_eval t
    have hvar_eq : Var[X t; P] = v := by
      rw [variance_eq_integral hg.aemeasurable]; simp [hmean t ht, v]
    have hlaw_X : HasLaw (X t) (gaussianReal 0 v.toNNReal) P :=
      ⟨hg.aemeasurable, by rw [hg.map_eq_gaussianReal, hmean t ht, hvar_eq]⟩
    have hlaw_Z : HasLaw (fun ω ↦ X t ω / √v) (gaussianReal 0 1) P := by
      have hdiv := gaussianReal_div_const hlaw_X √v
      have hv_nn_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
      have hden_eq : NNReal.mk ((√v) ^ 2) (sq_nonneg _) = v.toNNReal := by
        ext; simp [Real.sq_sqrt hv_pos.le, Real.coe_toNNReal v hv_pos.le]
      rwa [zero_div, hden_eq, div_self hv_nn_ne] at hdiv
    have htail_eq : P.real {ω | K < X t ω} = ProbabilityTheory.gaussianQ (K / √v) := by
      have hset : {ω | K < X t ω} = (fun ω ↦ X t ω / √v) ⁻¹' Ioi (K / √v) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        exact ⟨fun h ↦ div_lt_div_of_pos_right h hsv_pos,
          fun h ↦ (div_lt_div_iff_of_pos_right hsv_pos).mp h⟩
      rw [hset, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
      simp only [Measure.real, ← hlaw_Z.map_eq,
        Measure.map_apply_of_aemeasurable hlaw_Z.aemeasurable measurableSet_Ioi]
    have htail_gt : 3 / 10 < P.real {ω | K < X t ω} :=
      three_div_ten_le_gaussianQ_half_aux.trans_lt
        (htail_eq.symm ▸ ProbabilityTheory.strictAnti_gaussianQ hrat_lt)
    have htail_le : P.real {ω | K < X t ω} ≤ P.real ({ω | M_mk ω ≤ K}ᶜ) := by
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [hbdd, hM_ae] with ω hω_bdd hω_mk hKt
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      exact hω_mk ▸ lt_of_lt_of_le hKt (le_csSup hω_bdd ⟨t, ht, rfl⟩)
    linarith

end AutomaticVarianceBound

/-! ### 3. Separable a.s.-Bounded Borell–TIS Concentration Inequality (`\label{des-Bor}`) -/

section SeparableBorellTIS

private lemma borell_tis_core_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {S : Set ι} (hS : S.Nonempty) (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X S P) (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ t ∈ S, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (fun ω ↦ sSup ((X · ω) '' S)) P ∧
      HasSubgaussianMGF
        (fun ω ↦ sSup ((X · ω) '' S) - ∫ ω', sSup ((X · ω') '' S) ∂P)
        (σ.toNNReal ^ 2) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨F, hF_ne, hF_mono, hF_sub, hF_le_M, hM_ae_tend⟩ :=
    exists_monotone_finset_tendsto_sSup_of_isSeparableOn hS hsep hbdd
  let M_n : ℕ → Ω → ℝ := fun n ω ↦ (F n).sup' (hF_ne n) (X · ω)
  let M : Ω → ℝ := fun ω ↦ sSup ((X · ω) '' S)
  have hint_n (n : ℕ) : Integrable (M_n n) P :=
    integrable_sup'_of_integrable (hF_ne n) fun t _ ↦ (hX.hasGaussianLaw_eval t).integrable
  have hM_meas : AEMeasurable M P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hint_n n).aemeasurable) hM_ae_tend
  have hA_tend : Tendsto (fun k : ℕ ↦ P {ω | M ω ≤ (k : ℝ)})
      atTop (𝓝 (P (⋃ k : ℕ, {ω | M ω ≤ (k : ℝ)}))) :=
    tendsto_measure_iUnion_atTop fun m n hmn ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact hω.trans (Nat.cast_le.mpr hmn)
  have hA_univ : (⋃ k : ℕ, {ω | M ω ≤ (k : ℝ)}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge (M ω)
  rw [hA_univ, measure_univ] at hA_tend
  have hA_real : Tendsto (fun k : ℕ ↦ P.real {ω | M ω ≤ (k : ℝ)}) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hA_tend
  obtain ⟨k₀, hk₀⟩ := (hA_real.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  let B : ℝ := (k₀ : ℝ) + √(2 * σ ^ 2 * Real.log 4)
  have hB_nn : 0 ≤ B := add_nonneg (Nat.cast_nonneg k₀) (Real.sqrt_nonneg _)
  have hbdd_int (n : ℕ) : ∫ ω, M_n n ω ∂P ≤ B := by
    rcases hσ0.eq_or_lt with rfl | hσ_pos
    · have hae : M_n n =ᵐ[P] 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ t ∈ F n, X t ω = 0 :=
          (ae_ball_iff (F n).countable_toSet).mpr fun t ht ↦ by
            have h0 : (∫ ω, (X t ω) ^ 2 ∂P).toNNReal = 0 :=
              Real.toNNReal_of_nonpos (by simpa using hσ t (hF_sub n ht))
            exact (h0 ▸ hasSubgaussianMGF_of_centered_hasGaussianLaw (hX.hasGaussianLaw_eval t)
              (hmean t (hF_sub n ht))).ae_eq_zero_of_hasSubgaussianMGF_zero
        filter_upwards [hall] with ω hω
        obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup' (hF_ne n) (X · ω)
        change ((F n).sup' (hF_ne n) (X · ω)) = 0
        rw [heq, hω t ht]
      change ∫ ω, M_n n ω ∂P ≤ B
      rw [integral_congr_ae hae]
      change ∫ _ω, (0 : ℝ) ∂P ≤ B
      rw [integral_zero]
      exact hB_nn
    · have hmn_le : P.real {ω | M ω ≤ (k₀ : ℝ)} ≤ P.real {ω | M_n n ω ≤ (k₀ : ℝ)} := by
        refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
        filter_upwards [hF_le_M] with ω hω hle
        exact (hω n).trans hle
      have hhalf : 1 / 2 < P.real {ω | M_n n ω ≤ (k₀ : ℝ)} := hk₀.trans_le hmn_le
      by_contra! hgt
      let ε : ℝ := √(2 * σ ^ 2 * Real.log 4)
      have hε : 0 ≤ ε := Real.sqrt_nonneg _
      have hsub_set : {ω | M_n n ω ≤ (k₀ : ℝ)} ⊆ {ω | M_n n ω ≤ ∫ ω', M_n n ω' ∂P - ε} :=
        fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; dsimp [B] at hgt; linarith
      have hbt := (borell_tis_finset hX (hF_ne n)
        (fun t ht ↦ hmean t (hF_sub n ht)) hσ0
        (fun t ht ↦ hσ t (hF_sub n ht))).2.2 ε hε
      have hexp : Real.exp (-ε ^ 2 / (2 * σ ^ 2)) = 1 / 4 := by
        have hsq : ε ^ 2 = 2 * σ ^ 2 * Real.log 4 :=
          Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
        rw [hsq]
        have hne : 2 * σ ^ 2 ≠ 0 := by positivity
        rw [show -(2 * σ ^ 2 * Real.log 4) / (2 * σ ^ 2) = -Real.log 4 by field_simp,
          Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have hle_quarter : P.real {ω | M_n n ω ≤ (k₀ : ℝ)} ≤ 1 / 4 :=
        (measureReal_mono hsub_set).trans (hbt.trans_eq hexp)
      linarith
  obtain ⟨hM_int, htend_int, _⟩ := tendsto_integral_sSup_of_exhaustion_bdd hF_ne hF_mono hF_sub
    (fun t _ ↦ (hX.hasGaussianLaw_eval t).integrable) hmean hbdd hM_ae_tend hbdd_int
  have hsub_n (n : ℕ) := (borell_tis_finset hX (hF_ne n)
    (fun t ht ↦ hmean t (hF_sub n ht)) hσ0 (fun t ht ↦ hσ t (hF_sub n ht))).1
  have hbound (t : ℝ) : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (t * (M ω - ∫ ω', M ω' ∂P))) ∂P ≤
      ENNReal.ofReal (Real.exp ((σ.toNNReal ^ 2 : ℝ≥0) * t ^ 2 / 2)) := by
    let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (t * (M_n n ω - ∫ ω', M_n n ω' ∂P)))
    have hg_meas (n : ℕ) : AEMeasurable (g n) P :=
      ((hint_n n).aemeasurable.sub_const _).const_mul t |>.exp.ennreal_ofReal
    have hliminf : ∀ᵐ ω ∂P,
        ENNReal.ofReal (Real.exp (t * (M ω - ∫ ω', M ω' ∂P))) =
          Filter.liminf (fun n ↦ g n ω) atTop := by
      filter_upwards [hM_ae_tend] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
        ((hω.sub htend_int).const_mul t))).liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    refine (lintegral_liminf_le' hg_meas).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hsub_n n).integrable_exp_mul t)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((hsub_n n).mgf_le t)
  have hint_exp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * (M ω - ∫ ω', M ω' ∂P))) P :=
    (integrable_toReal_of_lintegral_ne_top
      (((hM_meas.sub_const _).const_mul t).exp.ennreal_ofReal)
      ((hbound t).trans_lt ENNReal.ofReal_lt_top).ne).congr
      (.of_forall fun ω ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  refine ⟨hM_int, hint_exp, fun t ↦ ?_⟩
  refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ?_
  rw [mgf, ofReal_integral_eq_lintegral_ofReal (hint_exp t)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hbound t

/-- **Separable a.s.-bounded Borell–TIS inequality on an arbitrary nonempty index set `S`**:
assuming only that `X` is a centered Gaussian process separable on `S` with sample paths a.s.
bounded above on `S`, the marginal variances are bounded above on `S`, `sSup ((X · ω) '' S)` is
integrable, its centered fluctuations are `σ_S^2`-sub-Gaussian, and the Gaussian upper tail bound
holds for every `u > E[sSup_S X]`. -/
theorem borell_tis_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {S : Set ι} (hS : S.Nonempty) (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X S P) (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S)) :
    BddAbove ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S) ∧
      Integrable (fun ω ↦ sSup ((X · ω) '' S)) P ∧
      HasSubgaussianMGF
        (fun ω ↦ sSup ((X · ω) '' S) - ∫ ω', sSup ((X · ω') '' S) ∂P)
        ((√(sSup ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S))).toNNReal ^ 2) P ∧
      ∀ u : ℝ, ∫ ω, sSup ((X · ω) '' S) ∂P < u →
        P.real {ω | u < sSup ((X · ω) '' S)} ≤
          Real.exp (-(u - ∫ ω, sSup ((X · ω) '' S) ∂P) ^ 2 /
            (2 * sSup ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S))) := by
  have := hX.isProbabilityMeasure
  have hvar_bdd : BddAbove ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S) :=
    bddAbove_integral_sq_of_isSeparableOn hX hmean hsep hbdd
  let σSq : ℝ := sSup ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S)
  have ⟨t₀, ht₀⟩ := hS
  have hσSq_nn : 0 ≤ σSq :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_csSup hvar_bdd ⟨t₀, ht₀, rfl⟩)
  let σ : ℝ := √σSq
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  obtain ⟨hM_int, hsubG⟩ := borell_tis_core_of_isSeparableOn hS hX hmean hsep hbdd hσ0
    fun t ht ↦ by rw [Real.sq_sqrt hσSq_nn]; exact le_csSup hvar_bdd ⟨t, ht, rfl⟩
  refine ⟨hvar_bdd, hM_int, hsubG, fun u hu ↦ ?_⟩
  have hset : {ω | u < sSup ((X · ω) '' S)} ⊆
      {ω | u - ∫ ω', sSup ((X · ω') '' S) ∂P ≤
        sSup ((X · ω) '' S) - ∫ ω', sSup ((X · ω') '' S) ∂P} :=
    fun ω hω ↦ by dsimp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  refine (measureReal_mono hset).trans ?_
  have htail := hsubG.measure_ge_le (sub_nonneg.mpr hu.le)
  simpa [σ, Real.coe_toNNReal _ hσ0, Real.sq_sqrt hσSq_nn] using htail

/-- **Separable a.s.-bounded Borell–TIS inequality on `[0, T]`**: for any centered Gaussian
process `X` separable on `[0, T]` whose sample paths are `P`-almost-surely bounded above on
`[0, T]`, the marginal variances are bounded above on `[0, T]`, `processRunningMax X T` is
integrable, and for all `u > E[processRunningMax X T]`,
`P.real {u < processRunningMax X T} ≤ exp (-(u - E[processRunningMax X T])^2 / (2 * σ_T^2))`
with `σ_T^2 = sSup ((fun t ↦ ∫ (X t)^2 dP) '' Icc 0 T)`. -/
theorem borell_tis_aSBounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X (Icc (0 : ℝ≥0) T) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T)) :
    BddAbove ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) T) ∧
      Integrable (processRunningMax X T) P ∧
      ∀ u : ℝ, ∫ ω, processRunningMax X T ω ∂P < u →
        P.real {ω | u < processRunningMax X T ω} ≤
          Real.exp (-(u - ∫ ω, processRunningMax X T ω ∂P) ^ 2 /
            (2 * sSup ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) T))) := by
  have heq : processRunningMax X T = fun ω ↦ sSup ((X · ω) '' Icc (0 : ℝ≥0) T) :=
    funext (processRunningMax_def X T)
  obtain ⟨hvar_bdd, hM_int, _, htail⟩ :=
    borell_tis_of_isSeparableOn (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)) hX hmean hsep hbdd
  rw [heq]
  exact ⟨hvar_bdd, hM_int, htail⟩

end SeparableBorellTIS

/-! ### 4. Separable a.s.-Bounded Slepian Comparison Inequality -/

section SeparableSlepian

private lemma tendsto_measureReal_lt_sSup_of_exhaustion {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ι → Ω → ℝ} {S : Set ι}
    {G : ℕ → Finset ι} (hG_ne : ∀ n, (G n).Nonempty) (hG_mono : Monotone G)
    (hG_le : ∀ᵐ ω ∂P, ∀ n, (G n).sup' (hG_ne n) (W · ω) ≤ sSup ((W · ω) '' S))
    (hG_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (G n).sup' (hG_ne n) (W · ω)) atTop
      (𝓝 (sSup ((W · ω) '' S))))
    (lam : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | lam < (G n).sup' (hG_ne n) (W · ω)})
      atTop (𝓝 (P.real {ω | lam < sSup ((W · ω) '' S)})) := by
  have hunion_eq :
      P {ω | lam < sSup ((W · ω) '' S)} =
        P (⋃ n : ℕ, {ω | lam < (G n).sup' (hG_ne n) (W · ω)}) := by
    refine measure_congr ?_
    filter_upwards [hG_le, hG_tend] with ω hle htend
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hlt ↦ (htend.eventually (Ioi_mem_nhds hlt)).exists,
      fun ⟨n, hn⟩ ↦ lt_of_lt_of_le hn (hle n)⟩
  have hm : Monotone (fun n ↦ {ω | lam < (G n).sup' (hG_ne n) (W · ω)}) :=
    fun m n hmn ω hω ↦ by
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_lt_of_le hω (Finset.sup'_mono _ (hG_mono hmn) _)
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (tendsto_measure_iUnion_atTop (μ := P) hm)
  simpa only [Function.comp_def, ← hunion_eq, ← Measure.real_def] using ht

/-- **Separable a.s.-bounded Slepian inequality on an arbitrary nonempty index set `S`**:
if `X` and `Y` are centered Gaussian processes separable and a.s. bounded above on `S` with equal
marginal variances and `E[(X_s - X_t)^2] ≤ E[(Y_s - Y_t)^2]` on `S`, then
`P₁.real {lam < sSup_S X} ≤ P₂.real {lam < sSup_S Y}` for all `lam : ℝ`. -/
theorem slepian_of_isSeparableOn {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ι → Ω₁ → ℝ} {Y : ι → Ω₂ → ℝ}
    {S : Set ι} (hS : S.Nonempty)
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (hEX : ∀ t ∈ S, ∫ ω, X t ω ∂P₁ = 0) (hEY : ∀ t ∈ S, ∫ ω, Y t ω ∂P₂ = 0)
    (hsepX : IsSeparableOn X S P₁) (hsepY : IsSeparableOn Y S P₂)
    (hbddX : ∀ᵐ ω ∂P₁, BddAbove ((X · ω) '' S))
    (hbddY : ∀ᵐ ω ∂P₂, BddAbove ((Y · ω) '' S))
    (hdiag : ∀ t ∈ S, ∫ ω, (X t ω) ^ 2 ∂P₁ = ∫ ω, (Y t ω) ^ 2 ∂P₂)
    (hinc : ∀ s ∈ S, ∀ t ∈ S,
      ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (lam : ℝ) :
    P₁.real {ω | lam < sSup ((X · ω) '' S)} ≤
      P₂.real {ω | lam < sSup ((Y · ω) '' S)} := by
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  obtain ⟨DX, hDX_ne, FX, _, hFX_mono, hFX_ne, hFX_sub, hDX_cov, haeX⟩ :=
    exists_finset_exhaustion_core hS hsepX
  obtain ⟨DY, hDY_ne, FY, _, hFY_mono, hFY_ne, hFY_sub, hDY_cov, haeY⟩ :=
    exists_finset_exhaustion_core hS hsepY
  let G : ℕ → Finset ι := fun n ↦ FX n ∪ FY n
  have hG_ne (n : ℕ) : (G n).Nonempty := (hFX_ne n).mono Finset.subset_union_left
  have hG_mono : Monotone G := fun m n hmn ↦ Finset.union_subset_union (hFX_mono hmn) (hFY_mono hmn)
  have hG_sub (n : ℕ) : (G n : Set ι) ⊆ S := by
    rw [Finset.coe_union]; exact Set.union_subset (hFX_sub n) (hFY_sub n)
  have hGX_ae : (∀ᵐ ω ∂P₁, ∀ n, (G n).sup' (hG_ne n) (X · ω) ≤ sSup ((X · ω) '' S)) ∧
      ∀ᵐ ω ∂P₁, Tendsto (fun n ↦ (G n).sup' (hG_ne n) (X · ω)) atTop
        (𝓝 (sSup ((X · ω) '' S))) := by
    constructor <;> filter_upwards [hbddX, haeX] with ω hω_bdd hω_eq
    · exact (tendsto_sup'_of_exhaustion hDX_ne hG_ne hG_mono
        (fun _ ↦ Finset.subset_union_left) hG_sub hDX_cov hω_bdd (hω_eq hω_bdd)).1
    · exact (tendsto_sup'_of_exhaustion hDX_ne hG_ne hG_mono
        (fun _ ↦ Finset.subset_union_left) hG_sub hDX_cov hω_bdd (hω_eq hω_bdd)).2
  have hGY_ae : (∀ᵐ ω ∂P₂, ∀ n, (G n).sup' (hG_ne n) (Y · ω) ≤ sSup ((Y · ω) '' S)) ∧
      ∀ᵐ ω ∂P₂, Tendsto (fun n ↦ (G n).sup' (hG_ne n) (Y · ω)) atTop
        (𝓝 (sSup ((Y · ω) '' S))) := by
    constructor <;> filter_upwards [hbddY, haeY] with ω hω_bdd hω_eq
    · exact (tendsto_sup'_of_exhaustion hDY_ne hG_ne hG_mono
        (fun _ ↦ Finset.subset_union_right) hG_sub hDY_cov hω_bdd (hω_eq hω_bdd)).1
    · exact (tendsto_sup'_of_exhaustion hDY_ne hG_ne hG_mono
        (fun _ ↦ Finset.subset_union_right) hG_sub hDY_cov hω_bdd (hω_eq hω_bdd)).2
  have hfin (n : ℕ) :
      P₁.real {ω | lam < (G n).sup' (hG_ne n) (X · ω)} ≤
        P₂.real {ω | lam < (G n).sup' (hG_ne n) (Y · ω)} :=
    slepian_finset hX hY (hG_ne n)
      (fun t ht ↦ hEX t (hG_sub n ht)) (fun t ht ↦ hEY t (hG_sub n ht))
      (fun t ht ↦ hdiag t (hG_sub n ht))
      (fun s hs t ht ↦ hinc s (hG_sub n hs) t (hG_sub n ht)) lam
  exact le_of_tendsto_of_tendsto
    (tendsto_measureReal_lt_sSup_of_exhaustion hG_ne hG_mono hGX_ae.1 hGX_ae.2 lam)
    (tendsto_measureReal_lt_sSup_of_exhaustion hG_ne hG_mono hGY_ae.1 hGY_ae.2 lam)
    (.of_forall hfin)

/-- **Separable a.s.-bounded Slepian inequality on `[0, T]`**: if `X` and `Y` are centered
Gaussian processes separable and a.s. bounded above on `[0, T]` with equal marginal variances and
`E[(X_s - X_t)^2] ≤ E[(Y_s - Y_t)^2]` for all `s, t ∈ [0, T]`, then
`P₁.real {lam < processRunningMax X T} ≤ P₂.real {lam < processRunningMax Y T}` for all
`lam : ℝ`. -/
theorem slepian_aSBounded {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℝ≥0 → Ω₁ → ℝ} {Y : ℝ≥0 → Ω₂ → ℝ} {T : ℝ≥0}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (hEX : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P₁ = 0)
    (hEY : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, Y t ω ∂P₂ = 0)
    (hsepX : IsSeparableOn X (Icc (0 : ℝ≥0) T) P₁)
    (hsepY : IsSeparableOn Y (Icc (0 : ℝ≥0) T) P₂)
    (hbddX : ∀ᵐ ω ∂P₁, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T))
    (hbddY : ∀ᵐ ω ∂P₂, BddAbove ((Y · ω) '' Icc (0 : ℝ≥0) T))
    (hdiag : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P₁ = ∫ ω, (Y t ω) ^ 2 ∂P₂)
    (hinc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (lam : ℝ) :
    P₁.real {ω | lam < processRunningMax X T ω} ≤
      P₂.real {ω | lam < processRunningMax Y T ω} := by
  simp_rw [processRunningMax_def]
  exact slepian_of_isSeparableOn (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)) hX hY hEX hEY
    hsepX hsepY hbddX hbddY hdiag hinc lam

end SeparableSlepian

/-! ### 5. Separable Sudakov–Dudley Inequality (`\label{D_S_D}`) -/

section SeparableSudakovDudley

/-- **Separable Sudakov–Dudley inequality**: for any centered Gaussian process `X` separable and
a.s. bounded above on a nonempty index set `S` (requiring no topology on the index type) with
`∀ t ∈ S, E[X_t^2] ≤ σ^2`, `sSup ((X · ω) '' S)` is integrable and satisfies
`E[sSup_S X] ≤ 4 * √2 * ∫_0^{σ/2} √(log N(ε)) dε`. -/
theorem sudakov_dudley_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set ι} (hS : S.Nonempty) {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsGaussianProcess X P) (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hvar : ∀ t ∈ S, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    (hsep : IsSeparableOn X S P) (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S))
    (hcov : ∀ ε > 0, HasFiniteDiamCover S (processL2Dist X P) ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ))) volume 0 (σ / 2)) :
    Integrable (fun ω ↦ sSup ((X · ω) '' S)) P ∧
      ∫ ω, sSup ((X · ω) '' S) ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
          √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ)) := by
  obtain ⟨F, hF_ne, hF_mono, hF_sub, _, htend⟩ :=
    exists_monotone_finset_tendsto_sSup_of_isSeparableOn hS hsep hbdd
  obtain ⟨hM_int, _, hle⟩ := tendsto_integral_sSup_of_exhaustion_bdd hF_ne hF_mono hF_sub
    (fun t _ ↦ (hX.hasGaussianLaw_eval t).integrable) hmean hbdd htend
    fun n ↦ sudakov_dudley_finset hσ hX hmean hvar hcov hint (hF_ne n) (hF_sub n)
  exact ⟨hM_int, hle⟩

/-- **Separable Sudakov–Dudley inequality with exact `σ = √(sup_{t ∈ S} E[X_t^2])`**:
for any centered Gaussian process separable and a.s. bounded above on a nonempty index set `S`,
boundedness of `{∫ (X_t)^2 dP : t ∈ S}` holds automatically without an external `σ` hypothesis. -/
theorem sudakov_dudley_of_isSeparableOn_sSup {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set ι} (hS : S.Nonempty) {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X S P) (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S))
    (hcov : ∀ ε > 0, HasFiniteDiamCover S (processL2Dist X P) ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ)))
      volume 0 (√(sSup ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S)) / 2)) :
    Integrable (fun ω ↦ sSup ((X · ω) '' S)) P ∧
      ∫ ω, sSup ((X · ω) '' S) ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..(√(sSup ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S)) / 2),
          √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ)) := by
  have hvar_bdd : BddAbove ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S) :=
    bddAbove_integral_sq_of_isSeparableOn hX hmean hsep hbdd
  have ⟨t₀, ht₀⟩ := hS
  have hσSq_nn : 0 ≤ sSup ((fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' S) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_csSup hvar_bdd ⟨t₀, ht₀, rfl⟩)
  exact sudakov_dudley_of_isSeparableOn hS (Real.sqrt_nonneg _) hX hmean
    (fun t ht ↦ by rw [Real.sq_sqrt hσSq_nn]; exact le_csSup hvar_bdd ⟨t, ht, rfl⟩)
    hsep hbdd hcov hint

/-- **Separable `L²` Pisier inequality (`\label{Pisier}`, Lifshits Exercise 10.1)**: for any
centered `L²` process `X` separable and a.s. bounded above on a nonempty index set `S` with
`∀ t ∈ S, E[X_t^2] ≤ σ^2`, `sSup ((X · ω) '' S)` is integrable and satisfies
`E[sSup_S X] ≤ 4 * ∫_0^σ √(N(ε)) dε`. -/
theorem pisier_l2_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set ι} (hS : S.Nonempty) {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : ∀ t ∈ S, MemLp (X t) 2 P) (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hvar : ∀ t ∈ S, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    (hsep : IsSeparableOn X S P) (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S))
    (hcov : ∀ ε > 0, HasFiniteDiamCover S (processL2Dist X P) ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(diamCoveringNumber S (processL2Dist X P) ε : ℝ)) volume 0 σ) :
    Integrable (fun ω ↦ sSup ((X · ω) '' S)) P ∧
      ∫ ω, sSup ((X · ω) '' S) ∂P ≤
        4 * ∫ ε in (0 : ℝ)..σ, √(diamCoveringNumber S (processL2Dist X P) ε : ℝ) := by
  obtain ⟨F, hF_ne, hF_mono, hF_sub, _, htend⟩ :=
    exists_monotone_finset_tendsto_sSup_of_isSeparableOn hS hsep hbdd
  obtain ⟨hM_int, _, hle⟩ := tendsto_integral_sSup_of_exhaustion_bdd hF_ne hF_mono hF_sub
    (fun t ht ↦ (hX t ht).integrable one_le_two) hmean hbdd htend
    fun n ↦ pisier_l2_bound hσ hX hmean hvar hcov hint (hF_ne n) (hF_sub n)
  exact ⟨hM_int, hle⟩

/-- **Separable sub-Gaussian Pisier/Dudley inequality (`\label{Pisier}`)**: for any centered
process `X` separable and a.s. bounded above on a nonempty index set `S` with `σ²`-sub-Gaussian
marginals and `(d s t)²`-sub-Gaussian increments, `sSup ((X · ω) '' S)` is integrable and satisfies
`E[sSup_S X] ≤ 4 * √2 * ∫_0^{σ/2} √(log N(ε)) dε`. -/
theorem pisier_subgaussian_of_isSeparableOn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set ι} (hS : S.Nonempty) {d : ι → ι → ℝ}
    (hd_nonneg : ∀ s ∈ S, ∀ t ∈ S, 0 ≤ d s t) (hd_symm : ∀ s ∈ S, ∀ t ∈ S, d s t = d t s)
    {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX_sub : ∀ t ∈ S, HasSubgaussianMGF (X t) (σ ^ 2).toNNReal P)
    (hX_inc : ∀ s ∈ S, ∀ t ∈ S,
      HasSubgaussianMGF (fun ω ↦ X t ω - X s ω) ((d s t) ^ 2).toNNReal P)
    (hsep : IsSeparableOn X S P) (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' S))
    (hcov : ∀ ε > 0, HasFiniteDiamCover S d ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber S d ε : ℝ))) volume 0 (σ / 2)) :
    Integrable (fun ω ↦ sSup ((X · ω) '' S)) P ∧
      ∫ ω, sSup ((X · ω) '' S) ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2), √(Real.log (diamCoveringNumber S d ε : ℝ)) := by
  obtain ⟨F, hF_ne, hF_mono, hF_sub, _, htend⟩ :=
    exists_monotone_finset_tendsto_sSup_of_isSeparableOn hS hsep hbdd
  obtain ⟨hM_int, _, hle⟩ := tendsto_integral_sSup_of_exhaustion_bdd hF_ne hF_mono hF_sub
    (fun t ht ↦ (hX_sub t ht).integrable) (fun t ht ↦ (hX_sub t ht).integral_eq_zero)
    hbdd htend
    fun n ↦ pisier_subgaussian_bound hd_nonneg hd_symm hσ hX_sub hX_inc hcov hint
      (hF_ne n) (hF_sub n)
  exact ⟨hM_int, hle⟩

end SeparableSudakovDudley

/-! ### 6. Separable Dębicki–Tomanek Moment Bounds (`\label{estimative_RfBm}`) -/

section SeparableDebickiTomanek

/-- Integrability of `(processRunningMax X T) ^ γ` for every `γ ≥ 0` when `X` is a centered
Gaussian process separable and a.s. bounded above on `[0, T]` with `X 0 =ᵐ[P] 0`. -/
theorem integrable_processRunningMax_rpow_of_isSeparableOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X (Icc (0 : ℝ≥0) T) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (fun ω ↦ (processRunningMax X T ω) ^ γ) P := by
  have := hX.isProbabilityMeasure
  have heq : processRunningMax X T = fun ω ↦ sSup ((X · ω) '' Icc (0 : ℝ≥0) T) :=
    funext (processRunningMax_def X T)
  obtain ⟨_, hM_int, hsub, _⟩ :=
    borell_tis_of_isSeparableOn (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)) hX hmean hsep hbdd
  rw [← heq] at hM_int hsub
  let m : ℝ := ∫ ω, processRunningMax X T ω ∂P
  let n : ℕ := ⌈γ⌉₊ + 1
  have hn_ge : γ ≤ (n : ℝ) := (Nat.le_ceil γ).trans (by exact_mod_cast Nat.le_succ _)
  let B : Ω → ℝ := fun ω ↦ 1 + (2 : ℝ) ^ n *
    ((Nat.factorial n : ℝ) * (Real.exp (processRunningMax X T ω - m) +
      Real.exp (-(processRunningMax X T ω - m))) + |m| ^ n)
  have hB_int : Integrable B P := by
    have h1 := hsub.integrable_exp_mul 1
    have h2 := hsub.integrable_exp_mul (-1)
    simp_rw [one_mul, neg_one_mul] at h1 h2
    exact (integrable_const 1).add (((((h1.add h2).const_mul _).add
      (integrable_const (|m| ^ n)))).const_mul ((2 : ℝ) ^ n))
  have hM_nn : ∀ᵐ ω ∂P, 0 ≤ processRunningMax X T ω := by
    filter_upwards [hbdd, h0] with ω hω h0ω
    simp only [Pi.zero_apply] at h0ω
    rw [processRunningMax_def]
    exact h0ω.symm.trans_le (le_csSup hω ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  refine hB_int.mono' ((hM_int.aemeasurable.pow_const γ).aestronglyMeasurable) ?_
  filter_upwards [hM_nn] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hω γ)]
  have hrpow_le : (processRunningMax X T ω) ^ γ ≤ 1 + (processRunningMax X T ω) ^ n := by
    by_cases hle1 : processRunningMax X T ω ≤ 1
    · linarith [Real.rpow_le_one hω hle1 hγ, pow_nonneg hω n]
    · push Not at hle1
      have h := Real.rpow_le_rpow_of_exponent_le hle1.le hn_ge
      rw [Real.rpow_natCast] at h
      linarith
  have hpow_le : (processRunningMax X T ω) ^ n ≤
      (2 : ℝ) ^ n * (|processRunningMax X T ω - m| ^ n + |m| ^ n) := by
    have h1 : processRunningMax X T ω ≤ 2 * max |processRunningMax X T ω - m| |m| := by
      have habs : processRunningMax X T ω ≤ |processRunningMax X T ω - m| + |m| :=
        calc processRunningMax X T ω = (processRunningMax X T ω - m) + m := by ring
          _ ≤ |processRunningMax X T ω - m| + |m| := add_le_add (le_abs_self _) (le_abs_self _)
      linarith [le_max_left |processRunningMax X T ω - m| |m|,
        le_max_right |processRunningMax X T ω - m| |m|]
    calc (processRunningMax X T ω) ^ n
        ≤ (2 * max |processRunningMax X T ω - m| |m|) ^ n := pow_le_pow_left₀ hω h1 n
      _ = (2 : ℝ) ^ n * (max |processRunningMax X T ω - m| |m|) ^ n := mul_pow _ _ n
      _ ≤ (2 : ℝ) ^ n * (|processRunningMax X T ω - m| ^ n + |m| ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total |processRunningMax X T ω - m| |m| with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (processRunningMax X T ω - m)) n]
          · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg m) n]
  have hexp_le : |processRunningMax X T ω - m| ^ n ≤
      (Nat.factorial n : ℝ) * (Real.exp (processRunningMax X T ω - m) +
        Real.exp (-(processRunningMax X T ω - m))) := by
    have hfac := Real.pow_div_factorial_le_exp _ (abs_nonneg (processRunningMax X T ω - m)) n
    have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 := (div_le_iff₀ hfac_pos).mp hfac
    have h2 : Real.exp |processRunningMax X T ω - m| ≤
        Real.exp (processRunningMax X T ω - m) + Real.exp (-(processRunningMax X T ω - m)) := by
      rcases abs_cases (processRunningMax X T ω - m) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.exp_pos (-(processRunningMax X T ω - m))]
      · rw [h]; linarith [Real.exp_pos (processRunningMax X T ω - m)]
    calc |processRunningMax X T ω - m| ^ n
        ≤ Real.exp |processRunningMax X T ω - m| * (Nat.factorial n : ℝ) := h1
      _ = (Nat.factorial n : ℝ) * Real.exp |processRunningMax X T ω - m| := mul_comm _ _
      _ ≤ (Nat.factorial n : ℝ) * (Real.exp (processRunningMax X T ω - m) +
            Real.exp (-(processRunningMax X T ω - m))) :=
          mul_le_mul_of_nonneg_left h2 hfac_pos.le
  calc (processRunningMax X T ω) ^ γ
      ≤ 1 + (processRunningMax X T ω) ^ n := hrpow_le
    _ ≤ 1 + (2 : ℝ) ^ n * (|processRunningMax X T ω - m| ^ n + |m| ^ n) := by linarith
    _ ≤ B ω := by dsimp only [B]; gcongr

private lemma rpow_moment_mono_of_tail_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₁ → ℝ} {g : Ω₂ → ℝ} (hf_nn : ∀ᵐ ω ∂P₁, 0 ≤ f ω) (hg_nn : ∀ᵐ ω ∂P₂, 0 ≤ g ω)
    {γ : ℝ} (hγ : 0 ≤ γ) (hf_int : Integrable (fun ω ↦ (f ω) ^ γ) P₁)
    (hg_int : Integrable (fun ω ↦ (g ω) ^ γ) P₂)
    (htail : ∀ u : ℝ, P₁.real {ω | u < f ω} ≤ P₂.real {ω | u < g ω}) :
    ∫ ω, (f ω) ^ γ ∂P₁ ≤ ∫ ω, (g ω) ^ γ ∂P₂ := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp
  · have hf_pow_nn : ∀ᵐ ω ∂P₁, 0 ≤ (f ω) ^ γ := hf_nn.mono fun ω hω ↦ Real.rpow_nonneg hω γ
    have hg_pow_nn : ∀ᵐ ω ∂P₂, 0 ≤ (g ω) ^ γ := hg_nn.mono fun ω hω ↦ Real.rpow_nonneg hω γ
    have hlin_le : ∫⁻ ω, ENNReal.ofReal ((f ω) ^ γ) ∂P₁ ≤
        ∫⁻ ω, ENNReal.ofReal ((g ω) ^ γ) ∂P₂ := by
      rw [lintegral_eq_lintegral_meas_lt P₁ hf_pow_nn hf_int.aemeasurable,
        lintegral_eq_lintegral_meas_lt P₂ hg_pow_nn hg_int.aemeasurable]
      refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun u hu ↦ ?_)
      have hiff {y : ℝ} (hy : 0 ≤ y) : u < y ^ γ ↔ u ^ (1 / γ) < y := by
        have h1 : (u ^ (1 / γ)) ^ γ = u := by
          rw [← Real.rpow_mul (le_of_lt hu), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
        exact ⟨fun h ↦ by
            by_contra! hle
            linarith [Real.rpow_le_rpow hy hle hγ_pos.le, h1],
          fun h ↦ h1 ▸ Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hu) _) h hγ_pos⟩
      have hP1 : P₁ {ω | u < (f ω) ^ γ} = P₁ {ω | u ^ (1 / γ) < f ω} :=
        measure_congr (hf_nn.mono fun ω hω ↦ by simp [hiff hω])
      have hP2 : P₂ {ω | u < (g ω) ^ γ} = P₂ {ω | u ^ (1 / γ) < g ω} :=
        measure_congr (hg_nn.mono fun ω hω ↦ by simp [hiff hω])
      rw [hP1, hP2, ← ofReal_measureReal (measure_ne_top P₁ _),
        ← ofReal_measureReal (measure_ne_top P₂ _)]
      exact ENNReal.ofReal_le_ofReal (htail (u ^ (1 / γ)))
    rw [integral_eq_lintegral_of_nonneg_ae hf_pow_nn hf_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hg_pow_nn hg_int.aestronglyMeasurable]
    exact ENNReal.toReal_mono (by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_pow_nn]
      exact ENNReal.ofReal_lt_top.ne) hlin_le

private lemma timeChangedWiener_moment_and_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P) (h0 : X 0 =ᵐ[P] 0)
    (σSq : ℝ≥0 → ℝ) (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T)) (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t)) :
    let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess (σSq t).toNNReal ω
    IsGaussianProcess Y stdWienerInfinitePi ∧
      (∀ t, ∫ ω, Y t ω ∂stdWienerInfinitePi = 0) ∧
      (∀ ω, ContinuousOn (Y · ω) (Icc (0 : ℝ≥0) T)) ∧
      (∀ ω, Y 0 ω = 0) ∧
      (∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P = ∫ ω, (Y t ω) ^ 2 ∂stdWienerInfinitePi) ∧
      (∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
        ∫ ω, (Y s ω - Y t ω) ^ 2 ∂stdWienerInfinitePi = |σSq t - σSq s|) ∧
      ∀ {γ : ℝ}, 0 ≤ γ →
        ∫ ω, (processRunningMax Y T ω) ^ γ ∂stdWienerInfinitePi =
          (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) := by
  intro Y
  have := hX.isProbabilityMeasure
  have hσ_nn (t : ℝ≥0) (ht : t ∈ Icc 0 T) : 0 ≤ σSq t :=
    hσ_0 ▸ hσ_mono (Set.left_mem_Icc.mpr zero_le) ht ht.1
  have hW_sq (a b : ℝ≥0) :
      ∫ ω, (gluedWienerProcess a ω - gluedWienerProcess b ω) ^ 2 ∂stdWienerInfinitePi =
        dist a b := by
    have hlaw := isPreBrownianReal_gluedWienerProcess.hasLaw_sub a b
    have hcmp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_def, Pi.sub_apply] at hcmp
    rw [hcmp, TauCeti.Probability.integral_sq_gaussianReal]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    change dist a.1 b.1 = dist a b
    rfl
  refine ⟨isPreBrownianReal_gluedWienerProcess.isGaussianProcess.comp_right _,
    fun _ ↦ isPreBrownianReal_gluedWienerProcess.integral_eval _,
    fun ω ↦ (continuous_gluedWienerProcess ω).comp_continuousOn
      (continuous_real_toNNReal.continuousOn.comp hσ_cont (mapsTo_univ _ _)),
    fun ω ↦ by simp [Y, hσ_0], fun t ht ↦ ?_, fun s hs t ht ↦ ?_, fun {γ} hγ ↦ ?_⟩
  · have hX_eq : ∫ ω, (X t ω) ^ 2 ∂P = σSq t := by
      have h1 := hvar_inc 0 ⟨le_rfl, zero_le⟩ t ht
      rw [ite_eq_left zero_le, tsub_zero] at h1
      rw [← h1]
      exact integral_congr_ae (h0.mono fun ω h0ω ↦ by
        simp only [Pi.zero_apply] at h0ω; dsimp only; rw [h0ω, sub_zero])
    have hY_eq : ∫ ω, (Y t ω) ^ 2 ∂stdWienerInfinitePi = σSq t := by
      have h1 := hW_sq (σSq t).toNNReal 0
      simpa [Y, gluedWienerProcess_zero, NNReal.dist_eq, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal _ (hσ_nn t ht),
        abs_of_nonneg (hσ_nn t ht)] using h1
    exact hX_eq.trans hY_eq.symm
  · have h1 := hW_sq (σSq t).toNNReal (σSq s).toNNReal
    have heq : (fun ω ↦ (Y s ω - Y t ω) ^ 2) = fun ω ↦ (Y t ω - Y s ω) ^ 2 :=
      funext fun ω ↦ by ring
    rw [heq, h1, NNReal.dist_eq, Real.coe_toNNReal _ (hσ_nn t ht),
      Real.coe_toNNReal _ (hσ_nn s hs)]
  · let u₀ : ℝ≥0 := (σSq T).toNNReal
    have him_eq : (fun t ↦ (σSq t).toNNReal) '' Icc 0 T = Icc 0 u₀ := by
      ext u; simp only [Set.mem_image, Set.mem_Icc, zero_le, true_and]
      refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ Real.toNNReal_le_toNNReal
        (hσ_mono ⟨zero_le, ht⟩ (Set.right_mem_Icc.mpr zero_le) ht), fun hu ↦ ?_⟩
      have hmem : (u : ℝ) ∈ Icc (σSq 0) (σSq T) := by
        rw [hσ_0]; exact ⟨u.coe_nonneg,
          (Real.le_toNNReal_iff_coe_le (hσ_nn T (Set.right_mem_Icc.mpr zero_le))).mp hu⟩
      obtain ⟨t, ht, htu⟩ := intermediate_value_Icc zero_le hσ_cont hmem
      exact ⟨t, ht.2, by simp [htu]⟩
    have hmax_eq (ω : ℕ → C(unitInterval, ℝ)) :
        processRunningMax Y T ω = processRunningMax gluedWienerProcess u₀ ω := by
      rw [processRunningMax_def, processRunningMax_def]
      change sSup ((fun t ↦ gluedWienerProcess (σSq t).toNNReal ω) '' Icc 0 T) = _
      rw [← Set.image_image (gluedWienerProcess · ω) (fun t ↦ (σSq t).toNNReal) (Icc 0 T), him_eq]
    simp_rw [hmax_eq]
    have hW_inc (s : ℝ≥0) (_ : s ∈ Icc 0 u₀) (t : ℝ≥0) (_ : t ∈ Icc 0 u₀) :
        ∫ ω, (gluedWienerProcess t ω - gluedWienerProcess s ω) ^ 2 ∂stdWienerInfinitePi =
          ((if s ≤ t then t - s else s - t : ℝ≥0) : ℝ) := by
      rw [hW_sq t s, NNReal.dist_eq]
      rcases le_total s t with hst | hts
      · rw [ite_eq_left hst, NNReal.coe_sub hst,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
      · rcases eq_or_lt_of_le hts with rfl | hlt
        · simp
        · rw [ite_eq_right (not_le.mpr hlt), NNReal.coe_sub hlt.le,
            abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hlt.le)), neg_sub]
    have hadd (s t : ℝ≥0) (hst : s ≤ t) : ((t - s : ℝ≥0) : ℝ) + (s : ℝ) = (t : ℝ) := by
      exact_mod_cast tsub_add_cancel_of_le hst
    have hge := debicki_tomanek_subadditive
      isPreBrownianReal_gluedWienerProcess.isGaussianProcess
      (fun t _ ↦ isPreBrownianReal_gluedWienerProcess.integral_eval t)
      (.of_forall fun ω ↦ (continuous_gluedWienerProcess ω).continuousOn)
      (.of_forall gluedWienerProcess_zero)
      (fun u : ℝ≥0 ↦ (u : ℝ)) NNReal.continuous_coe.continuousOn
      (fun _ _ _ _ h ↦ NNReal.coe_le_coe.mpr h) NNReal.coe_zero hW_inc
      (fun s t _ hst _ ↦ (hadd s t hst).ge) hγ
    have hle := debicki_tomanek_superadditive
      isPreBrownianReal_gluedWienerProcess.isGaussianProcess
      (fun t _ ↦ isPreBrownianReal_gluedWienerProcess.integral_eval t)
      (.of_forall fun ω ↦ (continuous_gluedWienerProcess ω).continuousOn)
      (.of_forall gluedWienerProcess_zero)
      (fun u : ℝ≥0 ↦ (u : ℝ)) NNReal.continuous_coe.continuousOn
      (fun _ _ _ _ h ↦ NNReal.coe_le_coe.mpr h) NNReal.coe_zero hW_inc
      (fun s t _ hst _ ↦ (hadd s t hst).le) hγ
    have hcoe : (u₀ : ℝ) = σSq T := Real.coe_toNNReal _ (hσ_nn T (Set.right_mem_Icc.mpr zero_le))
    rw [hcoe] at hge hle
    exact le_antisymm hle hge

/-- **Separable Dębicki–Tomanek lower bound for subadditive increment variance**:
assuming `IsSeparableOn X (Icc 0 T) P` and `∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc 0 T)` instead of
sample-path continuity, subadditivity `σSq t ≤ σSq (t - s) + σSq s` (`0 ≤ s ≤ t ≤ T`) implies
`(σSq T)^(γ/2) * (1 / √π) * 2^(γ/2) * Γ((γ + 1)/2) ≤ E[(processRunningMax X T) ^ γ]` for all
`γ ≥ 0`. -/
theorem debicki_tomanek_subadditive_of_isSeparableOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X (Icc (0 : ℝ≥0) T) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) (σSq : ℝ≥0 → ℝ)
    (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t))
    (hsubadd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq t ≤ σSq (t - s) + σSq s)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) ≤
      ∫ ω, (processRunningMax X T ω) ^ γ ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨hY_gauss, hY_mean, hY_cont, hY0, hdiag, hY_inc, hY_mom⟩ :=
    timeChangedWiener_moment_and_cov hX h0 σSq hσ_cont hσ_mono hσ_0 hvar_inc
  let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess (σSq t).toNNReal ω
  have hY_sep : IsSeparableOn Y (Icc (0 : ℝ≥0) T) stdWienerInfinitePi :=
    isSeparableOn_Icc_of_ae_continuousOn (.of_forall hY_cont)
  have hY_bdd : ∀ᵐ ω ∂stdWienerInfinitePi, BddAbove ((Y · ω) '' Icc (0 : ℝ≥0) T) :=
    .of_forall fun ω ↦ (isCompact_Icc.image_of_continuousOn (hY_cont ω)).bddAbove
  have hinc (s : ℝ≥0) (hs : s ∈ Icc 0 T) (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      ∫ ω, (Y s ω - Y t ω) ^ 2 ∂stdWienerInfinitePi ≤ ∫ ω, (X s ω - X t ω) ^ 2 ∂P := by
    have hX_eq : ∫ ω, (X s ω - X t ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t) := by
      have := hvar_inc s hs t ht
      rwa [show ∫ ω, (X s ω - X t ω) ^ 2 ∂P = ∫ ω, (X t ω - X s ω) ^ 2 ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by ring)]
    rw [hX_eq, hY_inc s hs t ht]
    rcases le_total s t with hst | hts
    · rw [ite_eq_left hst, abs_of_nonneg (sub_nonneg.mpr (hσ_mono hs ht hst))]
      linarith [hsubadd s t zero_le hst ht.2]
    · rcases eq_or_lt_of_le hts with rfl | hlt
      · simp [hσ_0]
      · rw [ite_eq_right (not_le.mpr hlt),
          abs_of_nonpos (sub_nonpos.mpr (hσ_mono ht hs hlt.le)), neg_sub]
        linarith [hsubadd t s zero_le hlt.le hs.2]
  have htail (u : ℝ) :
      stdWienerInfinitePi.real {ω | u < processRunningMax Y T ω} ≤
        P.real {ω | u < processRunningMax X T ω} :=
    slepian_aSBounded hY_gauss hX (fun t _ ↦ hY_mean t) hmean hY_sep hsep hY_bdd hbdd
      (fun t ht ↦ (hdiag t ht).symm) hinc u
  have hY_nn : ∀ᵐ ω ∂stdWienerInfinitePi, 0 ≤ processRunningMax Y T ω :=
    hY_bdd.mono fun ω hω ↦ by
      rw [processRunningMax_def, ← hY0 ω]
      exact le_csSup hω ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hX_nn : ∀ᵐ ω ∂P, 0 ≤ processRunningMax X T ω := by
    filter_upwards [hbdd, h0] with ω hω h0ω
    simp only [Pi.zero_apply] at h0ω
    rw [processRunningMax_def]
    exact h0ω.symm.trans_le (le_csSup hω ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hcmp := rpow_moment_mono_of_tail_le hY_nn hX_nn hγ
    (integrable_processRunningMax_rpow_of_isSeparableOn hY_gauss (fun t _ ↦ hY_mean t)
      hY_sep hY_bdd (.of_forall hY0) hγ)
    (integrable_processRunningMax_rpow_of_isSeparableOn hX hmean hsep hbdd h0 hγ) htail
  exact (hY_mom hγ).symm.trans_le hcmp

/-- **Separable Dębicki–Tomanek upper bound for superadditive increment variance**:
assuming `IsSeparableOn X (Icc 0 T) P` and `∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc 0 T)` instead of
sample-path continuity, superadditivity `σSq (t - s) + σSq s ≤ σSq t` (`0 ≤ s ≤ t ≤ T`) implies
`E[(processRunningMax X T) ^ γ] ≤ (σSq T)^(γ/2) * (1 / √π) * 2^(γ/2) * Γ((γ + 1)/2)` for all
`γ ≥ 0`. -/
theorem debicki_tomanek_superadditive_of_isSeparableOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X (Icc (0 : ℝ≥0) T) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) (σSq : ℝ≥0 → ℝ)
    (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t))
    (hsupadd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq (t - s) + σSq s ≤ σSq t)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ ω, (processRunningMax X T ω) ^ γ ∂P ≤
      (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) := by
  have := hX.isProbabilityMeasure
  obtain ⟨hY_gauss, hY_mean, hY_cont, hY0, hdiag, hY_inc, hY_mom⟩ :=
    timeChangedWiener_moment_and_cov hX h0 σSq hσ_cont hσ_mono hσ_0 hvar_inc
  let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess (σSq t).toNNReal ω
  have hY_sep : IsSeparableOn Y (Icc (0 : ℝ≥0) T) stdWienerInfinitePi :=
    isSeparableOn_Icc_of_ae_continuousOn (.of_forall hY_cont)
  have hY_bdd : ∀ᵐ ω ∂stdWienerInfinitePi, BddAbove ((Y · ω) '' Icc (0 : ℝ≥0) T) :=
    .of_forall fun ω ↦ (isCompact_Icc.image_of_continuousOn (hY_cont ω)).bddAbove
  have hinc (s : ℝ≥0) (hs : s ∈ Icc 0 T) (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂stdWienerInfinitePi := by
    have hX_eq : ∫ ω, (X s ω - X t ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t) := by
      have := hvar_inc s hs t ht
      rwa [show ∫ ω, (X s ω - X t ω) ^ 2 ∂P = ∫ ω, (X t ω - X s ω) ^ 2 ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by ring)]
    rw [hX_eq, hY_inc s hs t ht]
    rcases le_total s t with hst | hts
    · rw [ite_eq_left hst, abs_of_nonneg (sub_nonneg.mpr (hσ_mono hs ht hst))]
      linarith [hsupadd s t zero_le hst ht.2]
    · rcases eq_or_lt_of_le hts with rfl | hlt
      · simp [hσ_0]
      · rw [ite_eq_right (not_le.mpr hlt),
          abs_of_nonpos (sub_nonpos.mpr (hσ_mono ht hs hlt.le)), neg_sub]
        linarith [hsupadd t s zero_le hlt.le hs.2]
  have htail (u : ℝ) :
      P.real {ω | u < processRunningMax X T ω} ≤
        stdWienerInfinitePi.real {ω | u < processRunningMax Y T ω} :=
    slepian_aSBounded hX hY_gauss hmean (fun t _ ↦ hY_mean t) hsep hY_sep hbdd hY_bdd hdiag hinc u
  have hY_nn : ∀ᵐ ω ∂stdWienerInfinitePi, 0 ≤ processRunningMax Y T ω :=
    hY_bdd.mono fun ω hω ↦ by
      rw [processRunningMax_def, ← hY0 ω]
      exact le_csSup hω ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hX_nn : ∀ᵐ ω ∂P, 0 ≤ processRunningMax X T ω := by
    filter_upwards [hbdd, h0] with ω hω h0ω
    simp only [Pi.zero_apply] at h0ω
    rw [processRunningMax_def]
    exact h0ω.symm.trans_le (le_csSup hω ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hcmp := rpow_moment_mono_of_tail_le hX_nn hY_nn hγ
    (integrable_processRunningMax_rpow_of_isSeparableOn hX hmean hsep hbdd h0 hγ)
    (integrable_processRunningMax_rpow_of_isSeparableOn hY_gauss (fun t _ ↦ hY_mean t)
      hY_sep hY_bdd (.of_forall hY0) hγ) htail
  exact hcmp.trans_eq (hY_mom hγ)

/-- **Combined separable Dębicki–Tomanek moment bounds**: subadditive lower bound and
superadditive upper bound for any centered Gaussian process separable and a.s. bounded above on
`[0, T]` with `X 0 =ᵐ[P] 0`, stationary-increment variance `σSq`, and continuous strictly
increasing `σSq` on `[0, T]` (`σSq 0 = 0`), without requiring continuous sample paths. -/
theorem debicki_tomanek_of_isSeparableOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X (Icc (0 : ℝ≥0) T) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) (σSq : ℝ≥0 → ℝ)
    (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_strict : StrictMonoOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq t ≤ σSq (t - s) + σSq s) →
      (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) ≤
        ∫ ω, (processRunningMax X T ω) ^ γ ∂P) ∧
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq (t - s) + σSq s ≤ σSq t) →
      ∫ ω, (processRunningMax X T ω) ^ γ ∂P ≤
        (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2)) :=
  ⟨fun hsub ↦ debicki_tomanek_subadditive_of_isSeparableOn hX hmean hsep hbdd h0 σSq hσ_cont
      hσ_strict.monotoneOn hσ_0 hvar_inc hsub hγ,
   fun hsup ↦ debicki_tomanek_superadditive_of_isSeparableOn hX hmean hsep hbdd h0 σSq hσ_cont
      hσ_strict.monotoneOn hσ_0 hvar_inc hsup hγ⟩

/-- **Separable Dębicki–Tomanek moment bounds under law-stationary increments**: for a centered
Gaussian process separable and a.s. bounded above on `[0, T]` with `X 0 =ᵐ[P] 0`, stationary
increments `HasLaw (X t - X s) (P.map (X (t - s))) P` (`s ≤ t`), and continuous strictly
increasing variance function `t ↦ ∫ (X_t)^2 dP` on `[0, T]`. -/
theorem debicki_tomanek_of_hasLaw_sub_isSeparableOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hsep : IsSeparableOn X (Icc (0 : ℝ≥0) T) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω ↦ X t ω - X s ω) (P.map (X (t - s))) P)
    (hσ_cont : ContinuousOn (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) (Icc (0 : ℝ≥0) T))
    (hσ_strict : StrictMonoOn (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) (Icc (0 : ℝ≥0) T))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let σSq : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq t ≤ σSq (t - s) + σSq s) →
      (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) ≤
        ∫ ω, (processRunningMax X T ω) ^ γ ∂P) ∧
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq (t - s) + σSq s ≤ σSq t) →
      ∫ ω, (processRunningMax X T ω) ^ γ ∂P ≤
        (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2)) := by
  let σSq : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P
  have hσ_0 : σSq 0 = 0 := by
    dsimp [σSq]
    rw [integral_congr_ae (h0.mono fun ω hω ↦ by
      simp only [Pi.zero_apply] at hω; rw [hω, zero_pow two_ne_zero])]
    change ∫ _ω : Ω, (0 : ℝ) ∂P = 0
    simp
  have hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t) := by
    intro s _ t _
    rcases le_total s t with hst | hts
    · rw [ite_eq_left hst]
      have hl := (hstat s t hst).integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
      have hr := integral_map (hX.hasGaussianLaw_eval (t - s)).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable (f := fun x : ℝ ↦ x ^ 2)
      exact hl.trans hr
    · rcases eq_or_lt_of_le hts with rfl | hlt
      · simp [hσ_0]
      · rw [ite_eq_right (not_le.mpr hlt),
          show ∫ ω, (X t ω - X s ω) ^ 2 ∂P = ∫ ω, (X s ω - X t ω) ^ 2 ∂P from
            integral_congr_ae (.of_forall fun ω ↦ by ring)]
        have hl := (hstat t s hts).integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
        have hr := integral_map (hX.hasGaussianLaw_eval (s - t)).aemeasurable
          (measurable_id.pow_const 2).aestronglyMeasurable (f := fun x : ℝ ↦ x ^ 2)
        exact hl.trans hr
  exact debicki_tomanek_of_isSeparableOn hX hmean hsep hbdd h0 σSq hσ_cont hσ_strict hσ_0
    hvar_inc hγ

end SeparableDebickiTomanek

/-! ### 7. Sharpness of Separability: Non-Separable Gaussian Counterexample -/

section NonSeparableCounterexample

/-- **Sharpness of `IsSeparableOn` for Borell–TIS and Slepian inequalities**:
on `(ℝ, gaussianReal 0 1)` at horizon `T = 1`, there exist a non-separable centered Gaussian
process `X` and a continuous centered Gaussian process `Y` whose sample paths are everywhere
bounded above on `[0, 1]`, with identical unit marginal variances (`σ_1^2 = 1`) and zero increment
variances, such that `processRunningMax X 1` is integrable yet violates both the Borell–TIS tail
bound (at `u = 9 > E[processRunningMax X 1]`) and Slepian's inequality against `Y` (at `lam = 1`).
-/
theorem exists_nonseparable_isGaussianProcess_not_borell_slepian :
    let P := gaussianReal 0 1
    ∃ (X Y : ℝ≥0 → ℝ → ℝ),
      IsGaussianProcess X P ∧ IsGaussianProcess Y P ∧
      (∀ t ∈ Icc (0 : ℝ≥0) 1, ∫ ω, X t ω ∂P = 0) ∧
      (∀ t ∈ Icc (0 : ℝ≥0) 1, ∫ ω, Y t ω ∂P = 0) ∧
      (∀ ω, Continuous (Y · ω)) ∧
      IsSeparableOn Y (Icc (0 : ℝ≥0) 1) P ∧
      ¬ IsSeparableOn X (Icc (0 : ℝ≥0) 1) P ∧
      (∀ ω, BddAbove ((X · ω) '' Icc (0 : ℝ≥0) 1)) ∧
      (∀ ω, BddAbove ((Y · ω) '' Icc (0 : ℝ≥0) 1)) ∧
      (∀ t ∈ Icc (0 : ℝ≥0) 1, ∫ ω, (X t ω) ^ 2 ∂P = 1) ∧
      (∀ t ∈ Icc (0 : ℝ≥0) 1, ∫ ω, (X t ω) ^ 2 ∂P = ∫ ω, (Y t ω) ^ 2 ∂P) ∧
      (∀ s ∈ Icc (0 : ℝ≥0) 1, ∀ t ∈ Icc (0 : ℝ≥0) 1,
        ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P) ∧
      sSup ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) 1) = 1 ∧
      Integrable (processRunningMax X 1) P ∧
      ∫ ω, processRunningMax X 1 ω ∂P < 9 ∧
      Real.exp (-(9 - ∫ ω, processRunningMax X 1 ω ∂P) ^ 2 /
          (2 * sSup ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) 1))) <
        P.real {ω | (9 : ℝ) < processRunningMax X 1 ω} ∧
      P.real {ω | (1 : ℝ) < processRunningMax Y 1 ω} <
        P.real {ω | (1 : ℝ) < processRunningMax X 1 ω} := by
  classical
  dsimp only
  let P : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  let Y : ℝ≥0 → ℝ → ℝ := fun _ ω ↦ ω
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ ω + if (t : ℝ) = ω ∧ ω ∈ Ioc (0 : ℝ) 1 then 10 else 0
  have hY_gauss : IsGaussianProcess Y P :=
    ⟨fun I ↦ (IsGaussian.hasGaussianLaw_id (μ := P)).map
      (ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id ℝ ℝ)⟩
  have hXY_ae (t : ℝ≥0) : Y t =ᵐ[P] X t := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (t := {(t : ℝ)}) (fun ω hω ↦ ?_) (measure_singleton _)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Y, X] at hω ⊢
    by_contra hne
    exact hω (by rw [ite_eq_right fun h ↦ hne h.1.symm, add_zero])
  have hX_gauss : IsGaussianProcess X P := hY_gauss.congr hXY_ae
  have hY_mean (t : ℝ≥0) : ∫ ω, Y t ω ∂P = 0 := by simp [Y, P]
  have hX_mean (t : ℝ≥0) : ∫ ω, X t ω ∂P = 0 :=
    (integral_congr_ae (hXY_ae t).symm).trans (hY_mean t)
  have hY_sq (t : ℝ≥0) : ∫ ω, (Y t ω) ^ 2 ∂P = 1 := by
    simpa [Y, P] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hX_sq (t : ℝ≥0) : ∫ ω, (X t ω) ^ 2 ∂P = 1 :=
    (integral_congr_ae ((hXY_ae t).symm.mono fun ω hω ↦ by rw [hω])).trans (hY_sq t)
  have hinc_zero (s t : ℝ≥0) : ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P := by
    have hae : (fun ω ↦ (X s ω - X t ω) ^ 2) =ᵐ[P] fun ω ↦ (Y s ω - Y t ω) ^ 2 := by
      filter_upwards [(hXY_ae s).symm, (hXY_ae t).symm] with ω hs ht
      rw [hs, ht]
    exact (integral_congr_ae hae).le
  have hsSup_var : sSup ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) 1) = 1 := by
    have him : ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) 1) = {1} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨t, _, hty⟩ ↦ hty ▸ hX_sq t, fun hy ↦ ⟨0, ⟨le_rfl, zero_le⟩, hy ▸ hX_sq 0⟩⟩
    rw [him, csSup_singleton]
  have hY_bdd (ω : ℝ) : BddAbove ((Y · ω) '' Icc (0 : ℝ≥0) 1) :=
    ⟨ω, fun _ ⟨_, _, hy⟩ ↦ hy.symm.le⟩
  have hX_bdd (ω : ℝ) : BddAbove ((X · ω) '' Icc (0 : ℝ≥0) 1) := by
    refine ⟨ω + 10, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only [X]; split_ifs <;> linarith
  have hY_max (ω : ℝ) : processRunningMax Y 1 ω = ω := by
    rw [processRunningMax_def]
    have him : (Y · ω) '' Icc (0 : ℝ≥0) 1 = {ω} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff, Y]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le⟩, h.symm⟩⟩
    rw [him, csSup_singleton]
  have hX_max (ω : ℝ) :
      processRunningMax X 1 ω = ω + (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (10 : ℝ)) ω := by
    rw [processRunningMax_def]
    by_cases hω : ω ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hω]
      refine le_antisymm (csSup_le ⟨X 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_) ?_
      · rintro _ ⟨t, _, rfl⟩; dsimp only [X]; split_ifs <;> linarith
      · let t₀ : ℝ≥0 := ⟨ω, hω.1.le⟩
        have ht₀ : t₀ ∈ Icc (0 : ℝ≥0) 1 := ⟨zero_le, NNReal.coe_le_coe.mp hω.2⟩
        have hval : X t₀ ω = ω + 10 := by
          dsimp only [X, t₀]; rw [ite_eq_left ⟨rfl, hω⟩]
        exact hval ▸ le_csSup (hX_bdd ω) ⟨t₀, ht₀, rfl⟩
    · rw [Set.indicator_of_notMem hω, add_zero]
      have him : (X · ω) '' Icc (0 : ℝ≥0) 1 = {ω} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨fun ⟨t, _, hty⟩ ↦ ?_, fun hy ↦ ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩⟩
        · rw [← hty]; dsimp only [X]; rw [ite_eq_right fun h ↦ hω h.2, add_zero]
        · rw [hy]; dsimp only [X]; rw [ite_eq_right fun h ↦ hω h.2, add_zero]
      rw [him, csSup_singleton]
  have hid_int : Integrable (fun ω : ℝ ↦ ω) P := (hY_gauss.hasGaussianLaw_eval 0).integrable
  have hind_int : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ (10 : ℝ))) P :=
    (integrable_const (10 : ℝ)).indicator measurableSet_Ioc
  have hX_max_int : Integrable (processRunningMax X 1) P := by
    rw [funext hX_max]
    exact hid_int.add hind_int
  have hIoc_eq : P.real (Ioc (0 : ℝ) 1) = 1 / 2 - ProbabilityTheory.gaussianQ 1 := by
    have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    have hadd : P.real (Ioc (0 : ℝ) 1) + P.real (Ioi 1) = P.real (Ioi 0) := by
      rw [← measureReal_union hdisj measurableSet_Ioi, hunion]
    rw [← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi 1,
      ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi 0,
      ProbabilityTheory.gaussianQ_zero] at hadd
    linarith
  have hq1_pos : 0 < ProbabilityTheory.gaussianQ 1 := ProbabilityTheory.gaussianQ_pos 1
  have hq1_le : ProbabilityTheory.gaussianQ 1 ≤ 1 / 3 := by
    have hc := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 1) zero_le_one
    have he_pos : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_le : Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ 2 / 3 := by
      rw [show -(1 : ℝ) ^ 2 / 2 = (-1 / 2 : ℝ) by norm_num]
      nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
    linarith
  have hp_ge : 1 / 6 ≤ P.real (Ioc (0 : ℝ) 1) := by linarith
  have hp_lt : P.real (Ioc (0 : ℝ) 1) < 1 / 2 := by linarith
  have hX_max_mean : ∫ ω, processRunningMax X 1 ω ∂P = 10 * P.real (Ioc (0 : ℝ) 1) := by
    rw [funext hX_max, integral_add hid_int hind_int, hY_mean 0,
      zero_add, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
  have hmean_lt_9 : ∫ ω, processRunningMax X 1 ω ∂P < 9 := by linarith
  have hexp_lt_tail :
      Real.exp (-(9 - ∫ ω, processRunningMax X 1 ω ∂P) ^ 2 /
          (2 * sSup ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) 1))) <
        P.real {ω | (9 : ℝ) < processRunningMax X 1 ω} := by
    rw [hsSup_var]
    have hexp_lt :
        Real.exp (-(9 - ∫ ω, processRunningMax X 1 ω ∂P) ^ 2 / (2 * 1)) < 1 / 6 := by
      have hsub_gt : 4 < 9 - ∫ ω, processRunningMax X 1 ω ∂P := by linarith
      have harg_lt : -(9 - ∫ ω, processRunningMax X 1 ω ∂P) ^ 2 / (2 * 1) < -8 := by nlinarith
      have hexp8_ge : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      have hprod8 : Real.exp (-8 : ℝ) * Real.exp 8 = 1 := by rw [← Real.exp_add]; norm_num
      have hexp_neg8 : Real.exp (-8 : ℝ) < 1 / 6 := by nlinarith [Real.exp_pos (-8 : ℝ)]
      exact (Real.exp_lt_exp.mpr harg_lt).trans hexp_neg8
    have htail_ge : P.real (Ioc (0 : ℝ) 1) ≤ P.real {ω | (9 : ℝ) < processRunningMax X 1 ω} :=
      measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, hX_max, Set.indicator_of_mem hω]
        linarith [hω.1]
    exact hexp_lt.trans_le (hp_ge.trans htail_ge)
  have hslep_fail :
      P.real {ω | (1 : ℝ) < processRunningMax Y 1 ω} <
        P.real {ω | (1 : ℝ) < processRunningMax X 1 ω} := by
    have hY_tail : P.real {ω | (1 : ℝ) < processRunningMax Y 1 ω} =
        ProbabilityTheory.gaussianQ 1 := by
      simp_rw [hY_max]
      exact (ProbabilityTheory.gaussianQ_eq_measureReal_Ioi 1).symm
    have hX_tail_ge : (1 / 2 : ℝ) ≤ P.real {ω | (1 : ℝ) < processRunningMax X 1 ω} := by
      have hsub : Ioi (0 : ℝ) ⊆ {ω | (1 : ℝ) < processRunningMax X 1 ω} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, hX_max]
        by_cases hle : ω ≤ 1
        · rw [Set.indicator_of_mem (⟨hω, hle⟩ : ω ∈ Ioc (0 : ℝ) 1)]
          linarith [Set.mem_Ioi.mp hω]
        · push Not at hle
          rw [Set.indicator_of_notMem (fun h : ω ∈ Ioc (0 : ℝ) 1 ↦ not_le_of_gt hle h.2)]
          linarith
      calc (1 / 2 : ℝ) = ProbabilityTheory.gaussianQ 0 := ProbabilityTheory.gaussianQ_zero.symm
        _ = P.real (Ioi 0) := ProbabilityTheory.gaussianQ_eq_measureReal_Ioi 0
        _ ≤ P.real {ω | (1 : ℝ) < processRunningMax X 1 ω} := measureReal_mono hsub
    linarith
  have hY_cont (ω : ℝ) : Continuous (Y · ω) := continuous_const
  have hY_sep : IsSeparableOn Y (Icc (0 : ℝ≥0) 1) P :=
    isSeparableOn_Icc_of_ae_continuousOn (.of_forall fun ω ↦ (hY_cont ω).continuousOn)
  have hX_not_sep : ¬ IsSeparableOn X (Icc (0 : ℝ≥0) 1) P := fun hsep ↦ by
    have hbt := (borell_tis_aSBounded hX_gauss (fun t _ ↦ hX_mean t) hsep
      (.of_forall hX_bdd)).2.2 9 hmean_lt_9
    linarith
  exact ⟨X, Y, hX_gauss, hY_gauss, fun t _ ↦ hX_mean t, fun t _ ↦ hY_mean t, hY_cont, hY_sep,
    hX_not_sep, hX_bdd, hY_bdd, fun t _ ↦ hX_sq t, fun t _ ↦ (hX_sq t).trans (hY_sq t).symm,
    fun s _ t _ ↦ hinc_zero s t, hsSup_var, hX_max_int, hmean_lt_9, hexp_lt_tail, hslep_fail⟩

end NonSeparableCounterexample

end Papers.arxiv_2408_08240
