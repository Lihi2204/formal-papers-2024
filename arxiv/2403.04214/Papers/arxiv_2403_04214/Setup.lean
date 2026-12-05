module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Wada, "Exponential decay property
   for eigenfunctions of quantum walks", arXiv:2403.04214 (v1),
   https://arxiv.org/abs/2403.04214. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus

import PaperLib.Analysis.NormaloidOperator.IsolatedEigenvalue
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Finite Propagation, Spectral Gap, and Asymptotic Lower Spectral Bounds

This module formalizes the foundational definitions and asymptotic spectral gap lemma of Section 2
of Kazuyuki Wada, "Exponential decay property for eigenfunctions of quantum walks"
(`arXiv:2403.04214v1`, Section 2):

* Finite propagation of a bounded operator `U` with respect to an unbounded self-adjoint operator
  `S` (`FinitelyPropagatesAt`, `FinitelyPropagates`).
* The spectral gap `spectralGap` (`Metric.infEdist` to `essentialSpectrum ℂ U`, avoiding
  finite-dimensional totalization degeneracy when the essential spectrum is empty) and its real
  counterpart `spectralDist` (`Metric.infDist`).
* The asymptotic lower bound (`norm_sub_smul_ge_of_proj_Ico_eq_zero` and
  `norm_sub_smul_ge_of_proj_Ico_eq_zero_dist`) for vectors supported outside `[0, R)`.

## Main declarations

* `Papers.«arxiv-2403.04214».FinitelyPropagatesAt`
* `Papers.«arxiv-2403.04214».FinitelyPropagates`
* `Papers.«arxiv-2403.04214».spectralGap`
* `Papers.«arxiv-2403.04214».spectralDist`
* `Papers.«arxiv-2403.04214».norm_sub_smul_ge_of_proj_Ico_eq_zero`
* `Papers.«arxiv-2403.04214».norm_sub_smul_ge_of_proj_Ico_eq_zero_dist`

## Source correspondence

Corresponds to `ExpdecayQW2.tex` (`arXiv:2403.04214v1`,
Section 2, lines 146–201): `\label{Def:propagate}`, `\label{Ass:main}`, `d(\lambda)`, and
`\label{Lem:spec}`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set ContinuousLinearMap TauCeti
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2403_04214

section FinitePropagation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `U` **finitely propagates at step `b`** with respect to a self-adjoint operator `S` if
`0 < b` and for every `R₁ < R₂`, `U` maps the spectral subspace `Ran E_S([R₁, R₂))` into
`Ran E_S([R₁ - b, R₂ + b))`. -/
def FinitelyPropagatesAt (U : H →L[ℂ] H) (S : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S)
    (b : ℝ) : Prop :=
  0 < b ∧ ∀ ⦃R₁ R₂ : ℝ⦄, R₁ < R₂ →
    ∀ ψ ∈ ((S.spectralPVM hS).proj (Set.Ico R₁ R₂) measurableSet_Ico).range,
      U ψ ∈ ((S.spectralPVM hS).proj (Set.Ico (R₁ - b) (R₂ + b)) measurableSet_Ico).range

/-- Definitional unfolding of `FinitelyPropagatesAt`. -/
theorem finitelyPropagatesAt_def (U : H →L[ℂ] H) (S : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S)
    (b : ℝ) :
    FinitelyPropagatesAt U S hS b ↔
      0 < b ∧ ∀ ⦃R₁ R₂ : ℝ⦄, R₁ < R₂ →
        ∀ ψ ∈ ((S.spectralPVM hS).proj (Set.Ico R₁ R₂) measurableSet_Ico).range,
          U ψ ∈ ((S.spectralPVM hS).proj (Set.Ico (R₁ - b) (R₂ + b)) measurableSet_Ico).range :=
  Iff.rfl

/-- Characterization of `FinitelyPropagatesAt`. -/
@[simp, grind =]
theorem finitelyPropagatesAt_iff {U : H →L[ℂ] H} {S : H →ₗ.[ℂ] H} {hS : IsSelfAdjoint S}
    {b : ℝ} :
    FinitelyPropagatesAt U S hS b ↔
      0 < b ∧ ∀ ⦃R₁ R₂ : ℝ⦄, R₁ < R₂ →
        ∀ ψ ∈ ((S.spectralPVM hS).proj (Set.Ico R₁ R₂) measurableSet_Ico).range,
          U ψ ∈ ((S.spectralPVM hS).proj (Set.Ico (R₁ - b) (R₂ + b)) measurableSet_Ico).range :=
  Iff.rfl

/-- `U` **finitely propagates** with respect to `S` if there exists `b > 0` such that
`FinitelyPropagatesAt U S hS b` holds. -/
def FinitelyPropagates (U : H →L[ℂ] H) (S : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S) : Prop :=
  ∃ b : ℝ, FinitelyPropagatesAt U S hS b

/-- Definitional unfolding of `FinitelyPropagates`. -/
theorem finitelyPropagates_def (U : H →L[ℂ] H) (S : H →ₗ.[ℂ] H) (hS : IsSelfAdjoint S) :
    FinitelyPropagates U S hS ↔ ∃ b : ℝ, FinitelyPropagatesAt U S hS b :=
  Iff.rfl

/-- Characterization of `FinitelyPropagates`. -/
@[simp, grind =]
theorem finitelyPropagates_iff {U : H →L[ℂ] H} {S : H →ₗ.[ℂ] H} {hS : IsSelfAdjoint S} :
    FinitelyPropagates U S hS ↔ ∃ b : ℝ, FinitelyPropagatesAt U S hS b :=
  Iff.rfl

private lemma pvm_proj_range_mono (P : ProjValMeasure ℝ H)
    {S T : Set ℝ} (hST : S ⊆ T) (hS : MeasurableSet S) (hT : MeasurableSet T)
    {v : H} (hv : v ∈ (P.proj S hS).range) : v ∈ (P.proj T hT).range := by
  obtain ⟨x, rfl⟩ := hv
  have hmul : P.proj T hT * P.proj S hS = P.proj S hS := by
    rw [← P.integral_indicator hT, ← P.integral_indicator hS, ← map_mul]
    congr 1
    ext r
    by_cases hr : r ∈ S
    · simp [hr, hST hr]
    · simp [hr]
  exact ⟨P.proj S hS x, by
    change (P.proj T hT * P.proj S hS) x = P.proj S hS x
    rw [hmul]⟩

/-- For a nonnegative self-adjoint operator `A`, checking finite propagation on nonnegative
intervals `0 ≤ R₁ < R₂` suffices for `FinitelyPropagatesAt U A hA b`. -/
theorem finitelyPropagatesAt_of_nonneg {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) {b : ℝ} (hb : 0 < b)
    (hnonneg : ∀ ⦃R₁ R₂ : ℝ⦄, 0 ≤ R₁ → R₁ < R₂ →
      ∀ ψ ∈ ((A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico).range,
        U ψ ∈ ((A.spectralPVM hA).proj (Set.Ico (R₁ - b) (R₂ + b)) measurableSet_Ico).range) :
    FinitelyPropagatesAt U A hA b := by
  refine ⟨hb, fun R₁ R₂ hR ψ hψ ↦ ?_⟩
  by_cases hR₁ : 0 ≤ R₁
  · exact hnonneg hR₁ hR ψ hψ
  · have hlt : R₁ < 0 := not_le.mp hR₁
    by_cases hR₂ : R₂ ≤ 0
    · have hsub : Set.Ico R₁ R₂ ⊆ Set.Iio 0 := fun r hr ↦ lt_of_lt_of_le hr.2 hR₂
      have hP0 : (A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico = 0 :=
        (A.spectralPVM hA).proj_eq_zero_of_subset hsub measurableSet_Ico measurableSet_Iio
          (hA_nn.spectralPVM_proj_Iio_zero hA)
      have hψ0 : ψ = 0 := by
        obtain ⟨x, rfl⟩ := hψ
        simp [hP0]
      rw [hψ0, map_zero]
      exact Submodule.zero_mem _
    · have hR₂_pos : 0 < R₂ := not_le.mp hR₂
      have hsplit : Set.Ico R₁ R₂ = (Set.Ico R₁ 0) ∪ (Set.Ico 0 R₂) := by
        ext r; simp only [Set.mem_Ico, Set.mem_union]; constructor
        · intro ⟨hr1, hr2⟩; by_cases hr0 : r < 0
          · exact Or.inl ⟨hr1, hr0⟩
          · exact Or.inr ⟨not_lt.mp hr0, hr2⟩
        · rintro (⟨hr1, hr0⟩ | ⟨hr0, hr2⟩)
          · exact ⟨hr1, hr0.trans hR₂_pos⟩
          · exact ⟨hlt.le.trans hr0, hr2⟩
      have hdisj : Disjoint (Set.Ico R₁ 0) (Set.Ico 0 R₂) :=
        Set.disjoint_left.mpr fun r hr1 hr2 ↦ not_lt.mpr hr2.1 hr1.2
      have hP_neg : (A.spectralPVM hA).proj (Set.Ico R₁ 0) measurableSet_Ico = 0 :=
        (A.spectralPVM hA).proj_eq_zero_of_subset (fun r hr ↦ (Set.mem_Ico.mp hr).2)
          measurableSet_Ico measurableSet_Iio (hA_nn.spectralPVM_proj_Iio_zero hA)
      have hPeq : (A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico =
          (A.spectralPVM hA).proj (Set.Ico 0 R₂) measurableSet_Ico := by
        rw [(A.spectralPVM hA).proj_congr hsplit measurableSet_Ico
          (measurableSet_Ico.union measurableSet_Ico),
          (A.spectralPVM hA).proj_union measurableSet_Ico measurableSet_Ico hdisj, hP_neg,
          zero_add]
      have hψ' : ψ ∈ ((A.spectralPVM hA).proj (Set.Ico 0 R₂) measurableSet_Ico).range := by
        simpa [hPeq] using hψ
      have hUψ := hnonneg le_rfl hR₂_pos ψ hψ'
      exact pvm_proj_range_mono (A.spectralPVM hA)
        (Set.Ico_subset_Ico (by linarith) le_rfl) measurableSet_Ico measurableSet_Ico hUψ

end FinitePropagation

section SpectralGapDefs

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]

/-- Extended-real spectral gap `Metric.infEDist lam (essentialSpectrum ℂ U)`, which equals `⊤`
when `essentialSpectrum ℂ U` is empty (e.g. in finite dimensions) and agrees with
`ENNReal.ofReal (spectralDist U lam)` whenever `essentialSpectrum ℂ U` is nonempty. -/
def spectralGap (U : E →L[ℂ] E) (lam : ℂ) : ℝ≥0∞ :=
  Metric.infEDist lam (essentialSpectrum ℂ U)

/-- Definitional unfolding of `spectralGap`. -/
theorem spectralGap_def (U : E →L[ℂ] E) (lam : ℂ) :
    spectralGap U lam = Metric.infEDist lam (essentialSpectrum ℂ U) :=
  (rfl)

/-- Real-valued spectral distance `dist(lam, σ_ess(U))` (`0` if `σ_ess(U) = ∅`). -/
def spectralDist (U : E →L[ℂ] E) (lam : ℂ) : ℝ :=
  Metric.infDist lam (essentialSpectrum ℂ U)

/-- Definitional unfolding of `spectralDist`. -/
theorem spectralDist_def (U : E →L[ℂ] E) (lam : ℂ) :
    spectralDist U lam = Metric.infDist lam (essentialSpectrum ℂ U) :=
  (rfl)

/-- When `essentialSpectrum ℂ U` is nonempty, `ENNReal.ofReal (spectralDist U lam)` equals
`spectralGap U lam`. -/
theorem ofReal_spectralDist_eq_spectralGap {U : E →L[ℂ] E}
    (hne : (essentialSpectrum ℂ U).Nonempty) (lam : ℂ) :
    ENNReal.ofReal (spectralDist U lam) = spectralGap U lam := by
  rw [spectralDist_def, spectralGap_def, Metric.infDist,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]

end SpectralGapDefs

section SpectralGapPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On a complex Banach space, every `lam ∈ discreteSpectrum ℂ U` has strictly positive
`spectralGap U lam`. -/
theorem spectralGap_pos_of_mem_discreteSpectrum {U : E →L[ℂ] E} {lam : ℂ}
    (hlam : lam ∈ discreteSpectrum ℂ U) : 0 < spectralGap U lam := by
  rw [spectralGap_def, Metric.infEDist_pos_iff_notMem_closure,
    (isCompact_essentialSpectrum U).isClosed.closure_eq]
  exact ((mem_discreteSpectrum_iff).mp hlam).2

/-- When `essentialSpectrum ℂ U` is nonempty on a complex Banach space, every
`lam ∈ discreteSpectrum ℂ U` has strictly positive `spectralDist U lam`. -/
theorem spectralDist_pos_of_mem_discreteSpectrum {U : E →L[ℂ] E}
    (hne : (essentialSpectrum ℂ U).Nonempty) {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ U) :
    0 < spectralDist U lam := by
  rw [spectralDist_def]
  exact ((isCompact_essentialSpectrum U).isClosed.notMem_iff_infDist_pos hne).mp
    ((mem_discreteSpectrum_iff).mp hlam).2

end SpectralGapPos

section SpectralGapLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarNormal_sub_smul {T : H →L[ℂ] H} (hT : IsStarNormal T) (μ : ℂ) :
    IsStarNormal (T - μ • (1 : H →L[ℂ] H)) := by
  refine ⟨?_⟩
  rw [star_sub, star_smul, star_one]
  exact (hT.star_comm_self.sub_right ((Commute.one_right _).smul_right μ)).sub_left
    (((Commute.one_left T).sub_right ((Commute.one_right _).smul_right μ)).smul_left (star μ))

private lemma weylSpectrum_eq_essentialSpectrum_of_isStarNormal {T : H →L[ℂ] H}
    (hT : IsStarNormal T) : weylSpectrum ℂ T = essentialSpectrum ℂ T := by
  refine Subset.antisymm ?_ (essentialSpectrum_subset_weylSpectrum T)
  intro μ hμ
  rw [mem_weylSpectrum_iff] at hμ
  rw [mem_essentialSpectrum_iff]
  intro hF
  apply hμ
  rw [isWeyl_iff]
  refine ⟨hF, ?_⟩
  set S : H →L[ℂ] H := T - μ • (1 : H →L[ℂ] H)
  have hS_norm : IsStarNormal S := isStarNormal_sub_smul hT μ
  have hker_eq : (adjoint S).ker = S.ker := IsStarNormal.ker_adjoint_eq_ker hS_norm
  have hfin_ker : FiniteDimensional ℂ S.ker := hF.finite_ker
  have hfin_coker : FiniteDimensional ℂ (H ⧸ LinearMap.range (S : H →ₗ[ℂ] H)) := hF.finite_coker
  have hfin_eq : Module.finrank ℂ (H ⧸ LinearMap.range (S : H →ₗ[ℂ] H)) =
      Module.finrank ℂ S.ker := by
    have heqv := (S.cokerEquivKerAdjoint hF.isClosed_range).toLinearEquiv
    rw [heqv.finrank_eq, hker_eq]
  rw [S.index_eq_finrank_sub, hfin_eq, sub_self]

private lemma sdiff_essentialSpectrum_eq_isolatedFiniteEigenvalues_of_isStarNormal
    {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    spectrum ℂ T \ essentialSpectrum ℂ T = isolatedFiniteEigenvalues ℂ T := by
  rw [← weylSpectrum_eq_essentialSpectrum_of_isStarNormal hT]
  exact hT.isQuasinormal.isHyponormal.sdiff_weylSpectrum_eq_isolatedFiniteEigenvalues

private lemma proj_singleton_range_le_ker {T : H →L[ℂ] H} [hT : IsStarNormal T]
    (μ : spectrum ℂ T) :
    (T.spectralPVM.proj {μ} (measurableSet_singleton μ)).range ≤
      (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  let idC : BoundedBorelFunction (spectrum ℂ T) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  have hprod : (T - (μ : ℂ) • (1 : H →L[ℂ] H)) *
      T.spectralPVM.proj {μ} (measurableSet_singleton μ) = 0 := by
    rw [show T - (μ : ℂ) • (1 : H →L[ℂ] H) =
          T.spectralPVM.integral (idC - algebraMap ℂ _ (μ : ℂ)) by
        rw [map_sub, T.integral_spectralPVM, T.borelCalculus_restrict_id,
          Algebra.algebraMap_eq_smul_one, map_smul, map_one, ContinuousLinearMap.one_def],
      ← T.spectralPVM.integral_indicator (measurableSet_singleton μ), ← map_mul,
      show (idC - algebraMap ℂ _ (μ : ℂ)) *
          BoundedBorelFunction.indicator {μ} (measurableSet_singleton μ) 1 = 0 by
        ext ν; by_cases hν : ν = μ
        · subst hν; simp [idC, Algebra.algebraMap_eq_smul_one]
        · simp [hν],
      map_zero]
  exact congrArg (fun M : H →L[ℂ] H ↦ M x) hprod

private lemma finiteDimensional_range_proj_of_disjoint_essentialSpectrum
    {T : H →L[ℂ] H} (hT : IsStarNormal T) {X : Set (spectrum ℂ T)}
    (hX_closed : IsClosed X) (hX_ess : ∀ μ ∈ X, (μ : ℂ) ∉ essentialSpectrum ℂ T) :
    X.Finite ∧ FiniteDimensional ℂ (T.spectralPVM.proj X hX_closed.measurableSet).range := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  have hX_compact : IsCompact X := hX_closed.isCompact
  have hX_iso : ∀ μ ∈ X, (μ : ℂ) ∈ isolatedFiniteEigenvalues ℂ T := fun μ hμ ↦ by
    rw [← sdiff_essentialSpectrum_eq_isolatedFiniteEigenvalues_of_isStarNormal hT]
    exact ⟨μ.2, hX_ess μ hμ⟩
  have hX_disc_top : DiscreteTopology X := discreteTopology_of_noAccPts fun μ hμ hacc ↦ by
    have hiso := (hX_iso μ hμ).2.1
    apply hiso
    rw [accPt_iff_frequently] at hacc ⊢
    intro V
    have hV' : ∀ᶠ (y : ↥(spectrum ℂ T)) in 𝓝 μ,
        ¬ ((y : ℂ) ≠ (μ : ℂ) ∧ (y : ℂ) ∈ spectrum ℂ T) :=
      continuous_subtype_val.continuousAt.eventually V
    obtain ⟨ν, ⟨hν_ne, _⟩, hnot⟩ := (hacc.and_eventually hV').exists
    exact hnot ⟨Subtype.coe_ne_coe.mpr hν_ne, ν.2⟩
  have hX_fin : X.Finite := hX_compact.finite hX_disc_top.isDiscrete
  refine ⟨hX_fin, ?_⟩
  let Sfin : Finset (spectrum ℂ T) := hX_fin.toFinset
  have hSfin_eq : (Sfin : Set (spectrum ℂ T)) = X := hX_fin.coe_toFinset
  have hproj_sum : T.spectralPVM.proj X hX_closed.measurableSet =
      ∑ μ ∈ Sfin, T.spectralPVM.proj {μ} (measurableSet_singleton μ) := by
    have hsum_set : ∀ (F : Finset (spectrum ℂ T)),
        T.spectralPVM.proj (F : Set (spectrum ℂ T)) F.measurableSet =
          ∑ μ ∈ F, T.spectralPVM.proj {μ} (measurableSet_singleton μ) := by
      intro F
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have hdisj : Disjoint ({a} : Set (spectrum ℂ T)) (s : Set (spectrum ℂ T)) :=
          Set.disjoint_singleton_left.mpr has
        have hcongr := T.spectralPVM.proj_congr (by rw [Finset.coe_insert, Set.insert_eq])
          (insert a s).measurableSet ((measurableSet_singleton a).union s.measurableSet)
        rw [hcongr, T.spectralPVM.proj_union (measurableSet_singleton a) s.measurableSet hdisj,
          ih, Finset.sum_insert has]
    rw [← hsum_set Sfin]
    exact T.spectralPVM.proj_congr hSfin_eq.symm hX_closed.measurableSet Sfin.measurableSet
  let Ssub : Sfin → Submodule ℂ H :=
    fun μ ↦ (T.spectralPVM.proj {μ.1} (measurableSet_singleton μ.1)).range
  have hle_sup : (T.spectralPVM.proj X hX_closed.measurableSet).range ≤ ⨆ μ : Sfin, Ssub μ := by
    rintro _ ⟨x, rfl⟩
    change (T.spectralPVM.proj X hX_closed.measurableSet) x ∈ ⨆ μ : Sfin, Ssub μ
    rw [hproj_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun μ hμ ↦
      Submodule.mem_iSup_of_mem ⟨μ, hμ⟩ ⟨x, rfl⟩
  have hfin_each : ∀ μ : Sfin, FiniteDimensional ℂ (Ssub μ) := fun μ ↦
    have : FiniteDimensional ℂ (T - (μ.1 : ℂ) • (1 : H →L[ℂ] H)).ker :=
      (hX_iso μ.1 (hSfin_eq ▸ μ.2)).2.2.2
    Submodule.finiteDimensional_of_le (proj_singleton_range_le_ker μ.1)
  have hfin_sup : FiniteDimensional ℂ ↥(⨆ μ : Sfin, Ssub μ) :=
    Submodule.finiteDimensional_iSup Ssub
  exact Submodule.finiteDimensional_of_le hle_sup

private lemma tendsto_proj_Ici_norm_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (e : H) :
    Tendsto (fun R : ℝ ↦ ‖(A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici e‖)
      atTop (𝓝 0) := by
  set P := A.spectralPVM hA
  have hsq : Tendsto (fun R : ℝ ↦ ‖P.proj (Set.Ici R) measurableSet_Ici e‖ ^ 2)
      atTop (𝓝 0) := by
    have hmeas_lim : Tendsto (fun n : ℕ ↦ (P.diag e (Set.Ici (n : ℝ))).toReal)
        atTop (𝓝 0) := by
      have hiInter : (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
        ext r
        simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨N, hN⟩ := exists_nat_gt r
        exact ⟨N, not_le.mpr hN⟩
      have h0 := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n : ℕ ↦ (measurableSet_Ici : MeasurableSet (Set.Ici (n : ℝ))).nullMeasurableSet)
        (fun m n hmn ↦ Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn))
        ⟨0, measure_ne_top (P.diag e) _⟩
      rw [hiInter, measure_empty] at h0
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    rw [Metric.tendsto_atTop] at hmeas_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hmeas_lim ε hε
    refine ⟨(N : ℝ), fun R hR ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), P.norm_sq_proj_apply]
    have hle : P.diag e (Set.Ici R) ≤ P.diag e (Set.Ici (N : ℝ)) :=
      measure_mono (Set.Ici_subset_Ici.mpr hR)
    have htoReal : (P.diag e (Set.Ici R)).toReal ≤ (P.diag e (Set.Ici (N : ℝ))).toReal :=
      ENNReal.toReal_mono (measure_ne_top (P.diag e) _) hle
    have hNN := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNN
    exact htoReal.trans_lt hNN
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun R ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_norm_finiteRank_proj_of_proj_Ico_eq_zero
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {P : H →L[ℂ] H} (hP_fin : FiniteDimensional ℂ P.range) (hP_sa : IsSelfAdjoint P)
    {f : ℕ → H} (hf_norm : ∀ k, ‖f k‖ = 1)
    {Rseq : ℕ → ℝ} (hR_pos : ∀ k, 0 < Rseq k) (hR_lim : Tendsto Rseq atTop atTop)
    (hf_supp : ∀ k, (A.spectralPVM hA).proj (Set.Ico 0 (Rseq k)) measurableSet_Ico (f k) = 0) :
    Tendsto (fun k ↦ ‖P (f k)‖) atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℂ P.range
  have hnorm_sq (v : H) : ‖P v‖ ^ 2 = ∑ i, ‖⟪P (b i : H), v⟫_ℂ‖ ^ 2 := by
    have hsum : ∑ i, ‖⟪b i, (⟨P v, ⟨v, rfl⟩⟩ : P.range)⟫_ℂ‖ ^ 2 =
        ‖(⟨P v, ⟨v, rfl⟩⟩ : P.range)‖ ^ 2 :=
      b.sum_sq_norm_inner_right ⟨P v, ⟨v, rfl⟩⟩
    change ∑ i, ‖⟪(b i : H), P v⟫_ℂ‖ ^ 2 = ‖P v‖ ^ 2 at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : ⟪P (b i : H), v⟫_ℂ = ⟪(b i : H), P v⟫_ℂ :=
      (isSelfAdjoint_iff_isSymmetric.mp hP_sa) (b i : H) v
    rw [← hsym]
  have hf_Ici (k : ℕ) : (A.spectralPVM hA).proj (Set.Ici (Rseq k)) measurableSet_Ici (f k) =
      f k := by
    have hsplit : (Set.Iio 0 : Set ℝ) ∪ Set.Ico 0 (Rseq k) = Set.Iio (Rseq k) := by
      ext r; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun h ↦ h.elim (fun hr ↦ hr.trans (hR_pos k)) (fun hr ↦ hr.2),
        fun hr ↦ if h0 : r < 0 then Or.inl h0 else Or.inr ⟨not_lt.mp h0, hr⟩⟩
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico 0 (Rseq k)) :=
      Set.disjoint_left.mpr fun r hr1 hr2 ↦ not_lt.mpr hr2.1 hr1
    have hIioR : (A.spectralPVM hA).proj (Set.Iio (Rseq k)) measurableSet_Iio (f k) = 0 := by
      have hcongr := (A.spectralPVM hA).proj_congr hsplit
        (measurableSet_Iio.union measurableSet_Ico) measurableSet_Iio
      rw [← hcongr, (A.spectralPVM hA).proj_union measurableSet_Iio measurableSet_Ico hdisj,
        add_apply, hA_nn.spectralPVM_proj_Iio_zero hA, zero_apply, zero_add]
      exact hf_supp k
    have hcompl := congrArg (fun M : H →L[ℂ] H ↦ M (f k))
      ((A.spectralPVM hA).proj_congr (Set.compl_Iio (a := Rseq k)).symm
        measurableSet_Ici measurableSet_Iio.compl)
    rw [hcompl, (A.spectralPVM hA).proj_compl (Set.Iio (Rseq k)) measurableSet_Iio,
      sub_apply, ContinuousLinearMap.id_apply, hIioR, sub_zero]
  have hterm (i : Fin (Module.finrank ℂ P.range)) :
      Tendsto (fun k ↦ ‖⟪P (b i : H), f k⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    have hbd (k : ℕ) : ‖⟪P (b i : H), f k⟫_ℂ‖ ^ 2 ≤
        ‖(A.spectralPVM hA).proj (Set.Ici (Rseq k)) measurableSet_Ici (P (b i : H))‖ ^ 2 := by
      have hinner : ⟪P (b i : H), f k⟫_ℂ =
          ⟪(A.spectralPVM hA).proj (Set.Ici (Rseq k)) measurableSet_Ici (P (b i : H)), f k⟫_ℂ := by
        conv_lhs => rw [← hf_Ici k]
        exact (((A.spectralPVM hA).isSelfAdjoint_proj (Set.Ici (Rseq k))
          measurableSet_Ici).isSymmetric _ _).symm
      rw [hinner]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa [hf_norm k] using norm_inner_le_norm
        ((A.spectralPVM hA).proj (Set.Ici (Rseq k)) measurableSet_Ici (P (b i : H))) (f k)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) hbd ?_
    simpa using (((tendsto_proj_Ici_norm_zero hA (P (b i : H))).comp hR_lim).pow 2)
  have hsum_lim : Tendsto (fun k ↦ ‖P (f k)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    simpa using Finset.induction_on (Finset.univ : Finset (Fin (Module.finrank ℂ P.range)))
      (by simp) fun a s has ih ↦ by
        simpa [Finset.sum_insert has] using (hterm a).add ih
  have hsqrt := hsum_lim.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Asymptotic spectral lower bound (extended-real spectral gap form):
for any unitary operator `U`, nonnegative self-adjoint operator `A`, `lam ∈ discreteSpectrum ℂ U`,
and real `a` with `ENNReal.ofReal a < spectralGap U lam`, there exists `R > 0` such that
`a * ‖f‖ ≤ ‖U f - lam • f‖` for every `f` satisfying
`(A.spectralPVM hA).proj (Set.Ico 0 R) _ f = 0`. -/
theorem norm_sub_smul_ge_of_proj_Ico_eq_zero
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ U)
    {a : ℝ} (ha : ENNReal.ofReal a < spectralGap U lam) :
    ∃ R > 0, ∀ f : H,
      (A.spectralPVM hA).proj (Set.Ico 0 R) measurableSet_Ico f = 0 →
      a * ‖f‖ ≤ ‖U f - lam • f‖ := by
  classical
  by_cases ha_pos : a ≤ 0
  · refine ⟨1, zero_lt_one, fun f _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg ha_pos (norm_nonneg f)).trans (norm_nonneg _)
  have ha0 : 0 < a := not_le.mp ha_pos
  have ha_lt_top : ENNReal.ofReal a < spectralGap U lam := ha
  obtain ⟨a', ha_lt, ha'_lt⟩ : ∃ a' : ℝ, a < a' ∧ ENNReal.ofReal a' < spectralGap U lam := by
    by_cases hgap_top : spectralGap U lam = ⊤
    · exact ⟨a + 1, by linarith, hgap_top ▸ ENNReal.ofReal_lt_top⟩
    · have hgap_pos : 0 < (spectralGap U lam).toReal :=
        ENNReal.toReal_pos (spectralGap_pos_of_mem_discreteSpectrum hlam).ne' hgap_top
      set gval := (spectralGap U lam).toReal
      have ha_lt_real : a < gval := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hgap_pos, ENNReal.ofReal_toReal hgap_top]
        exact ha_lt_top
      refine ⟨(a + gval) / 2, by linarith, ?_⟩
      rw [← ENNReal.ofReal_toReal hgap_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hgap_pos).mpr (by linarith)
  have hU_norm : IsStarNormal U := isStarNormal_of_mem_unitary hU
  let X : Set (spectrum ℂ U) := {μ | dist (μ : ℂ) lam ≤ a'}
  have hX_closed : IsClosed X :=
    isClosed_Iic.preimage (continuous_subtype_val.dist continuous_const)
  have hX_ess : ∀ μ ∈ X, (μ : ℂ) ∉ essentialSpectrum ℂ U := fun μ hμ hess ↦ by
    have hle : spectralGap U lam ≤ ENNReal.ofReal a' := by
      rw [spectralGap_def]
      calc Metric.infEDist lam (essentialSpectrum ℂ U)
          ≤ edist lam (μ : ℂ) := Metric.infEDist_le_edist_of_mem hess
        _ = ENNReal.ofReal (dist (μ : ℂ) lam) := by rw [edist_dist, dist_comm]
        _ ≤ ENNReal.ofReal a' := ENNReal.ofReal_le_ofReal hμ
    exact not_lt.mpr hle ha'_lt
  obtain ⟨_, hP_fin⟩ := finiteDimensional_range_proj_of_disjoint_essentialSpectrum hU_norm
    hX_closed hX_ess
  let EU : H →L[ℂ] H := U.spectralPVM.proj X hX_closed.measurableSet
  have hEU_sa : IsSelfAdjoint EU := U.spectralPVM.isSelfAdjoint_proj X hX_closed.measurableSet
  by_contra! hcontra
  have hex : ∀ k : ℕ, ∃ f : H,
      (A.spectralPVM hA).proj (Set.Ico 0 ((k : ℝ) + 1)) measurableSet_Ico f = 0 ∧
      ‖U f - lam • f‖ < a * ‖f‖ :=
    fun k ↦ hcontra ((k : ℝ) + 1) (by positivity)
  choose v hv_supp hv_lt using hex
  have hv_ne (k : ℕ) : v k ≠ 0 := fun h0 ↦ by
    have hk := hv_lt k
    simp [h0] at hk
  let f : ℕ → H := fun k ↦ (‖v k‖⁻¹ : ℂ) • v k
  have hf_norm (k : ℕ) : ‖f k‖ = 1 := by
    simp only [f, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne k))
  have hf_supp (k : ℕ) :
      (A.spectralPVM hA).proj (Set.Ico 0 ((k : ℝ) + 1)) measurableSet_Ico (f k) = 0 := by
    simp [f, hv_supp k]
  have hf_lt (k : ℕ) : ‖U (f k) - lam • f k‖ < a := by
    have heq : U (f k) - lam • f k = (‖v k‖⁻¹ : ℂ) • (U (v k) - lam • v k) := by
      simp only [f, map_smul, smul_sub]
      rw [smul_comm lam (‖v k‖⁻¹ : ℂ) (v k)]
    rw [heq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_lt_iff₀ (norm_pos_iff.mpr (hv_ne k))]
    simpa [mul_comm] using hv_lt k
  have hR_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hEU_lim : Tendsto (fun k ↦ ‖EU (f k)‖) atTop (𝓝 0) :=
    tendsto_norm_finiteRank_proj_of_proj_Ico_eq_zero hA hA_nn hP_fin hEU_sa hf_norm
      (fun _ ↦ by positivity) hR_lim hf_supp
  let g : ℕ → H := fun k ↦ (1 - EU) (f k)
  have hcomp_bound (k : ℕ) : a' * ‖g k‖ ≤ ‖U (g k) - lam • g k‖ := by
    let idC : BoundedBorelFunction (spectrum ℂ U) :=
      BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ U))
    let indXc : BoundedBorelFunction (spectrum ℂ U) :=
      BoundedBorelFunction.indicator Xᶜ hX_closed.isOpen_compl.measurableSet 1
    have hg_eq : g k = U.borelCalculus indXc (f k) := by
      rw [U.borelCalculus_indicator hX_closed.isOpen_compl.measurableSet,
        U.spectralPVM.proj_compl X hX_closed.measurableSet]
      rfl
    have hUg_eq : U (g k) - lam • g k =
        U.borelCalculus ((idC - algebraMap ℂ _ lam) * indXc) (f k) := by
      rw [map_mul, map_sub, U.borelCalculus_restrict_id, Algebra.algebraMap_eq_smul_one,
        map_smul U.borelCalculus lam 1, map_one, ContinuousLinearMap.one_def,
        mul_apply_eq_comp, ← hg_eq]
      rfl
    refine (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, hUg_eq, hg_eq, U.norm_sq_borelCalculus_apply, U.norm_sq_borelCalculus_apply,
      ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ?_ (Eventually.of_forall fun μ ↦ ?_)
    · exact Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg a') (sq_nonneg _)
    · exact Integrable.of_bound
        ((((idC - algebraMap ℂ _ lam) * indXc).measurable.norm.pow_const 2).aestronglyMeasurable)
        (‖(idC - algebraMap ℂ _ lam) * indXc‖ ^ 2) (Eventually.of_forall fun μ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (((idC - algebraMap ℂ _ lam) * indXc).norm_coe_le_norm μ) 2)
    · by_cases hμ : μ ∈ X
      · simp [indXc, hμ]
      · have hgt : a' < dist (μ : ℂ) lam := not_le.mp hμ
        have hdist : ‖(μ : ℂ) - lam‖ = dist (μ : ℂ) lam := (dist_eq_norm _ _).symm
        simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
          BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply, Algebra.algebraMap_eq_smul_one, BoundedBorelFunction.smul_apply,
          BoundedBorelFunction.one_apply, mul_one, indXc, BoundedBorelFunction.indicator_apply,
          Set.indicator_of_mem (show μ ∈ Xᶜ from hμ), idC, norm_one, one_pow]
        rw [hdist]
        exact pow_le_pow_left₀ (by linarith) hgt.le 2
  have htriangle (k : ℕ) : a' * ‖g k‖ ≤ a + ‖U - lam • 1‖ * ‖EU (f k)‖ := by
    have hsplit : U (g k) - lam • g k = (U (f k) - lam • f k) - (U - lam • 1) (EU (f k)) := by
      simp only [g, sub_apply, one_apply_eq_self, map_sub, smul_sub, sub_apply, smul_apply,
        one_apply_eq_self]
      abel
    calc a' * ‖g k‖ ≤ ‖U (g k) - lam • g k‖ := hcomp_bound k
      _ ≤ ‖U (f k) - lam • f k‖ + ‖(U - lam • 1) (EU (f k))‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ a + ‖U - lam • 1‖ * ‖EU (f k)‖ := by
          gcongr
          · exact (hf_lt k).le
          · exact (U - lam • 1).le_opNorm _
  have hg_lim : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 1) := by
    have hlow (k : ℕ) : 1 - ‖EU (f k)‖ ≤ ‖g k‖ := by
      have hg_sub : g k = f k - EU (f k) := by simp [g]
      calc 1 - ‖EU (f k)‖ = ‖f k‖ - ‖EU (f k)‖ := by rw [hf_norm k]
        _ ≤ ‖f k - EU (f k)‖ := norm_sub_norm_le _ _
        _ = ‖g k‖ := by rw [hg_sub]
    have hhi (k : ℕ) : ‖g k‖ ≤ 1 + ‖EU (f k)‖ := by
      have hg_sub : g k = f k - EU (f k) := by simp [g]
      calc ‖g k‖ = ‖f k - EU (f k)‖ := by rw [hg_sub]
        _ ≤ ‖f k‖ + ‖EU (f k)‖ := norm_sub_le _ _
        _ = 1 + ‖EU (f k)‖ := by rw [hf_norm k]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hEU_lim)
      (by simpa using tendsto_const_nhds.add hEU_lim) hlow hhi
  have hlim : a' ≤ a := by
    have hlhs : Tendsto (fun k ↦ a' * ‖g k‖) atTop (𝓝 a') := by
      simpa using tendsto_const_nhds.mul hg_lim
    have hrhs : Tendsto (fun k ↦ a + ‖U - lam • 1‖ * ‖EU (f k)‖) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hEU_lim)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall htriangle)
  linarith

/-- Asymptotic spectral lower bound (`d(λ) - ε` form when `essentialSpectrum ℂ U` is nonempty):
for any unitary operator `U` with nonempty essential spectrum, nonnegative self-adjoint `A`,
`lam ∈ discreteSpectrum ℂ U`, and `ε > 0`, there exists `R > 0` such that
`(spectralDist U lam - ε) * ‖f‖ ≤ ‖U f - lam • f‖` for every `f` with
`(A.spectralPVM hA).proj (Set.Ico 0 R) _ f = 0`. -/
theorem norm_sub_smul_ge_of_proj_Ico_eq_zero_dist
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ U)
    (hess : (essentialSpectrum ℂ U).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ f : H,
      (A.spectralPVM hA).proj (Set.Ico 0 R) measurableSet_Ico f = 0 →
      (spectralDist U lam - ε) * ‖f‖ ≤ ‖U f - lam • f‖ := by
  refine norm_sub_smul_ge_of_proj_Ico_eq_zero hU hA hA_nn hlam ?_
  rw [← ofReal_spectralDist_eq_spectralGap hess lam]
  exact (ENNReal.ofReal_lt_ofReal_iff (spectralDist_pos_of_mem_discreteSpectrum hess hlam)).mpr
    (by linarith)

end SpectralGapLemma

end Papers.arxiv_2403_04214

end
