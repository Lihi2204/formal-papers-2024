module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.CurvesAndEnergy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Null Curves, Pseudodistance, and Equivalence Relations

This module formalizes null curves, admissible null curves, pseudodistance properties, metric and
null-curve equivalence relations, and positive-definite separation theorems for Section 2.1 of
`arXiv:2404.06104`, reusing `Manifold.SingularRiemannianMetric`,
`TauCeti.Manifold.IsPiecewiseContMDiffOn`, and
`PaperLib.Geometry.RiemannianMetric.SingularPseudoDist`.

## Main declarations

- `IsNullCurve`, `isNullCurve_const`, `IsNullCurve.mfderiv_mem_nullSubspace_of_mem_Ioo`,
  `isNullCurve_iff_pseudoLength_eq_zero`, `isNullCurve_iff_curveEnergy_eq_zero`,
  `IsNullCurve.reverse`, `IsNullCurve.concat`, `IsAdmissibleNullCurve`.
- `NullCurveEquiv`, `MetricEquiv`, `NullCurveEquiv.to_metricEquiv`,
  `NullCurveEquiv.metricQuotientMk_eq`, `equivClass`, `metricEquiv_iff_metricQuotientMk_eq`,
  `pseudoDist_le_sqrt_curveEnergy`.
- `norm_sub_le_integral_norm_mfderiv_ambient`, `norm_sub_le_integral_norm_tangentToAmbient`,
  `eq_of_pseudoDist_eq_zero_of_isPosDef`, `eq_of_pseudoDist_eq_zero_of_isPosDef_of_joinedIn`,
  `metricQuotientMk_injective_of_isPosDef`, `eq_of_pseudoDist_eq_zero_of_isPosDef_ambient`,
  `eq_of_metricEquiv_pullbackOpens`, `eq_of_metricEquiv_pullbackFromAmbient`,
  `eq_of_nullCurveEquiv_pullbackFromAmbient`.

## Source correspondence

- `def:pseudodistance`: `Manifold.SingularRiemannianMetric.pseudoDist`, `MetricEquiv`,
  `NullCurveEquiv`, `NullCurveEquiv.to_metricEquiv`

## Formalization notes

None in this module; see `Papers/arxiv_2404_06104/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section NullCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-! ### Null curves on manifolds and vanishing pseudolength / energy -/

/-- A curve `γ : ℝ → M` is a null curve on `[a, b]` with respect to a singular Riemannian metric
`g` if it is piecewise `C^1` on `[a, b]` and admits a witnessing strict partition on every open
piece of which its velocity lies in `g.nullSubspace (γ s)`. -/
def IsNullCurve {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M)
    (γ : ℝ → M) (a b : ℝ) : Prop :=
  TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b ∧
    ∃ (n : ℕ) (τ : Fin (n + 2) → ℝ),
      τ 0 = a ∧ τ (Fin.last (n + 1)) = b ∧ (∀ i : Fin (n + 1), τ i.castSucc < τ i.succ) ∧
      ∀ i : Fin (n + 1),
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
        ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
          mfderiv 𝓘(ℝ) I γ s 1 ∈ g.nullSubspace (γ s)

theorem isNullCurve_def {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M)
    (γ : ℝ → M) (a b : ℝ) :
    IsNullCurve g γ a b ↔
      TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b ∧
        ∃ (n : ℕ) (τ : Fin (n + 2) → ℝ),
          τ 0 = a ∧ τ (Fin.last (n + 1)) = b ∧ (∀ i : Fin (n + 1), τ i.castSucc < τ i.succ) ∧
          ∀ i : Fin (n + 1),
            ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
            ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
              mfderiv 𝓘(ℝ) I γ s 1 ∈ g.nullSubspace (γ s) := by
  rfl

/-- Constant curves in `M` are null curves whenever `a < b`. -/
theorem isNullCurve_const {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M)
    (x : M) {a b : ℝ} (hab : a < b) :
    IsNullCurve g (fun _ : ℝ ↦ x) a b := by
  refine ⟨isPiecewiseContMDiffOn_const x hab, 0, ![a, b], rfl, rfl,
    Fin.forall_fin_one.2 (by simpa), Fin.forall_fin_one.2 ⟨contMDiffOn_const, fun s _ ↦ ?_⟩⟩
  rw [mfderiv_const, zero_apply]
  exact Submodule.zero_mem _

/-- On any open interval `(τ_i, τ_{i+1})` of a witnessing partition of a null curve, the tangent
velocity lies in `g.nullSubspace (γ s)`. -/
theorem IsNullCurve.mfderiv_mem_nullSubspace_of_mem_Ioo {k : ℕ∞ω}
    {g : Manifold.SingularRiemannianMetric I k M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsNullCurve g γ a b) :
    ∃ (n : ℕ) (τ : Fin (n + 2) → ℝ),
      τ 0 = a ∧ τ (Fin.last (n + 1)) = b ∧ (∀ i : Fin (n + 1), τ i.castSucc < τ i.succ) ∧
      ∀ i : Fin (n + 1), ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
        mfderiv 𝓘(ℝ) I γ s 1 ∈ g.nullSubspace (γ s) := by
  obtain ⟨_, n, τ, hτ0, hτlast, hτstrict, hpieces⟩ := hγ
  exact ⟨n, τ, hτ0, hτlast, hτstrict, fun i s hs ↦ (hpieces i).2 s hs⟩

private lemma pseudoLength_piece_eq_zero_of_null {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric I k M) {γ : ℝ → M} {u v : ℝ} (_huv : u < v)
    (hnull : ∀ s ∈ Ioo u v, mfderiv 𝓘(ℝ) I γ s 1 ∈ g.nullSubspace (γ s)) :
    g.pseudoLength γ u v = 0 := by
  rw [Manifold.SingularRiemannianMetric.pseudoLength_def,
    ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  have hzero : EqOn (fun s ↦ g.seminorm (γ s) (mfderiv 𝓘(ℝ) I γ s 1)) 0 (Ioo u v) :=
    fun s hs ↦ (g.seminorm_eq_zero_iff (γ s) _).2 ((g.mem_nullSubspace_iff (γ s) _).1 (hnull s hs))
  rw [setIntegral_congr_fun measurableSet_Ioo hzero]
  simp

private lemma pseudoLength_partition_zero {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric I k M) {γ : ℝ → M} :
    ∀ (m : ℕ) (σ : Fin (m + 2) → ℝ),
      (∀ i : Fin (m + 1), σ i.castSucc < σ i.succ) →
      (∀ i : Fin (m + 1),
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (σ i.castSucc) (σ i.succ)) ∧
        ∀ s ∈ Ioo (σ i.castSucc) (σ i.succ), mfderiv 𝓘(ℝ) I γ s 1 ∈ g.nullSubspace (γ s)) →
      g.pseudoLength γ (σ 0) (σ (Fin.last (m + 1))) = 0
  | 0, σ, hσ, hp => pseudoLength_piece_eq_zero_of_null g (hσ 0) (hp 0).2
  | m + 1, σ, hσ, hp => by
    have hmono : Monotone σ := Fin.strictMono_iff_lt_succ.mpr hσ |>.monotone
    have ha_le : σ 0 ≤ σ (Fin.last (m + 1)).castSucc := hmono (Fin.zero_le _)
    have hlast_lt : σ (Fin.last (m + 1)).castSucc < σ (Fin.last (m + 2)) := by
      simpa only [Fin.succ_last] using hσ (Fin.last (m + 1))
    have hpc_full : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ (σ 0) (σ (Fin.last (m + 2))) :=
      .of_partition σ rfl rfl hσ fun i ↦ (hp i).1
    have h1 := pseudoLength_partition_zero g m (fun i ↦ σ i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hσ i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hp i.castSucc)
    simp only [Fin.castSucc_zero] at h1
    have h2 : g.pseudoLength γ (σ (Fin.last (m + 1)).castSucc) (σ (Fin.last (m + 2))) = 0 :=
      pseudoLength_piece_eq_zero_of_null g hlast_lt fun s hs ↦
        (hp (Fin.last (m + 1))).2 s (by simpa only [Fin.succ_last] using hs)
    rw [← g.pseudoLength_add_of_le ha_le hlast_lt.le hpc_full, h1, h2, add_zero]

/-- Characterization of piecewise `C^1` null curves by vanishing pseudolength
(`g.pseudoLength γ a b = 0`). -/
theorem isNullCurve_iff_pseudoLength_eq_zero {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric I k M) {γ : ℝ → M} {a b : ℝ} :
    IsNullCurve g γ a b ↔
      TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b ∧ g.pseudoLength γ a b = 0 := by
  constructor
  · rintro ⟨hγ, n, τ, hτ0, hτlast, hτstrict, hpieces⟩
    refine ⟨hγ, ?_⟩
    rw [← hτ0, ← hτlast]
    exact pseudoLength_partition_zero g n τ hτstrict hpieces
  · rintro ⟨hγ, hpl⟩
    obtain ⟨n, τ, hτ0, hτlast, hτstrict, hpieces⟩ := hγ.exists_partition
    refine ⟨hγ, n, τ, hτ0, hτlast, hτstrict, fun i ↦ ⟨hpieces i, ?_⟩⟩
    have hmono : Monotone τ := Fin.strictMono_iff_lt_succ.mpr hτstrict |>.monotone
    have ha_le : a ≤ τ i.castSucc := hτ0 ▸ hmono (Fin.zero_le _)
    have hb_le : τ i.succ ≤ b := hτlast ▸ hmono (Fin.le_last _)
    have hlt : τ i.castSucc < τ i.succ := hτstrict i
    have hadd1 : g.pseudoLength γ a (τ i.castSucc) +
        g.pseudoLength γ (τ i.castSucc) (τ i.succ) = g.pseudoLength γ a (τ i.succ) :=
      g.pseudoLength_add_of_le ha_le hlt.le (hγ.mono le_rfl (ha_le.trans_lt hlt) hb_le)
    have hadd2 : g.pseudoLength γ a (τ i.succ) + g.pseudoLength γ (τ i.succ) b =
        g.pseudoLength γ a b :=
      g.pseudoLength_add_of_le (ha_le.trans hlt.le) hb_le hγ
    have hpiece_pl_zero : g.pseudoLength γ (τ i.castSucc) (τ i.succ) = 0 := by
      have h1 := g.pseudoLength_nonneg γ a (τ i.castSucc)
      have h2 := g.pseudoLength_nonneg γ (τ i.castSucc) (τ i.succ)
      have h3 := g.pseudoLength_nonneg γ (τ i.succ) b
      linarith
    have hpiece_pc : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ (τ i.castSucc) (τ i.succ) :=
      .of_contMDiffOn hlt (hpieces i)
    have hint_icc : IntegrableOn (fun s ↦ g.seminorm (γ s) (mfderiv 𝓘(ℝ) I γ s 1))
        (Icc (τ i.castSucc) (τ i.succ)) :=
      g.integrableOn_seminorm_of_isPiecewiseContMDiffOn hpiece_pc
    have hint_ioo : IntegrableOn (fun s ↦ g.seminorm (γ s) (mfderiv 𝓘(ℝ) I γ s 1))
        (Ioo (τ i.castSucc) (τ i.succ)) :=
      hint_icc.mono_set Ioo_subset_Icc_self
    have hzero_ioo : ∫ s in Ioo (τ i.castSucc) (τ i.succ),
        g.seminorm (γ s) (mfderiv 𝓘(ℝ) I γ s 1) = 0 := by
      rw [setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume)),
        ← Manifold.SingularRiemannianMetric.pseudoLength_def]
      exact hpiece_pl_zero
    have hae : (fun s ↦ g.seminorm (γ s) (mfderiv 𝓘(ℝ) I γ s 1)) =ᵐ[
        volume.restrict (Ioo (τ i.castSucc) (τ i.succ))] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ g.seminorm_nonneg _ _) hint_ioo).1 hzero_ioo
    have hcont_ioo : ContinuousOn (fun s ↦ g.seminorm (γ s) (mfderiv 𝓘(ℝ) I γ s 1))
        (Ioo (τ i.castSucc) (τ i.succ)) := by
      have hlift : ContinuousOn
          (fun t ↦ Bundle.TotalSpace.mk' E (γ t)
            (TauCeti.Manifold.curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t))
          (Icc (τ i.castSucc) (τ i.succ)) := by
        simpa only [← TauCeti.Manifold.curveVelocityLiftWithin_apply] using
          ((hpieces i).contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp)
            (uniqueDiffOn_Icc hlt).uniqueMDiffOn).continuousOn
      have hg0 : ContinuousOn
          (fun t ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
            (γ t) (g.form (γ t)))
          (Icc (τ i.castSucc) (τ i.succ)) :=
        g.contMDiff.continuous.comp_continuousOn (hpieces i).continuousOn
      have hcont_form : ContinuousOn
          (fun t ↦ g.form (γ t)
            (TauCeti.Manifold.curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t)
            (TauCeti.Manifold.curveVelocityWithin I γ (Icc (τ i.castSucc) (τ i.succ)) t))
          (Icc (τ i.castSucc) (τ i.succ)) :=
        continuous_snd.comp_continuousOn
          ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp_continuousOn
            (hg0.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hlift hlift))
      refine (Real.continuous_sqrt.continuousOn.comp
        (hcont_form.mono Ioo_subset_Icc_self) fun _ _ ↦ mem_univ _).congr fun t ht ↦ ?_
      dsimp only [Function.comp_apply]
      rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
        TauCeti.Manifold.curveVelocity_apply, Manifold.SingularRiemannianMetric.seminorm_def]
      rfl
    have heq_zero : EqOn (fun s ↦ g.seminorm (γ s) (mfderiv 𝓘(ℝ) I γ s 1)) 0
        (Ioo (τ i.castSucc) (τ i.succ)) :=
      Measure.eqOn_Ioo_of_ae_eq (μ := volume) hae hcont_ioo continuousOn_const
    intro s hs
    exact (g.mem_nullSubspace_iff (γ s) _).2 ((g.seminorm_eq_zero_iff (γ s) _).1 (heq_zero hs))

/-- Characterization of piecewise `C^1` null curves by vanishing energy (`g.curveEnergy γ a b = 0`).
-/
theorem isNullCurve_iff_curveEnergy_eq_zero {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric I k M) {γ : ℝ → M} {a b : ℝ} :
    IsNullCurve g γ a b ↔
      TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b ∧ g.curveEnergy γ a b = 0 := by
  rw [isNullCurve_iff_pseudoLength_eq_zero]
  constructor
  · rintro ⟨hγ, hpl⟩
    refine ⟨hγ, ?_⟩
    have hint_icc := g.integrableOn_seminorm_of_isPiecewiseContMDiffOn hγ
    rw [Manifold.SingularRiemannianMetric.pseudoLength_def] at hpl
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ g.seminorm_nonneg _ _) hint_icc).1 hpl
    have hform_ae : (fun t ↦ g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1)) =ᵐ[
        volume.restrict (Icc a b)] 0 := by
      filter_upwards [hae] with t ht
      have hsq : g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) ^ 2 =
          g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) := g.seminorm_sq _ _
      have hzs : g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) = 0 := ht
      rw [← hsq, hzs, zero_pow two_ne_zero, Pi.zero_apply]
    rw [Manifold.SingularRiemannianMetric.curveEnergy_def,
      MeasureTheory.integral_eq_zero_of_ae hform_ae]
  · rintro ⟨hγ, hE⟩
    refine ⟨hγ, ?_⟩
    have hcs := g.pseudoLength_sq_le_curveEnergy hγ
    rw [hE, mul_zero] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- Time reversal `reverseCurve` preserves null curves on `[0, 1]`. -/
theorem IsNullCurve.reverse {k : ℕ∞ω} {g : Manifold.SingularRiemannianMetric I k M}
    {γ : ℝ → M} (hγ : IsNullCurve g γ 0 1) :
    IsNullCurve g (reverseCurve γ) 0 1 := by
  rw [isNullCurve_iff_pseudoLength_eq_zero] at hγ ⊢
  refine ⟨isPiecewiseContMDiffOn_reverse hγ.1, ?_⟩
  have hfun : reverseCurve γ = fun t : ℝ ↦ γ (0 + 1 - t) := by
    rw [reverseCurve_def]
    simp_rw [zero_add]
  rw [hfun, g.pseudoLength_rev γ 0 1, hγ.2]

/-- Concatenation `Manifold.SingularRiemannianMetric.concatPath` of two joining null curves on
`[0, 1]` is a null curve. -/
theorem IsNullCurve.concat {k : ℕ∞ω} {g : Manifold.SingularRiemannianMetric I k M}
    {γ₁ γ₂ : ℝ → M} (h₁ : IsNullCurve g γ₁ 0 1) (h₂ : IsNullCurve g γ₂ 0 1)
    (hjoin : γ₁ 1 = γ₂ 0) :
    IsNullCurve g (Manifold.SingularRiemannianMetric.concatPath γ₁ γ₂) 0 1 := by
  rw [isNullCurve_iff_pseudoLength_eq_zero] at h₁ h₂ ⊢
  exact ⟨Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_concatPath h₁.1 h₂.1 hjoin,
    by rw [g.pseudoLength_concatPath h₁.1 h₂.1 hjoin, h₁.2, h₂.2, add_zero]⟩

/-- Ambient admissible null-curve predicate in `E` on `[a, b]` with respect to a singular metric
`g` on `U : Opens E`: the curve stays in `U`, is piecewise `C^1` in `E`, and its velocity along
each piece maps into `g.nullSubspace`. -/
def IsAdmissibleNullCurve {k : ℕ∞ω} (U : TopologicalSpace.Opens E)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (γ : ℝ → U) (a b : ℝ) : Prop :=
  IsNullCurve g γ a b

theorem isAdmissibleNullCurve_def {k : ℕ∞ω} (U : TopologicalSpace.Opens E)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (γ : ℝ → U) (a b : ℝ) :
    IsAdmissibleNullCurve U g γ a b ↔ IsNullCurve g γ a b := by
  rfl

/-- Null-curve equivalence `x ~_g y` on `M`: `x` and `y` are joined by a piecewise `C^1` null
curve on `[0, 1]`. -/
def NullCurveEquiv {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, IsNullCurve g γ 0 1 ∧ γ 0 = x ∧ γ 1 = y

theorem nullCurveEquiv_def {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x y : M) :
    NullCurveEquiv g x y ↔ ∃ γ : ℝ → M, IsNullCurve g γ 0 1 ∧ γ 0 = x ∧ γ 1 = y := by
  rfl

/-- Metric equivalence `x ~ y` on `M`: vanishing singular pseudodistance `g.pseudoDist x y = 0`. -/
def MetricEquiv {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x y : M) : Prop :=
  g.pseudoDist x y = 0

theorem metricEquiv_def {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x y : M) :
    MetricEquiv g x y ↔ g.pseudoDist x y = 0 := by
  rfl

@[simp]
theorem metricEquiv_self {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x : M) :
    MetricEquiv g x x :=
  g.pseudoDist_self x

theorem MetricEquiv.symm {k : ℕ∞ω} {g : Manifold.SingularRiemannianMetric I k M} {x y : M}
    (h : MetricEquiv g x y) : MetricEquiv g y x :=
  (g.pseudoDist_comm y x).trans h

theorem MetricEquiv.trans [ConnectedSpace M] {k : ℕ∞ω}
    {g : Manifold.SingularRiemannianMetric I k M} {x y z : M}
    (h1 : MetricEquiv g x y) (h2 : MetricEquiv g y z) : MetricEquiv g x z :=
  le_antisymm ((g.pseudoDist_triangle x y z).trans_eq (by rw [h1, h2, add_zero]))
    (g.pseudoDist_nonneg x z)

theorem metricEquiv_iff_metricQuotientMk_eq [ConnectedSpace M] {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric I k M) (x y : M) :
    MetricEquiv g x y ↔ g.metricQuotientMk x = g.metricQuotientMk y :=
  (g.metricQuotientMk_eq_iff x y).symm

/-- The equivalence class `[x] = {y : M | g.pseudoDist x y = 0}` in `M`. -/
def equivClass {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x : M) : Set M :=
  {y : M | MetricEquiv g x y}

@[simp]
theorem mem_equivClass_iff {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x y : M) :
    y ∈ equivClass g x ↔ MetricEquiv g x y := by
  rfl

theorem equivClass_eq_preimage_metricQuotientMk [ConnectedSpace M] {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric I k M) (x : M) :
    equivClass g x = g.metricQuotientMk ⁻¹' {g.metricQuotientMk x} := by
  ext y
  simp only [mem_equivClass_iff, mem_preimage, mem_singleton_iff,
    metricEquiv_iff_metricQuotientMk_eq, eq_comm]

theorem NullCurveEquiv.refl {k : ℕ∞ω} (g : Manifold.SingularRiemannianMetric I k M) (x : M) :
    NullCurveEquiv g x x :=
  ⟨fun _ ↦ x, isNullCurve_const g x zero_lt_one, rfl, rfl⟩

theorem NullCurveEquiv.symm {k : ℕ∞ω} {g : Manifold.SingularRiemannianMetric I k M} {x y : M}
    (h : NullCurveEquiv g x y) : NullCurveEquiv g y x := by
  obtain ⟨γ, hγ, h0, h1⟩ := h
  exact ⟨reverseCurve γ, hγ.reverse, by simp [h1], by simp [h0]⟩

theorem NullCurveEquiv.trans {k : ℕ∞ω} {g : Manifold.SingularRiemannianMetric I k M} {x y z : M}
    (h1 : NullCurveEquiv g x y) (h2 : NullCurveEquiv g y z) : NullCurveEquiv g x z := by
  obtain ⟨γ₁, hγ₁, h10, h11⟩ := h1
  obtain ⟨γ₂, hγ₂, h20, h21⟩ := h2
  exact ⟨Manifold.SingularRiemannianMetric.concatPath γ₁ γ₂,
    hγ₁.concat hγ₂ (h11.trans h20.symm), by simp [h10], by simp [h21]⟩

/-- Null-curve equivalence implies metric equivalence (`g.pseudoDist x y = 0`). -/
theorem NullCurveEquiv.to_metricEquiv {k : ℕ∞ω} {g : Manifold.SingularRiemannianMetric I k M}
    {x y : M} (h : NullCurveEquiv g x y) : MetricEquiv g x y := by
  obtain ⟨γ, hγ, h0, h1⟩ := h
  rw [isNullCurve_iff_pseudoLength_eq_zero] at hγ
  exact le_antisymm ((g.pseudoDist_le_pseudoLength hγ.1 h0 h1).trans_eq hγ.2)
    (g.pseudoDist_nonneg x y)

/-- Metric-quotient equality follows from null-curve equivalence on a connected manifold. -/
theorem NullCurveEquiv.metricQuotientMk_eq [ConnectedSpace M] {k : ℕ∞ω}
    {g : Manifold.SingularRiemannianMetric I k M} {x y : M} (h : NullCurveEquiv g x y) :
    g.metricQuotientMk x = g.metricQuotientMk y :=
  (g.metricQuotientMk_eq_iff x y).2 h.to_metricEquiv

/-- On a connected manifold, `g.pseudoDist x y ≤ √(g.curveEnergy γ 0 1)` for any joining
piecewise `C^1` curve `γ` on `[0, 1]`. -/
theorem pseudoDist_le_sqrt_curveEnergy {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric I k M) {x y : M} {γ : ℝ → M}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1) (h0 : γ 0 = x) (h1 : γ 1 = y) :
    g.pseudoDist x y ≤ Real.sqrt (g.curveEnergy γ 0 1) := by
  refine (g.pseudoDist_le_pseudoLength hγ h0 h1).trans ?_
  have hcs := g.pseudoLength_sq_le_curveEnergy hγ
  rw [sub_zero, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

end NullCurves

section PosDefSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_norm_mfderiv_ambient {γ : ℝ → E} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b) :
    IntegrableOn
      (fun t ↦ ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖)
      (Icc a b) := by
  refine hγ.induction_on (P := fun u v ↦ IntegrableOn
    (fun t ↦ ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖)
    (Icc u v)) ?_ ?_
  · intro u v huv hpiece
    have hcd : ContDiffOn ℝ 1 γ (Icc u v) := contMDiffOn_iff_contDiffOn.1 hpiece
    have hcont_fd : ContinuousOn (fun t ↦ fderivWithin ℝ γ (Icc u v) t 1) (Icc u v) :=
      (hcd.continuousOn_fderivWithin (uniqueDiffOn_Icc huv) le_rfl).clm_apply continuousOn_const
    have hcont_norm : ContinuousOn (fun t ↦ ‖fderivWithin ℝ γ (Icc u v) t 1‖) (Icc u v) :=
      hcont_fd.norm
    refine ((hcont_norm.integrableOn_Icc.congr_set_ae (Ioo_ae_eq_Icc (μ := volume))).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo).congr_set_ae (Ioo_ae_eq_Icc (μ := volume)).symm
    have hmf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1) = fderiv ℝ γ t 1 := by
      rw [mfderiv_eq_fderiv]; rfl
    rw [hmf, fderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  · intro u m v hum hmv ih1 ih2
    rw [← Icc_union_Icc_eq_Icc hum.le hmv.le]
    exact ih1.union ih2

/-- Displacement bound in any complete real normed space `E` (without `InnerProductSpace`):
`‖γ b - γ a‖ ≤ ∫ t in Icc a b, ‖fromTangentSpace (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖`
for any piecewise `C^1` curve `γ : ℝ → E` on `[a, b]`. -/
theorem norm_sub_le_integral_norm_mfderiv_ambient [CompleteSpace E] {γ : ℝ → E} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b) :
    ‖γ b - γ a‖ ≤
      ∫ t in Icc a b,
        ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ := by
  have hint := integrableOn_norm_mfderiv_ambient hγ
  have hmain : ∀ u v, a ≤ u → v ≤ b →
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ u v →
      ‖γ v - γ u‖ ≤
        ∫ t in Icc u v,
          ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ := by
    intro u v hau hvb huv
    refine huv.induction_on (P := fun r s ↦ a ≤ r → s ≤ b →
      ‖γ s - γ r‖ ≤
        ∫ t in Icc r s,
          ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖)
      ?_ ?_ hau hvb
    · intro r s hrs hpiece har hsb
      have hcd : ContDiffOn ℝ 1 γ (Icc r s) := contMDiffOn_iff_contDiffOn.1 hpiece
      have hftc : ∫ t in r..s, derivWithin γ (Icc r s) t = γ s - γ r :=
        intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hcd hrs.le
      have hderiv_congr : ∫ t in r..s, derivWithin γ (Icc r s) t =
          ∫ t in r..s,
            NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1) := by
        refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
        rw [uIoo_of_le hrs.le] at ht
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), mfderiv_eq_fderiv]
        rfl
      have hnorm_congr :
          ∫ t in r..s,
            ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ =
          ∫ t in Icc r s,
            ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ := by
        rw [intervalIntegral.integral_of_le hrs.le, ← integral_Icc_eq_integral_Ioc]
      calc ‖γ s - γ r‖
        _ = ‖∫ t in r..s,
              NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ := by
            rw [← hderiv_congr, hftc]
        _ ≤ ∫ t in r..s,
              ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hrs.le
        _ = ∫ t in Icc r s,
              ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ :=
            hnorm_congr
    · intro r m s hrm hms ih1 ih2 har hsb
      have h1 := ih1 har (hms.le.trans hsb)
      have h2 := ih2 (har.trans hrm.le) hsb
      have hint_sub : IntegrableOn
          (fun t ↦ ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖)
          (Icc r s) :=
        hint.mono_set (Icc_subset_Icc har hsb)
      have hunion :
          (∫ t in Icc r m,
            ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖) +
          (∫ t in Icc m s,
            ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖) =
          ∫ t in Icc r s,
            ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ := by
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          integral_Icc_eq_integral_Ioc, ← setIntegral_union
            (disjoint_left.2 fun _ (h_l : _ ∈ Ioc r m) (h_r : _ ∈ Ioc m s) ↦
              not_lt.2 h_l.2 h_r.1) measurableSet_Ioc
            ((hint_sub.mono_set (Icc_subset_Icc_right hms.le)).mono_set Ioc_subset_Icc_self)
            ((hint_sub.mono_set (Icc_subset_Icc_left hrm.le)).mono_set Ioc_subset_Icc_self),
          Ioc_union_Ioc_eq_Ioc hrm.le hms.le]
      calc ‖γ s - γ r‖
        _ = ‖(γ s - γ m) + (γ m - γ r)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖γ s - γ m‖ + ‖γ m - γ r‖ := norm_add_le _ _
        _ ≤ (∫ t in Icc m s,
              ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖) +
            (∫ t in Icc r m,
              ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖) :=
            add_le_add h2 h1
        _ = (∫ t in Icc r m,
              ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖) +
            (∫ t in Icc m s,
              ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖) :=
            add_comm _ _
        _ = ∫ t in Icc r s,
              ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ :=
            hunion
  exact hmain a b le_rfl le_rfl hγ

/-- Open-subset displacement bound in any complete real normed space `E` (without
`InnerProductSpace`):
`‖(γ b : E) - (γ a : E)‖ ≤ ∫ t in Icc a b, ‖tangentToAmbient (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖`
for any piecewise `C^1` curve `γ : ℝ → U` on `[a, b]`. -/
theorem norm_sub_le_integral_norm_tangentToAmbient [CompleteSpace E]
    (U : TopologicalSpace.Opens E) {γ : ℝ → U} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b) :
    ‖(γ b : E) - (γ a : E)‖ ≤
      ∫ t in Icc a b, ‖tangentToAmbient (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ := by
  have hcomp : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (Subtype.val ∘ γ) a b :=
    Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγ
      (contMDiff_subtype_val.of_le le_top)
  have hbound := norm_sub_le_integral_norm_mfderiv_ambient hcomp
  refine hbound.trans_eq (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_)
  rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  rfl

private lemma integrableOn_norm_tangentToAmbient
    (U : TopologicalSpace.Opens E) {γ : ℝ → U} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b) :
    IntegrableOn (fun t ↦ ‖tangentToAmbient (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖) (Icc a b) := by
  have hcomp : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (Subtype.val ∘ γ) a b :=
    Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγ
      (contMDiff_subtype_val.of_le le_top)
  refine (integrableOn_norm_mfderiv_ambient hcomp).congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  dsimp only
  rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  rfl

omit [NormedSpace ℝ E] in
private lemma closedBall_mem_first_exit
    (U : TopologicalSpace.Opens E) {x : U} {r : ℝ} (hr : 0 < r)
    {γ : ℝ → U} (hγ_cont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = x)
    {t_out : ℝ} (ht_out : t_out ∈ Icc (0 : ℝ) 1) (ht_out_ge : r ≤ dist x.1 (γ t_out).1) :
    ∃ t₁ ∈ Icc (0 : ℝ) 1, 0 < t₁ ∧ r ≤ dist x.1 (γ t₁).1 ∧
      ∀ t ∈ Icc (0 : ℝ) t₁, (γ t).1 ∈ Metric.closedBall x.1 r := by
  let Eset : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | r ≤ dist x.1 (γ t).1}
  have hcont : ContinuousOn (fun t : ℝ ↦ dist x.1 (γ t).1) (Icc 0 1) :=
    continuous_dist.comp_continuousOn
      (continuousOn_const.prodMk (continuous_subtype_val.comp_continuousOn hγ_cont))
  have hE_closed : IsClosed Eset :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hE_ne : Eset.Nonempty := ⟨t_out, ht_out, ht_out_ge⟩
  have hE_bdd : BddBelow Eset := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₁ : ℝ := sInf Eset
  have ht₁_mem : t₁ ∈ Eset := hE_closed.csInf_mem hE_ne hE_bdd
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1.1 (fun hzero ↦ ?_)
    have hr0 := ht₁_mem.2
    rw [← hzero, h0, dist_self] at hr0
    exact not_lt.2 hr0 hr
  refine ⟨t₁, ht₁_mem.1, ht₁_pos, ht₁_mem.2, fun t ht ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hle_ico : ∀ s ∈ Ico (0 : ℝ) t₁, dist x.1 (γ s).1 ≤ r := fun s hs ↦ by
      by_contra hnot
      push Not at hnot
      have hs_mem : s ∈ Eset := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hnot.le⟩
      exact not_lt.2 (csInf_le hE_bdd hs_mem) hs.2
    have hle_nhds : 𝓝[<] t₁ ≤ 𝓝[Icc (0 : ℝ) 1] t₁ :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT ht₁_pos)
        fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩)
    have htend : Tendsto (fun s : ℝ ↦ dist x.1 (γ s).1) (𝓝[<] t₁)
        (𝓝 (dist x.1 (γ t₁).1)) :=
      (hcont t₁ ht₁_mem.1).tendsto.mono_left hle_nhds
    have hev : ∀ᶠ s in 𝓝[<] t₁, dist x.1 (γ s).1 ≤ r := by
      filter_upwards [Ico_mem_nhdsLT ht₁_pos] with s hs
      exact hle_ico s hs
    exact le_of_tendsto htend hev
  · have hnot : t ∉ Eset := fun hmem ↦ not_lt.2 (csInf_le hE_bdd hmem) ht_lt
    have hmem_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht_lt.le.trans ht₁_mem.1.2⟩
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hmem_icc, hgt.le⟩

private lemma length_lowerBound_of_closedBall [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens E) {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) {x : U} {r c : ℝ}
    (hc : 0 < c)
    (hbound : ∀ y : U, y.1 ∈ Metric.closedBall x.1 r →
      ∀ v : TangentSpace 𝓘(ℝ, E) y, c * ‖tangentToAmbient y v‖ ≤ g.seminorm y v)
    {γ : ℝ → U} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioc (0 : ℝ) 1)
    (hball : ∀ t ∈ Icc (0 : ℝ) t₁, (γ t).1 ∈ Metric.closedBall x.1 r) :
    c * ‖(γ t₁ : E) - (γ 0 : E)‖ ≤ g.pseudoLength γ 0 1 := by
  have hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 t₁ :=
    hγ.mono le_rfl ht₁.1 ht₁.2
  have hint_t₁ : IntegrableOn (fun t ↦ ‖tangentToAmbient (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖)
      (Icc 0 t₁) :=
    integrableOn_norm_tangentToAmbient U hγ₁
  have hint_g : IntegrableOn (fun t ↦ g.seminorm (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1))
      (Icc 0 t₁) :=
    g.integrableOn_seminorm_of_isPiecewiseContMDiffOn hγ₁
  have hlen_t₁ : c * ‖(γ t₁ : E) - (γ 0 : E)‖ ≤ g.pseudoLength γ 0 t₁ := by
    calc c * ‖(γ t₁ : E) - (γ 0 : E)‖
      _ ≤ c * ∫ t in Icc 0 t₁, ‖tangentToAmbient (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ :=
          mul_le_mul_of_nonneg_left (norm_sub_le_integral_norm_tangentToAmbient U hγ₁) hc.le
      _ = ∫ t in Icc 0 t₁, c * ‖tangentToAmbient (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)‖ :=
          (integral_const_mul c _).symm
      _ ≤ ∫ t in Icc 0 t₁, g.seminorm (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1) :=
          setIntegral_mono_on (hint_t₁.const_mul c) hint_g measurableSet_Icc fun t ht ↦
            hbound (γ t) (hball t ht) _
      _ = g.pseudoLength γ 0 t₁ :=
          (Manifold.SingularRiemannianMetric.pseudoLength_def g γ 0 t₁).symm
  have hlen_le : g.pseudoLength γ 0 t₁ ≤ g.pseudoLength γ 0 1 := by
    rw [← g.pseudoLength_add_of_le ht₁.1.le ht₁.2 hγ]
    linarith [g.pseudoLength_nonneg γ t₁ 1]
  exact hlen_t₁.trans hlen_le

private lemma dist_le_pseudoLength_of_posDef_opens [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens E) {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (hg : g.IsPosDef) (x : U) :
    ∃ r > 0, ∃ c > 0, ∀ {y : U} {γ : ℝ → U},
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 →
      γ 0 = x → γ 1 = y → min r (dist x.1 y.1) ≤ (1 / c) * g.pseudoLength γ 0 1 := by
  obtain ⟨r, hr, c, hc, _, hbound⟩ := exists_posDef_seminorm_lowerBound_on_ball U g hg x
  refine ⟨r, hr, c, hc, fun {y γ} hγ h0 h1 ↦ ?_⟩
  by_cases hfull : ∀ t ∈ Icc (0 : ℝ) 1, dist x.1 (γ t).1 ≤ r
  · have hball : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ Metric.closedBall x.1 r := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      exact hfull t ht
    have hlen := length_lowerBound_of_closedBall U g hc hbound hγ ⟨zero_lt_one, le_rfl⟩ hball
    rw [h0, h1, ← dist_eq_norm, dist_comm] at hlen
    refine (min_le_right _ _).trans ?_
    calc dist x.1 y.1 = (1 / c) * (c * dist x.1 y.1) := by field_simp [hc.ne']
      _ ≤ (1 / c) * g.pseudoLength γ 0 1 :=
          mul_le_mul_of_nonneg_left hlen (one_div_nonneg.2 hc.le)
  · push Not at hfull
    obtain ⟨t_out, ht_out, ht_out_gt⟩ := hfull
    obtain ⟨t₁, ht₁_icc, ht₁_pos, ht₁_dist, hball⟩ :=
      closedBall_mem_first_exit U hr hγ.continuousOn h0 ht_out ht_out_gt.le
    have hlen := length_lowerBound_of_closedBall U g hc hbound hγ ⟨ht₁_pos, ht₁_icc.2⟩ hball
    have hdisp : r ≤ ‖(γ t₁ : E) - (γ 0 : E)‖ := by
      rw [h0, ← dist_eq_norm, dist_comm]
      exact ht₁_dist
    have hcr : c * r ≤ g.pseudoLength γ 0 1 :=
      (mul_le_mul_of_nonneg_left hdisp hc.le).trans hlen
    refine (min_le_left _ _).trans ?_
    calc r = (1 / c) * (c * r) := by field_simp [hc.ne']
      _ ≤ (1 / c) * g.pseudoLength γ 0 1 :=
          mul_le_mul_of_nonneg_left hcr (one_div_nonneg.2 hc.le)

private lemma eq_of_pseudoDist_eq_zero_of_nonempty [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens E) {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (hg : g.IsPosDef)
    {x y : U} (hne : (g.pseudoDistSet x y).Nonempty) (hxy : g.pseudoDist x y = 0) : x = y := by
  obtain ⟨r, hr, c, hc, hle⟩ := dist_le_pseudoLength_of_posDef_opens U g hg x
  have hmin_le : min r (dist x.1 y.1) ≤ 0 := by
    have hsub : c * min r (dist x.1 y.1) ≤ g.pseudoDist x y := by
      rw [Manifold.SingularRiemannianMetric.pseudoDist_def]
      rw [Manifold.SingularRiemannianMetric.pseudoDistSet_def] at hne
      refine le_csInf hne ?_
      rintro L ⟨γ, hγ, h0', h1', rfl⟩
      have h1'' := hle hγ h0' h1'
      calc c * min r (dist x.1 y.1)
        _ ≤ c * ((1 / c) * g.pseudoLength γ 0 1) := mul_le_mul_of_nonneg_left h1'' hc.le
        _ = g.pseudoLength γ 0 1 := by field_simp [hc.ne']
    rw [hxy] at hsub
    exact nonpos_of_mul_nonpos_right hsub hc
  have hmin_eq : min r (dist x.1 y.1) = 0 :=
    le_antisymm hmin_le (le_min hr.le dist_nonneg)
  rcases min_eq_iff.mp hmin_eq with ⟨hr0, _⟩ | ⟨hd0, _⟩
  · exact absurd hr0 hr.ne'
  · exact Subtype.ext (dist_eq_zero.mp hd0)

/-- Positive-definite equality theorem on a connected open subset `U : Opens E` of a
finite-dimensional real normed space: if `g.IsPosDef` and `g.pseudoDist x y = 0`, then `x = y`. -/
theorem eq_of_pseudoDist_eq_zero_of_isPosDef [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens E) [ConnectedSpace U] {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (hg : g.IsPosDef)
    {x y : U} (hxy : g.pseudoDist x y = 0) : x = y := by
  obtain ⟨γ₀, hγ₀, h0, h1⟩ :=
    Manifold.exists_isPiecewiseContMDiffOn_of_connectedSpace (I := 𝓘(ℝ, E)) x y
  refine eq_of_pseudoDist_eq_zero_of_nonempty U g hg ?_ hxy
  rw [Manifold.SingularRiemannianMetric.pseudoDistSet_def]
  exact ⟨_, γ₀, hγ₀, h0, h1, rfl⟩

/-- Variant of `eq_of_pseudoDist_eq_zero_of_isPosDef` without `[ConnectedSpace U]`, assuming
explicitly that `x` and `y` lie in the same path component of `U`. -/
theorem eq_of_pseudoDist_eq_zero_of_isPosDef_of_joinedIn [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens E) {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (hg : g.IsPosDef)
    {x y : U} (hjoin : JoinedIn (U : Set E) x.1 y.1) (hxy : g.pseudoDist x y = 0) :
    x = y := by
  obtain ⟨γ₀, hγ₀, h0, h1⟩ := exists_isPiecewiseContMDiffOn_of_joinedIn U hjoin
  refine eq_of_pseudoDist_eq_zero_of_nonempty U g hg ?_ hxy
  rw [Manifold.SingularRiemannianMetric.pseudoDistSet_def]
  exact ⟨_, γ₀, hγ₀, h0, h1, rfl⟩

/-- Injectivity of the quotient projection `g.metricQuotientMk : U → g.MetricQuotient` when `g` is
positive definite on a connected open subset `U : Opens E` in finite dimensions. -/
theorem metricQuotientMk_injective_of_isPosDef [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens E) [ConnectedSpace U] {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (hg : g.IsPosDef) :
    Function.Injective g.metricQuotientMk := by
  intro x y hmk
  rw [g.metricQuotientMk_eq_iff] at hmk
  exact eq_of_pseudoDist_eq_zero_of_isPosDef U g hg hmk

/-- Ambient `E` counterpart of `eq_of_pseudoDist_eq_zero_of_isPosDef`: on a finite-dimensional
real normed space `E`, if `g` is positive definite and `g.pseudoDist x y = 0`, then `x = y`. -/
theorem eq_of_pseudoDist_eq_zero_of_isPosDef_ambient [FiniteDimensional ℝ E] {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k E) (hg : g.IsPosDef)
    {x y : E} (hxy : g.pseudoDist x y = 0) : x = y := by
  let gU := g.pullback (Subtype.val : (⊤ : TopologicalSpace.Opens E) → E)
    (contMDiff_subtype_val.of_le le_top)
  have hgU : gU.IsPosDef :=
    Manifold.SingularRiemannianMetric.isPosDef_pullback g hg _
      fun z ↦ TauCeti.Manifold.mfderiv_subtype_val_injective z
  have hjoin : JoinedIn ((⊤ : TopologicalSpace.Opens E) : Set E) x y :=
    (isPathConnected_univ.joinedIn x trivial y trivial)
  have hdistU : gU.pseudoDist ⟨x, trivial⟩ ⟨y, trivial⟩ = 0 := by
    have heq : gU.pseudoDist ⟨x, trivial⟩ ⟨y, trivial⟩ = g.pseudoDist x y := by
      have hid : ∀ γ : ℝ → (⊤ : TopologicalSpace.Opens E),
          TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 →
          gU.pseudoLength γ 0 1 = g.pseudoLength (Subtype.val ∘ γ) 0 1 := fun γ hγ ↦
        g.pseudoLength_pullback Subtype.val (contMDiff_subtype_val.of_le le_top) hγ
      rw [Manifold.SingularRiemannianMetric.pseudoDist_def,
        Manifold.SingularRiemannianMetric.pseudoDist_def]
      congr 1
      ext L
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨γ, hγ, h0, h1, rfl⟩
        refine ⟨Subtype.val ∘ γ,
          Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγ
            (contMDiff_subtype_val.of_le le_top),
          congrArg Subtype.val h0, congrArg Subtype.val h1, hid γ hγ⟩
      · rintro ⟨γ, hγ, h0, h1, rfl⟩
        let γ' : ℝ → (⊤ : TopologicalSpace.Opens E) := fun t ↦ ⟨γ t, trivial⟩
        have hγ' : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ' 0 1 := by
          refine hγ.induction_on (P :=
            fun u v ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ' u v)
            (fun u v huv hpiece ↦ .of_contMDiffOn huv fun t ht ↦ ?_)
            (fun _ _ _ _ _ ih1 ih2 ↦ ih1.trans ih2)
          exact (TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff
            (⊤ : TopologicalSpace.Opens E) γ' (Icc u v) t).1 (hpiece t ht)
        refine ⟨γ', hγ', Subtype.ext h0, Subtype.ext h1, (hid γ' hγ').symm⟩
    rw [heq, hxy]
  have hsub := eq_of_pseudoDist_eq_zero_of_isPosDef_of_joinedIn ⊤ gU hgU hjoin hdistU
  exact congrArg Subtype.val hsub

private lemma pseudoLength_congr_form {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {k : ℕ∞ω}
    {g₁ g₂ : Manifold.SingularRiemannianMetric I' k M'}
    (hform : ∀ p v, g₁.form p v v = g₂.form p v v) (γ : ℝ → M') (a b : ℝ) :
    g₁.pseudoLength γ a b = g₂.pseudoLength γ a b := by
  simp only [Manifold.SingularRiemannianMetric.pseudoLength_def,
    Manifold.SingularRiemannianMetric.seminorm_def, hform]

private lemma pseudoDist_congr_form {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {k : ℕ∞ω}
    {g₁ g₂ : Manifold.SingularRiemannianMetric I' k M'}
    (hform : ∀ p v, g₁.form p v v = g₂.form p v v) (x y : M') :
    g₁.pseudoDist x y = g₂.pseudoDist x y := by
  simp only [Manifold.SingularRiemannianMetric.pseudoDist_def,
    pseudoLength_congr_form hform]

private lemma pullbackOpens_form_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E') {k : ℕ∞ω} (F : E → E')
    (hF : ContDiffOn ℝ (k + 1) F U) (hMap : MapsTo F U V)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k V) (p : U)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    (pullbackOpens U V F hF hMap g).form p v v =
      (g.pullback (restrictOpens U V F hMap)
        (contMDiff_restrictOpens U V F hF hMap)).form p v v := by
  rw [pullbackOpens_form, Manifold.SingularRiemannianMetric.pullback_form]
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictOpens U V F hMap) p v =
      (tangentToAmbient (restrictOpens U V F hMap p)).symm
        (fderiv ℝ F p.1 (tangentToAmbient p v)) :=
    (tangentToAmbient (restrictOpens U V F hMap p)).injective
      ((mfderiv_restrictOpens_apply U V F hMap p v).trans
        ((tangentToAmbient (restrictOpens U V F hMap p)).apply_symm_apply _).symm)
  rw [hmf]

private lemma pullbackFromAmbient_form_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (U : TopologicalSpace.Opens E) {k : ℕ∞ω} (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k E') (p : U)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    (pullbackFromAmbient U F hF g).form p v v =
      (g.pullback (restrictToAmbient U F) (contMDiff_restrictToAmbient U F hF)).form p v v := by
  rw [pullbackFromAmbient_form, Manifold.SingularRiemannianMetric.pullback_form]
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictToAmbient U F) p v =
      (tangentToAmbient (restrictToAmbient U F p)).symm
        (fderiv ℝ F p.1 (tangentToAmbient p v)) :=
    (tangentToAmbient (restrictToAmbient U F p)).injective
      ((mfderiv_restrictToAmbient_apply U F p v).trans
        ((tangentToAmbient (restrictToAmbient U F p)).apply_symm_apply _).symm)
  rw [hmf]

/-- Pullback equality bridge for `pullbackOpens`: if `g` is positive definite on `V : Opens E'`
(in finite dimensions) and `(pullbackOpens U V F hF hMap g).pseudoDist x y = 0` on a connected
domain `U`, then `F x.1 = F y.1`. -/
theorem eq_of_metricEquiv_pullbackOpens {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E')
    [ConnectedSpace U] [ConnectedSpace V] {k : ℕ∞ω} (F : E → E')
    (hF : ContDiffOn ℝ (k + 1) F U) (hMap : MapsTo F U V)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k V) (hg : g.IsPosDef)
    {x y : U} (hxy : MetricEquiv (pullbackOpens U V F hF hMap g) x y) :
    F x.1 = F y.1 := by
  have hle : g.pseudoDist (restrictOpens U V F hMap x) (restrictOpens U V F hMap y) ≤
      (pullbackOpens U V F hF hMap g).pseudoDist x y := by
    rw [pseudoDist_congr_form (pullbackOpens_form_eq U V F hF hMap g)]
    exact g.le_pseudoDist_pullback (restrictOpens U V F hMap)
      (contMDiff_restrictOpens U V F hF hMap) x y
  have hzero : g.pseudoDist (restrictOpens U V F hMap x) (restrictOpens U V F hMap y) = 0 :=
    le_antisymm (hle.trans_eq hxy) (g.pseudoDist_nonneg _ _)
  rw [← restrictOpens_coe U V F hMap x, ← restrictOpens_coe U V F hMap y]
  exact congrArg Subtype.val (eq_of_pseudoDist_eq_zero_of_isPosDef V g hg hzero)

/-- Pullback equality bridge for `pullbackFromAmbient`: if `g` is positive definite on `E'`
(in finite dimensions) and `(pullbackFromAmbient U F hF g).pseudoDist x y = 0` on a connected
domain `U`, then `F x.1 = F y.1`. -/
theorem eq_of_metricEquiv_pullbackFromAmbient {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] (U : TopologicalSpace.Opens E) [ConnectedSpace U]
    {k : ℕ∞ω} (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k E') (hg : g.IsPosDef)
    {x y : U} (hxy : MetricEquiv (pullbackFromAmbient U F hF g) x y) :
    F x.1 = F y.1 := by
  have hle : g.pseudoDist (restrictToAmbient U F x) (restrictToAmbient U F y) ≤
      (pullbackFromAmbient U F hF g).pseudoDist x y := by
    rw [pseudoDist_congr_form (pullbackFromAmbient_form_eq U F hF g)]
    exact g.le_pseudoDist_pullback (restrictToAmbient U F) (contMDiff_restrictToAmbient U F hF) x y
  have hzero : g.pseudoDist (restrictToAmbient U F x) (restrictToAmbient U F y) = 0 :=
    le_antisymm (hle.trans_eq hxy) (g.pseudoDist_nonneg _ _)
  rw [restrictToAmbient_apply, restrictToAmbient_apply] at hzero
  exact eq_of_pseudoDist_eq_zero_of_isPosDef_ambient g hg hzero

/-- Null-curve equivalence bridge for `pullbackFromAmbient`, without `[ConnectedSpace U]` or
`[FiniteDimensional ℝ E]`: if `x` and `y` are joined by a null curve for
`pullbackFromAmbient U F hF g` and `g` is positive definite, then `F x.1 = F y.1`. -/
theorem eq_of_nullCurveEquiv_pullbackFromAmbient {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (U : TopologicalSpace.Opens E) {k : ℕ∞ω} (F : E → E')
    (hF : ContDiffOn ℝ (k + 1) F U) (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k E')
    (hg : g.IsPosDef) {x y : U} (hxy : NullCurveEquiv (pullbackFromAmbient U F hF g) x y) :
    F x.1 = F y.1 := by
  obtain ⟨γ, hγ, h0, h1⟩ := hxy
  rw [isNullCurve_iff_pseudoLength_eq_zero] at hγ
  have hlen : g.pseudoLength (restrictToAmbient U F ∘ γ) 0 1 = 0 := by
    rw [← g.pseudoLength_pullback (restrictToAmbient U F) (contMDiff_restrictToAmbient U F hF) hγ.1,
      ← pseudoLength_congr_form (pullbackFromAmbient_form_eq U F hF g), hγ.2]
  have hcomp := Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγ.1
    ((contMDiff_restrictToAmbient U F hF).of_le le_add_self)
  simpa [restrictToAmbient_apply, h0, h1] using
    (g.eqOn_const_of_pseudoLength_eq_zero hg hcomp hlen 1 ⟨zero_le_one, le_rfl⟩).symm

end PosDefSeparation

end

end Papers.arxiv_2404_06104
