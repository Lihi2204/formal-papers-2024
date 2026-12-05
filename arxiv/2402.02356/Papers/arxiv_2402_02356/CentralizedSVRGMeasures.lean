/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Centralized SVRG Geometric-Epoch and Outer-Loop Sampling Measures (`arXiv:2402.02356v1`)

Defines the finite-tape (`centTapeMeasure`), single-epoch (`centEpochMeasure`), and multi-epoch
product (`centOuterMeasure`) probability measures used in Section C (`appendix.tex:1145-1184`).

## Main declarations

* `CentEpochSample`: joint sample space `Σ t : ℕ, (Fin (t + 1) → Ω)` for one centralized epoch.
* `centTapeMeasure`, `isProbabilityMeasure_centTapeMeasure`, `integral_centTapeMeasure_eq_sum`,
  `integral_centTapeMeasure_succ`: fixed-length tape probability measure and prefix disintegration.
* `centEpochMeasure`, `isProbabilityMeasure_centEpochMeasure`,
  `integrable_centEpochMeasure_iff_geometric`, `integral_centEpochMeasure_eq_geometric`:
  `Geom(p)`-length epoch measure and tower identity.
* `centOuterMeasure`, `isProbabilityMeasure_centOuterMeasure`, `integrable_centOuterMeasure_snoc`,
  `integral_centOuterMeasure_succ`: `K`-epoch outer product measure and induction tools.

## Source correspondence

* `appendix.tex:1148-1180`: sampling measures for centralized SVRG inner and outer loops.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section CentMeasures

/-- Joint sample space for one centralized SVRG epoch: termination index `t : ℕ` together with a
finite tape of `t + 1` per-step draws from `Ω`. -/
abbrev CentEpochSample (Ω : Type*) : Type _ := Σ t : ℕ, (Fin (t + 1) → Ω)

private def snocEquiv (α : Type*) (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun ξ := (fun s ↦ ξ s.castSucc, ξ (Fin.last k))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)
  right_inv _ := funext fun s ↦
    Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) s

private def snocSigmaEquiv (α : Type*) (k : ℕ) :
    (Σ _ : Fin k → α, α) ≃ (Fin (k + 1) → α) where
  toFun q := Fin.snoc (α := fun _ ↦ α) q.1 q.2
  invFun ξ := ⟨fun s ↦ ξ s.castSucc, ξ (Fin.last k)⟩
  left_inv := fun ⟨_, _⟩ ↦ Sigma.ext (funext fun _ ↦ by simp) (heq_of_eq (by simp))
  right_inv _ := funext fun s ↦
    Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) s

/-- Singleton measurability for `CentEpochSample Ω` whenever `Ω` has measurable singletons. -/
theorem measurableSingletonClass_centEpochSample (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] : MeasurableSingletonClass (CentEpochSample Ω) :=
  ⟨fun ⟨t, ξ⟩ ↦ by
    change MeasurableSet[⨅ a, MeasurableSpace.map (Sigma.mk a) inferInstance] _
    rw [MeasurableSpace.measurableSet_iInf]; intro s
    change MeasurableSet (Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (CentEpochSample Ω)))
    by_cases h : s = t
    · subst h
      rw [show Sigma.mk s ⁻¹' ({⟨s, ξ⟩} : Set (CentEpochSample Ω)) = {ξ} by ext; simp]
      exact measurableSet_singleton ξ
    · rw [show Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (CentEpochSample Ω)) = ∅ by ext; simp [h]]
      exact MeasurableSet.empty⟩

private lemma sum_dirac_smul_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ≥0∞) (a : α) : (Measure.sum fun x ↦ w x • Measure.dirac x) {a} = w a := by
  rw [Measure.sum_apply _ (MeasurableSet.singleton a), tsum_eq_single a]
  · simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton a)]
  · intro x h; simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton a), h]

private lemma sum_dirac_smul_univ {α : Type*} [MeasurableSpace α] (w : α → ℝ≥0∞) :
    (Measure.sum fun x ↦ w x • Measure.dirac x) univ = ∑' x, w x := by
  rw [Measure.sum_apply _ MeasurableSet.univ]; simp only [smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]

/-- Finite product probability measure on `k`-step draw tapes `Fin k → Ω` induced by `μ`. -/
def centTapeMeasure {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (μ : Measure Ω) :
    Measure (Fin k → Ω) :=
  Measure.sum fun ξ : Fin k → Ω ↦ (∏ s : Fin k, μ {ξ s}) • Measure.dirac ξ

theorem centTapeMeasure_def {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (μ : Measure Ω) :
    centTapeMeasure k μ =
      Measure.sum fun ξ : Fin k → Ω ↦ (∏ s : Fin k, μ {ξ s}) • Measure.dirac ξ := by rfl

private lemma centTapeMeasure_singleton {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (k : ℕ) (μ : Measure Ω) (ξ : Fin k → Ω) :
    centTapeMeasure k μ {ξ} = ∏ s : Fin k, μ {ξ s} := sum_dirac_smul_singleton _ ξ

private lemma sum_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [hν : IsProbabilityMeasure ν] :
    ∑ x : α, ν {x} = 1 := by
  rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ MeasurableSet.singleton _),
    show (⋃ x ∈ Finset.univ, ({x} : Set α)) = univ by ext; simp, hν.measure_univ]

theorem isProbabilityMeasure_centTapeMeasure {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (centTapeMeasure k μ) := by
  let : Fintype Ω := Fintype.ofFinite Ω
  refine ⟨?_⟩
  rw [centTapeMeasure_def, sum_dirac_smul_univ, tsum_fintype]
  have hω := sum_singleton_eq_one μ
  induction k with
  | zero => simp
  | succ d ih =>
    rw [← Fintype.sum_equiv (snocEquiv Ω d) (fun p ↦ ∏ s : Fin (d + 1), μ {snocEquiv Ω d p s})
      (fun ξ ↦ ∏ s : Fin (d + 1), μ {ξ s}) (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsplit : ∀ ξ₀ : Fin d → Ω, ∀ ω : Ω, ∏ s : Fin (d + 1), μ {snocEquiv Ω d (ξ₀, ω) s} =
        (∏ s : Fin d, μ {ξ₀ s}) * μ {ω} := fun ξ₀ ω ↦ by
      rw [Fin.prod_univ_castSucc]; simp [snocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hsplit, ← Finset.mul_sum, hω, mul_one, ih]

private lemma centTapeMeasure_singleton_real {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (k : ℕ) (μ : Measure Ω) (ξ : Fin k → Ω) :
    (centTapeMeasure k μ).real {ξ} = ∏ s : Fin k, μ.real {ξ s} := by
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [measureReal_def, centTapeMeasure_singleton, ENNReal.toReal_prod]; rfl

theorem integral_centTapeMeasure_eq_sum {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : (Fin k → Ω) → E) :
    ∫ ξ, φ ξ ∂centTapeMeasure k μ = ∑ ξ : Fin k → Ω, (centTapeMeasure k μ).real {ξ} • φ ξ := by
  have := isProbabilityMeasure_centTapeMeasure k μ
  rw [integral_countable Integrable.of_finite, tsum_fintype]

theorem integral_centTapeMeasure_succ {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : (Fin (k + 1) → Ω) → E) :
    ∫ ξ, φ ξ ∂centTapeMeasure (k + 1) μ =
      ∫ ξ₀, (∫ ω, φ (Fin.snoc ξ₀ ω) ∂μ) ∂centTapeMeasure k μ := by
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [integral_centTapeMeasure_eq_sum, integral_centTapeMeasure_eq_sum]
  have hsum : ∑ ξ : Fin (k + 1) → Ω, (centTapeMeasure (k + 1) μ).real {ξ} • φ ξ =
      ∑ ξ₀ : Fin k → Ω, ∑ ω : Ω,
        ((centTapeMeasure k μ).real {ξ₀} * μ.real {ω}) • φ (Fin.snoc ξ₀ ω) := by
    rw [← Fintype.sum_equiv (snocEquiv Ω k)
        (fun p ↦ (centTapeMeasure (k + 1) μ).real {snocEquiv Ω k p} • φ (snocEquiv Ω k p))
        (fun ξ ↦ (centTapeMeasure (k + 1) μ).real {ξ} • φ ξ) (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ₀ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    dsimp only [snocEquiv, Equiv.coe_fn_mk]
    rw [centTapeMeasure_singleton_real, centTapeMeasure_singleton_real, Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsum]; refine Finset.sum_congr rfl fun ξ₀ _ ↦ ?_
  rw [integral_countable Integrable.of_finite, tsum_fintype, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ (smul_smul _ _ _).symm

/-- Single-epoch probability measure for centralized SVRG: `t ~ geometricMeasure p`, and
conditional on `t`, step draws follow `centTapeMeasure (t + 1) μ`. -/
def centEpochMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : unitInterval) :
    Measure (CentEpochSample Ω) :=
  Measure.sum fun e : CentEpochSample Ω ↦
    (geometricMeasure p {e.1} * centTapeMeasure (e.1 + 1) μ {e.2}) • Measure.dirac e

theorem centEpochMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : unitInterval) :
    centEpochMeasure μ p = Measure.sum fun e : CentEpochSample Ω ↦
      (geometricMeasure p {e.1} * centTapeMeasure (e.1 + 1) μ {e.2}) • Measure.dirac e := by rfl

private lemma centEpochMeasure_weight_ne_top {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (e : CentEpochSample Ω) :
    geometricMeasure p {e.1} * centTapeMeasure (e.1 + 1) μ {e.2} ≠ ⊤ := by
  have := isProbabilityMeasure_centTapeMeasure (e.1 + 1) μ
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

private lemma centEpochMeasure_singleton {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (p : unitInterval) (e : CentEpochSample Ω) :
    centEpochMeasure μ p {e} = geometricMeasure p {e.1} * centTapeMeasure (e.1 + 1) μ {e.2} := by
  have := measurableSingletonClass_centEpochSample Ω; exact sum_dirac_smul_singleton _ e

theorem isProbabilityMeasure_centEpochMeasure {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval) :
    IsProbabilityMeasure (centEpochMeasure μ p) := by
  let : Fintype Ω := Fintype.ofFinite Ω
  refine ⟨?_⟩
  rw [centEpochMeasure_def, sum_dirac_smul_univ, tsum_sigma']
  have hfiber : ∀ t : ℕ, (∑' ξ : Fin (t + 1) → Ω,
      geometricMeasure p {t} * centTapeMeasure (t + 1) μ {ξ}) = geometricMeasure p {t} := fun t ↦ by
    have := isProbabilityMeasure_centTapeMeasure (t + 1) μ
    rw [ENNReal.tsum_mul_left, tsum_fintype, sum_singleton_eq_one, mul_one]
  simp_rw [hfiber]
  rw [← measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ MeasurableSet.singleton _),
    Set.iUnion_of_singleton, measure_univ]

theorem integrable_centEpochMeasure_iff_geometric {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : unitInterval) (g : CentEpochSample Ω → E) :
    Integrable g (centEpochMeasure μ p) ↔
      Integrable (fun t : ℕ ↦ ∫ ξ, ‖g ⟨t, ξ⟩‖ ∂centTapeMeasure (t + 1) μ)
        (geometricMeasure p) := by
  let : Fintype Ω := Fintype.ofFinite Ω
  have := measurableSingletonClass_centEpochSample Ω
  rw [centEpochMeasure_def, integrable_sum_dirac_iff (centEpochMeasure_weight_ne_top μ p),
    show geometricMeasure p = Measure.sum fun t : ℕ ↦ geometricMeasure p {t} • Measure.dirac t
      from (Measure.sum_smul_dirac (geometricMeasure p)).symm,
    integrable_sum_dirac_iff (fun t ↦ measure_ne_top _ _)]
  simp_rw [sum_dirac_smul_singleton]
  have hnorm_eq : ∀ t : ℕ,
      (geometricMeasure p {t}).toReal * ‖∫ ξ, ‖g ⟨t, ξ⟩‖ ∂centTapeMeasure (t + 1) μ‖ =
        ∑' ξ : Fin (t + 1) → Ω,
          (geometricMeasure p {t} * centTapeMeasure (t + 1) μ {ξ}).toReal * ‖g ⟨t, ξ⟩‖ :=
    fun t ↦ by
      rw [tsum_fintype, integral_centTapeMeasure_eq_sum,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ smul_nonneg measureReal_nonneg
          (norm_nonneg _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_mul, measureReal_def, mul_assoc]
  simp_rw [hnorm_eq]
  exact ⟨fun h ↦ (summable_sigma_of_nonneg
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp h |>.2,
    fun h ↦ (summable_sigma_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (norm_nonneg _))).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, h⟩⟩

theorem integral_centEpochMeasure_eq_geometric {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    {g : CentEpochSample Ω → E} (hg : Integrable g (centEpochMeasure μ p)) :
    ∫ e, g e ∂centEpochMeasure μ p =
      ∫ t, (∫ ξ, g ⟨t, ξ⟩ ∂centTapeMeasure (t + 1) μ) ∂geometricMeasure p := by
  let : Fintype Ω := Fintype.ofFinite Ω
  have := measurableSingletonClass_centEpochSample Ω
  have hg_geom : Integrable (fun t : ℕ ↦ ∫ ξ, g ⟨t, ξ⟩ ∂centTapeMeasure (t + 1) μ)
      (geometricMeasure p) := ((integrable_centEpochMeasure_iff_geometric μ p g).mp hg).mono'
    MeasureTheory.AEStronglyMeasurable.of_discrete
    (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
  rw [integral_countable hg, integral_countable hg_geom]
  have hsum_norm :
      Summable fun e : CentEpochSample Ω ↦ (centEpochMeasure μ p).real {e} * ‖g e‖ :=
    ((integrable_sum_dirac_iff (centEpochMeasure_weight_ne_top μ p)).mp
      (by simpa [centEpochMeasure_def] using hg)).congr fun e ↦ by
      rw [measureReal_def, centEpochMeasure_singleton]
  have hsum_e : Summable fun e : CentEpochSample Ω ↦ (centEpochMeasure μ p).real {e} • g e :=
    Summable.of_norm_bounded hsum_norm fun e ↦ by
      rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  rw [hsum_e.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun t ↦ ?_
  rw [tsum_fintype, integral_centTapeMeasure_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [measureReal_def, centEpochMeasure_singleton, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, smul_smul]

/-- Product probability measure over `K` independent centralized SVRG epochs. -/
def centOuterMeasure {Ω : Type*} [MeasurableSpace Ω] (K : ℕ) (μ : Measure Ω) (p : unitInterval) :
    Measure (Fin K → CentEpochSample Ω) :=
  Measure.sum fun ξ : Fin K → CentEpochSample Ω ↦
    (∏ j : Fin K, centEpochMeasure μ p {ξ j}) • Measure.dirac ξ

theorem centOuterMeasure_def {Ω : Type*} [MeasurableSpace Ω] (K : ℕ) (μ : Measure Ω)
    (p : unitInterval) :
    centOuterMeasure K μ p = Measure.sum fun ξ : Fin K → CentEpochSample Ω ↦
      (∏ j : Fin K, centEpochMeasure μ p {ξ j}) • Measure.dirac ξ := by rfl

private lemma centOuterWeight_ne_top {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (K : ℕ) (ξ : Fin K → CentEpochSample Ω) : (∏ j : Fin K, centEpochMeasure μ p {ξ j}) ≠ ⊤ := by
  have := isProbabilityMeasure_centEpochMeasure μ p
  exact (ENNReal.prod_lt_top (fun _ _ ↦ measure_lt_top _ _)).ne

private lemma centOuterWeight_snoc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : unitInterval) (K : ℕ) (ξ₀ : Fin K → CentEpochSample Ω) (c : CentEpochSample Ω) :
    (∏ j : Fin (K + 1), centEpochMeasure μ p
        {Fin.snoc (α := fun _ ↦ CentEpochSample Ω) ξ₀ c j}) =
      (∏ j : Fin K, centEpochMeasure μ p {ξ₀ j}) * centEpochMeasure μ p {c} := by
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma centOuterMeasure_singleton {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (K : ℕ) (μ : Measure Ω) (p : unitInterval)
    (ξ : Fin K → CentEpochSample Ω) :
    centOuterMeasure K μ p {ξ} = ∏ j : Fin K, centEpochMeasure μ p {ξ j} := by
  have := measurableSingletonClass_centEpochSample Ω; exact sum_dirac_smul_singleton _ ξ

theorem isProbabilityMeasure_centOuterMeasure {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (K : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : unitInterval) : IsProbabilityMeasure (centOuterMeasure K μ p) := by
  refine ⟨?_⟩
  have := measurableSingletonClass_centEpochSample Ω
  rw [centOuterMeasure_def, sum_dirac_smul_univ]
  have hce : ∑' c : CentEpochSample Ω, centEpochMeasure μ p {c} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ MeasurableSet.singleton _),
      Set.iUnion_of_singleton, (isProbabilityMeasure_centEpochMeasure μ p).measure_univ]
  induction K with
  | zero => simp
  | succ d ih =>
    rw [← Equiv.tsum_eq (snocSigmaEquiv (CentEpochSample Ω) d), tsum_sigma']
    simp_rw [snocSigmaEquiv, Equiv.coe_fn_mk, centOuterWeight_snoc, ENNReal.tsum_mul_left,
      hce, mul_one, ih]

theorem integrable_centOuterMeasure_snoc {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : unitInterval) {φ : (Fin (K + 1) → CentEpochSample Ω) → ℝ} (hnn : ∀ ξ, 0 ≤ φ ξ)
    (hfiber : ∀ ξ₀, Integrable (fun e ↦ φ (Fin.snoc ξ₀ e)) (centEpochMeasure μ p))
    (hbase : Integrable (fun ξ₀ ↦ ∫ e, φ (Fin.snoc ξ₀ e) ∂centEpochMeasure μ p)
      (centOuterMeasure K μ p)) : Integrable φ (centOuterMeasure (K + 1) μ p) := by
  have := measurableSingletonClass_centEpochSample Ω
  rw [centOuterMeasure_def, integrable_sum_dirac_iff (centOuterWeight_ne_top μ p (K + 1)),
    ← Equiv.summable_iff (snocSigmaEquiv (CentEpochSample Ω) K)]
  refine (summable_sigma_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mpr
    ?_
  simp_rw [snocSigmaEquiv, Equiv.coe_fn_mk, show ∀ (ξ₀ : Fin K → CentEpochSample Ω)
      (c : CentEpochSample Ω), (∏ j : Fin (K + 1), centEpochMeasure μ p
        {Fin.snoc (α := fun _ ↦ CentEpochSample Ω) ξ₀ c j}).toReal * ‖φ (Fin.snoc ξ₀ c)‖ =
      (∏ j : Fin K, centEpochMeasure μ p {ξ₀ j}).toReal *
        ((centEpochMeasure μ p {c}).toReal * φ (Fin.snoc ξ₀ c)) from fun ξ₀ c ↦ by
    rw [centOuterWeight_snoc, ENNReal.toReal_mul, Real.norm_of_nonneg (hnn _), mul_assoc]]
  refine ⟨fun ξ₀ ↦ ((integrable_sum_dirac_iff (centEpochMeasure_weight_ne_top μ p)).mp
      (by simpa [centEpochMeasure_def] using hfiber ξ₀) |>.congr fun c ↦ by
        rw [← centEpochMeasure_singleton, Real.norm_of_nonneg (hnn _)]).mul_left _, ?_⟩
  refine ((integrable_sum_dirac_iff (centOuterWeight_ne_top μ p K)).mp
      (by simpa [centOuterMeasure_def] using hbase)).congr fun ξ₀ ↦ ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hnn _), integral_countable (hfiber ξ₀)]
  simp_rw [smul_eq_mul, measureReal_def]; rw [tsum_mul_left]

theorem integral_centOuterMeasure_succ {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : unitInterval) {φ : (Fin (K + 1) → CentEpochSample Ω) → ℝ}
    (hφ : Integrable φ (centOuterMeasure (K + 1) μ p)) :
    Integrable (fun ξ₀ ↦ ∫ e, φ (Fin.snoc ξ₀ e) ∂centEpochMeasure μ p)
        (centOuterMeasure K μ p) ∧
      ∫ ξ, φ ξ ∂centOuterMeasure (K + 1) μ p =
        ∫ ξ₀, (∫ e, φ (Fin.snoc ξ₀ e) ∂centEpochMeasure μ p) ∂centOuterMeasure K μ p := by
  have := measurableSingletonClass_centEpochSample Ω
  let e := snocSigmaEquiv (CentEpochSample Ω) K
  have hsum_norm : Summable fun q : Σ _ : Fin K → CentEpochSample Ω, CentEpochSample Ω ↦
      (∏ j : Fin K, centEpochMeasure μ p {q.1 j}).toReal *
        ((centEpochMeasure μ p {q.2}).toReal * ‖φ (Fin.snoc q.1 q.2)‖) := by
    refine ((Equiv.summable_iff e).mpr <| (integrable_sum_dirac_iff
      (centOuterWeight_ne_top μ p (K + 1))).mp (by simpa [centOuterMeasure_def] using hφ)).congr
      fun q ↦ ?_
    change (∏ j : Fin (K + 1), centEpochMeasure μ p
        {Fin.snoc (α := fun _ ↦ CentEpochSample Ω) q.1 q.2 j}).toReal * ‖φ (Fin.snoc q.1 q.2)‖ = _
    rw [centOuterWeight_snoc, ENNReal.toReal_mul, mul_assoc]
  have hsig := (summable_sigma_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)))).mp hsum_norm
  have hfib_of_ne : ∀ ξ₀, (∏ j : Fin K, centEpochMeasure μ p {ξ₀ j}) ≠ 0 →
      Integrable (fun c ↦ φ (Fin.snoc ξ₀ c)) (centEpochMeasure μ p) := fun ξ₀ hw0 ↦ by
    have hwpos := ENNReal.toReal_pos hw0 (centOuterWeight_ne_top μ p K ξ₀)
    rw [centEpochMeasure_def, integrable_sum_dirac_iff (centEpochMeasure_weight_ne_top μ p)]
    exact ((hsig.1 ξ₀).mul_left ((∏ j : Fin K, centEpochMeasure μ p {ξ₀ j}).toReal)⁻¹).congr
      fun c ↦ by rw [← centEpochMeasure_singleton μ p c, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ hwpos.ne', one_mul]
  have hbase : Integrable (fun ξ₀ ↦ ∫ c, φ (Fin.snoc ξ₀ c) ∂centEpochMeasure μ p)
      (centOuterMeasure K μ p) := by
    rw [centOuterMeasure_def, integrable_sum_dirac_iff (centOuterWeight_ne_top μ p K)]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun ξ₀ ↦ ?_) hsig.2
    by_cases hw0 : (∏ j : Fin K, centEpochMeasure μ p {ξ₀ j}) = 0
    · simp [hw0]
    · dsimp only; rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq <| by
        rw [integral_countable (hfib_of_ne ξ₀ hw0).norm]; simp_rw [smul_eq_mul, measureReal_def])
        ENNReal.toReal_nonneg
  refine ⟨hbase, ?_⟩
  rw [integral_countable hφ, integral_countable hbase]
  have hsum_s : Summable fun q : Σ _ : Fin K → CentEpochSample Ω, CentEpochSample Ω ↦
      (∏ j : Fin K, centEpochMeasure μ p {q.1 j}).toReal *
        ((centEpochMeasure μ p {q.2}).toReal * φ (Fin.snoc q.1 q.2)) :=
    Summable.of_norm_bounded hsum_norm fun _ ↦ by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have htsum_eq : (∑' q : Σ _ : Fin K → CentEpochSample Ω, CentEpochSample Ω,
        (centOuterMeasure (K + 1) μ p).real {e q} • φ (e q)) =
      ∑' q : Σ _ : Fin K → CentEpochSample Ω, CentEpochSample Ω,
        (∏ j : Fin K, centEpochMeasure μ p {q.1 j}).toReal *
          ((centEpochMeasure μ p {q.2}).toReal * φ (Fin.snoc q.1 q.2)) :=
    tsum_congr fun q ↦ by
      simp only [e, snocSigmaEquiv, Equiv.coe_fn_mk, smul_eq_mul, measureReal_def,
        centOuterMeasure_singleton, centOuterWeight_snoc, ENNReal.toReal_mul, mul_assoc]
  rw [← Equiv.tsum_eq e (f := fun ξ ↦ (centOuterMeasure (K + 1) μ p).real {ξ} • φ ξ), htsum_eq,
    hsum_s.tsum_sigma' fun ξ₀ ↦ (hsig.1 ξ₀).of_norm_bounded_eventually (by
      filter_upwards with c
      rw [norm_mul, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg ENNReal.toReal_nonneg])]
  refine tsum_congr fun ξ₀ ↦ ?_
  rw [smul_eq_mul, measureReal_def, centOuterMeasure_singleton]
  by_cases hw0 : (∏ j : Fin K, centEpochMeasure μ p {ξ₀ j}) = 0
  · simp [hw0]
  · rw [integral_countable (hfib_of_ne ξ₀ hw0)]
    simp_rw [smul_eq_mul, measureReal_def]; rw [tsum_mul_left]

end CentMeasures

end Papers.arxiv_2402_02356

end
