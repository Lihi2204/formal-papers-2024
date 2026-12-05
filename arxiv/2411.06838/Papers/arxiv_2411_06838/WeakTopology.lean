module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06838.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Generalized Wasserstein Barycenters: Weak Wasserstein Topology on `𝒫₂(H)`

This module formalizes the weak Hilbert space model `WeakBilin (innerₗ H)`, the weak Wasserstein
topology `𝒫₂^w(H)` (`weakWassersteinTopology`) induced by weak subquadratic test functions
`C₂^w(H)` (`IsWeakSubquadraticTest`) from Section 2.2 (`ssec:weak`) of Tornabene, Veneroni, and
Savaré, *Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`), together with:
- Weak compactness and metrizability of norm-bounded closed balls in `WeakBilin (innerₗ H)`;
- Coincidence of the weak and strong Borel σ-algebras when `H` is separable;
- Lower semicontinuity of `secondMomentSq` along narrowly convergent sequences with bounded
  second moments;
- Bounded-continuous integral extensionality on `ProbabilityMeasure (WeakBilin (innerₗ H))` and
  `ProbabilityMeasure (H × WeakBilin (innerₗ H))`, and sequential compactness extraction under
  compact metrizable exhaustions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_06838

section WeakSpaceDefs

/-- The identity linear equivalence identifying a real inner product space `H` with its weak
topology model `WeakBilin (innerₗ H)`. -/
def toWeak (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H ≃ₗ[ℝ] WeakBilin (innerₗ H) :=
  LinearEquiv.refl ℝ H

/-- Definitional unfolding lemma for `toWeak`. -/
theorem toWeak_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    toWeak H = LinearEquiv.refl ℝ H := by
  unfold toWeak
  rfl

/-- Evaluation of `toWeak H` on a vector `x : H`. -/
@[simp]
theorem toWeak_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) :
    (toWeak H x : H) = x := by
  rw [toWeak_def]
  rfl

/-- Evaluation of `(toWeak H).symm` on a vector `y : WeakBilin (innerₗ H)`. -/
@[simp]
theorem toWeak_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : WeakBilin (innerₗ H)) :
    (toWeak H).symm y = y := by
  rw [toWeak_def]
  rfl

/-- Borel measurable space on `WeakBilin (innerₗ H)`. -/
abbrev weakMeasurableSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    MeasurableSpace (WeakBilin (innerₗ H)) :=
  borel (WeakBilin (innerₗ H))

end WeakSpaceDefs

section WeakSpaceProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Injectivity of the inner-product pairing `innerₗ H : H →ₗ[ℝ] (H →ₗ[ℝ] ℝ)`. -/
theorem innerₗ_injective : Function.Injective (innerₗ H) := by
  intro x y h
  exact ext_inner_right ℝ fun z ↦ LinearMap.congr_fun h z

scoped instance instT2SpaceWeakBilin : T2Space (WeakBilin (innerₗ H)) :=
  (WeakBilin.isEmbedding innerₗ_injective).t2Space

/-- Continuity of the canonical map `toWeak H : H → WeakBilin (innerₗ H)`. -/
theorem continuous_toWeak : Continuous (toWeak H) := by
  refine WeakBilin.continuous_of_continuous_eval (innerₗ H) fun y ↦ ?_
  have h : (fun x : H ↦ innerₗ H (toWeak H x) y) = fun x : H ↦ ⟪x, y⟫ := by ext x; rfl
  rw [h]; fun_prop

private def weakBilinEquivWeakDual [CompleteSpace H] :
    WeakBilin (innerₗ H) ≃ₜ WeakDual ℝ H where
  toFun y := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H ((toWeak H).symm y))
  invFun φ := toWeak H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))
  left_inv y := by
    apply (toWeak H).symm.injective
    rw [toWeak_symm_apply]
    exact LinearIsometryEquiv.symm_apply_apply (InnerProductSpace.toDual ℝ H) ((toWeak H).symm y)
  right_inv φ := by
    apply WeakDual.toStrongDual.injective
    ext x
    exact congr_arg (fun ψ : StrongDual ℝ H ↦ ψ x)
      (LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H)
        (WeakDual.toStrongDual φ))
  continuous_toFun := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H) fun x ↦ ?_
    have h :
        (fun y : WeakBilin (innerₗ H) ↦
          topDualPairing ℝ H
            (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H ((toWeak H).symm y))) x) =
        fun y : WeakBilin (innerₗ H) ↦ innerₗ H y x := by ext y; rfl
    rw [h]; exact WeakBilin.eval_continuous (innerₗ H) x
  continuous_invFun := by
    refine WeakBilin.continuous_of_continuous_eval (innerₗ H) fun x ↦ ?_
    have h :
        (fun φ : WeakDual ℝ H ↦
          innerₗ H
            (toWeak H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))) x) =
        fun φ : WeakDual ℝ H ↦ topDualPairing ℝ H φ x := by
      ext φ; exact InnerProductSpace.toDual_symm_apply
    rw [h]; exact WeakBilin.eval_continuous (topDualPairing ℝ H) x

/-- Weak compactness of norm-bounded closed balls in `WeakBilin (innerₗ H)`. -/
theorem isCompact_weak_closedBall [CompleteSpace H] (R : ℝ) :
    IsCompact {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ R} := by
  have hpre :
      {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ R} =
        weakBilinEquivWeakDual ⁻¹' (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖(toWeak H).symm y‖ ≤ R ↔ ‖InnerProductSpace.toDual ℝ H ((toWeak H).symm y)‖ ≤ R
    rw [LinearIsometryEquiv.norm_map]
  rw [hpre]
  exact weakBilinEquivWeakDual.isCompact_preimage.2 (WeakDual.isCompact_closedBall 0 R)

/-- Variational norm identity on a separable inner product space `H`: there exists a sequence
`(u k)` in the closed unit ball such that `‖x‖ = ⨆ k, ⟪x, u k⟫` for every `x : H`. -/
theorem norm_eq_iSup_dense_unitBall [SeparableSpace H] :
    ∃ u : ℕ → H, (∀ k, ‖u k‖ ≤ 1) ∧ ∀ x : H, ‖x‖ = ⨆ k : ℕ, ⟪x, u k⟫ := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : Nonempty (Metric.closedBall (0 : H) 1) := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : H) 1)
  have hu_norm (k : ℕ) : ‖(u k).1‖ ≤ 1 := by
    have h := Metric.mem_closedBall.1 (u k).2; rwa [dist_zero_right] at h
  refine ⟨fun k ↦ (u k).1, hu_norm, fun x ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ⟪x, (u k).1⟫) := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc ⟪x, (u k).1⟫ ≤ |⟪x, (u k).1⟫| := le_abs_self _
      _ ≤ ‖x‖ * ‖(u k).1‖ := abs_real_inner_le_norm x (u k).1
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left (hu_norm k) (norm_nonneg x)
      _ = ‖x‖ := mul_one _
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine le_antisymm ?_ (ciSup_le fun k ↦ ?_)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let w : Metric.closedBall (0 : H) 1 := ⟨‖x‖⁻¹ • x, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hxpos), inv_mul_cancel₀ hxpos.ne']⟩
      obtain ⟨k, hk⟩ := hu.exists_mem_open Metric.isOpen_ball
        ⟨w, Metric.mem_ball_self (div_pos hε hxpos)⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hk
      have hinner : ⟪x, w.1⟫ = ‖x‖ := by
        dsimp [w]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hxpos.ne', one_mul]
      have hdiff : |⟪x, (u k).1 - w.1⟫| ≤ ‖x‖ * ‖(u k).1 - w.1‖ := abs_real_inner_le_norm x _
      have hlt : ‖x‖ * ‖(u k).1 - w.1‖ < ε := by
        calc ‖x‖ * ‖(u k).1 - w.1‖ < ‖x‖ * (ε / ‖x‖) := mul_lt_mul_of_pos_left hk hxpos
          _ = ε := mul_div_cancel₀ ε hxpos.ne'
      rw [inner_sub_right] at hdiff
      have hle : ⟪x, (u k).1⟫ ≤ ⨆ j : ℕ, ⟪x, (u j).1⟫ := le_ciSup hbdd k
      linarith [(abs_le.1 hdiff).1]
    · calc ⟪x, (u k).1⟫ ≤ |⟪x, (u k).1⟫| := le_abs_self _
        _ ≤ ‖x‖ * ‖(u k).1‖ := abs_real_inner_le_norm x (u k).1
        _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left (hu_norm k) (norm_nonneg x)
        _ = ‖x‖ := mul_one _

private theorem lowerSemicontinuous_weak_norm [SeparableSpace H] :
    LowerSemicontinuous (fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖) := by
  obtain ⟨u, hu1, hu⟩ := norm_eq_iSup_dense_unitBall (H := H)
  have heq : (fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖) =
      fun y : WeakBilin (innerₗ H) ↦ ⨆ k : ℕ, innerₗ H y (u k) := by
    ext y; exact hu ((toWeak H).symm y)
  rw [heq]
  refine lowerSemicontinuous_ciSup
    (f := fun k (y : WeakBilin (innerₗ H)) ↦ innerₗ H y (u k)) ?_ fun k ↦
      (WeakBilin.eval_continuous (innerₗ H) (u k)).lowerSemicontinuous
  intro y
  refine ⟨‖(toWeak H).symm y‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  calc innerₗ H y (u k) = ⟪(toWeak H).symm y, u k⟫ := rfl
    _ ≤ |⟪(toWeak H).symm y, u k⟫| := le_abs_self _
    _ ≤ ‖(toWeak H).symm y‖ * ‖u k‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖(toWeak H).symm y‖ * 1 := mul_le_mul_of_nonneg_left (hu1 k) (norm_nonneg _)
    _ = ‖(toWeak H).symm y‖ := mul_one _

private theorem isClosed_weak_closedBall [SeparableSpace H] (R : ℝ) :
    IsClosed {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ R} :=
  lowerSemicontinuous_weak_norm.isClosed_preimage R

/-- Metrizability of norm-bounded closed balls in `WeakBilin (innerₗ H)` when `H` is complete
and separable. -/
theorem metrizableSpace_weak_closedBall [CompleteSpace H] [SeparableSpace H] (R : ℝ) :
    MetrizableSpace {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ R} := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  let ψ : {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ R} → ℕ → ℝ :=
    fun y j ↦ innerₗ H y.1 (d j)
  have hcont : ∀ j, Continuous (fun y ↦ ψ y j) := fun j ↦
    (WeakBilin.eval_continuous (innerₗ H) (d j)).comp continuous_subtype_val
  have hinj : Pairwise fun y₁ y₂ ↦ ∃ j, ψ y₁ j ≠ ψ y₂ j := by
    intro y₁ y₂ hne
    by_contra hall
    push Not at hall
    apply hne
    apply Subtype.ext
    apply (toWeak H).symm.injective
    apply ext_inner_right ℝ
    intro z
    have heq_dense :
        (fun w : H ↦ ⟪(toWeak H).symm y₁.1, w⟫) ∘ d =
          (fun w : H ↦ ⟪(toWeak H).symm y₂.1, w⟫) ∘ d := by
      ext j; exact hall j
    exact congr_fun (hd.equalizer (by fun_prop) (by fun_prop) heq_dense) z
  have : CompactSpace {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ R} :=
    isCompact_iff_compactSpace.1 (isCompact_weak_closedBall R)
  exact Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating _ hcont hinj

/-- Coincidence of the weak Borel σ-algebra on `WeakBilin (innerₗ H)` with the pullback of the
norm Borel σ-algebra on `H` when `H` is separable. -/
theorem weakMeasurableSpace_eq_comap [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    weakMeasurableSpace H = MeasurableSpace.comap (toWeak H).symm ‹MeasurableSpace H› := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    refine ⟨(toWeak H) ⁻¹' U, (hU.preimage continuous_toWeak).measurableSet, ?_⟩
    ext y
    change (toWeak H) ((toWeak H).symm y) ∈ U ↔ y ∈ U
    rw [LinearEquiv.apply_symm_apply]
  · rintro s ⟨A, hA, rfl⟩
    rw [BorelSpace.measurable_eq (α := H)] at hA
    refine MeasurableSpace.generateFrom_induction
      (p := fun B _ ↦ MeasurableSet[borel (WeakBilin (innerₗ H))] ((toWeak H).symm ⁻¹' B))
      (C := {U : Set H | IsOpen U}) ?_ (by simp) (fun _ _ ih ↦ by simpa using ih.compl)
      (fun _ _ ih ↦ by simpa using MeasurableSet.iUnion ih) A hA
    intro U hU _
    have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
    have hnhds : ∀ x : U, ∃ t ∈ 𝓝 x, ∃ (c : H) (r : ℝ),
        Subtype.val '' t = Metric.closedBall c r ∧ Subtype.val '' t ⊆ U := by
      intro x
      obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.1 hU x.1 x.2
      have hsub : Metric.closedBall x.1 (r / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hrpos)).trans hrsub
      refine ⟨Subtype.val ⁻¹' Metric.closedBall x.1 (r / 2),
        continuous_subtype_val.continuousAt (Metric.closedBall_mem_nhds x.1 (half_pos hrpos)),
        x.1, r / 2, ?_, ?_⟩
      · rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      · rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]; exact hsub
    choose t ht_nhds c r ht_eq ht_sub using hnhds
    obtain ⟨S, hS_count, hS_cover⟩ := TopologicalSpace.countable_cover_nhds ht_nhds
    have hunion : U = ⋃ x ∈ S, Subtype.val '' t x := by
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hy
        have hy' : (⟨y, hy⟩ : U) ∈ ⋃ x ∈ S, t x := by rw [hS_cover]; trivial
        simp only [mem_iUnion, exists_prop] at hy'
        rcases hy' with ⟨x, hxS, hyx⟩
        exact ⟨x, hxS, ⟨y, hy⟩, hyx, rfl⟩
      · rintro ⟨x, _, hyx⟩; exact ht_sub x hyx
    rw [hunion, preimage_iUnion₂]
    refine MeasurableSet.biUnion hS_count fun x _ ↦ ?_
    rw [ht_eq x]
    have hcl : IsClosed ((toWeak H).symm ⁻¹' Metric.closedBall (c x) (r x)) := by
      have hpre :
          (toWeak H).symm ⁻¹' Metric.closedBall (c x) (r x) =
            (fun y : WeakBilin (innerₗ H) ↦ y - toWeak H (c x)) ⁻¹'
              {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ r x} := by
        ext y
        change (toWeak H).symm y ∈ Metric.closedBall (c x) (r x) ↔
          y - toWeak H (c x) ∈ {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ r x}
        rw [Metric.mem_closedBall, dist_eq_norm]; rfl
      rw [hpre]
      exact (isClosed_weak_closedBall (r x)).preimage (continuous_id.sub continuous_const)
    simpa using (MeasurableSpace.measurableSet_generateFrom
      (s := {U : Set (WeakBilin (innerₗ H)) | IsOpen U}) hcl.isOpen_compl).compl

end WeakSpaceProps

section TopologyDefs

/-- Weak subquadratic test functions `C₂^w(H)`: sequentially weakly continuous functions
`ζ : H → ℝ` with `ζ(x) / (1 + ‖x‖²) → 0` as `‖x‖ → ∞`. -/
def IsWeakSubquadraticTest {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ζ : H → ℝ) : Prop :=
  SeqContinuous (ζ ∘ (toWeak H).symm) ∧
    Tendsto (fun x : H ↦ ζ x / (1 + ‖x‖ ^ 2)) (cobounded H) (𝓝 0)

/-- Characterization lemma for `IsWeakSubquadraticTest`. -/
theorem isWeakSubquadraticTest_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ζ : H → ℝ) :
    IsWeakSubquadraticTest ζ ↔
      SeqContinuous (ζ ∘ (toWeak H).symm) ∧
        Tendsto (fun x : H ↦ ζ x / (1 + ‖x‖ ^ 2)) (cobounded H) (𝓝 0) := by
  unfold IsWeakSubquadraticTest
  exact Iff.rfl

/-- The weak Wasserstein topology on `𝒫₂(H)`, i.e., `𝒫₂^w(H)` endowed with the initial topology
induced by `μ ↦ ∫ x, ζ(x) dμ(x)` over all weak subquadratic test functions `ζ ∈ C₂^w(H)`. -/
@[instance_reducible]
def weakWassersteinTopology (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] :
    TopologicalSpace (TauCeti.WassersteinSpace 2 H) :=
  ⨅ (ζ : {ζ : H → ℝ // IsWeakSubquadraticTest ζ}),
    TopologicalSpace.induced
      (fun μ : TauCeti.WassersteinSpace 2 H ↦
        ∫ x, ζ.1 x ∂((μ : ProbabilityMeasure H) : Measure H))
      inferInstance

/-- Definitional unfolding lemma for `weakWassersteinTopology`. -/
theorem weakWassersteinTopology_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] :
    weakWassersteinTopology H =
      ⨅ (ζ : {ζ : H → ℝ // IsWeakSubquadraticTest ζ}),
        TopologicalSpace.induced
          (fun μ : TauCeti.WassersteinSpace 2 H ↦
            ∫ x, ζ.1 x ∂((μ : ProbabilityMeasure H) : Measure H))
          inferInstance := by
  unfold weakWassersteinTopology
  rfl

end TopologyDefs

section WeakProbaAndCompactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convergence in `weakWassersteinTopology H` is equivalent to convergence of integrals against
every weak subquadratic test function `ζ ∈ C₂^w(H)`. -/
theorem tendsto_weakWassersteinTopology_iff [MeasurableSpace H]
    {ι : Type*} {L : Filter ι} {μs : ι → TauCeti.WassersteinSpace 2 H}
    {μ : TauCeti.WassersteinSpace 2 H} :
    Tendsto μs L (@nhds _ (weakWassersteinTopology H) μ) ↔
      ∀ ζ : H → ℝ, IsWeakSubquadraticTest ζ →
        Tendsto (fun i ↦ ∫ x, ζ x ∂((μs i : ProbabilityMeasure H) : Measure H)) L
          (𝓝 (∫ x, ζ x ∂((μ : ProbabilityMeasure H) : Measure H))) := by
  rw [weakWassersteinTopology_def, nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff, Function.comp_def, Subtype.forall]

attribute [scoped instance] weakMeasurableSpace

scoped instance instBorelSpaceWeakBilin :
    BorelSpace (WeakBilin (innerₗ H)) :=
  ⟨rfl⟩

scoped instance instBorelSpaceProdWeakBilin [SeparableSpace H] [MeasurableSpace H]
    [BorelSpace H] :
    BorelSpace (H × WeakBilin (innerₗ H)) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  infer_instance

/-- Coincidence of the strong-weak Borel σ-algebra on `H × WeakBilin (innerₗ H)` with the
pullback of the product Borel σ-algebra on `H × H` when `H` is separable. -/
theorem strongWeakMeasurableSpace_eq_comap [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    (inferInstance : MeasurableSpace (H × WeakBilin (innerₗ H))) =
      MeasurableSpace.comap
        (fun z : H × WeakBilin (innerₗ H) ↦ (z.1, (toWeak H).symm z.2)) inferInstance := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _ =
    MeasurableSpace.comap
      (fun z : H × WeakBilin (innerₗ H) ↦ (z.1, (toWeak H).symm z.2))
      (MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _)
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp,
    weakMeasurableSpace_eq_comap, MeasurableSpace.comap_comp]
  rfl

/-- Measurability of `toWeak H : H → WeakBilin (innerₗ H)`. -/
theorem measurable_toWeak [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    Measurable (toWeak H) := by
  rw [measurable_iff_comap_le, weakMeasurableSpace_eq_comap, MeasurableSpace.comap_comp]
  have hid : (toWeak H).symm ∘ toWeak H = id := by
    ext x; change (toWeak H).symm (toWeak H x) = x; exact LinearEquiv.symm_apply_apply _ _
  rw [hid, MeasurableSpace.comap_id]

/-- Measurability of `(toWeak H).symm : WeakBilin (innerₗ H) → H`. -/
theorem measurable_toWeak_symm [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    Measurable (toWeak H).symm := by
  rw [measurable_iff_comap_le, weakMeasurableSpace_eq_comap]

/-- Pushforward of `μ ∈ 𝒫₂(H)` to a Borel probability measure on `WeakBilin (innerₗ H)`. -/
def toWeakProbabilityMeasure [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : TauCeti.WassersteinSpace 2 H) :
    ProbabilityMeasure (WeakBilin (innerₗ H)) :=
  ⟨((μ : ProbabilityMeasure H) : Measure H).map (toWeak H),
    ⟨by rw [Measure.map_apply measurable_toWeak MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

/-- Definitional unfolding lemma for `toWeakProbabilityMeasure`. -/
theorem toWeakProbabilityMeasure_def [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : TauCeti.WassersteinSpace 2 H) :
    (toWeakProbabilityMeasure μ : Measure (WeakBilin (innerₗ H))) =
      ((μ : ProbabilityMeasure H) : Measure H).map (toWeak H) := by
  unfold toWeakProbabilityMeasure
  rfl

private theorem integral_toWeakProbabilityMeasure [SeparableSpace H] [MeasurableSpace H]
    [BorelSpace H] (μ : TauCeti.WassersteinSpace 2 H) {f : WeakBilin (innerₗ H) → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(toWeakProbabilityMeasure μ : Measure (WeakBilin (innerₗ H))) =
      ∫ x, f (toWeak H x) ∂((μ : ProbabilityMeasure H) : Measure H) := by
  rw [toWeakProbabilityMeasure_def,
    integral_map measurable_toWeak.aemeasurable hf.aestronglyMeasurable]

/-- Monotone approximation of `y ↦ ‖(toWeak H).symm y‖²` on `WeakBilin (innerₗ H)` by a sequence
of nonnegative bounded weakly continuous functions. -/
theorem norm_sq_trunc_monotone_approx [SeparableSpace H] :
    ∃ (g : ℕ → WeakBilin (innerₗ H) → ℝ),
      (∀ k, Continuous (g k)) ∧ (∀ k y, 0 ≤ g k y) ∧ (∀ k y, g k y ≤ k) ∧
      (∀ k y, g k y ≤ ‖(toWeak H).symm y‖ ^ 2) ∧ (∀ y, Monotone fun k ↦ g k y) ∧
      (∀ y, Tendsto (fun k ↦ g k y) atTop (𝓝 (‖(toWeak H).symm y‖ ^ 2))) := by
  obtain ⟨u, hu1, hu⟩ := norm_eq_iSup_dense_unitBall (H := H)
  let s (k : ℕ) (y : WeakBilin (innerₗ H)) : ℝ :=
    (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun j ↦ max (innerₗ H y (u j)) 0
  let g : ℕ → WeakBilin (innerₗ H) → ℝ := fun k y ↦ min (s k y ^ 2) (k : ℝ)
  have hs_nonneg (k : ℕ) (y : WeakBilin (innerₗ H)) : 0 ≤ s k y :=
    le_trans (le_max_right _ 0) (Finset.le_sup' (f := fun j ↦ max (innerₗ H y (u j)) 0)
      (Finset.mem_range.2 (Nat.zero_lt_succ k)))
  have hs_le (k : ℕ) (y : WeakBilin (innerₗ H)) : s k y ≤ ‖(toWeak H).symm y‖ := by
    refine Finset.sup'_le _ _ fun j _ ↦ max_le ?_ (norm_nonneg _)
    calc innerₗ H y (u j) = ⟪(toWeak H).symm y, u j⟫ := rfl
      _ ≤ |⟪(toWeak H).symm y, u j⟫| := le_abs_self _
      _ ≤ ‖(toWeak H).symm y‖ * ‖u j‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(toWeak H).symm y‖ * 1 := mul_le_mul_of_nonneg_left (hu1 j) (norm_nonneg _)
      _ = ‖(toWeak H).symm y‖ := mul_one _
  have hs_mono : Monotone s := fun a b hab y ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hab)) _
  refine ⟨g, fun k ↦ Continuous.min (Continuous.pow
    (Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun j _ ↦
      (WeakBilin.eval_continuous (innerₗ H) (u j)).max continuous_const) 2) continuous_const,
    fun k y ↦ le_min (sq_nonneg _) (Nat.cast_nonneg k), fun k y ↦ min_le_right _ _,
    fun k y ↦ (min_le_left _ _).trans (pow_le_pow_left₀ (hs_nonneg k y) (hs_le k y) 2),
    fun y a b hab ↦
      min_le_min (pow_le_pow_left₀ (hs_nonneg a y) (hs_mono hab y) 2) (Nat.cast_le.2 hab),
    fun y ↦ ?_⟩
  have hbdd_sup : BddAbove (Set.range fun k : ℕ ↦ s k y) :=
    ⟨‖(toWeak H).symm y‖, by rintro _ ⟨k, rfl⟩; exact hs_le k y⟩
  have hnorm : ‖(toWeak H).symm y‖ = ⨆ k : ℕ, s k y := by
    refine le_antisymm ?_ (ciSup_le fun k ↦ hs_le k y)
    rw [hu ((toWeak H).symm y)]
    refine ciSup_le fun j ↦ (le_max_left _ 0).trans ?_
    exact (Finset.le_sup' (f := fun i ↦ max (innerₗ H y (u i)) 0)
      (Finset.mem_range.2 (Nat.lt_succ_self j))).trans (le_ciSup hbdd_sup j)
  have hpow := (hnorm ▸ tendsto_atTop_ciSup (fun a b hab ↦ hs_mono hab y) hbdd_sup).pow 2
  have hev : ∀ᶠ k in atTop, g k y = s k y ^ 2 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖(toWeak H).symm y‖ ^ 2)]
      with k hk
    exact min_eq_left ((pow_le_pow_left₀ (hs_nonneg k y) (hs_le k y) 2).trans hk)
  exact hpow.congr' (hev.mono fun _ h ↦ h.symm)

/-- Lower semicontinuity of `m₂²` along narrowly convergent sequences in `ProbabilityMeasure H_w`
with uniformly bounded second moments. -/
theorem secondMomentSq_le_liminf_of_tendsto_weakProba
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto (fun n ↦ toWeakProbabilityMeasure (μs n)) atTop
      (𝓝 (toWeakProbabilityMeasure μ)))
    (hbdd : BddAbove (Set.range fun n ↦ secondMomentSq (μs n))) :
    secondMomentSq μ ≤ liminf (fun n ↦ secondMomentSq (μs n)) atTop := by
  obtain ⟨g, hg_cont, hg_nonneg, hg_le_k, hg_le_norm_sq, hg_mono, hg_tendsto⟩ :=
    norm_sq_trunc_monotone_approx (H := H)
  have hnorm_meas : StronglyMeasurable (fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖ ^ 2) :=
    ((continuous_norm.pow 2).measurable.comp measurable_toWeak_symm).stronglyMeasurable
  have hint_w (ν : TauCeti.WassersteinSpace 2 H) :
      Integrable (fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖ ^ 2)
        (toWeakProbabilityMeasure ν : Measure (WeakBilin (innerₗ H))) := by
    rw [toWeakProbabilityMeasure_def,
      integrable_map_measure hnorm_meas.aestronglyMeasurable measurable_toWeak.aemeasurable]
    simpa [Function.comp_def] using integrable_norm_sq ν
  have hint_eq (ν : TauCeti.WassersteinSpace 2 H) :
      ∫ y, ‖(toWeak H).symm y‖ ^ 2
          ∂(toWeakProbabilityMeasure ν : Measure (WeakBilin (innerₗ H))) =
        secondMomentSq ν := by
    rw [integral_toWeakProbabilityMeasure ν hnorm_meas, secondMomentSq_def]
    simp_rw [toWeak_symm_apply]; rfl
  have hmct :
      Tendsto (fun k ↦ ∫ y, g k y ∂(toWeakProbabilityMeasure μ : Measure (WeakBilin (innerₗ H))))
        atTop (𝓝 (secondMomentSq μ)) := by
    rw [← hint_eq μ]
    exact integral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (hint_w μ).mono' (hg_cont k).aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg k y)]; exact hg_le_norm_sq k y))
      (hint_w μ) (.of_forall fun y a b hab ↦ hg_mono y hab) (.of_forall hg_tendsto)
  refine le_of_tendsto' hmct fun k ↦ ?_
  let gk_bcf : BoundedContinuousFunction (WeakBilin (innerₗ H)) ℝ :=
    ⟨⟨g k, hg_cont k⟩, 2 * (k : ℝ), fun y₁ y₂ ↦ by
      rw [Real.dist_eq, abs_le]
      have h1 := hg_nonneg k y₁; have h2 := hg_nonneg k y₂
      have hk1 := hg_le_k k y₁; have hk2 := hg_le_k k y₂
      constructor <;> linarith⟩
  have hlim_k :
      Tendsto
        (fun i ↦ ∫ y, g k y ∂(toWeakProbabilityMeasure (μs i) : Measure (WeakBilin (innerₗ H))))
        atTop (𝓝 (∫ y, g k y ∂(toWeakProbabilityMeasure μ : Measure (WeakBilin (innerₗ H))))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) gk_bcf
  have hbdd_n (n : ℕ) :
      ∫ y, g k y ∂(toWeakProbabilityMeasure (μs n) : Measure (WeakBilin (innerₗ H))) ≤
        secondMomentSq (μs n) := by
    rw [← hint_eq (μs n)]
    refine integral_mono ((hint_w (μs n)).mono' (hg_cont k).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)) (hint_w (μs n)) (hg_le_norm_sq k)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg k y)]; exact hg_le_norm_sq k y
  rw [← hlim_k.liminf_eq]
  refine liminf_le_liminf (.of_forall hbdd_n)
    ⟨0, eventually_map.2 (.of_forall fun _ ↦ integral_nonneg fun y ↦ hg_nonneg k y)⟩ ?_
  obtain ⟨S, hS⟩ := hbdd
  refine ⟨S, fun a ha ↦ ?_⟩
  obtain ⟨n, hn⟩ := (eventually_map.1 ha).exists
  exact hn.trans (hS ⟨n, rfl⟩)

/-- Separation of points in `WeakBilin (innerₗ H)` by bounded continuous functions. -/
theorem boundedContinuousFunction_separatesPoints_weakBilin
    (x y : WeakBilin (innerₗ H)) (hne : x ≠ y) :
    ∃ f : BoundedContinuousFunction (WeakBilin (innerₗ H)) ℝ, f x ≠ f y := by
  have hlin : innerₗ H ((toWeak H).symm x) ≠ innerₗ H ((toWeak H).symm y) :=
    fun h ↦ hne ((toWeak H).symm.injective (innerₗ_injective h))
  obtain ⟨v, hv⟩ : ∃ v : H,
      innerₗ H ((toWeak H).symm x) v ≠ innerₗ H ((toWeak H).symm y) v := by
    by_contra hall; push Not at hall; exact hlin (LinearMap.ext hall)
  refine ⟨⟨⟨fun z ↦ max (-1) (min 1 (innerₗ H ((toWeak H).symm (z - x)) v)),
    continuous_const.max (continuous_const.min
      ((WeakBilin.eval_continuous (innerₗ H) v).comp (continuous_id.sub continuous_const)))⟩,
    2, fun a b ↦ by
      rw [Real.dist_eq, abs_le]
      have ha1 := le_max_left (-1 : ℝ) (min 1 (innerₗ H ((toWeak H).symm (a - x)) v))
      have ha2 : max (-1 : ℝ) (min 1 (innerₗ H ((toWeak H).symm (a - x)) v)) ≤ 1 :=
        max_le (by norm_num) (min_le_left _ _)
      have hb1 := le_max_left (-1 : ℝ) (min 1 (innerₗ H ((toWeak H).symm (b - x)) v))
      have hb2 : max (-1 : ℝ) (min 1 (innerₗ H ((toWeak H).symm (b - x)) v)) ≤ 1 :=
        max_le (by norm_num) (min_le_left _ _)
      constructor <;> linarith⟩, fun h ↦ ?_⟩
  change max (-1) (min 1 (innerₗ H ((toWeak H).symm (x - x)) v)) =
    max (-1) (min 1 (innerₗ H ((toWeak H).symm (y - x)) v)) at h
  have hzero : innerₗ H ((toWeak H).symm (x - x)) v = 0 := by
    change ⟪(toWeak H).symm (x - x), v⟫ = 0
    rw [sub_self, map_zero]
    exact inner_zero_left v
  rw [hzero, min_eq_right zero_le_one, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at h
  have hsub_eq : innerₗ H ((toWeak H).symm (y - x)) v =
      innerₗ H ((toWeak H).symm y) v - innerₗ H ((toWeak H).symm x) v := by
    change ⟪(toWeak H).symm (y - x), v⟫ = ⟪(toWeak H).symm y, v⟫ - ⟪(toWeak H).symm x, v⟫
    rw [map_sub, inner_sub_left]
  have hdiff : innerₗ H ((toWeak H).symm (y - x)) v ≠ 0 := by
    rw [hsub_eq]; exact sub_ne_zero.2 hv.symm
  rcases lt_trichotomy (innerₗ H ((toWeak H).symm (y - x)) v) 0 with hlt | heq | hgt
  · have hlt' : max (-1) (min 1 (innerₗ H ((toWeak H).symm (y - x)) v)) < 0 :=
      max_lt (by norm_num) ((min_le_right _ _).trans_lt hlt)
    linarith
  · exact hdiff heq
  · have hgt' : 0 < max (-1) (min 1 (innerₗ H ((toWeak H).symm (y - x)) v)) :=
      lt_max_of_lt_right (lt_min zero_lt_one hgt)
    linarith

private theorem eq_of_forall_integral_bcf_of_generateFrom_halfspaces
    {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    (ℓ : ι → C(α, ℝ))
    (hgen : ‹MeasurableSpace α› =
      MeasurableSpace.generateFrom
        (Set.range fun p : Finset ι × (ι → ℝ) ↦ ⋂ i ∈ p.1, {x : α | ℓ i x ≤ p.2 i}))
    {μ₁ μ₂ : ProbabilityMeasure α}
    (heq : ∀ f : BoundedContinuousFunction α ℝ,
      ∫ x, f x ∂(μ₁ : Measure α) = ∫ x, f x ∂(μ₂ : Measure α)) :
    μ₁ = μ₂ := by
  let 𝒞 : Set (Set α) :=
    Set.range fun p : Finset ι × (ι → ℝ) ↦ ⋂ i ∈ p.1, {x : α | ℓ i x ≤ p.2 i}
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨⟨s₁, a₁⟩, rfl⟩ _ ⟨⟨s₂, a₂⟩, rfl⟩ _
    classical
    refine ⟨(s₁ ∪ s₂, fun i ↦ if i ∈ s₁ then (if i ∈ s₂ then min (a₁ i) (a₂ i) else a₁ i)
      else a₂ i), ?_⟩
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_union]
    constructor
    · intro h
      refine ⟨fun i hi1 ↦ ?_, fun i hi2 ↦ ?_⟩
      · have hi := h i (Or.inl hi1)
        by_cases hi2 : i ∈ s₂
        · simp only [hi1, hi2, ite_true] at hi; exact hi.trans (min_le_left _ _)
        · simp only [hi1, hi2, ite_true, ite_false] at hi; exact hi
      · have hi := h i (Or.inr hi2)
        by_cases hi1 : i ∈ s₁
        · simp only [hi1, hi2, ite_true] at hi; exact hi.trans (min_le_right _ _)
        · simp only [hi1, hi2, ite_false] at hi; exact hi
    · rintro ⟨h1, h2⟩ i (hi1 | hi2)
      · by_cases hi2' : i ∈ s₂
        · simp [hi1, hi2', le_min (h1 i hi1) (h2 i hi2')]
        · simp [hi1, hi2', h1 i hi1]
      · by_cases hi1' : i ∈ s₁
        · simp [hi1', hi2, le_min (h1 i hi1') (h2 i hi2)]
        · simp [hi1', h2 i hi2]
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite 𝒞 hgen hpi (fun S hS ↦ ?_) (by simp)
  rcases hS with ⟨⟨s, a⟩, rfl⟩
  let S : Set α := ⋂ i ∈ s, {x : α | ℓ i x ≤ a i}
  have hS_closed : IsClosed S :=
    isClosed_biInter fun i _ ↦ isClosed_le (ℓ i).continuous continuous_const
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  let ramp : ℝ → ℝ := fun t ↦ max 0 (min 1 (1 - t))
  have hramp_cont : Continuous ramp :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
  have hramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_left 0 _
  have hramp_le_one (t : ℝ) : ramp t ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hprod_cont (n : ℕ) :
      Continuous (fun x : α ↦ ∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i x - a i))) := by
    classical
    refine Finset.induction_on s continuous_const fun i s' hi ih ↦ ?_
    simp only [Finset.prod_insert hi]
    exact (hramp_cont.comp
      (continuous_const.mul ((ℓ i).continuous.sub continuous_const))).mul ih
  let φ : ℕ → BoundedContinuousFunction α ℝ := fun n ↦
    ⟨⟨fun x ↦ ∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i x - a i)), hprod_cont n⟩,
      1, fun x y ↦ by
        have hx0 : 0 ≤ ∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i x - a i)) :=
          Finset.prod_nonneg fun i _ ↦ hramp_nonneg _
        have hx1 : ∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i x - a i)) ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ ↦ hramp_nonneg _) fun i _ ↦ hramp_le_one _
        have hy0 : 0 ≤ ∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i y - a i)) :=
          Finset.prod_nonneg fun i _ ↦ hramp_nonneg _
        have hy1 : ∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i y - a i)) ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ ↦ hramp_nonneg _) fun i _ ↦ hramp_le_one _
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith⟩
  have hlim_pt (x : α) :
      Tendsto (fun n : ℕ ↦ φ n x) atTop (𝓝 (S.indicator (fun _ ↦ (1 : ℝ)) x)) := by
    by_cases hx : x ∈ S
    · have h1 (n : ℕ) : φ n x = 1 := by
        change (∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i x - a i))) = 1
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hle : ℓ i x ≤ a i := (mem_iInter₂.1 hx i hi)
        have hnonpos : ((n : ℝ) + 1) * (ℓ i x - a i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hle)
        have hmin : min 1 (1 - ((n : ℝ) + 1) * (ℓ i x - a i)) = 1 := min_eq_left (by linarith)
        simp [ramp, hmin]
      simp [hx, h1]
    · have hx_not : ∃ i ∈ s, a i < ℓ i x := by
        by_contra h; push Not at h; exact hx (mem_iInter₂.2 h)
      obtain ⟨i₀, hi₀, hlt⟩ := hx_not
      have hd : 0 < ℓ i₀ x - a i₀ := sub_pos.2 hlt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ℓ i₀ x - a i₀))
      have hev : ∀ᶠ n in atTop, φ n x = 0 := by
        filter_upwards [eventually_ge_atTop N] with n hn
        change (∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i x - a i))) = 0
        refine Finset.prod_eq_zero hi₀ ?_
        have hmul : 1 ≤ ((n : ℝ) + 1) * (ℓ i₀ x - a i₀) := by
          have h1 : 1 / (ℓ i₀ x - a i₀) ≤ (n : ℝ) + 1 :=
            hN.le.trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))
          exact (div_le_iff₀ hd).1 h1
        have hmin : min 1 (1 - ((n : ℝ) + 1) * (ℓ i₀ x - a i₀)) ≤ 0 :=
          (min_le_right _ _).trans (by linarith)
        simp [ramp, max_eq_left hmin]
      rw [indicator_of_notMem hx]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hconv (μ : ProbabilityMeasure α) :
      Tendsto (fun n : ℕ ↦ ∫ x, φ n x ∂(μ : Measure α)) atTop
        (𝓝 (∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure α))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (φ n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall hlim_pt)
    change ‖∏ i ∈ s, ramp (((n : ℝ) + 1) * (ℓ i x - a i))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hramp_nonneg _)]
    exact Finset.prod_le_one₀ (fun i _ ↦ hramp_nonneg _) fun i _ ↦ hramp_le_one _
  have h1 := hconv μ₁
  have h2 := hconv μ₂
  have heq_seq : (fun n : ℕ ↦ ∫ x, φ n x ∂(μ₁ : Measure α)) =
      fun n : ℕ ↦ ∫ x, φ n x ∂(μ₂ : Measure α) := funext fun n ↦ heq (φ n)
  rw [heq_seq] at h1
  have hint_eq := tendsto_nhds_unique h1 h2
  change ∫ x, S.indicator (1 : α → ℝ) x ∂(μ₁ : Measure α) =
    ∫ x, S.indicator (1 : α → ℝ) x ∂(μ₂ : Measure α) at hint_eq
  rw [integral_indicator_one hS_meas, integral_indicator_one hS_meas] at hint_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hint_eq

private theorem borel_eq_generateFrom_halfspaces_inner
    [SeparableSpace H] [mH : MeasurableSpace H] [BorelSpace H] :
    mH =
      MeasurableSpace.generateFrom
        (Set.range fun p : Finset H × (H → ℝ) ↦ ⋂ v ∈ p.1, {x : H | ⟪x, v⟫ ≤ p.2 v}) := by
  let 𝒞 : Set (Set H) :=
    Set.range fun p : Finset H × (H → ℝ) ↦ ⋂ v ∈ p.1, {x : H | ⟪x, v⟫ ≤ p.2 v}
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := H)]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
    have hnhds : ∀ x : U, ∃ t ∈ 𝓝 x, ∃ (c : H) (r : ℝ),
        Subtype.val '' t = Metric.closedBall c r ∧ Subtype.val '' t ⊆ U := by
      intro x
      obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.1 hU x.1 x.2
      have hsub : Metric.closedBall x.1 (r / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hrpos)).trans hrsub
      refine ⟨Subtype.val ⁻¹' Metric.closedBall x.1 (r / 2),
        continuous_subtype_val.continuousAt (Metric.closedBall_mem_nhds x.1 (half_pos hrpos)),
        x.1, r / 2, ?_, ?_⟩
      · rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      · rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]; exact hsub
    choose t ht_nhds c r ht_eq ht_sub using hnhds
    obtain ⟨S, hS_count, hS_cover⟩ := TopologicalSpace.countable_cover_nhds ht_nhds
    have hunion : U = ⋃ x ∈ S, Subtype.val '' t x := by
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hy
        have hy' : (⟨y, hy⟩ : U) ∈ ⋃ x ∈ S, t x := by rw [hS_cover]; trivial
        simp only [mem_iUnion, exists_prop] at hy'
        rcases hy' with ⟨x, hxS, hyx⟩
        exact ⟨x, hxS, ⟨y, hy⟩, hyx, rfl⟩
      · rintro ⟨x, _, hyx⟩; exact ht_sub x hyx
    rw [hunion]
    refine MeasurableSet.biUnion hS_count fun x _ ↦ ?_
    rw [ht_eq x]
    obtain ⟨u, hu1, hu⟩ := norm_eq_iSup_dense_unitBall (H := H)
    have hball : Metric.closedBall (c x) (r x) =
        ⋂ k : ℕ, {y : H | ⟪y, u k⟫ ≤ r x + ⟪c x, u k⟫} := by
      ext y
      simp only [Metric.mem_closedBall, dist_eq_norm, mem_iInter, mem_ofPred_eq]
      rw [hu (y - c x)]
      have hbdd : BddAbove (Set.range fun k : ℕ ↦ ⟪y - c x, u k⟫) := by
        refine ⟨‖y - c x‖, ?_⟩
        rintro _ ⟨k, rfl⟩
        calc ⟪y - c x, u k⟫ ≤ |⟪y - c x, u k⟫| := le_abs_self _
          _ ≤ ‖y - c x‖ * ‖u k‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖y - c x‖ * 1 := mul_le_mul_of_nonneg_left (hu1 k) (norm_nonneg _)
          _ = ‖y - c x‖ := mul_one _
      rw [ciSup_le_iff hbdd]
      refine forall_congr' fun k ↦ ?_
      rw [inner_sub_left]
      exact sub_le_iff_le_add
    rw [hball]
    refine MeasurableSet.iInter fun k ↦ MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨({u k}, fun _ ↦ r x + ⟪c x, u k⟫), ?_⟩
    ext y
    simp
  · rintro _ ⟨⟨s, a⟩, rfl⟩
    refine MeasurableSet.biInter (Finset.countable_toSet s) fun v _ ↦ ?_
    exact (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet

private theorem weakMeasurableSpace_eq_generateFrom_halfspaces
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    weakMeasurableSpace H =
      MeasurableSpace.generateFrom
        (Set.range fun p : Finset H × (H → ℝ) ↦
          ⋂ v ∈ p.1, {y : WeakBilin (innerₗ H) | innerₗ H ((toWeak H).symm y) v ≤ p.2 v}) := by
  let 𝒞_inner : Set (Set H) :=
    Set.range fun p : Finset H × (H → ℝ) ↦ ⋂ v ∈ p.1, {x : H | ⟪x, v⟫ ≤ p.2 v}
  let 𝒞_weak : Set (Set (WeakBilin (innerₗ H))) :=
    Set.range fun p : Finset H × (H → ℝ) ↦
      ⋂ v ∈ p.1, {y : WeakBilin (innerₗ H) | innerₗ H ((toWeak H).symm y) v ≤ p.2 v}
  change weakMeasurableSpace H = MeasurableSpace.generateFrom 𝒞_weak
  rw [weakMeasurableSpace_eq_comap]
  have hinner := borel_eq_generateFrom_halfspaces_inner (H := H)
  nth_rw 1 [hinner]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩
    refine MeasurableSpace.generateFrom_induction 𝒞_inner
      (fun B _ ↦ MeasurableSet[MeasurableSpace.generateFrom 𝒞_weak] ((toWeak H).symm ⁻¹' B))
      ?_ (by simp) (fun _ _ ih ↦ ih.compl) (fun _ _ ih ↦ MeasurableSet.iUnion ih) A hA
    rintro _ ⟨⟨s, a⟩, rfl⟩ _
    rw [preimage_iInter₂]
    refine MeasurableSet.biInter (Finset.countable_toSet s) fun v _ ↦
      MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨({v}, a), ?_⟩
    ext y
    simp only [mem_preimage, Finset.mem_singleton, iInter_iInter_eq_left, mem_ofPred_eq]
    rfl
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨s, a⟩, rfl⟩
    refine ⟨⋂ v ∈ s, {x : H | ⟪x, v⟫ ≤ a v}, ?_, ?_⟩
    · refine MeasurableSet.biInter (Finset.countable_toSet s) fun v _ ↦
        MeasurableSpace.measurableSet_generateFrom ?_
      exact ⟨({v}, a), by ext x; simp⟩
    · ext y
      simp only [mem_preimage, mem_iInter, mem_ofPred_eq]
      rfl

/-- Extensionality of Borel probability measures on `WeakBilin (innerₗ H)` via integrals of
bounded continuous functions when `H` is separable. -/
theorem eq_of_forall_integral_boundedContinuousFunction_weakBilin
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ₁ μ₂ : ProbabilityMeasure (WeakBilin (innerₗ H))}
    (heq : ∀ f : BoundedContinuousFunction (WeakBilin (innerₗ H)) ℝ,
      ∫ y, f y ∂(μ₁ : Measure (WeakBilin (innerₗ H))) =
        ∫ y, f y ∂(μ₂ : Measure (WeakBilin (innerₗ H)))) :
    μ₁ = μ₂ := by
  let ℓ : H → C(WeakBilin (innerₗ H), ℝ) := fun v ↦
    ⟨fun y ↦ innerₗ H ((toWeak H).symm y) v, WeakBilin.eval_continuous (innerₗ H) v⟩
  exact eq_of_forall_integral_bcf_of_generateFrom_halfspaces ℓ
    (weakMeasurableSpace_eq_generateFrom_halfspaces (H := H)) heq

/-- Extensionality of Borel probability measures on `H × WeakBilin (innerₗ H)` via integrals of
bounded continuous functions when `H` is separable. -/
theorem eq_of_forall_integral_boundedContinuousFunction_prod_weakBilin
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ₁ μ₂ : ProbabilityMeasure (H × WeakBilin (innerₗ H))}
    (heq : ∀ f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ,
      ∫ z, f z ∂(μ₁ : Measure (H × WeakBilin (innerₗ H))) =
        ∫ z, f z ∂(μ₂ : Measure (H × WeakBilin (innerₗ H)))) :
    μ₁ = μ₂ := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let ℓ : H ⊕ H → C(H × WeakBilin (innerₗ H), ℝ)
    | Sum.inl v => ⟨fun z ↦ ⟪z.1, v⟫, continuous_fst.inner continuous_const⟩
    | Sum.inr v => ⟨fun z ↦ innerₗ H ((toWeak H).symm z.2) v,
        (WeakBilin.eval_continuous (innerₗ H) v).comp continuous_snd⟩
  let 𝒞_prod : Set (Set (H × WeakBilin (innerₗ H))) :=
    Set.range fun p : Finset (H ⊕ H) × (H ⊕ H → ℝ) ↦
      ⋂ i ∈ p.1, {z : H × WeakBilin (innerₗ H) | ℓ i z ≤ p.2 i}
  let 𝒞_inner : Set (Set H) :=
    Set.range fun p : Finset H × (H → ℝ) ↦ ⋂ v ∈ p.1, {x : H | ⟪x, v⟫ ≤ p.2 v}
  let 𝒞_weak : Set (Set (WeakBilin (innerₗ H))) :=
    Set.range fun p : Finset H × (H → ℝ) ↦
      ⋂ v ∈ p.1, {y : WeakBilin (innerₗ H) | innerₗ H ((toWeak H).symm y) v ≤ p.2 v}
  have hgen :
      (inferInstance : MeasurableSpace (H × WeakBilin (innerₗ H))) =
        MeasurableSpace.generateFrom 𝒞_prod := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _ ≤ _
      refine sup_le ?_ ?_
      · have hinner := borel_eq_generateFrom_halfspaces_inner (H := H)
        rw [hinner]
        rintro _ ⟨A, hA, rfl⟩
        refine MeasurableSpace.generateFrom_induction 𝒞_inner
          (fun B _ ↦ MeasurableSet[MeasurableSpace.generateFrom 𝒞_prod] (Prod.fst ⁻¹' B))
          ?_ (by simp) (fun _ _ ih ↦ ih.compl)
          (fun _ _ ih ↦ by rw [preimage_iUnion]; exact MeasurableSet.iUnion ih) A hA
        rintro _ ⟨⟨s, a⟩, rfl⟩ _
        rw [preimage_iInter₂]
        refine MeasurableSet.biInter (Finset.countable_toSet s) fun v _ ↦
          MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨({Sum.inl v}, Sum.elim a (fun _ ↦ 0)), ?_⟩
        ext z
        simp [ℓ]
      · change MeasurableSpace.comap Prod.snd (weakMeasurableSpace H) ≤ _
        rw [weakMeasurableSpace_eq_generateFrom_halfspaces (H := H)]
        rintro _ ⟨B, hB, rfl⟩
        refine MeasurableSpace.generateFrom_induction 𝒞_weak
          (fun C _ ↦ MeasurableSet[MeasurableSpace.generateFrom 𝒞_prod] (Prod.snd ⁻¹' C))
          ?_ (by simp) (fun _ _ ih ↦ ih.compl)
          (fun _ _ ih ↦ by rw [preimage_iUnion]; exact MeasurableSet.iUnion ih) B hB
        rintro _ ⟨⟨s, a⟩, rfl⟩ _
        rw [preimage_iInter₂]
        refine MeasurableSet.biInter (Finset.countable_toSet s) fun v _ ↦
          MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨({Sum.inr v}, Sum.elim (fun _ ↦ 0) a), ?_⟩
        ext z
        simp [ℓ]
    · rintro _ ⟨⟨s, a⟩, rfl⟩
      refine MeasurableSet.biInter (Finset.countable_toSet s) fun i _ ↦ ?_
      exact (isClosed_le (ℓ i).continuous continuous_const).measurableSet
  exact eq_of_forall_integral_bcf_of_generateFrom_halfspaces ℓ hgen heq

/-- Sequential compactness extraction for a sequence of probability measures on a Hausdorff space
exhausted by a monotone sequence of compact metrizable subsets whose complements have uniformly
vanishing measure, given integral separation on bounded continuous functions. -/
theorem exists_subseq_tendsto_probabilityMeasure_of_tight_exhaustion
    {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [BorelSpace α]
    (hsep_bcf : ∀ x y : α, x ≠ y → ∃ f : BoundedContinuousFunction α ℝ, f x ≠ f y)
    (hext : ∀ μ₁ μ₂ : ProbabilityMeasure α,
      (∀ f : BoundedContinuousFunction α ℝ,
        ∫ x, f x ∂(μ₁ : Measure α) = ∫ x, f x ∂(μ₂ : Measure α)) → μ₁ = μ₂)
    {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 0))
    {K : ℕ → Set α} (hK_comp : ∀ m, IsCompact (K m)) (hK_mono : Monotone K)
    (hK_met : ∀ m, MetrizableSpace (K m))
    (ps : ℕ → ProbabilityMeasure α) (hps : ∀ m n, ps n (K m)ᶜ ≤ u m) :
    ∃ p : ProbabilityMeasure α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ps ∘ φ) atTop (𝓝 p) := by
  let S_comp : Set (ProbabilityMeasure α) := {μ | ∀ m, μ (K m)ᶜ ≤ u m}
  have hS_comp : IsCompact S_comp :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hK_comp (Or.inr hK_mono)
  have : CompactSpace S_comp := isCompact_iff_compactSpace.1 hS_comp
  have hdense_m (m : ℕ) : ∃ ψ : ℕ → C(K m, ℝ), DenseRange ψ := by
    have : CompactSpace (K m) := isCompact_iff_compactSpace.1 (hK_comp m)
    have : MetrizableSpace (K m) := hK_met m
    let _ : PseudoMetricSpace (K m) :=
      (TopologicalSpace.metrizableSpaceMetric (K m)).toPseudoMetricSpace
    have : SecondCountableTopology (K m) := UniformSpace.secondCountable_of_separable (K m)
    exact TopologicalSpace.exists_dense_seq C(K m, ℝ)
  choose ψ hψ using hdense_m
  have happrox (m j : ℕ) :
      ∃ G : BoundedContinuousFunction α ℝ,
        ∀ x (hx : x ∈ K m), |G x - ψ m j ⟨x, hx⟩| < 1 / ((j : ℝ) + 1) := by
    have : CompactSpace (K m) := isCompact_iff_compactSpace.1 (hK_comp m)
    let incl : C(K m, α) := ⟨Subtype.val, continuous_subtype_val⟩
    let 𝒜 : Subalgebra ℝ C(K m, ℝ) :=
      { carrier := Set.range fun f : BoundedContinuousFunction α ℝ ↦
          (f.compContinuous incl).toContinuousMap
        mul_mem' := by rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ * f₂, rfl⟩
        one_mem' := ⟨1, rfl⟩
        add_mem' := by rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ + f₂, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        algebraMap_mem' := fun c ↦ ⟨BoundedContinuousFunction.const _ c, rfl⟩ }
    have hsep_A : 𝒜.SeparatesPoints := by
      intro x₁ x₂ hne
      obtain ⟨f, hf⟩ := hsep_bcf x₁.1 x₂.1 (fun h ↦ hne (Subtype.ext h))
      exact ⟨_, ⟨(f.compContinuous incl).toContinuousMap, ⟨f, rfl⟩, rfl⟩, hf⟩
    have hmem :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints 𝒜 hsep_A (ψ m j)
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨G, rfl⟩, hG⟩ := hmem (1 / ((j : ℝ) + 1)) (by positivity)
    refine ⟨G, fun x hx ↦ ?_⟩
    have hd : dist (ψ m j ⟨x, hx⟩) ((G.compContinuous incl).toContinuousMap ⟨x, hx⟩) <
        1 / ((j : ℝ) + 1) :=
      (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : K m)).trans_lt hG
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact hd
  choose G hG using happrox
  let F : ℕ × ℕ × ℕ → BoundedContinuousFunction α ℝ := fun q ↦
    ⟨⟨fun x ↦ max (-(q.2.2 : ℝ)) (min (q.2.2 : ℝ) (G q.1 q.2.1 x)),
      continuous_const.max (continuous_const.min (G q.1 q.2.1).continuous)⟩,
      2 * (q.2.2 : ℝ), fun a b ↦ by
        rw [Real.dist_eq, abs_le]
        have ha1 := le_max_left (-(q.2.2 : ℝ)) (min (q.2.2 : ℝ) (G q.1 q.2.1 a))
        have ha2 : max (-(q.2.2 : ℝ)) (min (q.2.2 : ℝ) (G q.1 q.2.1 a)) ≤ (q.2.2 : ℝ) :=
          max_le (by linarith) (min_le_left _ _)
        have hb1 := le_max_left (-(q.2.2 : ℝ)) (min (q.2.2 : ℝ) (G q.1 q.2.1 b))
        have hb2 : max (-(q.2.2 : ℝ)) (min (q.2.2 : ℝ) (G q.1 q.2.1 b)) ≤ (q.2.2 : ℝ) :=
          max_le (by linarith) (min_le_left _ _)
        constructor <;> linarith⟩
  let Φ : S_comp → ℕ × ℕ × ℕ → ℝ := fun μ q ↦ ∫ x, F q x ∂(μ.1 : Measure α)
  have hΦ_cont : ∀ q, Continuous (fun μ : S_comp ↦ Φ μ q) := fun q ↦
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (F q)).comp
      continuous_subtype_val
  have hΦ_sep : Pairwise fun μ₁ μ₂ : S_comp ↦ ∃ q, Φ μ₁ q ≠ Φ μ₂ q := by
    intro μ₁ μ₂ hne
    by_contra hall; push Not at hall
    apply hne; apply Subtype.ext; apply hext
    intro f
    rw [← sub_eq_zero]
    by_contra hnz
    set δ : ℝ := |∫ x, f x ∂(μ₁.1 : Measure α) - ∫ x, f x ∂(μ₂.1 : Measure α)|
    have hδ : 0 < δ := abs_pos.2 hnz
    let C₀ : ℝ := max ‖f‖ 1
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt C₀
    have hM_le : ‖f‖ ≤ (M_nat : ℝ) := (le_max_left _ _).trans hM_nat.le
    have hM_pos : (0 : ℝ) < (M_nat : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1)
      ((le_max_right ‖f‖ 1).trans hM_nat.le)
    have hu_real : Tendsto (fun k : ℕ ↦ (u k : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.2 hu
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hu_real.eventually
      (gt_mem_nhds (lt_min zero_lt_one (by positivity : 0 < δ / (16 * (M_nat : ℝ))))))
    have hm_one : (u m : ℝ) < 1 := (hm m le_rfl).trans_le (min_le_left _ _)
    have hm_delta : (u m : ℝ) < δ / (16 * (M_nat : ℝ)) := (hm m le_rfl).trans_le (min_le_right _ _)
    have hKm_ne : (K m).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have h1 : (μ₁.1 (K m)ᶜ : ℝ) = 1 := by simp [h_empty]
      have h2 : (μ₁.1 (K m)ᶜ : ℝ) ≤ (u m : ℝ) := by exact_mod_cast μ₁.2 m
      linarith
    obtain ⟨x₀, hx₀⟩ := hKm_ne
    have : CompactSpace (K m) := isCompact_iff_compactSpace.1 (hK_comp m)
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / 16)
    let incl : C(K m, α) := ⟨Subtype.val, continuous_subtype_val⟩
    let fK : C(K m, ℝ) := (f.compContinuous incl).toContinuousMap
    let T : Finset ℝ := (Finset.range J).image fun i ↦ ψ m i ⟨x₀, hx₀⟩ - fK ⟨x₀, hx₀⟩
    let cands : Finset ℝ :=
      (Finset.range (T.card + 1)).image fun k : ℕ ↦ (δ / 16) / ((k : ℝ) + 2)
    have hcands_inj : Set.InjOn (fun k : ℕ ↦ (δ / 16) / ((k : ℝ) + 2))
        (Finset.range (T.card + 1)) := by
      intro a _ b _ hab
      have hpos : (0 : ℝ) < δ / 16 := by positivity
      have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
      have heq : (a : ℝ) + 2 = (b : ℝ) + 2 := by
        field_simp [hpos.ne', ha.ne', hb.ne'] at hab
        linarith
      have hcast : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective hcast
    have hcands_card : T.card < cands.card := by
      rw [Finset.card_image_of_injOn hcands_inj, Finset.card_range]
      exact Nat.lt_succ_self _
    obtain ⟨t, ht_cands, ht_not⟩ : ∃ t ∈ cands, t ∉ T := by
      by_contra hall; push Not at hall
      exact hcands_card.not_ge (Finset.card_le_card hall)
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.1 ht_cands
    have ht0 : 0 < (δ / 16) / ((k₀ : ℝ) + 2) := by positivity
    have ht_lt : (δ / 16) / ((k₀ : ℝ) + 2) < δ / 16 :=
      div_lt_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k₀])
    let t : ℝ := (δ / 16) / ((k₀ : ℝ) + 2)
    let g : C(K m, ℝ) := fK + ContinuousMap.const (K m) t
    let U : Set C(K m, ℝ) :=
      Metric.ball g (δ / 16 - t) ∩ ⋂ i ∈ Finset.range J, ({ψ m i} : Set C(K m, ℝ))ᶜ
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter
        (isOpen_biInter_finset fun _ _ ↦ isClosed_singleton.isOpen_compl)
    have hg_mem_U : g ∈ U := by
      refine ⟨Metric.mem_ball_self (sub_pos.2 ht_lt), ?_⟩
      simp only [mem_iInter, mem_compl_iff, mem_singleton_iff]
      intro i hi heq
      apply ht_not
      rw [Finset.mem_image]
      refine ⟨i, hi, ?_⟩
      have heval := congr_arg (fun hφ : C(K m, ℝ) ↦ hφ ⟨x₀, hx₀⟩) heq
      dsimp [g] at heval
      linarith
    obtain ⟨j, hjU⟩ := (hψ m).exists_mem_open hU_open ⟨g, hg_mem_U⟩
    have hj_ge : J ≤ j := by
      by_contra hlt
      push Not at hlt
      exact (mem_iInter₂.1 hjU.2) j (Finset.mem_range.2 hlt) rfl
    have hdist_g : dist g fK ≤ t := by
      rw [ContinuousMap.dist_le ht0.le]
      intro y
      simp only [g, ContinuousMap.add_apply, ContinuousMap.const_apply, Real.dist_eq,
        add_sub_cancel_left]
      exact (abs_of_pos ht0).le
    have hdist_ψ : dist (ψ m j) fK < δ / 16 :=
      (dist_triangle (ψ m j) g fK).trans_lt (by linarith [Metric.mem_ball.1 hjU.1, hdist_g])
    have hj_inv : 1 / ((j : ℝ) + 1) < δ / 16 :=
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hj_ge))).trans_lt hJ
    have hdist_G : ∀ x (hx : x ∈ K m), |G m j x - f x| < δ / 8 := fun x hx ↦ by
      have hd₁ := hG m j x hx
      have hd₂ : dist (ψ m j ⟨x, hx⟩) (fK ⟨x, hx⟩) < δ / 16 :=
        (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : K m)).trans_lt hdist_ψ
      rw [Real.dist_eq] at hd₂
      have htri := abs_sub_le (G m j x) (ψ m j ⟨x, hx⟩) (f x)
      change |G m j x - ψ m j ⟨x, hx⟩| < 1 / ((j : ℝ) + 1) at hd₁
      change |ψ m j ⟨x, hx⟩ - f x| < δ / 16 at hd₂
      linarith
    have hclamp_le (y z : ℝ) (hz1 : -(M_nat : ℝ) ≤ z) (hz2 : z ≤ (M_nat : ℝ)) :
        |max (-(M_nat : ℝ)) (min (M_nat : ℝ) y) - z| ≤ |y - z| := by
      rcases le_total y (-(M_nat : ℝ)) with hlow | hlow
      · have hmin : min (M_nat : ℝ) y = y := min_eq_right (hlow.trans (by linarith))
        rw [hmin, max_eq_left hlow, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rcases le_total (M_nat : ℝ) y with hhigh | hhigh
        · have hmin : min (M_nat : ℝ) y = (M_nat : ℝ) := min_eq_left hhigh
          rw [hmin, max_eq_right (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right hhigh, max_eq_right hlow]
    have herr (ν : S_comp) :
        |∫ x, F (m, j, M_nat) x ∂(ν.1 : Measure α) - ∫ x, f x ∂(ν.1 : Measure α)| < δ / 4 := by
      have hKm_meas : MeasurableSet (K m) := (hK_comp m).isClosed.measurableSet
      have hint_F : Integrable (F (m, j, M_nat)) (ν.1 : Measure α) :=
        (F (m, j, M_nat)).integrable _
      have hint_f : Integrable f (ν.1 : Measure α) := f.integrable _
      have hdiff_int : Integrable (fun x ↦ |F (m, j, M_nat) x - f x|) (ν.1 : Measure α) :=
        (hint_F.sub hint_f).norm
      have hprob_real_le : (ν.1 : Measure α).real (K m) ≤ 1 := by
        calc (ν.1 : Measure α).real (K m)
            ≤ (ν.1 : Measure α).real univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := by simp [Measure.real]
      have h_in :
          ∫ x in K m, |F (m, j, M_nat) x - f x| ∂(ν.1 : Measure α) ≤ δ / 8 := by
        calc ∫ x in K m, |F (m, j, M_nat) x - f x| ∂(ν.1 : Measure α)
            ≤ ∫ _ in K m, (δ / 8) ∂(ν.1 : Measure α) := by
              refine setIntegral_mono_on hdiff_int.integrableOn
                (integrable_const _).integrableOn hKm_meas fun x hx ↦ ?_
              have hfx := abs_le.1 ((f.norm_coe_le_norm x).trans hM_le)
              have hFval : F (m, j, M_nat) x =
                  max (-(M_nat : ℝ)) (min (M_nat : ℝ) (G m j x)) := rfl
              rw [hFval]
              exact (hclamp_le (G m j x) (f x) hfx.1 hfx.2).trans (hdist_G x hx).le
          _ = (ν.1 : Measure α).real (K m) * (δ / 8) := by simp [Measure.real]
          _ ≤ 1 * (δ / 8) := mul_le_mul_of_nonneg_right hprob_real_le (by positivity)
          _ = δ / 8 := one_mul _
      have h_out :
          ∫ x in (K m)ᶜ, |F (m, j, M_nat) x - f x| ∂(ν.1 : Measure α) < δ / 8 := by
        have hF_bd (x : α) : |F (m, j, M_nat) x| ≤ (M_nat : ℝ) := by
          have hFval : F (m, j, M_nat) x =
              max (-(M_nat : ℝ)) (min (M_nat : ℝ) (G m j x)) := rfl
          rw [hFval, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        have hcompl_real : (ν.1 : Measure α).real (K m)ᶜ ≤ (u m : ℝ) := by
          rw [Measure.real, ← ENNReal.coe_toNNReal (measure_ne_top _ _)]
          exact_mod_cast ν.2 m
        calc ∫ x in (K m)ᶜ, |F (m, j, M_nat) x - f x| ∂(ν.1 : Measure α)
            ≤ ∫ _ in (K m)ᶜ, (2 * (M_nat : ℝ)) ∂(ν.1 : Measure α) := by
              refine setIntegral_mono_on hdiff_int.integrableOn
                (integrable_const _).integrableOn hKm_meas.compl fun x _ ↦ ?_
              have hfx := (f.norm_coe_le_norm x).trans hM_le
              calc |F (m, j, M_nat) x - f x|
                  ≤ |F (m, j, M_nat) x| + |f x| := abs_sub _ _
                _ ≤ (M_nat : ℝ) + (M_nat : ℝ) := add_le_add (hF_bd x) hfx
                _ = 2 * (M_nat : ℝ) := by ring
          _ = (ν.1 : Measure α).real (K m)ᶜ * (2 * (M_nat : ℝ)) := by simp [Measure.real]
          _ ≤ (u m : ℝ) * (2 * (M_nat : ℝ)) :=
              mul_le_mul_of_nonneg_right hcompl_real (by positivity)
          _ < (δ / (16 * (M_nat : ℝ))) * (2 * (M_nat : ℝ)) :=
              mul_lt_mul_of_pos_right hm_delta (by positivity)
          _ = δ / 8 := by field_simp [hM_pos.ne']; norm_num
      calc |∫ x, F (m, j, M_nat) x ∂(ν.1 : Measure α) - ∫ x, f x ∂(ν.1 : Measure α)|
          = |∫ x, (F (m, j, M_nat) x - f x) ∂(ν.1 : Measure α)| := by
            rw [← integral_sub hint_F hint_f]
        _ ≤ ∫ x, |F (m, j, M_nat) x - f x| ∂(ν.1 : Measure α) := abs_integral_le_integral_abs
        _ = (∫ x in K m, |F (m, j, M_nat) x - f x| ∂(ν.1 : Measure α)) +
              (∫ x in (K m)ᶜ, |F (m, j, M_nat) x - f x| ∂(ν.1 : Measure α)) :=
            (integral_add_compl hKm_meas hdiff_int).symm
        _ < δ / 8 + δ / 8 := by linarith
        _ = δ / 4 := by ring
    have heq_F : Φ μ₁ (m, j, M_nat) = Φ μ₂ (m, j, M_nat) := hall (m, j, M_nat)
    have h1 := herr μ₁
    have h2 := herr μ₂
    have htri :
        δ ≤ |∫ x, f x ∂(μ₁.1 : Measure α) - Φ μ₁ (m, j, M_nat)| +
              |Φ μ₂ (m, j, M_nat) - ∫ x, f x ∂(μ₂.1 : Measure α)| := by
      have hsub : ∫ x, f x ∂(μ₁.1 : Measure α) - ∫ x, f x ∂(μ₂.1 : Measure α) =
          (∫ x, f x ∂(μ₁.1 : Measure α) - Φ μ₁ (m, j, M_nat)) +
            (Φ μ₂ (m, j, M_nat) - ∫ x, f x ∂(μ₂.1 : Measure α)) := by
        dsimp [Φ]; rw [show ∫ x, F (m, j, M_nat) x ∂(μ₁.1 : Measure α) =
          ∫ x, F (m, j, M_nat) x ∂(μ₂.1 : Measure α) from heq_F]; ring
      dsimp [δ]; rw [hsub]; exact abs_add_le _ _
    dsimp [Φ] at htri
    rw [abs_sub_comm (∫ x, f x ∂(μ₁.1 : Measure α)) _] at htri
    linarith
  have : MetrizableSpace S_comp :=
    Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating _ hΦ_cont hΦ_sep
  obtain ⟨⟨p, _⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    isSeqCompact_univ (X := S_comp) (x := fun n ↦ (⟨ps n, fun m ↦ hps m n⟩ : S_comp))
      (fun _ ↦ trivial)
  exact ⟨p, φ, hφ_mono, (continuous_subtype_val.tendsto _).comp hφ_lim⟩

end WeakProbaAndCompactness

end Papers.arxiv_2411_06838
