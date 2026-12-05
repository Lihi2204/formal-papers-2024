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

public import Papers.arxiv_2411_06838.WeakTopology
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Generalized Wasserstein Barycenters: Strong-Weak Coupling Topology (`𝒫₂^{sw}(H_s × H_w)`)

This module formalizes the strong-weak coupling space `𝒫₂^{sw}(H_s × H_w)` and Proposition 2.3
(`prop:NS`, adapted from Naldi–Savaré Prop. 3.4) of Tornabene, Veneroni, and Savaré,
*Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`):
- `IsStrongWeakSubquadraticTest`: test functions `C₂^{sw}(H_s × H_w)`;
- `StrongWeakCoupling` and `strongWeakCouplingTopology`: the space `𝒫₂^{sw}(H_s × H_w)` with
  the initial topology induced by `ζ ∈ C₂^{sw}(H_s × H_w)`;
- `isStrongWeakSubquadraticTest_neg_two_inner`: `-2 ⟪x, y⟫ ∈ C₂^{sw}(H_s × H_w)` when `H` is
  complete;
- `tendsto_strongWeakCoupling_iff`: **Proposition 2.3** characterizing sequential convergence in
  `𝒫₂^{sw}(H_s × H_w)` via narrow convergence, convergence of first-marginal second moments, and
  uniform boundedness of second-marginal second moments.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_06838

open scoped Papers.arxiv_2411_06838

section StrongWeakDefs

/-- Strong-weak subquadratic test functions `C₂^{sw}(H_s × H_w)`: sequentially continuous
functions `ζ : H × H → ℝ` on `H_s × H_w` satisfying
`∀ ε > 0, ∃ A ≥ 0, ∀ x y, |ζ (x, y)| ≤ A * (1 + ‖x‖²) + ε * ‖y‖²`. -/
def IsStrongWeakSubquadraticTest {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ζ : H × H → ℝ) : Prop :=
  SeqContinuous (fun z : H × WeakBilin (innerₗ H) ↦ ζ (z.1, (toWeak H).symm z.2)) ∧
    ∀ ε > 0, ∃ A ≥ 0, ∀ x y : H, |ζ (x, y)| ≤ A * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2

/-- Characterization lemma for `IsStrongWeakSubquadraticTest`. -/
theorem isStrongWeakSubquadraticTest_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ζ : H × H → ℝ) :
    IsStrongWeakSubquadraticTest ζ ↔
      SeqContinuous (fun z : H × WeakBilin (innerₗ H) ↦ ζ (z.1, (toWeak H).symm z.2)) ∧
        ∀ ε > 0, ∃ A ≥ 0, ∀ x y : H, |ζ (x, y)| ≤ A * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2 := by
  unfold IsStrongWeakSubquadraticTest
  exact Iff.rfl

/-- Probability measures on `H × H` with finite second moments, forming the underlying set of
`𝒫₂^{sw}(H_s × H_w)`. -/
abbrev StrongWeakCoupling (H : Type*) [NormedAddCommGroup H] [MeasurableSpace H] :=
  {γ : Measure (H × H) //
    IsProbabilityMeasure γ ∧ Integrable (fun z : H × H ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) γ}

/-- The strong-weak coupling topology on `𝒫₂(H × H)`, i.e., `𝒫₂^{sw}(H_s × H_w)` endowed with
the initial topology induced by `γ ↦ ∫ z, ζ(z) dγ(z)` over all `ζ ∈ C₂^{sw}(H_s × H_w)`. -/
@[instance_reducible]
def strongWeakCouplingTopology (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] :
    TopologicalSpace (StrongWeakCoupling H) :=
  ⨅ (ζ : {ζ : H × H → ℝ // IsStrongWeakSubquadraticTest ζ}),
    TopologicalSpace.induced
      (fun γ : StrongWeakCoupling H ↦ ∫ z, ζ.1 z ∂γ.1)
      inferInstance

/-- Definitional unfolding lemma for `strongWeakCouplingTopology`. -/
theorem strongWeakCouplingTopology_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] :
    strongWeakCouplingTopology H =
      ⨅ (ζ : {ζ : H × H → ℝ // IsStrongWeakSubquadraticTest ζ}),
        TopologicalSpace.induced
          (fun γ : StrongWeakCoupling H ↦ ∫ z, ζ.1 z ∂γ.1)
          inferInstance := by
  unfold strongWeakCouplingTopology
  rfl

end StrongWeakDefs

section StrongWeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convergence in `strongWeakCouplingTopology H` is equivalent to convergence of integrals
against every strong-weak subquadratic test function `ζ ∈ C₂^{sw}(H_s × H_w)`. -/
theorem tendsto_strongWeakCouplingTopology_iff [MeasurableSpace H]
    {ι : Type*} {L : Filter ι} {γs : ι → StrongWeakCoupling H}
    {γ : StrongWeakCoupling H} :
    Tendsto γs L (@nhds _ (strongWeakCouplingTopology H) γ) ↔
      ∀ ζ : H × H → ℝ, IsStrongWeakSubquadraticTest ζ →
        Tendsto (fun i ↦ ∫ z, ζ z ∂(γs i).1) L (𝓝 (∫ z, ζ z ∂γ.1)) := by
  rw [strongWeakCouplingTopology_def, nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff, Function.comp_def, Subtype.forall]

/-- Measurability of `z ↦ (z.1, toWeak H z.2)` from `H × H` to `H × WeakBilin (innerₗ H)`. -/
theorem measurable_toSW [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    Measurable (fun z : H × H ↦ (z.1, toWeak H z.2)) :=
  continuous_fst.measurable.prodMk (measurable_toWeak.comp continuous_snd.measurable)

/-- Measurability of `z ↦ (z.1, (toWeak H).symm z.2)` from `H × WeakBilin (innerₗ H)` to
`H × H`. -/
theorem measurable_ofSW [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    Measurable (fun z : H × WeakBilin (innerₗ H) ↦ (z.1, (toWeak H).symm z.2)) :=
  continuous_fst.measurable.prodMk (measurable_toWeak_symm.comp continuous_snd.measurable)

/-- Pushforward of `γ ∈ 𝒫₂(H × H)` to a Borel probability measure on `H × WeakBilin (innerₗ H)`.
-/
def toStrongWeakProbabilityMeasure [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (γ : StrongWeakCoupling H) :
    ProbabilityMeasure (H × WeakBilin (innerₗ H)) :=
  ⟨γ.1.map (fun z : H × H ↦ (z.1, toWeak H z.2)), by
    have : IsProbabilityMeasure γ.1 := γ.2.1
    exact ⟨by rw [Measure.map_apply measurable_toSW MeasurableSet.univ, preimage_univ,
      measure_univ]⟩⟩

/-- Definitional unfolding lemma for `toStrongWeakProbabilityMeasure`. -/
theorem toStrongWeakProbabilityMeasure_def [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (γ : StrongWeakCoupling H) :
    (toStrongWeakProbabilityMeasure γ : Measure (H × WeakBilin (innerₗ H))) =
      γ.1.map (fun z : H × H ↦ (z.1, toWeak H z.2)) := by
  unfold toStrongWeakProbabilityMeasure
  rfl

private theorem integral_toStrongWeakProbabilityMeasure [SeparableSpace H] [MeasurableSpace H]
    [BorelSpace H] (γ : StrongWeakCoupling H) {f : H × WeakBilin (innerₗ H) → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(toStrongWeakProbabilityMeasure γ : Measure (H × WeakBilin (innerₗ H))) =
      ∫ z, f (z.1, toWeak H z.2) ∂γ.1 := by
  rw [toStrongWeakProbabilityMeasure_def,
    integral_map measurable_toSW.aemeasurable hf.aestronglyMeasurable]

private theorem isStrongWeakSubquadraticTest_of_boundedContinuous
    (f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ) :
    IsStrongWeakSubquadraticTest (fun z : H × H ↦ f (z.1, toWeak H z.2)) := by
  refine ⟨?_, fun ε hε ↦ ⟨‖f‖, norm_nonneg f, fun x y ↦ ?_⟩⟩
  · have heq :
        (fun z : H × WeakBilin (innerₗ H) ↦ f (z.1, toWeak H ((toWeak H).symm z.2))) = f := by
      ext z
      have h : toWeak H ((toWeak H).symm z.2) = z.2 := LinearEquiv.apply_symm_apply _ _
      rw [h]
    rw [heq]; exact f.continuous.seqContinuous
  · calc |f (x, toWeak H y)| ≤ ‖f‖ := f.norm_coe_le_norm (x, toWeak H y)
      _ ≤ ‖f‖ * (1 + ‖x‖ ^ 2) :=
          le_mul_of_one_le_right (norm_nonneg f) (by nlinarith [sq_nonneg ‖x‖])
      _ ≤ ‖f‖ * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2 := by
          linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]

private theorem isStrongWeakSubquadraticTest_fst_norm_sq :
    IsStrongWeakSubquadraticTest (fun z : H × H ↦ ‖z.1‖ ^ 2) := by
  refine ⟨(by fun_prop : Continuous (fun z : H × WeakBilin (innerₗ H) ↦ ‖z.1‖ ^ 2)).seqContinuous,
    fun ε hε ↦ ⟨1, zero_le_one, fun x y ↦ ?_⟩⟩
  rw [abs_of_nonneg (sq_nonneg ‖x‖)]
  nlinarith [sq_nonneg ‖x‖, mul_nonneg hε.le (sq_nonneg ‖y‖)]

private theorem bddAbove_of_tendsto_atTop {a : ℕ → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l)) :
    ∃ C : ℝ, ∀ k : ℕ, a k ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds (lt_add_one l)))
  refine ⟨max (l + 1) ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one a), fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · exact (hN k hk).le.trans (le_max_left _ _)
  · exact (Finset.le_sup' a
      (Finset.mem_range.2 (Nat.lt_succ_of_lt (Nat.lt_of_not_ge hk)))).trans (le_max_right _ _)

/-- The strong-weak pairing `ζ(x, y) = -2 ⟪x, y⟫` belongs to `C₂^{sw}(H_s × H_w)` when `H` is
complete. -/
theorem isStrongWeakSubquadraticTest_neg_two_inner [CompleteSpace H] :
    IsStrongWeakSubquadraticTest (fun z : H × H ↦ -2 * ⟪z.1, z.2⟫) := by
  refine ⟨fun w p hw ↦ ?_, fun ε hε ↦ ⟨ε⁻¹, inv_nonneg.2 hε.le, fun x y ↦ ?_⟩⟩
  · have hw1 : Tendsto (fun k ↦ (w k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hw
    have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hw
    let g_dual : ℕ → H →L[ℝ] ℝ := fun k ↦ innerSL ℝ ((toWeak H).symm (w k).2)
    have hg_pt (v : H) : ∃ C : ℝ, ∀ k : ℕ, ‖g_dual k v‖ ≤ C := by
      have hlim := (((WeakBilin.eval_continuous (innerₗ H) v).tendsto p.2).comp hw2).norm
      have hfun (k : ℕ) : ‖g_dual k v‖ = ‖innerₗ H (w k).2 v‖ := by
        change ‖innerₗ H ((toWeak H).symm (w k).2) v‖ = _; rw [toWeak_symm_apply]
      obtain ⟨C, hC⟩ := bddAbove_of_tendsto_atTop hlim
      exact ⟨C, fun k ↦ (hfun k).symm ▸ hC k⟩
    obtain ⟨R', hR'⟩ := banach_steinhaus hg_pt
    let R : ℝ := max R' 0
    have hR (k : ℕ) : ‖(toWeak H).symm (w k).2‖ ≤ R := by
      rw [← innerSL_apply_norm ℝ]; exact (hR' k).trans (le_max_left _ _)
    have hRpos : 0 < R + 1 := by have : 0 ≤ R := le_max_right _ _; linarith
    have hlim_p :
        Tendsto (fun k ↦ innerₗ H (w k).2 p.1) atTop (𝓝 (innerₗ H p.2 p.1)) :=
      ((WeakBilin.eval_continuous (innerₗ H) p.1).tendsto p.2).comp hw2
    rw [Metric.tendsto_nhds] at hw1 hlim_p ⊢
    intro δ hδ
    filter_upwards [hw1 (δ / (4 * (R + 1))) (by positivity),
      hlim_p (δ / 4) (by positivity)] with k hk1 hk2
    rw [dist_eq_norm] at hk1
    rw [Real.dist_eq] at hk2 ⊢
    dsimp only [Function.comp_apply]
    have h1 : |⟪(w k).1 - p.1, (toWeak H).symm (w k).2⟫| ≤ δ / 4 := by
      calc |⟪(w k).1 - p.1, (toWeak H).symm (w k).2⟫|
          ≤ ‖(w k).1 - p.1‖ * ‖(toWeak H).symm (w k).2‖ := abs_real_inner_le_norm _ _
        _ ≤ (δ / (4 * (R + 1))) * (R + 1) :=
            mul_le_mul hk1.le ((hR k).trans (by linarith)) (norm_nonneg _) (by positivity)
        _ = δ / 4 := by field_simp [hRpos.ne']
    have h2 : |⟪p.1, (toWeak H).symm (w k).2 - (toWeak H).symm p.2⟫| < δ / 4 := by
      have heq : ⟪p.1, (toWeak H).symm (w k).2 - (toWeak H).symm p.2⟫ =
          innerₗ H (w k).2 p.1 - innerₗ H p.2 p.1 := by
        have hwk : innerₗ H (w k).2 p.1 = ⟪(toWeak H).symm (w k).2, p.1⟫ := by
          change innerₗ H (w k).2 p.1 = innerₗ H ((toWeak H).symm (w k).2) p.1
          rw [toWeak_symm_apply]
        have hp2 : innerₗ H p.2 p.1 = ⟪(toWeak H).symm p.2, p.1⟫ := by
          change innerₗ H p.2 p.1 = innerₗ H ((toWeak H).symm p.2) p.1
          rw [toWeak_symm_apply]
        rw [hwk, hp2, inner_sub_right, real_inner_comm p.1, real_inner_comm p.1]
      rwa [heq]
    have hsplit : -2 * ⟪(w k).1, (toWeak H).symm (w k).2⟫ - (-2 * ⟪p.1, (toWeak H).symm p.2⟫) =
        -2 * (⟪(w k).1 - p.1, (toWeak H).symm (w k).2⟫ +
          ⟪p.1, (toWeak H).symm (w k).2 - (toWeak H).symm p.2⟫) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsplit, abs_mul, abs_neg, Nat.abs_ofNat]
    have habs := abs_add_le ⟪(w k).1 - p.1, (toWeak H).symm (w k).2⟫
      ⟪p.1, (toWeak H).symm (w k).2 - (toWeak H).symm p.2⟫
    linarith
  · rw [abs_mul, abs_neg, Nat.abs_ofNat]
    have hcs : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    have hyoung : 2 * (‖x‖ * ‖y‖) ≤ ε⁻¹ * ‖x‖ ^ 2 + ε * ‖y‖ ^ 2 := by
      rw [inv_eq_one_div, div_mul_eq_mul_div, div_add' _ _ _ hε.ne', le_div_iff₀ hε]
      nlinarith [sq_nonneg (‖x‖ - ε * ‖y‖)]
    have h1 : ε⁻¹ * ‖x‖ ^ 2 ≤ ε⁻¹ * (1 + ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hε.le)
    linarith

private structure StrongWeakTestSpace where
  toFun : H × H → ℝ
  prop : IsStrongWeakSubquadraticTest toFun

private theorem StrongWeakTestSpace.ext {f g : StrongWeakTestSpace (H := H)}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; congr

private theorem strongWeakTestSpace_exists_bound (ζ : StrongWeakTestSpace (H := H)) :
    ∃ C ≥ 0, ∀ z : H × H, |ζ.toFun z| ≤ C * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  obtain ⟨A, _, hbound⟩ := ζ.prop.2 1 zero_lt_one
  refine ⟨max A 1, zero_le_one.trans (le_max_right A 1), fun z ↦ ?_⟩
  calc |ζ.toFun z| ≤ A * (1 + ‖z.1‖ ^ 2) + 1 * ‖z.2‖ ^ 2 := hbound z.1 z.2
    _ ≤ max A 1 * (1 + ‖z.1‖ ^ 2) + max A 1 * ‖z.2‖ ^ 2 := by gcongr <;> simp
    _ = max A 1 * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by ring

private def strongWeakTestNorm (ζ : StrongWeakTestSpace (H := H)) : ℝ :=
  sSup (Set.range fun z : H × H ↦ |ζ.toFun z| / (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))

private theorem strongWeakTestNorm_bddAbove (ζ : StrongWeakTestSpace (H := H)) :
    BddAbove (Set.range fun z : H × H ↦ |ζ.toFun z| / (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
  obtain ⟨C, _, hC⟩ := strongWeakTestSpace_exists_bound ζ
  exact ⟨C, by rintro _ ⟨z, rfl⟩; exact (div_le_iff₀ (by positivity)).2 (hC z)⟩

private theorem abs_toFun_le_strongWeakTestNorm (ζ : StrongWeakTestSpace (H := H)) (z : H × H) :
    |ζ.toFun z| ≤ strongWeakTestNorm ζ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
  (div_le_iff₀ (by positivity)).1 (le_csSup (strongWeakTestNorm_bddAbove ζ) ⟨z, rfl⟩)

private theorem strongWeakTestNorm_le_of_forall {ζ : StrongWeakTestSpace (H := H)} {C : ℝ}
    (hC : ∀ z : H × H, |ζ.toFun z| ≤ C * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :
    strongWeakTestNorm ζ ≤ C :=
  csSup_le ⟨|ζ.toFun (0, 0)| / (1 + ‖(0 : H)‖ ^ 2 + ‖(0 : H)‖ ^ 2), ⟨(0, 0), rfl⟩⟩
    (by rintro _ ⟨z, rfl⟩; exact (div_le_iff₀ (by positivity)).2 (hC z))

private theorem strongWeakTestNorm_nonneg (ζ : StrongWeakTestSpace (H := H)) :
    0 ≤ strongWeakTestNorm ζ :=
  (by positivity : 0 ≤ |ζ.toFun (0, 0)| / (1 + ‖(0 : H)‖ ^ 2 + ‖(0 : H)‖ ^ 2)).trans
    (le_csSup (strongWeakTestNorm_bddAbove ζ) ⟨(0, 0), rfl⟩)

private theorem isStrongWeakSubquadraticTest_zero :
    IsStrongWeakSubquadraticTest (fun _ : H × H ↦ (0 : ℝ)) :=
  ⟨continuous_const.seqContinuous, fun ε hε ↦ ⟨0, le_rfl, fun x y ↦ by
    simp [mul_nonneg hε.le (sq_nonneg ‖y‖)]⟩⟩

private theorem isStrongWeakSubquadraticTest_add {f g : H × H → ℝ}
    (hf : IsStrongWeakSubquadraticTest f) (hg : IsStrongWeakSubquadraticTest g) :
    IsStrongWeakSubquadraticTest (fun z ↦ f z + g z) := by
  refine ⟨fun _ _ hu ↦ (hf.1 hu).add (hg.1 hu), fun ε hε ↦ ?_⟩
  obtain ⟨A₁, hA₁, h1⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨A₂, hA₂, h2⟩ := hg.2 (ε / 2) (half_pos hε)
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, fun x y ↦ ?_⟩
  calc |f (x, y) + g (x, y)| ≤ |f (x, y)| + |g (x, y)| := abs_add_le _ _
    _ ≤ (A₁ * (1 + ‖x‖ ^ 2) + ε / 2 * ‖y‖ ^ 2) +
          (A₂ * (1 + ‖x‖ ^ 2) + ε / 2 * ‖y‖ ^ 2) := add_le_add (h1 x y) (h2 x y)
    _ = (A₁ + A₂) * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2 := by ring

private theorem isStrongWeakSubquadraticTest_neg {f : H × H → ℝ}
    (hf : IsStrongWeakSubquadraticTest f) :
    IsStrongWeakSubquadraticTest (fun z ↦ -f z) := by
  refine ⟨fun _ _ hu ↦ (hf.1 hu).neg, fun ε hε ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := hf.2 ε hε
  exact ⟨A, hA, fun x y ↦ by simpa [abs_neg] using h x y⟩

private theorem isStrongWeakSubquadraticTest_smul (c : ℝ) {f : H × H → ℝ}
    (hf : IsStrongWeakSubquadraticTest f) :
    IsStrongWeakSubquadraticTest (fun z ↦ c * f z) := by
  refine ⟨fun _ _ hu ↦ tendsto_const_nhds.mul (hf.1 hu), fun ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; exact ⟨0, le_rfl, fun x y ↦ by simp [mul_nonneg hε.le (sq_nonneg ‖y‖)]⟩
  · have hcpos : 0 < |c| := abs_pos.2 hc
    obtain ⟨A, hA, h⟩ := hf.2 (ε / |c|) (div_pos hε hcpos)
    refine ⟨|c| * A, mul_nonneg (abs_nonneg c) hA, fun x y ↦ ?_⟩
    calc |c * f (x, y)| = |c| * |f (x, y)| := abs_mul _ _
      _ ≤ |c| * (A * (1 + ‖x‖ ^ 2) + ε / |c| * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h x y) (abs_nonneg c)
      _ = |c| * A * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2 := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hcpos.ne']

private instance instAddCommGroupStrongWeakTestSpace :
    AddCommGroup (StrongWeakTestSpace (H := H)) where
  zero := ⟨fun _ ↦ 0, isStrongWeakSubquadraticTest_zero⟩
  add f g := ⟨fun z ↦ f.toFun z + g.toFun z, isStrongWeakSubquadraticTest_add f.prop g.prop⟩
  neg f := ⟨fun z ↦ -f.toFun z, isStrongWeakSubquadraticTest_neg f.prop⟩
  sub f g := ⟨fun z ↦ f.toFun z - g.toFun z, by
    simpa [sub_eq_add_neg] using
      isStrongWeakSubquadraticTest_add f.prop (isStrongWeakSubquadraticTest_neg g.prop)⟩
  nsmul n f := ⟨fun z ↦ (n : ℝ) * f.toFun z, isStrongWeakSubquadraticTest_smul (n : ℝ) f.prop⟩
  zsmul n f := ⟨fun z ↦ (n : ℝ) * f.toFun z, isStrongWeakSubquadraticTest_smul (n : ℝ) f.prop⟩
  add_assoc _ _ _ := StrongWeakTestSpace.ext <| funext fun _ ↦ add_assoc _ _ _
  zero_add _ := StrongWeakTestSpace.ext <| funext fun _ ↦ zero_add _
  add_zero _ := StrongWeakTestSpace.ext <| funext fun _ ↦ add_zero _
  nsmul_zero _ := StrongWeakTestSpace.ext <| funext fun _ ↦ by
    change ((0 : ℕ) : ℝ) * _ = 0; simp
  nsmul_succ n a := StrongWeakTestSpace.ext <| funext fun z ↦ by
    change ((n + 1 : ℕ) : ℝ) * a.toFun z = (n : ℝ) * a.toFun z + a.toFun z; push_cast; ring
  zsmul_zero' _ := StrongWeakTestSpace.ext <| funext fun _ ↦ by
    change ((0 : ℤ) : ℝ) * _ = 0; simp
  zsmul_succ' n a := StrongWeakTestSpace.ext <| funext fun z ↦ by
    change ((Nat.succ n : ℤ) : ℝ) * a.toFun z = (n : ℝ) * a.toFun z + a.toFun z; push_cast; ring
  zsmul_neg' n a := StrongWeakTestSpace.ext <| funext fun z ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * a.toFun z = -(((n + 1 : ℕ) : ℝ) * a.toFun z)
    push_cast; ring
  neg_add_cancel _ := StrongWeakTestSpace.ext <| funext fun _ ↦ neg_add_cancel _
  add_comm _ _ := StrongWeakTestSpace.ext <| funext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := StrongWeakTestSpace.ext <| funext fun _ ↦ sub_eq_add_neg _ _

private instance instSeminormedAddCommGroupStrongWeakTestSpace :
    SeminormedAddCommGroup (StrongWeakTestSpace (H := H)) where
  norm := strongWeakTestNorm
  dist f g := strongWeakTestNorm (-f + g)
  dist_self f := le_antisymm
    (strongWeakTestNorm_le_of_forall fun z ↦ by
      change |-f.toFun z + f.toFun z| ≤ 0 * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2); simp)
    (strongWeakTestNorm_nonneg _)
  dist_comm f g := by
    unfold strongWeakTestNorm
    congr 1; ext r; simp only [mem_range, Prod.exists]
    constructor <;>
      · rintro ⟨a, b, rfl⟩
        refine ⟨a, b, ?_⟩
        have heq1 : (-g + f).toFun (a, b) = f.toFun (a, b) - g.toFun (a, b) := by
          change -g.toFun (a, b) + f.toFun (a, b) = _; ring
        have heq2 : (-f + g).toFun (a, b) = g.toFun (a, b) - f.toFun (a, b) := by
          change -f.toFun (a, b) + g.toFun (a, b) = _; ring
        rw [heq1, heq2, abs_sub_comm]
  dist_triangle f g h := by
    refine strongWeakTestNorm_le_of_forall fun z ↦ ?_
    calc |(-f + h).toFun z| = |-f.toFun z + h.toFun z| := rfl
      _ ≤ |-f.toFun z + g.toFun z| + |-g.toFun z + h.toFun z| := by
          rw [show -f.toFun z + h.toFun z = (-f.toFun z + g.toFun z) + (-g.toFun z + h.toFun z) by
            ring]
          exact abs_add_le _ _
      _ ≤ strongWeakTestNorm (-f + g) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) +
            strongWeakTestNorm (-g + h) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
          add_le_add (abs_toFun_le_strongWeakTestNorm (-f + g) z)
            (abs_toFun_le_strongWeakTestNorm (-g + h) z)
      _ = (strongWeakTestNorm (-f + g) + strongWeakTestNorm (-g + h)) *
            (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by ring
  dist_eq _ _ := rfl

private instance instNormedAddCommGroupStrongWeakTestSpace :
    NormedAddCommGroup (StrongWeakTestSpace (H := H)) :=
  NormedAddCommGroup.ofSeparation fun f h ↦ StrongWeakTestSpace.ext <| funext fun z ↦
    abs_nonpos_iff.1 <| by
      have hle := abs_toFun_le_strongWeakTestNorm f z
      rwa [show strongWeakTestNorm f = ‖f‖ from rfl, h, zero_mul] at hle

private instance instModuleStrongWeakTestSpace :
    Module ℝ (StrongWeakTestSpace (H := H)) where
  smul c f := ⟨fun z ↦ c * f.toFun z, isStrongWeakSubquadraticTest_smul c f.prop⟩
  one_smul _ := StrongWeakTestSpace.ext <| funext fun _ ↦ one_mul _
  mul_smul _ _ _ := StrongWeakTestSpace.ext <| funext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := StrongWeakTestSpace.ext <| funext fun _ ↦ mul_zero _
  smul_add _ _ _ := StrongWeakTestSpace.ext <| funext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := StrongWeakTestSpace.ext <| funext fun _ ↦ add_mul _ _ _
  zero_smul _ := StrongWeakTestSpace.ext <| funext fun _ ↦ zero_mul _

private instance instNormedSpaceStrongWeakTestSpace :
    NormedSpace ℝ (StrongWeakTestSpace (H := H)) where
  norm_smul_le c f := by
    refine strongWeakTestNorm_le_of_forall fun z ↦ ?_
    calc |c * f.toFun z| = ‖c‖ * |f.toFun z| := by rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ‖c‖ * (strongWeakTestNorm f * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_toFun_le_strongWeakTestNorm f z) (norm_nonneg c)
      _ = (‖c‖ * strongWeakTestNorm f) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by ring

private instance instCompleteSpaceStrongWeakTestSpace [CompleteSpace H] :
    CompleteSpace (StrongWeakTestSpace (H := H)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_pt (z : H × H) : CauchySeq (fun n ↦ (u n).toFun z) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hden : 0 < 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
    obtain ⟨N, hN⟩ := hu (ε / (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) (div_pos hε hden)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hle :
        |(u m).toFun z - (u n).toFun z| ≤ dist (u n) (u m) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      rw [sub_eq_neg_add]; exact abs_toFun_le_strongWeakTestNorm (-u n + u m) z
    rw [Real.dist_eq, abs_sub_comm]
    calc |(u m).toFun z - (u n).toFun z|
        ≤ dist (u n) (u m) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := hle
      _ < (ε / (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
          mul_lt_mul_of_pos_right (hN n hn m hm) hden
      _ = ε := div_mul_cancel₀ ε hden.ne'
  let f : H × H → ℝ := fun z ↦ limUnder atTop (fun n ↦ (u n).toFun z)
  have hf_lim (z : H × H) : Tendsto (fun n ↦ (u n).toFun z) atTop (𝓝 (f z)) :=
    (hcauchy_pt z).tendsto_limUnder
  have hunif :
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : H × H,
        |f z - (u n).toFun z| ≤ ε * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn z ↦ le_of_tendsto ((hf_lim z).sub tendsto_const_nhds).abs ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    have hle :
        |(u m).toFun z - (u n).toFun z| ≤ dist (u n) (u m) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      rw [sub_eq_neg_add]; exact abs_toFun_le_strongWeakTestNorm (-u n + u m) z
    exact hle.trans (mul_le_mul_of_nonneg_right (hN n hn m hm).le (by positivity))
  have hf_seq :
      SeqContinuous (fun z : H × WeakBilin (innerₗ H) ↦ f (z.1, (toWeak H).symm z.2)) := by
    intro w p hw
    have hw1 : Tendsto (fun k ↦ (w k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hw
    have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hw
    obtain ⟨R₁', hR₁'⟩ := bddAbove_of_tendsto_atTop hw1.norm
    let R₁ : ℝ := max R₁' 0
    have hR₁ (k : ℕ) : ‖(w k).1‖ ≤ R₁ := (hR₁' k).trans (le_max_left _ _)
    let g_dual : ℕ → H →L[ℝ] ℝ := fun k ↦ innerSL ℝ ((toWeak H).symm (w k).2)
    have hg_pt (v : H) : ∃ C : ℝ, ∀ k : ℕ, ‖g_dual k v‖ ≤ C := by
      have hlim := (((WeakBilin.eval_continuous (innerₗ H) v).tendsto p.2).comp hw2).norm
      have hfun (k : ℕ) : ‖g_dual k v‖ = ‖innerₗ H (w k).2 v‖ := by
        change ‖innerₗ H ((toWeak H).symm (w k).2) v‖ = _; rw [toWeak_symm_apply]
      obtain ⟨C, hC⟩ := bddAbove_of_tendsto_atTop hlim
      exact ⟨C, fun k ↦ (hfun k).symm ▸ hC k⟩
    obtain ⟨R₂', hR₂'⟩ := banach_steinhaus hg_pt
    let R₂ : ℝ := max R₂' 0
    have hR₂ (k : ℕ) : ‖(toWeak H).symm (w k).2‖ ≤ R₂ := by
      rw [← innerSL_apply_norm ℝ]; exact (hR₂' k).trans (le_max_left _ _)
    let B : ℝ := max (1 + R₁ ^ 2 + R₂ ^ 2) (1 + ‖p.1‖ ^ 2 + ‖(toWeak H).symm p.2‖ ^ 2)
    have hBpos : 0 < B := (by positivity : 0 < 1 + R₁ ^ 2 + R₂ ^ 2).trans_le (le_max_left _ _)
    have hwB (k : ℕ) : 1 + ‖(w k).1‖ ^ 2 + ‖(toWeak H).symm (w k).2‖ ^ 2 ≤ B := by
      have hsq1 : ‖(w k).1‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR₁ k) 2
      have hsq2 : ‖(toWeak H).symm (w k).2‖ ^ 2 ≤ R₂ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hR₂ k) 2
      exact (by linarith : 1 + ‖(w k).1‖ ^ 2 + ‖(toWeak H).symm (w k).2‖ ^ 2 ≤
        1 + R₁ ^ 2 + R₂ ^ 2).trans (le_max_left _ _)
    have hpB : 1 + ‖p.1‖ ^ 2 + ‖(toWeak H).symm p.2‖ ^ 2 ≤ B := le_max_right _ _
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := hunif (δ / (3 * B)) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.1 ((u N).prop.1 hw)) (δ / 3) (by positivity)] with k hk
    rw [Real.dist_eq] at hk ⊢
    dsimp only [Function.comp_apply] at hk ⊢
    have h1 : |f ((w k).1, (toWeak H).symm (w k).2) -
        (u N).toFun ((w k).1, (toWeak H).symm (w k).2)| ≤ δ / 3 := by
      calc |f ((w k).1, (toWeak H).symm (w k).2) -
              (u N).toFun ((w k).1, (toWeak H).symm (w k).2)|
          ≤ (δ / (3 * B)) * (1 + ‖(w k).1‖ ^ 2 + ‖(toWeak H).symm (w k).2‖ ^ 2) :=
            hN N le_rfl _
        _ ≤ (δ / (3 * B)) * B := mul_le_mul_of_nonneg_left (hwB k) (by positivity)
        _ = δ / 3 := by field_simp [hBpos.ne']
    have h2 : |(u N).toFun (p.1, (toWeak H).symm p.2) - f (p.1, (toWeak H).symm p.2)| ≤ δ / 3 := by
      rw [abs_sub_comm]
      calc |f (p.1, (toWeak H).symm p.2) - (u N).toFun (p.1, (toWeak H).symm p.2)|
          ≤ (δ / (3 * B)) * (1 + ‖p.1‖ ^ 2 + ‖(toWeak H).symm p.2‖ ^ 2) := hN N le_rfl _
        _ ≤ (δ / (3 * B)) * B := mul_le_mul_of_nonneg_left hpB (by positivity)
        _ = δ / 3 := by field_simp [hBpos.ne']
    linarith [abs_sub_le (f ((w k).1, (toWeak H).symm (w k).2))
        ((u N).toFun ((w k).1, (toWeak H).symm (w k).2)) (f (p.1, (toWeak H).symm p.2)),
      abs_sub_le ((u N).toFun ((w k).1, (toWeak H).symm (w k).2))
        ((u N).toFun (p.1, (toWeak H).symm p.2)) (f (p.1, (toWeak H).symm p.2))]
  have hf_sub :
      ∀ ε > 0, ∃ A ≥ 0, ∀ x y : H, |f (x, y)| ≤ A * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    obtain ⟨A, hA, hAu⟩ := (u N).prop.2 (ε / 2) (half_pos hε)
    refine ⟨A + ε / 2, by positivity, fun x y ↦ ?_⟩
    have h1 := hN N le_rfl (x, y)
    have h2 := hAu x y
    have habs : |f (x, y)| ≤ |f (x, y) - (u N).toFun (x, y)| + |(u N).toFun (x, y)| := by
      simpa using abs_add_le (f (x, y) - (u N).toFun (x, y)) ((u N).toFun (x, y))
    linarith
  refine ⟨⟨f, hf_seq, hf_sub⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : dist (u n) ⟨f, hf_seq, hf_sub⟩ ≤ ε / 2 := by
    refine strongWeakTestNorm_le_of_forall fun z ↦ ?_
    have h1 := hN n hn z
    rwa [sub_eq_neg_add] at h1
  linarith

omit [InnerProductSpace ℝ H] in
private theorem integrable_fst_norm_sq_of_sw [MeasurableSpace H] [BorelSpace H]
    (γ : StrongWeakCoupling H) :
    Integrable (fun z : H × H ↦ ‖z.1‖ ^ 2) γ.1 := by
  refine γ.2.2.mono' ((continuous_norm.pow 2).measurable.comp measurable_fst).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖z.2‖]

omit [InnerProductSpace ℝ H] in
private theorem integrable_snd_norm_sq_of_sw [MeasurableSpace H] [BorelSpace H]
    (γ : StrongWeakCoupling H) :
    Integrable (fun z : H × H ↦ ‖z.2‖ ^ 2) γ.1 := by
  refine γ.2.2.mono' ((continuous_norm.pow 2).measurable.comp measurable_snd).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖z.1‖]

private theorem integrable_of_isStrongWeakSubquadraticTest [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] (γ : StrongWeakCoupling H) {ζ : H × H → ℝ}
    (hζ : IsStrongWeakSubquadraticTest ζ) :
    Integrable ζ γ.1 := by
  have : IsProbabilityMeasure γ.1 := γ.2.1
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hseq : SeqContinuous ζ := by
    have heq : ζ = fun x : H × H ↦ ζ (x.1, (toWeak H).symm (toWeak H x.2)) := by
      ext x; rw [LinearEquiv.symm_apply_apply]
    rw [heq]
    exact fun _ _ hu ↦
      hζ.1 ((continuous_fst.prodMk (continuous_toWeak.comp continuous_snd)).seqContinuous hu)
  obtain ⟨C, _, hC⟩ := strongWeakTestSpace_exists_bound ⟨ζ, hζ⟩
  have hdom : Integrable (fun z : H × H ↦ C * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) γ.1 := by
    simpa [add_assoc] using ((integrable_const (1 : ℝ)).add γ.2.2).const_mul C
  refine hdom.mono' hseq.continuous.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]; exact hC z

private def strongWeakEvalCLM [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (γ : StrongWeakCoupling H) :
    StrongWeakTestSpace (H := H) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ζ ↦ ∫ z, ζ.toFun z ∂γ.1
      map_add' := fun ζ₁ ζ₂ ↦ integral_add
        (integrable_of_isStrongWeakSubquadraticTest γ ζ₁.prop)
        (integrable_of_isStrongWeakSubquadraticTest γ ζ₂.prop)
      map_smul' := fun c ζ ↦ integral_const_mul c ζ.toFun }
    (∫ z : H × H, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂γ.1)
    fun ζ ↦ by
      have : IsProbabilityMeasure γ.1 := γ.2.1
      have hdom : Integrable (fun z : H × H ↦ ‖ζ‖ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) γ.1 := by
        simpa [add_assoc] using ((integrable_const (1 : ℝ)).add γ.2.2).const_mul ‖ζ‖
      calc ‖∫ z, ζ.toFun z ∂γ.1‖
          ≤ ∫ z, ‖ζ.toFun z‖ ∂γ.1 := norm_integral_le_integral_norm _
        _ ≤ ∫ z, ‖ζ‖ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂γ.1 :=
            integral_mono (integrable_of_isStrongWeakSubquadraticTest γ ζ.prop).norm hdom
              fun z ↦ by rw [Real.norm_eq_abs]; exact abs_toFun_le_strongWeakTestNorm ζ z
        _ = (∫ z : H × H, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂γ.1) * ‖ζ‖ := by
            rw [integral_const_mul, mul_comm]

private theorem bddAbove_snd_norm_sq_of_tendsto_strongWeakCoupling
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {γs : ℕ → StrongWeakCoupling H} {γ : StrongWeakCoupling H}
    (hγ : Tendsto γs atTop (@nhds _ (strongWeakCouplingTopology H) γ)) :
    BddAbove (Set.range fun n ↦ ∫ z, ‖z.2‖ ^ 2 ∂(γs n).1) := by
  classical
  have hpt (ζ : StrongWeakTestSpace (H := H)) :
      ∃ C : ℝ, ∀ n : ℕ, ‖strongWeakEvalCLM (γs n) ζ‖ ≤ C :=
    bddAbove_of_tendsto_atTop ((tendsto_strongWeakCouplingTopology_iff.1 hγ) ζ.toFun ζ.prop).norm
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  let C : ℝ := max C' 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC (n : ℕ) : ‖strongWeakEvalCLM (γs n)‖ ≤ C := (hC' n).trans (le_max_left _ _)
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have hcount : Countable w := by
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
    let pick : w → ℕ := fun i ↦
      Nat.find (hd.exists_mem_open Metric.isOpen_ball
        ⟨(b i : H), Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
    refine Function.Injective.countable (f := pick) fun i j hij ↦ ?_
    by_contra hne
    have hi := Nat.find_spec (hd.exists_mem_open Metric.isOpen_ball
      ⟨(b i : H), Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
    have hj := Nat.find_spec (hd.exists_mem_open Metric.isOpen_ball
      ⟨(b j : H), Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
    change d (pick i) ∈ Metric.ball (b i : H) (1 / 2) at hi
    rw [hij] at hi
    rw [Metric.mem_ball, dist_eq_norm] at hi hj
    have horth : ‖(b i : H) - (b j : H)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
      norm_num
    have hlt : ‖(b i : H) - (b j : H)‖ < 1 := by
      calc ‖(b i : H) - (b j : H)‖ = ‖((b i : H) - d (pick j)) + (d (pick j) - (b j : H))‖ := by
            abel_nf
        _ ≤ ‖(b i : H) - d (pick j)‖ + ‖d (pick j) - (b j : H)‖ := norm_add_le _ _
        _ = ‖d (pick j) - (b i : H)‖ + ‖d (pick j) - (b j : H)‖ := by rw [norm_sub_rev]
        _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
        _ = 1 := by norm_num
    have hlt2 : ‖(b i : H) - (b j : H)‖ ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    linarith
  let _ : Encodable w := Encodable.ofCountable w
  let S : ℕ → Finset w := fun N ↦
    (Finset.range (N + 1)).biUnion fun k ↦ (Encodable.decode (α := w) k).toFinset
  have hS_mono : Monotone S := fun a b hab ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ hab))
  have hhasSum (y : H) : HasSum (fun i : w ↦ ⟪y, (b i : H)⟫ ^ 2) (‖y‖ ^ 2) := by
    have h1 := b.hasSum_inner_mul_inner y y
    have heq : (fun i : w ↦ ⟪y, (b i : H)⟫ * ⟪(b i : H), y⟫) = fun i : w ↦ ⟪y, (b i : H)⟫ ^ 2 := by
      ext i; rw [real_inner_comm (b i : H) y, sq]
    rwa [heq, real_inner_self_eq_norm_sq] at h1
  have hsum_le (s : Finset w) (y : H) : ∑ i ∈ s, ⟪y, (b i : H)⟫ ^ 2 ≤ ‖y‖ ^ 2 :=
    sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) (hhasSum y)
  have hsum_tendsto (y : H) :
      Tendsto (fun N ↦ ∑ i ∈ S N, ⟪y, (b i : H)⟫ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := by
    have hsum := hhasSum y
    rw [HasSum, SummationFilter.unconditional_filter] at hsum
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hsum ε hε)
    rw [eventually_atTop]
    refine ⟨t₀.sup Encodable.encode, fun N hN ↦ ?_⟩
    have hsub : t₀ ⊆ S N := by
      intro i hi
      rw [Finset.mem_biUnion]
      refine ⟨Encodable.encode i, Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.le_sup hi).trans hN)), ?_⟩
      simp [Encodable.encodek]
    have h1 := ht₀ (S N) hsub
    rw [Real.dist_eq, abs_sub_lt_iff] at h1 ⊢
    exact ⟨by linarith [hsum_le (S N) y], by linarith [h1.2]⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  have : IsProbabilityMeasure (γs n).1 := (γs n).2.1
  have hint_snd := integrable_snd_norm_sq_of_sw (γs n)
  let φ : ℕ → ℕ → H × H → ℝ := fun N R z ↦ min (∑ i ∈ S N, ⟪z.2, (b i : H)⟫ ^ 2) (R : ℝ)
  have hφ_nonneg (N R : ℕ) (z : H × H) : 0 ≤ φ N R z :=
    le_min (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg R)
  have hφ_le_snd (N R : ℕ) (z : H × H) : φ N R z ≤ ‖z.2‖ ^ 2 :=
    (min_le_left _ _).trans (hsum_le (S N) z.2)
  have hφ_test (N R : ℕ) : IsStrongWeakSubquadraticTest (φ N R) := by
    refine ⟨?_, fun ε hε ↦ ⟨(R : ℝ), Nat.cast_nonneg R, fun x y ↦ ?_⟩⟩
    · have heq :
          (fun z : H × WeakBilin (innerₗ H) ↦
            min (∑ i ∈ S N, ⟪(toWeak H).symm z.2, (b i : H)⟫ ^ 2) (R : ℝ)) =
          fun z : H × WeakBilin (innerₗ H) ↦
            min (∑ i ∈ S N, (innerₗ H z.2 (b i : H)) ^ 2) (R : ℝ) := by
        ext z
        refine congrArg (fun t : ℝ ↦ min t (R : ℝ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
        change (innerₗ H ((toWeak H).symm z.2) (b i : H)) ^ 2 = _
        rw [toWeak_symm_apply]
      have hsum_cont :
          Continuous (fun z : H × WeakBilin (innerₗ H) ↦
            ∑ i ∈ S N, (innerₗ H z.2 (b i : H)) ^ 2) := by
        classical
        refine Finset.induction_on (S N) continuous_const fun a s ha ih ↦ ?_
        simp_rw [Finset.sum_insert ha]
        exact (((WeakBilin.eval_continuous (innerₗ H) (b a : H)).comp continuous_snd).pow 2).add ih
      have hcont :
          Continuous (fun z : H × WeakBilin (innerₗ H) ↦
            min (∑ i ∈ S N, ⟪(toWeak H).symm z.2, (b i : H)⟫ ^ 2) (R : ℝ)) := by
        rw [heq]
        exact hsum_cont.min continuous_const
      exact hcont.seqContinuous
    · rw [abs_of_nonneg (hφ_nonneg N R (x, y))]
      calc φ N R (x, y) ≤ (R : ℝ) := min_le_right _ _
        _ ≤ (R : ℝ) * (1 + ‖x‖ ^ 2) :=
            le_mul_of_one_le_right (Nat.cast_nonneg R) (by nlinarith [sq_nonneg ‖x‖])
        _ ≤ (R : ℝ) * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2 := by
            linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]
  have hφ_norm_le (N R : ℕ) : ‖(⟨φ N R, hφ_test N R⟩ : StrongWeakTestSpace (H := H))‖ ≤ 1 := by
    refine strongWeakTestNorm_le_of_forall fun z ↦ ?_
    rw [abs_of_nonneg (hφ_nonneg N R z), one_mul]
    exact (hφ_le_snd N R z).trans (by linarith [sq_nonneg ‖z.1‖])
  have hφ_int_le (N R : ℕ) : ∫ z, φ N R z ∂(γs n).1 ≤ C := by
    let ζ : StrongWeakTestSpace (H := H) := ⟨φ N R, hφ_test N R⟩
    calc ∫ z, φ N R z ∂(γs n).1 ≤ ‖strongWeakEvalCLM (γs n) ζ‖ := le_abs_self _
      _ ≤ ‖strongWeakEvalCLM (γs n)‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := mul_le_mul (hC n) (hφ_norm_le N R) (norm_nonneg ζ) hC0
      _ = C := mul_one C
  have hN_int_le (N : ℕ) : ∫ z, (∑ i ∈ S N, ⟪z.2, (b i : H)⟫ ^ 2) ∂(γs n).1 ≤ C := by
    have hmct_R :
        Tendsto (fun R : ℕ ↦ ∫ z, φ N R z ∂(γs n).1) atTop
          (𝓝 (∫ z, (∑ i ∈ S N, ⟪z.2, (b i : H)⟫ ^ 2) ∂(γs n).1)) := by
      refine integral_tendsto_of_tendsto_of_monotone
        (fun R ↦ hint_snd.mono' (by fun_prop) (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg N R z)]; exact hφ_le_snd N R z))
        (hint_snd.mono' (by fun_prop) (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact hsum_le (S N) z.2))
        (.of_forall fun z a b hab ↦ min_le_min le_rfl (Nat.cast_le.2 hab))
        (.of_forall fun z ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (∑ i ∈ S N, ⟪z.2, (b i : H)⟫ ^ 2)] with R hR
      exact (min_eq_left hR).symm
    exact le_of_tendsto' hmct_R fun R ↦ hφ_int_le N R
  have hmct_N :
      Tendsto (fun N : ℕ ↦ ∫ z, (∑ i ∈ S N, ⟪z.2, (b i : H)⟫ ^ 2) ∂(γs n).1) atTop
        (𝓝 (∫ z, ‖z.2‖ ^ 2 ∂(γs n).1)) :=
    integral_tendsto_of_tendsto_of_monotone
      (fun N ↦ hint_snd.mono' (by fun_prop) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hsum_le (S N) z.2))
      hint_snd
      (.of_forall fun z a b hab ↦
        Finset.sum_le_sum_of_subset_of_nonneg (hS_mono hab) fun _ _ _ ↦ sq_nonneg _)
      (.of_forall fun z ↦ hsum_tendsto z.2)
  exact le_of_tendsto' hmct_N fun N ↦ hN_int_le N

private theorem setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s t : Set α} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x in s ∪ t, f x ∂μ ≤ ∫ x in s, f x ∂μ + ∫ x in t, f x ∂μ := by
  rw [show s ∪ t = s ∪ (t \ s) from (union_sdiff_self (s := s) (t := t)).symm,
    setIntegral_union disjoint_sdiff_self_right (ht.diff hs)
      hf_int.integrableOn hf_int.integrableOn]
  exact add_le_add le_rfl
    (setIntegral_mono_set hf_int.integrableOn (.of_forall hf_nn)
      (Eventually.of_forall sdiff_subset))

private theorem sq_add_one_ge {x : ℝ} (hx : 0 ≤ x) : x ≤ (Real.sqrt x + 1) ^ 2 := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

private theorem sq_add_one_le {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x + 1) ^ 2 ≤ 2 * x + 2 := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1)]

private theorem sw_M_le_mul {δ M₂ ε A R₁ R₂₀ M A₁ : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hεM : ε * M₂ = δ / 64)
    (hR₁ : 1 ≤ R₁)
    (hR₂₀ : R₂₀ ^ 2 ≤ 2 * (64 * (A * R₁ + δ / 32 + 1) * M₂ / δ) + 2)
    (hM_eq : M = A * R₁ + ε * R₂₀ ^ 2 + δ / 32)
    (hA₁_eq : A₁ = 3 * A + 3 * δ / 32 + 2 * ε + 3) :
    M ≤ A₁ * R₁ := by
  have h1 : ε * R₂₀ ^ 2 ≤ 2 * (A * R₁ + δ / 32 + 1) + 2 * ε := by
    calc ε * R₂₀ ^ 2 ≤ ε * (2 * (64 * (A * R₁ + δ / 32 + 1) * M₂ / δ) + 2) :=
          mul_le_mul_of_nonneg_left hR₂₀ hε
      _ = 2 * (A * R₁ + δ / 32 + 1) * (64 * (ε * M₂) / δ) + 2 * ε := by ring
      _ = 2 * (A * R₁ + δ / 32 + 1) * (64 * (δ / 64) / δ) + 2 * ε := by rw [hεM]
      _ = 2 * (A * R₁ + δ / 32 + 1) + 2 * ε := by field_simp [hδ.ne']
  have h2 : 0 ≤ 3 * δ / 32 + 2 * ε + 3 := by positivity
  have h3 : (3 * δ / 32 + 2 * ε + 3) * 1 ≤ (3 * δ / 32 + 2 * ε + 3) * R₁ :=
    mul_le_mul_of_nonneg_left hR₁ h2
  calc M = A * R₁ + ε * R₂₀ ^ 2 + δ / 32 := hM_eq
    _ ≤ 3 * A * R₁ + (3 * δ / 32 + 2 * ε + 3) * 1 := by linarith only [h1]
    _ ≤ 3 * A * R₁ + (3 * δ / 32 + 2 * ε + 3) * R₁ := add_le_add le_rfl h3
    _ = A₁ * R₁ := by rw [hA₁_eq]; ring

private theorem sw_herr_bound
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {ζ : H × H → ℝ} (hζ : IsStrongWeakSubquadraticTest ζ)
    {δ M₂ ε A A₁ R₁ R₂₀ M η : ℝ}
    (hδ : 0 < δ) (hM₂_pos : 0 < M₂) (hε : 0 < ε) (hεM : ε * M₂ = δ / 64)
    (hA : 0 ≤ A) (hAζ : ∀ x y : H, |ζ (x, y)| ≤ A * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2)
    (hA₁ : 0 < A₁) (hA_le_A₁ : A ≤ A₁)
    (hR₁_pos : 1 ≤ R₁) (hR₂₀_pos : 0 < R₂₀)
    (hR₂₀_sq : 64 * (A * R₁ + δ / 32 + 1) * M₂ / δ ≤ R₂₀ ^ 2)
    (hM_pos : 0 < M) (hM_eq : M = A * R₁ + ε * R₂₀ ^ 2 + δ / 32) (hM_le : M ≤ A₁ * R₁)
    (hη_eq : η = δ / (32 * (A * R₁ + M + 1)))
    {K₁ : Set H} (hK₁_comp : IsCompact K₁)
    {f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ}
    (hf_bound : ∀ z : H × WeakBilin (innerₗ H), |f z| ≤ M)
    (hf_K : ∀ z : H × H, z.1 ∈ K₁ → 1 + ‖z.1‖ ^ 2 < R₁ → ‖z.2‖ ≤ R₂₀ →
      |ζ z - f (z.1, toWeak H z.2)| ≤ δ / 32)
    (ν : StrongWeakCoupling H)
    (hν_tail :
      (∫ z in {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}, (1 + ‖z.1‖ ^ 2) ∂ν.1) ≤ δ / (32 * A₁) ∧
        ν.1.real {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2} ≤ δ / (32 * A₁))
    (hν_K₁ : ν.1.real (K₁ᶜ ×ˢ univ) ≤ η)
    (hν_M₂ : ∫ z, ‖z.2‖ ^ 2 ∂ν.1 ≤ M₂) :
    |∫ z, ζ z ∂ν.1 - ∫ z, f (z.1, toWeak H z.2) ∂ν.1| ≤ δ / 4 := by
  have : IsProbabilityMeasure ν.1 := ν.2.1
  have hint_ζ := integrable_of_isStrongWeakSubquadraticTest ν hζ
  have hint_f : Integrable (fun z : H × H ↦ f (z.1, toWeak H z.2)) ν.1 :=
    integrable_of_isStrongWeakSubquadraticTest ν
      (isStrongWeakSubquadraticTest_of_boundedContinuous f)
  have hint_fst : Integrable (fun z : H × H ↦ (1 : ℝ) + ‖z.1‖ ^ 2) ν.1 :=
    (integrable_const (1 : ℝ)).add (integrable_fst_norm_sq_of_sw ν)
  have hint_snd := integrable_snd_norm_sq_of_sw ν
  let E₁ : Set (H × H) := {z | R₁ ≤ 1 + ‖z.1‖ ^ 2}
  let E₂ : Set (H × H) := K₁ᶜ ×ˢ univ
  let E₃ : Set (H × H) := {z | R₂₀ < ‖z.2‖}
  let G : Set (H × H) := {z | z.1 ∈ K₁ ∧ 1 + ‖z.1‖ ^ 2 < R₁ ∧ ‖z.2‖ ≤ R₂₀}
  have hG_cont : Continuous (fun z : H × H ↦ (1 : ℝ) + ‖z.1‖ ^ 2) :=
    continuous_const.add (continuous_fst.norm.pow 2)
  have hG_meas : MeasurableSet G := by
    have hG_eq :
        G = (Prod.fst ⁻¹' K₁ ∩ {z : H × H | 1 + ‖z.1‖ ^ 2 < R₁}) ∩
          {z : H × H | ‖z.2‖ ≤ R₂₀} := by
      ext z
      simp only [G, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact and_assoc.symm
    rw [hG_eq]
    exact ((hK₁_comp.measurableSet.preimage continuous_fst.measurable).inter
      (isOpen_lt hG_cont (continuous_const (y := R₁))).measurableSet).inter
      (isClosed_le continuous_snd.norm (continuous_const (y := R₂₀))).measurableSet
  have hE₁_meas : MeasurableSet E₁ :=
    (isClosed_le (continuous_const (y := R₁)) hG_cont).measurableSet
  have hE₂_meas : MeasurableSet E₂ := hK₁_comp.measurableSet.compl.prod MeasurableSet.univ
  have hE₃_meas : MeasurableSet E₃ :=
    (isOpen_lt continuous_const continuous_snd.norm).measurableSet
  have hGc : Gᶜ ⊆ E₁ ∪ (E₂ ∩ E₁ᶜ) ∪ (E₃ ∩ E₁ᶜ) := by
    intro z hz
    simp only [G, mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt, not_le] at hz
    by_cases h1 : R₁ ≤ 1 + ‖z.1‖ ^ 2
    · exact Or.inl (Or.inl h1)
    · push Not at h1
      rcases hz with hz1 | hz2 | hz3
      · exact Or.inl (Or.inr ⟨⟨hz1, trivial⟩, not_le.2 h1⟩)
      · exact absurd h1 (not_lt.2 hz2)
      · exact Or.inr ⟨hz3, not_le.2 h1⟩
  have hmarkov3 : ν.1.real E₃ ≤ M₂ / R₂₀ ^ 2 := by
    calc ν.1.real E₃ = ∫ _ in E₃, (1 : ℝ) ∂ν.1 := by simp [Measure.real]
      _ ≤ ∫ z in E₃, (‖z.2‖ ^ 2 / R₂₀ ^ 2) ∂ν.1 :=
          setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
            (hint_snd.div_const _).integrableOn hE₃_meas fun z hz ↦ by
              rw [one_le_div (sq_pos_of_pos hR₂₀_pos)]
              exact pow_le_pow_left₀ hR₂₀_pos.le hz.le 2
      _ ≤ ∫ z, (‖z.2‖ ^ 2 / R₂₀ ^ 2) ∂ν.1 :=
          setIntegral_le_integral (hint_snd.div_const _) (.of_forall fun z ↦ by positivity)
      _ = (∫ z, ‖z.2‖ ^ 2 ∂ν.1) / R₂₀ ^ 2 := integral_div _ _
      _ ≤ M₂ / R₂₀ ^ 2 := div_le_div_of_nonneg_right hν_M₂ (sq_nonneg _)
  have hE₃_le : M₂ / R₂₀ ^ 2 ≤ δ / (64 * (A * R₁ + δ / 32 + 1)) := by
    rw [div_le_iff₀ (sq_pos_of_pos hR₂₀_pos)]
    have h1 : 64 * (A * R₁ + δ / 32 + 1) * M₂ ≤ δ * R₂₀ ^ 2 :=
      ((div_le_iff₀ hδ).1 hR₂₀_sq).trans_eq (mul_comm _ _)
    calc M₂ = (64 * (A * R₁ + δ / 32 + 1) * M₂) / (64 * (A * R₁ + δ / 32 + 1)) := by
          field_simp [(by positivity : (64 * (A * R₁ + δ / 32 + 1) : ℝ) ≠ 0)]
      _ ≤ (δ * R₂₀ ^ 2) / (64 * (A * R₁ + δ / 32 + 1)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = δ / (64 * (A * R₁ + δ / 32 + 1)) * R₂₀ ^ 2 := by ring
  have hprob_G_le : ν.1.real G ≤ 1 := by
    calc ν.1.real G ≤ ν.1.real univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [Measure.real]
  have hint_diff_G : ∫ z in G, |ζ z - f (z.1, toWeak H z.2)| ∂ν.1 ≤ δ / 32 := by
    calc ∫ z in G, |ζ z - f (z.1, toWeak H z.2)| ∂ν.1
        ≤ ∫ _ in G, (δ / 32) ∂ν.1 :=
          setIntegral_mono_on (hint_ζ.sub hint_f).norm.integrableOn
            (integrable_const (δ / 32)).integrableOn hG_meas
            fun z hz ↦ hf_K z hz.1 hz.2.1 hz.2.2
      _ = ν.1.real G * (δ / 32) := by simp [Measure.real]
      _ ≤ 1 * (δ / 32) := mul_le_mul_of_nonneg_right hprob_G_le (by positivity)
      _ = δ / 32 := one_mul _
  have hint_Gc_A : ∫ z in Gᶜ, A * (1 + ‖z.1‖ ^ 2) ∂ν.1 ≤ 3 * δ / 32 := by
    have hint_A : Integrable (fun z : H × H ↦ A * (1 + ‖z.1‖ ^ 2)) ν.1 := hint_fst.const_mul A
    have hmono := setIntegral_mono_set hint_A.integrableOn (.of_forall fun z ↦ by positivity)
      (Eventually.of_forall hGc)
    have hunion1 := setIntegral_union_le_of_nonneg hint_A (fun z ↦ by positivity)
      (hE₁_meas.union (hE₂_meas.inter hE₁_meas.compl)) (hE₃_meas.inter hE₁_meas.compl)
    have hunion2 := setIntegral_union_le_of_nonneg hint_A (fun z ↦ by positivity)
      hE₁_meas (hE₂_meas.inter hE₁_meas.compl)
    have hterm1 : ∫ z in E₁, A * (1 + ‖z.1‖ ^ 2) ∂ν.1 ≤ δ / 32 := by
      rw [integral_const_mul]
      calc A * ∫ z in E₁, (1 + ‖z.1‖ ^ 2) ∂ν.1
          ≤ A₁ * (δ / (32 * A₁)) := mul_le_mul hA_le_A₁ hν_tail.1
            (setIntegral_nonneg hE₁_meas fun _ _ ↦ by positivity) hA₁.le
        _ = δ / 32 := by field_simp [hA₁.ne']
    have hterm2 : ∫ z in E₂ ∩ E₁ᶜ, A * (1 + ‖z.1‖ ^ 2) ∂ν.1 ≤ δ / 32 := by
      have hden : (0 : ℝ) < A * R₁ + M + 1 := by positivity
      have hle : A * R₁ ≤ A * R₁ + M + 1 := by linarith only [hM_pos]
      calc ∫ z in E₂ ∩ E₁ᶜ, A * (1 + ‖z.1‖ ^ 2) ∂ν.1
          ≤ ∫ _ in E₂ ∩ E₁ᶜ, (A * R₁) ∂ν.1 :=
            setIntegral_mono_on hint_A.integrableOn (integrable_const _).integrableOn
              (hE₂_meas.inter hE₁_meas.compl) fun z hz ↦
                mul_le_mul_of_nonneg_left (not_le.1 hz.2).le hA
        _ = ν.1.real (E₂ ∩ E₁ᶜ) * (A * R₁) := by simp [Measure.real]
        _ ≤ η * (A * R₁) :=
            mul_le_mul_of_nonneg_right ((measureReal_mono inter_subset_left).trans hν_K₁)
              (by positivity)
        _ = (δ / 32) * ((A * R₁) / (A * R₁ + M + 1)) := by rw [hη_eq]; field_simp [hden.ne']
        _ ≤ (δ / 32) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hden).2 hle) (by positivity)
        _ = δ / 32 := mul_one _
    have hterm3 : ∫ z in E₃ ∩ E₁ᶜ, A * (1 + ‖z.1‖ ^ 2) ∂ν.1 ≤ δ / 32 := by
      have hden : (0 : ℝ) < 64 * (A * R₁ + δ / 32 + 1) := by positivity
      calc ∫ z in E₃ ∩ E₁ᶜ, A * (1 + ‖z.1‖ ^ 2) ∂ν.1
          ≤ ∫ _ in E₃ ∩ E₁ᶜ, (A * R₁) ∂ν.1 :=
            setIntegral_mono_on hint_A.integrableOn (integrable_const _).integrableOn
              (hE₃_meas.inter hE₁_meas.compl) fun z hz ↦
                mul_le_mul_of_nonneg_left (not_le.1 hz.2).le hA
        _ = ν.1.real (E₃ ∩ E₁ᶜ) * (A * R₁) := by simp [Measure.real]
        _ ≤ (δ / (64 * (A * R₁ + δ / 32 + 1))) * (A * R₁) :=
            mul_le_mul_of_nonneg_right
              (((measureReal_mono inter_subset_left).trans hmarkov3).trans hE₃_le) (by positivity)
        _ = δ * ((A * R₁) / (64 * (A * R₁ + δ / 32 + 1))) := by ring
        _ ≤ δ * (1 / 32) := by
            refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hden (by norm_num)).2 ?_) hδ.le
            have h0 : 0 ≤ A * R₁ := by positivity
            linarith only [h0, hδ]
        _ = δ / 32 := by ring
    linarith only [hmono, hunion1, hunion2, hterm1, hterm2, hterm3]
  have hint_Gc_M : ∫ z in Gᶜ, M ∂ν.1 ≤ 3 * δ / 32 := by
    have hGc' : Gᶜ ⊆ E₁ ∪ E₂ ∪ E₃ := hGc.trans (union_subset_union
      (union_subset_union_right _ inter_subset_left) inter_subset_left)
    have hint_M : Integrable (fun _ : H × H ↦ M) ν.1 := integrable_const M
    have hmono := setIntegral_mono_set hint_M.integrableOn (.of_forall fun _ ↦ hM_pos.le)
      (Eventually.of_forall hGc')
    have hunion1 := setIntegral_union_le_of_nonneg hint_M (fun _ ↦ hM_pos.le)
      (hE₁_meas.union hE₂_meas) hE₃_meas
    have hunion2 := setIntegral_union_le_of_nonneg hint_M (fun _ ↦ hM_pos.le)
      hE₁_meas hE₂_meas
    have hM1 : ∫ z in E₁, M ∂ν.1 ≤ δ / 32 := by
      calc ∫ z in E₁, M ∂ν.1
          ≤ ∫ _ in E₁, (A₁ * R₁) ∂ν.1 :=
            setIntegral_mono_on hint_M.integrableOn
              (integrable_const (A₁ * R₁)).integrableOn hE₁_meas fun _ _ ↦ hM_le
        _ ≤ ∫ z in E₁, A₁ * (1 + ‖z.1‖ ^ 2) ∂ν.1 :=
            setIntegral_mono_on (integrable_const (A₁ * R₁)).integrableOn
              (hint_fst.const_mul A₁).integrableOn hE₁_meas fun z hz ↦
                mul_le_mul_of_nonneg_left hz hA₁.le
        _ = A₁ * ∫ z in E₁, (1 + ‖z.1‖ ^ 2) ∂ν.1 := integral_const_mul _ _
        _ ≤ A₁ * (δ / (32 * A₁)) := mul_le_mul_of_nonneg_left hν_tail.1 hA₁.le
        _ = δ / 32 := by field_simp [hA₁.ne']
    have hM2 : ∫ z in E₂, M ∂ν.1 ≤ δ / 32 := by
      have hden : (0 : ℝ) < A * R₁ + M + 1 := by positivity
      have h0 : 0 ≤ A * R₁ := by positivity
      have hle : M ≤ A * R₁ + M + 1 := by linarith only [h0]
      rw [setIntegral_const, smul_eq_mul]
      calc ν.1.real E₂ * M ≤ η * M := mul_le_mul_of_nonneg_right hν_K₁ hM_pos.le
        _ = (δ / 32) * (M / (A * R₁ + M + 1)) := by rw [hη_eq]; field_simp [hden.ne']
        _ ≤ (δ / 32) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hden).2 hle) (by positivity)
        _ = δ / 32 := mul_one _
    have hM3 : ∫ z in E₃, M ∂ν.1 ≤ δ / 32 := by
      have hpart1 : (M₂ / R₂₀ ^ 2) * (A * R₁ + δ / 32) ≤ δ / 64 := by
        have hden : (0 : ℝ) < 64 * (A * R₁ + δ / 32 + 1) := by positivity
        calc (M₂ / R₂₀ ^ 2) * (A * R₁ + δ / 32)
            ≤ (δ / (64 * (A * R₁ + δ / 32 + 1))) * (A * R₁ + δ / 32) :=
              mul_le_mul_of_nonneg_right hE₃_le (by positivity)
          _ = δ * ((A * R₁ + δ / 32) / (64 * (A * R₁ + δ / 32 + 1))) := by ring
          _ ≤ δ * (1 / 64) := by
              refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hden (by norm_num)).2 ?_) hδ.le
              linarith only []
          _ = δ / 64 := by ring
      have hpart2 : (M₂ / R₂₀ ^ 2) * (ε * R₂₀ ^ 2) = δ / 64 := by
        calc (M₂ / R₂₀ ^ 2) * (ε * R₂₀ ^ 2) = ε * M₂ := by field_simp [hR₂₀_pos.ne']
          _ = δ / 64 := hεM
      rw [setIntegral_const, smul_eq_mul]
      calc ν.1.real E₃ * M ≤ (M₂ / R₂₀ ^ 2) * M :=
            mul_le_mul_of_nonneg_right hmarkov3 hM_pos.le
        _ = (M₂ / R₂₀ ^ 2) * (A * R₁ + δ / 32) + (M₂ / R₂₀ ^ 2) * (ε * R₂₀ ^ 2) := by
            rw [hM_eq]; ring
        _ ≤ δ / 64 + δ / 64 := add_le_add hpart1 hpart2.le
        _ = δ / 32 := by ring
    linarith only [hmono, hunion1, hunion2, hM1, hM2, hM3]
  have hint_Gc_eps : ∫ z in Gᶜ, ε * ‖z.2‖ ^ 2 ∂ν.1 ≤ δ / 32 := by
    rw [integral_const_mul]
    calc ε * ∫ z in Gᶜ, ‖z.2‖ ^ 2 ∂ν.1
        ≤ ε * ∫ z, ‖z.2‖ ^ 2 ∂ν.1 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_snd (.of_forall fun _ ↦ sq_nonneg _)) hε.le
      _ ≤ ε * M₂ := mul_le_mul_of_nonneg_left hν_M₂ hε.le
      _ = δ / 64 := hεM
      _ ≤ δ / 32 := by linarith only [hδ]
  have hint_diff_Gc :
      ∫ z in Gᶜ, |ζ z - f (z.1, toWeak H z.2)| ∂ν.1 ≤ 7 * δ / 32 := by
    have hint_Aeps : Integrable (fun z : H × H ↦ A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2) ν.1 := by
      have h := (hint_fst.const_mul A).add (hint_snd.const_mul ε)
      rwa [show ((fun z : H × H ↦ A * (1 + ‖z.1‖ ^ 2)) + (fun z : H × H ↦ ε * ‖z.2‖ ^ 2)) =
        fun z ↦ A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2 by ext z; rfl] at h
    have hint_rhs :
        Integrable (fun z : H × H ↦ A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2 + M) ν.1 := by
      have h := hint_Aeps.add (integrable_const M)
      rwa [show ((fun z : H × H ↦ A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2) + fun _ ↦ M) =
        fun z ↦ A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2 + M by ext z; rfl] at h
    have hint_split1 :
        ∫ z in Gᶜ, (A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2 + M) ∂ν.1 =
          (∫ z in Gᶜ, (A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2) ∂ν.1) +
            (∫ z in Gᶜ, M ∂ν.1) :=
      integral_add hint_Aeps.integrableOn (integrable_const M).integrableOn
    have hint_split2 :
        ∫ z in Gᶜ, (A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2) ∂ν.1 =
          (∫ z in Gᶜ, A * (1 + ‖z.1‖ ^ 2) ∂ν.1) + (∫ z in Gᶜ, ε * ‖z.2‖ ^ 2 ∂ν.1) :=
      integral_add (hint_fst.const_mul A).integrableOn (hint_snd.const_mul ε).integrableOn
    calc ∫ z in Gᶜ, |ζ z - f (z.1, toWeak H z.2)| ∂ν.1
        ≤ ∫ z in Gᶜ, (A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2 + M) ∂ν.1 := by
          refine setIntegral_mono_on (hint_ζ.sub hint_f).norm.integrableOn
            hint_rhs.integrableOn hG_meas.compl fun z _ ↦ ?_
          calc |ζ z - f (z.1, toWeak H z.2)|
              ≤ |ζ z| + |f (z.1, toWeak H z.2)| := abs_sub _ _
            _ ≤ (A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2) + M :=
                add_le_add (hAζ z.1 z.2) (hf_bound (z.1, toWeak H z.2))
      _ = (∫ z in Gᶜ, A * (1 + ‖z.1‖ ^ 2) ∂ν.1) +
            (∫ z in Gᶜ, ε * ‖z.2‖ ^ 2 ∂ν.1) + (∫ z in Gᶜ, M ∂ν.1) := by
          rw [hint_split1, hint_split2]
      _ ≤ 3 * δ / 32 + δ / 32 + 3 * δ / 32 :=
          by linarith only [hint_Gc_A, hint_Gc_eps, hint_Gc_M]
      _ = 7 * δ / 32 := by ring
  calc |∫ z, ζ z ∂ν.1 - ∫ z, f (z.1, toWeak H z.2) ∂ν.1|
      = |∫ z, (ζ z - f (z.1, toWeak H z.2)) ∂ν.1| := by rw [← integral_sub hint_ζ hint_f]
    _ ≤ ∫ z, |ζ z - f (z.1, toWeak H z.2)| ∂ν.1 := abs_integral_le_integral_abs
    _ = (∫ z in G, |ζ z - f (z.1, toWeak H z.2)| ∂ν.1) +
          (∫ z in Gᶜ, |ζ z - f (z.1, toWeak H z.2)| ∂ν.1) :=
        (integral_add_compl hG_meas (hint_ζ.sub hint_f).norm).symm
    _ ≤ δ / 32 + 7 * δ / 32 := add_le_add hint_diff_G hint_diff_Gc
    _ = δ / 4 := by ring

private theorem tendsto_strongWeakCoupling_of_narrow_and_moments
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {γs : ℕ → StrongWeakCoupling H} {γ : StrongWeakCoupling H}
    (hnarrow : Tendsto (fun n ↦ toStrongWeakProbabilityMeasure (γs n)) atTop
      (𝓝 (toStrongWeakProbabilityMeasure γ)))
    (hfst : Tendsto (fun n ↦ ∫ z, ‖z.1‖ ^ 2 ∂(γs n).1) atTop (𝓝 (∫ z, ‖z.1‖ ^ 2 ∂γ.1)))
    (hsnd : BddAbove (Set.range fun n ↦ ∫ z, ‖z.2‖ ^ 2 ∂(γs n).1)) :
    Tendsto γs atTop (@nhds _ (strongWeakCouplingTopology H) γ) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  rw [tendsto_strongWeakCouplingTopology_iff]
  intro ζ hζ
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨S₂, hS₂⟩ := hsnd
  let M₂ : ℝ := max (max S₂ 0) (∫ z, ‖z.2‖ ^ 2 ∂γ.1) + 1
  have hM₂_pos : 0 < M₂ := by
    have : 0 ≤ max S₂ 0 := le_max_right _ _
    linarith [le_max_left (max S₂ 0) (∫ z, ‖z.2‖ ^ 2 ∂γ.1)]
  have hM₂_n (n : ℕ) : ∫ z, ‖z.2‖ ^ 2 ∂(γs n).1 ≤ M₂ := by
    have h1 : ∫ z, ‖z.2‖ ^ 2 ∂(γs n).1 ≤ S₂ := hS₂ ⟨n, rfl⟩
    linarith [le_max_left S₂ 0, le_max_left (max S₂ 0) (∫ z, ‖z.2‖ ^ 2 ∂γ.1)]
  have hM₂_γ : ∫ z, ‖z.2‖ ^ 2 ∂γ.1 ≤ M₂ :=
    by linarith [le_max_right (max S₂ 0) (∫ z, ‖z.2‖ ^ 2 ∂γ.1)]
  let ε : ℝ := δ / (64 * M₂)
  have hε : 0 < ε := by positivity
  obtain ⟨A, hA, hAζ⟩ := hζ.2 ε hε
  let A₁ : ℝ := 3 * A + 3 * δ / 32 + 2 * ε + 3
  have hA₁ : 0 < A₁ := by positivity
  let g : H × WeakBilin (innerₗ H) → ℝ≥0 := fun z ↦ ⟨1 + ‖z.1‖ ^ 2, by positivity⟩
  have hg_cont : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hlint_eq (ν : StrongWeakCoupling H) :
      ∫⁻ z, (g z : ℝ≥0∞) ∂(toStrongWeakProbabilityMeasure ν : Measure (H × WeakBilin (innerₗ H))) =
        ENNReal.ofReal (1 + ∫ z, ‖z.1‖ ^ 2 ∂ν.1) := by
    have : IsProbabilityMeasure ν.1 := ν.2.1
    have hint1 := integrable_fst_norm_sq_of_sw ν
    have hint : Integrable (fun z : H × H ↦ (1 : ℝ) + ‖z.1‖ ^ 2) ν.1 :=
      (integrable_const (1 : ℝ)).add hint1
    rw [toStrongWeakProbabilityMeasure_def,
      lintegral_map hg_cont.measurable.coe_nnreal_ennreal measurable_toSW]
    have hsum : 1 + ∫ z, ‖z.1‖ ^ 2 ∂ν.1 = ∫ z, ((1 : ℝ) + ‖z.1‖ ^ 2) ∂ν.1 := by
      rw [integral_add (integrable_const (1 : ℝ)) hint1]; simp
    have heq : (fun a : H × H ↦ (g (a.1, toWeak H a.2) : ℝ≥0∞)) =
        fun a ↦ ENNReal.ofReal (1 + ‖a.1‖ ^ 2) := by
      ext a
      have heq_nn : (1 + ‖a.1‖ ^ 2).toNNReal = g (a.1, toWeak H a.2) := by
        ext; exact Real.coe_toNNReal _ (by positivity)
      rw [ENNReal.ofReal, heq_nn]
    rw [heq, hsum, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ by positivity)]
  have hlim_lint :
      Tendsto
        (fun n ↦ ∫⁻ z, (g z : ℝ≥0∞)
          ∂((toStrongWeakProbabilityMeasure (γs n)).toFiniteMeasure :
              Measure (H × WeakBilin (innerₗ H))))
        atTop
        (𝓝 (∫⁻ z, (g z : ℝ≥0∞)
          ∂((toStrongWeakProbabilityMeasure γ).toFiniteMeasure :
              Measure (H × WeakBilin (innerₗ H))))) := by
    simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hlint_eq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add hfst)
  have hγ_lint_ne_top :
      ∫⁻ z, (g z : ℝ≥0∞)
        ∂((toStrongWeakProbabilityMeasure γ).toFiniteMeasure :
            Measure (H × WeakBilin (innerₗ H))) ≠ ∞ := by
    simp [hlint_eq]
  obtain ⟨R₀, hR₀⟩ := TauCeti.exists_setLIntegral_le_of_tendsto_lintegral hg_cont
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hnarrow)
    hγ_lint_ne_top hlim_lint (ENNReal.ofReal_pos.2 (by positivity : 0 < δ / (32 * A₁)))
  have hγ_tail_zero :
      Tendsto
        (fun R : ℕ ↦ ∫⁻ z in {z : H × WeakBilin (innerₗ H) | (R : ℝ≥0) ≤ g z}, (g z : ℝ≥0∞)
          ∂(toStrongWeakProbabilityMeasure γ : Measure (H × WeakBilin (innerₗ H))))
        atTop (𝓝 0) := by
    refine MeasureTheory.tendsto_setLIntegral_zero (by simpa using hγ_lint_ne_top) ?_
    have hinter : (⋂ R : ℕ, {z : H × WeakBilin (innerₗ H) | (R : ℝ≥0) ≤ g z}) = ∅ := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨R, hR⟩ := exists_nat_gt (g z : ℝ)
      exact ⟨R, by exact_mod_cast hR⟩
    have ht := tendsto_measure_iInter_atTop
      (μ := (toStrongWeakProbabilityMeasure γ : Measure (H × WeakBilin (innerₗ H))))
      (fun R ↦ (isClosed_le continuous_const hg_cont).measurableSet.nullMeasurableSet)
      (fun a b hab z hz ↦ by
        change (b : ℝ≥0) ≤ g z at hz
        exact ((Nat.cast_le (α := ℝ≥0)).2 hab).trans hz)
      ⟨0, measure_ne_top _ _⟩
    rwa [hinter, measure_empty] at ht
  obtain ⟨R_nat, hR_nat⟩ := eventually_atTop.1
    (hγ_tail_zero.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < δ / (32 * A₁)))))
  let R₁_nat : ℕ := max (Nat.ceil (R₀ : ℝ)) (max R_nat 1)
  let R₁ : ℝ := (R₁_nat : ℝ)
  have hR₁_pos : 1 ≤ R₁ := by
    have : (1 : ℕ) ≤ R₁_nat := (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [R₁]; exact_mod_cast this
  have hR₀_le : (R₀ : ℝ) ≤ R₁ := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ _))
  have htail_bound (ν : StrongWeakCoupling H)
      (hν_lint :
        ∫⁻ z in {z : H × WeakBilin (innerₗ H) | (R₁ : ℝ) ≤ 1 + ‖z.1‖ ^ 2}, (g z : ℝ≥0∞)
          ∂(toStrongWeakProbabilityMeasure ν : Measure (H × WeakBilin (innerₗ H))) ≤
        ENNReal.ofReal (δ / (32 * A₁))) :
      (∫ z in {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}, (1 + ‖z.1‖ ^ 2) ∂ν.1) ≤ δ / (32 * A₁) ∧
        ν.1.real {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2} ≤ δ / (32 * A₁) := by
    have : IsProbabilityMeasure ν.1 := ν.2.1
    have hset_meas : MeasurableSet {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hset_meas_sw : MeasurableSet {z : H × WeakBilin (innerₗ H) | R₁ ≤ 1 + ‖z.1‖ ^ 2} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hlint_pull :
        ∫⁻ z in {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}, ENNReal.ofReal (1 + ‖z.1‖ ^ 2) ∂ν.1 =
          ∫⁻ z in {z : H × WeakBilin (innerₗ H) | R₁ ≤ 1 + ‖z.1‖ ^ 2}, (g z : ℝ≥0∞)
            ∂(toStrongWeakProbabilityMeasure ν : Measure (H × WeakBilin (innerₗ H))) := by
      rw [toStrongWeakProbabilityMeasure_def, ← lintegral_indicator hset_meas,
        ← lintegral_indicator hset_meas_sw,
        lintegral_map (hg_cont.measurable.coe_nnreal_ennreal.indicator hset_meas_sw)
          measurable_toSW]
      congr 1 with z
      by_cases hz : z ∈ {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}
      · rw [indicator_of_mem hz, indicator_of_mem (show (z.1, toWeak H z.2) ∈ _ from hz)]
        have heq_nn : (1 + ‖z.1‖ ^ 2).toNNReal = g (z.1, toWeak H z.2) := by
          ext; exact Real.coe_toNNReal _ (by positivity)
        rw [ENNReal.ofReal, heq_nn]
      · rw [indicator_of_notMem hz, indicator_of_notMem (show (z.1, toWeak H z.2) ∉ _ from hz)]
    have hint1 : Integrable (fun z : H × H ↦ (1 : ℝ) + ‖z.1‖ ^ 2) ν.1 :=
      (integrable_const (1 : ℝ)).add (integrable_fst_norm_sq_of_sw ν)
    have h1 :
        ∫ z in {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}, (1 + ‖z.1‖ ^ 2) ∂ν.1 ≤ δ / (32 * A₁) := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ by positivity)
        hint1.restrict.aestronglyMeasurable, hlint_pull]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hν_lint
    have h2 : ν.1.real {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2} ≤ δ / (32 * A₁) := by
      calc ν.1.real {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}
          = ∫ _ in {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}, (1 : ℝ) ∂ν.1 := by simp [Measure.real]
        _ ≤ ∫ z in {z : H × H | R₁ ≤ 1 + ‖z.1‖ ^ 2}, (1 + ‖z.1‖ ^ 2) ∂ν.1 :=
            setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn hint1.integrableOn
              hset_meas fun z _ ↦ by linarith [sq_nonneg ‖z.1‖]
        _ ≤ δ / (32 * A₁) := h1
    exact ⟨h1, h2⟩
  have hγ_tail := htail_bound γ (le_trans (lintegral_mono_set fun z hz ↦ by
    change (R₁_nat : ℝ) ≤ 1 + ‖z.1‖ ^ 2 at hz; exact_mod_cast hz)
    (hR_nat R₁_nat ((le_max_left _ 1).trans (le_max_right _ _))).le)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hR₀
  have hγs_tail (n : ℕ) (hn : N₁ ≤ n) := htail_bound (γs n) (le_trans
    (lintegral_mono_set fun z hz ↦ hR₀_le.trans (by change R₁ ≤ 1 + ‖z.1‖ ^ 2 at hz; exact hz))
    (hN₁ n hn))
  let R₂₀ : ℝ := Real.sqrt (64 * (A * R₁ + δ / 32 + 1) * M₂ / δ) + 1
  let M : ℝ := A * R₁ + ε * R₂₀ ^ 2 + δ / 32
  have hM_pos : 0 < M := by positivity
  let R₂ : ℝ := R₂₀
  have hR₂₀_le : R₂₀ ≤ R₂ := le_rfl
  let η : ℝ := δ / (32 * (A * R₁ + M + 1))
  have hη : 0 < η := by positivity
  let π₁ (ν : StrongWeakCoupling H) : ProbabilityMeasure H :=
    (toStrongWeakProbabilityMeasure ν).map Prod.fst
  have hπ₁_lim : Tendsto (fun n ↦ π₁ (γs n)) atTop (𝓝 (π₁ γ)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hnarrow continuous_fst
  let π₁_all : ℕ → ProbabilityMeasure H
    | 0 => π₁ γ
    | n + 1 => π₁ (γs n)
  have hπ₁_all_lim : Tendsto π₁_all atTop (𝓝 (π₁ γ)) :=
    (tendsto_add_atTop_iff_nat 1).1 hπ₁_lim
  have htight := TauCeti.isTightMeasureSet_range_of_tendsto hπ₁_all_lim
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K₁, hK₁_comp, hK₁_meas⟩ := htight (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  have hK₁_compl (ν : StrongWeakCoupling H)
      (hmem : (π₁ ν : Measure H) ∈ Set.range fun k ↦ (π₁_all k : Measure H)) :
      ν.1.real (K₁ᶜ ×ˢ univ) ≤ η := by
    have : IsProbabilityMeasure ν.1 := ν.2.1
    have heq : ν.1 (K₁ᶜ ×ˢ univ) = (π₁ ν : Measure H) K₁ᶜ := by
      simp only [π₁, ProbabilityMeasure.toMeasure_map, toStrongWeakProbabilityMeasure_def]
      rw [Measure.map_apply continuous_fst.measurable hK₁_comp.measurableSet.compl,
        Measure.map_apply measurable_toSW (continuous_fst.measurable hK₁_comp.measurableSet.compl)]
      congr 1; ext z; simp
    rw [Measure.real, heq]
    exact ENNReal.toReal_le_of_le_ofReal hη.le (hK₁_meas _ hmem)
  let B₂ : Set (WeakBilin (innerₗ H)) := {y | ‖(toWeak H).symm y‖ ≤ R₂}
  let K : Set (H × WeakBilin (innerₗ H)) := K₁ ×ˢ B₂
  have hK_comp : IsCompact K := hK₁_comp.prod (isCompact_weak_closedBall R₂)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  obtain ⟨dH, hdH⟩ := TopologicalSpace.exists_dense_seq H
  let ψK : ℕ ⊕ ℕ → K → ℝ
    | Sum.inl j, z => dist z.1.1 (dH j)
    | Sum.inr j, z => innerₗ H z.1.2 (dH j)
  have hψK_cont : ∀ q, Continuous (ψK q) := by
    rintro (j | j)
    · exact ((continuous_subtype_val.comp continuous_id).fst.dist continuous_const)
    · exact (WeakBilin.eval_continuous (innerₗ H) (dH j)).comp continuous_snd |>.comp
        continuous_subtype_val
  have hψK_sep : Pairwise fun z₁ z₂ : K ↦ ∃ q, ψK q z₁ ≠ ψK q z₂ := by
    intro z₁ z₂ hne
    by_contra hall; push Not at hall
    apply hne; apply Subtype.ext; apply Prod.ext
    · have heq : (fun w ↦ dist z₁.1.1 w) ∘ dH = (fun w ↦ dist z₂.1.1 w) ∘ dH := by
        ext j; exact hall (Sum.inl j)
      have h0 := congr_fun (hdH.equalizer (by fun_prop) (by fun_prop) heq) z₁.1.1
      rw [dist_self] at h0; exact (dist_eq_zero.1 h0.symm).symm
    · apply (toWeak H).symm.injective; apply ext_inner_right ℝ; intro w
      have heq : (fun v ↦ ⟪(toWeak H).symm z₁.1.2, v⟫) ∘ dH =
          (fun v ↦ ⟪(toWeak H).symm z₂.1.2, v⟫) ∘ dH := by
        ext j
        have hj := hall (Sum.inr j)
        dsimp [ψK] at hj
        change ⟪(toWeak H).symm z₁.1.2, dH j⟫ = ⟪(toWeak H).symm z₂.1.2, dH j⟫
        rwa [toWeak_symm_apply, toWeak_symm_apply]
      exact congr_fun (hdH.equalizer (by fun_prop) (by fun_prop) heq) w
  have : MetrizableSpace K :=
    Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating _ hψK_cont hψK_sep
  let ζK : C(K, ℝ) := ⟨fun z ↦ ζ (z.1.1, (toWeak H).symm z.1.2),
    SeqContinuous.continuous fun _ _ h ↦ hζ.1 (continuous_subtype_val.tendsto _ |>.comp h)⟩
  let incl : C(K, H × WeakBilin (innerₗ H)) := ⟨Subtype.val, continuous_subtype_val⟩
  let 𝒜 : Subalgebra ℝ C(K, ℝ) :=
    { carrier := Set.range fun f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ ↦
        (f.compContinuous incl).toContinuousMap
      mul_mem' := by rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ * f₂, rfl⟩
      one_mem' := ⟨1, rfl⟩
      add_mem' := by rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ + f₂, rfl⟩
      zero_mem' := ⟨0, rfl⟩
      algebraMap_mem' := fun c ↦ ⟨BoundedContinuousFunction.const _ c, rfl⟩ }
  have hsep : 𝒜.SeparatesPoints := by
    intro z₁ z₂ hne
    have hval : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
    by_cases hx : z₁.1.1 ≠ z₂.1.1
    · let f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ :=
        ⟨⟨fun z ↦ min ‖z.1 - z₁.1.1‖ 1, by fun_prop⟩, 1, fun a b ↦ by
          rw [Real.dist_eq, abs_le]
          have ha0 : 0 ≤ min ‖a.1 - z₁.1.1‖ 1 := le_min (norm_nonneg _) zero_le_one
          have hb0 : 0 ≤ min ‖b.1 - z₁.1.1‖ 1 := le_min (norm_nonneg _) zero_le_one
          constructor <;> linarith [min_le_right ‖a.1 - z₁.1.1‖ 1, min_le_right ‖b.1 - z₁.1.1‖ 1]⟩
      refine ⟨_, ⟨(f.compContinuous incl).toContinuousMap, ⟨f, rfl⟩, rfl⟩, fun h ↦ ?_⟩
      change min ‖z₁.1.1 - z₁.1.1‖ 1 = min ‖z₂.1.1 - z₁.1.1‖ 1 at h
      simp only [sub_self, norm_zero, min_eq_left zero_le_one] at h
      have hpos : 0 < min ‖z₂.1.1 - z₁.1.1‖ 1 :=
        lt_min (norm_pos_iff.2 (sub_ne_zero.2 hx.symm)) zero_lt_one
      linarith
    · push Not at hx
      have hy : z₁.1.2 ≠ z₂.1.2 := fun h ↦ hval (Prod.ext hx h)
      have hlin : innerₗ H ((toWeak H).symm z₁.1.2) ≠ innerₗ H ((toWeak H).symm z₂.1.2) :=
        fun h ↦ hy ((toWeak H).symm.injective (innerₗ_injective h))
      obtain ⟨v, hv⟩ : ∃ v : H,
          innerₗ H ((toWeak H).symm z₁.1.2) v ≠ innerₗ H ((toWeak H).symm z₂.1.2) v := by
        by_contra hall; push Not at hall; exact hlin (LinearMap.ext hall)
      let f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ :=
        ⟨⟨fun z ↦ max (-1) (min 1 (innerₗ H (z.2 - z₁.1.2) v)),
          continuous_const.max (continuous_const.min
            ((WeakBilin.eval_continuous (innerₗ H) v).comp
              (continuous_snd.sub continuous_const)))⟩,
          2, fun a b ↦ by
            rw [Real.dist_eq, abs_le]
            have ha1 := le_max_left (-1 : ℝ) (min 1 (innerₗ H (a.2 - z₁.1.2) v))
            have ha2 : max (-1 : ℝ) (min 1 (innerₗ H (a.2 - z₁.1.2) v)) ≤ 1 :=
              max_le (by norm_num) (min_le_left _ _)
            have hb1 := le_max_left (-1 : ℝ) (min 1 (innerₗ H (b.2 - z₁.1.2) v))
            have hb2 : max (-1 : ℝ) (min 1 (innerₗ H (b.2 - z₁.1.2) v)) ≤ 1 :=
              max_le (by norm_num) (min_le_left _ _)
            constructor <;> linarith⟩
      refine ⟨_, ⟨(f.compContinuous incl).toContinuousMap, ⟨f, rfl⟩, rfl⟩, fun h ↦ ?_⟩
      change max (-1) (min 1 (innerₗ H (z₁.1.2 - z₁.1.2) v)) =
        max (-1) (min 1 (innerₗ H (z₂.1.2 - z₁.1.2) v)) at h
      have hzero : innerₗ H (z₁.1.2 - z₁.1.2) v = 0 := by
        have h0 : innerₗ H ((toWeak H).symm (0 : WeakBilin (innerₗ H))) v = 0 := by
          rw [map_zero]; exact inner_zero_left v
        rw [toWeak_symm_apply] at h0
        simpa only [sub_self] using h0
      rw [hzero, min_eq_right zero_le_one,
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at h
      have hsub_eq : innerₗ H (z₂.1.2 - z₁.1.2) v =
          innerₗ H ((toWeak H).symm z₂.1.2) v - innerₗ H ((toWeak H).symm z₁.1.2) v := by
        have h1 : innerₗ H ((toWeak H).symm (z₂.1.2 - z₁.1.2)) v =
            innerₗ H ((toWeak H).symm z₂.1.2) v - innerₗ H ((toWeak H).symm z₁.1.2) v := by
          rw [map_sub, map_sub]; rfl
        rwa [toWeak_symm_apply] at h1
      have hdiff : innerₗ H (z₂.1.2 - z₁.1.2) v ≠ 0 := by
        rw [hsub_eq]; exact sub_ne_zero.2 hv.symm
      rcases lt_trichotomy (innerₗ H (z₂.1.2 - z₁.1.2) v) 0 with hlt | heq | hgt
      · have hle : max (-1) (min 1 (innerₗ H (z₂.1.2 - z₁.1.2) v)) < 0 :=
          max_lt (by norm_num) ((min_le_right _ _).trans_lt hlt)
        linarith
      · exact hdiff heq
      · have hge : 0 < max (-1) (min 1 (innerₗ H (z₂.1.2 - z₁.1.2) v)) :=
          lt_max_of_lt_right (lt_min zero_lt_one hgt)
        linarith
  have hmem_cl : ζK ∈ 𝒜.topologicalClosure :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints 𝒜 hsep ζK
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem_cl
  obtain ⟨_, ⟨f₀, rfl⟩, hf₀_dist⟩ := hmem_cl (δ / 32) (by positivity)
  rw [dist_comm] at hf₀_dist
  let f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ :=
    ⟨⟨fun z ↦ max (-M) (min M (f₀ z)),
      continuous_const.max (continuous_const.min f₀.continuous)⟩,
      2 * M, fun a b ↦ by
        rw [Real.dist_eq, abs_le]
        have ha1 := le_max_left (-M) (min M (f₀ a))
        have ha2 : max (-M) (min M (f₀ a)) ≤ M := max_le (by linarith) (min_le_left _ _)
        have hb1 := le_max_left (-M) (min M (f₀ b))
        have hb2 : max (-M) (min M (f₀ b)) ≤ M := max_le (by linarith) (min_le_left _ _)
        constructor <;> linarith⟩
  have hf_bound (z : H × WeakBilin (innerₗ H)) : |f z| ≤ M := by
    rw [abs_le]
    change -M ≤ max (-M) (min M (f₀ z)) ∧ max (-M) (min M (f₀ z)) ≤ M
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hf_K (z : H × H) (hz1 : z.1 ∈ K₁) (hz2 : 1 + ‖z.1‖ ^ 2 < R₁) (hz3 : ‖z.2‖ ≤ R₂₀) :
      |ζ z - f (z.1, toWeak H z.2)| ≤ δ / 32 := by
    let zk : K := ⟨(z.1, toWeak H z.2), ⟨hz1, by
      change ‖(toWeak H).symm (toWeak H z.2)‖ ≤ R₂
      rw [LinearEquiv.symm_apply_apply]
      exact hz3.trans hR₂₀_le⟩⟩
    have hdist_zk : dist ((f₀.compContinuous incl).toContinuousMap zk) (ζK zk) < δ / 32 :=
      (ContinuousMap.dist_apply_le_dist zk).trans_lt hf₀_dist
    rw [Real.dist_eq] at hdist_zk
    have hζ_le : |ζ z| ≤ M := by
      calc |ζ z| ≤ A * (1 + ‖z.1‖ ^ 2) + ε * ‖z.2‖ ^ 2 := hAζ z.1 z.2
        _ ≤ A * R₁ + ε * R₂₀ ^ 2 := by gcongr
        _ ≤ M := by dsimp [M]; linarith
    have hζ_bounds := abs_le.1 hζ_le
    have hf_val : f (z.1, toWeak H z.2) = max (-M) (min M (f₀ (z.1, toWeak H z.2))) := rfl
    rw [hf_val, abs_le]
    have hd := abs_le.1 hdist_zk.le
    have hζK_val : ζK zk = ζ z := by dsimp [ζK, zk]; rw [LinearEquiv.symm_apply_apply]
    have hf₀K_val : (f₀.compContinuous incl).toContinuousMap zk = f₀ (z.1, toWeak H z.2) := rfl
    rw [hζK_val, hf₀K_val] at hd
    constructor
    · have : max (-M) (min M (f₀ (z.1, toWeak H z.2))) ≤ ζ z + δ / 32 :=
        max_le (by linarith) ((min_le_right _ _).trans (by linarith))
      linarith
    · have : min M (f₀ (z.1, toWeak H z.2)) ≥ ζ z - δ / 32 := le_min (by linarith) (by linarith)
      linarith [le_max_right (-M) (min M (f₀ (z.1, toWeak H z.2)))]
  have hεM : ε * M₂ = δ / 64 := by dsimp [ε]; field_simp [hM₂_pos.ne']
  have hA_le_A₁ : A ≤ A₁ := by dsimp [A₁]; linarith only [hA, hδ, hε]
  have hR₂₀_pos : 0 < R₂₀ := by positivity
  have hR₂₀_sq : 64 * (A * R₁ + δ / 32 + 1) * M₂ / δ ≤ R₂₀ ^ 2 := by
    dsimp [R₂₀]; exact sq_add_one_ge (by positivity)
  have hR₂₀_le_sq : R₂₀ ^ 2 ≤ 2 * (64 * (A * R₁ + δ / 32 + 1) * M₂ / δ) + 2 := by
    dsimp [R₂₀]; exact sq_add_one_le (by positivity)
  have hM_le : M ≤ A₁ * R₁ :=
    sw_M_le_mul hδ hε.le hεM hR₁_pos hR₂₀_le_sq rfl rfl
  have hM_eq : M = A * R₁ + ε * R₂₀ ^ 2 + δ / 32 := rfl
  have hη_eq : η = δ / (32 * (A * R₁ + M + 1)) := rfl
  have hnarrow_f :
      Tendsto (fun n ↦ ∫ z, f (z.1, toWeak H z.2) ∂(γs n).1) atTop
        (𝓝 (∫ z, f (z.1, toWeak H z.2) ∂γ.1)) := by
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hnarrow) f
    simpa only [integral_toStrongWeakProbabilityMeasure _ f.continuous.stronglyMeasurable]
      using hlim
  rw [Metric.tendsto_nhds] at hnarrow_f
  filter_upwards [eventually_ge_atTop N₁, hnarrow_f (δ / 4) (by positivity)] with n hn hfn
  rw [Real.dist_eq] at hfn ⊢
  have herr_n := sw_herr_bound hζ hδ hM₂_pos hε hεM hA hAζ hA₁ hA_le_A₁ hR₁_pos hR₂₀_pos
    hR₂₀_sq hM_pos hM_eq hM_le hη_eq hK₁_comp hf_bound hf_K (γs n) (hγs_tail n hn)
    (hK₁_compl (γs n) ⟨n + 1, rfl⟩) (hM₂_n n)
  have herr_γ := sw_herr_bound hζ hδ hM₂_pos hε hεM hA hAζ hA₁ hA_le_A₁ hR₁_pos hR₂₀_pos
    hR₂₀_sq hM_pos hM_eq hM_le hη_eq hK₁_comp hf_bound hf_K γ hγ_tail
    (hK₁_compl γ ⟨0, rfl⟩) hM₂_γ
  rw [abs_sub_comm (∫ z, ζ z ∂γ.1) _] at herr_γ
  linarith [abs_sub_le (∫ z, ζ z ∂(γs n).1) (∫ z, f (z.1, toWeak H z.2) ∂(γs n).1)
      (∫ z, ζ z ∂γ.1),
    abs_sub_le (∫ z, f (z.1, toWeak H z.2) ∂(γs n).1)
      (∫ z, f (z.1, toWeak H z.2) ∂γ.1) (∫ z, ζ z ∂γ.1)]

/-- **Proposition 2.3**: Convergence of a sequence `γ_n → γ` in `𝒫₂^{sw}(H_s × H_w)` is
equivalent to narrow convergence in `ProbabilityMeasure (H × WeakBilin (innerₗ H))`, convergence
of the first marginal second moments `∫ ‖x‖² dγ_n → ∫ ‖x‖² dγ`, and uniform boundedness of the
second marginal second moments `sup_n ∫ ‖y‖² dγ_n < ∞`. -/
theorem tendsto_strongWeakCoupling_iff
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {γs : ℕ → StrongWeakCoupling H} {γ : StrongWeakCoupling H} :
    Tendsto γs atTop (@nhds _ (strongWeakCouplingTopology H) γ) ↔
      Tendsto (fun n ↦ toStrongWeakProbabilityMeasure (γs n)) atTop
        (𝓝 (toStrongWeakProbabilityMeasure γ)) ∧
      Tendsto (fun n ↦ ∫ z, ‖z.1‖ ^ 2 ∂(γs n).1) atTop (𝓝 (∫ z, ‖z.1‖ ^ 2 ∂γ.1)) ∧
      BddAbove (Set.range fun n ↦ ∫ z, ‖z.2‖ ^ 2 ∂(γs n).1) := by
  constructor
  · intro hγ
    refine ⟨?_, ?_, bddAbove_snd_norm_sq_of_tendsto_strongWeakCoupling hγ⟩
    · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have hlim := (tendsto_strongWeakCouplingTopology_iff.1 hγ)
        (fun z : H × H ↦ f (z.1, toWeak H z.2))
        (isStrongWeakSubquadraticTest_of_boundedContinuous f)
      simpa only [integral_toStrongWeakProbabilityMeasure _ f.continuous.stronglyMeasurable]
        using hlim
    · exact (tendsto_strongWeakCouplingTopology_iff.1 hγ)
        (fun z : H × H ↦ ‖z.1‖ ^ 2) isStrongWeakSubquadraticTest_fst_norm_sq
  · rintro ⟨hnarrow, hfst, hsnd⟩
    exact tendsto_strongWeakCoupling_of_narrow_and_moments hnarrow hfst hsnd

end StrongWeakConvergence

end Papers.arxiv_2411_06838
