module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Luis Acosta Babb, "Exploring Convexity
   in Normed Spaces", arXiv:2405.13463, https://arxiv.org/abs/2405.13463. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2405_13463.Convexity
public import Papers.arxiv_2405_13463.DualityAndRiesz
public import Papers.arxiv_2405_13463.HahnBanach
public import Papers.arxiv_2405_13463.LpConvexity
public import Papers.arxiv_2405_13463.WeakConvergence

import PaperLib.Analysis.Normed.BestApproximation
import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.RCLike.Extend
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Reflexivity, Weak* Compactness, Milmann–Pettis, and Best Approximation

This module formalizes Definition 24 through Corollary 30 from Section 2 of Ryan L. Acosta Babb,
*Exploring Convexity in Normed Spaces* (`arXiv:2405.13463v1`), together with constructive
counterexamples documenting two edge-case oversights in the preprint.

## Main declarations

* **Reflexivity (Def. 24, L518–541)**: `IsReflexive`, `isReflexive_iff`,
  `isReflexive_of_finiteDimensional`, `isReflexive_of_innerProductSpace`, `isReflexive_lp`,
  `isReflexive_measureTheoryLp`, `not_isReflexive_lp_one`, `not_isReflexive_lp_top`,
  `not_isReflexive_measureTheoryLp_one_volume`, `not_isReflexive_measureTheoryLp_top_volume`.
* **Weak* convergence, Banach–Alaoglu & Ex. 28 (Def. 25, Eq. (6)–(7), Thm. 26–27, L551–590)**:
  `tendsto_weakStar_iff_forall_eval`, `tendsto_weak_strongDual_iff_weakStar_of_isReflexive`,
  `banach_alaoglu_closedBall`, `isReflexive_iff_weak_eq_weakStar`,
  `isCompact_toWeakSpace_strongDual_closedBall_of_isReflexive`,
  `metrizable_and_weakSeqCompact_of_isReflexive_of_separable`,
  `not_metrizable_weakSpace_closedBall_lp_one` (`ℓ¹` errata counterexample),
  `lp_rn_weakly_compact_and_seq_compact`.
* **Milmann–Pettis & Best Approximation (Thm. 29, Cor. 30, L600–679)**:
  `milmann_pettis_ringrose_real`, `milmann_pettis_ringrose`,
  `not_weakStarClosed_image_closedBall_lp_one` (`ℓ¹` errata counterexample),
  `existsUnique_bestApproximation_of_isReflexive_of_strictConvex`,
  `existsUnique_bestApproximation_of_isReflexive_of_strictConvex_of_notMem`,
  `existsUnique_bestApproximation_measureTheoryLp`, `existsUnique_bestApproximation_lp`.
-/

@[expose] public section

namespace Papers.arxiv_2405_13463

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace lp Real

section Reflexivity

/-- **Definition 24 (Reflexivity).** A normed space `X` over `𝕜` (`ℝ` or `ℂ`) is *reflexive* if the
canonical isometric evaluation embedding `NormedSpace.inclusionInDoubleDual 𝕜 X : X → X**` is
surjective. -/
def IsReflexive (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)

/-- Unfolding characterization of `IsReflexive`. -/
@[simp]
theorem isReflexive_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsReflexive 𝕜 X ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
  Iff.rfl

private theorem isClosed_isometry_image_of_isClosed {E F : Type*} [PseudoMetricSpace E]
    [CompleteSpace E] [MetricSpace F] {f : E → F} (hf : Isometry f) {s : Set E}
    (hs : IsClosed s) : IsClosed (f '' s) := by
  rw [← closure_subset_iff_isClosed]; intro y hy
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hy
  choose x hxs hxu using hu
  have hfx : Tendsto (fun n ↦ f (x n)) atTop (𝓝 y) := by simpa [hxu] using hlim
  have hcauchy : CauchySeq x := by
    have hf_c := hfx.cauchySeq; rw [Metric.cauchySeq_iff] at *
    intro ε hε; obtain ⟨N, hN⟩ := hf_c ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa [hf.dist_eq] using hN m hm n hn⟩
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨x₀, hs.mem_of_tendsto hx₀ (Eventually.of_forall hxs),
    tendsto_nhds_unique ((hf.continuous.tendsto x₀).comp hx₀) hfx⟩

/-- Every finite-dimensional normed space over `𝕜` (`ℝ` or `ℂ`) is reflexive. -/
theorem isReflexive_of_finiteDimensional (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] : IsReflexive 𝕜 X :=
  TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- For `1 < p < ∞`, the sequence space `ℓ^p(ι, 𝕜)` is reflexive. -/
theorem isReflexive_lp {ι 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) : IsReflexive 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
  lp.surjective_inclusionInDoubleDual hp hp_top

/-- For `1 < p < ∞`, the Bochner–Lebesgue space `L^p(μ)` over `𝕜` (`ℝ` or `ℂ`) is reflexive. -/
theorem isReflexive_measureTheoryLp {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) : IsReflexive 𝕜 (Lp 𝕜 p μ) :=
  MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top

/-- For any infinite index type `ι`, `ℓ¹(ι, 𝕜)` is not reflexive. -/
theorem not_isReflexive_lp_one {ι 𝕜 : Type*} [RCLike 𝕜] [Infinite ι] :
    ¬ IsReflexive 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) := lp.not_surjective_inclusionInDoubleDual_one

/-- For any infinite index type `ι`, `ℓ^∞(ι, 𝕜)` is not reflexive (via `ℓ^∞ ≃ₗᵢ (ℓ¹)*`). -/
theorem not_isReflexive_lp_top {ι 𝕜 : Type*} [RCLike 𝕜] [Infinite ι] :
    ¬ IsReflexive 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) := by
  intro htop
  let e := (lp.dualEquiv 𝕜 ι ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv
  exact not_isReflexive_lp_one (TauCeti.surjective_inclusionInDoubleDual_strongDual_iff.1
    (e.surjective_inclusionInDoubleDual_iff.1 htop))

private noncomputable def unitIntervalIndicatorL1 (n : ℕ) : Lp ℝ 1 (volume : Measure ℝ) :=
  indicatorConstLp 1 (measurableSet_Ico (a := (n : ℝ)) (b := (n + 1 : ℝ))) (by simp) (1 : ℝ)

private theorem norm_unitIntervalIndicatorL1 (n : ℕ) : ‖unitIntervalIndicatorL1 n‖ = 1 := by
  rw [unitIntervalIndicatorL1, norm_indicatorConstLp (by norm_num) ENNReal.one_ne_top]
  simp [Measure.real, Real.volume_Ico]

private theorem unitIntervalIndicatorL1_ae_zero_of_ne {n m : ℕ} (hnm : n ≠ m) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Set.Ico (n : ℝ) (n + 1 : ℝ) → unitIntervalIndicatorL1 m t = 0 := by
  filter_upwards [indicatorConstLp_coeFn_notMem (μ := (volume : Measure ℝ)) (p := 1)
    (hs := measurableSet_Ico (a := (m : ℝ)) (b := (m + 1 : ℝ))) (hμs := by simp)
    (c := (1 : ℝ))] with t ht htn
  refine ht fun htm ↦ hnm ?_
  have : n < m + 1 := Nat.cast_lt.1 (by exact_mod_cast lt_of_le_of_lt htn.1 htm.2)
  have : m < n + 1 := Nat.cast_lt.1 (by exact_mod_cast lt_of_le_of_lt htm.1 htn.2); omega

private theorem norm_add_l1_of_ae_disjoint {A : Set ℝ} {f g : Lp ℝ 1 (volume : Measure ℝ)}
    (hf : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ A → f t = 0)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ A → g t = 0) : ‖f + g‖ = ‖f‖ + ‖g‖ := by
  rw [L1.norm_eq_integral_norm (f + g), L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g,
    ← integral_add (L1.integrable_coeFn f).norm (L1.integrable_coeFn g).norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g, hf, hg] with t hadd hft hgt
  rw [hadd, Pi.add_apply]; by_cases ht : t ∈ A <;> simp [hgt, hft, ht]

private theorem norm_finset_sum_unitIntervalIndicatorL1
    (x : lp (fun _ : ℕ ↦ ℝ) 1) (s : Finset ℕ) :
    ‖∑ n ∈ s, (x : ℕ → ℝ) n • unitIntervalIndicatorL1 n‖ = ∑ n ∈ s, |(x : ℕ → ℝ) n| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      norm_add_l1_of_ae_disjoint (A := Set.Ico (a : ℝ) (a + 1 : ℝ))]
    · rw [norm_smul, Real.norm_eq_abs, norm_unitIntervalIndicatorL1, mul_one, ih]
    · filter_upwards [Lp.coeFn_smul ((x : ℕ → ℝ) a) (unitIntervalIndicatorL1 a),
        indicatorConstLp_coeFn_notMem (μ := (volume : Measure ℝ)) (p := 1)
          (hs := measurableSet_Ico (a := (a : ℝ)) (b := (a + 1 : ℝ))) (hμs := by simp)
          (c := (1 : ℝ))] with t hsmul hnot htA
      rw [hsmul, Pi.smul_apply, unitIntervalIndicatorL1, hnot htA, smul_zero]
    · have hsum_ae :
          (⇑(∑ n ∈ s, (x : ℕ → ℝ) n • unitIntervalIndicatorL1 n) : ℝ → ℝ) =ᵐ[volume]
            ∑ n ∈ s, (⇑((x : ℕ → ℝ) n • unitIntervalIndicatorL1 n) : ℝ → ℝ) := by
        clear ha ih; induction s using Finset.induction_on with
        | empty => simpa using Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)
        | insert b s' hb ih' =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb]
          exact (Lp.coeFn_add _ _).trans (EventuallyEq.add EventuallyEq.rfl ih')
      have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n : s,
          t ∈ Set.Ico (a : ℝ) (a + 1 : ℝ) →
            ((x : ℕ → ℝ) n.1 • unitIntervalIndicatorL1 n.1) t = 0 := by
        refine ae_all_iff.2 fun n ↦ ?_
        filter_upwards [Lp.coeFn_smul ((x : ℕ → ℝ) n.1) (unitIntervalIndicatorL1 n.1),
          unitIntervalIndicatorL1_ae_zero_of_ne (n := a) (m := n.1)
            (fun h ↦ ha (h ▸ n.2))] with t hsmul hzero htA
        rw [hsmul, Pi.smul_apply, hzero htA, smul_zero]
      filter_upwards [hsum_ae, hall] with t hst hnt htA
      rw [hst, Finset.sum_apply]; exact Finset.sum_eq_zero fun n hn ↦ hnt ⟨n, hn⟩ htA

private theorem summable_unitIntervalIndicatorL1 (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ (x : ℕ → ℝ) n • unitIntervalIndicatorL1 n) := by
  refine Summable.of_norm ?_
  have hmem := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at hmem
  simpa [norm_smul, norm_unitIntervalIndicatorL1] using hmem

private noncomputable def lpOneToLpOneReal :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure ℝ) where
  toFun x := ∑' n : ℕ, (x : ℕ → ℝ) n • unitIntervalIndicatorL1 n
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact (summable_unitIntervalIndicatorL1 x).tsum_add (summable_unitIntervalIndicatorL1 y)
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul]
    exact (summable_unitIntervalIndicatorL1 x).tsum_const_smul c
  norm_map' x := by
    have h1 := (summable_unitIntervalIndicatorL1 x).hasSum.norm
    have hmem := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at hmem
    have h2 : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, |(x : ℕ → ℝ) n|) atTop (𝓝 ‖x‖) := by
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
      simpa [HasSum, Real.norm_eq_abs] using hmem.hasSum
    simp_rw [norm_finset_sum_unitIntervalIndicatorL1] at h1; exact tendsto_nhds_unique h1 h2

/-- `L¹(ℝ)` is not reflexive: it contains an isometric copy of `ℓ¹(ℕ, ℝ)` as a closed subspace
(`x ↦ ∑' n, x n • 1_{[n, n+1)}`), and closed subspaces of reflexive spaces are reflexive. -/
theorem not_isReflexive_measureTheoryLp_one_volume :
    ¬ IsReflexive ℝ (Lp ℝ 1 (volume : Measure ℝ)) := by
  intro hL1
  let Y : Submodule ℝ (Lp ℝ 1 (volume : Measure ℝ)) := lpOneToLpOneReal.toLinearMap.range
  have hY_closed : IsClosed (Y : Set (Lp ℝ 1 (volume : Measure ℝ))) := by
    rw [show (Y : Set (Lp ℝ 1 (volume : Measure ℝ))) = lpOneToLpOneReal '' Set.univ by
      ext y; simp [Y]]
    exact isClosed_isometry_image_of_isClosed lpOneToLpOneReal.isometry isClosed_univ
  exact not_isReflexive_lp_one
    (lpOneToLpOneReal.equivRange.toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff.2
      (Submodule.surjective_inclusionInDoubleDual Y hY_closed hL1))

/-- `L^∞(ℝ)` is not reflexive, since `L^∞(ℝ) ≃ₗᵢ (L¹(ℝ))*` via the Riesz–Radon–Nikodym
isomorphism on the σ-finite Lebesgue measure space `(ℝ, volume)`. -/
theorem not_isReflexive_measureTheoryLp_top_volume :
    ¬ IsReflexive ℝ (Lp ℝ ∞ (volume : Measure ℝ)) := fun hLtop ↦
  not_isReflexive_measureTheoryLp_one_volume
    (TauCeti.surjective_inclusionInDoubleDual_strongDual_iff.1
      ((MeasureTheory.Lp.dualOneEquivSigmaFinite ℝ volume).toContinuousLinearEquiv
        |>.surjective_inclusionInDoubleDual_iff.1 hLtop))

end Reflexivity

section WeakStarAndBanachAlaoglu

/-- **Definition 25 and Equation (7) (Weak* convergence).** A sequence `f_n` in `WeakDual 𝕜 X`
converges weak* to `f₀` if and only if `f_n(x) → f₀(x)` in `𝕜` for every `x : X`. -/
theorem tendsto_weakStar_iff_forall_eval {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (f : ℕ → WeakDual 𝕜 X) (f₀ : WeakDual 𝕜 X) :
    Tendsto f atTop (𝓝 f₀) ↔ ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)) :=
  tendsto_iff_forall_eval_tendsto_topDualPairing

/-- When `X` is reflexive, sequential weak convergence in `X*` (Equation (6)) coincides with
sequential weak* convergence (Equation (7)). -/
theorem tendsto_weak_strongDual_iff_weakStar_of_isReflexive {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : IsReflexive 𝕜 X)
    (f : ℕ → StrongDual 𝕜 X) (f₀ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 X) (f n)) atTop
        (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) f₀)) ↔
      Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual f₀)) := by
  rw [tendsto_weak_iff_forall_dual, tendsto_weakStar_iff_forall_eval]
  exact ⟨fun h x ↦ h (NormedSpace.inclusionInDoubleDual 𝕜 X x),
    fun h Φ ↦ by obtain ⟨x, rfl⟩ := hX Φ; exact h x⟩

/-- **Theorem 26 (Banach–Alaoglu Theorem).** The closed unit ball in `X*` is weak*-compact. -/
theorem banach_alaoglu_closedBall (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
  WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1

/-- **Theorem 27 (first equivalence).** A normed space `X` is reflexive if and only if the weak
topology and the weak* topology on `X*` coincide. -/
theorem isReflexive_iff_weak_eq_weakStar (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsReflexive 𝕜 X ↔
      TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance =
        TopologicalSpace.induced
          (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X) inferInstance := by
  let ev : X →ₗ[𝕜] (StrongDual 𝕜 X →ₗ[𝕜] 𝕜) :=
    { toFun x := (NormedSpace.inclusionInDoubleDual 𝕜 X x).toLinearMap
      map_add' x y := by ext f; simp
      map_smul' c x := by ext f; simp }
  have hWeakStar_eq : TopologicalSpace.induced
      (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X) inferInstance =
        ⨅ x : X, TopologicalSpace.induced (ev x) inferInstance := by
    rw [instTopologicalSpaceWeakDual]
    change TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X)
      (TopologicalSpace.induced (fun (g : WeakDual 𝕜 X) (x : X) ↦ topDualPairing 𝕜 X g x)
        inferInstance) = _
    rw [Pi.topologicalSpace, induced_iInf, induced_iInf]
    exact iInf_congr fun x ↦ by rw [induced_compose, induced_compose]; rfl
  have hWeak_eq : TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance =
      ⨅ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
        TopologicalSpace.induced (fun f : StrongDual 𝕜 X ↦ Φ f) inferInstance := by
    rw [instTopologicalSpaceWeakSpace]
    change TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X))
      (TopologicalSpace.induced (fun (y : WeakSpace 𝕜 (StrongDual 𝕜 X))
        (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) ↦ (topDualPairing 𝕜 (StrongDual 𝕜 X)).flip y Φ)
        inferInstance) = _
    rw [Pi.topologicalSpace, induced_iInf, induced_iInf]
    exact iInf_congr fun Φ ↦ by rw [induced_compose, induced_compose]; rfl
  rw [hWeak_eq, hWeakStar_eq]; constructor
  · intro hX
    refine le_antisymm (le_iInf fun x ↦ iInf_le _ (NormedSpace.inclusionInDoubleDual 𝕜 X x))
      (le_iInf fun Φ ↦ ?_)
    obtain ⟨x, rfl⟩ := hX Φ; exact iInf_le _ x
  · intro htop Φ
    have hcontWeakStar :
        Continuous[⨅ x : X, TopologicalSpace.induced (ev x) inferInstance, inferInstance]
          (fun f : StrongDual 𝕜 X ↦ Φ f) :=
      htop ▸ continuous_iInf_dom (i := Φ) continuous_induced_dom
    have hmem : Φ.toLinearMap ∈ LinearMap.range ev := by
      have hm := (LinearMap.mem_span_iff_continuous Φ.toLinearMap).2 hcontWeakStar
      change Φ.toLinearMap ∈ Submodule.span 𝕜 (LinearMap.range ev : Set _) at hm
      rwa [Submodule.span_eq] at hm
    obtain ⟨x, hx⟩ := hmem; exact ⟨x, by ext f; exact LinearMap.congr_fun hx f⟩

/-- **Theorem 27 (weak compactness of `closedBall 0 1` in `X*`).** If `X` is reflexive, then the
closed unit ball in `X*` is weakly compact. -/
theorem isCompact_toWeakSpace_strongDual_closedBall_of_isReflexive
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : IsReflexive 𝕜 X) :
    IsCompact (toWeakSpace 𝕜 (StrongDual 𝕜 X) '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
  TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hX) 0 1

/-- **Theorem 27 (metrizability and sequential compactness).** If `X` is reflexive and separable,
then the closed unit ball of `X*` is metrizable in the weak topology, and every norm-bounded
sequence in `X*` admits a weakly convergent subsequence. -/
theorem metrizable_and_weakSeqCompact_of_isReflexive_of_separable
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsReflexive 𝕜 X) [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.MetrizableSpace
        (toWeakSpace 𝕜 (StrongDual 𝕜 X) '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) ∧
      ∀ f : ℕ → StrongDual 𝕜 X, Bornology.IsBounded (Set.range f) →
        ∃ f₀ : StrongDual 𝕜 X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 X) (f (φ n))) atTop
            (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) f₀)) := by
  constructor
  · have hmet := WeakDual.metrizable_of_isCompact 𝕜 X _ (banach_alaoglu_closedBall 𝕜 X)
    have htop := (isReflexive_iff_weak_eq_weakStar 𝕜 X).1 hX
    let e : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) ≃ₜ
        (toWeakSpace 𝕜 (StrongDual 𝕜 X) '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
      { toFun y := ⟨toWeakSpace 𝕜 (StrongDual 𝕜 X) y.1.toStrongDual, ⟨y.1.toStrongDual, y.2, rfl⟩⟩
        invFun z := ⟨StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 X)).symm z.1), by
          rcases z.2 with ⟨g, hg, hgz⟩; simpa [← hgz] using hg⟩
        left_inv y := by ext; simp
        right_inv z := by ext; simp
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _; rw [continuous_iff_le_induced]
          change TopologicalSpace.induced Subtype.val (instTopologicalSpaceWeakDual 𝕜 X) ≤
            TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X) ∘ fun y :
              (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) ↦
              y.1.toStrongDual) (instTopologicalSpaceWeakSpace 𝕜 (StrongDual 𝕜 X))
          rw [← induced_compose, htop, induced_compose]; rfl
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _; rw [continuous_iff_le_induced]
          change TopologicalSpace.induced Subtype.val
              (instTopologicalSpaceWeakSpace 𝕜 (StrongDual 𝕜 X)) ≤
            TopologicalSpace.induced ((StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X) ∘
              fun z : (toWeakSpace 𝕜 (StrongDual 𝕜 X) '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) ↦
                (toWeakSpace 𝕜 (StrongDual 𝕜 X)).symm z.1) (instTopologicalSpaceWeakDual 𝕜 X)
          rw [← induced_compose, ← htop, induced_compose]; rfl }
    exact e.symm.isEmbedding.metrizableSpace
  · intro f hbdd
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual 𝕜 X)).1 hbdd
    obtain ⟨y₀, _, φ, hφ, hlim⟩ := (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall
        (TauCeti.surjective_inclusionInDoubleDual_strongDual hX) 0 R))
      fun n ↦ ⟨f n, hR ⟨n, rfl⟩, rfl⟩
    exact ⟨(toWeakSpace 𝕜 (StrongDual 𝕜 X)).symm y₀, φ, hφ, by simpa [Function.comp_def] using hlim⟩

/-- **Source-errata counterexample (`exploring_convexity.tex`, L580).** In the separable
non-reflexive space `X = ℓ¹(ℕ, ℝ)`, `Metric.closedBall 0 1` is NOT metrizable in the weak
topology: if it were first-countable, Schur's property (`lp.tendsto_of_tendsto_toWeakSpace_one`)
would make the unit sphere weakly closed in `Metric.closedBall 0 1`, whereas `0` lies in the weak
closure of the unit sphere because `ℓ¹(ℕ, ℝ)` is infinite-dimensional. -/
theorem not_metrizable_weakSpace_closedBall_lp_one :
    ¬ TopologicalSpace.MetrizableSpace
      (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) := by
  intro hmet
  let X := lp (fun _ : ℕ ↦ ℝ) 1
  let B := toWeakSpace ℝ X '' Metric.closedBall (0 : X) 1
  let : TopologicalSpace.MetrizableSpace B := hmet
  let S : Set B := {y : B | ‖(toWeakSpace ℝ X).symm y.1‖ = 1}
  let y₀ : B := ⟨toWeakSpace ℝ X 0, ⟨0, by simp, rfl⟩⟩
  have hy₀_mem_closure : y₀ ∈ closure S := by
    rw [_root_.mem_closure_iff]; intro U hU hy₀U
    rw [isOpen_induced_iff] at hU; obtain ⟨V, hV, rfl⟩ := hU
    let V' : Set (WeakBilin (topDualPairing ℝ X).flip) := V
    have hV' : @IsOpen (WeakBilin (topDualPairing ℝ X).flip)
        (TopologicalSpace.induced
          (fun (x : WeakBilin (topDualPairing ℝ X).flip) (φ : StrongDual ℝ X) ↦
            (topDualPairing ℝ X).flip x φ) inferInstance) V' := hV
    rw [isOpen_induced_iff] at hV'; obtain ⟨W, hW, rfl⟩ := hV'
    have hW_nhds := hW.mem_nhds hy₀U; rw [nhds_pi] at hW_nhds
    obtain ⟨I, hI, t, ht_nhds, hItW⟩ := Filter.mem_pi.1 hW_nhds
    have _ : Fintype I := hI.fintype
    choose ε hε_pos hε_sub using fun f : I ↦ Metric.mem_nhds_iff.1 (ht_nhds f.1)
    let L : X →ₗ[ℝ] (I → ℝ) :=
      { toFun x f := f.1 x
        map_add' x y := by ext f; simp
        map_smul' c x := by ext f; simp }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hker
      have _ : FiniteDimensional ℝ X :=
        FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.1 hker)
      have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (1 : ℝ≥0∞) n (1 : ℝ)) := by
        refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
        have hcoord := congr_arg (fun z : X ↦ z i) hg
        simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
          Pi.zero_apply, lp.single_apply, smul_eq_mul] at hcoord
        rw [Finset.sum_eq_single i] at hcoord
        · simpa using hcoord
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd hi hi'
      have hcard := (hli.comp (fun k : Fin (Module.finrank ℝ X + 1) ↦ k.1)
        Fin.val_injective).fintype_card_le_finrank
      simp only [Fintype.card_fin] at hcard; exact lt_irrefl _ (Nat.lt_of_succ_le hcard)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.ne_bot_iff _ |>.1 hker_ne
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv_ne
    let w : X := (‖v‖⁻¹ : ℝ) • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ hv_norm]
    let yw : B :=
      ⟨toWeakSpace ℝ X w, ⟨w, by rw [Metric.mem_closedBall, dist_zero_right, hw_norm], rfl⟩⟩
    refine ⟨yw, ⟨hItW fun f hf ↦ hε_sub ⟨f, hf⟩ ?_, by simp [S, yw, hw_norm]⟩⟩
    have hfv : f v = 0 := congr_fun (LinearMap.mem_ker.1 hv_mem) ⟨f, hf⟩
    change dist (f w) (f 0) < ε ⟨f, hf⟩
    rw [show w = (‖v‖⁻¹ : ℝ) • v from rfl, map_smul, hfv, smul_zero, map_zero, dist_self]
    exact hε_pos ⟨f, hf⟩
  obtain ⟨u, huS, hulim⟩ := mem_closure_iff_seq_limit.1 hy₀_mem_closure
  let x : ℕ → X := fun n ↦ (toWeakSpace ℝ X).symm (u n).1
  have hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X 0)) := by
    simpa [x, y₀] using (tendsto_subtype_rng.1 hulim)
  have h1 : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖(0 : X)‖) :=
    (lp.tendsto_of_tendsto_toWeakSpace_one hx_weak).norm
  have h2 : (fun n ↦ ‖x n‖) = fun _ : ℕ ↦ (1 : ℝ) := funext fun n ↦ huS n
  rw [h2, norm_zero] at h1; exact zero_ne_one (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- **Example 28 (Weak compactness in `L^p(ℝⁿ)`).** For `1 < p < ∞`, the closed unit ball of
`L^p(ℝⁿ)` is weakly compact, and every norm-bounded sequence in `L^p(ℝⁿ)` admits a weakly
convergent subsequence. -/
theorem lp_rn_weakly_compact_and_seq_compact (n : ℕ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsCompact (toWeakSpace ℝ (Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) ''
        Metric.closedBall 0 1) ∧
      ∀ f : ℕ → Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))),
        Bornology.IsBounded (Set.range f) →
          ∃ f₀ : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))), ∃ φ : ℕ → ℕ,
            StrictMono φ ∧ Tendsto
              (fun k ↦
                toWeakSpace ℝ (Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f (φ k)))
              atTop
              (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) f₀)) := by
  have hrefl :=
    isReflexive_measureTheoryLp (𝕜 := ℝ) (volume : Measure (EuclideanSpace ℝ (Fin n))) hp hp_top
  refine ⟨TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 1, fun f hbdd ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))))).1 hbdd
  obtain ⟨y₀, _, φ, hφ, hlim⟩ := (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R)) fun k ↦ ⟨f k, hR ⟨k, rfl⟩, rfl⟩
  exact ⟨(toWeakSpace ℝ _).symm y₀, φ, hφ, by simpa [Function.comp_def] using hlim⟩

end WeakStarAndBanachAlaoglu

section MilmannPettis

private theorem opNorm_smul_real_strongDual {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ℝ) (Ψ : StrongDual ℝ E) : ‖r • Ψ‖ = |r| * ‖Ψ‖ := by
  have hle : ∀ (c : ℝ) (Φ : StrongDual ℝ E), ‖c • Φ‖ ≤ |c| * ‖Φ‖ := fun c Φ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Φ.le_opNorm x) (abs_nonneg c)
  refine le_antisymm (hle r Ψ) ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have h1 := hle r⁻¹ (r • Ψ)
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul, abs_inv, le_inv_mul_iff₀ (abs_pos.2 hr)] at h1

private theorem strongDual_dist_eq_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : StrongDual ℝ E) : dist f g = ‖f - g‖ := by
  rw [dist_edist, eDist_eq_eNorm_sub, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]

private theorem goldstine_weakStar_closure_unitBall (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    closure (WeakDual.toStrongDual ⁻¹'
        ((NormedSpace.inclusionInDoubleDual ℝ X) '' Metric.closedBall (0 : X) 1)) =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 := by
  have hG :=
    NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one (𝕜 := ℝ) (E := X)
  have himg : NormedSpace.inclusionInDoubleDualWeak ℝ X ''
      (toWeakSpace ℝ X '' Metric.closedBall (0 : X) 1) = WeakDual.toStrongDual ⁻¹'
        ((NormedSpace.inclusionInDoubleDual ℝ X) '' Metric.closedBall (0 : X) 1) := by
    ext ψ; simp only [Set.mem_image, exists_exists_and_eq_and, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxq⟩ ↦ ⟨x, hx, by rw [← hxq]; rfl⟩,
      fun ⟨x, hx, hxq⟩ ↦ ⟨x, hx, (WeakDual.toStrongDual_inj _ _).1 hxq⟩⟩
  rwa [himg] at hG

/-- **Theorem 29 (Milmann–Pettis Theorem, Ringrose's proof over `ℝ`).** Every uniformly convex
real Banach space is reflexive. -/
theorem milmann_pettis_ringrose_real (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] [CompleteSpace X] : IsReflexive ℝ X := by
  by_contra hnot_refl
  let j : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ (E := X)
  let U : Set (StrongDual ℝ (StrongDual ℝ X)) := j '' Metric.closedBall (0 : X) 1
  have hU_closed : IsClosed U :=
    isClosed_isometry_image_of_isClosed j.isometry Metric.isClosed_closedBall
  have h0U : (0 : StrongDual ℝ (StrongDual ℝ X)) ∈ U := ⟨0, by simp, j.map_zero⟩
  have hGoldstine := goldstine_weakStar_closure_unitBall X
  obtain ⟨Φ₀, hΦ₀⟩ := not_forall.1 hnot_refl
  have hΦ₀_norm : ‖Φ₀‖ ≠ 0 := (norm_ne_zero_iff (a := Φ₀)).2 fun h ↦ hΦ₀ ⟨0, by simp [h]⟩
  let Φ : StrongDual ℝ (StrongDual ℝ X) := (‖Φ₀‖⁻¹ : ℝ) • Φ₀
  have hΦ_norm : ‖Φ‖ = 1 := by
    rw [opNorm_smul_real_strongDual, abs_of_nonneg (inv_nonneg.2 (norm_nonneg Φ₀)),
      inv_mul_cancel₀ hΦ₀_norm]
  have hΦ_memB : Φ ∈ Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 := by
    rw [Metric.mem_closedBall, strongDual_dist_eq_norm, sub_zero]; exact hΦ_norm.le
  have hΦ_notU : Φ ∉ U := by
    rintro ⟨x, _, hx⟩; refine hΦ₀ ⟨‖Φ₀‖ • x, ?_⟩
    change j (‖Φ₀‖ • x) = Φ₀; rw [map_smul, hx, smul_smul, mul_inv_cancel₀ hΦ₀_norm, one_smul]
  have hd_pos : 0 < Metric.infDist Φ U := by
    refine lt_of_le_of_ne Metric.infDist_nonneg fun hd0 ↦ hΦ_notU ?_
    rwa [← hU_closed.closure_eq, Metric.mem_closure_iff_infDist_zero ⟨0, h0U⟩, eq_comm]
  have hd_le_one : Metric.infDist Φ U ≤ 1 := (Metric.infDist_le_dist_of_mem h0U).trans_eq
    (by rw [strongDual_dist_eq_norm, sub_zero, hΦ_norm])
  let ε : ℝ := Metric.infDist Φ U / 2
  have hε0 : 0 < ε := half_pos hd_pos
  have hε2 : ε ≤ 2 := by dsimp [ε]; linarith
  obtain ⟨δ, hδ0, _, hUC⟩ := uniformConvexSpace_iff_sum_gt.1 ‹_› hε0 hε2
  have hex_f : ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ |Φ f - 1| < δ / 2 := by
    by_contra! hall
    have hbound : ∀ f : StrongDual ℝ X, ‖f‖ ≤ 1 → |Φ f| ≤ 1 - δ / 2 := by
      intro f hf; let s : ℝ := if 0 ≤ Φ f then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hsf_norm : ‖s • f‖ ≤ 1 := by
        rw [opNorm_smul_real_strongDual, hs_abs, one_mul]; exact hf
      have hle1 : Φ (s • f) ≤ 1 :=
        (le_abs_self _).trans ((Φ.le_opNorm _).trans (by nlinarith [hΦ_norm]))
      have hge := hall (s • f) hsf_norm; rw [abs_of_nonpos (sub_nonpos.2 hle1)] at hge
      have habs_eq : |Φ f| = Φ (s • f) := by
        rw [map_smul, smul_eq_mul]; dsimp [s]; split_ifs with h
        · rw [abs_of_nonneg h, one_mul]
        · push Not at h; rw [abs_of_neg h]; ring
      linarith
    have hop : ‖Φ‖ ≤ 1 - δ / 2 := by
      refine Φ.opNorm_le_bound (by linarith) fun f ↦ ?_
      rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hfpos
      · have : f = 0 := norm_eq_zero.1 hf0.symm; simp [this]
      · have hunit : ‖(‖f‖⁻¹ : ℝ) • f‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hfpos.le), inv_mul_cancel₀ hfpos.ne']
        have h1 := hbound ((‖f‖⁻¹ : ℝ) • f) hunit
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hfpos.le),
          inv_mul_le_iff₀ hfpos, mul_comm] at h1
        simpa [Real.norm_eq_abs] using h1
    linarith [hΦ_norm, hδ0]
  obtain ⟨f, hf_norm, hf_phi⟩ := hex_f
  let V : Set (StrongDual ℝ (StrongDual ℝ X)) := {Ψ | |Ψ f - 1| < δ / 2}
  let Vw : Set (WeakDual ℝ (StrongDual ℝ X)) := WeakDual.toStrongDual ⁻¹' V
  let Uw : Set (WeakDual ℝ (StrongDual ℝ X)) := WeakDual.toStrongDual ⁻¹' U
  let φ : WeakDual ℝ (StrongDual ℝ X) := WeakDual.toStrongDual Φ
  have hVw_open : IsOpen Vw := isOpen_lt (continuous_norm.comp
    ((WeakDual.eval_continuous (𝕜 := ℝ) (E := StrongDual ℝ X) f).sub continuous_const))
    continuous_const
  have hφ_clUw : φ ∈ closure Uw := by
    change WeakDual.toStrongDual Φ ∈ closure (WeakDual.toStrongDual ⁻¹'
      ((NormedSpace.inclusionInDoubleDual ℝ X) '' Metric.closedBall (0 : X) 1))
    rw [hGoldstine]; exact hΦ_memB
  have hφ_cl_inter : φ ∈ closure (Vw ∩ Uw) := by
    rw [_root_.mem_closure_iff]; intro W hW hφW
    obtain ⟨ψ, ⟨hψW, hψV⟩, hψU⟩ :=
      _root_.mem_closure_iff.1 hφ_clUw _ (hW.inter hVw_open) ⟨hφW, hf_phi⟩
    exact ⟨ψ, hψW, hψV, hψU⟩
  obtain ⟨ψ₀, hψ₀V, hψ₀U⟩ := closure_nonempty_iff.1 ⟨φ, hφ_cl_inter⟩
  let Ψ₀ : StrongDual ℝ (StrongDual ℝ X) := ψ₀.toStrongDual
  have hΨ₀U : Ψ₀ ∈ U := hψ₀U
  have hVU_sub : V ∩ U ⊆ Metric.closedBall Ψ₀ ε := by
    rintro Ψ₁ ⟨hΨ₁V, hΨ₁U⟩
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := hΨ₀U; obtain ⟨x₁, hx₁, hx₁_eq⟩ := hΨ₁U
    have hΨ₀f : 1 - δ / 2 < Ψ₀ f := by
      have h := (abs_lt.1 (show |Ψ₀ f - 1| < δ / 2 from hψ₀V)).1; linarith
    have hΨ₁f : 1 - δ / 2 < Ψ₁ f := by
      have h := (abs_lt.1 (show |Ψ₁ f - 1| < δ / 2 from hΨ₁V)).1; linarith
    have hsum_gt : 2 - δ < ‖x₁ + x₀‖ := by
      have h1 : 2 - δ < (Ψ₁ + Ψ₀) f := by simp only [add_apply]; linarith
      have h2 : (Ψ₁ + Ψ₀) f ≤ ‖Ψ₁ + Ψ₀‖ := (le_abs_self _).trans
        ((Ψ₁ + Ψ₀).le_opNorm f |>.trans (mul_le_of_le_one_right (norm_nonneg _) hf_norm))
      have h3 : ‖Ψ₁ + Ψ₀‖ = ‖x₁ + x₀‖ := by rw [← hx₁_eq, ← hx₀_eq, ← map_add, j.norm_map]
      linarith
    rw [Metric.mem_closedBall, ← hx₁_eq, ← hx₀_eq, j.isometry.dist_eq, dist_eq_norm]
    exact (hUC hx₁ hx₀ hsum_gt).le
  have hΦ_ball : Φ ∈ Metric.closedBall Ψ₀ ε := closure_minimal
    (fun ψ (h : ψ ∈ Vw ∩ Uw) ↦ hVU_sub ⟨h.1, h.2⟩) (WeakDual.isClosed_closedBall Ψ₀ ε) hφ_cl_inter
  rw [Metric.mem_closedBall] at hΦ_ball
  have hle_inf : Metric.infDist Φ U ≤ ε := (Metric.infDist_le_dist_of_mem hΨ₀U).trans hΦ_ball
  dsimp [ε] at hle_inf; linarith

/-- **Theorem 29 (Milmann–Pettis Theorem over `𝕜 = ℝ` or `ℂ`).** Every uniformly convex Banach
space over `𝕜` is reflexive. -/
theorem milmann_pettis_ringrose (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [UniformConvexSpace X] [CompleteSpace X] : IsReflexive 𝕜 X := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hreflR : IsReflexive ℝ X := milmann_pettis_ringrose_real X
  have hnormI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases hI : (RCLike.I : 𝕜) = 0 <;> simp [hI, RCLike.norm_I_of_ne_zero]
  intro Φ
  let extCLM : StrongDual ℝ X →L[ℝ] StrongDual 𝕜 X := LinearMap.mkContinuous
    { toFun := StrongDual.extendRCLike
      map_add' g₁ g₂ := by ext y; simp [StrongDual.extendRCLike_apply]; ring
      map_smul' r g := by
        ext y; simp only [StrongDual.extendRCLike_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Algebra.smul_def, RCLike.ofReal_mul]; ring }
    2 fun g ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, StrongDual.extendRCLike_apply]
      have hIy : ‖(RCLike.I : 𝕜) • y‖ ≤ ‖y‖ := by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg y) hnormI
      calc ‖(g y : 𝕜) - (RCLike.I : 𝕜) * (g ((RCLike.I : 𝕜) • y) : 𝕜)‖
          ≤ ‖(g y : 𝕜)‖ + ‖(RCLike.I : 𝕜)‖ * ‖(g ((RCLike.I : 𝕜) • y) : 𝕜)‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ ‖g‖ * ‖y‖ + 1 * (‖g‖ * ‖y‖) := by
            rw [RCLike.norm_ofReal, RCLike.norm_ofReal, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact add_le_add (g.le_opNorm y) (mul_le_mul hnormI
              ((g.le_opNorm _).trans (mul_le_mul_of_nonneg_left hIy (norm_nonneg g)))
              (norm_nonneg _) zero_le_one)
        _ = 2 * ‖g‖ * ‖y‖ := by ring
  let ΦR : StrongDual ℝ (StrongDual ℝ X) := RCLike.reCLM.comp ((Φ.restrictScalars ℝ).comp extCLM)
  obtain ⟨x, hx⟩ := hreflR ΦR; refine ⟨x, ?_⟩
  have hre : ∀ f : StrongDual 𝕜 X, RCLike.re (f x) = RCLike.re (Φ f) := by
    intro f; let g : StrongDual ℝ X := RCLike.reCLM.comp (f.restrictScalars ℝ)
    have hgf : g.extendRCLike = f := by
      ext y; rw [StrongDual.extendRCLike_apply]
      change (RCLike.re (f y) : 𝕜) -
        (RCLike.I : 𝕜) * (RCLike.re (f ((RCLike.I : 𝕜) • y)) : 𝕜) = f y
      rw [map_smul, smul_eq_mul]
      by_cases hI : (RCLike.I : 𝕜) = 0
      · have hfy0 := RCLike.re_add_im (f y); rw [hI, mul_zero, add_zero] at hfy0
        rw [hI, zero_mul, sub_zero, hfy0]
      · have hfy : (RCLike.I : 𝕜) * f y =
            (RCLike.re (f y) : 𝕜) * RCLike.I - (RCLike.im (f y) : 𝕜) := by
          conv_lhs => rw [← RCLike.re_add_im (f y)]
          rw [mul_add, ← mul_assoc, mul_comm (RCLike.I : 𝕜) (RCLike.im (f y) : 𝕜),
            mul_assoc, RCLike.I_mul_I_of_ne_zero hI]; ring
        rw [hfy]; simp only [map_sub, RCLike.mul_re, RCLike.ofReal_re, RCLike.I_re, mul_zero,
          RCLike.ofReal_im, zero_mul, sub_self, zero_sub, RCLike.ofReal_neg, mul_neg,
          sub_neg_eq_add]; rw [mul_comm (RCLike.I : 𝕜)]; exact RCLike.re_add_im (f y)
    simpa [g, ΦR, extCLM, hgf] using DFunLike.congr_fun hx g
  have him : ∀ f : StrongDual 𝕜 X, RCLike.im (f x) = RCLike.im (Φ f) := by
    intro f; have hIf := hre ((RCLike.I : 𝕜) • f)
    simp only [smul_apply, map_smul, smul_eq_mul, RCLike.mul_re, RCLike.I_re, zero_mul,
      zero_sub, neg_inj] at hIf
    by_cases hI : (RCLike.I : 𝕜) = 0
    · have hfx : f x = (RCLike.re (f x) : 𝕜) := by
        conv_lhs => rw [← RCLike.re_add_im (f x), hI]; simp
      have hΦf : Φ f = (RCLike.re (Φ f) : 𝕜) := by
        conv_lhs => rw [← RCLike.re_add_im (Φ f), hI]; simp
      rw [hfx, hΦf]; simp
    · exact mul_left_cancel₀ (fun him0 ↦ hI (by
        conv_lhs => rw [← RCLike.re_add_im (RCLike.I : 𝕜), him0]; simp)) hIf
  ext f; exact RCLike.ext_iff.2 ⟨hre f, him f⟩

/-- Every Hilbert space over `𝕜` (`ℝ` or `ℂ`) is reflexive (by uniform convexity and
Milmann–Pettis). -/
theorem isReflexive_of_innerProductSpace (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] : IsReflexive 𝕜 H := by
  have _ : UniformConvexSpace H := uniformConvexSpace_of_innerProductSpace 𝕜 H
  exact milmann_pettis_ringrose 𝕜 H

/-- **Source-errata counterexample (`exploring_convexity.tex`, L649–650).** For `X = ℓ¹(ℕ, ℝ)`,
`Ψ = 0`, and `ε = 1`, `Ψ + ε U = U := inclusionInDoubleDual ℝ X '' closedBall 0 1` is norm-closed,
yet its weak*-closure in `X**` is `closedBall 0 1` by Goldstine's theorem, so `U` is not
weak*-closed (`¬ IsClosed (WeakDual.toStrongDual ⁻¹' U)`). -/
theorem not_weakStarClosed_image_closedBall_lp_one :
    let X := lp (fun _ : ℕ ↦ ℝ) 1
    let U : Set (StrongDual ℝ (StrongDual ℝ X)) :=
      (NormedSpace.inclusionInDoubleDual ℝ X) '' Metric.closedBall (0 : X) 1
    IsClosed U ∧ ¬ IsClosed (WeakDual.toStrongDual ⁻¹' U) := by
  intro X U
  let j : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ (E := X)
  refine ⟨isClosed_isometry_image_of_isClosed j.isometry Metric.isClosed_closedBall,
    fun hweakStar ↦ ?_⟩
  have hGoldstine := goldstine_weakStar_closure_unitBall X; rw [hweakStar.closure_eq] at hGoldstine
  have hball_sub_U : Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 ⊆ U := by
    intro Φ hΦ; change WeakDual.toStrongDual Φ ∈ WeakDual.toStrongDual ⁻¹' U; rwa [hGoldstine]
  refine not_isReflexive_lp_one (ι := ℕ) (𝕜 := ℝ) fun Φ ↦ ?_
  by_cases hΦ0 : Φ = 0
  · subst hΦ0; exact ⟨0, map_zero _⟩
  · have hΦ_norm : ‖Φ‖ ≠ 0 := (norm_ne_zero_iff (a := Φ)).2 hΦ0
    have hunit : (‖Φ‖⁻¹ : ℝ) • Φ ∈ Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 := by
      rw [Metric.mem_closedBall, strongDual_dist_eq_norm, sub_zero, opNorm_smul_real_strongDual,
        abs_of_nonneg (inv_nonneg.2 (norm_nonneg Φ)), inv_mul_cancel₀ hΦ_norm]
    obtain ⟨x, _, hx⟩ := hball_sub_U hunit
    refine ⟨‖Φ‖ • x, ?_⟩; rw [map_smul, hx, smul_smul, mul_inv_cancel₀ hΦ_norm, one_smul]

end MilmannPettis

section BestApproximation

/-- **Corollary 30 (general reflexive strictly convex version).** Let `Y` be a closed subspace of
a reflexive, strictly convex Banach space `X` over `𝕜` (`ℝ` or `ℂ`). Then for every `f : X`,
there is a unique closest point `g : Y` such that `‖f - (g : X)‖ = Metric.infDist f (Y : Set X)`. -/
theorem existsUnique_bestApproximation_of_isReflexive_of_strictConvex
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] (hX : IsReflexive 𝕜 X) (Y : Submodule 𝕜 X)
    (hY : IsClosed (Y : Set X)) (f : X) :
    ∃! g : Y, ‖f - (g : X)‖ = Metric.infDist f (Y : Set X) := by
  obtain ⟨y₀, ⟨hy₀_mem, hy₀_dist⟩, hy₀_uniq⟩ := NormedSpace.isChebyshev_iff.1
    ((Submodule.isChebyshev_iff_isProximinal Y).2
      (Submodule.isProximinal_of_isClosed_of_surjective_inclusionInDoubleDual Y hY hX)) f
  exact ⟨⟨y₀, hy₀_mem⟩, by simpa [dist_eq_norm] using hy₀_dist, fun ⟨y, hy_mem⟩ hy_dist ↦
    Subtype.ext (hy₀_uniq y ⟨hy_mem, by simpa [dist_eq_norm] using hy_dist⟩)⟩

/-- **Corollary 30 (`f ∉ Y` specialization).** For any closed subspace `Y` of a reflexive,
strictly convex Banach space `X` and any `f ∉ Y`, there is a unique closest point `g : Y` to `f`. -/
theorem existsUnique_bestApproximation_of_isReflexive_of_strictConvex_of_notMem
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] (hX : IsReflexive 𝕜 X) (Y : Submodule 𝕜 X)
    (hY : IsClosed (Y : Set X)) {f : X} (_hf : f ∉ Y) :
    ∃! g : Y, ‖f - (g : X)‖ = Metric.infDist f (Y : Set X) :=
  existsUnique_bestApproximation_of_isReflexive_of_strictConvex hX Y hY f

/-- **Corollary 30 (`L^p(μ)` spaces).** Let `Y` be a closed subspace of `L^p(μ)` (`1 < p < ∞`)
over `𝕜` (`ℝ` or `ℂ`). Then for every `f : L^p(μ)` there is a unique closest point `g : Y`
minimizing `‖f - g‖`. -/
theorem existsUnique_bestApproximation_measureTheoryLp
    {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (Y : Submodule 𝕜 (Lp 𝕜 p μ))
    (hY : IsClosed (Y : Set (Lp 𝕜 p μ))) (f : Lp 𝕜 p μ) :
    ∃! g : Y, ‖f - (g : Lp 𝕜 p μ)‖ = Metric.infDist f (Y : Set (Lp 𝕜 p μ)) := by
  let : NormedSpace ℝ (Lp 𝕜 p μ) := NormedSpace.restrictScalars ℝ 𝕜 (Lp 𝕜 p μ)
  have _ : UniformConvexSpace (Lp 𝕜 p μ) := measureTheoryLp_uniformConvexSpace_rclike μ hp hp_top
  have _ : StrictConvexSpace ℝ (Lp 𝕜 p μ) := strictConvexSpace_of_uniformConvexSpace
  exact existsUnique_bestApproximation_of_isReflexive_of_strictConvex
    (isReflexive_measureTheoryLp μ hp hp_top) Y hY f

/-- **Corollary 30 (`ℓ^p` sequence spaces).** Let `Y` be a closed subspace of `ℓ^p(ι, 𝕜)`
(`1 < p < ∞`). Then for every `f : ℓ^p(ι, 𝕜)` there is a unique closest point `g : Y`
minimizing `‖f - g‖`. -/
theorem existsUnique_bestApproximation_lp
    {ι 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (Y : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) p)) (hY : IsClosed (Y : Set (lp (fun _ : ι ↦ 𝕜) p)))
    (f : lp (fun _ : ι ↦ 𝕜) p) :
    ∃! g : Y, ‖f - (g : lp (fun _ : ι ↦ 𝕜) p)‖ =
      Metric.infDist f (Y : Set (lp (fun _ : ι ↦ 𝕜) p)) := by
  let : NormedSpace ℝ (lp (fun _ : ι ↦ 𝕜) p) :=
    NormedSpace.restrictScalars ℝ 𝕜 (lp (fun _ : ι ↦ 𝕜) p)
  have _ : UniformConvexSpace (lp (fun _ : ι ↦ 𝕜) p) := lp_uniformConvexSpace hp hp_top
  have _ : StrictConvexSpace ℝ (lp (fun _ : ι ↦ 𝕜) p) := strictConvexSpace_of_uniformConvexSpace
  exact existsUnique_bestApproximation_of_isReflexive_of_strictConvex
    (isReflexive_lp hp hp_top) Y hY f

end BestApproximation

end Papers.arxiv_2405_13463
