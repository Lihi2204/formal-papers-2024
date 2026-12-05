module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2405_08623.MeanFieldODE
public import Papers.arxiv_2405_08623.ParticleSystem

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Graphon Mean-Field Flow, Simplex Invariance, and Variational Equations

Global smooth cutoff regularization, well-posedness, state-density simplex invariance, smooth
initial-data dependence, backward initial-time differentiation, and first- and second-order
variational integral equations for the graphon mean-field flow `Φ(t, x₀)` of Allmeier and Gast
(`arXiv:2405.08623v1`), proved under standard Lean axioms.

## Main declarations

- **State-density simplex**: `IsStateDensityProfile`, `IsStateDensityProfile.ae_le_one`,
  `IsStateDensityProfile.ae_abs_le_one`, `IsStateDensityProfile.norm_le_one`,
  `isClosed_setOf_isStateDensityProfile`, `convex_setOf_isStateDensityProfile`,
  `isStateDensityProfile_stateStepL2`, `isStateDensityProfile_configStepL2`,
  `isStateDensityProfile_line_segment`, `isStateDensityProfile_configStepL2_jump_segment`.
- **Smooth Hilbert-space cutoff**: `smoothCutoffDrift`, `smoothCutoffDrift_eq_graphonDrift`,
  `smoothCutoffDrift_eq_zero`, `contDiff_smoothCutoffDrift`,
  `exists_norm_fderiv_smoothCutoffDrift_le`, `exists_lipschitz_smoothCutoffDrift`,
  `exists_norm_iteratedFDeriv_two_smoothCutoffDrift_le`.
- **Graphon mean-field flow and simplex invariance**: `graphonODE`, `graphonODE_zero`,
  `hasDerivAt_graphonODE_cutoff`, `graphonODE_add`, `isStateDensityProfile_graphonODE`,
  `norm_graphonODE_le_one`.
- **Well-posedness, backward derivative, and variational equations**: `hasDerivAt_graphonODE`,
  `graphonODE_eq_integral`, `eq_graphonODE_of_integral`, `contDiff_graphonODE`,
  `exists_lipschitz_fderiv_graphonODE_on_Icc`, `exists_lipschitz_fderiv_graphonODE`,
  `hasDerivWithinAt_graphonODE_sub`, `fderiv_graphonODE_eq_integral`,
  `iteratedFDeriv_two_graphonODE_eq_integral`, `norm_graphonDriftDerivCLM_apply_le`,
  `norm_fderiv_graphonODE_apply_le_of_isStateDensityProfile`,
  `norm_fderiv_graphonODE_le_of_isStateDensityProfile`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 4.2
  and Section 6.1: `graphonODE`,
  `isStateDensityProfile_graphonODE`, `graphonODE_eq_integral`, `eq_graphonODE_of_integral`,
  `contDiff_graphonODE`, `exists_lipschitz_fderiv_graphonODE`.
- `arXiv:2405.08623v1`, Appendix A.1–A.2: `hasDerivWithinAt_graphonODE_sub`,
  `fderiv_graphonODE_eq_integral`, `iteratedFDeriv_two_graphonODE_eq_integral`,
  `norm_fderiv_graphonODE_le_of_isStateDensityProfile`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Filter Finset Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. State-Density Simplex `IsStateDensityProfile` -/

/-- State-density simplex condition on `GraphonStateL2 S`: each component is a.e. nonnegative on
`(0, 1]` and the state sum equals `1` a.e. -/
def IsStateDensityProfile {S : Type*} [Fintype S] (x : GraphonStateL2 S) : Prop :=
  (∀ s : S, ∀ᵐ u ∂unitIocMeasure, 0 ≤ x s u) ∧ (∀ᵐ u ∂unitIocMeasure, ∑ s : S, x s u = 1)

/-- Definitional equality for `IsStateDensityProfile`. -/
lemma isStateDensityProfile_def {S : Type*} [Fintype S] (x : GraphonStateL2 S) :
    IsStateDensityProfile x =
      ((∀ s : S, ∀ᵐ u ∂unitIocMeasure, 0 ≤ x s u) ∧
        (∀ᵐ u ∂unitIocMeasure, ∑ s : S, x s u = 1)) := by rfl

/-- Equivalence characterization of `IsStateDensityProfile`. -/
@[simp, grind =]
theorem isStateDensityProfile_iff {S : Type*} [Fintype S] (x : GraphonStateL2 S) :
    IsStateDensityProfile x ↔
      (∀ s : S, ∀ᵐ u ∂unitIocMeasure, 0 ≤ x s u) ∧
        (∀ᵐ u ∂unitIocMeasure, ∑ s : S, x s u = 1) := by rfl

/-- Every coordinate of a state-density profile is bounded above by `1` a.e. -/
theorem IsStateDensityProfile.ae_le_one {S : Type*} [Fintype S] {x : GraphonStateL2 S}
    (hx : IsStateDensityProfile x) (s : S) : ∀ᵐ u ∂unitIocMeasure, x s u ≤ 1 := by
  rw [isStateDensityProfile_iff] at hx
  filter_upwards [ae_all_iff.mpr hx.1, hx.2] with u hnn hsum
  exact (Finset.single_le_sum (fun t _ ↦ hnn t) (Finset.mem_univ s)).trans_eq hsum

/-- Every coordinate of a state-density profile has absolute value at most `1` a.e. -/
theorem IsStateDensityProfile.ae_abs_le_one {S : Type*} [Fintype S] {x : GraphonStateL2 S}
    (hx : IsStateDensityProfile x) (s : S) : ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1 := by
  filter_upwards [((isStateDensityProfile_iff x).mp hx).1 s, hx.ae_le_one s] with u h0 h1
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Every state-density profile in `GraphonStateL2 S` has `L²` norm at most `1`. -/
theorem IsStateDensityProfile.norm_le_one {S : Type*} [Fintype S] {x : GraphonStateL2 S}
    (hx : IsStateDensityProfile x) : ‖x‖ ≤ 1 := by
  have h1 := hx.ae_le_one
  rw [isStateDensityProfile_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_graphonStateL2]
    calc ∑ s : S, ∫ u, (x s u) ^ 2 ∂unitIocMeasure
        ≤ ∑ s : S, ∫ u, x s u ∂unitIocMeasure := Finset.sum_le_sum fun s _ ↦
          integral_mono_ae ((Lp.memLp (x s)).integrable_sq) (integrable_unitIocL2 (x s))
            (by filter_upwards [hx.1 s, h1 s] with u h0 hu1; nlinarith)
      _ = ∫ u, (∑ s : S, x s u) ∂unitIocMeasure :=
          (integral_finsetSum Finset.univ fun s _ ↦ integrable_unitIocL2 (x s)).symm
      _ = ∫ _, (1 : ℝ) ∂unitIocMeasure := integral_congr_ae hx.2
      _ = 1 ^ 2 := by simp
  exact le_of_sq_le_sq hsq zero_le_one

private def oneUnitIocL2 : UnitIocL2 :=
  toUnitIocL2 (fun _ ↦ 1) aestronglyMeasurable_const 1 (Eventually.of_forall fun _ ↦ by simp)

private def sumStateCLM (S : Type*) [Fintype S] : GraphonStateL2 S →L[ℝ] UnitIocL2 :=
  ∑ s : S, PiLp.proj 2 (fun _ : S ↦ UnitIocL2) s

private lemma coeFn_sum_unitIocL2' {ι : Type*} (I : Finset ι) (f : ι → UnitIocL2) :
    ((∑ i ∈ I, f i : UnitIocL2) : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦ ∑ i ∈ I, f i u := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero ℝ 2 unitIocMeasure).mono fun u hu ↦ by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hu
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ I, f i), ih] with u hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma isStateDensityProfile_iff_lp {S : Type*} [Fintype S] (x : GraphonStateL2 S) :
    IsStateDensityProfile x ↔ (∀ s : S, 0 ≤ x s) ∧ sumStateCLM S x = oneUnitIocL2 := by
  have hsum_app : sumStateCLM S x = ∑ s : S, x s := by simp [sumStateCLM]
  have hsum_coe : (sumStateCLM S x : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦ ∑ s : S, x s u := by
    rw [hsum_app]; exact coeFn_sum_unitIocL2' Finset.univ fun s ↦ x s
  have hone_coe : (oneUnitIocL2 : ℝ → ℝ) =ᵐ[unitIocMeasure] fun _ ↦ (1 : ℝ) :=
    coeFn_toUnitIocL2 _ _ _ _
  rw [isStateDensityProfile_iff]
  refine and_congr (forall_congr' fun s ↦ Lp.coeFn_nonneg (x s)) ?_
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ EventuallyEq.trans hsum_coe (EventuallyEq.trans h hone_coe.symm),
    fun h ↦ EventuallyEq.trans hsum_coe.symm (EventuallyEq.trans h hone_coe)⟩

private lemma unitIocL2_nonneg_iff_inner (f : UnitIocL2) :
    0 ≤ f ↔ ∀ g : UnitIocL2, 0 ≤ g → 0 ≤ inner ℝ g f := by
  refine ⟨fun hf g hg ↦ ?_, fun h ↦ ?_⟩
  · rw [inner_unitIocL2]; refine integral_nonneg_of_ae ?_
    filter_upwards [(Lp.coeFn_nonneg g).mpr hg, (Lp.coeFn_nonneg f).mpr hf] with u hgu hfu
    exact mul_nonneg hgu hfu
  · let g : UnitIocL2 := (-f) ⊔ 0
    have hinner : inner ℝ g f = -‖g‖ ^ 2 := by
      rw [inner_unitIocL2, norm_sq_unitIocL2, ← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sup (-f) 0, Lp.coeFn_neg f,
        Lp.coeFn_zero ℝ 2 unitIocMeasure] with u hsup hneg hzero
      have hgu : g u = max (-f u) 0 := by
        rw [hsup, Pi.sup_apply, hneg, Pi.neg_apply, hzero, Pi.zero_apply]
      rw [hgu]
      rcases le_total (f u) 0 with hle | hge
      · rw [max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_right (neg_nonpos.mpr hge)]; ring
    have h0 := h g le_sup_right; rw [hinner] at h0
    have hg_eq : g = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg g])
    exact neg_nonpos.mp (hg_eq ▸ le_sup_left)

/-- The state-density simplex `{x | IsStateDensityProfile x}` is closed in `GraphonStateL2 S`. -/
theorem isClosed_setOf_isStateDensityProfile {S : Type*} [Fintype S] :
    IsClosed {x : GraphonStateL2 S | IsStateDensityProfile x} := by
  have heq : {x : GraphonStateL2 S | IsStateDensityProfile x} =
      (⋂ s : S, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : S ↦ UnitIocL2) s) ⁻¹' Set.Ici 0) ∩
        (sumStateCLM S ⁻¹' {oneUnitIocL2}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ici, Set.mem_singleton_iff, PiLp.proj_apply]
    exact isStateDensityProfile_iff_lp x
  rw [heq]
  exact (isClosed_iInter fun s ↦ isClosed_Ici.preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : S ↦ UnitIocL2) s).continuous).inter
    (isClosed_singleton.preimage (sumStateCLM S).continuous)

/-- The state-density simplex `{x | IsStateDensityProfile x}` is convex in `GraphonStateL2 S`. -/
theorem convex_setOf_isStateDensityProfile {S : Type*} [Fintype S] :
    Convex ℝ {x : GraphonStateL2 S | IsStateDensityProfile x} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, isStateDensityProfile_iff_lp] at hx hy ⊢
  refine ⟨fun s ↦ ?_, by rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hab, one_smul]⟩
  rw [unitIocL2_nonneg_iff_inner]; intro g hg
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha ((unitIocL2_nonneg_iff_inner (x s)).mp (hx.1 s) g hg))
    (mul_nonneg hb ((unitIocL2_nonneg_iff_inner (y s)).mp (hy.1 s) g hg))

/-- For `0 < N`, the step embedding `stateStepL2 X` of a nonnegative row-stochastic array `X`
belongs to the state-density simplex. -/
theorem isStateDensityProfile_stateStepL2 {S : Type*} [Fintype S] {N : ℕ} (hN : 0 < N)
    {X : Fin N → S → ℝ} (hnn : ∀ k s, 0 ≤ X k s) (hsum : ∀ k, ∑ s : S, X k s = 1) :
    IsStateDensityProfile (stateStepL2 X) := by
  rw [isStateDensityProfile_iff]; refine ⟨fun s ↦ ?_, ?_⟩
  · filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_vecStepL2 (fun k ↦ X k s)] with u hu hcoe
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
    rw [stateStepL2_apply, hcoe, vecStepFun_apply_of_mem _ hk]; exact hnn k s
  · filter_upwards [ae_mem_Ioc_unitIocMeasure,
      ae_all_iff.mpr fun s : S ↦ coeFn_vecStepL2 (fun k ↦ X k s)] with u hu hcoe
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
    have hpt : ∀ s : S, stateStepL2 X s u = X k s := fun s ↦ by
      rw [stateStepL2_apply, hcoe s, vecStepFun_apply_of_mem _ hk]
    simp_rw [hpt]; exact hsum k

/-- For `0 < N`, every discrete particle configuration embedding `configStepL2 σ` belongs to the
state-density simplex. -/
theorem isStateDensityProfile_configStepL2 {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (hN : 0 < N) (σ : Fin N → S) : IsStateDensityProfile (configStepL2 σ) := by
  rw [configStepL2_def]
  exact isStateDensityProfile_stateStepL2 hN (configIndicator_nonneg σ)
    (sum_configIndicator_eq_one σ)

/-- Line segments `x₀ + θ • (x₁ - x₀)` (`θ ∈ [0, 1]`) between state-density profiles stay in the
state-density simplex. -/
theorem isStateDensityProfile_line_segment {S : Type*} [Fintype S]
    {x₀ x₁ : GraphonStateL2 S} (hx₀ : IsStateDensityProfile x₀) (hx₁ : IsStateDensityProfile x₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsStateDensityProfile (x₀ + θ • (x₁ - x₀)) := by
  rw [show x₀ + θ • (x₁ - x₀) = (1 - θ) • x₀ + θ • x₁ by module]
  exact convex_setOf_isStateDensityProfile hx₀ hx₁ (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)

/-- Single-particle jump segments `configStepL2 σ + θ • stateStepL2 (basisStepState k s' - ...)`
(`θ ∈ [0, 1]`, `0 < N`) lie inside `IsStateDensityProfile`. -/
theorem isStateDensityProfile_configStepL2_jump_segment {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) (σ : Fin N → S) (k : Fin N) (s' : S)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsStateDensityProfile
      (configStepL2 σ + θ • stateStepL2 (basisStepState k s' - basisStepState k (σ k))) := by
  rw [show stateStepL2 (basisStepState k s' - basisStepState k (σ k)) =
    configStepL2 (Function.update σ k s') - configStepL2 σ by
      rw [configStepL2_update, add_sub_cancel_left]]
  exact isStateDensityProfile_line_segment (isStateDensityProfile_configStepL2 hN σ)
    (isStateDensityProfile_configStepL2 hN (Function.update σ k s')) hθ

/-! ### 2. Smooth Globally Lipschitz Hilbert-Space Cutoff `smoothCutoffDrift` -/

/-- Smooth radial cutoff of `graphonDrift` on `GraphonStateL2 S` equal to `graphonDrift` on
`{x | ‖x‖ ≤ 2}` and vanishing on `{x | 3 ≤ ‖x‖}`. -/
def smoothCutoffDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) : GraphonStateL2 S :=
  Real.smoothTransition ((9 - ‖x‖ ^ 2) / 5) • graphonDrift rUni rPair G x

/-- Definitional equality for `smoothCutoffDrift`. -/
lemma smoothCutoffDrift_def {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    smoothCutoffDrift rUni rPair G =
      fun x ↦ Real.smoothTransition ((9 - ‖x‖ ^ 2) / 5) • graphonDrift rUni rPair G x := by rfl

/-- Evaluation of `smoothCutoffDrift`. -/
@[simp, grind =]
lemma smoothCutoffDrift_apply {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) :
    smoothCutoffDrift rUni rPair G x =
      Real.smoothTransition ((9 - ‖x‖ ^ 2) / 5) • graphonDrift rUni rPair G x := by rfl

/-- `smoothCutoffDrift` agrees identically with `graphonDrift` whenever `‖x‖ ≤ 2`. -/
theorem smoothCutoffDrift_eq_graphonDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {x : GraphonStateL2 S} (hx : ‖x‖ ≤ 2) :
    smoothCutoffDrift rUni rPair G x = graphonDrift rUni rPair G x := by
  rw [smoothCutoffDrift_apply, Real.smoothTransition.one_of_one_le, one_smul]
  nlinarith [norm_nonneg x]

/-- `smoothCutoffDrift` vanishes identically whenever `3 ≤ ‖x‖`. -/
theorem smoothCutoffDrift_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {x : GraphonStateL2 S} (hx : 3 ≤ ‖x‖) :
    smoothCutoffDrift rUni rPair G x = 0 := by
  rw [smoothCutoffDrift_apply, Real.smoothTransition.zero_of_nonpos, zero_smul]
  nlinarith

/-- `smoothCutoffDrift` is `C^∞` on the Hilbert space `GraphonStateL2 S`. -/
theorem contDiff_smoothCutoffDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (smoothCutoffDrift rUni rPair G) :=
  (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 5)).smul
      (contDiff_graphonDrift rUni rPair G))

private lemma exists_norm_iteratedFDeriv_smoothCutoffDrift_le {S : Type*} [Fintype S]
    [DecidableEq S] (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ∃ M ≥ 0, ∀ x : GraphonStateL2 S,
      ‖iteratedFDeriv ℝ k (smoothCutoffDrift rUni rPair G) x‖ ≤ M := by
  let E := GraphonStateL2 S
  let q : E → ℝ := fun x ↦ (9 - ‖x‖ ^ 2) / 5
  let χ : E → ℝ := Real.smoothTransition ∘ q
  let F : E → E := graphonDrift rUni rPair G
  have hq : ContDiff ℝ (∞ : ℕ∞ω) q := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 5
  have hg : ContDiff ℝ (∞ : ℕ∞ω) Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hχ : ContDiff ℝ (∞ : ℕ∞ω) χ := hg.comp hq
  have hF : ContDiff ℝ (∞ : ℕ∞ω) F := contDiff_graphonDrift rUni rPair G
  have hgc (i : ℕ) : Continuous (fun t ↦ ‖iteratedFDeriv ℝ i Real.smoothTransition t‖) :=
    (hg.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 2) (hgc 0).continuousOn
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 2) (hgc 1).continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 2) (hgc 2).continuousOn
  set C := max (max C₀ 0) (max C₁ C₂)
  have hC_nn : 0 ≤ C := (le_max_right C₀ 0).trans (le_max_left _ _)
  have hinner_norm : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg u)) fun v ↦ by
        simpa [one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm u v
  have hq_deriv : ∀ i, 1 ≤ i → i ≤ 2 → ∀ x : E, ‖x‖ ≤ 3 →
      ‖iteratedFDeriv ℝ i q x‖ ≤ (2 : ℝ) ^ i := by
    intro i hi1 hi2 x hx
    have hf1 : fderiv ℝ q = fun y : E ↦ (-2 / 5 : ℝ) • innerSL ℝ y := by
      funext y
      have hd : HasFDerivAt (fun z : E ↦ (5 : ℝ)⁻¹ • (9 - ‖z‖ ^ 2))
          ((5 : ℝ)⁻¹ • (0 - (2 : ℕ) • innerSL ℝ y)) y :=
        ((hasFDerivAt_const (9 : ℝ) y).sub (hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_smul
          (5 : ℝ)⁻¹
      have hq_eq : q = fun z : E ↦ (5 : ℝ)⁻¹ • (9 - ‖z‖ ^ 2) := by
        funext z; simp [q, div_eq_inv_mul, smul_eq_mul]
      rw [hq_eq, hd.fderiv]; module
    interval_cases i
    · rw [norm_iteratedFDeriv_one, hf1, norm_smul]; norm_num
      have hle := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).le_opNorm x
      linarith [mul_le_mul_of_nonneg_right hinner_norm (norm_nonneg x)]
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hf1]
      have hd2 : fderiv ℝ (fun y : E ↦ (-2 / 5 : ℝ) • innerSL ℝ y) x =
          (-2 / 5 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) :=
        (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt).const_smul (-2 / 5 : ℝ)).fderiv
      rw [hd2, norm_smul]; norm_num; linarith
  have hχ_bound : ∀ i ≤ 2, ∀ x : E, ‖x‖ ≤ 3 → ‖iteratedFDeriv ℝ i χ x‖ ≤ 8 * C := by
    intro i hi x hx
    have hsq : ‖x‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg x]
    have hsq0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hqx : q x ∈ Set.Icc (0 : ℝ) 2 := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [norm_iteratedFDeriv_zero]
      have h0 : ‖Real.smoothTransition (q x)‖ ≤ C := by
        have hb := hC₀ (Set.mem_image_of_mem _ hqx)
        rw [norm_iteratedFDeriv_zero] at hb
        exact hb.trans ((le_max_left C₀ 0).trans (le_max_left _ _))
      change ‖Real.smoothTransition (q x)‖ ≤ 8 * C
      linarith
    · refine (norm_iteratedFDeriv_comp_le hg hq (by simp) x (C := C)
        (fun j hj ↦ by
          have hj2 := hj.trans hi; interval_cases j
          · exact (hC₀ (Set.mem_image_of_mem _ hqx)).trans
              ((le_max_left C₀ 0).trans (le_max_left _ _))
          · exact (hC₁ (Set.mem_image_of_mem _ hqx)).trans
              ((le_max_left C₁ C₂).trans (le_max_right _ _))
          · exact (hC₂ (Set.mem_image_of_mem _ hqx)).trans
              ((le_max_right C₁ C₂).trans (le_max_right _ _)))
        (fun j hj1 hj2 ↦ hq_deriv j hj1 (hj2.trans hi) x hx)).trans ?_
      have hi1 : i = 1 ∨ i = 2 := by omega
      rcases hi1 with rfl | rfl <;> [norm_num; norm_num] <;> linarith
  let L := graphonUniCLM rUni
  let B := graphonPairBilin rPair G
  set B_F : ℝ := 3 * ‖L‖ + 11 * ‖B‖
  have hB_F_nn : 0 ≤ B_F := by positivity
  have hF_bound : ∀ j ≤ 2, ∀ x : E, ‖x‖ ≤ 3 → ‖iteratedFDeriv ℝ j F x‖ ≤ B_F := by
    intro j hj x hx
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]; dsimp [F]
      rw [graphonDrift_apply]
      have h1 : ‖L x‖ ≤ 3 * ‖L‖ := by
        nlinarith [L.le_opNorm x, norm_nonneg L]
      have h2 : ‖B x x‖ ≤ 9 * ‖B‖ := by
        have hb := B.le_opNorm₂ x x
        have hsq : ‖x‖ * ‖x‖ ≤ 9 := by nlinarith [norm_nonneg x]
        nlinarith [norm_nonneg B]
      linarith [norm_add_le (L x) (B x x), norm_nonneg B]
    · rw [norm_iteratedFDeriv_one]; dsimp [F]; rw [fderiv_graphonDrift]
      have hop : ‖graphonDriftDerivCLM rUni rPair G x‖ ≤ ‖L‖ + 2 * ‖B‖ * ‖x‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          rw [graphonDriftDerivCLM_apply]
          have htri : ‖L w + B w x + B x w‖ ≤ ‖L w‖ + ‖B w x‖ + ‖B x w‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          nlinarith [L.le_opNorm w, B.le_opNorm₂ w x, B.le_opNorm₂ x w, norm_nonneg w]
      nlinarith [norm_nonneg L, norm_nonneg B]
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have hf1 : fderiv ℝ F = fun y ↦ L + (B.flip + B) y := by
        funext y; dsimp [F]; rw [fderiv_graphonDrift, graphonDriftDerivCLM_def, add_assoc]; rfl
      rw [hf1, (((B.flip + B).hasFDerivAt).const_add L).fderiv]
      have hflip : ‖B.flip‖ ≤ ‖B‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
            (B.le_opNorm₂ v u).trans_eq (by ring)
      linarith [norm_add_le B.flip B, norm_nonneg L, norm_nonneg B]
  refine ⟨32 * C * B_F, by positivity, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ 3 with hx | hx
  · refine (norm_iteratedFDeriv_smul_le hχ hF x (n := k) (by simp)).trans ?_
    have hχ0 : |χ x| ≤ 8 * C := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hχ_bound 0 (by omega) x hx
    have hχ1 : ‖fderiv ℝ χ x‖ ≤ 8 * C := by
      simpa only [norm_iteratedFDeriv_one] using hχ_bound 1 (by omega) x hx
    have hχ2 : ‖iteratedFDeriv ℝ 2 χ x‖ ≤ 8 * C := hχ_bound 2 (by omega) x hx
    have hF0 := hF_bound 0 (by omega) x hx
    have hF1 := hF_bound 1 (by omega) x hx
    have hF2 := hF_bound 2 (by omega) x hx
    interval_cases k
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.choose]
      nlinarith [abs_nonneg (χ x), norm_nonneg (fderiv ℝ χ x),
        norm_nonneg (iteratedFDeriv ℝ 0 F x), norm_nonneg (iteratedFDeriv ℝ 1 F x)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.choose]
      nlinarith [abs_nonneg (χ x), norm_nonneg (fderiv ℝ χ x),
        norm_nonneg (iteratedFDeriv ℝ 2 χ x), norm_nonneg (iteratedFDeriv ℝ 0 F x),
        norm_nonneg (iteratedFDeriv ℝ 1 F x), norm_nonneg (iteratedFDeriv ℝ 2 F x)]
  · have hev : smoothCutoffDrift rUni rPair G =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact smoothCutoffDrift_eq_zero rUni rPair G hy.le
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds,
      show (0 : E → E) = fun _ ↦ 0 from rfl,
      iteratedFDeriv_const_of_ne (by omega) (0 : E), Pi.zero_apply, norm_zero]
    positivity

/-- Global operator-norm bound on `fderiv ℝ (smoothCutoffDrift rUni rPair G)`. -/
theorem exists_norm_fderiv_smoothCutoffDrift_le {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    ∃ K ≥ 0, ∀ x : GraphonStateL2 S, ‖fderiv ℝ (smoothCutoffDrift rUni rPair G) x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_norm_iteratedFDeriv_smoothCutoffDrift_le rUni rPair G (k := 1) le_rfl (by omega)
  exact ⟨K, hK0, fun x ↦ by simpa only [norm_iteratedFDeriv_one] using hK x⟩

/-- Global Lipschitz continuity of `smoothCutoffDrift` on `GraphonStateL2 S`. -/
theorem exists_lipschitz_smoothCutoffDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    ∃ K ≥ 0, ∀ x y : GraphonStateL2 S,
      ‖smoothCutoffDrift rUni rPair G x - smoothCutoffDrift rUni rPair G y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_smoothCutoffDrift_le rUni rPair G
  exact ⟨K, hK0, fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_smoothCutoffDrift rUni rPair G).differentiable (by simp) z)
    (fun z _ ↦ hK z) (Set.mem_univ y) (Set.mem_univ x)⟩

/-- Global operator-norm bound on `iteratedFDeriv ℝ 2 (smoothCutoffDrift rUni rPair G)`. -/
theorem exists_norm_iteratedFDeriv_two_smoothCutoffDrift_le {S : Type*} [Fintype S]
    [DecidableEq S] (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    ∃ M₂ ≥ 0, ∀ x : GraphonStateL2 S,
      ‖iteratedFDeriv ℝ 2 (smoothCutoffDrift rUni rPair G) x‖ ≤ M₂ :=
  exists_norm_iteratedFDeriv_smoothCutoffDrift_le rUni rPair G (k := 2) (by omega) le_rfl

/-! ### 3. Graphon Mean-Field Flow `graphonODE` and Simplex Invariance -/

/-- Global-in-time graphon mean-field flow `Φ(t, x₀)` on `GraphonStateL2 S`, defined as the
global ODE flow of `smoothCutoffDrift` starting at time `0`. -/
def graphonODE {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (t : ℝ) (x₀ : GraphonStateL2 S) : GraphonStateL2 S :=
  ODE.nonautFlowGlobal (fun _ ↦ smoothCutoffDrift rUni rPair G) 0 x₀ t

/-- Definitional equality for `graphonODE`. -/
lemma graphonODE_def {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (t : ℝ) (x₀ : GraphonStateL2 S) :
    graphonODE rUni rPair G t x₀ =
      ODE.nonautFlowGlobal (fun _ ↦ smoothCutoffDrift rUni rPair G) 0 x₀ t := by rfl

/-- Initial condition `graphonODE rUni rPair G 0 x₀ = x₀`. -/
@[simp, grind =]
theorem graphonODE_zero {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x₀ : GraphonStateL2 S) :
    graphonODE rUni rPair G 0 x₀ = x₀ :=
  ODE.nonautFlowGlobal_init _ 0 x₀

private lemma continuous_uncurry_smoothCutoffDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    Continuous (Function.uncurry fun _ : ℝ ↦ smoothCutoffDrift rUni rPair G) :=
  ((contDiff_smoothCutoffDrift rUni rPair G).continuous).comp continuous_snd

private lemma continuousOn_uncurry_smoothCutoffDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (s : Set (ℝ × GraphonStateL2 S)) :
    ContinuousOn (Function.uncurry fun _ : ℝ ↦ smoothCutoffDrift rUni rPair G) s :=
  (continuous_uncurry_smoothCutoffDrift rUni rPair G).continuousOn

/-- Time derivative of `graphonODE` with respect to `smoothCutoffDrift` for all `t : ℝ`. -/
theorem hasDerivAt_graphonODE_cutoff {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x₀ : GraphonStateL2 S) (t : ℝ) :
    HasDerivAt (fun τ ↦ graphonODE rUni rPair G τ x₀)
      (smoothCutoffDrift rUni rPair G (graphonODE rUni rPair G t x₀)) t := by
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  exact ODE.hasDerivAt_nonautFlowGlobal (continuous_uncurry_smoothCutoffDrift rUni rPair G)
    (fun _ ↦ hK) 0 x₀ t

/-- Autonomous semigroup (flow group) property of `graphonODE` for all `t, s : ℝ`. -/
theorem graphonODE_add {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (t s : ℝ) (x₀ : GraphonStateL2 S) :
    graphonODE rUni rPair G (t + s) x₀ =
      graphonODE rUni rPair G t (graphonODE rUni rPair G s x₀) := by
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_smoothCutoffDrift rUni rPair G)
    (fun _ ↦ hK) (t₀ := 0) (x₀ := graphonODE rUni rPair G s x₀)
    (γ := fun τ ↦ graphonODE rUni rPair G (τ + s) x₀) (by simp)
    (fun τ ↦ by
      have hd := (hasDerivAt_graphonODE_cutoff rUni rPair G x₀ (τ + s)).scomp τ
        ((hasDerivAt_id τ).add_const s)
      simpa only [Function.comp_def, id_eq, one_smul] using hd) t

private lemma abs_integral_unitIocMeasure_le_of_ae {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ᵐ v ∂unitIocMeasure, |g v| ≤ B) : |∫ v, g v ∂unitIocMeasure| ≤ B := by
  by_cases hint : Integrable g unitIocMeasure
  · exact abs_integral_le_integral_abs.trans
      ((integral_mono_ae hint.abs (integrable_const B) hg).trans_eq (by simp))
  · rw [integral_undef hint, abs_zero]; exact hB

private lemma isBoundedKernelOnIoc_pair_mul_local {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (s s' sl : S) :
    IsBoundedKernelOnIoc (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) := by
  rcases (isBoundedRates_iff C_R rUni rPair).mp hR with ⟨hC, _, hmPair, _, hbPair⟩
  rcases (isBoundedKernelOnIoc_def G).mp hG with ⟨hGm, C_G, hCG, hGb⟩
  have hm : AEStronglyMeasurable
      (Function.uncurry (fun u v ↦ continuumPairMatrix rPair u v s s' sl))
      (unitIocMeasure.prod unitIocMeasure) := by
    have heq : Function.uncurry (fun u v ↦ continuumPairMatrix rPair u v s s' sl) =
        if s' = s then fun p : ℝ × ℝ ↦ -∑ st ∈ Finset.univ.erase s, rPair p.1 p.2 s st sl
        else Function.uncurry (fun u v ↦ rPair u v s' s sl) := by
      ext ⟨u, v⟩; simp only [Function.uncurry_apply_pair, continuumPairMatrix_apply]
      split_ifs <;> rfl
    rw [heq]; split_ifs
    · exact (Finset.aestronglyMeasurable_fun_sum _ fun st _ ↦ hmPair s st sl).neg
    · exact hmPair s' s sl
  refine ⟨hm.mul hGm, ((Fintype.card S : ℝ) * C_R + C_R) * C_G, by positivity, fun u hu v hv ↦ ?_⟩
  rw [abs_mul]; refine mul_le_mul ?_ (hGb u hu v hv) (abs_nonneg _) (by positivity)
  have hcard : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  simp only [continuumPairMatrix_apply]; split_ifs
  · rw [abs_neg]
    have hsum : |∑ st ∈ Finset.univ.erase s, rPair u v s st sl| ≤
        ((Finset.univ.erase s).card : ℝ) * C_R :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        simpa only [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hbPair s st sl u hu v hv
    linarith [mul_le_mul_of_nonneg_right hcard hC]
  · linarith [hbPair s' s sl u hu v hv, mul_nonneg (Nat.cast_nonneg (Fintype.card S)) hC]

private lemma shifted_drift_mem_simplex {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) {x : GraphonStateL2 S}
    (hx : IsStateDensityProfile x) :
    let M : ℝ := 2 * (Fintype.card S : ℝ) * C_R + 1
    IsStateDensityProfile (M⁻¹ • (graphonDrift rUni rPair G x + M • x)) := by
  intro M
  rcases (isBoundedRates_iff C_R rUni rPair).mp hR with ⟨hC, _, _, hbUni, hbPair⟩
  rcases (isNonnegRates_iff rUni rPair).mp hNN with ⟨hnnUni, hnnPair⟩
  have hG_mem := ((isWeightGraphon_def G).mp hG).2
  have hM : 0 < M := by dsimp [M]; positivity
  have hGb := hG.isBoundedKernelOnIoc
  have hK := isBoundedKernelOnIoc_pair_mul_local hR hGb
  rw [isStateDensityProfile_iff] at hx ⊢
  refine ⟨fun s ↦ ?_, ?_⟩
  · filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_graphonDrift hR hGb x s,
      Lp.coeFn_smul M⁻¹ (graphonDrift rUni rPair G x s + M • x s),
      Lp.coeFn_add (graphonDrift rUni rPair G x s) (M • x s),
      Lp.coeFn_smul M (x s), ae_all_iff.mpr hx.1] with u hu hdr hsm ha hsmM hnn
    rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, hsm, Pi.smul_apply, smul_eq_mul, ha,
      Pi.add_apply, hdr, hsmM, Pi.smul_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr hM.le) ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hoff_uni : 0 ≤ ∑ s' ∈ Finset.univ.erase s, continuumUniMatrix rUni u s s' * x s' u :=
      Finset.sum_nonneg fun s' hs' ↦ by
        have hne := Finset.ne_of_mem_erase hs'
        simp only [continuumUniMatrix_apply, hne, ↓reduceIte]
        exact mul_nonneg (hnnUni s' s hne u hu) (hnn s')
    have hoff_pair : 0 ≤ ∑ s' ∈ Finset.univ.erase s, x s' u * ∫ v,
        (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v) ∂unitIocMeasure :=
      Finset.sum_nonneg fun s' hs' ↦ by
        have hne := Finset.ne_of_mem_erase hs'
        refine mul_nonneg (hnn s') (integral_nonneg_of_ae ?_)
        filter_upwards [ae_mem_Ioc_unitIocMeasure, ae_all_iff.mpr hx.1] with v hv hnnv
        exact Finset.sum_nonneg fun sl _ ↦ by
          simp only [continuumPairMatrix_apply, hne, ↓reduceIte]
          exact mul_nonneg (mul_nonneg (hnnPair s' s sl hne u hu v hv)
            (hG_mem u hu v hv).1) (hnnv sl)
    have hcard : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    have hdiag_uni : -(Fintype.card S : ℝ) * C_R ≤ continuumUniMatrix rUni u s s := by
      have habs : |continuumUniMatrix rUni u s s| ≤ (Fintype.card S : ℝ) * C_R := by
        simp only [continuumUniMatrix_apply, ↓reduceIte, abs_neg]
        exact ((Finset.abs_sum_le_sum_abs _ _).trans <| by
          simpa only [nsmul_eq_mul] using
            Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hbUni s st u hu).trans
          (mul_le_mul_of_nonneg_right hcard hC)
      linarith [abs_le.mp habs]
    have hdiag_pair : -(Fintype.card S : ℝ) * C_R ≤
        ∫ v, (∑ sl : S, continuumPairMatrix rPair u v s s sl * G u v * x sl v) ∂unitIocMeasure := by
      have habs : |∫ v, (∑ sl : S, continuumPairMatrix rPair u v s s sl * G u v * x sl v)
          ∂unitIocMeasure| ≤ (Fintype.card S : ℝ) * C_R := by
        refine abs_integral_unitIocMeasure_le_of_ae (by positivity) ?_
        filter_upwards [ae_mem_Ioc_unitIocMeasure, ae_all_iff.mpr hx.1, hx.2] with v hv hnnv hsumv
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ sl : S, |continuumPairMatrix rPair u v s s sl * G u v * x sl v|
            ≤ ∑ sl : S, ((Fintype.card S : ℝ) * C_R) * x sl v := Finset.sum_le_sum fun sl _ ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (hnnv sl)]
              have hp : |continuumPairMatrix rPair u v s s sl| ≤ (Fintype.card S : ℝ) * C_R := by
                simp only [continuumPairMatrix_apply, ↓reduceIte, abs_neg]
                exact ((Finset.abs_sum_le_sum_abs _ _).trans <| by
                  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ C_R
                    fun st _ ↦ hbPair s st sl u hu v hv).trans
                  (mul_le_mul_of_nonneg_right hcard hC)
              have hg1 : |G u v| ≤ 1 :=
                abs_le.mpr ⟨by linarith [(hG_mem u hu v hv).1], (hG_mem u hu v hv).2⟩
              exact mul_le_mul_of_nonneg_right
                ((mul_le_mul hp hg1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)) (hnnv sl)
          _ = (Fintype.card S : ℝ) * C_R := by rw [← Finset.mul_sum, hsumv, mul_one]
      linarith [abs_le.mp habs]
    have hdiag_tot : 0 ≤ continuumUniMatrix rUni u s s * x s u +
        x s u * (∫ v, (∑ sl : S, continuumPairMatrix rPair u v s s sl * G u v * x sl v)
          ∂unitIocMeasure) + M * x s u := by
      rw [show continuumUniMatrix rUni u s s * x s u +
          x s u * (∫ v, (∑ sl : S, continuumPairMatrix rPair u v s s sl * G u v * x sl v)
            ∂unitIocMeasure) + M * x s u =
          (continuumUniMatrix rUni u s s +
            (∫ v, (∑ sl : S, continuumPairMatrix rPair u v s s sl * G u v * x sl v)
              ∂unitIocMeasure) + M) * x s u by ring]
      exact mul_nonneg (by dsimp [M]; linarith) (hnn s)
    linarith
  · filter_upwards [hx.2, ae_all_iff.mpr fun s ↦ coeFn_graphonDrift hR hGb x s,
      ae_all_iff.mpr fun s ↦ Lp.coeFn_smul M⁻¹ (graphonDrift rUni rPair G x s + M • x s),
      ae_all_iff.mpr fun s ↦ Lp.coeFn_add (graphonDrift rUni rPair G x s) (M • x s),
      ae_all_iff.mpr fun s ↦ Lp.coeFn_smul M (x s),
      ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun s' ↦ ae_all_iff.mpr fun sl ↦
        ae_integrable_kernel_mul _ (hK s s' sl) (x sl)] with u hsum hdr hsm ha hsmM hint
    have hpt : ∀ s : S, (M⁻¹ • (graphonDrift rUni rPair G x + M • x)) s u =
        M⁻¹ * (graphonDrift rUni rPair G x s u + M * x s u) := fun s ↦ by
      rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, hsm s, Pi.smul_apply, smul_eq_mul,
        ha s, Pi.add_apply, hsmM s, Pi.smul_apply, smul_eq_mul]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
    have hdr_sum : ∑ s : S, graphonDrift rUni rPair G x s u = 0 := by
      simp_rw [hdr, Finset.sum_add_distrib]
      have h1 : ∑ s : S, ∑ s' : S, continuumUniMatrix rUni u s s' * x s' u = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun s' _ ↦ by
          rw [← Finset.sum_mul, sum_continuumUniMatrix_left, zero_mul]
      have h2 : ∑ s : S, ∑ s' : S, x s' u * ∫ v,
          (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v)
            ∂unitIocMeasure = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        rw [← Finset.mul_sum]
        have hswap : (∑ s : S, ∫ v,
            (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v) ∂unitIocMeasure) =
            ∑ sl : S, ∫ v, (∑ s : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v)
              ∂unitIocMeasure := by
          simp_rw [integral_finsetSum Finset.univ fun sl _ ↦ hint _ s' sl]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun sl _ ↦
            (integral_finsetSum Finset.univ fun s _ ↦ hint s s' sl).symm
        rw [hswap]
        have h0_sum : (∑ sl : S, ∫ v,
            (∑ s : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v) ∂unitIocMeasure) =
            0 := Finset.sum_eq_zero fun sl _ ↦ by
          have hz : (fun v ↦ ∑ s : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v) =
              fun _ ↦ 0 := by
            ext v; simp_rw [mul_assoc, ← Finset.sum_mul, sum_continuumPairMatrix_left, zero_mul]
          rw [hz, integral_zero]
        rw [h0_sum, mul_zero]
      rw [h1, h2, add_zero]
    rw [hdr_sum, zero_add, inv_mul_cancel₀ hM.ne']

/-- **Forward invariance of the state-density simplex**: under bounded nonnegative continuum rates
and a weight graphon `G`, `graphonODE` preserves `IsStateDensityProfile` for all `t ≥ 0`. -/
theorem isStateDensityProfile_graphonODE {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x₀ : GraphonStateL2 S} (hx₀ : IsStateDensityProfile x₀) {t : ℝ} (ht : 0 ≤ t) :
    IsStateDensityProfile (graphonODE rUni rPair G t x₀) := by
  let E := GraphonStateL2 S
  let Δ : Set E := {x | IsStateDensityProfile x}
  have : CompleteSpace Δ := isClosed_setOf_isStateDensityProfile.completeSpace_coe
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  set M : ℝ := 2 * (Fintype.card S : ℝ) * C_R + 1
  have hM : 0 < M := by dsimp [M]; positivity
  set L_F : ℝ := driftLipschitzConst S C_R G
  have hLF_nn : 0 ≤ L_F := by
    have := kernelL2OpNorm_nonneg G; dsimp [L_F]; rw [driftLipschitzConst_def]; positivity
  let G_pos : E → E := fun x ↦ graphonDrift rUni rPair G x + M • x
  have hG_lip : ∀ x ∈ Δ, ∀ y ∈ Δ, ‖G_pos x - G_pos y‖ ≤ (L_F + M) * ‖x - y‖ := by
    intro x hx y hy
    have hsub : G_pos x - G_pos y =
        (graphonDrift rUni rPair G x - graphonDrift rUni rPair G y) + M • (x - y) := by
      simp only [G_pos, smul_sub]; abel
    rw [hsub]
    have hd := drift_lipschitz hR hG hy.norm_le_one hx.ae_abs_le_one
    rw [← driftLipschitzConst_def] at hd
    have hsm : ‖M • (x - y)‖ = M * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hM.le]
    linarith [norm_add_le (graphonDrift rUni rPair G x - graphonDrift rUni rPair G y) (M • (x - y))]
  have hG_cont : ContinuousOn G_pos Δ := fun x hx ↦
    Metric.continuousWithinAt_iff.mpr fun ε hε ↦
      ⟨ε / (L_F + M), div_pos hε (by positivity), fun y hy hd ↦ by
        rw [dist_eq_norm] at hd ⊢
        exact (hG_lip y hy x hx).trans_lt ((mul_lt_mul_of_pos_left hd (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity)))⟩
  set δ : ℝ := 1 / (2 * (L_F + M) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : ∀ z : E, z ∈ Δ → ∀ s ∈ Set.Icc (0 : ℝ) δ,
      graphonODE rUni rPair G s z ∈ Δ := by
    intro z hz
    let valOp (γ : C(Set.Icc (0 : ℝ) δ, Δ)) (s : ℝ) : E :=
      Real.exp (-M * s) • (z + ∫ r in (0 : ℝ)..s,
        Real.exp (M * r) • G_pos (γ (Set.projIcc 0 δ hδ.le r)).1)
    have hcont_int (γ : C(Set.Icc (0 : ℝ) δ, Δ)) :
        Continuous (fun r : ℝ ↦ Real.exp (M * r) • G_pos (γ (Set.projIcc 0 δ hδ.le r)).1) :=
      (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (M * r)).smul
        (hG_cont.comp_continuous
          (continuous_subtype_val.comp (γ.continuous.comp (continuous_projIcc (h := hδ.le))))
          fun r ↦ (γ (Set.projIcc 0 δ hδ.le r)).2)
    have hval_cont (γ : C(Set.Icc (0 : ℝ) δ, Δ)) : Continuous (valOp γ) :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-M * s)).smul (continuous_const.add
        (intervalIntegral.continuous_primitive
          (fun a b ↦ (hcont_int γ).intervalIntegrable a b) 0))
    have hval_mem (γ : C(Set.Icc (0 : ℝ) δ, Δ)) (s : Set.Icc (0 : ℝ) δ) : valOp γ s ∈ Δ := by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hshift (r : ℝ) : IsStateDensityProfile
          (M⁻¹ • G_pos (γ (Set.projIcc 0 δ hδ.le r)).1) :=
        shifted_drift_mem_simplex hR hNN hG (γ (Set.projIcc 0 δ hδ.le r)).2
      rw [Set.mem_ofPred_eq, isStateDensityProfile_iff_lp]
      refine ⟨fun s₀ ↦ ?_, ?_⟩
      · rw [unitIocL2_nonneg_iff_inner]; intro g hg
        let ℓ : E →L[ℝ] ℝ := (innerSL ℝ g).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : S ↦ UnitIocL2) s₀)
        change 0 ≤ ℓ (valOp γ s)
        simp only [valOp, map_smul, map_add, smul_eq_mul]
        rw [← ℓ.intervalIntegral_comp_comm ((hcont_int γ).intervalIntegrable 0 s)]
        refine mul_nonneg (Real.exp_pos _).le (add_nonneg ?_
          (intervalIntegral.integral_nonneg hs0 fun r _ ↦ ?_))
        · exact (unitIocL2_nonneg_iff_inner (z s₀)).mp
            (((isStateDensityProfile_iff_lp z).mp hz).1 s₀) g hg
        · rw [map_smul, smul_eq_mul]
          refine mul_nonneg (Real.exp_pos _).le ?_
          have hnn_M := (unitIocL2_nonneg_iff_inner _).mp
            (((isStateDensityProfile_iff_lp _).mp (hshift r)).1 s₀) g hg
          change 0 ≤ inner ℝ g ((M⁻¹ • G_pos (γ (Set.projIcc 0 δ hδ.le r)).1) s₀) at hnn_M
          rw [PiLp.smul_apply, real_inner_smul_right] at hnn_M
          exact nonneg_of_mul_nonneg_right hnn_M (inv_pos.mpr hM)
      · simp only [valOp, map_smul, map_add]
        rw [((isStateDensityProfile_iff_lp z).mp hz).2,
          ← (sumStateCLM S).intervalIntegral_comp_comm ((hcont_int γ).intervalIntegrable 0 s)]
        have hint_eq : ∫ r in (0 : ℝ)..(s : ℝ),
            sumStateCLM S (Real.exp (M * r) • G_pos (γ (Set.projIcc 0 δ hδ.le r)).1) =
            (∫ r in (0 : ℝ)..(s : ℝ), M * Real.exp (M * r)) • oneUnitIocL2 := by
          rw [← intervalIntegral.integral_smul_const]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          have hs_eq := ((isStateDensityProfile_iff_lp _).mp (hshift r)).2
          rw [map_smul] at hs_eq
          have hG_sum : sumStateCLM S (G_pos (γ (Set.projIcc 0 δ hδ.le r)).1) =
              M • oneUnitIocL2 := by
            rw [← hs_eq, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
          rw [map_smul, hG_sum, smul_smul, mul_comm]
        have hftc : ∫ r in (0 : ℝ)..(s : ℝ), M * Real.exp (M * r) =
            Real.exp (M * (s : ℝ)) - 1 := by
          have hd : ∀ r ∈ Set.uIcc (0 : ℝ) (s : ℝ),
              HasDerivAt (fun τ ↦ Real.exp (M * τ)) (M * Real.exp (M * r)) r := fun r _ ↦ by
            simpa [mul_comm] using ((hasDerivAt_id r).const_mul M).exp
          simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun r ↦ M * Real.exp (M * r)).intervalIntegrable 0 s)
        have hlin : oneUnitIocL2 + (Real.exp (M * (s : ℝ)) - 1) • oneUnitIocL2 =
            Real.exp (M * (s : ℝ)) • oneUnitIocL2 := by module
        rw [hint_eq, hftc, hlin, smul_smul, ← Real.exp_add]
        ring_nf; rw [Real.exp_zero, one_smul]
    let Φ_op (γ : C(Set.Icc (0 : ℝ) δ, Δ)) : C(Set.Icc (0 : ℝ) δ, Δ) :=
      ⟨fun s ↦ ⟨valOp γ s, hval_mem γ s⟩,
        ((hval_cont γ).comp continuous_subtype_val).subtype_mk fun s ↦ hval_mem γ s⟩
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ_op := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_⟩
      rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ContinuousMap.dist_le (by positivity)]
      intro s; rw [Subtype.dist_eq, dist_eq_norm]
      change ‖valOp γ₁ s - valOp γ₂ s‖ ≤ _
      simp only [valOp, ← smul_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub ((hcont_int γ₁).intervalIntegrable 0 s)
          ((hcont_int γ₂).intervalIntegrable 0 s),
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : ∀ r ∈ Set.Ioc (0 : ℝ) (s : ℝ),
          ‖Real.exp (M * r) • (G_pos (γ₁ (Set.projIcc 0 δ hδ.le r)).1 -
            G_pos (γ₂ (Set.projIcc 0 δ hδ.le r)).1)‖ ≤
            Real.exp (M * (s : ℝ)) * ((L_F + M) * dist γ₁ γ₂) := fun r hr ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hM.le)) ?_
          (norm_nonneg _) (Real.exp_pos _).le
        exact (hG_lip _ (γ₁ _).2 _ (γ₂ _).2).trans (mul_le_mul_of_nonneg_left
          ((dist_eq_norm _ _).symm.trans_le
            ((Subtype.dist_eq _ _).symm.trans_le (ContinuousMap.dist_apply_le_dist _)))
          (by positivity))
      have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) s.2.1
        (Eventually.of_forall hle) intervalIntegrable_const
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      have hexp_cancel : Real.exp (-M * (s : ℝ)) * Real.exp (M * (s : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hs_le : (s : ℝ) * (L_F + M) ≤ 1 / 2 := by
        calc (s : ℝ) * (L_F + M) ≤ δ * (L_F + M) :=
              mul_le_mul_of_nonneg_right s.2.2 (by positivity)
          _ ≤ 1 / 2 := by
              dsimp [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
              linarith
      calc Real.exp (-M * (s : ℝ)) * ‖∫ r in (0 : ℝ)..(s : ℝ), _‖
          ≤ Real.exp (-M * (s : ℝ)) *
              ((s : ℝ) * (Real.exp (M * (s : ℝ)) * ((L_F + M) * dist γ₁ γ₂))) :=
            mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
        _ = (Real.exp (-M * (s : ℝ)) * Real.exp (M * (s : ℝ))) *
              ((s : ℝ) * (L_F + M)) * dist γ₁ γ₂ := by ring
        _ ≤ 1 * (1 / 2) * dist γ₁ γ₂ := by rw [hexp_cancel]; gcongr
        _ = 1 / 2 * dist γ₁ γ₂ := by ring
    have : Nonempty C(Set.Icc (0 : ℝ) δ, Δ) := ⟨ContinuousMap.const _ ⟨z, hz⟩⟩
    let γ := hcontr.fixedPoint Φ_op
    have hfix : Φ_op γ = γ := hcontr.fixedPoint_isFixedPt
    have hγ_eq : ∀ s : Set.Icc (0 : ℝ) δ, (γ s).1 = valOp γ s := fun s ↦
      (congrArg (fun w : C(Set.Icc (0 : ℝ) δ, Δ) ↦ (w s).1) hfix).symm
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        HasDerivWithinAt (fun r ↦ (γ (Set.projIcc 0 δ hδ.le r)).1)
          (smoothCutoffDrift rUni rPair G (γ (Set.projIcc 0 δ hδ.le s)).1) (Set.Icc 0 δ) s := by
      intro s hs
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-M * r)) (-M * Real.exp (-M * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-M)).exp
      have hint_d : HasDerivAt (fun r : ℝ ↦ z + ∫ τ in (0 : ℝ)..r,
          Real.exp (M * τ) • G_pos (γ (Set.projIcc 0 δ hδ.le τ)).1)
          (Real.exp (M * s) • G_pos (γ (Set.projIcc 0 δ hδ.le s)).1) s :=
        ((hcont_int γ).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add z
      have hval_d := hexp_d.smul hint_d
      have hsimp : Real.exp (-M * s) • (Real.exp (M * s) •
            G_pos (γ (Set.projIcc 0 δ hδ.le s)).1) +
          (-M * Real.exp (-M * s)) • (z + ∫ τ in (0 : ℝ)..s,
            Real.exp (M * τ) • G_pos (γ (Set.projIcc 0 δ hδ.le τ)).1) =
          smoothCutoffDrift rUni rPair G (γ (Set.projIcc 0 δ hδ.le s)).1 := by
        have h1 : (-M * Real.exp (-M * s)) • (z + ∫ τ in (0 : ℝ)..s,
            Real.exp (M * τ) • G_pos (γ (Set.projIcc 0 δ hδ.le τ)).1) = -M • valOp γ s := by
          dsimp [valOp]; rw [smul_smul]
        have h2 : Real.exp (-M * s) • (Real.exp (M * s) •
            G_pos (γ (Set.projIcc 0 δ hδ.le s)).1) = G_pos (γ (Set.projIcc 0 δ hδ.le s)).1 := by
          rw [smul_smul, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_smul]
        rw [h1, h2, ← hγ_eq ⟨s, hs⟩, Set.projIcc_of_mem hδ.le hs]
        dsimp [G_pos]
        rw [smoothCutoffDrift_eq_graphonDrift rUni rPair G
          ((γ ⟨s, hs⟩).2.norm_le_one.trans (by norm_num)), neg_smul]
        abel
      rw [hsimp] at hval_d
      exact hval_d.hasDerivWithinAt.congr
        (fun r hr ↦ by rw [Set.projIcc_of_mem hδ.le hr, hγ_eq ⟨r, hr⟩]; rfl)
        (by rw [Set.projIcc_of_mem hδ.le hs, hγ_eq ⟨s, hs⟩]; rfl)
    obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
    have hF_cont := continuousOn_uncurry_smoothCutoffDrift rUni rPair G (Set.Icc 0 δ ×ˢ Set.univ)
    have hflow_eq := ODE.eq_nonautFlow_of_hasDerivWithinAt
      (F := fun _ ↦ smoothCutoffDrift rUni rPair G) (K := K) ⟨le_rfl, hδ.le⟩ hF_cont
      (fun _ _ ↦ hK)
      (continuous_subtype_val.comp (γ.continuous.comp
        (continuous_projIcc (h := hδ.le)))).continuousOn
      (by
        have h0 := hγ_eq ⟨0, le_rfl, hδ.le⟩
        simp only [valOp, mul_zero, Real.exp_zero, intervalIntegral.integral_same, add_zero,
          one_smul] at h0
        simpa [Set.projIcc_of_mem hδ.le ⟨le_rfl, hδ.le⟩] using h0)
      hderiv
    intro s hs
    rw [graphonODE_def, ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hδ.le⟩ hs hF_cont
      (fun _ _ ↦ hK) z, ← hflow_eq hs]
    dsimp only [Function.comp_apply]; rw [Set.projIcc_of_mem hδ.le hs]
    exact (γ ⟨s, hs⟩).2
  have hiter : ∀ (n : ℕ) (z : E), z ∈ Δ → ∀ s : ℝ, 0 ≤ s → s ≤ (n : ℝ) * δ →
      graphonODE rUni rPair G s z ∈ Δ := by
    intro n; induction n with
    | zero =>
      intro z hz s hs0 hs1
      obtain rfl : s = 0 := by push_cast at hs1; linarith
      simpa using hz
    | succ n ih =>
      intro z hz s hs0 hs1
      by_cases hle : s ≤ (n : ℝ) * δ
      · exact ih z hz s hs0 hle
      · rw [show s = (s - (n : ℝ) * δ) + (n : ℝ) * δ by ring, graphonODE_add]
        refine hsmall _ (ih z hz ((n : ℝ) * δ) (by positivity) le_rfl) _ ⟨by linarith, ?_⟩
        push_cast at hs1; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (t / δ)
  exact hiter n x₀ hx₀ t ht ((div_le_iff₀ hδ).mp hn)

/-- Under bounded nonnegative rates and a weight graphon `G`, `‖graphonODE rUni rPair G t x₀‖ ≤ 1`
for all `x₀` in the state-density simplex and `t ≥ 0`. -/
theorem norm_graphonODE_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x₀ : GraphonStateL2 S} (hx₀ : IsStateDensityProfile x₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖graphonODE rUni rPair G t x₀‖ ≤ 1 :=
  (isStateDensityProfile_graphonODE hR hNN hG hx₀ ht).norm_le_one

/-! ### 4. Lemma 2, Backward Derivative, and 1st & 2nd Variational Equations -/

/-- Exact differential equation `∂_t graphonODE = graphonDrift ∘ graphonODE` on `t ≥ 0` for
initial data in `IsStateDensityProfile`. -/
theorem hasDerivAt_graphonODE {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x₀ : GraphonStateL2 S} (hx₀ : IsStateDensityProfile x₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ graphonODE rUni rPair G τ x₀)
      (graphonDrift rUni rPair G (graphonODE rUni rPair G t x₀)) t := by
  simpa only [smoothCutoffDrift_eq_graphonDrift rUni rPair G
    ((norm_graphonODE_le_one hR hNN hG hx₀ ht).trans (by norm_num))] using
    hasDerivAt_graphonODE_cutoff rUni rPair G x₀ t

/-- Integral equation `graphonODE t x₀ = x₀ + ∫ τ in 0..t, graphonDrift (graphonODE τ x₀)` for
`x₀` in `IsStateDensityProfile` and `t ≥ 0`. -/
theorem graphonODE_eq_integral {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x₀ : GraphonStateL2 S} (hx₀ : IsStateDensityProfile x₀) {t : ℝ} (ht : 0 ≤ t) :
    graphonODE rUni rPair G t x₀ =
      x₀ + ∫ τ in (0 : ℝ)..t, graphonDrift rUni rPair G (graphonODE rUni rPair G τ x₀) := by
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  have hF_cont := continuousOn_uncurry_smoothCutoffDrift rUni rPair G (Set.Icc 0 t ×ˢ Set.univ)
  rw [graphonODE_def, ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hF_cont
    (fun _ _ ↦ hK) x₀, ODE.nonautFlow_eq_integral ⟨le_rfl, ht⟩ hF_cont (fun _ _ ↦ hK) x₀
    ⟨ht, le_rfl⟩]
  refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  rw [Set.uIcc_of_le ht] at hτ
  rw [← ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, ht⟩ hτ hF_cont (fun _ _ ↦ hK) x₀,
    ← graphonODE_def]
  exact smoothCutoffDrift_eq_graphonDrift rUni rPair G
    ((norm_graphonODE_le_one hR hNN hG hx₀ hτ.1).trans (by norm_num))

/-- Uniqueness of solutions to `γ t = x₀ + ∫ τ in 0..t, graphonDrift (γ τ)` for continuous
curves `γ` on `[0, T]` bounded in norm by `2`. -/
theorem eq_graphonODE_of_integral {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : GraphonStateL2 S} {γ : ℝ → GraphonStateL2 S}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T)) (hγ_norm : ∀ τ ∈ Set.Icc 0 T, ‖γ τ‖ ≤ 2)
    (hγ_int : ∀ t ∈ Set.Icc 0 T, γ t = x₀ + ∫ τ in (0 : ℝ)..t, graphonDrift rUni rPair G (γ τ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    γ t = graphonODE rUni rPair G t x₀ := by
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  have hF_cont := continuousOn_uncurry_smoothCutoffDrift rUni rPair G (Set.Icc 0 T ×ˢ Set.univ)
  have hγ_cut : ∀ s ∈ Set.Icc 0 T,
      γ s = x₀ + ∫ τ in (0 : ℝ)..s, smoothCutoffDrift rUni rPair G (γ τ) := fun s hs ↦ by
    rw [hγ_int s hs]
    refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    rw [Set.uIcc_of_le hs.1] at hτ
    exact (smoothCutoffDrift_eq_graphonDrift rUni rPair G
      (hγ_norm τ ⟨hτ.1, hτ.2.trans hs.2⟩)).symm
  let g : ℝ → GraphonStateL2 S :=
    fun τ ↦ smoothCutoffDrift rUni rPair G (γ (Set.projIcc 0 T hT τ))
  have hg_cont : Continuous g :=
    (contDiff_smoothCutoffDrift rUni rPair G).continuous.comp
      (hγ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
        fun τ ↦ (Set.projIcc 0 T hT τ).2)
  have hderiv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt γ (smoothCutoffDrift rUni rPair G (γ s)) s := fun s hs ↦ by
    have hprim : HasDerivAt (fun r ↦ x₀ + ∫ τ in (0 : ℝ)..r, g τ)
        (smoothCutoffDrift rUni rPair G (γ s)) s := by
      simpa only [g, Set.projIcc_of_mem hT (Set.Ioo_subset_Icc_self hs)] using
        (hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add x₀
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun r hr ↦ ?_)
    rw [hγ_cut r hr]
    exact congrArg (x₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hr.1] at hτ
      simp only [g, Set.projIcc_of_mem hT ⟨hτ.1, hτ.2.trans hr.2⟩])
  rw [graphonODE_def, ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ ht hF_cont (fun _ _ ↦ hK) x₀]
  exact ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT⟩ hF_cont (fun _ _ ↦ hK) hγ_cont
    (by simpa using hγ_int 0 ⟨le_rfl, hT⟩) hderiv ht

/-- `C^∞` smooth dependence of `graphonODE rUni rPair G t` on its initial state `x₀`. -/
theorem contDiff_graphonODE {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (graphonODE rUni rPair G t) := by
  obtain ⟨K, _, hK⟩ := exists_norm_fderiv_smoothCutoffDrift_le rUni rPair G
  exact ODE.contDiff_infty_nonautFlow (a := min 0 t) (b := max 0 t) (t₀ := 0) (t := t)
    ⟨min_le_left 0 t, le_max_left 0 t⟩ ⟨min_le_right 0 t, le_max_right 0 t⟩
    (fun _ _ ↦ contDiff_smoothCutoffDrift rUni rPair G)
    (fun k ↦ (((contDiff_smoothCutoffDrift rUni rPair G).continuous_iteratedFDeriv
      (by simp)).comp continuous_snd).continuousOn)
    (fun _ _ ↦ hK)

/-- Uniform Lipschitz continuity of `x ↦ fderiv ℝ (graphonODE rUni rPair G t) x` across all
`t ∈ Set.Icc a b` (`0 ∈ Set.Icc a b`). -/
theorem exists_lipschitz_fderiv_graphonODE_on_Icc {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b) :
    ∃ L_D ≥ 0, ∀ t ∈ Set.Icc a b, ∀ x y : GraphonStateL2 S,
      ‖fderiv ℝ (graphonODE rUni rPair G t) x - fderiv ℝ (graphonODE rUni rPair G t) y‖ ≤
        L_D * ‖x - y‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_smoothCutoffDrift_le rUni rPair G
  obtain ⟨M₂, _, hM₂⟩ := exists_norm_iteratedFDeriv_two_smoothCutoffDrift_le rUni rPair G
  have hsmooth := contDiff_smoothCutoffDrift rUni rPair G
  have hF_cont := continuousOn_uncurry_smoothCutoffDrift rUni rPair G (Set.Icc a b ×ˢ Set.univ)
  have hF_lip : ∀ x y, ‖smoothCutoffDrift rUni rPair G x - smoothCutoffDrift rUni rPair G y‖ ≤
      K * ‖x - y‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hsmooth.differentiable (by simp) z) (fun z _ ↦ hK z) (Set.mem_univ y)
      (Set.mem_univ x)
  obtain ⟨C, hC0, hC⟩ := ODE.norm_iteratedFDeriv_nonautFlow_le
    (F := fun _ ↦ smoothCutoffDrift rUni rPair G) (a := a) (b := b) (t₀ := 0)
    (K := K) (M := max K M₂) hK0 (le_max_of_le_left hK0) h0 (k := 2) (by omega)
    (fun _ _ ↦ hsmooth.of_le (by simp))
    (fun j _ ↦ ((hsmooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn)
    (fun _ _ ↦ hK)
    (fun j hj1 hj2 _ _ y ↦ by
      interval_cases j
      · simpa only [norm_iteratedFDeriv_one] using (hK y).trans (le_max_left K M₂)
      · exact (hM₂ y).trans (le_max_right K M₂))
  refine ⟨C * Real.exp (4 * K * (b - a)), by positivity, fun t ht x y ↦ ?_⟩
  have hfun : graphonODE rUni rPair G t =
      fun z ↦ ODE.nonautFlow (fun _ ↦ smoothCutoffDrift rUni rPair G) a b 0 z t :=
    funext fun z ↦ ODE.nonautFlowGlobal_eq_nonautFlow h0 ht hF_cont (fun _ _ ↦ hF_lip) z
  have hcd := contDiff_graphonODE rUni rPair G t
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hcd.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp) z)
    (fun z _ ↦ ?_) (Set.mem_univ y) (Set.mem_univ x)
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hfun]
  refine (hC t ht z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0)
  have habs : |t - 0| ≤ b - a := by
    rw [sub_zero, abs_le]; constructor <;> linarith [ht.1, ht.2, h0.1, h0.2]
  calc ((2 : ℕ) : ℝ) ^ 2 * K * |t - 0| = 4 * K * |t - 0| := by norm_num
    _ ≤ 4 * K * (b - a) := by gcongr

/-- Global Lipschitz continuity of `x ↦ fderiv ℝ (graphonODE rUni rPair G t) x` at any fixed
time `t : ℝ`. -/
theorem exists_lipschitz_fderiv_graphonODE {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) (t : ℝ) :
    ∃ L_D ≥ 0, ∀ x y : GraphonStateL2 S,
      ‖fderiv ℝ (graphonODE rUni rPair G t) x - fderiv ℝ (graphonODE rUni rPair G t) y‖ ≤
        L_D * ‖x - y‖ := by
  obtain ⟨L_D, hL0, hL⟩ := exists_lipschitz_fderiv_graphonODE_on_Icc rUni rPair G
    (a := min 0 t) (b := max 0 t) ⟨min_le_left 0 t, le_max_left 0 t⟩
  exact ⟨L_D, hL0, hL t ⟨min_le_right 0 t, le_max_right 0 t⟩⟩

/-- **Backward initial-time derivative** of `τ ↦ graphonODE rUni rPair G (t - τ) y` on `[0, t]`
when `‖y‖ ≤ 2`. -/
theorem hasDerivWithinAt_graphonODE_sub {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {t τ₀ : ℝ} (ht : 0 ≤ t) (hτ₀ : τ₀ ∈ Set.Icc 0 t)
    {y : GraphonStateL2 S} (hy : ‖y‖ ≤ 2) :
    HasDerivWithinAt (fun τ ↦ graphonODE rUni rPair G (t - τ) y)
      (-(fderiv ℝ (graphonODE rUni rPair G (t - τ₀)) y (graphonDrift rUni rPair G y)))
      (Set.Icc 0 t) τ₀ := by
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  have hF_cont := continuousOn_uncurry_smoothCutoffDrift rUni rPair G (Set.Icc 0 t ×ˢ Set.univ)
  have hshift : ∀ τ ∈ Set.Icc 0 t, ∀ z : GraphonStateL2 S,
      graphonODE rUni rPair G (t - τ) z =
        ODE.nonautFlow (fun _ ↦ smoothCutoffDrift rUni rPair G) 0 t τ z t := by
    intro τ hτ z
    have hγ_d : ∀ s : ℝ, HasDerivAt (fun r ↦ graphonODE rUni rPair G (r - τ) z)
        (smoothCutoffDrift rUni rPair G (graphonODE rUni rPair G (s - τ) z)) s := fun s ↦ by
      have hd := (hasDerivAt_graphonODE_cutoff rUni rPair G z (s - τ)).scomp s
        ((hasDerivAt_id s).sub_const τ)
      simpa only [Function.comp_def, id_eq, one_smul] using hd
    exact ODE.eq_nonautFlow_of_hasDerivAt hτ hF_cont (fun _ _ ↦ hK)
      (fun s _ ↦ (hγ_d s).continuousAt.continuousWithinAt) (by simp)
      (fun s _ ↦ hγ_d s) ⟨ht, le_rfl⟩
  have hfun : (fun z ↦ ODE.nonautFlow (fun _ ↦ smoothCutoffDrift rUni rPair G) 0 t τ₀ z t) =
      graphonODE rUni rPair G (t - τ₀) := funext fun z ↦ (hshift τ₀ hτ₀ z).symm
  have hd := ODE.hasDerivWithinAt_nonautFlow_initTime hτ₀ ⟨ht, le_rfl⟩ hF_cont (fun _ _ ↦ hK)
    (x := y) (by
      rw [hfun]
      exact (contDiff_graphonODE rUni rPair G (t - τ₀)).differentiable (by simp) y)
  rw [hfun, map_neg, smoothCutoffDrift_eq_graphonDrift rUni rPair G hy] at hd
  exact hd.congr (fun τ hτ ↦ hshift τ hτ y) (hshift τ₀ hτ₀ y)

section VariationalEquations

private def liftBilinPath {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E) :
    C(K, E) →L[ℝ] C(K, E) →L[ℝ] C(K, E) :=
  (ContinuousLinearMap.compL ℝ C(K, E) C(K, E →L[ℝ] E) (C(K, E) →L[ℝ] C(K, E))
    ContinuousMap.applyContinuousLinearMap)
    (ContinuousMap.applyContinuousLinearMap (ContinuousMap.const K B))

@[simp]
private lemma liftBilinPath_apply {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E)
    (f g : C(K, E)) (t : K) :
    liftBilinPath B f g t = B (f t) (g t) := by
  simp [liftBilinPath]

private lemma fderiv_and_iteratedFDeriv_two_graphonODE_aux {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x : GraphonStateL2 S}
    (hx : ∀ r ∈ Set.Icc 0 T, ‖graphonODE rUni rPair G r x‖ ≤ 3 / 2)
    {r : ℝ} (hr : r ∈ Set.Icc 0 T) (h : GraphonStateL2 S) :
    (fderiv ℝ (graphonODE rUni rPair G r) x h =
      h + ∫ s in (0 : ℝ)..r, graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G s x) (fderiv ℝ (graphonODE rUni rPair G s) x h)) ∧
    (iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) x (fun _ ↦ h) =
      ∫ s in (0 : ℝ)..r,
        (graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G s x)
          (iteratedFDeriv ℝ 2 (graphonODE rUni rPair G s) x (fun _ ↦ h)) +
          (2 : ℝ) • graphonPairBilin rPair G
            (fderiv ℝ (graphonODE rUni rPair G s) x h)
            (fderiv ℝ (graphonODE rUni rPair G s) x h))) := by
  let E := GraphonStateL2 S
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  have hsmooth := contDiff_smoothCutoffDrift rUni rPair G
  have hF_cont := continuousOn_uncurry_smoothCutoffDrift rUni rPair G (Set.Icc 0 T ×ˢ Set.univ)
  let Φ : E → C(Set.Icc 0 T, E) := fun y ↦
    ⟨fun s : Set.Icc 0 T ↦ ODE.nonautFlow (fun _ ↦ smoothCutoffDrift rUni rPair G) 0 T 0 y s,
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hF_cont (fun _ _ ↦ hK) y).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦ_smooth : ContDiff ℝ (∞ : ℕ∞ω) Φ := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (∞ : ℕ∞ω) := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    simpa [htop] using ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) (a := 0) (b := T) (t₀ := 0)
      ⟨le_rfl, hT⟩ hF_cont (fun _ _ ↦ by simpa [htop] using hsmooth)
      (fun k _ ↦ ((hsmooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn)
      (fun _ _ ↦ hK)
  have hΦ_eval : ∀ (y : E) (s : Set.Icc 0 T), Φ y s = graphonODE rUni rPair G s y := fun y s ↦
    (ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ s.2 hF_cont (fun _ _ ↦ hK) y).symm
  let constCLM : E →L[ℝ] C(Set.Icc 0 T, E) := ContinuousLinearMap.const ℝ (Set.Icc 0 T)
  let intCLM : C(Set.Icc 0 T, E) →L[ℝ] C(Set.Icc 0 T, E) :=
    ContinuousMap.intervalIntegralOperator 0 T hT
  let L_C : C(Set.Icc 0 T, E) →L[ℝ] C(Set.Icc 0 T, E) :=
    ContinuousMap.applyContinuousLinearMap (ContinuousMap.const (Set.Icc 0 T) (graphonUniCLM rUni))
  let B_C : C(Set.Icc 0 T, E) →L[ℝ] C(Set.Icc 0 T, E) →L[ℝ] C(Set.Icc 0 T, E) :=
    liftBilinPath (graphonPairBilin rPair G)
  let Q_C : E → C(Set.Icc 0 T, E) := fun y ↦ constCLM y + intCLM (L_C (Φ y) + B_C (Φ y) (Φ y))
  set δ_U : ℝ := 1 / 2 * Real.exp (-(K * T))
  have hδ_U : 0 < δ_U := by dsimp [δ_U]; positivity
  have hball_eq : ∀ y ∈ Metric.ball x δ_U, Φ y = Q_C y := by
    intro y hy; refine ContinuousMap.ext fun t ↦ ?_
    rw [hΦ_eval, graphonODE_def, ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ t.2 hF_cont
      (fun _ _ ↦ hK) y, ODE.nonautFlow_eq_integral ⟨le_rfl, hT⟩ hF_cont (fun _ _ ↦ hK) y t.2]
    dsimp only [Q_C, constCLM, intCLM, L_C, B_C]
    simp only [ContinuousMap.add_apply, ContinuousLinearMap.const_apply_apply,
      ContinuousMap.intervalIntegralOperator_apply, ContinuousMap.applyContinuousLinearMap_apply,
      ContinuousMap.const_apply, liftBilinPath_apply]
    refine congrArg (y + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [Set.uIcc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
    rw [Set.projIcc_of_mem hT hsT]
    have hd := ODE.dist_nonautFlow_self_le (a := 0) (b := T) (t₀ := 0) (t := s)
      ⟨le_rfl, hT⟩ hsT hF_cont (fun _ _ ↦ hK) y x
    rw [dist_eq_norm, dist_eq_norm, sub_zero, abs_of_nonneg hsT.1] at hd
    have hy_norm : ‖y - x‖ < δ_U := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hdiff : ‖Φ y ⟨s, hsT⟩ - Φ x ⟨s, hsT⟩‖ ≤ 1 / 2 := by
      calc ‖Φ y ⟨s, hsT⟩ - Φ x ⟨s, hsT⟩‖ ≤ ‖y - x‖ * Real.exp (K * s) := hd
        _ ≤ δ_U * Real.exp (K * T) := mul_le_mul hy_norm.le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT.2 hK0))
            (Real.exp_pos _).le hδ_U.le
        _ = 1 / 2 := by
            dsimp [δ_U]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hx_s : ‖Φ x ⟨s, hsT⟩‖ ≤ 3 / 2 := by rw [hΦ_eval]; exact hx s hsT
    have hnorm2 : ‖Φ y ⟨s, hsT⟩‖ ≤ 2 := by linarith [norm_sub_norm_le (Φ y ⟨s, hsT⟩) (Φ x ⟨s, hsT⟩)]
    change smoothCutoffDrift rUni rPair G (Φ y ⟨s, hsT⟩) = _
    rw [smoothCutoffDrift_eq_graphonDrift rUni rPair G hnorm2, graphonDrift_apply]
  let D₁ : E → C(Set.Icc 0 T, E) := fun y ↦ fderiv ℝ Φ y h
  have hD₁_smooth : ContDiff ℝ (∞ : ℕ∞ω) D₁ :=
    (hΦ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hD₁_eval : ∀ (y : E) (s : Set.Icc 0 T),
      D₁ y s = fderiv ℝ (graphonODE rUni rPair G s) y h := fun y s ↦ by
    have hev : (ContinuousMap.evalCLM (R := ℝ) s : C(Set.Icc 0 T, E) →L[ℝ] E) ∘ Φ =
        graphonODE rUni rPair G s := funext fun z ↦ hΦ_eval z s
    rw [← hev, fderiv_comp y (ContinuousMap.evalCLM (R := ℝ) s).differentiableAt
      (hΦ_smooth.differentiable (by simp) y), ContinuousLinearMap.fderiv]; rfl
  have hD₁_ball : ∀ y ∈ Metric.ball x δ_U,
      D₁ y = constCLM h + intCLM (L_C (D₁ y) + (B_C (Φ y) (D₁ y) + B_C (D₁ y) (Φ y))) := by
    intro y hy
    have hev : Q_C =ᶠ[𝓝 y] Φ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ (hball_eq z hz).symm
    have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ y) y :=
      (hΦ_smooth.differentiable (by simp) y).hasFDerivAt
    have hdQ := constCLM.hasFDerivAt.add <| intCLM.hasFDerivAt.comp y <|
      (L_C.hasFDerivAt.comp y hdΦ).add ((B_C.hasFDerivAt.comp y hdΦ).clm_apply hdΦ)
    have huniq := (hdΦ.congr_of_eventuallyEq hev).unique hdQ
    simpa [D₁] using congrArg (fun M : E →L[ℝ] C(Set.Icc 0 T, E) ↦ M h) huniq
  have hfirst : fderiv ℝ (graphonODE rUni rPair G r) x h =
      h + ∫ s in (0 : ℝ)..r, graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G s x) (fderiv ℝ (graphonODE rUni rPair G s) x h) := by
    have hpt := congrArg (fun w : C(Set.Icc 0 T, E) ↦ w ⟨r, hr⟩)
      (hD₁_ball x (Metric.mem_ball_self hδ_U))
    rw [hD₁_eval x ⟨r, hr⟩] at hpt
    dsimp only [constCLM, intCLM, L_C, B_C] at hpt
    simp only [ContinuousMap.add_apply, ContinuousLinearMap.const_apply_apply,
      ContinuousMap.intervalIntegralOperator_apply, ContinuousMap.applyContinuousLinearMap_apply,
      ContinuousMap.const_apply, liftBilinPath_apply] at hpt
    refine hpt.trans (congrArg (h + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
    rw [Set.uIcc_of_le hr.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
    rw [Set.projIcc_of_mem hT hsT, hΦ_eval x ⟨s, hsT⟩, hD₁_eval x ⟨s, hsT⟩,
      graphonDriftDerivCLM_apply]
    abel
  have hD₂_eval : ∀ s : Set.Icc 0 T,
      (fderiv ℝ D₁ x h) s =
        iteratedFDeriv ℝ 2 (graphonODE rUni rPair G s) x (fun _ ↦ h) := fun s ↦ by
    have hev : (ContinuousMap.evalCLM (R := ℝ) s : C(Set.Icc 0 T, E) →L[ℝ] E) ∘ D₁ =
        (ContinuousLinearMap.apply ℝ E h) ∘ fderiv ℝ (graphonODE rUni rPair G s) :=
      funext fun y ↦ hD₁_eval y s
    have hlhs : (fderiv ℝ D₁ x h) s = fderiv ℝ
        ((ContinuousLinearMap.apply ℝ E h) ∘ fderiv ℝ (graphonODE rUni rPair G s)) x h := by
      have hc := fderiv_comp x (ContinuousMap.evalCLM (R := ℝ) s).differentiableAt
        (hD₁_smooth.differentiable (by simp) x)
      rw [ContinuousLinearMap.fderiv] at hc
      exact (congrArg (fun M : E →L[ℝ] E ↦ M h) hc).symm.trans (by rw [hev])
    have hcd := contDiff_graphonODE rUni rPair G s
    have hrhs := fderiv_comp x (ContinuousLinearMap.apply ℝ E h).differentiableAt
      ((hcd.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp) x)
    rw [ContinuousLinearMap.fderiv] at hrhs
    rw [hlhs, congrArg (fun M : E →L[ℝ] E ↦ M h) hrhs, iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_one_apply]
    rfl
  have hsecond : iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) x (fun _ ↦ h) =
      ∫ s in (0 : ℝ)..r,
        (graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G s x)
          (iteratedFDeriv ℝ 2 (graphonODE rUni rPair G s) x (fun _ ↦ h)) +
          (2 : ℝ) • graphonPairBilin rPair G
            (fderiv ℝ (graphonODE rUni rPair G s) x h)
            (fderiv ℝ (graphonODE rUni rPair G s) x h)) := by
    let R₁ : E → C(Set.Icc 0 T, E) := fun y ↦
      constCLM h + intCLM (L_C (D₁ y) + (B_C (Φ y) (D₁ y) + B_C (D₁ y) (Φ y)))
    have hev₁ : R₁ =ᶠ[𝓝 x] D₁ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_U))
        fun y hy ↦ (hD₁_ball y hy).symm
    have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
      (hΦ_smooth.differentiable (by simp) x).hasFDerivAt
    have hdD₁ : HasFDerivAt D₁ (fderiv ℝ D₁ x) x :=
      (hD₁_smooth.differentiable (by simp) x).hasFDerivAt
    have hdR₁ : HasFDerivAt R₁ _ x := (hasFDerivAt_const (constCLM h) x).add <|
      intCLM.hasFDerivAt.comp x <| (L_C.hasFDerivAt.comp x hdD₁).add <|
        ((B_C.hasFDerivAt.comp x hdΦ).clm_apply hdD₁).add
          ((B_C.hasFDerivAt.comp x hdD₁).clm_apply hdΦ)
    have huniq := congrArg (fun M : E →L[ℝ] C(Set.Icc 0 T, E) ↦ M h ⟨r, hr⟩)
      ((hdD₁.congr_of_eventuallyEq hev₁).unique hdR₁)
    rw [hD₂_eval ⟨r, hr⟩] at huniq
    dsimp only [intCLM, L_C, B_C] at huniq
    simp only [zero_add, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Function.comp_apply, ContinuousMap.intervalIntegralOperator_apply, ContinuousMap.add_apply,
      ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.const_apply,
      liftBilinPath_apply] at huniq
    refine huniq.trans (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [Set.uIcc_of_le hr.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
    rw [Set.projIcc_of_mem hT hsT, hΦ_eval x ⟨s, hsT⟩, hD₂_eval ⟨s, hsT⟩]
    have hd1_s : D₁ x ⟨s, hsT⟩ = fderiv ℝ (graphonODE rUni rPair G s) x h := hD₁_eval x ⟨s, hsT⟩
    rw [hd1_s]; dsimp only
    rw [graphonDriftDerivCLM_apply, two_smul]
    abel
  exact ⟨hfirst, hsecond⟩

/-- **First variational integral equation** for `fderiv ℝ (graphonODE rUni rPair G r) x h`
whenever `‖graphonODE rUni rPair G s x‖ ≤ 3 / 2` across `s ∈ [0, T]`. -/
theorem fderiv_graphonODE_eq_integral {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x : GraphonStateL2 S}
    (hx : ∀ r ∈ Set.Icc 0 T, ‖graphonODE rUni rPair G r x‖ ≤ 3 / 2)
    {r : ℝ} (hr : r ∈ Set.Icc 0 T) (h : GraphonStateL2 S) :
    fderiv ℝ (graphonODE rUni rPair G r) x h =
      h + ∫ s in (0 : ℝ)..r, graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G s x) (fderiv ℝ (graphonODE rUni rPair G s) x h) :=
  (fderiv_and_iteratedFDeriv_two_graphonODE_aux rUni rPair G hT hx hr h).1

/-- **Second variational integral equation** for
`iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) x (fun _ ↦ h)` whenever
`‖graphonODE rUni rPair G s x‖ ≤ 3 / 2` across `s ∈ [0, T]`. -/
theorem iteratedFDeriv_two_graphonODE_eq_integral {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x : GraphonStateL2 S}
    (hx : ∀ r ∈ Set.Icc 0 T, ‖graphonODE rUni rPair G r x‖ ≤ 3 / 2)
    {r : ℝ} (hr : r ∈ Set.Icc 0 T) (h : GraphonStateL2 S) :
    iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) x (fun _ ↦ h) =
      ∫ s in (0 : ℝ)..r,
        (graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G s x)
          (iteratedFDeriv ℝ 2 (graphonODE rUni rPair G s) x (fun _ ↦ h)) +
          (2 : ℝ) • graphonPairBilin rPair G
            (fderiv ℝ (graphonODE rUni rPair G s) x h)
            (fderiv ℝ (graphonODE rUni rPair G s) x h)) :=
  (fderiv_and_iteratedFDeriv_two_graphonODE_aux rUni rPair G hT hx hr h).2

end VariationalEquations

/-- Explicit operator bound `‖graphonDriftDerivCLM rUni rPair G z w‖ ≤ 3 * C_R * |S|^2 * ‖w‖`
whenever `‖z‖ ≤ 1`. -/
theorem norm_graphonDriftDerivCLM_apply_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {z : GraphonStateL2 S} (hz : ‖z‖ ≤ 1) (w : GraphonStateL2 S) :
    ‖graphonDriftDerivCLM rUni rPair G z w‖ ≤
      3 * C_R * (Fintype.card S : ℝ) ^ 2 * ‖w‖ := by
  rcases (isBoundedRates_iff C_R rUni rPair).mp hR with ⟨hC, _, _, hbUni, _⟩
  have huni : ‖graphonUniCLM rUni w‖ ≤ C_R * (Fintype.card S : ℝ) ^ 2 * ‖w‖ := by
    have hsq : ‖graphonUniCLM rUni w‖ ^ 2 ≤ (C_R * (Fintype.card S : ℝ) ^ 2 * ‖w‖) ^ 2 := by
      rw [norm_sq_graphonStateL2]
      have hcoord : ∀ s : S, ∫ u, (graphonUniCLM rUni w s u) ^ 2 ∂unitIocMeasure ≤
          C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖w‖ ^ 2 := fun s ↦ by
        have hcard_er : ((Finset.univ.erase s).card : ℝ) + 1 = (Fintype.card S : ℝ) := by
          exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ s)
        have hmat_sq : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
            ∑ s' : S, (continuumUniMatrix rUni u s s') ^ 2 ≤
              C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 := fun u hu ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
          have hd : (continuumUniMatrix rUni u s s) ^ 2 ≤
              (((Finset.univ.erase s).card : ℝ) * C_R) ^ 2 := by
            rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            simp only [continuumUniMatrix_apply, ↓reduceIte, abs_neg]
            simpa only [nsmul_eq_mul] using (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hbUni s st u hu)
          have ho : ∑ s' ∈ Finset.univ.erase s, (continuumUniMatrix rUni u s s') ^ 2 ≤
              ((Finset.univ.erase s).card : ℝ) * C_R ^ 2 := by
            refine (Finset.sum_le_card_nsmul _ _ (C_R ^ 2) fun s' hs' ↦ ?_).trans_eq
              (nsmul_eq_mul _ _)
            have hne := Finset.ne_of_mem_erase hs'
            simp only [continuumUniMatrix_apply, hne, ↓reduceIte]
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbUni s' s u hu) 2
          have hle : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by linarith
          have halg : (((Finset.univ.erase s).card : ℝ) * C_R) ^ 2 +
              ((Finset.univ.erase s).card : ℝ) * C_R ^ 2 ≤
              C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 := by
            calc (((Finset.univ.erase s).card : ℝ) * C_R) ^ 2 +
                  ((Finset.univ.erase s).card : ℝ) * C_R ^ 2
                = C_R ^ 2 * ((Finset.univ.erase s).card : ℝ) * (Fintype.card S : ℝ) := by
                  rw [← hcard_er]; ring
              _ ≤ C_R ^ 2 * (Fintype.card S : ℝ) * (Fintype.card S : ℝ) := by gcongr
              _ = C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 := by ring
          linarith
        have hsum_int : Integrable (fun u ↦ ∑ s' : S, (w s' u) ^ 2) unitIocMeasure := by
          classical
          have : ∀ I : Finset S, Integrable (fun u ↦ ∑ s' ∈ I, (w s' u) ^ 2) unitIocMeasure := by
            intro I; induction I using Finset.induction_on with
            | empty => simp
            | @insert a I ha ih =>
              simpa only [Finset.sum_insert ha] using ((Lp.memLp (w a)).integrable_sq).fun_add ih
          exact this Finset.univ
        calc ∫ u, (graphonUniCLM rUni w s u) ^ 2 ∂unitIocMeasure
            ≤ ∫ u, (C_R ^ 2 * (Fintype.card S : ℝ) ^ 2) *
                (∑ s' : S, (w s' u) ^ 2) ∂unitIocMeasure :=
              integral_mono_ae ((Lp.memLp _).integrable_sq) (hsum_int.const_mul _)
                (by filter_upwards [ae_mem_Ioc_unitIocMeasure,
                      coeFn_graphonUniCLM hR w s] with u hu hcoe
                    rw [hcoe]
                    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
                      (mul_le_mul_of_nonneg_right (hmat_sq u hu)
                        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
          _ = C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖w‖ ^ 2 := by
              rw [integral_const_mul, integral_finsetSum _ fun s' _ ↦
                (Lp.memLp (w s')).integrable_sq, ← norm_sq_graphonStateL2]
      have hpow : (Fintype.card S : ℝ) ^ 3 ≤ (Fintype.card S : ℝ) ^ 4 := by
        rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
        · simp [h0]
        · have hc1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hpos
          have hc3 : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 := by positivity
          nlinarith
      calc ∑ s : S, ∫ u, (graphonUniCLM rUni w s u) ^ 2 ∂unitIocMeasure
          ≤ ∑ _s : S, (C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖w‖ ^ 2) :=
            Finset.sum_le_sum fun s _ ↦ hcoord s
        _ = C_R ^ 2 * (Fintype.card S : ℝ) ^ 3 * ‖w‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (C_R * (Fintype.card S : ℝ) ^ 2 * ‖w‖) ^ 2 := by
            have hnn : 0 ≤ C_R ^ 2 * ‖w‖ ^ 2 := by positivity
            nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hdiff := norm_fderiv_graphonDrift_sub_le hR hG z 0
  rw [fderiv_graphonDrift, fderiv_graphonDrift, sub_zero] at hdiff
  have h0 : graphonDriftDerivCLM rUni rPair G 0 w = graphonUniCLM rUni w := by
    simp [graphonDriftDerivCLM_apply]
  have hsub_w : ‖graphonDriftDerivCLM rUni rPair G z w - graphonUniCLM rUni w‖ ≤
      2 * C_R * (Fintype.card S : ℝ) ^ 2 * ‖w‖ := by
    rw [← h0]; change ‖(graphonDriftDerivCLM rUni rPair G z -
      graphonDriftDerivCLM rUni rPair G 0) w‖ ≤ _
    exact ((graphonDriftDerivCLM rUni rPair G z - graphonDriftDerivCLM rUni rPair G 0).le_opNorm
      w).trans (mul_le_mul_of_nonneg_right
        (hdiff.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (mul_one _)))
        (norm_nonneg w))
  have htri : ‖graphonDriftDerivCLM rUni rPair G z w‖ ≤
      ‖graphonUniCLM rUni w‖ + ‖graphonDriftDerivCLM rUni rPair G z w - graphonUniCLM rUni w‖ := by
    simpa only [add_sub_cancel] using norm_add_le (graphonUniCLM rUni w)
      (graphonDriftDerivCLM rUni rPair G z w - graphonUniCLM rUni w)
  linarith

/-- Explicit Grönwall bound on `‖fderiv ℝ (graphonODE rUni rPair G r) x h‖` for `x` in
`IsStateDensityProfile` and `r ≥ 0`. -/
theorem norm_fderiv_graphonODE_apply_le_of_isStateDensityProfile {S : Type*} [Fintype S]
    [DecidableEq S] {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x : GraphonStateL2 S} (hx : IsStateDensityProfile x) {r : ℝ} (hr : 0 ≤ r)
    (h : GraphonStateL2 S) :
    ‖fderiv ℝ (graphonODE rUni rPair G r) x h‖ ≤
      Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * r) * ‖h‖ := by
  let E := GraphonStateL2 S
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  have hsmooth := contDiff_smoothCutoffDrift rUni rPair G
  have hF_cont := continuousOn_uncurry_smoothCutoffDrift rUni rPair G (Set.Icc 0 r ×ˢ Set.univ)
  let Φ : E → C(Set.Icc 0 r, E) := fun y ↦
    ⟨fun s : Set.Icc 0 r ↦ ODE.nonautFlow (fun _ ↦ smoothCutoffDrift rUni rPair G) 0 r 0 y s,
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hr⟩ hF_cont (fun _ _ ↦ hK) y).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦ_diff : DifferentiableAt ℝ Φ x := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (∞ : ℕ∞ω) := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    have hcd : ContDiff ℝ (∞ : ℕ∞ω) Φ := by
      simpa [htop] using ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) (a := 0) (b := r) (t₀ := 0)
        ⟨le_rfl, hr⟩ hF_cont (fun _ _ ↦ by simpa [htop] using hsmooth)
        (fun k _ ↦ ((hsmooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn)
        (fun _ _ ↦ hK)
    exact hcd.differentiable (by simp) x
  let ψ : ℝ → E := fun s ↦ fderiv ℝ (graphonODE rUni rPair G s) x h
  have hψ_path : ∀ s : Set.Icc 0 r, ψ s = (fderiv ℝ Φ x h) s := fun s ↦ by
    have hev : (ContinuousMap.evalCLM (R := ℝ) s : C(Set.Icc 0 r, E) →L[ℝ] E) ∘ Φ =
        graphonODE rUni rPair G s := funext fun y ↦
      (ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hr⟩ s.2 hF_cont (fun _ _ ↦ hK) y).symm
    change fderiv ℝ (graphonODE rUni rPair G s) x h = _
    rw [← hev, fderiv_comp x (ContinuousMap.evalCLM (R := ℝ) s).differentiableAt hΦ_diff,
      ContinuousLinearMap.fderiv]; rfl
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 r) :=
    ((fderiv ℝ Φ x h).continuous.comp (continuous_projIcc (h := hr))).continuousOn.congr
      fun s hs ↦ by simpa [Set.projIcc_of_mem hr hs] using hψ_path ⟨s, hs⟩
  have hx_32 : ∀ s ∈ Set.Icc 0 r, ‖graphonODE rUni rPair G s x‖ ≤ 3 / 2 := fun s hs ↦
    (norm_graphonODE_le_one hR hNN hG hx hs.1).trans (by norm_num)
  let rhs : ℝ → E := fun s ↦
    graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G (Set.projIcc 0 r hr s) x)
      (ψ (Set.projIcc 0 r hr s))
  have hrhs_cont : Continuous rhs := by
    have hA_cont : Continuous (fun z : E ↦ graphonDriftDerivCLM rUni rPair G z) := by
      rw [← funext (fderiv_graphonDrift rUni rPair G)]
      exact (contDiff_graphonDrift rUni rPair G (n := (∞ : ℕ∞ω))).continuous_fderiv (by simp)
    have htraj_cont : Continuous (fun s : ℝ ↦ graphonODE rUni rPair G (Set.projIcc 0 r hr s) x) :=
      ((Φ x).continuous.comp (continuous_projIcc (h := hr))).congr fun s ↦
        (ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hr⟩ (Set.projIcc 0 r hr s).2 hF_cont
          (fun _ _ ↦ hK) x).symm
    have hψ_ext : Continuous (fun s : ℝ ↦ ψ (Set.projIcc 0 r hr s)) :=
      ((fderiv ℝ Φ x h).continuous.comp (continuous_projIcc (h := hr))).congr fun s ↦
        (hψ_path (Set.projIcc 0 r hr s)).symm
    exact (hA_cont.comp htraj_cont).clm_apply hψ_ext
  have hψ_deriv : ∀ s ∈ Set.Ioo 0 r,
      HasDerivAt ψ (graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G s x) (ψ s)) s := by
    intro s hs
    have hprim : HasDerivAt (fun τ ↦ h + ∫ u in (0 : ℝ)..τ, rhs u)
        (graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G s x) (ψ s)) s := by
      simpa only [rhs, Set.projIcc_of_mem hr (Set.Ioo_subset_Icc_self hs)] using
        (hrhs_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add h
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun τ hτ ↦ ?_)
    dsimp only [ψ]; rw [fderiv_graphonODE_eq_integral rUni rPair G hr hx_32 hτ h]
    exact congrArg (h + ·) (intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hτ.1] at hu
      simp only [rhs, ψ, Set.projIcc_of_mem hr ⟨hu.1, hu.2.trans hτ.2⟩])
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := ψ)
    (f' := fun s ↦ graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G s x) (ψ s))
    (a := 0) (b := r) (t₀ := 0) (δ := ‖h‖) (K := 3 * C_R * (Fintype.card S : ℝ) ^ 2) (ε := 0)
    ⟨le_rfl, hr⟩ hψ_cont hψ_deriv
    (by
      have h0 := fderiv_graphonODE_eq_integral rUni rPair G hr hx_32 ⟨le_rfl, hr⟩ h
      simp only [intervalIntegral.integral_same, add_zero] at h0; simp [ψ, h0])
    (fun s hs ↦ by
      rw [add_zero]
      exact norm_graphonDriftDerivCLM_apply_le hR hG (norm_graphonODE_le_one hR hNN hG hx hs.1.le)
        (ψ s))
    r ⟨hr, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, abs_of_nonneg hr, mul_comm] at hgr
  exact hgr

/-- Explicit Grönwall operator-norm bound on `fderiv ℝ (graphonODE rUni rPair G r) x` for `x` in
`IsStateDensityProfile` and `r ≥ 0`. -/
theorem norm_fderiv_graphonODE_le_of_isStateDensityProfile {S : Type*} [Fintype S]
    [DecidableEq S] {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x : GraphonStateL2 S} (hx : IsStateDensityProfile x) {r : ℝ} (hr : 0 ≤ r) :
    ‖fderiv ℝ (graphonODE rUni rPair G r) x‖ ≤
      Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * r) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    (norm_fderiv_graphonODE_apply_le_of_isStateDensityProfile hR hNN hG hx hr)

end Papers.arxiv_2405_08623
