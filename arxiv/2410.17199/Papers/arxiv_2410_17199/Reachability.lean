module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v2),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2410_17199.Defs
public import Papers.arxiv_2410_17199.FlowEstimates
public import Papers.arxiv_2410_17199.ForwardAsymptotics
public import Papers.arxiv_2410_17199.ForwardExpansion
public import Papers.arxiv_2410_17199.LinearControl
public import Papers.arxiv_2410_17199.Representations
public import Papers.arxiv_2410_17199.SecondDerivFlow
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear and Nonlinear Reachability, Canonical Subspaces, Contraction, and `C²` Drift

Formalization of Sections 3.4 and 4 of Tamekue, Chen, and Ching (`arXiv:2410.17199v2`) under
standard Lean axioms:

* **Linear reachability (`Section 3.4.1`)**: complete constant-input controllability iff `k = d`
  and `inputOp B` is surjective (equivalently invertible `B`), and Haar-null / proper-subset
  reachability otherwise.
* **Nonlinear reachability (`Section 3.4.2`)**: Grönwall Lipschitz bound giving Haar-null
  `cReachableSet` and `scReachableSet` when `k < d` or `inputOp B` is non-surjective; full-rank
  Banach contraction giving small-time complete constant controllability and arbitrary-horizon
  two-piece step controllability.
* **Canonical input matrices (`pro:c-recheable set for canonical matrices`,
  `rmk:nonlinear underactuated approximate reachable set`)**: `φ_T(x₀) + ker M_T(x₀)`
  characterization at order `O(T³)` (`O(T²)`) with `dim (ker M_T(x₀)) = k` and QR basis.
* **Contraction and unbounded `C²` drifts (`Section 4`)**: universal `SpectralNonResonance` and
  exponential contraction under `‖W‖ < λ_min(D)`, the `UnboundedC2Drift` framework with
  chronological representations, `HopfieldNetwork` embedding, and `Real.softplus` witnesses.

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v2`, L764–891):
  Section 3.4.1, Section 3.4.2, and Section 4.

## Formalization Notes

In addition to the `O(T³)` endpoint scaling in `ForwardAsymptotics.lean`, Section 3.4.2 (L799)
omits `i` and `)` in `i 2πℓ/τ ∉ σ(DN(φ_T(x⁰)))` and states `R_{sc}(τ, T, x⁰) = R_c(τ, x⁰)` for
`T ≤ τ`, which holds at `T = τ` (`scReachableSet_self_eq_cReachableSet`) but fails for
`0 < T < τ` (where `R_{sc}(τ, T, x⁰) = R_c(T, x⁰)` by `scReachableSet_eq_cReachableSet_of_lt`;
disproved in `Errata.lean`). -/

open Asymptotics Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2410_17199

section LinearReachability

private lemma eq_dim_of_surjective_inputOp {d k : ℕ} (hkd : k ≤ d)
    {B : Matrix (Fin d) (Fin k) ℝ} (hsurj : Function.Surjective (inputOp B)) : k = d := by
  have hle : d ≤ k := calc
    d = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := finrank_euclideanSpace_fin.symm
    _ = Module.finrank ℝ (LinearMap.range (inputOp B).toLinearMap) := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := (inputOp B).toLinearMap.finrank_range_le
    _ = k := finrank_euclideanSpace_fin
  exact le_antisymm hkd hle

private lemma range_inputOp_ne_top {d k : ℕ} (hkd : k ≤ d) {B : Matrix (Fin d) (Fin k) ℝ}
    (h : k < d ∨ ¬ Function.Surjective (inputOp B)) :
    LinearMap.range (inputOp B).toLinearMap ≠ ⊤ := fun htop ↦ by
  have hsurj := LinearMap.range_eq_top.mp htop
  exact h.elim (fun hlt ↦ hlt.ne (eq_dim_of_surjective_inputOp hkd hsurj)) (fun hns ↦ hns hsurj)

private lemma neZero_dim_of_lt_or_not_surjective {d k : ℕ} (hkd : k ≤ d)
    {B : Matrix (Fin d) (Fin k) ℝ} (h : k < d ∨ ¬ Function.Surjective (inputOp B)) :
    NeZero d := ⟨fun hd ↦ by
  subst hd
  exact h.elim (Nat.not_lt_zero k) (fun hns ↦ hns fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)⟩

private lemma volume_univ_pos (d : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ :=
  isOpen_univ.measure_pos volume Set.univ_nonempty

private def reindexEuclidean {d k : ℕ} (he : k = d) :
    EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin d) where
  toFun u := WithLp.toLp 2 fun j ↦ u ((Fin.castOrderIso he).symm j)
  invFun v := WithLp.toLp 2 fun j ↦ v (Fin.castOrderIso he j)
  left_inv u := by ext j; simp
  right_inv v := by ext j; simp

private lemma inputOp_reindex_eq {d k : ℕ} (he : k = d) (B : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    inputOp (B.reindex (Equiv.refl _) (Fin.castOrderIso he).toEquiv) (reindexEuclidean he u) =
      inputOp B u := by
  ext i
  simp only [inputOp_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, reindexEuclidean, Equiv.coe_fn_mk]
  exact Equiv.sum_comp (Fin.castOrderIso he).symm.toEquiv (fun j ↦ B i j * u j)

private lemma inputOp_eq_toEuclideanCLM {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    inputOp B = Matrix.toEuclideanCLM (𝕜 := ℝ) B := by
  ext u i; simp [inputOp_apply, Matrix.toEuclideanCLM_apply]

/-- For square `B` (`k = d`), `inputOp B` is surjective iff the reindexed matrix is a unit. -/
theorem surjective_inputOp_iff_isUnit {d k : ℕ} (he : k = d) (B : Matrix (Fin d) (Fin k) ℝ) :
    Function.Surjective (inputOp B) ↔
      IsUnit (B.reindex (Equiv.refl _) (Fin.castOrderIso he).toEquiv) := by
  let B' := B.reindex (Equiv.refl _) (Fin.castOrderIso he).toEquiv
  have hsurj_eq : Function.Surjective (inputOp B) ↔ Function.Surjective (inputOp B') :=
    ⟨fun h y ↦ let ⟨u, hu⟩ := h y; ⟨reindexEuclidean he u,
      (inputOp_reindex_eq he B u).trans hu⟩,
     fun h y ↦ let ⟨v, hv⟩ := h y; ⟨(reindexEuclidean he).symm v, by
      simpa only [Equiv.apply_symm_apply] using
        (inputOp_reindex_eq he B ((reindexEuclidean he).symm v)).symm.trans hv⟩⟩
  have hbij : Function.Surjective (inputOp B') ↔ Function.Bijective (inputOp B') :=
    ⟨fun h ↦ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (inputOp B').toLinearMap) rfl).mpr h, h⟩, fun h ↦ h.2⟩
  rw [hsurj_eq, hbij, ← ContinuousLinearMap.isUnit_iff_bijective, inputOp_eq_toEuclideanCLM,
    isUnit_toEuclideanCLM_iff]

private lemma isUnit_expSubOneInvMul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    (hT : T ≠ 0) (hspec : SpectralNonResonance A T) :
    IsUnit ((NormedSpace.exp (T • A) - 1)⁻¹ * A) := by
  obtain ⟨hA_unit, hE_unit⟩ := (spectralNonResonance_iff_isUnit_exp_sub_one_and A hT).mp hspec
  have hE_inv : IsUnit (NormedSpace.exp (T • A) - 1)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hE_unit).ringInverse
  exact hE_inv.mul hA_unit

section LinearNet

variable {d k : ℕ} {decay : Fin d → ℝ} {hdecay : ∀ i, 0 < decay i}
  {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ} {hkd : k ≤ d}

/-- Linear complete constant-input controllability holds iff `k = d` and `inputOp B` is
surjective (`Section 3.4.1`). -/
theorem linearNetwork_isCompletelyCControllable_iff {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T) :
    (linearNetwork decay hdecay W B hkd).IsCompletelyCControllable T ↔
      k = d ∧ Function.Surjective (inputOp B) := by
  let net := linearNetwork decay hdecay W B hkd
  let M := (NormedSpace.exp (T • net.systemMatrix) - 1)⁻¹ * net.systemMatrix
  have hL_bij := ContinuousLinearMap.isUnit_iff_bijective.mp
    ((isUnit_toEuclideanCLM_iff M).mpr (isUnit_expSubOneInvMul hT.ne' hspec))
  rw [HopfieldNetwork.isCompletelyCControllable_def]
  refine ⟨fun hc ↦ ?_, fun ⟨_, hsurj⟩ x₀ ↦ by
    ext x₁; simp only [Set.mem_univ, iff_true, linearNetwork_mem_cReachableSet_iff hT hspec]
    exact hsurj _⟩
  have hsurj : Function.Surjective (inputOp B) := fun y ↦ by
    obtain ⟨x₁, hx₁⟩ := hL_bij.2 y
    have hlin := (linearNetwork_mem_cReachableSet_iff hT hspec 0 x₁).mp
      ((hc 0).symm ▸ Set.mem_univ x₁)
    simp only [map_zero, sub_zero] at hlin
    rwa [show Matrix.toEuclideanCLM (𝕜 := ℝ) _ x₁ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M x₁ from rfl, hx₁] at hlin
  exact ⟨eq_dim_of_surjective_inputOp hkd hsurj, hsurj⟩

/-- Square-`B` (`k = d`) `IsUnit` characterization of linear complete controllability
(`Section 3.4.1`). -/
theorem linearNetwork_isCompletelyCControllable_iff_isUnit (he : k = d) {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T) :
    (linearNetwork decay hdecay W B hkd).IsCompletelyCControllable T ↔
      IsUnit (B.reindex (Equiv.refl _) (Fin.castOrderIso he).toEquiv) := by
  rw [linearNetwork_isCompletelyCControllable_iff hT hspec, ← surjective_inputOp_iff_isUnit he B]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨he, h⟩⟩

/-- Square-`B` (`k = d`) determinant characterization of linear complete controllability
(`Section 3.4.1`). -/
theorem linearNetwork_isCompletelyCControllable_iff_det_ne_zero (he : k = d) {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T) :
    (linearNetwork decay hdecay W B hkd).IsCompletelyCControllable T ↔
      (B.reindex (Equiv.refl _) (Fin.castOrderIso he).toEquiv).det ≠ 0 := by
  rw [linearNetwork_isCompletelyCControllable_iff_isUnit he hT hspec,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- In the underactuated or rank-deficient linear case, `R_c(T, x⁰)` is Haar-null
(`Section 3.4.1`). -/
theorem linearNetwork_cReachableSet_measure_zero_of_not_surjective {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T)
    (h : k < d ∨ ¬ Function.Surjective (inputOp B)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    volume ((linearNetwork decay hdecay W B hkd).cReachableSet T x₀) = 0 := by
  let net := linearNetwork decay hdecay W B hkd; let A := net.systemMatrix
  let M := (NormedSpace.exp (T • A) - 1)⁻¹ * A
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) M; let Linv := Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
  have hM_det := (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_expSubOneInvMul hT.ne' hspec)
  have hLinv_eq : L * Linv = 1 ∧ Linv * L = 1 := by
    simp only [L, Linv, ← map_mul, Matrix.mul_nonsing_inv M hM_det,
      Matrix.nonsing_inv_mul M hM_det, map_one, and_self]
  have hLLinv : ∀ z, L (Linv z) = z := fun z ↦ congrArg (· z) hLinv_eq.1
  have hLinvL : ∀ z, Linv (L z) = z := fun z ↦ congrArg (· z) hLinv_eq.2
  let y₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • A)) x₀
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ Linv z + y₀
  have himg : net.cReachableSet T x₀ = f '' (LinearMap.range (inputOp B).toLinearMap) := by
    ext x₁; rw [linearNetwork_mem_cReachableSet_iff hT hspec x₀ x₁]
    exact ⟨fun hx ↦ ⟨L (x₁ - y₀), hx, by dsimp only [f]; rw [hLinvL, sub_add_cancel]⟩,
      fun ⟨z, hz, hzx⟩ ↦ by
        rw [← hzx]; dsimp only [f]; rwa [add_sub_cancel_right, show
          Matrix.toEuclideanCLM (𝕜 := ℝ) M (Linv z) = L (Linv z) from rfl, hLLinv]⟩
  have hlip : LipschitzWith ‖Linv‖₊ f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [f, dist_eq_norm, add_sub_add_right_eq_sub] using
      Linv.lipschitzWith.dist_le_mul a b
  rw [himg]
  exact hlip.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl
    (Measure.addHaar_submodule volume _ (range_inputOp_ne_top hkd h))

/-- Underactuated or rank-deficient linear `R_c(T, x⁰)` is a proper subset of `ℝ^d`
(`Section 3.4.1`). -/
theorem linearNetwork_cReachableSet_ssubset_univ_of_not_surjective {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T)
    (h : k < d ∨ ¬ Function.Surjective (inputOp B)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (linearNetwork decay hdecay W B hkd).cReachableSet T x₀ ⊂ Set.univ := by
  rw [ssubset_univ_iff]; intro heq
  exact (volume_univ_pos d).ne'
    (heq ▸ linearNetwork_cReachableSet_measure_zero_of_not_surjective hT hspec h x₀)

end LinearNet

end LinearReachability

section NonlinearReachability

private lemma lipschitzWith_add_const_right {E : Type*} [NormedAddCommGroup E] {f : E → E}
    {K : ℝ≥0} (hf : LipschitzWith K f) (v : E) : LipschitzWith K (fun y ↦ f y + v) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hf.dist_le_mul x y

theorem HopfieldNetwork.lipschitzWith_drift_add_const {d k : ℕ} (net : HopfieldNetwork d k)
    (v : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (‖net.decayMatrix‖ + ‖net.W‖).toNNReal (fun y ↦ net.drift y + v) :=
  lipschitzWith_add_const_right net.lipschitzWith_drift_base v

/-- Solution of `x' = net.drift x + v`, `x(0) = x₀` parameterized by `v : ℝ^d`. -/
noncomputable def HopfieldNetwork.flowOfConstInput {d k : ℕ} (net : HopfieldNetwork d k)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  TauCeti.flowOfLipschitz (fun y ↦ net.drift y + v) (net.lipschitzWith_drift_add_const v) t x₀

theorem HopfieldNetwork.flowOfConstInput_def {d k : ℕ} (net : HopfieldNetwork d k)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.flowOfConstInput v t x₀ = TauCeti.flowOfLipschitz (fun y ↦ net.drift y + v)
      (net.lipschitzWith_drift_add_const v) t x₀ := by rfl

@[simp] theorem HopfieldNetwork.flowOfConstInput_zero_time {d k : ℕ} (net : HopfieldNetwork d k)
    (v x₀ : EuclideanSpace ℝ (Fin d)) : net.flowOfConstInput v 0 x₀ = x₀ := by
  simp [HopfieldNetwork.flowOfConstInput_def]

theorem HopfieldNetwork.continuous_flowOfConstInput {d k : ℕ} (net : HopfieldNetwork d k)
    (v x₀ : EuclideanSpace ℝ (Fin d)) : Continuous (fun t ↦ net.flowOfConstInput v t x₀) :=
  (TauCeti.flowOfLipschitz (fun y ↦ net.drift y + v)
    (net.lipschitzWith_drift_add_const v)).continuous continuous_id continuous_const

theorem HopfieldNetwork.flowOfConstInput_eq_add_integral {d k : ℕ} (net : HopfieldNetwork d k)
    (v x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : net.flowOfConstInput v t x₀ =
      x₀ + ∫ s in (0 : ℝ)..t, (net.drift (net.flowOfConstInput v s x₀) + v) :=
  TauCeti.flowOfLipschitz_eq_add_integral (net.lipschitzWith_drift_add_const v) x₀ t

theorem HopfieldNetwork.flowOfConstInput_inputOp {d k : ℕ} (net : HopfieldNetwork d k)
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.flowOfConstInput (inputOp net.B u) t x₀ = net.stateSol u t x₀ := by
  rw [HopfieldNetwork.flowOfConstInput_def, HopfieldNetwork.stateSol_def]
  exact TauCeti.flowOfLipschitz_apply_eq_of_eqOn _ _ fun _ _ ↦ by
    simp [HopfieldNetwork.controlledDrift_def]

private lemma norm_flowOfLipschitz_add_sub_le_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    (v₁ v₂ x₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.flowOfLipschitz (fun y ↦ f y + v₁) (lipschitzWith_add_const_right hf v₁) t x₀ -
        TauCeti.flowOfLipschitz (fun y ↦ f y + v₂)
          (lipschitzWith_add_const_right hf v₂) t x₀‖ ≤
      t * Real.exp ((K : ℝ) * t) * ‖v₁ - v₂‖ := by
  let y : E → ℝ → E := fun v r ↦
    TauCeti.flowOfLipschitz (fun z ↦ f z + v) (lipschitzWith_add_const_right hf v) r x₀
  let φ : ℝ → ℝ := fun r ↦ ‖y v₁ r - y v₂ r‖
  have hy : ∀ v, Continuous (y v) := fun v ↦
    (TauCeti.flowOfLipschitz _ (lipschitzWith_add_const_right hf v)).continuous
      continuous_id continuous_const
  have hφ : Continuous φ := ((hy v₁).sub (hy v₂)).norm
  have hgron : ∀ r ∈ Icc 0 t, φ r ≤ t * ‖v₁ - v₂‖ + (K : ℝ) * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hi : ∀ v, IntervalIntegrable (fun s ↦ f (y v s) + v) volume 0 r := fun v ↦
      ((hf.continuous.comp (hy v)).add continuous_const).intervalIntegrable 0 r
    have hdiff : y v₁ r - y v₂ r =
        ∫ s in (0 : ℝ)..r, ((f (y v₁ s) - f (y v₂ s)) + (v₁ - v₂)) := by
      dsimp only [y]
      rw [TauCeti.flowOfLipschitz_eq_add_integral _ x₀ r,
        TauCeti.flowOfLipschitz_eq_add_integral _ x₀ r, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hi v₁) (hi v₂)]
      exact intervalIntegral.integral_congr fun s _ ↦ by abel
    have hnorm : φ r ≤ ∫ s in (0 : ℝ)..r, ((K : ℝ) * φ s + ‖v₁ - v₂‖) := by
      change ‖y v₁ r - y v₂ r‖ ≤ _; rw [hdiff]
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        (intervalIntegral.integral_mono_on hr.1
          ((((hf.continuous.comp (hy v₁)).sub (hf.continuous.comp (hy v₂))).add
            continuous_const).intervalIntegrable 0 r).norm
          (((continuous_const.mul hφ).add continuous_const).intervalIntegrable 0 r)
          fun s _ ↦ (norm_add_le _ _).trans (add_le_add
            (by simpa only [dist_eq_norm, φ] using hf.dist_le_mul (y v₁ s) (y v₂ s)) le_rfl))
    rw [intervalIntegral.integral_add ((hφ.intervalIntegrable 0 r).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm
    linarith [mul_le_mul_of_nonneg_right hr.2 (norm_nonneg (v₁ - v₂))]
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ.continuousOn K.coe_nonneg hgron
    t ⟨ht, le_rfl⟩
  rw [sub_zero] at hle
  simpa only [φ, y, mul_assoc, mul_comm (‖v₁ - v₂‖) (Real.exp ((K : ℝ) * t))] using hle

private lemma flowOfLipschitz_add_neg_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) (v x₀ : E) (t : ℝ)
    (hf_neg : LipschitzWith K (fun y ↦ -f y + (-v))) :
    TauCeti.flowOfLipschitz (fun y ↦ f y + v) (lipschitzWith_add_const_right hf v) t x₀ =
      TauCeti.flowOfLipschitz (fun y ↦ -f y + (-v)) hf_neg (-t) x₀ := by
  let γ : ℝ → E := fun r ↦
    TauCeti.flowOfLipschitz (fun y ↦ f y + v) (lipschitzWith_add_const_right hf v) (-r) x₀
  have hγ : ∀ r : ℝ, HasDerivAt γ (-f (γ r) + (-v)) r := fun r ↦
    ((TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_add_const_right hf v) x₀ (-r)).scomp r
      (hasDerivAt_neg r)).congr_deriv (by simp only [neg_one_smul, γ]; abel)
  simpa only [γ, neg_neg, neg_zero, Flow.map_zero_apply] using
    TauCeti.eq_flowOfLipschitz hf_neg hγ (-t)

private lemma norm_flowOfLipschitz_add_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) (v₁ v₂ x₀ : E) (t : ℝ) :
    ‖TauCeti.flowOfLipschitz (fun y ↦ f y + v₁) (lipschitzWith_add_const_right hf v₁) t x₀ -
        TauCeti.flowOfLipschitz (fun y ↦ f y + v₂)
          (lipschitzWith_add_const_right hf v₂) t x₀‖ ≤
      |t| * Real.exp ((K : ℝ) * |t|) * ‖v₁ - v₂‖ := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using norm_flowOfLipschitz_add_sub_le_of_nonneg hf v₁ v₂ x₀ ht
  · have hf_neg : LipschitzWith K (fun y ↦ -f y) := hf.neg
    rw [flowOfLipschitz_add_neg_time hf v₁ x₀ t (lipschitzWith_add_const_right hf_neg (-v₁)),
      flowOfLipschitz_add_neg_time hf v₂ x₀ t (lipschitzWith_add_const_right hf_neg (-v₂))]
    simpa only [norm_neg, neg_sub_neg, norm_sub_rev, abs_of_nonpos ht] using
      norm_flowOfLipschitz_add_sub_le_of_nonneg hf_neg (-v₁) (-v₂) x₀ (neg_nonneg.mpr ht)

/-- Grönwall bound for constant-input dependence. -/
theorem HopfieldNetwork.norm_flowOfConstInput_sub_le {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖net.flowOfConstInput v₁ T x₀ - net.flowOfConstInput v₂ T x₀‖ ≤
      |T| * Real.exp (net.driftLipschitzConst * |T|) * ‖v₁ - v₂‖ := by
  have hK : ((‖net.decayMatrix‖ + ‖net.W‖).toNNReal : ℝ) = net.driftLipschitzConst := by
    rw [Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _)), net.norm_decayMatrix,
      HopfieldNetwork.driftLipschitzConst_def]
  rw [HopfieldNetwork.flowOfConstInput_def, HopfieldNetwork.flowOfConstInput_def, ← hK]
  exact norm_flowOfLipschitz_add_sub_le net.lipschitzWith_drift_base v₁ v₂ x₀ T

/-- Global Lipschitz continuity of `v ↦ net.flowOfConstInput v T x₀` (`Section 3.4.2`). -/
theorem HopfieldNetwork.lipschitzWith_stateSol_of_input {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (|T| * Real.exp (net.driftLipschitzConst * |T|)).toNNReal
      (fun v ↦ net.flowOfConstInput v T x₀) :=
  LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    exact net.norm_flowOfConstInput_sub_le v₁ v₂ T x₀

theorem HopfieldNetwork.cReachableSet_eq_image_flowOfConstInput {d k : ℕ}
    (net : HopfieldNetwork d k) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.cReachableSet T x₀ = (fun v ↦ net.flowOfConstInput v T x₀) ''
      (LinearMap.range (inputOp net.B).toLinearMap : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x₁; rw [net.mem_cReachableSet_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨inputOp net.B u, ⟨u, rfl⟩,
      (net.flowOfConstInput_inputOp u T x₀).trans hu⟩,
    fun ⟨v, ⟨u, huv⟩, hv⟩ ↦ ⟨u, (net.flowOfConstInput_inputOp u T x₀).symm.trans (huv ▸ hv)⟩⟩

/-- Underactuated or rank-deficient nonlinear `R_c(T, x⁰)` is Haar-null (`Section 3.4.2`). -/
theorem HopfieldNetwork.cReachableSet_measure_zero_of_not_surjective {d k : ℕ}
    (net : HopfieldNetwork d k) (h : k < d ∨ ¬ Function.Surjective (inputOp net.B))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : volume (net.cReachableSet T x₀) = 0 := by
  have _ : NeZero d := neZero_dim_of_lt_or_not_surjective net.kLeD h
  rw [net.cReachableSet_eq_image_flowOfConstInput]
  exact (net.lipschitzWith_stateSol_of_input T x₀).lipschitzOnWith.addHaar_image_eq_zero
    volume volume le_rfl (Measure.addHaar_submodule volume _ (range_inputOp_ne_top net.kLeD h))

/-- Underactuated or rank-deficient nonlinear `R_c(T, x⁰)` is a proper subset of `ℝ^d`
(`Section 3.4.2`). -/
theorem HopfieldNetwork.cReachableSet_ssubset_univ_of_not_surjective {d k : ℕ}
    (net : HopfieldNetwork d k) (h : k < d ∨ ¬ Function.Surjective (inputOp net.B))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : net.cReachableSet T x₀ ⊂ Set.univ := by
  rw [ssubset_univ_iff]; intro heq
  exact (volume_univ_pos d).ne' (heq ▸ net.cReachableSet_measure_zero_of_not_surjective h T x₀)

/-- Underactuated or rank-deficient Hopfield networks are not completely controllable
(`Section 3.4.2`). -/
theorem HopfieldNetwork.not_isCompletelyCControllable_of_not_surjective {d k : ℕ}
    (net : HopfieldNetwork d k) (h : k < d ∨ ¬ Function.Surjective (inputOp net.B)) (T : ℝ) :
    ¬ net.IsCompletelyCControllable T := by
  rw [HopfieldNetwork.isCompletelyCControllable_def]
  intro hc; exact (net.cReachableSet_ssubset_univ_of_not_surjective h T 0).ne (hc 0)

theorem HopfieldNetwork.scReachableSet_eq_cReachableSet_flow {d k : ℕ} (net : HopfieldNetwork d k)
    {τ T : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.scReachableSet τ T x₀ = net.cReachableSet τ (net.flow (T - τ) x₀) := by
  ext x₁; simp [HopfieldNetwork.mem_scReachableSet_iff, HopfieldNetwork.mem_cReachableSet_iff,
    net.stepStateSol_final hτ hτT]

/-- At `T = τ` (`0 ≤ τ`), `R_{sc}(τ, τ, x⁰) = R_c(τ, x⁰)` (`Section 3.4.2`, L799). -/
theorem HopfieldNetwork.scReachableSet_self_eq_cReachableSet {d k : ℕ}
    (net : HopfieldNetwork d k) {τ : ℝ} (hτ : 0 ≤ τ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.scReachableSet τ τ x₀ = net.cReachableSet τ x₀ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · ext x₁; simp [HopfieldNetwork.mem_scReachableSet_iff, HopfieldNetwork.mem_cReachableSet_iff,
      net.stepStateSol_of_le le_rfl]
  · rw [net.scReachableSet_eq_cReachableSet_flow hτ_pos le_rfl x₀, sub_self, net.flow_zero]

/-- When `T < τ`, `stepControl τ T u` equals `u` on `[0, T]`, so
`R_{sc}(τ, T, x⁰) = R_c(T, x⁰)` (`Section 3.4.2`, L799). -/
theorem HopfieldNetwork.scReachableSet_eq_cReachableSet_of_lt {d k : ℕ}
    (net : HopfieldNetwork d k) {τ T : ℝ} (hTτ : T < τ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.scReachableSet τ T x₀ = net.cReachableSet T x₀ := by
  ext x₁; simp [HopfieldNetwork.mem_scReachableSet_iff, HopfieldNetwork.mem_cReachableSet_iff,
    net.stepStateSol_of_lt hTτ]

theorem HopfieldNetwork.scReachableSet_eq_singleton_of_nonpos {d k : ℕ}
    (net : HopfieldNetwork d k) {τ T : ℝ} (hτ : τ ≤ 0) (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.scReachableSet τ T x₀ = {net.flow T x₀} := by
  ext x₁; simp only [HopfieldNetwork.mem_scReachableSet_iff, mem_singleton_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ net.stepStateSol_of_le hτT x₀ u (by linarith),
    fun h ↦ h ▸ ⟨0, net.stepStateSol_of_le hτT x₀ 0 (by linarith)⟩⟩

/-- Underactuated or rank-deficient nonlinear `R_{sc}(τ, T, x⁰)` is Haar-null
(`Section 3.4.2`). -/
theorem HopfieldNetwork.scReachableSet_measure_zero_of_not_surjective {d k : ℕ}
    (net : HopfieldNetwork d k) (h : k < d ∨ ¬ Function.Surjective (inputOp net.B))
    (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : volume (net.scReachableSet τ T x₀) = 0 := by
  have _ : NeZero d := neZero_dim_of_lt_or_not_surjective net.kLeD h
  rcases le_or_gt τ T with hτT | hTτ
  · rcases lt_or_ge 0 τ with hτ | hτ
    · rw [net.scReachableSet_eq_cReachableSet_flow hτ hτT]
      exact net.cReachableSet_measure_zero_of_not_surjective h τ (net.flow (T - τ) x₀)
    · rw [net.scReachableSet_eq_singleton_of_nonpos hτ hτT,
        show ({net.flow T x₀} : Set (EuclideanSpace ℝ (Fin d))) = (fun _ ↦ net.flow T x₀) ''
          ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) by
            ext z; simp]
      exact (LipschitzWith.const (net.flow T x₀)).lipschitzOnWith.addHaar_image_eq_zero
        volume volume le_rfl (Measure.addHaar_submodule volume ⊥ bot_ne_top)
  · rw [net.scReachableSet_eq_cReachableSet_of_lt hTτ]
    exact net.cReachableSet_measure_zero_of_not_surjective h T x₀

/-- Underactuated or rank-deficient nonlinear `R_{sc}(τ, T, x⁰)` is a proper subset of `ℝ^d`
(`Section 3.4.2`). -/
theorem HopfieldNetwork.scReachableSet_ssubset_univ_of_not_surjective {d k : ℕ}
    (net : HopfieldNetwork d k) (h : k < d ∨ ¬ Function.Surjective (inputOp net.B))
    (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : net.scReachableSet τ T x₀ ⊂ Set.univ := by
  rw [ssubset_univ_iff]; intro heq
  exact (volume_univ_pos d).ne' (heq ▸ net.scReachableSet_measure_zero_of_not_surjective h τ T x₀)

private lemma exp_half_lt_two_reach : Real.exp (1 / 2 : ℝ) < 2 :=
  (sq_lt_sq₀ (Real.exp_nonneg _) (by norm_num)).mp (by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9])

private lemma exists_flowOfConstInput_eq_of_small_time {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (4 * net.driftLipschitzConst)) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    ∃ v : EuclideanSpace ℝ (Fin d), net.flowOfConstInput v T x₀ = x₁ := by
  let E := EuclideanSpace ℝ (Fin d); let Λ := net.driftLipschitzConst
  let y : E → ℝ → E := fun v t ↦ net.flowOfConstInput v t x₀
  have hΛ := net.driftLipschitzConst_pos
  have h4ΛT : 4 * Λ * T ≤ 1 := (le_div_iff₀' (by positivity : 0 < 4 * Λ)).mp hT1
  have hint : ∀ v, IntervalIntegrable (fun t ↦ net.drift (y v t)) volume 0 T := fun v ↦
    (net.lipschitzWith_drift.continuous.comp
      (net.continuous_flowOfConstInput v x₀)).intervalIntegrable 0 T
  let F : E → E := fun v ↦ T⁻¹ • (x₁ - x₀ - ∫ t in (0 : ℝ)..T, net.drift (y v t))
  have hlipF : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    have hdiff : F v₁ - F v₂ =
        T⁻¹ • ∫ t in (0 : ℝ)..T, (net.drift (y v₂ t) - net.drift (y v₁ t)) := by
      dsimp only [F]; rw [← smul_sub, sub_sub_sub_cancel_left,
        ← intervalIntegral.integral_sub (hint v₂) (hint v₁)]
    have hint_le : ‖∫ t in (0 : ℝ)..T, (net.drift (y v₂ t) - net.drift (y v₁ t))‖ ≤
        Λ * T * Real.exp (Λ * T) * ‖v₁ - v₂‖ * T := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_pos hT0])
      rw [uIoc_of_le hT0.le] at ht
      have hdrift : ‖net.drift (y v₂ t) - net.drift (y v₁ t)‖ ≤ Λ * ‖y v₂ t - y v₁ t‖ := by
        simpa only [dist_eq_norm, Real.coe_toNNReal _ hΛ.le, Λ] using
          net.lipschitzWith_drift.dist_le_mul _ _
      have hy : ‖y v₂ t - y v₁ t‖ ≤ T * Real.exp (Λ * T) * ‖v₁ - v₂‖ := by
        rw [norm_sub_rev]
        refine (net.norm_flowOfConstInput_sub_le v₁ v₂ t x₀).trans ?_
        rw [abs_of_nonneg ht.1.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul ht.2 (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 hΛ.le)) (Real.exp_pos _).le hT0.le) (norm_nonneg _)
      exact hdrift.trans ((mul_le_mul_of_nonneg_left hy hΛ.le).trans_eq (by ring))
    have hcoef : Λ * T * Real.exp (Λ * T) ≤ 1 / 2 := by
      have hexp2 : Real.exp (Λ * T) ≤ 2 :=
        (Real.exp_le_exp.mpr (by linarith : Λ * T ≤ 1 / 2)).trans exp_half_lt_two_reach.le
      nlinarith [mul_nonneg hΛ.le hT0.le]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
    calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, (net.drift (y v₂ t) - net.drift (y v₁ t))‖
        ≤ T⁻¹ * (Λ * T * Real.exp (Λ * T) * ‖v₁ - v₂‖ * T) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hT0).le
      _ = Λ * T * Real.exp (Λ * T) * ‖v₁ - v₂‖ := by field_simp [hT0.ne']
      _ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  obtain ⟨v, hv_fix, -⟩ := hlipF.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨v, ?_⟩
  have hTv : T • v = x₁ - x₀ - ∫ t in (0 : ℝ)..T, net.drift (y v t) := by
    have h0 := congrArg (T • ·) hv_fix
    change T • F v = T • v at h0; dsimp only [F] at h0
    rw [smul_smul, mul_inv_cancel₀ hT0.ne', one_smul] at h0; exact h0.symm
  rw [net.flowOfConstInput_eq_add_integral v x₀ T,
    intervalIntegral.integral_add (hint v) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, hTv]
  abel

/-- Small-time complete constant-input controllability when `inputOp net.B` is surjective
(`Section 3.4.2`). -/
theorem HopfieldNetwork.isCompletelyCControllable_of_surjective_small_time {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hsurj : Function.Surjective (inputOp net.B))
    {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / (4 * net.driftLipschitzConst)) :
    net.IsCompletelyCControllable T := by
  rw [HopfieldNetwork.isCompletelyCControllable_def]
  intro x₀; ext x₁; simp only [Set.mem_univ, iff_true, net.mem_cReachableSet_iff]
  obtain ⟨v, hv⟩ := exists_flowOfConstInput_eq_of_small_time net hT0 hT1 x₀ x₁
  obtain ⟨u, hu⟩ := hsurj v
  exact ⟨u, by rwa [← net.flowOfConstInput_inputOp u T x₀, hu]⟩

private lemma not_and_surjective_imp_lt_or {d k : ℕ} (net : HopfieldNetwork d k)
    (hnot : ¬ (k = d ∧ Function.Surjective (inputOp net.B))) :
    k < d ∨ ¬ Function.Surjective (inputOp net.B) :=
  (eq_or_lt_of_le net.kLeD).elim (fun he ↦ Or.inr fun hs ↦ hnot ⟨he, hs⟩) Or.inl

/-- Necessary and sufficient condition for small-time complete constant-input controllability
(`Section 3.4.2`). -/
theorem HopfieldNetwork.isCompletelyCControllable_iff_of_small_time {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (4 * net.driftLipschitzConst)) :
    net.IsCompletelyCControllable T ↔ k = d ∧ Function.Surjective (inputOp net.B) :=
  ⟨fun hc ↦ by
      by_contra hnot
      exact net.not_isCompletelyCControllable_of_not_surjective
        (not_and_surjective_imp_lt_or net hnot) T hc,
   fun ⟨_, hs⟩ ↦ net.isCompletelyCControllable_of_surjective_small_time hs hT0 hT1⟩

/-- Square-`B` (`k = d`) `IsUnit` characterization of small-time complete constant controllability
(`Section 3.4.2`). -/
theorem HopfieldNetwork.isCompletelyCControllable_iff_isUnit_of_small_time {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (he : k = d) {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (4 * net.driftLipschitzConst)) :
    net.IsCompletelyCControllable T ↔
      IsUnit (net.B.reindex (Equiv.refl _) (Fin.castOrderIso he).toEquiv) := by
  rw [net.isCompletelyCControllable_iff_of_small_time hT0 hT1, ← surjective_inputOp_iff_isUnit he]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨he, h⟩⟩

/-- Full two-piece step-function reachable set `R_{sc}(τ, T, x⁰) = ℝ^d` (`0 < τ ≤ T`,
`Section 3.4.2`). -/
theorem HopfieldNetwork.scReachableSet_eq_univ_of_surjective {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hsurj : Function.Surjective (inputOp net.B))
    {T τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / (4 * net.driftLipschitzConst)) (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.scReachableSet τ T x₀ = Set.univ := by
  rw [net.scReachableSet_eq_cReachableSet_flow hτ0 hτT]
  have hc := net.isCompletelyCControllable_of_surjective_small_time hsurj hτ0 hτ1
  rw [HopfieldNetwork.isCompletelyCControllable_def] at hc
  exact hc (net.flow (T - τ) x₀)

/-- Necessary and sufficient condition for `R_{sc}(τ, T, x⁰) = ℝ^d` at small `τ ∈ (0, T]`
(`Section 3.4.2`). -/
theorem HopfieldNetwork.scReachableSet_eq_univ_iff_of_small_step {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) {T τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / (4 * net.driftLipschitzConst)) (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.scReachableSet τ T x₀ = Set.univ ↔ k = d ∧ Function.Surjective (inputOp net.B) :=
  ⟨fun heq ↦ by
      by_contra hnot
      exact (net.scReachableSet_ssubset_univ_of_not_surjective
        (not_and_surjective_imp_lt_or net hnot) τ T x₀).ne heq,
   fun ⟨_, hs⟩ ↦ net.scReachableSet_eq_univ_of_surjective hs hτ0 hτ1 hτT x₀⟩

/-- Arbitrary-horizon step controllability (`IsStepControllable T`) over `[0, T]` for every
`T > 0` when `k = d` and `inputOp net.B` is surjective (`Section 3.4.2`). -/
theorem HopfieldNetwork.isStepControllable_of_surjective {d k : ℕ}
    (net : HopfieldNetwork d k) (hsurj : Function.Surjective (inputOp net.B))
    {T : ℝ} (hT : 0 < T) : net.IsStepControllable T := by
  rw [HopfieldNetwork.isStepControllable_def]
  rcases eq_or_ne d 0 with rfl | hd
  · exact fun _ _ ↦ ⟨stepPiecewiseControl le_rfl hT.le 0, Subsingleton.elim _ _⟩
  · have : NeZero d := ⟨hd⟩; have hΛ := net.driftLipschitzConst_pos
    let τ : ℝ := min T (1 / (4 * net.driftLipschitzConst))
    have hτ0 : 0 < τ := lt_min hT (by positivity)
    intro x₀ x₁
    obtain ⟨u, hu⟩ := (net.mem_scReachableSet_iff).mp
      ((net.scReachableSet_eq_univ_of_surjective hsurj hτ0
        (min_le_right _ _) (min_le_left _ _) x₀).symm ▸ Set.mem_univ x₁)
    refine ⟨stepPiecewiseControl hτ0.le (min_le_left _ _) u, ?_⟩
    rwa [← net.stepStateSol_eq_piecewiseTerminalState hτ0 (min_le_left _ _) x₀ u]

/-- Square-`B` (`k = d`) `IsStepControllable` corollary (`Section 3.4.2`). -/
theorem HopfieldNetwork.isStepControllable_of_isUnit {d k : ℕ} (net : HopfieldNetwork d k)
    (he : k = d) (hB : IsUnit (net.B.reindex (Equiv.refl _) (Fin.castOrderIso he).toEquiv))
    {T : ℝ} (hT : 0 < T) : net.IsStepControllable T :=
  net.isStepControllable_of_surjective ((surjective_inputOp_iff_isUnit he net.B).mpr hB) hT

end NonlinearReachability

section CanonicalInputSubspace

/-- Canonical network-neuroscience input matrix `[e₁, …, e_k] ∈ M_{d, k}(ℝ)`. -/
def canonicalInputMatrix (d k : ℕ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

theorem canonicalInputMatrix_def (d k : ℕ) : canonicalInputMatrix d k =
    Matrix.of fun (i : Fin d) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl
@[simp] theorem canonicalInputMatrix_apply (d k : ℕ) (i : Fin d) (j : Fin k) :
    canonicalInputMatrix d k i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

theorem inputOp_canonicalInputMatrix {d k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (i : Fin d) :
    inputOp (canonicalInputMatrix d k) u i = if h : (i : ℕ) < k then u ⟨i, h⟩ else 0 := by
  rw [inputOp_apply_apply]
  by_cases h : (i : ℕ) < k
  · simp only [h, ↓reduceDIte, canonicalInputMatrix_apply]
    rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro j _ hj; simp [show (i : ℕ) ≠ (j : ℕ) from fun heq ↦ hj (Fin.ext heq.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceDIte, canonicalInputMatrix_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := j.isLt; simp [show (i : ℕ) ≠ (j : ℕ) by omega]

theorem inputOp_canonicalInputMatrix_castLE {d k : ℕ} (hkd : k ≤ d)
    (u : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    inputOp (canonicalInputMatrix d k) u (Fin.castLE hkd j) = u j := by
  rw [inputOp_canonicalInputMatrix]; simp [j.isLt]
theorem inputOp_canonicalInputMatrix_add {d k : ℕ} (hkd : k ≤ d)
    (u : EuclideanSpace ℝ (Fin k)) (r : Fin (d - k)) :
    inputOp (canonicalInputMatrix d k) u ⟨k + (r : ℕ), by have := r.isLt; omega⟩ = 0 := by
  rw [inputOp_canonicalInputMatrix, dite_eq_right_iff]; intro h; simp at h

section CanonNet

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Forward synthesis matrix `B_T(x₀) = [exp (T U_T(x₀)) - I]⁻¹ U_T(x₀)`. -/
noncomputable def HopfieldNetwork.canonSynthMat (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let U := -net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)
  (NormedSpace.exp (T • U) - 1)⁻¹ * U

theorem HopfieldNetwork.canonSynthMat_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.canonSynthMat T x₀ =
      (NormedSpace.exp (T • (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀))) -
        1)⁻¹ * (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) := by rfl

/-- Top `k` rows `V_T(x₀) ∈ M_{k, d}(ℝ)` of `B_T(x₀)`. -/
noncomputable def HopfieldNetwork.canonTopRows (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun i j ↦ net.canonSynthMat T x₀ (Fin.castLE net.kLeD i) j

theorem HopfieldNetwork.canonTopRows_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.canonTopRows T x₀ =
      Matrix.of fun i j ↦ net.canonSynthMat T x₀ (Fin.castLE net.kLeD i) j := by rfl

@[simp] theorem HopfieldNetwork.canonTopRows_apply (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin k) (j : Fin d) :
    net.canonTopRows T x₀ i j = net.canonSynthMat T x₀ (Fin.castLE net.kLeD i) j := by rfl

/-- Bottom `d - k` rows `M_T(x₀) ∈ M_{d - k, d}(ℝ)` of `B_T(x₀)`. -/
noncomputable def HopfieldNetwork.canonBotRows (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d - k)) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    net.canonSynthMat T x₀ ⟨k + (i : ℕ), by have := i.isLt; have := net.kLeD; omega⟩ j

theorem HopfieldNetwork.canonBotRows_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.canonBotRows T x₀ = Matrix.of fun (i : Fin (d - k)) (j : Fin d) ↦ net.canonSynthMat T x₀
      ⟨k + (i : ℕ), by have := i.isLt; have := net.kLeD; omega⟩ j := by rfl

@[simp] theorem HopfieldNetwork.canonBotRows_apply (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin (d - k)) (j : Fin d) : net.canonBotRows T x₀ i j = net.canonSynthMat T x₀
      ⟨k + (i : ℕ), by have := i.isLt; have := net.kLeD; omega⟩ j := by rfl

private lemma toEuclideanCLM_driftDeriv_at (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (-net.decayMatrix + net.W * net.actDerivDiag y) =
      fderiv ℝ net.drift y := by
  rw [map_add, map_neg, map_mul, ContinuousLinearMap.mul_def, ← net.driftDeriv_def y,
    net.fderiv_drift y]

theorem HopfieldNetwork.isUnit_canonSynthMat {T : ℝ} (hT : T ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    IsUnit (net.canonSynthMat T x₀) := isUnit_expSubOneInvMul hT hspec

theorem HopfieldNetwork.toEuclideanCLM_canonSynthMat_eq {T : ℝ} (hT : T ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (net.canonSynthMat T x₀) =
      (Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1)).comp
        (fderiv ℝ net.drift (net.flow T x₀)) := by
  let U_m := -net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)
  let E_m := NormedSpace.exp (T • U_m) - 1
  have hE_det : IsUnit E_m.det := (Matrix.isUnit_iff_isUnit_det E_m).mp
    ((spectralNonResonance_iff_isUnit_exp_sub_one_and _ hT).mp hspec).2
  let u : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ :=
    ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) E_m, Matrix.toEuclideanCLM (𝕜 := ℝ) E_m⁻¹,
      by change Matrix.toEuclideanCLM (𝕜 := ℝ) E_m * Matrix.toEuclideanCLM (𝕜 := ℝ) E_m⁻¹ = 1
         rw [← map_mul, Matrix.mul_nonsing_inv E_m hE_det, map_one],
      by change Matrix.toEuclideanCLM (𝕜 := ℝ) E_m⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) E_m = 1
         rw [← map_mul, Matrix.nonsing_inv_mul E_m hE_det, map_one]⟩
  have hE_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) E_m =
      NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1 := by
    dsimp only [E_m, U_m]
    rw [map_sub, map_one, Matrix.toEuclideanCLM_exp_smul, toEuclideanCLM_driftDeriv_at]
  have hinv_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) E_m⁻¹ =
      Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1) := by
    rw [← hE_clm]; exact (Ring.inverse_unit u).symm
  rw [HopfieldNetwork.canonSynthMat_def]
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (E_m⁻¹ * U_m) = _
  rw [map_mul, hinv_eq, toEuclideanCLM_driftDeriv_at]; rfl

theorem HopfieldNetwork.toEuclideanCLM_canonSynthMat_apply {T : ℝ} (hT : T ≠ 0)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (net.canonSynthMat T x₀) (x₁ - net.flow T x₀) =
      net.forwardExplicitRhs T x₀ x₁ := by
  rw [net.toEuclideanCLM_canonSynthMat_eq hT hspec, net.forwardExplicitRhs_def]

theorem HopfieldNetwork.surjective_canonBotRows_toEuclideanLin {T : ℝ} (hT : T ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    Function.Surjective (net.canonBotRows T x₀).toEuclideanLin := by
  intro y; let B_m := net.canonSynthMat T x₀
  have hB_bij := ContinuousLinearMap.isUnit_iff_bijective.mp
    ((isUnit_toEuclideanCLM_iff B_m).mpr (net.isUnit_canonSynthMat hT hspec))
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦
    if h : k ≤ (i : ℕ) then y ⟨(i : ℕ) - k, by have := i.isLt; omega⟩ else 0
  obtain ⟨z, hz⟩ := hB_bij.2 w; refine ⟨z, ?_⟩; ext r
  have hr : (net.canonBotRows T x₀).toEuclideanLin z r = (Matrix.toEuclideanCLM (𝕜 := ℝ) B_m z)
      ⟨k + (r : ℕ), by have := r.isLt; have := net.kLeD; omega⟩ := by
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec, dotProduct, HopfieldNetwork.canonBotRows_apply, B_m]
  rw [hr, hz]; simp [w]

/-- Dimension formula `dim (ker M_T(x₀)) = k` (`pro:c-recheable set for canonical matrices`). -/
theorem HopfieldNetwork.finrank_ker_canonBotRows {T : ℝ} (hT : T ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    Module.finrank ℝ (LinearMap.ker (net.canonBotRows T x₀).toEuclideanLin) = k := by
  have hrange := LinearMap.range_eq_top.mpr (net.surjective_canonBotRows_toEuclideanLin hT hspec)
  have hrk := (net.canonBotRows T x₀).toEuclideanLin.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
  have hkd : k ≤ d := net.kLeD; omega

/-- Exact solvability equivalence for `B = canonicalInputMatrix d k`
(`pro:c-recheable set for canonical matrices`). -/
theorem HopfieldNetwork.inputOp_canonicalInputMatrix_eq_forwardExplicitRhs_iff {T : ℝ}
    (hT : T ≠ 0) {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (u : EuclideanSpace ℝ (Fin k)) :
    inputOp (canonicalInputMatrix d k) u = net.forwardExplicitRhs T x₀ x₁ ↔
      u = WithLp.toLp 2 (net.canonTopRows T x₀ *ᵥ (x₁ - net.flow T x₀).ofLp) ∧
        x₁ - net.flow T x₀ ∈ LinearMap.ker (net.canonBotRows T x₀).toEuclideanLin := by
  rw [← net.toEuclideanCLM_canonSynthMat_apply hT hspec]
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hu, hker⟩ ↦ ?_⟩
  · ext j
    have hj := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z (Fin.castLE net.kLeD j)) heq
    rw [inputOp_canonicalInputMatrix_castLE net.kLeD u j] at hj
    simpa only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec, dotProduct, HopfieldNetwork.canonTopRows_apply] using hj
  · rw [LinearMap.mem_ker]; ext r
    have hr := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦
        z ⟨k + (r : ℕ), by have := r.isLt; have := net.kLeD; omega⟩) heq
    rw [inputOp_canonicalInputMatrix_add net.kLeD u r] at hr
    simpa only [Matrix.toLpLin_apply, Matrix.toEuclideanCLM_apply, PiLp.toLp_apply,
      Matrix.mulVec, dotProduct, HopfieldNetwork.canonBotRows_apply, PiLp.zero_apply] using
      hr.symm
  · subst hu; rw [LinearMap.mem_ker] at hker; ext i; rw [inputOp_canonicalInputMatrix]
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ↓reduceDIte, PiLp.toLp_apply, Matrix.toEuclideanCLM_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, HopfieldNetwork.canonTopRows_apply]; rfl
    · simp only [hi, ↓reduceDIte]
      have hr : (i : ℕ) - k < d - k := by have := i.isLt; omega
      have hkr := congrArg (fun z : EuclideanSpace ℝ (Fin (d - k)) ↦ z ⟨(i : ℕ) - k, hr⟩) hker
      simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
        HopfieldNetwork.canonBotRows_apply, PiLp.zero_apply] at hkr
      have hidx : (⟨k + ((i : ℕ) - k), by omega⟩ : Fin d) = i :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
      simpa only [hidx, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
        Matrix.mulVec, dotProduct] using hkr.symm

private lemma isBigO_sq_of_cube_reach {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : f =O[𝓝[>] 0] (fun T ↦ T ^ 3)) : f =O[𝓝[>] 0] (fun T ↦ T ^ 2) := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)] with T hT
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT.1.le 3),
    abs_of_nonneg (sq_nonneg T)]; nlinarith [sq_nonneg T, hT.1, hT.2]

/-- Forward direction of `pro:c-recheable set for canonical matrices`
(`\label{eq:c-recheable set for canonical matrices}`, L817): curves in `φ_T(x₀) + ker M_T(x₀)`
with `O(T)` shift are tracked at order `O(T³)`. -/
theorem HopfieldNetwork.isBigO_canonical_cReachable_approx
    (hB : net.B = canonicalInputMatrix d k)
    (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (hker : ∀ᶠ T in 𝓝[>] 0,
      x₁ T - net.flow T x₀ ∈ LinearMap.ker (net.canonBotRows T x₀).toEuclideanLin)
    (hshift : ∃ C, ∀ᶠ T in 𝓝[>] 0, ‖x₁ T - net.flow T x₀‖ ≤ C * T) :
    let u : ℝ → EuclideanSpace ℝ (Fin k) := fun T ↦
      WithLp.toLp 2 (net.canonTopRows T x₀ *ᵥ (x₁ T - net.flow T x₀).ofLp)
    (fun T ↦ net.stateSol (u T) T x₀ - x₁ T) =O[𝓝[>] 0] (fun T ↦ T ^ 3) := by
  intro u
  have hu : ∀ᶠ T in 𝓝[>] 0, inputOp net.B (u T) = net.forwardExplicitRhs T x₀ (x₁ T) := by
    filter_upwards [hspec, hker, self_mem_nhdsWithin] with T hsp hkr (hT : 0 < T)
    rw [hB]
    exact (net.inputOp_canonicalInputMatrix_eq_forwardExplicitRhs_iff hT.ne' hsp (u T)).mpr
      ⟨rfl, hkr⟩
  exact net.isBigO_stateSol_sub_target_of_forwardExplicitRhs x₀ x₁ u hspec hshift hu

/-- `O(T²)` corollary of `isBigO_canonical_cReachable_approx` matching
`\label{eq:c-recheable set for canonical matrices}` (L817). -/
theorem HopfieldNetwork.isBigO_sq_canonical_cReachable_approx
    (hB : net.B = canonicalInputMatrix d k)
    (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (hker : ∀ᶠ T in 𝓝[>] 0,
      x₁ T - net.flow T x₀ ∈ LinearMap.ker (net.canonBotRows T x₀).toEuclideanLin)
    (hshift : ∃ C, ∀ᶠ T in 𝓝[>] 0, ‖x₁ T - net.flow T x₀‖ ≤ C * T) :
    (fun T ↦ net.stateSol (WithLp.toLp 2 (net.canonTopRows T x₀ *ᵥ (x₁ T - net.flow T x₀).ofLp))
        T x₀ - x₁ T) =O[𝓝[>] 0] (fun T ↦ T ^ 2) :=
  isBigO_sq_of_cube_reach (net.isBigO_canonical_cReachable_approx hB x₀ x₁ hspec hker hshift)

private lemma clm_exp_sub_one_comp_ringInverse_mul_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) {U : E →L[ℝ] E} (hU : IsUnit U)
    (hE : IsUnit (NormedSpace.exp (T • U) - 1)) :
    ((Ring.inverse (NormedSpace.exp (T • U) - 1)).comp U).comp
        ((NormedSpace.exp (T • U) - 1).comp (Ring.inverse U)) = ContinuousLinearMap.id ℝ E := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let E_op := NormedSpace.exp (T • U) - 1
  have hcommU : Commute U E_op :=
    (((Commute.refl U).smul_right T).exp_right).sub_right (Commute.one_right U)
  have hcomm_inv : U * Ring.inverse E_op = Ring.inverse E_op * U := calc
    U * Ring.inverse E_op = (Ring.inverse E_op * E_op) * (U * Ring.inverse E_op) := by
      rw [Ring.inverse_mul_cancel E_op hE, one_mul]
    _ = Ring.inverse E_op * (U * E_op) * Ring.inverse E_op := by
      simp only [mul_assoc, hcommU.eq]
    _ = Ring.inverse E_op * U := by
      simp only [mul_assoc, Ring.mul_inverse_cancel E_op hE, mul_one]
  change (Ring.inverse E_op * U) * (E_op * Ring.inverse U) = 1
  rw [← hcomm_inv, mul_assoc U, ← mul_assoc (Ring.inverse E_op),
    Ring.inverse_mul_cancel E_op hE, one_mul, Ring.mul_inverse_cancel U hU]

private lemma clm_exp_sub_one_comp_ringInverse_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) {U : E →L[ℝ] E} (hU : IsUnit U) :
    (NormedSpace.exp (T • U) - 1).comp (Ring.inverse U) =
      T • oneSubExpNegDivSelf ℝ (-(T • U)) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hfac : NormedSpace.exp (T • U) - 1 = (T • oneSubExpNegDivSelf ℝ (-(T • U))) * U := by
    have h0 := congrArg Neg.neg (mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-(T • U)))
    simp only [neg_neg, neg_sub] at h0
    rw [← h0, (commute_oneSubExpNegDivSelf (-(T • U))).eq, ← mul_neg, neg_neg,
      mul_smul_comm, ← smul_mul_assoc]
  change (NormedSpace.exp (T • U) - 1) * Ring.inverse U = _
  rw [hfac, mul_assoc, Ring.mul_inverse_cancel U hU, mul_one]

/-- Converse direction of `pro:c-recheable set for canonical matrices`
(`\label{eq:c-recheable set for canonical matrices}`, L817): bounded canonical controls steer
within `O(T³)` of `φ_T(x₀) + ker M_T(x₀)`. -/
theorem HopfieldNetwork.isBigO_cReachable_to_canonical_subspace
    (hB : net.B = canonicalInputMatrix d k)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (hbd : ∃ M, ∀ᶠ T in 𝓝[>] 0, ‖u T‖ ≤ M) :
    let x_proj : ℝ → EuclideanSpace ℝ (Fin d) := fun T ↦
      net.flow T x₀ +
        ((NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1).comp
          (Ring.inverse (fderiv ℝ net.drift (net.flow T x₀))))
          (inputOp (canonicalInputMatrix d k) (u T))
    (∀ᶠ T in 𝓝[>] 0,
        x_proj T - net.flow T x₀ ∈ LinearMap.ker (net.canonBotRows T x₀).toEuclideanLin) ∧
      (fun T ↦ net.stateSol (u T) T x₀ - x_proj T) =O[𝓝[>] 0] (fun T ↦ T ^ 3) := by
  intro x_proj
  have hu_eq : ∀ᶠ T in 𝓝[>] 0,
      inputOp net.B (u T) = net.forwardExplicitRhs T x₀ (x_proj T) := by
    filter_upwards [hspec, self_mem_nhdsWithin] with T hsp (hT : 0 < T)
    have hid := clm_exp_sub_one_comp_ringInverse_mul_inv T
      (net.isUnit_fderiv_drift_of_spectralNonResonance hsp)
      (net.isUnit_exp_fderiv_drift_sub_one hT.ne' hsp)
    rw [net.forwardExplicitRhs_def, hB]; dsimp only [x_proj]
    rw [add_sub_cancel_left, ← ContinuousLinearMap.comp_apply, hid, ContinuousLinearMap.id_apply]
  have hker : ∀ᶠ T in 𝓝[>] 0,
      x_proj T - net.flow T x₀ ∈ LinearMap.ker (net.canonBotRows T x₀).toEuclideanLin := by
    filter_upwards [hspec, hu_eq, self_mem_nhdsWithin] with T hsp heq (hT : 0 < T)
    rw [hB] at heq
    exact ((net.inputOp_canonicalInputMatrix_eq_forwardExplicitRhs_iff hT.ne' hsp (u T)).mp heq).2
  refine ⟨hker, ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun T ↦ ?_)
    rw [show net.stateSol (u T) T x₀ - x_proj T = 0 from Subsingleton.elim _ _, norm_zero]; simp
  · have : NeZero d := ⟨hd⟩; obtain ⟨M₀, hM₀⟩ := hbd
    let M := max M₀ 0; let Λ := net.driftLipschitzConst
    have hΛ := net.driftLipschitzConst_pos
    let C := 2 * ‖inputOp (canonicalInputMatrix d k)‖ * M
    have hshift : ∃ C', ∀ᶠ T in 𝓝[>] 0, ‖x_proj T - net.flow T x₀‖ ≤ C' * T := by
      refine ⟨C, ?_⟩
      filter_upwards [hspec, hM₀, eventually_mem_set.mpr
        (Ioc_mem_nhdsGT (lt_min one_pos (by positivity : 0 < 1 / (2 * Λ))))] with T hsp hMu hT
      have hT0 : 0 < T := hT.1; let U := fderiv ℝ net.drift (net.flow T x₀)
      have hZ_half : ‖-(T • U)‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
        have h2 : 2 * Λ * T ≤ 1 :=
          (le_div_iff₀' (by positivity : 0 < 2 * Λ)).mp (hT.2.trans (min_le_right _ _))
        exact (mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le _) hT0.le).trans (by linarith)
      have hg_le : ‖oneSubExpNegDivSelf ℝ (-(T • U))‖ ≤ 2 := by
        have h1 := norm_add_le (oneSubExpNegDivSelf ℝ (-(T • U)) - 1)
          (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        rw [sub_add_cancel] at h1
        have hid : ‖(1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
          ContinuousLinearMap.norm_id_le
        exact h1.trans (by
          linarith [(norm_oneSubExpNegDivSelf_sub_one_le hZ_half).trans hZ_half, hid])
      have hBu : ‖inputOp (canonicalInputMatrix d k) (u T)‖ ≤
          ‖inputOp (canonicalInputMatrix d k)‖ * M :=
        ((inputOp (canonicalInputMatrix d k)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hMu.trans (le_max_left _ _)) (norm_nonneg _))
      dsimp only [x_proj]
      rw [add_sub_cancel_left, clm_exp_sub_one_comp_ringInverse_eq_smul T
        (net.isUnit_fderiv_drift_of_spectralNonResonance hsp)]
      calc ‖(T • oneSubExpNegDivSelf ℝ (-(T • U))) (inputOp (canonicalInputMatrix d k) (u T))‖
          ≤ ‖T • oneSubExpNegDivSelf ℝ (-(T • U))‖ *
              ‖inputOp (canonicalInputMatrix d k) (u T)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (T * 2) * (‖inputOp (canonicalInputMatrix d k)‖ * M) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hg_le hT0.le) hBu
              (norm_nonneg _) (by positivity)
        _ = C * T := by dsimp only [C]; ring
    exact net.isBigO_stateSol_sub_target_of_forwardExplicitRhs x₀ x_proj u hspec hshift hu_eq

/-- `O(T²)` corollary of `isBigO_cReachable_to_canonical_subspace` matching
`\label{eq:c-recheable set for canonical matrices}` (L817). -/
theorem HopfieldNetwork.isBigO_sq_cReachable_to_canonical_subspace
    (hB : net.B = canonicalInputMatrix d k)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (hbd : ∃ M, ∀ᶠ T in 𝓝[>] 0, ‖u T‖ ≤ M) :
    (fun T ↦ net.stateSol (u T) T x₀ - (net.flow T x₀ +
        ((NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1).comp
          (Ring.inverse (fderiv ℝ net.drift (net.flow T x₀))))
          (inputOp (canonicalInputMatrix d k) (u T)))) =O[𝓝[>] 0] (fun T ↦ T ^ 2) :=
  isBigO_sq_of_cube_reach (net.isBigO_cReachable_to_canonical_subspace hB x₀ u hspec hbd).2

/-- Orthonormal basis for `ker M_T(x₀)` via full QR factorization of `M_T(x₀)ᵀ`
(`rmk:nonlinear underactuated approximate reachable set`, L858–868). -/
theorem HopfieldNetwork.exists_orthonormal_cols_range_eq_ker_canonBotRows {T : ℝ} (hT : T ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin d) (Fin (d - k)) ℝ)
      (Q₂ : Matrix (Fin d) (Fin k) ℝ),
      Q ∈ Matrix.unitaryGroup (Fin d) ℝ ∧ R.IsUpperTrapezoidal ∧
        (∀ i : Fin d, ∀ j : Fin (d - k), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
        Q₂ = Matrix.of (fun i : Fin d ↦ fun j : Fin k ↦
          Q i ⟨(d - k) + (j : ℕ), by have := j.isLt; have := net.kLeD; omega⟩) ∧
        Q₂.IsUnitaryCols ∧ (net.canonBotRows T x₀)ᵀ = Q * R ∧
        LinearMap.range Q₂.toEuclideanLin =
          LinearMap.ker (net.canonBotRows T x₀).toEuclideanLin := by
  let M := net.canonBotRows T x₀
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hQR⟩ := Matrix.exists_qr_factorization Mᵀ
  let idx : Fin k → Fin d := fun j ↦
    ⟨(d - k) + (j : ℕ), by have := j.isLt; have := net.kLeD; omega⟩
  let Q₂ : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j ↦ Q i (idx j)
  have hQ_orth : Qᴴ * Q = 1 := by
    rwa [← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff']
  have hQ₂_cols : Q₂.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext a b
    simpa only [Q₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, show idx a = idx b ↔ a = b by simp [idx, Fin.ext_iff]] using
      congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X (idx a) (idx b)) hQ_orth
  have hMQ₂ : M * Q₂ = 0 := by
    have hQtQ₂ : ∀ r j, (Qᵀ * Q₂) r j = if r = idx j then 1 else 0 := fun r j ↦ by
      simpa only [Q₂, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using
        congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X r (idx j)) hQ_orth
    rw [show M = Rᵀ * Qᵀ by rw [← Matrix.transpose_transpose M, hQR, Matrix.transpose_mul],
      Matrix.mul_assoc]; ext i j; rw [Matrix.mul_apply]; simp_rw [hQtQ₂]
    rw [Finset.sum_eq_single (idx j)]
    · have hij : (i : ℕ) < (idx j : ℕ) := by have := i.isLt; simp [idx]; omega
      simp [Matrix.transpose_apply, (Matrix.isUpperTrapezoidal_iff.mp hR_trap) (idx j) i hij]
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ (idx j)) hm
  have hle : LinearMap.range Q₂.toEuclideanLin ≤ LinearMap.ker M.toEuclideanLin := by
    rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; ext i
    rw [show M.toEuclideanLin (Q₂.toEuclideanLin y) i = ((M * Q₂).toEuclideanLin y) i by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hMQ₂]
    simp [Matrix.toEuclideanLin]
  have hfin_range : Module.finrank ℝ (LinearMap.range Q₂.toEuclideanLin) = k := by
    have hinj : Function.Injective Q₂.toEuclideanLin := fun a b hab ↦
      WithLp.ofLp_injective 2 (hQ₂_cols.mulVec_injective (by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hab))
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  exact ⟨Q, R, Q₂, hQ, hR_trap, hR_diag, rfl, hQ₂_cols, hQR, Submodule.eq_of_le_of_finrank_eq hle
    (hfin_range.trans (net.finrank_ker_canonBotRows hT hspec).symm)⟩

end CanonNet

end CanonicalInputSubspace

section ContractionAndUnboundedDrift

/-- Under `‖W‖ < λ_min(D)`, `SpectralNonResonance (-D + W Df(x)) T` holds for EVERY `x : ℝ^d`
and EVERY `T > 0` (`Section 4`). -/
theorem HopfieldNetwork.spectralNonResonance_forall_of_norm_lt {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hW : ‖net.W‖ < net.lambdaMinD)
    (x : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag x) T := by
  let lin := linearNetwork net.decay net.decayPos (net.W * net.actDerivDiag x) net.B net.kLeD
  have hWx_norm : ‖net.W * net.actDerivDiag x‖ ≤ ‖net.W‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_mul]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (net.norm_actDerivDiag_le x) (norm_nonneg _)
  have hWx_lt : ‖lin.W‖ < lin.lambdaMinD := by
    simpa [lin, HopfieldNetwork.lambdaMinD_def] using hWx_norm.trans_lt hW
  simpa [lin, HopfieldNetwork.systemMatrix_def, HopfieldNetwork.decayMatrix_def] using
    lin.spectralNonResonance_of_norm_lt hWx_lt hT

/-- Global Lipschitz estimate `‖φ_t(x) - φ_t(y)‖ ≤ exp (-Γ * t) * ‖x - y‖` for `t ≥ 0`. -/
theorem HopfieldNetwork.lipschitzWith_flow_of_nonneg {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith (Real.exp (-net.dissipativityGap * t)).toNNReal (net.flow t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ ↦ net.differentiable_flow t z)
      (fun z _ ↦ net.norm_fderiv_flow_le_exp_neg_dissipativityGap ht z)
      convex_univ (mem_univ y) (mem_univ x)

theorem HopfieldNetwork.norm_flow_sub_le {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) {t : ℝ} (ht : 0 ≤ t) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flow t x - net.flow t y‖ ≤ Real.exp (-net.dissipativityGap * t) * ‖x - y‖ := by
  simpa only [Real.coe_toNNReal _ (Real.exp_pos _).le, dist_eq_norm] using
    (net.lipschitzWith_flow_of_nonneg ht).dist_le_mul x y

/-- Under `‖W‖ < λ_min(D)`, `net.flow t` is nonexpansive for all `t ≥ 0` (`Section 4`). -/
theorem HopfieldNetwork.lipschitzWith_flow_nonexpansive_of_norm_lt {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hW : ‖net.W‖ < net.lambdaMinD) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith 1 (net.flow t) := by
  refine (net.lipschitzWith_flow_of_nonneg ht).weaken ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.exp_le_one_iff, HopfieldNetwork.dissipativityGap_def]
  nlinarith

/-- Under `‖W‖ < λ_min(D)`, `net.flow t` is a strict Banach contraction for all `t > 0`
(`Section 4`). -/
theorem HopfieldNetwork.contractingWith_flow_of_norm_lt {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hW : ‖net.W‖ < net.lambdaMinD) {t : ℝ} (ht : 0 < t) :
    ContractingWith (Real.exp (-net.dissipativityGap * t)).toNNReal (net.flow t) := by
  refine ⟨?_, net.lipschitzWith_flow_of_nonneg ht.le⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.exp_lt_one_iff, HopfieldNetwork.dissipativityGap_def]
  nlinarith

/-- General controlled ODE system `x'(t) = N(x(t)) + B u` with `N ∈ C²(ℝ^d; ℝ^d)` having
uniformly bounded first and second derivatives `DN`, `D²N` (`Section 4`, L884). -/
structure UnboundedC2Drift (d k : ℕ) where
  /-- Drift vector field `N : ℝ^d → ℝ^d`. -/
  drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Input matrix `B ∈ M_{d, k}(ℝ)`. -/
  B : Matrix (Fin d) (Fin k) ℝ
  /-- `C²` regularity of `N`. -/
  driftContDiff : ContDiff ℝ 2 drift
  /-- Uniform bound `C₁ > 0` on `‖DN(x)‖`. -/
  derivBound : ℝ
  /-- Uniform bound `C₂ ≥ 0` on `‖D²N(x)‖`. -/
  secondDerivBound : ℝ
  /-- Positivity of `derivBound`. -/
  derivBoundPos : 0 < derivBound
  /-- Nonnegativity of `secondDerivBound`. -/
  secondDerivBoundNonneg : 0 ≤ secondDerivBound
  /-- Uniform bound `‖DN(x)‖ ≤ derivBound`. -/
  norm_fderiv_le : ∀ x, ‖fderiv ℝ drift x‖ ≤ derivBound
  /-- Uniform bound `‖D²N(x)‖ ≤ secondDerivBound`. -/
  norm_secondDeriv_le : ∀ x, ‖fderiv ℝ (fderiv ℝ drift) x‖ ≤ secondDerivBound

section UnboundedC2DriftAPI

variable {d k : ℕ} (sys : UnboundedC2Drift d k)

/-- Controlled drift `x ↦ N(x) + B u` for `UnboundedC2Drift`. -/
noncomputable def UnboundedC2Drift.controlledDrift (u : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := sys.drift x + inputOp sys.B u
theorem UnboundedC2Drift.controlledDrift_def (u : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) :
    sys.controlledDrift u x = sys.drift x + inputOp sys.B u := by rfl
@[simp] theorem UnboundedC2Drift.controlledDrift_apply (u : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) :
    sys.controlledDrift u x = sys.drift x + inputOp sys.B u := by rfl
theorem UnboundedC2Drift.differentiable_drift : Differentiable ℝ sys.drift :=
  sys.driftContDiff.differentiable (by norm_num)
theorem UnboundedC2Drift.lipschitzWith_drift :
    LipschitzWith sys.derivBound.toNNReal sys.drift :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ sys.derivBoundPos.le, dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ ↦ sys.differentiable_drift z) (fun z _ ↦ sys.norm_fderiv_le z)
      convex_univ (mem_univ y) (mem_univ x)
theorem UnboundedC2Drift.lipschitzWith_controlledDrift (u : EuclideanSpace ℝ (Fin k)) :
    LipschitzWith sys.derivBound.toNNReal (sys.controlledDrift u) :=
  lipschitzWith_add_const_right sys.lipschitzWith_drift (inputOp sys.B u)

/-- Autonomous flow `φ_t` of `x' = N(x)` for `UnboundedC2Drift`. -/
noncomputable def UnboundedC2Drift.flow : Flow ℝ (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.flowOfLipschitz sys.drift sys.lipschitzWith_drift
theorem UnboundedC2Drift.flow_def :
    sys.flow = TauCeti.flowOfLipschitz sys.drift sys.lipschitzWith_drift := by rfl

/-- Inverse flow `ψ_t = φ_{-t}` for `UnboundedC2Drift`. -/
noncomputable def UnboundedC2Drift.invFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := sys.flow (-t) x
theorem UnboundedC2Drift.invFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sys.invFlow t x = sys.flow (-t) x := by rfl

/-- Controlled solution `x(t)` of `x' = N(x) + B u`, `x(0) = x₀` for `UnboundedC2Drift`. -/
noncomputable def UnboundedC2Drift.stateSol (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.flowOfLipschitz (sys.controlledDrift u) (sys.lipschitzWith_controlledDrift u) t x₀
theorem UnboundedC2Drift.stateSol_def (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : sys.stateSol u t x₀ = TauCeti.flowOfLipschitz
      (sys.controlledDrift u) (sys.lipschitzWith_controlledDrift u) t x₀ := by rfl
@[simp] theorem UnboundedC2Drift.flow_zero (x : EuclideanSpace ℝ (Fin d)) : sys.flow 0 x = x :=
  sys.flow.map_zero_apply x
@[simp] theorem UnboundedC2Drift.invFlow_zero (x : EuclideanSpace ℝ (Fin d)) :
    sys.invFlow 0 x = x := by simp [UnboundedC2Drift.invFlow_def]
@[simp] theorem UnboundedC2Drift.stateSol_zero (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) : sys.stateSol u 0 x₀ = x₀ := by
  simp [UnboundedC2Drift.stateSol_def]
@[simp] theorem UnboundedC2Drift.invFlow_flow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sys.invFlow t (sys.flow t x) = x := by
  rw [UnboundedC2Drift.invFlow_def, ← sys.flow.map_add, neg_add_cancel, sys.flow_zero]
@[simp] theorem UnboundedC2Drift.flow_invFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sys.flow t (sys.invFlow t x) = x := by
  rw [UnboundedC2Drift.invFlow_def, ← sys.flow.map_add, add_neg_cancel, sys.flow_zero]

theorem UnboundedC2Drift.contDiff_flow_uncurry : ContDiff ℝ 2 (Function.uncurry sys.flow) := by
  rw [UnboundedC2Drift.flow_def]; convert TauCeti.contDiff_flowOfLipschitz 1 sys.drift
    sys.lipschitzWith_drift (by convert sys.driftContDiff; norm_num)
  norm_num

theorem UnboundedC2Drift.contDiff_flow (t : ℝ) : ContDiff ℝ 2 (sys.flow t) :=
  sys.contDiff_flow_uncurry.comp (contDiff_const.prodMk contDiff_id)

theorem UnboundedC2Drift.continuous_uncurry_fderiv_flow :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (sys.flow p.1) p.2 :=
  Continuous.fderiv_one
    ((sys.contDiff_flow_uncurry.of_le (by norm_num)).comp (contDiff_fst.fst.prodMk contDiff_snd))
    continuous_snd

theorem UnboundedC2Drift.continuous_uncurry_fderiv_invFlow :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (sys.invFlow p.1) p.2 := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (sys.invFlow p.1) p.2) =
      fun p ↦ fderiv ℝ (sys.flow (-p.1)) p.2 from funext fun p ↦
        congrArg (fun f ↦ fderiv ℝ f p.2) (funext (sys.invFlow_def p.1))]
  exact sys.continuous_uncurry_fderiv_flow.comp (continuous_fst.neg.prodMk continuous_snd)

theorem UnboundedC2Drift.hasDerivAt_flow (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ sys.flow s x) (sys.drift (sys.flow t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz sys.lipschitzWith_drift x t

theorem UnboundedC2Drift.hasDerivAt_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : HasDerivAt (fun s ↦ sys.stateSol u s x₀)
      (sys.drift (sys.stateSol u t x₀) + inputOp sys.B u) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (sys.lipschitzWith_controlledDrift u) x₀ t

theorem UnboundedC2Drift.continuous_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) : Continuous fun t ↦ sys.stateSol u t x₀ :=
  (TauCeti.flowOfLipschitz (sys.controlledDrift u)
    (sys.lipschitzWith_controlledDrift u)).continuous continuous_id continuous_const

theorem UnboundedC2Drift.contDiff_stateSol (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ 3 fun t ↦ sys.stateSol u t x₀ := by
  let γ := fun t ↦ sys.stateSol u t x₀; have hderiv_γ := sys.hasDerivAt_stateSol u x₀
  have hdiff : Differentiable ℝ γ := fun t ↦ (hderiv_γ t).differentiableAt
  have hcd_ctrl : ContDiff ℝ 2 (sys.controlledDrift u) := by
    rw [show sys.controlledDrift u = fun x ↦ sys.drift x + inputOp sys.B u from
      funext (sys.controlledDrift_def u)]
    exact sys.driftContDiff.add contDiff_const
  have step : ∀ {m : ℕ}, (m : WithTop ℕ∞) ≤ 2 → ContDiff ℝ m γ →
      ContDiff ℝ (m + 1 : ℕ) γ := fun hm_le hm ↦ by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    exact ⟨hdiff, fun h ↦ absurd h (by simp),
      (funext fun t ↦ (hderiv_γ t).deriv) ▸ (hcd_ctrl.of_le hm_le).comp hm⟩
  exact step (by norm_num) (step (by norm_num) (step (by norm_num)
    (contDiff_zero.mpr hdiff.continuous)))

theorem UnboundedC2Drift.fderiv_flow_drift (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (sys.flow t) x (sys.drift x) = sys.drift (sys.flow t x) :=
  Flow.fderiv_apply_of_hasDerivAt (by simpa [sys.flow_zero] using sys.hasDerivAt_flow x 0)
    (by simpa [sys.flow_zero] using sys.hasDerivAt_flow (sys.flow t x) 0)
    ((sys.contDiff_flow t).differentiable (by norm_num) x)

private lemma unbounded_hasDerivAt_flow_comp {τ : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin d)}
    {t τ' : ℝ} {z' : EuclideanSpace ℝ (Fin d)} (hτ : HasDerivAt τ τ' t)
    (hz : HasDerivAt z z' t) : HasDerivAt (fun r ↦ sys.flow (τ r) (z r))
      (τ' • sys.drift (sys.flow (τ t) (z t)) + fderiv ℝ (sys.flow (τ t)) (z t) z') t := by
  have hdiff := (sys.contDiff_flow_uncurry.differentiable (by norm_num)) (τ t, z t)
  have h10 : fderiv ℝ (Function.uncurry sys.flow) (τ t, z t) (1, 0) =
      sys.drift (sys.flow (τ t) (z t)) := by
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt (τ t)
      ((hasDerivAt_id (τ t)).prodMk (hasDerivAt_const (τ t) (z t)))
    simpa [Function.comp_def] using hcomp.unique (sys.hasDerivAt_flow (z t) (τ t))
  have h0v : fderiv ℝ (Function.uncurry sys.flow) (τ t, z t) (0, z') =
      fderiv ℝ (sys.flow (τ t)) (z t) z' := by
    have hcomp := hdiff.hasFDerivAt.comp (z t)
      ((hasFDerivAt_const (τ t) (z t)).prodMk (hasFDerivAt_id (z t)))
    simpa [Function.comp_def] using congrArg
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L z')
      (hcomp.unique ((sys.contDiff_flow (τ t)).differentiable (by norm_num) (z t)).hasFDerivAt)
  refine (hdiff.hasFDerivAt.comp_hasDerivAt t (hτ.prodMk hz)).congr_deriv ?_
  rw [show (τ', z') = τ' • (1, (0 : EuclideanSpace ℝ (Fin d))) + (0, z') by ext <;> simp,
    map_add, map_smul, h10, h0v]

/-- Backward chronological representation for general `UnboundedC2Drift` systems (`Section 4`). -/
theorem UnboundedC2Drift.stateSol_backward_representation (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : sys.stateSol u t x₀ = sys.flow t (x₀ +
      ∫ s in (0 : ℝ)..t, fderiv ℝ (sys.invFlow s) (sys.stateSol u s x₀) (inputOp sys.B u)) := by
  let y := fun s ↦ sys.invFlow s (sys.stateSol u s x₀)
  let g := fun s ↦ fderiv ℝ (sys.invFlow s) (sys.stateSol u s x₀) (inputOp sys.B u)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (g s) s := fun s ↦ by
    have hinv : sys.flow (-s) = sys.invFlow s := funext fun z ↦ (sys.invFlow_def s z).symm
    refine ((unbounded_hasDerivAt_flow_comp sys (hasDerivAt_neg s)
      (sys.hasDerivAt_stateSol u x₀ s)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
        sys.invFlow_def r _)).congr_deriv ?_
    rw [map_add, hinv, show fderiv ℝ (sys.invFlow s) = fderiv ℝ (sys.flow (-s)) from
      congrArg (fderiv ℝ) hinv.symm, sys.fderiv_flow_drift (-s) (sys.stateSol u s x₀),
      neg_one_smul, hinv]
    dsimp only [g]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hy_deriv s)
    (((sys.continuous_uncurry_fderiv_invFlow.comp (continuous_id.prodMk
      (sys.continuous_stateSol u x₀))).clm_apply continuous_const).intervalIntegrable 0 t)
  rw [show x₀ + ∫ s in (0 : ℝ)..t, g s = y t by rw [hftc, show y 0 = x₀ by simp [y]]; abel]
  exact (sys.flow_invFlow t (sys.stateSol u t x₀)).symm

/-- Forward chronological representation for general `UnboundedC2Drift` systems (`Section 4`). -/
theorem UnboundedC2Drift.stateSol_forward_representation (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T t : ℝ) : sys.stateSol u t x₀ = sys.invFlow (T - t)
      (sys.flow T x₀ + ∫ s in (0 : ℝ)..t,
        fderiv ℝ (sys.flow (T - s)) (sys.stateSol u s x₀) (inputOp sys.B u)) := by
  let w := fun s ↦ sys.flow (T - s) (sys.stateSol u s x₀)
  let g := fun s ↦ fderiv ℝ (sys.flow (T - s)) (sys.stateSol u s x₀) (inputOp sys.B u)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (g s) s := fun s ↦ by
    refine (unbounded_hasDerivAt_flow_comp sys ((hasDerivAt_id s).const_sub T)
      (sys.hasDerivAt_stateSol u x₀ s)).congr_deriv ?_
    rw [map_add, id_eq, sys.fderiv_flow_drift (T - s) (sys.stateSol u s x₀), neg_one_smul]
    dsimp only [g]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s)
    (((sys.continuous_uncurry_fderiv_flow.comp ((continuous_const.sub continuous_id).prodMk
      (sys.continuous_stateSol u x₀))).clm_apply continuous_const).intervalIntegrable 0 t)
  rw [show sys.flow T x₀ + ∫ s in (0 : ℝ)..t, g s = w t by
    rw [hftc, show w 0 = sys.flow T x₀ by simp [w]]; abel]
  exact (sys.invFlow_flow (T - t) (sys.stateSol u t x₀)).symm

theorem UnboundedC2Drift.stateSol_forward_representation_final (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) : sys.stateSol u T x₀ = sys.flow T x₀ +
      ∫ s in (0 : ℝ)..T, fderiv ℝ (sys.flow (T - s)) (sys.stateSol u s x₀) (inputOp sys.B u) := by
  simpa only [sub_self, sys.invFlow_zero] using sys.stateSol_forward_representation u x₀ T T

end UnboundedC2DriftAPI

/-- Every `HopfieldNetwork d k` (with `[NeZero d]`) embeds into `UnboundedC2Drift d k`. -/
noncomputable def HopfieldNetwork.toUnboundedC2Drift {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) : UnboundedC2Drift d k where
  drift := net.drift; B := net.B; driftContDiff := net.contDiff_drift
  derivBound := net.driftLipschitzConst; secondDerivBound := net.secondDerivBound
  derivBoundPos := net.driftLipschitzConst_pos
  secondDerivBoundNonneg := net.secondDerivBound_nonneg
  norm_fderiv_le := net.norm_fderiv_drift_le
  norm_secondDeriv_le := net.norm_fderiv_fderiv_drift_le

@[simp] theorem HopfieldNetwork.toUnboundedC2Drift_drift {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) : net.toUnboundedC2Drift.drift = net.drift := by rfl
@[simp] theorem HopfieldNetwork.toUnboundedC2Drift_B {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) : net.toUnboundedC2Drift.B = net.B := by rfl
@[simp] theorem HopfieldNetwork.toUnboundedC2Drift_flow {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.toUnboundedC2Drift.flow t x = net.flow t x := by
  rw [UnboundedC2Drift.flow_def, HopfieldNetwork.flow_def]
  exact congrFun (congrArg (· · x) (congrArg Flow.toFun (TauCeti.flowOfLipschitz_congr _ _))) t
@[simp] theorem HopfieldNetwork.toUnboundedC2Drift_stateSol {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (u : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.toUnboundedC2Drift.stateSol u t x₀ = net.stateSol u t x₀ := by
  rw [UnboundedC2Drift.stateSol_def, HopfieldNetwork.stateSol_def]
  exact TauCeti.flowOfLipschitz_apply_eq_of_eqOn _ _ fun _ _ ↦ by
    simp [HopfieldNetwork.controlledDrift_def]

private lemma deriv_softplus_sub_log_two (s : ℝ) :
    deriv (fun r ↦ Real.softplus r - Real.log 2) s = Real.exp s / (1 + Real.exp s) :=
  ((Real.hasDerivAt_softplus s).sub_const (Real.log 2)).deriv

private lemma abs_iteratedDeriv_two_softplus_sub_le (s : ℝ) :
    |iteratedDeriv 2 (fun r ↦ Real.softplus r - Real.log 2) s| ≤ 1 / 4 := by
  have hq := (Real.hasDerivAt_exp s).div ((Real.hasDerivAt_exp s).const_add 1) (by positivity)
  have hd2 : HasDerivAt (fun r ↦ Real.exp r / (1 + Real.exp r))
      (Real.exp s / (1 + Real.exp s) ^ 2) s := by convert hq using 1; ring
  rw [iteratedDeriv_succ', iteratedDeriv_one,
    show deriv (fun r ↦ Real.softplus r - Real.log 2) =
      fun r ↦ Real.exp r / (1 + Real.exp r) from funext deriv_softplus_sub_log_two,
    hd2.deriv, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (1 - Real.exp s)]

private lemma sSup_abs_deriv_softplus_eq_one :
    sSup (Set.range fun s : ℝ ↦ |Real.exp s / (1 + Real.exp s)|) = 1 := by
  have hle1 : ∀ s : ℝ, |Real.exp s / (1 + Real.exp s)| ≤ 1 := fun s ↦ by
    rw [abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos s])
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; exact hle1 s))
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have hsig : Real.sigmoid = fun s ↦ Real.exp s / (1 + Real.exp s) := funext fun s ↦ by
    rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring
  have htend : Tendsto (fun s : ℝ ↦ Real.exp s / (1 + Real.exp s)) atTop (𝓝 1) := by
    simpa only [← hsig] using Real.tendsto_sigmoid_atTop
  obtain ⟨s, hs⟩ := (htend.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))).exists
  have hmem : Real.exp s / (1 + Real.exp s) ≤
      sSup (Set.range fun r : ℝ ↦ |Real.exp r / (1 + Real.exp r)|) := by
    rw [← abs_of_pos (a := Real.exp s / (1 + Real.exp s)) (by positivity)]
    exact le_csSup ⟨1, by rintro _ ⟨r, rfl⟩; exact hle1 r⟩ ⟨s, rfl⟩
  linarith

section SoftplusNet

variable {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
  (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d)

/-- Shifted `Real.softplus` `HopfieldNetwork` witness (`act i s = Real.softplus s - Real.log 2`)
satisfying every standing assumption (`Section 4`). -/
noncomputable def softplusHopfieldNetwork : HopfieldNetwork d k where
  decay := decay; W := W; B := B; act := fun _ s ↦ Real.softplus s - Real.log 2
  decayPos := hdecay; kLeD := hkd
  actContDiff := fun _ ↦ by
    have hcd : ContDiff ℝ 2 fun s ↦ Real.log (1 + Real.exp s) :=
      (contDiff_const.add Real.contDiff_exp).log fun s ↦ by positivity
    simpa only [Real.softplus_def] using hcd.sub contDiff_const
  actZero := fun _ ↦ by simp
  actDerivBound := fun _ s ↦ by
    rw [deriv_softplus_sub_log_two, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos s])
  actDerivNormOne := fun _ ↦ by
    simp_rw [deriv_softplus_sub_log_two]; exact sSup_abs_deriv_softplus_eq_one
  actSecondDerivBdd := fun _ ↦
    ⟨1 / 4, by rintro y ⟨s, rfl⟩; exact abs_iteratedDeriv_two_softplus_sub_le s⟩

@[simp] theorem softplusHopfieldNetwork_decay :
    (softplusHopfieldNetwork decay hdecay W B hkd).decay = decay := by rfl
@[simp] theorem softplusHopfieldNetwork_W :
    (softplusHopfieldNetwork decay hdecay W B hkd).W = W := by rfl
@[simp] theorem softplusHopfieldNetwork_B :
    (softplusHopfieldNetwork decay hdecay W B hkd).B = B := by rfl
@[simp] theorem softplusHopfieldNetwork_act (i : Fin d) (s : ℝ) :
    (softplusHopfieldNetwork decay hdecay W B hkd).act i s = Real.softplus s - Real.log 2 := by
  rfl

end SoftplusNet

/-- Non-degenerate 2-neuron, 1-input `softplusHopfieldNetwork` satisfying `‖W‖ < λ_min(D)`. -/
noncomputable def softplusHopfieldNetwork_witness : HopfieldNetwork 2 1 :=
  softplusHopfieldNetwork ![2, 2] (fun i ↦ by fin_cases i <;> norm_num)
    (Matrix.of ![![0, 1], ![0, 0]]) (canonicalInputMatrix 2 1) (by decide)

theorem softplusHopfieldNetwork_witness_def : softplusHopfieldNetwork_witness =
    softplusHopfieldNetwork ![2, 2] (fun i ↦ by fin_cases i <;> norm_num)
      (Matrix.of ![![0, 1], ![0, 0]]) (canonicalInputMatrix 2 1) (by decide) := by rfl

theorem softplusHopfieldNetwork_witness_norm_lt :
    ‖softplusHopfieldNetwork_witness.W‖ < softplusHopfieldNetwork_witness.lambdaMinD := by
  have hW_eq : softplusHopfieldNetwork_witness.W = Matrix.of ![![0, 1], ![0, 0]] := by
    rw [softplusHopfieldNetwork_witness_def, softplusHopfieldNetwork_W]
  have hW : ‖softplusHopfieldNetwork_witness.W‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) softplusHopfieldNetwork_witness.W x) 0 = x 1 := by
      rw [hW_eq, Matrix.toEuclideanCLM_apply_apply]; simp
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) softplusHopfieldNetwork_witness.W x) 1 = 0 := by
      rw [hW_eq, Matrix.toEuclideanCLM_apply_apply]; simp
    rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs, abs_zero]; linarith [sq_nonneg (x 0)]
  have hmin : softplusHopfieldNetwork_witness.lambdaMinD = 2 := by
    rw [HopfieldNetwork.lambdaMinD_def, softplusHopfieldNetwork_witness_def,
      softplusHopfieldNetwork_decay]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))) ?_
    rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num
  linarith

private noncomputable def softplusUnitNet (d : ℕ) : HopfieldNetwork d 0 :=
  softplusHopfieldNetwork (fun _ ↦ 1) (fun _ ↦ one_pos) 1 0 (Nat.zero_le d)

private lemma softplus_vec_eq_firingRate_add (d : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i ↦ Real.softplus (x i)) =
      fun x ↦ (softplusUnitNet d).firingRate x +
        WithLp.toLp 2 (fun _ : Fin d ↦ Real.log 2) := by
  funext x; ext i; simp [softplusUnitNet, HopfieldNetwork.firingRate_apply]

private lemma softplus_vec_eq_drift_add (d : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i ↦ Real.softplus (x i)) =
      fun x ↦ (softplusUnitNet d).drift x + x +
        WithLp.toLp 2 (fun _ : Fin d ↦ Real.log 2) := by
  funext x; ext i
  have hdm : (softplusUnitNet d).decayMatrix = 1 := by
    ext a b; by_cases hab : a = b <;>
      simp [softplusUnitNet, HopfieldNetwork.decayMatrix_apply, Matrix.one_apply, hab]
  rw [HopfieldNetwork.drift_def, hdm, softplusUnitNet, softplusHopfieldNetwork_W, map_one]
  simp [HopfieldNetwork.firingRate_apply]

/-- Direct unshifted `Real.softplus` `UnboundedC2Drift` witness
(`drift x i = Real.softplus (x i)`), demonstrating unbounded drifts with `N(0) ≠ 0`
(`Section 4`). -/
noncomputable def softplusUnboundedDrift (d k : ℕ) (B : Matrix (Fin d) (Fin k) ℝ) :
    UnboundedC2Drift d k where
  drift := fun x ↦ WithLp.toLp 2 fun i ↦ Real.softplus (x i)
  B := B; derivBound := 1; secondDerivBound := 1 / 4
  derivBoundPos := one_pos; secondDerivBoundNonneg := by norm_num
  driftContDiff := softplus_vec_eq_firingRate_add d ▸
    (softplusUnitNet d).contDiff_firingRate.add contDiff_const
  norm_fderiv_le := fun x ↦ by
    rw [softplus_vec_eq_firingRate_add, (((softplusUnitNet d).hasFDerivAt_firingRate x).add_const
      (WithLp.toLp 2 (fun _ : Fin d ↦ Real.log 2))).fderiv, Matrix.l2_opNorm_toEuclideanCLM]
    exact (softplusUnitNet d).norm_actDerivDiag_le x
  norm_secondDeriv_le := fun x ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) fun y z ↦ ?_
      rw [show fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 0) ↦
          WithLp.toLp 2 fun i ↦ Real.softplus (z i)) x y z = 0 from Subsingleton.elim _ _,
        norm_zero]; positivity
    · have : NeZero d := ⟨hd⟩
      have hf1 : ∀ z, fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i ↦
          Real.softplus (w i)) z =
          (softplusUnitNet d).driftDeriv z + ContinuousLinearMap.id ℝ _ := fun z ↦ by
        rw [softplus_vec_eq_drift_add]
        exact ((((softplusUnitNet d).hasFDerivAt_drift z).add (hasFDerivAt_id z)).add_const
          (WithLp.toLp 2 fun _ : Fin d ↦ Real.log 2)).fderiv
      rw [funext hf1, (((softplusUnitNet d).hasFDerivAt_driftDeriv x).add_const
        (ContinuousLinearMap.id ℝ _)).fderiv]
      refine ((softplusUnitNet d).norm_driftSecondDeriv_le x).trans ?_
      rw [HopfieldNetwork.secondDerivBound_def, softplusUnitNet, softplusHopfieldNetwork_W,
        ← Matrix.l2_opNorm_toEuclideanCLM, map_one,
        show (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
          ContinuousLinearMap.id ℝ _ from rfl, ContinuousLinearMap.norm_id, one_mul,
        HopfieldNetwork.actSecondDerivNorm_def, Finset.sup'_le_iff]
      intro i _; exact csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨s, rfl⟩; exact abs_iteratedDeriv_two_softplus_sub_le s)

section SoftplusUnbounded
variable {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
@[simp] theorem softplusUnboundedDrift_B : (softplusUnboundedDrift d k B).B = B := by rfl
@[simp] theorem softplusUnboundedDrift_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (softplusUnboundedDrift d k B).drift x i = Real.softplus (x i) := by rfl
theorem softplusUnboundedDrift_drift_zero_ne_zero [NeZero d] :
    (softplusUnboundedDrift d k B).drift 0 ≠ 0 := fun h ↦
  (Real.log_pos one_lt_two).ne'
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h)
theorem not_bddAbove_range_norm_softplusUnboundedDrift [NeZero d] :
    ¬ BddAbove (Set.range fun x ↦ ‖(softplusUnboundedDrift d k B).drift x‖) := by
  rintro ⟨M, hM⟩; let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (M + 1)
  have hle : ‖(softplusUnboundedDrift d k B).drift x‖ ≤ M := hM ⟨x, rfl⟩
  have hcoord : M + 1 < ‖(softplusUnboundedDrift d k B).drift x‖ :=
    (Real.lt_softplus (M + 1)).trans_le ((by
      simp [x, Real.norm_eq_abs, abs_of_pos (Real.softplus_pos _)] :
        Real.softplus (M + 1) = ‖(softplusUnboundedDrift d k B).drift x 0‖).trans_le
      (PiLp.norm_apply_le _ 0))
  linarith
end SoftplusUnbounded
end ContractionAndUnboundedDrift
end Papers.arxiv_2410_17199
