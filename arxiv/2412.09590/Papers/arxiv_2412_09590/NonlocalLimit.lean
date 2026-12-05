module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TensorYoungMeasure
public import PaperLib.Analysis.CalculusOfVariations.TightYoungMeasure
public import Papers.arxiv_2412_09590.Defs
public import Papers.arxiv_2412_09590.TorusCompactness

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Vanishing-Viscosity A-Priori Estimates, Test Regularity, and Tightness

This module establishes the uniform a-priori estimates `\eqref{energy bounds}` for viscous
dissipative weak solutions, proves space-time $L^2$ velocity bounds and tightness under a uniform
positive lower density bound, and upgrades `HasSmoothSpatialLift` test fields to
`IsC1TimeH2mSpace`, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».momentumExp`,
  `Papers.«arxiv-2412.09590».rpow_momentum_le_energyIntegrand`: Young-inequality exponent
  $r = 2\gamma / (\gamma + 1) \in (1, 2)$ and momentum coercivity.
- `Papers.«arxiv-2412.09590».HasSmoothSpatialLift.isC1TimeH2mSpace`: smooth-spatial lift test
  regularity membership in $C^1([0, T]; H^{2m}(\mathbb{T}^d; \mathbb{R}^d))$.
- `Papers.«arxiv-2412.09590».viscous_apriori_bounds`,
  `Papers.«arxiv-2412.09590».viscous_vel_sq_bound`,
  `Papers.«arxiv-2412.09590».isTightMapSeq_mkState_of_lower_density`: uniform energy, velocity,
  and tightness bounds.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2
  (`\label{dissipative weak solution}`, `\eqref{NS1}`) and Section 3 (`\eqref{energy bounds}`,
  `\eqref{weak-convergence}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty

/-! ### 1. Young-inequality exponent and pointwise energy coercivity -/

/-- Momentum integrability exponent $r = 2\gamma / (\gamma + 1)$. -/
noncomputable def momentumExp (γ : ℝ) : ℝ := 2 * γ / (γ + 1)

lemma momentumExp_def (γ : ℝ) : momentumExp γ = 2 * γ / (γ + 1) := by rfl

lemma one_lt_momentumExp {γ : ℝ} (hγ : 2 ≤ γ) : 1 < momentumExp γ := by
  rw [momentumExp_def, lt_div_iff₀ (by linarith)]
  linarith

lemma momentumExp_lt_two {γ : ℝ} (hγ : 2 ≤ γ) : momentumExp γ < 2 := by
  rw [momentumExp_def, div_lt_iff₀ (by linarith)]
  linarith

lemma momentumExp_le {γ : ℝ} (hγ : 2 ≤ γ) : momentumExp γ ≤ γ :=
  (momentumExp_lt_two hγ).le.trans hγ

lemma stateDensity_rpow_add_vel_sq_le_energyIntegrand {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    (z : StateSpace d) :
    stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 ≤
      max (γ - 1) 2 * energyIntegrand γ z := by
  have hs : 0 ≤ stateDensity z := stateDensity_nonneg z
  have hγ1 : 0 < γ - 1 := by linarith
  have hP : stateDensity z ^ γ = (γ - 1) * pressurePotential γ (stateDensity z) := by
    rw [pressurePotential_of_nonneg hs]
    field_simp [hγ1.ne']
  have hK : stateDensity z * ‖stateVel z‖ ^ 2 =
      2 * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) := by ring
  rw [energyIntegrand_def, add_comm ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2), hP, hK,
    mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pressurePotential_nonneg (γ := γ) (by linarith) _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (mul_nonneg (by positivity) hs) (sq_nonneg _)))

lemma rpow_momentum_le_add_energy {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ) {s : ℝ} (hs : 0 ≤ s)
    (v : EuclideanSpace ℝ (Fin d)) :
    (s * ‖v‖) ^ momentumExp γ ≤ s ^ γ + s * ‖v‖ ^ 2 := by
  have hr_pos : 0 < momentumExp γ := zero_lt_one.trans (one_lt_momentumExp hγ)
  have hγ0 : γ ≠ 0 := by linarith
  have hγp1 : γ + 1 ≠ 0 := by linarith
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Real.zero_rpow hr_pos.ne', Real.zero_rpow hγ0]
  · have hpq : (γ + 1).HolderConjugate ((γ + 1) / γ) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by linarith, ?_⟩
      field_simp [hγp1, hγ0]
      ring
    let a : ℝ := s ^ (γ / (γ + 1))
    let b : ℝ := (s ^ (1 / 2 : ℝ) * ‖v‖) ^ momentumExp γ
    have ha : 0 ≤ a := Real.rpow_nonneg hs _
    have hb : 0 ≤ b := Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hs _) (norm_nonneg v)) _
    have hy := Real.young_inequality_of_nonneg ha hb hpq
    have hab : a * b = (s * ‖v‖) ^ momentumExp γ := by
      dsimp only [a, b, momentumExp]
      rw [Real.mul_rpow (Real.rpow_nonneg hs _) (norm_nonneg v), ← mul_assoc,
        ← Real.rpow_mul hs, ← Real.rpow_add hs_pos,
        Real.mul_rpow hs (norm_nonneg v)]
      congr 1; congr 1
      field_simp [hγp1]; ring
    have hap : a ^ (γ + 1) = s ^ γ := by
      dsimp only [a]
      rw [← Real.rpow_mul hs]
      congr 1
      field_simp [hγp1]
    have hbq : b ^ ((γ + 1) / γ) = s * ‖v‖ ^ 2 := by
      dsimp only [b, momentumExp]
      rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hs _) (norm_nonneg v))]
      have hexp : 2 * γ / (γ + 1) * ((γ + 1) / γ) = 2 := by
        field_simp [hγp1, hγ0]
      rw [hexp, Real.rpow_two, mul_pow, ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hs]
      norm_num
    rw [hab, hap, hbq] at hy
    refine hy.trans (add_le_add ?_ ?_)
    · exact div_le_self (Real.rpow_nonneg hs _) (by linarith)
    · exact div_le_self (mul_nonneg hs (sq_nonneg _)) (by rw [one_le_div (by linarith)]; linarith)

theorem rpow_momentum_le_energyIntegrand {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ) (z : StateSpace d) :
    (stateDensity z * ‖stateVel z‖) ^ momentumExp γ ≤ max (γ - 1) 2 * energyIntegrand γ z :=
  (rpow_momentum_le_add_energy hγ (stateDensity_nonneg z) (stateVel z)).trans
    (stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)

lemma vel_sq_le_of_lower_density {d : ℕ} {γ c_ρ : ℝ} (hγ : 2 ≤ γ) (hc : 0 < c_ρ)
    {z : StateSpace d} (hz : c_ρ ≤ stateDensity z) :
    ‖stateVel z‖ ^ 2 ≤ c_ρ⁻¹ * (2 * energyIntegrand γ z) := by
  have h1 : c_ρ * ‖stateVel z‖ ^ 2 ≤ stateDensity z * ‖stateVel z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  have h2 : stateDensity z * ‖stateVel z‖ ^ 2 ≤ 2 * energyIntegrand γ z := by
    rw [energyIntegrand_def]
    linarith [pressurePotential_nonneg (γ := γ) (by linarith) (stateDensity z)]
  calc ‖stateVel z‖ ^ 2 = c_ρ⁻¹ * (c_ρ * ‖stateVel z‖ ^ 2) := by field_simp [hc.ne']
    _ ≤ c_ρ⁻¹ * (2 * energyIntegrand γ z) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hc.le)

/-! ### 2. Smooth-spatial lift regularity in $C^1([0, T]; H^{2m}(\mathbb{T}^d; \mathbb{R}^d))$ -/

private noncomputable def iterPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (k : ℕ) → (Fin k → Fin d) → (PeriodicTorus d → E) → PeriodicTorus d → E
  | 0, _, f => f
  | k + 1, α, f => torusPartDeriv (α 0) (iterPartDeriv k (Fin.tail α) f)

private lemma isSmoothTorus_iterPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (k : ℕ) (α : Fin k → Fin d) {f : PeriodicTorus d → E},
      IsSmoothTorus f → IsSmoothTorus (iterPartDeriv k α f)
  | 0, _, _, hf => hf
  | k + 1, α, _, hf => (isSmoothTorus_iterPartDeriv k (Fin.tail α) hf).torusPartDeriv (α 0)

private lemma torusLift_iterPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (k : ℕ) (α : Fin k → Fin d) {f : PeriodicTorus d → E},
      IsSmoothTorus f → ∀ y : EuclideanSpace ℝ (Fin d),
        torusLift (iterPartDeriv k α f) y =
          iteratedFDeriv ℝ k (torusLift f) y fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
  | 0, _, f, _, y => by simp [iterPartDeriv, torusLift_apply]
  | k + 1, α, f, hf, y => by
    change torusLift (torusPartDeriv (α 0) (iterPartDeriv k (Fin.tail α) f)) y = _
    rw [torusLift_torusPartDeriv]
    have hF : torusLift (iterPartDeriv k (Fin.tail α) f) =
        fun w ↦ ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) E
          (fun i ↦ EuclideanSpace.single (Fin.tail α i) (1 : ℝ))
          (iteratedFDeriv ℝ k (torusLift f) w) := by
      ext w
      exact torusLift_iterPartDeriv k (Fin.tail α) hf w
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) E
        (fun i ↦ EuclideanSpace.single (Fin.tail α i) (1 : ℝ))
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (torusLift f)) y :=
      ((isSmoothTorus_iff.mp hf).differentiable_iteratedFDeriv (m := k)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) y
    have hfderiv : fderiv ℝ (fun w ↦ L (iteratedFDeriv ℝ k (torusLift f) w)) y =
        L.comp (fderiv ℝ (iteratedFDeriv ℝ k (torusLift f)) y) :=
      (L.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
    dsimp only
    rw [hF, hfderiv, ContinuousLinearMap.comp_apply]
    have hsucc := (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := k) (f := torusLift f) (x := y)
      (m := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))).symm
    have htail : (Fin.tail fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)) =
        fun i ↦ EuclideanSpace.single (Fin.tail α i) (1 : ℝ) := rfl
    rwa [htail] at hsucc

private lemma torusPartDeriv_finset_sum {d : ℕ} {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j : Fin d) (s : Finset ι) {g : ι → PeriodicTorus d → E}
    (hg : ∀ a ∈ s, IsSmoothTorus (g a)) (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ ∑ a ∈ s, g a z) x = ∑ a ∈ s, torusPartDeriv j (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hc : torusLift (fun _ : PeriodicTorus d ↦ (0 : E)) = 0 := by
      ext _; simp [torusLift_apply]
    simp [torusPartDeriv_def, hc]
  | insert a s ha ih =>
    have ha_sm := hg a (Finset.mem_insert_self a s)
    have hs_sm : IsSmoothTorus (fun w ↦ ∑ b ∈ s, g b w) :=
      IsSmoothTorus.sum s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hfun : (fun w ↦ ∑ b ∈ insert a s, g b w) = fun w ↦ g a w + ∑ b ∈ s, g b w := by
      ext w; exact Finset.sum_insert ha
    have hl : torusLift (fun w ↦ g a w + ∑ b ∈ s, g b w) =
        torusLift (g a) + torusLift (fun w ↦ ∑ b ∈ s, g b w) := by
      ext _; simp [torusLift_apply]
    have hfd := (ha_sm.isC2Torus.isC1Torus.differentiable_torusLift
      (torusCenteredRep x)).hasFDerivAt.add
      (hs_sm.isC2Torus.isC1Torus.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt
    rw [hfun, torusPartDeriv_def, hl, hfd.fderiv, add_apply,
      ← torusPartDeriv_def, ← torusPartDeriv_def,
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb), Finset.sum_insert ha]

private lemma iterPartDeriv_finset_sum {d : ℕ} {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (k : ℕ) (α : Fin k → Fin d) (s : Finset ι)
      {g : ι → PeriodicTorus d → E}, (∀ a ∈ s, IsSmoothTorus (g a)) →
      ∀ x : PeriodicTorus d,
        iterPartDeriv k α (fun z ↦ ∑ a ∈ s, g a z) x = ∑ a ∈ s, iterPartDeriv k α (g a) x
  | 0, _, _, _, _, _ => by simp [iterPartDeriv]
  | k + 1, α, s, g, hg, x => by
    change torusPartDeriv (α 0) (iterPartDeriv k (Fin.tail α) fun z ↦ ∑ a ∈ s, g a z) x = _
    have hfun : (iterPartDeriv k (Fin.tail α) fun z ↦ ∑ a ∈ s, g a z) =
        fun z ↦ ∑ a ∈ s, iterPartDeriv k (Fin.tail α) (g a) z := by
      ext z; exact iterPartDeriv_finset_sum k (Fin.tail α) s hg z
    rw [hfun]
    exact torusPartDeriv_finset_sum (α 0) s (fun a ha ↦ isSmoothTorus_iterPartDeriv k _ (hg a ha)) x

private def doubleIdx {d : ℕ} (m : ℕ) (α : Fin m → Fin d) (i : Fin (2 * m)) : Fin d :=
  α ⟨i.1 / 2, by omega⟩

private lemma iteratedTorusLaplacian_eq_sum {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (m : ℕ) {f : PeriodicTorus d → E}, IsSmoothTorus f →
      ∀ x : PeriodicTorus d,
        iteratedTorusLaplacian m f x =
          ∑ α : Fin m → Fin d, iterPartDeriv (2 * m) (doubleIdx m α) f x
  | 0, f, _, x => by
    simp only [iteratedTorusLaplacian_zero, iterPartDeriv]
    rw [Fintype.sum_unique]
  | m + 1, f, hf, x => by
    rw [iteratedTorusLaplacian_succ]
    have h_it : iteratedTorusLaplacian m f =
        fun z ↦ ∑ α : Fin m → Fin d, iterPartDeriv (2 * m) (doubleIdx m α) f z := by
      ext z; exact iteratedTorusLaplacian_eq_sum m hf z
    rw [h_it, torusLaplacian_apply]
    have hsm : ∀ α : Fin m → Fin d, IsSmoothTorus (iterPartDeriv (2 * m) (doubleIdx m α) f) :=
      fun α ↦ isSmoothTorus_iterPartDeriv (2 * m) (doubleIdx m α) hf
    have hstep : ∀ j : Fin d,
        torusPartDeriv j (torusPartDeriv j fun z ↦
          ∑ α : Fin m → Fin d, iterPartDeriv (2 * m) (doubleIdx m α) f z) x =
          ∑ α : Fin m → Fin d,
            torusPartDeriv j (torusPartDeriv j (iterPartDeriv (2 * m) (doubleIdx m α) f)) x :=
      fun j ↦ by
        have h1 : (torusPartDeriv j fun z ↦
            ∑ α : Fin m → Fin d, iterPartDeriv (2 * m) (doubleIdx m α) f z) =
            fun z ↦ ∑ α : Fin m → Fin d,
              torusPartDeriv j (iterPartDeriv (2 * m) (doubleIdx m α) f) z := by
          ext z; exact torusPartDeriv_finset_sum j Finset.univ (fun α _ ↦ hsm α) z
        rw [h1]
        exact torusPartDeriv_finset_sum j Finset.univ (fun α _ ↦ (hsm α).torusPartDeriv j) x
    simp_rw [hstep]
    let e : (Fin (m + 1) → Fin d) ≃ Fin d × (Fin m → Fin d) :=
      { toFun := fun β ↦ (β 0, Fin.tail β)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun β ↦ Fin.cons_self_tail β
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun ⟨j, α⟩ _ ↦ ?_
    have h0 : doubleIdx (m + 1) (Fin.cons j α) 0 = j := by simp [doubleIdx]
    have h1 : Fin.tail (doubleIdx (m + 1) (Fin.cons j α)) 0 = j := by
      simp only [Fin.tail, doubleIdx, Fin.val_succ, Fin.val_zero]
      have hidx : (⟨(0 + 1) / 2, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by norm_num)
      rw [hidx, Fin.cons_zero]
    have htail2 : Fin.tail (Fin.tail (doubleIdx (m + 1) (Fin.cons j α))) = doubleIdx m α := by
      ext i
      have hi : i.1 < 2 * m := by simpa only [Nat.mul_eq] using i.isLt
      simp only [Fin.tail, doubleIdx, Fin.val_succ]
      have hidx : (⟨(i.1 + 1 + 1) / 2, by omega⟩ : Fin (m + 1)) =
          Fin.succ ⟨i.1 / 2, by omega⟩ := by
        ext; simp only [Fin.val_succ]; omega
      rw [hidx, Fin.cons_succ]
    change _ = iterPartDeriv (2 * m + 2) (doubleIdx (m + 1) (Fin.cons j α)) f x
    change _ = torusPartDeriv (doubleIdx (m + 1) (Fin.cons j α) 0)
      (torusPartDeriv (Fin.tail (doubleIdx (m + 1) (Fin.cons j α)) 0)
        (iterPartDeriv (2 * m) (Fin.tail (Fin.tail (doubleIdx (m + 1) (Fin.cons j α)))) f)) x
    rw [htail2, h0, h1]

private lemma continuousOn_finset_sum_aux {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {u : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every test field with `HasSmoothSpatialLift T φ` belongs to `IsC1TimeH2mSpace T m φ`. -/
theorem HasSmoothSpatialLift.isC1TimeH2mSpace {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (m : ℕ)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : HasSmoothSpatialLift T φ) :
    IsC1TimeH2mSpace T m φ := by
  have hcont_it : ContinuousOn (fun p : ℝ × PeriodicTorus d ↦
      weakIteratedLaplacian m (φ p.1) p.2) (Icc 0 T ×ˢ univ) := by
    have heq : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (PeriodicTorus d)),
        weakIteratedLaplacian m (φ p.1) p.2 =
          ∑ α : Fin m → Fin d, iteratedFDeriv ℝ (2 * m) (torusLift (φ p.1))
            (torusCenteredRep p.2) fun i ↦ EuclideanSpace.single (doubleIdx m α i) (1 : ℝ) := by
      rintro ⟨t, x⟩ hp
      rw [(hφ.isSmoothTorus hp.1).weakIteratedLaplacian_eq m,
        iteratedTorusLaplacian_eq_sum m (hφ.isSmoothTorus hp.1) x]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hlift := torusLift_iterPartDeriv (2 * m) (doubleIdx m α) (hφ.isSmoothTorus hp.1)
        (torusCenteredRep x)
      simpa [torusLift_torusCenteredRep] using hlift
    have hcont_sum : ContinuousOn (fun p : ℝ × PeriodicTorus d ↦
        ∑ α : Fin m → Fin d, iteratedFDeriv ℝ (2 * m) (torusLift (φ p.1))
          (torusCenteredRep p.2) fun i ↦ EuclideanSpace.single (doubleIdx m α i) (1 : ℝ))
        (Icc 0 T ×ˢ univ) := by
      refine continuousOn_finset_sum_aux Finset.univ fun α _ ↦ ?_
      have hEv : Continuous
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * m) ↦ EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))
            fun i ↦ EuclideanSpace.single (doubleIdx m α i) (1 : ℝ)) :=
        ContinuousLinearMap.continuous _
      exact hEv.comp_continuousOn (hφ.continuousOn_iteratedFDeriv_torusLift (2 * m))
    exact hcont_sum.congr fun p hp ↦ heq p hp
  have hmeas : AEStronglyMeasurable
      (uncurry fun t x ↦ weakIteratedLaplacian m (φ t) x)
      (volume.restrict (Ioo 0 T ×ˢ univ)) :=
    (hcont_it.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hcont_it.norm).bddAbove
  have hB0 : 0 ≤ B := (norm_nonneg _).trans <|
    hB ⟨(0, 0), ⟨⟨le_rfl, hT⟩, mem_univ 0⟩, rfl⟩
  have hbdd : ∃ M ≥ 0, ∀ t ∈ Icc 0 T,
      ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m (φ t) x‖ ^ 2 ≤ M := by
    refine ⟨B ^ 2 * (2 * Real.pi) ^ d, by positivity, fun t ht ↦ ?_⟩
    have hcont_t : Continuous fun x : PeriodicTorus d ↦ ‖weakIteratedLaplacian m (φ t) x‖ ^ 2 :=
      ((hcont_it.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht, mem_univ x⟩).norm).pow 2
    have hle : ∀ x : PeriodicTorus d, ‖weakIteratedLaplacian m (φ t) x‖ ^ 2 ≤ B ^ 2 := fun x ↦
      pow_le_pow_left₀ (norm_nonneg _) (hB ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩) 2
    calc ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m (φ t) x‖ ^ 2
        ≤ ∫ _x : PeriodicTorus d, B ^ 2 :=
          integral_mono (hcont_t.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) hle
      _ = B ^ 2 * (2 * Real.pi) ^ d := by
          rw [integral_const, volume_real_periodicTorus_univ, smul_eq_mul, mul_comm]
  exact isC1TimeH2mSpace_iff.mpr
    ⟨hφ.isC1SpaceTime, fun t ht ↦ (hφ.isSmoothTorus ht).memTorusH2m m, hmeas, hbdd⟩

/-! ### 3. Uniform viscous a-priori estimates and tightness under lower density bound -/

private lemma volume_restrict_Ioo_univ {α : Type*} [MeasureSpace α]
    [SFinite (volume : Measure α)] (T : ℝ) :
    (volume : Measure (ℝ × α)).restrict (Ioo 0 T ×ˢ (univ : Set α)) =
      (volume.restrict (Ioo 0 T)).prod volume := by
  change (volume.prod volume).restrict (Ioo 0 T ×ˢ univ) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

private lemma measurable_goodSet_of_ae {T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) :
    ∃ G : Set ℝ, G ⊆ Ioo 0 T ∧ MeasurableSet G ∧ volume (Ioo 0 T \ G) = 0 ∧ ∀ t ∈ G, P t := by
  have hnull : volume ({t ∈ Ioo 0 T | ¬ P t}) = 0 := by
    have h1 : volume.restrict (Ioo 0 T) {t | ¬ P t} = 0 := ae_iff.mp hP
    rw [Measure.restrict_apply₀'] at h1
    · simpa [Set.inter_def, and_comm] using h1
    · exact measurableSet_Ioo.nullMeasurableSet
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  refine ⟨Ioo 0 T \ N, sdiff_subset, measurableSet_Ioo.diff hNm, ?_, fun t ht ↦ ?_⟩
  · exact measure_mono_null (fun t ht' ↦ by
      simp only [Set.mem_sdiff] at ht'
      by_contra htN
      exact ht'.2 ⟨ht'.1, htN⟩) hN0
  · by_contra hnot
    exact ht.2 (hsub ⟨ht.1, hnot⟩)

private lemma ae_slice_aestronglyMeasurable {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    (μ : Measure α) [SFinite μ] {T : ℝ} {f : ℝ → α → E}
    (hf : AEStronglyMeasurable (uncurry f) ((volume.restrict (Ioo 0 T)).prod μ)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), AEStronglyMeasurable (f t) μ := by
  let g := hf.mk (uncurry f)
  have hsm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂μ, f t x = g (t, x) :=
    Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  filter_upwards [hae] with t ht
  exact ⟨fun x ↦ g (t, x), hsm.comp_measurable (measurable_const.prodMk measurable_id), ht⟩

private lemma exists_good_mem_Ioo {G : Set ℝ} {a T : ℝ}
    (hGnull : volume (Ioo 0 T \ G) = 0) (ha0 : 0 ≤ a) (haT : a < T) :
    ∃ τ ∈ G, a < τ ∧ τ < T := by
  by_contra hall
  push Not at hall
  have hsub : Ioo a T ⊆ Ioo 0 T \ G := fun x hx ↦
    ⟨⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩, fun hxG ↦ (hall x hxG hx.1).not_gt hx.2⟩
  have hvol0 : volume (Ioo a T) = 0 := measure_mono_null hsub hGnull
  rw [Real.volume_Ioo] at hvol0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr haT)).ne' hvol0

private lemma exists_good_exhaustion {T : ℝ} (hT : 0 < T) {G : Set ℝ} (hGsub : G ⊆ Ioo 0 T)
    (hGnull : volume (Ioo 0 T \ G) = 0) :
    ∃ τ : ℕ → ℝ, Monotone τ ∧ (∀ n, τ n ∈ G) ∧ ⋃ n, Ioo 0 (τ n) = Ioo 0 T := by
  have h0 : ∃ t ∈ G, T / 2 < t ∧ t < T :=
    exists_good_mem_Ioo hGnull (by positivity) (by linarith)
  have hstep : ∀ (n : ℕ) (a : ℝ), a ∈ Ioo 0 T → ∃ t ∈ G, max a (T - T / (n + 3 : ℝ)) < t ∧ t < T :=
    fun n a ha ↦ exists_good_mem_Ioo hGnull
      (le_max_of_le_left ha.1.le)
      (max_lt ha.2 (by linarith [show (0 : ℝ) < T / (n + 3 : ℝ) by positivity]))
  let build : ℕ → { t : ℝ // t ∈ G } := Nat.rec
    ⟨Classical.choose h0, (Classical.choose_spec h0).1⟩
    fun n prev ↦
      let h := hstep n prev.1 (hGsub prev.2)
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hmono : ∀ n : ℕ, (build n).1 ≤ (build (n + 1)).1 := fun n ↦ by
    let prev := build n
    let h := hstep n prev.1 (hGsub prev.2)
    exact ((le_max_left prev.1 (T - T / (n + 3 : ℝ))).trans_lt (Classical.choose_spec h).2.1).le
  have hlow : ∀ n : ℕ, T - T / ((n : ℝ) + 2) < (build n).1 := by
    intro n
    cases n with
    | zero =>
      have hspec := (Classical.choose_spec h0).2.1
      have h0eq : (build 0).1 = Classical.choose h0 := rfl
      rw [Nat.cast_zero, zero_add, h0eq]
      linarith
    | succ n =>
      let prev := build n
      let h := hstep n prev.1 (hGsub prev.2)
      have hspec := (Classical.choose_spec h).2.1
      have hcast : (((n + 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      exact (le_max_right prev.1 (T - T / ((n : ℝ) + 3))).trans_lt hspec
  refine ⟨fun n ↦ (build n).1, monotone_nat_of_le_succ hmono, fun n ↦ (build n).2, ?_⟩
  ext t
  simp only [mem_iUnion, mem_Ioo]
  refine ⟨fun ⟨n, ht0, htτ⟩ ↦ ⟨ht0, htτ.trans (hGsub (build n).2).2⟩, fun ⟨ht0, htT⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr htT) hT)
  refine ⟨n, ht0, ?_⟩
  have hdiv : T / ((n : ℝ) + 2) < T - t := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h2 : T / ((n : ℝ) + 2) = T * ((1 : ℝ) / ((n : ℝ) + 2)) := by ring
    rw [h2]
    calc T * (1 / ((n : ℝ) + 2))
        < T * (1 / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left h1 hT
      _ < T * ((T - t) / T) := mul_lt_mul_of_pos_left hn hT
      _ = T - t := by field_simp [hT.ne']
  linarith [hlow n]

private lemma rpow_le_one_add_rpow {s r γ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hrγ : r ≤ γ) :
    s ^ r ≤ 1 + s ^ γ := by
  rcases le_total s 1 with hs1 | hs1
  · exact (Real.rpow_le_one hs hs1 hr).trans (le_add_of_nonneg_right (Real.rpow_nonneg hs γ))
  · exact (Real.rpow_le_rpow_of_exponent_le hs1 hrγ).trans (le_add_of_nonneg_left zero_le_one)

private lemma rpow_le_one_add_rpow_self {s r : ℝ} (hs : 0 ≤ s) (hr1 : 1 ≤ r) :
    s ≤ 1 + s ^ r := by
  simpa using rpow_le_one_add_rpow hs zero_le_one hr1

private lemma add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have hab : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc (a + b) ^ r
      ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) hab hr
    _ = 2 ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl ha))
    _ ≤ 2 ^ r * (a ^ r + b ^ r) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Uniform a-priori estimates (`\eqref{energy bounds}`) on a full-measure measurable good-time set
$G \subseteq (0, T)$ and across space-time $(0, T) \times \mathbb{T}^d$ for a viscous dissipative
weak solution. -/
theorem viscous_apriori_bounds {d : ℕ} {T lam γ ε E₀ : ℝ} {m : ℕ}
    {ρ₀ε : PeriodicTorus d → ℝ} {u₀ε : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ → PeriodicTorus d → ℝ} {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hε : 0 < ε) (hE₀ : 0 ≤ E₀)
    (hinit : ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ε x * ‖u₀ε x‖ ^ 2 + pressurePotential γ (ρ₀ε x)) ≤ E₀)
    (hsol : IsViscousDissipativeWeakSol T lam γ ε m ρ₀ε u₀ε ρ u) :
    ∃ G : Set ℝ, G ⊆ Ioo 0 T ∧ MeasurableSet G ∧ volume (Ioo 0 T \ G) = 0 ∧
      (∀ t ∈ G,
        AEStronglyMeasurable (ρ t) volume ∧
        AEStronglyMeasurable (u t) volume ∧
        Integrable (fun x : PeriodicTorus d ↦
          (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x)) volume ∧
        (∫ x : PeriodicTorus d,
          ((1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x))) ≤ E₀ ∧
        Integrable (fun x : PeriodicTorus d ↦ ρ t x ^ γ) volume ∧
        (∫ x : PeriodicTorus d, ρ t x ^ γ) ≤ (γ - 1) * E₀ ∧
        Integrable (ρ t) volume ∧
        (∫ x : PeriodicTorus d, ρ t x) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
        Integrable (fun x : PeriodicTorus d ↦ ρ t x ^ 2) volume ∧
        (∫ x : PeriodicTorus d, ρ t x ^ 2) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
        Integrable (fun x : PeriodicTorus d ↦ ρ t x * ‖u t x‖ ^ 2) volume ∧
        (∫ x : PeriodicTorus d, ρ t x * ‖u t x‖ ^ 2) ≤ 2 * E₀ ∧
        Integrable (fun x : PeriodicTorus d ↦ (ρ t x * ‖u t x‖) ^ momentumExp γ) volume ∧
        (∫ x : PeriodicTorus d, (ρ t x * ‖u t x‖) ^ momentumExp γ) ≤ max (γ - 1) 2 * E₀ ∧
        Integrable (fun x : PeriodicTorus d ↦ ρ t x • u t x) volume ∧
        (∫ x : PeriodicTorus d, ‖ρ t x • u t x‖) ≤
          (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀) ∧
      (ε * ∫ p in Ioo 0 T ×ˢ univ, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2 ≤ E₀) ∧
      ((1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
        ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀) ∧
      IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        (ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖) ^ momentumExp γ)
        (Ioo 0 T ×ˢ univ) volume ∧
      ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
        (ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖) ^ momentumExp γ ≤
          T * 2 ^ (momentumExp γ + 1) * ((2 * Real.pi) ^ d + (γ - 1) * E₀) *
            (max (γ - 1) 2 * E₀) := by
  have hρ_sl : ∀ᵐ t ∂volume.restrict (Ioo 0 T), AEStronglyMeasurable (ρ t) volume :=
    ae_slice_aestronglyMeasurable volume (by
      rw [← volume_restrict_Ioo_univ]; exact hsol.ρ_meas)
  have hu_sl : ∀ᵐ t ∂volume.restrict (Ioo 0 T), AEStronglyMeasurable (u t) volume :=
    ae_slice_aestronglyMeasurable volume (by
      rw [← volume_restrict_Ioo_univ]; exact hsol.u_meas)
  have hae_all : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (ρ t) volume ∧
      AEStronglyMeasurable (u t) volume ∧
      Integrable (fun x : PeriodicTorus d ↦
        (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x)) volume ∧
      ((∫ x : PeriodicTorus d,
          ((1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x))) +
        ε * (∫ t' in Ioo 0 t, ∫ x : PeriodicTorus d,
          ‖weakIteratedLaplacian m (u t') x‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ t' in Ioo 0 t, ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ t' p.1 * ρ t' p.2 * ‖u t' p.1 - u t' p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2)) ≤
        ∫ x : PeriodicTorus d,
          ((1 / 2 : ℝ) * ρ₀ε x * ‖u₀ε x‖ ^ 2 + pressurePotential γ (ρ₀ε x))) :=
    hρ_sl.and (hu_sl.and (hsol.energy_integrable.and hsol.energy_ineq))
  obtain ⟨G, hGsub, hGm, hGnull, hG⟩ := measurable_goodSet_of_ae hae_all
  have hγ1 : 0 < γ - 1 := by linarith
  have hr1 : 1 < momentumExp γ := one_lt_momentumExp hγ
  have hslice : ∀ t ∈ G,
      AEStronglyMeasurable (ρ t) volume ∧
      AEStronglyMeasurable (u t) volume ∧
      Integrable (fun x : PeriodicTorus d ↦
        (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x)) volume ∧
      (∫ x : PeriodicTorus d,
        ((1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x))) ≤ E₀ ∧
      Integrable (fun x : PeriodicTorus d ↦ ρ t x ^ γ) volume ∧
      (∫ x : PeriodicTorus d, ρ t x ^ γ) ≤ (γ - 1) * E₀ ∧
      Integrable (ρ t) volume ∧
      (∫ x : PeriodicTorus d, ρ t x) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
      Integrable (fun x : PeriodicTorus d ↦ ρ t x ^ 2) volume ∧
      (∫ x : PeriodicTorus d, ρ t x ^ 2) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
      Integrable (fun x : PeriodicTorus d ↦ ρ t x * ‖u t x‖ ^ 2) volume ∧
      (∫ x : PeriodicTorus d, ρ t x * ‖u t x‖ ^ 2) ≤ 2 * E₀ ∧
      Integrable (fun x : PeriodicTorus d ↦ (ρ t x * ‖u t x‖) ^ momentumExp γ) volume ∧
      (∫ x : PeriodicTorus d, (ρ t x * ‖u t x‖) ^ momentumExp γ) ≤ max (γ - 1) 2 * E₀ ∧
      Integrable (fun x : PeriodicTorus d ↦ ρ t x • u t x) volume ∧
      (∫ x : PeriodicTorus d, ‖ρ t x • u t x‖) ≤
        (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀ := by
    intro t ht
    obtain ⟨hρm, hum, hEint, hEineq⟩ := hG t ht
    have hρnn : ∀ x, 0 ≤ ρ t x := fun x ↦ hsol.ρ_nonneg t (Ioo_subset_Icc_self (hGsub ht)) x
    have hlap_nn : 0 ≤ ε * ∫ t' in Ioo 0 t, ∫ x : PeriodicTorus d,
        ‖weakIteratedLaplacian m (u t') x‖ ^ 2 :=
      mul_nonneg hε.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
    have hnl_nn : 0 ≤ (1 / 2 : ℝ) * ∫ t' in Ioo 0 t, ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ t' p.1 * ρ t' p.2 * ‖u t' p.1 - u t' p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2) := by
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t' ht' ↦ ?_)
      refine integral_nonneg fun p ↦ ?_
      have ht'Icc : t' ∈ Icc 0 T := Ioo_subset_Icc_self ⟨ht'.1, ht'.2.trans (hGsub ht).2⟩
      exact mul_nonneg (mul_nonneg (mul_nonneg (hsol.ρ_nonneg t' ht'Icc p.1)
        (hsol.ρ_nonneg t' ht'Icc p.2)) (sq_nonneg _)) (periodicFracKernel_nonneg lam _)
    have hE_le : ∫ x : PeriodicTorus d,
        ((1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x)) ≤ E₀ := by linarith
    have hP_eq : ∀ x, ρ t x ^ γ = (γ - 1) * pressurePotential γ (ρ t x) := fun x ↦ by
      rw [pressurePotential_of_nonneg (hρnn x)]; field_simp [hγ1.ne']
    have hP_le : ∀ x, ρ t x ^ γ ≤
        (γ - 1) * ((1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x)) := fun x ↦ by
      rw [hP_eq x]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (by positivity) (hρnn x)) (sq_nonneg _))) hγ1.le
    have hγ_int : Integrable (fun x : PeriodicTorus d ↦ ρ t x ^ γ) volume := by
      refine (hEint.const_mul (γ - 1)).mono'
        (hρm.aemeasurable.pow_const γ).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρnn x) γ)]
      exact hP_le x
    have hγ_le : ∫ x : PeriodicTorus d, ρ t x ^ γ ≤ (γ - 1) * E₀ :=
      (integral_mono hγ_int (hEint.const_mul (γ - 1)) hP_le).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hE_le hγ1.le)
    have h1_int : Integrable (ρ t) volume := by
      refine ((integrable_const (1 : ℝ)).add hγ_int).mono' hρm (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hρnn x)]
      exact rpow_le_one_add_rpow_self (hρnn x) (by linarith)
    have h1_le : ∫ x : PeriodicTorus d, ρ t x ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ := by
      calc ∫ x : PeriodicTorus d, ρ t x
          ≤ ∫ x : PeriodicTorus d, (1 + ρ t x ^ γ) :=
            integral_mono h1_int ((integrable_const 1).add hγ_int)
              fun x ↦ rpow_le_one_add_rpow_self (hρnn x) (by linarith)
        _ = (2 * Real.pi) ^ d + ∫ x : PeriodicTorus d, ρ t x ^ γ := by
            rw [integral_add (integrable_const 1) hγ_int, integral_const,
              volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
        _ ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ := by linarith
    have h2_int : Integrable (fun x : PeriodicTorus d ↦ ρ t x ^ 2) volume := by
      refine ((integrable_const (1 : ℝ)).add hγ_int).mono' (hρm.pow 2)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa using rpow_le_one_add_rpow (hρnn x) zero_le_two hγ
    have h2_le : ∫ x : PeriodicTorus d, ρ t x ^ 2 ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ := by
      calc ∫ x : PeriodicTorus d, ρ t x ^ 2
          ≤ ∫ x : PeriodicTorus d, (1 + ρ t x ^ γ) :=
            integral_mono h2_int ((integrable_const 1).add hγ_int) fun x ↦ by
              simpa using rpow_le_one_add_rpow (hρnn x) zero_le_two hγ
        _ = (2 * Real.pi) ^ d + ∫ x : PeriodicTorus d, ρ t x ^ γ := by
            rw [integral_add (integrable_const 1) hγ_int, integral_const,
              volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
        _ ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ := by linarith
    have hk_le : ∀ x, ρ t x * ‖u t x‖ ^ 2 ≤
        2 * ((1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x)) := fun x ↦ by
      linarith [pressurePotential_nonneg (γ := γ) (by linarith) (ρ t x)]
    have hk_int : Integrable (fun x : PeriodicTorus d ↦ ρ t x * ‖u t x‖ ^ 2) volume := by
      refine (hEint.const_mul 2).mono' (hρm.mul (hum.norm.pow 2))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hρnn x) (sq_nonneg _))]
      exact hk_le x
    have hk_bound : ∫ x : PeriodicTorus d, ρ t x * ‖u t x‖ ^ 2 ≤ 2 * E₀ :=
      (integral_mono hk_int (hEint.const_mul 2) hk_le).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hE_le zero_le_two)
    have hmom_pt : ∀ x, (ρ t x * ‖u t x‖) ^ momentumExp γ ≤
        max (γ - 1) 2 * ((1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2 + pressurePotential γ (ρ t x)) :=
      fun x ↦ by
        have hmk := rpow_momentum_le_energyIntegrand hγ (mkState (ρ t x) (u t x))
        simpa [stateDensity_mkState_of_nonneg (hρnn x), stateVel_mkState, energyIntegrand_def]
          using hmk
    have hmom_r_int : Integrable (fun x : PeriodicTorus d ↦
        (ρ t x * ‖u t x‖) ^ momentumExp γ) volume := by
      refine (hEint.const_mul (max (γ - 1) 2)).mono'
        ((hρm.mul hum.norm).aemeasurable.pow_const _).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (hρnn x) (norm_nonneg _)) _)]
      exact hmom_pt x
    have hmom_r_le : ∫ x : PeriodicTorus d, (ρ t x * ‖u t x‖) ^ momentumExp γ ≤
        max (γ - 1) 2 * E₀ :=
      (integral_mono hmom_r_int (hEint.const_mul _) hmom_pt).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hE_le (by positivity))
    have hmom_norm_pt : ∀ x, ‖ρ t x • u t x‖ ≤ 1 + (ρ t x * ‖u t x‖) ^ momentumExp γ := fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hρnn x)]
      exact rpow_le_one_add_rpow_self (mul_nonneg (hρnn x) (norm_nonneg _)) hr1.le
    have hmom_int : Integrable (fun x : PeriodicTorus d ↦ ρ t x • u t x) volume :=
      ((integrable_const (1 : ℝ)).add hmom_r_int).mono' (hρm.smul hum)
        (Eventually.of_forall hmom_norm_pt)
    have hmom_le : ∫ x : PeriodicTorus d, ‖ρ t x • u t x‖ ≤
        (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀ := by
      calc ∫ x : PeriodicTorus d, ‖ρ t x • u t x‖
          ≤ ∫ x : PeriodicTorus d, (1 + (ρ t x * ‖u t x‖) ^ momentumExp γ) :=
            integral_mono hmom_int.norm ((integrable_const 1).add hmom_r_int) hmom_norm_pt
        _ = (2 * Real.pi) ^ d + ∫ x : PeriodicTorus d, (ρ t x * ‖u t x‖) ^ momentumExp γ := by
            rw [integral_add (integrable_const 1) hmom_r_int, integral_const,
              volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
        _ ≤ (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀ := by linarith
    exact ⟨hρm, hum, hEint, hE_le, hγ_int, hγ_le, h1_int, h1_le, h2_int, h2_le,
      hk_int, hk_bound, hmom_r_int, hmom_r_le, hmom_int, hmom_le⟩
  obtain ⟨τ_seq, hτ_mono, hτ_G, hτ_un⟩ := exists_good_exhaustion hT hGsub hGnull
  have hlap_T : ε * ∫ p in Ioo 0 T ×ˢ univ, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2 ≤ E₀ := by
    let F : ℝ × PeriodicTorus d → ℝ := fun p ↦ ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2
    have hF_un : ⋃ n, (Ioo 0 (τ_seq n) ×ˢ (univ : Set (PeriodicTorus d))) = Ioo 0 T ×ˢ univ := by
      rw [← iUnion_prod_const, hτ_un]
    have hF_int : IntegrableOn F
        (⋃ n, (Ioo 0 (τ_seq n) ×ˢ (univ : Set (PeriodicTorus d)))) volume := by
      rw [hF_un]; exact hsol.lap_L2
    have hF_lim : Tendsto (fun n ↦ ∫ p in Ioo 0 (τ_seq n) ×ˢ univ, F p) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ univ, F p)) := by
      have h := tendsto_setIntegral_of_monotone
        (fun n ↦ measurableSet_Ioo.prod MeasurableSet.univ)
        (fun _ _ h ↦ prod_mono (Ioo_subset_Ioo_right (hτ_mono h)) Subset.rfl) hF_int
      rwa [hF_un] at h
    refine le_of_tendsto (tendsto_const_nhds.mul hF_lim) (Eventually.of_forall fun n ↦ ?_)
    have hn_le : ε * ∫ p in Ioo 0 (τ_seq n) ×ˢ univ, F p =
        ε * ∫ t' in Ioo 0 (τ_seq n), ∫ x : PeriodicTorus d, F (t', x) := by
      congr 1
      have hsub_int : Integrable F ((volume.restrict (Ioo 0 (τ_seq n))).prod volume) := by
        rw [← volume_restrict_Ioo_univ]
        exact hsol.lap_L2.mono_set
          (prod_mono (Ioo_subset_Ioo_right (hGsub (hτ_G n)).2.le) Subset.rfl)
      rw [volume_restrict_Ioo_univ]
      exact integral_prod F hsub_int
    rw [hn_le]
    have hE_ge : 0 ≤ ∫ x : PeriodicTorus d, ((1 / 2 : ℝ) * ρ (τ_seq n) x * ‖u (τ_seq n) x‖ ^ 2 +
        pressurePotential γ (ρ (τ_seq n) x)) :=
      integral_nonneg fun x ↦ add_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (hsol.ρ_nonneg _ (Ioo_subset_Icc_self (hGsub (hτ_G n))) x)) (sq_nonneg _))
        (pressurePotential_nonneg (by linarith) _)
    have hnl_ge : 0 ≤ (1 / 2 : ℝ) * ∫ t' in Ioo 0 (τ_seq n),
        ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ t' p.1 * ρ t' p.2 * ‖u t' p.1 - u t' p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2) := by
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t' ht' ↦ ?_)
      refine integral_nonneg fun p ↦ ?_
      have ht'Icc : t' ∈ Icc 0 T := Ioo_subset_Icc_self ⟨ht'.1, ht'.2.trans (hGsub (hτ_G n)).2⟩
      exact mul_nonneg (mul_nonneg (mul_nonneg (hsol.ρ_nonneg t' ht'Icc p.1)
        (hsol.ρ_nonneg t' ht'Icc p.2)) (sq_nonneg _)) (periodicFracKernel_nonneg lam _)
    linarith [(hG (τ_seq n) (hτ_G n)).2.2.2]
  have hnl_T : (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀ := by
    let F : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun q ↦
      ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)
    have hF_un : ⋃ n, (Ioo 0 (τ_seq n) ×ˢ (univ : Set (PeriodicTorus d × PeriodicTorus d))) =
        Ioo 0 T ×ˢ univ := by rw [← iUnion_prod_const, hτ_un]
    have hF_int : IntegrableOn F
        (⋃ n, (Ioo 0 (τ_seq n) ×ˢ (univ : Set (PeriodicTorus d × PeriodicTorus d)))) volume := by
      rw [hF_un]; exact hsol.nonlocal_diss_integrable
    have hF_lim : Tendsto (fun n ↦ ∫ q in Ioo 0 (τ_seq n) ×ˢ univ, F q) atTop
        (𝓝 (∫ q in Ioo 0 T ×ˢ univ, F q)) := by
      have h := tendsto_setIntegral_of_monotone
        (fun n ↦ measurableSet_Ioo.prod MeasurableSet.univ)
        (fun _ _ h ↦ prod_mono (Ioo_subset_Ioo_right (hτ_mono h)) Subset.rfl) hF_int
      rwa [hF_un] at h
    refine le_of_tendsto (tendsto_const_nhds.mul hF_lim) (Eventually.of_forall fun n ↦ ?_)
    have hn_le : (1 / 2 : ℝ) * ∫ q in Ioo 0 (τ_seq n) ×ˢ univ, F q =
        (1 / 2 : ℝ) * ∫ t' in Ioo 0 (τ_seq n),
          ∫ p : PeriodicTorus d × PeriodicTorus d, F (t', p) := by
      congr 1
      have hsub_int : Integrable F ((volume.restrict (Ioo 0 (τ_seq n))).prod volume) := by
        rw [← volume_restrict_Ioo_univ]
        exact hsol.nonlocal_diss_integrable.mono_set
          (prod_mono (Ioo_subset_Ioo_right (hGsub (hτ_G n)).2.le) Subset.rfl)
      rw [volume_restrict_Ioo_univ]
      exact integral_prod F hsub_int
    rw [hn_le]
    have hE_ge : 0 ≤ ∫ x : PeriodicTorus d, ((1 / 2 : ℝ) * ρ (τ_seq n) x * ‖u (τ_seq n) x‖ ^ 2 +
        pressurePotential γ (ρ (τ_seq n) x)) :=
      integral_nonneg fun x ↦ add_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (hsol.ρ_nonneg _ (Ioo_subset_Icc_self (hGsub (hτ_G n))) x)) (sq_nonneg _))
        (pressurePotential_nonneg (by linarith) _)
    have hlap_ge : 0 ≤ ε * ∫ t' in Ioo 0 (τ_seq n), ∫ x : PeriodicTorus d,
        ‖weakIteratedLaplacian m (u t') x‖ ^ 2 :=
      mul_nonneg hε.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [(hG (τ_seq n) (hτ_G n)).2.2.2]
  set r := momentumExp γ
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  let W : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun q ↦
    (ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖) ^ r
  let B : ℝ := 2 ^ (r + 1) * ((2 * Real.pi) ^ d + (γ - 1) * E₀) * (max (γ - 1) 2 * E₀)
  have hB0 : 0 ≤ B := by positivity
  let qmp1 : QuasiMeasurePreserving (Prod.map id (Prod.fst : PeriodicTorus d × PeriodicTorus d → _))
      ((volume.restrict (Ioo 0 T)).prod volume)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_fst
  let qmp2 : QuasiMeasurePreserving (Prod.map id (Prod.snd : PeriodicTorus d × PeriodicTorus d → _))
      ((volume.restrict (Ioo 0 T)).prod volume)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_snd
  have hρ_m : AEStronglyMeasurable (uncurry ρ) ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [← volume_restrict_Ioo_univ]; exact hsol.ρ_meas
  have hu_m : AEStronglyMeasurable (uncurry u) ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [← volume_restrict_Ioo_univ]; exact hsol.u_meas
  have hρ_meas1 : AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ ρ q.1 q.2.1)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    hρ_m.comp_quasiMeasurePreserving qmp1
  have hρ_meas2 : AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ ρ q.1 q.2.2)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    hρ_m.comp_quasiMeasurePreserving qmp2
  have hu_meas1 : AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ u q.1 q.2.1)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    hu_m.comp_quasiMeasurePreserving qmp1
  have hu_meas2 : AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ u q.1 q.2.2)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    hu_m.comp_quasiMeasurePreserving qmp2
  have hW_meas : AEStronglyMeasurable W ((volume.restrict (Ioo 0 T)).prod volume) :=
    (((hρ_meas1.mul hρ_meas2).mul (hu_meas1.sub hu_meas2).norm).aemeasurable.pow_const
      r).aestronglyMeasurable
  have hW_nn : ∀ t ∈ Ioo 0 T, ∀ p : PeriodicTorus d × PeriodicTorus d, 0 ≤ W (t, p) :=
    fun t ht p ↦ Real.rpow_nonneg (mul_nonneg (mul_nonneg
      (hsol.ρ_nonneg t (Ioo_subset_Icc_self ht) p.1)
      (hsol.ρ_nonneg t (Ioo_subset_Icc_self ht) p.2)) (norm_nonneg _)) r
  have hW_slice : ∀ t ∈ G, Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ W (t, p))
      volume ∧ ∫ p : PeriodicTorus d × PeriodicTorus d, W (t, p) ≤ B := by
    intro t ht
    obtain ⟨hρm, hum, _, _, hγ_int, hγ_le, _, _, _, _, _, _, hmom_r_int, hmom_r_le, _, _⟩ :=
      hslice t ht
    have hρnn : ∀ x, 0 ≤ ρ t x := fun x ↦ hsol.ρ_nonneg t (Ioo_subset_Icc_self (hGsub ht)) x
    let g1 : PeriodicTorus d → ℝ := fun x ↦ (ρ t x * ‖u t x‖) ^ r
    let g2 : PeriodicTorus d → ℝ := fun y ↦ 1 + ρ t y ^ γ
    have hg1 : Integrable g1 volume := hmom_r_int
    have hg2 : Integrable g2 volume := (integrable_const 1).add hγ_int
    have hg12 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g1 p.1 * g2 p.2) volume :=
      hg1.mul_prod hg2
    have hg21 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g2 p.1 * g1 p.2) volume :=
      hg2.mul_prod hg1
    have hmaj_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2)) volume :=
      (hg12.add hg21).const_mul (2 ^ r)
    have hW_m_t : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦ W (t, p))
        volume :=
      (((hρm.comp_fst.mul hρm.comp_snd).mul
        (hum.comp_fst.sub hum.comp_snd).norm).aemeasurable.pow_const r).aestronglyMeasurable
    have hpt : ∀ p : PeriodicTorus d × PeriodicTorus d,
        W (t, p) ≤ 2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2) := fun ⟨x, y⟩ ↦ by
      have hx0 : 0 ≤ ρ t x := hρnn x
      have hy0 : 0 ≤ ρ t y := hρnn y
      have ha0 : 0 ≤ ρ t y * (ρ t x * ‖u t x‖) := mul_nonneg hy0 (mul_nonneg hx0 (norm_nonneg _))
      have hb0 : 0 ≤ ρ t x * (ρ t y * ‖u t y‖) := mul_nonneg hx0 (mul_nonneg hy0 (norm_nonneg _))
      have htri : ρ t x * ρ t y * ‖u t x - u t y‖ ≤
          ρ t y * (ρ t x * ‖u t x‖) + ρ t x * (ρ t y * ‖u t y‖) := by
        have h1 : ‖u t x - u t y‖ ≤ ‖u t x‖ + ‖u t y‖ := norm_sub_le _ _
        nlinarith [mul_nonneg hx0 hy0]
      calc W (t, (x, y))
          ≤ (ρ t y * (ρ t x * ‖u t x‖) + ρ t x * (ρ t y * ‖u t y‖)) ^ r :=
            Real.rpow_le_rpow (mul_nonneg (mul_nonneg hx0 hy0) (norm_nonneg _)) htri hr_pos.le
        _ ≤ 2 ^ r * ((ρ t y * (ρ t x * ‖u t x‖)) ^ r + (ρ t x * (ρ t y * ‖u t y‖)) ^ r) :=
            add_rpow_le_two_rpow_mul ha0 hb0 hr_pos.le
        _ = 2 ^ r * (ρ t x * ‖u t x‖) ^ r * ρ t y ^ r +
            2 ^ r * ρ t x ^ r * (ρ t y * ‖u t y‖) ^ r := by
            rw [Real.mul_rpow hy0 (mul_nonneg hx0 (norm_nonneg _)),
              Real.mul_rpow hx0 (mul_nonneg hy0 (norm_nonneg _))]
            ring
        _ ≤ 2 ^ r * ((ρ t x * ‖u t x‖) ^ r * (1 + ρ t y ^ γ) +
            (1 + ρ t x ^ γ) * (ρ t y * ‖u t y‖) ^ r) := by
            have hxr : ρ t x ^ r ≤ 1 + ρ t x ^ γ :=
              rpow_le_one_add_rpow hx0 hr_pos.le (momentumExp_le hγ)
            have hyr : ρ t y ^ r ≤ 1 + ρ t y ^ γ :=
              rpow_le_one_add_rpow hy0 hr_pos.le (momentumExp_le hγ)
            have h1 : 2 ^ r * ((ρ t x * ‖u t x‖) ^ r * ρ t y ^ r) ≤
                2 ^ r * ((ρ t x * ‖u t x‖) ^ r * (1 + ρ t y ^ γ)) := by
              gcongr
            have h2 : 2 ^ r * (ρ t x ^ r * (ρ t y * ‖u t y‖) ^ r) ≤
                2 ^ r * ((1 + ρ t x ^ γ) * (ρ t y * ‖u t y‖) ^ r) := by
              gcongr
            linarith
    have hW_int_t : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ W (t, p)) volume :=
      hmaj_int.mono' hW_m_t (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hW_nn t (hGsub ht) p)]
        exact hpt p)
    have hI2 : ∫ x : PeriodicTorus d, g2 x ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ := by
      dsimp only [g2]
      rw [integral_add (integrable_const 1) hγ_int, integral_const,
        volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
      linarith
    have hI2_nn : 0 ≤ ∫ x : PeriodicTorus d, g2 x :=
      integral_nonneg fun x ↦ add_nonneg zero_le_one (Real.rpow_nonneg (hρnn x) γ)
    have hI1_nn : 0 ≤ ∫ x : PeriodicTorus d, g1 x :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (mul_nonneg (hρnn x) (norm_nonneg _)) _
    have hprod_le : (∫ x, g1 x) * (∫ y, g2 y) ≤
        ((2 * Real.pi) ^ d + (γ - 1) * E₀) * (max (γ - 1) 2 * E₀) := by
      rw [mul_comm]
      exact mul_le_mul hI2 hmom_r_le hI1_nn (add_nonneg (by positivity) (mul_nonneg hγ1.le hE₀))
    have hW_le_t : ∫ p : PeriodicTorus d × PeriodicTorus d, W (t, p) ≤ B := by
      calc ∫ p : PeriodicTorus d × PeriodicTorus d, W (t, p)
          ≤ ∫ p : PeriodicTorus d × PeriodicTorus d,
              2 ^ r * (g1 p.1 * g2 p.2 + g2 p.1 * g1 p.2) :=
            integral_mono hW_int_t hmaj_int hpt
        _ = 2 ^ r * ((∫ x, g1 x) * (∫ y, g2 y) + (∫ x, g2 x) * (∫ y, g1 y)) := by
            rw [integral_const_mul, integral_add hg12 hg21]
            change 2 ^ r * ((∫ p, g1 p.1 * g2 p.2 ∂volume.prod volume) +
              (∫ p, g2 p.1 * g1 p.2 ∂volume.prod volume)) = _
            rw [integral_prod_mul, integral_prod_mul]
        _ ≤ 2 ^ r * (((2 * Real.pi) ^ d + (γ - 1) * E₀) * (max (γ - 1) 2 * E₀) +
              ((2 * Real.pi) ^ d + (γ - 1) * E₀) * (max (γ - 1) 2 * E₀)) := by
            gcongr
        _ = B := by
            dsimp only [B]
            rw [Real.rpow_add two_pos, Real.rpow_one]
            ring
    exact ⟨hW_int_t, hW_le_t⟩
  have hG_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ G := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    convert hGnull using 2
    ext t
    simp [and_comm]
  have hW_lint : ∫⁻ q, ‖W q‖ₑ ∂((volume.restrict (Ioo 0 T)).prod volume) ≤
      ENNReal.ofReal (T * B) := by
    rw [lintegral_prod _ hW_meas.eNorm]
    calc ∫⁻ t, (∫⁻ p : PeriodicTorus d × PeriodicTorus d, ‖W (t, p)‖ₑ) ∂volume.restrict (Ioo 0 T)
        ≤ ∫⁻ _t, ENNReal.ofReal B ∂volume.restrict (Ioo 0 T) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hG_ae] with t ht
          have h1 : ∫⁻ p : PeriodicTorus d × PeriodicTorus d, ‖W (t, p)‖ₑ =
              ENNReal.ofReal (∫ p : PeriodicTorus d × PeriodicTorus d, W (t, p)) := by
            simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_nn t (hGsub ht) _)] using
              (ofReal_integral_eq_lintegral_ofReal (hW_slice t ht).1
                (Eventually.of_forall fun p ↦ hW_nn t (hGsub ht) p)).symm
          rw [h1]
          exact ENNReal.ofReal_le_ofReal (hW_slice t ht).2
      _ = ENNReal.ofReal B * (volume.restrict (Ioo 0 T)) univ := lintegral_const _
      _ = ENNReal.ofReal (T * B) := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
            ← ENNReal.ofReal_mul hB0, mul_comm]
  have hW_int_prod : Integrable W ((volume.restrict (Ioo 0 T)).prod volume) :=
    ⟨hW_meas, hW_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hW_intOn : IntegrableOn W (Ioo 0 T ×ˢ univ) volume := by
    rw [IntegrableOn, volume_restrict_Ioo_univ]; exact hW_int_prod
  have hW_le : ∫ q in Ioo 0 T ×ˢ univ, W q ≤ T * B := by
    rw [volume_restrict_Ioo_univ, integral_prod W hW_int_prod]
    calc ∫ t in Ioo 0 T, ∫ p : PeriodicTorus d × PeriodicTorus d, W (t, p)
        ≤ ∫ _t in Ioo 0 T, B := by
          refine setIntegral_mono_ae_restrict ?_
            (integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne)
            (by filter_upwards [hG_ae] with t ht; exact (hW_slice t ht).2)
          exact hW_int_prod.integral_prod_left
      _ = T * B := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
  exact ⟨G, hGsub, hGm, hGnull, hslice, hlap_T, hnl_T, hW_intOn,
    by simpa [B, W, mul_assoc] using hW_le⟩

/-- Under a uniform positive lower density bound $c_\rho \le \varrho$, viscous dissipative weak
solutions satisfy a uniform $L^\infty_t L^2_x$ velocity bound on the good-time set and space-time
$L^2$ integrability. -/
theorem viscous_vel_sq_bound {d : ℕ} {T E₀ c_ρ : ℝ}
    {ρ : ℝ → PeriodicTorus d → ℝ} {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hE₀ : 0 ≤ E₀) (hc : 0 < c_ρ)
    (hlower : ∀ t ∈ Icc 0 T, ∀ x, c_ρ ≤ ρ t x)
    {G : Set ℝ} (hGsub : G ⊆ Ioo 0 T) (hGnull : volume (Ioo 0 T \ G) = 0)
    (hu_meas : AEStronglyMeasurable (uncurry u) (volume.restrict (Ioo 0 T ×ˢ univ)))
    (hslice : ∀ t ∈ G, AEStronglyMeasurable (u t) volume ∧
      Integrable (fun x : PeriodicTorus d ↦ ρ t x * ‖u t x‖ ^ 2) volume ∧
      (∫ x : PeriodicTorus d, ρ t x * ‖u t x‖ ^ 2) ≤ 2 * E₀) :
    (∀ t ∈ G, Integrable (fun x : PeriodicTorus d ↦ ‖u t x‖ ^ 2) volume ∧
      (∫ x : PeriodicTorus d, ‖u t x‖ ^ 2) ≤ 2 * E₀ / c_ρ) ∧
    IntegrableOn (fun p : ℝ × PeriodicTorus d ↦ ‖u p.1 p.2‖ ^ 2) (Ioo 0 T ×ˢ univ) volume ∧
    ∫ p in Ioo 0 T ×ˢ univ, ‖u p.1 p.2‖ ^ 2 ≤ T * (2 * E₀ / c_ρ) := by
  have hpt : ∀ t ∈ Ioo 0 T, ∀ x : PeriodicTorus d,
      ‖u t x‖ ^ 2 ≤ c_ρ⁻¹ * (ρ t x * ‖u t x‖ ^ 2) := fun t ht x ↦ by
    have h1 : c_ρ * ‖u t x‖ ^ 2 ≤ ρ t x * ‖u t x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hlower t (Ioo_subset_Icc_self ht) x) (sq_nonneg _)
    calc ‖u t x‖ ^ 2 = c_ρ⁻¹ * (c_ρ * ‖u t x‖ ^ 2) := by field_simp [hc.ne']
      _ ≤ c_ρ⁻¹ * (ρ t x * ‖u t x‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  have hG_slice : ∀ t ∈ G, Integrable (fun x : PeriodicTorus d ↦ ‖u t x‖ ^ 2) volume ∧
      (∫ x : PeriodicTorus d, ‖u t x‖ ^ 2) ≤ 2 * E₀ / c_ρ := fun t ht ↦ by
    obtain ⟨hum, hk_int, hk_le⟩ := hslice t ht
    have h2_int : Integrable (fun x : PeriodicTorus d ↦ ‖u t x‖ ^ 2) volume := by
      refine (hk_int.const_mul c_ρ⁻¹).mono' (hum.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt t (hGsub ht) x
    have h2_le : ∫ x : PeriodicTorus d, ‖u t x‖ ^ 2 ≤ 2 * E₀ / c_ρ :=
      (integral_mono h2_int (hk_int.const_mul c_ρ⁻¹) (fun x ↦ hpt t (hGsub ht) x)).trans
        (by rw [integral_const_mul, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hk_le (inv_nonneg.mpr hc.le))
    exact ⟨h2_int, h2_le⟩
  have hG_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ G := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    convert hGnull using 2
    ext t
    simp [and_comm]
  have hu2_meas : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦ ‖u p.1 p.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    change AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦ ‖uncurry u p‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod volume)
    rw [← volume_restrict_Ioo_univ]; exact hu_meas.norm.pow 2
  have hu2_lint : ∫⁻ p, ‖‖u p.1 p.2‖ ^ 2‖ₑ ∂((volume.restrict (Ioo 0 T)).prod volume) ≤
      ENNReal.ofReal (T * (2 * E₀ / c_ρ)) := by
    rw [lintegral_prod _ hu2_meas.eNorm]
    calc ∫⁻ t, (∫⁻ x : PeriodicTorus d, ‖‖u t x‖ ^ 2‖ₑ) ∂volume.restrict (Ioo 0 T)
        ≤ ∫⁻ _t, ENNReal.ofReal (2 * E₀ / c_ρ) ∂volume.restrict (Ioo 0 T) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hG_ae] with t ht
          have h1 : ∫⁻ x : PeriodicTorus d, ‖‖u t x‖ ^ 2‖ₑ =
              ENNReal.ofReal (∫ x : PeriodicTorus d, ‖u t x‖ ^ 2) := by
            simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg ‖u t _‖)] using
              (ofReal_integral_eq_lintegral_ofReal (hG_slice t ht).1
                (Eventually.of_forall fun x ↦ sq_nonneg ‖u t x‖)).symm
          rw [h1]
          exact ENNReal.ofReal_le_ofReal (hG_slice t ht).2
      _ = ENNReal.ofReal (2 * E₀ / c_ρ) * (volume.restrict (Ioo 0 T)) univ := lintegral_const _
      _ = ENNReal.ofReal (T * (2 * E₀ / c_ρ)) := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
            ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg zero_le_two hE₀) hc.le), mul_comm]
  have hu2_prod : Integrable (fun p : ℝ × PeriodicTorus d ↦ ‖u p.1 p.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    ⟨hu2_meas, hu2_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hu2_intOn : IntegrableOn (fun p : ℝ × PeriodicTorus d ↦ ‖u p.1 p.2‖ ^ 2)
      (Ioo 0 T ×ˢ univ) volume := by
    rw [IntegrableOn, volume_restrict_Ioo_univ]; exact hu2_prod
  have hu2_le : ∫ p in Ioo 0 T ×ˢ univ, ‖u p.1 p.2‖ ^ 2 ≤ T * (2 * E₀ / c_ρ) := by
    rw [volume_restrict_Ioo_univ, integral_prod _ hu2_prod]
    calc ∫ t in Ioo 0 T, ∫ x : PeriodicTorus d, ‖u t x‖ ^ 2
        ≤ ∫ _t in Ioo 0 T, (2 * E₀ / c_ρ) := by
          refine setIntegral_mono_ae_restrict hu2_prod.integral_prod_left
            (integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne)
            (hG_ae.mono fun t ht ↦ (hG_slice t ht).2)
      _ = T * (2 * E₀ / c_ρ) := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
  exact ⟨hG_slice, hu2_intOn, hu2_le⟩

/-- Any sequence of state maps $(t, x) \mapsto \mathrm{mkState}(\varrho_k(t, x),
\mathbf{u}_k(t, x))$ with uniform energy bound and uniform lower density bound
$c_\rho \le \varrho_k$ is tight on `(volume.restrict (Ioo 0 T)).prod volume`. -/
theorem isTightMapSeq_mkState_of_lower_density {d : ℕ} {T γ E₀ c_ρ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hγ : 2 ≤ γ) (hc : 0 < c_ρ)
    (hlower : ∀ k, ∀ t ∈ Icc 0 T, ∀ x, c_ρ ≤ ρ k t x)
    (henergy_int : ∀ k, IntegrableOn (fun p : ℝ × PeriodicTorus d ↦
      energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))) (Ioo 0 T ×ˢ univ) volume)
    (henergy_le : ∀ k, ∫ p in Ioo 0 T ×ˢ univ,
      energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2)) ≤ T * E₀) :
    IsTightMapSeq ((volume.restrict (Ioo 0 T)).prod volume)
      (fun k p ↦ mkState (ρ k p.1 p.2) (u k p.1 p.2)) := by
  let μ : Measure (ℝ × PeriodicTorus d) := (volume.restrict (Ioo 0 T)).prod volume
  let Φ : StateSpace d → ℝ := fun z ↦
    energyIntegrand γ z + if stateDensity z < c_ρ then ‖stateVel z‖ ^ 2 else 0
  have hΦ_nn : ∀ z, 0 ≤ Φ z := fun z ↦ add_nonneg (energyIntegrand_nonneg (by linarith) z)
    (by split_ifs <;> positivity)
  have hΦ_sublevel : ∀ R : ℝ, ∃ K : Set (StateSpace d), IsCompact K ∧ {z | Φ z ≤ R} ⊆ K := by
    intro R
    let S : ℝ := ((γ - 1) * max R 0) ^ (1 / γ)
    let V : ℝ := Real.sqrt (max (2 * max R 0 / c_ρ) (max R 0))
    let K : Set (StateSpace d) :=
      (Icc (0 : ℝ≥0) (Real.toNNReal S)) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) V
    refine ⟨K, isCompact_Icc.prod (isCompact_closedBall _ _), fun z hz ↦ ?_⟩
    have hzR : Φ z ≤ max R 0 := le_trans hz (le_max_left R 0)
    have hE_le : energyIntegrand γ z ≤ max R 0 :=
      (le_add_of_nonneg_right (by split_ifs <;> positivity)).trans hzR
    have hs_nonneg : 0 ≤ stateDensity z := stateDensity_nonneg z
    have hP_le : pressurePotential γ (stateDensity z) ≤ max R 0 := by
      rw [energyIntegrand_def] at hE_le
      exact (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by positivity) hs_nonneg)
        (sq_nonneg _))).trans hE_le
    have hγ1 : 0 < γ - 1 := by linarith
    have hs_pow : stateDensity z ^ γ ≤ (γ - 1) * max R 0 := by
      rw [pressurePotential_of_nonneg hs_nonneg, div_le_iff₀ hγ1] at hP_le
      linarith
    have hS0 : 0 ≤ S := Real.rpow_nonneg (mul_nonneg (by linarith) (le_max_right R 0)) _
    have hs_le : stateDensity z ≤ S := by
      calc stateDensity z = (stateDensity z ^ γ) ^ (1 / γ) := by
            rw [← Real.rpow_mul hs_nonneg, mul_one_div_cancel (by linarith), Real.rpow_one]
        _ ≤ S := Real.rpow_le_rpow (Real.rpow_nonneg hs_nonneg γ) hs_pow (by positivity)
    have hv_sq : ‖stateVel z‖ ^ 2 ≤ max (2 * max R 0 / c_ρ) (max R 0) := by
      by_cases hsc : stateDensity z < c_ρ
      · have hv1 : ‖stateVel z‖ ^ 2 ≤ Φ z := by
          dsimp only [Φ]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsc h)]
          exact le_add_of_nonneg_left (energyIntegrand_nonneg (by linarith) z)
        exact (hv1.trans hzR).trans (le_max_right _ _)
      · push Not at hsc
        have hkin : (1 / 2 : ℝ) * c_ρ * ‖stateVel z‖ ^ 2 ≤ max R 0 := by
          have h1 : (1 / 2 : ℝ) * c_ρ * ‖stateVel z‖ ^ 2 ≤
              (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 := by
            gcongr
          have h2 : (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 ≤ energyIntegrand γ z := by
            rw [energyIntegrand_def]
            exact le_add_of_nonneg_right (pressurePotential_nonneg (by linarith) _)
          exact (h1.trans h2).trans hE_le
        have hdiv : ‖stateVel z‖ ^ 2 ≤ 2 * max R 0 / c_ρ := by
          rw [le_div_iff₀ hc]; linarith
        exact hdiv.trans (le_max_left _ _)
    rw [stateDensity_def] at hs_le
    rw [stateVel_def] at hv_sq
    have hz1 : z.1 ≤ Real.toNNReal S := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal S hS0]
      exact hs_le
    refine ⟨⟨bot_le, hz1⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hv_sq)
  have hae : ∀ k, ∀ᵐ p ∂μ,
      Φ (mkState (ρ k p.1 p.2) (u k p.1 p.2)) =
        energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2)) := by
    intro k
    have hmem : ∀ᵐ p ∂μ, p.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hmem] with p hp
    dsimp only [Φ]
    have hc_le : c_ρ ≤ stateDensity (mkState (ρ k p.1 p.2) (u k p.1 p.2)) := by
      have hp_le := hlower k p.1 (Ioo_subset_Icc_self hp) p.2
      rw [stateDensity_mkState_of_nonneg (hc.le.trans hp_le)]
      exact hp_le
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hc_le)), add_zero]
  have hΦ_int : ∀ k, Integrable (fun p ↦ Φ (mkState (ρ k p.1 p.2) (u k p.1 p.2))) μ := fun k ↦ by
    have h1 : Integrable (fun p ↦ energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))) μ := by
      change Integrable (fun p ↦ energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2)))
        ((volume.restrict (Ioo 0 T)).prod volume)
      rw [← volume_restrict_Ioo_univ]; exact henergy_int k
    exact h1.congr ((hae k).mono fun _ h ↦ h.symm)
  have hΦ_le : ∀ k, ∫ p, Φ (mkState (ρ k p.1 p.2) (u k p.1 p.2)) ∂μ ≤ T * E₀ := fun k ↦ by
    rw [integral_congr_ae (hae k)]
    change ∫ p, energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))
      ∂((volume.restrict (Ioo 0 T)).prod volume) ≤ T * E₀
    rw [← volume_restrict_Ioo_univ]
    exact henergy_le k
  change IsTightMapSeq μ _
  exact isTightMapSeq_of_coercive_bound hΦ_nn hΦ_sublevel hΦ_int hΦ_le

end Papers.arxiv_2412_09590


