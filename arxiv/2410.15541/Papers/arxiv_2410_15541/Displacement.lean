module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15541.Characterization

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real-Order Rigidity, Displacement Measure Comparison, and Local Rigidity Bridge

Core mathematical results for Tomohiro Tachi's *A Proper Definition of Higher Order Rigidity*
(`arXiv:2410.15541`, `v1`), Sections 2 and 5:

* **Non-integer order rigidity (Section 5, `high-order-flexibility.tex` lines 386--393)**:
  - Monotonicity of `IsPinnedRealOrderFlexible` and `IsPinnedRealOrderRigid` in `α : ℝ`
    (`isPinnedRealOrderFlexible_mono`, `isPinnedRealOrderRigid_mono`), and equivalence with
    `IsPinnedOrderFlexible`/`IsPinnedOrderRigid` at integer orders.
* **Displacement measure comparison (Section 5, `high-order-flexibility.tex` lines 388--390)**:
  - Inequality `configNorm (X t - x₀) ≤ arcLength X t` (`configNorm_sub_le_arcLength`).
  - Under finite vanishing order `HasFiniteOrderAt X m`, both displacement `‖X(t) - x₀‖` and
    arclength `s(t)` scale as `Θ(t^m)` (`HasFiniteOrderAt.configNorm_sub_isTheta_pow`,
    `HasFiniteOrderAt.configNorm_sub_isTheta_arcLength`), yielding equivalence between
    displacement and arclength order flexibility on non-flat paths
    (`isPinnedDispOrderFlexible_iff_of_nonflat`).
* **Bridge to `EuclideanGeometry.IsLocallyRigid`**:
  - Any finitely flexible pinned frame (`IsPinnedFrame x₀ P`) fails local rigidity
    (`not_isLocallyRigid_of_isPinnedFinitelyFlexible`).

## Main declarations

* `Papers.arxiv_2410_15541.isPinnedRealOrderFlexible_mono`,
  `Papers.arxiv_2410_15541.isPinnedRealOrderRigid_mono`,
  `Papers.arxiv_2410_15541.isPinnedOrderFlexible_iff_isPinnedRealOrderFlexible`,
  `Papers.arxiv_2410_15541.isPinnedOrderRigid_iff_isPinnedRealOrderRigid`
* `Papers.arxiv_2410_15541.configNorm_sub_le_arcLength`,
  `Papers.arxiv_2410_15541.HasFiniteOrderAt.configNorm_sub_isTheta_pow`,
  `Papers.arxiv_2410_15541.HasFiniteOrderAt.configNorm_sub_isTheta_arcLength`
* `Papers.arxiv_2410_15541.IsPinnedDispOrderFlexible`,
  `Papers.arxiv_2410_15541.isPinnedRealOrderFlexible_of_isPinnedDispOrderFlexible`,
  `Papers.arxiv_2410_15541.isPinnedDispOrderFlexible_iff_of_nonflat`
* `Papers.arxiv_2410_15541.not_isLocallyRigid_of_isPinnedFinitelyFlexible`

## Source correspondence

* Section 2 / `Congruence` link: `not_isLocallyRigid_of_isPinnedFinitelyFlexible`.
* Section 5 (`high-order-flexibility.tex` lines 386--393):
  - Non-integer rigidity monotonicity: `isPinnedRealOrderFlexible_mono`,
    `isPinnedRealOrderRigid_mono`, `isPinnedOrderFlexible_iff_isPinnedRealOrderFlexible`,
    `isPinnedOrderRigid_iff_isPinnedRealOrderRigid`.
  - Displacement comparison `d = ‖X(t) - X₀‖`: `configNorm_sub_le_arcLength`,
    `HasFiniteOrderAt.configNorm_sub_isTheta_pow`, `IsPinnedDispOrderFlexible`,
    `isPinnedRealOrderFlexible_of_isPinnedDispOrderFlexible`,
    `isPinnedDispOrderFlexible_iff_of_nonflat`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter MeasureTheory

namespace Papers.arxiv_2410_15541

section RealOrderAndDisplacement

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Definitional unfolding of `IsPinnedRealOrderFlexible`. -/
theorem isPinnedRealOrderFlexible_def (G : SimpleGraph V)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V) (α : ℝ) :
    IsPinnedRealOrderFlexible G x₀ P α =
      (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0]
              fun t ↦ (arcLength X t) ^ α) := rfl

/-- Unfolding characterization of `IsPinnedRealOrderFlexible`. -/
@[simp, grind =]
theorem isPinnedRealOrderFlexible_iff {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {α : ℝ} :
    IsPinnedRealOrderFlexible G x₀ P α ↔
      ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0]
              fun t ↦ (arcLength X t) ^ α := Iff.rfl

/-- Definitional unfolding of `IsPinnedRealOrderRigid`. -/
theorem isPinnedRealOrderRigid_def (G : SimpleGraph V)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V) (α : ℝ) :
    IsPinnedRealOrderRigid G x₀ P α = ¬ IsPinnedRealOrderFlexible G x₀ P α := rfl

/-- Section 5 monotonicity: for real orders `α ≤ β`, `β`-th order flexibility implies `α`-th
order flexibility. -/
theorem isPinnedRealOrderFlexible_mono {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {α β : ℝ} (hαβ : α ≤ β) (hflex : IsPinnedRealOrderFlexible G x₀ P β) :
    IsPinnedRealOrderFlexible G x₀ P α := by
  obtain ⟨X, hX, he⟩ := hflex
  refine ⟨X, hX, fun u v huv ↦ (he huv).trans_isBigO ?_⟩
  refine IsBigO.of_bound 1 ?_
  have hpos := eventually_arcLength_pos_of_isAdmissiblePinnedPath hX
  have hle1 : ∀ᶠ t in 𝓝[>] 0, arcLength X t ≤ 1 :=
    (tendsto_arcLength_nhdsGT_zero hX.1).eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hpos, hle1] with t ht_pos ht_le1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le β),
    Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le α), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hαβ

/-- Section 5 monotonicity: for real orders `α ≤ β`, `α`-th order rigidity implies `β`-th order
rigidity. -/
theorem isPinnedRealOrderRigid_mono {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {α β : ℝ} (hαβ : α ≤ β) (hrig : IsPinnedRealOrderRigid G x₀ P α) :
    IsPinnedRealOrderRigid G x₀ P β :=
  fun h ↦ hrig (isPinnedRealOrderFlexible_mono hαβ h)

/-- Natural-number order flexibility coincides with real-order flexibility at `(n : ℝ)`. -/
theorem isPinnedOrderFlexible_iff_isPinnedRealOrderFlexible {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {n : ℕ} :
    IsPinnedOrderFlexible G x₀ P n ↔ IsPinnedRealOrderFlexible G x₀ P (n : ℝ) := by
  simp only [isPinnedOrderFlexible_def, isPinnedRealOrderFlexible_def, Real.rpow_natCast]

/-- Natural-number order rigidity coincides with real-order rigidity at `(n : ℝ)`. -/
theorem isPinnedOrderRigid_iff_isPinnedRealOrderRigid {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {n : ℕ} :
    IsPinnedOrderRigid G x₀ P n ↔ IsPinnedRealOrderRigid G x₀ P (n : ℝ) := by
  simp only [isPinnedOrderRigid_def, isPinnedRealOrderRigid_def,
    isPinnedOrderFlexible_iff_isPinnedRealOrderFlexible]

private noncomputable def configToLpDisp (V : Type*) (d : ℕ) :
    (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap

private lemma norm_configToLpDisp (x : V → EuclideanSpace ℝ (Fin d)) :
    ‖configToLpDisp V d x‖ = configNorm x := rfl

private lemma continuousLinearMap_iteratedDeriv_disp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ L (f t)) x = L (iteratedDeriv k f x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv k f t) := funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiable_iteratedDeriv k
        (by exact_mod_cast ENat.natCast_lt_top k)).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv

/-- Section 5 displacement bound: for any smooth path starting at `x₀` and any `t ≥ 0`, the
displacement `d(t) = ‖X(t) - X₀‖` never exceeds the arclength `s(t)`. -/
theorem configNorm_sub_le_arcLength {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    configNorm (X t - x₀) ≤ arcLength X t := by
  let L := configToLpDisp V d
  let Y : ℝ → PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) := fun τ ↦ L (X τ)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt Y (L (deriv X τ)) τ := fun τ _ ↦ by
    have hdx : DifferentiableAt ℝ X τ := (hX.differentiable (by simp)).differentiableAt
    exact L.hasFDerivAt.comp_hasDerivAt τ hdx.hasDerivAt
  have hcont : Continuous fun τ ↦ L (deriv X τ) :=
    L.continuous.comp ((hX.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
  have hint : IntervalIntegrable (fun τ ↦ L (deriv X τ)) volume 0 t := hcont.intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hdiff_eq : L (X t - x₀) = Y t - Y 0 := by simp [Y, h0, map_sub]
  rw [← norm_configToLpDisp (X t - x₀), hdiff_eq, ← hftc, arcLength_def]
  exact (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq
    (intervalIntegral.integral_congr fun τ _ ↦ norm_configToLpDisp _)

/-- Under finite vanishing order `HasFiniteOrderAt X m`, the displacement `t ↦ ‖X(t) - X₀‖`
scales as `Θ(t^m)` as `t → 0⁺`. -/
theorem HasFiniteOrderAt.configNorm_sub_isTheta_pow {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    {m : ℕ} (hm : HasFiniteOrderAt X m) :
    (fun t ↦ configNorm (X t - x₀)) =Θ[𝓝[>] 0] fun t ↦ t ^ m := by
  let L := configToLpDisp V d
  let Y : ℝ → PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) := fun τ ↦ L (X τ)
  have hY : ContDiff ℝ ∞ Y := L.contDiff.comp hX
  have hderiv_k : ∀ k ∈ Finset.Ico 1 m, iteratedDeriv k Y 0 = 0 := fun k hk ↦ by
    rw [continuousLinearMap_iteratedDeriv_disp L hX k 0, hm.2.1 k hk, map_zero]
  have hderiv_top : iteratedDeriv m Y 0 = L (iteratedDeriv m X 0) :=
    continuousLinearMap_iteratedDeriv_disp L hX m 0
  have htay := taylor_isLittleO_univ (f := Y) (x₀ := 0) (n := m) (hY.of_le (by simp))
  have heval : ∀ t : ℝ, taylorWithinEval Y m Set.univ 0 t =
      Y 0 + ((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0) := fun t ↦ by
    rw [taylor_within_apply]
    simp_rw [sub_zero, iteratedDerivWithin_univ]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, iteratedDeriv_zero,
      one_smul]
    have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; have := hm.1; omega
    have hm_not : m ∉ Finset.Ico 1 m := by simp
    rw [hIco, Finset.sum_insert hm_not, Finset.sum_eq_zero (fun k hk ↦ by
      rw [hderiv_k k hk, smul_zero]), add_zero, hderiv_top]
  simp_rw [heval] at htay
  let c : ℝ := (Nat.factorial m : ℝ)⁻¹ * configNorm (iteratedDeriv m X 0)
  have hc : 0 < c := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (lt_of_le_of_ne (configNorm_nonneg _) (Ne.symm (mt configNorm_eq_zero_iff.mp hm.2.2)))
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (c / 2) * t ^ m ≤ configNorm (X t - x₀) ∧ configNorm (X t - x₀) ≤ (3 * c / 2) * t ^ m := by
    have heps : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖Y t - (Y 0 + ((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0))‖ ≤
          c / 2 * ‖(t - 0) ^ m‖ :=
      (htay.bound (half_pos hc)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [heps, self_mem_nhdsWithin] with t ht ht_pos
    have htn : 0 ≤ t ^ m := pow_nonneg ht_pos.le _
    rw [sub_zero, Real.norm_of_nonneg htn] at ht
    have hlead : ‖((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0)‖ = c * t ^ m := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) htn),
        norm_configToLpDisp]
      simp [c, mul_assoc, mul_comm]
    have hdisp : ‖Y t - Y 0‖ = configNorm (X t - x₀) := by
      have hsub : Y t - Y 0 = L (X t - x₀) := by simp [Y, h0, map_sub]
      rw [hsub, norm_configToLpDisp]
    have hsub : Y t - (Y 0 + ((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0)) =
        (Y t - Y 0) - ((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0) := by abel
    rw [hsub] at ht
    have h1 : c * t ^ m - configNorm (X t - x₀) ≤ (c / 2) * t ^ m := by
      calc c * t ^ m - configNorm (X t - x₀)
          = ‖((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0)‖ - ‖Y t - Y 0‖ := by
              rw [hlead, hdisp]
        _ ≤ ‖(Y t - Y 0) - ((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0)‖ := by
              simpa [norm_sub_rev] using norm_sub_norm_le _ (Y t - Y 0)
        _ ≤ (c / 2) * t ^ m := ht
    have h2 : configNorm (X t - x₀) - c * t ^ m ≤ (c / 2) * t ^ m := by
      calc configNorm (X t - x₀) - c * t ^ m
          = ‖Y t - Y 0‖ - ‖((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0)‖ := by
              rw [hlead, hdisp]
        _ ≤ ‖(Y t - Y 0) - ((Nat.factorial m : ℝ)⁻¹ * t ^ m) • L (iteratedDeriv m X 0)‖ :=
              norm_sub_norm_le _ _
        _ ≤ (c / 2) * t ^ m := ht
    exact ⟨by linarith, by linarith⟩
  refine ⟨IsBigO.of_bound (3 * c / 2) ?_, IsBigO.of_bound (2 / c) ?_⟩
  · filter_upwards [hbound, self_mem_nhdsWithin] with t ht ht_pos
    rw [Real.norm_of_nonneg (configNorm_nonneg _), Real.norm_of_nonneg (pow_nonneg ht_pos.le m)]
    exact ht.2
  · filter_upwards [hbound, self_mem_nhdsWithin] with t ht ht_pos
    rw [Real.norm_of_nonneg (pow_nonneg ht_pos.le m), Real.norm_of_nonneg (configNorm_nonneg _)]
    have hmul : (2 / c) * (c / 2) = 1 := by field_simp [hc.ne']
    calc t ^ m = (2 / c) * ((c / 2) * t ^ m) := by rw [← mul_assoc, hmul, one_mul]
      _ ≤ (2 / c) * configNorm (X t - x₀) := mul_le_mul_of_nonneg_left ht.1 (by positivity)

/-- Under finite vanishing order `HasFiniteOrderAt X m`, displacement `‖X(t) - X₀‖` and
arclength `s(t)` are asymptotically equivalent (`Θ`) as `t → 0⁺`. -/
theorem HasFiniteOrderAt.configNorm_sub_isTheta_arcLength {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    {m : ℕ} (hm : HasFiniteOrderAt X m) :
    (fun t ↦ configNorm (X t - x₀)) =Θ[𝓝[>] 0] arcLength X :=
  (hm.configNorm_sub_isTheta_pow hX h0).trans (hm.arcLength_isTheta_pow hX).symm

/-- Section 5 variant: `α`-th order flexibility measured against Euclidean displacement
`d(t) = ‖X(t) - X₀‖` instead of arclength `s(t)`. -/
def IsPinnedDispOrderFlexible (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (α : ℝ) : Prop :=
  ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
    IsAdmissiblePinnedPath x₀ P X ∧
      ∀ ⦃u v : V⦄, G.Adj u v →
        (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (configNorm (X t - x₀)) ^ α

/-- Definitional unfolding of `IsPinnedDispOrderFlexible`. -/
theorem isPinnedDispOrderFlexible_def (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (α : ℝ) :
    IsPinnedDispOrderFlexible G x₀ P α =
      (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0]
              fun t ↦ (configNorm (X t - x₀)) ^ α) := rfl

/-- Unfolding characterization of `IsPinnedDispOrderFlexible`. -/
@[simp, grind =]
theorem isPinnedDispOrderFlexible_iff {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {α : ℝ} :
    IsPinnedDispOrderFlexible G x₀ P α ↔
      ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0]
              fun t ↦ (configNorm (X t - x₀)) ^ α := Iff.rfl

/-- For any nonnegative real order `α ≥ 0`, displacement `α`-th order flexibility implies
arclength `α`-th order flexibility because `d(t) ≤ s(t)`. -/
theorem isPinnedRealOrderFlexible_of_isPinnedDispOrderFlexible {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {α : ℝ} (hα : 0 ≤ α)
    (hdisp : IsPinnedDispOrderFlexible G x₀ P α) :
    IsPinnedRealOrderFlexible G x₀ P α := by
  obtain ⟨X, hX, he⟩ := hdisp
  refine ⟨X, hX, fun u v huv ↦ (he huv).trans_isBigO ?_⟩
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_pos
  have hd0 : 0 ≤ configNorm (X t - x₀) := configNorm_nonneg _
  have hs0 : 0 ≤ arcLength X t := arcLength_nonneg hX.1 ht_pos.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hd0 α),
    Real.norm_of_nonneg (Real.rpow_nonneg hs0 α), one_mul]
  exact Real.rpow_le_rpow hd0 (configNorm_sub_le_arcLength hX.1 hX.2.1 ht_pos.le) hα

private lemma isBigO_rpow_of_isTheta {f g : ℝ → ℝ} {α : ℝ}
    (hθ : f =Θ[𝓝[>] 0] g) (hf : ∀ᶠ t in 𝓝[>] 0, 0 < f t) (hg : ∀ᶠ t in 𝓝[>] 0, 0 < g t) :
    (fun t ↦ (f t) ^ α) =O[𝓝[>] 0] fun t ↦ (g t) ^ α := by
  by_cases hα : 0 ≤ α
  · obtain ⟨c, hc⟩ := hθ.1.bound
    have hc' : 0 < |c| + 1 := by positivity
    refine IsBigO.of_bound ((|c| + 1) ^ α) ?_
    filter_upwards [hc, hf, hg] with t ht hft hgt
    rw [Real.norm_of_nonneg hft.le, Real.norm_of_nonneg hgt.le] at ht
    have hle : f t ≤ (|c| + 1) * g t := ht.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (by linarith)) hgt.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hft.le α),
      Real.norm_of_nonneg (Real.rpow_nonneg hgt.le α),
      ← Real.mul_rpow hc'.le hgt.le]
    exact Real.rpow_le_rpow hft.le hle hα
  · push Not at hα
    obtain ⟨c, hc⟩ := hθ.2.bound
    have hc' : 0 < |c| + 1 := by positivity
    refine IsBigO.of_bound ((|c| + 1)⁻¹ ^ α) ?_
    filter_upwards [hc, hf, hg] with t ht hft hgt
    rw [Real.norm_of_nonneg hgt.le, Real.norm_of_nonneg hft.le] at ht
    have hle_g : g t ≤ (|c| + 1) * f t := ht.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (by linarith)) hft.le)
    have hle : (|c| + 1)⁻¹ * g t ≤ f t := by
      have := mul_le_mul_of_nonneg_left hle_g (inv_nonneg.mpr hc'.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc'.ne', one_mul] at this
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hft.le α),
      Real.norm_of_nonneg (Real.rpow_nonneg hgt.le α),
      ← Real.mul_rpow (inv_nonneg.mpr hc'.le) hgt.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hc') hgt) hle hα.le

/-- On non-flat admissible pinned paths, arclength `α`-th order flexibility and displacement
`α`-th order flexibility are equivalent for every real order `α : ℝ`. -/
theorem isPinnedDispOrderFlexible_iff_of_nonflat {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {α : ℝ} :
    (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
      IsNonflatAdmissiblePinnedPath x₀ P X ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ α) ↔
      (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsNonflatAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0]
              fun t ↦ (configNorm (X t - x₀)) ^ α) := by
  have hdisp_pos : ∀ {X : ℝ → V → EuclideanSpace ℝ (Fin d)} {m : ℕ},
      ContDiff ℝ ∞ X → X 0 = x₀ → HasFiniteOrderAt X m →
      ∀ᶠ t in 𝓝[>] 0, 0 < configNorm (X t - x₀) := by
    intro X m hX h0 hm
    have hθ := hm.configNorm_sub_isTheta_pow hX h0
    obtain ⟨c, hc⟩ := hθ.2.bound
    have hc' : 0 < |c| + 1 := by positivity
    filter_upwards [hc, self_mem_nhdsWithin] with t ht ht_pos
    rw [Real.norm_of_nonneg (pow_nonneg ht_pos.le m),
      Real.norm_of_nonneg (configNorm_nonneg _)] at ht
    have hlt : 0 < t ^ m := pow_pos ht_pos m
    by_contra hle
    have h0' : configNorm (X t - x₀) = 0 := le_antisymm (not_lt.mp hle) (configNorm_nonneg _)
    rw [h0', mul_zero] at ht
    linarith
  constructor
  · rintro ⟨X, ⟨hX, m, hm⟩, he⟩
    refine ⟨X, ⟨hX, m, hm⟩, fun u v huv ↦ (he huv).trans_isBigO ?_⟩
    exact isBigO_rpow_of_isTheta (hm.configNorm_sub_isTheta_arcLength hX.1 hX.2.1).symm
      (eventually_arcLength_pos_of_isAdmissiblePinnedPath hX) (hdisp_pos hX.1 hX.2.1 hm)
  · rintro ⟨X, ⟨hX, m, hm⟩, he⟩
    refine ⟨X, ⟨hX, m, hm⟩, fun u v huv ↦ (he huv).trans_isBigO ?_⟩
    exact isBigO_rpow_of_isTheta (hm.configNorm_sub_isTheta_arcLength hX.1 hX.2.1)
      (hdisp_pos hX.1 hX.2.1 hm) (eventually_arcLength_pos_of_isAdmissiblePinnedPath hX)

/-- Bridge to `PaperLib`: any pinned framework `(G, x₀, P)` that is finitely flexible in the
sense of Definition 1 is not locally rigid in `EuclideanGeometry.IsLocallyRigid`. -/
theorem not_isLocallyRigid_of_isPinnedFinitelyFlexible {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} (hP : IsPinnedFrame x₀ P)
    (hflex : IsPinnedFinitelyFlexible G x₀ P) :
    ¬ EuclideanGeometry.IsLocallyRigid G x₀ := by
  intro hloc
  obtain ⟨X, hX, hD⟩ := hflex
  rw [EuclideanGeometry.isLocallyRigid_iff] at hloc
  have hlim : Tendsto X (𝓝[>] 0) (𝓝 x₀) := by
    have := hX.1.continuous.tendsto 0
    rw [hX.2.1] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hcong : ∀ᶠ t in 𝓝[>] 0, EuclideanGeometry.AreFrameworkCongruent x₀ (X t) := by
    filter_upwards [hlim.eventually hloc, hD] with t himp hbar
    refine himp ?_
    rw [EuclideanGeometry.areFrameworkEquivalent_iff_norm_sub_sq_eq]
    intro u v huv
    have h0 := hbar huv
    simp only [edgeSqElongation_def] at h0
    linarith
  obtain ⟨t, hct, hne⟩ := (hcong.and hX.2.2.2).exists
  obtain ⟨Φ, hΦ⟩ := (EuclideanGeometry.areFrameworkCongruent_iff_exists_affineIsometryEquiv).mp hct
  have hΦ_id : ∀ y : EuclideanSpace ℝ (Fin d), Φ y = y := by
    rcases Set.eq_empty_or_nonempty P with rfl | ⟨u₀, hu₀⟩
    · simp [isPinnedFrame_iff] at hP
    · have hdir : (affineSpan ℝ (x₀ '' P)).direction = ⊤ := by
        rw [isPinnedFrame_iff.mp hP, AffineSubspace.direction_top]
      have hspan : Submodule.span ℝ (Set.range fun u : P ↦ x₀ u.1 - x₀ u₀) = ⊤ := by
        have hsub := EuclideanGeometry.direction_affineSpan_range_eq_span_sub
          (fun u : P ↦ x₀ u.1) ⟨u₀, hu₀⟩
        have hrange : Set.range (fun u : P ↦ x₀ u.1) = x₀ '' P :=
          (Set.image_eq_range x₀ P).symm
        rw [hrange, hdir] at hsub
        exact hsub.symm
      have hlin : ∀ y : EuclideanSpace ℝ (Fin d), Φ.linearIsometryEquiv y = y := by
        intro y
        have hy : y ∈ Submodule.span ℝ (Set.range fun u : P ↦ x₀ u.1 - x₀ u₀) :=
          hspan ▸ Submodule.mem_top
        refine Submodule.span_induction (fun _ ⟨u, hu⟩ ↦ ?_) (map_zero _)
          (fun a b _ _ iha ihb ↦ by rw [map_add, iha, ihb])
          (fun r a _ ih ↦ by rw [map_smul, ih]) hy
        rw [← hu]
        have h1 : Φ (x₀ u.1) = x₀ u.1 := by rw [hΦ u.1, hX.2.2.1 u.1 u.2 t]
        have h2 : Φ (x₀ u₀) = x₀ u₀ := by rw [hΦ u₀, hX.2.2.1 u₀ hu₀ t]
        have hmap : Φ (x₀ u.1) -ᵥ Φ (x₀ u₀) = Φ.linearIsometryEquiv (x₀ u.1 -ᵥ x₀ u₀) :=
          (Φ.map_vsub _ _).symm
        simpa [vsub_eq_sub, h1, h2] using hmap.symm
      intro y
      have h2 : Φ (x₀ u₀) = x₀ u₀ := by rw [hΦ u₀, hX.2.2.1 u₀ hu₀ t]
      have hmap : Φ y -ᵥ Φ (x₀ u₀) = Φ.linearIsometryEquiv (y -ᵥ x₀ u₀) :=
        (Φ.map_vsub y (x₀ u₀)).symm
      rw [h2, hlin (y -ᵥ x₀ u₀), vsub_eq_sub, vsub_eq_sub, sub_left_inj] at hmap
      exact hmap
  have hx : X t = x₀ := by
    funext u
    rw [← hΦ u, hΦ_id]
  exact hne hx

end RealOrderAndDisplacement

end Papers.arxiv_2410_15541
