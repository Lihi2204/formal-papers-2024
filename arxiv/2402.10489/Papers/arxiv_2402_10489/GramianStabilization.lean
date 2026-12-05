module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2402_10489.ComplexLyapunov
public import Papers.arxiv_2402_10489.ControllabilityEquivalence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Infinite-Horizon Complex Controllability Gramian and Repaired Gramian Feedback

This module formalizes the classical infinite-horizon Gramian, continuous Lyapunov equation, and
Gramian-based feedback stabilization discussed in Section 2 of Ionut Munteanu, *A simple
pole-shifting gain matrix $K$ which avoids solving Lyapunov equations* (`arXiv:2402.10489`):

1. **Infinite-horizon complex Gramian and Lyapunov equation**: `infiniteGramianC`, improper Bochner
   integrability under `IsHurwitzComplex`, convergence of `continuousGramianC`, the continuous
   Lyapunov equation $A W + W A^\ast = -B B^\ast$, positive semidefiniteness, and positive
   definiteness equivalence with `Matrix.IsControllable`.
2. **Shift invariance of controllability**: invariance of `Matrix.IsControllable` and
   `Matrix.controllabilityRank` under shifting $A \mapsto c I - A$ (for all $c \in \mathbb{C}$),
   and shifted finite-time controllability `isControllableInTime_neg_smul_sub_iff`.
3. **Repaired Gramian feedback stabilization**: `gramianFeedbackGain` with the repaired sign
   $-\frac{1}{2} \overline{B}^\top W^{-1}$, proving `gramianFeedbackGain_stabilizes` and
   `isExponentiallyStabilizable_of_isControllableInTime`.

## Main declarations

- `Papers.arxiv_2402_10489.infiniteGramianC`,
  `Papers.arxiv_2402_10489.infiniteGramianC_def`,
  `Papers.arxiv_2402_10489.IsHurwitzComplex.tendsto_continuousGramianC`,
  `Papers.arxiv_2402_10489.IsHurwitzComplex.mul_infiniteGramianC_add_mul_conjTranspose`,
  `Papers.arxiv_2402_10489.posSemidef_infiniteGramianC`,
  `Papers.arxiv_2402_10489.IsHurwitzComplex.posDef_infiniteGramianC_iff`.
- `Papers.arxiv_2402_10489.isControllable_smul_one_sub_iff`,
  `Papers.arxiv_2402_10489.controllabilityRank_smul_one_sub_eq_card_iff`,
  `Papers.arxiv_2402_10489.isControllableInTime_neg_smul_sub_iff`.
- `Papers.arxiv_2402_10489.gramianFeedbackGain`,
  `Papers.arxiv_2402_10489.gramianFeedbackGain_def`,
  `Papers.arxiv_2402_10489.gramianFeedbackGain_stabilizes`,
  `Papers.arxiv_2402_10489.isExponentiallyStabilizable_of_isControllableInTime`.

## Source correspondence

Corresponds to `main.tex`, Section 2: controllability implies
asymptotic exponential stabilizability (line 172), shifted-pair full Kalman rank (line 174), and
infinite-horizon Gramian, Lyapunov equation, and feedback law (lines 174–178).

## Formalization Notes

Line 177 states the Gramian feedback law as $u = +\frac{1}{2}\overline{B}^\top W^{-1} x$, which has
the opposite sign needed to cancel $+B\overline{B}^\top$ in the Lyapunov identity;
`gramianFeedbackGain` uses the repaired gain $-\frac{1}{2}\overline{B}^\top W^{-1}$
(see `Papers/arxiv_2402_10489/Errata.lean` and `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_10489

section PrivateHelpers

private noncomputable def conjTransposeCLM {n : Type*} [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := fun M N ↦ Matrix.conjTranspose_add M N
      map_smul' := fun r M ↦ by ext i j; simp [Matrix.conjTranspose_apply] }
  L.toContinuousLinearMap

private noncomputable def quadFormCLMC {n : Type*} [Fintype n] (v : n → ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  let L : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec,
          dotProduct_smul]
        rfl }
  L.toContinuousLinearMap

private noncomputable def lyapunovSylvesterCLMC {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun X ↦ A * X + X * Aᴴ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r X ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
          Matrix.smul_mul, smul_add]
        rfl }
  L.toContinuousLinearMap

private lemma hasDerivAt_exp_smul_mul_exp_smul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) * Q * NormedSpace.exp ((s : ℂ) • Aᴴ))
      (A * (NormedSpace.exp ((t : ℂ) • A) * Q * NormedSpace.exp ((t : ℂ) • Aᴴ)) +
        (NormedSpace.exp ((t : ℂ) • A) * Q * NormedSpace.exp ((t : ℂ) • Aᴴ)) * Aᴴ) t := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) :=
    { __ := (inferInstance : Algebra ℚ (Matrix n n ℂ))
      norm_smul_le q M := by
        rw [← Rat.cast_smul_eq_qsmul ℝ q M, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul]
        simp [← Real.norm_eq_abs, Rat.norm_cast_real] }
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Aᴴ))
      (NormedSpace.exp (t • Aᴴ) * Aᴴ) t :=
    hasDerivAt_exp_smul_const Aᴴ t
  have h1' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A))
      (A * NormedSpace.exp ((t : ℂ) • A)) t := by
    simpa [Complex.coe_smul] using h1
  have h2' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • Aᴴ))
      (NormedSpace.exp ((t : ℂ) • Aᴴ) * Aᴴ) t := by
    simpa [Complex.coe_smul] using h2
  have hmul := (h1'.mul_const Q).mul h2'
  refine hmul.congr_deriv ?_
  simp only [Matrix.mul_assoc]

end PrivateHelpers

section InfiniteGramian

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Integrability on `[0, ∞)` of `t ↦ exp ((t : ℂ) • M) * Q * exp ((t : ℂ) • Mᴴ)` for complex
Hurwitz matrices `M`. -/
lemma IsHurwitzComplex.integrableOn_exp_smul_mul_exp_smul_conjTranspose {M : Matrix n n ℂ}
    (hM : IsHurwitzComplex M) (Q : Matrix n n ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M) * Q * NormedSpace.exp ((t : ℂ) • Mᴴ))
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hM.exists_l2_opNorm_exp_smul_le
  have hcont := continuous_exp_smul_mul_exp_smul_conjTranspose M Q
  let C : ℝ := K ^ 2 * ‖Q‖
  have hdom_ioi : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(2 * α) * t)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul C
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(2 * α) * t)) (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hdom_ioi
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  have hL : ‖NormedSpace.exp ((t : ℂ) • M)‖ ≤ K * Real.exp (-α * t) := hdecay t ht0
  have hR : ‖NormedSpace.exp ((t : ℂ) • Mᴴ)‖ ≤ K * Real.exp (-α * t) := by
    have hconj : ((t : ℂ) • Mᴴ) = ((t : ℂ) • M)ᴴ := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    rw [hconj, Matrix.exp_conjTranspose]
    exact (Matrix.l2_opNorm_conjTranspose (NormedSpace.exp ((t : ℂ) • M))).le.trans hL
  have hexp : Real.exp (-α * t) * Real.exp (-α * t) = Real.exp (-(2 * α) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp ((t : ℂ) • M) * Q * NormedSpace.exp ((t : ℂ) • Mᴴ)‖
      ≤ ‖NormedSpace.exp ((t : ℂ) • M) * Q‖ * ‖NormedSpace.exp ((t : ℂ) • Mᴴ)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖NormedSpace.exp ((t : ℂ) • M)‖ * ‖Q‖) * ‖NormedSpace.exp ((t : ℂ) • Mᴴ)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((K * Real.exp (-α * t)) * ‖Q‖) * (K * Real.exp (-α * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
          (by positivity)
    _ = C * Real.exp (-(2 * α) * t) := by dsimp [C]; rw [← hexp]; ring

section InfiniteGramianDef

variable [Fintype m]

/-- Infinite-horizon complex continuous controllability Gramian
`∫ t in Set.Ici 0, exp ((t : ℂ) • A) * (B * Bᴴ) * exp ((t : ℂ) • Aᴴ)`. -/
noncomputable def infiniteGramianC (A : Matrix n n ℂ) (B : Matrix n m ℂ) : Matrix n n ℂ :=
  ∫ t in Set.Ici (0 : ℝ),
    NormedSpace.exp ((t : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((t : ℂ) • Aᴴ)

/-- Defining improper Bochner integral formula for `infiniteGramianC`. -/
theorem infiniteGramianC_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    infiniteGramianC A B =
      ∫ t in Set.Ici (0 : ℝ),
        NormedSpace.exp ((t : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((t : ℂ) • Aᴴ) := by rfl

end InfiniteGramianDef

section InfiniteGramianProperties

variable [Fintype m]

/-- Under `IsHurwitzComplex A`, `continuousGramianC A B t` converges to `infiniteGramianC A B` as
`t → +∞`. -/
theorem IsHurwitzComplex.tendsto_continuousGramianC {A : Matrix n n ℂ} (hA : IsHurwitzComplex A)
    (B : Matrix n m ℂ) :
    Tendsto (continuousGramianC A B) atTop (𝓝 (infiniteGramianC A B)) := by
  have hint_ici := hA.integrableOn_exp_smul_mul_exp_smul_conjTranspose (B * Bᴴ)
  have hint_ioi := (integrableOn_Ici_iff_integrableOn_Ioi).mp hint_ici
  have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ioi tendsto_id
  have h_eq : (fun t : ℝ ↦
      ∫ v in (0 : ℝ)..t,
        NormedSpace.exp ((v : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((v : ℂ) • Aᴴ)) =
      continuousGramianC A B := by
    funext t
    rw [continuousGramianC_def]
  have h_inf : (∫ v in Set.Ioi (0 : ℝ),
      NormedSpace.exp ((v : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((v : ℂ) • Aᴴ)) =
      infiniteGramianC A B := by
    rw [infiniteGramianC_def, integral_Ici_eq_integral_Ioi]
  rw [← h_eq, ← h_inf]
  simpa only [Function.comp_def, id_eq] using hlim

/-- Complex continuous Lyapunov equation: if `A` is complex Hurwitz stable, then
`A * infiniteGramianC A B + infiniteGramianC A B * Aᴴ = -(B * Bᴴ)`. -/
theorem IsHurwitzComplex.mul_infiniteGramianC_add_mul_conjTranspose {A : Matrix n n ℂ}
    (hA : IsHurwitzComplex A) (B : Matrix n m ℂ) :
    A * infiniteGramianC A B + infiniteGramianC A B * Aᴴ = -(B * Bᴴ) := by
  have hfinite : ∀ t : ℝ,
      A * continuousGramianC A B t + continuousGramianC A B t * Aᴴ =
        NormedSpace.exp ((t : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((t : ℂ) • Aᴴ) - B * Bᴴ := by
    intro t
    have hint := (continuous_exp_smul_mul_exp_smul_conjTranspose A (B * Bᴴ)).intervalIntegrable
      (μ := volume) 0 t
    have hcomm := (lyapunovSylvesterCLMC A).intervalIntegral_comp_comm hint
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt
          (fun r : ℝ ↦
            NormedSpace.exp ((r : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((r : ℂ) • Aᴴ))
          (lyapunovSylvesterCLMC A
            (NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ))) s :=
      fun s _ ↦ hasDerivAt_exp_smul_mul_exp_smul_conjTranspose A (B * Bᴴ) s
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ lyapunovSylvesterCLMC A
          (NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ)))
        volume 0 t :=
      ((lyapunovSylvesterCLMC A).continuous.comp
        (continuous_exp_smul_mul_exp_smul_conjTranspose A (B * Bᴴ))).intervalIntegrable
        (μ := volume) 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2
    have hlhs : A * continuousGramianC A B t + continuousGramianC A B t * Aᴴ =
        lyapunovSylvesterCLMC A (continuousGramianC A B t) := rfl
    rw [hlhs, continuousGramianC_def, ← hcomm, hftc]
    simp
  have hsylv_cont : Continuous fun X : Matrix n n ℂ ↦ A * X + X * Aᴴ :=
    (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const)
  have hlhs : Tendsto (fun t : ℝ ↦ A * continuousGramianC A B t + continuousGramianC A B t * Aᴴ)
      atTop (𝓝 (A * infiniteGramianC A B + infiniteGramianC A B * Aᴴ)) :=
    hsylv_cont.continuousAt.tendsto.comp (hA.tendsto_continuousGramianC B)
  have hrhs : Tendsto (fun t : ℝ ↦
      NormedSpace.exp ((t : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((t : ℂ) • Aᴴ) - B * Bᴴ)
      atTop (𝓝 (-(B * Bᴴ))) := by
    have h1 := hA.tendsto_exp_smul_atTop_zero
    have h2 := ((isHurwitzComplex_conjTranspose_iff A).mpr hA).tendsto_exp_smul_atTop_zero
    have hprod : Tendsto
        (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((t : ℂ) • Aᴴ))
        atTop (𝓝 (0 * (B * Bᴴ) * 0)) :=
      (h1.mul tendsto_const_nhds).mul h2
    simpa [Matrix.zero_mul, Matrix.mul_zero, zero_sub] using hprod.sub tendsto_const_nhds
  rw [show (fun t : ℝ ↦ A * continuousGramianC A B t + continuousGramianC A B t * Aᴴ) =
      fun t : ℝ ↦
        NormedSpace.exp ((t : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((t : ℂ) • Aᴴ) - B * Bᴴ from
    funext hfinite] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- `infiniteGramianC A B` is positive semidefinite. -/
theorem posSemidef_infiniteGramianC (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    (infiniteGramianC A B).PosSemidef := by
  let f : ℝ → Matrix n n ℂ :=
    fun t ↦ NormedSpace.exp ((t : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((t : ℂ) • Aᴴ)
  by_cases hf : IntegrableOn f (Set.Ici 0)
  · have hherm : (infiniteGramianC A B).IsHermitian := by
      change (infiniteGramianC A B)ᴴ = infiniteGramianC A B
      rw [infiniteGramianC_def]
      have h := (conjTransposeCLM (n := n)).integral_comp_comm hf
      change conjTransposeCLM (∫ v in Set.Ici (0 : ℝ), f v) = _
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ici fun v _ ↦ ?_
      change (NormedSpace.exp ((v : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((v : ℂ) • Aᴴ))ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
        ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, Complex.star_def,
        Complex.conj_ofReal]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    have him : (star v ⬝ᵥ (infiniteGramianC A B *ᵥ v)).im = 0 :=
      hherm.im_star_dotProduct_mulVec_self v
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    have hq := (quadFormCLMC v).integral_comp_comm hf
    have hre := Complex.reCLM.integral_comp_comm ((quadFormCLMC v).integrable_comp hf)
    have hval : (star v ⬝ᵥ (infiniteGramianC A B *ᵥ v)).re =
        Complex.reCLM (quadFormCLMC v (∫ x in Set.Ici (0 : ℝ), f x)) := rfl
    rw [hval, ← hq, ← hre]
    refine setIntegral_nonneg measurableSet_Ici fun s _ ↦ ?_
    change 0 ≤ (star v ⬝ᵥ ((NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) *
      NormedSpace.exp ((s : ℂ) • Aᴴ)) *ᵥ v)).re
    rw [quadForm_exp_mul_conjTranspose, ← euclideanNormSq_eq_re_dotProduct]
    exact euclideanNormSq_nonneg _
  · have hzero : infiniteGramianC A B = 0 := integral_undef hf
    rw [hzero]
    exact Matrix.PosSemidef.zero

/-- Under `IsHurwitzComplex A`, `(infiniteGramianC A B).PosDef` if and only if
`A.IsControllable B`. -/
theorem IsHurwitzComplex.posDef_infiniteGramianC_iff {A : Matrix n n ℂ} (hA : IsHurwitzComplex A)
    (B : Matrix n m ℂ) :
    (infiniteGramianC A B).PosDef ↔ A.IsControllable B := by
  have hint := hA.integrableOn_exp_smul_mul_exp_smul_conjTranspose (B * Bᴴ)
  have hsub_psd : ∀ t : ℝ, (infiniteGramianC A B - continuousGramianC A B t).PosSemidef := by
    intro t
    have hhherm : (infiniteGramianC A B - continuousGramianC A B t).IsHermitian :=
      (posSemidef_infiniteGramianC A B).isHermitian.sub (isHermitian_continuousGramianC A B t)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hhherm fun v ↦ ?_
    have him : (star v ⬝ᵥ ((infiniteGramianC A B - continuousGramianC A B t) *ᵥ v)).im = 0 :=
      hhherm.im_star_dotProduct_mulVec_self v
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
    have hqcont : Continuous fun M : Matrix n n ℂ ↦ (star v ⬝ᵥ (M *ᵥ v)).re :=
      Complex.continuous_re.comp (quadFormCLMC v).continuous
    have hlim : Tendsto (fun s : ℝ ↦ (star v ⬝ᵥ (continuousGramianC A B s *ᵥ v)).re)
        atTop (𝓝 ((star v ⬝ᵥ (infiniteGramianC A B *ᵥ v)).re)) :=
      hqcont.continuousAt.tendsto.comp (hA.tendsto_continuousGramianC B)
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with s hts
    rw [re_dotProduct_continuousGramianC_mulVec, re_dotProduct_continuousGramianC_mulVec]
    have hdiff :
        (∫ r in (0 : ℝ)..s, euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v))) -
          (∫ r in (0 : ℝ)..t, euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v))) =
          ∫ r in t..s, euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v)) := by
      have hcont : Continuous fun r : ℝ ↦
          euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v)) := by
        have hfun : (fun r : ℝ ↦
            euclideanNormSq (Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v))) =
            fun r : ℝ ↦ ∑ i : m, ‖(Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v)) i‖ ^ 2 := by
          ext r
          exact euclideanNormSq_def _
        rw [hfun]
        have hcomp := (continuous_exp_smulC Aᴴ).prodMk (continuous_const (y := v))
        have hmv : Continuous fun r : ℝ ↦ Bᴴ *ᵥ (NormedSpace.exp ((r : ℂ) • Aᴴ) *ᵥ v) :=
          ((Matrix.mulVecLin Bᴴ).restrictScalars ℝ).toContinuousLinearMap.continuous.comp
            (continuous_mulVec_uncurryC.comp hcomp)
        fun_prop
      exact intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable 0 s)
        (hcont.intervalIntegrable 0 t)
    rw [← sub_nonneg, hdiff]
    exact intervalIntegral.integral_nonneg hts fun _ _ ↦ euclideanNormSq_nonneg _
  constructor
  · intro hpd
    rw [isControllable_iff_isObservable_conjTranspose_complex,
      Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have hq : (star v ⬝ᵥ (infiniteGramianC A B *ᵥ v)).re = 0 := by
      have hq0 := (quadFormCLMC v).integral_comp_comm hint
      have hre := Complex.reCLM.integral_comp_comm ((quadFormCLMC v).integrable_comp hint)
      have hval : (star v ⬝ᵥ (infiniteGramianC A B *ᵥ v)).re =
          Complex.reCLM (quadFormCLMC v (∫ s in Set.Ici (0 : ℝ),
            NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ))) := by
        rw [infiniteGramianC_def]
        rfl
      rw [hval, ← hq0, ← hre]
      have hfun : (fun s : ℝ ↦ Complex.reCLM (quadFormCLMC v
          (NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) * NormedSpace.exp ((s : ℂ) • Aᴴ)))) =
          fun _ ↦ 0 := by
        funext s
        change (star v ⬝ᵥ ((NormedSpace.exp ((s : ℂ) • A) * (B * Bᴴ) *
          NormedSpace.exp ((s : ℂ) • Aᴴ)) *ᵥ v)).re = 0
        rw [quadForm_exp_mul_conjTranspose, ← euclideanNormSq_eq_re_dotProduct,
          exp_mulVec_eq_zero_of_unobservableC hv s, euclideanNormSq_zero]
      rw [setIntegral_congr_fun measurableSet_Ici fun s _ ↦ congrFun hfun s]
      simp
    have hq0 : star v ⬝ᵥ (infiniteGramianC A B *ᵥ v) = 0 := by
      have him : (star v ⬝ᵥ (infiniteGramianC A B *ᵥ v)).im = 0 :=
        hpd.isHermitian.im_star_dotProduct_mulVec_self v
      exact Complex.ext hq him
    exact hpd.mulVec_injective
      (((hpd.posSemidef.dotProduct_mulVec_zero_iff (x := v)).mp hq0).trans
        (Matrix.mulVec_zero _).symm)
  · intro hctrl
    have hpd1 : (continuousGramianC A B 1).PosDef :=
      (posDef_continuousGramianC_iff A B zero_lt_one).mpr hctrl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (posSemidef_infiniteGramianC A B).isHermitian
      fun v hv ↦ ?_
    have him : (star v ⬝ᵥ (infiniteGramianC A B *ᵥ v)).im = 0 :=
      (posSemidef_infiniteGramianC A B).isHermitian.im_star_dotProduct_mulVec_self v
    have h1 : 0 < (star v ⬝ᵥ (continuousGramianC A B 1 *ᵥ v)).re := hpd1.re_dotProduct_pos hv
    have hsub : 0 ≤ (star v ⬝ᵥ ((infiniteGramianC A B - continuousGramianC A B 1) *ᵥ v)).re :=
      (hsub_psd 1).re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hsub
    exact Complex.pos_iff.mpr ⟨lt_of_lt_of_le h1 hsub, him.symm⟩

/-- Controllability is invariant under shifting `A` to `c • 1 - A` over `ℂ`. -/
theorem isControllable_smul_one_sub_iff (c : ℂ) (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    (c • (1 : Matrix n n ℂ) - A).IsControllable B ↔ A.IsControllable B := by
  rw [Matrix.isControllable_iff_pbh, Matrix.isControllable_iff_pbh]
  constructor <;> intro h lam v hv heig
  · refine h (c - lam) v hv ?_
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_smul]
  · refine h (c - lam) v hv ?_
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] at heig
    ext i
    have hi := congrFun heig i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi

/-- Full Kalman rank invariance under shifting `A` to `c • 1 - A` over `ℂ`. -/
theorem controllabilityRank_smul_one_sub_eq_card_iff (c : ℂ) (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) :
    (c • (1 : Matrix n n ℂ) - A).controllabilityRank B = Fintype.card n ↔
      A.controllabilityRank B = Fintype.card n := by
  rw [Matrix.controllabilityRank_eq_card_iff_isControllable,
    Matrix.controllabilityRank_eq_card_iff_isControllable, isControllable_smul_one_sub_iff]

/-- Shifted-pair full Kalman rank for `(-ρ • 1 - A, B)` for every `ρ : ℂ`. -/
theorem controllabilityRank_neg_smul_one_sub_eq_card_iff (ρ : ℂ) (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) :
    (-ρ • (1 : Matrix n n ℂ) - A).controllabilityRank B = Fintype.card n ↔
      A.controllabilityRank B = Fintype.card n := by
  simpa [neg_smul] using controllabilityRank_smul_one_sub_eq_card_iff (-ρ) A B

/-- Shifted-pair finite-time controllability equivalence for `(-ρ • 1 - A, B)` with `T > 0`. -/
theorem isControllableInTime_neg_smul_sub_iff (ρ : ℂ) (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {T : ℝ} (hT : 0 < T) :
    IsControllableInTime (-ρ • (1 : Matrix n n ℂ) - A) B T ↔ IsControllableInTime A B T := by
  rw [isControllableInTime_iff_isControllable _ B hT,
    isControllableInTime_iff_isControllable _ B hT, isControllable_smul_one_sub_iff]

end InfiniteGramianProperties

end InfiniteGramian

section GramianFeedbackStabilization

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Repaired Gramian feedback gain `-(1 / 2) • (Bᴴ * W⁻¹)` where
`W = infiniteGramianC (-(ρ : ℂ) • 1 - A) B`. -/
noncomputable def gramianFeedbackGain (A : Matrix n n ℂ) (B : Matrix n m ℂ) (ρ : ℝ) :
    Matrix m n ℂ :=
  -(1 / 2 : ℂ) • (Bᴴ * (infiniteGramianC (-(ρ : ℂ) • 1 - A) B)⁻¹)

/-- Defining formula for `gramianFeedbackGain`. -/
theorem gramianFeedbackGain_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (ρ : ℝ) :
    gramianFeedbackGain A B ρ =
      -(1 / 2 : ℂ) • (Bᴴ * (infiniteGramianC (-(ρ : ℂ) • 1 - A) B)⁻¹) := by rfl

/-- When `0 < ρ`, `-(ρ : ℂ) • 1 - A` is complex Hurwitz stable, and `(A, B)` is controllable,
the repaired Gramian feedback law `gramianFeedbackGain A B ρ` asymptotically exponentially
stabilizes `(A, B)` with decay rate `ρ`. -/
theorem gramianFeedbackGain_stabilizes {A : Matrix n n ℂ} {B : Matrix n m ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hHur : IsHurwitzComplex (-(ρ : ℂ) • 1 - A)) (hctrl : A.IsControllable B) :
    AsymptoticallyExponentiallyStabilizesWithRate A B (gramianFeedbackGain A B ρ) ρ := by
  let W : Matrix n n ℂ := infiniteGramianC (-(ρ : ℂ) • 1 - A) B
  have hctrl_shift : (-(ρ : ℂ) • (1 : Matrix n n ℂ) - A).IsControllable B :=
    (isControllable_smul_one_sub_iff (-(ρ : ℂ)) A B).mpr hctrl
  have hW_pd : W.PosDef := (hHur.posDef_infiniteGramianC_iff B).mpr hctrl_shift
  have hWinv_pd : W⁻¹.PosDef := hW_pd.inv
  let _ : Invertible W := hW_pd.isUnit.invertible
  have hlyap_shift : (-(ρ : ℂ) • 1 - A) * W + W * (-(ρ : ℂ) • 1 - A)ᴴ = -(B * Bᴴ) :=
    hHur.mul_infiniteGramianC_add_mul_conjTranspose B
  have hlyap_cl :
      (A + B * gramianFeedbackGain A B ρ) * W + W * (A + B * gramianFeedbackGain A B ρ)ᴴ =
        -(2 * (ρ : ℂ)) • W := by
    have hBKW : B * gramianFeedbackGain A B ρ * W = -(1 / 2 : ℂ) • (B * Bᴴ) := by
      rw [gramianFeedbackGain_def, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc B * (Bᴴ * W⁻¹) * W = (B * Bᴴ) * (W⁻¹ * W) := by simp only [Matrix.mul_assoc]
        _ = B * Bᴴ := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have hWBKH : W * (B * gramianFeedbackGain A B ρ)ᴴ = -(1 / 2 : ℂ) • (B * Bᴴ) := by
      have hWinvH : W⁻¹ᴴ = W⁻¹ := hWinv_pd.isHermitian
      have hhalf_star : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by simp
      calc W * (B * gramianFeedbackGain A B ρ)ᴴ
          = W * (-(1 / 2 : ℂ) • ((W⁻¹ * B) * Bᴴ)) := by
            rw [gramianFeedbackGain_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hWinvH, hhalf_star,
              Matrix.smul_mul]
        _ = -(1 / 2 : ℂ) • (W * ((W⁻¹ * B) * Bᴴ)) := Matrix.mul_smul _ _ _
        _ = -(1 / 2 : ℂ) • ((W * W⁻¹) * (B * Bᴴ)) := by simp only [Matrix.mul_assoc]
        _ = -(1 / 2 : ℂ) • (B * Bᴴ) := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have hshift_expand :
        (-(ρ : ℂ) • 1 - A) * W + W * (-(ρ : ℂ) • 1 - A)ᴴ =
          -(2 * (ρ : ℂ)) • W - (A * W + W * Aᴴ) := by
      have hstar_neg_rho : star (-(ρ : ℂ)) = -(ρ : ℂ) := by
        rw [star_neg, Complex.star_def, Complex.conj_ofReal]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hstar_neg_rho, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      have h2 : (-(ρ : ℂ) • W) + (-(ρ : ℂ) • W) = -(2 * (ρ : ℂ)) • W := by
        rw [← add_smul]
        congr 1
        ring
      calc -(ρ : ℂ) • W - A * W + (-(ρ : ℂ) • W - W * Aᴴ)
          = ((-(ρ : ℂ) • W) + (-(ρ : ℂ) • W)) - (A * W + W * Aᴴ) := by abel
        _ = -(2 * (ρ : ℂ)) • W - (A * W + W * Aᴴ) := by rw [h2]
    have hAW : A * W + W * Aᴴ = -(2 * (ρ : ℂ)) • W + B * Bᴴ := by
      have h1 := hlyap_shift
      rw [hshift_expand] at h1
      have h1' : (-(2 * (ρ : ℂ)) • W + B * Bᴴ) - (A * W + W * Aᴴ) = 0 := by
        calc (-(2 * (ρ : ℂ)) • W + B * Bᴴ) - (A * W + W * Aᴴ)
            = (-(2 * (ρ : ℂ)) • W - (A * W + W * Aᴴ)) + B * Bᴴ := by abel
          _ = -(B * Bᴴ) + B * Bᴴ := by rw [h1]
          _ = 0 := neg_add_cancel _
      exact (sub_eq_zero.mp h1').symm
    rw [Matrix.add_mul, Matrix.conjTranspose_add, Matrix.mul_add, hBKW, hWBKH]
    have hhalf : -(1 / 2 : ℂ) • (B * Bᴴ) + -(1 / 2 : ℂ) • (B * Bᴴ) = -(B * Bᴴ) := by
      rw [← add_smul]
      norm_num
    calc A * W + -(1 / 2 : ℂ) • (B * Bᴴ) + (W * Aᴴ + -(1 / 2 : ℂ) • (B * Bᴴ))
        = (A * W + W * Aᴴ) + (-(1 / 2 : ℂ) • (B * Bᴴ) + -(1 / 2 : ℂ) • (B * Bᴴ)) := by abel
      _ = (-(2 * (ρ : ℂ)) • W + B * Bᴴ) + -(B * Bᴴ) := by rw [hAW, hhalf]
      _ = -(2 * (ρ : ℂ)) • W := by abel
  let Mcl : Matrix n n ℂ := A + B * gramianFeedbackGain A B ρ
  have hlyap_dual : W⁻¹ * Mcl + Mclᴴ * W⁻¹ = -(2 * (ρ : ℂ)) • W⁻¹ := by
    calc W⁻¹ * Mcl + Mclᴴ * W⁻¹
        = W⁻¹ * (Mcl * (W * W⁻¹)) + (W⁻¹ * W) * Mclᴴ * W⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible,
            Matrix.one_mul]
      _ = W⁻¹ * (Mcl * W + W * Mclᴴ) * W⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = W⁻¹ * (-(2 * (ρ : ℂ)) • W) * W⁻¹ := by rw [hlyap_cl]
      _ = -(2 * (ρ : ℂ)) • (W⁻¹ * (W * W⁻¹)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = -(2 * (ρ : ℂ)) • W⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
  refine asymptoticallyExponentiallyStabilizesWithRate_of_lyapunov hρ hWinv_pd fun z ↦ ?_
  have hconj : star (star z ⬝ᵥ ((W⁻¹ * Mcl) *ᵥ z)) = star (Mcl *ᵥ z) ⬝ᵥ (W⁻¹ *ᵥ z) := by
    calc star (star z ⬝ᵥ ((W⁻¹ * Mcl) *ᵥ z))
        = star ((W⁻¹ * Mcl) *ᵥ z) ⬝ᵥ z := by rw [Matrix.star_dotProduct, star_star]
      _ = star (W⁻¹ *ᵥ (Mcl *ᵥ z)) ⬝ᵥ z := by rw [← Matrix.mulVec_mulVec]
      _ = (star (Mcl *ᵥ z) ᵥ* W⁻¹ᴴ) ⬝ᵥ z := by rw [Matrix.star_mulVec]
      _ = (star (Mcl *ᵥ z) ᵥ* W⁻¹) ⬝ᵥ z := by rw [hWinv_pd.isHermitian.eq]
      _ = star (Mcl *ᵥ z) ⬝ᵥ (W⁻¹ *ᵥ z) := (Matrix.dotProduct_mulVec _ _ _).symm
  have hcomm2 : star (Mcl *ᵥ z) ⬝ᵥ (W⁻¹ *ᵥ z) = star z ⬝ᵥ ((Mclᴴ * W⁻¹) *ᵥ z) := by
    calc star (Mcl *ᵥ z) ⬝ᵥ (W⁻¹ *ᵥ z)
        = (star z ᵥ* Mclᴴ) ⬝ᵥ (W⁻¹ *ᵥ z) := by rw [Matrix.star_mulVec]
      _ = star z ⬝ᵥ (Mclᴴ *ᵥ (W⁻¹ *ᵥ z)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star z ⬝ᵥ ((Mclᴴ * W⁻¹) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
  have hrhs : (star z ⬝ᵥ ((W⁻¹ * Mcl + Mclᴴ * W⁻¹) *ᵥ z)).re =
      2 * (star (Mcl *ᵥ z) ⬝ᵥ (W⁻¹ *ᵥ z)).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, ← hcomm2, ← hconj,
      Complex.star_def, Complex.conj_re]
    ring
  have hpair : 2 * (star (Mcl *ᵥ z) ⬝ᵥ (W⁻¹ *ᵥ z)).re =
      (star z ⬝ᵥ ((W⁻¹ * Mcl + Mclᴴ * W⁻¹) *ᵥ z)).re := hrhs.symm
  rw [hlyap_dual, neg_smul, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show (2 * (ρ : ℂ)) * (star z ⬝ᵥ (W⁻¹ *ᵥ z)) = ((2 * ρ : ℝ) : ℂ) * (star z ⬝ᵥ (W⁻¹ *ᵥ z)) by
      push_cast; ring,
    Complex.re_ofReal_mul] at hpair
  change (star (Mcl *ᵥ z) ⬝ᵥ (W⁻¹ *ᵥ z)).re ≤ -ρ * (star z ⬝ᵥ (W⁻¹ *ᵥ z)).re
  linarith

omit [DecidableEq n] in
/-- Controllability in some time `T > 0` implies asymptotic exponential stabilizability via linear
state feedback. -/
theorem isExponentiallyStabilizable_of_isControllableInTime {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {T : ℝ} (hctrl : IsControllableInTime A B T) :
    IsExponentiallyStabilizable A B := by
  classical
  have hT : 0 < T := ((isControllableInTime_def A B T).mp hctrl).1
  have hK : A.IsControllable B := (isControllableInTime_iff_isControllable A B hT).mp hctrl
  obtain ⟨ρ, hρ, hHur⟩ := exists_pos_isHurwitzComplex_neg_smul_sub A
  rw [isExponentiallyStabilizable_def]
  refine ⟨gramianFeedbackGain A B ρ, ?_⟩
  rw [asymptoticallyExponentiallyStabilizes_def]
  exact ⟨ρ, gramianFeedbackGain_stabilizes hρ hHur hK⟩

end GramianFeedbackStabilization

end Papers.arxiv_2402_10489
