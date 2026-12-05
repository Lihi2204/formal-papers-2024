module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.CategoricalPolicyGrad
public import PaperLib.Optimization.FirstOrder.InexactSmoothDescent

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Beta-Smoothness, Projection Error, Inexact Descent, and Alpha-Quantile Bounds

Formalizes Section 4.3 (`assumption:bounded-derivative`, `assumption:AlphaQuantile`,
`lemma:CVaRSmooth`) and Appendix II (`lemma:CVaRSmooth`, `lemma:ConvergenceWithError`,
`lem:projection-error`, `corollary:AlphaQuantileCorollary`) of Yu, Xiao, and Ying
(`arXiv:2405.14749v3`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with discrete static coherent risk `β`-smoothness (`BetaSmoothCatSpec`,
`discreteStaticRisk_hasLipschitzGrad`).

## Source correspondence
Corresponds to `root.tex` (`arXiv:2405.14749v3`): Section 4.3
(`subsection:Inexactness`, `root.tex:547-571`) and Appendix II (`appendix:proof-sec4`,
`root.tex:1034-1227`).
-/

public section
noncomputable section
namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

universe u

/-! ### 1. Euclidean Gradient Vector Bridge and Matrix Row-`ℓ₁` Operator Bounds -/

section EuclideanGradientBridge

/-- Riesz-represented gradient vector in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanGrad {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦ L (EuclideanSpace.single r 1))
lemma euclideanGrad_def {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    euclideanGrad L = WithLp.toLp 2 (fun r : Fin d ↦ L (EuclideanSpace.single r 1)) := by rfl
@[simp, grind =] lemma euclideanGrad_apply {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (r : Fin d) : euclideanGrad L r = L (EuclideanSpace.single r 1) := by rfl

private lemma euclideanSpace_sum_apply {d : ℕ} (f : Fin d → EuclideanSpace ℝ (Fin d))
    (i : Fin d) : (∑ r : Fin d, f r) i = ∑ r : Fin d, f r i := by
  change ((EuclideanSpace.equiv (Fin d) ℝ) (∑ r : Fin d, f r)) i = _
  rw [map_sum, Finset.sum_apply]; rfl

private lemma euclideanSpace_eq_sum_smul_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ r : Fin d, (v r) • EuclideanSpace.single r (1 : ℝ) := by
  ext i; rw [euclideanSpace_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [eq_comm]

/-- `innerSL ℝ (euclideanGrad L)` recovers `L` on `EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem innerSL_euclideanGrad {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    innerSL ℝ (euclideanGrad L) = L := by
  ext v; rw [innerSL_apply_apply, PiLp.inner_apply]
  calc ∑ r : Fin d, ⟪euclideanGrad L r, v r⟫_ℝ
      = ∑ r : Fin d, L ((v r) • EuclideanSpace.single r 1) := Finset.sum_congr rfl fun r _ ↦ by
          rw [RCLike.inner_apply, conj_trivial, euclideanGrad_apply, map_smul, smul_eq_mul]
    _ = L v := by rw [← map_sum L, ← euclideanSpace_eq_sum_smul_single v]

@[simp] theorem euclideanGrad_add {d : ℕ} (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    euclideanGrad (L₁ + L₂) = euclideanGrad L₁ + euclideanGrad L₂ := by ext r; simp
@[simp] theorem euclideanGrad_sub {d : ℕ} (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    euclideanGrad (L₁ - L₂) = euclideanGrad L₁ - euclideanGrad L₂ := by ext r; simp
@[simp] theorem euclideanGrad_smul {d : ℕ} (a : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    euclideanGrad (a • L) = a • euclideanGrad L := by ext r; simp

theorem norm_euclideanGrad_sq_eq {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖euclideanGrad L‖ ^ 2 = ∑ r : Fin d, (L (EuclideanSpace.single r 1)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [euclideanGrad_apply, Real.norm_eq_abs, sq_abs]

theorem norm_euclideanGrad_eq {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖euclideanGrad L‖ = Real.sqrt (∑ r : Fin d, (L (EuclideanSpace.single r 1)) ^ 2) := by
  rw [← norm_euclideanGrad_sq_eq L, Real.sqrt_sq (norm_nonneg _)]

theorem norm_euclideanGrad_le_sqrt_mul_of_le {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hL : ∀ r : Fin d, |L (EuclideanSpace.single r 1)| ≤ B) :
    ‖euclideanGrad L‖ ≤ Real.sqrt d * B := by
  have hsq : ‖euclideanGrad L‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
    rw [norm_euclideanGrad_sq_eq]
    calc ∑ r : Fin d, (L (EuclideanSpace.single r 1)) ^ 2
        ≤ ∑ _r : Fin d, B ^ 2 := Finset.sum_le_sum fun r _ ↦ by
            rw [← sq_abs (L (EuclideanSpace.single r 1))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hL r) 2
      _ = (d : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]))

theorem norm_euclideanGrad_le_sqrt_mul_sup {d : ℕ} [NeZero d]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ‖euclideanGrad L‖ ≤ Real.sqrt d *
      Finset.univ.sup' Finset.univ_nonempty (fun r : Fin d ↦ |L (EuclideanSpace.single r 1)|) :=
  norm_euclideanGrad_le_sqrt_mul_of_le L (le_trans (abs_nonneg _)
    (Finset.le_sup' (fun r' : Fin d ↦ |L (EuclideanSpace.single r' 1)|) (Finset.mem_univ 0)))
    fun r ↦ Finset.le_sup' (fun r' : Fin d ↦ |L (EuclideanSpace.single r' 1)|) (Finset.mem_univ r)

/-- Matrix `‖·‖_∞` (max row-`ℓ₁`) bound implies `‖A‖ ≤ √d * B`. -/
theorem opNorm_clm_le_sqrt_mul_max_row_l1 {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ r : Fin d, ∑ s : Fin d, |(A (EuclideanSpace.single s 1)) r| ≤ B) :
    ‖A‖ ≤ Real.sqrt d * B := by
  refine ContinuousLinearMap.opNorm_le_bound A (mul_nonneg (Real.sqrt_nonneg _) hB) fun v ↦ ?_
  have hv : ∀ r : Fin d, |A v r| ≤ B * ‖v‖ := fun r ↦ by
    have hAv : A v = ∑ s : Fin d, (v s) • A (EuclideanSpace.single s 1) := by
      conv_lhs => rw [euclideanSpace_eq_sum_smul_single v, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ map_smul A (v s) _
    rw [hAv, euclideanSpace_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
    calc |∑ s : Fin d, v s * (A (EuclideanSpace.single s 1)) r|
        ≤ ∑ s : Fin d, |v s * (A (EuclideanSpace.single s 1)) r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin d, ‖v‖ * |(A (EuclideanSpace.single s 1)) r| := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v s) (abs_nonneg _)
      _ = ‖v‖ * ∑ s : Fin d, |(A (EuclideanSpace.single s 1)) r| := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ‖v‖ := (mul_le_mul_of_nonneg_left (hrow r) (norm_nonneg v)).trans_eq (mul_comm _ _)
  have hsq : ‖A v‖ ^ 2 ≤ (d : ℝ) * (B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun r _ ↦ show ‖A v r‖ ^ 2 ≤ (B * ‖v‖) ^ 2 from by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv r) 2).trans_eq
      (by simp [nsmul_eq_mul])
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg hB (norm_nonneg v)),
      mul_assoc]))

/-- Symmetric matrix `‖·‖_∞` (max row-`ℓ₁`) bound implies `‖A‖ ≤ B` (`lemma:CVaRSmooth`,
`root.tex:1050-1053`). -/
private theorem opNorm_clm_le_of_symmetric_max_row_l1 {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : 0 ≤ B)
    (hsym : ∀ r s : Fin d,
      (A (EuclideanSpace.single s 1)) r = (A (EuclideanSpace.single r 1)) s)
    (hrow : ∀ r : Fin d, ∑ s : Fin d, |(A (EuclideanSpace.single s 1)) r| ≤ B) :
    ‖A‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound A hB fun v ↦ ?_
  let a : Fin d → Fin d → ℝ := fun r s ↦ (A (EuclideanSpace.single s 1)) r
  have hAv_r : ∀ r : Fin d, A v r = ∑ s : Fin d, a r s * v s := fun r ↦ by
    have hAv : A v = ∑ s : Fin d, (v s) • A (EuclideanSpace.single s 1) := by
      conv_lhs => rw [euclideanSpace_eq_sum_smul_single v, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ map_smul A (v s) _
    rw [hAv, euclideanSpace_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hsq_r : ∀ r : Fin d, ‖A v r‖ ^ 2 ≤ B * ∑ s : Fin d, |a r s| * v s ^ 2 := fun r ↦ by
    rw [Real.norm_eq_abs, hAv_r r]
    have hle1 : |∑ s : Fin d, a r s * v s| ^ 2 ≤ (∑ s : Fin d, |a r s| * |v s|) ^ 2 := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun s _ ↦ (abs_mul (a r s) (v s)).le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : Fin d ↦ Real.sqrt |a r s|) (fun s : Fin d ↦ Real.sqrt |a r s| * |v s|)
    have hmul : (∑ s : Fin d, Real.sqrt |a r s| * (Real.sqrt |a r s| * |v s|)) =
        ∑ s : Fin d, |a r s| * |v s| := Finset.sum_congr rfl fun s _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg (a r s))]
    have hf2 : (∑ s : Fin d, (Real.sqrt |a r s|) ^ 2) = ∑ s : Fin d, |a r s| :=
      Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (abs_nonneg (a r s))
    have hg2 : (∑ s : Fin d, (Real.sqrt |a r s| * |v s|) ^ 2) =
        ∑ s : Fin d, |a r s| * v s ^ 2 := Finset.sum_congr rfl fun s _ ↦ by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg (a r s)), sq_abs]
    rw [hmul, hf2, hg2] at hcs
    have hnn : 0 ≤ ∑ s : Fin d, |a r s| * v s ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    exact hle1.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow r) hnn))
  have hsq : ‖A v‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ r : Fin d, ‖A v r‖ ^ 2
        ≤ ∑ r : Fin d, B * ∑ s : Fin d, |a r s| * v s ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hsq_r r
      _ = B * ∑ r : Fin d, ∑ s : Fin d, |a r s| * v s ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = B * ∑ s : Fin d, (∑ r : Fin d, |a r s|) * v s ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ B * ∑ s : Fin d, B * v s ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hB
          have hcol : ∑ r : Fin d, |a r s| ≤ B :=
            (Finset.sum_congr rfl fun r _ ↦ congrArg abs (hsym r s)).trans_le (hrow s)
          exact mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
      _ = (B * ‖v‖) ^ 2 := by
          rw [← Finset.mul_sum]
          have hv2 : ∑ s : Fin d, v s ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
          rw [hv2]; ring
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hB (norm_nonneg v))))

/-- Coordinate-free `HasLipschitzGrad` criterion from operator-norm bound on `HasFDerivAt g`. -/
theorem hasLipschitzGrad_of_opNorm_fderiv_grad_le {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] {f : Θ → ℝ} {g : Θ → Θ} {dg : Θ → Θ →L[ℝ] Θ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ θ, HasFDerivAt f (innerSL ℝ (g θ)) θ) (hg : ∀ θ, HasFDerivAt g (dg θ) θ)
    (hbd : ∀ θ, ‖dg θ‖ ≤ β) : TauCeti.HasLipschitzGrad β f g :=
  ⟨hβ, hf, fun x y ↦ convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hg z).hasFDerivWithinAt) (fun z _ ↦ hbd z) (mem_univ y) (mem_univ x)⟩

private theorem hasLipschitzGrad_of_coord_fderiv_row_l1_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dgr : EuclideanSpace ℝ (Fin d) → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ θ, HasFDerivAt f (innerSL ℝ (g θ)) θ)
    (hg : ∀ θ r, HasFDerivAt (fun θ' ↦ g θ' r) (dgr θ r) θ)
    (hrow : ∀ θ r, ∑ s : Fin d, |dgr θ r (EuclideanSpace.single s 1)| ≤ B) :
    TauCeti.HasLipschitzGrad (Real.sqrt d * B) f g := by
  let dg := fun θ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (dgr θ))
  refine hasLipschitzGrad_of_opNorm_fderiv_grad_le (mul_nonneg (Real.sqrt_nonneg _) hB) hf
    (fun θ ↦ ?_) (fun θ ↦ opNorm_clm_le_sqrt_mul_max_row_l1 (dg θ) hB fun r ↦ ?_)
  · simpa only [show (⇑(EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun θ' r ↦ g θ' r) = g from rfl]
      using (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp θ (hasFDerivAt_pi.mpr (hg θ))
  · simpa [dg] using hrow θ r

private theorem hasLipschitzGrad_of_coord_fderiv_symmetric_row_l1_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dgr : EuclideanSpace ℝ (Fin d) → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ θ, HasFDerivAt f (innerSL ℝ (g θ)) θ)
    (hg : ∀ θ r, HasFDerivAt (fun θ' ↦ g θ' r) (dgr θ r) θ)
    (hsym : ∀ θ r s, dgr θ r (EuclideanSpace.single s 1) = dgr θ s (EuclideanSpace.single r 1))
    (hrow : ∀ θ r, ∑ s : Fin d, |dgr θ r (EuclideanSpace.single s 1)| ≤ B) :
    TauCeti.HasLipschitzGrad B f g := by
  let dg := fun θ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (dgr θ))
  refine hasLipschitzGrad_of_opNorm_fderiv_grad_le hB hf
    (fun θ ↦ ?_) (fun θ ↦ opNorm_clm_le_of_symmetric_max_row_l1 (dg θ) hB
      (fun r s ↦ by simpa [dg] using hsym θ r s) (fun r ↦ by simpa [dg] using hrow θ r))
  simpa only [show (⇑(EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun θ' r ↦ g θ' r) = g from rfl]
    using (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp θ (hasFDerivAt_pi.mpr (hg θ))

end EuclideanGradientBridge

/-! ### 2. Discrete Static Coherent Risk `β`-Smoothness -/

section DiscreteStaticRiskBetaSmooth

/-- Smoothness, saddle-selection, and `ℓ_∞` derivative bounds for a discrete static coherent
risk problem (extending `remark:Categorical-other`, `root.tex:474-482`). -/
structure BetaSmoothCatSpec (d N : ℕ) (E I : Type*) [Fintype E] [Fintype I]
    (Z : Fin N → ℝ) where
  /-- Categorical probability weights `p_θ`. -/
  p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ
  /-- Primal risk-envelope saddle weights `ξ_θ*`. -/
  ξ : EuclideanSpace ℝ (Fin d) → Fin N → ℝ
  /-- Fréchet derivatives `∇_θ p_θ(j)`. -/
  dp : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Fréchet derivatives `∇_θ ξ_θ*(j)`. -/
  dξ : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Second-order partial derivatives `∇_θ² p_θ(j)` row-wise. -/
  ddp : EuclideanSpace ℝ (Fin d) → Fin N → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Dual normalization multiplier `λ_θ*,P`. -/
  lamF : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Fréchet derivative `∇_θ λ_θ*,P`. -/
  dlamF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Dual equality multipliers `λ_θ*,E`. -/
  lamE : EuclideanSpace ℝ (Fin d) → E → ℝ
  /-- Fréchet derivatives `∇_θ λ_θ*,E(e)`. -/
  dlamE : EuclideanSpace ℝ (Fin d) → E → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Fixed-`ξ` equality-constraint gradients `∇_θ g_e(ξ_θ*, p_θ)`. -/
  gradEq : EuclideanSpace ℝ (Fin d) → E → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Dual inequality multipliers `λ_θ*,I`. -/
  lamI : EuclideanSpace ℝ (Fin d) → I → ℝ
  /-- Fréchet derivatives `∇_θ λ_θ*,I(i)`. -/
  dlamI : EuclideanSpace ℝ (Fin d) → I → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Fixed-`ξ` inequality-constraint gradients `∇_θ h_i(ξ_θ*, p_θ)`. -/
  gradIneq : EuclideanSpace ℝ (Fin d) → I → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Equality-constraint functions `g_e(ξ, p)`. -/
  eqCon : E → (Fin N → ℝ) → (Fin N → ℝ) → ℝ
  /-- Inequality-constraint functions `h_i(ξ, p)`. -/
  ineqCon : I → (Fin N → ℝ) → (Fin N → ℝ) → ℝ
  /-- Second-order derivatives of equality-constraint gradients row-wise. -/
  hessEq : EuclideanSpace ℝ (Fin d) → E → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Second-order derivatives of inequality-constraint gradients row-wise. -/
  hessIneq : EuclideanSpace ℝ (Fin d) → I → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ
  /-- Uniform bound `C_P^(1)` on coordinate partial derivatives of `p_θ`. -/
  CP1 : ℝ
  /-- Uniform `ℓ_1`-row bound `C_P^(2)` on second derivatives of `p_θ`. -/
  CP2 : ℝ
  /-- Uniform bound `C_ξ^(0)` on `|ξ_θ*|`. -/
  Cxi0 : ℝ
  /-- Uniform bound `C_ξ^(1)` on coordinate partial derivatives of `ξ_θ*`. -/
  Cxi1 : ℝ
  /-- Uniform bound `C_λ^(0)` on dual multipliers. -/
  Clam0 : ℝ
  /-- Uniform bound `C_λ^(1)` on coordinate partial derivatives of dual multipliers. -/
  Clam1 : ℝ
  /-- Uniform bound `C_g^(1)` on equality-constraint partial derivatives. -/
  Cg1 : ℝ
  /-- Uniform `ℓ_1`-row bound `C_g^(2)` on equality-constraint second derivatives. -/
  Cg2 : ℝ
  /-- Uniform bound `C_h^(1)` on inequality-constraint partial derivatives. -/
  Ch1 : ℝ
  /-- Uniform `ℓ_1`-row bound `C_h^(2)` on inequality-constraint second derivatives. -/
  Ch2 : ℝ
  (CP1_nonneg : 0 ≤ CP1) (CP2_nonneg : 0 ≤ CP2) (Cxi0_nonneg : 0 ≤ Cxi0)
  (Cxi1_nonneg : 0 ≤ Cxi1) (Clam0_nonneg : 0 ≤ Clam0) (Clam1_nonneg : 0 ≤ Clam1)
  (Cg1_nonneg : 0 ≤ Cg1) (Cg2_nonneg : 0 ≤ Cg2) (Ch1_nonneg : 0 ≤ Ch1) (Ch2_nonneg : 0 ≤ Ch2)
  saddle : ∀ θ, IsFinRiskLagrangianSaddle eqCon ineqCon Z (p θ) (ξ θ) (lamF θ) (lamE θ) (lamI θ)
  (hasFDerivAt_p : ∀ θ j, HasFDerivAt (fun θ' ↦ p θ' j) (dp θ j) θ)
  (hasFDerivAt_ξ : ∀ θ j, HasFDerivAt (fun θ' ↦ ξ θ' j) (dξ θ j) θ)
  hasFDerivAt_dp :
    ∀ θ j r, HasFDerivAt (fun θ' ↦ dp θ' j (EuclideanSpace.single r 1)) (ddp θ j r) θ
  (hasFDerivAt_lamF : ∀ θ, HasFDerivAt lamF (dlamF θ) θ)
  (hasFDerivAt_lamE : ∀ θ e, HasFDerivAt (fun θ' ↦ lamE θ' e) (dlamE θ e) θ)
  (hasFDerivAt_lamI : ∀ θ i, HasFDerivAt (fun θ' ↦ lamI θ' i) (dlamI θ i) θ)
  hasFDerivAt_eqCon_fixed : ∀ θ₀ e, HasFDerivAt (fun θ ↦ eqCon e (ξ θ₀) (p θ)) (gradEq θ₀ e) θ₀
  hasFDerivAt_ineqCon_fixed :
    ∀ θ₀ i, HasFDerivAt (fun θ ↦ ineqCon i (ξ θ₀) (p θ)) (gradIneq θ₀ i) θ₀
  eqCon_rem : ∀ θ₀ e,
    (fun θ ↦ eqCon e (ξ θ) (p θ) - eqCon e (ξ θ) (p θ₀) - gradEq θ₀ e (θ - θ₀))
      =o[𝓝 θ₀] (fun θ ↦ θ - θ₀)
  ineqCon_rem : ∀ θ₀ i,
    (fun θ ↦ ineqCon i (ξ θ) (p θ) - ineqCon i (ξ θ) (p θ₀) - gradIneq θ₀ i (θ - θ₀))
      =o[𝓝 θ₀] (fun θ ↦ θ - θ₀)
  hasFDerivAt_gradEq :
    ∀ θ e r, HasFDerivAt (fun θ' ↦ gradEq θ' e (EuclideanSpace.single r 1)) (hessEq θ e r) θ
  hasFDerivAt_gradIneq :
    ∀ θ i r, HasFDerivAt (fun θ' ↦ gradIneq θ' i (EuclideanSpace.single r 1)) (hessIneq θ i r) θ
  (dp_bound : ∀ θ j r, |dp θ j (EuclideanSpace.single r 1)| ≤ CP1)
  (ddp_bound : ∀ θ j r, ∑ s : Fin d, |ddp θ j r (EuclideanSpace.single s 1)| ≤ CP2)
  (ξ_bound : ∀ θ j, |ξ θ j| ≤ Cxi0)
  (dξ_bound : ∀ θ j r, |dξ θ j (EuclideanSpace.single r 1)| ≤ Cxi1)
  (lamF_bound : ∀ θ, |lamF θ| ≤ Clam0) (lamE_bound : ∀ θ e, |lamE θ e| ≤ Clam0)
  (lamI_bound : ∀ θ i, |lamI θ i| ≤ Clam0)
  (dlamF_bound : ∀ θ r, |dlamF θ (EuclideanSpace.single r 1)| ≤ Clam1)
  (dlamE_bound : ∀ θ e r, |dlamE θ e (EuclideanSpace.single r 1)| ≤ Clam1)
  (dlamI_bound : ∀ θ i r, |dlamI θ i (EuclideanSpace.single r 1)| ≤ Clam1)
  (gradEq_bound : ∀ θ e r, |gradEq θ e (EuclideanSpace.single r 1)| ≤ Cg1)
  (hessEq_bound : ∀ θ e r, ∑ s : Fin d, |hessEq θ e r (EuclideanSpace.single s 1)| ≤ Cg2)
  (gradIneq_bound : ∀ θ i r, |gradIneq θ i (EuclideanSpace.single r 1)| ≤ Ch1)
  (hessIneq_bound : ∀ θ i r, ∑ s : Fin d, |hessIneq θ i r (EuclideanSpace.single s 1)| ≤ Ch2)

lemma BetaSmoothCatSpec.nonempty_fin {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I]
    {Z : Fin N → ℝ} (S : BetaSmoothCatSpec d N E I Z) : Nonempty (Fin N) := by
  by_contra h; rw [not_nonempty_iff] at h
  have hsum := (finSaddle_mem_and_eq_risk (S.saddle 0)).1
  rw [Finset.sum_eq_zero fun j _ ↦ False.elim (IsEmpty.false j)] at hsum; norm_num at hsum

/-- Static risk objective `θ ↦ ∑ j, ξ θ j * p θ j * Z j`. -/
def discreteStaticRiskObj {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, S.ξ θ j * S.p θ j * Z j
lemma discreteStaticRiskObj_def {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) :
    discreteStaticRiskObj S = fun θ ↦ ∑ j : Fin N, S.ξ θ j * S.p θ j * Z j := by rfl
@[simp, grind =] lemma discreteStaticRiskObj_apply {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I]
    {Z : Fin N → ℝ} (S : BetaSmoothCatSpec d N E I Z) (θ : EuclideanSpace ℝ (Fin d)) :
    discreteStaticRiskObj S θ = ∑ j : Fin N, S.ξ θ j * S.p θ j * Z j := by rfl

/-- Explicit Euclidean gradient `∇_θ ρ(Z_θ)` from `theorem:RiskMeasureGrad`. -/
def discreteStaticRiskGrad {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  euclideanGrad ((∑ j : Fin N, (S.ξ θ j * (Z j - S.lamF θ)) • S.dp θ j) -
    (∑ e : E, S.lamE θ e • S.gradEq θ e) - (∑ i : I, S.lamI θ i • S.gradIneq θ i))
lemma discreteStaticRiskGrad_def {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) : discreteStaticRiskGrad S = fun θ ↦ euclideanGrad
      ((∑ j : Fin N, (S.ξ θ j * (Z j - S.lamF θ)) • S.dp θ j) -
        (∑ e : E, S.lamE θ e • S.gradEq θ e) - (∑ i : I, S.lamI θ i • S.gradIneq θ i)) := by rfl
@[simp, grind =] lemma discreteStaticRiskGrad_apply {d N : ℕ} {E I : Type*} [Fintype E]
    [Fintype I] {Z : Fin N → ℝ} (S : BetaSmoothCatSpec d N E I Z)
    (θ : EuclideanSpace ℝ (Fin d)) : discreteStaticRiskGrad S θ = euclideanGrad
      ((∑ j : Fin N, (S.ξ θ j * (Z j - S.lamF θ)) • S.dp θ j) -
        (∑ e : E, S.lamE θ e • S.gradEq θ e) - (∑ i : I, S.lamI θ i • S.gradIneq θ i)) := by rfl

/-- Explicit `β`-smoothness constant `√d * (B_f + B_E + B_I)` using `max_j |Z j|`. -/
def betaSmoothBound {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) : ℝ :=
  let maxAbsZ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr S.nonempty_fin) (|Z ·|)
  Real.sqrt d * ((N : ℝ) * ((d : ℝ) * (S.Cxi1 * S.CP1 * (maxAbsZ + S.Clam0)) +
    S.Cxi0 * S.CP2 * (maxAbsZ + S.Clam0) + (d : ℝ) * (S.Cxi0 * S.CP1 * S.Clam1)) +
    (Fintype.card E : ℝ) * (S.Clam1 * S.Cg1 * d + S.Clam0 * S.Cg2) +
    (Fintype.card I : ℝ) * (S.Clam1 * S.Ch1 * d + S.Clam0 * S.Ch2))
lemma betaSmoothBound_def {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) : betaSmoothBound S =
      let maxAbsZ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr S.nonempty_fin) (|Z ·|)
      Real.sqrt d * ((N : ℝ) * ((d : ℝ) * (S.Cxi1 * S.CP1 * (maxAbsZ + S.Clam0)) +
        S.Cxi0 * S.CP2 * (maxAbsZ + S.Clam0) + (d : ℝ) * (S.Cxi0 * S.CP1 * S.Clam1)) +
        (Fintype.card E : ℝ) * (S.Clam1 * S.Cg1 * d + S.Clam0 * S.Cg2) +
        (Fintype.card I : ℝ) * (S.Clam1 * S.Ch1 * d + S.Clam0 * S.Ch2)) := by rfl

lemma betaSmoothBound_nonneg {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) : 0 ≤ betaSmoothBound S := by
  have hmax : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr S.nonempty_fin) (|Z ·|) :=
    le_trans (abs_nonneg _) (Finset.le_sup' (|Z ·|) (Finset.mem_univ S.nonempty_fin.some))
  dsimp only [betaSmoothBound]
  have := S.CP1_nonneg; have := S.CP2_nonneg; have := S.Cxi0_nonneg; have := S.Cxi1_nonneg
  have := S.Clam0_nonneg; have := S.Clam1_nonneg; have := S.Cg1_nonneg; have := S.Cg2_nonneg
  have := S.Ch1_nonneg; have := S.Ch2_nonneg; positivity

private lemma mul3_le {a b c A B C : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul ha hb hb0 hA) hc hc0 (mul_nonneg hA hB)

private lemma sum_abs_triple_clm_le {d : ℕ} (a b c : ℝ)
    (L₁ L₂ L₃ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∑ s : Fin d, |(a • L₁ + b • L₂ - c • L₃) (EuclideanSpace.single s 1)| ≤
      |a| * ∑ s : Fin d, |L₁ (EuclideanSpace.single s 1)| +
      |b| * ∑ s : Fin d, |L₂ (EuclideanSpace.single s 1)| +
      |c| * ∑ s : Fin d, |L₃ (EuclideanSpace.single s 1)| := by
  calc ∑ s : Fin d, |(a • L₁ + b • L₂ - c • L₃) (EuclideanSpace.single s 1)|
      ≤ ∑ s : Fin d, (|a| * |L₁ (EuclideanSpace.single s 1)| +
          |b| * |L₂ (EuclideanSpace.single s 1)| +
          |c| * |L₃ (EuclideanSpace.single s 1)|) := Finset.sum_le_sum fun s _ ↦ by
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
          (by rw [abs_mul]))
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

private lemma sum_abs_pair_clm_le {d : ℕ} {a b C1 G1 C0 G2 : ℝ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hC0 : 0 ≤ C0) (hG1 : 0 ≤ G1) (ha : |a| ≤ G1)
    (hb : |b| ≤ C0) (h1 : ∀ s : Fin d, |L₁ (EuclideanSpace.single s 1)| ≤ C1)
    (h2 : ∑ s : Fin d, |L₂ (EuclideanSpace.single s 1)| ≤ G2) :
    ∑ s : Fin d, |(a • L₁ + b • L₂) (EuclideanSpace.single s 1)| ≤ C1 * G1 * d + C0 * G2 := by
  have h := sum_abs_triple_clm_le a b 0 L₁ L₂ 0
  simp only [zero_smul, sub_zero, abs_zero, zero_mul, add_zero] at h
  have hL1 : ∑ s : Fin d, |L₁ (EuclideanSpace.single s 1)| ≤ (d : ℝ) * C1 :=
    (Finset.sum_le_sum fun s _ ↦ h1 s).trans_eq (by simp [nsmul_eq_mul])
  exact h.trans (add_le_add ((mul_le_mul ha hL1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    hG1).trans_eq (by ring)) (mul_le_mul hb h2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC0))

private lemma hasFDerivAt_sum_mul {d : ℕ} {κ : Type*} [Fintype κ]
    {a b : EuclideanSpace ℝ (Fin d) → κ → ℝ} {da db : κ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (ha : ∀ k, HasFDerivAt (fun θ' ↦ a θ' k) (da k) θ)
    (hb : ∀ k, HasFDerivAt (fun θ' ↦ b θ' k) (db k) θ) :
    HasFDerivAt (fun θ' ↦ ∑ k : κ, a θ' k * b θ' k)
      (∑ k : κ, (b θ k • da k + a θ k • db k)) θ :=
  HasFDerivAt.fun_sum fun k _ ↦ by
    convert (ha k).mul (hb k) using 1; ext v; simp [smul_eq_mul]; ring

/-- Discrete static coherent risk `β`-smoothness: under `BetaSmoothCatSpec`,
`discreteStaticRiskObj S` has `(betaSmoothBound S)`-Lipschitz gradient. -/
theorem discreteStaticRisk_hasLipschitzGrad {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I]
    {Z : Fin N → ℝ} (S : BetaSmoothCatSpec d N E I Z) :
    TauCeti.HasLipschitzGrad (betaSmoothBound S) (discreteStaticRiskObj S)
      (discreteStaticRiskGrad S) := by
  let maxAbsZ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr S.nonempty_fin) (|Z ·|)
  have hmaxZ : 0 ≤ maxAbsZ :=
    le_trans (abs_nonneg _) (Finset.le_sup' (|Z ·|) (Finset.mem_univ S.nonempty_fin.some))
  have hB_nn : 0 ≤ (N : ℝ) * ((d : ℝ) * (S.Cxi1 * S.CP1 * (maxAbsZ + S.Clam0)) +
      S.Cxi0 * S.CP2 * (maxAbsZ + S.Clam0) + (d : ℝ) * (S.Cxi0 * S.CP1 * S.Clam1)) +
      (Fintype.card E : ℝ) * (S.Clam1 * S.Cg1 * d + S.Clam0 * S.Cg2) +
      (Fintype.card I : ℝ) * (S.Clam1 * S.Ch1 * d + S.Clam0 * S.Ch2) := by
    have := S.CP1_nonneg; have := S.CP2_nonneg; have := S.Cxi0_nonneg; have := S.Cxi1_nonneg
    have := S.Clam0_nonneg; have := S.Clam1_nonneg; have := S.Cg1_nonneg; have := S.Cg2_nonneg
    have := S.Ch1_nonneg; have := S.Ch2_nonneg; positivity
  let Tf (θ : EuclideanSpace ℝ (Fin d)) (r : Fin d) (j : Fin N) :=
    ((Z j - S.lamF θ) * S.dp θ j (EuclideanSpace.single r 1)) • S.dξ θ j +
      (S.ξ θ j * (Z j - S.lamF θ)) • S.ddp θ j r -
      (S.ξ θ j * S.dp θ j (EuclideanSpace.single r 1)) • S.dlamF θ
  let TE (θ : EuclideanSpace ℝ (Fin d)) (r : Fin d) (e : E) :=
    S.gradEq θ e (EuclideanSpace.single r 1) • S.dlamE θ e + S.lamE θ e • S.hessEq θ e r
  let TI (θ : EuclideanSpace ℝ (Fin d)) (r : Fin d) (i : I) :=
    S.gradIneq θ i (EuclideanSpace.single r 1) • S.dlamI θ i + S.lamI θ i • S.hessIneq θ i r
  refine hasLipschitzGrad_of_coord_fderiv_row_l1_le
    (dgr := fun θ r ↦ (∑ j, Tf θ r j) - (∑ e, TE θ r e) - (∑ i, TI θ r i)) hB_nn ?_ ?_ ?_
  · intro θ; rw [discreteStaticRiskGrad_apply, innerSL_euclideanGrad]
    exact hasFDerivAt_finCoherentRisk_of_saddleSelection (S.hasFDerivAt_p θ)
      (Eventually.of_forall S.saddle) (fun j ↦ (S.hasFDerivAt_ξ θ j).continuousAt)
      (S.hasFDerivAt_lamF θ).continuousAt (fun e ↦ (S.hasFDerivAt_lamE θ e).continuousAt)
      (fun i ↦ (S.hasFDerivAt_lamI θ i).continuousAt) (S.hasFDerivAt_eqCon_fixed θ)
      (S.hasFDerivAt_ineqCon_fixed θ) (S.eqCon_rem θ) (S.ineqCon_rem θ)
  · intro θ r
    rw [show (fun θ' ↦ discreteStaticRiskGrad S θ' r) = fun θ' ↦
        (∑ j : Fin N, S.ξ θ' j * (Z j - S.lamF θ') * S.dp θ' j (EuclideanSpace.single r 1)) -
        (∑ e : E, S.lamE θ' e * S.gradEq θ' e (EuclideanSpace.single r 1)) -
        (∑ i : I, S.lamI θ' i * S.gradIneq θ' i (EuclideanSpace.single r 1)) from by
      ext θ'; simp only [discreteStaticRiskGrad_apply, euclideanGrad_apply, sub_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]]
    exact ((HasFDerivAt.fun_sum fun j _ ↦ by
      convert ((S.hasFDerivAt_ξ θ j).mul ((S.hasFDerivAt_lamF θ).const_sub (Z j))).mul
        (S.hasFDerivAt_dp θ j r) using 1
      ext v; simp only [Tf, add_apply, sub_apply, smul_apply, neg_apply, Pi.mul_apply,
        smul_eq_mul]; ring).sub (hasFDerivAt_sum_mul (S.hasFDerivAt_lamE θ)
      fun e ↦ S.hasFDerivAt_gradEq θ e r)).sub
      (hasFDerivAt_sum_mul (S.hasFDerivAt_lamI θ) fun i ↦ S.hasFDerivAt_gradIneq θ i r)
  · intro θ r
    have hZ : ∀ j : Fin N, |Z j - S.lamF θ| ≤ maxAbsZ + S.Clam0 := fun j ↦ (abs_sub _ _).trans
      (add_le_add (Finset.le_sup' (|Z ·|) (Finset.mem_univ j)) (S.lamF_bound θ))
    have htf : ∀ j : Fin N, ∑ s : Fin d, |Tf θ r j (EuclideanSpace.single s 1)| ≤
        (d : ℝ) * (S.Cxi1 * S.CP1 * (maxAbsZ + S.Clam0)) +
          S.Cxi0 * S.CP2 * (maxAbsZ + S.Clam0) + (d : ℝ) * (S.Cxi0 * S.CP1 * S.Clam1) :=
      fun j ↦ (sum_abs_triple_clm_le _ _ _ _ _ _).trans (by
        simp only [abs_mul]
        have h1 : ∑ s : Fin d, |S.dξ θ j (EuclideanSpace.single s 1)| ≤ (d : ℝ) * S.Cxi1 :=
          (Finset.sum_le_sum fun s _ ↦ S.dξ_bound θ j s).trans_eq (by simp [nsmul_eq_mul])
        have h2 : ∑ s : Fin d, |S.dlamF θ (EuclideanSpace.single s 1)| ≤ (d : ℝ) * S.Clam1 :=
          (Finset.sum_le_sum fun s _ ↦ S.dlamF_bound θ s).trans_eq (by simp [nsmul_eq_mul])
        have hMZ : 0 ≤ maxAbsZ + S.Clam0 := add_nonneg hmaxZ S.Clam0_nonneg
        have hA := mul3_le (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hMZ
          S.CP1_nonneg (hZ j) (S.dp_bound θ j r) h1
        have hB := mul3_le (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          S.Cxi0_nonneg hMZ (S.ξ_bound θ j) (hZ j) (S.ddp_bound θ j r)
        have hC := mul3_le (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          S.Cxi0_nonneg S.CP1_nonneg (S.ξ_bound θ j) (S.dp_bound θ j r) h2
        linarith)
    have hsplit : ∑ s : Fin d, |((∑ j, Tf θ r j) - (∑ e, TE θ r e) - (∑ i, TI θ r i))
        (EuclideanSpace.single s 1)| ≤
        (∑ j, ∑ s : Fin d, |Tf θ r j (EuclideanSpace.single s 1)|) +
        (∑ e, ∑ s : Fin d, |TE θ r e (EuclideanSpace.single s 1)|) +
        (∑ i, ∑ s : Fin d, |TI θ r i (EuclideanSpace.single s 1)|) := by
      calc ∑ s : Fin d, |((∑ j, Tf θ r j) - (∑ e, TE θ r e) - (∑ i, TI θ r i))
              (EuclideanSpace.single s 1)|
          ≤ ∑ s : Fin d, ((∑ j, |Tf θ r j (EuclideanSpace.single s 1)|) +
              (∑ e, |TE θ r e (EuclideanSpace.single s 1)|) +
              (∑ i, |TI θ r i (EuclideanSpace.single s 1)|)) := Finset.sum_le_sum fun s _ ↦ by
            simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply]
            exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
              (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)))
              (Finset.abs_sum_le_sum_abs _ _))
        _ = _ := by
            simp only [Finset.sum_add_distrib]
            congr 1; · congr 1 <;> exact Finset.sum_comm
            · exact Finset.sum_comm
    have hsum_f : ∑ j : Fin N, ∑ s : Fin d, |Tf θ r j (EuclideanSpace.single s 1)| ≤ (N : ℝ) *
        ((d : ℝ) * (S.Cxi1 * S.CP1 * (maxAbsZ + S.Clam0)) + S.Cxi0 * S.CP2 * (maxAbsZ + S.Clam0) +
          (d : ℝ) * (S.Cxi0 * S.CP1 * S.Clam1)) :=
      (Finset.sum_le_sum fun j _ ↦ htf j).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hsum_E : ∑ e : E, ∑ s : Fin d, |TE θ r e (EuclideanSpace.single s 1)| ≤
        (Fintype.card E : ℝ) * (S.Clam1 * S.Cg1 * d + S.Clam0 * S.Cg2) :=
      (Finset.sum_le_sum fun e _ ↦ sum_abs_pair_clm_le S.Clam0_nonneg S.Cg1_nonneg
        (S.gradEq_bound θ e r) (S.lamE_bound θ e) (S.dlamE_bound θ e)
        (S.hessEq_bound θ e r)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hsum_I : ∑ i : I, ∑ s : Fin d, |TI θ r i (EuclideanSpace.single s 1)| ≤
        (Fintype.card I : ℝ) * (S.Clam1 * S.Ch1 * d + S.Clam0 * S.Ch2) :=
      (Finset.sum_le_sum fun i _ ↦ sum_abs_pair_clm_le S.Clam0_nonneg S.Ch1_nonneg
        (S.gradIneq_bound θ i r) (S.lamI_bound θ i) (S.dlamI_bound θ i)
        (S.hessIneq_bound θ i r)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    exact hsplit.trans (add_le_add (add_le_add hsum_f hsum_E) hsum_I)

/-- `0 ≤ Z j ≤ zMax` specialization of `betaSmoothBound` matching `| |zMax| + Clam0 |`. -/
def betaSmoothBoundZMax {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) (zMax : ℝ) : ℝ :=
  Real.sqrt d * ((N : ℝ) * ((d : ℝ) * (S.Cxi1 * S.CP1 * |(|zMax| + S.Clam0)|) +
    S.Cxi0 * S.CP2 * |(|zMax| + S.Clam0)| + (d : ℝ) * (S.Cxi0 * S.CP1 * S.Clam1)) +
    (Fintype.card E : ℝ) * (S.Clam1 * S.Cg1 * d + S.Clam0 * S.Cg2) +
    (Fintype.card I : ℝ) * (S.Clam1 * S.Ch1 * d + S.Clam0 * S.Ch2))
lemma betaSmoothBoundZMax_def {d N : ℕ} {E I : Type*} [Fintype E] [Fintype I] {Z : Fin N → ℝ}
    (S : BetaSmoothCatSpec d N E I Z) (zMax : ℝ) : betaSmoothBoundZMax S zMax =
      Real.sqrt d * ((N : ℝ) * ((d : ℝ) * (S.Cxi1 * S.CP1 * |(|zMax| + S.Clam0)|) +
        S.Cxi0 * S.CP2 * |(|zMax| + S.Clam0)| + (d : ℝ) * (S.Cxi0 * S.CP1 * S.Clam1)) +
        (Fintype.card E : ℝ) * (S.Clam1 * S.Cg1 * d + S.Clam0 * S.Cg2) +
        (Fintype.card I : ℝ) * (S.Clam1 * S.Ch1 * d + S.Clam0 * S.Ch2)) := by rfl

/-- When `0 ≤ Z j ≤ zMax`, `discreteStaticRiskObj S` satisfies `HasLipschitzGrad` with
`betaSmoothBoundZMax S zMax`. -/
theorem discreteStaticRisk_hasLipschitzGrad_of_nonneg_le {d N : ℕ} {E I : Type*} [Fintype E]
    [Fintype I] {Z : Fin N → ℝ} (S : BetaSmoothCatSpec d N E I Z) {zMax : ℝ}
    (hZ : ∀ j, 0 ≤ Z j ∧ Z j ≤ zMax) :
    TauCeti.HasLipschitzGrad (betaSmoothBoundZMax S zMax) (discreteStaticRiskObj S)
      (discreteStaticRiskGrad S) := by
  refine (discreteStaticRisk_hasLipschitzGrad S).mono ?_
  have hz0 : 0 ≤ zMax := (hZ S.nonempty_fin.some).1.trans (hZ S.nonempty_fin.some).2
  have hmax : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr S.nonempty_fin) (|Z ·|) ≤ |zMax| :=
    Finset.sup'_le _ _ fun j _ ↦ by
      rw [abs_of_nonneg (hZ j).1, abs_of_nonneg hz0]; exact (hZ j).2
  have habs : |zMax| + S.Clam0 = |(|zMax| + S.Clam0)| :=
    (abs_of_nonneg (add_nonneg (abs_nonneg zMax) S.Clam0_nonneg)).symm
  dsimp only [betaSmoothBound, betaSmoothBoundZMax]; rw [← habs]
  have := S.CP1_nonneg; have := S.CP2_nonneg; have := S.Cxi0_nonneg; have := S.Cxi1_nonneg; gcongr

/-! #### Concrete 2-Atom Logistic Softmax Instantiation -/

/-- Standard logistic function `t ↦ (1 + exp (-t))⁻¹`. -/
def logisticSig (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹
lemma logisticSig_def : logisticSig = fun t ↦ (1 + Real.exp (-t))⁻¹ := by rfl
@[simp, grind =] lemma logisticSig_apply (t : ℝ) : logisticSig t = (1 + Real.exp (-t))⁻¹ := by rfl

private lemma logisticSig_pos (t : ℝ) : 0 < logisticSig t := by rw [logisticSig_apply]; positivity
private lemma logisticSig_lt_one (t : ℝ) : logisticSig t < 1 := by
  rw [logisticSig_apply]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t)])
private lemma logisticSig_deriv1 (t : ℝ) :
    HasDerivAt logisticSig (logisticSig t * (1 - logisticSig t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp).const_add 1
  have hne : 1 + Real.exp (-t) ≠ 0 := by positivity
  rw [logisticSig_def]
  convert h1.inv hne using 1; dsimp only; field_simp [hne]; ring
private lemma abs_logisticSig_deriv1_le (t : ℝ) :
    |logisticSig t * (1 - logisticSig t)| ≤ 1 / 4 := by
  rw [abs_of_nonneg (mul_nonneg (logisticSig_pos t).le (sub_nonneg.2 (logisticSig_lt_one t).le))]
  nlinarith [sq_nonneg (logisticSig t - 1 / 2)]
private lemma abs_smul_proj0 (c : ℝ) :
    |((c • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
      (EuclideanSpace.single 0 1))| = |c| := by
  have h0 : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (EuclideanSpace.single 0 1) = 1 := by simp [EuclideanSpace.single]
  rw [smul_apply, smul_eq_mul, h0, mul_one]

/-- Concrete non-degenerate 2-atom logistic softmax risk objective instantiating
`BetaSmoothCatSpec` on `EuclideanSpace ℝ (Fin 1)` with `Z = ![20, 60]`. -/
def logisticSoftmaxBetaSmoothSpec :
    BetaSmoothCatSpec 1 2 Unit Empty (fun j : Fin 2 ↦ if j = 0 then (20 : ℝ) else 60) :=
  { p := fun θ j ↦ if j = 0 then 1 - logisticSig (θ 0) else logisticSig (θ 0)
    dp := fun θ j ↦ ((if j = 0 then (-1 : ℝ) else 1) *
      (logisticSig (θ 0) * (1 - logisticSig (θ 0)))) • EuclideanSpace.proj (0 : Fin 1)
    ddp := fun θ j _ ↦ ((if j = 0 then (-1 : ℝ) else 1) *
      (logisticSig (θ 0) * (1 - logisticSig (θ 0)) * (1 - 2 * logisticSig (θ 0)))) •
      EuclideanSpace.proj (0 : Fin 1)
    ξ := fun _ _ ↦ 1, dξ := fun _ _ ↦ 0, lamF := fun _ ↦ 20, dlamF := fun _ ↦ 0
    lamE := fun θ _ ↦ logisticSig (θ 0) * 40
    dlamE := fun θ _ ↦ (logisticSig (θ 0) * (1 - logisticSig (θ 0)) * 40) •
      EuclideanSpace.proj (0 : Fin 1)
    lamI := fun _ ↦ Empty.elim, dlamI := fun _ ↦ Empty.elim, eqCon := fun _ ξ _ ↦ ξ 1 - 1
    gradEq := fun _ _ ↦ 0, hessEq := fun _ _ _ ↦ 0, ineqCon := fun i ↦ Empty.elim i
    gradIneq := fun _ i ↦ Empty.elim i, hessIneq := fun _ i ↦ Empty.elim i
    CP1 := 1, CP2 := 1, Cxi0 := 1, Cxi1 := 0, Clam0 := 40, Clam1 := 40
    Cg1 := 0, Cg2 := 0, Ch1 := 0, Ch2 := 0
    CP1_nonneg := zero_le_one, CP2_nonneg := zero_le_one, Cxi0_nonneg := zero_le_one
    Cxi1_nonneg := le_rfl, Clam0_nonneg := by norm_num, Clam1_nonneg := by norm_num
    Cg1_nonneg := le_rfl, Cg2_nonneg := le_rfl, Ch1_nonneg := le_rfl, Ch2_nonneg := le_rfl
    saddle := fun θ ↦ by
      rw [isFinRiskLagrangianSaddle_iff]
      refine ⟨fun _ ↦ zero_le_one, fun i ↦ Empty.elim i, fun ξ' _ ↦ le_of_eq ?_,
        fun _ _ _ _ ↦ le_of_eq ?_⟩ <;>
      · simp only [finRiskLagrangian_apply, Fintype.sum_unique, Fintype.sum_empty, sub_zero,
          Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, sub_self, mul_zero]
        ring
    hasFDerivAt_p := fun θ j ↦ by
      have hd := (logisticSig_deriv1 (θ 0)).comp_hasFDerivAt θ
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      fin_cases j
      · refine ((hasFDerivAt_const (1 : ℝ) θ).sub hd).congr_fderiv ?_; ext v; simp
      · refine hd.congr_fderiv ?_; ext v; simp
    hasFDerivAt_dp := fun θ j r ↦ by
      have hr : r = 0 := Subsingleton.elim r 0; subst hr; have h1 := logisticSig_deriv1 (θ 0)
      have hd := (h1.mul (h1.const_sub 1)).comp_hasFDerivAt θ
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      simp_rw [smul_apply, smul_eq_mul, show (EuclideanSpace.proj 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (EuclideanSpace.single 0 1) = 1 from
        by simp [EuclideanSpace.single], mul_one]
      exact (hd.const_mul _).congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
    hasFDerivAt_ξ := fun θ _ ↦ hasFDerivAt_const (1 : ℝ) θ
    hasFDerivAt_lamF := fun θ ↦ hasFDerivAt_const (20 : ℝ) θ
    hasFDerivAt_lamE := fun θ _ ↦ by
      have hd := (logisticSig_deriv1 (θ 0)).comp_hasFDerivAt θ
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      exact (hd.mul_const 40).congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
    hasFDerivAt_lamI := fun _ i ↦ Empty.elim i
    hasFDerivAt_eqCon_fixed := fun θ₀ _ ↦ hasFDerivAt_const _ θ₀
    hasFDerivAt_ineqCon_fixed := fun _ i ↦ Empty.elim i, eqCon_rem := fun _ _ ↦ by simp
    ineqCon_rem := fun _ i ↦ Empty.elim i, hasFDerivAt_gradEq := fun θ _ _ ↦ hasFDerivAt_const _ θ
    hasFDerivAt_gradIneq := fun _ i ↦ Empty.elim i
    dp_bound := fun θ j r ↦ by
      have hr : r = 0 := Subsingleton.elim r 0; subst hr; rw [abs_smul_proj0, abs_mul]
      have hs : |(if j = 0 then (-1 : ℝ) else 1)| = 1 := by fin_cases j <;> norm_num
      rw [hs, one_mul]; linarith [abs_logisticSig_deriv1_le (θ 0)]
    ddp_bound := fun θ j r ↦ by
      have hr : r = 0 := Subsingleton.elim r 0; subst hr
      rw [Fin.sum_univ_one, abs_smul_proj0, abs_mul, abs_mul]
      have hs : |(if j = 0 then (-1 : ℝ) else 1)| = 1 := by fin_cases j <;> norm_num
      have h2 : |1 - 2 * logisticSig (θ 0)| ≤ 1 :=
        abs_le.2 ⟨by linarith [logisticSig_lt_one (θ 0)], by linarith [logisticSig_pos (θ 0)]⟩
      rw [hs, one_mul]
      nlinarith [abs_logisticSig_deriv1_le (θ 0), abs_nonneg (1 - 2 * logisticSig (θ 0))]
    ξ_bound := fun _ _ ↦ by norm_num, dξ_bound := fun _ _ _ ↦ by simp
    lamF_bound := fun _ ↦ by norm_num
    lamE_bound := fun θ _ ↦ by
      rw [abs_of_nonneg (mul_nonneg (logisticSig_pos (θ 0)).le (by norm_num))]
      nlinarith [logisticSig_lt_one (θ 0)]
    lamI_bound := fun _ i ↦ Empty.elim i, dlamF_bound := fun _ _ ↦ by simp
    dlamE_bound := fun θ _ r ↦ by
      have hr : r = 0 := Subsingleton.elim r 0; subst hr
      rw [abs_smul_proj0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)]
      nlinarith [abs_logisticSig_deriv1_le (θ 0)]
    dlamI_bound := fun _ i ↦ Empty.elim i, gradEq_bound := fun _ _ _ ↦ by simp
    hessEq_bound := fun _ _ _ ↦ by simp, gradIneq_bound := fun _ i ↦ Empty.elim i
    hessIneq_bound := fun _ i ↦ Empty.elim i }

/-- Non-degenerate 2-atom logistic softmax risk objective satisfies `TauCeti.HasLipschitzGrad`. -/
theorem logisticSoftmaxRisk_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (betaSmoothBound logisticSoftmaxBetaSmoothSpec)
      (discreteStaticRiskObj logisticSoftmaxBetaSmoothSpec)
      (discreteStaticRiskGrad logisticSoftmaxBetaSmoothSpec) ∧
      (∀ θ, discreteStaticRiskObj logisticSoftmaxBetaSmoothSpec θ =
        (1 - logisticSig (θ 0)) * 20 + logisticSig (θ 0) * 60) :=
  ⟨discreteStaticRisk_hasLipschitzGrad logisticSoftmaxBetaSmoothSpec, fun θ ↦ by
    simp [discreteStaticRiskObj, logisticSoftmaxBetaSmoothSpec, Fin.sum_univ_two]⟩

end DiscreteStaticRiskBetaSmooth

/-! ### 3. Strict `(1 - α)`-Quantile Separation and CVaR `β`-Smoothness -/

section CVaRBetaSmooth

/-- Strict `u`-quantile separation predicate (generalizing `assumption:AlphaQuantile`,
`root.tex:559-564`, where `u = 1 - α`). -/
def IsStrictAlphaQuantile {N : ℕ} (p : Fin N → ℝ) (u : ℝ) (j : Fin N) : Prop :=
  (∑ i : Fin N, if i < j then p i else 0) < u ∧ u < (∑ i : Fin N, if i ≤ j then p i else 0)
lemma isStrictAlphaQuantile_def {N : ℕ} (p : Fin N → ℝ) (u : ℝ) (j : Fin N) :
    IsStrictAlphaQuantile p u j = ((∑ i : Fin N, if i < j then p i else 0) < u ∧
      u < (∑ i : Fin N, if i ≤ j then p i else 0)) := by rfl
@[simp, grind =] lemma isStrictAlphaQuantile_iff {N : ℕ} {p : Fin N → ℝ} {u : ℝ} {j : Fin N} :
    IsStrictAlphaQuantile p u j ↔ (∑ i : Fin N, if i < j then p i else 0) < u ∧
      u < (∑ i : Fin N, if i ≤ j then p i else 0) := by rfl

/-- Strict quantile separation margin `ε_u = min (F_j - u, u - F_{j-1})`. -/
def quantileMargin {N : ℕ} (p : Fin N → ℝ) (u : ℝ) (j : Fin N) : ℝ :=
  min ((∑ i : Fin N, if i ≤ j then p i else 0) - u) (u - ∑ i : Fin N, if i < j then p i else 0)
lemma quantileMargin_def {N : ℕ} (p : Fin N → ℝ) (u : ℝ) (j : Fin N) :
    quantileMargin p u j = min ((∑ i : Fin N, if i ≤ j then p i else 0) - u)
      (u - ∑ i : Fin N, if i < j then p i else 0) := by rfl
@[simp, grind =] lemma quantileMargin_apply {N : ℕ} (p : Fin N → ℝ) (u : ℝ) (j : Fin N) :
    quantileMargin p u j = min ((∑ i : Fin N, if i ≤ j then p i else 0) - u)
      (u - ∑ i : Fin N, if i < j then p i else 0) := by rfl

lemma isStrictAlphaQuantile_iff_quantileMargin_pos {N : ℕ} {p : Fin N → ℝ} {u : ℝ} {j : Fin N} :
    IsStrictAlphaQuantile p u j ↔ 0 < quantileMargin p u j := by
  simp only [isStrictAlphaQuantile_iff, quantileMargin_apply, lt_min_iff, sub_pos]; exact and_comm

/-- Upper-tail CVaR `(1 - α)`-quantile separation (`assumption:AlphaQuantile`, `root.tex:559-564`,
`IsStrictAlphaQuantile p (1 - α) j`). -/
def IsStrictUpperQuantileSep {N : ℕ} (p : Fin N → ℝ) (α : ℝ) (j : Fin N) : Prop :=
  IsStrictAlphaQuantile p (1 - α) j
lemma isStrictUpperQuantileSep_def {N : ℕ} (p : Fin N → ℝ) (α : ℝ) (j : Fin N) :
    IsStrictUpperQuantileSep p α j = IsStrictAlphaQuantile p (1 - α) j := by rfl
@[simp, grind =] lemma isStrictUpperQuantileSep_iff {N : ℕ} {p : Fin N → ℝ} {α : ℝ} {j : Fin N} :
    IsStrictUpperQuantileSep p α j ↔ IsStrictAlphaQuantile p (1 - α) j := by rfl

/-- Under strict `u`-quantile separation at `j` and strictly increasing `z`, `finVaR p u z = z j`.
-/
theorem finVaR_eq_of_isStrictAlphaQuantile {N : ℕ} {p z : Fin N → ℝ} (hz : StrictMono z)
    (hp : IsProbDist p) {u : ℝ} (_hu : u ∈ Ioo (0 : ℝ) 1) {j : Fin N}
    (hj : IsStrictAlphaQuantile p u j) : finVaR p u z = z j := by
  rw [finVaR_def, show {η : ℝ | u ≤ finCdf p z η} = Set.Ici (z j) from by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_Ici, finCdf_apply]; constructor
    · intro hle; by_contra! hlt
      have hsub : ∑ i : Fin N, {i | z i ≤ η}.indicator p i ≤
          ∑ i : Fin N, if i < j then p i else 0 := Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : z i ≤ η
        · rw [Set.indicator_of_mem hi, ite_eq_left_iff.mpr fun h ↦
            absurd (hz.lt_iff_lt.mp (hi.trans_lt hlt)) h]
        · rw [Set.indicator_of_notMem hi]; split_ifs <;> [exact hp.nonneg i; exact le_rfl]
      linarith [hj.1]
    · intro hzj
      have hsup : ∑ i : Fin N, (if i ≤ j then p i else 0) ≤
          ∑ i : Fin N, {i | z i ≤ η}.indicator p i := Finset.sum_le_sum fun i _ ↦ by
        by_cases hij : i ≤ j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
            Set.indicator_of_mem ((hz.monotone hij).trans hzj)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          exact Set.indicator_nonneg (fun _ _ ↦ hp.nonneg _) _
      linarith [hj.2.le], csInf_Ici]

/-- **Topological constancy of strict `u`-quantile index** on any preconnected space. -/
theorem isStrictAlphaQuantile_const_of_continuous {Θ : Type*} [TopologicalSpace Θ]
    [PreconnectedSpace Θ] [Nonempty Θ] {N : ℕ} {p : Θ → Fin N → ℝ} (hp_cont : Continuous p)
    (hp_nn : ∀ θ i, 0 ≤ p θ i) {u : ℝ}
    (hsep : ∀ θ, ∃ j : Fin N, IsStrictAlphaQuantile (p θ) u j) :
    ∃ j₀ : Fin N, ∀ θ, IsStrictAlphaQuantile (p θ) u j₀ := by
  let θ₀ : Θ := Classical.arbitrary Θ; obtain ⟨j₀, hj₀⟩ := hsep θ₀
  let U : Fin N → Set Θ := fun j ↦ {θ : Θ | IsStrictAlphaQuantile (p θ) u j}
  have hsum : ∀ s : Finset (Fin N), Continuous fun θ : Θ ↦ ∑ i ∈ s, p θ i := fun s ↦ by
    classical induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]; exact ((continuous_apply a).comp hp_cont).add ih
  have hopen : ∀ j : Fin N, IsOpen (U j) := fun j ↦ by
    have h1 : (fun θ : Θ ↦ ∑ i : Fin N, if i < j then p θ i else 0) =
        fun θ ↦ ∑ i ∈ Finset.univ.filter (· < j), p θ i := by ext θ; rw [Finset.sum_filter]
    have h2 : (fun θ : Θ ↦ ∑ i : Fin N, if i ≤ j then p θ i else 0) =
        fun θ ↦ ∑ i ∈ Finset.univ.filter (· ≤ j), p θ i := by ext θ; rw [Finset.sum_filter]
    exact (isOpen_lt (h1 ▸ hsum _) continuous_const).inter
      (isOpen_lt continuous_const (h2 ▸ hsum _))
  have hdisj : ∀ j : Fin N, j ≠ j₀ → Disjoint (U j₀) (U j) := fun j hne ↦
    Set.disjoint_left.mpr fun θ h0 hj ↦ by
      have hle : ∀ a b : Fin N, a < b → (∑ i : Fin N, if i ≤ a then p θ i else 0) ≤
          ∑ i : Fin N, if i < b then p θ i else 0 := fun a b hab ↦
        Finset.sum_le_sum fun i _ ↦ by
          split_ifs <;> [exact le_rfl; omega; exact hp_nn θ i; exact le_rfl]
      rcases lt_or_gt_of_ne hne with h | h <;> linarith [hle _ _ h, hj.1, hj.2, h0.1, h0.2]
  have huniv : U j₀ = Set.univ := IsClopen.eq_univ ⟨by
    rw [← isOpen_compl_iff, show (U j₀)ᶜ = ⋃ j ∈ {j : Fin N | j ≠ j₀}, U j from by
      ext θ; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hn ↦ let ⟨j, hj⟩ := hsep θ; ⟨j, fun he ↦ hn (he ▸ hj), hj⟩,
        fun ⟨j, hne, hj⟩ h0 ↦ (Set.disjoint_left.mp (hdisj j hne)) h0 hj⟩]
    exact isOpen_biUnion fun j _ ↦ hopen j, hopen j₀⟩ ⟨θ₀, hj₀⟩
  exact ⟨j₀, fun θ ↦ (huniv.symm ▸ Set.mem_univ θ : θ ∈ U j₀)⟩

/-- Canonical CVaR gradient vector `∇_θ ρ_CVaR(Z_N(θ); α)` (`eq:CVaR_Grad`, `root.tex:466-469`).
-/
def cvarFinGrad {d N : ℕ}
    (dp : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (z : Fin N → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let q := finVaR (p θ) (1 - α) z
  euclideanGrad (α⁻¹ • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ q < z i), (z i - q) • dp θ i)
lemma cvarFinGrad_def {d N : ℕ}
    (dp : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (z : Fin N → ℝ) (α : ℝ) :
    cvarFinGrad dp p z α = fun θ ↦ let q := finVaR (p θ) (1 - α) z
      euclideanGrad (α⁻¹ • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ q < z i),
        (z i - q) • dp θ i) := by rfl
@[simp, grind =] lemma cvarFinGrad_apply {d N : ℕ}
    (dp : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (z : Fin N → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    cvarFinGrad dp p z α θ = let q := finVaR (p θ) (1 - α) z
      euclideanGrad (α⁻¹ • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ q < z i),
        (z i - q) • dp θ i) := by rfl

private lemma clm_euclidean_eq_sum_smul_proj {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    L = ∑ r : Fin d, L (EuclideanSpace.single r 1) •
      (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  conv_lhs => rw [euclideanSpace_eq_sum_smul_single v, map_sum L]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma hessian_single_symm {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {ddf : EuclideanSpace ℝ (Fin d) → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hf : ∀ θ, HasFDerivAt f (df θ) θ)
    (hdf : ∀ θ r, HasFDerivAt (fun θ' ↦ df θ' (EuclideanSpace.single r 1)) (ddf θ r) θ)
    (θ : EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    ddf θ r (EuclideanSpace.single s 1) = ddf θ s (EuclideanSpace.single r 1) := by
  let H : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    ∑ t : Fin d, (ddf θ t).smulRight
      (EuclideanSpace.proj t : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hdf_eq : df = fun θ' ↦ ∑ t : Fin d, df θ' (EuclideanSpace.single t 1) •
      (EuclideanSpace.proj t : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    funext fun θ' ↦ clm_euclidean_eq_sum_smul_proj (df θ')
  have hH_deriv : HasFDerivAt df H θ := by
    rw [hdf_eq]
    exact HasFDerivAt.fun_sum fun t _ ↦
      (hdf θ t).smul_const (EuclideanSpace.proj t : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hH_eval : ∀ u w : Fin d,
      H (EuclideanSpace.single u 1) (EuclideanSpace.single w 1) =
        ddf θ w (EuclideanSpace.single u 1) := fun u w ↦ by
    dsimp only [H]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, PiLp.proj_apply]
    rw [Finset.sum_eq_single w]
    · rw [PiLp.single_eq_same, mul_one]
    · intro t _ htw; rw [PiLp.single_eq_of_ne 2 htw, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ w) hmem
  have hsymm := second_derivative_symmetric hf hH_deriv
    (EuclideanSpace.single s 1) (EuclideanSpace.single r 1)
  rw [hH_eval s r, hH_eval r s] at hsymm
  exact hsymm

/-- **`lemma:CVaRSmooth` (`root.tex:568-571, 1034-1054`)**:
under `IsStrictUpperQuantileSep` (`assumption:AlphaQuantile`) and uniform second-order bound `CP2`
(`assumption:bounded-derivative`), `θ ↦ finUpperTailCVaR (p θ) α (gridNode zMin zMax N)` is
`β`-smooth with `β = (N : ℝ) * α⁻¹ * (zMax - zMin) * CP2` (`root.tex:1053`). -/
theorem cvar_hasLipschitzGrad_of_strictUpperQuantile {d N : ℕ} (hN : 2 ≤ N)
    {zMin zMax α CP2 : ℝ} (hz : zMin < zMax) (hα : α ∈ Ioo (0 : ℝ) 1) (hCP2 : 0 ≤ CP2)
    {p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ}
    {dp : EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {ddp : EuclideanSpace ℝ (Fin d) → Fin N → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hp_wt : ∀ θ, IsWeightVec (p θ))
    (hp_deriv : ∀ θ j, HasFDerivAt (fun θ' ↦ p θ' j) (dp θ j) θ)
    (hddp_deriv :
      ∀ θ j r, HasFDerivAt (fun θ' ↦ dp θ' j (EuclideanSpace.single r 1)) (ddp θ j r) θ)
    (hddp_bd : ∀ θ j r, ∑ s : Fin d, |ddp θ j r (EuclideanSpace.single s 1)| ≤ CP2)
    (hsep : ∀ θ, ∃ j : Fin N, IsStrictUpperQuantileSep (p θ) α j) :
    let _ : NeZero N := ⟨by omega⟩
    TauCeti.HasLipschitzGrad ((N : ℝ) * α⁻¹ * (zMax - zMin) * CP2)
      (fun θ ↦ finUpperTailCVaR (p θ) α (gridNode zMin zMax N))
      (cvarFinGrad dp p (gridNode zMin zMax N) α) := by
  let _ : NeZero N := ⟨by omega⟩; let z := gridNode zMin zMax N
  obtain ⟨j₀, hj₀⟩ := isStrictAlphaQuantile_const_of_continuous
    (continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun θ ↦ (hp_deriv θ j).continuousAt)
    (fun θ i ↦ (hp_wt θ).nonneg i) hsep
  have hvar : ∀ θ, finVaR (p θ) (1 - α) z = z j₀ := fun θ ↦ finVaR_eq_of_isStrictAlphaQuantile
    (strictMono_gridNode hN hz) (isProbDist_iff.mpr ⟨(hp_wt θ).nonneg, (hp_wt θ).sum_eq_one⟩)
    ⟨sub_pos.2 hα.2, sub_lt_self 1 hα.1⟩ (hj₀ θ)
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ z j₀ < z i
  let dgr : EuclideanSpace ℝ (Fin d) → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun θ r ↦ α⁻¹ • ∑ i ∈ S, (z i - z j₀) • ddp θ i r
  have hB_nn : 0 ≤ (N : ℝ) * α⁻¹ * (zMax - zMin) * CP2 := by
    have := hα.1.le; have := (sub_pos.2 hz).le; positivity
  refine hasLipschitzGrad_of_coord_fderiv_symmetric_row_l1_le (dgr := dgr) hB_nn ?_ ?_ ?_ ?_
  · intro θ; rw [cvarFinGrad_apply, innerSL_euclideanGrad]
    exact hasFDerivAt_finUpperTailCVaR z hα (Eventually.of_forall fun θ' ↦
      isProbDist_iff.mpr ⟨(hp_wt θ').nonneg, (hp_wt θ').sum_eq_one⟩)
      (hp_deriv θ) (Eventually.of_forall fun θ' ↦ by rw [hvar θ', hvar θ])
  · intro θ r
    rw [show (fun θ' ↦ cvarFinGrad dp p z α θ' r) =
        fun θ' ↦ α⁻¹ * ∑ i ∈ S, (z i - z j₀) * dp θ' i (EuclideanSpace.single r 1) from by
      ext θ'; simp only [cvarFinGrad_apply, euclideanGrad_apply, hvar θ', S, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]]
    exact (HasFDerivAt.fun_sum fun i _ ↦ (hddp_deriv θ i r).const_mul (z i - z j₀)).const_mul α⁻¹
  · intro θ r s
    have hp_symm : ∀ i : Fin N,
        ddp θ i r (EuclideanSpace.single s 1) = ddp θ i s (EuclideanSpace.single r 1) :=
      fun i ↦ hessian_single_symm (fun θ' ↦ hp_deriv θ' i)
        (fun θ' t ↦ hddp_deriv θ' i t) θ r s
    dsimp only [dgr]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    exact congrArg (α⁻¹ * ·)
      (Finset.sum_congr rfl fun i _ ↦ congrArg ((z i - z j₀) * ·) (hp_symm i))
  · intro θ r
    have hpt : ∀ s : Fin d, |dgr θ r (EuclideanSpace.single s 1)| ≤
        α⁻¹ * ∑ i ∈ S, (zMax - zMin) * |ddp θ i r (EuclideanSpace.single s 1)| := fun s ↦ by
      dsimp only [dgr]; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        abs_mul, abs_of_pos (inv_pos.mpr hα.1)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr hα.1.le)
      have hi := gridNode_mem_Icc hN hz.le i; have hj := gridNode_mem_Icc hN hz.le j₀
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩) (abs_nonneg _)
    calc ∑ s : Fin d, |dgr θ r (EuclideanSpace.single s 1)|
        ≤ α⁻¹ * ∑ i ∈ S, (zMax - zMin) * ∑ s : Fin d, |ddp θ i r (EuclideanSpace.single s 1)| :=
          (Finset.sum_le_sum fun s _ ↦ hpt s).trans_eq (by
            rw [← Finset.mul_sum, Finset.sum_comm]
            exact congrArg (α⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm))
      _ ≤ (S.card : ℝ) * α⁻¹ * (zMax - zMin) * CP2 :=
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (hddp_bd θ i r) (sub_pos.2 hz).le) (inv_nonneg.mpr hα.1.le)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
      _ ≤ (N : ℝ) * α⁻¹ * (zMax - zMin) * CP2 := by
          have hcard : (S.card : ℝ) ≤ N := by
            exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin N))
          have hα0 := (inv_pos.mpr hα.1).le; have _hz0 := (sub_pos.2 hz).le; gcongr

end CVaRBetaSmooth

/-! ### 4. Inexact Smooth Gradient Descent Convergence (`lemma:ConvergenceWithError`) -/

section InexactDescentConvergence

/-- Average squared gradient norm bound (`lemma:ConvergenceWithError`, `root.tex:1058-1099`). -/
theorem inexactGrad_avg_sq_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β η C fStar : ℝ} {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad β f g) (hβ : 0 < β)
    (hη : η = β⁻¹) {e x : ℕ → E} {T : ℕ} (hT : 0 < T) (hfStar : ∀ u : E, fStar ≤ f u)
    (he : ∀ t < T, ‖e t‖ ≤ C) (hx : ∀ t < T, x (t + 1) = x t - η • (g (x t) + e t)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 * β * (f (x 0) - fStar) / T + C ^ 2 :=
  Optimization.avg_sq_norm_grad_le_of_inexactGrad h hβ hT hfStar he
    (by simpa only [hη] using hx)

/-- Minimum iterate squared gradient norm bound (`lemma:ConvergenceWithError`,
`root.tex:1058-1099`). -/
theorem inexactGrad_exists_sq_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β η C fStar : ℝ} {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad β f g) (hβ : 0 < β)
    (hη : η = β⁻¹) {e x : ℕ → E} {T : ℕ} (hT : 0 < T) (hfStar : ∀ u : E, fStar ≤ f u)
    (he : ∀ t < T, ‖e t‖ ≤ C) (hx : ∀ t < T, x (t + 1) = x t - η • (g (x t) + e t)) :
    ∃ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 * β * (f (x 0) - fStar) / T + C ^ 2 :=
  Optimization.exists_sq_norm_grad_le_of_inexactGrad h hβ hT hfStar he
    (by simpa only [hη] using hx)

end InexactDescentConvergence

/-! ### 5. Projection Error Lemma (`lem:projection-error`) and `corollary:AlphaQuantileCorollary` -/

section ProjectionErrorAndAlphaQuantile

/-- Auxiliary width parameter `β = max (cMax - zMin) (zMax - cMin)` (`lem:projection-error`,
`root.tex:1103, 1144`). -/
def projErrorBeta (zMin zMax cMin cMax : ℝ) : ℝ := max (cMax - zMin) (zMax - cMin)
/-- Maximum return-support magnitude `μ = max |zMax| |zMin|` (`lem:projection-error`,
`root.tex:1103, 1144`). -/
def projErrorMu (zMin zMax : ℝ) : ℝ := max |zMax| |zMin|
/-- Error amplification coefficient `δ_Π` (`lem:projection-error`, `root.tex:1109, 1152`). -/
def projErrorAmp (zMin zMax cMin cMax γ : ℝ) (N : ℕ) : ℝ :=
  2 * (γ + 1) * (projErrorBeta zMin zMax cMin cMax + γ * projErrorMu zMin zMax) * ((N : ℝ) - 1) /
    (γ * (zMax - zMin))
/-- Cumulative-CDF error envelope `C(N, k) = √((N / (zMax - zMin)) * γ^k * δ₀)`
(`lem:projection-error`, `root.tex:1109, 1123`). -/
def projErrorC (N : ℕ) (zMin zMax γ δ₀ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (((N : ℝ) / (zMax - zMin)) * γ ^ k * δ₀)

lemma projErrorBeta_def (zMin zMax cMin cMax : ℝ) :
    projErrorBeta zMin zMax cMin cMax = max (cMax - zMin) (zMax - cMin) := by rfl
lemma projErrorMu_def (zMin zMax : ℝ) : projErrorMu zMin zMax = max |zMax| |zMin| := by rfl
lemma projErrorAmp_def (zMin zMax cMin cMax γ : ℝ) (N : ℕ) :
    projErrorAmp zMin zMax cMin cMax γ N = 2 * (γ + 1) *
      (projErrorBeta zMin zMax cMin cMax + γ * projErrorMu zMin zMax) * ((N : ℝ) - 1) /
      (γ * (zMax - zMin)) := by rfl
lemma projErrorC_def (N : ℕ) (zMin zMax γ δ₀ : ℝ) (k : ℕ) :
    projErrorC N zMin zMax γ δ₀ k = Real.sqrt (((N : ℝ) / (zMax - zMin)) * γ ^ k * δ₀) := by rfl

/-- Lower bound `max N 2 ≤ δ_Π` for the unconditional `lem:projection-error` bound
(`root.tex:1102-1165`). -/
lemma nat_le_projErrorAmp {zMin zMax cMin cMax γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : cMin ≤ cMax) :
    (N : ℝ) ≤ projErrorAmp zMin zMax cMin cMax γ N ∧
      2 ≤ projErrorAmp zMin zMax cMin cMax γ N := by
  have hz_pos : 0 < zMax - zMin := sub_pos.2 hz
  have hN_real : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ : (zMax - zMin) / 2 ≤ projErrorBeta zMin zMax cMin cMax := by
    dsimp only [projErrorBeta]
    linarith [le_max_left (cMax - zMin) (zMax - cMin), le_max_right (cMax - zMin) (zMax - cMin)]
  have h1 : (zMax - zMin) / 2 ≤ projErrorBeta zMin zMax cMin cMax + γ * projErrorMu zMin zMax :=
    by
      dsimp only [projErrorMu]
      linarith [mul_nonneg hγ0.le (le_trans (abs_nonneg _) (le_max_left |zMax| |zMin|))]
  have hlower : 2 * ((N : ℝ) - 1) ≤ projErrorAmp zMin zMax cMin cMax γ N := by
    refine (le_div_iff₀ (mul_pos hγ0 hz_pos)).mpr (le_trans ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) (by linarith)))
    rw [show 2 * (γ + 1) * ((zMax - zMin) / 2) * ((N : ℝ) - 1) =
        (γ + 1) * ((N : ℝ) - 1) * (zMax - zMin) by ring]
    nlinarith [mul_pos hz_pos (by linarith : (0 : ℝ) < (N : ℝ) - 1), hγ1]
  exact ⟨by linarith, by linarith⟩

/-- Euclidean Cramér prefix norm bound (`lem:projection-error`, `root.tex:1119-1124`). -/
private lemma norm_catPartialSumVec_sub_le_projErrorC {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {pk pInf : Fin N → ℝ} (hpk : IsWeightVec pk) (hpInf : IsWeightVec pInf)
    {γ δ₀ : ℝ} {k : ℕ}
    (hcram : cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf) ≤ γ ^ k * δ₀) :
    ‖catPartialSumVec N (pk - pInf)‖ ≤ projErrorC N zMin zMax γ δ₀ k := by
  rw [cramerDistSq_finiteProbMeasure_gridNode_eq hN hz hpk hpInf, gridSpacing_def] at hcram
  have hz_pos : 0 < zMax - zMin := sub_pos.2 hz
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsp_pos : 0 < (zMax - zMin) / ((N : ℝ) - 1) := div_pos hz_pos hN1_pos
  have hdiv : ‖catPartialSumVec N (pk - pInf)‖ ^ 2 ≤
      ((N : ℝ) - 1) / (zMax - zMin) * (γ ^ k * δ₀) := by
    convert (le_div_iff₀' hsp_pos).2 hcram using 1; field_simp [hz_pos.ne', hN1_pos.ne']
  have hnn : 0 ≤ γ ^ k * δ₀ := by
    have : 0 ≤ (zMax - zMin) / ((N : ℝ) - 1) * ‖catPartialSumVec N (pk - pInf)‖ ^ 2 :=
      mul_nonneg hsp_pos.le (sq_nonneg _)
    linarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (hdiv.trans
    ((by gcongr; linarith : ((N : ℝ) - 1) / (zMax - zMin) * (γ ^ k * δ₀) ≤
      (N : ℝ) / (zMax - zMin) * (γ ^ k * δ₀)).trans_eq (by ring))))

/-- **CDF prefix error bound (`lem:projection-error`, `eq:CDF`, `root.tex:1122-1124`)**. -/
theorem cramerDistSq_cdf_prefix_sub_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {pk pInf : Fin N → ℝ} (hpk : IsWeightVec pk) (hpInf : IsWeightVec pInf) {γ δ₀ : ℝ} {k : ℕ}
    (hcram : cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf) ≤ γ ^ k * δ₀) (j : Fin N) :
    |∑ i : Fin N, if i ≤ j then pk i - pInf i else 0| ≤ projErrorC N zMin zMax γ δ₀ k := by
  by_cases hj : j.1 + 1 = N
  · have hall : ∀ i : Fin N, (if i ≤ j then pk i - pInf i else 0) = pk i - pInf i := fun i ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Fin.le_def.mpr (by omega)) h
    simp_rw [hall, Finset.sum_sub_distrib, hpk.sum_eq_one, hpInf.sum_eq_one, sub_self, abs_zero]
    exact Real.sqrt_nonneg _
  · have hcoord := PiLp.norm_apply_le (catPartialSumVec N (pk - pInf)) ⟨j.1, by omega⟩
    rw [catPartialSumVec_apply, Real.norm_eq_abs] at hcoord
    exact hcoord.trans (norm_catPartialSumVec_sub_le_projErrorC hN hz hpk hpInf hcram)

/-- **Pointwise probability-mass bound (`lem:projection-error`, `root.tex:1126-1128`)**:
`|pInf j - pk j| ≤ 2 * C(N, k)`. -/
theorem weight_sub_abs_le_two_mul_projErrorC {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {pk pInf : Fin N → ℝ} (hpk : IsWeightVec pk) (hpInf : IsWeightVec pInf)
    {γ δ₀ : ℝ} {k : ℕ}
    (hcram : cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf) ≤ γ ^ k * δ₀) (j : Fin N) :
    |pInf j - pk j| ≤ 2 * projErrorC N zMin zMax γ δ₀ k := by
  rw [abs_sub_comm]
  exact (abs_le_two_mul_norm_catPartialSumVec (by
    simp [Finset.sum_sub_distrib, hpk.sum_eq_one, hpInf.sum_eq_one]) j).trans
    (mul_le_mul_of_nonneg_left (norm_catPartialSumVec_sub_le_projErrorC hN hz hpk hpInf hcram)
      (by norm_num))

/-- **Invariant-interval row-sum bound (`lem:projection-error`, `root.tex:1130-1133`)**: when
`[c + γ zMin, c + γ zMax] ⊆ [zMin, zMax]` and `0 < γ`, every column `i` receives total projection
weight at most `2 * (γ + 1) / γ`. -/
theorem sum_gridProjPointWeight_le_of_invariant_interval {zMin zMax c γ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (hγ : 0 < γ)
    (hc1 : zMin ≤ c + γ * zMin) (hc2 : c + γ * zMax ≤ zMax) (i : Fin N) :
    ∑ j : Fin N, gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N j) i ≤
      2 * (γ + 1) / γ := by
  let h := gridSpacing zMin zMax N; let z := gridNode zMin zMax N
  let y : Fin N → ℝ := fun j ↦ c + γ * z j; have hsp : 0 < h := gridSpacing_pos hN hz
  have hy_mem : ∀ j : Fin N, y j ∈ Icc zMin zMax := fun j ↦ by
    have hj := gridNode_mem_Icc hN hz.le j
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hj.1 hγ.le],
      by linarith [mul_le_mul_of_nonneg_left hj.2 hγ.le]⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ z i - h < y j ∧ y j < z i + h
  have hzero : ∀ j ∉ S, gridProjPointWeight zMin zMax N (y j) i = 0 := fun j hjS ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hjS
    rw [gridProjPointWeight_apply]; dsimp only; split_ifs with hN1 hi0 hi1
    · omega
    · have hzi : z i = zMin :=
        (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ gridNode_zero zMin zMax (by omega)
      have hdiv : 1 ≤ (y j - z i) / h :=
        (one_le_div hsp).2 (by linarith [hjS (by linarith [(hy_mem j).1, hzi])])
      rw [max_eq_right (by linarith), min_eq_right zero_le_one]
    · have hzi : z i = zMax :=
        (Fin.ext (by simp; omega) : i = ⟨N - 1, by omega⟩) ▸ gridNode_last zMin zMax hN
      have hle : y j ≤ z i - h := by by_contra! hgt; linarith [hjS hgt, (hy_mem j).2, hzi]
      have hdiv : 1 ≤ (z i - y j) / h := (one_le_div hsp).2 (by linarith)
      rw [max_eq_right (by linarith), min_eq_right zero_le_one]
    · have hdiv : 1 ≤ |y j - z i| / h := by
        rw [one_le_div hsp]; by_cases hlt : z i - h < y j
        · rw [abs_of_nonneg (by linarith [hjS hlt])]; linarith [hjS hlt]
        · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      rw [max_eq_right (by linarith)]
  have hcard : (S.card : ℝ) ≤ 2 * (γ + 1) / γ := by
    by_cases hSne : S.Nonempty
    · let K : Finset ℕ := S.image Fin.val; have hKne : K.Nonempty := hSne.image Fin.val
      let a := K.min' hKne; let b := K.max' hKne
      obtain ⟨j₁, hj₁S, hj₁a⟩ := Finset.mem_image.1 (Finset.min'_mem K hKne)
      obtain ⟨j₂, hj₂S, hj₂b⟩ := Finset.mem_image.1 (Finset.max'_mem K hKne)
      have hab : a ≤ b := Finset.min'_le K b (Finset.max'_mem K hKne)
      have hcard_le : S.card ≤ b - a + 1 := calc S.card = K.card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ (Finset.Icc a b).card := Finset.card_le_card fun k hk ↦
            Finset.mem_Icc.2 ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
        _ = b - a + 1 := by simp [Nat.card_Icc]; omega
      have hcard_real : (S.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 :=
        (Nat.cast_le.2 hcard_le).trans_eq (by rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one])
      have heq : y j₂ - y j₁ = γ * ((b : ℝ) - (a : ℝ)) * h := by
        simp only [y, z, gridNode_apply, h, hj₁a, hj₂b]; ring
      have hba_lt : (b : ℝ) - (a : ℝ) < 2 / γ := (lt_div_iff₀ hγ).2 ((mul_lt_mul_iff_left₀ hsp).1
        (by linarith [(Finset.mem_filter.1 hj₁S).2.1, (Finset.mem_filter.1 hj₂S).2.2]))
      have hdiv_eq : 2 / γ + 2 = 2 * (γ + 1) / γ := by field_simp [hγ.ne']; ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 hSne, Finset.card_empty, Nat.cast_zero]; positivity
  calc ∑ j : Fin N, gridProjPointWeight zMin zMax N (y j) i
      = ∑ j ∈ S, gridProjPointWeight zMin zMax N (y j) i :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjS ↦ hzero j hjS).symm
    _ ≤ (S.card : ℝ) := (Finset.sum_le_sum fun j _ ↦
        gridProjPointWeight_le_one hN hz _ _).trans_eq (by simp)
    _ ≤ 2 * (γ + 1) / γ := hcard

/-- Linear-operator `ℓ_∞` bound for one-step projected pushforward (`lem:projection-error`,
`root.tex:1105-1108`). -/
private theorem catProjPushforwardVec_linfty_le_vec {zMin zMax cMin cMax c γ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : cMin ≤ cMax)
    (w : Fin N → ℝ) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    Finset.univ.sup' hne (fun i : Fin N ↦ |catProjPushforwardVec zMin zMax N c γ w i|) ≤
      projErrorAmp zMin zMax cMin cMax γ N * Finset.univ.sup' hne (fun j : Fin N ↦ |w j|) := by
  intro hne; let M := Finset.univ.sup' hne (fun j : Fin N ↦ |w j|)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun j : Fin N ↦ |w j|) (Finset.mem_univ ⟨0, by omega⟩))
  refine Finset.sup'_le hne _ fun i _ ↦ ?_
  calc |catProjPushforwardVec zMin zMax N c γ w i|
      ≤ ∑ j : Fin N, |w j| *
          gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N j) i := by
        rw [catProjPushforwardVec_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (gridProjPointWeight_nonneg _ _ _ _ _)])
    _ ≤ (N : ℝ) * M := (Finset.sum_le_sum fun j _ ↦ (mul_le_mul
        (Finset.le_sup' (fun k : Fin N ↦ |w k|) (Finset.mem_univ j))
        (gridProjPointWeight_le_one hN hz _ _) (gridProjPointWeight_nonneg _ _ _ _ _)
        hM_nn).trans_eq (mul_one M)).trans_eq (by simp [nsmul_eq_mul])
    _ ≤ projErrorAmp zMin zMax cMin cMax γ N * M :=
        mul_le_mul_of_nonneg_right (nat_le_projErrorAmp hN hz hγ0 hγ1 hc).1 hM_nn

/-- **Unconditional 1-step Projection Error Lemma (`lem:projection-error`,
`root.tex:1102-1115, 1145-1158`)**. -/
theorem catProjPushforwardVec_linfty_le_unconditional {zMin zMax cMin cMax c γ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : cMin ≤ cMax)
    (p q : Fin N → ℝ) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    Finset.univ.sup' hne (fun i : Fin N ↦
        |catProjPushforwardVec zMin zMax N c γ p i - catProjPushforwardVec zMin zMax N c γ q i|) ≤
      projErrorAmp zMin zMax cMin cMax γ N *
        Finset.univ.sup' hne (fun j : Fin N ↦ |p j - q j|) := by
  intro _hne; simpa only [catProjPushforwardVec_sub, Pi.sub_apply] using
    catProjPushforwardVec_linfty_le_vec hN hz hγ0 hγ1 hc (p - q)

/-- **Unconditional `h`-step Projection Error Chain Lemma (`lem:projection-error`,
`root.tex:1102-1115, 1159-1164`)**. -/
theorem catProjChainVec_linfty_le {zMin zMax cMin cMax γ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : cMin ≤ cMax)
    (c : ℕ → ℝ) (h : ℕ) (_hc_mem : ∀ k < h, c k ∈ Icc cMin cMax) (p q : Fin N → ℝ) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    Finset.univ.sup' hne (fun i : Fin N ↦
        |catProjChainVec zMin zMax N c γ h p i - catProjChainVec zMin zMax N c γ h q i|) ≤
      projErrorAmp zMin zMax cMin cMax γ N ^ h *
        Finset.univ.sup' hne (fun j : Fin N ↦ |p j - q j|) := by
  intro hne
  suffices hvec : ∀ (h' : ℕ) (c' : ℕ → ℝ) (w : Fin N → ℝ),
      Finset.univ.sup' hne (fun i : Fin N ↦ |catProjChainVec zMin zMax N c' γ h' w i|) ≤
        projErrorAmp zMin zMax cMin cMax γ N ^ h' *
          Finset.univ.sup' hne (fun j : Fin N ↦ |w j|) by
    simpa only [catProjChainVec_sub, Pi.sub_apply] using hvec h c (p - q)
  intro h'; induction h' with
  | zero => intro c' w; simp
  | succ h' ih =>
      intro c' w; rw [pow_succ', mul_assoc]; simp only [catProjChainVec_succ]
      exact (catProjPushforwardVec_linfty_le_vec hN hz hγ0 hγ1 hc _).trans
        (mul_le_mul_of_nonneg_left (ih (fun k ↦ c' (k + 1)) w)
          (by linarith [(nat_le_projErrorAmp hN hz hγ0 hγ1 hc).2]))

/-- **Combined `h`-step `2 * δ_Π^h * C(N, k)` error bound (`lem:projection-error`,
`root.tex:1102-1115, 1159-1164`)**. -/
theorem catProjChainVec_linfty_le_two_mul_projErrorC {zMin zMax cMin cMax γ δ₀ : ℝ}
    {N k h : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : cMin ≤ cMax)
    (c : ℕ → ℝ) (hc_mem : ∀ m < h, c m ∈ Icc cMin cMax) {pk pInf : Fin N → ℝ}
    (hpk : IsWeightVec pk) (hpInf : IsWeightVec pInf)
    (hcram : cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf) ≤ γ ^ k * δ₀) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    Finset.univ.sup' hne (fun i : Fin N ↦
        |catProjChainVec zMin zMax N c γ h pInf i - catProjChainVec zMin zMax N c γ h pk i|) ≤
      2 * projErrorAmp zMin zMax cMin cMax γ N ^ h * projErrorC N zMin zMax γ δ₀ k := by
  intro hne
  have h2 := Finset.sup'_le hne _ fun j _ ↦
    weight_sub_abs_le_two_mul_projErrorC hN hz hpk hpInf hcram j
  exact (catProjChainVec_linfty_le hN hz hγ0 hγ1 hc c h hc_mem pInf pk).trans
    ((mul_le_mul_of_nonneg_left h2 (pow_nonneg
      (by linarith [(nat_le_projErrorAmp hN hz hγ0 hγ1 hc).2]) h)).trans_eq (by ring))

/-- **Clamping counterexample (`lem:projection-error`, `root.tex:1131-1132`)** (`N = 4, γ = 1/2,
cMin = -4, zMin = 0, zMax = 3`): when support closure fails, all `4` nodes clamp to `z₀`,
exceeding `1 / γ + 1 = 3` (`|ℒ_i|, |ℛ_i| ≤ 1 / γ + 1`). -/
theorem clamping_row_count_exceeds_paper_bound :
    let c : ℝ := -4; let γ : ℝ := 1 / 2; let zMin : ℝ := 0; let zMax : ℝ := 3; let N : ℕ := 4
    ((Finset.univ.filter fun j : Fin N ↦ c + γ * gridNode zMin zMax N j ≤ zMin).card : ℝ) = 4 ∧
      ∑ j : Fin N, gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N j) 0 = 4 ∧
      (1 / γ + 1 : ℝ) < 4 := by
  intro c γ zMin zMax N
  have hsp : gridSpacing zMin zMax N = 1 := by norm_num [gridSpacing_def, zMin, zMax, N]
  have hle : ∀ j : Fin N, c + γ * gridNode zMin zMax N j ≤ zMin := fun j ↦ by
    fin_cases j <;> simp only [gridNode_apply, hsp, zMin, c, γ] <;> norm_num
  have hwt : ∀ j : Fin N,
      gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N j) 0 = 1 := fun j ↦ by
    have h0 := hle j; have hval0 : (0 : Fin N).1 = 0 := Nat.zero_mod N
    rw [gridProjPointWeight_apply]; dsimp only
    rw [ite_eq_right_iff.mpr (by dsimp [N]; omega), ite_eq_left_iff.mpr fun h ↦ absurd hval0 h,
      show gridNode zMin zMax N 0 = zMin by rw [gridNode_apply, hval0]; simp, hsp]
    exact min_eq_left (le_max_of_le_left (by rw [div_one]; linarith [h0]))
  exact ⟨by rw [Finset.filter_true_of_mem fun j _ ↦ hle j]; simp [N],
    by simp_rw [hwt]; simp [N], by norm_num [γ]⟩

/-- Preserving `IsStrictAlphaQuantile` under `C < quantileMargin pInf u j₀`
(`corollary:AlphaQuantileCorollary`, `root.tex:1222-1225`). -/
theorem isStrictAlphaQuantile_of_cdf_prefix_close {N : ℕ} {pk pInf : Fin N → ℝ} {u C : ℝ}
    {j₀ : Fin N} (hj₀ : IsStrictAlphaQuantile pInf u j₀) (hC : C < quantileMargin pInf u j₀)
    (hclose : ∀ j : Fin N, |∑ i : Fin N, if i ≤ j then pk i - pInf i else 0| ≤ C) :
    IsStrictAlphaQuantile pk u j₀ := by
  have hm := lt_min_iff.1 hC
  have hsub : ∀ r : Fin N, (∑ i : Fin N, if i ≤ r then pk i - pInf i else 0) =
      (∑ i : Fin N, if i ≤ r then pk i else 0) -
        ∑ i : Fin N, if i ≤ r then pInf i else 0 := fun r ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  refine ⟨?_, by linarith [(abs_le.1 (hclose j₀)).1, hm.1, hsub j₀]⟩
  by_cases h0 : j₀.1 = 0
  · have hz : ∀ q : Fin N → ℝ, (∑ i : Fin N, if i < j₀ then q i else 0) = 0 := fun q ↦
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp [Fin.lt_def, h0] at h
    rw [hz pk]; linarith [hj₀.1, hz pInf]
  · let j' : Fin N := ⟨j₀.1 - 1, by omega⟩
    have hiff : ∀ i : Fin N, (i < j₀) = (i ≤ j') := fun i ↦
      propext (by simp only [Fin.lt_def, Fin.le_def, j']; omega)
    simp_rw [hiff] at hm ⊢; linarith [(abs_le.1 (hclose j')).2, hm.2, hsub j']

/-- Threshold bound showing `projErrorC N zMin zMax γ δ₀ k < ε` whenever `κ` exceeds the
logarithmic threshold (`corollary:AlphaQuantileCorollary`, `root.tex:1208, 1226`). -/
theorem projErrorC_lt_of_kappa_gt {N k : ℕ} {zMin zMax γ δ₀ ε κ h : ℝ} (hN : 0 < N)
    (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hδ₀ : 0 ≤ δ₀) (hε : 0 < ε) (hh : 0 ≤ h)
    (hκ : Real.log ((N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin))) /
        ((N : ℝ) * Real.log (1 / γ)) < κ)
    (hk : κ * (N : ℝ) * (h + 1) ≤ (k : ℝ)) : projErrorC N zMin zMax γ δ₀ k < ε := by
  have hz_pos : 0 < zMax - zMin := sub_pos.2 hz; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hden_pos : 0 < ε ^ 2 * (zMax - zMin) := mul_pos (sq_pos_of_pos hε) hz_pos
  have hlog_pos : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ.1 hγ.2)
  have hsq_lt : (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ < ε ^ 2 := by
    by_cases hlt1 : (N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin)) < 1
    · have h1 : (N : ℝ) / (zMax - zMin) * δ₀ < ε ^ 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hz_pos]; linarith [(div_lt_one hden_pos).1 hlt1]
      have h2 : (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ ≤ (N : ℝ) / (zMax - zMin) * δ₀ := by
        rw [show (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ = ((N : ℝ) / (zMax - zMin) * δ₀) * γ ^ k
          by ring]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ.1.le hγ.2.le)
      exact h2.trans_lt h1
    · have hge1 : 1 ≤ (N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin)) := not_lt.1 hlt1
      have hκ_pos : 0 < κ :=
        lt_of_le_of_lt (div_nonneg (Real.log_nonneg hge1) (mul_nonneg hN_pos.le hlog_pos.le)) hκ
      have hk_ge : κ * (N : ℝ) ≤ (k : ℝ) :=
        (le_mul_of_one_le_right (mul_nonneg hκ_pos.le hN_pos.le) (by linarith)).trans hk
      have hexp := Real.exp_lt_exp.2 (show Real.log ((N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin))) <
          Real.log ((1 / γ) ^ k) from by
        rw [Real.log_pow]; exact ((div_lt_iff₀ (mul_pos hN_pos hlog_pos)).1 hκ).trans_le
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk_ge hlog_pos.le))
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hge1),
        Real.exp_log (pow_pos (div_pos one_pos hγ.1) k), one_div, inv_pow] at hexp
      have h' := (div_lt_iff₀ hden_pos).1 hexp
      rw [inv_mul_eq_div, lt_div_iff₀ (pow_pos hγ.1 k)] at h'
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hz_pos]; linarith
  have hγ_nn := hγ.1.le
  exact (Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq (Real.sqrt_sq hε.le)

/-- Non-strict threshold bound showing `projErrorC N zMin zMax γ δ₀ k ≤ ε` whenever `κ` meets
the logarithmic threshold (`corollary:AlphaQuantileCorollary`, `root.tex:1208, 1226`). -/
theorem projErrorC_le_of_kappa_le {N k : ℕ} {zMin zMax γ δ₀ ε κ h : ℝ} (hN : 0 < N)
    (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hδ₀ : 0 ≤ δ₀) (hε : 0 < ε) (hh : 0 ≤ h)
    (hκ : Real.log ((N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin))) /
        ((N : ℝ) * Real.log (1 / γ)) ≤ κ)
    (hk : κ * (N : ℝ) * (h + 1) ≤ (k : ℝ)) : projErrorC N zMin zMax γ δ₀ k ≤ ε := by
  have hz_pos : 0 < zMax - zMin := sub_pos.2 hz; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hden_pos : 0 < ε ^ 2 * (zMax - zMin) := mul_pos (sq_pos_of_pos hε) hz_pos
  have hlog_pos : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ.1 hγ.2)
  have hsq_le : (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ ≤ ε ^ 2 := by
    by_cases hlt1 : (N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin)) < 1
    · have h1 : (N : ℝ) / (zMax - zMin) * δ₀ < ε ^ 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hz_pos]; linarith [(div_lt_one hden_pos).1 hlt1]
      have h2 : (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ ≤ (N : ℝ) / (zMax - zMin) * δ₀ := by
        rw [show (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ = ((N : ℝ) / (zMax - zMin) * δ₀) * γ ^ k
          by ring]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ.1.le hγ.2.le)
      exact h2.trans h1.le
    · have hge1 : 1 ≤ (N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin)) := not_lt.1 hlt1
      have hκ_nn : 0 ≤ κ :=
        le_trans (div_nonneg (Real.log_nonneg hge1) (mul_nonneg hN_pos.le hlog_pos.le)) hκ
      have hk_ge : κ * (N : ℝ) ≤ (k : ℝ) :=
        (le_mul_of_one_le_right (mul_nonneg hκ_nn hN_pos.le) (by linarith)).trans hk
      have hexp := Real.exp_le_exp.2 (show Real.log ((N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin))) ≤
          Real.log ((1 / γ) ^ k) from by
        rw [Real.log_pow]; exact ((div_le_iff₀ (mul_pos hN_pos hlog_pos)).1 hκ).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk_ge hlog_pos.le))
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hge1),
        Real.exp_log (pow_pos (div_pos one_pos hγ.1) k), one_div, inv_pow] at hexp
      have h' := (div_le_iff₀ hden_pos).1 hexp
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hγ.1 k)] at h'
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hz_pos]; linarith
  have _hγ_nn := hγ.1.le
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hε.le)

/-- Strict prefix CDF error `< ε` under the `corollary:AlphaQuantileCorollary` threshold
(`root.tex:1208, 1213-1226`). -/
private theorem cramerDistSq_cdf_prefix_sub_lt_of_kappa_le {zMin zMax γ δ₀ ε κ h : ℝ} {N k : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hδ₀ : 0 ≤ δ₀) (hε : 0 < ε)
    (hh : 0 ≤ h) {pk pInf : Fin N → ℝ} (hpk : IsWeightVec pk) (hpInf : IsWeightVec pInf)
    (hcram : cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf) ≤ γ ^ k * δ₀)
    (hκ : Real.log ((N : ℝ) * δ₀ / (ε ^ 2 * (zMax - zMin))) /
        ((N : ℝ) * Real.log (1 / γ)) ≤ κ)
    (hk : κ * (N : ℝ) * (h + 1) ≤ (k : ℝ)) :
    ∃ C < ε, ∀ j : Fin N, |∑ i : Fin N, if i ≤ j then pk i - pInf i else 0| ≤ C := by
  have hz_pos : 0 < zMax - zMin := sub_pos.2 hz
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsp_pos : 0 < (zMax - zMin) / ((N : ℝ) - 1) := div_pos hz_pos hN1_pos
  have hcram' := hcram
  rw [cramerDistSq_finiteProbMeasure_gridNode_eq hN hz hpk hpInf, gridSpacing_def] at hcram'
  have hdiv : ‖catPartialSumVec N (pk - pInf)‖ ^ 2 ≤
      ((N : ℝ) - 1) / (zMax - zMin) * (γ ^ k * δ₀) := by
    convert (le_div_iff₀' hsp_pos).2 hcram' using 1; field_simp [hz_pos.ne', hN1_pos.ne']
  let C := Real.sqrt (((N : ℝ) - 1) / (zMax - zMin) * (γ ^ k * δ₀))
  have hnorm_le : ‖catPartialSumVec N (pk - pInf)‖ ≤ C :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hdiv)
  have hC_lt : C < ε := by
    have hproj := projErrorC_le_of_kappa_le (by omega) hz hγ hδ₀ hε hh hκ hk
    rw [projErrorC_def, Real.sqrt_le_iff] at hproj
    have hsq_proj : (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ ≤ ε ^ 2 := hproj.2
    rcases hδ₀.eq_or_lt with rfl | hδ₀_pos
    · simpa [C] using hε
    · have hγk : 0 < γ ^ k := pow_pos hγ.1 k
      have hlt_sq : ((N : ℝ) - 1) / (zMax - zMin) * (γ ^ k * δ₀) <
          (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ := by
        rw [show (N : ℝ) / (zMax - zMin) * γ ^ k * δ₀ =
            (N : ℝ) / (zMax - zMin) * (γ ^ k * δ₀) by ring]
        exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hz_pos)
          (mul_pos hγk hδ₀_pos)
      exact (Real.sqrt_lt_sqrt (mul_nonneg (div_nonneg hN1_pos.le hz_pos.le)
        (mul_nonneg hγk.le hδ₀)) (hlt_sq.trans_le hsq_proj)).trans_eq (Real.sqrt_sq hε.le)
  refine ⟨C, hC_lt, fun j ↦ ?_⟩
  by_cases hj : j.1 + 1 = N
  · have hall : ∀ i : Fin N, (if i ≤ j then pk i - pInf i else 0) = pk i - pInf i := fun i ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Fin.le_def.mpr (by omega)) h
    simp_rw [hall, Finset.sum_sub_distrib, hpk.sum_eq_one, hpInf.sum_eq_one, sub_self, abs_zero]
    exact Real.sqrt_nonneg _
  · have hcoord := PiLp.norm_apply_le (catPartialSumVec N (pk - pInf)) ⟨j.1, by omega⟩
    rw [catPartialSumVec_apply, Real.norm_eq_abs] at hcoord
    exact hcoord.trans hnorm_le

/-- **`corollary:AlphaQuantileCorollary` (`root.tex:1204-1227`, general `u ∈ (0, 1)`)**:
preserves strict `u`-quantile separation and `finVaR pk u z = z j₀` once `k ≥ κ N (h + 1)`. -/
theorem alphaQuantileCorollary {zMin zMax γ δ₀ κ h u : ℝ} {N k : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (hh : 0 ≤ h)
    {pk pInf : Fin N → ℝ} (hpk : IsWeightVec pk) (hpInf : IsWeightVec pInf) {j₀ : Fin N}
    (hj₀ : IsStrictAlphaQuantile pInf u j₀)
    (hcram : cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf) ≤ γ ^ k * δ₀)
    (hκ : Real.log ((N : ℝ) * δ₀ /
        ((quantileMargin pInf u j₀) ^ 2 * (zMax - zMin))) / ((N : ℝ) * Real.log (1 / γ)) ≤ κ)
    (hk : κ * (N : ℝ) * (h + 1) ≤ (k : ℝ)) :
    projErrorC N zMin zMax γ δ₀ k ≤ quantileMargin pInf u j₀ ∧
      IsStrictAlphaQuantile pk u j₀ ∧
      finVaR pk u (gridNode zMin zMax N) = gridNode zMin zMax N j₀ := by
  have hδ₀ : 0 ≤ δ₀ := by
    have := cramerDistSq_nonneg (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf)
    have hγk : 0 < γ ^ k := pow_pos hγ.1 k; nlinarith
  have hm_pos := isStrictAlphaQuantile_iff_quantileMargin_pos.1 hj₀
  have hC_le := projErrorC_le_of_kappa_le (by omega) hz hγ hδ₀ hm_pos hh hκ hk
  obtain ⟨C, hC_lt, hclose⟩ :=
    cramerDistSq_cdf_prefix_sub_lt_of_kappa_le hN hz hγ hδ₀ hm_pos hh hpk hpInf hcram hκ hk
  have hpk_q := isStrictAlphaQuantile_of_cdf_prefix_close hj₀ hC_lt hclose
  exact ⟨hC_le, hpk_q, finVaR_eq_of_isStrictAlphaQuantile (strictMono_gridNode hN hz)
    (isProbDist_iff.mpr ⟨hpk.nonneg, hpk.sum_eq_one⟩) hu hpk_q⟩

/-- Upper-tail CVaR (`u = 1 - α`) specialization of `alphaQuantileCorollary`
(`corollary:AlphaQuantileCorollary`, `root.tex:1204-1227`). -/
theorem alphaQuantileCorollary_upperTail {zMin zMax γ δ₀ κ h α : ℝ} {N k : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hh : 0 ≤ h)
    {pk pInf : Fin N → ℝ} (hpk : IsWeightVec pk) (hpInf : IsWeightVec pInf) {j₀ : Fin N}
    (hj₀ : IsStrictUpperQuantileSep pInf α j₀)
    (hcram : cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) pk)
      (finiteProbMeasure (gridNode zMin zMax N) pInf) ≤ γ ^ k * δ₀)
    (hκ : Real.log ((N : ℝ) * δ₀ /
        ((quantileMargin pInf (1 - α) j₀) ^ 2 * (zMax - zMin))) /
        ((N : ℝ) * Real.log (1 / γ)) ≤ κ)
    (hk : κ * (N : ℝ) * (h + 1) ≤ (k : ℝ)) :
    projErrorC N zMin zMax γ δ₀ k ≤ quantileMargin pInf (1 - α) j₀ ∧
      IsStrictUpperQuantileSep pk α j₀ ∧
      finVaR pk (1 - α) (gridNode zMin zMax N) = gridNode zMin zMax N j₀ :=
  alphaQuantileCorollary hN hz hγ ⟨sub_pos.2 hα.2, sub_lt_self 1 hα.1⟩ hh hpk hpInf hj₀ hcram
    hκ hk

end ProjectionErrorAndAlphaQuantile

end Papers.arxiv_2405_14749

end
