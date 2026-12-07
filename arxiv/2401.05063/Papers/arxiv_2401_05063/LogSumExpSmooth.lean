module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Necoara, "Higher-order tensor methods
   for minimizing difference of convex functions", arXiv:2401.05063,
   https://arxiv.org/abs/2401.05063. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hessian Taylor Remainder Bounds and Higher-Order Smoothness of Log-Sum-Exp

This module formalizes the second-order Taylor remainder estimate and the higher-order smoothness
properties of log-sum-exp and logistic regression loss functions on real inner product and
Euclidean spaces:

1. **Hessian Taylor remainder bound**: for `p ≥ 2` and a `C^p` functional `φ : E → ℝ` whose
   `p`-th derivative is `L_p`-Lipschitz on a real inner product space `E`, the second Fréchet
   derivative (and, on a Hilbert space, the Riesz-represented Hessian operator `hessianOp`) of
   `φ` and its `p`-th order Taylor polynomial `Optimization.highOrderTaylorPoly φ p x` differ
   at `y` by at most `(L_p / (p - 1)!) * ‖y - x‖ ^ (p - 1)`.
2. **Log-sum-exp and logistic regression smoothness**: for
   `logSumExpLinear a x = log (∑ i, exp ⟪a i, x⟫)` on `EuclideanSpace ℝ (Fin n)`, we prove
   `C^∞` smoothness, global convexity, explicit directional cumulant derivative identities of
   orders `1, 2, 3, 4` in terms of `Finset.softmax`, sharp unit-ball diagonal bounds in terms of
   `maxFeatureNorm a = ∑ i, ‖a i‖`, Lipschitz continuity of the `p`-th iterated Fréchet and
   directional derivatives for `p ∈ {1, 2, 3}`, and the specialization to binary logistic loss.

## Main declarations

- `hessianOp`, `hessianOp_def`, `hessianOp_apply`, `inner_hessianOp_apply`,
  `norm_hessianOp_sub_hessianOp_eq`: Riesz-represented Hessian operator on a real Hilbert space.
- `norm_fderiv_fderiv_sub_highOrderTaylorPoly_le`,
  `norm_fderiv_fderiv_sub_highOrderTaylorPoly_le_of_hasLipschitzIteratedDeriv`,
  `norm_hessianOp_sub_highOrderTaylorPoly_le`,
  `norm_hessianOp_sub_highOrderTaylorPoly_le_of_hasLipschitzIteratedDeriv`: Hessian Taylor
  remainder bounds for `p ≥ 2`.
- `logSumExpLinear`, `logSumExpLinear_def`, `contDiff_logSumExpLinear`,
  `convexOn_logSumExpLinear`: linear-exponential log-sum-exp functional, smoothness, and convexity.
- `iteratedDirectionalDeriv_logSumExpLinear_one`,
  `iteratedDirectionalDeriv_logSumExpLinear_two`,
  `iteratedDirectionalDeriv_logSumExpLinear_three`,
  `iteratedDirectionalDeriv_logSumExpLinear_four`: directional derivative formulas of orders
  `1, 2, 3, 4` via softmax central moments.
- `maxFeatureNorm`, `maxFeatureNorm_def`, `maxFeatureNorm_nonneg`, `norm_le_maxFeatureNorm`,
  `abs_iteratedDirectionalDeriv_logSumExpLinear_two_le`,
  `abs_iteratedDirectionalDeriv_logSumExpLinear_three_le`,
  `abs_iteratedDirectionalDeriv_logSumExpLinear_four_le`: unit-ball diagonal bounds.
- `hasLipschitzIteratedFDeriv_logSumExpLinear_one`,
  `hasLipschitzIteratedFDeriv_logSumExpLinear_two`,
  `hasLipschitzIteratedFDeriv_logSumExpLinear_three`,
  `hasLipschitzIteratedDeriv_logSumExpLinear_of_mem`,
  `exists_hasLipschitzIteratedDeriv_logSumExpLinear`: Lipschitz `p`-th derivatives for
  `p ∈ {1, 2, 3}`.
- `logisticLoss`, `logisticLoss_def`, `logisticLoss_eq_logSumExpLinear`,
  `contDiff_logisticLoss`, `convexOn_logisticLoss`,
  `exists_hasLipschitzIteratedDeriv_logisticLoss`: binary logistic regression specialization.

## Source correspondence

`higherorderDC_0.tex` (`arXiv:2401.05063v1`, Section 2):

- Eq. (6) (lines 170–178):
  `norm_fderiv_fderiv_sub_highOrderTaylorPoly_le`,
  `norm_fderiv_fderiv_sub_highOrderTaylorPoly_le_of_hasLipschitzIteratedDeriv`,
  `norm_hessianOp_sub_highOrderTaylorPoly_le`,
  `norm_hessianOp_sub_highOrderTaylorPoly_le_of_hasLipschitzIteratedDeriv`.
- Example 1 (lines 157–162):
  `logSumExpLinear`, `contDiff_logSumExpLinear`, `convexOn_logSumExpLinear`,
  `iteratedDirectionalDeriv_logSumExpLinear_{one,two,three,four}`,
  `hasLipschitzIteratedFDeriv_logSumExpLinear_{one,two,three}`,
  `hasLipschitzIteratedDeriv_logSumExpLinear_of_mem`,
  `exists_hasLipschitzIteratedDeriv_logSumExpLinear`,
  `logisticLoss`, `logisticLoss_eq_logSumExpLinear`,
  `exists_hasLipschitzIteratedDeriv_logisticLoss`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2401_05063

/-! ### Section 1: Hessian Taylor Remainder Bound -/

private lemma contDiff_highOrderTaylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (p : ℕ) (x : E) :
    ContDiff ℝ ⊤ (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) := by
  simp_rw [Optimization.highOrderTaylorPoly_eq_sum_range, Optimization.iteratedDirectionalDeriv_def]
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
  exact (iteratedFDeriv ℝ i φ x).contDiff.comp
    (contDiff_pi.2 fun _ ↦ contDiff_id.sub contDiff_const)

private lemma fderiv_snd_apply_symm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (hn : minSmoothness ℝ 2 ≤ n)
    (y u v : E) :
    fderiv ℝ (fderiv ℝ g) y u v = fderiv ℝ (fun w ↦ fderiv ℝ g w u) y v := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (le_minSmoothness.trans hn)).differentiable one_ne_zero y
  rw [hg.contDiffAt.isSymmSndFDerivAt hn u v,
    fderiv_clm_apply hdiff (differentiableAt_const u), fderiv_const_apply u,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

/-- Second-order Fréchet Taylor remainder bound: if `φ : E → ℝ` is `C^p` (`p ≥ 2`) on a real
inner product space with `L_p`-Lipschitz `p`-th iterated Fréchet derivative, then
`‖D²φ(y) - D²(T_p^φ(·; x))(y)‖ ≤ (L_p / (p - 1)!) * ‖y - x‖ ^ (p - 1)`. -/
theorem norm_fderiv_fderiv_sub_highOrderTaylorPoly_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hcd : ContDiff ℝ p φ) (hg : Optimization.HasLipschitzIteratedFDeriv φ p L_p) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ φ) y -
        fderiv ℝ (fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ p x z)) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) := by
  have hL : 0 ≤ L_p := hg.nonneg
  have hcd_min : minSmoothness ℝ 2 ≤ (p : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact_mod_cast hp
  have hP : ContDiff ℝ ⊤ (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) :=
    contDiff_highOrderTaylorPoly φ p x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖fderiv ℝ (fderiv ℝ φ) y u v -
      fderiv ℝ (fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ p x z)) y u v‖ ≤ _
  rw [fderiv_snd_apply_symm_eq hcd hcd_min y u v,
    fderiv_snd_apply_symm_eq hP (by simp) y u v,
    show (fun w ↦ fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) w u) =
      fun w ↦ Optimization.highOrderTaylorPoly (fun z ↦ fderiv ℝ φ z u) (p - 1) x w from
      funext fun w ↦
        Optimization.fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv (by omega) hcd w u]
  let φ_u : E → ℝ := fun z ↦ fderiv ℝ φ z u
  have hp1 : 1 ≤ p - 1 := by omega
  have hcd_u : ContDiff ℝ (p - 1) φ_u := by
    have hle : ((p - 1 : ℕ) : WithTop ℕ∞) + 1 ≤ p := by
      exact_mod_cast (by omega : p - 1 + 1 ≤ p)
    exact (hcd.fderiv_right hle).clm_apply contDiff_const
  have hlip_u : Optimization.HasLipschitzIteratedFDeriv φ_u (p - 1) (L_p * ‖u‖) :=
    (hg.hasLipschitzIteratedDeriv_fderiv (by omega) hcd u).hasLipschitzIteratedFDeriv hcd_u
  have hrem := hlip_u.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp1 hcd_u x y
  refine ((fderiv ℝ φ_u y -
      fderiv ℝ (fun w ↦ Optimization.highOrderTaylorPoly φ_u (p - 1) x w) y).le_opNorm
    v).trans ?_
  exact (mul_le_mul_of_nonneg_right hrem (norm_nonneg v)).trans_eq (by ring)

/-- Second-order Fréchet Taylor remainder bound from directional `HasLipschitzIteratedDeriv`
for `p ≥ 2`. -/
theorem norm_fderiv_fderiv_sub_highOrderTaylorPoly_le_of_hasLipschitzIteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {L_p : ℝ} (hcd : ContDiff ℝ p φ) (hg : Optimization.HasLipschitzIteratedDeriv φ p L_p)
    (x y : E) :
    ‖fderiv ℝ (fderiv ℝ φ) y -
        fderiv ℝ (fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ p x z)) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) :=
  norm_fderiv_fderiv_sub_highOrderTaylorPoly_le hp hcd (hg.hasLipschitzIteratedFDeriv hcd) x y

/-- The Hessian of `φ : E → ℝ` at `y : E` as a bounded linear endomorphism `E →L[ℝ] E` on a real
Hilbert space, obtained via the Fréchet–Riesz representation `(InnerProductSpace.toDual ℝ E).symm`
from `fderiv ℝ (fderiv ℝ φ) y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hessianOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (y : E) : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fderiv ℝ (fderiv ℝ φ) y)

/-- Definitional expansion of `hessianOp`. -/
theorem hessianOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → ℝ) (y : E) :
    hessianOp φ y =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ φ) y) :=
  rfl

/-- Pointwise evaluation of `hessianOp` via `(InnerProductSpace.toDual ℝ E).symm`. -/
theorem hessianOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (y u : E) :
    hessianOp φ y u = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) y u) :=
  rfl

/-- Inner product representation of `hessianOp`: `⟪hessianOp φ y u, v⟫ = D²φ(y) u v`. -/
@[simp]
theorem inner_hessianOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (y u v : E) :
    ⟪hessianOp φ y u, v⟫ = fderiv ℝ (fderiv ℝ φ) y u v := by
  rw [hessianOp_apply, InnerProductSpace.toDual_symm_apply]

/-- Isometric norm equality between differences of Riesz Hessian operators and differences of
second Fréchet derivatives. -/
theorem norm_hessianOp_sub_hessianOp_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ₁ φ₂ : E → ℝ) (y : E) :
    ‖hessianOp φ₁ y - hessianOp φ₂ y‖ = ‖fderiv ℝ (fderiv ℝ φ₁) y - fderiv ℝ (fderiv ℝ φ₂) y‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_)
  · have heq : (hessianOp φ₁ y - hessianOp φ₂ y) u = (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (fderiv ℝ φ₁) y - fderiv ℝ (fderiv ℝ φ₂) y) u) := by simp [hessianOp_apply]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact (fderiv ℝ (fderiv ℝ φ₁) y - fderiv ℝ (fderiv ℝ φ₂) y).le_opNorm u
  · have heq : (fderiv ℝ (fderiv ℝ φ₁) y - fderiv ℝ (fderiv ℝ φ₂) y) u =
        (InnerProductSpace.toDual ℝ E) ((hessianOp φ₁ y - hessianOp φ₂ y) u) := by
      simp [hessianOp_apply]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact (hessianOp φ₁ y - hessianOp φ₂ y).le_opNorm u

/-- Hilbert-space Hessian operator Taylor remainder bound: for `p ≥ 2`, `C^p` functional
`φ : E → ℝ` with `L_p`-Lipschitz `p`-th Fréchet derivative,
`‖hessianOp φ y - hessianOp (T_p^φ(·; x)) y‖ ≤ (L_p / (p - 1)!) * ‖y - x‖ ^ (p - 1)`. -/
theorem norm_hessianOp_sub_highOrderTaylorPoly_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hcd : ContDiff ℝ p φ) (hg : Optimization.HasLipschitzIteratedFDeriv φ p L_p) (x y : E) :
    ‖hessianOp φ y - hessianOp (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) := by
  rw [norm_hessianOp_sub_hessianOp_eq]
  exact norm_fderiv_fderiv_sub_highOrderTaylorPoly_le hp hcd hg x y

/-- Hilbert-space Hessian operator Taylor remainder bound from directional
`HasLipschitzIteratedDeriv` for `p ≥ 2`. -/
theorem norm_hessianOp_sub_highOrderTaylorPoly_le_of_hasLipschitzIteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ}
    {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p φ)
    (hg : Optimization.HasLipschitzIteratedDeriv φ p L_p) (x y : E) :
    ‖hessianOp φ y - hessianOp (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) :=
  norm_hessianOp_sub_highOrderTaylorPoly_le hp hcd (hg.hasLipschitzIteratedFDeriv hcd) x y

/-! ### Section 2: Smoothness and Higher-Order Lipschitz Continuity of Log-Sum-Exp -/

/-- The linear-exponential log-sum-exp functional
`\phi(x) = \log (\sum_{i=1}^m \exp \langle a_i, x \rangle)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logSumExpLinear {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.logSumExp (fun i : Fin m ↦ ⟪a i, x⟫)

/-- Definitional expansion of `logSumExpLinear`. -/
theorem logSumExpLinear_def {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    logSumExpLinear a x = Finset.univ.logSumExp (fun i : Fin m ↦ ⟪a i, x⟫) :=
  rfl

private lemma logSumExpLinear_zero {n : ℕ} (a : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    logSumExpLinear a = 0 :=
  funext fun _ ↦ by simp [logSumExpLinear_def]

/-- The linear-exponential log-sum-exp functional is `C^∞` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_logSumExpLinear {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (logSumExpLinear a) := by
  by_cases hm : m = 0
  · subst hm; rw [logSumExpLinear_zero]; exact contDiff_const
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    have hexp : logSumExpLinear a = fun x ↦ Real.log (∑ i : Fin m, Real.exp ⟪a i, x⟫) :=
      funext fun x ↦ by rw [logSumExpLinear_def, Finset.logSumExp_def]
    rw [hexp]
    exact ContDiff.log (ContDiff.sum fun i _ ↦ ((innerSL ℝ (a i)).contDiff).exp)
      fun x ↦ (Finset.sum_exp_pos hne _).ne'

/-- The linear-exponential log-sum-exp functional is globally convex on
`EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_logSumExpLinear {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (logSumExpLinear a) := by
  by_cases hm : m = 0
  · subst hm; rw [logSumExpLinear_zero]; exact convexOn_const 0 convex_univ
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    have hconv := (Finset.convexOn_univ_logSumExp hne).2
      (Set.mem_univ (fun i : Fin m ↦ ⟪a i, x⟫))
      (Set.mem_univ (fun i : Fin m ↦ ⟪a i, y⟫)) hα hβ hαβ
    have hlin : (fun i : Fin m ↦ ⟪a i, α • x + β • y⟫) =
        α • (fun i : Fin m ↦ ⟪a i, x⟫) + β • (fun i : Fin m ↦ ⟪a i, y⟫) := by
      ext i; simp [inner_add_right, inner_smul_right, smul_eq_mul]
    simpa only [logSumExpLinear_def, hlin, smul_eq_mul] using hconv

private noncomputable def lseWeight {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  Finset.univ.softmax (fun j ↦ ⟪a j, x⟫) i

private noncomputable def lseMean {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, lseWeight a x i * ⟪a i, h⟫

private noncomputable def lseCentralMoment {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (x h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ r

private lemma lseWeight_nonneg {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : 0 ≤ lseWeight a x i :=
  Finset.univ.softmax_nonneg _ i

private lemma lseWeight_sum {n m : ℕ} (hm : 0 < m) (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin m, lseWeight a x i = 1 :=
  Finset.sum_softmax ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _

private lemma lseCentralMoment_one {n m : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) :
    lseCentralMoment a 1 x h = 0 := by
  simp only [lseCentralMoment, pow_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [lseWeight_sum hm, one_mul]; exact sub_self _

private lemma iteratedDirectionalDeriv_succ_eq_deriv_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ ⊤ φ) (k : ℕ) (x h : E) :
    Optimization.iteratedDirectionalDeriv φ (k + 1) x h =
      deriv (fun t : ℝ ↦ Optimization.iteratedDirectionalDeriv φ k (x + t • h) h) 0 := by
  simp only [Optimization.iteratedDirectionalDeriv_def]
  have hcd : ContDiffAt ℝ (k + 1) φ (x + (0 : ℝ) • h) := (hφ.of_le le_top).contDiffAt
  simpa using hcd.deriv_fderiv_add_smul.symm

private lemma hasDerivAt_inner_add_smul {n : ℕ} (v x h : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪v, x + t • h⟫) ⟪v, h⟫ s := by
  have heq : (fun t : ℝ ↦ ⟪v, x + t • h⟫) = fun t : ℝ ↦ ⟪v, x⟫ + t * ⟪v, h⟫ := by
    ext t; simp [inner_add_right, inner_smul_right]
  rw [heq]; simpa using ((hasDerivAt_id s).mul_const ⟪v, h⟫).const_add ⟪v, x⟫

private lemma hasDerivAt_lse_sum_exp {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x h : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ j : Fin m, Real.exp ⟪a j, x + t • h⟫)
      (∑ j : Fin m, Real.exp ⟪a j, x + s • h⟫ * ⟪a j, h⟫) s :=
  HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_inner_add_smul (a j) x h s).exp

private lemma hasDerivAt_lseWeight {n m : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ lseWeight a (x + t • h) i)
      (lseWeight a x i * (⟪a i, h⟫ - lseMean a x h)) 0 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  simp only [lseWeight, Finset.softmax_apply]
  have hS_ne : (∑ j : Fin m, Real.exp ⟪a j, x + (0 : ℝ) • h⟫) ≠ 0 :=
    (Finset.sum_exp_pos hne _).ne'
  have hnum := (hasDerivAt_inner_add_smul (a i) x h 0).exp
  refine (hnum.div (hasDerivAt_lse_sum_exp a x h 0) hS_ne).congr_deriv ?_
  simp only [zero_smul, add_zero] at hS_ne ⊢
  simp only [lseMean, lseWeight, Finset.softmax_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp [hS_ne]

private lemma hasDerivAt_lseMean {n m : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ lseMean a (x + t • h) h) (lseCentralMoment a 2 x h) 0 := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin m, lseWeight a (x + t • h) i * ⟪a i, h⟫)
      (∑ i : Fin m, (lseWeight a x i * (⟪a i, h⟫ - lseMean a x h)) * ⟪a i, h⟫) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_lseWeight hm a x h i).mul_const ⟪a i, h⟫
  refine hsum.congr_deriv ?_
  have hc1 := lseCentralMoment_one hm a x h
  simp only [lseCentralMoment, pow_one] at hc1
  have hdiff : ∑ i : Fin m, lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) * ⟪a i, h⟫ -
      lseCentralMoment a 2 x h =
      lseMean a x h * ∑ i : Fin m, lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) := by
    simp only [lseCentralMoment, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hc1, mul_zero, sub_eq_zero] at hdiff
  exact hdiff

private lemma hasDerivAt_lseCentralMoment {n m : ℕ} (hm : 0 < m) {r : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ lseCentralMoment a r (x + t • h) h)
      (lseCentralMoment a (r + 1) x h -
        (r : ℝ) * lseCentralMoment a 2 x h * lseCentralMoment a (r - 1) x h) 0 := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun t : ℝ ↦ lseWeight a (x + t • h) i * (⟪a i, h⟫ - lseMean a (x + t • h) h) ^ r)
        (lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ (r + 1) -
          (r : ℝ) * lseCentralMoment a 2 x h *
            (lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ (r - 1))) 0 := by
    intro i
    have hd_pow := ((hasDerivAt_const 0 ⟪a i, h⟫).fun_sub (hasDerivAt_lseMean hm a x h)).fun_pow r
    have hmul := (hasDerivAt_lseWeight hm a x h i).mul hd_pow
    simp only [zero_smul, add_zero] at hmul
    refine hmul.congr_deriv ?_
    rw [pow_succ']
    ring
  refine (HasDerivAt.fun_sum fun i _ ↦ hterm i).congr_deriv ?_
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, lseCentralMoment]

/-- First-order directional derivative of `logSumExpLinear`: the softmax-weighted average of
`⟪a i, h⟫`. -/
theorem iteratedDirectionalDeriv_logSumExpLinear_one {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) :
    Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 1 x h =
      ∑ i : Fin m, Finset.univ.softmax (fun j ↦ ⟪a j, x⟫) i * ⟪a i, h⟫ := by
  by_cases hm : m = 0
  · subst hm; simp [Optimization.iteratedDirectionalDeriv_one, logSumExpLinear_zero]
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    have hS_ne : (∑ j : Fin m, Real.exp ⟪a j, x + (0 : ℝ) • h⟫) ≠ 0 :=
      (Finset.sum_exp_pos hne _).ne'
    have hd_log : HasDerivAt (fun t : ℝ ↦ logSumExpLinear a (x + t • h))
        ((∑ j : Fin m, Real.exp ⟪a j, x⟫ * ⟪a j, h⟫) / ∑ j : Fin m, Real.exp ⟪a j, x⟫) 0 := by
      have heq : (fun t : ℝ ↦ logSumExpLinear a (x + t • h)) =
          fun t : ℝ ↦ Real.log (∑ j : Fin m, Real.exp ⟪a j, x + t • h⟫) :=
        funext fun t ↦ by rw [logSumExpLinear_def, Finset.logSumExp_def]
      rw [heq]
      simpa using (hasDerivAt_lse_sum_exp a x h 0).log hS_ne
    have hcomp :=
      ((contDiff_logSumExpLinear a).differentiable (by simp)
        (x + (0 : ℝ) • h)).deriv_comp_add_smul (y := h)
    simp only [zero_smul, add_zero] at hcomp
    rw [Optimization.iteratedDirectionalDeriv_one, ← hcomp, hd_log.deriv, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.softmax_apply, mul_div_right_comm]

/-- Second-order directional derivative of `logSumExpLinear`: the softmax-weighted variance of
`⟪a i, h⟫`. -/
theorem iteratedDirectionalDeriv_logSumExpLinear_two {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) :
    Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 2 x h =
      ∑ i : Fin m, Finset.univ.softmax (fun j ↦ ⟪a j, x⟫) i *
        (⟪a i, h⟫ - ∑ j : Fin m, Finset.univ.softmax (fun l ↦ ⟪a l, x⟫) j * ⟪a j, h⟫) ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp [Optimization.iteratedDirectionalDeriv_def, logSumExpLinear_zero]
  · rw [iteratedDirectionalDeriv_succ_eq_deriv_zero (contDiff_logSumExpLinear a) 1 x h,
      show (fun t : ℝ ↦ Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 1 (x + t • h) h) =
        fun t : ℝ ↦ lseMean a (x + t • h) h from
        funext fun t ↦ iteratedDirectionalDeriv_logSumExpLinear_one a (x + t • h) h,
      (hasDerivAt_lseMean (Nat.pos_of_ne_zero hm) a x h).deriv]
    rfl

/-- Third-order directional derivative of `logSumExpLinear`: the third central moment of
`⟪a i, h⟫` under the softmax weights. -/
theorem iteratedDirectionalDeriv_logSumExpLinear_three {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) :
    Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 3 x h =
      ∑ i : Fin m, Finset.univ.softmax (fun j ↦ ⟪a j, x⟫) i *
        (⟪a i, h⟫ - ∑ j : Fin m, Finset.univ.softmax (fun l ↦ ⟪a l, x⟫) j * ⟪a j, h⟫) ^ 3 := by
  by_cases hm : m = 0
  · subst hm; simp [Optimization.iteratedDirectionalDeriv_def, logSumExpLinear_zero]
  · have hpos := Nat.pos_of_ne_zero hm
    rw [iteratedDirectionalDeriv_succ_eq_deriv_zero (contDiff_logSumExpLinear a) 2 x h,
      show (fun t : ℝ ↦ Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 2 (x + t • h) h) =
        fun t : ℝ ↦ lseCentralMoment a 2 (x + t • h) h from
        funext fun t ↦ iteratedDirectionalDeriv_logSumExpLinear_two a (x + t • h) h,
      (hasDerivAt_lseCentralMoment hpos (r := 2) a x h).deriv]
    simp only [Nat.reduceSub, lseCentralMoment_one hpos, mul_zero, sub_zero]
    rfl

/-- Fourth-order directional derivative of `logSumExpLinear`: the fourth cumulant `c₄ - 3 c₂²` of
`⟪a i, h⟫` under the softmax weights. -/
theorem iteratedDirectionalDeriv_logSumExpLinear_four {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x h : EuclideanSpace ℝ (Fin n)) :
    Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 4 x h =
      ∑ i : Fin m, Finset.univ.softmax (fun j ↦ ⟪a j, x⟫) i *
          (⟪a i, h⟫ - ∑ j : Fin m, Finset.univ.softmax (fun l ↦ ⟪a l, x⟫) j * ⟪a j, h⟫) ^ 4 -
        3 * (∑ i : Fin m, Finset.univ.softmax (fun j ↦ ⟪a j, x⟫) i *
          (⟪a i, h⟫ - ∑ j : Fin m, Finset.univ.softmax (fun l ↦ ⟪a l, x⟫) j * ⟪a j, h⟫) ^ 2) ^
          2 := by
  by_cases hm : m = 0
  · subst hm; simp [Optimization.iteratedDirectionalDeriv_def, logSumExpLinear_zero]
  · rw [iteratedDirectionalDeriv_succ_eq_deriv_zero (contDiff_logSumExpLinear a) 3 x h,
      show (fun t : ℝ ↦ Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 3 (x + t • h) h) =
        fun t : ℝ ↦ lseCentralMoment a 3 (x + t • h) h from
        funext fun t ↦ iteratedDirectionalDeriv_logSumExpLinear_three a (x + t • h) h,
      (hasDerivAt_lseCentralMoment (Nat.pos_of_ne_zero hm) (r := 3) a x h).deriv]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    have hsq : (3 : ℝ) * lseCentralMoment a 2 x h * lseCentralMoment a 2 x h =
        3 * lseCentralMoment a 2 x h ^ 2 := by ring
    rw [hsq]
    rfl

/-- Sum of Euclidean norms of the feature vectors `a i`, serving as a uniform bound on individual
feature norms even when `m = 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxFeatureNorm {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, ‖a i‖

/-- Definitional expansion of `maxFeatureNorm`. -/
theorem maxFeatureNorm_def {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    maxFeatureNorm a = ∑ i : Fin m, ‖a i‖ :=
  rfl

/-- `maxFeatureNorm a` is always nonnegative. -/
theorem maxFeatureNorm_nonneg {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ maxFeatureNorm a :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every feature norm `‖a i‖` is bounded above by `maxFeatureNorm a`. -/
theorem norm_le_maxFeatureNorm {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ‖a i‖ ≤ maxFeatureNorm a :=
  Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ i)

private lemma abs_inner_le_maxFeatureNorm {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ ≤ 1) (i : Fin m) :
    |⟪a i, h⟫| ≤ maxFeatureNorm a :=
  ((abs_real_inner_le_norm (a i) h).trans
    ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_one _))).trans
    (norm_le_maxFeatureNorm a i)

private lemma abs_lseMean_le_maxFeatureNorm {n m : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ ≤ 1) :
    |lseMean a x h| ≤ maxFeatureNorm a := by
  calc |lseMean a x h| ≤ ∑ i : Fin m, |lseWeight a x i * ⟪a i, h⟫| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, lseWeight a x i * |⟪a i, h⟫| :=
      Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (lseWeight_nonneg a x i)]
    _ ≤ ∑ i : Fin m, lseWeight a x i * maxFeatureNorm a :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (abs_inner_le_maxFeatureNorm a hh i) (lseWeight_nonneg a x i)
    _ = (∑ i : Fin m, lseWeight a x i) * maxFeatureNorm a := (Finset.sum_mul _ _ _).symm
    _ = maxFeatureNorm a := by rw [lseWeight_sum hm, one_mul]

private lemma lseCentralMoment_two_nonneg {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x h : EuclideanSpace ℝ (Fin n)) : 0 ≤ lseCentralMoment a 2 x h :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (lseWeight_nonneg a x i) (sq_nonneg _)

private lemma lseCentralMoment_two_le {n m : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ ≤ 1) :
    lseCentralMoment a 2 x h ≤ maxFeatureNorm a ^ 2 := by
  have hid : lseCentralMoment a 2 x h =
      (∑ i : Fin m, lseWeight a x i * ⟪a i, h⟫ ^ 2) - lseMean a x h ^ 2 := by
    simp only [lseCentralMoment, sub_sq, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin m, lseWeight a x i * (2 * ⟪a i, h⟫ * lseMean a x h) =
        2 * lseMean a x h ^ 2 := by
      calc ∑ i : Fin m, lseWeight a x i * (2 * ⟪a i, h⟫ * lseMean a x h)
          = (∑ i : Fin m, lseWeight a x i * ⟪a i, h⟫) * (2 * lseMean a x h) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 2 * lseMean a x h ^ 2 := by rw [← lseMean]; ring
    have h3 : ∑ i : Fin m, lseWeight a x i * lseMean a x h ^ 2 = lseMean a x h ^ 2 := by
      rw [← Finset.sum_mul, lseWeight_sum hm, one_mul]
    rw [h2, h3]; ring
  rw [hid]
  have hsq : ∑ i : Fin m, lseWeight a x i * ⟪a i, h⟫ ^ 2 ≤ maxFeatureNorm a ^ 2 := by
    calc ∑ i : Fin m, lseWeight a x i * ⟪a i, h⟫ ^ 2
        ≤ ∑ i : Fin m, lseWeight a x i * maxFeatureNorm a ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
            (lseWeight_nonneg a x i)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_maxFeatureNorm a hh i) 2
      _ = (∑ i : Fin m, lseWeight a x i) * maxFeatureNorm a ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = maxFeatureNorm a ^ 2 := by rw [lseWeight_sum hm, one_mul]
  linarith [sq_nonneg (lseMean a x h)]

/-- Unit-ball diagonal bound for the second directional derivative of `logSumExpLinear`. -/
theorem abs_iteratedDirectionalDeriv_logSumExpLinear_two_le {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ ≤ 1) :
    |Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 2 x h| ≤ maxFeatureNorm a ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp [Optimization.iteratedDirectionalDeriv_def, logSumExpLinear_zero,
      maxFeatureNorm_def]
  · have heq : Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 2 x h =
        lseCentralMoment a 2 x h := iteratedDirectionalDeriv_logSumExpLinear_two a x h
    rw [heq, abs_of_nonneg (lseCentralMoment_two_nonneg a x h)]
    exact lseCentralMoment_two_le (Nat.pos_of_ne_zero hm) a x hh

private lemma abs_sub_lseMean_le {n m : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ ≤ 1) (i : Fin m) :
    |⟪a i, h⟫ - lseMean a x h| ≤ 2 * maxFeatureNorm a :=
  (abs_sub _ _).trans
    ((add_le_add (abs_inner_le_maxFeatureNorm a hh i)
      (abs_lseMean_le_maxFeatureNorm hm a x hh)).trans_eq (by ring))

/-- Unit-ball diagonal bound for the third directional derivative of `logSumExpLinear`. -/
theorem abs_iteratedDirectionalDeriv_logSumExpLinear_three_le {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ ≤ 1) :
    |Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 3 x h| ≤
      2 * maxFeatureNorm a ^ 3 := by
  by_cases hm : m = 0
  · subst hm; simp [Optimization.iteratedDirectionalDeriv_def, logSumExpLinear_zero,
      maxFeatureNorm_def]
  · have hpos := Nat.pos_of_ne_zero hm
    have heq : Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 3 x h =
        lseCentralMoment a 3 x h := iteratedDirectionalDeriv_logSumExpLinear_three a x h
    rw [heq]
    calc |lseCentralMoment a 3 x h|
        ≤ ∑ i : Fin m, |lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ 3| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ 2 *
            |⟪a i, h⟫ - lseMean a x h| := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (lseWeight_nonneg a x i), pow_succ, abs_mul,
            abs_of_nonneg (sq_nonneg _), mul_assoc]
      _ ≤ ∑ i : Fin m, lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ 2 *
            (2 * maxFeatureNorm a) := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (abs_sub_lseMean_le hpos a x hh i) (mul_nonneg (lseWeight_nonneg a x i) (sq_nonneg _))
      _ = lseCentralMoment a 2 x h * (2 * maxFeatureNorm a) := (Finset.sum_mul _ _ _).symm
      _ ≤ maxFeatureNorm a ^ 2 * (2 * maxFeatureNorm a) := mul_le_mul_of_nonneg_right
          (lseCentralMoment_two_le hpos a x hh) (by positivity [maxFeatureNorm_nonneg a])
      _ = 2 * maxFeatureNorm a ^ 3 := by ring

/-- Unit-ball diagonal bound for the fourth directional derivative of `logSumExpLinear`. -/
theorem abs_iteratedDirectionalDeriv_logSumExpLinear_four_le {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ ≤ 1) :
    |Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 4 x h| ≤
      4 * maxFeatureNorm a ^ 4 := by
  by_cases hm : m = 0
  · subst hm; simp [Optimization.iteratedDirectionalDeriv_def, logSumExpLinear_zero,
      maxFeatureNorm_def]
  · have hpos := Nat.pos_of_ne_zero hm
    have heq : Optimization.iteratedDirectionalDeriv (logSumExpLinear a) 4 x h =
        lseCentralMoment a 4 x h - 3 * lseCentralMoment a 2 x h ^ 2 :=
      iteratedDirectionalDeriv_logSumExpLinear_four a x h
    rw [heq]
    have hc2_nn := lseCentralMoment_two_nonneg a x h
    have hc2_le := lseCentralMoment_two_le hpos a x hh
    have hc4_nn : 0 ≤ lseCentralMoment a 4 x h :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (lseWeight_nonneg a x i) (by positivity)
    have hc4_le : lseCentralMoment a 4 x h ≤ 4 * maxFeatureNorm a ^ 4 := by
      calc lseCentralMoment a 4 x h
          = ∑ i : Fin m, lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ 2 *
              (⟪a i, h⟫ - lseMean a x h) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i : Fin m, lseWeight a x i * (⟪a i, h⟫ - lseMean a x h) ^ 2 *
              (2 * maxFeatureNorm a) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (lseWeight_nonneg a x i) (sq_nonneg _))
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_lseMean_le hpos a x hh i) 2
        _ = lseCentralMoment a 2 x h * (2 * maxFeatureNorm a) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ maxFeatureNorm a ^ 2 * (2 * maxFeatureNorm a) ^ 2 :=
            mul_le_mul_of_nonneg_right hc2_le (sq_nonneg _)
        _ = 4 * maxFeatureNorm a ^ 4 := by ring
    have hc2_sq_le : lseCentralMoment a 2 x h ^ 2 ≤ maxFeatureNorm a ^ 4 :=
      (pow_le_pow_left₀ hc2_nn hc2_le 2).trans_eq (by ring)
    exact abs_le.mpr ⟨by linarith [sq_nonneg (maxFeatureNorm a ^ 2)],
      by linarith [sq_nonneg (lseCentralMoment a 2 x h)]⟩

private lemma hasLipschitzIteratedFDeriv_of_diag_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ ⊤ φ) (p : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ x h : E, ‖h‖ ≤ 1 → |Optimization.iteratedDirectionalDeriv φ (p + 1) x h| ≤ M) :
    Optimization.HasLipschitzIteratedFDeriv φ p M := by
  have hdiag_all : ∀ x h : E,
      |iteratedFDeriv ℝ (p + 1) φ x (fun _ : Fin (p + 1) ↦ h)| ≤ M * ‖h‖ ^ (p + 1) := by
    intro x h
    by_cases hh : h = 0
    · subst hh
      rw [← Optimization.iteratedDirectionalDeriv_def,
        Optimization.iteratedDirectionalDeriv_zero_right φ (Nat.succ_ne_zero p) x]
      simp [zero_pow (Nat.succ_ne_zero p)]
    · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      let u : E := (‖h‖⁻¹) • h
      have hu : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
      have hscale : Optimization.iteratedDirectionalDeriv φ (p + 1) x h =
          ‖h‖ ^ (p + 1) * Optimization.iteratedDirectionalDeriv φ (p + 1) x u := by
        rw [← Optimization.iteratedDirectionalDeriv_smul,
          show ‖h‖ • u = h from by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']]
      rw [← Optimization.iteratedDirectionalDeriv_def, hscale, abs_mul, abs_pow, abs_norm]
      exact (mul_le_mul_of_nonneg_left (hdiag x u hu) (pow_nonneg hpos.le (p + 1))).trans_eq
        (by ring)
  have hnorm_bound : ∀ z : E, ‖fderiv ℝ (iteratedFDeriv ℝ p φ) z‖ ≤ M := fun z ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    exact Optimization.norm_le_of_symmetric_diag_bound (iteratedFDeriv ℝ (p + 1) φ z)
      (fun σ v ↦ Optimization.iteratedFDeriv_perm_eq (hφ.of_le le_top).contDiffAt σ v) hM
      (hdiag_all z)
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ p φ) :=
    hφ.differentiable_iteratedFDeriv (by simp)
  exact (Optimization.hasLipschitzIteratedFDeriv_iff φ p M).mpr ⟨hM, fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ hnorm_bound z) (Set.mem_univ y) (Set.mem_univ x)⟩

/-- First-order derivative of `logSumExpLinear a` is `(maxFeatureNorm a)^2`-Lipschitz in
operator norm. -/
theorem hasLipschitzIteratedFDeriv_logSumExpLinear_one {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Optimization.HasLipschitzIteratedFDeriv (logSumExpLinear a) 1 (maxFeatureNorm a ^ 2) :=
  hasLipschitzIteratedFDeriv_of_diag_bound (contDiff_logSumExpLinear a) 1
    (sq_nonneg _) (fun x _ hh ↦ abs_iteratedDirectionalDeriv_logSumExpLinear_two_le a x hh)

/-- Second-order derivative of `logSumExpLinear a` is `2 * (maxFeatureNorm a)^3`-Lipschitz in
operator norm. -/
theorem hasLipschitzIteratedFDeriv_logSumExpLinear_two {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Optimization.HasLipschitzIteratedFDeriv (logSumExpLinear a) 2 (2 * maxFeatureNorm a ^ 3) :=
  hasLipschitzIteratedFDeriv_of_diag_bound (contDiff_logSumExpLinear a) 2
    (by positivity [maxFeatureNorm_nonneg a])
    (fun x _ hh ↦ abs_iteratedDirectionalDeriv_logSumExpLinear_three_le a x hh)

/-- Third-order derivative of `logSumExpLinear a` is `4 * (maxFeatureNorm a)^4`-Lipschitz in
operator norm. -/
theorem hasLipschitzIteratedFDeriv_logSumExpLinear_three {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Optimization.HasLipschitzIteratedFDeriv (logSumExpLinear a) 3 (4 * maxFeatureNorm a ^ 4) :=
  hasLipschitzIteratedFDeriv_of_diag_bound (contDiff_logSumExpLinear a) 3
    (by positivity [maxFeatureNorm_nonneg a])
    (fun x _ hh ↦ abs_iteratedDirectionalDeriv_logSumExpLinear_four_le a x hh)

/-- For `p ∈ {1, 2, 3}`, `logSumExpLinear a` has `(4 * (maxFeatureNorm a) ^ (p + 1))`-Lipschitz
`p`-th directional derivative. -/
theorem hasLipschitzIteratedDeriv_logSumExpLinear_of_mem {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) {p : ℕ} (hp : p ∈ ({1, 2, 3} : Set ℕ)) :
    Optimization.HasLipschitzIteratedDeriv (logSumExpLinear a) p
      (4 * maxFeatureNorm a ^ (p + 1)) := by
  have hB := maxFeatureNorm_nonneg a
  rcases hp with rfl | rfl | rfl
  · exact (hasLipschitzIteratedFDeriv_logSumExpLinear_one a).hasLipschitzIteratedDeriv.mono
      (show maxFeatureNorm a ^ 2 ≤ 4 * maxFeatureNorm a ^ (1 + 1) by
        norm_num; nlinarith [pow_nonneg hB 2])
  · exact (hasLipschitzIteratedFDeriv_logSumExpLinear_two a).hasLipschitzIteratedDeriv.mono
      (show 2 * maxFeatureNorm a ^ 3 ≤ 4 * maxFeatureNorm a ^ (2 + 1) by
        norm_num; nlinarith [pow_nonneg hB 3])
  · exact (hasLipschitzIteratedFDeriv_logSumExpLinear_three a).hasLipschitzIteratedDeriv

/-- For every `p ∈ {1, 2, 3}`, `logSumExpLinear a` has a strictly positive Lipschitz constant
`L_p > 0` for its `p`-th directional derivative. -/
theorem exists_hasLipschitzIteratedDeriv_logSumExpLinear {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) {p : ℕ} (hp : p ∈ ({1, 2, 3} : Set ℕ)) :
    ∃ L_p > 0, Optimization.HasLipschitzIteratedDeriv (logSumExpLinear a) p L_p :=
  ⟨4 * maxFeatureNorm a ^ (p + 1) + 1,
    by positivity [maxFeatureNorm_nonneg a],
    (hasLipschitzIteratedDeriv_logSumExpLinear_of_mem a hp).mono (by linarith)⟩

/-- Binary logistic regression loss `x ↦ log (1 + exp ⟪w, x⟫)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logisticLoss {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (1 + Real.exp ⟪w, x⟫)

/-- Definitional expansion of `logisticLoss`. -/
theorem logisticLoss_def {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) :
    logisticLoss w x = Real.log (1 + Real.exp ⟪w, x⟫) :=
  rfl

/-- Logistic loss coincides with `logSumExpLinear ![0, w]` (`m = 2`, `a₀ = 0`, `a₁ = w`). -/
theorem logisticLoss_eq_logSumExpLinear {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) :
    logisticLoss w x = logSumExpLinear ![0, w] x := by
  rw [logisticLoss_def, logSumExpLinear_def, Finset.logSumExp_def, Fin.sum_univ_two]
  simp

/-- The binary logistic loss `logisticLoss w` is `C^∞` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_logisticLoss {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (logisticLoss w) := by
  rw [show logisticLoss w = logSumExpLinear ![0, w] from funext (logisticLoss_eq_logSumExpLinear w)]
  exact contDiff_logSumExpLinear ![0, w]

/-- The binary logistic loss `logisticLoss w` is globally convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_logisticLoss {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (logisticLoss w) := by
  rw [show logisticLoss w = logSumExpLinear ![0, w] from funext (logisticLoss_eq_logSumExpLinear w)]
  exact convexOn_logSumExpLinear ![0, w]

/-- For every `p ∈ {1, 2, 3}`, the binary logistic loss `logisticLoss w` has a strictly positive
Lipschitz constant `L_p > 0` for its `p`-th directional derivative. -/
theorem exists_hasLipschitzIteratedDeriv_logisticLoss {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {p : ℕ} (hp : p ∈ ({1, 2, 3} : Set ℕ)) :
    ∃ L_p > 0, Optimization.HasLipschitzIteratedDeriv (logisticLoss w) p L_p := by
  rw [show logisticLoss w = logSumExpLinear ![0, w] from funext (logisticLoss_eq_logSumExpLinear w)]
  exact exists_hasLipschitzIteratedDeriv_logSumExpLinear ![0, w] hp

end Papers.arxiv_2401_05063
