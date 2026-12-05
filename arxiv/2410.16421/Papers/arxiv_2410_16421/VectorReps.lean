/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HurwitzISS
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2410_16421.Decomposition
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Finite-Dimensional Linear ODE Representations and Semigroup Decay

Finite-dimensional linear ODE solution predicates (`IsVectorSol`, `IsVectorUnitSol`),
Euclidean coordinate bridges, bidirectional variation-of-constants representations, moving-average
identities, and Hurwitz semigroup exponential decay under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».IsVectorSol`, `Papers.«arxiv-2410.16421».IsVectorUnitSol`,
  `Papers.«arxiv-2410.16421».isVectorUnitSol_iff_forall_coord`.
- `Papers.«arxiv-2410.16421».coord_abs_le_norm_euclidean`,
  `Papers.«arxiv-2410.16421».norm_euclidean_le_sum_abs`,
  `Papers.«arxiv-2410.16421».continuousOn_coord_euclidean`,
  `Papers.«arxiv-2410.16421».movingAvg_coord_euclidean`.
- `Papers.«arxiv-2410.16421».decomposition_x_rep_y`,
  `Papers.«arxiv-2410.16421».decomposition_y_rep_x`,
  `Papers.«arxiv-2410.16421».IsVectorSol.movingAvg_eq`.
- `Papers.«arxiv-2410.16421».IsHurwitzStable.exists_exp_decay_toEuclideanCLM`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{eq.xmult}`, `\label{eq.yvector}`, `\label{eq.fms}`: `IsVectorSol`, `IsVectorUnitSol`,
  `isVectorUnitSol_iff_forall_coord`, `IsHurwitzStable.exists_exp_decay_toEuclideanCLM`.
- `\label{eq.xrepymultid}`: `decomposition_x_rep_y`.
- `\label{eq.yrepxmultid}`: `decomposition_y_rep_x`.
- `\label{eq.Fthetax}`: `IsVectorSol.movingAvg_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_16421

/-! ### 1. Vector Linear ODE Solutions -/

/-- Finite-dimensional linear ODE $x'(t) = A x(t) + F(t)$ on $[0, \infty)$ using
`ODE.IsLinearCaratheodorySolFrom`. -/
def IsVectorSol {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (F x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A) F 0 x

/-- Definitional unfolding of `IsVectorSol`. -/
lemma isVectorSol_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (F x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsVectorSol A F x =
      ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A) F 0 x := rfl

/-- Characterization of `IsVectorSol`. -/
@[simp, grind =]
lemma isVectorSol_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsVectorSol A F x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ T : ℝ, 0 < T → IntervalIntegrable F volume 0 T ∧
          ∀ t : ℝ, 0 ≤ t → t ≤ T →
            x t = x 0 + ∫ s in (0 : ℝ)..t, (Matrix.toEuclideanLin A (x s) + F s) := by
  simp [isVectorSol_def]

/-- Unit-damping zero-initial-value vector equation $y'(t) = -y(t) + F(t)$, $y(0) = 0$. -/
def IsVectorUnitSol {d : ℕ} (F y : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  y 0 = 0 ∧
    ODE.IsLinearCaratheodorySolFrom
      (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) F 0 y

/-- Definitional unfolding of `IsVectorUnitSol`. -/
lemma isVectorUnitSol_def {d : ℕ} (F y : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsVectorUnitSol F y =
      (y 0 = 0 ∧
        ODE.IsLinearCaratheodorySolFrom
          (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) F 0 y) := rfl

/-- Characterization of `IsVectorUnitSol`. -/
@[simp, grind =]
lemma isVectorUnitSol_iff {d : ℕ} {F y : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsVectorUnitSol F y ↔
      y 0 = 0 ∧ ContinuousOn y (Ici 0) ∧
        ∀ T : ℝ, 0 < T → IntervalIntegrable F volume 0 T ∧
          ∀ t : ℝ, 0 ≤ t → t ≤ T → y t = y 0 + ∫ s in (0 : ℝ)..t, (-y s + F s) := by
  simp [isVectorUnitSol_def]

/-! ### 2. Euclidean Coordinate Lemmas and Componentwise Equivalence -/

/-- Each coordinate magnitude of a Euclidean vector is bounded above by its Euclidean norm. -/
lemma coord_abs_le_norm_euclidean {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v.ofLp i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- The Euclidean norm of a vector is bounded above by its $\ell^1$ coordinate norm. -/
lemma norm_euclidean_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v.ofLp i| := by
  have hv : v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    refine PiLp.ext fun j ↦ ?_
    simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [hv]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- Coordinate functions of a continuous function into $\mathbb{R}^d$ are continuous on
$[0, \infty)$. -/
lemma continuousOn_coord_euclidean {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F (Ici 0)) :
    ∀ i : Fin d, ContinuousOn (fun t ↦ (F t).ofLp i) (Ici 0) := fun i ↦
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hF

/-- The $i$-th coordinate of the vector moving average equals the scalar moving average of the
$i$-th coordinate. -/
lemma movingAvg_coord_euclidean {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F (Ici 0)) {θ t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    (movingAvg F θ t).ofLp i = movingAvg (fun s ↦ (F s).ofLp i) θ t := by
  have hF_int : IntervalIntegrable F volume (max (t - θ) 0) t :=
    intervalIntegrable_of_continuousOn_Ici hF (le_max_right _ _) ht
  rw [movingAvg_def, movingAvg_def]
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ s in max (t - θ) 0..t, F s) =
    ∫ s in max (t - θ) 0..t, (EuclideanSpace.proj (𝕜 := ℝ) i) (F s)
  exact (ContinuousLinearMap.intervalIntegral_comp_comm
    (EuclideanSpace.proj (𝕜 := ℝ) i) hF_int).symm

/-- Equivalence between the vector unit-damping ODE $y' = -y + F$, $y(0) = 0$ and its
componentwise scalar equations $y_i' = -y_i + F_i$, $y_i(0) = 0$. -/
lemma isVectorUnitSol_iff_forall_coord {d : ℕ} {F y : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsVectorUnitSol F y ↔
      ∀ i : Fin d, IsScalarUnitSol (fun t ↦ (F t).ofLp i) (fun t ↦ (y t).ofLp i) := by
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  constructor
  · intro hy i
    refine ⟨by simp [hy.1], ?_⟩
    rw [isScalarSol_def, ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨continuousOn_coord_euclidean hy.2.continuousOn i, fun T hT ↦ ?_⟩
    have hF_int : IntervalIntegrable F volume 0 T := hy.2.intervalIntegrable hT.le
    let pi := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
    refine ⟨⟨pi.integrable_comp hF_int.1, pi.integrable_comp hF_int.2⟩, fun t ht ↦ ?_⟩
    have hy_t := hy.2.eq_add_intervalIntegral ht.1
    have hrhs_int : IntervalIntegrable (fun s ↦ (-I) (y s) + F s) volume 0 t :=
      hy.2.intervalIntegrable_rhs ht.1
    have hproj := congrArg pi hy_t
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm pi hrhs_int] at hproj
    simpa [I, pi, smul_eq_mul] using hproj
  · intro hy
    have hy0 : y 0 = 0 := PiLp.ext fun i ↦ (hy i).1
    have hy_cont : ContinuousOn y (Ici 0) := by
      have hpi : ContinuousOn (fun t ↦ fun i : Fin d ↦ (y t).ofLp i) (Ici 0) :=
        continuousOn_pi.mpr fun i ↦ (hy i).2.continuousOn
      have hcomp := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn hpi
      exact hcomp.congr fun t _ ↦ rfl
    refine ⟨hy0, ?_⟩
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hy_cont, fun T hT ↦ ?_⟩
    have hF_int : IntervalIntegrable F volume 0 T := by
      have hF_eq : F = fun t ↦ ∑ i : Fin d, (F t).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        ext t j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hF_eq]
      have hsum : ∀ s : Finset (Fin d),
          IntervalIntegrable
            (fun t ↦ ∑ i ∈ s, (F t).ofLp i • EuclideanSpace.single i (1 : ℝ)) volume 0 T := by
        intro s
        classical
        refine Finset.induction_on s ?_ fun i s hi ih ↦ ?_
        · simp
        · simp only [Finset.sum_insert hi]
          have hi_int := (hy i).2.intervalIntegrable hT.le
          let L := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))
          have hL : IntervalIntegrable
              (fun t ↦ (F t).ofLp i • EuclideanSpace.single i (1 : ℝ)) volume 0 T :=
            ⟨L.integrable_comp hi_int.1, L.integrable_comp hi_int.2⟩
          exact hL.add ih
      exact hsum Finset.univ
    refine ⟨hF_int, fun t ht ↦ ?_⟩
    have hF_t : IntervalIntegrable F volume 0 t :=
      hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
    have hy_t : IntervalIntegrable y volume 0 t :=
      (hy_cont.mono fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht.1 ▸ h).1).intervalIntegrable
    have hy_neg : IntervalIntegrable (fun s ↦ (-I) (y s)) volume 0 t :=
      ⟨(-I).integrable_comp hy_t.1, (-I).integrable_comp hy_t.2⟩
    have hrhs_int := hy_neg.add hF_t
    refine PiLp.ext fun i ↦ ?_
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (y t) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (y 0 + ∫ s in (0 : ℝ)..t, ((-I) (y s) + F s))
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i) hrhs_int]
    have hi := (hy i).2.eq_add_intervalIntegral ht.1
    simpa [I, smul_eq_mul] using hi

/-! ### 3. Variation of Constants and Differentiability -/

private lemma exp_smul_neg_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (v : E) :
    NormedSpace.exp (t • (-(ContinuousLinearMap.id ℝ E))) v = Real.exp (-t) • v := by
  rw [← ContinuousLinearMap.one_def, smul_neg, ← neg_smul, NormedSpace.exp_real_smul_one]
  simp

private lemma linear_voc_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) {F : ℝ → E} (hF : ContinuousOn F (Ici 0)) (ζ : E) :
    let F₀ : ℝ → E := fun s ↦ F (max s 0)
    let x : ℝ → E := fun t ↦
      NormedSpace.exp (t • B) ζ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) (F₀ s)
    ∀ t : ℝ, HasDerivAt x (B (x t) + F₀ t) t := by
  intro F₀ x t
  have hF₀ : Continuous F₀ :=
    hF.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let g : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • B) (F₀ s)
  have hg : Continuous g :=
    ((differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg).clm_apply hF₀
  let G : ℝ → E := fun r ↦ ζ + ∫ s in (0 : ℝ)..r, g s
  have hG_deriv : HasDerivAt G (g t) t := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add ζ
  have hx_eq : x = fun r ↦ NormedSpace.exp (r • B) (G r) := by
    ext r
    have hsplit : (fun s ↦ NormedSpace.exp ((r - s) • B) (F₀ s)) =
        fun s ↦ NormedSpace.exp (r • B) (g s) := by
      ext s
      rw [sub_eq_add_neg, ContinuousLinearMap.exp_add_smul_apply]
    dsimp only [x, G]
    rw [hsplit, ContinuousLinearMap.intervalIntegral_comp_comm _ (hg.intervalIntegrable 0 r),
      map_add]
  rw [hx_eq]
  refine ((hasDerivAt_exp_smul_const' B t).clm_apply hG_deriv).congr_deriv ?_
  have hexp_inv : NormedSpace.exp (t • B) (g t) = F₀ t := by
    dsimp only [g]
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]
  rw [mul_apply_eq_comp, hexp_inv]

/-- Variation-of-constants representation for `IsVectorSol`. -/
lemma IsVectorSol.eq_variationOfConstants {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x) {t : ℝ} (ht : 0 ≤ t) :
    x t = NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (x 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (F s) := by
  simpa only [sub_zero] using ODE.IsLinearCaratheodorySolFrom.eq_variationOfConstants hx ht

/-- Variation-of-constants representation for `IsVectorUnitSol`. -/
lemma IsVectorUnitSol.eq_variationOfConstants {d : ℕ} {F y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsVectorUnitSol F y) {t : ℝ} (ht : 0 ≤ t) :
    y t = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • F s := by
  have hvoc := ODE.IsLinearCaratheodorySolFrom.eq_variationOfConstants hy.2 ht
  rw [hy.1, map_zero, zero_add] at hvoc
  exact hvoc.trans (intervalIntegral.integral_congr fun s _ ↦ exp_smul_neg_id (t - s) (F s))

/-- Uniqueness on $[0, \infty)$ for `IsVectorSol` with a common initial value. -/
lemma IsVectorSol.eqOn_Ici {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hx₁ : IsVectorSol A F x₁)
    (hx₂ : IsVectorSol A F x₂) (h0 : x₁ 0 = x₂ 0) :
    Set.EqOn x₁ x₂ (Ici 0) := fun t ht ↦ by
  rw [hx₁.eq_variationOfConstants ht, hx₂.eq_variationOfConstants ht, h0]

/-- Uniqueness on $[0, \infty)$ for `IsVectorUnitSol`. -/
lemma IsVectorUnitSol.eqOn_Ici {d : ℕ} {F y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy₁ : IsVectorUnitSol F y₁) (hy₂ : IsVectorUnitSol F y₂) :
    Set.EqOn y₁ y₂ (Ici 0) := fun t ht ↦ by
  rw [hy₁.eq_variationOfConstants ht, hy₂.eq_variationOfConstants ht]

/-- Existence of a solution to `IsVectorSol A F` with prescribed initial value $\zeta$, given by
variation of constants. -/
lemma IsVectorSol.exists_eq_variationOfConstants {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d), x 0 = ζ ∧ IsVectorSol A F x ∧
      ∀ t ≥ 0, x t = NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) ζ +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (F s) := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let F₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ F (max s 0)
  let x : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    NormedSpace.exp (t • B) ζ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) (F₀ s)
  have hx0 : x 0 = ζ := by
    dsimp only [x]
    rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, intervalIntegral.integral_same,
      add_zero]
  have hderiv := linear_voc_hasDerivAt B hF ζ
  have hx_sol : IsVectorSol A F x := by
    refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t ht ↦ ?_) fun T hT ↦
      intervalIntegrable_of_continuousOn_Ici hF le_rfl hT.le
    refine (hderiv t).congr_deriv ?_
    dsimp only [x, F₀]
    rw [max_eq_left ht]
  refine ⟨x, hx0, hx_sol, fun t ht ↦ ?_⟩
  simpa only [hx0] using hx_sol.eq_variationOfConstants ht

/-- Existence of a solution to `IsVectorUnitSol F`, given by variation of constants. -/
lemma IsVectorUnitSol.exists_eq_variationOfConstants {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin d), IsVectorUnitSol F y ∧
      ∀ t ≥ 0, y t = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • F s := by
  let B := -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
  let F₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ F (max s 0)
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    NormedSpace.exp (t • B) 0 + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) (F₀ s)
  have hy0 : y 0 = 0 := by simp [y]
  have hderiv := linear_voc_hasDerivAt B hF 0
  have hy_sol : IsVectorUnitSol F y := by
    refine ⟨hy0, ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t ht ↦ ?_) fun T hT ↦
      intervalIntegrable_of_continuousOn_Ici hF le_rfl hT.le⟩
    refine (hderiv t).congr_deriv ?_
    dsimp only [y, F₀]
    rw [max_eq_left ht]
  exact ⟨y, hy_sol, fun t ht ↦ hy_sol.eq_variationOfConstants ht⟩

/-- Existence and uniqueness on $[0, \infty)$ of the solution to `IsVectorUnitSol F`. -/
lemma IsVectorUnitSol.exists_unique_eq_variationOfConstants {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin d), IsVectorUnitSol F y ∧
      (∀ y' : ℝ → EuclideanSpace ℝ (Fin d), IsVectorUnitSol F y' → Set.EqOn y' y (Ici 0)) ∧
      ∀ t ≥ 0, y t = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • F s := by
  obtain ⟨y, hy, hvoc⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  exact ⟨y, hy, fun y' hy' ↦ hy'.eqOn_Ici hy, hvoc⟩

/-- Classical differentiability of `IsVectorSol` at every $t > 0$ when $F$ is continuous on
$[0, \infty)$. -/
lemma IsVectorSol.hasDerivAt_of_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (Matrix.toEuclideanCLM (𝕜 := ℝ) A (x t) + F t) t := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let F₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ F (max s 0)
  let x₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
    NormedSpace.exp (r • B) (x 0) + ∫ s in (0 : ℝ)..r, NormedSpace.exp ((r - s) • B) (F₀ s)
  have hx_eq : x =ᶠ[𝓝 t] x₀ := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [hx.eq_variationOfConstants hr.le]
    dsimp only [x₀]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.le] at hs
    simp [F₀, max_eq_left hs.1, B]
  have hd : HasDerivAt x₀ (B (x₀ t) + F₀ t) t := linear_voc_hasDerivAt B hF (x 0) t
  have hx₀t : x₀ t = x t := hx_eq.eq_of_nhds.symm
  have hF₀t : F₀ t = F t := by simp [F₀, max_eq_left ht.le]
  rw [hx₀t, hF₀t] at hd
  exact hd.congr_of_eventuallyEq hx_eq

/-- Value of `deriv x t` for `IsVectorSol` at every $t > 0$ when $F$ is continuous on
$[0, \infty)$. -/
lemma IsVectorSol.deriv_of_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) {t : ℝ} (ht : 0 < t) :
    deriv x t = Matrix.toEuclideanCLM (𝕜 := ℝ) A (x t) + F t :=
  (hx.hasDerivAt_of_pos hF ht).deriv

/-! ### 4. Section 4.1 Representations, Moving-Average Identity, and Hurwitz Decay -/

/-- Bidirectional variation-of-constants representation expressing $x$ in terms of the unit-damping
auxiliary solution $y$:
$x(t) = y(t) + e^{tA} x(0) + \int_0^t e^{(t-s)A} (I_d + A) y(s)\,ds$ for $t \ge 0$. -/
theorem decomposition_x_rep_y {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x)
    (hy : IsVectorUnitSol F y) {t : ℝ} (ht : 0 ≤ t) :
    x t = y t + NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (x 0) +
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
            Matrix.toEuclideanCLM (𝕜 := ℝ) A) (y s)) := by
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let z : ℝ → EuclideanSpace ℝ (Fin d) := x - y
  let G : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (I + B) (y s)
  have hz : IsVectorSol A G z := by
    rw [isVectorSol_def, ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hx.continuousOn.sub hy.2.continuousOn, fun T hT ↦ ?_⟩
    have hG_int : IntervalIntegrable G volume 0 T :=
      ((I + B).continuous.comp_continuousOn
        (hy.2.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT.le
    refine ⟨hG_int, fun r hr ↦ ?_⟩
    have h1 := hx.eq_add_intervalIntegral hr.1
    have h2 := hy.2.eq_add_intervalIntegral hr.1
    have hint := intervalIntegral.integral_sub
      (hx.intervalIntegrable_rhs hr.1) (hy.2.intervalIntegrable_rhs hr.1)
    have hfun : (fun s ↦ B (x s) + F s - ((-I) (y s) + F s)) =
        fun s ↦ B (z s) + G s := by
      ext s
      simp only [z, G, I, Pi.sub_apply, add_apply, neg_apply, ContinuousLinearMap.id_apply, map_sub]
      abel_nf
    have hz0 : z 0 = x 0 := by simp [z, hy.1]
    dsimp only [z]
    rw [Pi.sub_apply, h1, h2]
    calc x 0 + (∫ s in (0 : ℝ)..r, (B (x s) + F s)) -
          (y 0 + ∫ s in (0 : ℝ)..r, ((-I) (y s) + F s))
      _ = x 0 + ((∫ s in (0 : ℝ)..r, (B (x s) + F s)) -
            ∫ s in (0 : ℝ)..r, ((-I) (y s) + F s)) := by rw [hy.1]; abel
      _ = z 0 + ∫ s in (0 : ℝ)..r, (B (z s) + G s) := by
          rw [← hint, hfun, hz0]
  have hvoc := hz.eq_variationOfConstants ht
  have hz0 : z 0 = x 0 := by simp [z, hy.1]
  have hzt : z t = x t - y t := rfl
  rw [hzt, hz0] at hvoc
  rw [eq_add_of_sub_eq' hvoc]
  abel

/-- Bidirectional variation-of-constants representation expressing the unit-damping auxiliary
solution $y$ in terms of $x$:
$y(t) = x(t) - e^{-t} x(0) - \int_0^t e^{-(t-s)} (I_d + A) x(s)\,ds$ for $t \ge 0$. -/
theorem decomposition_y_rep_x {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x)
    (hy : IsVectorUnitSol F y) {t : ℝ} (ht : 0 ≤ t) :
    y t = x t - Real.exp (-t) • x 0 -
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s)) •
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
            Matrix.toEuclideanCLM (𝕜 := ℝ) A) (x s)) := by
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let g₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ F s + (I + B) (x s)
  have hx_sol' : ODE.IsLinearCaratheodorySolFrom (-I) g₁ 0 x := by
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hx.continuousOn, fun T hT ↦ ?_⟩
    have hg₁_int : IntervalIntegrable g₁ volume 0 T :=
      (hx.intervalIntegrable hT.le).add
        (((I + B).continuous.comp_continuousOn
          (hx.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT.le)
    refine ⟨hg₁_int, fun r hr ↦ ?_⟩
    have hfun : (fun s ↦ B (x s) + F s) = fun s ↦ (-I) (x s) + g₁ s := by
      ext s
      simp only [g₁, I, add_apply, neg_apply, ContinuousLinearMap.id_apply]
      abel_nf
    rw [← hfun]
    exact hx.eq_add_intervalIntegral hr.1
  have hvoc := hx_sol'.eq_variationOfConstants ht
  rw [sub_zero, exp_smul_neg_id] at hvoc
  have hcongr : ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • (-I)) (g₁ s) =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(t - s)) • F s + Real.exp (-(t - s)) • ((I + B) (x s))) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [exp_smul_neg_id, smul_add]
  have h1_int : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) • F s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hF_on : IntegrableOn F (Icc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hx.intervalIntegrable ht)
    have hc : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
    refine hF_on.norm.mono' (hc.aestronglyMeasurable.smul hF_on.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hs.2]))
  have h2_int :
      IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) • ((I + B) (x s))) volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ Real.exp (-(t - s)) • ((I + B) (x s))) (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.smul
        ((I + B).continuous.comp_continuousOn hx.continuousOn)
    exact intervalIntegrable_of_continuousOn_Ici hcont le_rfl ht
  rw [hcongr, intervalIntegral.integral_add h1_int h2_int, ← hy.eq_variationOfConstants ht] at hvoc
  rw [hvoc]
  abel

/-- Vector moving-average identity: for $0 \le \theta$ and $0 \le t$,
$\int_{(t-\theta)^+}^t F(s)\,ds = x(t) - x((t-\theta)^+) - A \int_{(t-\theta)^+}^t x(s)\,ds$. -/
theorem IsVectorSol.movingAvg_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x)
    {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    movingAvg F θ t =
      x t - x (max (t - θ) 0) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (∫ s in max (t - θ) 0..t, x s) := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have ha : 0 ≤ max (t - θ) 0 := le_max_right _ _
  have hat : max (t - θ) 0 ≤ t := max_le (sub_le_self t hθ) ht
  have hx_a := hx.eq_add_intervalIntegral ha
  have hx_t := hx.eq_add_intervalIntegral ht
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hx.intervalIntegrable_rhs ha)
    ((hx.intervalIntegrable_rhs ht).mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le ha hat) right_mem_uIcc))
  have hsub : x t - x (max (t - θ) 0) =
      ∫ s in max (t - θ) 0..t, (B (x s) + F s) := by
    rw [hx_t, hx_a, ← hsplit]
    abel
  have hx_int : IntervalIntegrable x volume (max (t - θ) 0) t :=
    intervalIntegrable_of_continuousOn_Ici hx.continuousOn ha ht
  have hAx_int : IntervalIntegrable (fun s ↦ B (x s)) volume (max (t - θ) 0) t :=
    ⟨B.integrable_comp hx_int.1, B.integrable_comp hx_int.2⟩
  have hF_int : IntervalIntegrable F volume (max (t - θ) 0) t :=
    (hx.intervalIntegrable ht).mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ha hat) right_mem_uIcc)
  rw [intervalIntegral.integral_add hAx_int hF_int,
    ContinuousLinearMap.intervalIntegral_comp_comm B hx_int] at hsub
  rw [movingAvg_def, hsub]
  dsimp only [B]
  abel

/-- Exponential decay of the fundamental matrix operator $\exp(t A)$ for Hurwitz-stable
$A \in \mathbb{R}^{d \times d}$. -/
theorem IsHurwitzStable.exists_exp_decay_toEuclideanCLM {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t ≥ 0,
        ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤ K * Real.exp (-α * t) :=
  ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA).exists_exp_decay

end Papers.arxiv_2410_16421
