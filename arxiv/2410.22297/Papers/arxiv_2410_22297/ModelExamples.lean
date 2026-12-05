/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg1Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
# Section 5 Model Selection Problem and Joint Intended-Domain Witnesses

Formalizes the regularized stochastic minimax model-selection problem and nonconvex binary
classification losses from Section 5 of Tran-Dinh, Tran, and Nguyen, *"Shuffling Gradient-Based
Methods for Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`, NeurIPS 2024,
CC BY 4.0), together with non-degenerate $p = q = m = n = 2$ Euclidean witnesses jointly
inhabiting all standing hypotheses of both the nonconvex-linear `(NL)` and nonconvex-strongly
concave `(NC)` settings under standard Lean axioms.

## Main declarations

- **Section 5 $\ell_1$-ball dual reformulation and stochastic minimax setup**:
  `l1Norm`, `l1UnitBall`, `inGamma0_charIndicator_l1UnitBall`,
  `assumptionA2_of_charIndicator_l1UnitBall`, `iSup_eq_sSup_inner_l1UnitBall`,
  `NLSetup.phi0_eq_iSup_of_id_l1UnitBall`, `stochasticMinimaxNLSetup`,
  `stochasticMinimaxNLSetup_Psi0_eq`.
- **Section 5 nonconvex binary classification losses**:
  `binaryLoss1`, `binaryLoss2`, `binaryLoss3`, `binaryLoss4`, `binaryLoss1_nonneg`,
  `binaryLoss2_nonneg`, `binaryLoss3_nonneg`, `binaryLoss4_nonneg`,
  `binaryModelSelectionLosses`, `stochasticMinimaxNLSetup_binaryModelSelection_Psi0_eq`.
- **Nonconvex-linear `(NL)` joint witness ($p = q = m = n = 2$)**:
  `NLSetup.mkAlg1EpochTrace`, `NLSetup.isAlg1Epoch_mkAlg1EpochTrace`,
  `nlIntendedWitness`, `nlIntendedWitness_joint_hypotheses`,
  `nlIntendedWitness_option1_ne_option2`.
- **Nonconvex-strongly-concave `(NC)` joint witness ($p = q = n = 2$)**:
  `ncIntendedWitness`, `ncIntendedWitness_assumptionA0`, `ncIntendedWitness_assumptionA2`,
  `ncIntendedWitness_assumptionA3_NC`, `ncIntendedWitness_assumptionA3`,
  `ncIntendedWitness_assumptionA4`, `ncIntendedWitness_assumptionA5`,
  `ncIntendedWitness_joint_hypotheses`.

## Source correspondence

- `sections/SGM_main_paper_numexp.tex`: `\eqref{eq:min_max_stochastic_opt}` (lines 10-20) and
  the four nonconvex binary classification losses $F_{i,1}, \dots, F_{i,4}$ (lines 21-23).
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

/-! ### Section 5: $\ell_1$-norm ball and dual reformulation (`\eqref{eq:min_max_stochastic_opt}`)
-/

/-- The $\ell_1$-norm $\|u\|_1 := \sum_{j=1}^m |u_j|$ on `Euc m`. -/
def l1Norm {m : ℕ} (u : Euc m) : ℝ :=
  ∑ j : Fin m, |u j|

@[grind =]
theorem l1Norm_apply {m : ℕ} (u : Euc m) : l1Norm u = ∑ j : Fin m, |u j| := by rfl

/-- The closed unit $\ell_1$-ball $\{u \in \mathbb{R}^m : \|u\|_1 \le 1\}$. -/
def l1UnitBall (m : ℕ) : Set (Euc m) :=
  {u : Euc m | l1Norm u ≤ 1}

@[grind =]
theorem mem_l1UnitBall_iff {m : ℕ} (u : Euc m) : u ∈ l1UnitBall m ↔ l1Norm u ≤ 1 := by rfl

theorem l1Norm_nonneg {m : ℕ} (u : Euc m) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1Norm_zero (m : ℕ) : l1Norm (0 : Euc m) = 0 := by
  simp [l1Norm_apply]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [ih hfs, mul_nonneg hfa hsum_nn]

/-- The Euclidean $\ell_2$-norm is bounded above by the $\ell_1$-norm: $\|u\| \le \|u\|_1$. -/
theorem norm_le_l1Norm {m : ℕ} (u : Euc m) : ‖u‖ ≤ l1Norm u := by
  have hsq : ‖u‖ ^ 2 ≤ l1Norm u ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have h1 : (∑ j : Fin m, inner ℝ (u j) (u j)) = ∑ j : Fin m, |u j| ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    rw [h1, l1Norm_apply]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _
  exact (sq_le_sq₀ (norm_nonneg u) (l1Norm_nonneg u)).mp hsq

theorem zero_mem_l1UnitBall (m : ℕ) : (0 : Euc m) ∈ l1UnitBall m := by
  simp [mem_l1UnitBall_iff, l1Norm_zero]

theorem l1UnitBall_nonempty (m : ℕ) : (l1UnitBall m).Nonempty :=
  ⟨0, zero_mem_l1UnitBall m⟩

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hga : Continuous (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : Continuous (fun x ↦ ∑ i ∈ s, g i x) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ g a x + ∑ i ∈ s, g i x) := hga.add hgs
    simpa only [Finset.sum_insert ha] using hadd

theorem isClosed_l1UnitBall (m : ℕ) : IsClosed (l1UnitBall m) := by
  have hcont : Continuous (l1Norm : Euc m → ℝ) :=
    continuous_sum_finset Finset.univ fun j _ ↦ (PiLp.continuous_apply 2 _ j).abs
  exact isClosed_le hcont continuous_const

theorem convex_l1UnitBall (m : ℕ) : Convex ℝ (l1UnitBall m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_l1UnitBall_iff] at hx hy ⊢
  calc l1Norm (a • x + b • y)
      = ∑ j : Fin m, |a * x j + b * y j| := by
        simp only [l1Norm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    _ ≤ ∑ j : Fin m, (a * |x j| + b * |y j|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc |a * x j + b * y j|
            ≤ |a * x j| + |b * y j| := abs_add_le _ _
          _ = a * |x j| + b * |y j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * l1Norm x + b * l1Norm y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l1Norm_apply,
          l1Norm_apply]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- Every vector in the unit $\ell_1$-ball has Euclidean norm at most $1$. -/
theorem norm_le_one_of_mem_l1UnitBall {m : ℕ} {u : Euc m} (hu : u ∈ l1UnitBall m) :
    ‖u‖ ≤ 1 :=
  (norm_le_l1Norm u).trans hu

/-- The characteristic indicator of the unit $\ell_1$-ball belongs to $\Gamma_0(\mathbb{R}^m)$. -/
theorem inGamma0_charIndicator_l1UnitBall (m : ℕ) :
    InGamma0 (charIndicator (l1UnitBall m)) :=
  inGamma0_charIndicator_iff.mpr
    ⟨l1UnitBall_nonempty m, isClosed_l1UnitBall m, convex_l1UnitBall m⟩

theorem isStronglyConvexWith_zero_charIndicator_l1UnitBall (m : ℕ) :
    IsStronglyConvexWith 0 (charIndicator (l1UnitBall m)) :=
  isStronglyConvexWith_zero_iff.mpr (inGamma0_charIndicator_l1UnitBall m).convex_epigraph

/-- When $h = \delta_{\|\cdot\|_1 \le 1}$, `AssumptionA2` holds with $\mu_h = 0$ and $M_h = 1$. -/
theorem assumptionA2_of_charIndicator_l1UnitBall {p m n : ℕ} (P : MinimaxProblem p m n)
    (hh : P.h = charIndicator (l1UnitBall m)) :
    P.AssumptionA2 0 1 where
  mu_nonneg := le_rfl
  Mh_nonneg := zero_le_one
  strongConvex := hh ▸ isStronglyConvexWith_zero_charIndicator_l1UnitBall m
  dom_bounded u hu := by
    refine norm_le_one_of_mem_l1UnitBall ?_
    by_contra hnot
    exact hu (by simp [hh, charIndicator_of_notMem hnot])

private lemma single_one_mem_l1UnitBall {m : ℕ} (j₀ : Fin m) :
    EuclideanSpace.single j₀ (1 : ℝ) ∈ l1UnitBall m := by
  rw [mem_l1UnitBall_iff, l1Norm_apply]
  have hsum : (∑ j : Fin m, |(EuclideanSpace.single j₀ (1 : ℝ) : Euc m) j|) =
      ∑ j : Fin m, if j = j₀ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp

private lemma inner_le_of_mem_l1UnitBall {m : ℕ} {v u : Euc m} (hv : ∀ j : Fin m, 0 ≤ v j)
    {M : ℝ} (hM0 : 0 ≤ M) (hvM : ∀ j : Fin m, v j ≤ M) (hu : u ∈ l1UnitBall m) :
    ⟪v, u⟫ ≤ M := by
  rw [PiLp.inner_apply]
  calc ∑ j : Fin m, inner ℝ (v j) (u j)
      = ∑ j : Fin m, u j * v j := by simp [mul_comm]
    _ ≤ ∑ j : Fin m, |u j| * M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc u j * v j
            ≤ |u j| * v j := mul_le_mul_of_nonneg_right (le_abs_self _) (hv j)
          _ ≤ |u j| * M := mul_le_mul_of_nonneg_left (hvM j) (abs_nonneg _)
    _ = l1Norm u * M := by rw [← Finset.sum_mul, l1Norm_apply]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hu hM0
    _ = M := one_mul M

/-- Dual representation of the componentwise maximum for nonnegative $v \in \mathbb{R}_+^m$:
$\max_{1 \le j \le m} v_j = \sup_{\|u\|_1 \le 1} \langle v, u \rangle$. -/
theorem iSup_eq_sSup_inner_l1UnitBall {m : ℕ} (hm : 0 < m) {v : Euc m}
    (hv : ∀ j : Fin m, 0 ≤ v j) :
    (⨆ j : Fin m, v j) = sSup ((fun u : Euc m ↦ ⟪v, u⟫) '' l1UnitBall m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hiSup : (⨆ j : Fin m, v j) = v jMax :=
    le_antisymm (ciSup_le fun j ↦ hjMax j (Finset.mem_univ j))
      (le_ciSup (Finite.bddAbove_range v) jMax)
  have hgreat : IsGreatest ((fun u : Euc m ↦ ⟪v, u⟫) '' l1UnitBall m) (v jMax) := by
    refine ⟨⟨EuclideanSpace.single jMax (1 : ℝ), single_one_mem_l1UnitBall jMax, ?_⟩, ?_⟩
    · simp [EuclideanSpace.inner_single_right]
    · rintro _ ⟨u, hu, rfl⟩
      exact inner_le_of_mem_l1UnitBall hv (hv jMax) (fun j ↦ hjMax j (Finset.mem_univ j)) hu
  rw [hiSup, hgreat.csSup_eq]

/-- `EReal` Fenchel-conjugate dual representation of `NLSetup.phi0` when $K = I$ and
$h = \delta_{\|\cdot\|_1 \le 1}$: for $v \in \mathbb{R}_+^m$,
$\phi_0(v) = \max_{1 \le j \le m} v_j$. -/
theorem NLSetup.phi0_eq_iSup_of_id_l1UnitBall {p m n : ℕ} (S : NLSetup p m m n) (hm : 0 < m)
    (hK : S.K = ContinuousLinearMap.id ℝ (Euc m))
    (hh : S.h = charIndicator (l1UnitBall m)) {v : Euc m} (hv : ∀ j : Fin m, 0 ≤ v j) :
    S.phi0 v = (((⨆ j : Fin m, v j) : ℝ) : EReal) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hiSup : (⨆ j : Fin m, v j) = v jMax :=
    le_antisymm (ciSup_le fun j ↦ hjMax j (Finset.mem_univ j))
      (le_ciSup (Finite.bddAbove_range v) jMax)
  rw [hiSup, NLSetup.phi0_apply, TauCeti.fenchelConjugate_apply, hh, hK]
  refine le_antisymm (iSup_le fun u ↦ ?_) ?_
  · by_cases hu : u ∈ l1UnitBall m
    · rw [charIndicator_of_mem hu, sub_zero]
      have hin : innerₗ (Euc m) u ((ContinuousLinearMap.id ℝ (Euc m)).adjoint v) = ⟪v, u⟫ := by
        rw [innerₗ_apply_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          real_inner_comm]
      rw [hin, EReal.coe_le_coe_iff]
      exact inner_le_of_mem_l1UnitBall hv (hv jMax) (fun j ↦ hjMax j (Finset.mem_univ j)) hu
    · rw [charIndicator_of_notMem hu, EReal.sub_top]
      exact bot_le
  · refine le_iSup_of_le (EuclideanSpace.single jMax (1 : ℝ)) ?_
    rw [charIndicator_of_mem (single_one_mem_l1UnitBall jMax), sub_zero, innerₗ_apply_apply,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      EuclideanSpace.inner_single_left]
    simp

private lemma inGamma0_half_mul_norm_sq {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    InGamma0 (fun w : Euc p ↦ (((lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) := by
  have hsc : IsStronglyConvexWith 0 (fun w : Euc p ↦ (((lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) :=
    (isStronglyConvexWith_half_mul_norm_sq (H := Euc p) lam).mono hlam
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    EReal.continuous_coe_iff.mpr (continuous_const.mul (continuous_norm.pow 2))
      |>.lowerSemicontinuous,
    isStronglyConvexWith_zero_iff.mp hsc⟩

private lemma hasFDerivAt_half_norm_sq {q : ℕ} (u : Euc q) :
    HasFDerivAt (fun z : Euc q ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ u) u := by
  have h1 := ((hasFDerivAt_id u).norm_sq).const_mul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, id_eq]
  ring

/-- Canonical `NLSetup` formulation for the Section 5 regularized stochastic minimax problem
$$\min_{w \in \mathbb{R}^p} \Bigl\{ \max_{1 \le j \le m}
  \Bigl\{ \frac{1}{n} \sum_{i=1}^n F_{i, j}(w) \Bigr\} + \frac{\lambda}{2}\|w\|^2 \Bigr\}$$
with smoothing function $b(u) := \frac{1}{2}\|u\|^2$ on the unit $\ell_1$-ball. -/
def stochasticMinimaxNLSetup {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    NLSetup p m m n where
  FComp i w := WithLp.toLp 2 (fun j ↦ lossComp i j w)
  K := ContinuousLinearMap.id ℝ (Euc m)
  f w := (((lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal)
  h := charIndicator (l1UnitBall m)
  hn := hn
  hf := inGamma0_half_mul_norm_sq hlam
  hh := inGamma0_charIndicator_iff.mpr
    ⟨⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), single_one_mem_l1UnitBall ⟨0, hm⟩⟩,
      isClosed_l1UnitBall m, convex_l1UnitBall m⟩
  b u := (1 / 2 : ℝ) * ‖u‖ ^ 2
  gradB := id
  hb_deriv := hasFDerivAt_half_norm_sq
  hb_strong := isStronglyConvexWith_coe_iff.mp
    (by simpa using isStronglyConvexWith_half_mul_norm_sq (H := Euc m) 1)

@[simp, grind =]
theorem stochasticMinimaxNLSetup_FComp {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (i : Fin n) (w : Euc p) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).FComp i w =
      WithLp.toLp 2 (fun j ↦ lossComp i j w) := by rfl

@[simp, grind =]
theorem stochasticMinimaxNLSetup_K {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).K =
      ContinuousLinearMap.id ℝ (Euc m) := by rfl

@[simp, grind =]
theorem stochasticMinimaxNLSetup_f {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (w : Euc p) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).f w =
      (((lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem stochasticMinimaxNLSetup_h {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).h =
      charIndicator (l1UnitBall m) := by rfl

@[simp, grind =]
theorem stochasticMinimaxNLSetup_b {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (u : Euc m) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).b u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl

@[simp, grind =]
theorem stochasticMinimaxNLSetup_gradB {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (u : Euc m) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).gradB u = u := by rfl

/-- `stochasticMinimaxNLSetup` satisfies `AssumptionA2` with $\mu_h = 0$ and $M_h = 1$. -/
theorem stochasticMinimaxNLSetup_assumptionA2 {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).toMinimaxProblem.AssumptionA2 0 1 :=
  assumptionA2_of_charIndicator_l1UnitBall _
    ((NLSetup.toMinimaxProblem_h _).trans (stochasticMinimaxNLSetup_h hm hn lossComp lam hlam))

/-- For nonnegative component losses $F_{i, j}(w) \ge 0$, the composite objective `Psi0` of
`stochasticMinimaxNLSetup` equals the regularized finite-sum maximum objective:
$$\Psi_0(w) = \max_{1 \le j \le m} \Bigl\{ \frac{1}{n} \sum_{i=1}^n F_{i, j}(w) \Bigr\}
  + \frac{\lambda}{2}\|w\|^2.$$ -/
theorem stochasticMinimaxNLSetup_Psi0_eq {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lossComp : Fin n → Fin m → Euc p → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (w : Euc p)
    (hloss_nn : ∀ (i : Fin n) (j : Fin m), 0 ≤ lossComp i j w) :
    (stochasticMinimaxNLSetup hm hn lossComp lam hlam).toMinimaxProblem.Psi0 w =
      ((((⨆ j : Fin m, (n : ℝ)⁻¹ * ∑ i : Fin n, lossComp i j w) +
        (lam / 2) * ‖w‖ ^ 2 : ℝ)) : EReal) := by
  let S := stochasticMinimaxNLSetup hm hn lossComp lam hlam
  have hFAvg_apply : ∀ j : Fin m, S.FAvg w j = (n : ℝ)⁻¹ * ∑ i : Fin n, lossComp i j w := by
    intro j
    simp [S, NLSetup.FAvg_apply]
  have hFAvg_nn : ∀ j : Fin m, 0 ≤ S.FAvg w j := by
    intro j
    rw [hFAvg_apply j]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ hloss_nn i j)
  rw [MinimaxProblem.Psi0_apply, ← S.phi0_FAvg_eq_Phi0 w,
    S.phi0_eq_iSup_of_id_l1UnitBall hm rfl rfl hFAvg_nn]
  simp only [hFAvg_apply, NLSetup.toMinimaxProblem_f, stochasticMinimaxNLSetup_f, ← EReal.coe_add]

/-! ### Section 5: Four nonconvex binary classification losses -/

/-- First nonconvex binary classification loss
$F_{i, 1}(w) := 1 - \tanh(b_i \langle a_i, w \rangle)$. -/
def binaryLoss1 {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) : ℝ :=
  1 - Real.tanh (b * ⟪a, w⟫)

@[grind =]
theorem binaryLoss1_apply {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    binaryLoss1 a b w = 1 - Real.tanh (b * ⟪a, w⟫) := by rfl

theorem binaryLoss1_nonneg {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    0 ≤ binaryLoss1 a b w := by
  rw [binaryLoss1_apply, sub_nonneg, Real.tanh_eq_sinh_div_cosh,
    div_le_one (Real.cosh_pos _)]
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-(b * ⟪a, w⟫))]

/-- Second nonconvex binary classification loss
$F_{i, 2}(w) := \log(1 + \exp(-b_i \langle a_i, w \rangle))
  - \log(1 + \exp(-b_i \langle a_i, w \rangle - 1))$. -/
def binaryLoss2 {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) : ℝ :=
  Real.log (1 + Real.exp (-b * ⟪a, w⟫)) - Real.log (1 + Real.exp (-b * ⟪a, w⟫ - 1))

@[grind =]
theorem binaryLoss2_apply {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    binaryLoss2 a b w =
      Real.log (1 + Real.exp (-b * ⟪a, w⟫)) -
        Real.log (1 + Real.exp (-b * ⟪a, w⟫ - 1)) := by rfl

theorem binaryLoss2_nonneg {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    0 ≤ binaryLoss2 a b w := by
  rw [binaryLoss2_apply, sub_nonneg]
  refine Real.log_le_log (by positivity) ?_
  linarith [Real.exp_le_exp.mpr (by linarith : -b * ⟪a, w⟫ - 1 ≤ -b * ⟪a, w⟫)]

/-- Third nonconvex binary classification loss
$F_{i, 3}(w) := \bigl(1 - \frac{1}{\exp(-b_i \langle a_i, w \rangle) + 1}\bigr)^2$. -/
def binaryLoss3 {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) : ℝ :=
  (1 - 1 / (Real.exp (-b * ⟪a, w⟫) + 1)) ^ 2

@[grind =]
theorem binaryLoss3_apply {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    binaryLoss3 a b w = (1 - 1 / (Real.exp (-b * ⟪a, w⟫) + 1)) ^ 2 := by rfl

theorem binaryLoss3_nonneg {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    0 ≤ binaryLoss3 a b w :=
  sq_nonneg _

/-- Fourth binary classification (logistic) loss
$F_{i, 4}(w) := \log(1 + \exp(-b_i \langle a_i, w \rangle))$. -/
def binaryLoss4 {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) : ℝ :=
  Real.log (1 + Real.exp (-b * ⟪a, w⟫))

@[grind =]
theorem binaryLoss4_apply {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    binaryLoss4 a b w = Real.log (1 + Real.exp (-b * ⟪a, w⟫)) := by rfl

theorem binaryLoss4_nonneg {p : ℕ} (a : Euc p) (b : ℝ) (w : Euc p) :
    0 ≤ binaryLoss4 a b w :=
  Real.log_nonneg (by linarith [Real.exp_pos (-b * ⟪a, w⟫)])

/-- The 4-model family $F_{i, 1}, F_{i, 2}, F_{i, 3}, F_{i, 4}$ ($m = 4$) for labeled binary
classification data $(a_i, b_i)_{i=1}^n$. -/
def binaryModelSelectionLosses {p n : ℕ} (samples : Fin n → Euc p × ℝ)
    (i : Fin n) (j : Fin 4) (w : Euc p) : ℝ :=
  match j with
  | ⟨0, _⟩ => binaryLoss1 (samples i).1 (samples i).2 w
  | ⟨1, _⟩ => binaryLoss2 (samples i).1 (samples i).2 w
  | ⟨2, _⟩ => binaryLoss3 (samples i).1 (samples i).2 w
  | ⟨3, _⟩ => binaryLoss4 (samples i).1 (samples i).2 w

theorem binaryModelSelectionLosses_nonneg {p n : ℕ} (samples : Fin n → Euc p × ℝ)
    (i : Fin n) (j : Fin 4) (w : Euc p) :
    0 ≤ binaryModelSelectionLosses samples i j w := by
  fin_cases j
  · exact binaryLoss1_nonneg _ _ _
  · exact binaryLoss2_nonneg _ _ _
  · exact binaryLoss3_nonneg _ _ _
  · exact binaryLoss4_nonneg _ _ _

/-- Exact Section 5 model-selection equivalence for the 4 binary classification losses ($m = 4$). -/
theorem stochasticMinimaxNLSetup_binaryModelSelection_Psi0_eq {p n : ℕ} (hn : 0 < n)
    (samples : Fin n → Euc p × ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (w : Euc p) :
    (stochasticMinimaxNLSetup (by decide : 0 < 4) hn
      (binaryModelSelectionLosses samples) lam hlam).toMinimaxProblem.Psi0 w =
      ((((⨆ j : Fin 4, (n : ℝ)⁻¹ * ∑ i : Fin n, binaryModelSelectionLosses samples i j w) +
        (lam / 2) * ‖w‖ ^ 2 : ℝ)) : EReal) :=
  stochasticMinimaxNLSetup_Psi0_eq (by decide) hn (binaryModelSelectionLosses samples) lam hlam w
    fun i j ↦ binaryModelSelectionLosses_nonneg samples i j w

/-! ### Constructive Algorithm 1 epoch builder -/

namespace NLSetup

private def mkAlg1InnerLoop {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (wPrev : Euc p) (π πHat : Equiv.Perm (Fin n)) : ℕ → Fin (n + 1) → Euc p
  | 0 => fun _ ↦ wPrev
  | k + 1 =>
    let prev := S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat k
    if hk : k < n then
      let i : Fin n := ⟨k, hk⟩
      let fEst : Euc m :=
        if useOpt1 then S.alg1Option1FEst π wPrev (fun j ↦ prev j.castSucc) (k + 1)
        else S.FAvg wPrev
      let nextVal : Euc p :=
        prev i.castSucc - ((η : ℝ) / n) • S.alg1GradEst JComp γ πHat fEst (prev i.castSucc) i
      fun r : Fin (n + 1) ↦ if (r : ℕ) = k + 1 then nextVal else prev r
    else prev

private lemma mkAlg1InnerLoop_agree {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (wPrev : Euc p) (π πHat : Equiv.Perm (Fin n)) {k t : ℕ} (hkt : k ≤ t)
    {r : Fin (n + 1)} (hr : (r : ℕ) ≤ k) :
    S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat t r =
      S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat k r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hrk : (r : ℕ) ≠ k + d + 1 := by omega
    have hstep : S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat (k + d + 1) r =
        S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat (k + d) r := by
      dsimp only [mkAlg1InnerLoop]
      by_cases hk : k + d < n
      · simp only [hk, ↓reduceDIte, hrk, ↓reduceIte]
      · simp only [hk, ↓reduceDIte]
    exact hstep.trans (ih (Nat.le_add_right k d))

/-- Constructively execute one epoch of **Algorithm 1** (`alg:SGM1`) starting from `wPrev` with
permutations `π`, `πHat`, step size `η`, smoothing `γ`, and Option 1/2 flag `useOpt1`. -/
def mkAlg1EpochTrace {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (wPrev : Euc p) (π πHat : Equiv.Perm (Fin n)) : Alg1EpochTrace p m n :=
  let wInner := S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat n
  let fEst : Fin n → Euc m := fun i ↦
    if useOpt1 then S.alg1Option1FEst π wPrev (fun j ↦ wInner j.castSucc) ((i : ℕ) + 1)
    else S.FAvg wPrev
  { pi := π
    piHat := πHat
    wInner := wInner
    FEst := fEst
    gradEst := fun i ↦ S.alg1GradEst JComp γ πHat (fEst i) (wInner i.castSucc) i
    wNext := proximalOp S.f η (wInner ⟨n, Nat.lt_succ_self n⟩) }

@[simp, grind =] theorem mkAlg1EpochTrace_pi {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (wPrev : Euc p) (π πHat : Equiv.Perm (Fin n)) :
    (S.mkAlg1EpochTrace JComp γ η useOpt1 wPrev π πHat).pi = π := by rfl

@[simp, grind =] theorem mkAlg1EpochTrace_piHat {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (wPrev : Euc p) (π πHat : Equiv.Perm (Fin n)) :
    (S.mkAlg1EpochTrace JComp γ η useOpt1 wPrev π πHat).piHat = πHat := by rfl

@[simp, grind =] theorem mkAlg1EpochTrace_wNext {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (wPrev : Euc p) (π πHat : Equiv.Perm (Fin n)) :
    (S.mkAlg1EpochTrace JComp γ η useOpt1 wPrev π πHat).wNext = proximalOp S.f η
      ((S.mkAlg1EpochTrace JComp γ η useOpt1 wPrev π πHat).wInner ⟨n, Nat.lt_succ_self n⟩) := by
  rfl

/-- Every trace produced by `NLSetup.mkAlg1EpochTrace` satisfies `NLSetup.IsAlg1Epoch`. -/
theorem isAlg1Epoch_mkAlg1EpochTrace {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (wPrev : Euc p) (π πHat : Equiv.Perm (Fin n)) :
    S.IsAlg1Epoch JComp γ η useOpt1 wPrev
      (S.mkAlg1EpochTrace JComp γ η useOpt1 wPrev π πHat) := by
  refine ⟨?_, fun i ↦ ⟨by rfl, by rfl, ?_⟩, by rfl⟩
  · simpa [mkAlg1EpochTrace, mkAlg1InnerLoop] using
      S.mkAlg1InnerLoop_agree JComp γ η useOpt1 wPrev π πHat (Nat.zero_le n) (r := 0) le_rfl
  · set tr := S.mkAlg1EpochTrace JComp γ η useOpt1 wPrev π πHat
    have hsucc_eq : tr.wInner i.succ =
        S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat ((i : ℕ) + 1) i.succ :=
      S.mkAlg1InnerLoop_agree JComp γ η useOpt1 wPrev π πHat i.isLt (r := i.succ) (by simp)
    have hprev_cast :
        S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat (i : ℕ) i.castSucc =
          tr.wInner i.castSucc :=
      (S.mkAlg1InnerLoop_agree JComp γ η useOpt1 wPrev π πHat i.isLt.le
        (r := i.castSucc) (by simp)).symm
    have hF_eq :
        (if useOpt1 then
            S.alg1Option1FEst π wPrev
              (fun j ↦ S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat (i : ℕ) j.castSucc)
              ((i : ℕ) + 1)
          else S.FAvg wPrev) = tr.FEst i := by
      cases useOpt1
      · rfl
      · simp only [↓reduceIte, tr, mkAlg1EpochTrace, alg1Option1FEst_apply]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · congr 1
          exact (S.mkAlg1InnerLoop_agree JComp γ η true wPrev π πHat i.isLt.le
            (r := j.castSucc) (Nat.lt_succ_iff.mp hj)).symm
        · rfl
    rw [hsucc_eq]; dsimp only [mkAlg1InnerLoop]
    have hi_lt : (i : ℕ) < n := i.isLt
    have hi_succ : ((i.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by simp
    simp only [hi_lt, ↓reduceDIte, hi_succ, ↓reduceIte]
    change S.mkAlg1InnerLoop JComp γ η useOpt1 wPrev π πHat (i : ℕ) i.castSucc -
        ((η : ℝ) / n) • S.alg1GradEst JComp γ πHat _ _ ⟨(i : ℕ), i.isLt⟩ =
      tr.wInner i.castSucc - ((η : ℝ) / n) • tr.gradEst i
    rw [hprev_cast, hF_eq]; rfl

/-- Deterministic sequence of outer iterates generated by repeated epochs of `mkAlg1EpochTrace`. -/
def alg1IterSeq {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (w0 : Euc p) (π πHat : Equiv.Perm (Fin n)) : ℕ → Euc p
  | 0 => w0
  | t + 1 =>
    (S.mkAlg1EpochTrace JComp γ η useOpt1
      (S.alg1IterSeq JComp γ η useOpt1 w0 π πHat t) π πHat).wNext

@[simp, grind =] theorem alg1IterSeq_zero {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (w0 : Euc p) (π πHat : Equiv.Perm (Fin n)) :
    S.alg1IterSeq JComp γ η useOpt1 w0 π πHat 0 = w0 := by rfl

@[simp, grind =] theorem alg1IterSeq_succ {p q m n : ℕ} (S : NLSetup p q m n)
    (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)) (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool)
    (w0 : Euc p) (π πHat : Equiv.Perm (Fin n)) (t : ℕ) :
    S.alg1IterSeq JComp γ η useOpt1 w0 π πHat (t + 1) = (S.mkAlg1EpochTrace JComp γ η useOpt1
      (S.alg1IterSeq JComp γ η useOpt1 w0 π πHat t) π πHat).wNext := by rfl

end NLSetup

/-! ### Shared coordinate, trigonometric, and diagonal-operator helpers -/

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z _ ↦ Real.abs_cos_le_one z) convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z _ ↦ by simpa only [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one z)
    convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

private def eucE0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private def eucE1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private lemma norm_eucE0 : ‖eucE0‖ = 1 := by simp [eucE0, EuclideanSpace.single]
private lemma norm_eucE1 : ‖eucE1‖ = 1 := by simp [eucE1, EuclideanSpace.single]
private lemma eucE0_apply_zero : eucE0 0 = 1 := by simp [eucE0, EuclideanSpace.single]
private lemma eucE0_apply_one : eucE0 1 = 0 := by simp [eucE0, EuclideanSpace.single]
private lemma eucE1_apply_zero : eucE1 0 = 0 := by simp [eucE1, EuclideanSpace.single]
private lemma eucE1_apply_one : eucE1 1 = 1 := by simp [eucE1, EuclideanSpace.single]

private lemma inner_eucE0 (v : Euc 2) : ⟪eucE0, v⟫ = v 0 := by
  simp [eucE0, EuclideanSpace.inner_single_left]

private lemma inner_eucE1 (v : Euc 2) : ⟪eucE1, v⟫ = v 1 := by
  simp [eucE1, EuclideanSpace.inner_single_left]

private lemma toLp_two_eq (a b : ℝ) :
    WithLp.toLp 2 ![a, b] = a • eucE0 + b • eucE1 := by
  ext j; fin_cases j <;> simp [eucE0_apply_zero, eucE0_apply_one, eucE1_apply_zero, eucE1_apply_one]

private lemma abs_apply_le_norm {d : ℕ} (v : Euc d) (j : Fin d) : |v j| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j

private lemma fin2_avg_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin 2 → E) {C : ℝ} (h0 : ‖g 0‖ ≤ C) (h1 : ‖g 1‖ ≤ C) :
    ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, g i‖ ≤ C := by
  rw [Nat.cast_ofNat, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le (g 0) (g 1)]

private lemma fin2_variance_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin 2 → E) {C : ℝ} (h01 : ‖g 0 - g 1‖ ≤ 2 * C) :
    (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖g i - (2 : ℝ)⁻¹ • ∑ j : Fin 2, g j‖ ^ 2 ≤ C ^ 2 := by
  have hsq : ∀ i : Fin 2, ‖g i - (2 : ℝ)⁻¹ • ∑ j : Fin 2, g j‖ ^ 2 ≤ C ^ 2 := fun i ↦ by
    have hn : ‖g i - (2 : ℝ)⁻¹ • ∑ j : Fin 2, g j‖ ≤ C := by
      rw [Fin.sum_univ_two, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
      fin_cases i <;> dsimp
      · rw [show g 0 - (1 / 2 : ℝ) • (g 0 + g 1) = (1 / 2 : ℝ) • (g 0 - g 1) by module,
          norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · rw [show g 1 - (1 / 2 : ℝ) • (g 0 + g 1) = -((1 / 2 : ℝ) • (g 0 - g 1)) by module,
          norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Fin.sum_univ_two]; linarith [hsq 0, hsq 1]

private def diagCLM (a b : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  a • (innerSL ℝ eucE0).smulRight eucE0 + b • (innerSL ℝ eucE1).smulRight eucE1

private lemma diagCLM_apply (a b : ℝ) (v : Euc 2) :
    diagCLM a b v = (a * v 0) • eucE0 + (b * v 1) • eucE1 := by
  simp only [diagCLM, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_eucE0, inner_eucE1, smul_smul]

private lemma diagCLM_sub (a₁ b₁ a₂ b₂ : ℝ) :
    diagCLM a₁ b₁ - diagCLM a₂ b₂ = diagCLM (a₁ - a₂) (b₁ - b₂) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, diagCLM_apply]; module

private lemma norm_diagCLM_le (a b : ℝ) : ‖diagCLM a b‖ ≤ max |a| |b| := by
  set M : ℝ := max |a| |b|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v ↦ ?_
  have haM : a ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) (le_max_left |a| |b|) 2
  have hbM : b ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) (le_max_right |a| |b|) 2
  have hsq : ‖diagCLM a b v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [diagCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow,
      EuclideanSpace.norm_sq_eq v, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      eucE0_apply_zero, eucE0_apply_one, eucE1_apply_zero, eucE1_apply_one, mul_one, mul_zero,
      add_zero, zero_add]
    calc (a * v 0) ^ 2 + (b * v 1) ^ 2 = a ^ 2 * v 0 ^ 2 + b ^ 2 * v 1 ^ 2 := by ring
      _ ≤ M ^ 2 * v 0 ^ 2 + M ^ 2 * v 1 ^ 2 := by gcongr
      _ = M ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg v))).mp hsq

/-! ### Nonconvex-linear `(NL)` joint witness ($p = q = m = n = 2$) -/

private lemma inGamma0_norm {p : ℕ} : InGamma0 (fun w : Euc p ↦ (‖w‖ : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    EReal.continuous_coe_iff.mpr continuous_norm |>.lowerSemicontinuous, ?_⟩
  have hconv : ConvexOn ℝ univ (fun w : Euc p ↦ ‖w‖) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (norm_add_le _ _).trans_eq <| by
      simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
  convert hconv.convex_epigraph using 1; ext ⟨w, r⟩
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Set.mem_univ, true_and]

/-- Component Jacobians $J_i(w)$ for the non-degenerate `(NL)` witness `nlIntendedWitness`. -/
def nlJComp (i : Fin 2) (w : Euc 2) : Euc 2 →L[ℝ] Euc 2 :=
  if i = 0 then diagCLM (Real.cos (w 0)) (-Real.sin (w 1))
  else diagCLM (-Real.sin (w 0)) (Real.cos (w 1))

/-- Non-degenerate $p = q = m = n = 2$ `(NL)` witness with $F_0(w) = (\sin w_0, \cos w_1)$,
$F_1(w) = (\cos w_0, \sin w_1)$, $K = I$, $f(w) = \|w\|$, $h = \delta_{\|\cdot\|_1 \le 1}$,
$b(u) = \frac{1}{2}\|u\|^2$. -/
def nlIntendedWitness : NLSetup 2 2 2 2 where
  FComp i w :=
    if i = 0 then WithLp.toLp 2 ![Real.sin (w 0), Real.cos (w 1)]
    else WithLp.toLp 2 ![Real.cos (w 0), Real.sin (w 1)]
  K := ContinuousLinearMap.id ℝ (Euc 2)
  f w := (‖w‖ : EReal)
  h := charIndicator (l1UnitBall 2)
  hn := by decide
  hf := inGamma0_norm
  hh := inGamma0_charIndicator_l1UnitBall 2
  b u := (1 / 2 : ℝ) * ‖u‖ ^ 2
  gradB := id
  hb_deriv := hasFDerivAt_half_norm_sq
  hb_strong := isStronglyConvexWith_coe_iff.mp
    (by simpa using isStronglyConvexWith_half_mul_norm_sq (H := Euc 2) 1)

@[simp, grind =] theorem nlIntendedWitness_FComp_zero (w : Euc 2) :
    nlIntendedWitness.FComp 0 w = WithLp.toLp 2 ![Real.sin (w 0), Real.cos (w 1)] := by rfl
@[simp, grind =] theorem nlIntendedWitness_FComp_one (w : Euc 2) :
    nlIntendedWitness.FComp 1 w = WithLp.toLp 2 ![Real.cos (w 0), Real.sin (w 1)] := by rfl
@[simp, grind =] theorem nlIntendedWitness_K :
    nlIntendedWitness.K = ContinuousLinearMap.id ℝ (Euc 2) := by rfl
@[simp, grind =] theorem nlIntendedWitness_f (w : Euc 2) :
    nlIntendedWitness.f w = (‖w‖ : EReal) := by rfl
@[simp, grind =] theorem nlIntendedWitness_h :
    nlIntendedWitness.h = charIndicator (l1UnitBall 2) := by rfl
@[simp, grind =] theorem nlIntendedWitness_b (u : Euc 2) :
    nlIntendedWitness.b u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl
@[simp, grind =] theorem nlIntendedWitness_gradB (u : Euc 2) :
    nlIntendedWitness.gradB u = u := by rfl

/-- Non-degeneracy of `nlIntendedWitness`: $F_0 \ne F_1$ and $K \ne 0$. -/
theorem nlIntendedWitness_nondegenerate :
    nlIntendedWitness.FComp 0 ≠ nlIntendedWitness.FComp 1 ∧ nlIntendedWitness.K ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (nlIntendedWitness.FComp 0 0) 0 = (nlIntendedWitness.FComp 1 0) 0 := by rw [h]
    simp at h0
  · have h0 : (nlIntendedWitness.K eucE0) 0 = ((0 : Euc 2) 0) := by rw [h]; rfl
    simp [eucE0_apply_zero] at h0

private lemma hasFDerivAt_sin_coord (j : Fin 2) (w : Euc 2) :
    HasFDerivAt (fun z : Euc 2 ↦ Real.sin (z j))
      (Real.cos (w j) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) w := by
  simpa only [Function.comp_def, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_one, one_mul] using
    (Real.hasDerivAt_sin ⟪EuclideanSpace.single j (1 : ℝ), w⟫).comp_hasFDerivAt w
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt

private lemma hasFDerivAt_cos_coord (j : Fin 2) (w : Euc 2) :
    HasFDerivAt (fun z : Euc 2 ↦ Real.cos (z j))
      ((-Real.sin (w j)) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) w := by
  simpa only [Function.comp_def, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_one, one_mul] using
    (Real.hasDerivAt_cos ⟪EuclideanSpace.single j (1 : ℝ), w⟫).comp_hasFDerivAt w
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt

private lemma norm_nlJComp_le (i : Fin 2) (w : Euc 2) : ‖nlJComp i w‖ ≤ 1 := by
  fin_cases i <;> dsimp
  · simp only [nlJComp, ↓reduceIte]
    exact (norm_diagCLM_le _ _).trans (max_le (Real.abs_cos_le_one _)
      (by simpa only [abs_neg] using Real.abs_sin_le_one _))
  · simp only [nlJComp, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact (norm_diagCLM_le _ _).trans (max_le
      (by simpa only [abs_neg] using Real.abs_sin_le_one _) (Real.abs_cos_le_one _))

/-- `nlIntendedWitness` satisfies `AssumptionA1` with $L_F = 1$, $M_F = 1$, $\sigma_J = 1$. -/
theorem nlIntendedWitness_assumptionA1 :
    nlIntendedWitness.AssumptionA1 nlJComp (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  LF_nonneg _ := zero_le_one
  MF_nonneg _ := zero_le_one
  sigmaJ_pos := zero_lt_one
  hasFDerivAt i w := by
    fin_cases i <;> dsimp
    · have hadd : HasFDerivAt
          (fun z : Euc 2 ↦ Real.sin (z 0) • eucE0 + Real.cos (z 1) • eucE1) _ w :=
        ((hasFDerivAt_sin_coord 0 w).smul_const eucE0).add
          ((hasFDerivAt_cos_coord 1 w).smul_const eucE1)
      have hfun : (fun z : Euc 2 ↦ Real.sin (z 0) • eucE0 + Real.cos (z 1) • eucE1) =
          nlIntendedWitness.FComp 0 := by ext z j; rw [nlIntendedWitness_FComp_zero, toLp_two_eq]
      rw [hfun] at hadd
      refine hadd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [nlJComp, diagCLM, eucE0, eucE1, mul_smul]
    · have hadd : HasFDerivAt
          (fun z : Euc 2 ↦ Real.cos (z 0) • eucE0 + Real.sin (z 1) • eucE1) _ w :=
        ((hasFDerivAt_cos_coord 0 w).smul_const eucE0).add
          ((hasFDerivAt_sin_coord 1 w).smul_const eucE1)
      have hfun : (fun z : Euc 2 ↦ Real.cos (z 0) • eucE0 + Real.sin (z 1) • eucE1) =
          nlIntendedWitness.FComp 1 := by ext z j; rw [nlIntendedWitness_FComp_one, toLp_two_eq]
      rw [hfun] at hadd
      refine hadd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [nlJComp, diagCLM, eucE0, eucE1, mul_smul]
  J_lipschitz i w₁ w₂ := by
    fin_cases i <;> dsimp
    · rw [show nlJComp 0 w₁ - nlJComp 0 w₂ = diagCLM (Real.cos (w₁ 0) - Real.cos (w₂ 0))
          (-Real.sin (w₁ 1) - (-Real.sin (w₂ 1))) by simp [nlJComp, diagCLM_sub], one_mul]
      refine (norm_diagCLM_le _ _).trans (max_le
        ((abs_cos_sub_cos_le _ _).trans (by simpa using abs_apply_le_norm (w₁ - w₂) 0)) ?_)
      rw [show -Real.sin (w₁ 1) - -Real.sin (w₂ 1) = -(Real.sin (w₁ 1) - Real.sin (w₂ 1)) by ring,
        abs_neg]
      exact (abs_sin_sub_sin_le _ _).trans (by simpa using abs_apply_le_norm (w₁ - w₂) 1)
    · rw [show nlJComp 1 w₁ - nlJComp 1 w₂ = diagCLM (-Real.sin (w₁ 0) - (-Real.sin (w₂ 0)))
          (Real.cos (w₁ 1) - Real.cos (w₂ 1)) by simp [nlJComp, diagCLM_sub], one_mul]
      refine (norm_diagCLM_le _ _).trans (max_le ?_
        ((abs_cos_sub_cos_le _ _).trans (by simpa using abs_apply_le_norm (w₁ - w₂) 1)))
      rw [show -Real.sin (w₁ 0) - -Real.sin (w₂ 0) = -(Real.sin (w₁ 0) - Real.sin (w₂ 0)) by ring,
        abs_neg]
      exact (abs_sin_sub_sin_le _ _).trans (by simpa using abs_apply_le_norm (w₁ - w₂) 0)
  J_bounded i w := norm_nlJComp_le i w
  variance_bound w := by
    have h01 : ‖nlJComp 0 w - nlJComp 1 w‖ ≤ 2 * 1 := by
      linarith [(norm_sub_le (nlJComp 0 w) (nlJComp 1 w)).trans
        (add_le_add (norm_nlJComp_le 0 w) (norm_nlJComp_le 1 w))]
    simpa only [Nat.cast_ofNat, one_pow] using fin2_variance_le (fun i ↦ nlJComp i w) h01

/-- `nlIntendedWitness` satisfies `AssumptionA3` with $\Lambda_0 = 2$ and $\Lambda_1 = 2$ for
any $\gamma$ and $\eta > 0$. -/
theorem nlIntendedWitness_assumptionA3 (γ : ℝ) {η : ℝ≥0} (hη : 0 < η) :
    nlIntendedWitness.toMinimaxProblem.AssumptionA3
      (nlIntendedWitness.gradPhiGammaUpper nlJComp γ) η 2 2 := by
  have hA3 := nlIntendedWitness.toMinimaxProblem.assumptionA3_of_lipschitz
    (fReal := fun w ↦ ‖w‖)
    (by ext w; rw [NLSetup.toMinimaxProblem_f, nlIntendedWitness_f]) zero_le_one
    (fun w₁ w₂ ↦ by simpa only [one_mul] using abs_norm_sub_norm_le w₁ w₂)
    zero_lt_one (nlIntendedWitness.gradPhiGammaUpper nlJComp γ) hη
  convert hA3 using 1 <;> norm_num

private lemma nlIntendedWitness_Psi0_lb (z : Euc 2) :
    ((-2 : ℝ) : EReal) ≤ nlIntendedWitness.toMinimaxProblem.Psi0 z := by
  have hPhi0 : (0 : EReal) ≤ nlIntendedWitness.toMinimaxProblem.Phi0 z := by
    rw [MinimaxProblem.Phi0_apply]; refine le_iSup_of_le (0 : Euc 2) ?_
    simp [NLSetup.toMinimaxProblem_HAvg, NLSetup.toMinimaxProblem_h, nlIntendedWitness_K,
      nlIntendedWitness_h, charIndicator_of_mem (zero_mem_l1UnitBall 2)]
  have hf0 : (0 : EReal) ≤ nlIntendedWitness.toMinimaxProblem.f z := by
    simp [NLSetup.toMinimaxProblem_f, nlIntendedWitness_f, EReal.coe_nonneg.mpr (norm_nonneg z)]
  exact (EReal.coe_le_coe_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)).trans
    (by rw [MinimaxProblem.Psi0_apply]; exact add_nonneg hPhi0 hf0)

private lemma nlIntendedWitness_Psi0_zero :
    (nlIntendedWitness.toMinimaxProblem.Psi0 0).toReal = 1 / 2 ∧
      nlIntendedWitness.toMinimaxProblem.Phi0 0 ≠ ⊤ := by
  have hFAvg : ∀ j : Fin 2, nlIntendedWitness.FAvg 0 j = 1 / 2 := fun j ↦ by
    rw [NLSetup.FAvg_apply, Fin.sum_univ_two]; fin_cases j <;> simp
  have hphi0 := nlIntendedWitness.phi0_eq_iSup_of_id_l1UnitBall (by decide : 0 < 2)
    nlIntendedWitness_K nlIntendedWitness_h (fun j ↦ by rw [hFAvg j]; norm_num)
  have hiSup : (⨆ j : Fin 2, nlIntendedWitness.FAvg 0 j) = 1 / 2 := by
    simp_rw [hFAvg]; exact ciSup_const
  rw [nlIntendedWitness.phi0_FAvg_eq_Phi0 0, hiSup] at hphi0
  refine ⟨?_, ?_⟩
  · rw [MinimaxProblem.Psi0_apply, hphi0, NLSetup.toMinimaxProblem_f, nlIntendedWitness_f,
      norm_zero, ← EReal.coe_add, EReal.toReal_coe]
    norm_num
  · rw [hphi0]; exact EReal.coe_ne_top _

/-- Concrete step size $\eta = 1/40$ for `nlIntendedWitness`. -/
def nlEta : ℝ≥0 := ⟨1 / 40, by norm_num⟩
/-- Concrete deterministic outer-iterate sequence for `nlIntendedWitness` ($T = 1000$). -/
def nlWSeq : Fin 1001 → Euc 2 :=
  fun t ↦ nlIntendedWitness.alg1IterSeq nlJComp 1 nlEta true 0 1 1 t
/-- Concrete deterministic epoch trace sequence for `nlIntendedWitness` ($T = 1000$). -/
def nlTrSeq : Fin 1000 → NLSetup.Alg1EpochTrace 2 2 2 :=
  fun t ↦ nlIntendedWitness.mkAlg1EpochTrace nlJComp 1 nlEta true (nlWSeq t.castSucc) 1 1
/-- Concrete randomized epoch kernel for `nlIntendedWitness`. -/
def nlStepEpoch :
    Euc 2 → Equiv.Perm (Fin 2) → Equiv.Perm (Fin 2) → NLSetup.Alg1EpochTrace 2 2 2 :=
  fun w π πHat ↦ nlIntendedWitness.mkAlg1EpochTrace nlJComp 1 nlEta true w π πHat

/-- Joint certification of all hypotheses of `alg1_convergence_det`, `alg1_convergence_rand`, and
`alg1_kkt_complexity_convex_det` (plus non-degeneracy) on `nlIntendedWitness` with $\mu_h = 0$,
$M_h = 1$, $B_{\phi_0} = 1/2$, $D_b = 1$, $\psi_0^\star = -2$, $\gamma = \varepsilon = 1$,
$\eta = 1/40$, and $T = 1000$. -/
theorem nlIntendedWitness_joint_hypotheses :
    nlIntendedWitness.FComp 0 ≠ nlIntendedWitness.FComp 1 ∧
    nlIntendedWitness.K ≠ 0 ∧
    nlIntendedWitness.AssumptionA1 nlJComp (fun _ ↦ 1) (fun _ ↦ 1) 1 ∧
    IsStronglyConvexWith 0 nlIntendedWitness.h ∧
    (∀ u : Euc 2, nlIntendedWitness.h u ≠ ⊤ → ‖u‖ ≤ 1) ∧
    (∀ u : Euc 2, nlIntendedWitness.h u ≠ ⊤ → 0 ≤ nlIntendedWitness.b u) ∧
    (∀ u : Euc 2, nlIntendedWitness.h u ≠ ⊤ → nlIntendedWitness.b u ≤ 1 / 2) ∧
    (∀ u : Euc 2, nlIntendedWitness.h u ≠ ⊤ → ‖nlIntendedWitness.gradB u‖ ≤ 1) ∧
    (∀ z : Euc 2, ((-2 : ℝ) : EReal) ≤ nlIntendedWitness.toMinimaxProblem.Psi0 z) ∧
    (0 : ℝ≥0) < nlEta ∧
    nlIntendedWitness.toMinimaxProblem.AssumptionA3
      (nlIntendedWitness.gradPhiGammaUpper nlJComp 1) nlEta 2 2 ∧
    8 * (NLSetup.AssumptionA1.MFMax (fun _ ↦ 1) nlIntendedWitness.hn ^ 2 *
          ‖nlIntendedWitness.K‖ ^ 2 / (0 + 1) +
        1 * NLSetup.AssumptionA1.LFMax (fun _ ↦ 1) nlIntendedWitness.hn *
          ‖nlIntendedWitness.K‖) *
      Real.sqrt 2 * (nlEta : ℝ) ≤ 1 ∧
    32 * (NLSetup.AssumptionA1.MFMax (fun _ ↦ 1) nlIntendedWitness.hn ^ 2 *
          ‖nlIntendedWitness.K‖ ^ 2 / (0 + 1) +
        1 * NLSetup.AssumptionA1.LFMax (fun _ ↦ 1) nlIntendedWitness.hn *
          ‖nlIntendedWitness.K‖) ^ 2 *
      (4 * 1 ^ 2 * ‖nlIntendedWitness.K‖ ^ 2 * 1 ^ 2 + 2) * (nlEta : ℝ) ^ 2 ≤ 1 ^ 2 / 2 ∧
    32 * (NLSetup.AssumptionA1.MFMax (fun _ ↦ 1) nlIntendedWitness.hn ^ 2 *
          ‖nlIntendedWitness.K‖ ^ 2 / (0 + 1) +
        1 * NLSetup.AssumptionA1.LFMax (fun _ ↦ 1) nlIntendedWitness.hn *
          ‖nlIntendedWitness.K‖) ^ 2 *
      (4 * 1 ^ 2 * ‖nlIntendedWitness.K‖ ^ 2 * 1 ^ 2 / (2 : ℝ) + 2) * (nlEta : ℝ) ^ 2 ≤
        1 ^ 2 / 2 ∧
    nlIntendedWitness.f (nlWSeq 0) ≠ ⊤ ∧
    nlIntendedWitness.toMinimaxProblem.Phi0 (nlWSeq 0) ≠ ⊤ ∧
    8 * ((nlIntendedWitness.toMinimaxProblem.Psi0 (nlWSeq 0)).toReal - (-2) + 1 * (1 / 2)) ≤
      (1000 : ℝ) * (nlEta : ℝ) * 1 ^ 2 ∧
    (∀ t : Fin 1000,
      nlIntendedWitness.IsAlg1Epoch nlJComp 1 nlEta true (nlWSeq t.castSucc) (nlTrSeq t) ∧
        (nlTrSeq t).wNext = nlWSeq t.succ) ∧
    (∀ w π πHat, (nlStepEpoch w π πHat).piHat = πHat) ∧
    (∀ w π πHat, nlIntendedWitness.IsAlg1Epoch nlJComp 1 nlEta true w
      (nlStepEpoch w π πHat)) := by
  have hMh : ∀ u : Euc 2, nlIntendedWitness.h u ≠ ⊤ → ‖u‖ ≤ 1 := by
    simpa only [NLSetup.toMinimaxProblem_h] using
      (assumptionA2_of_charIndicator_l1UnitBall nlIntendedWitness.toMinimaxProblem
        ((NLSetup.toMinimaxProblem_h nlIntendedWitness).trans nlIntendedWitness_h)).dom_bounded
  have hEtaPos : (0 : ℝ≥0) < nlEta := by change (0 : ℝ) < 1 / 40; norm_num
  have hEtaVal : (nlEta : ℝ) = 1 / 40 := by rfl
  have hMF : NLSetup.AssumptionA1.MFMax (fun _ : Fin 2 ↦ (1 : ℝ)) nlIntendedWitness.hn = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (NLSetup.AssumptionA1.le_MFMax (MFcomp := fun _ : Fin 2 ↦ (1 : ℝ))
        nlIntendedWitness.hn 0)
  have hLF : NLSetup.AssumptionA1.LFMax (fun _ : Fin 2 ↦ (1 : ℝ)) nlIntendedWitness.hn = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (NLSetup.AssumptionA1.le_LFMax (LFcomp := fun _ : Fin 2 ↦ (1 : ℝ))
        nlIntendedWitness.hn 0)
  have hNontriv : Nontrivial (Euc 2) := ⟨⟨eucE0, 0, fun h ↦ by
    have := congrArg (fun v : Euc 2 ↦ v 0) h; simp [eucE0_apply_zero] at this⟩⟩
  have hK : ‖nlIntendedWitness.K‖ = 1 := by rw [nlIntendedWitness_K, ContinuousLinearMap.norm_id]
  have hSqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hw0_eq : nlWSeq 0 = 0 := by simp [nlWSeq]
  refine ⟨nlIntendedWitness_nondegenerate.1, nlIntendedWitness_nondegenerate.2,
    nlIntendedWitness_assumptionA1, isStronglyConvexWith_zero_charIndicator_l1UnitBall 2, hMh,
    fun u _ ↦ by rw [nlIntendedWitness_b]; positivity,
    fun u hu ↦ by
      rw [nlIntendedWitness_b]; linarith [pow_le_pow_left₀ (norm_nonneg _) (hMh u hu) 2],
    fun u hu ↦ by rw [nlIntendedWitness_gradB]; exact hMh u hu,
    nlIntendedWitness_Psi0_lb, hEtaPos, nlIntendedWitness_assumptionA3 1 hEtaPos,
    ?_, ?_, ?_, by simp [nlIntendedWitness_f],
    by rw [hw0_eq]; exact nlIntendedWitness_Psi0_zero.2,
    by rw [hw0_eq, nlIntendedWitness_Psi0_zero.1, hEtaVal]; norm_num,
    fun t ↦ ⟨nlIntendedWitness.isAlg1Epoch_mkAlg1EpochTrace nlJComp 1 nlEta true
      (nlWSeq t.castSucc) 1 1,
      by simp only [nlTrSeq, nlWSeq, Fin.val_castSucc, Fin.val_succ, NLSetup.alg1IterSeq_succ]⟩,
    fun _ _ _ ↦ by rfl,
    fun w π πHat ↦ nlIntendedWitness.isAlg1Epoch_mkAlg1EpochTrace nlJComp 1 nlEta true w π πHat⟩
  · rw [hMF, hLF, hK, hEtaVal]; linarith
  · rw [hMF, hLF, hK, hEtaVal]; norm_num
  · rw [hMF, hLF, hK, hEtaVal]; norm_num

/-- On `nlIntendedWitness`, Option 1 and Option 2 of Algorithm 1 do not collapse:
at inner step `i = 1`, `trOpt1.FEst 1 ≠ trOpt2.FEst 1` and `trOpt1` is not a valid
Option-2 trace. -/
theorem nlIntendedWitness_option1_ne_option2 :
    let trOpt1 := nlIntendedWitness.mkAlg1EpochTrace nlJComp 1 nlEta true 0 1 1
    let trOpt2 := nlIntendedWitness.mkAlg1EpochTrace nlJComp 1 nlEta false 0 1 1
    trOpt1.FEst 1 ≠ trOpt2.FEst 1 ∧
      ¬ nlIntendedWitness.IsAlg1Epoch nlJComp 1 nlEta false 0 trOpt1 := by
  intro trOpt1 trOpt2
  set u₀ : Euc 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hu₀_eq : nlIntendedWitness.FAvg 0 = u₀ := by
    ext j
    rw [NLSetup.FAvg_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [u₀]
  have htr2_F1 : trOpt2.FEst 1 = u₀ := by
    dsimp only [trOpt2, NLSetup.mkAlg1EpochTrace]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hu₀_eq
  have htr1 : nlIntendedWitness.IsAlg1Epoch nlJComp 1 nlEta true 0 trOpt1 :=
    nlIntendedWitness.isAlg1Epoch_mkAlg1EpochTrace nlJComp 1 nlEta true 0 1 1
  have hw0 : trOpt1.wInner 0 = 0 := htr1.1
  have hpi : trOpt1.pi = 1 := rfl
  have hpiHat : trOpt1.piHat = 1 := rfl
  have htr1_F0 : trOpt1.FEst 0 = u₀ := by
    rw [(htr1.2.1 0).1, hpi]
    simp only [↓reduceIte, NLSetup.alg1Option1FEst_apply, Equiv.Perm.coe_one, id_eq,
      Fin.sum_univ_two]
    have h0c : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
    have hlt0 : ((0 : Fin 2) : ℕ) < ((0 : Fin 2) : ℕ) + 1 := by decide
    have hlt1 : ¬ (((1 : Fin 2) : ℕ) < ((0 : Fin 2) : ℕ) + 1) := by decide
    simp only [hlt0, ↓reduceIte, hlt1, h0c, hw0]
    rw [← hu₀_eq, NLSetup.FAvg_apply, Fin.sum_univ_two]
  have hu₀_ball : u₀ ∈ l1UnitBall 2 := by
    rw [mem_l1UnitBall_iff, l1Norm_apply, Fin.sum_univ_two]
    simp [u₀]
    norm_num
  have huStar_eq : nlIntendedWitness.uStarGamma 1 u₀ = u₀ := by
    have hmax := nlIntendedWitness.uStarGamma_isMax
      (isStronglyConvexWith_zero_charIndicator_l1UnitBall 2) zero_le_one (by norm_num) u₀
    set uStar := nlIntendedWitness.uStarGamma 1 u₀
    have huStar_ball : uStar ∈ l1UnitBall 2 := by
      by_contra hnot
      exact hmax.1 (by simp [nlIntendedWitness_h, charIndicator_of_notMem hnot])
    have hle := hmax.2.2.1 u₀
    simp only [NLSetup.hSmoothed_apply, nlIntendedWitness_K, ContinuousLinearMap.id_apply,
      nlIntendedWitness_h, charIndicator_of_mem hu₀_ball, charIndicator_of_mem huStar_ball,
      zero_add, one_mul, nlIntendedWitness_b, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    have hid : ⟪u₀, uStar⟫ - (1 / 2 : ℝ) * ‖uStar‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u₀‖ ^ 2 - (1 / 2 : ℝ) * ‖uStar - u₀‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm uStar u₀]
      ring
    have hnorm_sq : ‖uStar - u₀‖ ^ 2 ≤ 0 := by
      rw [real_inner_self_eq_norm_sq] at hle
      linarith
    have hnorm0 : ‖uStar - u₀‖ = 0 := by
      nlinarith [norm_nonneg (uStar - u₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hgradPhi : nlIntendedWitness.gradPhiGamma 1 u₀ = u₀ := by
    rw [NLSetup.gradPhiGamma_apply, nlIntendedWitness_K, ContinuousLinearMap.id_apply, huStar_eq]
  have hgradEst0 : trOpt1.gradEst 0 = (1 / 2 : ℝ) • eucE0 := by
    rw [(htr1.2.1 0).2.1, NLSetup.alg1GradEst_apply, hpiHat, Equiv.Perm.coe_one, id_eq,
      htr1_F0, hgradPhi]
    have h0c : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
    rw [h0c, hw0]
    ext j
    fin_cases j <;> dsimp
    · rw [← inner_eucE0 ((nlJComp 0 0).adjoint u₀), ContinuousLinearMap.adjoint_inner_right]
      have hJ : nlJComp 0 0 eucE0 = eucE0 := by
        simp [nlJComp, diagCLM_apply, eucE0_apply_zero, eucE0_apply_one]
      rw [hJ, inner_eucE0]
      simp [u₀, eucE0_apply_zero]
    · rw [← inner_eucE1 ((nlJComp 0 0).adjoint u₀), ContinuousLinearMap.adjoint_inner_right]
      have hJ : nlJComp 0 0 eucE1 = 0 := by
        simp [nlJComp, diagCLM_apply, eucE1_apply_zero, eucE1_apply_one]
      rw [hJ, inner_zero_left]
      simp [eucE0_apply_one]
  have hw1 : trOpt1.wInner 1 = (-1 / 160 : ℝ) • eucE0 := by
    have hstep := (htr1.2.1 0).2.2
    have hsucc : (0 : Fin 2).succ = 1 := rfl
    have hcast : (0 : Fin 2).castSucc = 0 := rfl
    rw [hsucc, hcast, hw0, hgradEst0] at hstep
    rw [hstep]
    have hEta : (nlEta : ℝ) = 1 / 40 := rfl
    rw [hEta, Nat.cast_ofNat, zero_sub, smul_smul, ← neg_smul]
    congr 1
    norm_num
  have htr1_F1_zero : (trOpt1.FEst 1) 0 = Real.cos (1 / 160) / 2 := by
    rw [(htr1.2.1 1).1, hpi]
    simp only [↓reduceIte, NLSetup.alg1Option1FEst_apply, Equiv.Perm.coe_one, id_eq,
      Fin.sum_univ_two]
    have h0c : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
    have h1c : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
    have hlt0 : ((0 : Fin 2) : ℕ) < ((1 : Fin 2) : ℕ) + 1 := by decide
    have hlt1 : ((1 : Fin 2) : ℕ) < ((1 : Fin 2) : ℕ) + 1 := by decide
    simp only [hlt0, ↓reduceIte, hlt1, h0c, h1c, hw0, hw1]
    simp [eucE0_apply_zero, neg_div, Real.cos_neg]
    ring
  have hcos_lt : Real.cos (1 / 160) < 1 := by
    have hlt := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)
      (⟨by norm_num, by linarith [Real.two_le_pi]⟩ : (1 / 160 : ℝ) ∈ Icc 0 Real.pi)
      (by norm_num)
    simpa [Real.cos_zero] using hlt
  have hne_zero : (trOpt1.FEst 1) 0 ≠ (trOpt2.FEst 1) 0 := by
    have htr2_zero : (trOpt2.FEst 1) 0 = 1 / 2 := by simp [htr2_F1, u₀]
    rw [htr1_F1_zero, htr2_zero]
    exact ne_of_lt (by linarith)
  have hne : trOpt1.FEst 1 ≠ trOpt2.FEst 1 := fun h ↦ hne_zero (congrArg (fun v ↦ v 0) h)
  refine ⟨hne, fun hOpt2 ↦ ?_⟩
  have hcol : trOpt1.FEst 1 = nlIntendedWitness.FAvg 0 := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using (hOpt2.2.1 1).1
  exact hne (hcol.trans (hu₀_eq.trans htr2_F1.symm))

/-! ### Nonconvex-strongly-concave `(NC)` joint witness ($p = q = n = 2$) -/

private def ncG (i : Fin 2) (w u : Euc 2) : ℝ :=
  if i = 0 then Real.cos (w 0) + Real.sin (w 0 + u 0)
  else Real.sin (w 1) + Real.cos (w 1 + u 1)

private def ncGradG (i : Fin 2) (w u : Euc 2) : Euc 2 :=
  if i = 0 then Real.cos (w 0 + u 0) • eucE0 else (-Real.sin (w 1 + u 1)) • eucE1

private def ncHComp (i : Fin 2) (w u : Euc 2) : ℝ := ncG i w u - ‖u‖ ^ 2

/-- Component $w$-gradients $\nabla_w \mathcal{H}_i(w, u)$ for `ncIntendedWitness`. -/
def ncGradW (i : Fin 2) (w u : Euc 2) : Euc 2 :=
  if i = 0 then (-Real.sin (w 0) + Real.cos (w 0 + u 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  else (Real.cos (w 1) - Real.sin (w 1 + u 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Component $u$-gradients $\nabla_u \mathcal{H}_i(w, u)$ for `ncIntendedWitness`. -/
def ncGradU (i : Fin 2) (w u : Euc 2) : Euc 2 :=
  if i = 0 then Real.cos (w 0 + u 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (2 : ℝ) • u
  else (-Real.sin (w 1 + u 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) - (2 : ℝ) • u

private lemma ncGradW_zero (w u : Euc 2) :
    ncGradW 0 w u = (-Real.sin (w 0) + Real.cos (w 0 + u 0)) • eucE0 := by rfl
private lemma ncGradW_one (w u : Euc 2) :
    ncGradW 1 w u = (Real.cos (w 1) - Real.sin (w 1 + u 1)) • eucE1 := by rfl
private lemma ncGradU_zero (w u : Euc 2) :
    ncGradU 0 w u = Real.cos (w 0 + u 0) • eucE0 - (2 : ℝ) • u := by rfl
private lemma ncGradU_one (w u : Euc 2) :
    ncGradU 1 w u = (-Real.sin (w 1 + u 1)) • eucE1 - (2 : ℝ) • u := by rfl

private lemma inGamma0_ncH :
    InGamma0 (fun u : Euc 2 ↦
      (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc 2) 1) u) :=
  (inGamma0_half_mul_norm_sq zero_le_one).add_of_exists_ne_top
    (inGamma0_charIndicator_iff.mpr
      ⟨⟨0, mem_closedBall_self zero_le_one⟩, isClosed_closedBall, convex_closedBall 0 1⟩)
    ⟨0, EReal.coe_ne_top _, by simp⟩

/-- Non-degenerate $p = q = n = 2$ `(NC)` witness with
$\mathcal{H}_0(w, u) = \cos w_0 + \sin(w_0 + u_0) - \|u\|^2$,
$\mathcal{H}_1(w, u) = \sin w_1 + \cos(w_1 + u_1) - \|u\|^2$,
$f(w) = \frac{1}{2}\|w\|^2$, and $h(u) = \frac{1}{2}\|u\|^2 + \delta_{\overline{B}(0, 1)}(u)$. -/
def ncIntendedWitness : MinimaxProblem 2 2 2 where
  HComp := ncHComp
  f w := (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)
  h u := (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc 2) 1) u
  hn := by decide
  hf := inGamma0_half_mul_norm_sq zero_le_one
  hh := inGamma0_ncH

@[simp, grind =] theorem ncIntendedWitness_HComp_zero (w u : Euc 2) :
    ncIntendedWitness.HComp 0 w u = Real.cos (w 0) + Real.sin (w 0 + u 0) - ‖u‖ ^ 2 := by rfl
@[simp, grind =] theorem ncIntendedWitness_HComp_one (w u : Euc 2) :
    ncIntendedWitness.HComp 1 w u = Real.sin (w 1) + Real.cos (w 1 + u 1) - ‖u‖ ^ 2 := by rfl
@[simp, grind =] theorem ncIntendedWitness_f (w : Euc 2) :
    ncIntendedWitness.f w = (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) := by rfl
@[simp, grind =] theorem ncIntendedWitness_h (u : Euc 2) :
    ncIntendedWitness.h u =
      (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc 2) 1) u := by rfl

/-- Non-degeneracy of `ncIntendedWitness`: $\mathcal{H}_0 \ne \mathcal{H}_1$. -/
theorem ncIntendedWitness_nondegenerate :
    ncIntendedWitness.HComp 0 ≠ ncIntendedWitness.HComp 1 := by
  intro h
  have h0 : ncIntendedWitness.HComp 0 (Real.pi • eucE0) 0 =
      ncIntendedWitness.HComp 1 (Real.pi • eucE0) 0 := by rw [h]
  simp [eucE0_apply_zero, eucE0_apply_one] at h0; linarith

private lemma hasFDerivAt_sin_add_coord (j : Fin 2) (c : ℝ) (x : Euc 2) :
    HasFDerivAt (fun z : Euc 2 ↦ Real.sin (c + z j))
      (Real.cos (c + x j) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
  have hlin : HasFDerivAt (fun z : Euc 2 ↦ c + ⟪EuclideanSpace.single j (1 : ℝ), z⟫)
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.const_add c
  simpa only [Function.comp_def, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_one, one_mul] using
    (Real.hasDerivAt_sin (c + ⟪EuclideanSpace.single j (1 : ℝ), x⟫)).comp_hasFDerivAt x hlin

private lemma hasFDerivAt_cos_add_coord (j : Fin 2) (c : ℝ) (x : Euc 2) :
    HasFDerivAt (fun z : Euc 2 ↦ Real.cos (c + z j))
      ((-Real.sin (c + x j)) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
  have hlin : HasFDerivAt (fun z : Euc 2 ↦ c + ⟪EuclideanSpace.single j (1 : ℝ), z⟫)
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.const_add c
  simpa only [Function.comp_def, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_one, one_mul] using
    (Real.hasDerivAt_cos (c + ⟪EuclideanSpace.single j (1 : ℝ), x⟫)).comp_hasFDerivAt x hlin

private lemma hasFDerivAt_norm_sq_euc (u : Euc 2) :
    HasFDerivAt (fun z : Euc 2 ↦ ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • u)) u := by
  have h : HasFDerivAt (fun z : Euc 2 ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2))
      ((2 : ℝ) • innerSL ℝ u) u := (hasFDerivAt_half_norm_sq u).const_mul 2
  rw [show (fun z : Euc 2 ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) = fun z ↦ ‖z‖ ^ 2 by
    ext z; ring] at h
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left])

private lemma ncG_hasFDerivAt_u (i : Fin 2) (w u : Euc 2) :
    HasFDerivAt (fun u' ↦ ncG i w u') (innerSL ℝ (ncGradG i w u)) u := by
  fin_cases i <;> dsimp
  · exact ((hasFDerivAt_const (Real.cos (w 0)) u).add
      (hasFDerivAt_sin_add_coord 0 (w 0) u)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [ncGradG, eucE0, innerSL_apply_apply, EuclideanSpace.inner_single_left])
  · exact ((hasFDerivAt_const (Real.sin (w 1)) u).add
      (hasFDerivAt_cos_add_coord 1 (w 1) u)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [ncGradG, eucE1, innerSL_apply_apply, EuclideanSpace.inner_single_left])

private lemma ncG_hasLipschitzGrad (i : Fin 2) (w : Euc 2) :
    TauCeti.HasLipschitzGrad 1 (ncG i w) (ncGradG i w) := by
  refine ⟨zero_le_one, fun u ↦ ncG_hasFDerivAt_u i w u, fun u₁ u₂ ↦ ?_⟩
  rw [one_mul]; fin_cases i <;> dsimp
  · rw [show ncGradG 0 w u₁ - ncGradG 0 w u₂ =
        (Real.cos (w 0 + u₁ 0) - Real.cos (w 0 + u₂ 0)) • eucE0 by simp [ncGradG, sub_smul],
      norm_smul, norm_eucE0, mul_one, Real.norm_eq_abs]
    exact (abs_cos_sub_cos_le _ _).trans <| by
      simpa [show w 0 + u₁ 0 - (w 0 + u₂ 0) = (u₁ - u₂) 0 by simp only [PiLp.sub_apply]; ring]
        using abs_apply_le_norm (u₁ - u₂) 0
  · rw [show ncGradG 1 w u₁ - ncGradG 1 w u₂ =
        (-(Real.sin (w 1 + u₁ 1) - Real.sin (w 1 + u₂ 1))) • eucE1 by
        simp [ncGradG, sub_smul]; module,
      norm_smul, norm_eucE1, mul_one, Real.norm_eq_abs, abs_neg]
    exact (abs_sin_sub_sin_le _ _).trans <| by
      simpa [show w 1 + u₁ 1 - (w 1 + u₂ 1) = (u₁ - u₂) 1 by simp only [PiLp.sub_apply]; ring]
        using abs_apply_le_norm (u₁ - u₂) 1

private lemma ncHComp_strongConcave (i : Fin 2) (w : Euc 2) :
    StrongConcaveOn univ 1 (fun u ↦ ncIntendedWitness.HComp i w u) := by
  have hLip : TauCeti.HasLipschitzGrad 1 (fun u ↦ ((ncG i w u : EReal)).toReal) (ncGradG i w) := by
    simpa only [EReal.toReal_coe] using ncG_hasLipschitzGrad i w
  have hsm := isStronglySmoothWith_of_hasLipschitzGrad (L := 1) (H := Euc 2)
    (f := fun u ↦ (ncG i w u : EReal)) (fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hLip
  have hconv := (isStronglySmoothWith_iff.mp hsm).2
  simp only [EReal.toReal_coe] at hconv
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  convert hconv using 1
  ext u; fin_cases i <;> simp [ncIntendedWitness, ncHComp, ncG] <;> ring

/-- `ncIntendedWitness` satisfies `AssumptionA0` with gradients `ncGradW` and `ncGradU`. -/
theorem ncIntendedWitness_assumptionA0 : ncIntendedWitness.AssumptionA0 ncGradW ncGradU where
  psi0_bddBelow := by
    refine ⟨-2, fun w ↦ ?_⟩
    have hf0 : (0 : EReal) ≤ ncIntendedWitness.f w := EReal.coe_nonneg.mpr (by positivity)
    have havg : (-2 : ℝ) ≤ ncIntendedWitness.HAvg w 0 := by
      rw [MinimaxProblem.HAvg_apply, Fin.sum_univ_two]
      have h0 : -2 ≤ ncIntendedWitness.HComp 0 w 0 := by
        rw [ncIntendedWitness_HComp_zero, norm_zero, zero_pow two_ne_zero, sub_zero]
        linarith [Real.neg_one_le_cos (w 0), Real.neg_one_le_sin (w 0 + (0 : Euc 2) 0)]
      have h1 : -2 ≤ ncIntendedWitness.HComp 1 w 0 := by
        rw [ncIntendedWitness_HComp_one, norm_zero, zero_pow two_ne_zero, sub_zero]
        linarith [Real.neg_one_le_sin (w 1), Real.neg_one_le_cos (w 1 + (0 : Euc 2) 1)]
      linarith
    have hphi : ((-2 : ℝ) : EReal) ≤ ncIntendedWitness.Phi0 w := by
      rw [MinimaxProblem.Phi0_apply]; refine le_iSup_of_le (0 : Euc 2) ?_
      rw [ncIntendedWitness_h, charIndicator_of_mem (mem_closedBall_self zero_le_one), add_zero,
        norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, sub_zero, EReal.coe_le_coe_iff]
      exact havg
    rw [MinimaxProblem.Psi0_apply]; exact le_trans (by simp) (add_le_add hphi hf0)
  hasFDerivAt_w i w u := by
    fin_cases i <;> dsimp
    · have hadd : HasFDerivAt (fun z : Euc 2 ↦ Real.cos (z 0) + Real.sin (z 0 + u 0)) _ w :=
        (hasFDerivAt_cos_coord 0 w).add ((hasFDerivAt_sin_add_coord 0 (u 0) w).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by dsimp; rw [add_comm]))
      refine (hadd.sub_const (‖u‖ ^ 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [ncGradW, innerSL_apply_apply, EuclideanSpace.inner_single_left, add_mul, add_comm]
    · have hadd : HasFDerivAt (fun z : Euc 2 ↦ Real.sin (z 1) + Real.cos (z 1 + u 1)) _ w :=
        (hasFDerivAt_sin_coord 1 w).add ((hasFDerivAt_cos_add_coord 1 (u 1) w).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by dsimp; rw [add_comm]))
      refine (hadd.sub_const (‖u‖ ^ 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [ncGradW, innerSL_apply_apply, EuclideanSpace.inner_single_left, sub_eq_add_neg, add_mul,
        add_comm]
  hasFDerivAt_u i w u := by
    refine ((ncG_hasFDerivAt_u i w u).sub (hasFDerivAt_norm_sq_euc u)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    fin_cases i <;> simp [ncGradU, ncGradG, eucE0, eucE1, innerSL_apply_apply]
  concave_u i w := strongConcaveOn_zero.mp ((ncHComp_strongConcave i w).mono zero_le_one)

private lemma nc_h_ne_top_iff (u : Euc 2) :
    ncIntendedWitness.h u ≠ ⊤ ↔ u ∈ closedBall (0 : Euc 2) 1 := by
  by_cases hu : u ∈ closedBall (0 : Euc 2) 1
  · rw [ncIntendedWitness_h, charIndicator_of_mem hu, add_zero]
    exact iff_of_true (EReal.coe_ne_top _) hu
  · rw [ncIntendedWitness_h, charIndicator_of_notMem hu, EReal.coe_add_top]; simp [hu]

/-- `ncIntendedWitness` satisfies `AssumptionA2` with $\mu_h = 1$ and $M_h = 1$. -/
theorem ncIntendedWitness_assumptionA2 : ncIntendedWitness.AssumptionA2 1 1 where
  mu_nonneg := zero_le_one
  Mh_nonneg := zero_le_one
  strongConvex := by
    rw [isStronglyConvexWith_iff_strongConvexOn ncIntendedWitness.hh.ne_bot]
    have hdom : {u : Euc 2 | ncIntendedWitness.h u ≠ ⊤} = closedBall (0 : Euc 2) 1 := by
      ext u; exact nc_h_ne_top_iff u
    rw [hdom]
    have hsc : StrongConvexOn univ 1 (fun u : Euc 2 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) :=
      isStronglyConvexWith_coe_iff.mp
        (by simpa using isStronglyConvexWith_half_mul_norm_sq (H := Euc 2) 1)
    refine ⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hm : a • x + b • y ∈ closedBall (0 : Euc 2) 1 := (convex_closedBall 0 1) hx hy ha hb hab
    have hval : ∀ z ∈ closedBall (0 : Euc 2) 1,
        (ncIntendedWitness.h z).toReal = (1 / 2 : ℝ) * ‖z‖ ^ 2 := fun z hz ↦ by
      rw [ncIntendedWitness_h, charIndicator_of_mem hz, add_zero, EReal.toReal_coe]
    simpa only [hval x hx, hval y hy, hval _ hm] using hsc.2 (mem_univ x) (mem_univ y) ha hb hab
  dom_bounded u hu := mem_closedBall_zero_iff.mp ((nc_h_ne_top_iff u).mp hu)

private lemma abs_trig_add_sub_le (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x - y|)
    (j : Fin 2) (w₁ u₁ w₂ u₂ : Euc 2) :
    |f (w₁ j + u₁ j) - f (w₂ j + u₂ j)| ≤ ‖w₁ - w₂‖ + ‖u₁ - u₂‖ :=
  (hf _ _).trans <| by
    rw [show w₁ j + u₁ j - (w₂ j + u₂ j) = (w₁ - w₂) j + (u₁ - u₂) j by
      simp only [PiLp.sub_apply]; ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_apply_le_norm _ _) (abs_apply_le_norm _ _))

private lemma norm_ncGradW_le (i : Fin 2) (w u : Euc 2) : ‖ncGradW i w u‖ ≤ 2 := by
  fin_cases i <;> dsimp
  · rw [ncGradW_zero, norm_smul, norm_eucE0, mul_one, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by
      rw [abs_neg]; linarith [Real.abs_sin_le_one (w 0), Real.abs_cos_le_one (w 0 + u 0)])
  · rw [ncGradW_one, norm_smul, norm_eucE1, mul_one, Real.norm_eq_abs, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by
      rw [abs_neg]; linarith [Real.abs_cos_le_one (w 1), Real.abs_sin_le_one (w 1 + u 1)])

/-- `ncIntendedWitness` satisfies `AssumptionA3_NC` with $\mu_H = 1$, $L_w = 4$, $L_u = 5$,
$\Theta_w = 0$, $\sigma_w = 2$, $\Theta_u = 0$, $\sigma_u = 1$. -/
theorem ncIntendedWitness_assumptionA3_NC :
    AssumptionA3_NC ncIntendedWitness ncGradW ncGradU 1 4 5 0 2 0 1 where
  muH_nonneg := zero_le_one
  Lw_nonneg := by norm_num
  Lu_nonneg := by norm_num
  thetaW_nonneg := le_rfl
  sigmaW_nonneg := by norm_num
  thetaU_nonneg := le_rfl
  sigmaU_nonneg := zero_le_one
  strongConcave_u := ncHComp_strongConcave
  lipschitz_grad i w₁ u₁ w₂ u₂ := by
    have hw_norm : ‖ncGradW i w₁ u₁ - ncGradW i w₂ u₂‖ ≤ 2 * ‖w₁ - w₂‖ + ‖u₁ - u₂‖ := by
      fin_cases i <;> dsimp
      · rw [ncGradW_zero, ncGradW_zero, ← sub_smul, norm_smul, norm_eucE0, mul_one,
          Real.norm_eq_abs, show (-Real.sin (w₁ 0) + Real.cos (w₁ 0 + u₁ 0)) -
            (-Real.sin (w₂ 0) + Real.cos (w₂ 0 + u₂ 0)) =
            -(Real.sin (w₁ 0) - Real.sin (w₂ 0)) +
              (Real.cos (w₁ 0 + u₁ 0) - Real.cos (w₂ 0 + u₂ 0)) by ring]
        have h1 := (abs_sin_sub_sin_le (w₁ 0) (w₂ 0)).trans (by
          simpa using abs_apply_le_norm (w₁ - w₂) 0)
        have h2 := abs_trig_add_sub_le Real.cos abs_cos_sub_cos_le 0 w₁ u₁ w₂ u₂
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      · rw [ncGradW_one, ncGradW_one, ← sub_smul, norm_smul, norm_eucE1, mul_one,
          Real.norm_eq_abs, show (Real.cos (w₁ 1) - Real.sin (w₁ 1 + u₁ 1)) -
            (Real.cos (w₂ 1) - Real.sin (w₂ 1 + u₂ 1)) =
            (Real.cos (w₁ 1) - Real.cos (w₂ 1)) +
              -(Real.sin (w₁ 1 + u₁ 1) - Real.sin (w₂ 1 + u₂ 1)) by ring]
        have h1 := (abs_cos_sub_cos_le (w₁ 1) (w₂ 1)).trans (by
          simpa using abs_apply_le_norm (w₁ - w₂) 1)
        have h2 := abs_trig_add_sub_le Real.sin abs_sin_sub_sin_le 1 w₁ u₁ w₂ u₂
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    have hu_norm : ‖ncGradU i w₁ u₁ - ncGradU i w₂ u₂‖ ≤ ‖w₁ - w₂‖ + 3 * ‖u₁ - u₂‖ := by
      have htri : ∀ (a b : ℝ) (e : Euc 2), ‖e‖ = 1 →
          ‖a • e - (2 : ℝ) • u₁ - (b • e - (2 : ℝ) • u₂)‖ ≤ |a - b| + 2 * ‖u₁ - u₂‖ := by
        intro a b e he
        rw [show a • e - (2 : ℝ) • u₁ - (b • e - (2 : ℝ) • u₂) =
            (a - b) • e - (2 : ℝ) • (u₁ - u₂) by module]
        exact (norm_sub_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
            Real.norm_of_nonneg (by norm_num)])
      fin_cases i <;> dsimp
      · rw [ncGradU_zero, ncGradU_zero]
        linarith [htri (Real.cos (w₁ 0 + u₁ 0)) (Real.cos (w₂ 0 + u₂ 0)) eucE0 norm_eucE0,
          abs_trig_add_sub_le Real.cos abs_cos_sub_cos_le 0 w₁ u₁ w₂ u₂]
      · rw [ncGradU_one, ncGradU_one]
        have h := htri (-Real.sin (w₁ 1 + u₁ 1)) (-Real.sin (w₂ 1 + u₂ 1)) eucE1 norm_eucE1
        rw [show -Real.sin (w₁ 1 + u₁ 1) - -Real.sin (w₂ 1 + u₂ 1) =
          -(Real.sin (w₁ 1 + u₁ 1) - Real.sin (w₂ 1 + u₂ 1)) by ring, abs_neg] at h
        linarith [h, abs_trig_add_sub_le Real.sin abs_sin_sub_sin_le 1 w₁ u₁ w₂ u₂]
    have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
      nlinarith [sq_nonneg (a - b)]
    have hw_sq : ‖ncGradW i w₁ u₁ - ncGradW i w₂ u₂‖ ^ 2 ≤
        8 * ‖w₁ - w₂‖ ^ 2 + 2 * ‖u₁ - u₂‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hw_norm 2, hsq2 (2 * ‖w₁ - w₂‖) ‖u₁ - u₂‖]
    have hu_sq : ‖ncGradU i w₁ u₁ - ncGradU i w₂ u₂‖ ^ 2 ≤
        2 * ‖w₁ - w₂‖ ^ 2 + 18 * ‖u₁ - u₂‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hu_norm 2, hsq2 ‖w₁ - w₂‖ (3 * ‖u₁ - u₂‖)]
    norm_num; linarith [sq_nonneg ‖w₁ - w₂‖, sq_nonneg ‖u₁ - u₂‖]
  variance_w w u := by
    have h01 : ‖ncGradW 0 w u - ncGradW 1 w u‖ ≤ 2 * 2 := by
      linarith [(norm_sub_le (ncGradW 0 w u) (ncGradW 1 w u)).trans
        (add_le_add (norm_ncGradW_le 0 w u) (norm_ncGradW_le 1 w u))]
    have hv := fin2_variance_le (fun i ↦ ncGradW i w u) h01
    rw [MinimaxProblem.gradWAvg_apply]
    simpa only [Nat.cast_ofNat, zero_mul, zero_add] using hv
  variance_u w u := by
    have h01 : ‖ncGradU 0 w u - ncGradU 1 w u‖ ≤ 2 * 1 := by
      rw [ncGradU_zero, ncGradU_one, show (Real.cos (w 0 + u 0) • eucE0 - (2 : ℝ) • u) -
          ((-Real.sin (w 1 + u 1)) • eucE1 - (2 : ℝ) • u) =
          Real.cos (w 0 + u 0) • eucE0 + Real.sin (w 1 + u 1) • eucE1 by module]
      refine (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, norm_eucE0, norm_eucE1, mul_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs]
        linarith [Real.abs_cos_le_one (w 0 + u 0), Real.abs_sin_le_one (w 1 + u 1)])
    have hv := fin2_variance_le (fun i ↦ ncGradU i w u) h01
    rw [MinimaxProblem.gradUAvg_apply]
    simpa only [Nat.cast_ofNat, zero_mul, zero_add] using hv

/-- `ncIntendedWitness` satisfies `AssumptionA3` with $\Lambda_0 = 1$, $\Lambda_1 = 4$ for
any $\eta > 0$. -/
theorem ncIntendedWitness_assumptionA3 {η : ℝ≥0} (_hη : 0 < η) :
    ncIntendedWitness.AssumptionA3 (ncIntendedWitness.gradPhi0 ncGradW) η 1 4 := by
  refine ⟨le_rfl, by norm_num, fun w _ ↦ ?_⟩
  have havg : ‖ncIntendedWitness.gradPhi0 ncGradW w‖ ≤ 2 := by
    rw [MinimaxProblem.gradPhi0_apply, MinimaxProblem.gradWAvg_apply]
    exact fin2_avg_norm_le (fun i ↦ ncGradW i w (ncIntendedWitness.u0Star w))
      (norm_ncGradW_le 0 w _) (norm_ncGradW_le 1 w _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) havg 2,
    sq_nonneg ‖ncIntendedWitness.gradMapping (ncIntendedWitness.gradPhi0 ncGradW) η w‖]

/-- `ncIntendedWitness` satisfies `AssumptionA4` with $\hat{\Lambda}_0 = 1$, $\hat{\Lambda}_1 = 9$
for any $\hat{\eta} > 0$. -/
theorem ncIntendedWitness_assumptionA4 {ηHat : ℝ≥0} (_hη : 0 < ηHat) :
    ncIntendedWitness.AssumptionA4 (MinimaxProblem.gradUAvg ncGradU) ηHat 1 9 := by
  refine ⟨le_rfl, by norm_num, fun w u _ hu ↦ ?_⟩
  have hu_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp ((nc_h_ne_top_iff u).mp hu)
  have hcomp : ∀ i : Fin 2, ‖ncGradU i w u‖ ≤ 3 := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [ncGradU_zero]
      refine (norm_sub_le _ _).trans (by
        rw [norm_smul, norm_eucE0, mul_one, Real.norm_eq_abs, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        linarith [Real.abs_cos_le_one (w 0 + u 0)])
    · rw [ncGradU_one]
      refine (norm_sub_le _ _).trans (by
        rw [norm_smul, norm_eucE1, mul_one, Real.norm_eq_abs, abs_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        linarith [Real.abs_sin_le_one (w 1 + u 1)])
  have havg : ‖MinimaxProblem.gradUAvg ncGradU w u‖ ≤ 3 := by
    rw [MinimaxProblem.gradUAvg_apply]
    exact fin2_avg_norm_le (fun i ↦ ncGradU i w u) (hcomp 0) (hcomp 1)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) havg 2,
    sq_nonneg ‖ncIntendedWitness.lowerGradMapping (MinimaxProblem.gradUAvg ncGradU) ηHat w u‖]

/-- `ncIntendedWitness` satisfies `AssumptionA5` with $L_f = 1$. -/
theorem ncIntendedWitness_assumptionA5 : ncIntendedWitness.AssumptionA5 1 := by
  refine ⟨zero_le_one, fun x y gx _ _ hgx ↦ ?_⟩
  have hconv : ConvexOn ℝ univ (fun z : Euc 2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    strongConvexOn_zero.mp ((isStronglyConvexWith_coe_iff.mp
      (by simpa using isStronglyConvexWith_half_mul_norm_sq (H := Euc 2) 1)).mono zero_le_one)
  have hgx_eq : gx = id x := (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
    hconv (hasFDerivAt_half_norm_sq x)).mp hgx
  simp only [id_eq] at hgx_eq
  rw [hgx_eq, ncIntendedWitness_f, ncIntendedWitness_f, EReal.toReal_coe, EReal.toReal_coe,
    inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  linarith [real_inner_comm x y]

/-- Joint certification of non-degeneracy and all standing `(NC)` assumptions (`A0`, `A2`,
`A3_NC`, `A3`, `A4`, `A5`) on `ncIntendedWitness` with $\mu_H = \mu_h = M_h = L_f = 1$,
$L_w = 4$, $L_u = 5$, $\Theta_w = \Theta_u = 0$, $\sigma_w = 2$, $\sigma_u = 1$. -/
theorem ncIntendedWitness_joint_hypotheses :
    ncIntendedWitness.HComp 0 ≠ ncIntendedWitness.HComp 1 ∧
    ncIntendedWitness.AssumptionA0 ncGradW ncGradU ∧
    ncIntendedWitness.AssumptionA2 1 1 ∧
    AssumptionA3_NC ncIntendedWitness ncGradW ncGradU 1 4 5 0 2 0 1 ∧
    (∀ {η : ℝ≥0}, 0 < η → ncIntendedWitness.AssumptionA3 (ncIntendedWitness.gradPhi0 ncGradW)
      η 1 4) ∧
    (∀ {ηHat : ℝ≥0}, 0 < ηHat → ncIntendedWitness.AssumptionA4
      (MinimaxProblem.gradUAvg ncGradU) ηHat 1 9) ∧
    ncIntendedWitness.AssumptionA5 1 ∧
    (∀ w : Euc 2, ncIntendedWitness.f w ≠ ⊤) ∧
    (0 : ℝ) < 1 + 1 :=
  ⟨ncIntendedWitness_nondegenerate, ncIntendedWitness_assumptionA0,
    ncIntendedWitness_assumptionA2, ncIntendedWitness_assumptionA3_NC,
    fun hη ↦ ncIntendedWitness_assumptionA3 hη,
    fun hη ↦ ncIntendedWitness_assumptionA4 hη,
    ncIntendedWitness_assumptionA5, fun _ ↦ EReal.coe_ne_top _, by norm_num⟩

end Papers.arxiv_2410_22297
