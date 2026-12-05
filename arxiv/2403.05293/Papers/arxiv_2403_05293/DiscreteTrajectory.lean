module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.LebesgueZero
public import PaperLib.Optimization.FirstOrder.HyperbolicEntropy
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2403_05293.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# SMGD Trajectory, Polynomial Step-Size Negligibility, and Discrete Mirror Descent

This module provides the discrete-time SMGD trajectory foundations for Section 4 and Appendix D.1
of Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`), on canonical `EuclideanSpace ℝ (Fin d)`
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Canonical trajectory & Lebesgue-null step-size set**: `smgdPair`, `smgdU`, `smgdV`,
  `isSMGDTrajectory_smgd`, `IsSMGDTrajectory.eq_smgd`,
  `exists_mvPolynomial_smgd_wPlus_wMinus`, `ae_smgd_wPlus_wMinus_ne_zero`.
- **Convergence to interpolator**: `smgd_limit_mem_interpolatorSet`.
- **Complex logarithmic reparametrisation & discrete mirror descent**: `discreteLogReparam`,
  `cexp_discreteLogReparam`, `complexQ`, `bregmanRatioDiv`, `bregmanRatioDiv_nonneg_of_pos`,
  `bregmanRatioDiv_pos_of_pos_ne_one`, `re_complexQ_discreteDelta`, `discreteDeltaPlus`,
  `discreteDeltaMinus`, `discreteQPlus`, `discreteQMinus`, `discreteQPlus_re`, `discreteQMinus_re`,
  `sum_Icc_geom_swap`, `discreteAlphaPlusSq`, `discreteAlphaMinusSq`, `discretePhi`,
  `wPlus_sq_eq_discreteAlphaPlusSq_mul_exp`, `wMinus_sq_eq_discreteAlphaMinusSq_mul_exp`,
  `balancedness_ofLp_eq_sqrt_discreteAlphaSq`, `gradMirrorPotential_discretePhi`,
  `mgd_mirror_descent_rec`.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Canonical SMGD Trajectory and Measure-Zero Non-Invertibility Locus -/

section PolynomialTrajectory

/-- Canonical recursive pair `(u_k, v_k)` generating an SMGD trajectory from `(u₀, v₀)`. -/
noncomputable def smgdPair {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (u₀, v₀)
  | 1 => (u₀, v₀)
  | k + 2 =>
    let uv := smgdPair X y B γ β u₀ v₀ (k + 1)
    let uvPrev := smgdPair X y B γ β u₀ v₀ k
    let g := gradBatchLoss X y (B (k + 1)) (predictor uv.1 uv.2)
    (uv.1 - γ • hadamardMul g uv.2 + β • (uv.1 - uvPrev.1),
      uv.2 - γ • hadamardMul g uv.1 + β • (uv.2 - uvPrev.2))

@[simp, grind =]
theorem smgdPair_zero {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    smgdPair X y B γ β u₀ v₀ 0 = (u₀, v₀) := by rfl

@[simp, grind =]
theorem smgdPair_one {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    smgdPair X y B γ β u₀ v₀ 1 = (u₀, v₀) := by rfl

theorem smgdPair_succ_succ {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    smgdPair X y B γ β u₀ v₀ (k + 2) =
      let uv := smgdPair X y B γ β u₀ v₀ (k + 1)
      let uvPrev := smgdPair X y B γ β u₀ v₀ k
      let g := gradBatchLoss X y (B (k + 1)) (predictor uv.1 uv.2)
      (uv.1 - γ • hadamardMul g uv.2 + β • (uv.1 - uvPrev.1),
        uv.2 - γ • hadamardMul g uv.1 + β • (uv.2 - uvPrev.2)) := by rfl

/-- First weight sequence `u_k` of the canonical SMGD trajectory. -/
noncomputable def smgdU {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (smgdPair X y B γ β u₀ v₀ k).1

/-- Second weight sequence `v_k` of the canonical SMGD trajectory. -/
noncomputable def smgdV {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (smgdPair X y B γ β u₀ v₀ k).2

theorem smgdU_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    smgdU X y B γ β u₀ v₀ k = (smgdPair X y B γ β u₀ v₀ k).1 := by rfl

theorem smgdV_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    smgdV X y B γ β u₀ v₀ k = (smgdPair X y B γ β u₀ v₀ k).2 := by rfl

@[simp, grind =]
theorem smgdU_zero {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    smgdU X y B γ β u₀ v₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem smgdU_one {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    smgdU X y B γ β u₀ v₀ 1 = u₀ := by rfl

@[simp, grind =]
theorem smgdV_zero {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    smgdV X y B γ β u₀ v₀ 0 = v₀ := by rfl

@[simp, grind =]
theorem smgdV_one {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    smgdV X y B γ β u₀ v₀ 1 = v₀ := by rfl

theorem smgdU_succ_succ {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    smgdU X y B γ β u₀ v₀ (k + 2) =
      smgdU X y B γ β u₀ v₀ (k + 1) -
        γ • hadamardMul
          (gradBatchLoss X y (B (k + 1))
            (predictor (smgdU X y B γ β u₀ v₀ (k + 1)) (smgdV X y B γ β u₀ v₀ (k + 1))))
          (smgdV X y B γ β u₀ v₀ (k + 1)) +
        β • (smgdU X y B γ β u₀ v₀ (k + 1) - smgdU X y B γ β u₀ v₀ k) := by
  rfl

theorem smgdV_succ_succ {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    smgdV X y B γ β u₀ v₀ (k + 2) =
      smgdV X y B γ β u₀ v₀ (k + 1) -
        γ • hadamardMul
          (gradBatchLoss X y (B (k + 1))
            (predictor (smgdU X y B γ β u₀ v₀ (k + 1)) (smgdV X y B γ β u₀ v₀ (k + 1))))
          (smgdU X y B γ β u₀ v₀ (k + 1)) +
        β • (smgdV X y B γ β u₀ v₀ (k + 1) - smgdV X y B γ β u₀ v₀ k) := by
  rfl

theorem isSMGDTrajectory_smgd {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (γ β : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    IsSMGDTrajectory X y B γ β (smgdU X y B γ β u₀ v₀) (smgdV X y B γ β u₀ v₀) := by
  rw [isSMGDTrajectory_def]
  refine ⟨rfl, rfl, fun k hk ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  exact ⟨smgdU_succ_succ X y B γ β u₀ v₀ m, smgdV_succ_succ X y B γ β u₀ v₀ m⟩

theorem IsSMGDTrajectory.eq_smgd {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {B : ℕ → Finset (Fin n)} {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : IsSMGDTrajectory X y B γ β u v) (k : ℕ) :
    u k = smgdU X y B γ β (u 0) (v 0) k ∧ v k = smgdV X y B γ β (u 0) (v 0) k := by
  rw [isSMGDTrajectory_def] at h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · exact ⟨rfl, rfl⟩
    · exact ⟨h.1, h.2.1⟩
    · rcases ih (m + 1) (by omega) with ⟨hu1, hv1⟩
      rcases ih m (by omega) with ⟨hu0, hv0⟩
      rcases h.2.2 (m + 1) (by omega) with ⟨hustep, hvstep⟩
      simp only [Nat.add_sub_cancel] at hustep hvstep
      rw [hu1, hv1, hu0] at hustep
      rw [hu1, hv1, hv0] at hvstep
      exact ⟨hustep.trans (smgdU_succ_succ _ _ _ _ _ _ _ m).symm,
        hvstep.trans (smgdV_succ_succ _ _ _ _ _ _ _ m).symm⟩

private noncomputable def smgdPolyPair {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (B : ℕ → Finset (Fin n)) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin d → MvPolynomial (Fin 2) ℝ) × (Fin d → MvPolynomial (Fin 2) ℝ)
  | 0 => (fun i ↦ MvPolynomial.C (u₀.ofLp i), fun i ↦ MvPolynomial.C (v₀.ofLp i))
  | 1 => (fun i ↦ MvPolynomial.C (u₀.ofLp i), fun i ↦ MvPolynomial.C (v₀.ofLp i))
  | k + 2 =>
    let uv := smgdPolyPair X y B u₀ v₀ (k + 1)
    let uvPrev := smgdPolyPair X y B u₀ v₀ k
    let g : Fin d → MvPolynomial (Fin 2) ℝ := fun i ↦
      MvPolynomial.C (1 / ((B (k + 1)).card : ℝ)) *
        ∑ j ∈ B (k + 1),
          ((∑ l : Fin d, MvPolynomial.C ((X j).ofLp l) * (uv.1 l * uv.2 l)) -
            MvPolynomial.C (y j)) * MvPolynomial.C ((X j).ofLp i)
    (fun i ↦ uv.1 i - MvPolynomial.X 0 * g i * uv.2 i + MvPolynomial.X 1 * (uv.1 i - uvPrev.1 i),
      fun i ↦ uv.2 i - MvPolynomial.X 0 * g i * uv.1 i + MvPolynomial.X 1 * (uv.2 i - uvPrev.2 i))

private lemma eval_smgdPolyPair {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (B : ℕ → Finset (Fin n)) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (γ β : ℝ) (k : ℕ) :
    (∀ i, MvPolynomial.eval ![γ, β] ((smgdPolyPair X y B u₀ v₀ k).1 i) =
        (smgdU X y B γ β u₀ v₀ k).ofLp i) ∧
      (∀ i, MvPolynomial.eval ![γ, β] ((smgdPolyPair X y B u₀ v₀ k).2 i) =
        (smgdV X y B γ β u₀ v₀ k).ofLp i) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [smgdPolyPair]
    · simp only [zero_add, smgdPolyPair, MvPolynomial.eval_C, smgdU_one, smgdV_one, implies_true,
        and_self]
    · rcases ih (m + 1) (by omega) with ⟨hu1, hv1⟩
      rcases ih m (by omega) with ⟨hu0, hv0⟩
      let uv := smgdPolyPair X y B u₀ v₀ (m + 1)
      have hgrad (i : Fin d) :
          MvPolynomial.eval ![γ, β]
            (MvPolynomial.C (1 / ((B (m + 1)).card : ℝ)) *
              ∑ j ∈ B (m + 1),
                ((∑ l : Fin d, MvPolynomial.C ((X j).ofLp l) * (uv.1 l * uv.2 l)) -
                  MvPolynomial.C (y j)) * MvPolynomial.C ((X j).ofLp i)) =
            (gradBatchLoss X y (B (m + 1))
              (predictor (smgdU X y B γ β u₀ v₀ (m + 1))
                (smgdV X y B γ β u₀ v₀ (m + 1)))).ofLp i := by
        simp only [map_mul, map_sum, map_sub, MvPolynomial.eval_C, gradBatchLoss_ofLp]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hinner :
            ∑ l : Fin d, (X j).ofLp l *
                (MvPolynomial.eval ![γ, β] (uv.1 l) * MvPolynomial.eval ![γ, β] (uv.2 l)) =
              ⟪X j, predictor (smgdU X y B γ β u₀ v₀ (m + 1))
                (smgdV X y B γ β u₀ v₀ (m + 1))⟫_ℝ := by
          simp only [PiLp.inner_apply, Real.inner_apply, predictor_ofLp]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hu1 l, hv1 l]
        rw [hinner]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := smgdU_succ_succ X y B γ β u₀ v₀ m
        have h1i := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hadamardMul_ofLp] at h1i
        rw [h1i]
        change MvPolynomial.eval ![γ, β] (uv.1 i - MvPolynomial.X 0 * _ * uv.2 i +
          MvPolynomial.X 1 * (uv.1 i - (smgdPolyPair X y B u₀ v₀ m).1 i)) = _
        simp only [map_add, map_sub, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← map_mul (MvPolynomial.eval ![γ, β]), hgrad i, hu1 i, hv1 i, hu0 i]
        ring
      · have h1 := smgdV_succ_succ X y B γ β u₀ v₀ m
        have h1i := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hadamardMul_ofLp] at h1i
        rw [h1i]
        change MvPolynomial.eval ![γ, β] (uv.2 i - MvPolynomial.X 0 * _ * uv.1 i +
          MvPolynomial.X 1 * (uv.2 i - (smgdPolyPair X y B u₀ v₀ m).2 i)) = _
        simp only [map_add, map_sub, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← map_mul (MvPolynomial.eval ![γ, β]), hgrad i, hu1 i, hv1 i, hv0 i]
        ring

private lemma eval_smgdPolyPair_zero {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (B : ℕ → Finset (Fin n)) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∀ i, MvPolynomial.eval ![0, 0] ((smgdPolyPair X y B u₀ v₀ k).1 i) = u₀.ofLp i) ∧
      (∀ i, MvPolynomial.eval ![0, 0] ((smgdPolyPair X y B u₀ v₀ k).2 i) = v₀.ofLp i) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [smgdPolyPair]
    · simp [smgdPolyPair]
    · rcases ih (m + 1) (by omega) with ⟨hu1, hv1⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · change MvPolynomial.eval ![0, 0] ((smgdPolyPair X y B u₀ v₀ (m + 1)).1 i -
          MvPolynomial.X 0 * _ * _ + MvPolynomial.X 1 * _) = _
        simp only [map_add, map_sub, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, sub_zero, add_zero]
        exact hu1 i
      · change MvPolynomial.eval ![0, 0] ((smgdPolyPair X y B u₀ v₀ (m + 1)).2 i -
          MvPolynomial.X 0 * _ * _ + MvPolynomial.X 1 * _) = _
        simp only [map_add, map_sub, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, sub_zero, add_zero]
        exact hv1 i

/-- Each coordinate `(wPlus (smgdU ...) (smgdV ...)).ofLp i` and `(wMinus ...).ofLp i` at step `k`
is the evaluation of a two-variable polynomial in `(γ, β)` whose constant term at `(0, 0)` equals
`(wPlus u₀ v₀).ofLp i` (respectively `(wMinus u₀ v₀).ofLp i`). -/
theorem exists_mvPolynomial_smgd_wPlus_wMinus {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (B : ℕ → Finset (Fin n))
    (u₀ v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    ∃ PPlus PMinus : MvPolynomial (Fin 2) ℝ,
      (∀ γ β : ℝ,
        MvPolynomial.eval ![γ, β] PPlus =
          (wPlus (smgdU X y B γ β u₀ v₀ k) (smgdV X y B γ β u₀ v₀ k)).ofLp i ∧
        MvPolynomial.eval ![γ, β] PMinus =
          (wMinus (smgdU X y B γ β u₀ v₀ k) (smgdV X y B γ β u₀ v₀ k)).ofLp i) ∧
      MvPolynomial.eval ![0, 0] PPlus = (wPlus u₀ v₀).ofLp i ∧
      MvPolynomial.eval ![0, 0] PMinus = (wMinus u₀ v₀).ofLp i := by
  refine ⟨(smgdPolyPair X y B u₀ v₀ k).1 i + (smgdPolyPair X y B u₀ v₀ k).2 i,
    (smgdPolyPair X y B u₀ v₀ k).1 i - (smgdPolyPair X y B u₀ v₀ k).2 i, fun γ β ↦ ?_, ?_, ?_⟩
  · rcases eval_smgdPolyPair X y B u₀ v₀ γ β k with ⟨hu, hv⟩
    simp only [map_add, map_sub, wPlus_ofLp, wMinus_ofLp]
    exact ⟨by rw [hu i, hv i], by rw [hu i, hv i]⟩
  · rcases eval_smgdPolyPair_zero X y B u₀ v₀ k with ⟨hu, hv⟩
    simp only [map_add, wPlus_ofLp, hu i, hv i]
  · rcases eval_smgdPolyPair_zero X y B u₀ v₀ k with ⟨hu, hv⟩
    simp only [map_sub, wMinus_ofLp, hu i, hv i]

/-- **Section 4 / Appendix D.1 (Lebesgue-null step-size set)**: whenever `Δ₀ > 0` coordinatewise,
for Lebesgue-a.e. `(γ, β) : ℝ × ℝ` the SMGD iterates `w_{±, k}` never hit `0` at any step `k` or
coordinate `i`. -/
theorem ae_smgd_wPlus_wMinus_ne_zero {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (B : ℕ → Finset (Fin n))
    {u₀ v₀ : EuclideanSpace ℝ (Fin d)} (hΔ₀ : ∀ i, 0 < (balancedness u₀ v₀).ofLp i) :
    ∀ᵐ p : ℝ × ℝ ∂volume, ∀ (k : ℕ) (i : Fin d),
      (wPlus (smgdU X y B p.1 p.2 u₀ v₀ k) (smgdV X y B p.1 p.2 u₀ v₀ k)).ofLp i ≠ 0 ∧
      (wMinus (smgdU X y B p.1 p.2 u₀ v₀ k) (smgdV X y B p.1 p.2 u₀ v₀ k)).ofLp i ≠ 0 := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro i
  obtain ⟨PPlus, PMinus, heval, h0P, h0M⟩ :=
    exists_mvPolynomial_smgd_wPlus_wMinus X y B u₀ v₀ k i
  have hΔ_i := hΔ₀ i
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_pos, mul_ne_zero_iff] at hΔ_i
  have hPPlus_ne : PPlus ≠ 0 :=
    MvPolynomial.ne_zero_of_exists_eval_ne_zero ⟨![0, 0], by rw [h0P]; exact hΔ_i.1⟩
  have hPMinus_ne : PMinus ≠ 0 :=
    MvPolynomial.ne_zero_of_exists_eval_ne_zero ⟨![0, 0], by rw [h0M]; exact hΔ_i.2⟩
  have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hnull (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
      ∀ᵐ p : ℝ × ℝ ∂volume, MvPolynomial.eval ![p.1, p.2] P ≠ 0 := by
    rw [ae_iff]
    have hpre :
        {p : ℝ × ℝ | ¬ MvPolynomial.eval ![p.1, p.2] P ≠ 0} =
          (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹'
            {x : Fin 2 → ℝ | MvPolynomial.eval x P = 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage]
      have hvec : ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p) = ![p.1, p.2] := by
        ext j; fin_cases j <;> rfl
      rw [hvec]
    rw [hpre, hmp.measure_preimage_equiv]
    exact MvPolynomial.volume_setOf_eval_eq_zero hP
  filter_upwards [hnull PPlus hPPlus_ne, hnull PMinus hPMinus_ne] with p hpP hpM
  rcases heval p.1 p.2 with ⟨h1, h2⟩
  exact ⟨h1 ▸ hpP, h2 ▸ hpM⟩

end PolynomialTrajectory

/-! ### 2. Convergence to an Interpolator under Assumptions 3 & 4 -/

section ConvergenceToInterpolator

private lemma tendsto_euclideanSpace_iff {d : ℕ} {α : Type*} {l : Filter α}
    (f : α → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto f l (𝓝 x) ↔ ∀ i : Fin d, Tendsto (fun k ↦ (f k).ofLp i) l (𝓝 (x.ofLp i)) := by
  constructor
  · intro h i
    exact (((EuclideanSpace.equiv (Fin d) ℝ).continuous.tendsto x).comp h |>
      tendsto_pi_nhds.mp) i
  · intro h
    have hp : Tendsto (fun k ↦ (EuclideanSpace.equiv (Fin d) ℝ) (f k)) l
        (𝓝 (EuclideanSpace.equiv (Fin d) ℝ x)) := tendsto_pi_nhds.mpr h
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hp

/-- **Appendix D.1 (Convergence to an interpolator)**: under Assumptions `ass:discrete:convergence`
and `ass:discrete:balancedness` (`u_k → u_∞`, `v_k → v_∞`, `Δ_∞ > 0`), with `γ ≠ 0`, nonempty
batches covering every coordinate infinitely often, and `(interpolatorSet X y).Nonempty`, the
limiting predictor `u_∞ ⊙ v_∞` belongs to `interpolatorSet X y`. -/
theorem smgd_limit_mem_interpolatorSet {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hS : (interpolatorSet X y).Nonempty) (hγ : γ ≠ 0)
    (hB_ne : ∀ k, (B k).Nonempty) (hB_freq : ∀ i : Fin n, ∃ᶠ k in atTop, i ∈ B k)
    (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    predictor uInf vInf ∈ interpolatorSet X y := by
  rcases hS with ⟨θStar, hStar⟩
  have hu_coord := (tendsto_euclideanSpace_iff u uInf).mp hu
  have hv_coord := (tendsto_euclideanSpace_iff v vInf).mp hv
  have hθ_lim : Tendsto (fun k ↦ predictor (u k) (v k)) atTop (𝓝 (predictor uInf vInf)) := by
    rw [tendsto_euclideanSpace_iff]
    intro j
    simpa only [predictor_ofLp] using (hu_coord j).mul (hv_coord j)
  have hgrad_lim :
      Tendsto (fun k ↦ gradBatchLoss X y (B k) (predictor (u k) (v k))) atTop (𝓝 0) := by
    rw [tendsto_euclideanSpace_iff]
    intro j
    have hw_lim :
        Tendsto (fun k ↦ (wPlus (u k) (v k)).ofLp j) atTop (𝓝 ((wPlus uInf vInf).ofLp j)) := by
      simpa only [wPlus_ofLp] using (hu_coord j).add (hv_coord j)
    have hwInf_ne : (wPlus uInf vInf).ofLp j ≠ 0 := by
      have hΔj := hΔInf j
      rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_pos, mul_ne_zero_iff] at hΔj
      exact hΔj.1
    have hw_succ : Tendsto (fun k ↦ (wPlus (u (k + 1)) (v (k + 1))).ofLp j) atTop
        (𝓝 ((wPlus uInf vInf).ofLp j)) := hw_lim.comp (tendsto_add_atTop_nat 1)
    have hw_pred : Tendsto (fun k ↦ (wPlus (u (k - 1)) (v (k - 1))).ofLp j) atTop
        (𝓝 ((wPlus uInf vInf).ofLp j)) := hw_lim.comp (tendsto_sub_atTop_nat 1)
    have hrhs_lim :
        Tendsto (fun k ↦
          ((wPlus (u k) (v k)).ofLp j - (wPlus (u (k + 1)) (v (k + 1))).ofLp j +
            β * ((wPlus (u k) (v k)).ofLp j - (wPlus (u (k - 1)) (v (k - 1))).ofLp j)) /
              (γ * (wPlus (u k) (v k)).ofLp j))
          atTop (𝓝 0) := by
      have hnum :
          Tendsto (fun k ↦
            (wPlus (u k) (v k)).ofLp j - (wPlus (u (k + 1)) (v (k + 1))).ofLp j +
              β * ((wPlus (u k) (v k)).ofLp j - (wPlus (u (k - 1)) (v (k - 1))).ofLp j))
            atTop (𝓝 0) := by
        simpa using (hw_lim.sub hw_succ).add ((tendsto_const_nhds.mul (hw_lim.sub hw_pred)))
      have hden : Tendsto (fun k ↦ γ * (wPlus (u k) (v k)).ofLp j) atTop
          (𝓝 (γ * (wPlus uInf vInf).ofLp j)) := tendsto_const_nhds.mul hw_lim
      have hdiv := hnum.div hden (mul_ne_zero hγ hwInf_ne)
      rw [zero_div] at hdiv
      exact hdiv
    refine hrhs_lim.congr' ?_
    have hev_ne : ∀ᶠ k in atTop, (wPlus (u k) (v k)).ofLp j ≠ 0 :=
      hw_lim.eventually_ne hwInf_ne
    filter_upwards [eventually_ge_atTop 1, hev_ne] with k hk hwk
    have hrec := hTraj.wPlus_coord_rec hk j
    have hden_ne : γ * (wPlus (u k) (v k)).ofLp j ≠ 0 := mul_ne_zero hγ hwk
    have hnum_eq :
        (wPlus (u k) (v k)).ofLp j - (wPlus (u (k + 1)) (v (k + 1))).ofLp j +
            β * ((wPlus (u k) (v k)).ofLp j - (wPlus (u (k - 1)) (v (k - 1))).ofLp j) =
          (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp j *
            (γ * (wPlus (u k) (v k)).ofLp j) := by
      linarith
    rw [hnum_eq, mul_div_cancel_right₀ _ hden_ne]
  rw [mem_interpolatorSet_iff]
  intro i
  have hEx : ∃ B₀ : Finset (Fin n), i ∈ B₀ ∧ ∃ᶠ k in atTop, B k = B₀ := by
    by_contra hnot
    push Not at hnot
    have hev : ∀ᶠ k in atTop, ∀ B₀ ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
        B k ≠ B₀ := by
      rw [Finset.eventually_all]
      intro B₀ hB₀
      exact hnot B₀ (Finset.mem_filter.mp hB₀).2
    have hnever : ∀ᶠ k in atTop, i ∉ B k := by
      filter_upwards [hev] with k hk hi
      exact hk (B k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) rfl
    exact hB_freq i hnever
  rcases hEx with ⟨B₀, hiB₀, hfreq⟩
  have hB₀_ne : B₀.Nonempty := by
    obtain ⟨k, _, hk⟩ := Filter.frequently_atTop.mp hfreq 0
    rw [← hk]; exact hB_ne k
  let F : Filter ℕ := atTop ⊓ 𝓟 {k | B k = B₀}
  have hF_neBot : F.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hgrad_B₀_cont : Continuous (gradBatchLoss X y B₀) := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
    change Continuous fun θ ↦ (gradBatchLoss X y B₀ θ).ofLp j
    simp only [gradBatchLoss_ofLp]
    refine continuous_const.mul ?_
    have hsum_cont : ∀ S : Finset (Fin n),
        Continuous (fun θ ↦ ∑ m ∈ S, (⟪X m, θ⟫_ℝ - y m) * (X m).ofLp j) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s has ih =>
        simp only [Finset.sum_insert has]
        exact ((((innerSL ℝ (X a)).continuous).sub continuous_const).mul continuous_const).add ih
    exact hsum_cont B₀
  have hlim1 : Tendsto (fun k ↦ gradBatchLoss X y B₀ (predictor (u k) (v k))) F
      (𝓝 (gradBatchLoss X y B₀ (predictor uInf vInf))) :=
    (hgrad_B₀_cont.tendsto _).comp (hθ_lim.mono_left inf_le_left)
  have hlim2 : Tendsto (fun k ↦ gradBatchLoss X y B₀ (predictor (u k) (v k))) F (𝓝 0) := by
    refine (hgrad_lim.mono_left inf_le_left).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self {k | B k = B₀})] with k hk
    have hBk : B k = B₀ := hk
    rw [hBk]
  have hzero : gradBatchLoss X y B₀ (predictor uInf vInf) = 0 := tendsto_nhds_unique hlim1 hlim2
  exact (gradBatchLoss_eq_zero_iff hB₀_ne hStar (predictor uInf vInf)).mp hzero i hiB₀

end ConvergenceToInterpolator

/-! ### 3. Complex Logarithmic Reparametrisation and Discrete Mirror Descent -/

section ComplexReparamAndMirror

/-- Complex logarithmic reparametrisation `g(x) = log |x|` if `x > 0` else `log |x| + π * I`. -/
noncomputable def discreteLogReparam (x : ℝ) : ℂ :=
  if 0 < x then (Real.log |x| : ℂ) else (Real.log |x| : ℂ) + (Real.pi : ℂ) * Complex.I

theorem discreteLogReparam_def (x : ℝ) :
    discreteLogReparam x =
      if 0 < x then (Real.log |x| : ℂ) else (Real.log |x| : ℂ) + (Real.pi : ℂ) * Complex.I := by
  rfl

theorem cexp_discreteLogReparam {x : ℝ} (hx : x ≠ 0) :
    Complex.exp (discreteLogReparam x) = (x : ℂ) := by
  rw [discreteLogReparam_def]
  split_ifs with hpos
  · rw [← Complex.ofReal_exp, abs_of_pos hpos, Real.exp_log hpos]
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, abs_of_neg hneg,
      Real.exp_log (neg_pos.mpr hneg)]
    simp

/-- Complex quadratic-exponential remainder `q(z) = exp z - (1 + z)`. -/
noncomputable def complexQ (z : ℂ) : ℂ := Complex.exp z - (1 + z)

theorem complexQ_def (z : ℂ) : complexQ z = Complex.exp z - (1 + z) := by rfl

@[simp, grind =]
theorem complexQ_zero : complexQ 0 = 0 := by simp [complexQ_def]

/-- Scalar log-ratio divergence `r(z) = (z - 1) - log |z|`. -/
noncomputable def bregmanRatioDiv (z : ℝ) : ℝ := (z - 1) - Real.log |z|

theorem bregmanRatioDiv_def (z : ℝ) : bregmanRatioDiv z = (z - 1) - Real.log |z| := by rfl

@[simp, grind =]
theorem bregmanRatioDiv_one : bregmanRatioDiv 1 = 0 := by simp [bregmanRatioDiv_def]

theorem bregmanRatioDiv_nonneg_of_pos {z : ℝ} (hz : 0 < z) : 0 ≤ bregmanRatioDiv z := by
  rw [bregmanRatioDiv_def, abs_of_pos hz]
  linarith [Real.log_le_sub_one_of_pos hz]

theorem bregmanRatioDiv_pos_of_pos_ne_one {z : ℝ} (hz : 0 < z) (hne : z ≠ 1) :
    0 < bregmanRatioDiv z := by
  rw [bregmanRatioDiv_def, abs_of_pos hz]
  linarith [Real.log_lt_sub_one_of_pos hz hne]

theorem discreteLogReparam_sub {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    (discreteLogReparam x₂ - discreteLogReparam x₁).re = Real.log |x₂ / x₁| ∧
      ((0 < x₁ * x₂ → (discreteLogReparam x₂ - discreteLogReparam x₁).im = 0) ∧
        (0 < x₁ → x₂ < 0 → (discreteLogReparam x₂ - discreteLogReparam x₁).im = Real.pi) ∧
        (x₁ < 0 → 0 < x₂ → (discreteLogReparam x₂ - discreteLogReparam x₁).im = -Real.pi)) := by
  have hlog : Real.log |x₂| - Real.log |x₁| = Real.log |x₂ / x₁| := by
    rw [abs_div, Real.log_div (abs_ne_zero.mpr hx₂) (abs_ne_zero.mpr hx₁)]
  rw [discreteLogReparam_def, discreteLogReparam_def]
  by_cases h2 : 0 < x₂ <;> by_cases h1 : 0 < x₁
  · simp only [h2, h1, ↓reduceIte]
    refine ⟨by simp [abs_of_pos h2, abs_of_pos h1, Real.log_div h2.ne' h1.ne'],
      ⟨fun _ ↦ by simp, fun _ h ↦ by linarith, fun h _ ↦ by linarith⟩⟩
  · have hx1n : x₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hx₁
    simp only [h2, h1, ↓reduceIte]
    refine ⟨?_, ⟨fun hmul ↦ by nlinarith, fun _ _ ↦ by linarith, fun _ _ ↦ by simp⟩⟩
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact hlog
  · have hx2n : x₂ < 0 := lt_of_le_of_ne (not_lt.mp h2) hx₂
    simp only [h2, h1, ↓reduceIte]
    refine ⟨?_, ⟨fun hmul ↦ by nlinarith, fun _ _ ↦ by simp, fun _ _ ↦ by linarith⟩⟩
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact hlog
  · have hx1n : x₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hx₁
    have hx2n : x₂ < 0 := lt_of_le_of_ne (not_lt.mp h2) hx₂
    simp only [h2, h1, ↓reduceIte]
    refine ⟨?_, ⟨fun _ ↦ by simp, fun h1p _ ↦ h1p.elim, fun _ h2p ↦ h2p.elim⟩⟩
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact hlog

theorem re_complexQ_discreteDelta {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    (complexQ (discreteLogReparam x₂ - discreteLogReparam x₁)).re = bregmanRatioDiv (x₂ / x₁) ∧
      (complexQ (-(discreteLogReparam x₂ - discreteLogReparam x₁))).re =
        bregmanRatioDiv (x₁ / x₂) := by
  have hexp1 :
      Complex.exp (discreteLogReparam x₂ - discreteLogReparam x₁) = ((x₂ / x₁ : ℝ) : ℂ) := by
    rw [Complex.exp_sub, cexp_discreteLogReparam hx₂, cexp_discreteLogReparam hx₁,
      Complex.ofReal_div]
  have hexp2 :
      Complex.exp (-(discreteLogReparam x₂ - discreteLogReparam x₁)) = ((x₁ / x₂ : ℝ) : ℂ) := by
    rw [neg_sub, Complex.exp_sub, cexp_discreteLogReparam hx₁, cexp_discreteLogReparam hx₂,
      Complex.ofReal_div]
  have hre1 : (discreteLogReparam x₂ - discreteLogReparam x₁).re = Real.log |x₂ / x₁| :=
    (discreteLogReparam_sub hx₁ hx₂).1
  have hre2 : (-(discreteLogReparam x₂ - discreteLogReparam x₁)).re = Real.log |x₁ / x₂| := by
    rw [neg_sub]
    exact (discreteLogReparam_sub hx₂ hx₁).1
  refine ⟨?_, ?_⟩
  · rw [complexQ_def, Complex.sub_re, hexp1, Complex.ofReal_re, Complex.add_re, Complex.one_re,
      hre1, bregmanRatioDiv_def]
    ring
  · rw [complexQ_def, Complex.sub_re, hexp2, Complex.ofReal_re, Complex.add_re, Complex.one_re,
      hre2, bregmanRatioDiv_def]
    ring

/-- Log-difference increment `δ_{+, k} = g(w_{+, k}) - g(w_{+, k-1})` for `k : ℕ`. -/
noncomputable def discreteDeltaPlus {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℂ :=
  discreteLogReparam ((wPlus (u k) (v k)).ofLp i) -
    discreteLogReparam ((wPlus (u (k - 1)) (v (k - 1))).ofLp i)

theorem discreteDeltaPlus_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    discreteDeltaPlus u v k i =
      discreteLogReparam ((wPlus (u k) (v k)).ofLp i) -
        discreteLogReparam ((wPlus (u (k - 1)) (v (k - 1))).ofLp i) := by rfl

/-- Log-difference increment `δ_{-, k} = g(w_{-, k}) - g(w_{-, k-1})` for `k : ℕ`. -/
noncomputable def discreteDeltaMinus {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℂ :=
  discreteLogReparam ((wMinus (u k) (v k)).ofLp i) -
    discreteLogReparam ((wMinus (u (k - 1)) (v (k - 1))).ofLp i)

theorem discreteDeltaMinus_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    discreteDeltaMinus u v k i =
      discreteLogReparam ((wMinus (u k) (v k)).ofLp i) -
        discreteLogReparam ((wMinus (u (k - 1)) (v (k - 1))).ofLp i) := by rfl

/-- Complex residue `Q_{+, k} = q(δ_{+, k+1}) + β q(-δ_{+, k})`. -/
noncomputable def discreteQPlus {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (k : ℕ) (i : Fin d) : ℂ :=
  complexQ (discreteDeltaPlus u v (k + 1) i) + (β : ℂ) * complexQ (-discreteDeltaPlus u v k i)

theorem discreteQPlus_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) (k : ℕ)
    (i : Fin d) :
    discreteQPlus u v β k i =
      complexQ (discreteDeltaPlus u v (k + 1) i) +
        (β : ℂ) * complexQ (-discreteDeltaPlus u v k i) := by rfl

/-- Complex residue `Q_{-, k} = q(δ_{-, k+1}) + β q(-δ_{-, k})`. -/
noncomputable def discreteQMinus {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (k : ℕ) (i : Fin d) : ℂ :=
  complexQ (discreteDeltaMinus u v (k + 1) i) + (β : ℂ) * complexQ (-discreteDeltaMinus u v k i)

theorem discreteQMinus_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) (k : ℕ)
    (i : Fin d) :
    discreteQMinus u v β k i =
      complexQ (discreteDeltaMinus u v (k + 1) i) +
        (β : ℂ) * complexQ (-discreteDeltaMinus u v k i) := by rfl

theorem discreteDeltaPlus_one {d : ℕ} {u v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hu : u 1 = u 0) (hv : v 1 = v 0) (i : Fin d) :
    discreteDeltaPlus u v 1 i = 0 := by
  simp [discreteDeltaPlus_def, hu, hv]

theorem discreteDeltaMinus_one {d : ℕ} {u v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hu : u 1 = u 0) (hv : v 1 = v 0) (i : Fin d) :
    discreteDeltaMinus u v 1 i = 0 := by
  simp [discreteDeltaMinus_def, hu, hv]

theorem discreteQPlus_re {d : ℕ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} (β : ℝ)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0) (k : ℕ) (i : Fin d) :
    (discreteQPlus u v β k i).re =
      bregmanRatioDiv ((wPlus (u (k + 1)) (v (k + 1))).ofLp i / (wPlus (u k) (v k)).ofLp i) +
        β * bregmanRatioDiv
          ((wPlus (u (k - 1)) (v (k - 1))).ofLp i / (wPlus (u k) (v k)).ofLp i) := by
  rw [discreteQPlus_def, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, discreteDeltaPlus_def, discreteDeltaPlus_def, Nat.add_sub_cancel]
  rw [(re_complexQ_discreteDelta (hne k i) (hne (k + 1) i)).1,
    (re_complexQ_discreteDelta (hne (k - 1) i) (hne k i)).2]

theorem discreteQMinus_re {d : ℕ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} (β : ℝ)
    (hne : ∀ k i, (wMinus (u k) (v k)).ofLp i ≠ 0) (k : ℕ) (i : Fin d) :
    (discreteQMinus u v β k i).re =
      bregmanRatioDiv ((wMinus (u (k + 1)) (v (k + 1))).ofLp i / (wMinus (u k) (v k)).ofLp i) +
        β * bregmanRatioDiv
          ((wMinus (u (k - 1)) (v (k - 1))).ofLp i / (wMinus (u k) (v k)).ofLp i) := by
  rw [discreteQMinus_def, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, discreteDeltaMinus_def, discreteDeltaMinus_def, Nat.add_sub_cancel]
  rw [(re_complexQ_discreteDelta (hne k i) (hne (k + 1) i)).1,
    (re_complexQ_discreteDelta (hne (k - 1) i) (hne k i)).2]

private lemma discreteDelta_rec {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)} {γ β : ℝ}
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin d) :
    discreteDeltaPlus u v (k + 1) i =
        (β : ℂ) * discreteDeltaPlus u v k i -
          (γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i : ℂ) -
          discreteQPlus u v β k i ∧
      discreteDeltaMinus u v (k + 1) i =
        (β : ℂ) * discreteDeltaMinus u v k i +
          (γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i : ℂ) -
          discreteQMinus u v β k i := by
  have hp1 : Complex.exp (discreteDeltaPlus u v (k + 1) i) =
      1 - (γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i : ℂ) +
        (β : ℂ) * (1 - Complex.exp (-discreteDeltaPlus u v k i)) := by
    have hrec := congrArg (fun r : ℝ ↦ (r : ℂ)) (hTraj.wPlus_coord_rec hk i)
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] at hrec
    have hw_k : (wPlus (u k) (v k)).ofLp i ≠ 0 := (hne k i).1
    have hw_k1 : ((wPlus (u k) (v k)).ofLp i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_k
    have hdiv := congrArg (· / ((wPlus (u k) (v k)).ofLp i : ℂ)) hrec
    rw [discreteDeltaPlus_def, Nat.add_sub_cancel, Complex.exp_sub,
      cexp_discreteLogReparam (hne (k + 1) i).1, cexp_discreteLogReparam hw_k]
    rw [discreteDeltaPlus_def, neg_sub, Complex.exp_sub,
      cexp_discreteLogReparam (hne (k - 1) i).1, cexp_discreteLogReparam hw_k]
    convert hdiv using 1
    field_simp [hw_k1]
  have hm1 : Complex.exp (discreteDeltaMinus u v (k + 1) i) =
      1 + (γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i : ℂ) +
        (β : ℂ) * (1 - Complex.exp (-discreteDeltaMinus u v k i)) := by
    have hrec := congrArg (fun r : ℝ ↦ (r : ℂ)) (hTraj.wMinus_coord_rec hk i)
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] at hrec
    have hw_k : (wMinus (u k) (v k)).ofLp i ≠ 0 := (hne k i).2
    have hw_k1 : ((wMinus (u k) (v k)).ofLp i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_k
    have hdiv := congrArg (· / ((wMinus (u k) (v k)).ofLp i : ℂ)) hrec
    rw [discreteDeltaMinus_def, Nat.add_sub_cancel, Complex.exp_sub,
      cexp_discreteLogReparam (hne (k + 1) i).2, cexp_discreteLogReparam hw_k]
    rw [discreteDeltaMinus_def, neg_sub, Complex.exp_sub,
      cexp_discreteLogReparam (hne (k - 1) i).2, cexp_discreteLogReparam hw_k]
    convert hdiv using 1
    field_simp [hw_k1]
  refine ⟨?_, ?_⟩
  · rw [discreteQPlus_def, complexQ_def, complexQ_def, hp1]; ring
  · rw [discreteQMinus_def, complexQ_def, complexQ_def, hm1]; ring

private lemma delta_expand_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (δ c : ℕ → E) (β : ℝ) (h1 : δ 1 = 0)
    (hrec : ∀ k ≥ 1, δ (k + 1) = β • δ k - c k) (m : ℕ) :
    δ (m + 1) = -∑ k ∈ Finset.Icc 1 m, (β ^ (m - k)) • c k := by
  induction m with
  | zero => simp [h1]
  | succ m ih =>
    have hstep := hrec (m + 1) (by omega)
    rw [ih, smul_neg, Finset.smul_sum] at hstep
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_smul]
    have hcongr : ∑ k ∈ Finset.Icc 1 m, (β ^ (m + 1 - k)) • c k =
        ∑ k ∈ Finset.Icc 1 m, β • ((β ^ (m - k)) • c k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [smul_smul, show m + 1 - k = (m - k) + 1 by omega, pow_succ']
    rw [hcongr, hstep]; abel

theorem sum_Icc_geom_swap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → E) {β : ℝ} (hβ : β ≠ 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, (β ^ (m - k)) • a k =
      (1 / (1 - β)) • ∑ k ∈ Finset.Icc 1 N, (1 - β ^ (N + 1 - k)) • a k := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have hswap : ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, (β ^ (m - k)) • a k =
      ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc k N, (β ^ (m - k)) • a k := by
    let f : ℕ → ℕ → E := fun m k ↦ (β ^ (m - k)) • a k
    change ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, f m k =
      ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc k N, f m k
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁; cases p₂; cases heq; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      omega
    · intro p _; rfl
  rw [hswap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  have hrange : ∑ m ∈ Finset.Icc k N, β ^ (m - k) = ∑ j ∈ Finset.range (N + 1 - k), β ^ j := by
    refine Finset.sum_bij (fun m _ ↦ m - k) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨k + j, Finset.mem_Icc.mpr ⟨le_self_add, by omega⟩, by omega⟩
    · intro m _; rfl
  rw [hrange]
  have hgeom := geom_sum_mul_neg β (N + 1 - k)
  field_simp [h1β]
  linarith

/-- Squared auxiliary scale `α_{+, N}^2`:
`α_{+, N}^2 = w_{+, 0}^2 ⊙ exp (-2 ∑_{m=1}^{N-1} ∑_{k=1}^m β^{m-k} Re(Q_{+, k}))`. -/
noncomputable def discreteAlphaPlusSq {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (N : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (wPlus (u 0) (v 0)).ofLp i ^ 2 *
      Real.exp (-2 * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
        β ^ (m - k) * (discreteQPlus u v β k i).re)

/-- Squared auxiliary scale `α_{-, N}^2`:
`α_{-, N}^2 = w_{-, 0}^2 ⊙ exp (-2 ∑_{m=1}^{N-1} ∑_{k=1}^m β^{m-k} Re(Q_{-, k}))`. -/
noncomputable def discreteAlphaMinusSq {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (N : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (wMinus (u 0) (v 0)).ofLp i ^ 2 *
      Real.exp (-2 * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
        β ^ (m - k) * (discreteQMinus u v β k i).re)

theorem discreteAlphaPlusSq_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (N : ℕ) :
    discreteAlphaPlusSq u v β N =
      WithLp.toLp 2 fun i ↦
        (wPlus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
            β ^ (m - k) * (discreteQPlus u v β k i).re) := by rfl

theorem discreteAlphaMinusSq_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (N : ℕ) :
    discreteAlphaMinusSq u v β N =
      WithLp.toLp 2 fun i ↦
        (wMinus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
            β ^ (m - k) * (discreteQMinus u v β k i).re) := by rfl

@[simp, grind =]
theorem discreteAlphaPlusSq_ofLp {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (N : ℕ) (i : Fin d) :
    (discreteAlphaPlusSq u v β N).ofLp i =
      (wPlus (u 0) (v 0)).ofLp i ^ 2 *
        Real.exp (-2 * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (discreteQPlus u v β k i).re) := by rfl

@[simp, grind =]
theorem discreteAlphaMinusSq_ofLp {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (N : ℕ) (i : Fin d) :
    (discreteAlphaMinusSq u v β N).ofLp i =
      (wMinus (u 0) (v 0)).ofLp i ^ 2 *
        Real.exp (-2 * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (discreteQMinus u v β k i).re) := by rfl

/-- Time-varying tilt vector `φ_N = (1/2) arcsinh ((α_{+, N}^2 - α_{-, N}^2) / (2 Δ_N))`. -/
noncomputable def discretePhi {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (1 / 2 : ℝ) *
      Real.arsinh (((discreteAlphaPlusSq u v β N).ofLp i -
        (discreteAlphaMinusSq u v β N).ofLp i) / (2 * (balancedness (u N) (v N)).ofLp i))

theorem discretePhi_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) (N : ℕ) :
    discretePhi u v β N =
      WithLp.toLp 2 fun i ↦
        (1 / 2 : ℝ) *
          Real.arsinh (((discreteAlphaPlusSq u v β N).ofLp i -
            (discreteAlphaMinusSq u v β N).ofLp i) /
              (2 * (balancedness (u N) (v N)).ofLp i)) := by rfl

@[simp, grind =]
theorem discretePhi_ofLp {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) (N : ℕ)
    (i : Fin d) :
    (discretePhi u v β N).ofLp i =
      (1 / 2 : ℝ) *
        Real.arsinh (((discreteAlphaPlusSq u v β N).ofLp i -
          (discreteAlphaMinusSq u v β N).ofLp i) / (2 * (balancedness (u N) (v N)).ofLp i)) := by
  rfl

private lemma exp_two_mul_im_eq_one_of_im_diff {z : ℂ} {x₁ x₂ : ℝ}
    (hx : z.im = (discreteLogReparam x₂ - discreteLogReparam x₁).im ∨
      -z.im = (discreteLogReparam x₂ - discreteLogReparam x₁).im) :
    Complex.exp (2 * z) = (Real.exp (2 * z.re) : ℂ) := by
  have him : ∃ k : ℤ, (2 * z).im = k * (2 * Real.pi) := by
    have hd : (discreteLogReparam x₂ - discreteLogReparam x₁).im = 0 ∨
        (discreteLogReparam x₂ - discreteLogReparam x₁).im = Real.pi ∨
        (discreteLogReparam x₂ - discreteLogReparam x₁).im = -Real.pi := by
      rw [discreteLogReparam_def, discreteLogReparam_def]
      split_ifs <;> simp
    have hzim : z.im = 0 ∨ z.im = Real.pi ∨ z.im = -Real.pi := by
      rcases hx with h | h <;> rcases hd with h0 | h1 | h2
      · left; linarith
      · right; left; linarith
      · right; right; linarith
      · left; linarith
      · right; right; linarith
      · right; left; linarith
    rcases hzim with h0 | h1 | h2
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [h2]⟩
  rcases him with ⟨k, hk⟩
  calc Complex.exp (2 * z)
      = Complex.exp ((2 * z).re + (2 * z).im * Complex.I) := by rw [Complex.re_add_im]
    _ = Complex.exp ((2 * z).re) * Complex.exp ((2 * z).im * Complex.I) := Complex.exp_add _ _
    _ = (Real.exp (2 * z.re) : ℂ) * Complex.exp (k * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.ofReal_exp, hk]
        have hre : (2 * z).re = 2 * z.re := by simp
        rw [hre]
        congr 2; push_cast; ring
    _ = (Real.exp (2 * z.re) : ℂ) := by
        rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma w_sq_eq_alphaSq_mul_exp_aux {w : ℕ → ℝ} {c : ℕ → ℝ} {Q : ℕ → ℂ} {β : ℝ}
    (hw1 : w 1 = w 0) (hne : ∀ k, w k ≠ 0)
    (hrec : ∀ k ≥ 1,
      (discreteLogReparam (w (k + 1)) - discreteLogReparam (w k)) =
        (β : ℂ) * (discreteLogReparam (w k) - discreteLogReparam (w (k - 1))) -
          ((c k : ℂ) + Q k)) (N : ℕ) :
    w (N + 1) ^ 2 =
      (w 0 ^ 2 * Real.exp (-2 * ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (Q k).re)) *
        Real.exp (-2 * ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * c k) := by
  let δ : ℕ → ℂ := fun k ↦ discreteLogReparam (w k) - discreteLogReparam (w (k - 1))
  have hδ1 : δ 1 = 0 := by simp [δ, hw1]
  have hδ_rec : ∀ k ≥ 1, δ (k + 1) = β • δ k - ((c k : ℂ) + Q k) := fun k hk ↦ by
    simpa only [δ, Nat.add_sub_cancel, Complex.real_smul] using hrec k hk
  have hδ_exp := delta_expand_sum δ (fun k ↦ (c k : ℂ) + Q k) β hδ1 hδ_rec
  have hdiff : discreteLogReparam (w (N + 1)) - discreteLogReparam (w 0) =
      ∑ m ∈ Finset.Icc 1 N, δ (m + 1) := by
    induction N with
    | zero => simp [hw1]
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih]
      simp only [δ, Nat.add_sub_cancel]; ring
  let G : ℝ := ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * c k
  let ZQ : ℂ := ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, ((β ^ (m - k) : ℝ) : ℂ) * Q k
  have hsum_eq : ∑ m ∈ Finset.Icc 1 N, δ (m + 1) = -(G : ℂ) - ZQ := by
    calc ∑ m ∈ Finset.Icc 1 N, δ (m + 1)
        = -∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, (β ^ (m - k)) • ((c k : ℂ) + Q k) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ hδ_exp m
      _ = -(G : ℂ) - ZQ := by
          simp only [G, ZQ, Complex.real_smul, mul_add, Finset.sum_add_distrib, Complex.ofReal_sum,
            Complex.ofReal_mul]
          abel
  have him : -ZQ.im = (discreteLogReparam (w (N + 1)) - discreteLogReparam (w 0)).im := by
    have him_eq := congrArg Complex.im (hdiff.trans hsum_eq)
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_sub] at him_eq
    exact him_eq.symm
  have hre_ZQ : ZQ.re = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * (Q k).re := by
    simp only [ZQ, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have hexp_ZQ : Complex.exp (-2 * ZQ) = (Real.exp (-2 * ZQ.re) : ℂ) := by
    rw [show (-2 : ℂ) * ZQ = 2 * (-ZQ) by ring]
    have hneg : (-ZQ).im = (discreteLogReparam (w (N + 1)) - discreteLogReparam (w 0)).im := by
      simpa using him
    simpa using exp_two_mul_im_eq_one_of_im_diff (x₁ := w 0) (x₂ := w (N + 1)) (Or.inl hneg)
  have hcexp_sq : (w (N + 1) : ℂ) ^ 2 = (w 0 : ℂ) ^ 2 *
      Complex.exp (2 * (discreteLogReparam (w (N + 1)) - discreteLogReparam (w 0))) := by
    rw [← cexp_discreteLogReparam (hne (N + 1)), ← cexp_discreteLogReparam (hne 0),
      two_mul, Complex.exp_add, Complex.exp_sub]
    have h0 : Complex.exp (discreteLogReparam (w 0)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [h0]
  rw [hdiff, hsum_eq] at hcexp_sq
  have hreal_sq : ((w (N + 1) ^ 2 : ℝ) : ℂ) =
      (((w 0 ^ 2 * Real.exp (-2 * ZQ.re)) * Real.exp (-2 * G) : ℝ) : ℂ) := by
    calc ((w (N + 1) ^ 2 : ℝ) : ℂ)
        = (w (N + 1) : ℂ) ^ 2 := by push_cast; rfl
      _ = (w 0 : ℂ) ^ 2 * Complex.exp (2 * (-(G : ℂ) - ZQ)) := hcexp_sq
      _ = (w 0 : ℂ) ^ 2 * (Complex.exp (-2 * (G : ℂ)) * Complex.exp (-2 * ZQ)) := by
          rw [show (2 : ℂ) * (-(G : ℂ) - ZQ) = (-2 * (G : ℂ)) + (-2 * ZQ) by ring,
            Complex.exp_add]
      _ = (w 0 : ℂ) ^ 2 * ((Real.exp (-2 * G) : ℂ) * (Real.exp (-2 * ZQ.re) : ℂ)) := by
          rw [hexp_ZQ, show (-2 : ℂ) * (G : ℂ) = ((-2 * G : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp]
      _ = (((w 0 ^ 2 * Real.exp (-2 * ZQ.re)) * Real.exp (-2 * G) : ℝ) : ℂ) := by
          push_cast; ring
  exact (Complex.ofReal_inj.mp hreal_sq).trans (by rw [hre_ZQ])

theorem wPlus_sq_eq_discreteAlphaPlusSq_mul_exp {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    (N : ℕ) (i : Fin d) :
    (wPlus (u N) (v N)).ofLp i ^ 2 =
      (discreteAlphaPlusSq u v β N).ofLp i *
        Real.exp (-2 * γ * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i) := by
  rcases N with _ | N
  · simp [discreteAlphaPlusSq_ofLp]
  · have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [discreteAlphaPlusSq_ofLp, hIco]
    have haux := w_sq_eq_alphaSq_mul_exp_aux
      (w := fun k ↦ (wPlus (u k) (v k)).ofLp i)
      (c := fun k ↦ γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i)
      (Q := fun k ↦ discreteQPlus u v β k i)
      (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hTraj.wPlus_one)
      (fun k ↦ (hne k i).1)
      (fun k hk ↦ by
        have hr := (discreteDelta_rec hTraj hne hk i).1
        simp only [discreteDeltaPlus_def, Nat.add_sub_cancel] at hr ⊢
        rw [hr]; push_cast; ring)
      N
    refine haux.trans ?_
    congr 2
    have hpull : ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i) =
        γ * ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull, mul_assoc]

theorem wMinus_sq_eq_discreteAlphaMinusSq_mul_exp {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    (N : ℕ) (i : Fin d) :
    (wMinus (u N) (v N)).ofLp i ^ 2 =
      (discreteAlphaMinusSq u v β N).ofLp i *
        Real.exp (2 * γ * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i) := by
  rcases N with _ | N
  · simp [discreteAlphaMinusSq_ofLp]
  · have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [discreteAlphaMinusSq_ofLp, hIco]
    have haux := w_sq_eq_alphaSq_mul_exp_aux
      (w := fun k ↦ (wMinus (u k) (v k)).ofLp i)
      (c := fun k ↦ -(γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i))
      (Q := fun k ↦ discreteQMinus u v β k i)
      (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hTraj.wMinus_one)
      (fun k ↦ (hne k i).2)
      (fun k hk ↦ by
        have hr := (discreteDelta_rec hTraj hne hk i).2
        simp only [discreteDeltaMinus_def, Nat.add_sub_cancel] at hr ⊢
        rw [hr]; push_cast; ring)
      N
    refine haux.trans ?_
    congr 2
    have hpull : ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * -(γ * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i) =
        -(γ * ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull]; ring

theorem balancedness_ofLp_eq_sqrt_discreteAlphaSq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    (N : ℕ) (i : Fin d) :
    (balancedness (u N) (v N)).ofLp i =
      √((discreteAlphaPlusSq u v β N).ofLp i) * √((discreteAlphaMinusSq u v β N).ofLp i) := by
  have hPnn : 0 ≤ (discreteAlphaPlusSq u v β N).ofLp i :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hMnn : 0 ≤ (discreteAlphaMinusSq u v β N).ofLp i :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsq :
      (balancedness (u N) (v N)).ofLp i ^ 2 =
        (√((discreteAlphaPlusSq u v β N).ofLp i) *
          √((discreteAlphaMinusSq u v β N).ofLp i)) ^ 2 := by
    rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, sq_abs, mul_pow,
      wPlus_sq_eq_discreteAlphaPlusSq_mul_exp hTraj hne N i,
      wMinus_sq_eq_discreteAlphaMinusSq_mul_exp hTraj hne N i,
      mul_pow, Real.sq_sqrt hPnn, Real.sq_sqrt hMnn]
    let S := γ * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
      β ^ (m - k) * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i
    have hexp : Real.exp (-2 * S) * Real.exp (2 * S) = 1 := by
      rw [← Real.exp_add, show -2 * S + 2 * S = 0 by ring, Real.exp_zero]
    rw [mul_assoc (-2 : ℝ) γ _, mul_assoc (2 : ℝ) γ _]
    change ((discreteAlphaPlusSq u v β N).ofLp i * Real.exp (-2 * S)) *
        ((discreteAlphaMinusSq u v β N).ofLp i * Real.exp (2 * S)) = _
    calc ((discreteAlphaPlusSq u v β N).ofLp i * Real.exp (-2 * S)) *
          ((discreteAlphaMinusSq u v β N).ofLp i * Real.exp (2 * S))
        = ((discreteAlphaPlusSq u v β N).ofLp i * (discreteAlphaMinusSq u v β N).ofLp i) *
            (Real.exp (-2 * S) * Real.exp (2 * S)) := by ring
      _ = _ := by rw [hexp, mul_one]
  exact (sq_eq_sq₀ (balancedness_nonneg _ _ _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).mp hsq

/-- **Appendix D.1 Eq.**: for all `N : ℕ`,
`∇Φ_N(θ_N) = -γ ∑_{m=1}^{N-1} ∑_{k=1}^m β^{m-k} ∇L_{B_k}(θ_k)`. -/
theorem gradMirrorPotential_discretePhi {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0) (N : ℕ) :
    gradMirrorPotential (balancedness (u N) (v N)) (discretePhi u v β N) (predictor (u N) (v N)) =
      -(γ • ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
        (β ^ (m - k)) • gradBatchLoss X y (B k) (predictor (u k) (v k))) := by
  ext i
  rw [gradMirrorPotential_ofLp, discretePhi_ofLp,
    balancedness_ofLp_eq_sqrt_discreteAlphaSq hTraj hne N i]
  have hPpos : 0 < (discreteAlphaPlusSq u v β N).ofLp i :=
    mul_pos (sq_pos_iff.mpr (hne 0 i).1) (Real.exp_pos _)
  have hMpos : 0 < (discreteAlphaMinusSq u v β N).ofLp i :=
    mul_pos (sq_pos_iff.mpr (hne 0 i).2) (Real.exp_pos _)
  let aPlus : ℝ := √((discreteAlphaPlusSq u v β N).ofLp i)
  let aMinus : ℝ := √((discreteAlphaMinusSq u v β N).ofLp i)
  have haPlus : aPlus ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
  have haMinus : aMinus ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
  have haPsq : aPlus ^ 2 = (discreteAlphaPlusSq u v β N).ofLp i := Real.sq_sqrt hPpos.le
  have haMsq : aMinus ^ 2 = (discreteAlphaMinusSq u v β N).ofLp i := Real.sq_sqrt hMpos.le
  have hΔ_eq : aPlus * aMinus = |aPlus * aMinus| :=
    (abs_of_pos (mul_pos (Real.sqrt_pos.mpr hPpos) (Real.sqrt_pos.mpr hMpos))).symm
  let ξ : ℝ := -(γ * ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m,
    β ^ (m - k) * (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i)
  have hθ_eq : (predictor (u N) (v N)).ofLp i =
      (1 / 4 : ℝ) * (aPlus ^ 2 * Real.exp (2 * ξ) - aMinus ^ 2 * Real.exp (-2 * ξ)) := by
    rw [predictor_ofLp_eq_wPlus_sq_sub_wMinus_sq,
      wPlus_sq_eq_discreteAlphaPlusSq_mul_exp hTraj hne N i,
      wMinus_sq_eq_discreteAlphaMinusSq_mul_exp hTraj hne N i, haPsq, haMsq]
    dsimp [ξ]; ring_nf
  have hcoord := Optimization.gradHyperbolicEntropyCoord_sub_phi_eq_xi haPlus haMinus ξ
  rw [← hθ_eq, ← hΔ_eq, haPsq, haMsq] at hcoord
  have hgoal :
      Optimization.gradHyperbolicEntropyCoord (aPlus * aMinus) ((predictor (u N) (v N)).ofLp i) -
          (1 / 2 : ℝ) *
            Real.arsinh (((discreteAlphaPlusSq u v β N).ofLp i -
              (discreteAlphaMinusSq u v β N).ofLp i) / (2 * (aPlus * aMinus))) = ξ := hcoord
  rw [hgoal]
  simp only [ξ, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  have hproj (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d)) :
      (∑ m ∈ s, f m).ofLp i = ∑ m ∈ s, (f m).ofLp i := by
    change EuclideanSpace.proj i (∑ m ∈ s, f m) = ∑ m ∈ s, EuclideanSpace.proj i (f m)
    exact map_sum (EuclideanSpace.proj i) f s
  simp only [hproj, PiLp.smul_apply, smul_eq_mul]

/-- **Appendix D.1 Eq.**: the time-varying mirror map iterates follow
momentum mirror descent `∇Φ_{N+1}(θ_{N+1}) = ∇Φ_N(θ_N) - γ ∇L_{B_N}(θ_N) +
β (∇Φ_N(θ_N) - ∇Φ_{N-1}(θ_{N-1}))` for all `N ≥ 1`. -/
theorem mgd_mirror_descent_rec {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    gradMirrorPotential (balancedness (u (N + 1)) (v (N + 1))) (discretePhi u v β (N + 1))
        (predictor (u (N + 1)) (v (N + 1))) =
      gradMirrorPotential (balancedness (u N) (v N)) (discretePhi u v β N) (predictor (u N) (v N)) -
        γ • gradBatchLoss X y (B N) (predictor (u N) (v N)) +
        β • (gradMirrorPotential (balancedness (u N) (v N)) (discretePhi u v β N)
            (predictor (u N) (v N)) -
          gradMirrorPotential (balancedness (u (N - 1)) (v (N - 1))) (discretePhi u v β (N - 1))
            (predictor (u (N - 1)) (v (N - 1)))) := by
  rw [gradMirrorPotential_discretePhi hTraj hne (N + 1),
    gradMirrorPotential_discretePhi hTraj hne N,
    gradMirrorPotential_discretePhi hTraj hne (N - 1)]
  let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ gradBatchLoss X y (B k) (predictor (u k) (v k))
  let s : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ ∑ k ∈ Finset.Icc 1 m, (β ^ (m - k)) • g k
  have hs_step (m : ℕ) : s (m + 1) = β • s m + g (m + 1) := by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp [s]
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
    have hcongr : ∑ k ∈ Finset.Icc 1 m, (β ^ (m + 1 - k)) • g k =
        ∑ k ∈ Finset.Icc 1 m, β • ((β ^ (m - k)) • g k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [smul_smul, show m + 1 - k = (m - k) + 1 by omega, pow_succ']
    rw [hcongr, add_comm]
  have hIco_succ (M : ℕ) (hM : 1 ≤ M) :
      Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rcases Nat.exists_eq_add_of_le' hN with ⟨m, rfl⟩
  have h1 : ∑ j ∈ Finset.Ico 1 (m + 1 + 1), s j =
      (∑ j ∈ Finset.Ico 1 (m + 1), s j) + s (m + 1) := by
    rw [hIco_succ (m + 1) (by omega), Finset.sum_insert (by simp), add_comm]
  have h2 : ∑ j ∈ Finset.Ico 1 (m + 1), s j = (∑ j ∈ Finset.Ico 1 m, s j) + s m := by
    rcases m with _ | m'
    · simp [s]
    · rw [hIco_succ (m' + 1) (by omega), Finset.sum_insert (by simp), add_comm]
  change -(γ • ∑ j ∈ Finset.Ico 1 (m + 1 + 1), s j) =
    -(γ • ∑ j ∈ Finset.Ico 1 (m + 1), s j) - γ • g (m + 1) +
      β • (-(γ • ∑ j ∈ Finset.Ico 1 (m + 1), s j) - -(γ • ∑ j ∈ Finset.Ico 1 (m + 1 - 1), s j))
  rw [Nat.add_sub_cancel, h1, h2, hs_step m]
  module

end ComplexReparamAndMirror

end Papers.arxiv_2403_05293
