module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Bauer, Sheldon West, Eduardo Alonso,
   Mark Broom, "Mutation-Bias Learning in Games", arXiv:2405.18190 (v1),
   https://arxiv.org/abs/2405.18190. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ReplicatorMutator.GlobalStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2405_18190.Convergence
public import Papers.arxiv_2405_18190.Defs
public import Papers.arxiv_2405_18190.Games

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Action Rock-Paper-Scissors Games and Three-Player Matching Pennies Instability

This module formalizes the higher-action Rock-Paper-Scissors games (`RPS-5` and `RPS-9`) and the
replicator–mutator Jacobian instability of Three-Player Matching Pennies (`3MP`) from Bauer, West,
Alonso, and Broom, *Mutation-Bias Learning in Games* (`arXiv:2405.18190v1`), under standard Lean
axioms:

- **Five-action and nine-action Rock-Paper-Scissors (`RPS-5`, `RPS-9`)**: zero-sum and nonnegative
  shifted payoff profiles, interior mixed Nash equilibria (`rps5Nash`, `rps9Nash`), Nash uniqueness,
  globally attracting mutation limits, and almost-sure finite-time hitting and infinitely-often
  visitation for MBL-DPU (`mbl_dpu_rps5Shifted_visits_nash_infinitely_often`,
  `mbl_dpu_rps9Shifted_visits_nash_infinitely_often`).
- **Three-Player Matching Pennies (`3MP`) Jacobian instability**: nonnegative shifted game, RMD
  equilibrium at the uniform center for all mutation rates, exact Fréchet derivative
  `threeMPJacobian`, and the unstable two-dimensional simplex-tangent eigenplane for $M < 1/2$.

## Main declarations

- `rps5Payoff`, `rps5ShiftedPayoff`, `rps5Nash`, `isMixedNashEquilibrium_rps5Payoff_iff`,
  `isAttractingMutationLimit_rps5Payoff`, `isAttractingMutationLimit_rps5ShiftedPayoff`,
  `mbl_dpu_rps5Shifted_visits_nash_infinitely_often`.
- `rps9Payoff`, `rps9ShiftedPayoff`, `rps9Nash`, `isMixedNashEquilibrium_rps9Payoff_iff`,
  `isAttractingMutationLimit_rps9Payoff`, `isAttractingMutationLimit_rps9ShiftedPayoff`,
  `mbl_dpu_rps9Shifted_visits_nash_infinitely_often`.
- `threeMPShiftedPayoff`, `isRMDEquilibrium_uniform_threeMPPayoff`, `threeMPJacobian`,
  `hasFDerivAt_rmdField_threeMPPayoff_uniform`, `threeMPTangentRe`, `threeMPTangentIm`,
  `threeMP_jacobian_eigenplane_pos_real_part`.

## Source correspondence

Anchored to `article_arxiv.tex` (`arXiv:2405.18190v1`):

- Section 4 (L1026–1028) and Appendix B `\label{app:exp_spec_RPS}`, `RPS-5` (L2963–3018) and
  `RPS-9` (L3021–3072).
- Section 5 Discussion (L1438) and Appendix B `\label{app:exp_spec_3MP}` (L3936–3997).

## Formalization Notes

None.
-/

public section

open GameTheory MeasureTheory

namespace Papers.arxiv_2405_18190

/-! ### Reusable helpers for two-player zero-sum interior Nash equilibria -/

section ZeroSumInteriorHelpers

private def fin2FunEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun a := (a 0, a 1)
  invFun t i := if i = 0 then t.1 else t.2
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma fin2_eta {α : Type*} (a : Fin 2 → α) :
    a = fun k ↦ if k = 0 then a 0 else a 1 := by
  ext k; fin_cases k <;> rfl

private lemma mixedPayoff_fin2_eq_sum {m : ℕ} (u : Fin 2 → (Fin 2 → Fin m) → ℝ) (i : Fin 2)
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin m)) :
    mixedPayoff u i σ =
      ∑ a₀ : Fin m, ∑ a₁ : Fin m,
        (σ 0).weights a₀ * (σ 1).weights a₁ * u i (fun k ↦ if k = 0 then a₀ else a₁) := by
  rw [mixedPayoff_apply, Fintype.sum_equiv fin2FunEquiv _
    (fun p : Fin m × Fin m ↦ ((σ 0).weights p.1 * (σ 1).weights p.2) * u i (fin2FunEquiv.symm p))
    fun a ↦ by rw [fin2FunEquiv.symm_apply_apply]; simp [fin2FunEquiv, Fin.prod_univ_two]]
  rw [Fintype.sum_prod_type]; rfl

private lemma mixedPayoff_fin2_update_zero {m : ℕ} (u : Fin 2 → (Fin 2 → Fin m) → ℝ)
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin m)) (b : Fin m) :
    mixedPayoff u 0 (Function.update σ 0 (.single b)) =
      ∑ a₁ : Fin m, (σ 1).weights a₁ * u 0 (fun k ↦ if k = 0 then b else a₁) := by
  rw [mixedPayoff_fin2_eq_sum, Finset.sum_eq_single b]
  · simp
  · intro a₀ _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ b)).elim

private lemma mixedPayoff_fin2_update_one {m : ℕ} (u : Fin 2 → (Fin 2 → Fin m) → ℝ)
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin m)) (b : Fin m) :
    mixedPayoff u 1 (Function.update σ 1 (.single b)) =
      ∑ a₀ : Fin m, (σ 0).weights a₀ * u 1 (fun k ↦ if k = 0 then a₀ else b) := by
  rw [mixedPayoff_fin2_eq_sum]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro a₁ _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ b)).elim

private lemma isMixedNashEquilibrium_of_pure_const {m : ℕ} {u : Fin 2 → (Fin 2 → Fin m) → ℝ}
    {σstar : Fin 2 → Convexity.StdSimplex ℝ (Fin m)} {v : ℝ}
    (hstar0 : ∀ b : Fin m, mixedPayoff u 0 (Function.update σstar 0 (.single b)) = v)
    (hstar1 : ∀ b : Fin m, mixedPayoff u 1 (Function.update σstar 1 (.single b)) = -v) :
    IsMixedNashEquilibrium u σstar := by
  rw [isMixedNashEquilibrium_iff_pure]
  intro i b; fin_cases i
  · change mixedPayoff u 0 (Function.update σstar 0 (.single b)) ≤ mixedPayoff u 0 σstar
    have hval : mixedPayoff u 0 σstar = v := by
      conv_lhs => rw [← Function.update_eq_self 0 σstar]
      rw [mixedPayoff_update_eq_sum]
      simp_rw [hstar0, ← Finset.sum_mul, (σstar 0).total_of_fintype, one_mul]
    rw [hstar0 b, hval]
  · change mixedPayoff u 1 (Function.update σstar 1 (.single b)) ≤ mixedPayoff u 1 σstar
    have hval : mixedPayoff u 1 σstar = -v := by
      conv_lhs => rw [← Function.update_eq_self 1 σstar]
      rw [mixedPayoff_update_eq_sum]
      simp_rw [hstar1, ← Finset.sum_mul, (σstar 1).total_of_fintype, one_mul]
    rw [hstar1 b, hval]

private lemma pure_eq_of_isMixedNashEquilibrium_zeroSum {m : ℕ}
    {u : Fin 2 → (Fin 2 → Fin m) → ℝ} (hu1 : ∀ a, u 1 a = -u 0 a)
    {σstar : Fin 2 → Convexity.StdSimplex ℝ (Fin m)}
    (hint : ofStdSimplex σstar ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin m)) {v : ℝ}
    (hstar0 : ∀ b : Fin m, mixedPayoff u 0 (Function.update σstar 0 (.single b)) = v)
    (hstar1 : ∀ b : Fin m, mixedPayoff u 1 (Function.update σstar 1 (.single b)) = -v)
    {σ : Fin 2 → Convexity.StdSimplex ℝ (Fin m)} (hσ : IsMixedNashEquilibrium u σ) :
    (∀ b : Fin m, mixedPayoff u 0 (Function.update σ 0 (.single b)) = v) ∧
      (∀ b : Fin m, mixedPayoff u 1 (Function.update σ 1 (.single b)) = -v) := by
  have hzs : mixedPayoff u 0 σ + mixedPayoff u 1 σ = 0 := by
    simp only [mixedPayoff_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [← mul_add, hu1 a, add_neg_cancel, mul_zero]
  have hdev0 : mixedPayoff u 0 (Function.update σ 0 (σstar 0)) = v := by
    rw [mixedPayoff_fin2_eq_sum, Finset.sum_comm]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hrow (a₁ : Fin m) :
        ∑ a₀ : Fin m, (σstar 0).weights a₀ * (σ 1).weights a₁ *
            u 0 (fun k ↦ if k = 0 then a₀ else a₁) = (σ 1).weights a₁ * v := by
      have h1 := neg_eq_iff_eq_neg.mpr (hstar1 a₁)
      rw [← h1, mixedPayoff_fin2_update_one, mul_neg, ← neg_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a₀ _ ↦ by rw [hu1]; ring
    simp_rw [hrow, ← Finset.sum_mul, (σ 1).total_of_fintype, one_mul]
  have hdev1 : mixedPayoff u 1 (Function.update σ 1 (σstar 1)) = -v := by
    rw [mixedPayoff_fin2_eq_sum]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hrow (a₀ : Fin m) :
        ∑ a₁ : Fin m, (σ 0).weights a₀ * (σstar 1).weights a₁ *
            u 1 (fun k ↦ if k = 0 then a₀ else a₁) = (σ 0).weights a₀ * (-v) := by
      rw [← hstar0 a₀, mixedPayoff_fin2_update_zero, mul_neg, ← neg_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a₁ _ ↦ by rw [hu1]; ring
    simp_rw [hrow, ← Finset.sum_mul, (σ 0).total_of_fintype, one_mul]
  have hm0_ge := hdev0 ▸ isMixedNashEquilibrium_iff.mp hσ 0 (σstar 0)
  have hm1_ge := hdev1 ▸ isMixedNashEquilibrium_iff.mp hσ 1 (σstar 1)
  have hm0 : mixedPayoff u 0 σ = v := by linarith
  have hm1 : mixedPayoff u 1 σ = -v := by linarith
  have hp0 (b : Fin m) : mixedPayoff u 0 (Function.update σ 0 (.single b)) ≤ v :=
    hm0 ▸ isMixedNashEquilibrium_iff_pure.mp hσ 0 b
  have hp1 (b : Fin m) : mixedPayoff u 1 (Function.update σ 1 (.single b)) ≤ -v :=
    hm1 ▸ isMixedNashEquilibrium_iff_pure.mp hσ 1 b
  rw [mixedPayoff_update_eq_sum] at hdev0 hdev1
  have hsum0 : ∑ b : Fin m, (σstar 0).weights b *
      (v - mixedPayoff u 0 (Function.update σ 0 (.single b))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (σstar 0).total_of_fintype,
      one_mul, hdev0, sub_self]
  have hsum1 : ∑ b : Fin m, (σstar 1).weights b *
      (-v - mixedPayoff u 1 (Function.update σ 1 (.single b))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (σstar 1).total_of_fintype,
      one_mul, hdev1, sub_self]
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      mul_nonneg ((σstar 0).weights_nonneg c) (sub_nonneg.mpr (hp0 c))).mp hsum0 b
      (Finset.mem_univ b)
    have hwpos : 0 < (σstar 0).weights b := by
      simpa only [ofStdSimplex_apply] using JointSimplexInterior.pos hint 0 b
    linarith [mul_eq_zero.mp hz |>.resolve_left hwpos.ne']
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      mul_nonneg ((σstar 1).weights_nonneg c) (sub_nonneg.mpr (hp1 c))).mp hsum1 b
      (Finset.mem_univ b)
    have hwpos : 0 < (σstar 1).weights b := by
      simpa only [ofStdSimplex_apply] using JointSimplexInterior.pos hint 1 b
    linarith [mul_eq_zero.mp hz |>.resolve_left hwpos.ne']

private lemma sum_fin5 (f : Fin 5 → ℝ) :
    ∑ k : Fin 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [this]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [this]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

end ZeroSumInteriorHelpers

/-! ### 1. Five-action Rock-Paper-Scissors `RPS-5` (`app:exp_spec_RPS`) -/

section RPS5

/-- Zero-sum five-action Rock-Paper-Scissors payoff profile (`RPS-5`):
$R_2 = -R_1$ with $5 \times 5$ payoff matrix $R_1$. -/
def rps5Payoff (i : Fin 2) (a : Fin 2 → Fin 5) : ℝ :=
  let r1 : ℝ :=
    ![![0, 4, -2, 2, -2], ![-4, 0, 2, -1, 1], ![2, -4, 0, 4, -1],
      ![-4, 1, -4, 0, 2], ![2, -1, 1, -2, 0]] (a 0) (a 1)
  if i = 0 then r1 else -r1

/-- Unapplied definitional equality for `rps5Payoff`. -/
theorem rps5Payoff_def :
    rps5Payoff = fun (i : Fin 2) (a : Fin 2 → Fin 5) ↦
      let r1 : ℝ :=
        ![![0, 4, -2, 2, -2], ![-4, 0, 2, -1, 1], ![2, -4, 0, 4, -1],
          ![-4, 1, -4, 0, 2], ![2, -1, 1, -2, 0]] (a 0) (a 1)
      if i = 0 then r1 else -r1 := by rfl

/-- Player `0`'s payoff evaluation in `rps5Payoff`. -/
@[simp, grind =]
theorem rps5Payoff_zero (a : Fin 2 → Fin 5) :
    rps5Payoff 0 a =
      ![![0, 4, -2, 2, -2], ![-4, 0, 2, -1, 1], ![2, -4, 0, 4, -1],
        ![-4, 1, -4, 0, 2], ![2, -1, 1, -2, 0]] (a 0) (a 1) := by rfl

/-- Player `1`'s payoff evaluation in `rps5Payoff`. -/
@[simp, grind =]
theorem rps5Payoff_one (a : Fin 2 → Fin 5) : rps5Payoff 1 a = -rps5Payoff 0 a := by rfl

/-- Nonnegative shifted version of `rps5Payoff` obtained by adding `4` to every payoff. -/
def rps5ShiftedPayoff (i : Fin 2) (a : Fin 2 → Fin 5) : ℝ := rps5Payoff i a + 4

/-- Unapplied definitional equality for `rps5ShiftedPayoff`. -/
theorem rps5ShiftedPayoff_def : rps5ShiftedPayoff = fun i a ↦ rps5Payoff i a + 4 := by rfl

/-- Pointwise evaluation formula for `rps5ShiftedPayoff`. -/
@[simp, grind =]
theorem rps5ShiftedPayoff_apply (i : Fin 2) (a : Fin 2 → Fin 5) :
    rps5ShiftedPayoff i a = rps5Payoff i a + 4 := by rfl

/-- All payoffs in `rps5ShiftedPayoff` are nonnegative. -/
theorem rps5ShiftedPayoff_nonneg : ∀ i a, 0 ≤ rps5ShiftedPayoff i a := by
  intro i a; rw [fin2_eta a]; generalize a 0 = b₀, a 1 = b₁
  fin_cases i <;> fin_cases b₀ <;> fin_cases b₁ <;>
    norm_num [rps5ShiftedPayoff_apply, rps5Payoff_one, rps5Payoff_zero]

/-- `rps5Payoff` is a two-player zero-sum and hence shifted zero-sum game. -/
theorem isTwoPlayerShiftedZeroSum_rps5Payoff : IsTwoPlayerShiftedZeroSum rps5Payoff :=
  isTwoPlayerShiftedZeroSum_of_add_eq_zero fun a ↦ by simp [rps5Payoff_one]

/-- `rps5ShiftedPayoff` is a two-player shifted zero-sum game. -/
theorem isTwoPlayerShiftedZeroSum_rps5ShiftedPayoff :
    IsTwoPlayerShiftedZeroSum rps5ShiftedPayoff :=
  ⟨fun _ ↦ 8, fun _ ↦ 0, fun a ↦ by simp [rps5ShiftedPayoff_apply, rps5Payoff_one]; ring⟩

/-- Unique interior mixed Nash equilibrium of `rps5Payoff`:
$x^*_1 = (11/61, 510/2989, 8/61, 50/427, 1198/2989)^T$ and
$x^*_2 = (1/7, 68/427, 6/49, 502/2989, 174/427)^T$. -/
noncomputable def rps5Nash (i : Fin 2) : Convexity.StdSimplex ℝ (Fin 5) where
  weights := Finsupp.equivFunOnFinite.symm fun b : Fin 5 ↦
    if i = 0 then (![11 / 61, 510 / 2989, 8 / 61, 50 / 427, 1198 / 2989] : Fin 5 → ℝ) b
    else (![1 / 7, 68 / 427, 6 / 49, 502 / 2989, 174 / 427] : Fin 5 → ℝ) b
  nonneg b := by fin_cases i <;> fin_cases b <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, sum_fin5]
    fin_cases i <;> norm_num

/-- Weight evaluation formula for `rps5Nash`. -/
@[simp]
theorem rps5Nash_weights (i : Fin 2) (b : Fin 5) :
    (rps5Nash i).weights b =
      if i = 0 then (![11 / 61, 510 / 2989, 8 / 61, 50 / 427, 1198 / 2989] : Fin 5 → ℝ) b
      else (![1 / 7, 68 / 427, 6 / 49, 502 / 2989, 174 / 427] : Fin 5 → ℝ) b := by rfl

/-- `ofStdSimplex rps5Nash` lies in the relative interior `JointSimplexInterior`. -/
theorem ofStdSimplex_rps5Nash_mem_interior :
    ofStdSimplex rps5Nash ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 5) :=
  ⟨ofStdSimplex_mem_jointSimplex rps5Nash, fun i h ↦ by
    fin_cases i <;> fin_cases h <;> simp [ofStdSimplex_apply]⟩

private lemma mixedPayoff_rps5Nash_zero_single (b : Fin 5) :
    mixedPayoff rps5Payoff 0 (Function.update rps5Nash 0 (.single b)) = -260 / 2989 := by
  rw [mixedPayoff_fin2_update_zero, sum_fin5]
  fin_cases b <;> simp [rps5Payoff_zero, rps5Nash_weights] <;> norm_num

private lemma mixedPayoff_rps5Nash_one_single (b : Fin 5) :
    mixedPayoff rps5Payoff 1 (Function.update rps5Nash 1 (.single b)) = -(-260 / 2989) := by
  rw [mixedPayoff_fin2_update_one, sum_fin5]
  fin_cases b <;> simp [rps5Payoff_one, rps5Payoff_zero, rps5Nash_weights] <;> norm_num

/-- `rps5Nash` is the unique mixed Nash equilibrium of `rps5Payoff`. -/
theorem isMixedNashEquilibrium_rps5Payoff_iff (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 5)) :
    IsMixedNashEquilibrium rps5Payoff σ ↔ σ = rps5Nash := by
  constructor
  · intro hσ
    obtain ⟨hu0, hu1⟩ := pure_eq_of_isMixedNashEquilibrium_zeroSum rps5Payoff_one
      ofStdSimplex_rps5Nash_mem_interior mixedPayoff_rps5Nash_zero_single
      mixedPayoff_rps5Nash_one_single hσ
    have hptot : (σ 0).weights 0 + (σ 0).weights 1 + (σ 0).weights 2 + (σ 0).weights 3 +
        (σ 0).weights 4 = 1 := by simpa only [sum_fin5] using (σ 0).total_of_fintype
    have hqtot : (σ 1).weights 0 + (σ 1).weights 1 + (σ 1).weights 2 + (σ 1).weights 3 +
        (σ 1).weights 4 = 1 := by simpa only [sum_fin5] using (σ 1).total_of_fintype
    have h00 := hu0 0; have h01 := hu0 1; have h02 := hu0 2; have h03 := hu0 3
    have h10 := hu1 0; have h11 := hu1 1; have h12 := hu1 2; have h13 := hu1 3
    simp only [mixedPayoff_fin2_update_zero, sum_fin5, rps5Payoff_zero, ↓reduceIte,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h00 h01 h02 h03
    simp only [mixedPayoff_fin2_update_one, sum_fin5, rps5Payoff_one, rps5Payoff_zero,
      ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h10 h11 h12 h13
    ext i b; fin_cases i <;> fin_cases b <;> simp [rps5Nash_weights] <;> linarith
  · rintro rfl
    exact isMixedNashEquilibrium_of_pure_const mixedPayoff_rps5Nash_zero_single
      mixedPayoff_rps5Nash_one_single

/-- `rps5Nash` is the unique mixed Nash equilibrium of `rps5ShiftedPayoff`. -/
theorem isMixedNashEquilibrium_rps5ShiftedPayoff_iff
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 5)) :
    IsMixedNashEquilibrium rps5ShiftedPayoff σ ↔ σ = rps5Nash := by
  rw [rps5ShiftedPayoff_def, isMixedNashEquilibrium_add_const_iff,
    isMixedNashEquilibrium_rps5Payoff_iff]

/-- `ofStdSimplex rps5Nash` is a globally attracting mutation limit of `rps5Payoff`. -/
theorem isAttractingMutationLimit_rps5Payoff :
    IsAttractingMutationLimit rps5Payoff (ofStdSimplex rps5Nash) :=
  isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum
    isTwoPlayerShiftedZeroSum_rps5Payoff ofStdSimplex_rps5Nash_mem_interior
    fun τ hτ ↦ (isMixedNashEquilibrium_rps5Payoff_iff τ).mp hτ

/-- `ofStdSimplex rps5Nash` is a globally attracting mutation limit of `rps5ShiftedPayoff`. -/
theorem isAttractingMutationLimit_rps5ShiftedPayoff :
    IsAttractingMutationLimit rps5ShiftedPayoff (ofStdSimplex rps5Nash) := by
  rw [rps5ShiftedPayoff_def, isAttractingMutationLimit_add_const_iff]
  exact isAttractingMutationLimit_rps5Payoff

/-- Concrete end-to-end MBL-DPU convergence for shifted five-action Rock-Paper-Scissors
(`rps5ShiftedPayoff`) around `ofStdSimplex rps5Nash`. -/
theorem mbl_dpu_rps5Shifted_visits_nash_infinitely_often
    {U : Set (Fin 2 → Fin 5 → ℝ)} (hU_open : IsOpen U) (hxU : ofStdSimplex rps5Nash ∈ U)
    {c : Fin 2 → Fin 5 → ℝ} (hc : c ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 5)) :
    ∃ M > 0, ∃ θ > 0,
      (∀ x ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 5),
        ∀ᵐ y ∂(mblDPUKernel rps5ShiftedPayoff (fun _ ↦ M) c θ x),
          y ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 5)) ∧
      ∀ x₀ ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 5),
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel rps5ShiftedPayoff (fun _ ↦ M) c θ) {ω | ∃ S : ℕ, ω S ∈ U} = 1 ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel rps5ShiftedPayoff (fun _ ↦ M) c θ)
          {ω | ∀ m : ℕ, ∃ S ≥ m, ω S ∈ U} = 1 :=
  prop_mbl_attracting_open rps5ShiftedPayoff_nonneg isAttractingMutationLimit_rps5ShiftedPayoff
    hU_open hxU hc

end RPS5

/-! ### 2. Nine-action Rock-Paper-Scissors `RPS-9` (`app:exp_spec_RPS`) -/

section RPS9

/-- Zero-sum nine-action Rock-Paper-Scissors payoff profile (`RPS-9`):
$R_2 = -R_1$ with $9 \times 9$ payoff matrix $R_1$. -/
def rps9Payoff (i : Fin 2) (a : Fin 2 → Fin 9) : ℝ :=
  let r1 : ℝ :=
    ![![0, 2, 1, 3, 1, -1, -1, -2, -1], ![-1, 0, 1, 3, 1, 1, -1, -2, -1],
      ![-1, -2, 0, 3, 1, 1, 1, -2, -1], ![-2, -4, -2, 0, 2, 2, 2, 4, -2],
      ![-1, -2, -1, -3, 0, 1, 1, 2, 1], ![1, -2, -1, -3, -1, 0, 1, 2, 1],
      ![2, 4, -2, -6, -2, -2, 0, 4, 2], ![1, 2, 1, -3, -1, -1, -1, 0, 1],
      ![1, 2, 1, 3, -1, -1, -1, -2, 0]] (a 0) (a 1)
  if i = 0 then r1 else -r1

/-- Unapplied definitional equality for `rps9Payoff`. -/
theorem rps9Payoff_def :
    rps9Payoff = fun (i : Fin 2) (a : Fin 2 → Fin 9) ↦
      let r1 : ℝ :=
        ![![0, 2, 1, 3, 1, -1, -1, -2, -1], ![-1, 0, 1, 3, 1, 1, -1, -2, -1],
          ![-1, -2, 0, 3, 1, 1, 1, -2, -1], ![-2, -4, -2, 0, 2, 2, 2, 4, -2],
          ![-1, -2, -1, -3, 0, 1, 1, 2, 1], ![1, -2, -1, -3, -1, 0, 1, 2, 1],
          ![2, 4, -2, -6, -2, -2, 0, 4, 2], ![1, 2, 1, -3, -1, -1, -1, 0, 1],
          ![1, 2, 1, 3, -1, -1, -1, -2, 0]] (a 0) (a 1)
      if i = 0 then r1 else -r1 := by rfl

/-- Player `0`'s payoff evaluation in `rps9Payoff`. -/
@[simp, grind =]
theorem rps9Payoff_zero (a : Fin 2 → Fin 9) :
    rps9Payoff 0 a =
      ![![0, 2, 1, 3, 1, -1, -1, -2, -1], ![-1, 0, 1, 3, 1, 1, -1, -2, -1],
        ![-1, -2, 0, 3, 1, 1, 1, -2, -1], ![-2, -4, -2, 0, 2, 2, 2, 4, -2],
        ![-1, -2, -1, -3, 0, 1, 1, 2, 1], ![1, -2, -1, -3, -1, 0, 1, 2, 1],
        ![2, 4, -2, -6, -2, -2, 0, 4, 2], ![1, 2, 1, -3, -1, -1, -1, 0, 1],
        ![1, 2, 1, 3, -1, -1, -1, -2, 0]] (a 0) (a 1) := by rfl

/-- Player `1`'s payoff evaluation in `rps9Payoff`. -/
@[simp, grind =]
theorem rps9Payoff_one (a : Fin 2 → Fin 9) : rps9Payoff 1 a = -rps9Payoff 0 a := by rfl

/-- Nonnegative shifted version of `rps9Payoff` obtained by adding `6` to every payoff. -/
def rps9ShiftedPayoff (i : Fin 2) (a : Fin 2 → Fin 9) : ℝ := rps9Payoff i a + 6

/-- Unapplied definitional equality for `rps9ShiftedPayoff`. -/
theorem rps9ShiftedPayoff_def : rps9ShiftedPayoff = fun i a ↦ rps9Payoff i a + 6 := by rfl

/-- Pointwise evaluation formula for `rps9ShiftedPayoff`. -/
@[simp, grind =]
theorem rps9ShiftedPayoff_apply (i : Fin 2) (a : Fin 2 → Fin 9) :
    rps9ShiftedPayoff i a = rps9Payoff i a + 6 := by rfl

/-- All payoffs in `rps9ShiftedPayoff` are nonnegative. -/
theorem rps9ShiftedPayoff_nonneg : ∀ i a, 0 ≤ rps9ShiftedPayoff i a := by
  intro i a; rw [fin2_eta a]; generalize a 0 = b₀, a 1 = b₁
  fin_cases i <;> fin_cases b₀ <;> fin_cases b₁ <;>
    norm_num [rps9ShiftedPayoff_apply, rps9Payoff_one, rps9Payoff_zero]

/-- `rps9Payoff` is a two-player zero-sum and hence shifted zero-sum game. -/
theorem isTwoPlayerShiftedZeroSum_rps9Payoff : IsTwoPlayerShiftedZeroSum rps9Payoff :=
  isTwoPlayerShiftedZeroSum_of_add_eq_zero fun a ↦ by simp [rps9Payoff_one]

/-- `rps9ShiftedPayoff` is a two-player shifted zero-sum game. -/
theorem isTwoPlayerShiftedZeroSum_rps9ShiftedPayoff :
    IsTwoPlayerShiftedZeroSum rps9ShiftedPayoff :=
  ⟨fun _ ↦ 12, fun _ ↦ 0, fun a ↦ by simp [rps9ShiftedPayoff_apply, rps9Payoff_one]; ring⟩

/-- Unique interior mixed Nash equilibrium of `rps9Payoff`:
$x^*_1 = (1/8, 1/8, 1/8, 1/16, 1/8, 1/8, 1/16, 1/8, 1/8)^T$ and
$x^*_2 = (3/22, 3/44, 3/22, 1/22, 3/22, 3/22, 3/22, 3/44, 3/22)^T$. -/
noncomputable def rps9Nash (i : Fin 2) : Convexity.StdSimplex ℝ (Fin 9) where
  weights := Finsupp.equivFunOnFinite.symm fun b : Fin 9 ↦
    if i = 0 then
      (![1 / 8, 1 / 8, 1 / 8, 1 / 16, 1 / 8, 1 / 8, 1 / 16, 1 / 8, 1 / 8] : Fin 9 → ℝ) b
    else
      (![3 / 22, 3 / 44, 3 / 22, 1 / 22, 3 / 22, 3 / 22, 3 / 22, 3 / 44, 3 / 22] : Fin 9 → ℝ) b
  nonneg b := by fin_cases i <;> fin_cases b <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, sum_fin9]
    fin_cases i <;> norm_num

/-- Weight evaluation formula for `rps9Nash`. -/
@[simp]
theorem rps9Nash_weights (i : Fin 2) (b : Fin 9) :
    (rps9Nash i).weights b =
      if i = 0 then
        (![1 / 8, 1 / 8, 1 / 8, 1 / 16, 1 / 8, 1 / 8, 1 / 16, 1 / 8, 1 / 8] : Fin 9 → ℝ) b
      else
        (![3 / 22, 3 / 44, 3 / 22, 1 / 22, 3 / 22, 3 / 22, 3 / 22, 3 / 44, 3 / 22] :
          Fin 9 → ℝ) b := by rfl

/-- `ofStdSimplex rps9Nash` lies in the relative interior `JointSimplexInterior`. -/
theorem ofStdSimplex_rps9Nash_mem_interior :
    ofStdSimplex rps9Nash ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 9) :=
  ⟨ofStdSimplex_mem_jointSimplex rps9Nash, fun i h ↦ by
    fin_cases i <;> fin_cases h <;> simp [ofStdSimplex_apply]⟩

private lemma mixedPayoff_rps9Nash_zero_single (b : Fin 9) :
    mixedPayoff rps9Payoff 0 (Function.update rps9Nash 0 (.single b)) = 0 := by
  rw [mixedPayoff_fin2_update_zero, sum_fin9]
  fin_cases b <;> simp [rps9Payoff_zero, rps9Nash_weights] <;> norm_num

private lemma mixedPayoff_rps9Nash_one_single (b : Fin 9) :
    mixedPayoff rps9Payoff 1 (Function.update rps9Nash 1 (.single b)) = -(0 : ℝ) := by
  rw [mixedPayoff_fin2_update_one, sum_fin9]
  fin_cases b <;> simp [rps9Payoff_one, rps9Payoff_zero, rps9Nash_weights] <;> norm_num

/-- `rps9Nash` is the unique mixed Nash equilibrium of `rps9Payoff`. -/
theorem isMixedNashEquilibrium_rps9Payoff_iff (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 9)) :
    IsMixedNashEquilibrium rps9Payoff σ ↔ σ = rps9Nash := by
  constructor
  · intro hσ
    obtain ⟨hu0, hu1⟩ := pure_eq_of_isMixedNashEquilibrium_zeroSum rps9Payoff_one
      ofStdSimplex_rps9Nash_mem_interior mixedPayoff_rps9Nash_zero_single
      mixedPayoff_rps9Nash_one_single hσ
    have hptot : (σ 0).weights 0 + (σ 0).weights 1 + (σ 0).weights 2 + (σ 0).weights 3 +
        (σ 0).weights 4 + (σ 0).weights 5 + (σ 0).weights 6 + (σ 0).weights 7 +
        (σ 0).weights 8 = 1 := by simpa only [sum_fin9] using (σ 0).total_of_fintype
    have hqtot : (σ 1).weights 0 + (σ 1).weights 1 + (σ 1).weights 2 + (σ 1).weights 3 +
        (σ 1).weights 4 + (σ 1).weights 5 + (σ 1).weights 6 + (σ 1).weights 7 +
        (σ 1).weights 8 = 1 := by simpa only [sum_fin9] using (σ 1).total_of_fintype
    have h00 := hu0 0; have h01 := hu0 1; have h02 := hu0 2; have h03 := hu0 3
    have h04 := hu0 4; have h05 := hu0 5; have h06 := hu0 6; have h07 := hu0 7
    have h10 := hu1 0; have h11 := hu1 1; have h12 := hu1 2; have h13 := hu1 3
    have h14 := hu1 4; have h15 := hu1 5; have h16 := hu1 6; have h17 := hu1 7
    simp only [mixedPayoff_fin2_update_zero, sum_fin9, rps9Payoff_zero, ↓reduceIte,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h00 h01 h02 h03 h04 h05 h06 h07
    simp only [mixedPayoff_fin2_update_one, sum_fin9, rps9Payoff_one, rps9Payoff_zero,
      ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h10 h11 h12 h13 h14 h15 h16 h17
    ext i b; fin_cases i <;> fin_cases b <;> simp [rps9Nash_weights] <;> linarith
  · rintro rfl
    exact isMixedNashEquilibrium_of_pure_const mixedPayoff_rps9Nash_zero_single
      mixedPayoff_rps9Nash_one_single

/-- `rps9Nash` is the unique mixed Nash equilibrium of `rps9ShiftedPayoff`. -/
theorem isMixedNashEquilibrium_rps9ShiftedPayoff_iff
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 9)) :
    IsMixedNashEquilibrium rps9ShiftedPayoff σ ↔ σ = rps9Nash := by
  rw [rps9ShiftedPayoff_def, isMixedNashEquilibrium_add_const_iff,
    isMixedNashEquilibrium_rps9Payoff_iff]

/-- `ofStdSimplex rps9Nash` is a globally attracting mutation limit of `rps9Payoff`. -/
theorem isAttractingMutationLimit_rps9Payoff :
    IsAttractingMutationLimit rps9Payoff (ofStdSimplex rps9Nash) :=
  isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum
    isTwoPlayerShiftedZeroSum_rps9Payoff ofStdSimplex_rps9Nash_mem_interior
    fun τ hτ ↦ (isMixedNashEquilibrium_rps9Payoff_iff τ).mp hτ

/-- `ofStdSimplex rps9Nash` is a globally attracting mutation limit of `rps9ShiftedPayoff`. -/
theorem isAttractingMutationLimit_rps9ShiftedPayoff :
    IsAttractingMutationLimit rps9ShiftedPayoff (ofStdSimplex rps9Nash) := by
  rw [rps9ShiftedPayoff_def, isAttractingMutationLimit_add_const_iff]
  exact isAttractingMutationLimit_rps9Payoff

/-- Concrete end-to-end MBL-DPU convergence for shifted nine-action Rock-Paper-Scissors
(`rps9ShiftedPayoff`) around `ofStdSimplex rps9Nash`. -/
theorem mbl_dpu_rps9Shifted_visits_nash_infinitely_often
    {U : Set (Fin 2 → Fin 9 → ℝ)} (hU_open : IsOpen U) (hxU : ofStdSimplex rps9Nash ∈ U)
    {c : Fin 2 → Fin 9 → ℝ} (hc : c ∈ JointSimplexInterior (fun _ : Fin 2 ↦ Fin 9)) :
    ∃ M > 0, ∃ θ > 0,
      (∀ x ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 9),
        ∀ᵐ y ∂(mblDPUKernel rps9ShiftedPayoff (fun _ ↦ M) c θ x),
          y ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 9)) ∧
      ∀ x₀ ∈ JointSimplex (fun _ : Fin 2 ↦ Fin 9),
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel rps9ShiftedPayoff (fun _ ↦ M) c θ) {ω | ∃ S : ℕ, ω S ∈ U} = 1 ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (mblDPUKernel rps9ShiftedPayoff (fun _ ↦ M) c θ)
          {ω | ∀ m : ℕ, ∃ S ≥ m, ω S ∈ U} = 1 :=
  prop_mbl_attracting_open rps9ShiftedPayoff_nonneg isAttractingMutationLimit_rps9ShiftedPayoff
    hU_open hxU hc

end RPS9

/-! ### 3. Three-Player Matching Pennies `3MP` RMD Equilibrium and Jacobian Instability -/

section ThreeMPJacobian

/-- Nonnegative shifted version of `threeMPPayoff` obtained by adding `1` to every payoff. -/
def threeMPShiftedPayoff (i : Fin 3) (a : Fin 3 → Fin 2) : ℝ := threeMPPayoff i a + 1

/-- Unapplied definitional equality for `threeMPShiftedPayoff`. -/
theorem threeMPShiftedPayoff_def : threeMPShiftedPayoff = fun i a ↦ threeMPPayoff i a + 1 := by
  rfl

/-- Pointwise evaluation formula for `threeMPShiftedPayoff`. -/
@[simp, grind =]
theorem threeMPShiftedPayoff_apply (i : Fin 3) (a : Fin 3 → Fin 2) :
    threeMPShiftedPayoff i a = threeMPPayoff i a + 1 := by rfl

/-- All payoffs in `threeMPShiftedPayoff` are nonnegative. -/
theorem threeMPShiftedPayoff_nonneg : ∀ i a, 0 ≤ threeMPShiftedPayoff i a := by
  intro i a
  fin_cases i <;>
    simp only [threeMPShiftedPayoff_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      threeMPPayoff_zero, threeMPPayoff_one, threeMPPayoff_two] <;>
    split_ifs <;> norm_num

/-- The uniform barycenter profile is the unique mixed Nash equilibrium of
`threeMPShiftedPayoff`. -/
theorem isMixedNashEquilibrium_threeMPShiftedPayoff_iff
    (σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium threeMPShiftedPayoff σ ↔
      σ = fun _ ↦ Convexity.StdSimplex.barycenter := by
  rw [threeMPShiftedPayoff_def, isMixedNashEquilibrium_add_const_iff,
    isMixedNashEquilibrium_threeMPPayoff_iff]

private def fin3FunEquiv2 {α : Type*} : (Fin 3 → α) ≃ α × α × α where
  toFun a := (a 0, a 1, a 2)
  invFun t i := if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma expectedPayoffFitness_threeMPPayoff_eq (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3)
    (h : Fin 2) :
    expectedPayoffFitness threeMPPayoff x i h =
      if i = 0 then (if h = 0 then 1 else -1) * (x 1 0 - x 1 1) * (x 2 0 + x 2 1)
      else if i = 1 then (if h = 0 then 1 else -1) * (x 2 0 - x 2 1) * (x 0 0 + x 0 1)
      else (if h = 0 then -1 else 1) * (x 0 0 - x 0 1) * (x 1 0 + x 1 1) := by
  rw [expectedPayoffFitness_apply, multilinearPayoff_apply, Fintype.sum_equiv fin3FunEquiv2 _
    (fun p : Fin 2 × Fin 2 × Fin 2 ↦
      (Function.update x i (Pi.single h 1) 0 p.1 *
        Function.update x i (Pi.single h 1) 1 p.2.1 *
        Function.update x i (Pi.single h 1) 2 p.2.2) *
        threeMPPayoff i (fin3FunEquiv2.symm p))
    fun a ↦ by rw [fin3FunEquiv2.symm_apply_apply]; simp [fin3FunEquiv2, Fin.prod_univ_three]]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases h <;>
    simp [fin3FunEquiv2, threeMPPayoff_zero, threeMPPayoff_one, threeMPPayoff_two] <;> ring

private lemma uniform_threeMP_apply (i : Fin 3) (h : Fin 2) :
    uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2) i h = 1 / 2 := by
  rw [uniformJointSimplex_apply]; norm_num

/-- The uniform center `uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)` is an equilibrium of the
replicator–mutator dynamics for `threeMPPayoff` for any mutation rate profile `M`. -/
theorem isRMDEquilibrium_uniform_threeMPPayoff (M : Fin 3 → ℝ) :
    IsRMDEquilibrium M (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2))
      (expectedPayoffFitness threeMPPayoff) (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)) := by
  rw [isRMDEquilibrium_iff]
  refine ⟨uniformJointSimplex_mem_jointSimplex _, ?_⟩
  ext i h; fin_cases i <;> simp [rmdField_apply, expectedPayoffFitness_threeMPPayoff_eq]

/-- The uniform center is an equilibrium of the replicator–mutator dynamics for
`threeMPShiftedPayoff` for any mutation rate profile `M`. -/
theorem isRMDEquilibrium_uniform_threeMPShiftedPayoff (M : Fin 3 → ℝ) :
    IsRMDEquilibrium M (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2))
      (expectedPayoffFitness threeMPShiftedPayoff)
      (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)) := by
  rw [threeMPShiftedPayoff_def, isRMDEquilibrium_expectedPayoffFitness_add_const_iff]
  exact isRMDEquilibrium_uniform_threeMPPayoff M

private def coordCLM (j : Fin 3) (k : Fin 2) : (Fin 3 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 2 → ℝ) j)

/-- Ambient Fréchet derivative (Jacobian) of `rmdField (fun _ ↦ M) x* (expectedPayoffFitness
threeMPPayoff)` at the uniform Nash equilibrium $x^* = (1/2, 1/2)^3$. -/
noncomputable def threeMPJacobian (M : ℝ) :
    (Fin 3 → Fin 2 → ℝ) →L[ℝ] (Fin 3 → Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun h ↦
    if i = 0 then
      (if h = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • (coordCLM 1 0 - coordCLM 1 1) -
        M • coordCLM 0 h
    else if i = 1 then
      (if h = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • (coordCLM 2 0 - coordCLM 2 1) -
        M • coordCLM 1 h
    else
      (if h = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) • (coordCLM 0 0 - coordCLM 0 1) -
        M • coordCLM 2 h

/-- Coordinatewise action of `threeMPJacobian M`. -/
@[simp]
theorem threeMPJacobian_apply (M : ℝ) (v : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (h : Fin 2) :
    threeMPJacobian M v i h =
      if i = 0 then (if h = 0 then 1 / 2 else -(1 / 2)) * (v 1 0 - v 1 1) - M * v 0 h
      else if i = 1 then (if h = 0 then 1 / 2 else -(1 / 2)) * (v 2 0 - v 2 1) - M * v 1 h
      else (if h = 0 then -(1 / 2) else 1 / 2) * (v 0 0 - v 0 1) - M * v 2 h := by
  fin_cases i <;> fin_cases h <;> simp [threeMPJacobian, coordCLM]

private lemma hasFDerivAt_coord_term (M s : ℝ) (i j l : Fin 3) (h : Fin 2) :
    HasFDerivAt
      (fun x : Fin 3 → Fin 2 → ℝ ↦
        (s * x i h * (1 + (if h = 0 then -1 else 1) * (x i 0 - x i 1)) * (x l 0 + x l 1)) *
          (x j 0 - x j 1) + (M / 2 - M * x i h))
      ((s * (1 / 2)) • (coordCLM j 0 - coordCLM j 1) - M • coordCLM i h)
      (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)) := by
  set x₀ := uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)
  have hc (p : Fin 3) (q : Fin 2) : HasFDerivAt (fun x : Fin 3 → Fin 2 → ℝ ↦ x p q)
      (coordCLM p q) x₀ := (coordCLM p q).hasFDerivAt
  have hd (p : Fin 3) (q : Fin 2) : DifferentiableAt ℝ (fun x : Fin 3 → Fin 2 → ℝ ↦ x p q) x₀ :=
    (hc p q).differentiableAt
  let A : (Fin 3 → Fin 2 → ℝ) → ℝ := fun x ↦
    s * x i h * (1 + (if h = 0 then -1 else 1) * (x i 0 - x i 1)) * (x l 0 + x l 1)
  have hA : DifferentiableAt ℝ A x₀ :=
    (((differentiableAt_const s).mul (hd i h)).mul
      ((differentiableAt_const 1).add
        ((differentiableAt_const _).mul ((hd i 0).sub (hd i 1))))).mul
      ((hd l 0).add (hd l 1))
  have hAx : A x₀ = s * (1 / 2) := by
    simp only [A, x₀, uniform_threeMP_apply]; ring
  have hB : HasFDerivAt (fun x : Fin 3 → Fin 2 → ℝ ↦ x j 0 - x j 1)
      (coordCLM j 0 - coordCLM j 1) x₀ := (hc j 0).sub (hc j 1)
  have hBx : x₀ j 0 - x₀ j 1 = 0 := by simp [x₀]
  have hprod := hA.hasFDerivAt.mul hB
  rw [hAx, hBx, zero_smul, add_zero] at hprod
  have hmut : HasFDerivAt (fun x : Fin 3 → Fin 2 → ℝ ↦ M / 2 - M • x i h)
      (0 - M • coordCLM i h) x₀ := (hasFDerivAt_const (M / 2) x₀).sub ((hc i h).const_smul M)
  have htot := hprod.add hmut
  exact (htot.congr_fderiv (by ext v; simp [coordCLM]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [A, smul_eq_mul])

/-- Exact Fréchet derivative of the replicator–mutator vector field for `threeMPPayoff` at the
uniform Nash equilibrium `uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)`. -/
theorem hasFDerivAt_rmdField_threeMPPayoff_uniform (M : ℝ) :
    HasFDerivAt
      (rmdField (fun _ : Fin 3 ↦ M) (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2))
        (expectedPayoffFitness threeMPPayoff))
      (threeMPJacobian M)
      (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)) := by
  rw [threeMPJacobian, hasFDerivAt_pi]
  intro i; rw [hasFDerivAt_pi]; intro h
  fin_cases i <;> fin_cases h <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, one_ne_zero, Fin.reduceEq]
  · refine ((hasFDerivAt_coord_term M 1 0 1 2 0).congr_fderiv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [rmdField_apply, Fin.sum_univ_two, expectedPayoffFitness_threeMPPayoff_eq]; ring
  · refine ((hasFDerivAt_coord_term M (-1) 0 1 2 1).congr_fderiv
      (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [rmdField_apply, Fin.sum_univ_two, expectedPayoffFitness_threeMPPayoff_eq]; ring
  · refine ((hasFDerivAt_coord_term M 1 1 2 0 0).congr_fderiv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [rmdField_apply, Fin.sum_univ_two, expectedPayoffFitness_threeMPPayoff_eq]; ring
  · refine ((hasFDerivAt_coord_term M (-1) 1 2 0 1).congr_fderiv
      (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [rmdField_apply, Fin.sum_univ_two, expectedPayoffFitness_threeMPPayoff_eq]; ring
  · refine ((hasFDerivAt_coord_term M (-1) 2 0 1 0).congr_fderiv
      (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [rmdField_apply, Fin.sum_univ_two, expectedPayoffFitness_threeMPPayoff_eq]; ring
  · refine ((hasFDerivAt_coord_term M 1 2 0 1 1).congr_fderiv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [rmdField_apply, Fin.sum_univ_two, expectedPayoffFitness_threeMPPayoff_eq]; ring

/-- `fderiv` evaluation formula for `rmdField` of `threeMPPayoff` at the uniform Nash
equilibrium. -/
theorem fderiv_rmdField_threeMPPayoff_uniform (M : ℝ) :
    fderiv ℝ
      (rmdField (fun _ : Fin 3 ↦ M) (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2))
        (expectedPayoffFitness threeMPPayoff))
      (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)) = threeMPJacobian M :=
  (hasFDerivAt_rmdField_threeMPPayoff_uniform M).fderiv

/-- Real-part basis vector of the unstable simplex-tangent eigenplane of `3MP` at the uniform
Nash equilibrium, with action-`0` components $(1, 1/2, -1/2)$. -/
noncomputable def threeMPTangentRe (i : Fin 3) (h : Fin 2) : ℝ :=
  (if h = 0 then 1 else -1) * (if i = 0 then 1 else if i = 1 then 1 / 2 else -(1 / 2))

/-- Unapplied definitional equality for `threeMPTangentRe`. -/
theorem threeMPTangentRe_def :
    threeMPTangentRe = fun (i : Fin 3) (h : Fin 2) ↦
      (if h = 0 then 1 else -1) *
        (if i = 0 then 1 else if i = 1 then 1 / 2 else -(1 / 2)) := by rfl

/-- Coordinate evaluation formula for `threeMPTangentRe`. -/
@[simp, grind =]
theorem threeMPTangentRe_apply (i : Fin 3) (h : Fin 2) :
    threeMPTangentRe i h =
      (if h = 0 then 1 else -1) *
        (if i = 0 then 1 else if i = 1 then 1 / 2 else -(1 / 2)) := by rfl

/-- Imaginary-part basis vector of the unstable simplex-tangent eigenplane of `3MP` at the
uniform Nash equilibrium, with action-`0` components $(0, \sqrt{3}/2, \sqrt{3}/2)$. -/
noncomputable def threeMPTangentIm (i : Fin 3) (h : Fin 2) : ℝ :=
  (if h = 0 then 1 else -1) *
    (if i = 0 then 0 else if i = 1 then Real.sqrt 3 / 2 else Real.sqrt 3 / 2)

/-- Unapplied definitional equality for `threeMPTangentIm`. -/
theorem threeMPTangentIm_def :
    threeMPTangentIm = fun (i : Fin 3) (h : Fin 2) ↦
      (if h = 0 then 1 else -1) *
        (if i = 0 then 0 else if i = 1 then Real.sqrt 3 / 2 else Real.sqrt 3 / 2) := by rfl

/-- Coordinate evaluation formula for `threeMPTangentIm`. -/
@[simp, grind =]
theorem threeMPTangentIm_apply (i : Fin 3) (h : Fin 2) :
    threeMPTangentIm i h =
      (if h = 0 then 1 else -1) *
        (if i = 0 then 0 else if i = 1 then Real.sqrt 3 / 2 else Real.sqrt 3 / 2) := by rfl

/-- `threeMPTangentRe` is nonzero. -/
theorem threeMPTangentRe_ne_zero : threeMPTangentRe ≠ 0 := fun h0 ↦ by
  have := congrFun (congrFun h0 0) 0; simp at this

/-- `threeMPTangentIm` is nonzero. -/
theorem threeMPTangentIm_ne_zero : threeMPTangentIm ≠ 0 := by
  intro h0
  have h10 := congrFun (congrFun h0 1) 0
  simp only [threeMPTangentIm_apply, ↓reduceIte, one_ne_zero, one_mul, Pi.zero_apply] at h10
  linarith [div_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (by norm_num : (0 : ℝ) < 2)]

/-- `threeMPTangentRe` lies in the joint-simplex tangent space $\sum_h v_{i,h} = 0$. -/
theorem sum_threeMPTangentRe_eq_zero (i : Fin 3) : ∑ h : Fin 2, threeMPTangentRe i h = 0 := by
  rw [Fin.sum_univ_two]; fin_cases i <;> simp

/-- `threeMPTangentIm` lies in the joint-simplex tangent space $\sum_h v_{i,h} = 0$. -/
theorem sum_threeMPTangentIm_eq_zero (i : Fin 3) : ∑ h : Fin 2, threeMPTangentIm i h = 0 := by
  rw [Fin.sum_univ_two]; fin_cases i <;> simp

/-- `threeMPTangentRe` and `threeMPTangentIm` are linearly independent over `ℝ`. -/
theorem linearIndependent_threeMPTangent :
    LinearIndependent ℝ ![threeMPTangentRe, threeMPTangentIm] := by
  rw [linearIndependent_fin2]
  refine ⟨threeMPTangentIm_ne_zero, fun c hc ↦ ?_⟩
  have h00 := congrFun (congrFun hc 0) 0; simp at h00

/-- Action of the `3MP` RMD Jacobian on `threeMPTangentRe` at the uniform Nash equilibrium. -/
theorem fderiv_rmdField_threeMPPayoff_threeMPTangentRe (M : ℝ) :
    fderiv ℝ
      (rmdField (fun _ : Fin 3 ↦ M) (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2))
        (expectedPayoffFitness threeMPPayoff))
      (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)) threeMPTangentRe =
      (1 / 2 - M) • threeMPTangentRe - (Real.sqrt 3 / 2) • threeMPTangentIm := by
  rw [fderiv_rmdField_threeMPPayoff_uniform]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i h
  fin_cases i <;> fin_cases h <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, threeMPJacobian_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, threeMPTangentRe_apply, threeMPTangentIm_apply, ↓reduceIte,
      one_ne_zero, Fin.reduceEq]
  · ring
  · ring
  · linear_combination (1 / 4 : ℝ) * hsq
  · linear_combination -(1 / 4 : ℝ) * hsq
  · linear_combination (1 / 4 : ℝ) * hsq
  · linear_combination -(1 / 4 : ℝ) * hsq

/-- Action of the `3MP` RMD Jacobian on `threeMPTangentIm` at the uniform Nash equilibrium. -/
theorem fderiv_rmdField_threeMPPayoff_threeMPTangentIm (M : ℝ) :
    fderiv ℝ
      (rmdField (fun _ : Fin 3 ↦ M) (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2))
        (expectedPayoffFitness threeMPPayoff))
      (uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)) threeMPTangentIm =
      (Real.sqrt 3 / 2) • threeMPTangentRe + (1 / 2 - M) • threeMPTangentIm := by
  rw [fderiv_rmdField_threeMPPayoff_uniform]
  ext i h
  fin_cases i <;> fin_cases h <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, threeMPJacobian_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, threeMPTangentRe_apply, threeMPTangentIm_apply, ↓reduceIte,
      one_ne_zero, Fin.reduceEq] <;>
    ring

/-- At the unique uniform Nash equilibrium of `3MP`, the Jacobian of the replicator–mutator
system preserves the two-dimensional simplex-tangent plane spanned by `threeMPTangentRe` and
`threeMPTangentIm`, acting as the complex-conjugate eigenvalue pair $(1/2 - M) \pm i\sqrt{3}/2$,
whose real part $1/2 - M$ is strictly positive for every mutation strength $M < 1/2$. -/
theorem threeMP_jacobian_eigenplane_pos_real_part {M : ℝ} (hM : M < 1 / 2) :
    let xstar := uniformJointSimplex (fun _ : Fin 3 ↦ Fin 2)
    let L := fderiv ℝ (rmdField (fun _ : Fin 3 ↦ M) xstar (expectedPayoffFitness threeMPPayoff))
      xstar
    LinearIndependent ℝ ![threeMPTangentRe, threeMPTangentIm] ∧
      (∀ i, ∑ h, threeMPTangentRe i h = 0) ∧
      (∀ i, ∑ h, threeMPTangentIm i h = 0) ∧
      L threeMPTangentRe =
        (1 / 2 - M) • threeMPTangentRe - (Real.sqrt 3 / 2) • threeMPTangentIm ∧
      L threeMPTangentIm =
        (Real.sqrt 3 / 2) • threeMPTangentRe + (1 / 2 - M) • threeMPTangentIm ∧
      0 < 1 / 2 - M :=
  ⟨linearIndependent_threeMPTangent, sum_threeMPTangentRe_eq_zero, sum_threeMPTangentIm_eq_zero,
    fderiv_rmdField_threeMPPayoff_threeMPTangentRe M,
    fderiv_rmdField_threeMPPayoff_threeMPTangentIm M, by linarith⟩

end ThreeMPJacobian

end Papers.arxiv_2405_18190

end
