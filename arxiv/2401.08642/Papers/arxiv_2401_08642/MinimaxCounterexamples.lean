module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.MinimaxClassesD0D1
public import Papers.arxiv_2401_08642.MinimaxFactoredBridge

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 5 Minimax Counterexamples and Source Discrepancy Witnesses on `HVec (Fin 2)`

Constructs explicit `0`-`sorry`, standard-Lean-axiom counterexamples on `HVec (Fin 2)` for the
printed Section 5 discrepancies in Maksym Luz and Mikhail Moklyachuk, *Prediction problem for
continuous time stochastic processes with periodically correlated increments observed with noise*,
`arXiv:2401.08642v1` (`main.tex`).

## Main declarations

- **2×2 matrix operator API**: `mkFin2Op`, `opEntry_mkFin2Op`, `ext_of_opEntry_fin2`,
  `mkFin2Op_apply`, `mkFin2Op_comp`, `mkFin2Op_adjoint`, `transposeOp_mkFin2Op`,
  `isSelfAdjoint_mkFin2Op_of`, `isPositive_mkFin2Op_of`.
- **Unfactored KKT omitted `^\top` on `p⁰`**:
  `cex_unfactored_k1_repaired_vs_omitted_transpose`,
  `cex_unfactored_k4_repaired_vs_omitted_transpose`.
- **Second class `k = 2` rank-one LHS vs scalar RHS**:
  `cex_rankOne_ne_scalar_fin2`, `cex_rankOne_ne_conj_scalar_fin2`,
  `cex_d0_2_optimal_and_rankOne_ne_printed_rhs`.
- **Factored `k = 4` omitted `^\top` on `B₁, B₂`**:
  `cex_factored_k4_repaired_vs_omitted_transpose`.
- **Lemma 5.4 (`\label{simple_minimax3_e_n_c}`) printed objective discrepancy & order reversal**:
  `cex_repairedKnownGMse_ne_printedSimpleMinimax3`,
  `cex_lemma_5_4_printed_reverses_leastFavorable`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
Lemma 5.4 (`\label{simple_minimax3_e_n_c}`, L1303–1308); Section 5.1–5.2 KKT conditions
`\eqref{eq_4_1f_e_n_c}`–`\eqref{eq_5_4c_e_n_c}` (L1478–1629),
`\eqref{eq_4_1f_fact_e_n_c}`–`\eqref{eq_5_4c_fact_e_n_c}` (L1645–1768),
`\eqref{eq_5_1f_e_n_c}`–`\eqref{eq_4_4g_e_n_c}` (L1872–2023), and
`\eqref{eq_5_1f_fact_e_n_c}`–`\eqref{eq_4_4g_fact_e_n_c}` (L2046–2165).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace Set
open scoped ComplexConjugate Topology

/-! ### 1. Explicit 2×2 Matrix Operator API on `HVec (Fin 2)` -/

section Fin2MatrixAPI

private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp
private lemma clm_add_smul {ι : Type*} (a b : ℂ) (M : HOp ι) :
    a • M + b • M = (a + b) • M := (add_smul a b M).symm
private lemma hvec_add_smul {ι : Type*} (a b : ℂ) (v : HVec ι) :
    a • v + b • v = (a + b) • v := (add_smul a b v).symm

private lemma fin2_ne_01 : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_ne_10 : (1 : Fin 2) ≠ 0 := by decide

private lemma fin2_vec_eq_sum (x : HVec (Fin 2)) :
    x = x 0 • stdBasis 0 + x 1 • stdBasis 1 := by
  ext i
  rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  fin_cases i
  · simp [stdBasis_ne fin2_ne_01]
  · simp [stdBasis_ne fin2_ne_10]

/-- Explicit 2×2 matrix operator `[[a, b], [c, d]]` on `HVec (Fin 2)`. -/
def mkFin2Op (a b c d : ℂ) : HOp (Fin 2) :=
  a • rankOne ℂ (stdBasis 0) (stdBasis 0) + b • rankOne ℂ (stdBasis 0) (stdBasis 1) +
  c • rankOne ℂ (stdBasis 1) (stdBasis 0) + d • rankOne ℂ (stdBasis 1) (stdBasis 1)

theorem mkFin2Op_def (a b c d : ℂ) :
    mkFin2Op a b c d =
      a • rankOne ℂ (stdBasis 0) (stdBasis 0) + b • rankOne ℂ (stdBasis 0) (stdBasis 1) +
      c • rankOne ℂ (stdBasis 1) (stdBasis 0) + d • rankOne ℂ (stdBasis 1) (stdBasis 1) := by
  rfl

@[simp] theorem opEntry_mkFin2Op (a b c d : ℂ) (i j : Fin 2) :
    opEntry (mkFin2Op a b c d) i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  rw [mkFin2Op_def]
  simp only [opEntry_add, opEntry_smul, opEntry_rankOne]
  fin_cases i <;> fin_cases j <;> simp [stdBasis_ne fin2_ne_01, stdBasis_ne fin2_ne_10]

theorem ext_of_opEntry_fin2 {M N : HOp (Fin 2)}
    (h : ∀ i j : Fin 2, opEntry M i j = opEntry N i j) : M = N := by
  ext1 x; refine lp.ext (funext fun i ↦ ?_)
  have happly : ∀ (T : HOp (Fin 2)),
      (T x) i = x 0 * opEntry T i 0 + x 1 * opEntry T i 1 := fun T ↦ by
    rw [← inner_stdBasis_left i (T x)]
    conv_lhs => rw [fin2_vec_eq_sum x]
    rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [opEntry_def]
  rw [happly M, happly N, h i 0, h i 1]

private lemma opEntry_comp_fin2 (A B : HOp (Fin 2)) (i j : Fin 2) :
    opEntry (A ∘L B) i j =
      opEntry A i 0 * opEntry B 0 j + opEntry A i 1 * opEntry B 1 j := by
  rw [opEntry_def, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [fin2_vec_eq_sum (B (stdBasis j))]
  rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right]
  simp only [opEntry_def, inner_stdBasis_left]; ring

theorem mkFin2Op_apply (a b c d : ℂ) (v : HVec (Fin 2)) :
    mkFin2Op a b c d v =
      (a * v 0 + b * v 1) • stdBasis 0 + (c * v 0 + d * v 1) • stdBasis 1 := by
  rw [mkFin2Op_def]
  simp only [add_apply, smul_apply, rankOne_apply, inner_stdBasis_left]
  ext i
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp [stdBasis_ne fin2_ne_01]
  · simp [stdBasis_ne fin2_ne_10]

theorem mkFin2Op_one : (1 : HOp (Fin 2)) = mkFin2Op 1 0 0 1 := by
  refine ext_of_opEntry_fin2 fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [opEntry_one]

theorem mkFin2Op_smul (z a b c d : ℂ) :
    z • mkFin2Op a b c d = mkFin2Op (z * a) (z * b) (z * c) (z * d) := by
  refine ext_of_opEntry_fin2 fun i j ↦ ?_
  rw [opEntry_smul]
  fin_cases i <;> fin_cases j <;> simp

theorem mkFin2Op_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mkFin2Op a₁ b₁ c₁ d₁ + mkFin2Op a₂ b₂ c₂ d₂ =
      mkFin2Op (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  refine ext_of_opEntry_fin2 fun i j ↦ ?_
  rw [opEntry_add]
  fin_cases i <;> fin_cases j <;> simp

theorem mkFin2Op_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mkFin2Op a₁ b₁ c₁ d₁ - mkFin2Op a₂ b₂ c₂ d₂ =
      mkFin2Op (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  refine ext_of_opEntry_fin2 fun i j ↦ ?_
  rw [opEntry_sub]
  fin_cases i <;> fin_cases j <;> simp

theorem mkFin2Op_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mkFin2Op a₁ b₁ c₁ d₁ ∘L mkFin2Op a₂ b₂ c₂ d₂ =
      mkFin2Op (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  refine ext_of_opEntry_fin2 fun i j ↦ ?_
  rw [opEntry_comp_fin2]
  fin_cases i <;> fin_cases j <;> simp

theorem mkFin2Op_adjoint (a b c d : ℂ) :
    (mkFin2Op a b c d).adjoint = mkFin2Op (star a) (star c) (star b) (star d) := by
  refine ext_of_opEntry_fin2 fun i j ↦ ?_
  rw [opEntry_adjoint]
  fin_cases i <;> fin_cases j <;> simp

theorem transposeOp_mkFin2Op (a b c d : ℂ) :
    transposeOp (mkFin2Op a b c d) = mkFin2Op a c b d := by
  refine ext_of_opEntry_fin2 fun i j ↦ ?_
  rw [opEntry_transposeOp]
  fin_cases i <;> fin_cases j <;> simp

theorem isSelfAdjoint_mkFin2Op_of {a d : ℝ} {b : ℂ} :
    IsSelfAdjoint (mkFin2Op (a : ℂ) b (star b) (d : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', mkFin2Op_adjoint, star_star, Complex.star_def,
    conj_ofReal, conj_ofReal, ← Complex.star_def]

private lemma inner_fin2_eq (x y : HVec (Fin 2)) :
    inner ℂ x y = star (x 0) * y 0 + star (x 1) * y 1 := by
  rw [lp.inner_eq_tsum, tsum_fintype, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma inner_mkFin2Op_self_re (a d : ℝ) (b : ℂ) (v : HVec (Fin 2)) :
    (inner ℂ v (mkFin2Op (a : ℂ) b (star b) (d : ℂ) v)).re =
      a * ‖v 0‖ ^ 2 + 2 * (star (v 0) * (b * v 1)).re + d * ‖v 1‖ ^ 2 := by
  rw [mkFin2Op_apply, inner_fin2_eq]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    stdBasis_self, stdBasis_ne fin2_ne_01, stdBasis_ne fin2_ne_10, mul_one, mul_zero, add_zero,
    zero_add]
  have hv0 : v 0 * star (v 0) = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hv1 : v 1 * star (v 1) = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hn0 : star (v 0) * ((a : ℂ) * v 0) = ((a * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_comm (star (v 0)) (v 0), hv0, ofReal_mul]
  have hn1 : star (v 1) * ((d : ℂ) * v 1) = ((d * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_comm (star (v 1)) (v 1), hv1, ofReal_mul]
  have hcross : star (v 1) * (star b * v 0) = star (star (v 0) * (b * v 1)) := by
    rw [star_mul, star_mul, star_star]; ring
  have hsplit : star (v 0) * ((a : ℂ) * v 0 + b * v 1) +
      star (v 1) * (star b * v 0 + (d : ℂ) * v 1) =
      ((a * ‖v 0‖ ^ 2 : ℝ) : ℂ) + (star (v 0) * (b * v 1) +
        star (star (v 0) * (b * v 1))) + ((d * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hn0, ← hn1, ← hcross]; ring
  rw [hsplit, add_re, add_re, ofReal_re, ofReal_re, add_re, RCLike.star_def, conj_re]; ring

theorem isPositive_mkFin2Op_of {a d : ℝ} {b : ℂ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : ‖b‖ ^ 2 ≤ a * d) : (mkFin2Op (a : ℂ) b (star b) (d : ℂ)).IsPositive := by
  refine ⟨isSelfAdjoint_mkFin2Op_of.isSymmetric, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← inner_conj_symm,
    conj_re, inner_mkFin2Op_self_re]
  have hre : -(‖v 0‖ * ‖b‖ * ‖v 1‖) ≤ (star (v 0) * (b * v 1)).re := by
    have h1 : (-(star (v 0) * (b * v 1))).re ≤ ‖-(star (v 0) * (b * v 1))‖ := re_le_norm _
    rw [neg_re, norm_neg, norm_mul, norm_mul, norm_star, ← mul_assoc ‖v 0‖ ‖b‖ ‖v 1‖] at h1
    linarith
  have hlow : a * ‖v 0‖ ^ 2 - 2 * ‖v 0‖ * ‖b‖ * ‖v 1‖ + d * ‖v 1‖ ^ 2 ≤
      a * ‖v 0‖ ^ 2 + 2 * (star (v 0) * (b * v 1)).re + d * ‖v 1‖ ^ 2 := by linarith
  have hquad : 0 ≤ a * ‖v 0‖ ^ 2 - 2 * ‖v 0‖ * ‖b‖ * ‖v 1‖ + d * ‖v 1‖ ^ 2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb0 : ‖b‖ = 0 := by nlinarith [norm_nonneg b]
      rw [hb0]; nlinarith [sq_nonneg ‖v 1‖]
    · have hprod : 0 ≤ a * (a * ‖v 0‖ ^ 2 - 2 * ‖v 0‖ * ‖b‖ * ‖v 1‖ + d * ‖v 1‖ ^ 2) := by
        nlinarith [sq_nonneg (a * ‖v 0‖ - ‖b‖ * ‖v 1‖), sq_nonneg ‖v 1‖]
      exact nonneg_of_mul_nonneg_right hprod ha_pos
  exact hquad.trans hlow

theorem isPositive_mkFin2Op_real {a d : ℝ} {b c : ℂ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hc : c = star b) (hdet : ‖b‖ ^ 2 ≤ a * d) :
    (mkFin2Op (a : ℂ) b c (d : ℂ)).IsPositive := by
  subst hc; exact isPositive_mkFin2Op_of ha hd hdet

end Fin2MatrixAPI

/-! ### 2. Unfactored KKT Omitted `^\top` on `p⁰` -/

section UnfactoredKKTCounterexamples

/-- Hermitian positive-definite operator `p⁰ = [[3, i], [-i, 3]]` on `HVec (Fin 2)`. -/
def cexUnfP0 : HOp (Fin 2) := mkFin2Op 3 I (-I) 3

theorem cexUnfP0_def : cexUnfP0 = mkFin2Op 3 I (-I) 3 := by rfl

/-- Exact inverse `(p⁰)⁻¹ = (1 / 8) • [[3, -i], [i, 3]]` of `cexUnfP0`. -/
def cexUnfP0Inv : HOp (Fin 2) := (1 / 8 : ℂ) • mkFin2Op 3 (-I) I 3

theorem cexUnfP0Inv_def : cexUnfP0Inv = (1 / 8 : ℂ) • mkFin2Op 3 (-I) I 3 := by rfl

/-- Positive weight operator `B₁ = diag(2, 1)` on `HVec (Fin 2)`. -/
def cexUnfB1 : HOp (Fin 2) := mkFin2Op 2 0 0 1

theorem cexUnfB1_def : cexUnfB1 = mkFin2Op 2 0 0 1 := by rfl

private lemma cexUnfP0_sa_inv :
    IsSelfAdjoint cexUnfP0 ∧ cexUnfP0.IsPositive ∧
      cexUnfP0Inv ∘L cexUnfP0 = 1 ∧ cexUnfP0 ∘L cexUnfP0Inv = 1 := by
  have hsa : IsSelfAdjoint cexUnfP0 := by
    rw [cexUnfP0_def, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show -I = star I by simp]
    exact isSelfAdjoint_mkFin2Op_of
  have hpos : cexUnfP0.IsPositive := by
    rw [cexUnfP0_def, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]
    exact isPositive_mkFin2Op_real (a := 3) (d := 3) (b := I) (c := -I)
      (by norm_num) (by norm_num) (by simp) (by simp; norm_num)
  have hL : cexUnfP0Inv ∘L cexUnfP0 = 1 := by
    rw [cexUnfP0Inv_def, cexUnfP0_def, ContinuousLinearMap.smul_comp, mkFin2Op_comp, mkFin2Op_smul,
      mkFin2Op_one]
    congr 1 <;> ring_nf <;> norm_num [I_sq]
  have hR : cexUnfP0 ∘L cexUnfP0Inv = 1 := by
    rw [cexUnfP0Inv_def, cexUnfP0_def, ContinuousLinearMap.comp_smul, mkFin2Op_comp, mkFin2Op_smul,
      mkFin2Op_one]
    congr 1 <;> ring_nf <;> norm_num [I_sq]
  exact ⟨hsa, hpos, hL, hR⟩

private lemma cex_u_eq (C : HVec (Fin 2)) (hC : C = transposeOp cexUnfP0 (stdBasis 0)) :
    ((1 : ℝ)⁻¹ : ℂ) • transposeOp cexUnfP0Inv C = stdBasis 0 := by
  rw [hC, show ((1 : ℝ)⁻¹ : ℂ) = 1 by norm_num, one_smul, ← ContinuousLinearMap.comp_apply,
    ← transposeOp_comp, cexUnfP0_sa_inv.2.2.2, transposeOp_one, one_apply_eq_self]

/-- First-class unfactored KKT counterexample (`main.tex` L1478–1492, L1872–1889):
with `p⁰ = [[3, i], [-i, 3]]` (`w = 1`), the transpose-repaired equivalence
`eq_rankOne_unfactored_iff` holds, whereas omitting `^\top` on `p⁰` fails strictly (`-3i ≠ 3i`). -/
theorem cex_unfactored_k1_repaired_vs_omitted_transpose :
    let C : HVec (Fin 2) := (3 : ℂ) • stdBasis 0 + I • stdBasis 1
    let K : HOp (Fin 2) := rankOne ℂ (conjVec (stdBasis 0)) (conjVec (stdBasis 0))
    let u := ((1 : ℝ)⁻¹ : ℂ) • transposeOp cexUnfP0Inv C
    IsSelfAdjoint cexUnfP0 ∧ cexUnfP0.IsPositive ∧
      cexUnfP0Inv ∘L cexUnfP0 = 1 ∧ cexUnfP0 ∘L cexUnfP0Inv = 1 ∧
      u = stdBasis 0 ∧
      rankOne ℂ (conjVec u) (conjVec u) = K ∧
      rankOne ℂ C C =
        transposeOp ((1 : ℂ) • cexUnfP0) ∘L transposeOp K ∘L transposeOp ((1 : ℂ) • cexUnfP0) ∧
      rankOne ℂ C C ≠ ((1 : ℂ) • cexUnfP0) ∘L transposeOp K ∘L ((1 : ℂ) • cexUnfP0) := by
  intro C K u
  have hC : C = transposeOp cexUnfP0 (stdBasis 0) := by
    rw [cexUnfP0_def, transposeOp_mkFin2Op, mkFin2Op_apply, stdBasis_self,
      stdBasis_ne fin2_ne_10, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero]
  have hu : u = stdBasis 0 := cex_u_eq C hC
  have hlhs : rankOne ℂ (conjVec u) (conjVec u) = K := by rw [hu]
  have hrep : rankOne ℂ C C = transposeOp ((1 : ℂ) • cexUnfP0) ∘L transposeOp K ∘L
      transposeOp ((1 : ℂ) • cexUnfP0) :=
    (eq_rankOne_unfactored_iff (w := 1) one_ne_zero cexUnfP0_sa_inv.1 cexUnfP0_sa_inv.2.2.1
      cexUnfP0_sa_inv.2.2.2 C).mp hlhs
  have hKt : transposeOp K = mkFin2Op 1 0 0 0 := by
    refine ext_of_opEntry_fin2 fun i j ↦ ?_
    rw [opEntry_transposeOp]; fin_cases i <;> fin_cases j <;> simp [K, stdBasis_ne fin2_ne_10]
  have hneq : rankOne ℂ C C ≠
      ((1 : ℂ) • cexUnfP0) ∘L transposeOp K ∘L ((1 : ℂ) • cexUnfP0) := by
    intro heq
    have h01 := congrArg (fun M ↦ opEntry M 0 1) heq
    rw [opEntry_rankOne, one_smul, hKt, cexUnfP0_def, mkFin2Op_comp, mkFin2Op_comp,
      opEntry_mkFin2Op] at h01
    have hL : C 0 * star (C 1) = -3 * I := by
      simp only [C, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        stdBasis_self, stdBasis_ne fin2_ne_01, stdBasis_ne fin2_ne_10, mul_one, mul_zero,
        add_zero, zero_add, Complex.star_def, Complex.conj_I]
      ring
    rw [hL] at h01
    have him := congrArg Complex.im h01
    norm_num at him
  exact ⟨cexUnfP0_sa_inv.1, cexUnfP0_sa_inv.2.1, cexUnfP0_sa_inv.2.2.1, cexUnfP0_sa_inv.2.2.2,
    hu, hlhs, hrep, hneq⟩

/-- Fourth-class unfactored KKT counterexample (`main.tex` L1590–1629, L2001–2023):
with `p⁰ = [[3, i], [-i, 3]]`, `B₁ = diag(2, 1)`, `c = 1 / 2`, and `f₀ = mkFin2Op 1 0 0 0`,
repaired `loewnerLe_rankOne_unfactored_smul_iff` and complementary slackness hold, while omitting
`^\top` on `p⁰` fails `LoewnerLe` (`6 - 16 = -10 < 0` at `v = e₀ + i e₁`). -/
theorem cex_unfactored_k4_repaired_vs_omitted_transpose :
    let C : HVec (Fin 2) := (3 : ℂ) • stdBasis 0 + I • stdBasis 1
    let c : ℝ := 1 / 2
    let f0 : HOp (Fin 2) := mkFin2Op 1 0 0 0
    let u := ((1 : ℝ)⁻¹ : ℂ) • transposeOp cexUnfP0Inv C
    cexUnfB1.IsPositive ∧ f0.IsPositive ∧
      LoewnerLe (rankOne ℂ (conjVec u) (conjVec u)) ((c : ℂ) • cexUnfB1) ∧
      ((c : ℂ) • cexUnfB1 - rankOne ℂ (conjVec u) (conjVec u)) ∘L f0 = 0 ∧
      LoewnerLe (rankOne ℂ C C) ((c : ℂ) • (transposeOp ((1 : ℂ) • cexUnfP0) ∘L
        transposeOp cexUnfB1 ∘L transposeOp ((1 : ℂ) • cexUnfP0))) ∧
      ¬ LoewnerLe (rankOne ℂ C C) ((c : ℂ) • (((1 : ℂ) • cexUnfP0) ∘L
        transposeOp cexUnfB1 ∘L ((1 : ℂ) • cexUnfP0))) := by
  intro C c f0 u
  have hB1 : cexUnfB1.IsPositive := by
    rw [cexUnfB1_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num]
    exact isPositive_mkFin2Op_real (a := 2) (d := 1) (b := 0) (c := 0)
      (by norm_num) (by norm_num) (by simp) (by norm_num)
  have hf0 : f0.IsPositive := by
    dsimp only [f0]; rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num]
    exact isPositive_mkFin2Op_real (a := 1) (d := 0) (b := 0) (c := 0)
      (by norm_num) le_rfl (by simp) (by norm_num)
  have hC : C = transposeOp cexUnfP0 (stdBasis 0) := by
    rw [cexUnfP0_def, transposeOp_mkFin2Op, mkFin2Op_apply, stdBasis_self,
      stdBasis_ne fin2_ne_10, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero]
  have hu : u = stdBasis 0 := cex_u_eq C hC
  have hrank : rankOne ℂ (conjVec u) (conjVec u) = mkFin2Op 1 0 0 0 := by
    refine ext_of_opEntry_fin2 fun i j ↦ ?_
    rw [hu, conjVec_stdBasis, opEntry_rankOne]
    fin_cases i <;> fin_cases j <;> simp [stdBasis_ne fin2_ne_10]
  have hdiff : (c : ℂ) • cexUnfB1 - rankOne ℂ (conjVec u) (conjVec u) =
      mkFin2Op 0 0 0 ((1 / 2 : ℝ) : ℂ) := by
    rw [cexUnfB1_def, hrank, mkFin2Op_smul, mkFin2Op_sub]
    congr 1 <;> norm_num [c]
  have hloew : LoewnerLe (rankOne ℂ (conjVec u) (conjVec u)) ((c : ℂ) • cexUnfB1) := by
    rw [loewnerLe_iff, hdiff, show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num]
    exact isPositive_mkFin2Op_real (a := 0) (d := 1 / 2) (b := 0) (c := 0)
      le_rfl (by norm_num) (by simp) (by norm_num)
  have hcs : ((c : ℂ) • cexUnfB1 - rankOne ℂ (conjVec u) (conjVec u)) ∘L f0 = 0 := by
    rw [hdiff]; dsimp only [f0]; rw [mkFin2Op_comp]
    refine ext_of_opEntry_fin2 fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp
  have hrep : LoewnerLe (rankOne ℂ C C) ((c : ℂ) • (transposeOp ((1 : ℂ) • cexUnfP0) ∘L
      transposeOp cexUnfB1 ∘L transposeOp ((1 : ℂ) • cexUnfP0))) :=
    (loewnerLe_rankOne_unfactored_smul_iff (w := 1) (c := c) one_ne_zero cexUnfP0_sa_inv.1
      cexUnfP0_sa_inv.2.2.1 hB1.isSelfAdjoint C).mp hloew
  have hfail : ¬ LoewnerLe (rankOne ℂ C C) ((c : ℂ) • (((1 : ℂ) • cexUnfP0) ∘L
      transposeOp cexUnfB1 ∘L ((1 : ℂ) • cexUnfP0))) := by
    intro hle
    let v : HVec (Fin 2) := stdBasis 0 + I • stdBasis 1
    have hp := (loewnerLe_iff.mp hle).re_inner_nonneg_right v
    have hv0 : v 0 = 1 := by
      simp only [v, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        stdBasis_self, stdBasis_ne fin2_ne_01, mul_zero, add_zero]
    have hv1 : v 1 = I := by
      simp only [v, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        stdBasis_self, stdBasis_ne fin2_ne_10, mul_one, zero_add]
    have hM_val : (((c : ℂ) • (((1 : ℂ) • cexUnfP0) ∘L transposeOp cexUnfB1 ∘L
        ((1 : ℂ) • cexUnfP0))) v) = (5 : ℂ) • stdBasis 0 + I • stdBasis 1 := by
      rw [one_smul, cexUnfB1_def, cexUnfP0_def, transposeOp_mkFin2Op, mkFin2Op_comp, mkFin2Op_comp,
        mkFin2Op_smul, mkFin2Op_apply, hv0, hv1]
      congr 1 <;> congr 1 <;> (dsimp only [c]; push_cast; ring_nf; norm_num [I_sq])
    have hR_val : rankOne ℂ C C v = (4 : ℂ) • C := by
      rw [rankOne_apply]; congr 1
      rw [inner_fin2_eq]
      have hC0 : C 0 = 3 := by
        simp only [C, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          stdBasis_self, stdBasis_ne fin2_ne_01, mul_one, mul_zero, add_zero]
      have hC1 : C 1 = I := by
        simp only [C, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          stdBasis_self, stdBasis_ne fin2_ne_10, mul_zero, mul_one, zero_add]
      rw [hv0, hv1, hC0, hC1]; norm_num [I_sq]
    have hinner : inner ℂ v (((c : ℂ) • (((1 : ℂ) • cexUnfP0) ∘L transposeOp cexUnfB1 ∘L
        ((1 : ℂ) • cexUnfP0)) - rankOne ℂ C C) v) = -10 := by
      rw [sub_apply, inner_sub_right, hM_val, hR_val, inner_fin2_eq, inner_fin2_eq]
      simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        v, C, stdBasis_self, stdBasis_ne fin2_ne_01, stdBasis_ne fin2_ne_10, mul_one, mul_zero,
        add_zero, zero_add, Complex.star_def, Complex.conj_I, map_one]
      ring_nf; norm_num [I_sq]
    rw [RCLike.re_to_complex, hinner] at hp
    norm_num at hp
  exact ⟨hB1, hf0, hloew, hcs, hrep, hfail⟩

end UnfactoredKKTCounterexamples

/-! ### 3. Second-Class `k = 2` Rank-One LHS vs Scalar RHS Counterexamples -/

section SecondClassCounterexamples

/-- No rank-one operator on `HVec (Fin 2)` can equal a nonzero scalar multiple of the identity. -/
theorem cex_rankOne_ne_scalar_fin2 (u : HVec (Fin 2)) {c : ℂ} (hc : c ≠ 0) :
    rankOne ℂ u u ≠ c • (1 : HOp (Fin 2)) := by
  intro heq
  by_cases hu : u = 0
  · subst hu
    have h0 := congrArg (fun T : HOp (Fin 2) ↦ T (stdBasis 0)) heq
    rw [rankOne_apply, inner_zero_left, zero_smul, smul_apply, one_apply_eq_self] at h0
    have h0' := congrArg (fun v : HVec (Fin 2) ↦ v 0) h0
    simp only [lp.coeFn_zero, lp.coeFn_smul, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      stdBasis_self, mul_one] at h0'
    exact hc h0'.symm
  · let w : HVec (Fin 2) := (-(star (u 1))) • stdBasis 0 + star (u 0) • stdBasis 1
    have hw_orth : inner ℂ u w = 0 := by
      rw [inner_fin2_eq]
      simp only [w, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        stdBasis_self, stdBasis_ne fin2_ne_01, stdBasis_ne fin2_ne_10, mul_one, mul_zero,
        add_zero, zero_add]
      ring
    have hw_eval := congrArg (fun T : HOp (Fin 2) ↦ T w) heq
    rw [rankOne_apply, hw_orth, zero_smul, smul_apply, one_apply_eq_self] at hw_eval
    have hw_zero : w = 0 := (smul_eq_zero.mp hw_eval.symm).resolve_left hc
    apply hu; ext i; fin_cases i
    · have hw1 := congrArg (fun v : HVec (Fin 2) ↦ v 1) hw_zero
      simp only [w, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, stdBasis_self, stdBasis_ne fin2_ne_10, mul_zero, zero_add,
        mul_one] at hw1
      exact star_eq_zero.mp hw1
    · have hw0 := congrArg (fun v : HVec (Fin 2) ↦ v 0) hw_zero
      simp only [w, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, stdBasis_self, stdBasis_ne fin2_ne_01, mul_one, mul_zero,
        add_zero, neg_eq_zero] at hw0
      exact star_eq_zero.mp hw0

/-- On `HVec (Fin 2)`, no rank-one operator can equal `c • (Θᵀ ∘L \overline{Θ})` whenever
`Θ` has a right inverse and `c ≠ 0` (`\eqref{eq_4_2f_fact_e_n_c}`–`\eqref{eq_5_2g_fact_e_n_c}`,
`\eqref{eq_5_2f_fact_e_n_c}`–`\eqref{eq_4_2g_fact_e_n_c}`). -/
theorem cex_rankOne_ne_conj_scalar_fin2 (r : HVec (Fin 2)) {Θ Ψ : HOp (Fin 2)} {c : ℂ}
    (hinv : Θ ∘L Ψ = 1) (hc : c ≠ 0) :
    rankOne ℂ r r ≠ c • (transposeOp Θ ∘L conjOp Θ) := by
  intro heq
  let B := transposeOp Ψ
  have hBA : B ∘L transposeOp Θ = 1 := by
    dsimp only [B]; rw [← transposeOp_comp, hinv, transposeOp_one]
  have hAB_adj : conjOp Θ ∘L B.adjoint = 1 := by
    dsimp only [B]; rw [adjoint_transposeOp, ← conjOp_comp, hinv, conjOp_one]
  have hconj := congrArg (fun M : HOp (Fin 2) ↦ (B ∘L M) ∘L B.adjoint) heq
  have hL : (B ∘L rankOne ℂ r r) ∘L B.adjoint = rankOne ℂ (B r) (B r) := by
    rw [comp_rankOne, rankOne_comp, ContinuousLinearMap.adjoint_adjoint]
  have hR : (B ∘L (c • (transposeOp Θ ∘L conjOp Θ))) ∘L B.adjoint = c • (1 : HOp (Fin 2)) := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ← ContinuousLinearMap.comp_assoc B, hBA, clm_one_comp, hAB_adj]
  rw [hL, hR] at hconj
  exact cex_rankOne_ne_scalar_fin2 (B r) hc hconj

/-- Constant rank-one signal density `f₀(ω) = e₀ ⊗ e₀` for the `D_0^2` counterexample. -/
def cexD02F0 (_ : ℝ) : HOp (Fin 2) := rankOne ℂ (stdBasis 0) (stdBasis 0)

theorem cexD02F0_def (ω : ℝ) : cexD02F0 ω = rankOne ℂ (stdBasis 0) (stdBasis 0) := by rfl

/-- Constant identity noise density `g₀(ω) = 1` for the `D_0^2` counterexample. -/
def cexD02G0 (_ : ℝ) : HOp (Fin 2) := 1

theorem cexD02G0_def (ω : ℝ) : cexD02G0 ω = 1 := by rfl

/-- Normalized trace-moment bound `p = (2π)⁻¹ ∫_{-π}^π incWeight 1 1 ω dω` for `D_0^2`. -/
def cexD02P : ℝ := (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight 1 1 ω

theorem cexD02P_def :
    cexD02P = (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight 1 1 ω := by rfl

private lemma incWeight_one_one_le_one (ω : ℝ) : incWeight 1 1 ω ≤ 1 := by
  by_cases hω : ω = 0
  · subst hω; simp [incWeight_def]
  · have hden : ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 = 4 * Real.sin (ω / 2) ^ 2 := by
      have heq : (1 : ℂ) - cexp (I * ω) =
          ((1 - Real.cos ω : ℝ) : ℂ) + ((-Real.sin ω : ℝ) : ℂ) * I := by
        rw [mul_comm I, exp_mul_I]; push_cast; ring
      have hsq : ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 = 2 * (1 - Real.cos ω) := by
        rw [← normSq_eq_norm_sq, heq, normSq_add_mul_I]; nlinarith [Real.cos_sq_add_sin_sq ω]
      have hcos : Real.cos ω = 1 - 2 * Real.sin (ω / 2) ^ 2 := by
        have h := Real.cos_two_mul (ω / 2)
        rw [show 2 * (ω / 2) = ω by ring, Real.cos_sq'] at h; linarith
      rw [hsq, hcos]; ring
    have hsin : Real.sin (ω / 2) ^ 2 ≤ (ω / 2) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := ω / 2)
      rw [← sq_abs (Real.sin (ω / 2)), ← sq_abs (ω / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [incWeight_def, Nat.cast_one, mul_one, mul_one, hden]
    exact (div_le_one (sq_pos_of_ne_zero hω)).mpr (by linarith)

private lemma intervalIntegrable_incWeight_one_one :
    IntervalIntegrable (incWeight 1 1) volume (-Real.pi) Real.pi := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
  have hm : Measurable (fun ω ↦ incWeight 1 1 ω) := by
    simp only [incWeight_def]; fun_prop
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (incWeight_nonneg 1 1 ω)]
  exact incWeight_one_one_le_one ω

/-- Concrete `D_0^2` (`d = 1`, `τ = 1`) witness on `HVec (Fin 2)`: `f₀ = e₀ ⊗ e₀ ∈ classD0_2 1 1 p`
satisfies KKT optimality (`optimality_D0_2`) and complementary slackness at `u_f = e₀`, `α_f = 1`,
while the printed Eq. `(4_2f)` / `(5_2g)` RHS `((α_f^2) • (w(ω) (f₀(ω) + ω² g₀(ω)))²)` is
invertible a.e. and therefore cannot equal ANY rank-one operator `rankOne ℂ v v`. -/
theorem cex_d0_2_optimal_and_rankOne_ne_printed_rhs :
    let u_f : ℝ → HVec (Fin 2) := fun _ ↦ stdBasis 0
    let α_f : ℝ := 1
    cexD02F0 ∈ classD0_2 1 1 cexD02P ∧
      (∀ f ∈ classD0_2 1 1 cexD02P,
        IntervalIntegrable (fun ω ↦ incWeight 1 1 ω *
          (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi →
        linearErrorF (incWeight 1 1) u_f f ≤ linearErrorF (incWeight 1 1) u_f cexD02F0) ∧
      (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (((α_f ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) -
          rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L cexD02F0 ω = 0) ∧
      (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ v : HVec (Fin 2),
        rankOne ℂ v v ≠ ((α_f ^ 2 : ℝ) : ℂ) •
          (((incWeight 1 1 ω : ℂ) • combinedDensity 1 cexD02F0 cexD02G0 ω) ^ 2)) := by
  intro u_f α_f
  have htr_eq : ∀ ω, opTrace (cexD02F0 ω) = 1 := fun ω ↦ by
    rw [opTrace_def, tsum_fintype, Fin.sum_univ_two, cexD02F0_def]
    simp [opEntry_rankOne, stdBasis_ne fin2_ne_10]
  have hf0_mem : cexD02F0 ∈ classD0_2 1 1 cexD02P := by
    rw [mem_classD0_2_iff]
    refine ⟨Eventually.of_forall fun ω ↦ ⟨rankOne_self_isPositive (stdBasis 0),
        hasFiniteTrace_of_finite _⟩, ?_, ?_⟩
    · simp_rw [htr_eq, mul_one]; exact intervalIntegrable_incWeight_one_one
    · simp_rw [htr_eq, mul_one]; rw [cexD02P_def]
  have hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (((α_f ^ 2 : ℝ) : ℂ) • 1) :=
    Eventually.of_forall fun ω ↦ by
      rw [loewnerLe_iff]
      have hdiff : ((α_f ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) -
          rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω)) = mkFin2Op 0 0 0 1 := by
        refine ext_of_opEntry_fin2 fun i j ↦ ?_
        rw [opEntry_sub, opEntry_smul, opEntry_rankOne_conjVec]
        fin_cases i <;> fin_cases j <;> simp [α_f, u_f, opEntry_one, stdBasis_ne fin2_ne_10]
      rw [hdiff, show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
        show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num]
      exact isPositive_mkFin2Op_real (a := 0) (d := 1) (b := 0) (c := 0)
        le_rfl (by norm_num) (by simp) (by norm_num)
  have hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (((α_f ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) -
        rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L cexD02F0 ω = 0 :=
    Eventually.of_forall fun ω ↦ by
      refine ext_of_opEntry_fin2 fun i j ↦ ?_
      rw [opEntry_comp_fin2, opEntry_sub, opEntry_smul, opEntry_sub, opEntry_smul,
        opEntry_rankOne_conjVec, cexD02F0_def]
      fin_cases i <;> fin_cases j <;> simp [α_f, u_f, opEntry_one, stdBasis_ne fin2_ne_10]
  have hae_neq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ v : HVec (Fin 2),
      rankOne ℂ v v ≠ ((α_f ^ 2 : ℝ) : ℂ) •
        (((incWeight 1 1 ω : ℂ) • combinedDensity 1 cexD02F0 cexD02G0 ω) ^ 2) := by
    filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩ v heq
    have hw : (incWeight 1 1 ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr (incWeight_ne_zero hω hexp)
    have hM_eq : (incWeight 1 1 ω : ℂ) • combinedDensity 1 cexD02F0 cexD02G0 ω =
        mkFin2Op ((incWeight 1 1 ω : ℂ) * (1 + (ω : ℂ) ^ 2)) 0 0
          ((incWeight 1 1 ω : ℂ) * (ω : ℂ) ^ 2) := by
      rw [combinedDensity_def, cexD02F0_def, cexD02G0_def, mkFin2Op_one, mkFin2Op_smul,
        show rankOne ℂ (stdBasis 0) (stdBasis 0) = mkFin2Op 1 0 0 0 from
          ext_of_opEntry_fin2 fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [stdBasis_ne fin2_ne_10],
        mkFin2Op_add, mkFin2Op_smul]
      congr 1 <;> simp
    have hM2_eq : ((α_f ^ 2 : ℝ) : ℂ) •
        (((incWeight 1 1 ω : ℂ) • combinedDensity 1 cexD02F0 cexD02G0 ω) ^ 2) =
        mkFin2Op (((incWeight 1 1 ω : ℂ) * (1 + (ω : ℂ) ^ 2)) ^ 2) 0 0
          (((incWeight 1 1 ω : ℂ) * (ω : ℂ) ^ 2) ^ 2) := by
      rw [show ((α_f ^ 2 : ℝ) : ℂ) = 1 by simp [α_f], one_smul, sq, hM_eq]
      change mkFin2Op _ 0 0 _ ∘L mkFin2Op _ 0 0 _ = _
      rw [mkFin2Op_comp]
      congr 1 <;> ring
    rw [hM2_eq] at heq
    have h01 := congrArg (fun M ↦ opEntry M 0 1) heq
    have h00 := congrArg (fun M ↦ opEntry M 0 0) heq
    have h11 := congrArg (fun M ↦ opEntry M 1 1) heq
    simp only [opEntry_rankOne, opEntry_mkFin2Op, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      at h01 h00 h11
    have hw2_ne : ((incWeight 1 1 ω : ℂ) * (ω : ℂ) ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero hw (pow_ne_zero 2 (ofReal_ne_zero.mpr hω)))
    have h1w2_ne : ((incWeight 1 1 ω : ℂ) * (1 + (ω : ℂ) ^ 2)) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (mul_ne_zero hw ?_)
      exact_mod_cast (by positivity : (1 + ω ^ 2 : ℝ) ≠ 0)
    rcases mul_eq_zero.mp h01 with hv0 | hv1
    · rw [hv0, zero_mul] at h00; exact h1w2_ne h00.symm
    · rw [star_eq_zero.mp hv1, zero_mul] at h11; exact hw2_ne h11.symm
  exact ⟨hf0_mem, fun f hf hf_int ↦ optimality_D0_2 α_f hf0_mem hf hloew hcs hf_int, hcs, hae_neq⟩

end SecondClassCounterexamples

/-! ### 4. Factored `k = 4` Omitted `^\top` on `B₁, B₂` Counterexample -/

section FactoredK4Counterexample

/-- Hermitian positive-definite weight operator `B = [[2, i], [-i, 2]]` on `HVec (Fin 2)`. -/
def cexFactB : HOp (Fin 2) := mkFin2Op 2 I (-I) 2

theorem cexFactB_def : cexFactB = mkFin2Op 2 I (-I) 2 := by rfl

/-- Constant residual target `r₀ = e₀ + i e₁` on `HVec (Fin 2)`. -/
def cexFactR0 : HVec (Fin 2) := stdBasis 0 + I • stdBasis 1

theorem cexFactR0_def : cexFactR0 = stdBasis 0 + I • stdBasis 1 := by rfl

/-- Frequency-dependent factored residual `r(ω) = (5 + e^{-iω}) • r₀`. -/
def cexFactR (ω : ℝ) : HVec (Fin 2) := ((5 : ℂ) + cexp (-I * ω)) • cexFactR0

theorem cexFactR_def (ω : ℝ) : cexFactR ω = ((5 : ℂ) + cexp (-I * ω)) • cexFactR0 := by rfl

private lemma norm_one_fin2 : ‖(1 : HOp (Fin 2))‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
    (by simpa [norm_stdBasis] using (1 : HOp (Fin 2)).le_opNorm (stdBasis 0))

private lemma cexTheta_add_two (m : ℕ) : cexTheta (m + 2) = 0 := by rw [cexTheta_def]

private lemma cexTheta_sum : Summable fun k ↦ ‖cexTheta k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexTheta_add_two, norm_zero]

private lemma cexPsi_sum : Summable fun k ↦ ‖cexPsi k‖ := by
  have heq : (fun k : ℕ ↦ ‖cexPsi k‖) = fun k ↦ ((1 / 5 : ℝ) ^ k) * (1 / 5 : ℝ) :=
    funext fun k ↦ by
      rw [cexPsi_def, norm_smul, norm_one_fin2, mul_one, norm_mul, norm_pow,
        show ‖(-1 / 5 : ℂ)‖ = 1 / 5 by norm_num, show ‖(1 / 5 : ℂ)‖ = 1 / 5 by norm_num]
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 5 : ℝ) < 1)).mul_right _

private lemma cex_psi_theta_conv (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), cexPsi r ∘L cexTheta (n - r) = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [cexPsi_def, cexTheta_def, ContinuousLinearMap.smul_comp, clm_comp_one, smul_smul]
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m + 1 - r)
      rw [ht, cexTheta_add_two, ContinuousLinearMap.comp_zero]), zero_add]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, show m + 1 - m = 1 by omega,
      cexPsi_def, cexTheta_def, clm_comp_one, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, smul_smul]
    rw [clm_add_smul,
      show ((-1 / 5 : ℂ) ^ m * (1 / 5) + 5 * ((-1 / 5 : ℂ) ^ (m + 1) * (1 / 5))) = 0 by
        rw [pow_succ]; ring]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]; ext1 v; simp

private lemma cex_theta_psi_conv (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), cexTheta r ∘L cexPsi (n - r) = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [cexPsi_def, cexTheta_def, clm_comp_one, smul_smul]
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ ↦ by
      rw [cexTheta_add_two, ContinuousLinearMap.zero_comp]), zero_add]
    simp only [Nat.sub_zero, show m + 1 - (0 + 1) = m by omega, cexPsi_def, cexTheta_def,
      clm_one_comp, ContinuousLinearMap.smul_comp, smul_smul]
    rw [clm_add_smul,
      show ((-1 / 5 : ℂ) ^ m * (1 / 5) + (5 : ℂ) * ((-1 / 5 : ℂ) ^ (m + 1) * (1 / 5))) = 0 by
        rw [pow_succ]; ring]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]; ext1 v; simp

private lemma cex_causalSeries_theta_eq (ω : ℝ) :
    causalSeries cexTheta ω = ((5 : ℂ) + cexp (-I * ω)) • (1 : HOp (Fin 2)) := by
  rw [causalSeries_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexTheta_add_two]; ext1 v; simp]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, exp_zero, one_smul, Nat.cast_one, mul_one,
    cexTheta_def]
  rw [clm_add_smul, neg_mul]

private lemma cex_causalSeries_psi_eq (ω : ℝ) :
    causalSeries cexPsi ω = (((5 : ℂ) + cexp (-I * ω))⁻¹) • (1 : HOp (Fin 2)) := by
  have h5 : (5 : ℂ) + cexp (-I * ω) ≠ 0 := by
    have hnorm : 4 ≤ ‖(5 : ℂ) + cexp (-I * ω)‖ := by
      have h1 : ‖cexp (-I * ω)‖ = 1 := by
        rw [show -I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
      have hrev := norm_sub_norm_le (5 : ℂ) (-cexp (-I * ω))
      rw [sub_neg_eq_add, norm_neg, h1, show ‖(5 : ℂ)‖ = 5 by norm_num] at hrev; linarith
    exact norm_ne_zero_iff.mp (by linarith)
  have hcomp : causalSeries cexPsi ω ∘L causalSeries cexTheta ω = 1 :=
    causalSeries_comp_eq_one cexPsi_sum cexTheta_sum cex_psi_theta_conv ω
  rw [cex_causalSeries_theta_eq, ContinuousLinearMap.comp_smul, clm_comp_one] at hcomp
  have hs := congrArg (((5 : ℂ) + cexp (-I * ω))⁻¹ • ·) hcomp
  rwa [smul_smul, inv_mul_cancel₀ h5, one_smul] at hs

/-- Fourth-class factored KKT counterexample (`main.tex` L1741–1764, L2136–2160):
with `B = [[2, i], [-i, 2]]`, `r(ω) = (5 + e^{-iω}) (e₀ + i e₁)`, `c = 2 / 3`, and
`Θ(e^{-iω}) = (5 + e^{-iω}) • 1`, the transpose-repaired factored equivalence
`loewnerLe_rankOne_factored_smul_iff` (and complementary slackness at
`f₀ = conjVec r₀ ⊗ conjVec r₀`) holds for every `ω : ℝ`, whereas omitting `^\top` on `B` fails
`LoewnerLe` (`4 / 3 < 4` pointwise, scaled by `‖5 + e^{-iω}‖² ≥ 16`) for every `ω : ℝ`. -/
theorem cex_factored_k4_repaired_vs_omitted_transpose :
    let c : ℝ := 2 / 3
    cexFactB.IsPositive ∧ IsSelfAdjoint cexFactB ∧
      (∀ ω : ℝ, transposeOp (causalSeries cexPsi ω) (cexFactR ω) = cexFactR0) ∧
      ((c : ℂ) • cexFactB - rankOne ℂ (conjVec cexFactR0) (conjVec cexFactR0)) ∘L
        rankOne ℂ (conjVec cexFactR0) (conjVec cexFactR0) = 0 ∧
      (∀ ω : ℝ, LoewnerLe (rankOne ℂ (cexFactR ω) (cexFactR ω)) ((c : ℂ) •
        (transposeOp (causalSeries cexTheta ω) ∘L transposeOp cexFactB ∘L
          conjOp (causalSeries cexTheta ω)))) ∧
      (∀ ω : ℝ, ¬ LoewnerLe (rankOne ℂ (cexFactR ω) (cexFactR ω)) ((c : ℂ) •
        (transposeOp (causalSeries cexTheta ω) ∘L cexFactB ∘L
          conjOp (causalSeries cexTheta ω)))) := by
  intro c
  have hB_pos : cexFactB.IsPositive := by
    rw [cexFactB_def, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    exact isPositive_mkFin2Op_real (a := 2) (d := 2) (b := I) (c := -I)
      (by norm_num) (by norm_num) (by simp) (by simp; norm_num)
  have hB_sa : IsSelfAdjoint cexFactB := hB_pos.isSelfAdjoint
  have hpsi_r : ∀ ω : ℝ, transposeOp (causalSeries cexPsi ω) (cexFactR ω) = cexFactR0 := by
    intro ω
    have h5 : (5 : ℂ) + cexp (-I * ω) ≠ 0 := by
      have h1 : ‖cexp (-I * ω)‖ = 1 := by
        rw [show -I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
      have hrev := norm_sub_norm_le (5 : ℂ) (-cexp (-I * ω))
      rw [sub_neg_eq_add, norm_neg, h1, show ‖(5 : ℂ)‖ = 5 by norm_num] at hrev
      exact norm_ne_zero_iff.mp (by linarith)
    rw [cex_causalSeries_psi_eq, transposeOp_smul, transposeOp_one, smul_apply,
      one_apply_eq_self, cexFactR_def, smul_smul, inv_mul_cancel₀ h5, one_smul]
  have hr0_0 : cexFactR0 0 = 1 := by
    simp only [cexFactR0_def, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, stdBasis_self, stdBasis_ne fin2_ne_01, mul_zero, add_zero]
  have hr0_1 : cexFactR0 1 = I := by
    simp only [cexFactR0_def, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, stdBasis_self, stdBasis_ne fin2_ne_10, mul_one, zero_add]
  have hrank0 : rankOne ℂ (conjVec cexFactR0) (conjVec cexFactR0) = mkFin2Op 1 I (-I) 1 := by
    refine ext_of_opEntry_fin2 fun i j ↦ ?_
    rw [opEntry_rankOne_conjVec]
    fin_cases i <;> fin_cases j
    · simp [hr0_0]
    · simp [hr0_0, hr0_1]
    · simp [hr0_0, hr0_1]
    · simp [hr0_1]
  have hdiff : (c : ℂ) • cexFactB - rankOne ℂ (conjVec cexFactR0) (conjVec cexFactR0) =
      mkFin2Op ((1 / 3 : ℝ) : ℂ) (-(1 / 3 : ℂ) * I) ((1 / 3 : ℂ) * I) ((1 / 3 : ℝ) : ℂ) := by
    rw [cexFactB_def, hrank0, mkFin2Op_smul, mkFin2Op_sub]
    congr 1 <;> norm_num [c] <;> ring
  have hloew0 : LoewnerLe (rankOne ℂ (conjVec cexFactR0) (conjVec cexFactR0))
      ((c : ℂ) • cexFactB) := by
    rw [loewnerLe_iff, hdiff]
    exact isPositive_mkFin2Op_real (a := 1 / 3) (d := 1 / 3) (b := -(1 / 3 : ℂ) * I)
      (c := (1 / 3 : ℂ) * I) (by norm_num) (by norm_num) (by simp [mul_comm]) (by simp; norm_num)
  have hcs : ((c : ℂ) • cexFactB - rankOne ℂ (conjVec cexFactR0) (conjVec cexFactR0)) ∘L
      rankOne ℂ (conjVec cexFactR0) (conjVec cexFactR0) = 0 := by
    rw [hdiff, hrank0, mkFin2Op_comp]
    refine ext_of_opEntry_fin2 fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> first | (simp; done) | (simp; ring_nf; norm_num [I_sq])
  have hrep : ∀ ω : ℝ, LoewnerLe (rankOne ℂ (cexFactR ω) (cexFactR ω)) ((c : ℂ) •
      (transposeOp (causalSeries cexTheta ω) ∘L transposeOp cexFactB ∘L
        conjOp (causalSeries cexTheta ω))) := fun ω ↦ by
    have hL := (loewnerLe_rankOne_factored_smul_iff (ω := ω) cexPsi_sum cexTheta_sum
      cex_psi_theta_conv cex_theta_psi_conv c hB_sa (cexFactR ω)).mp
      (by rwa [hpsi_r ω])
    exact hL
  have hfail : ∀ ω : ℝ, ¬ LoewnerLe (rankOne ℂ (cexFactR ω) (cexFactR ω)) ((c : ℂ) •
      (transposeOp (causalSeries cexTheta ω) ∘L cexFactB ∘L
        conjOp (causalSeries cexTheta ω))) := fun ω hle ↦ by
    have hp := (loewnerLe_iff.mp hle).re_inner_nonneg_right cexFactR0
    let z : ℂ := (5 : ℂ) + cexp (-I * ω)
    have hz_ge : 4 ≤ ‖z‖ := by
      have h1 : ‖cexp (-I * ω)‖ = 1 := by
        rw [show -I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
      have hrev := norm_sub_norm_le (5 : ℂ) (-cexp (-I * ω))
      rw [sub_neg_eq_add, norm_neg, h1, show ‖(5 : ℂ)‖ = 5 by norm_num] at hrev; linarith
    have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hz_ge)
    have hM_op : (c : ℂ) • (transposeOp (causalSeries cexTheta ω) ∘L cexFactB ∘L
        conjOp (causalSeries cexTheta ω)) =
        ((c * ‖z‖ ^ 2 : ℝ) : ℂ) • cexFactB := by
      rw [cex_causalSeries_theta_eq, transposeOp_smul, transposeOp_one, conjOp_smul, conjOp_one,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, clm_comp_one, clm_one_comp,
        smul_smul, smul_smul, RCLike.star_def, mul_assoc, mul_conj, normSq_eq_norm_sq]
      dsimp only [z]; push_cast; ring_nf
    have hBr0 : cexFactB cexFactR0 = cexFactR0 := by
      rw [cexFactB_def, cexFactR0_def, mkFin2Op_apply]
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        stdBasis_self, stdBasis_ne fin2_ne_01, stdBasis_ne fin2_ne_10, mul_one, mul_zero,
        add_zero, zero_add]
      congr 1 <;> ring_nf; norm_num [I_sq]
    have hr0_sq : inner ℂ cexFactR0 cexFactR0 = 2 := by
      rw [inner_fin2_eq, hr0_0, hr0_1]; norm_num
    have hR_op : rankOne ℂ (cexFactR ω) (cexFactR ω) cexFactR0 =
        ((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • cexFactR0 := by
      rw [cexFactR_def, rankOne_apply, inner_smul_left, hr0_sq, smul_smul,
        mul_right_comm, mul_comm ((starRingEnd ℂ) _) _, mul_conj, normSq_eq_norm_sq]
      dsimp only [z]; push_cast; ring_nf
    have hinner : inner ℂ cexFactR0 (((c : ℂ) • (transposeOp (causalSeries cexTheta ω) ∘L
        cexFactB ∘L conjOp (causalSeries cexTheta ω)) -
        rankOne ℂ (cexFactR ω) (cexFactR ω)) cexFactR0) =
        ((-(8 / 3) * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, inner_sub_right, hM_op, smul_apply, hBr0, hR_op,
        inner_smul_right, inner_smul_right, hr0_sq]
      push_cast; norm_num [c]; ring
    rw [RCLike.re_to_complex, hinner, ofReal_re] at hp
    linarith
  exact ⟨hB_pos, hB_sa, hpsi_r, hcs, hrep, hfail⟩

end FactoredK4Counterexample

/-! ### 5. Lemma 5.4 Printed Objective Discrepancy & Order Reversal -/

section Lemma54Counterexample

/-- Exact evaluation `repairedKnownGMse = 23` on the `FactoredSpectralMSE` data. -/
theorem cex_repairedKnownGMse_eq :
    repairedKnownGMse cexPsi cexPhi cexTheta cexB cexATau = 23 := by
  have heq := repairedAlgebraicMse_eq_phi_add_repairedKnownGMse
    cexPsi cexPhi cexTheta cexA cexB cexATau
  rw [cex_repairedAlgebraicMse_eq] at heq
  have h1 : (∑' n : ℕ, ‖phiTransposeAction cexPhi cexA n‖ ^ 2) = 1 := by
    have hphi : ∀ n : ℕ, phiTransposeAction cexPhi cexA n = if n = 0 then stdBasis 0 else 0 :=
      fun n ↦ by
        rw [phiTransposeAction_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [cexPhi_def]; simp]
        rw [Finset.sum_range_one, cexPhi_def, zero_add]
        cases n <;> simp [cexA_def]
    simp_rw [hphi]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn]),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), norm_stdBasis, one_pow]
  have h2 : (∑' m : ℕ, ‖phiTildeAction cexPhi cexA (m + 1)‖ ^ 2) = 0 := by
    have hphi : ∀ m : ℕ, phiTildeAction cexPhi cexA (m + 1) = 0 := fun m ↦ by
      rw [phiTildeAction_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [cexA_def]; simp]
      rw [Finset.sum_range_one, add_zero, cexPhi_def]; simp
    simp_rw [hphi, norm_zero]; simp
  rw [h1, h2] at heq; linarith

/-- Exact evaluation `printedSimpleMinimax3 = 24` on the `FactoredSpectralMSE` data. -/
theorem cex_printedSimpleMinimax3_eq :
    printedSimpleMinimax3 cexPsi cexPhi cexTheta cexB cexATau = 24 := by
  have heq : printedEq25Mse cexPsi cexPhi cexTheta cexB cexATau =
      (∑' n : ℕ, ‖phiTransposeAction cexPhi cexATau n‖ ^ 2) +
        (∑' m : ℕ, ‖phiTildeAction cexPhi cexATau (m + 1)‖ ^ 2) +
        printedSimpleMinimax3 cexPsi cexPhi cexTheta cexB cexATau := by
    rw [printedEq25Mse_def, printedSimpleMinimax3_def]; ring
  rw [cex_printedEq25Mse_eq] at heq
  have h1 : (∑' n : ℕ, ‖phiTransposeAction cexPhi cexATau n‖ ^ 2) = 2 := by
    have hphi : ∀ n : ℕ, phiTransposeAction cexPhi cexATau n =
        if n = 0 then stdBasis 0 else if n = 1 then -stdBasis 0 else 0 := fun n ↦ by
      rw [phiTransposeAction_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [cexPhi_def]; simp]
      rw [Finset.sum_range_one, cexPhi_def, zero_add, transposeOp_one, one_apply_eq_self]
      rcases n with _ | _ | n <;> simp [cexATau_def]
    simp_rw [hphi]
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; simp [show n ≠ 0 by omega, show n ≠ 1 by omega],
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [norm_stdBasis]; norm_num
  have h2 : (∑' m : ℕ, ‖phiTildeAction cexPhi cexATau (m + 1)‖ ^ 2) = 0 := by
    have hphi : ∀ m : ℕ, phiTildeAction cexPhi cexATau (m + 1) = 0 := fun m ↦ by
      rw [phiTildeAction_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [cexATau_def]; simp]
      rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero]; simp [cexPhi_def]
    simp_rw [hphi, norm_zero]; simp
  rw [h1, h2] at heq; linarith

/-- Numeric mismatch `repairedKnownGMse ≠ printedSimpleMinimax3` (`23 ≠ 24`). -/
theorem cex_repairedKnownGMse_ne_printedSimpleMinimax3 :
    repairedKnownGMse cexPsi cexPhi cexTheta cexB cexATau ≠
      printedSimpleMinimax3 cexPsi cexPhi cexTheta cexB cexATau := by
  rw [cex_repairedKnownGMse_eq, cex_printedSimpleMinimax3_eq]; norm_num

/-- Order-reversal noise causal factor `l54Phi 0 = 1`, `l54Phi 1 = (1/2) • 1`. -/
def l54Phi : ℕ → HOp (Fin 2)
  | 0 => 1
  | 1 => (1 / 2 : ℂ) • 1
  | _ + 2 => 0

theorem l54Phi_def (k : ℕ) :
    l54Phi k = match k with | 0 => 1 | 1 => (1 / 2 : ℂ) • 1 | _ + 2 => 0 := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

/-- Fixed known noise spectral density `l54G(ω) = Φ(e^{-iω}) Φ(e^{-iω})†`. -/
def l54G (ω : ℝ) : HOp (Fin 2) :=
  causalSeries l54Phi ω ∘L (causalSeries l54Phi ω).adjoint

theorem l54G_def (ω : ℝ) :
    l54G ω = causalSeries l54Phi ω ∘L (causalSeries l54Phi ω).adjoint := by rfl

/-- Target noise functional sequence `l54A 0 = 120 • e₀`. -/
def l54A : ℕ → HVec (Fin 2)
  | 0 => (120 : ℂ) • stdBasis 0
  | _ + 1 => 0

theorem l54A_def (k : ℕ) :
    l54A k = match k with | 0 => (120 : ℂ) • stdBasis 0 | _ + 1 => 0 := by
  cases k <;> rfl

/-- Target observed-increment functional sequence `l54B 0 = e₀`. -/
def l54B : ℕ → HVec (Fin 2)
  | 0 => stdBasis 0
  | _ + 1 => 0

theorem l54B_def (k : ℕ) : l54B k = match k with | 0 => stdBasis 0 | _ + 1 => 0 := by
  cases k <;> rfl

/-- Differenced noise functional sequence `l54ATau 0 = 120 • e₀`, `l54ATau 1 = -120 • e₀`. -/
def l54ATau : ℕ → HVec (Fin 2)
  | 0 => (120 : ℂ) • stdBasis 0
  | 1 => (-120 : ℂ) • stdBasis 0
  | _ + 2 => 0

theorem l54ATau_def (k : ℕ) :
    l54ATau k = match k with
      | 0 => (120 : ℂ) • stdBasis 0
      | 1 => (-120 : ℂ) • stdBasis 0
      | _ + 2 => 0 := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

/-- Parameterized canonical factor `l54Theta C 0 = C • 1`. -/
def l54Theta (C : ℝ) : ℕ → HOp (Fin 2)
  | 0 => (C : ℂ) • 1
  | _ + 1 => 0

theorem l54Theta_def (C : ℝ) (k : ℕ) :
    l54Theta C k = match k with | 0 => (C : ℂ) • 1 | _ + 1 => 0 := by
  cases k <;> rfl

/-- Parameterized inverse canonical factor `l54Psi C 0 = C⁻¹ • 1`. -/
def l54Psi (C : ℝ) : ℕ → HOp (Fin 2)
  | 0 => ((C⁻¹ : ℝ) : ℂ) • 1
  | _ + 1 => 0

theorem l54Psi_def (C : ℝ) (k : ℕ) :
    l54Psi C k = match k with | 0 => ((C⁻¹ : ℝ) : ℂ) • 1 | _ + 1 => 0 := by
  cases k <;> rfl

/-- Parameterized signal spectral density `l54F C` (`d = 1`, `τ = 1`) paired with `l54G`. -/
def l54F (C ω : ℝ) : HOp (Fin 2) :=
  if cexp (I * ω) = 1 then ((C ^ 2 : ℝ) : ℂ) • 1
  else ((ω ^ 2 * (C ^ 2 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 -
    ‖(1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)‖ ^ 2) : ℝ) : ℂ) • 1

theorem l54F_def (C ω : ℝ) :
    l54F C ω = if cexp (I * ω) = 1 then ((C ^ 2 : ℝ) : ℂ) • 1
      else ((ω ^ 2 * (C ^ 2 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 -
        ‖(1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)‖ ^ 2) : ℝ) : ℂ) • 1 := by rfl

/-- Pointwise inverse `l54PInv C` of `combinedDensity 1 (l54F C) l54G`. -/
def l54PInv (C ω : ℝ) : HOp (Fin 2) :=
  ((incWeight 1 1 ω * (C ^ 2)⁻¹ : ℝ) : ℂ) • 1

theorem l54PInv_def (C ω : ℝ) :
    l54PInv C ω = ((incWeight 1 1 ω * (C ^ 2)⁻¹ : ℝ) : ℂ) • 1 := by rfl

private lemma l54Phi_add_two (m : ℕ) : l54Phi (m + 2) = 0 := rfl
private lemma l54A_succ (m : ℕ) : l54A (m + 1) = 0 := rfl
private lemma l54B_succ (m : ℕ) : l54B (m + 1) = 0 := rfl
private lemma l54ATau_add_two (m : ℕ) : l54ATau (m + 2) = 0 := rfl
private lemma l54Theta_succ (C : ℝ) (m : ℕ) : l54Theta C (m + 1) = 0 := rfl
private lemma l54Psi_succ (C : ℝ) (m : ℕ) : l54Psi C (m + 1) = 0 := rfl

private lemma l54Phi_sum : Summable fun m ↦ ‖l54Phi m‖ :=
  summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54Phi_add_two, norm_zero]

private lemma l54A_sum : Summable fun j ↦ ‖l54A j‖ :=
  summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54A_succ, norm_zero]

private lemma l54B_sum : Summable fun j ↦ ‖l54B j‖ :=
  summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54B_succ, norm_zero]

private lemma l54ATau_sum : Summable fun j ↦ ‖l54ATau j‖ :=
  summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54ATau_add_two, norm_zero]

private lemma l54Theta_sum (C : ℝ) : Summable fun k ↦ ‖l54Theta C k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54Theta_succ, norm_zero]

private lemma l54Psi_sum (C : ℝ) : Summable fun k ↦ ‖l54Psi C k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54Psi_succ, norm_zero]

private lemma l54_psi_theta_conv {C : ℝ} (hC : C ≠ 0) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), l54Psi C r ∘L l54Theta C (n - r) = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, l54Psi_def, l54Theta_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, clm_one_comp, smul_smul,
      ← ofReal_mul, inv_mul_cancel₀ hC, ofReal_one, one_smul]
    simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ ↦ by
      rw [l54Psi_succ, ContinuousLinearMap.zero_comp]), zero_add, Nat.sub_zero, l54Theta_succ,
      ContinuousLinearMap.comp_zero]
    simp

private lemma l54_theta_psi_conv {C : ℝ} (hC : C ≠ 0) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), l54Theta C r ∘L l54Psi C (n - r) = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, l54Psi_def, l54Theta_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, clm_one_comp, smul_smul,
      ← ofReal_mul, mul_inv_cancel₀ hC, ofReal_one, one_smul]
    simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ ↦ by
      rw [l54Theta_succ, ContinuousLinearMap.zero_comp]), zero_add, Nat.sub_zero, l54Psi_succ,
      ContinuousLinearMap.comp_zero]
    simp

private lemma l54_causal_phi (ω : ℝ) :
    causalSeries l54Phi ω = ((1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)) • (1 : HOp (Fin 2)) := by
  rw [causalSeries_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [l54Phi_add_two]; ext1 v; simp]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, exp_zero, Nat.cast_one, mul_one,
    l54Phi_def, smul_smul]
  rw [clm_add_smul]
  congr 1; rw [neg_mul]; ring

private lemma l54G_eq (ω : ℝ) :
    l54G ω = ((‖(1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)‖ ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
  rw [l54G_def, l54_causal_phi, ContinuousLinearMap.adjoint.map_smulₛₗ,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    clm_comp_one, smul_smul, mul_comm ((starRingEnd ℂ) _), mul_conj, normSq_eq_norm_sq,
    ofReal_pow]

private lemma l54_hfact {C : ℝ} :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight 1 1 ω : ℂ) • combinedDensity 1 (l54F C) l54G ω =
        causalSeries (l54Theta C) ω ∘L (causalSeries (l54Theta C) ω).adjoint := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
  have hexp1 : cexp (I * ω) ≠ 1 := by simpa using hexp
  have hnorm : ‖(1 : ℂ) - cexp (I * ω)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hexp1.symm)
  have hth : causalSeries (l54Theta C) ω = (C : ℂ) • (1 : HOp (Fin 2)) := by
    rw [causalSeries_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [l54Theta_succ]; ext1 v; simp]
    simp [l54Theta_def]
  have hrhs : causalSeries (l54Theta C) ω ∘L (causalSeries (l54Theta C) ω).adjoint =
      ((C ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
    rw [hth, ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, clm_comp_one, smul_smul,
      starRingEnd_apply, star_def, conj_ofReal, ← ofReal_mul, ← sq]
  have hlhs : (incWeight 1 1 ω : ℂ) • combinedDensity 1 (l54F C) l54G ω =
      ((C ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
    rw [combinedDensity_def, l54F_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hexp1 h)),
      l54G_eq, show (ω : ℂ) ^ (2 * 1) = ((ω ^ 2 : ℝ) : ℂ) by rw [mul_one]; push_cast; rfl,
      smul_smul, clm_add_smul, smul_smul, ← ofReal_mul, ← ofReal_add, ← ofReal_mul, incWeight_def]
    congr 2; simp only [Nat.cast_one, mul_one]; field_simp [hω, hnorm]; ring
  rw [hlhs, hrhs]

private lemma l54_hinv {C : ℝ} (hC : C ≠ 0) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity 1 (l54F C) l54G ω ∘L l54PInv C ω = 1 := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
  have hexp1 : cexp (I * ω) ≠ 1 := by simpa using hexp
  have hnorm : ‖(1 : ℂ) - cexp (I * ω)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hexp1.symm)
  have hw0 : incWeight 1 1 ω ≠ 0 := incWeight_ne_zero (d := 1) hω hexp
  have hcomb : combinedDensity 1 (l54F C) l54G ω =
      ((C ^ 2 * (incWeight 1 1 ω)⁻¹ : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
    rw [combinedDensity_def, l54F_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hexp1 h)),
      l54G_eq, show (ω : ℂ) ^ (2 * 1) = ((ω ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      smul_smul, clm_add_smul, ← ofReal_mul, ← ofReal_add, incWeight_def]
    congr 2; simp only [Nat.cast_one, mul_one]; field_simp [hω, hnorm]; ring
  rw [hcomb, l54PInv_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    clm_comp_one, smul_smul, ← ofReal_mul]
  have h1 : (incWeight 1 1 ω * (C ^ 2)⁻¹) * (C ^ 2 * (incWeight 1 1 ω)⁻¹) = 1 := by
    field_simp [hw0, pow_ne_zero 2 hC]
  rw [h1, ofReal_one, one_smul]

private lemma l54_hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
    trigSeries l54ATau ω = (1 - cexp (I * ω * (1 : ℕ))) ^ 1 • trigSeries l54A ω :=
  Eventually.of_forall fun ω ↦ by
    have hA0 : trigSeries l54A ω = (120 : ℂ) • stdBasis 0 := by
      rw [trigSeries_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [l54A_succ]]
      simp [l54A_def]
    have hAt0 : trigSeries l54ATau ω = ((1 - cexp (I * ω)) * 120) • stdBasis 0 := by
      rw [trigSeries_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [l54ATau_add_two]]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, mul_zero, exp_zero, Nat.cast_one, mul_one,
        l54ATau_def, smul_smul, hvec_add_smul]
      congr 1; ring
    rw [hA0, hAt0, smul_smul]; simp

private lemma l54_gFourierCoeff (k : ℤ) :
    gFourierCoeff l54Phi k =
      if k = 0 then (5 / 4 : ℂ) • 1 else if k = 1 ∨ k = -1 then (1 / 2 : ℂ) • 1 else 0 := by
  rw [gFourierCoeff_def, tsum_eq_sum (s := Finset.range 2) fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    split_ifs <;> simp [l54Phi_add_two]]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hp0 : l54Phi 0 = 1 := rfl
  have hp1 : l54Phi 1 = (1 / 2 : ℂ) • 1 := rfl
  have hadj1 : (l54Phi 1).adjoint = (1 / 2 : ℂ) • 1 := by
    rw [hp1, ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint_one,
      starRingEnd_apply, show star (1 / 2 : ℂ) = 1 / 2 by norm_num]
  rcases eq_or_ne k 0 with rfl | hk0
  · have ht0 : (if (0 : ℤ) ≤ 0 + (0 : ℕ) then
        l54Phi 0 ∘L (l54Phi (Int.toNat ((0 : ℤ) + (0 : ℕ)))).adjoint else 0) = 1 := by
      have hi : Int.toNat ((0 : ℤ) + (0 : ℕ)) = 0 := rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide))), hi, hp0,
        ContinuousLinearMap.adjoint_one, clm_comp_one]
    have ht1 : (if (0 : ℤ) ≤ 0 + (1 : ℕ) then
        l54Phi 1 ∘L (l54Phi (Int.toNat ((0 : ℤ) + (1 : ℕ)))).adjoint else 0) =
        ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • 1 := by
      have hi : Int.toNat ((0 : ℤ) + (1 : ℕ)) = 1 := rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide))), hi, hadj1, hp1,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, clm_comp_one, smul_smul]
    rw [ht0, ht1, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    nth_rw 1 [(one_smul ℂ (1 : HOp (Fin 2))).symm]
    rw [clm_add_smul]; congr 1; norm_num
  · rcases eq_or_ne k 1 with rfl | hk1
    · have ht0 : (if (0 : ℤ) ≤ 1 + (0 : ℕ) then
          l54Phi 0 ∘L (l54Phi (Int.toNat ((1 : ℤ) + (0 : ℕ)))).adjoint else 0) =
          (1 / 2 : ℂ) • 1 := by
        have hi : Int.toNat ((1 : ℤ) + (0 : ℕ)) = 1 := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide))), hi, hp0, clm_one_comp, hadj1]
      have ht1 : (if (0 : ℤ) ≤ 1 + (1 : ℕ) then
          l54Phi 1 ∘L (l54Phi (Int.toNat ((1 : ℤ) + (1 : ℕ)))).adjoint else 0) = 0 := by
        have hi : Int.toNat ((1 : ℤ) + (1 : ℕ)) = 2 := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide))), hi, l54Phi_add_two 0,
          map_zero ContinuousLinearMap.adjoint, ContinuousLinearMap.comp_zero]
      rw [ht0, ht1, add_zero]; simp
    · rcases eq_or_ne k (-1) with rfl | hk1'
      · have ht0 : (if (0 : ℤ) ≤ -1 + (0 : ℕ) then
            l54Phi 0 ∘L (l54Phi (Int.toNat ((-1 : ℤ) + (0 : ℕ)))).adjoint else 0) = 0 := by
          simp
        have ht1 : (if (0 : ℤ) ≤ -1 + (1 : ℕ) then
            l54Phi 1 ∘L (l54Phi (Int.toNat ((-1 : ℤ) + (1 : ℕ)))).adjoint else 0) =
            (1 / 2 : ℂ) • 1 := by
          have hi : Int.toNat ((-1 : ℤ) + (1 : ℕ)) = 0 := rfl
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide))), hi, hp1, hp0,
            ContinuousLinearMap.adjoint_one, clm_comp_one]
        rw [ht0, ht1, zero_add]; simp
      · simp only [hk0, hk1, hk1', ↓reduceIte, or_self]
        have ht0 : (if 0 ≤ k + (0 : ℕ) then
            l54Phi 0 ∘L (l54Phi (Int.toNat (k + (0 : ℕ)))).adjoint else 0) = 0 := by
          split_ifs with hp
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ Int.toNat (k + (0 : ℕ)) by omega)
            rw [hr, l54Phi_add_two, map_zero ContinuousLinearMap.adjoint,
              ContinuousLinearMap.comp_zero]
          · rfl
        have ht1 : (if 0 ≤ k + (1 : ℕ) then
            l54Phi 1 ∘L (l54Phi (Int.toNat (k + (1 : ℕ)))).adjoint else 0) = 0 := by
          split_ifs with hp
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ Int.toNat (k + (1 : ℕ)) by omega)
            rw [hr, l54Phi_add_two, map_zero ContinuousLinearMap.adjoint,
              ContinuousLinearMap.comp_zero]
          · rfl
        rw [ht0, ht1, add_zero]

private lemma l54_rTauCoeff (C : ℝ) (m : ℕ) :
    rTauCoeff (l54Theta C) l54B m = if m = 0 then (C : ℂ) • stdBasis 0 else 0 := by
  rw [rTauCoeff_def, tsum_eq_sum (s := Finset.range 1) fun p hp ↦ by
    rw [Finset.mem_range, not_lt] at hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [l54Theta_succ, transposeOp_zero, zero_apply]]
  rw [Finset.sum_range_one, l54Theta_def, zero_add, transposeOp_smul, transposeOp_one]
  cases m with
  | zero => simp only [↓reduceIte, l54B_def, smul_apply, one_apply_eq_self]
  | succ q => simp [l54B_succ]

private lemma l54_cTauGVec_eq (r : ℕ) :
    cTauGVec l54Phi l54ATau r =
      if r = 0 then (90 : ℂ) • stdBasis 0
      else if r = 1 then (60 : ℂ) • stdBasis 0 else 0 := by
  rw [cTauGVec_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54ATau_add_two, map_zero]]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hs54 : star (5 / 4 : ℂ) = 5 / 4 := by norm_num
  have hs12 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  have ha0 : l54ATau 0 = (120 : ℂ) • stdBasis 0 := rfl
  have ha1 : l54ATau 1 = (-120 : ℂ) • stdBasis 0 := rfl
  rcases r with _ | _ | r
  · have hg0 : gFourierCoeff l54Phi (↑(0 : ℕ) + ↑(0 : ℕ)) = (5 / 4 : ℂ) • 1 := by
      rw [l54_gFourierCoeff]; simp only [Nat.cast_zero, add_zero, ↓reduceIte]
    have hg1 : gFourierCoeff l54Phi (↑(0 : ℕ) + ↑(1 : ℕ)) = (1 / 2 : ℂ) • 1 := by
      rw [l54_gFourierCoeff]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, one_ne_zero, ↓reduceIte, true_or]
    rw [hg0, hg1, conjOp_smul, conjOp_smul, conjOp_one, hs54, hs12, ha0, ha1,
      smul_apply, one_apply_eq_self, smul_apply, one_apply_eq_self, smul_smul, smul_smul,
      hvec_add_smul]
    simp only [↓reduceIte]; congr 1; norm_num
  · have hg1 : gFourierCoeff l54Phi (↑(1 : ℕ) + ↑(0 : ℕ)) = (1 / 2 : ℂ) • 1 := by
      rw [l54_gFourierCoeff]
      simp only [Nat.cast_one, Nat.cast_zero, add_zero, one_ne_zero, ↓reduceIte, true_or]
    have hg2 : gFourierCoeff l54Phi (↑(1 : ℕ) + ↑(1 : ℕ)) = 0 := by
      rw [l54_gFourierCoeff]
      simp only [Nat.cast_one, show (1 : ℤ) + 1 ≠ 0 by omega, show (1 : ℤ) + 1 ≠ 1 by omega,
        show (1 : ℤ) + 1 ≠ -1 by omega, or_self, ↓reduceIte]
    rw [hg1, hg2, ha0, conjOp_smul, conjOp_one, hs12, conjOp_zero, zero_apply, add_zero,
      smul_apply, one_apply_eq_self, smul_smul]
    simp only [↓reduceIte]; congr 1; norm_num
  · have h0 : (↑(r + 2) + ↑(0 : ℕ) : ℤ) ≠ 0 ∧ (↑(r + 2) + ↑(0 : ℕ) : ℤ) ≠ 1 ∧
        (↑(r + 2) + ↑(0 : ℕ) : ℤ) ≠ -1 := by omega
    have h1 : (↑(r + 2) + ↑(1 : ℕ) : ℤ) ≠ 0 ∧ (↑(r + 2) + ↑(1 : ℕ) : ℤ) ≠ 1 ∧
        (↑(r + 2) + ↑(1 : ℕ) : ℤ) ≠ -1 := by omega
    have hg0 : gFourierCoeff l54Phi (↑(r + 2) + ↑(0 : ℕ)) = 0 := by
      rw [l54_gFourierCoeff]; simp only [h0.1, h0.2.1, h0.2.2, or_self, ↓reduceIte]
    have hg1 : gFourierCoeff l54Phi (↑(r + 2) + ↑(1 : ℕ)) = 0 := by
      rw [l54_gFourierCoeff]; simp only [h1.1, h1.2.1, h1.2.2, or_self, ↓reduceIte]
    rw [hg0, hg1, conjOp_zero, zero_apply, zero_apply, add_zero]
    simp only [show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega, ↓reduceIte]

private lemma l54_cTauGCoeff_succ (C : ℝ) (m : ℕ) :
    cTauGCoeff (l54Psi C) l54Phi l54ATau (m + 1) =
      if m = 0 then ((60 / C : ℝ) : ℂ) • stdBasis 0 else 0 := by
  rw [cTauGCoeff_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [l54Psi_succ, conjOp_zero, zero_apply]]
  rw [Finset.sum_range_one, zero_add, l54Psi_def, conjOp_smul, conjOp_one, Complex.star_def,
    conj_ofReal, smul_apply, one_apply_eq_self, l54_cTauGVec_eq]
  cases m with
  | zero => simp [smul_smul]; congr 1; ring
  | succ q => simp

private lemma l54_zBlock (C : ℝ) (m j : ℕ) :
    zBlock (l54Psi C) l54Phi m j =
      ((C⁻¹ : ℝ) : ℂ) • conjOp (gFourierCoeff l54Phi ((j : ℤ) - m)) := by
  rw [zBlock_def, tsum_eq_sum (s := Finset.range 1) fun l hl ↦ by
    rw [Finset.mem_range, not_lt] at hl
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hl; rw [l54Psi_succ, conjOp_zero,
      ContinuousLinearMap.zero_comp]]
  rw [Finset.sum_range_one, Nat.cast_zero, zero_add, l54Psi_def, conjOp_smul, conjOp_one,
    Complex.star_def, conj_ofReal, ContinuousLinearMap.smul_comp, clm_one_comp]

private lemma l54_zAction_zero (C : ℝ) :
    zAction (l54Psi C) l54Phi l54ATau 0 = ((90 / C : ℝ) : ℂ) • stdBasis 0 := by
  rw [zAction_def, tsum_eq_sum (s := Finset.range 2) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj; rw [l54ATau_add_two, map_zero]]
  have hs54 : star (5 / 4 : ℂ) = 5 / 4 := by norm_num
  have hs12 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, l54_zBlock, l54_zBlock]
  simp only [l54ATau_def, Nat.cast_zero, Nat.cast_one, sub_zero, l54_gFourierCoeff, ↓reduceIte,
    one_ne_zero, true_or, conjOp_smul, conjOp_one, hs54, hs12, smul_apply, one_apply_eq_self,
    smul_smul, hvec_add_smul]
  congr 1; push_cast; ring

private lemma l54_zAction_one (C : ℝ) :
    zAction (l54Psi C) l54Phi l54ATau 1 = ((-90 / C : ℝ) : ℂ) • stdBasis 0 := by
  rw [zAction_def, tsum_eq_sum (s := Finset.range 2) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj; rw [l54ATau_add_two, map_zero]]
  have hs54 : star (5 / 4 : ℂ) = 5 / 4 := by norm_num
  have hs12 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, l54_zBlock, l54_zBlock]
  simp only [l54ATau_def, Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, l54_gFourierCoeff,
    show (-1 : ℤ) ≠ 0 by omega, or_true, ↓reduceIte, conjOp_smul, conjOp_one, hs54, hs12,
    smul_apply, one_apply_eq_self, smul_smul, hvec_add_smul]
  congr 1; push_cast; ring

private lemma l54_repairedKnownGMse_formula {C : ℝ} (hC : C ≠ 0) :
    repairedKnownGMse (l54Psi C) l54Phi (l54Theta C) l54B l54ATau =
      C ^ 2 - 3600 / C ^ 2 - 180 := by
  have h1 : (∑' m : ℕ, ‖rTauCoeff (l54Theta C) l54B m‖ ^ 2) = C ^ 2 := by
    simp_rw [l54_rTauCoeff]
    rw [tsum_eq_single 0 (fun m hm ↦ by simp [hm]),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), norm_smul, norm_stdBasis, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (∑' m : ℕ, ‖cTauGCoeff (l54Psi C) l54Phi l54ATau (m + 1)‖ ^ 2) = 3600 / C ^ 2 := by
    simp_rw [l54_cTauGCoeff_succ]
    rw [tsum_eq_single 0 (fun m hm ↦ by simp [hm]),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), norm_smul, norm_stdBasis, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]; norm_num
  have h3 : (∑' m : ℕ, inner ℂ (zAction (l54Psi C) l54Phi l54ATau m)
      (rTauCoeff (l54Theta C) l54B m)).re = 90 := by
    rw [tsum_eq_single 0 (fun m hm ↦ by
        rw [l54_rTauCoeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), inner_zero_right]),
      l54_zAction_zero, l54_rTauCoeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      inner_smul_left, inner_smul_right, inner_stdBasis_left, stdBasis_self, mul_one,
      starRingEnd_apply, star_def, conj_ofReal, ← ofReal_mul, ofReal_re]
    field_simp [hC]
  rw [repairedKnownGMse_def, h1, h2, h3]; ring

private lemma l54_printedSimpleMinimax3_formula {C : ℝ} (hC : C ≠ 0) :
    printedSimpleMinimax3 (l54Psi C) l54Phi (l54Theta C) l54B l54ATau =
      C ^ 2 - 90 + 5400 / C ^ 2 := by
  have h1 : (∑' m : ℕ, inner ℂ (rTauCoeff (l54Theta C) l54B m)
      (rTauCoeff (l54Theta C) l54B m -
        if m = 0 then 0 else cTauGCoeff (l54Psi C) l54Phi l54ATau m)).re = C ^ 2 := by
    rw [tsum_eq_single 0 (fun m hm ↦ by
        rw [l54_rTauCoeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), inner_zero_left]),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), sub_zero, l54_rTauCoeff,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), inner_smul_left, inner_smul_right,
      inner_stdBasis_left, stdBasis_self, mul_one, starRingEnd_apply, star_def, conj_ofReal,
      ← ofReal_mul, ofReal_re, sq]
  have h2 : (∑' m : ℕ, inner ℂ (zAction (l54Psi C) l54Phi l54ATau m)
      (rTauCoeff (l54Theta C) l54B m)).re = 90 := by
    rw [tsum_eq_single 0 (fun m hm ↦ by
        rw [l54_rTauCoeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), inner_zero_right]),
      l54_zAction_zero, l54_rTauCoeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      inner_smul_left, inner_smul_right, inner_stdBasis_left, stdBasis_self, mul_one,
      starRingEnd_apply, star_def, conj_ofReal, ← ofReal_mul, ofReal_re]
    field_simp [hC]
  have h3 : (∑' m : ℕ, inner ℂ (cTauGCoeff (l54Psi C) l54Phi l54ATau (m + 1))
      (zAction (l54Psi C) l54Phi l54ATau (m + 1))).re = -5400 / C ^ 2 := by
    rw [tsum_eq_single 0 (fun m hm ↦ by
        rw [l54_cTauGCoeff_succ, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)),
          inner_zero_left]),
      zero_add, l54_cTauGCoeff_succ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      l54_zAction_one, inner_smul_left, inner_smul_right, inner_stdBasis_left, stdBasis_self,
      mul_one, starRingEnd_apply, star_def, conj_ofReal, ← ofReal_mul, ofReal_re]
    ring
  rw [printedSimpleMinimax3_def, h1, h2, h3]; ring

theorem cex_l54_repairedKnownGMse_7 :
    repairedKnownGMse (l54Psi 7) l54Phi (l54Theta 7) l54B l54ATau = -10019 / 49 := by
  rw [l54_repairedKnownGMse_formula (by norm_num)]; norm_num

theorem cex_l54_repairedKnownGMse_8 :
    repairedKnownGMse (l54Psi 8) l54Phi (l54Theta 8) l54B l54ATau = -689 / 4 := by
  rw [l54_repairedKnownGMse_formula (by norm_num)]; norm_num

theorem cex_l54_printedSimpleMinimax3_7 :
    printedSimpleMinimax3 (l54Psi 7) l54Phi (l54Theta 7) l54B l54ATau = 3391 / 49 := by
  rw [l54_printedSimpleMinimax3_formula (by norm_num)]; norm_num

theorem cex_l54_printedSimpleMinimax3_8 :
    printedSimpleMinimax3 (l54Psi 8) l54Phi (l54Theta 8) l54B l54ATau = 467 / 8 := by
  rw [l54_printedSimpleMinimax3_formula (by norm_num)]; norm_num

/-- Order-reversal counterexample to printed Lemma 5.4 (`\label{simple_minimax3_e_n_c}`,
`main.tex` L1303–1308): on the two-element factored density class `Df = {l54F 7, l54F 8}` with
known noise `l54G`, all `lemma_5_4_factored_leastFavorable_knownG` hypotheses hold; true MSE
selects `l54F 8` as uniquely least favorable (`-10019 / 49 < -689 / 4`), whereas the printed
`printedSimpleMinimax3` objective reverses the ordering (`467 / 8 < 3391 / 49`) and selects
`l54F 7` while rejecting `l54F 8`. -/
theorem cex_lemma_5_4_printed_reverses_leastFavorable :
    let Df : Set (ℝ → HOp (Fin 2)) := {l54F 7, l54F 8}
    let ψOf : (ℝ → HOp (Fin 2)) → ℕ → HOp (Fin 2) := fun f ↦
      @ite _ (f = l54F 7) (Classical.propDecidable _) (l54Psi 7) (l54Psi 8)
    let θOf : (ℝ → HOp (Fin 2)) → ℕ → HOp (Fin 2) := fun f ↦
      @ite _ (f = l54F 7) (Classical.propDecidable _) (l54Theta 7) (l54Theta 8)
    let pInvOf : (ℝ → HOp (Fin 2)) → ℝ → HOp (Fin 2) := fun f ↦
      @ite _ (f = l54F 7) (Classical.propDecidable _) (l54PInv 7) (l54PInv 8)
    let hOpt : (ℝ → HOp (Fin 2)) → ℝ → HVec (Fin 2) := fun f ↦
      optimalSpectralChar 1 1 l54G (pInvOf f) (trigSeries l54B) (trigSeries l54ATau)
        (trigSeries (pInvAction (θOf f) (fun j ↦ l54B j - tAction (ψOf f) l54Phi l54ATau j)))
    let Δ := fun (h : ℝ → HVec (Fin 2)) (f : ℝ → HOp (Fin 2)) ↦
      predictionMSE 1 1 f l54G (trigSeries l54B) (trigSeries l54A) h
    l54F 7 ≠ l54F 8 ∧
      (∀ f ∈ Df, ∀ ω : ℝ, (f ω).IsPositive) ∧
      (∀ ω : ℝ, (l54G ω).IsPositive) ∧
      IsLeastFavorable Δ hOpt Df (l54F 8) ∧
      ¬ IsLeastFavorable Δ hOpt Df (l54F 7) ∧
      (∀ f ∈ Df, printedSimpleMinimax3 (ψOf f) l54Phi (θOf f) l54B l54ATau ≤
        printedSimpleMinimax3 (ψOf (l54F 7)) l54Phi (θOf (l54F 7)) l54B l54ATau) ∧
      ¬ (∀ f ∈ Df, printedSimpleMinimax3 (ψOf f) l54Phi (θOf f) l54B l54ATau ≤
        printedSimpleMinimax3 (ψOf (l54F 8)) l54Phi (θOf (l54F 8)) l54B l54ATau) := by
  intro Df ψOf θOf pInvOf hOpt Δ
  have hneq78 : l54F 7 ≠ l54F 8 := by
    intro heq
    have h0 := congrArg (fun f ↦ opEntry (f 0) 0 0) heq
    simp [l54F_def, opEntry_smul] at h0; norm_num at h0
  have hf_pos : ∀ f ∈ Df, ∀ ω : ℝ, (f ω).IsPositive := by
    have hpos_C : ∀ {C : ℝ}, 4 ≤ C → ∀ ω : ℝ, (l54F C ω).IsPositive := by
      intro C hC ω
      rw [l54F_def]; split_ifs with hexp
      · rw [mkFin2Op_one, mkFin2Op_smul, mul_one, mul_zero]
        exact isPositive_mkFin2Op_real (a := C ^ 2) (d := C ^ 2) (b := 0) (sq_nonneg _)
          (sq_nonneg _) (by simp) (by rw [norm_zero, zero_pow two_ne_zero]; positivity)
      · have hden_pos : 0 < ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hexp)))
        have hden_le : ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 ≤ 4 := by
          have h1 : ‖(1 : ℂ) - cexp (I * ω)‖ ≤ 2 :=
            (norm_sub_le _ _).trans_eq (by rw [norm_one, mul_comm, norm_exp_ofReal_mul_I]; norm_num)
          nlinarith [norm_nonneg ((1 : ℂ) - cexp (I * ω))]
        have hphi_le : ‖(1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)‖ ^ 2 ≤ 9 / 4 := by
          have h1 : ‖(1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)‖ ≤ 3 / 2 := by
            calc ‖(1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)‖
                ≤ ‖(1 : ℂ)‖ + ‖(1 / 2 : ℂ) * cexp (-I * ω)‖ := norm_add_le _ _
              _ = 3 / 2 := by
                  rw [norm_one, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
                    show -I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * I by push_cast; ring,
                    norm_exp_ofReal_mul_I]; norm_num
          nlinarith [norm_nonneg ((1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω))]
        have hC2 : 16 ≤ C ^ 2 := by nlinarith
        have hdiv : 9 / 4 ≤ C ^ 2 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 :=
          (le_div_iff₀ hden_pos).mpr (by nlinarith)
        have hnn : 0 ≤ ω ^ 2 * (C ^ 2 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 -
            ‖(1 : ℂ) + (1 / 2 : ℂ) * cexp (-I * ω)‖ ^ 2) :=
          mul_nonneg (sq_nonneg ω) (by linarith)
        rw [mkFin2Op_one, mkFin2Op_smul, mul_one, mul_zero]
        exact isPositive_mkFin2Op_real hnn hnn (by simp)
          (by rw [norm_zero, zero_pow two_ne_zero]; exact mul_self_nonneg _)
    rintro f (rfl | rfl) ω <;> exact hpos_C (by norm_num) ω
  have hg_pos : ∀ ω : ℝ, (l54G ω).IsPositive := fun ω ↦ by
    rw [l54G_eq, mkFin2Op_one, mkFin2Op_smul, mul_one, mul_zero]
    exact isPositive_mkFin2Op_real (sq_nonneg _) (sq_nonneg _) (by simp)
      (by rw [norm_zero, zero_pow two_ne_zero]; exact mul_self_nonneg _)
  have hL54 := fun f₀ ↦ lemma_5_4_factored_leastFavorable_knownG (ι := Fin 2) (d := 1) (τ := 1)
    Nat.one_pos (g := l54G) (φ₀ := l54Phi) (b_seq := l54B) (a_seq := l54A) (a_tau := l54ATau)
    (Df := Df) (ψOf := ψOf) (θOf := θOf) (pInvOf := pInvOf)
    l54Phi_sum l54A_sum l54B_sum l54ATau_sum
    (fun f hf ↦ by rcases hf with rfl | rfl <;> simpa [ψOf, hneq78.symm] using l54Psi_sum _)
    (fun f hf ↦ by rcases hf with rfl | rfl <;> simpa [θOf, hneq78.symm] using l54Theta_sum _)
    (fun f hf n ↦ by
      rcases hf with rfl | rfl <;>
        simpa [ψOf, θOf, hneq78.symm] using l54_psi_theta_conv (by norm_num) n)
    (fun f hf n ↦ by
      rcases hf with rfl | rfl <;>
        simpa [ψOf, θOf, hneq78.symm] using l54_theta_psi_conv (by norm_num) n)
    (fun f hf ↦ by
      rcases hf with rfl | rfl <;> simpa [pInvOf, hneq78.symm] using l54_hinv (by norm_num))
    (Eventually.of_forall fun ω ↦ l54G_def ω)
    (fun f hf ↦ by rcases hf with rfl | rfl <;> simpa [θOf, hneq78.symm] using l54_hfact)
    l54_hA f₀
  have hlf8 : IsLeastFavorable Δ hOpt Df (l54F 8) := by
    refine (hL54 (l54F 8)).mpr ⟨Set.mem_insert_of_mem _ rfl, fun f hf ↦ ?_⟩
    rcases hf with rfl | rfl
    · simp only [ψOf, θOf, ↓reduceIte, hneq78.symm, cex_l54_repairedKnownGMse_7,
        cex_l54_repairedKnownGMse_8]
      norm_num
    · exact le_rfl
  have hnlf7 : ¬ IsLeastFavorable Δ hOpt Df (l54F 7) := by
    intro h
    have h87 := ((hL54 (l54F 7)).mp h).2 (l54F 8) (Set.mem_insert_of_mem _ rfl)
    simp only [ψOf, θOf, ↓reduceIte, hneq78.symm, cex_l54_repairedKnownGMse_7,
      cex_l54_repairedKnownGMse_8] at h87
    norm_num at h87
  have hpr7 : ∀ f ∈ Df, printedSimpleMinimax3 (ψOf f) l54Phi (θOf f) l54B l54ATau ≤
      printedSimpleMinimax3 (ψOf (l54F 7)) l54Phi (θOf (l54F 7)) l54B l54ATau := by
    rintro f (rfl | rfl)
    · exact le_rfl
    · simp only [ψOf, θOf, ↓reduceIte, hneq78.symm, cex_l54_printedSimpleMinimax3_7,
        cex_l54_printedSimpleMinimax3_8]
      norm_num
  have hnpr8 : ¬ (∀ f ∈ Df, printedSimpleMinimax3 (ψOf f) l54Phi (θOf f) l54B l54ATau ≤
      printedSimpleMinimax3 (ψOf (l54F 8)) l54Phi (θOf (l54F 8)) l54B l54ATau) := by
    intro hle
    have h78 := hle (l54F 7) (Set.mem_insert _ _)
    simp only [ψOf, θOf, ↓reduceIte, hneq78.symm, cex_l54_printedSimpleMinimax3_7,
      cex_l54_printedSimpleMinimax3_8] at h78
    norm_num at h78
  exact ⟨hneq78, hf_pos, hg_pos, hlf8, hnlf7, hpr7, hnpr8⟩

end Lemma54Counterexample

end Papers.arxiv_2401_08642
