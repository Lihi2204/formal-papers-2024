module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2411_10118.ComplementedSandwiches

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.Clopen

/-!
# Hilbert Shifts, Non-Regularity, Closed Subalgebra Counterexamples, and Block Matrix Examples

This module formalizes Section 2.2 (Remark 2.4, Examples 2.5, and Examples 2.6(i)–(v)) of
Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`), under standard
Lean axioms.

## Main declarations

* Shifts and harmonic diagonal operator on $\ell^2(\mathbb{N}, \mathbb{C})$:
  `l2RightShift`, `l2LeftShift`, `l2RightShift_notMem_properIdempotentProducts`,
  `l2LeftShift_notMem_properIdempotentProducts`, `exists_harmonic_notMem_range_invSuccDiagLp`,
  `not_exists_comp_comp_eq_invSuccDiagLp`, `not_isVonNeumannRegularElem_invSuccDiagLp`, and
  `not_forall_exists_comp_comp_eq_lp_two`.
* Closed subalgebra counterexample $M_2(C([0, 1], \mathbb{C})) \hookrightarrow
  \mathcal{B}(C([0, 1], \mathbb{C})^2)$: `cIccF`, `cIccG`, `idempotents_continuousMap_Icc`,
  `cIccDiagT`, `cIccDiagA`, `mat2ContinuousMapToCLM`, and
  `isClosed_range_mat2ContinuousMapToCLM_and_annihilator_counterexample`.
* Matrix and $2 \times 2$ block operator idempotent factorizations:
  `matrix_diag_zero_mem_idempotentPow_two`, `matrix_mul_diag_zero_mem_idempotentPow_three`,
  `matrix_upper_mul_mem_idempotentPow_two`, `matrix_fromBlocks_mem_idempotentPow_three`,
  `blockOp_diag_zero_mem_idempotentPow_two`, `blockOp_comp_diag_zero_mem_idempotentPow_three`,
  `blockOp_upper_comp_mem_idempotentPow_two`, `hilbert_orthogonal_blockOp_mem_idempotentPow_two`,
  and `hilbert_closedRange_orth_ker_mem_idempotentPow_two`.

## Source correspondence

* Section 2.2, Remark 2.4(i)–(iii): unilateral right/left shifts, harmonic diagonal operator,
  explicit harmonic vector outside its range, and non-regularity of $\mathcal{B}(\ell^2)$.
* Section 2.2, Examples 2.5 and Examples 2.6(i)–(v): $M_2(C([0, 1], \mathbb{C}))$ counterexample
  and explicit matrix/operator block idempotent factorizations.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProductSpace NNReal lp Matrix

/-! ### 1. Shift and Diagonal Operators on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section L2Counterexamples

private def rightShiftSeq (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => x j

private lemma hasSum_rightShiftSeq_norm (x : ℓ²(ℕ, ℂ)) :
    HasSum (fun n : ℕ => ‖rightShiftSeq x n‖ ^ (2 : ℝ≥0∞).toReal) (‖x‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let f : ℕ → ℝ := fun n => ‖rightShiftSeq x n‖ ^ (2 : ℝ≥0∞).toReal
  have hsub : ‖x‖ ^ (2 : ℝ≥0∞).toReal - ∑ i ∈ Finset.range 1, f i =
      ‖x‖ ^ (2 : ℝ≥0∞).toReal := by simp [f, rightShiftSeq]
  exact (hasSum_nat_add_iff' 1).mp (hsub.symm ▸ lp.hasSum_norm hp2 x)

private lemma memℓp_rightShiftSeq (x : ℓ²(ℕ, ℂ)) : Memℓp (rightShiftSeq x) 2 :=
  memℓp_gen (hasSum_rightShiftSeq_norm x).summable

/-- The unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$ sending
$(x_0, x_1, \dots)$ to $(0, x_0, x_1, \dots)$. -/
noncomputable def l2RightShift : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨rightShiftSeq x, memℓp_rightShiftSeq x⟩
      map_add' := fun x y => by
        ext n; change rightShiftSeq (x + y) n = rightShiftSeq x n + rightShiftSeq y n
        cases n <;> simp [rightShiftSeq]
      map_smul' := fun c x => by
        ext n; change rightShiftSeq (c • x) n = c * rightShiftSeq x n
        cases n <;> simp [rightShiftSeq] }
    1 fun x => by
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      let y : ℓ²(ℕ, ℂ) := ⟨rightShiftSeq x, memℓp_rightShiftSeq x⟩
      change ‖y‖ ≤ 1 * ‖x‖
      rw [one_mul, lp.norm_eq_tsum_rpow hp2 y, (hasSum_rightShiftSeq_norm x).tsum_eq,
        one_div, Real.rpow_rpow_inv (norm_nonneg x) hp2.ne']

theorem l2RightShift_def (x : ℓ²(ℕ, ℂ)) :
    (l2RightShift x : ℕ → ℂ) = fun n => match n with | 0 => 0 | j + 1 => x j := by rfl

@[simp, grind =]
theorem l2RightShift_apply_zero (x : ℓ²(ℕ, ℂ)) : l2RightShift x 0 = 0 := by rfl

@[simp, grind =]
theorem l2RightShift_apply_succ (x : ℓ²(ℕ, ℂ)) (j : ℕ) : l2RightShift x (j + 1) = x j := by rfl

private lemma hasSum_leftShiftSeq_norm (x : ℓ²(ℕ, ℂ)) :
    HasSum (fun n : ℕ => ‖x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal)
      (‖x‖ ^ (2 : ℝ≥0∞).toReal - ‖x 0‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  simpa using (hasSum_nat_add_iff' 1 (f := fun n => ‖x n‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    (lp.hasSum_norm hp2 x)

private lemma memℓp_leftShiftSeq (x : ℓ²(ℕ, ℂ)) : Memℓp (fun n : ℕ => x (n + 1)) 2 :=
  memℓp_gen (hasSum_leftShiftSeq_norm x).summable

/-- The unilateral left shift on $\ell^2(\mathbb{N}, \mathbb{C})$ sending
$(x_0, x_1, x_2, \dots)$ to $(x_1, x_2, \dots)$. -/
noncomputable def l2LeftShift : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + 1), memℓp_leftShiftSeq x⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1 fun x => by
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      let y : ℓ²(ℕ, ℂ) := ⟨fun n => x (n + 1), memℓp_leftShiftSeq x⟩
      change ‖y‖ ≤ 1 * ‖x‖
      have hhs := hasSum_leftShiftSeq_norm x
      have hnonneg := hhs.nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      have hsub := sub_le_self (‖x‖ ^ (2 : ℝ≥0∞).toReal)
        (Real.rpow_nonneg (norm_nonneg (x 0)) (2 : ℝ≥0∞).toReal)
      rw [one_mul, lp.norm_eq_tsum_rpow hp2 y, hhs.tsum_eq, one_div]
      exact (Real.rpow_le_rpow hnonneg hsub (inv_nonneg.mpr hp2.le)).trans_eq
        (Real.rpow_rpow_inv (norm_nonneg x) hp2.ne')

theorem l2LeftShift_def (x : ℓ²(ℕ, ℂ)) : (l2LeftShift x : ℕ → ℂ) = fun j => x (j + 1) := by rfl

@[simp, grind =]
theorem l2LeftShift_apply (x : ℓ²(ℕ, ℂ)) (j : ℕ) : l2LeftShift x j = x (j + 1) := by rfl

@[simp]
theorem l2LeftShift_comp_l2RightShift : l2LeftShift ∘L l2RightShift = .id ℂ ℓ²(ℕ, ℂ) := by
  ext x j; simp

theorem ker_l2RightShift : LinearMap.ker (l2RightShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro x hx; ext j
  simpa using congr_arg (fun v : ℓ²(ℕ, ℂ) => v (j + 1)) hx

theorem coe_range_l2RightShift :
    (LinearMap.range (l2RightShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) : Set ℓ²(ℕ, ℂ)) = {x | x 0 = 0} := by
  ext x; simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy⟩ => by rw [← hy, l2RightShift_apply_zero], fun hx0 => ⟨l2LeftShift x, ?_⟩⟩
  ext n; cases n with
  | zero => exact hx0.symm
  | succ j => simp

theorem range_l2RightShift_eq_ker_eval :
    LinearMap.range (l2RightShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) =
      LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℂ) := by
  rw [← SetLike.coe_set_eq, coe_range_l2RightShift]; rfl

theorem isClosed_range_l2RightShift :
    IsClosed ((LinearMap.range (l2RightShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))) : Set ℓ²(ℕ, ℂ)) := by
  rw [range_l2RightShift_eq_ker_eval]; exact (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).isClosed_ker

theorem range_l2RightShift_ne_top :
    LinearMap.range (l2RightShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) ≠ ⊤ := fun htop => by
  let e0 : ℓ²(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  have hmem : e0 ∈ LinearMap.range (l2RightShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) :=
    htop ▸ Submodule.mem_top
  have hmem' : e0 ∈ ({x : ℓ²(ℕ, ℂ) | x 0 = 0} : Set _) := coe_range_l2RightShift ▸ hmem
  simp [e0] at hmem'

theorem l2RightShift_ne_zero : l2RightShift ≠ 0 := fun h0 => by
  let e0 : ℓ²(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  have h1 := congr_arg (fun v : ℓ²(ℕ, ℂ) => v 1) (DFunLike.congr_fun h0 e0); simp [e0] at h1

theorem hasNonzeroIdempotentLeftAnnihilator_l2RightShift :
    HasNonzeroIdempotentLeftAnnihilator l2RightShift := by
  rw [hasNonzeroIdempotentLeftAnnihilator_iff_topologicalClosure_range_ne_top l2RightShift_ne_zero,
    isClosed_range_l2RightShift.submodule_topologicalClosure_eq]
  exact range_l2RightShift_ne_top

theorem not_hasNonzeroRightAnnihilator_l2RightShift :
    ¬ HasNonzeroRightAnnihilator l2RightShift := by
  rw [hasNonzeroRightAnnihilator_iff_ker_ne_bot, ker_l2RightShift]; exact not_not.mpr rfl

theorem l2RightShift_notMem_properIdempotentProducts :
    l2RightShift ∉ properIdempotentProducts (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) := fun h =>
  not_hasNonzeroRightAnnihilator_l2RightShift
    (hasNonzeroIdempotentAnnihilators_of_mem_properIdempotentProducts
      h).2.hasNonzeroRightAnnihilator

theorem ker_l2LeftShift_ne_bot :
    LinearMap.ker (l2LeftShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) ≠ ⊥ := fun hbot => by
  let e0 : ℓ²(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  have hmem : e0 ∈ LinearMap.ker (l2LeftShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) := by
    rw [LinearMap.mem_ker]; ext j; simp [e0, lp.single_apply]
  have h1 := congr_arg (fun v : ℓ²(ℕ, ℂ) => v 0) ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
  simp [e0] at h1

theorem hasNonzeroIdempotentRightAnnihilator_l2LeftShift :
    HasNonzeroIdempotentRightAnnihilator l2LeftShift :=
  (hasNonzeroIdempotentRightAnnihilator_iff_ker_ne_bot l2LeftShift).mpr ker_l2LeftShift_ne_bot

theorem range_l2LeftShift_eq_top : LinearMap.range (l2LeftShift : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ⊤ :=
  eq_top_iff.mpr fun y _ => ⟨l2RightShift y, DFunLike.congr_fun l2LeftShift_comp_l2RightShift y⟩

theorem l2LeftShift_ne_zero : l2LeftShift ≠ 0 := fun h0 => by
  let e1 : ℓ²(ℕ, ℂ) := lp.single 2 1 (1 : ℂ)
  have h1 := congr_arg (fun v : ℓ²(ℕ, ℂ) => v 0) (DFunLike.congr_fun h0 e1); simp [e1] at h1

theorem not_hasNonzeroLeftAnnihilator_l2LeftShift :
    ¬ HasNonzeroLeftAnnihilator l2LeftShift := by
  have htop : (⊤ : Submodule ℂ ℓ²(ℕ, ℂ)).topologicalClosure = ⊤ :=
    top_unique (Submodule.le_topologicalClosure ⊤)
  rw [hasNonzeroLeftAnnihilator_iff_topologicalClosure_range_ne_top l2LeftShift_ne_zero,
    range_l2LeftShift_eq_top, htop]; exact not_not.mpr rfl

theorem l2LeftShift_notMem_properIdempotentProducts :
    l2LeftShift ∉ properIdempotentProducts (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) := fun h =>
  not_hasNonzeroLeftAnnihilator_l2LeftShift
    (hasNonzeroIdempotentAnnihilators_of_mem_properIdempotentProducts h).1.hasNonzeroLeftAnnihilator

theorem ker_invSuccDiagLp_eq_bot :
    LinearMap.ker (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro u hu; ext n
  have hn := congr_arg (fun v : ℓ²(ℕ, ℂ) => v n) hu
  simp only [coe_coe, ContinuousLinearMap.invSuccDiagLp_apply, lp.coeFn_zero, Pi.zero_apply,
    mul_eq_zero] at hn
  exact hn.resolve_left (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))

theorem not_hasNonzeroRightAnnihilator_invSuccDiagLp :
    ¬ HasNonzeroRightAnnihilator (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)) := by
  rw [hasNonzeroRightAnnihilator_iff_ker_ne_bot, ker_invSuccDiagLp_eq_bot]; exact not_not.mpr rfl

theorem topologicalClosure_range_invSuccDiagLp :
    (LinearMap.range
      (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))).topologicalClosure =
      ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp
    (ContinuousLinearMap.dense_range_invSuccDiagLp (𝕜 := ℂ))

theorem invSuccDiagLp_ne_zero : (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)) ≠ 0 := fun h0 => by
  let e0 : ℓ²(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  have h1 := congr_arg (fun v : ℓ²(ℕ, ℂ) => v 0) (DFunLike.congr_fun h0 e0); simp [e0] at h1

theorem not_hasNonzeroLeftAnnihilator_invSuccDiagLp :
    ¬ HasNonzeroLeftAnnihilator (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)) := by
  rw [hasNonzeroLeftAnnihilator_iff_topologicalClosure_range_ne_top invSuccDiagLp_ne_zero,
    topologicalClosure_range_invSuccDiagLp]; exact not_not.mpr rfl

theorem range_invSuccDiagLp_ne_top :
    LinearMap.range
      (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) ≠ ⊤ := by
  intro htop; apply ContinuousLinearMap.not_isClosed_range_invSuccDiagLp (𝕜 := ℂ)
  rw [htop, Submodule.top_coe]; exact isClosed_univ

/-- Explicit harmonic sequence $x_n = (n + 1)^{-1}$ in $\ell^2(\mathbb{N}, \mathbb{C})$ lying
outside the range of `invSuccDiagLp`. -/
theorem exists_harmonic_notMem_range_invSuccDiagLp :
    ∃ x : ℓ²(ℕ, ℂ), (∀ n : ℕ, x n = ((n : ℂ) + 1)⁻¹) ∧
      x ∉ LinearMap.range
        (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) := by
  let x : ℓ²(ℕ, ℂ) :=
    ⟨fun n : ℕ => ((n : ℂ) + 1)⁻¹, by
      refine memℓp_gen ?_
      have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
        have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
          Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
        exact ((summable_nat_add_iff 1).mpr hp).congr fun n => by push_cast; rfl
      refine hsum.congr fun n => ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnorm : ‖(((n : ℂ) + 1)⁻¹ : ℂ)‖ = ((n : ℝ) + 1)⁻¹ := by
        have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le]
      have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
      rw [hp2, Real.rpow_natCast, hnorm, inv_pow, one_div]⟩
  refine ⟨x, fun _ => rfl, ?_⟩
  rintro ⟨u, hu⟩
  have h1 : ∀ n : ℕ, u n = 1 := fun n => by
    have hn := congr_arg (fun v : ℓ²(ℕ, ℂ) => v n) hu
    simp only [coe_coe, ContinuousLinearMap.invSuccDiagLp_apply] at hn
    change ((n : ℂ) + 1)⁻¹ * u n = ((n : ℂ) + 1)⁻¹ at hn
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn' : ((n : ℂ) + 1)⁻¹ * u n = ((n : ℂ) + 1)⁻¹ * 1 := by simpa using hn
    exact mul_left_cancel₀ (inv_ne_zero hne) hn'
  have hsum := (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hconst : Summable (fun _ : ℕ => (1 : ℝ)) :=
    hsum.congr fun n => by simp [h1 n]
  exact absurd hconst.tendsto_atTop_zero (by norm_num)

/-- The harmonic diagonal operator `invSuccDiagLp` on $\ell^2(\mathbb{N}, \mathbb{C})$ admits no
bounded inner inverse `G` satisfying `T ∘L G ∘L T = T`. -/
theorem not_exists_comp_comp_eq_invSuccDiagLp :
    ¬ ∃ G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
        ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) ∘L G ∘L
          ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) =
        ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) := by
  rintro ⟨G, hG⟩
  let T := ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)
  have hT_inj : Function.Injective T := LinearMap.ker_eq_bot.mp ker_invSuccDiagLp_eq_bot
  obtain ⟨j, hj⟩ := exists_nat_gt ‖G‖
  let ej : ℓ²(ℕ, ℂ) := lp.single 2 j (1 : ℂ)
  have hTej : T (((j : ℂ) + 1) • ej) = ej := by
    ext k; simp only [T, ContinuousLinearMap.invSuccDiagLp_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ej, lp.single_apply]
    rcases eq_or_ne k j with rfl | hkj
    · rw [Pi.single_eq_same, mul_one, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k)]
    · rw [Pi.single_eq_of_ne hkj, mul_zero, mul_zero]
  have hGej : G ej = ((j : ℂ) + 1) • ej := hT_inj <| by
    calc T (G ej) = T (G (T (((j : ℂ) + 1) • ej))) := by rw [hTej]
      _ = (T ∘L G ∘L T) (((j : ℂ) + 1) • ej) := rfl
      _ = T (((j : ℂ) + 1) • ej) := DFunLike.congr_fun hG _
  have hnorm_ej : ‖ej‖ = 1 := by simp [ej, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hnorm_Gej : ‖G ej‖ = (j : ℝ) + 1 := by
    rw [hGej, norm_smul, hnorm_ej, mul_one]
    have hcast : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by push_cast; rfl
    rw [← hcast, Complex.norm_natCast]; push_cast; rfl
  have hbound := G.le_opNorm ej; rw [hnorm_Gej, hnorm_ej, mul_one] at hbound; linarith

/-- The harmonic diagonal operator `invSuccDiagLp` is not a von Neumann regular element of
$\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$. -/
theorem not_isVonNeumannRegularElem_invSuccDiagLp :
    ¬ IsVonNeumannRegularElem (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)) := by
  rw [isVonNeumannRegularElem_iff]; rintro ⟨G, hG⟩; rw [isInnerInverse_iff] at hG
  have hG' : (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) ∘L G) ∘L
      ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) =
      ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) := hG
  exact not_exists_comp_comp_eq_invSuccDiagLp ⟨G, by rwa [comp_assoc] at hG'⟩

/-- The Banach algebra $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ is not von Neumann regular. -/
theorem not_forall_exists_comp_comp_eq_lp_two :
    ¬ ∀ A : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ∃ G, A ∘L G ∘L A = A :=
  fun hall => not_exists_comp_comp_eq_invSuccDiagLp (hall _)

end L2Counterexamples

/-! ### 2. Closed Subalgebra Counterexample and Block Idempotent Factorizations -/

section Example25

/-- The continuous function $f \in C([0, 1], \mathbb{C})$ equal to $2t - 1$ on $[0, 1/2]$ and
$0$ on $[1/2, 1]$. -/
noncomputable def cIccF : C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun t := (min (2 * (t : ℝ) - 1) 0 : ℝ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).min continuous_const)

theorem cIccF_def (t : Set.Icc (0 : ℝ) 1) : cIccF t = (min (2 * (t : ℝ) - 1) 0 : ℝ) := by rfl

theorem cIccF_apply_of_le {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) ≤ 1 / 2) :
    cIccF t = 2 * (t : ℂ) - 1 := by
  rw [cIccF_def, min_eq_left (by linarith)]; push_cast; rfl

theorem cIccF_apply_of_ge {t : Set.Icc (0 : ℝ) 1} (ht : 1 / 2 ≤ (t : ℝ)) :
    cIccF t = 0 := by rw [cIccF_def, min_eq_right (by linarith), Complex.ofReal_zero]

/-- The continuous function $g \in C([0, 1], \mathbb{C})$ equal to $0$ on $[0, 1/2]$ and
$2t - 1$ on $[1/2, 1]$. -/
noncomputable def cIccG : C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun t := (max (2 * (t : ℝ) - 1) 0 : ℝ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const)

theorem cIccG_def (t : Set.Icc (0 : ℝ) 1) : cIccG t = (max (2 * (t : ℝ) - 1) 0 : ℝ) := by rfl

theorem cIccG_apply_of_le {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) ≤ 1 / 2) :
    cIccG t = 0 := by rw [cIccG_def, max_eq_right (by linarith), Complex.ofReal_zero]

theorem cIccG_apply_of_ge {t : Set.Icc (0 : ℝ) 1} (ht : 1 / 2 ≤ (t : ℝ)) :
    cIccG t = 2 * (t : ℂ) - 1 := by
  rw [cIccG_def, max_eq_left (by linarith)]; push_cast; rfl

@[simp]
theorem cIccF_mul_cIccG : cIccF * cIccG = 0 := by
  ext t; rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · simp [cIccG_apply_of_le ht]
  · simp [cIccF_apply_of_ge ht]

@[simp]
theorem cIccG_mul_cIccF : cIccG * cIccF = 0 := by rw [mul_comm, cIccF_mul_cIccG]

theorem cIccF_ne_zero : cIccF ≠ 0 := fun h0 => by
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have ht : cIccF t0 = 0 := congr_arg (fun h : C(Set.Icc (0 : ℝ) 1, ℂ) => h t0) h0
  have hval : cIccF t0 = -1 := by
    rw [cIccF_apply_of_le (t := t0) (by change (0 : ℝ) ≤ 1 / 2; norm_num)]; simp [t0]
  exact absurd (hval.symm.trans ht) (by norm_num)

theorem cIccG_ne_zero : cIccG ≠ 0 := fun h0 => by
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have ht : cIccG t1 = 0 := congr_arg (fun h : C(Set.Icc (0 : ℝ) 1, ℂ) => h t1) h0
  have hval : cIccG t1 = 1 := by
    rw [cIccG_apply_of_ge (t := t1) (by change (1 / 2 : ℝ) ≤ 1; norm_num)]; norm_num [t1]
  exact one_ne_zero (hval.symm.trans ht)

/-- The only idempotent elements in $C([0, 1], \mathbb{C})$ are `0` and `1`. -/
theorem idempotents_continuousMap_Icc : idempotents C(Set.Icc (0 : ℝ) 1, ℂ) = {0, 1} := by
  ext d; simp only [mem_idempotents_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hd => ?_, ?_⟩
  · have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace ⟨⟨0, by norm_num⟩, isPreconnected_Icc⟩
    have hpt : ∀ t : Set.Icc (0 : ℝ) 1, d t = 0 ∨ d t = 1 := fun t => by
      have hdt : d t * d t = d t := congr_arg (fun h : C(Set.Icc (0 : ℝ) 1, ℂ) => h t) hd
      have hmul : d t * (d t - 1) = 0 := by linear_combination hdt
      exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
    let s : Set (Set.Icc (0 : ℝ) 1) := {t | d t = 0}
    have hs_closed : IsClosed s := isClosed_singleton.preimage d.continuous
    have hs_compl : sᶜ = {t | d t = 1} := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, s]
      exact ⟨fun h0 => (hpt t).resolve_left h0, fun h1 => h1 ▸ one_ne_zero⟩
    have hs_open : IsOpen s := isClosed_compl_iff.mp
      (hs_compl ▸ isClosed_singleton.preimage d.continuous)
    rcases isClopen_iff.mp ⟨hs_closed, hs_open⟩ with hemp | huniv
    · right; ext t
      have hnot : t ∉ s := by rw [hemp]; exact Set.notMem_empty t
      exact (hpt t).resolve_left hnot
    · left; ext t; exact Set.eq_univ_iff_forall.mp huniv t
  · rintro (rfl | rfl); exacts [IsIdempotentElem.zero, IsIdempotentElem.one]

/-- The diagonal matrix $\mathrm{diag}(1, f) \in M_2(C([0, 1], \mathbb{C}))$. -/
noncomputable def cIccDiagT : Matrix (Fin 2) (Fin 2) C(Set.Icc (0 : ℝ) 1, ℂ) :=
  Matrix.diagonal ![1, cIccF]

theorem cIccDiagT_def : cIccDiagT = Matrix.diagonal ![1, cIccF] := by rfl

/-- The nonzero left-annihilator witness $\mathrm{diag}(0, g) \in M_2(C([0, 1], \mathbb{C}))$. -/
noncomputable def cIccDiagA : Matrix (Fin 2) (Fin 2) C(Set.Icc (0 : ℝ) 1, ℂ) :=
  Matrix.diagonal ![0, cIccG]

theorem cIccDiagA_def : cIccDiagA = Matrix.diagonal ![0, cIccG] := by rfl

theorem cIccDiagA_ne_zero : cIccDiagA ≠ 0 := fun h0 =>
  cIccG_ne_zero (by simpa [cIccDiagA_def] using congr_fun (congr_fun h0 1) 1)

theorem cIccDiagA_mul_cIccDiagT : cIccDiagA * cIccDiagT = 0 := by
  rw [cIccDiagA_def, cIccDiagT_def, Matrix.diagonal_mul_diagonal]
  exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp

/-- `cIccDiagT` admits a nonzero left annihilator in $M_2(C([0, 1], \mathbb{C}))$. -/
theorem hasNonzeroLeftAnnihilator_cIccDiagT : HasNonzeroLeftAnnihilator cIccDiagT :=
  hasNonzeroLeftAnnihilator_iff.mpr ⟨cIccDiagA, cIccDiagA_ne_zero, cIccDiagA_mul_cIccDiagT⟩

/-- `cIccDiagT` admits no nonzero idempotent left annihilator in $M_2(C([0, 1], \mathbb{C}))$. -/
theorem not_hasNonzeroIdempotentLeftAnnihilator_cIccDiagT :
    ¬ HasNonzeroIdempotentLeftAnnihilator cIccDiagT := by
  rw [hasNonzeroIdempotentLeftAnnihilator_iff]; rintro ⟨B, hB0, hBidem, hBT⟩
  have hB00 : B 0 0 = 0 := by
    simpa [cIccDiagT_def, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hBT 0) 0
  have hB10 : B 1 0 = 0 := by
    simpa [cIccDiagT_def, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hBT 1) 0
  have hB11f : B 1 1 * cIccF = 0 := by
    simpa [cIccDiagT_def, Matrix.mul_apply, Fin.sum_univ_two, hB10] using
      congr_fun (congr_fun hBT 1) 1
  have hB11_idem : B 1 1 ∈ idempotents C(Set.Icc (0 : ℝ) 1, ℂ) := by
    rw [mem_idempotents_iff, IsIdempotentElem]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hB10] using congr_fun (congr_fun hBidem 1) 1
  rw [idempotents_continuousMap_Icc, Set.mem_insert_iff, Set.mem_singleton_iff] at hB11_idem
  have hB11 : B 1 1 = 0 := hB11_idem.elim id fun h1 =>
    absurd (one_mul cIccF ▸ h1 ▸ hB11f) cIccF_ne_zero
  have hB01 : B 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hB00, hB11] using
      (congr_fun (congr_fun hBidem 0) 1).symm
  refine hB0 (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j; exacts [hB00, hB01, hB10, hB11]

private noncomputable def cIccMulLeft (h : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => h * u, map_add' := fun u v => mul_add h u v,
      map_smul' := fun _ _ => by simp } ‖h‖ (fun u => norm_mul_le h u)

/-- Faithful `ℂ`-algebra representation of $M_2(C([0, 1], \mathbb{C}))$ as bounded linear
operators on $C([0, 1], \mathbb{C}) \times C([0, 1], \mathbb{C})$. -/
noncomputable def mat2ContinuousMapToCLM :
    Matrix (Fin 2) (Fin 2) C(Set.Icc (0 : ℝ) 1, ℂ) →ₐ[ℂ]
      ((C(Set.Icc (0 : ℝ) 1, ℂ) × C(Set.Icc (0 : ℝ) 1, ℂ)) →L[ℂ]
        (C(Set.Icc (0 : ℝ) 1, ℂ) × C(Set.Icc (0 : ℝ) 1, ℂ))) where
  toFun M :=
    ((cIccMulLeft (M 0 0)).comp (.fst ℂ _ _) + (cIccMulLeft (M 0 1)).comp (.snd ℂ _ _)).prod
      ((cIccMulLeft (M 1 0)).comp (.fst ℂ _ _) + (cIccMulLeft (M 1 1)).comp (.snd ℂ _ _))
  map_one' := by ext ⟨u, v⟩ <;> simp [cIccMulLeft]
  map_mul' M N := by
    ext ⟨u, v⟩ <;> simp [cIccMulLeft, Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_assoc]
  map_zero' := by ext ⟨u, v⟩ <;> simp [cIccMulLeft]
  map_add' M N := by ext ⟨u, v⟩ <;> simp [cIccMulLeft, add_mul]
  commutes' c := by ext ⟨u, v⟩ <;> simp [Algebra.algebraMap_eq_smul_one, cIccMulLeft]

@[simp, grind =]
theorem mat2ContinuousMapToCLM_apply (M : Matrix (Fin 2) (Fin 2) C(Set.Icc (0 : ℝ) 1, ℂ))
    (uv : C(Set.Icc (0 : ℝ) 1, ℂ) × C(Set.Icc (0 : ℝ) 1, ℂ)) :
    mat2ContinuousMapToCLM M uv =
      (M 0 0 * uv.1 + M 0 1 * uv.2, M 1 0 * uv.1 + M 1 1 * uv.2) := by rfl

theorem mat2ContinuousMapToCLM_injective : Function.Injective mat2ContinuousMapToCLM := by
  intro M N hMN
  have h10 := DFunLike.congr_fun hMN (1, 0); have h01 := DFunLike.congr_fun hMN (0, 1)
  simp only [mat2ContinuousMapToCLM_apply, mul_one, mul_zero, add_zero, zero_add,
    Prod.mk.injEq] at h10 h01
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j; exacts [h10.1, h01.1, h10.2, h01.2]

/-- The image $\mathcal{A}_1$ of `mat2ContinuousMapToCLM` is a topologically closed subalgebra of
$\mathcal{B}(C([0, 1], \mathbb{C})^2)$ in which the image of `cIccDiagT` has a nonzero left
annihilator yet no nonzero idempotent left annihilator. -/
theorem isClosed_range_mat2ContinuousMapToCLM_and_annihilator_counterexample :
    IsClosed (mat2ContinuousMapToCLM.range :
      Set ((C(Set.Icc (0 : ℝ) 1, ℂ) × C(Set.Icc (0 : ℝ) 1, ℂ)) →L[ℂ]
        (C(Set.Icc (0 : ℝ) 1, ℂ) × C(Set.Icc (0 : ℝ) 1, ℂ)))) ∧
      HasNonzeroLeftAnnihilator
        (⟨mat2ContinuousMapToCLM cIccDiagT, ⟨cIccDiagT, rfl⟩⟩ : mat2ContinuousMapToCLM.range) ∧
      ¬ HasNonzeroIdempotentLeftAnnihilator
        (⟨mat2ContinuousMapToCLM cIccDiagT, ⟨cIccDiagT, rfl⟩⟩ : mat2ContinuousMapToCLM.range) := by
  let P := C(Set.Icc (0 : ℝ) 1, ℂ) × C(Set.Icc (0 : ℝ) 1, ℂ)
  let p10 : P := (1, 0); let p01 : P := (0, 1)
  refine ⟨?_, ?_, ?_⟩
  · have hset : (mat2ContinuousMapToCLM.range : Set (P →L[ℂ] P)) =
        ⋂ uv : P, {L : P →L[ℂ] P | L uv = ((L p10).1 * uv.1 + (L p01).1 * uv.2,
          (L p10).2 * uv.1 + (L p01).2 * uv.2)} := by
      ext L; simp only [SetLike.mem_coe, AlgHom.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun ⟨M, hM⟩ uv => ?_, fun hL => ?_⟩
      · rw [← hM, mat2ContinuousMapToCLM_apply, mat2ContinuousMapToCLM_apply,
          mat2ContinuousMapToCLM_apply]; simp [p10, p01]
      · refine ⟨!![(L p10).1, (L p01).1; (L p10).2, (L p01).2],
          ContinuousLinearMap.ext fun uv => ?_⟩
        rw [mat2ContinuousMapToCLM_apply]; exact (hL uv).symm
    rw [hset]; refine isClosed_iInter fun uv => ?_
    have hc10 : Continuous (fun L : P →L[ℂ] P => L p10) :=
      (ContinuousLinearMap.apply ℂ P p10).continuous
    have hc01 : Continuous (fun L : P →L[ℂ] P => L p01) :=
      (ContinuousLinearMap.apply ℂ P p01).continuous
    exact isClosed_eq (ContinuousLinearMap.apply ℂ P uv).continuous
      ((((continuous_fst.comp hc10).mul continuous_const).add
        ((continuous_fst.comp hc01).mul continuous_const)).prodMk
        (((continuous_snd.comp hc10).mul continuous_const).add
          ((continuous_snd.comp hc01).mul continuous_const)))
  · refine hasNonzeroLeftAnnihilator_iff.mpr
      ⟨⟨mat2ContinuousMapToCLM cIccDiagA, ⟨cIccDiagA, rfl⟩⟩, fun h0 => ?_, ?_⟩
    · have hval : mat2ContinuousMapToCLM cIccDiagA = mat2ContinuousMapToCLM 0 := by
        rw [map_zero]; exact congrArg Subtype.val h0
      exact cIccDiagA_ne_zero (mat2ContinuousMapToCLM_injective hval)
    · apply Subtype.ext
      change mat2ContinuousMapToCLM cIccDiagA * mat2ContinuousMapToCLM cIccDiagT = 0
      rw [← map_mul, cIccDiagA_mul_cIccDiagT, map_zero]
  · rw [hasNonzeroIdempotentLeftAnnihilator_iff]
    rintro ⟨⟨L, M, rfl⟩, hne0, hidem, hmul⟩
    exact not_hasNonzeroIdempotentLeftAnnihilator_cIccDiagT <|
      hasNonzeroIdempotentLeftAnnihilator_iff.mpr ⟨M,
        fun hM0 => hne0 (Subtype.ext (by simp [hM0])),
        mat2ContinuousMapToCLM_injective (by rw [map_mul]; exact congrArg Subtype.val hidem),
        mat2ContinuousMapToCLM_injective
          (by rw [map_mul, map_zero]; exact congrArg Subtype.val hmul)⟩

end Example25

section Example26Matrices

/-- Over any associative unital ring `R`, $\begin{bmatrix} a & 0 \\ 0 & 0 \end{bmatrix}$ factors
explicitly as the product of two idempotents. -/
theorem matrix_diag_zero_factorization {R : Type*} [Ring R] (a : R) :
    IsIdempotentElem (!![1, a - 1; (0 : R), 0] : Matrix (Fin 2) (Fin 2) R) ∧
      IsIdempotentElem (!![(1 : R), 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ∧
      (!![1, a - 1; (0 : R), 0] : Matrix (Fin 2) (Fin 2) R) * !![1, 0; 1, 0] =
        !![a, 0; 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> exact Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matrix_diag_zero_mem_idempotentPow_two {R : Type*} [Ring R] (a : R) :
    (!![a, 0; (0 : R), 0] : Matrix (Fin 2) (Fin 2) R) ∈
      idempotentPow (Matrix (Fin 2) (Fin 2) R) 2 :=
  let ⟨h1, h2, hp⟩ := matrix_diag_zero_factorization a
  mem_idempotentPow_two_iff.mpr ⟨_, _, h1, h2, hp⟩

/-- Over any associative unital ring `R`, $\begin{bmatrix} b c & 0 \\ 0 & 0 \end{bmatrix}$ factors
explicitly as the product of three idempotents. -/
theorem matrix_mul_diag_zero_factorization {R : Type*} [Ring R] (b c : R) :
    IsIdempotentElem (!![(1 : R), b; 0, 0] : Matrix (Fin 2) (Fin 2) R) ∧
      IsIdempotentElem (!![(0 : R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ∧
      IsIdempotentElem (!![(1 : R), 0; c, 0] : Matrix (Fin 2) (Fin 2) R) ∧
      (!![(1 : R), b; 0, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 0; 0, 1] * !![1, 0; c, 0] =
        !![b * c, 0; 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matrix_mul_diag_zero_mem_idempotentPow_three {R : Type*} [Ring R] (b c : R) :
    (!![b * c, 0; (0 : R), 0] : Matrix (Fin 2) (Fin 2) R) ∈
      idempotentPow (Matrix (Fin 2) (Fin 2) R) 3 := by
  obtain ⟨h1, h2, h3, hp⟩ := matrix_mul_diag_zero_factorization b c
  refine mem_idempotentPow_iff.mpr
    ⟨![!![1, b; 0, 0], !![0, 0; 0, 1], !![1, 0; c, 0]], fun i => ?_, ?_⟩
  · fin_cases i; exacts [h1, h2, h3]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact hp

/-- Over any associative unital ring `R`, $\begin{bmatrix} a & a b \\ 0 & 0 \end{bmatrix}$ factors
explicitly as the product of two idempotents. -/
theorem matrix_upper_mul_factorization {R : Type*} [Ring R] (a b : R) :
    IsIdempotentElem (!![(1 : R), a - 1 + b; 0, 0] : Matrix (Fin 2) (Fin 2) R) ∧
      IsIdempotentElem (!![(1 : R) - b, b * (1 - b); 1, b] : Matrix (Fin 2) (Fin 2) R) ∧
      (!![(1 : R), a - 1 + b; 0, 0] : Matrix (Fin 2) (Fin 2) R) *
        !![1 - b, b * (1 - b); 1, b] = !![a, a * b; 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> exact Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> noncomm_ring

theorem matrix_upper_mul_mem_idempotentPow_two {R : Type*} [Ring R] (a b : R) :
    (!![a, a * b; (0 : R), 0] : Matrix (Fin 2) (Fin 2) R) ∈
      idempotentPow (Matrix (Fin 2) (Fin 2) R) 2 :=
  let ⟨h1, h2, hp⟩ := matrix_upper_mul_factorization a b
  mem_idempotentPow_two_iff.mpr ⟨_, _, h1, h2, hp⟩

/-- Specialization of the two- and three-idempotent factorizations to `M_2(ℝ)`. -/
theorem real_matrix_examples (a b c : ℝ) :
    (!![a, 0; (0 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ idempotentPow (Matrix (Fin 2) (Fin 2) ℝ) 2 ∧
      (!![b * c, 0; (0 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈
        idempotentPow (Matrix (Fin 2) (Fin 2) ℝ) 3 ∧
      (!![a, a * b; (0 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈
        idempotentPow (Matrix (Fin 2) (Fin 2) ℝ) 2 :=
  ⟨matrix_diag_zero_mem_idempotentPow_two a, matrix_mul_diag_zero_mem_idempotentPow_three b c,
    matrix_upper_mul_mem_idempotentPow_two a b⟩

/-- Specialization of the two- and three-idempotent factorizations to $2 \times 2$ block matrices
over `Matrix (Fin r) (Fin r) R`. -/
theorem block_matrix_fin_r_examples {R : Type*} [Ring R] (r : ℕ)
    (a b c : Matrix (Fin r) (Fin r) R) :
    (!![a, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (Fin r) (Fin r) R)) ∈
        idempotentPow (Matrix (Fin 2) (Fin 2) (Matrix (Fin r) (Fin r) R)) 2 ∧
      (!![b * c, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (Fin r) (Fin r) R)) ∈
        idempotentPow (Matrix (Fin 2) (Fin 2) (Matrix (Fin r) (Fin r) R)) 3 ∧
      (!![a, a * b; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (Fin r) (Fin r) R)) ∈
        idempotentPow (Matrix (Fin 2) (Fin 2) (Matrix (Fin r) (Fin r) R)) 2 :=
  ⟨matrix_diag_zero_mem_idempotentPow_two a, matrix_mul_diag_zero_mem_idempotentPow_three b c,
    matrix_upper_mul_mem_idempotentPow_two a b⟩

/-- Rectangular block factorization on `Fin r ⊕ Fin m` whenever `r ≤ m`: any
`a : Matrix (Fin r) (Fin r) R` factors as `b * c` through `Fin m`, expressing
`Matrix.fromBlocks a 0 0 0` as a product of three idempotents. -/
theorem matrix_fromBlocks_mem_idempotentPow_three {R : Type*} [Ring R] {r m : ℕ} (hrm : r ≤ m)
    (a : Matrix (Fin r) (Fin r) R) :
    (∃ (b : Matrix (Fin r) (Fin m) R) (c : Matrix (Fin m) (Fin r) R), b * c = a ∧
      IsIdempotentElem (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) b
        (0 : Matrix (Fin m) (Fin r) R) 0) ∧
      IsIdempotentElem (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) R) 0 0
        (1 : Matrix (Fin m) (Fin m) R)) ∧
      IsIdempotentElem (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R)
        (0 : Matrix (Fin r) (Fin m) R) c 0) ∧
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) b (0 : Matrix (Fin m) (Fin r) R) 0 *
        Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) R) 0 0 (1 : Matrix (Fin m) (Fin m) R) *
        Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) (0 : Matrix (Fin r) (Fin m) R) c 0 =
        Matrix.fromBlocks a (0 : Matrix (Fin r) (Fin m) R) (0 : Matrix (Fin m) (Fin r) R) 0) ∧
      Matrix.fromBlocks a (0 : Matrix (Fin r) (Fin m) R) (0 : Matrix (Fin m) (Fin r) R) 0 ∈
        idempotentPow (Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) R) 3 := by
  let b : Matrix (Fin r) (Fin m) R := fun i j => if hj : j.1 < r then a i ⟨j.1, hj⟩ else 0
  let c : Matrix (Fin m) (Fin r) R := fun j k => if j.1 = k.1 then 1 else 0
  have hbc : b * c = a := Matrix.ext fun i k => by
    rw [Matrix.mul_apply]; let j0 : Fin m := ⟨k.1, Nat.lt_of_lt_of_le k.2 hrm⟩
    rw [Finset.sum_eq_single j0]
    · simp [b, c, j0, k.2]
    · intro j _ hjne; have hval : j.1 ≠ k.1 := fun h => hjne (Fin.ext h); simp [c, hval]
    · exact fun hj0 => absurd (Finset.mem_univ j0) hj0
  let E₁ : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) R := Matrix.fromBlocks 1 b 0 0
  let E₂ : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) R := Matrix.fromBlocks 0 0 0 1
  let E₃ : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) R := Matrix.fromBlocks 1 0 c 0
  have he1 : IsIdempotentElem E₁ := by simp [E₁, IsIdempotentElem, Matrix.fromBlocks_multiply]
  have he2 : IsIdempotentElem E₂ := by simp [E₂, IsIdempotentElem, Matrix.fromBlocks_multiply]
  have he3 : IsIdempotentElem E₃ := by simp [E₃, IsIdempotentElem, Matrix.fromBlocks_multiply]
  have hprod : E₁ * E₂ * E₃ = Matrix.fromBlocks a 0 0 0 := by
    simp [E₁, E₂, E₃, Matrix.fromBlocks_multiply, hbc]
  refine ⟨⟨b, c, hbc, he1, he2, he3, hprod⟩,
    mem_idempotentPow_iff.mpr ⟨![E₁, E₂, E₃], fun i => ?_, ?_⟩⟩
  · fin_cases i; exacts [he1, he2, he3]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact hprod

end Example26Matrices

section Example26Operators

section GeneralBlockOp

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- On `X = K ⊕ L` with `Jstar ∘L J = .id ℂ K`, `blockOp hKL a 0 0 0` factors into two continuous
idempotents. -/
theorem blockOp_diag_zero_factorization (hKL : K.IsTopCompl L)
    {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K) (a : K →L[ℂ] K) :
    IsIdempotentElem (blockOp hKL (.id ℂ K) ((a - .id ℂ K) ∘L Jstar) 0 0) ∧
      IsIdempotentElem (blockOp hKL (.id ℂ K) 0 J 0) ∧
      blockOp hKL (.id ℂ K) ((a - .id ℂ K) ∘L Jstar) 0 0 * blockOp hKL (.id ℂ K) 0 J 0 =
        blockOp hKL a 0 0 0 := by
  refine ⟨by rw [blockOp_isIdempotentElem_iff]; simp,
    by rw [blockOp_isIdempotentElem_iff]; simp, ?_⟩
  rw [blockOp_mul, blockOp_eq_iff]; refine ⟨?_, by simp, by simp, by simp⟩
  rw [id_comp, comp_assoc, hJJ, comp_id, add_sub_cancel]

theorem blockOp_diag_zero_mem_idempotentPow_two (hKL : K.IsTopCompl L)
    {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K) (a : K →L[ℂ] K) :
    blockOp hKL a 0 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 :=
  let ⟨h1, h2, hp⟩ := blockOp_diag_zero_factorization hKL hJJ a
  mem_idempotentPow_two_iff.mpr ⟨_, _, h1, h2, hp⟩

/-- On `X = K ⊕ L`, `blockOp hKL (b ∘L c) 0 0 0` factors into three continuous idempotents. -/
theorem blockOp_comp_diag_zero_factorization (hKL : K.IsTopCompl L)
    (b : L →L[ℂ] K) (c : K →L[ℂ] L) :
    IsIdempotentElem (blockOp hKL (.id ℂ K) b 0 0) ∧
      IsIdempotentElem (blockOp hKL 0 0 0 (.id ℂ L)) ∧
      IsIdempotentElem (blockOp hKL (.id ℂ K) 0 c 0) ∧
      blockOp hKL (.id ℂ K) b 0 0 * blockOp hKL 0 0 0 (.id ℂ L) *
        blockOp hKL (.id ℂ K) 0 c 0 = blockOp hKL (b ∘L c) 0 0 0 := by
  refine ⟨by rw [blockOp_isIdempotentElem_iff]; simp, by rw [blockOp_isIdempotentElem_iff]; simp,
    by rw [blockOp_isIdempotentElem_iff]; simp, ?_⟩
  rw [blockOp_mul, blockOp_mul, blockOp_eq_iff]; simp

theorem blockOp_comp_diag_zero_mem_idempotentPow_three (hKL : K.IsTopCompl L)
    (b : L →L[ℂ] K) (c : K →L[ℂ] L) :
    blockOp hKL (b ∘L c) 0 0 0 ∈ idempotentPow (X →L[ℂ] X) 3 := by
  obtain ⟨h1, h2, h3, hp⟩ := blockOp_comp_diag_zero_factorization hKL b c
  refine mem_idempotentPow_iff.mpr
    ⟨![blockOp hKL (.id ℂ K) b 0 0, blockOp hKL 0 0 0 (.id ℂ L), blockOp hKL (.id ℂ K) 0 c 0],
      fun i => ?_, ?_⟩
  · fin_cases i; exacts [h1, h2, h3]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact hp

/-- On `X = K ⊕ L` with `Jstar ∘L J = .id ℂ K`, `blockOp hKL a (a ∘L b) 0 0` factors into two
continuous idempotents. -/
theorem blockOp_upper_comp_factorization (hKL : K.IsTopCompl L)
    {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K)
    (a : K →L[ℂ] K) (b : L →L[ℂ] K) :
    IsIdempotentElem (blockOp hKL (.id ℂ K) ((a - .id ℂ K) ∘L Jstar + b) 0 0) ∧
      IsIdempotentElem (blockOp hKL (.id ℂ K - b ∘L J) (b - b ∘L J ∘L b) J (J ∘L b)) ∧
      blockOp hKL (.id ℂ K) ((a - .id ℂ K) ∘L Jstar + b) 0 0 *
        blockOp hKL (.id ℂ K - b ∘L J) (b - b ∘L J ∘L b) J (J ∘L b) =
        blockOp hKL a (a ∘L b) 0 0 := by
  have hJstarJ : ∀ k : K, Jstar (J k) = k := fun k => DFunLike.congr_fun hJJ k
  refine ⟨by rw [blockOp_isIdempotentElem_iff]; simp, ?_, ?_⟩
  · rw [blockOp_isIdempotentElem_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext u <;> simp [sub_eq_add_neg, add_assoc]
  · rw [blockOp_mul, blockOp_eq_iff]
    refine ⟨?_, ?_, by simp, by simp⟩ <;> ext u <;> simp [hJstarJ]

theorem blockOp_upper_comp_mem_idempotentPow_two (hKL : K.IsTopCompl L)
    {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K)
    (a : K →L[ℂ] K) (b : L →L[ℂ] K) :
    blockOp hKL a (a ∘L b) 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 :=
  let ⟨h1, h2, hp⟩ := blockOp_upper_comp_factorization hKL hJJ a b
  mem_idempotentPow_two_iff.mpr ⟨_, _, h1, h2, hp⟩

end GeneralBlockOp

/-- For any linear isometry `J : E →ₗᵢ[ℂ] F` between complete complex Hilbert spaces,
`J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap = .id ℂ E`. -/
theorem adjoint_comp_toContinuousLinearMap_of_linearIsometry {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (J : E →ₗᵢ[ℂ] F) :
    J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap = .id ℂ E := by
  ext x; refine ext_inner_right ℂ fun y => ?_
  rw [comp_apply, ContinuousLinearMap.adjoint_inner_left]; exact J.inner_map_map x y

/-- Hilbert specialization of the two-idempotent `blockOp` factorizations on `H = K ⊕ Kᗮ` given a
linear isometry `J : K →ₗᵢ[ℂ] Kᗮ`. -/
theorem hilbert_orthogonal_blockOp_mem_idempotentPow_two {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Submodule ℂ H} (hK : IsClosed (K : Set H))
    (J : K →ₗᵢ[ℂ] Kᗮ) (a : K →L[ℂ] K) (b : Kᗮ →L[ℂ] K) :
    blockOp (isTopCompl_orthogonal_of_isClosed hK) a 0 0 0 ∈ idempotentPow (H →L[ℂ] H) 2 ∧
      blockOp (isTopCompl_orthogonal_of_isClosed hK) a (a ∘L b) 0 0 ∈
        idempotentPow (H →L[ℂ] H) 2 := by
  have : CompleteSpace K := hK.completeSpace_coe
  have : CompleteSpace Kᗮ := (Submodule.isClosed_orthogonal K).completeSpace_coe
  have hJJ := adjoint_comp_toContinuousLinearMap_of_linearIsometry J
  exact ⟨blockOp_diag_zero_mem_idempotentPow_two (isTopCompl_orthogonal_of_isClosed hK) hJJ a,
    blockOp_upper_comp_mem_idempotentPow_two (isTopCompl_orthogonal_of_isClosed hK) hJJ a b⟩

private lemma mk_hilbertBasis_eq_topDim {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : Set E} (b : HilbertBasis w ℂ E) (hb : ⇑b = Subtype.val) :
    Cardinal.mk w = topDim ℂ E := by
  classical
  have hrange : Set.range b = w := by rw [hb, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  apply le_antisymm
  · obtain ⟨S, hS_dense, hS_card⟩ := exists_dense_span_card_eq_topDim ℂ E; rw [← hS_card]
    by_cases hS_fin : S.Finite
    · have : FiniteDimensional ℂ (Submodule.span ℂ S) := FiniteDimensional.span_of_finite ℂ hS_fin
      have hClosed := (Submodule.span ℂ S).isClosed_of_finiteDimensional
      have hTop : Submodule.span ℂ S = ⊤ := by
        rw [← SetLike.coe_set_eq, Submodule.top_coe, ← hClosed.closure_eq, hS_dense.closure_eq]
      calc Cardinal.mk w ≤ Module.rank ℂ E := b.orthonormal.linearIndependent.cardinal_le_rank
        _ = Module.rank ℂ (⊤ : Submodule ℂ E) := (rank_top ℂ E).symm
        _ = Module.rank ℂ (Submodule.span ℂ S) := by rw [hTop]
        _ ≤ Cardinal.mk S := rank_span_le S
    · have hS_inf : Cardinal.aleph0 ≤ Cardinal.mk S :=
        Cardinal.aleph0_le_mk_iff.mpr (Set.infinite_coe_iff.mpr hS_fin)
      let supp : S → Set w := fun x => {i : w | b.repr x.1 i ≠ 0}
      have hsupp_cnt : ∀ x : S, (supp x).Countable := fun x => by
        have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        refine ((lp.memℓp (b.repr x.1)).summable hp2).countable_support.mono fun i hi => ?_
        rw [Function.mem_support]; exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).ne'
      have huniv : (⋃ x : S, supp x) = Set.univ := by
        ext i; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, supp, Set.mem_ofPred_eq]
        by_contra hall; push Not at hall
        let φ : E →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : w ↦ ℂ) 2 i).comp
          b.repr.toContinuousLinearEquiv.toContinuousLinearMap
        have hcl_ker := Submodule.topologicalClosure_minimal _
          (Submodule.span_le.mpr fun s hs => hall ⟨s, hs⟩) φ.isClosed_ker
        have htop_ker : LinearMap.ker (φ : E →ₗ[ℂ] ℂ) = ⊤ :=
          top_unique ((Submodule.dense_iff_topologicalClosure_eq_top.mp hS_dense) ▸ hcl_ker)
        have hbi0 : φ (b i) = 0 := LinearMap.mem_ker.mp (htop_ker ▸ Submodule.mem_top)
        have hbi1 : φ (b i) = 1 := by
          change b.repr (b i) i = 1; rw [b.repr_self, lp.single_apply_self]
        exact one_ne_zero (hbi1.symm.trans hbi0)
      calc Cardinal.mk w = Cardinal.mk (Set.univ : Set w) := Cardinal.mk_univ.symm
        _ = Cardinal.mk (⋃ x : S, supp x) := by rw [huniv]
        _ ≤ Cardinal.sum (fun x : S => Cardinal.mk (supp x)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : S => Cardinal.aleph0) :=
            Cardinal.sum_le_sum _ _ fun x => (hsupp_cnt x).le_aleph0
        _ = Cardinal.mk S * Cardinal.aleph0 := by simp
        _ = Cardinal.mk S := Cardinal.mul_eq_left hS_inf hS_inf Cardinal.aleph0_ne_zero
  · have hd : Dense ((Submodule.span ℂ w : Submodule ℂ E) : Set E) := by
      rw [← hrange, Submodule.dense_iff_topologicalClosure_eq_top]; exact b.dense_span
    exact topDim_le_of_dense_span hd

private lemma exists_linearIsometry_of_topDim_le {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hdim : topDim ℂ E ≤ topDim ℂ F) : Nonempty (E →ₗᵢ[ℂ] F) := by
  obtain ⟨wE, bE, hbE⟩ := exists_hilbertBasis ℂ E
  obtain ⟨wF, bF, hbF⟩ := exists_hilbertBasis ℂ F
  have hcard : Cardinal.mk wE ≤ Cardinal.mk wF := by
    rwa [mk_hilbertBasis_eq_topDim bE hbE, mk_hilbertBasis_eq_topDim bF hbF]
  obtain ⟨emb⟩ := (Cardinal.le_def wE wF).mp hcard
  exact ⟨(bF.orthonormal.comp emb emb.injective).orthogonalFamily.linearIsometry.comp
    bE.repr.toLinearIsometry⟩

/-- For a bounded operator `T` with closed range on a complete complex Hilbert space `H` satisfying
`(range T)ᗮ = ker T` and `topDim ℂ (range T) ≤ topDim ℂ (ker T)`, `T` has block form
$\begin{bmatrix} T_1 & 0 \\ 0 & 0 \end{bmatrix}$ on `H = range T ⊕ ker T` with `T₁` invertible in
$\mathcal{B}(\mathcal{R}(T))$, and `T` is a product of two continuous idempotents. -/
theorem hilbert_closedRange_orth_ker_mem_idempotentPow_two {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hRangeClosed : IsClosed ((LinearMap.range (T : H →ₗ[ℂ] H)) : Set H))
    (hOrth : (LinearMap.range (T : H →ₗ[ℂ] H))ᗮ = LinearMap.ker (T : H →ₗ[ℂ] H))
    (hDim : topDim ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) ≤
      topDim ℂ (LinearMap.ker (T : H →ₗ[ℂ] H))) :
    ∃ hKL : (LinearMap.range (T : H →ₗ[ℂ] H)).IsTopCompl (LinearMap.ker (T : H →ₗ[ℂ] H)),
      T = blockOp hKL (block11 hKL T) 0 0 0 ∧ IsUnit (block11 hKL T) ∧
        T ∈ idempotentPow (H →L[ℂ] H) 2 := by
  let K := LinearMap.range (T : H →ₗ[ℂ] H); let L := LinearMap.ker (T : H →ₗ[ℂ] H)
  have : CompleteSpace K := hRangeClosed.completeSpace_coe
  have : CompleteSpace L := T.isClosed_ker.completeSpace_coe
  have hKL : K.IsTopCompl L := by
    dsimp only [K, L]; rw [← hOrth]; exact isTopCompl_orthogonal_of_isClosed hRangeClosed
  obtain ⟨h21, h22⟩ := (range_le_left_iff_blocks_eq_zero hKL T).mp le_rfl
  have h12 : block12 hKL T = 0 := by
    ext l; have hl0 : T (l : H) = 0 := l.2; rw [block12_apply, hl0, map_zero, zero_apply]
  have hT_eq : T = blockOp hKL (block11 hKL T) 0 0 0 := by
    conv_lhs => rw [← blockOp_blocks hKL T, h12, h21, h22]
  have hUnit : IsUnit (block11 hKL T) := by
    have hinj : Function.Injective (block11 hKL T) := fun k₁ k₂ hk => by
      have h0 : block11 hKL T (k₁ - k₂) = 0 := by rw [map_sub, hk, sub_self]
      rw [block11_apply, Submodule.projectionOntoL_apply_eq_zero_iff] at h0
      have hTk : T ((k₁ - k₂ : K) : H) ∈ K ⊓ L := ⟨⟨_, rfl⟩, h0⟩
      rw [hKL.isCompl.inf_eq_bot, Submodule.mem_bot] at hTk
      have hmemL : ((k₁ - k₂ : K) : H) ∈ K ⊓ L := ⟨SetLike.coe_mem _, hTk⟩
      rw [hKL.isCompl.inf_eq_bot, Submodule.mem_bot] at hmemL
      exact sub_eq_zero.mp (Subtype.ext hmemL)
    have hsurj : Function.Surjective (block11 hKL T) := fun y => by
      rcases y.2 with ⟨x, hx⟩
      let k : K := K.projectionOntoL L hKL x; let l : L := L.projectionOntoL K hKL.symm x
      have hsum : (k : H) + (l : H) = x := Submodule.projectionL_add_projectionL_eq_self hKL x
      have hl0 : T (l : H) = 0 := l.2
      have hTk : T (k : H) = y.1 := by
        calc T (k : H) = T ((k : H) + (l : H)) - T (l : H) := by rw [map_add, add_sub_cancel_right]
          _ = T x - 0 := by rw [hsum, hl0]
          _ = y.1 := by rw [sub_zero]; exact hx
      refine ⟨k, Subtype.ext ?_⟩
      rw [block11_apply, hTk, Submodule.coe_projectionOntoL_apply,
        (Submodule.projectionL_eq_self_iff hKL y.1).mpr y.2]
    let e : K ≃L[ℂ] K := (LinearEquiv.ofBijective (block11 hKL T : K →ₗ[ℂ] K)
      ⟨hinj, hsurj⟩).toContinuousLinearEquivOfContinuous (block11 hKL T).continuous
    exact ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext e.apply_symm_apply,
      ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩
  obtain ⟨J⟩ := exists_linearIsometry_of_topDim_le hDim
  have hJJ := adjoint_comp_toContinuousLinearMap_of_linearIsometry J
  exact ⟨hKL, hT_eq, hUnit,
    hT_eq ▸ blockOp_diag_zero_mem_idempotentPow_two hKL hJJ (block11 hKL T)⟩

end Example26Operators

end Papers.arxiv_2411_10118
