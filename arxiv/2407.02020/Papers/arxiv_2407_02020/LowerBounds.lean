module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02020.DecentralizedModel
public import Papers.arxiv_2407_02020.PathGraphSpectrum
public import Papers.arxiv_2407_02020.TridiagonalHardInstance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Three-Group Hard-Instance Oracles and Step-Count Lower Bounds

Formalizes Appendix C.4–C.5, Appendix A's consensus-to-coupled
communication penalty, and condition-number domain
counterexamples in Yarmoshik, Rogozin, Kiselev, Dorin, Gasnikov, and Kovalev, *Decentralized
Optimization with Coupled Constraints* (`arXiv:2407.02020`). The united single-algorithm Theorem 2
lower bounds (with universal constants across all `1 ≤ κ_A` and `1 ≤ κ_W`, together with the
conjugate-gradient counterexample on Appendix C.5's unconstrained block) are formalized in
`Papers.arxiv_2407_02020.UnitedLowerBounds`.

## Main declarations

* `hardDualConjGrad`, `hasGradientAt_hardDualConj`, `hardFirstOrderOracleSpec`,
  `isThreeGroupStructuredOracle_hardFirstOrderOracleSpec`: first-order oracle specification and
  prefix-propagation proof for the three-group tridiagonal hard instance.
* `supportIndex_le_anyGraphWaveBound`, `iterate_coord_eq_zero_of_one_add_two_mul_comm_le`:
  general-graph communication prefix support bound for `1 ≤ κ_W < 3`.
* `unconstrainedHardGrad`, `hasGradientAt_unconstrainedHardObj_grad`,
  `unconstrainedPrimalOracleSpec`, `iterate_coord_eq_zero_of_gradRoundCount_le`, `unitedHardObj`,
  `unitedConstraintOp`, `isSmoothStronglyConvex_unitedHardObj`: Appendix C.5 decoupled
  unconstrained block (under primal-only gradients) and united objective/constraint operators.
* `geom_pow_le_eps_imp_exponent_ge`, `neg_log_geomDecayRatio_le`, `hardDecayParam`,
  `hardDecayConst`, `hardDecayConst_le_sixteen`, `neg_log_geomDecayRatio_hard_le`,
  `neg_log_geomDecayRatio_unconstrained_le`: logarithmic-to-geometric decay bounds.
* `commRoundCount_ge_of_pathGraph_hardInstance`, `commRoundCount_ge_of_completeThree_hardInstance`,
  `matMulRoundCount_ge_of_hardInstance`, `gradRoundCount_ge_of_unconstrainedHardInstance`:
  explicit communication, matrix-multiplication, and primal-gradient round lower bounds.
* `isGossipMatrix_weightedPathLapMatrix`, `isGossipMatrix_weightedCompleteThreeLapMatrix`,
  `tridiagQuadObj_stationarity`, `consensus_coupled_comm_lowerBound_corollary`: gossip matrix
  verifications, tridiagonal stationarity, and Appendix A consensus-to-coupled penalty.
* `not_exists_matrix_condRatio_lt_one`, `not_exists_coupledRegular_cond_lt_one`,
  `hatLA_nonpos_of_cond_le_three_halves`: compiling counterexamples for `κ_W < 1`, `κ_A < 1`, and
  `hatLA ≤ 0` when `κ_A ≤ 3 / 2`.

## Source correspondence

* Appendix A (`\label{sec:consensus_vs_coupled}`, lines 720–723):
  `consensus_coupled_comm_lowerBound_corollary`.
* Appendix C.4 (`\eqref{eq:lower_bound_communications}`,
  `\eqref{eq:lower_bound_matrix_communications}`, lines 1219–1234): `hardFirstOrderOracleSpec`,
  `isThreeGroupStructuredOracle_hardFirstOrderOracleSpec`, `geom_pow_le_eps_imp_exponent_ge`,
  `commRoundCount_ge_of_pathGraph_hardInstance`, `commRoundCount_ge_of_completeThree_hardInstance`,
  `matMulRoundCount_ge_of_hardInstance`.
* Appendix C.5 (`\label{prob:lower_united_function}`, lines 1252–1276):
  `unconstrainedHardGrad`, `unconstrainedPrimalOracleSpec`, `unitedHardObj`,
  `unitedConstraintOp`, `isSmoothStronglyConvex_unitedHardObj`,
  `gradRoundCount_ge_of_unconstrainedHardInstance`.

## Formalization Notes

* In `\label{thm:lower_bounds}`, the hypotheses `κ_A, κ_W > 0` permit `0 < κ_W < 1` and
  `0 < κ_A < 1`, which are impossible (`not_exists_matrix_condRatio_lt_one`,
  `not_exists_coupledRegular_cond_lt_one`); moreover, `\hat{L}_A = L_A / 2 - (3 / 4) μ_A` in
  Appendix C.3 requires `κ_A > 3 / 2` to be positive (`hatLA_nonpos_of_cond_le_three_halves`).
* Appendix C.5's unscaled `(L_f / 8) uᵀ M u + (μ_f / 2) ‖u‖²` fails `L_f`-smoothness
  (`not_isSmoothStronglyConvex_paperUnconstrainedHardObj` in `TridiagonalHardInstance`);
  `unitedHardObj` uses `unconstrainedHardObj` scaled by `L_f - μ_f`. Furthermore,
  `unconstrainedPrimalOracleSpec` restricts `.grad` rounds to primal gradients `∇ v_i(u)` because
  including `∇ v_i^*(y)` solves `min v_i` in 1 round (formalized in `UnitedLowerBounds`).
-/

public section

open Filter PaperLib.Optimization.FirstOrder Set SimpleGraph
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_02020

/-! ### 1. Hard-Instance First-Order Oracles and Support Propagation -/

/-- Gradient `∇ f_i^*(v) = ((1 / μ_f) v_1 - c e_0, (1 / L_f) v_2)` of `hardDualConj μ_f L_f c`
on `ProdSeqHilbert`. -/
noncomputable def hardDualConjGrad (μ_f L_f c : ℝ) (v : ProdSeqHilbert) : ProdSeqHilbert :=
  WithLp.toLp 2 ((1 / μ_f) • v.ofLp.1 - lp.single 2 0 c, (1 / L_f) • v.ofLp.2)

private lemma hardDualConjGrad_def_aux (μ_f L_f c : ℝ) (v : ProdSeqHilbert) :
    hardDualConjGrad μ_f L_f c v =
      WithLp.toLp 2 ((1 / μ_f) • v.ofLp.1 - lp.single 2 0 c, (1 / L_f) • v.ofLp.2) := rfl

/-- Definitional unfolding of `hardDualConjGrad`. -/
theorem hardDualConjGrad_def (μ_f L_f c : ℝ) (v : ProdSeqHilbert) :
    hardDualConjGrad μ_f L_f c v =
      WithLp.toLp 2 ((1 / μ_f) • v.ofLp.1 - lp.single 2 0 c, (1 / L_f) • v.ofLp.2) :=
  hardDualConjGrad_def_aux μ_f L_f c v

private lemma hardDualConjGrad_apply_fst_aux (μ_f L_f c : ℝ) (v : ProdSeqHilbert) (k : ℕ) :
    (hardDualConjGrad μ_f L_f c v).ofLp.1 k =
      (1 / μ_f) * v.ofLp.1 k - lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 c k := rfl

/-- First coordinate evaluation of `hardDualConjGrad`. -/
theorem hardDualConjGrad_apply_fst (μ_f L_f c : ℝ) (v : ProdSeqHilbert) (k : ℕ) :
    (hardDualConjGrad μ_f L_f c v).ofLp.1 k =
      (1 / μ_f) * v.ofLp.1 k - lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 c k :=
  hardDualConjGrad_apply_fst_aux μ_f L_f c v k

private lemma hardDualConjGrad_apply_snd_aux (μ_f L_f c : ℝ) (v : ProdSeqHilbert) (k : ℕ) :
    (hardDualConjGrad μ_f L_f c v).ofLp.2 k = (1 / L_f) * v.ofLp.2 k := rfl

/-- Second coordinate evaluation of `hardDualConjGrad`. -/
theorem hardDualConjGrad_apply_snd (μ_f L_f c : ℝ) (v : ProdSeqHilbert) (k : ℕ) :
    (hardDualConjGrad μ_f L_f c v).ofLp.2 k = (1 / L_f) * v.ofLp.2 k :=
  hardDualConjGrad_apply_snd_aux μ_f L_f c v k

/-- Fréchet gradient verification for `hardDualConj μ_f L_f c`. -/
theorem hasGradientAt_hardDualConj (μ_f L_f c : ℝ) (v : ProdSeqHilbert) :
    HasGradientAt (hardDualConj μ_f L_f c) (hardDualConjGrad μ_f L_f c v) v := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let pL := WithLp.fstL 2 ℝ SeqHilbert SeqHilbert
  let tL := WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
  have h1 := ((hasFDerivAt_half_norm_sq v.ofLp.1).comp v pL.hasFDerivAt).const_smul (1 / μ_f)
  have h2 := ((hasFDerivAt_half_norm_sq v.ofLp.2).comp v tL.hasFDerivAt).const_smul (1 / L_f)
  have h3 : HasFDerivAt (fun x : ProdSeqHilbert ↦ c * x.ofLp.1 0)
      ((c • innerSL ℝ (lp.single 2 0 1)).comp pL) v := by
    have heq : (fun x : ProdSeqHilbert ↦ c * x.ofLp.1 0) =
        ⇑((c • innerSL ℝ (lp.single 2 0 1)).comp pL) := by
      ext x; simp [pL, lp.inner_single_left]
    rw [heq]; exact ContinuousLinearMap.hasFDerivAt _
  convert (h1.add h2).sub h3 using 1
  · ext x; dsimp only [pL, tL]
    simp only [hardDualConj_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst, WithLp.snd,
      one_div, mul_inv]
    rw [mul_comm (2⁻¹ : ℝ) μ_f⁻¹, mul_comm (2⁻¹ : ℝ) L_f⁻¹, mul_assoc, mul_assoc]
  · ext h
    have hs : ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 c, h.ofLp.1⟫_ℝ =
        c * ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, h.ofLp.1⟫_ℝ := by
      rw [lp.inner_single_left, lp.inner_single_left]
      simp only [WithLp.ofLp_fst, RCLike.inner_apply, conj_trivial, mul_one]
      rw [mul_comm]
    dsimp only [pL, tL]
    simp only [hardDualConjGrad_def, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
      WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst, WithLp.snd, hs]
    exact sub_add_eq_add_sub _ _ _

/-- First-order decentralized oracle specification for the three-group tridiagonal hard instance
on `3 * m` nodes. -/
noncomputable def hardFirstOrderOracleSpec (m : ℕ) (μ_f L_f μ_A L_A : ℝ) :
    FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert where
  gradSet i x :=
    {hardPrimalGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x,
     hardDualConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x}
  matMulPrimal i y := (hardConstraintOp m μ_A L_A i).adjoint y
  matMulDual i x := hardConstraintOp m μ_A L_A i x
  b _ := 0

private lemma hardFirstOrderOracleSpec_def_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) :
    hardFirstOrderOracleSpec m μ_f L_f μ_A L_A =
      { gradSet := fun i x ↦
          {hardPrimalGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x,
           hardDualConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x}
        matMulPrimal := fun i y ↦ (hardConstraintOp m μ_A L_A i).adjoint y
        matMulDual := fun i x ↦ hardConstraintOp m μ_A L_A i x
        b := fun _ ↦ 0 } := rfl

/-- Definitional unfolding of `hardFirstOrderOracleSpec`. -/
theorem hardFirstOrderOracleSpec_def (m : ℕ) (μ_f L_f μ_A L_A : ℝ) :
    hardFirstOrderOracleSpec m μ_f L_f μ_A L_A =
      { gradSet := fun i x ↦
          {hardPrimalGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x,
           hardDualConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x}
        matMulPrimal := fun i y ↦ (hardConstraintOp m μ_A L_A i).adjoint y
        matMulDual := fun i x ↦ hardConstraintOp m μ_A L_A i x
        b := fun _ ↦ 0 } :=
  hardFirstOrderOracleSpec_def_aux m μ_f L_f μ_A L_A

private lemma hardFirstOrderOracleSpec_gradSet_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (x : ProdSeqHilbert) : (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).gradSet i x =
      {hardPrimalGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x,
       hardDualConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x} := rfl

@[simp, grind =]
theorem hardFirstOrderOracleSpec_gradSet (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (x : ProdSeqHilbert) : (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).gradSet i x =
      {hardPrimalGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x,
       hardDualConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) x} :=
  hardFirstOrderOracleSpec_gradSet_aux m μ_f L_f μ_A L_A i x

private lemma hardFirstOrderOracleSpec_matMulPrimal_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ)
    (i : Fin (3 * m)) (y : SeqHilbert) :
    (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).matMulPrimal i y =
      (hardConstraintOp m μ_A L_A i).adjoint y := rfl

@[simp, grind =]
theorem hardFirstOrderOracleSpec_matMulPrimal (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (y : SeqHilbert) : (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).matMulPrimal i y =
      (hardConstraintOp m μ_A L_A i).adjoint y :=
  hardFirstOrderOracleSpec_matMulPrimal_aux m μ_f L_f μ_A L_A i y

private lemma hardFirstOrderOracleSpec_matMulDual_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ)
    (i : Fin (3 * m)) (x : ProdSeqHilbert) :
    (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).matMulDual i x =
      hardConstraintOp m μ_A L_A i x := rfl

@[simp, grind =]
theorem hardFirstOrderOracleSpec_matMulDual (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (x : ProdSeqHilbert) : (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).matMulDual i x =
      hardConstraintOp m μ_A L_A i x :=
  hardFirstOrderOracleSpec_matMulDual_aux m μ_f L_f μ_A L_A i x

private lemma hardFirstOrderOracleSpec_b_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m)) :
    (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).b i = 0 := rfl

@[simp, grind =]
theorem hardFirstOrderOracleSpec_b (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m)) :
    (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A).b i = 0 :=
  hardFirstOrderOracleSpec_b_aux m μ_f L_f μ_A L_A i

/-- The hard-instance oracle satisfies the three-group support-propagation structure. -/
theorem isThreeGroupStructuredOracle_hardFirstOrderOracleSpec (m : ℕ) (μ_f L_f μ_A L_A : ℝ) :
    IsThreeGroupStructuredOracle m (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A) where
  b_eq_zero _ := rfl
  gradSet_maps_prefix i s {x} hx := by
    rw [mem_prodPrefixSubspace_iff, mem_seqPrefixSubspace_iff_eq_zero_of_le,
      mem_seqPrefixSubspace_iff_eq_zero_of_le] at hx
    rintro w (rfl | rfl) <;>
      rw [SetLike.mem_coe, mem_prodPrefixSubspace_iff, mem_seqPrefixSubspace_iff_eq_zero_of_le,
        mem_seqPrefixSubspace_iff_eq_zero_of_le]
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.max_le.mp hk with ⟨hsk, hk1⟩
        rw [hardPrimalGrad_def]
        simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          hx.1 k hsk, lp.single_apply_ne _ _ _ (by omega : k ≠ 0), add_zero, mul_zero]
      · rcases Nat.max_le.mp hk with ⟨hsk, _⟩
        rw [hardPrimalGrad_def]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx.2 k hsk, mul_zero]
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.max_le.mp hk with ⟨hsk, hk1⟩
        simp only [hardDualConjGrad_apply_fst, hx.1 k hsk,
          lp.single_apply_ne _ _ _ (by omega : k ≠ 0), mul_zero, sub_zero]
      · rcases Nat.max_le.mp hk with ⟨hsk, _⟩
        simp only [hardDualConjGrad_apply_snd, hx.2 k hsk, mul_zero]
  matMulPrimal_maps_groupOne i hi s {y} hy := by
    rw [mem_seqPrefixSubspace_iff_eq_zero_of_le] at hy
    rw [hardFirstOrderOracleSpec_matMulPrimal, hardConstraintOp_adjoint_apply_left m μ_A L_A hi,
      mem_prodPrefixSubspace_iff, mem_seqPrefixSubspace_iff_eq_zero_of_le,
      mem_seqPrefixSubspace_iff_eq_zero_of_le]
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hsl : s ≤ l := by omega
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        E1Op_eq_zero_of_ge (s := s) hy hsl, mul_zero]
    · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hy l (by omega), mul_zero]
  matMulDual_maps_groupOne i hi s {x} hx := by
    rw [mem_prodPrefixSubspace_iff, mem_seqPrefixSubspace_iff_eq_zero_of_le,
      mem_seqPrefixSubspace_iff_eq_zero_of_le] at hx
    rw [hardFirstOrderOracleSpec_matMulDual, hardConstraintOp_apply_left m μ_A L_A hi,
      mem_seqPrefixSubspace_iff_eq_zero_of_le]
    intro l hl
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hx.2 l (by omega), mul_zero, add_zero]
    suffices hE : (E1Op.adjoint x.ofLp.1) l = 0 by rw [hE, mul_zero]
    rcases Nat.even_or_odd s with ⟨k₀, rfl⟩ | ⟨k₀, rfl⟩
    · exact E1Op_adjoint_eq_zero_of_ge (s := k₀ + k₀) hx.1 (by omega)
    · cases l with
      | zero => omega
      | succ n =>
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k + 1 = 2 * k + 1 by omega, E1Op_adjoint_apply_odd, hx.1 _ (by omega)]
        · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, E1Op_adjoint_apply_even_succ,
            hx.1 _ (by omega), neg_zero]
  matMulPrimal_eq_zero_groupTwo i hi₁ hi₂ y := by
    rw [hardFirstOrderOracleSpec_matMulPrimal,
      hardConstraintOp_adjoint_apply_middle m μ_A L_A hi₁ hi₂]
  matMulDual_eq_zero_groupTwo i hi₁ hi₂ x := by
    rw [hardFirstOrderOracleSpec_matMulDual, hardConstraintOp_apply_middle m μ_A L_A hi₁ hi₂]
  matMulPrimal_maps_groupThree i hi s {y} hy := by
    rw [mem_seqPrefixSubspace_iff_eq_zero_of_le] at hy
    rw [hardFirstOrderOracleSpec_matMulPrimal, hardConstraintOp_adjoint_apply_right m μ_A L_A hi,
      mem_prodPrefixSubspace_iff, mem_seqPrefixSubspace_iff_eq_zero_of_le,
      mem_seqPrefixSubspace_iff_eq_zero_of_le]
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hsl : s ≤ l := by omega
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        E2Op_eq_zero_of_ge (s := s) hy hsl, mul_zero]
    · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hy l (by omega), mul_zero]
  matMulDual_maps_groupThree i hi s {x} hx := by
    rw [mem_prodPrefixSubspace_iff, mem_seqPrefixSubspace_iff_eq_zero_of_le,
      mem_seqPrefixSubspace_iff_eq_zero_of_le] at hx
    rw [hardFirstOrderOracleSpec_matMulDual, hardConstraintOp_apply_right m μ_A L_A hi,
      mem_seqPrefixSubspace_iff_eq_zero_of_le]
    intro l hl
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hx.2 l (by omega), mul_zero, add_zero]
    suffices hE : (E2Op.adjoint x.ofLp.1) l = 0 by rw [hE, mul_zero]
    rcases Nat.even_or_odd s with ⟨k₀, rfl⟩ | ⟨k₀, rfl⟩
    · rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega, E2Op_adjoint_apply_even, hx.1 _ (by omega)]
      · rw [E2Op_adjoint_apply_odd, hx.1 _ (by omega), neg_zero]
    · exact E2Op_adjoint_eq_zero_of_ge (s := 2 * k₀ + 1) hx.1 (by omega)

private theorem exists_prefix_support_of_structured {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (sched : ℕ → DecentralizedRound) (k : ℕ) :
    ∃ s₀ : ℕ, ∀ i : Fin (3 * m),
      sharedMem G spec sched k i ≤ seqPrefixSubspace s₀ ∧
      localMem G spec sched k i ≤ prodPrefixSubspace s₀ := by
  classical
  induction k with
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨s₀, hs₀⟩ := ih
    cases hsched : sched k
    · refine ⟨s₀ + 1, fun i ↦ ?_⟩
      rw [sharedMem_succ_grad G spec hsched i, localMem_succ_grad G spec hsched i]
      refine ⟨le_trans (hs₀ i).1 (seqPrefixSubspace_mono (by omega)), Submodule.span_le.mpr ?_⟩
      rintro x (hx | hx)
      · exact prodPrefixSubspace_mono (by omega) ((hs₀ i).2 hx)
      · rw [Set.mem_iUnion₂] at hx; obtain ⟨y, hy, hxy⟩ := hx
        exact prodPrefixSubspace_mono (by omega) (hspec.gradSet_maps_prefix i s₀ ((hs₀ i).2 hy) hxy)
    · refine ⟨s₀ + 2, fun i ↦ ?_⟩
      rw [sharedMem_succ_matMul G spec hsched i, localMem_succ_matMul G spec hsched i]
      by_cases hi1 : i.val < m
      · refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
        · rintro z (hz | rfl | ⟨x, hx, rfl⟩)
          · exact seqPrefixSubspace_mono (by omega) ((hs₀ i).1 hz)
          · rw [hspec.b_eq_zero i]; exact Submodule.zero_mem _
          · exact seqPrefixSubspace_mono (by omega)
              (hspec.matMulDual_maps_groupOne i hi1 s₀ ((hs₀ i).2 hx))
        · rintro x (hx | rfl | ⟨y, hy, rfl⟩)
          · exact prodPrefixSubspace_mono (by omega) ((hs₀ i).2 hx)
          · rw [hspec.b_eq_zero i]
            exact prodPrefixSubspace_mono (by omega)
              (hspec.matMulPrimal_maps_groupOne i hi1 s₀ (Submodule.zero_mem _))
          · exact prodPrefixSubspace_mono (by omega)
              (hspec.matMulPrimal_maps_groupOne i hi1 s₀ ((hs₀ i).1 hy))
      · by_cases hi2 : i.val < 2 * m
        · refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
          · rintro z (hz | rfl | ⟨x, _, rfl⟩)
            · exact seqPrefixSubspace_mono (by omega) ((hs₀ i).1 hz)
            · rw [hspec.b_eq_zero i]; exact Submodule.zero_mem _
            · rw [hspec.matMulDual_eq_zero_groupTwo i (by omega) hi2 x]; exact Submodule.zero_mem _
          · rintro x (hx | rfl | ⟨y, _, rfl⟩)
            · exact prodPrefixSubspace_mono (by omega) ((hs₀ i).2 hx)
            · rw [hspec.matMulPrimal_eq_zero_groupTwo i (by omega) hi2 (spec.b i)]
              exact Submodule.zero_mem _
            · rw [hspec.matMulPrimal_eq_zero_groupTwo i (by omega) hi2 y]
              exact Submodule.zero_mem _
        · refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
          · rintro z (hz | rfl | ⟨x, hx, rfl⟩)
            · exact seqPrefixSubspace_mono (by omega) ((hs₀ i).1 hz)
            · rw [hspec.b_eq_zero i]; exact Submodule.zero_mem _
            · exact seqPrefixSubspace_mono (by omega)
                (hspec.matMulDual_maps_groupThree i (by omega) s₀ ((hs₀ i).2 hx))
          · rintro x (hx | rfl | ⟨y, hy, rfl⟩)
            · exact prodPrefixSubspace_mono (by omega) ((hs₀ i).2 hx)
            · rw [hspec.b_eq_zero i]
              exact prodPrefixSubspace_mono (by omega)
                (hspec.matMulPrimal_maps_groupThree i (by omega) s₀ (Submodule.zero_mem _))
            · exact prodPrefixSubspace_mono (by omega)
                (hspec.matMulPrimal_maps_groupThree i (by omega) s₀ ((hs₀ i).1 hy))
    · refine ⟨s₀, fun i ↦ ?_⟩
      rw [sharedMem_succ_comm G spec hsched i, localMem_succ_comm G spec hsched i]
      exact ⟨iSup₂_le fun j _ ↦ (hs₀ j).1, (hs₀ i).2⟩

/-- General-graph wave-front support bound: on any graph `G` on `3 * m` nodes, after `q`
communication rounds, node `i`'s support index is at most `1 + 2 * q` on `V_1` and `2 + 2 * q`
elsewhere. -/
theorem supportIndex_le_anyGraphWaveBound {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i) ≤
      if i.val < m then 1 + 2 * commRoundCount sched k else 2 + 2 * commRoundCount sched k := by
  classical
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases hsched : sched k
    · have hcomm : commRoundCount sched (k + 1) = commRoundCount sched k := by simp [hsched]
      rw [hcomm]; have hstep := supportIndex_grad_step G hspec hsched i; have hprev := ih i
      split_ifs at hprev ⊢ <;> omega
    · have hcomm : commRoundCount sched (k + 1) = commRoundCount sched k := by simp [hsched]
      rw [hcomm]; have hprev := ih i
      by_cases hi1 : i.val < m
      · have hstep := supportIndex_matMul_step_groupOne G hspec hsched i hi1
        dsimp only at hstep; simp only [hi1, ↓reduceIte] at hprev ⊢; omega
      · by_cases hi2 : i.val < 2 * m
        · have hstep := supportIndex_matMul_step_groupTwo G hspec hsched i (by omega) hi2
          simp only [hi1, ↓reduceIte] at hprev ⊢; omega
        · have hstep := supportIndex_matMul_step_groupThree G hspec hsched i (by omega)
          dsimp only at hstep; simp only [hi1, ↓reduceIte] at hprev ⊢; omega
    · have hcomm : commRoundCount sched (k + 1) = commRoundCount sched k + 1 := by simp [hsched]
      rw [hcomm]
      refine le_trans (supportIndex_comm_step G hspec hsched i) (Finset.sup_le fun j _ ↦ ?_)
      split_ifs with hj hi_if <;> [skip; skip; exact Nat.zero_le _; exact Nat.zero_le _] <;>
        (have hprev := ih j; split_ifs at hprev <;> omega)

/-- Coordinate vanishing consequence on any `3 * m`-vertex graph: every iterate of a node in `V_1`
vanishes on coordinates `l ≥ 1 + 2 * commRoundCount alg.sched k`. -/
theorem iterate_coord_eq_zero_of_one_add_two_mul_comm_le {m : ℕ} {G : SimpleGraph (Fin (3 * m))}
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (alg : FirstOrderDecentralizedAlg (3 * m) G spec) (k : ℕ) {i : Fin (3 * m)} (hi : i.val < m)
    {l : ℕ} (hl : 1 + 2 * commRoundCount alg.sched k ≤ l) :
    (alg.iterate k i).ofLp.1 l = 0 ∧ (alg.iterate k i).ofLp.2 l = 0 := by
  obtain ⟨s₀, hs₀⟩ := exists_prefix_support_of_structured G hspec alg.sched k
  have hs := supportIndex_le_anyGraphWaveBound G hspec alg.sched k i
  simp only [hi, ↓reduceIte] at hs
  have hmem := mem_prodPrefixSubspace_iff.mp <|
    le_prodPrefixSubspace_of_nodeSupportIndex_le (hs₀ i).1 (hs₀ i).2
      (le_trans hs hl) (alg.adapted k i)
  exact ⟨mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem.1 l le_rfl,
    mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem.2 l le_rfl⟩

/-- Gradient `∇ v_i(u) = ((L_f - μ_f) / 4) M u + μ_f u - ((L_f - μ_f) / 4) e_0` of
`unconstrainedHardObj μ_f L_f` on `SeqHilbert`. -/
noncomputable def unconstrainedHardGrad (μ_f L_f : ℝ) (u : SeqHilbert) : SeqHilbert :=
  ((L_f - μ_f) / 4) • tridiagOp u + μ_f • u - ((L_f - μ_f) / 4) • lp.single 2 0 1

private lemma unconstrainedHardGrad_def_aux (μ_f L_f : ℝ) (u : SeqHilbert) :
    unconstrainedHardGrad μ_f L_f u =
      ((L_f - μ_f) / 4) • tridiagOp u + μ_f • u - ((L_f - μ_f) / 4) • lp.single 2 0 1 := rfl

/-- Definitional unfolding of `unconstrainedHardGrad`. -/
theorem unconstrainedHardGrad_def (μ_f L_f : ℝ) (u : SeqHilbert) :
    unconstrainedHardGrad μ_f L_f u =
      ((L_f - μ_f) / 4) • tridiagOp u + μ_f • u - ((L_f - μ_f) / 4) • lp.single 2 0 1 :=
  unconstrainedHardGrad_def_aux μ_f L_f u

/-- Fréchet gradient verification for `unconstrainedHardObj μ_f L_f`. -/
theorem hasGradientAt_unconstrainedHardObj_grad (μ_f L_f : ℝ) (u : SeqHilbert) :
    HasGradientAt (unconstrainedHardObj μ_f L_f) (unconstrainedHardGrad μ_f L_f u) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun x : SeqHilbert ↦ ((L_f - μ_f) / 8) * ⟪x, tridiagOp x⟫_ℝ)
      (((L_f - μ_f) / 4) • innerSL ℝ (tridiagOp u)) u := by
    have hinner := (hasFDerivAt_id (𝕜 := ℝ) u).inner ℝ (tridiagOp.hasFDerivAt (x := u))
    convert hinner.const_mul ((L_f - μ_f) / 8) using 1
    · ext x; simp only [id_eq]
    · ext h
      have hsym : ⟪tridiagOp u, h⟫_ℝ = ⟪u, tridiagOp h⟫_ℝ := isSymmetric_tridiagOp u h
      have hcomm : ⟪h, tridiagOp u⟫_ℝ = ⟪tridiagOp u, h⟫_ℝ := (real_inner_comm h (tridiagOp u)).symm
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
      linear_combination ((L_f - μ_f) / 8) * (hsym - hcomm)
  have h2 : HasFDerivAt (fun x : SeqHilbert ↦ μ_f * ((1 / 2 : ℝ) * ‖x‖ ^ 2))
      (μ_f • innerSL ℝ u) u := (hasFDerivAt_half_norm_sq u).const_mul μ_f
  have h3 : HasFDerivAt (fun x : SeqHilbert ↦ ((L_f - μ_f) / 4) * x 0)
      (((L_f - μ_f) / 4) • innerSL ℝ (lp.single 2 0 1)) u := by
    have heq : (fun x : SeqHilbert ↦ ((L_f - μ_f) / 4) * x 0) =
        ⇑(((L_f - μ_f) / 4) • innerSL ℝ (lp.single 2 0 1)) := by
      ext x; simp [lp.inner_single_left]
    rw [heq]; exact ContinuousLinearMap.hasFDerivAt _
  convert (h1.add h2).sub h3 using 1
  · ext x; simp only [unconstrainedHardObj_def, Pi.sub_apply, Pi.add_apply]; ring
  · ext h
    simp only [unconstrainedHardGrad_def, sub_apply, add_apply, smul_apply, innerSL_apply_apply,
      inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

/-- Primal-only first-order oracle specification (`∇ v_i` without `∇ v_i^*`) for the decoupled
unconstrained block `v_i(u_i)` embedded into the first factor of `ProdSeqHilbert`. -/
noncomputable def unconstrainedPrimalOracleSpec (n : ℕ) (μ_f L_f : ℝ) :
    FirstOrderOracleSpec n ProdSeqHilbert SeqHilbert where
  gradSet _ x := {WithLp.toLp 2 (unconstrainedHardGrad μ_f L_f x.ofLp.1, 0)}
  matMulPrimal _ _ := 0
  matMulDual _ _ := 0
  b _ := 0

private lemma unconstrainedPrimalOracleSpec_def_aux (n : ℕ) (μ_f L_f : ℝ) :
    unconstrainedPrimalOracleSpec n μ_f L_f =
      { gradSet := fun _ x ↦ {WithLp.toLp 2 (unconstrainedHardGrad μ_f L_f x.ofLp.1, 0)}
        matMulPrimal := fun _ _ ↦ 0
        matMulDual := fun _ _ ↦ 0
        b := fun _ ↦ 0 } := rfl

/-- Definitional unfolding of `unconstrainedPrimalOracleSpec`. -/
theorem unconstrainedPrimalOracleSpec_def (n : ℕ) (μ_f L_f : ℝ) :
    unconstrainedPrimalOracleSpec n μ_f L_f =
      { gradSet := fun _ x ↦ {WithLp.toLp 2 (unconstrainedHardGrad μ_f L_f x.ofLp.1, 0)}
        matMulPrimal := fun _ _ ↦ 0
        matMulDual := fun _ _ ↦ 0
        b := fun _ ↦ 0 } :=
  unconstrainedPrimalOracleSpec_def_aux n μ_f L_f

private lemma unconstrainedPrimalOracleSpec_gradSet_aux (n : ℕ) (μ_f L_f : ℝ) (i : Fin n)
    (x : ProdSeqHilbert) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).gradSet i x =
      {WithLp.toLp 2 (unconstrainedHardGrad μ_f L_f x.ofLp.1, 0)} := rfl

@[simp, grind =]
theorem unconstrainedPrimalOracleSpec_gradSet (n : ℕ) (μ_f L_f : ℝ) (i : Fin n)
    (x : ProdSeqHilbert) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).gradSet i x =
      {WithLp.toLp 2 (unconstrainedHardGrad μ_f L_f x.ofLp.1, 0)} :=
  unconstrainedPrimalOracleSpec_gradSet_aux n μ_f L_f i x

private lemma unconstrainedPrimalOracleSpec_matMulPrimal_aux (n : ℕ) (μ_f L_f : ℝ) (i : Fin n)
    (y : SeqHilbert) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).matMulPrimal i y = 0 := rfl

@[simp, grind =]
theorem unconstrainedPrimalOracleSpec_matMulPrimal (n : ℕ) (μ_f L_f : ℝ) (i : Fin n)
    (y : SeqHilbert) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).matMulPrimal i y = 0 :=
  unconstrainedPrimalOracleSpec_matMulPrimal_aux n μ_f L_f i y

private lemma unconstrainedPrimalOracleSpec_matMulDual_aux (n : ℕ) (μ_f L_f : ℝ) (i : Fin n)
    (x : ProdSeqHilbert) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).matMulDual i x = 0 := rfl

@[simp, grind =]
theorem unconstrainedPrimalOracleSpec_matMulDual (n : ℕ) (μ_f L_f : ℝ) (i : Fin n)
    (x : ProdSeqHilbert) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).matMulDual i x = 0 :=
  unconstrainedPrimalOracleSpec_matMulDual_aux n μ_f L_f i x

private lemma unconstrainedPrimalOracleSpec_b_aux (n : ℕ) (μ_f L_f : ℝ) (i : Fin n) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).b i = 0 := rfl

@[simp, grind =]
theorem unconstrainedPrimalOracleSpec_b (n : ℕ) (μ_f L_f : ℝ) (i : Fin n) :
    (unconstrainedPrimalOracleSpec n μ_f L_f).b i = 0 :=
  unconstrainedPrimalOracleSpec_b_aux n μ_f L_f i

/-- Local memory of `unconstrainedPrimalOracleSpec` at step `k` lies inside `prodPrefixSubspace` of
`gradRoundCount sched k`. -/
theorem localMem_unconstrainedPrimalOracleSpec_le {n : ℕ} (G : SimpleGraph (Fin n)) (μ_f L_f : ℝ)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin n) :
    localMem G (unconstrainedPrimalOracleSpec n μ_f L_f) sched k i ≤
      prodPrefixSubspace (gradRoundCount sched k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases hsched : sched k
    · rw [localMem_succ_grad G _ hsched i, gradRoundCount_succ]
      simp only [hsched, ↓reduceIte]
      refine Submodule.span_le.mpr ?_
      rintro z (hz | hz)
      · exact prodPrefixSubspace_mono (Nat.le_succ _) (ih i hz)
      · rw [Set.mem_iUnion₂] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        have hx1 : ∀ l : ℕ, gradRoundCount sched k ≤ l → x.ofLp.1 l = 0 :=
          mem_seqPrefixSubspace_iff_eq_zero_of_le.mp (mem_prodPrefixSubspace_iff.mp (ih i hx)).1
        rw [SetLike.mem_coe, mem_prodPrefixSubspace_iff, mem_seqPrefixSubspace_iff_eq_zero_of_le]
        refine ⟨fun l hl ↦ ?_, by simp⟩
        cases l with
        | zero => omega
        | succ m =>
          rw [unconstrainedHardGrad_def]
          simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, tridiagOp_apply_succ, hx1 m (by omega),
            hx1 (m + 1) (by omega), hx1 (m + 2) (by omega),
            lp.single_apply_ne _ _ _ (Nat.succ_ne_zero m)]
          ring
    · rw [localMem_succ_matMul G _ hsched i, gradRoundCount_succ]
      simp only [hsched, reduceCtorEq, ↓reduceIte, add_zero, unconstrainedPrimalOracleSpec_b,
        unconstrainedPrimalOracleSpec_matMulPrimal, Submodule.span_le]
      rintro z (hz | rfl | ⟨_, _, rfl⟩)
      · exact ih i hz
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
    · rw [localMem_succ_comm G _ hsched i, gradRoundCount_succ]
      simp only [hsched, reduceCtorEq, ↓reduceIte, add_zero]
      exact ih i

/-- Coordinate vanishing consequence for the decoupled unconstrained block under primal gradients:
after `r_f = gradRoundCount alg.sched k` gradient rounds, every node's unconstrained iterate
vanishes on all coordinates `l ≥ r_f`. -/
theorem iterate_coord_eq_zero_of_gradRoundCount_le {n : ℕ} {G : SimpleGraph (Fin n)} {μ_f L_f : ℝ}
    (alg : FirstOrderDecentralizedAlg n G (unconstrainedPrimalOracleSpec n μ_f L_f))
    (k : ℕ) (i : Fin n) {l : ℕ} (hl : gradRoundCount alg.sched k ≤ l) :
    (alg.iterate k i).ofLp.1 l = 0 := by
  have hmem := mem_prodPrefixSubspace_iff.mp <| prodPrefixSubspace_mono hl
    (localMem_unconstrainedPrimalOracleSpec_le G μ_f L_f alg.sched k i (alg.adapted k i))
  exact mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem.1 l le_rfl

/-- United local primal objective `\tilde{f}_i(x, u) = f_i(x) + v_i(u)` on
`WithLp 2 (ProdSeqHilbert × SeqHilbert)`. -/
noncomputable def unitedHardObj (μ_f L_f c : ℝ) (w : WithLp 2 (ProdSeqHilbert × SeqHilbert)) : ℝ :=
  hardPrimalObj μ_f L_f c w.ofLp.1 + unconstrainedHardObj μ_f L_f w.ofLp.2

private lemma unitedHardObj_def_aux (μ_f L_f c : ℝ) (w : WithLp 2 (ProdSeqHilbert × SeqHilbert)) :
    unitedHardObj μ_f L_f c w =
      hardPrimalObj μ_f L_f c w.ofLp.1 + unconstrainedHardObj μ_f L_f w.ofLp.2 := rfl

/-- Definitional unfolding of `unitedHardObj`. -/
theorem unitedHardObj_def (μ_f L_f c : ℝ) (w : WithLp 2 (ProdSeqHilbert × SeqHilbert)) :
    unitedHardObj μ_f L_f c w =
      hardPrimalObj μ_f L_f c w.ofLp.1 + unconstrainedHardObj μ_f L_f w.ofLp.2 :=
  unitedHardObj_def_aux μ_f L_f c w

/-- The united objective `unitedHardObj μ_f L_f c` is `L_f`-smooth and `μ_f`-strongly convex. -/
theorem isSmoothStronglyConvex_unitedHardObj {μ_f L_f : ℝ} (c : ℝ)
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) :
    IsSmoothStronglyConvex μ_f L_f (unitedHardObj μ_f L_f c) := by
  have hf := isSmoothStronglyConvex_hardPrimalObj c hμ hμL
  have hv := isSmoothStronglyConvex_unconstrainedHardObj hμ hμL
  let p1 := WithLp.fstL 2 ℝ ProdSeqHilbert SeqHilbert
  let p2 := WithLp.sndL 2 ℝ ProdSeqHilbert SeqHilbert
  have hcd : ContDiff ℝ 1 (unitedHardObj μ_f L_f c) :=
    (hf.2.2.1.comp p1.contDiff).add (hv.2.2.1.comp p2.contDiff)
  refine ⟨hμ, hμL, hcd, fun w₁ w₂ ↦ ?_⟩
  have hfd1' := (hf.2.2.1.differentiable one_ne_zero (w₁.ofLp.1)).hasFDerivAt
  have hfd2' := (hv.2.2.1.differentiable one_ne_zero (w₁.ofLp.2)).hasFDerivAt
  have hfd1 := hfd1'.comp w₁ p1.hasFDerivAt
  have hfd2 := hfd2'.comp w₁ p2.hasFDerivAt
  have heq : unitedHardObj μ_f L_f c =
      (hardPrimalObj μ_f L_f c ∘ ⇑p1) + (unconstrainedHardObj μ_f L_f ∘ ⇑p2) :=
    funext fun w ↦ unitedHardObj_def μ_f L_f c w
  have hbreg : bregmanDivergence (unitedHardObj μ_f L_f c) w₂ w₁ =
      bregmanDivergence (hardPrimalObj μ_f L_f c) w₂.ofLp.1 w₁.ofLp.1 +
        bregmanDivergence (unconstrainedHardObj μ_f L_f) w₂.ofLp.2 w₁.ofLp.2 := by
    rw [heq, (hfd1.add hfd2).bregmanDivergence_eq, hfd1'.bregmanDivergence_eq,
      hfd2'.bregmanDivergence_eq]
    simp only [Pi.add_apply, Function.comp_apply, add_apply,
      ContinuousLinearMap.comp_apply, p1, p2, WithLp.fstL_apply, WithLp.sndL_apply,
      WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hbreg, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by linarith [(hf.2.2.2 w₁.ofLp.1 w₂.ofLp.1).1, (hv.2.2.2 w₁.ofLp.2 w₂.ofLp.2).1],
    by linarith [(hf.2.2.2 w₁.ofLp.1 w₂.ofLp.1).2, (hv.2.2.2 w₁.ofLp.2 w₂.ofLp.2).2]⟩

/-- United coupled-constraint operator `\tilde{A}_i(x, u) = A_i x` acting on
`WithLp 2 (ProdSeqHilbert × SeqHilbert)`. -/
noncomputable def unitedConstraintOp (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    WithLp 2 (ProdSeqHilbert × SeqHilbert) →L[ℝ] SeqHilbert :=
  (hardConstraintOp m μ_A L_A i).comp (WithLp.fstL 2 ℝ ProdSeqHilbert SeqHilbert)

private lemma unitedConstraintOp_def_aux (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    unitedConstraintOp m μ_A L_A i =
      (hardConstraintOp m μ_A L_A i).comp (WithLp.fstL 2 ℝ ProdSeqHilbert SeqHilbert) := rfl

/-- Definitional unfolding of `unitedConstraintOp`. -/
theorem unitedConstraintOp_def (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    unitedConstraintOp m μ_A L_A i =
      (hardConstraintOp m μ_A L_A i).comp (WithLp.fstL 2 ℝ ProdSeqHilbert SeqHilbert) :=
  unitedConstraintOp_def_aux m μ_A L_A i

private lemma unitedConstraintOp_apply_aux (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : WithLp 2 (ProdSeqHilbert × SeqHilbert)) :
    unitedConstraintOp m μ_A L_A i w = hardConstraintOp m μ_A L_A i w.ofLp.1 := rfl

@[simp, grind =]
theorem unitedConstraintOp_apply (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : WithLp 2 (ProdSeqHilbert × SeqHilbert)) :
    unitedConstraintOp m μ_A L_A i w = hardConstraintOp m μ_A L_A i w.ofLp.1 :=
  unitedConstraintOp_apply_aux m μ_A L_A i w

private lemma fstL_prodSeq_adjoint_apply (x : ProdSeqHilbert) :
    (WithLp.fstL 2 ℝ ProdSeqHilbert SeqHilbert).adjoint x = WithLp.toLp 2 (x, 0) :=
  ext_inner_right ℝ fun w ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; simp

@[simp, grind =]
theorem unitedConstraintOp_adjoint_apply (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) (z : SeqHilbert) :
    (unitedConstraintOp m μ_A L_A i).adjoint z =
      WithLp.toLp 2 ((hardConstraintOp m μ_A L_A i).adjoint z, 0) := by
  rw [unitedConstraintOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, fstL_prodSeq_adjoint_apply]

private lemma norm_unitedConstraintOp_eq (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    ‖unitedConstraintOp m μ_A L_A i‖ = ‖hardConstraintOp m μ_A L_A i‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    rw [unitedConstraintOp_apply]
    calc ‖hardConstraintOp m μ_A L_A i w.ofLp.1‖
        ≤ ‖hardConstraintOp m μ_A L_A i‖ * ‖w.ofLp.1‖ := (hardConstraintOp m μ_A L_A i).le_opNorm _
      _ ≤ ‖hardConstraintOp m μ_A L_A i‖ * ‖w‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2 w]
        simp only [WithLp.fst, WithLp.snd]
        exact le_add_of_nonneg_right (sq_nonneg ‖w.ofLp.2‖)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    simpa using (unitedConstraintOp m μ_A L_A i).le_opNorm (WithLp.toLp 2 (x, (0 : SeqHilbert)))

/-- Exact squared operator norm `‖\tilde{A}_i‖^2 = L_A` on `V_1 ∪ V_3` for `unitedConstraintOp`. -/
theorem norm_unitedConstraintOp_sq_eq_of_not_middle (m : ℕ) {μ_A L_A : ℝ} (hμA : 0 < μ_A)
    (hLA : (3 / 2 : ℝ) * μ_A < L_A) {i : Fin (3 * m)} (hi : i.val < m ∨ 2 * m ≤ i.val) :
    ‖unitedConstraintOp m μ_A L_A i‖ ^ 2 = L_A := by
  rw [norm_unitedConstraintOp_eq, norm_hardConstraintOp_sq_eq_of_not_middle m hμA hLA hi]

/-- Average Gram operator action of `unitedConstraintOp` on `SeqHilbert`. -/
theorem avgGram_unitedConstraintOp_apply {m : ℕ} (hm : 0 < m) {μ_A L_A : ℝ} (hμA : 0 ≤ μ_A)
    (hLA : (3 / 2 : ℝ) * μ_A ≤ L_A) (z : SeqHilbert) :
    (1 / (3 * (m : ℝ))) •
        ∑ i : Fin (3 * m),
          (unitedConstraintOp m μ_A L_A i) ((unitedConstraintOp m μ_A L_A i).adjoint z) =
      (hatLA μ_A L_A / 3) • tridiagOp z + μ_A • z := by
  simp only [unitedConstraintOp_adjoint_apply, unitedConstraintOp_apply]
  exact avgGram_hardConstraintOp_apply hm hμA hLA z

/-! ### 2. Logarithmic-to-Geometric Decay Bounds -/

/-- Logarithmic-to-geometric decay bound: if `0 < ρ < 1`, `0 < ε ≤ α`, and `α * ρ ^ M ≤ ε`, then
`Real.log (α / ε) ≤ M * (-Real.log ρ)`. -/
theorem geom_pow_le_eps_imp_exponent_ge {ρ α ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hα : 0 < α) (hε0 : 0 < ε) (hεα : ε ≤ α) {M : ℕ} (hpow : α * ρ ^ M ≤ ε) :
    Real.log (α / ε) ≤ (M : ℝ) * (-Real.log ρ) := by
  have _ := hρ1; have _ := hεα
  have hlog_le := Real.log_le_log (mul_pos hα (pow_pos hρ0 M)) hpow
  rw [Real.log_mul hα.ne' (pow_ne_zero M hρ0.ne'), Real.log_pow] at hlog_le
  rw [Real.log_div hα.ne' hε0.ne']; linarith

/-- Corollary with explicit `1 - δ ≤ ρ` (`0 < δ < 1`): `((1 - δ) / δ) * Real.log (α / ε) ≤ M`. -/
theorem geom_pow_le_eps_imp_exponent_ge_of_one_sub_le {ρ δ α ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδρ : 1 - δ ≤ ρ) (hα : 0 < α) (hε0 : 0 < ε) (hεα : ε ≤ α)
    {M : ℕ} (hpow : α * ρ ^ M ≤ ε) :
    ((1 - δ) / δ) * Real.log (α / ε) ≤ (M : ℝ) := by
  have h1 := geom_pow_le_eps_imp_exponent_ge hρ0 hρ1 hα hε0 hεα hpow
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlog_rho : -Real.log ρ ≤ δ / (1 - δ) := by
    have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr hρ0)
    rw [one_div, Real.log_inv] at hinv
    have hdiv : ρ⁻¹ - 1 ≤ δ / (1 - δ) := by
      rw [inv_eq_one_div, div_sub_one hρ0.ne', div_le_div_iff₀ hρ0 h1δ]; nlinarith
    linarith
  have hmul : Real.log (α / ε) ≤ (M : ℝ) * (δ / (1 - δ)) :=
    h1.trans (mul_le_mul_of_nonneg_left hlog_rho (Nat.cast_nonneg M))
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]
  have hcancel : (M : ℝ) * (δ / (1 - δ)) * (1 - δ) = (M : ℝ) * δ := by field_simp [h1δ.ne']
  linarith [mul_le_mul_of_nonneg_right hmul h1δ.le]

/-- Upper bound on `-Real.log (geomDecayRatio η)` for any `η > 0`. -/
theorem neg_log_geomDecayRatio_le {η : ℝ} (hη : 0 < η) :
    -Real.log (geomDecayRatio η) ≤ Real.sqrt (2 * η) + 2 * η := by
  have hmem := geomDecayRatio_mem_Ioo hη
  have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr hmem.1)
  rw [one_div, Real.log_inv, geomDecayRatio_def] at hinv
  rw [geomDecayRatio_def]
  set t := Real.sqrt (2 / η + 1)
  have ht2 : t ^ 2 = 2 / η + 1 := Real.sq_sqrt (by positivity)
  have ht_gt : 1 < t := Real.lt_sqrt_of_sq_lt (by rw [one_pow]; linarith [div_pos zero_lt_two hη])
  have hsub_pos : 0 < t - 1 := sub_pos.mpr ht_gt
  have hfrac : ((t - 1) / (t + 1))⁻¹ - 1 = η * (t + 1) := by
    have hprod : (t - 1) * (t + 1) = 2 / η := by
      linarith [show (t - 1) * (t + 1) = t ^ 2 - 1 by ring]
    rw [inv_div, div_sub_one hsub_pos.ne', div_eq_iff hsub_pos.ne',
      show η * (t + 1) * (t - 1) = η * ((t - 1) * (t + 1)) by ring, hprod]
    field_simp [hη.ne']; ring
  have ht_le : t ≤ Real.sqrt (2 / η) + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [ht2, add_sq, Real.sq_sqrt (by positivity), one_pow]; linarith [Real.sqrt_nonneg (2 / η)]
  have hηt : η * (t + 1) ≤ Real.sqrt (2 * η) + 2 * η := by
    have hmul : η * Real.sqrt (2 / η) = Real.sqrt (2 * η) := by
      have hηsq : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη.le).symm
      calc η * Real.sqrt (2 / η)
          = Real.sqrt η * (Real.sqrt η * Real.sqrt (2 / η)) := by nth_rw 1 [hηsq]; ring
        _ = Real.sqrt η * Real.sqrt (η * (2 / η)) := by rw [← Real.sqrt_mul hη.le]
        _ = Real.sqrt η * Real.sqrt 2 := by congr 2; field_simp [hη.ne']
        _ = Real.sqrt (2 * η) := by rw [← Real.sqrt_mul hη.le]; congr 1; ring
    nlinarith
  linarith

/-- Quadratic regularization parameter `η = \hat{\mu}_A μ_f / (\hat{L}_A L_f)` of the coupled
hard instance. -/
noncomputable def hardDecayParam (μ_f L_f μ_A L_A : ℝ) : ℝ :=
  hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f)

private lemma hardDecayParam_def_aux (μ_f L_f μ_A L_A : ℝ) :
    hardDecayParam μ_f L_f μ_A L_A = hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f) := rfl

/-- Definitional unfolding of `hardDecayParam`. -/
theorem hardDecayParam_def (μ_f L_f μ_A L_A : ℝ) :
    hardDecayParam μ_f L_f μ_A L_A = hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f) :=
  hardDecayParam_def_aux μ_f L_f μ_A L_A

/-- Logarithmic decay constant `C(μ_A, L_A)` for the coupled hard instance. -/
noncomputable def hardDecayConst (μ_A L_A : ℝ) : ℝ :=
  let γ := 3 * L_A / (L_A - (3 / 2 : ℝ) * μ_A)
  Real.sqrt (2 * γ) + 2 * γ

private lemma hardDecayConst_def_aux (μ_A L_A : ℝ) :
    hardDecayConst μ_A L_A =
      let γ := 3 * L_A / (L_A - (3 / 2 : ℝ) * μ_A)
      Real.sqrt (2 * γ) + 2 * γ := rfl

/-- Definitional unfolding of `hardDecayConst`. -/
theorem hardDecayConst_def (μ_A L_A : ℝ) :
    hardDecayConst μ_A L_A =
      let γ := 3 * L_A / (L_A - (3 / 2 : ℝ) * μ_A)
      Real.sqrt (2 * γ) + 2 * γ :=
  hardDecayConst_def_aux μ_A L_A

/-- Universal numerical upper bound `hardDecayConst μ_A L_A ≤ 16` whenever `0 < μ_A` and
`3 * μ_A ≤ L_A`. -/
theorem hardDecayConst_le_sixteen {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hLA : 3 * μ_A ≤ L_A) :
    hardDecayConst μ_A L_A ≤ 16 := by
  rw [hardDecayConst_def]
  dsimp only
  have hgap : (1 / 2 : ℝ) * L_A ≤ L_A - (3 / 2 : ℝ) * μ_A := by linarith
  have hLpos : 0 < L_A := by linarith
  have hγ_le : 3 * L_A / (L_A - (3 / 2 : ℝ) * μ_A) ≤ 6 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hsq : Real.sqrt (2 * (3 * L_A / (L_A - (3 / 2 : ℝ) * μ_A))) ≤ 4 := by
    refine (Real.sqrt_le_sqrt
      (by linarith : 2 * (3 * L_A / (L_A - (3 / 2 : ℝ) * μ_A)) ≤ 16)).trans_eq ?_
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma hard_param_pos {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (hμA : 0 < μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A) :
    0 < L_f ∧ 0 < L_A ∧ 0 < L_A - (3 / 2 : ℝ) * μ_A ∧ 0 < hatLA μ_A L_A ∧
      0 < hardDecayParam μ_f L_f μ_A L_A ∧ 0 < hardDecayConst μ_A L_A := by
  have hLf : 0 < L_f := lt_of_lt_of_le hμf hμLf
  have hLA_pos : 0 < L_A := by linarith
  have hgap : 0 < L_A - (3 / 2 : ℝ) * μ_A := sub_pos.mpr hLA
  have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hη : 0 < hardDecayParam μ_f L_f μ_A L_A := by
    rw [hardDecayParam_def, hatMuA_def]; positivity
  have hC : 0 < hardDecayConst μ_A L_A := by rw [hardDecayConst_def]; dsimp only; positivity
  exact ⟨hLf, hLA_pos, hgap, hhatL, hη, hC⟩

/-- Explicit logarithmic decay bound for the coupled hard instance parameters
`(μ_f, L_f, μ_A, L_A)`. -/
theorem neg_log_geomDecayRatio_hard_le {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (hμA : 0 < μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A) :
    -Real.log (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A)) ≤
      hardDecayConst μ_A L_A * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
  obtain ⟨hLf, hLA_pos, hgap, _, hη, _⟩ := hard_param_pos hμf hμLf hμA hLA
  set γ := 3 * L_A / (L_A - (3 / 2 : ℝ) * μ_A); have hγ : 0 < γ := by dsimp [γ]; positivity
  have hη_eq : hardDecayParam μ_f L_f μ_A L_A = γ * (μ_A * μ_f / (L_A * L_f)) := by
    have hgap4 : L_A * 4 - 3 * 2 * μ_A ≠ 0 := by linarith
    have hgap2 : 2 * L_A - 3 * μ_A ≠ 0 := by linarith
    rw [hardDecayParam_def, hatMuA_def, hatLA_def]; dsimp [γ]
    field_simp [hgap.ne', hgap4, hgap2, hLA_pos.ne', hLf.ne']; ring
  have hratio_le : μ_A * μ_f / (L_A * L_f) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h1 : Real.sqrt (2 * hardDecayParam μ_f L_f μ_A L_A) ≤
      Real.sqrt (2 * γ) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
    rw [hη_eq, ← mul_assoc, Real.sqrt_mul (by positivity)]
  have h2 : hardDecayParam μ_f L_f μ_A L_A ≤ γ * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
    have hsq : Real.sqrt (μ_A * μ_f / (L_A * L_f)) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) =
        μ_A * μ_f / (L_A * L_f) := Real.mul_self_sqrt (by positivity)
    have hsr : Real.sqrt (μ_A * μ_f / (L_A * L_f)) ≤ 1 := Real.sqrt_le_one.mpr hratio_le
    calc hardDecayParam μ_f L_f μ_A L_A
        = γ * (Real.sqrt (μ_A * μ_f / (L_A * L_f)) * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by
          rw [hη_eq, hsq]
      _ ≤ γ * (1 * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by gcongr
      _ = γ * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by ring
  rw [hardDecayConst_def]; dsimp only
  calc -Real.log (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A))
      ≤ Real.sqrt (2 * hardDecayParam μ_f L_f μ_A L_A) +
          2 * hardDecayParam μ_f L_f μ_A L_A := neg_log_geomDecayRatio_le hη
    _ ≤ Real.sqrt (2 * γ) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) +
          2 * (γ * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by linarith
    _ = (Real.sqrt (2 * γ) + 2 * γ) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by ring

/-- Explicit logarithmic decay bound for the unconstrained hard block parameters `(μ_f, L_f)`. -/
theorem neg_log_geomDecayRatio_unconstrained_le {μ_f L_f : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) :
    let η_f := 2 * μ_f / (L_f - μ_f);
    let γ_f := 2 * L_f / (L_f - μ_f);
    -Real.log (geomDecayRatio η_f) ≤
      (Real.sqrt (2 * γ_f) + 2 * γ_f) * Real.sqrt (μ_f / L_f) := by
  intro η_f γ_f
  have hLf : 0 < L_f := lt_trans hμf hμLf
  have hgap : 0 < L_f - μ_f := sub_pos.mpr hμLf
  have hη : 0 < η_f := by dsimp [η_f]; positivity
  have hγ : 0 < γ_f := by dsimp [γ_f]; positivity
  have hη_eq : η_f = γ_f * (μ_f / L_f) := by dsimp [η_f, γ_f]; field_simp [hgap.ne', hLf.ne']
  have hratio_le : μ_f / L_f ≤ 1 := (div_le_one hLf).mpr hμLf.le
  have h1 : Real.sqrt (2 * η_f) ≤ Real.sqrt (2 * γ_f) * Real.sqrt (μ_f / L_f) := by
    rw [hη_eq, ← mul_assoc, Real.sqrt_mul (by positivity)]
  have h2 : η_f ≤ γ_f * Real.sqrt (μ_f / L_f) := by
    have hsq : Real.sqrt (μ_f / L_f) * Real.sqrt (μ_f / L_f) = μ_f / L_f :=
      Real.mul_self_sqrt (by positivity)
    have hsr : Real.sqrt (μ_f / L_f) ≤ 1 := Real.sqrt_le_one.mpr hratio_le
    calc η_f = γ_f * (Real.sqrt (μ_f / L_f) * Real.sqrt (μ_f / L_f)) := by rw [hη_eq, hsq]
      _ ≤ γ_f * (1 * Real.sqrt (μ_f / L_f)) := by gcongr
      _ = γ_f * Real.sqrt (μ_f / L_f) := by ring
  calc -Real.log (geomDecayRatio η_f)
      ≤ Real.sqrt (2 * η_f) + 2 * η_f := neg_log_geomDecayRatio_le hη
    _ ≤ Real.sqrt (2 * γ_f) * Real.sqrt (μ_f / L_f) +
          2 * (γ_f * Real.sqrt (μ_f / L_f)) := by linarith
    _ = (Real.sqrt (2 * γ_f) + 2 * γ_f) * Real.sqrt (μ_f / L_f) := by ring

/-! ### 3. Step-Count Lower Bounds on the Hard Instance -/

private lemma sqrt_cond_hard_cancel {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hLf : 0 < L_f) (hμA : 0 < μ_A) (hLA_pos : 0 < L_A) (X : ℝ) :
    Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
      (X * Real.sqrt (μ_A * μ_f / (L_A * L_f))) = X := by
  have hsqA : Real.sqrt (μ_A / L_A) * Real.sqrt (L_A / μ_A) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (μ_A / L_A) * (L_A / μ_A) = 1 by field_simp [hμA.ne', hLA_pos.ne'], Real.sqrt_one]
  have hsqf : Real.sqrt (μ_f / L_f) * Real.sqrt (L_f / μ_f) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (μ_f / L_f) * (L_f / μ_f) = 1 by field_simp [hμf.ne', hLf.ne'], Real.sqrt_one]
  have hsplit : Real.sqrt (μ_A * μ_f / (L_A * L_f)) =
      Real.sqrt (μ_A / L_A) * Real.sqrt (μ_f / L_f) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [hsplit]
  calc Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
        (X * (Real.sqrt (μ_A / L_A) * Real.sqrt (μ_f / L_f)))
      = X * ((Real.sqrt (μ_A / L_A) * Real.sqrt (L_A / μ_A)) *
          (Real.sqrt (μ_f / L_f) * Real.sqrt (L_f / μ_f))) := by ring
    _ = X := by rw [hsqA, hsqf]; ring

private lemma hard_tail_log_le {μ_f L_f μ_A L_A ε : ℝ} {M : ℕ}
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (hμA : 0 < μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A)
    (hε0 : 0 < ε)
    (hε_le : ε ≤ (hatMuA μ_A / L_f ^ 2) *
      (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 6 /
        (1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2)))
    (hpow : ((hatMuA μ_A / L_f ^ 2) *
      (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 6 /
        (1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2))) *
      geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ M ≤ ε) :
    Real.log (((hatMuA μ_A / L_f ^ 2) *
      (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 6 /
        (1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2))) / ε) ≤
      (M : ℝ) * (hardDecayConst μ_A L_A * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by
  obtain ⟨_, _, _, _, hη, _⟩ := hard_param_pos hμf hμLf hμA hLA
  have hρ := geomDecayRatio_mem_Ioo hη
  have h1ρ2 : 0 < 1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ hρ.1.le hρ.2 two_ne_zero)
  have hα : 0 < (hatMuA μ_A / L_f ^ 2) *
      (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 6 /
        (1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2)) :=
    mul_pos (by rw [hatMuA_def]; positivity) (div_pos (pow_pos hρ.1 6) h1ρ2)
  exact (geom_pow_le_eps_imp_exponent_ge hρ.1 hρ.2 hα hε0 hε_le hpow).trans
    (mul_le_mul_of_nonneg_left (neg_log_geomDecayRatio_hard_le hμf hμLf hμA hLA)
      (Nat.cast_nonneg M))

/-- Communication round lower bound on the `3 * m`-vertex path graph when
`√κ_W ≤ 4 * √2 * (3 * m)`. -/
theorem commRoundCount_ge_of_pathGraph_hardInstance {m : ℕ} (hm : 1 ≤ m)
    {μ_f L_f μ_A L_A κ_W ε : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (hμA : 0 < μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A)
    (hκ0 : 0 ≤ κ_W) (hκ_sqrt : Real.sqrt κ_W ≤ 4 * Real.sqrt 2 * ((3 * m : ℕ) : ℝ))
    (alg : FirstOrderDecentralizedAlg (3 * m) (SimpleGraph.pathGraph (3 * m))
      (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A))
    (K : ℕ)
    (hε0 : 0 < ε)
    (hε_ub : ε ≤ (hatMuA μ_A / L_f ^ 2) *
      (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 6 /
        (1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2)))
    (herr : ‖alg.iterate K ⟨0, by omega⟩ -
      hardPrimalSol m μ_f L_f μ_A L_A
        (geomSeqHilbert (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A)) (by
          obtain ⟨_, _, _, _, hη, _⟩ := hard_param_pos hμf hμLf hμA hLA
          have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2))
        ⟨0, by omega⟩‖ ^ 2 ≤ ε) :
    let ρ := geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A);
    let C := hardDecayConst μ_A L_A;
    let α := (hatMuA μ_A / L_f ^ 2) * (ρ ^ 6 / (1 - ρ ^ 2));
    (1 / (24 * Real.sqrt 2 * C)) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) *
        Real.sqrt (L_f / μ_f) * Real.log (α / ε) ≤
      (commRoundCount alg.sched K : ℝ) := by
  intro ρ C α
  obtain ⟨hLf, hLA_pos, _, _, hη, hC_pos⟩ := hard_param_pos hμf hμLf hμA hLA
  have hρ := geomDecayRatio_mem_Ioo hη
  set q := commRoundCount alg.sched K
  set M := 2 * (q / (m + 1))
  have h0_lt : (⟨0, by omega⟩ : Fin (3 * m)).val < m := by simp; omega
  have htail := norm_sq_ge_geom_tail_of_support_bound m (μ_f := μ_f) (L_A := L_A) hLf hμA.le
    hρ.1 hρ.2 (i := ⟨0, by omega⟩) (Or.inl h0_lt) (alg.iterate K ⟨0, by omega⟩)
    (fun l hl ↦ (iterate_coord_eq_zero_of_two_add_comm_div_le hm
      (isThreeGroupStructuredOracle_hardFirstOrderOracleSpec m μ_f L_f μ_A L_A)
      alg K ⟨0, by omega⟩ hl).2)
  have hpow : α * ρ ^ M ≤ ε := by
    have heq : (hatMuA μ_A / L_f ^ 2) * (ρ ^ (2 * (2 + q / (m + 1)) + 2) / (1 - ρ ^ 2)) =
        α * ρ ^ M := by
      dsimp [α, M]; rw [show 2 * (2 + q / (m + 1)) + 2 = 6 + 2 * (q / (m + 1)) by ring, pow_add]
      ring
    linarith [htail.trans herr]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_le : (M : ℝ) ≤ 6 * (q : ℝ) / (3 * (m : ℝ)) := by
    have hdiv : ((q / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) ≤ (q : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self q (m + 1)
    have hdiv' : ((q / (m + 1) : ℕ) : ℝ) ≤ (q : ℝ) / (m : ℝ) :=
      ((le_div_iff₀ (by linarith)).mpr hdiv).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg q) hm_pos (by linarith))
    dsimp [M]; push_cast
    calc 2 * ((q / (m + 1) : ℕ) : ℝ) ≤ 2 * ((q : ℝ) / (m : ℝ)) := by linarith
      _ = 6 * (q : ℝ) / (3 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
  have hsqrtW : Real.sqrt κ_W ≤ 4 * Real.sqrt 2 * (3 * (m : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hκ_sqrt; exact hκ_sqrt
  have h1 := hard_tail_log_le hμf hμLf hμA hLA hε0 hε_ub hpow
  by_cases hκ_zero : κ_W = 0
  · simp [hκ_zero]
  · have hsqW_pos : 0 < Real.sqrt κ_W := Real.sqrt_pos.mpr (lt_of_le_of_ne hκ0 (Ne.symm hκ_zero))
    have h2 : (M : ℝ) ≤ 24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W := by
      calc (M : ℝ) ≤ 6 * (q : ℝ) / (3 * (m : ℝ)) := hM_le
        _ ≤ 6 * (q : ℝ) / (Real.sqrt κ_W / (4 * Real.sqrt 2)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          rw [div_le_iff₀ (by positivity)]; linarith
        _ = 24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W := by field_simp [hsqW_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
      (show 0 ≤ Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) by positivity)
    have hcancel : Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
        ((24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W) *
          (C * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) = (24 * Real.sqrt 2 * C) * (q : ℝ) := by
      have h1' := sqrt_cond_hard_cancel hμf hLf hμA hLA_pos (24 * Real.sqrt 2 * (q : ℝ) * C)
      calc Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
            ((24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W) *
              (C * Real.sqrt (μ_A * μ_f / (L_A * L_f))))
          = (Real.sqrt κ_W / Real.sqrt κ_W) *
              (Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
                ((24 * Real.sqrt 2 * (q : ℝ) * C) * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) := by ring
        _ = (24 * Real.sqrt 2 * C) * (q : ℝ) := by rw [div_self hsqW_pos.ne', one_mul, h1']; ring
    rw [hcancel] at hmul
    calc (1 / (24 * Real.sqrt 2 * C)) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) *
            Real.sqrt (L_f / μ_f) * Real.log (α / ε)
        = (Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α / ε)) /
            (24 * Real.sqrt 2 * C) := by ring
      _ ≤ (q : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Communication round lower bound on the three-vertex weighted complete graph for
`1 ≤ κ_W < 3`. -/
theorem commRoundCount_ge_of_completeThree_hardInstance {μ_f L_f μ_A L_A κ_W ε : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (hμA : 0 < μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A)
    (hκ1 : 1 ≤ κ_W) (hκ3 : κ_W ≤ 3)
    (alg : FirstOrderDecentralizedAlg (3 * 1) (⊤ : SimpleGraph (Fin (3 * 1)))
      (hardFirstOrderOracleSpec 1 μ_f L_f μ_A L_A))
    (K : ℕ)
    (hε0 : 0 < ε)
    (hε_ub : ε ≤ (hatMuA μ_A / L_f ^ 2) *
      (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 8 /
        (1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2)))
    (herr : ‖alg.iterate K 0 -
      hardPrimalSol 1 μ_f L_f μ_A L_A
        (geomSeqHilbert (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A)) (by
          obtain ⟨_, _, _, _, hη, _⟩ := hard_param_pos hμf hμLf hμA hLA
          have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2)) 0‖ ^ 2 ≤ ε) :
    let ρ := geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A);
    let C := hardDecayConst μ_A L_A;
    let α := (hatMuA μ_A / L_f ^ 2) * (ρ ^ 6 / (1 - ρ ^ 2));
    (1 / (8 * Real.sqrt 3 * C)) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) *
        Real.sqrt (L_f / μ_f) * Real.log (α / ε) ≤
      (commRoundCount alg.sched K : ℝ) := by
  intro ρ C α
  have _ := hκ1
  obtain ⟨hLf, hLA_pos, _, _, hη, hC_pos⟩ := hard_param_pos hμf hμLf hμA hLA
  have hρ := geomDecayRatio_mem_Ioo hη
  have h1ρ2 : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ.1.le hρ.2 two_ne_zero)
  have hα8_le : (hatMuA μ_A / L_f ^ 2) * (ρ ^ 8 / (1 - ρ ^ 2)) ≤ α := by
    dsimp [α]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ.1.le hρ.2.le (by omega)) h1ρ2.le)
      (by rw [hatMuA_def]; positivity)
  have hε_le_α : ε ≤ α := hε_ub.trans hα8_le
  have h0_lt : (0 : Fin (3 * 1)).val < 1 := by decide
  have htail := norm_sq_ge_geom_tail_of_support_bound 1 (μ_f := μ_f) (L_A := L_A) hLf hμA.le
    hρ.1 hρ.2 (i := 0) (Or.inl h0_lt) (alg.iterate K 0)
    (fun l hl ↦ (iterate_coord_eq_zero_of_one_add_two_mul_comm_le
      (isThreeGroupStructuredOracle_hardFirstOrderOracleSpec 1 μ_f L_f μ_A L_A)
      alg K h0_lt hl).2)
  set q := commRoundCount alg.sched K
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := by omega
    have h0 : (hatMuA μ_A / L_f ^ 2) * (ρ ^ (2 * (1 + 2 * q) + 2) / (1 - ρ ^ 2)) =
        (hatMuA μ_A / L_f ^ 2) * (ρ ^ 4 / (1 - ρ ^ 2)) := by simp [hq_eq]
    have h48 : (hatMuA μ_A / L_f ^ 2) * (ρ ^ 8 / (1 - ρ ^ 2)) <
        (hatMuA μ_A / L_f ^ 2) * (ρ ^ 4 / (1 - ρ ^ 2)) := by
      refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ h1ρ2)
        (by rw [hatMuA_def]; positivity)
      calc ρ ^ 8 = ρ ^ 4 * ρ ^ 4 := by ring
        _ < ρ ^ 4 * 1 := mul_lt_mul_of_pos_left
            (pow_lt_one₀ hρ.1.le hρ.2 (by norm_num)) (pow_pos hρ.1 4)
        _ = ρ ^ 4 := mul_one _
    linarith [htail.trans herr]
  set M := 4 * q - 2
  have hpow : α * ρ ^ M ≤ ε := by
    have heq : (hatMuA μ_A / L_f ^ 2) * (ρ ^ (2 * (1 + 2 * q) + 2) / (1 - ρ ^ 2)) =
        α * ρ ^ M := by
      dsimp [α]; rw [show 2 * (1 + 2 * q) + 2 = 6 + M by omega, pow_add]; ring
    linarith [htail.trans herr]
  have hM_le : (M : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast (show M ≤ 4 * q by omega)
  have h1 := (hard_tail_log_le hμf hμLf hμA hLA hε0 hε_le_α hpow).trans
    (mul_le_mul_of_nonneg_right hM_le (by positivity))
  have hmul := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) by positivity)
  have hcancel : Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
      (4 * (q : ℝ) * (C * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) = (4 * C) * (q : ℝ) := by
    have h1' : Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
        ((4 * (q : ℝ) * C) * Real.sqrt (μ_A * μ_f / (L_A * L_f))) = 4 * (q : ℝ) * C :=
      sqrt_cond_hard_cancel hμf hLf hμA hLA_pos (4 * (q : ℝ) * C)
    linarith [show Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
      (4 * (q : ℝ) * (C * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) =
      Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
        ((4 * (q : ℝ) * C) * Real.sqrt (μ_A * μ_f / (L_A * L_f))) by ring]
  rw [hcancel] at hmul
  have hsqW_le : Real.sqrt κ_W ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hκ3
  have hlog_nn : 0 ≤ Real.log (α / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε_le_α)
  calc (1 / (8 * Real.sqrt 3 * C)) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) *
          Real.sqrt (L_f / μ_f) * Real.log (α / ε)
      ≤ (1 / (8 * Real.sqrt 3 * C)) * Real.sqrt 3 * Real.sqrt (L_A / μ_A) *
          Real.sqrt (L_f / μ_f) * Real.log (α / ε) := by gcongr
    _ = (Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α / ε)) / (8 * C) := by
        field_simp [hC_pos.ne']
    _ ≤ ((4 * C) * (q : ℝ)) / (8 * C) := div_le_div_of_nonneg_right hmul (by positivity)
    _ ≤ (q : ℝ) := by rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) q]

/-- Matrix-multiplication round lower bound on any `3 * m`-vertex graph (`m ≥ 1`). -/
theorem matMulRoundCount_ge_of_hardInstance {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (3 * m))) {μ_f L_f μ_A L_A ε : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (hμA : 0 < μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A)
    (alg : FirstOrderDecentralizedAlg (3 * m) G (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A))
    (K : ℕ)
    (hε0 : 0 < ε)
    (hε_ub : ε ≤ (hatMuA μ_A / L_f ^ 2) *
      (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 6 /
        (1 - geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A) ^ 2)))
    (herr : ‖alg.iterate K ⟨0, by omega⟩ -
      hardPrimalSol m μ_f L_f μ_A L_A
        (geomSeqHilbert (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A)) (by
          obtain ⟨_, _, _, _, hη, _⟩ := hard_param_pos hμf hμLf hμA hLA
          have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2))
        ⟨0, by omega⟩‖ ^ 2 ≤ ε) :
    let ρ := geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A);
    let C := hardDecayConst μ_A L_A;
    let α := (hatMuA μ_A / L_f ^ 2) * (ρ ^ 6 / (1 - ρ ^ 2));
    (1 / (2 * C)) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α / ε) ≤
      (matMulRoundCount alg.sched K : ℝ) := by
  intro ρ C α
  obtain ⟨hLf, hLA_pos, _, _, hη, _⟩ := hard_param_pos hμf hμLf hμA hLA
  have hρ := geomDecayRatio_mem_Ioo hη
  have h0_lt : (⟨0, by omega⟩ : Fin (3 * m)).val < m := by simp; omega
  have htail := norm_sq_ge_geom_tail_of_support_bound m (μ_f := μ_f) (L_A := L_A) hLf hμA.le
    hρ.1 hρ.2 (i := ⟨0, by omega⟩) (Or.inl h0_lt) (alg.iterate K ⟨0, by omega⟩)
    (fun l hl ↦ (iterate_coord_eq_zero_of_two_add_matMul_le
      (isThreeGroupStructuredOracle_hardFirstOrderOracleSpec m μ_f L_f μ_A L_A)
      alg K ⟨0, by omega⟩ hl).2)
  set r := matMulRoundCount alg.sched K
  have hpow : α * ρ ^ (2 * r) ≤ ε := by
    have heq : (hatMuA μ_A / L_f ^ 2) * (ρ ^ (2 * (2 + r) + 2) / (1 - ρ ^ 2)) =
        α * ρ ^ (2 * r) := by
      dsimp [α]; rw [show 2 * (2 + r) + 2 = 6 + 2 * r by ring, pow_add]; ring
    linarith [htail.trans herr]
  have h1 : Real.log (α / ε) ≤ (2 * (r : ℝ)) * (C * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by
    have h := hard_tail_log_le hμf hμLf hμA hLA hε0 hε_ub hpow; push_cast at h; exact h
  have hmul := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) by positivity)
  have hcancel : Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
      ((2 * (r : ℝ)) * (C * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) = (2 * C) * (r : ℝ) := by
    have h1' := sqrt_cond_hard_cancel hμf hLf hμA hLA_pos (2 * (r : ℝ) * C)
    linarith [show Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
      ((2 * (r : ℝ)) * (C * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) =
      Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
        ((2 * (r : ℝ) * C) * Real.sqrt (μ_A * μ_f / (L_A * L_f))) by ring]
  rw [hcancel] at hmul
  calc (1 / (2 * C)) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α / ε)
      = (Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α / ε)) / (2 * C) := by ring
    _ ≤ (r : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Gradient round lower bound for `unconstrainedHardObj` under primal gradients on any `n`-vertex
graph (`n ≥ 1`). -/
theorem gradRoundCount_ge_of_unconstrainedHardInstance {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) {μ_f L_f ε : ℝ} (hμf : 0 < μ_f) (hμLf : μ_f < L_f)
    (algU : FirstOrderDecentralizedAlg n G (unconstrainedPrimalOracleSpec n μ_f L_f)) (K : ℕ)
    (hε0 : 0 < ε)
    (hε_ub : ε ≤ geomDecayRatio (2 * μ_f / (L_f - μ_f)) ^ 2 /
      (1 - geomDecayRatio (2 * μ_f / (L_f - μ_f)) ^ 2))
    (herr : ‖(algU.iterate K 0).ofLp.1 -
      geomSeqHilbert (geomDecayRatio (2 * μ_f / (L_f - μ_f))) (by
        have h := geomDecayRatio_mem_Ioo
          (show 0 < 2 * μ_f / (L_f - μ_f) by have := sub_pos.mpr hμLf; positivity)
        rw [abs_of_pos h.1]; exact h.2)‖ ^ 2 ≤ ε) :
    let η_f := 2 * μ_f / (L_f - μ_f);
    let ν := geomDecayRatio η_f;
    let γ_f := 2 * L_f / (L_f - μ_f);
    let C_f := Real.sqrt (2 * γ_f) + 2 * γ_f;
    let α_f := ν ^ 2 / (1 - ν ^ 2);
    (1 / (2 * C_f)) * Real.sqrt (L_f / μ_f) * Real.log (α_f / ε) ≤
      (gradRoundCount algU.sched K : ℝ) := by
  intro η_f ν γ_f C_f α_f
  have hLf : 0 < L_f := lt_trans hμf hμLf; have hgap : 0 < L_f - μ_f := sub_pos.mpr hμLf
  have hη : 0 < η_f := by dsimp [η_f]; positivity
  have hγ : 0 < γ_f := by dsimp [γ_f]; positivity
  have hν := geomDecayRatio_mem_Ioo hη
  have hν_abs : |ν| < 1 := by rw [abs_of_pos hν.1]; exact hν.2
  have hν2 : ν ^ 2 < 1 := pow_lt_one₀ hν.1.le hν.2 two_ne_zero
  have h1ν2 : 0 < 1 - ν ^ 2 := sub_pos.mpr hν2; have hα : 0 < α_f := div_pos (pow_pos hν.1 2) h1ν2
  set r := gradRoundCount algU.sched K; set u := (algU.iterate K 0).ofLp.1
  set uStar := geomSeqHilbert ν hν_abs
  have hnorm_tsum : ‖u - uStar‖ ^ 2 = ∑' l : ℕ, (u l - uStar l) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (u - uStar)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h; exact h
  have hsum_lhs : Summable fun l : ℕ ↦ (u l - uStar l) ^ 2 := by
    have h := (lp.memℓp (u - uStar)).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h; exact h
  have hgeom : Summable fun k : ℕ ↦ (ν ^ (2 * r + 2)) * (ν ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg ν) hν2).mul_left _
  have htail_sum : Summable fun l : ℕ ↦ if r ≤ l then (ν ^ 2) ^ (l + 1) else 0 := by
    rw [← summable_nat_add_iff r]; refine hgeom.congr fun k ↦ ?_
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]; ring
  have hpoint : ∀ l : ℕ, (if r ≤ l then (ν ^ 2) ^ (l + 1) else 0) ≤ (u l - uStar l) ^ 2 := by
    intro l; split_ifs with hl
    · rw [iterate_coord_eq_zero_of_gradRoundCount_le algU K 0 hl, zero_sub, neg_sq]
      simp only [uStar, geomSeqHilbert_apply]; ring_nf; rfl
    · exact sq_nonneg _
  have htsum_le := htail_sum.tsum_le_tsum hpoint hsum_lhs
  have hprefix : ∑ l ∈ Finset.range r, (if r ≤ l then (ν ^ 2) ^ (l + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by simp [show ¬ r ≤ l by have := Finset.mem_range.mp hl; omega]
  have hshift := htail_sum.sum_add_tsum_nat_add r; rw [hprefix, zero_add] at hshift
  have heval : (∑' l : ℕ, if r ≤ l then (ν ^ 2) ^ (l + 1) else 0) = α_f * ν ^ (2 * r) := by
    rw [← hshift, show (∑' k : ℕ, if r ≤ k + r then (ν ^ 2) ^ (k + r + 1) else 0) =
        ∑' k : ℕ, (ν ^ (2 * r + 2)) * (ν ^ 2) ^ k from
      tsum_congr fun k ↦ by simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ν) hν2, ← div_eq_mul_inv]
    dsimp [α_f]; rw [show 2 * r + 2 = 2 + 2 * r by ring, pow_add]; ring
  have hpow : α_f * ν ^ (2 * r) ≤ ε := by
    rw [hnorm_tsum] at herr; rw [← heval]; exact htsum_le.trans herr
  have hCf_pos : 0 < C_f := by dsimp [C_f]; positivity
  have h1 : Real.log (α_f / ε) ≤ (2 * (r : ℝ)) * (C_f * Real.sqrt (μ_f / L_f)) := by
    have h := (geom_pow_le_eps_imp_exponent_ge hν.1 hν.2 hα hε0 hε_ub hpow).trans
      (mul_le_mul_of_nonneg_left (neg_log_geomDecayRatio_unconstrained_le hμf hμLf)
        (Nat.cast_nonneg (2 * r)))
    push_cast at h; exact h
  have hsqf : Real.sqrt (μ_f / L_f) * Real.sqrt (L_f / μ_f) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (μ_f / L_f) * (L_f / μ_f) = 1 by field_simp [hμf.ne', hLf.ne'], Real.sqrt_one]
  have hmul_all := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (L_f / μ_f))
  have hcancel : Real.sqrt (L_f / μ_f) * ((2 * (r : ℝ)) * (C_f * Real.sqrt (μ_f / L_f))) =
      (2 * C_f) * (r : ℝ) := by
    calc Real.sqrt (L_f / μ_f) * ((2 * (r : ℝ)) * (C_f * Real.sqrt (μ_f / L_f)))
        = 2 * C_f * (r : ℝ) * (Real.sqrt (μ_f / L_f) * Real.sqrt (L_f / μ_f)) := by ring
      _ = (2 * C_f) * (r : ℝ) := by rw [hsqf]; ring
  rw [hcancel] at hmul_all
  calc (1 / (2 * C_f)) * Real.sqrt (L_f / μ_f) * Real.log (α_f / ε)
      = (Real.sqrt (L_f / μ_f) * Real.log (α_f / ε)) / (2 * C_f) := by ring
    _ ≤ (r : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)

/-! ### 4. Main Lower Complexity Bounds and Consensus-to-Coupled Corollary -/

/-- For `2 ≤ n` and `a ∈ [0, 1)`, `weightedPathLapMatrix n a` satisfies `IsGossipMatrix` on
`SimpleGraph.pathGraph n`. -/
theorem isGossipMatrix_weightedPathLapMatrix {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    let W := weightedPathLapMatrix n a
    let T := W.toEuclideanLin.toContinuousLinearMap
    IsGossipMatrix (SimpleGraph.pathGraph n) (lambdaMinPos T ^ 2) (lambdaMax T ^ 2) W := by
  intro W T
  have hpos_sv := smallestNonzeroSingularValue_weightedPathLapMatrix_pos hn ha
  have hle : lambdaMinPos T ^ 2 ≤ lambdaMax T ^ 2 := by
    rw [lambdaMinPos_def, lambdaMax_def, ← sigmaMinPosSq_def, ← sigmaMaxSq_def]
    exact sigmaMinPosSq_le_sigmaMaxSq T
  refine ⟨posSemidef_weightedPathLapMatrix hn ha, weightedPathLapMatrix_apply_ne_zero_iff hn ha,
    fun y ↦ ?_, by rw [lambdaMinPos_def]; positivity, hle, le_rfl, le_rfl⟩
  have hker := weightedPathLapMatrix_toEuclideanLin_eq_zero_iff hn ha (WithLp.toLp 2 y)
  exact ⟨fun hy ↦ hker.mp (WithLp.ofLp_injective 2 hy),
    fun hconst ↦ congrArg (WithLp.ofLp (p := 2)) (hker.mpr hconst)⟩

/-- For `w ∈ (0, 1]`, `weightedCompleteThreeLapMatrix w` satisfies `IsGossipMatrix` on
`(⊤ : SimpleGraph (Fin 3))`. -/
theorem isGossipMatrix_weightedCompleteThreeLapMatrix {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    let W := weightedCompleteThreeLapMatrix w
    let T := W.toEuclideanLin.toContinuousLinearMap
    IsGossipMatrix (⊤ : SimpleGraph (Fin 3)) (lambdaMinPos T ^ 2) (lambdaMax T ^ 2) W := by
  intro W T
  have hsv : lambdaMinPos T = 1 + 2 * w := by
    rw [lambdaMinPos_def]
    exact smallestNonzeroSingularValue_weightedCompleteThreeLapMatrix_toEuclideanLin hw
  have hle : lambdaMinPos T ^ 2 ≤ lambdaMax T ^ 2 := by
    rw [lambdaMinPos_def, lambdaMax_def, ← sigmaMinPosSq_def, ← sigmaMaxSq_def]
    exact sigmaMinPosSq_le_sigmaMaxSq T
  refine ⟨posSemidef_weightedCompleteThreeLapMatrix hw,
    weightedCompleteThreeLapMatrix_apply_ne_zero_iff hw,
    fun y ↦ ?_, by rw [hsv]; have := hw.1; positivity, hle, le_rfl, le_rfl⟩
  have hker := weightedCompleteThreeLapMatrix_toEuclideanLin_eq_zero_iff hw (WithLp.toLp 2 y)
  exact ⟨fun hy ↦ hker.mp (WithLp.ofLp_injective 2 hy),
    fun hconst ↦ congrArg (WithLp.ofLp (p := 2)) (hker.mpr hconst)⟩

/-- Stationarity equation `(M + 2 η I) z^* = e_0` for `geomSeqHilbert (geomDecayRatio η)`. -/
theorem tridiagQuadObj_stationarity {η : ℝ} (hη : 0 < η) :
    let hρ : |geomDecayRatio η| < 1 := by
      have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2
    tridiagOp (geomSeqHilbert (geomDecayRatio η) hρ) +
      (2 * η) • geomSeqHilbert (geomDecayRatio η) hρ = lp.single 2 0 1 := by
  intro hρ
  have hquad := geomDecayRatio_quad_eq hη
  ext k; cases k with
  | zero =>
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tridiagOp_apply_zero, geomSeqHilbert_apply, lp.single_apply_self]
    linear_combination -hquad
  | succ k =>
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tridiagOp_apply_succ, geomSeqHilbert_apply, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k)]
    have hfactor : -(geomDecayRatio η ^ (k + 1)) + 2 * geomDecayRatio η ^ (k + 1 + 1) -
        geomDecayRatio η ^ (k + 1 + 2) + 2 * η * geomDecayRatio η ^ (k + 1 + 1) =
        -(geomDecayRatio η ^ (k + 1) *
          (geomDecayRatio η ^ 2 - (2 + 2 * η) * geomDecayRatio η + 1)) := by ring
    rw [hfactor, hquad, mul_zero, neg_zero]

/-- Consensus-to-coupled communication lower-bound penalty: for any `n ≥ 2` and any
horizontal-block consensus-encoding matrix `A' ∈ ℝ^{m' × n}` with `ker A' = 𝓛_1`, substituting
`κ_A = L_A / μ_A ≥ n / 2` (`half_mul_le_cond_of_ker_eq_consensus`) into the `√κ_A` factor yields
a `√(n / 2)` penalty over consensus optimization. -/
theorem consensus_coupled_comm_lowerBound_corollary {n m' : ℕ} [NeZero n] (hn : 2 ≤ n)
    (A' : Matrix (Fin m') (Fin n) ℝ)
    (hker : ∀ v : EuclideanSpace ℝ (Fin n), A'.toEuclideanLin v = 0 ↔ ∀ i j : Fin n, v i = v j)
    {c : ℝ} (hc : 0 ≤ c) :
    let L_A := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ‖A'.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2);
    let μ_A := (1 / (n : ℝ)) * sigmaMinPosSq A'.toEuclideanLin.toContinuousLinearMap;
    c * Real.sqrt ((n : ℝ) / 2) ≤ c * Real.sqrt (L_A / μ_A) := by
  dsimp only
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (half_mul_le_cond_of_ker_eq_consensus hn A' hker)) hc

/-! ### 5. Domain-Bound Counterexamples -/

/-- No nonzero matrix `W : Matrix (Fin n) (Fin n) ℝ` can satisfy
`lambdaMax W_op / lambdaMinPos W_op < 1`. -/
theorem not_exists_matrix_condRatio_lt_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.toEuclideanLin.toContinuousLinearMap ≠ 0) :
    ¬ (lambdaMax W.toEuclideanLin.toContinuousLinearMap /
        lambdaMinPos W.toEuclideanLin.toContinuousLinearMap < 1) := by
  set T := W.toEuclideanLin.toContinuousLinearMap
  have hsq : sigmaMinPosSq T ≤ sigmaMaxSq T := sigmaMinPosSq_le_sigmaMaxSq T
  rw [sigmaMinPosSq_def, sigmaMaxSq_def, ← lambdaMinPos_def, ← lambdaMax_def] at hsq
  exact not_lt.mpr ((one_le_div ((lambdaMinPos_pos_iff T).mpr hW)).mpr
    (le_of_sq_le_sq hsq (lambdaMax_nonneg T)))

/-- No coupled-constraint family satisfying `IsCoupledConstraintRegular μ_A L_A A b` can satisfy
`L_A / μ_A < 1`. -/
theorem not_exists_coupledRegular_cond_lt_one {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
    {μ_A L_A : ℝ} {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b) : ¬ (L_A / μ_A < 1) :=
  not_lt.mpr ((one_le_div hA.2.1).mpr hA.2.2.1)

/-- When `0 < μ_A` and `L_A / μ_A ≤ 3 / 2`, the shifted smoothness parameter
`\hat{L}_A = (1 / 2) L_A - (3 / 4) μ_A` is nonpositive (`hatLA μ_A L_A ≤ 0`). -/
theorem hatLA_nonpos_of_cond_le_three_halves {μ_A L_A : ℝ} (hμA : 0 < μ_A)
    (hcond : L_A / μ_A ≤ 3 / 2) : hatLA μ_A L_A ≤ 0 := by
  have hLA : L_A ≤ (3 / 2 : ℝ) * μ_A := (div_le_iff₀ hμA).mp hcond
  rw [hatLA_def]; linarith

end Papers.arxiv_2407_02020
