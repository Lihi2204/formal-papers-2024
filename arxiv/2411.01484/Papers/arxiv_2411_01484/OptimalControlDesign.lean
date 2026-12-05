module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, "Optimal control of discrete-time
nonlinear systems", arXiv:2411.01484, https://arxiv.org/abs/2411.01484. Original paper copyright
(c) 2025 Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_01484.TrajectoryReduction

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Optimal Control Design and Superlinear Iterative Algorithm (`arXiv:2411.01484`, Section III-A)

This module formalizes Section III-A (*Optimal Control Design*) of Chuanzhi Lv, Xunmin Yin,
Hongdan Li, and Huanshui Zhang, *"Optimal control of discrete-time nonlinear systems"*
(`arXiv:2411.01484`): auxiliary OCP and backward costate (`extendAuxControl`, `auxTrajectory`,
`auxCost`, `auxCostate`), repaired equilibrium optimality and stabilization with a counterexample to
the printed costate index, and the inner-outer splitting algorithm (`innerStep`, `iterStep`,
`iterSeq`) with quadratic exactness and global/local Q-superlinear convergence.

## Main declarations

* `Papers.arxiv_2411_01484.extendAuxControl`, `Papers.arxiv_2411_01484.auxTrajectory`,
  `Papers.arxiv_2411_01484.auxCost`, `Papers.arxiv_2411_01484.auxCostate`.
* `Papers.arxiv_2411_01484.hasGradientAt_auxCost_coord`,
  `Papers.arxiv_2411_01484.gradient_auxCost_coord`,
  `Papers.arxiv_2411_01484.repaired_equilibrium_of_isLocalMin_auxCost`,
  `Papers.arxiv_2411_01484.auxCost_strict_min_of_repaired_equilibrium`,
  `Papers.arxiv_2411_01484.auxCost_isMin_iff_repaired_equilibrium`,
  `Papers.arxiv_2411_01484.gradient_eq_zero_of_auxTrajectory_stabilizes`,
  `Papers.arxiv_2411_01484.isMin_of_auxTrajectory_stabilizes`,
  `Papers.arxiv_2411_01484.equilibrium_printed_counterexample`.
* `Papers.arxiv_2411_01484.posDef_add_of_posDef_posSemidef`,
  `Papers.arxiv_2411_01484.isUnit_add_of_posDef_posSemidef`,
  `Papers.arxiv_2411_01484.innerStep`, `Papers.arxiv_2411_01484.iterStep`,
  `Papers.arxiv_2411_01484.iterSeq`, `Papers.arxiv_2411_01484.auxCost_quadratic_one_strict_min`,
  `Papers.arxiv_2411_01484.auxCost_quadratic_one_isMin_iff`,
  `Papers.arxiv_2411_01484.innerStep_ofLp_eq_sub_pow`,
  `Papers.arxiv_2411_01484.dotProduct_mulVec_sub_inv_add_mul`,
  `Papers.arxiv_2411_01484.exists_contraction_inv_add_mul`,
  `Papers.arxiv_2411_01484.exists_norm_pow_inv_add_mul_le`,
  `Papers.arxiv_2411_01484.iterSeq_quadratic_error`,
  `Papers.arxiv_2411_01484.tendsto_iterSeq_quadratic`,
  `Papers.arxiv_2411_01484.isLittleO_iterSeq_quadratic`,
  `Papers.arxiv_2411_01484.exists_ball_tendsto_and_isLittleO_iterSeq`.

## Source correspondence

* `T-arXiv.tex`, Section III-A (lines 176–212): `\label{OCP3_cost}`
  (`auxCost`), `\label{OCP3_sys}` (`auxTrajectory`, `extendAuxControl`), `\label{gamma}`
  (`auxCostate`, `auxCostate_eq_sum`), `\label{equilibrium}` (`hasGradientAt_auxCost_coord`,
  `repaired_equilibrium_of_isLocalMin_auxCost`, `auxCost_isMin_iff_repaired_equilibrium`,
  `equilibrium_printed_counterexample`), lines 196–197
  (`gradient_eq_zero_of_auxTrajectory_stabilizes`, `isMin_of_auxTrajectory_stabilizes`),
  `\label{z_i+1_2}`–`\label{g_M_1_2}` (`innerStep`, `iterStep`, `iterSeq`,
  `posDef_add_of_posDef_posSemidef`, `isUnit_add_of_posDef_posSemidef`,
  `auxCost_quadratic_one_isMin_iff`, `innerStep_ofLp_eq_sub_pow`), and Remark 2
  (`exists_contraction_inv_add_mul`, `tendsto_iterSeq_quadratic`, `isLittleO_iterSeq_quadratic`,
  `exists_ball_tendsto_and_isLittleO_iterSeq`).

## Formalization Notes

* In `arXiv:2411.01484`, Section III-A, Equation `(8)` (`\label{equilibrium}`, line 194), the
  equilibrium condition is printed as $0 = R\upsilon_i + \gamma_i$. Since $z_{i+1} = z_i +
  \upsilon_i$ couples $\upsilon_i$ to $z_{i+1}, \dots, z_M$, the exact partial
  gradient is $R\upsilon_i + \gamma_{i+1}$ (`hasGradientAt_auxCost_coord`,
  `auxCost_isMin_iff_repaired_equilibrium`), refuting the printed index via
  `equilibrium_printed_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2411_01484

open Filter Matrix Set PaperLib
open scoped BigOperators Gradient InnerProductSpace ContDiff Topology Asymptotics ComplexOrder

/-! ### 1. Auxiliary Optimal Control Problem and Costate Recursion -/

section AuxRollout

/-- Extend a finite-horizon auxiliary control profile $\upsilon$ by zero for indices $i \ge M$. -/
def extendAuxControl {M : ℕ} {ι : Type*} (υ : Fin M → EuclideanSpace ℝ ι) (i : ℕ) :
    EuclideanSpace ℝ ι := if hi : i < M then υ ⟨i, hi⟩ else 0
/-- Definitional unfolding of `extendAuxControl`. -/
theorem extendAuxControl_def {M : ℕ} {ι : Type*} (υ : Fin M → EuclideanSpace ℝ ι) (i : ℕ) :
    extendAuxControl υ i = if hi : i < M then υ ⟨i, hi⟩ else 0 := rfl
/-- Evaluating `extendAuxControl` at `(i : Fin M).val` recovers `υ i`. -/
@[grind =] lemma extendAuxControl_coe {M : ℕ} {ι : Type*}
    (υ : Fin M → EuclideanSpace ℝ ι) (i : Fin M) : extendAuxControl υ i.val = υ i := by
  simp [extendAuxControl, i.isLt]
/-- Evaluating `extendAuxControl` below the horizon $M$ recovers `υ ⟨i, hi⟩`. -/
@[simp, grind =] lemma extendAuxControl_of_lt {M : ℕ} {ι : Type*}
    (υ : Fin M → EuclideanSpace ℝ ι) {i : ℕ} (hi : i < M) : extendAuxControl υ i = υ ⟨i, hi⟩ := by
  simp [extendAuxControl, hi]
/-- Evaluating `extendAuxControl` at or beyond the horizon $M$ gives zero. -/
@[simp, grind =] lemma extendAuxControl_of_le {M : ℕ} {ι : Type*}
    (υ : Fin M → EuclideanSpace ℝ ι) {i : ℕ} (hi : M ≤ i) : extendAuxControl υ i = 0 := by
  simp [extendAuxControl, not_lt_of_ge hi]

/-- Auxiliary state trajectory $z_{i+1} = z_i + \upsilon_i$ initialized at $z_0 = \eta$. -/
def auxTrajectory {ι : Type*} (η : EuclideanSpace ℝ ι) (υ : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    EuclideanSpace ℝ ι := Dynamics.stateRollout (fun _ z v ↦ z + v) η υ i
/-- Definitional unfolding of `auxTrajectory` via `Dynamics.stateRollout`. -/
theorem auxTrajectory_def {ι : Type*} (η : EuclideanSpace ℝ ι) (υ : ℕ → EuclideanSpace ℝ ι)
    (i : ℕ) : auxTrajectory η υ i = Dynamics.stateRollout (fun _ z v ↦ z + v) η υ i := rfl
/-- Initial state $z_0 = \eta$ of `auxTrajectory`. -/
@[simp, grind =] lemma auxTrajectory_zero {ι : Type*} (η : EuclideanSpace ℝ ι)
    (υ : ℕ → EuclideanSpace ℝ ι) : auxTrajectory η υ 0 = η := rfl
/-- One-step additive transition $z_{i+1} = z_i + \upsilon_i$ of `auxTrajectory`. -/
@[simp, grind =] lemma auxTrajectory_succ {ι : Type*} (η : EuclideanSpace ℝ ι)
    (υ : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    auxTrajectory η υ (i + 1) = auxTrajectory η υ i + υ i := rfl

/-- Closed-form cumulative-control expression $z_i = \eta + \sum_{k=0}^{i-1} \upsilon_k$. -/
theorem auxTrajectory_eq_add_sum {ι : Type*} (η : EuclideanSpace ℝ ι)
    (υ : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    auxTrajectory η υ i = η + ∑ k ∈ Finset.range i, υ k := by
  induction i with
  | zero => simp
  | succ i ih => rw [auxTrajectory_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma auxTrajectory_update_of_le {M : ℕ} {ι : Type*} (η : EuclideanSpace ℝ ι)
    (υ : Fin M → EuclideanSpace ℝ ι) (i : Fin M) (w : EuclideanSpace ℝ ι) {j : ℕ}
    (hj : j ≤ i.val) : auxTrajectory η (extendAuxControl (Function.update υ i w)) j =
      auxTrajectory η (extendAuxControl υ) j :=
  Dynamics.stateRollout_congr_control fun t ht ↦ by
    have htlt : t < i.val := lt_of_lt_of_le ht hj
    have htM : t < M := lt_trans htlt i.isLt
    simp [htM,
      Function.update_of_ne (fun h : (⟨t, htM⟩ : Fin M) = i ↦ htlt.ne (congrArg Fin.val h))]

private lemma auxTrajectory_update_of_lt {M : ℕ} {ι : Type*} (η : EuclideanSpace ℝ ι)
    (υ : Fin M → EuclideanSpace ℝ ι) (i : Fin M) (w : EuclideanSpace ℝ ι) {j : ℕ}
    (hj : i.val < j) : auxTrajectory η (extendAuxControl (Function.update υ i w)) j =
      auxTrajectory η (extendAuxControl υ) j + (w - υ i) := by
  rw [auxTrajectory_eq_add_sum, auxTrajectory_eq_add_sum]
  have hmem : i.val ∈ Finset.range j := Finset.mem_range.mpr hj
  have h1 := Finset.add_sum_erase (Finset.range j) (extendAuxControl (Function.update υ i w)) hmem
  have h2 := Finset.add_sum_erase (Finset.range j) (extendAuxControl υ) hmem
  have herase : ∑ k ∈ (Finset.range j).erase i.val,
      extendAuxControl (Function.update υ i w) k =
      ∑ k ∈ (Finset.range j).erase i.val, extendAuxControl υ k :=
    Finset.sum_congr rfl fun k hk ↦ by
      by_cases hkM : k < M
      · simp [hkM, Function.update_of_ne
          (fun h : ⟨k, hkM⟩ = i ↦ (Finset.mem_erase.mp hk).1 (congrArg Fin.val h))]
      · simp [not_lt.mp hkM]
  rw [← h1, ← h2, herase, extendAuxControl_coe, extendAuxControl_coe, Function.update_self]; abel

private lemma sum_fin_lt_add_eq_sum_Icc {α : Type*} [AddCommMonoid α] {M : ℕ}
    (f : ℕ → α) (i : Fin M) : (∑ k : Fin M, if i.val < k.val then f k.val else 0) + f M =
      ∑ j ∈ Finset.Icc (i.val + 1) M, f j := by
  have hsplit : Finset.Icc (i.val + 1) M = insert M (Finset.Ico (i.val + 1) M) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm, ← Finset.sum_filter]; congr 1
  refine Finset.sum_bij (fun (k : Fin M) _ ↦ k.val)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by simpa using hk, k.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1

end AuxRollout

section AuxObjectiveAndCostate

variable {ι : Type*} [Fintype ι]

private lemma dist_lt_of_quadForm_lt {m q r : ℝ} (hm : 0 < m) {z zStar : EuclideanSpace ℝ ι}
    (hlow : m * ‖z - zStar‖ ^ 2 ≤ q) (hq : q < m * r ^ 2) (hr : 0 < r) : dist z zStar < r := by
  rw [dist_eq_norm]
  have hsq : ‖z - zStar‖ ^ 2 < r ^ 2 := lt_of_mul_lt_mul_left (hlow.trans_lt hq) hm.le
  nlinarith [norm_nonneg (z - zStar)]

/-- Auxiliary horizon-$M$ cumulative cost functional
$J_M(\upsilon) = \sum_{i=0}^{M-1} [J(z_i) + \frac{1}{2} \upsilon_i^\top R \upsilon_i] + J(z_M)$. -/
noncomputable def auxCost (J : EuclideanSpace ℝ ι → ℝ) (R : Matrix ι ι ℝ) (M : ℕ)
    (η : EuclideanSpace ℝ ι) (υ : Fin M → EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : Fin M, (J (auxTrajectory η (extendAuxControl υ) i.val) +
    (1 / 2 : ℝ) * ((υ i).ofLp ⬝ᵥ (R *ᵥ (υ i).ofLp)))) + J (auxTrajectory η (extendAuxControl υ) M)
/-- Definitional unfolding of `auxCost`. -/
theorem auxCost_def (J : EuclideanSpace ℝ ι → ℝ) (R : Matrix ι ι ℝ) (M : ℕ)
    (η : EuclideanSpace ℝ ι) (υ : Fin M → EuclideanSpace ℝ ι) :
    auxCost J R M η υ = (∑ i : Fin M, (J (auxTrajectory η (extendAuxControl υ) i.val) +
      (1 / 2 : ℝ) * ((υ i).ofLp ⬝ᵥ (R *ᵥ (υ i).ofLp)))) +
      J (auxTrajectory η (extendAuxControl υ) M) := rfl
/-- Evaluation formula for `auxCost`. -/
@[simp, grind =] lemma auxCost_apply (J : EuclideanSpace ℝ ι → ℝ) (R : Matrix ι ι ℝ) (M : ℕ)
    (η : EuclideanSpace ℝ ι) (υ : Fin M → EuclideanSpace ℝ ι) :
    auxCost J R M η υ = (∑ i : Fin M, (J (auxTrajectory η (extendAuxControl υ) i.val) +
      (1 / 2 : ℝ) * ((υ i).ofLp ⬝ᵥ (R *ᵥ (υ i).ofLp)))) +
      J (auxTrajectory η (extendAuxControl υ) M) := rfl

/-- Backward costate sequence $\gamma_i$ satisfying $\gamma_M = \nabla J(z_M)$,
$\gamma_i = \gamma_{i+1} + \nabla J(z_i)$ for $i < M$, and $\gamma_i = 0$ for $i > M$. -/
noncomputable def auxCostate (J : EuclideanSpace ℝ ι → ℝ) (M : ℕ)
    (z : ℕ → EuclideanSpace ℝ ι) (i : ℕ) : EuclideanSpace ℝ ι :=
  if i < M then auxCostate J M z (i + 1) + ∇ J (z i) else if i = M then ∇ J (z M) else 0
termination_by M + 1 - i
/-- Recursive characterization of `auxCostate`. -/
theorem auxCostate_def (J : EuclideanSpace ℝ ι → ℝ) (M : ℕ) (z : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    auxCostate J M z i = if i < M then auxCostate J M z (i + 1) + ∇ J (z i)
      else if i = M then ∇ J (z M) else 0 := by rw [auxCostate]
/-- Terminal boundary condition $\gamma_M = \nabla J(z_M)$ for `auxCostate`. -/
@[simp, grind =] lemma auxCostate_terminal (J : EuclideanSpace ℝ ι → ℝ) (M : ℕ)
    (z : ℕ → EuclideanSpace ℝ ι) : auxCostate J M z M = ∇ J (z M) := by rw [auxCostate]; simp
/-- Backward costate step $\gamma_i = \gamma_{i+1} + \nabla J(z_i)$ for $i < M$. -/
@[simp, grind =] lemma auxCostate_of_lt (J : EuclideanSpace ℝ ι → ℝ) (M : ℕ)
    (z : ℕ → EuclideanSpace ℝ ι) {i : ℕ} (hi : i < M) :
    auxCostate J M z i = auxCostate J M z (i + 1) + ∇ J (z i) := by rw [auxCostate]; simp [hi]

/-- Closed-form future-gradient sum $\gamma_i = \sum_{j=i}^M \nabla J(z_j)$ for $i \le M$. -/
theorem auxCostate_eq_sum (J : EuclideanSpace ℝ ι → ℝ) (M : ℕ)
    (z : ℕ → EuclideanSpace ℝ ι) {i : ℕ} (hi : i ≤ M) :
    auxCostate J M z i = ∑ j ∈ Finset.Icc i M, ∇ J (z j) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  induction d generalizing i with
  | zero => obtain rfl : i = M := by omega
            simp
  | succ d ih =>
    rw [auxCostate_of_lt J M z (by omega), ih (by omega) (by omega),
      ← Finset.insert_Icc_add_one_left_eq_Icc hi, Finset.sum_insert (by simp), add_comm]

/-! ### 2. Stationarity, Repaired Optimality, and Counterexample -/

private noncomputable def mulVecCLM (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
      map_add' := fun _ _ ↦ by ext; simp [mulVec_add]
      map_smul' := fun _ _ ↦ by ext; simp [mulVec_smul] }

private noncomputable def mulVecCLMHom :
    Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) where
  toFun := mulVecCLM
  map_add' _ _ := by ext; simp [mulVecCLM, add_mulVec]
  map_smul' _ _ := by ext; simp [mulVecCLM, smul_mulVec]

private lemma continuous_mulVecCLM :
    Continuous (mulVecCLM : Matrix ι ι ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :=
  mulVecCLMHom.continuous_of_finiteDimensional.congr fun _ ↦ rfl

private lemma tendsto_norm_mulVecCLM_of_tendsto_zero {X : Type*} {l : Filter X}
    {f : X → Matrix ι ι ℝ} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun x ↦ ‖mulVecCLM (f x)‖) l (𝓝 0) := by
  have h0 : ‖mulVecCLM (0 : Matrix ι ι ℝ)‖ = 0 := by
    change ‖mulVecCLMHom (0 : Matrix ι ι ℝ)‖ = 0; rw [map_zero, norm_zero]
  exact h0 ▸ (continuous_norm.tendsto _).comp ((continuous_mulVecCLM.tendsto 0).comp hf)

private lemma inner_toLp_left (u : ι → ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 u, v⟫_ℝ = u ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma quadForm_sub_linear {R : Matrix ι ι ℝ} (hR : R.IsSymm) (u w : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (R *ᵥ w.ofLp)) - (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)) -
      ⟪WithLp.toLp 2 (R *ᵥ u.ofLp), w - u⟫_ℝ =
      (1 / 2 : ℝ) * ((w - u).ofLp ⬝ᵥ (R *ᵥ (w - u).ofLp)) := by
  rw [inner_toLp_left]
  have hsymm : u.ofLp ⬝ᵥ (R *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hR.eq, dotProduct_comm]
  have h1 : (w - u).ofLp ⬝ᵥ (R *ᵥ (w - u).ofLp) = w.ofLp ⬝ᵥ (R *ᵥ w.ofLp) -
      u.ofLp ⬝ᵥ (R *ᵥ w.ofLp) - w.ofLp ⬝ᵥ (R *ᵥ u.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
    change (w.ofLp - u.ofLp) ⬝ᵥ (R *ᵥ (w.ofLp - u.ofLp)) = _
    rw [sub_dotProduct, mulVec_sub, dotProduct_sub, dotProduct_sub]; ring
  have h2 : (R *ᵥ u.ofLp) ⬝ᵥ (w - u).ofLp = w.ofLp ⬝ᵥ (R *ᵥ u.ofLp) - u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
    change (R *ᵥ u.ofLp) ⬝ᵥ (w.ofLp - u.ofLp) = _
    rw [dotProduct_sub, dotProduct_comm (R *ᵥ u.ofLp) w.ofLp, dotProduct_comm (R *ᵥ u.ofLp) u.ofLp]
  rw [h1, h2, hsymm]; ring

private lemma hasGradientAt_of_eq {f g : EuclideanSpace ℝ ι → ℝ} {gf gf' u : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f gf u) (hfg : ∀ w, f w = g w) (hg : gf = gf') : HasGradientAt g gf' u := by
  rwa [← funext hfg, ← hg]

private lemma hasGradientAt_taylorQuad (c₀ : ℝ) (g z₀ : EuclideanSpace ℝ ι)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (z : EuclideanSpace ℝ ι) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι ↦
      c₀ + ⟪g, w - z₀⟫_ℝ + (1 / 2 : ℝ) * ((w - z₀).ofLp ⬝ᵥ (H *ᵥ (w - z₀).ofLp)))
      (g + WithLp.toLp 2 (H *ᵥ (z - z₀).ofLp)) z := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc; let B := mulVecCLM H; have hpos : 0 < ‖B‖ + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds z (div_pos (mul_pos two_pos hc) hpos)] with w hw
  have hlt := (lt_div_iff₀ hpos).mp (by simpa [dist_eq_norm] using hw : ‖w - z‖ < 2 * c / (‖B‖ + 1))
  have hsub : (w - z₀) - (z - z₀) = w - z := by abel
  have hq := quadForm_sub_linear hH (z - z₀) (w - z₀); rw [hsub] at hq
  have hlin : ⟪g, w - z₀⟫_ℝ - ⟪g, z - z₀⟫_ℝ = ⟪g, w - z⟫_ℝ := by rw [← inner_sub_right, hsub]
  have heq : (c₀ + ⟪g, w - z₀⟫_ℝ + (1 / 2 : ℝ) * ((w - z₀).ofLp ⬝ᵥ (H *ᵥ (w - z₀).ofLp))) -
      (c₀ + ⟪g, z - z₀⟫_ℝ + (1 / 2 : ℝ) * ((z - z₀).ofLp ⬝ᵥ (H *ᵥ (z - z₀).ofLp))) -
      ⟪g + WithLp.toLp 2 (H *ᵥ (z - z₀).ofLp), w - z⟫_ℝ = (1 / 2 : ℝ) * ⟪B (w - z), w - z⟫_ℝ := by
    rw [inner_add_left, show B (w - z) = WithLp.toLp 2 (H *ᵥ (w - z).ofLp) from rfl,
      inner_toLp_left (H *ᵥ (w - z).ofLp), dotProduct_comm (H *ᵥ (w - z).ofLp) (w - z).ofLp]
    linarith
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb := (abs_real_inner_le_norm (B (w - z)) (w - z)).trans ((mul_le_mul_of_nonneg_right
    (B.le_opNorm _) (norm_nonneg _)).trans (by nlinarith [norm_nonneg (w - z)] :
      ‖B‖ * ‖w - z‖ * ‖w - z‖ ≤ (‖B‖ + 1) * ‖w - z‖ ^ 2))
  exact (by linarith : (1 / 2 : ℝ) * |⟪B (w - z), w - z⟫_ℝ| ≤
    ((1 / 2 : ℝ) * ((‖B‖ + 1) * ‖w - z‖)) * ‖w - z‖).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma hasGradientAt_half_quadForm {R : Matrix ι ι ℝ} (hR : R.IsSymm)
    (u : EuclideanSpace ℝ ι) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (R *ᵥ w.ofLp)))
      (WithLp.toLp 2 (R *ᵥ u.ofLp)) u :=
  hasGradientAt_of_eq (hasGradientAt_taylorQuad 0 0 0 hR u) (fun _ ↦ by simp) (by simp)

private lemma hasGradientAt_fun_add {f g : EuclideanSpace ℝ ι → ℝ} {gf gg u : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f gf u) (hg : HasGradientAt g gg u) :
    HasGradientAt (fun w ↦ f w + g w) (gf + gg) u := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.fun_add hg

private lemma hasGradientAt_fun_sum {α : Type*} (s : Finset α)
    {f : α → EuclideanSpace ℝ ι → ℝ} {gf : α → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι}
    (hf : ∀ a ∈ s, HasGradientAt (f a) (gf a) u) :
    HasGradientAt (fun w ↦ ∑ a ∈ s, f a w) (∑ a ∈ s, gf a) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun a ha ↦ hasGradientAt_iff_hasFDerivAt.mp (hf a ha)

private lemma hasGradientAt_shifted {J : EuclideanSpace ℝ ι → ℝ}
    {z u : EuclideanSpace ℝ ι} (hJ : DifferentiableAt ℝ J z) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι ↦ J (z + (w - u))) (∇ J z) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ z + (w - u))
      (ContinuousLinearMap.id ℝ _) u := by simpa using ((hasFDerivAt_id u).sub_const u).const_add z
  have hJ0 : HasFDerivAt J ((InnerProductSpace.toDual ℝ _) (∇ J z)) (z + (u - u)) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hJ.hasGradientAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hJ0.comp u h1

/-- For differentiable $J$ and symmetric $R$, the partial gradient of `auxCost J R M η` with respect
to coordinate $\upsilon_i$ is $R\upsilon_i + \gamma_{i+1}$. -/
theorem hasGradientAt_auxCost_coord {J : EuclideanSpace ℝ ι → ℝ} {R : Matrix ι ι ℝ}
    {M : ℕ} (η : EuclideanSpace ℝ ι) (υ : Fin M → EuclideanSpace ℝ ι)
    (hJ : Differentiable ℝ J) (hR : R.IsSymm) (i : Fin M) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι ↦ auxCost J R M η (Function.update υ i w))
      (WithLp.toLp 2 (R *ᵥ (υ i).ofLp) +
        auxCostate J M (auxTrajectory η (extendAuxControl υ)) (i.val + 1)) (υ i) := by
  let z := auxTrajectory η (extendAuxControl υ)
  have hstage : ∀ k : Fin M, HasGradientAt
      (fun w ↦ J (auxTrajectory η (extendAuxControl (Function.update υ i w)) k.val) +
        (1 / 2 : ℝ) * ((Function.update υ i w k).ofLp ⬝ᵥ (R *ᵥ (Function.update υ i w k).ofLp)))
      ((if i.val < k.val then ∇ J (z k.val) else 0) +
        if k = i then WithLp.toLp 2 (R *ᵥ (υ i).ofLp) else 0) (υ i) := fun k ↦ by
    have hJk : HasGradientAt
        (fun w ↦ J (auxTrajectory η (extendAuxControl (Function.update υ i w)) k.val))
        (if i.val < k.val then ∇ J (z k.val) else 0) (υ i) := by
      by_cases hik : i.val < k.val
      · simp only [hik, ↓reduceIte]
        exact hasGradientAt_of_eq (hasGradientAt_shifted (hJ (z k.val)))
          (fun w ↦ congrArg J (auxTrajectory_update_of_lt η υ i w hik).symm) rfl
      · simp only [hik, ↓reduceIte]; exact hasGradientAt_of_eq
          (hasGradientAt_const (υ i) (J (z k.val)))
          (fun w ↦ congrArg J (auxTrajectory_update_of_le η υ i w (not_lt.mp hik)).symm) rfl
    have hRk : HasGradientAt (fun w ↦ (1 / 2 : ℝ) *
        ((Function.update υ i w k).ofLp ⬝ᵥ (R *ᵥ (Function.update υ i w k).ofLp)))
        (if k = i then WithLp.toLp 2 (R *ᵥ (υ i).ofLp) else 0) (υ i) := by
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, Function.update_self]
        exact hasGradientAt_half_quadForm hR (υ k)
      · simp only [hki, ↓reduceIte, Function.update_of_ne hki]; exact hasGradientAt_const (υ i) _
    exact hasGradientAt_fun_add hJk hRk
  have hterm := hasGradientAt_of_eq (hasGradientAt_shifted (u := υ i) (hJ (z M)))
    (fun w ↦ congrArg J (auxTrajectory_update_of_lt η υ i w i.isLt).symm) rfl
  refine hasGradientAt_of_eq
    (hasGradientAt_fun_add (hasGradientAt_fun_sum Finset.univ fun k _ ↦ hstage k) hterm)
    (fun _ ↦ rfl) ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
    auxCostate_eq_sum J M z i.isLt, ← sum_fin_lt_add_eq_sum_Icc (fun j ↦ ∇ J (z j)) i]
  simp only [Finset.mem_univ, ↓reduceIte]; abel

/-- Coordinate gradient formula $\nabla_{\upsilon_i} J_M(\upsilon) = R\upsilon_i + \gamma_{i+1}$
for differentiable $J$ and symmetric $R$. -/
theorem gradient_auxCost_coord {J : EuclideanSpace ℝ ι → ℝ} {R : Matrix ι ι ℝ}
    {M : ℕ} (η : EuclideanSpace ℝ ι) (υ : Fin M → EuclideanSpace ℝ ι)
    (hJ : Differentiable ℝ J) (hR : R.IsSymm) (i : Fin M) :
    ∇ (fun w : EuclideanSpace ℝ ι ↦ auxCost J R M η (Function.update υ i w)) (υ i) =
      WithLp.toLp 2 (R *ᵥ (υ i).ofLp) +
        auxCostate J M (auxTrajectory η (extendAuxControl υ)) (i.val + 1) :=
  (hasGradientAt_auxCost_coord η υ hJ hR i).gradient

/-- At a local minimizer of `auxCost J R M η` with differentiable $J$ and $R \succ 0$, the repaired
stationarity condition $R\upsilon_i + \gamma_{i+1} = 0$ holds for every $i : \mathrm{Fin}\,M$. -/
theorem repaired_equilibrium_of_isLocalMin_auxCost {J : EuclideanSpace ℝ ι → ℝ}
    {R : Matrix ι ι ℝ} {M : ℕ} {η : EuclideanSpace ℝ ι} {υ : Fin M → EuclideanSpace ℝ ι}
    (hmin : IsLocalMin (auxCost J R M η) υ) (hJ : Differentiable ℝ J) (hR : R.PosDef)
    (i : Fin M) : WithLp.toLp 2 (R *ᵥ (υ i).ofLp) +
      auxCostate J M (auxTrajectory η (extendAuxControl υ)) (i.val + 1) = 0 := by
  have hcont : Continuous (Function.update υ i) := continuous_pi fun k ↦ by
    by_cases hki : k = i
    · subst hki; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hki] using continuous_const
  have hmin_c : IsLocalMin (fun w ↦ auxCost J R M η (Function.update υ i w)) (υ i) := by
    rw [IsLocalMin, IsMinFilter] at hmin ⊢
    exact hcont.continuousAt.tendsto.eventually ((Function.update_eq_self i υ).symm ▸ hmin)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).map_eq_zero_iff.mp
    (IsLocalMin.hasFDerivAt_eq_zero hmin_c
      (hasGradientAt_auxCost_coord η υ hJ (isHermitian_iff_isSymm.mp hR.isHermitian) i).hasFDerivAt)

private lemma convex_first_order_lower_bound {J : EuclideanSpace ℝ ι → ℝ}
    (hconv : ConvexOn ℝ Set.univ J) (hJ : Differentiable ℝ J) (x y : EuclideanSpace ℝ ι) :
    J x + ⟪∇ J x, y - x⟫_ℝ ≤ J y := by
  by_contra hlt; push Not at hlt
  set gap := J x + ⟪∇ J x, y - x⟫_ℝ - J y
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hden : 0 < 2 * (‖y - x‖ + 1) := by positivity
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp
    (hasGradientAt_iff_isLittleO.mp (hJ x).hasGradientAt) (div_pos hgap hden))
  set t : ℝ := min (1 / 2) (r / (2 * (‖y - x‖ + 1)))
  have htpos : 0 < t := lt_min (by norm_num) (div_pos hr hden)
  have ht1 : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2) (r / (2 * (‖y - x‖ + 1)))]
  have hdist : dist (x + t • (y - x)) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg (y - x)])
  have hnear := hb hdist
  rw [add_sub_cancel_left, inner_smul_right, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    abs_of_pos htpos] at hnear
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by rw [sub_smul, one_smul, smul_sub]; abel
  have hJle := hconv.2 (mem_univ x) (mem_univ y) ht1 htpos.le (by ring)
  simp only [← hcomb, smul_eq_mul] at hJle
  have hmid : t * gap ≤ t * (gap / (2 * (‖y - x‖ + 1)) * ‖y - x‖) := by
    dsimp only [gap]; linarith [(abs_le.mp hnear).1, show gap / (2 * (‖y - x‖ + 1)) *
      (t * ‖y - x‖) = t * (gap / (2 * (‖y - x‖ + 1)) * ‖y - x‖) by ring]
  have hstr : gap / (2 * (‖y - x‖ + 1)) * ‖y - x‖ < gap := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg (y - x)]
  linarith [mul_lt_mul_of_pos_left hstr htpos]

private lemma convexOn_univ_of_forall_sub_nonneg {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hge : ∀ x y : EuclideanSpace ℝ ι, f x + ⟪g x, y - x⟫_ℝ ≤ f y) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; let m := a • x + b • y
  have hcomb : a • (x - m) + b • (y - m) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]; exact sub_self m
  have hlin : a * ⟪g m, x - m⟫_ℝ + b * ⟪g m, y - m⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  linarith [mul_le_mul_of_nonneg_left (hge m x) ha, mul_le_mul_of_nonneg_left (hge m y) hb,
    show a * f m + b * f m = f m by linear_combination f m * hab]

private lemma auxCost_sub_ge_of_convex {J : EuclideanSpace ℝ ι → ℝ} {R : Matrix ι ι ℝ}
    {M : ℕ} (η : EuclideanSpace ℝ ι) (υ υ' : Fin M → EuclideanSpace ℝ ι)
    (hconv : ConvexOn ℝ Set.univ J) (hJ : Differentiable ℝ J) (hR : R.IsSymm) :
    auxCost J R M η υ' - auxCost J R M η υ ≥
      (∑ i : Fin M, ⟪WithLp.toLp 2 (R *ᵥ (υ i).ofLp) +
        auxCostate J M (auxTrajectory η (extendAuxControl υ)) (i.val + 1), υ' i - υ i⟫_ℝ) +
      (1 / 2 : ℝ) * ∑ i : Fin M, (υ' i - υ i).ofLp ⬝ᵥ (R *ᵥ (υ' i - υ i).ofLp) := by
  let z := auxTrajectory η (extendAuxControl υ); let z' := auxTrajectory η (extendAuxControl υ')
  let δ : Fin M → EuclideanSpace ℝ ι := fun i ↦ υ' i - υ i
  have hzdiff : ∀ j ≤ M, z' j - z j = ∑ i : Fin M, if i.val < j then δ i else 0 := fun j hj ↦ by
    dsimp only [z, z']; rw [auxTrajectory_eq_add_sum, auxTrajectory_eq_add_sum,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_filter]
    exact Finset.sum_bij (fun k hk ↦ (⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hj⟩ : Fin M))
      (fun k hk ↦ by simp [Finset.mem_range.mp hk]) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (by simpa using hi), by ext; rfl⟩)
      (fun k hk ↦ by simp [lt_of_lt_of_le (Finset.mem_range.mp hk) hj, δ])
  have hJle : ∀ j ≤ M, (∑ i : Fin M, if i.val < j then ⟪∇ J (z j), δ i⟫_ℝ else 0) ≤
      J (z' j) - J (z j) := fun j hj ↦ by
    have h1 := convex_first_order_lower_bound hconv hJ (z j) (z' j)
    rw [hzdiff j hj, inner_sum] at h1
    linarith [show ∑ i : Fin M, ⟪∇ J (z j), if i.val < j then δ i else 0⟫_ℝ =
      ∑ i : Fin M, if i.val < j then ⟪∇ J (z j), δ i⟫_ℝ else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
  have hterm : ∑ i : Fin M, ⟪∇ J (z M), δ i⟫_ℝ ≤ J (z' M) - J (z M) :=
    (le_of_eq (Finset.sum_congr rfl fun (i : Fin M) _ ↦ by simp [i.isLt])).trans (hJle M le_rfl)
  have hJsum : ∑ i : Fin M, ⟪auxCostate J M z (i.val + 1), δ i⟫_ℝ ≤
      (∑ k : Fin M, (J (z' k.val) - J (z k.val))) + (J (z' M) - J (z M)) := by
    have hle := add_le_add (Finset.sum_le_sum (s := Finset.univ) fun (k : Fin M) _ ↦
      hJle k.val k.isLt.le) hterm
    rw [Finset.sum_comm, ← Finset.sum_add_distrib] at hle
    exact (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [auxCostate_eq_sum J M z i.isLt, sum_inner,
        ← sum_fin_lt_add_eq_sum_Icc (fun j ↦ ⟪∇ J (z j), δ i⟫_ℝ) i])).trans hle
  have hRsum : ∑ i : Fin M, ((1 / 2 : ℝ) * ((υ' i).ofLp ⬝ᵥ (R *ᵥ (υ' i).ofLp)) -
      (1 / 2 : ℝ) * ((υ i).ofLp ⬝ᵥ (R *ᵥ (υ i).ofLp))) =
      (∑ i : Fin M, ⟪WithLp.toLp 2 (R *ᵥ (υ i).ofLp), δ i⟫_ℝ) +
        (1 / 2 : ℝ) * ∑ i : Fin M, (δ i).ofLp ⬝ᵥ (R *ᵥ (δ i).ofLp) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linarith [quadForm_sub_linear hR (υ i) (υ' i)]
  have htot : auxCost J R M η υ' - auxCost J R M η υ =
      ((∑ k : Fin M, (J (z' k.val) - J (z k.val))) + (J (z' M) - J (z M))) +
        ∑ i : Fin M, ((1 / 2 : ℝ) * ((υ' i).ofLp ⬝ᵥ (R *ᵥ (υ' i).ofLp)) -
          (1 / 2 : ℝ) * ((υ i).ofLp ⬝ᵥ (R *ᵥ (υ i).ofLp))) := by
    simp only [auxCost_apply, z, z']; rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  have hadd : ∑ i : Fin M, ⟪WithLp.toLp 2 (R *ᵥ (υ i).ofLp) + auxCostate J M z (i.val + 1),
      δ i⟫_ℝ = (∑ i : Fin M, ⟪WithLp.toLp 2 (R *ᵥ (υ i).ofLp), δ i⟫_ℝ) +
      ∑ i : Fin M, ⟪auxCostate J M z (i.val + 1), δ i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ inner_add_left _ _ _
  linarith

/-- If $J$ is convex and differentiable, $R \succ 0$, and $R\upsilon_i + \gamma_{i+1} = 0$ for all
$i$, then $\upsilon$ strictly minimizes `auxCost J R M η`. -/
theorem auxCost_strict_min_of_repaired_equilibrium {J : EuclideanSpace ℝ ι → ℝ}
    {R : Matrix ι ι ℝ} {M : ℕ} {η : EuclideanSpace ℝ ι} {υ : Fin M → EuclideanSpace ℝ ι}
    (hconv : ConvexOn ℝ Set.univ J) (hJ : Differentiable ℝ J) (hR : R.PosDef)
    (heq : ∀ i : Fin M, WithLp.toLp 2 (R *ᵥ (υ i).ofLp) +
      auxCostate J M (auxTrajectory η (extendAuxControl υ)) (i.val + 1) = 0)
    {υ' : Fin M → EuclideanSpace ℝ ι} (hne : υ' ≠ υ) :
    auxCost J R M η υ < auxCost J R M η υ' := by
  have hlow := auxCost_sub_ge_of_convex η υ υ' hconv hJ (isHermitian_iff_isSymm.mp hR.isHermitian)
  have hzero : ∑ i : Fin M, ⟪WithLp.toLp 2 (R *ᵥ (υ i).ofLp) +
      auxCostate J M (auxTrajectory η (extendAuxControl υ)) (i.val + 1), υ' i - υ i⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [heq i, inner_zero_left]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hne_lp : (υ' i₀ - υ i₀).ofLp ≠ 0 := fun h0 ↦
    hi₀ (by ext j; exact sub_eq_zero.mp (congrFun h0 j))
  have hpos : 0 < ∑ i : Fin M, (υ' i - υ i).ofLp ⬝ᵥ (R *ᵥ (υ' i - υ i).ofLp) :=
    Finset.sum_pos' (fun i _ ↦ by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (υ' i - υ i).ofLp)
      ⟨i₀, Finset.mem_univ i₀, hR.dotProduct_mulVec_pos hne_lp⟩
  linarith

/-- When $J$ is convex and differentiable and $R \succ 0$, $\upsilon$ globally minimizes
`auxCost J R M η` if and only if $R\upsilon_i + \gamma_{i+1} = 0$ for all $i : \mathrm{Fin}\,M$. -/
theorem auxCost_isMin_iff_repaired_equilibrium {J : EuclideanSpace ℝ ι → ℝ}
    {R : Matrix ι ι ℝ} {M : ℕ} {η : EuclideanSpace ℝ ι} {υ : Fin M → EuclideanSpace ℝ ι}
    (hconv : ConvexOn ℝ Set.univ J) (hJ : Differentiable ℝ J) (hR : R.PosDef) :
    (∀ υ', auxCost J R M η υ ≤ auxCost J R M η υ') ↔
      ∀ i : Fin M, WithLp.toLp 2 (R *ᵥ (υ i).ofLp) +
        auxCostate J M (auxTrajectory η (extendAuxControl υ)) (i.val + 1) = 0 :=
  ⟨fun hmin i ↦ repaired_equilibrium_of_isLocalMin_auxCost (Eventually.of_forall hmin) hJ hR i,
    fun heq υ' ↦ if h : υ' = υ then h ▸ le_rfl
      else (auxCost_strict_min_of_repaired_equilibrium hconv hJ hR heq h).le⟩

/-- If $0 < M$, $\upsilon_{M-1} = 0$, and the repaired stationarity condition holds at $M - 1$, then
$\nabla J(z_M) = 0$. -/
theorem gradient_eq_zero_of_auxTrajectory_stabilizes {J : EuclideanSpace ℝ ι → ℝ}
    {R : Matrix ι ι ℝ} {M : ℕ} (hM : 0 < M) {η : EuclideanSpace ℝ ι}
    {υ : Fin M → EuclideanSpace ℝ ι} (hυ : υ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = 0)
    (heq : WithLp.toLp 2 (R *ᵥ (υ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).ofLp) +
      auxCostate J M (auxTrajectory η (extendAuxControl υ))
        ((⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).val + 1) = 0) :
    ∇ J (auxTrajectory η (extendAuxControl υ) M) = 0 := by
  have hidx : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).val + 1 = M := by simp; omega
  rw [hυ, hidx, auxCostate_terminal, show WithLp.toLp 2 (R *ᵥ (0 : EuclideanSpace ℝ ι).ofLp) = 0
    by ext; simp, zero_add] at heq; exact heq

/-- Under stabilization $\upsilon_{M-1} = 0$ and repaired stationarity at $M - 1$, if $J$ is convex
and differentiable, then the terminal state $z_M$ globally minimizes $J$. -/
theorem isMin_of_auxTrajectory_stabilizes {J : EuclideanSpace ℝ ι → ℝ}
    {R : Matrix ι ι ℝ} {M : ℕ} (hM : 0 < M) {η : EuclideanSpace ℝ ι}
    {υ : Fin M → EuclideanSpace ℝ ι} (hconv : ConvexOn ℝ Set.univ J) (hJ : Differentiable ℝ J)
    (hυ : υ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = 0)
    (heq : WithLp.toLp 2 (R *ᵥ (υ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).ofLp) +
      auxCostate J M (auxTrajectory η (extendAuxControl υ))
        ((⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).val + 1) = 0)
    (z : EuclideanSpace ℝ ι) : J (auxTrajectory η (extendAuxControl υ) M) ≤ J z := by
  have hlow := convex_first_order_lower_bound hconv hJ (auxTrajectory η (extendAuxControl υ) M) z
  rwa [gradient_eq_zero_of_auxTrajectory_stabilizes hM hυ heq, inner_zero_left, add_zero] at hlow

/-! ### Quadratic-Form Bounds and Young's Inequality -/

private lemma continuous_quadForm (A : Matrix ι ι ℝ) :
    Continuous (fun u : EuclideanSpace ℝ ι ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) := by
  have heq : (fun u : EuclideanSpace ℝ ι ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) =
      fun u ↦ ⟪mulVecCLM A u, u⟫_ℝ := funext fun u ↦ by
    rw [show mulVecCLM A u = WithLp.toLp 2 (A *ᵥ u.ofLp) from rfl, inner_toLp_left, dotProduct_comm]
  rw [heq]; exact (mulVecCLM A).continuous.inner continuous_id

private lemma quadForm_smul (A : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    (c • v).ofLp ⬝ᵥ (A *ᵥ (c • v).ofLp) = c ^ 2 * (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) := by
  change (c • v.ofLp) ⬝ᵥ (A *ᵥ (c • v.ofLp)) = _
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma two_homog_le_of_sphere {f g : EuclideanSpace ℝ ι → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfh : ∀ (c : ℝ) (v : EuclideanSpace ℝ ι), f (c • v) = c ^ 2 * f v)
    (hgh : ∀ (c : ℝ) (v : EuclideanSpace ℝ ι), g (c • v) = c ^ 2 * g v)
    (hS : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1, f u ≤ g u) (v : EuclideanSpace ℝ ι) :
    f v ≤ g v := by
  by_cases hv : v = 0
  · rw [hv, hf0, hg0]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu := hS (‖v‖⁻¹ • v) (by simp [norm_smul, inv_mul_cancel₀ hvn.ne'])
    rw [hfh, hgh] at hu
    have hm := mul_le_mul_of_nonneg_right hu (sq_pos_of_pos hvn).le
    rwa [show (‖v‖⁻¹) ^ 2 * f v * ‖v‖ ^ 2 = f v by field_simp [hvn.ne'],
      show (‖v‖⁻¹) ^ 2 * g v * ‖v‖ ^ 2 = g v by field_simp [hvn.ne']] at hm

private lemma exists_sphere_quadForm_bounds [Nonempty ι] {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ v : EuclideanSpace ℝ ι,
      m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) ≤ M * ‖v‖ ^ 2 := by
  classical
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [S]⟩
  let φ : EuclideanSpace ℝ ι → ℝ := fun u ↦ u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)
  obtain ⟨uMin, huMinS, huMin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
    hS_ne (continuous_quadForm R).continuousOn
  obtain ⟨uMax, huMaxS, huMax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn
    hS_ne (continuous_quadForm R).continuousOn
  have huMin_ne : uMin.ofLp ≠ 0 := fun h0 ↦ by
    have hun : ‖uMin‖ = 1 := by simpa [S] using huMinS
    rw [show uMin = 0 by ext k; exact congrFun h0 k, norm_zero] at hun; norm_num at hun
  have hns : ∀ a c : ℝ, ∀ v : EuclideanSpace ℝ ι, a * ‖c • v‖ ^ 2 = c ^ 2 * (a * ‖v‖ ^ 2) :=
    fun a c v ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  refine ⟨φ uMin, φ uMax, hR.dotProduct_mulVec_pos huMin_ne, huMin huMaxS, fun v ↦ ⟨?_, ?_⟩⟩
  · exact two_homog_le_of_sphere (f := fun v ↦ φ uMin * ‖v‖ ^ 2) (g := φ) (by simp) (by simp [φ])
      (hns _) (quadForm_smul R)
      (fun u hu ↦ by simpa [show ‖u‖ = 1 by simpa [S] using hu] using (huMin hu : φ uMin ≤ φ u)) v
  · exact two_homog_le_of_sphere (f := φ) (g := fun v ↦ φ uMax * ‖v‖ ^ 2) (by simp [φ]) (by simp)
      (quadForm_smul R) (hns _)
      (fun u hu ↦ by simpa [show ‖u‖ = 1 by simpa [S] using hu] using (huMax hu : φ u ≤ φ uMax)) v

private lemma quadForm_add_le {R : Matrix ι ι ℝ} (hR : R.PosDef) {t : ℝ} (ht : 0 < t)
    (u v : EuclideanSpace ℝ ι) : (u + v).ofLp ⬝ᵥ (R *ᵥ (u + v).ofLp) ≤
      (1 + t) * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)) + (1 + t⁻¹) * (v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) := by
  have hcross : v.ofLp ⬝ᵥ (R *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (R *ᵥ v.ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hR.isHermitian).eq,
      dotProduct_comm]
  have hnn : 0 ≤ (t • u.ofLp - v.ofLp) ⬝ᵥ (R *ᵥ (t • u.ofLp - v.ofLp)) := by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (t • u.ofLp - v.ofLp)
  rw [sub_dotProduct, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, hcross] at hnn
  simp only [smul_eq_mul] at hnn
  have hexp : (u + v).ofLp ⬝ᵥ (R *ᵥ (u + v).ofLp) =
      u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) + 2 * (u.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) + v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) := by
    change (u.ofLp + v.ofLp) ⬝ᵥ (R *ᵥ (u.ofLp + v.ofLp)) = _
    rw [add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, hcross]; ring
  rw [hexp]; refine le_of_mul_le_mul_left ?_ ht
  have hid : t * ((1 + t) * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)) + (1 + t⁻¹) * (v.ofLp ⬝ᵥ (R *ᵥ v.ofLp))) -
      t * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) + 2 * (u.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) + v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) =
      (t * (t * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp))) - t * (u.ofLp ⬝ᵥ (R *ᵥ v.ofLp))) -
        (t * (u.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) - v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) := by field_simp [ht.ne']; ring
  linarith

private lemma quadForm_sub_le {R : Matrix ι ι ℝ} (hR : R.PosDef) {t : ℝ} (ht : 0 < t)
    (u v : EuclideanSpace ℝ ι) : (u - v).ofLp ⬝ᵥ (R *ᵥ (u - v).ofLp) ≤
      (1 + t) * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)) + (1 + t⁻¹) * (v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) := by
  have hneg : (-v).ofLp ⬝ᵥ (R *ᵥ (-v).ofLp) = v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) := by
    change (-v.ofLp) ⬝ᵥ (R *ᵥ (-v.ofLp)) = _
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [sub_eq_add_neg, ← hneg]; exact quadForm_add_le hR ht u (-v)

private lemma mul_norm_sq_le_of_norm_le {C a : ℝ} (hC : 0 < C) (ha : 0 ≤ a)
    {u v : EuclideanSpace ℝ ι} (h : ‖u‖ ≤ Real.sqrt (a / C) * ‖v‖) :
    C * ‖u‖ ^ 2 ≤ a * ‖v‖ ^ 2 :=
  (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg u) h 2).trans_eq (mul_pow _ _ 2))
    hC.le).trans_eq (by rw [Real.sq_sqrt (div_nonneg ha hC.le), ← mul_assoc,
      mul_div_cancel₀ _ hC.ne'])

end AuxObjectiveAndCostate

/-! ### Counterexample to Printed Costate Index on a Genuine `reducedCost` Instance -/

section PrintedEquilibriumCounterexample

/-- Quadratic control stage cost $\Phi(x, u) = \frac{1}{2} \|u\|^2$ on $\mathbb{R}^1$. -/
noncomputable def counterexampleStageCost (_x u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2
/-- Definitional unfolding of `counterexampleStageCost`. -/
theorem counterexampleStageCost_def (x u : EuclideanSpace ℝ (Fin 1)) :
    counterexampleStageCost x u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl

/-- Linear transition map $F(x, u) = x + u$ on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
def counterexampleDynamics (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := x + u
/-- Definitional unfolding of `counterexampleDynamics`. -/
theorem counterexampleDynamics_def (x u : EuclideanSpace ℝ (Fin 1)) :
    counterexampleDynamics x u = x + u := rfl

/-- Genuine reduced OCP objective $J = \mathrm{reducedCost}\,\Phi\,F\,1\,0$ for horizon $N = 1$. -/
noncomputable def counterexampleReducedObj : EuclideanSpace ℝ (Fin 2 × Fin 1) → ℝ :=
  reducedCost counterexampleStageCost counterexampleDynamics 1 0
/-- Definitional unfolding of `counterexampleReducedObj`. -/
theorem counterexampleReducedObj_def :
    counterexampleReducedObj = reducedCost counterexampleStageCost counterexampleDynamics 1 0 := rfl

/-- Identity control-energy weight matrix $R = I$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,1$. -/
def counterexampleWeight : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
/-- Definitional unfolding of `counterexampleWeight`. -/
theorem counterexampleWeight_def :
    counterexampleWeight = (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := rfl

/-- Nonzero initial stacked control state $\eta = (1, 1)^\top \in \mathbb{R}^{2 \times 1}$. -/
def counterexampleInit : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
/-- Definitional unfolding of `counterexampleInit`. -/
theorem counterexampleInit_def : counterexampleInit = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := rfl

/-- Optimal one-step auxiliary control $\upsilon^*(0) = -\frac{1}{2} \eta$ for $M = 1$. -/
noncomputable def counterexampleOptControl : Fin 1 → EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  fun _ ↦ (-(1 / 2 : ℝ)) • counterexampleInit
/-- Definitional unfolding of `counterexampleOptControl`. -/
theorem counterexampleOptControl_def :
    counterexampleOptControl = fun _ ↦ (-(1 / 2 : ℝ)) • counterexampleInit := rfl

private lemma counterexampleReducedObj_eq_half_norm_sq (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    counterexampleReducedObj z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  rw [counterexampleReducedObj_def, reducedCost_def]
  simp only [counterexampleStageCost_def, ← Finset.mul_sum]; congr 1
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_inner_controlAt]
  exact Finset.sum_congr rfl fun k _ ↦ (real_inner_self_eq_norm_sq (controlAt z k)).symm

private lemma hasGradientAt_counterexampleReducedObj (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    HasGradientAt counterexampleReducedObj z z :=
  hasGradientAt_of_eq (hasGradientAt_half_quadForm
    (Matrix.isSymm_one : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ).IsSymm) z)
    (fun w ↦ by rw [counterexampleReducedObj_eq_half_norm_sq, one_mulVec, ← inner_toLp_left,
      WithLp.toLp_ofLp, real_inner_self_eq_norm_sq]) (by simp)

/-- On the smooth convex `reducedCost` instance $(N, n, m, M) = (1, 1, 1, 1)$ with $x_0 = 0$,
$R = I$, and $\eta = (1, 1)$, $\upsilon^*(0) = -\frac{1}{2}\eta$ strictly minimizes `auxCost` and
satisfies $R\upsilon_0^* + \gamma_1 = 0$, whereas $R\upsilon_0^* + \gamma_0 \neq 0$. -/
theorem equilibrium_printed_counterexample :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry counterexampleStageCost) ∧
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry counterexampleDynamics) ∧
    ConvexOn ℝ Set.univ counterexampleReducedObj ∧
    counterexampleWeight.PosDef ∧
    (∀ υ ≠ counterexampleOptControl,
      auxCost counterexampleReducedObj counterexampleWeight 1 counterexampleInit
        counterexampleOptControl <
      auxCost counterexampleReducedObj counterexampleWeight 1 counterexampleInit υ) ∧
    WithLp.toLp 2 (counterexampleWeight *ᵥ (counterexampleOptControl 0).ofLp) +
      auxCostate counterexampleReducedObj 1
        (auxTrajectory counterexampleInit (extendAuxControl counterexampleOptControl)) 1 = 0 ∧
    WithLp.toLp 2 (counterexampleWeight *ᵥ (counterexampleOptControl 0).ofLp) +
      auxCostate counterexampleReducedObj 1
        (auxTrajectory counterexampleInit (extendAuxControl counterexampleOptControl)) 0 ≠ 0 := by
  have hJdiff : Differentiable ℝ counterexampleReducedObj :=
    fun z ↦ (hasGradientAt_counterexampleReducedObj z).differentiableAt
  have hJgrad : ∀ z, ∇ counterexampleReducedObj z = z :=
    fun z ↦ (hasGradientAt_counterexampleReducedObj z).gradient
  have hJconv : ConvexOn ℝ Set.univ counterexampleReducedObj :=
    convexOn_univ_of_forall_sub_nonneg (g := id) fun x y ↦ by
      rw [counterexampleReducedObj_eq_half_norm_sq, counterexampleReducedObj_eq_half_norm_sq]
      dsimp only [id]; rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [norm_sub_sq_real x y, sq_nonneg ‖x - y‖]
  have hRpd : counterexampleWeight.PosDef := counterexampleWeight_def ▸ Matrix.PosDef.one
  let zStar := auxTrajectory counterexampleInit (extendAuxControl counterexampleOptControl)
  have hz1 : zStar 1 = (1 / 2 : ℝ) • counterexampleInit := by
    change auxTrajectory counterexampleInit (extendAuxControl counterexampleOptControl) (0 + 1) = _
    rw [auxTrajectory_succ, auxTrajectory_zero, extendAuxControl_of_lt _ zero_lt_one,
      counterexampleOptControl_def]; ext; simp [counterexampleInit_def]; ring
  have hγ1 : auxCostate counterexampleReducedObj 1 zStar 1 = (1 / 2 : ℝ) • counterexampleInit := by
    rw [auxCostate_terminal, hJgrad, hz1]
  have hγ0 : auxCostate counterexampleReducedObj 1 zStar 0 = (3 / 2 : ℝ) • counterexampleInit := by
    rw [auxCostate_of_lt _ _ _ zero_lt_one, hγ1, hJgrad, show zStar 0 = counterexampleInit from rfl]
    ext; simp [counterexampleInit_def]; ring
  have hrep0 : WithLp.toLp 2 (counterexampleWeight *ᵥ (counterexampleOptControl 0).ofLp) +
      auxCostate counterexampleReducedObj 1 zStar 1 = 0 := by
    rw [counterexampleWeight_def, one_mulVec, WithLp.toLp_ofLp, hγ1, counterexampleOptControl_def]
    ext; simp [counterexampleInit_def]
  have hrefute : WithLp.toLp 2 (counterexampleWeight *ᵥ (counterexampleOptControl 0).ofLp) +
      auxCostate counterexampleReducedObj 1 zStar 0 ≠ 0 := by
    rw [counterexampleWeight_def, one_mulVec, WithLp.toLp_ofLp, hγ0, counterexampleOptControl_def]
    intro h0; have hp := congrFun (congrArg WithLp.ofLp h0) ((0 : Fin 2), (0 : Fin 1))
    simp [counterexampleInit_def] at hp; norm_num at hp
  exact ⟨contDiff_const.mul (contDiff_snd.norm_sq ℝ), contDiff_fst.add contDiff_snd, hJconv, hRpd,
    fun _ hne ↦ auxCost_strict_min_of_repaired_equilibrium hJconv hJdiff hRpd
      (fun i ↦ by fin_cases i; exact hrep0) hne, hrep0, hrefute⟩

end PrintedEquilibriumCounterexample

/-! ### 3. Iterative Splitting Algorithm and Superlinear Convergence -/

section WellPosedness

/-- If $R \succ 0$ and $H \succeq 0$, then $R + H$ is positive definite. -/
theorem posDef_add_of_posDef_posSemidef {ι : Type*} {R H : Matrix ι ι ℝ}
    (hR : R.PosDef) (hH : H.PosSemidef) : (R + H).PosDef := hR.add_posSemidef hH
/-- If $R \succ 0$ and $H \succeq 0$ on a finite index type, then $R + H$ is invertible. -/
theorem isUnit_add_of_posDef_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R H : Matrix ι ι ℝ} (hR : R.PosDef) (hH : H.PosSemidef) : IsUnit (R + H) :=
  (posDef_add_of_posDef_posSemidef hR hH).isUnit

end WellPosedness

section IterativeAlgorithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inner splitting direction recurrence $g_0 = (R + H)^{-1} g$ and
$g_{j+1} = (R + H)^{-1} (g + R g_j)$. -/
noncomputable def innerStep (R H : Matrix ι ι ℝ)
    (grad : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => WithLp.toLp 2 ((R + H)⁻¹ *ᵥ grad.ofLp)
  | j + 1 => WithLp.toLp 2 ((R + H)⁻¹ *ᵥ (grad.ofLp + R *ᵥ (innerStep R H grad j).ofLp))
/-- Definitional recursion characterization of `innerStep`. -/
theorem innerStep_def (R H : Matrix ι ι ℝ) (grad : EuclideanSpace ℝ ι) (j : ℕ) :
    innerStep R H grad j = match j with
      | 0 => WithLp.toLp 2 ((R + H)⁻¹ *ᵥ grad.ofLp)
      | k + 1 => WithLp.toLp 2 ((R + H)⁻¹ *ᵥ (grad.ofLp + R *ᵥ (innerStep R H grad k).ofLp)) := by
  cases j <;> rfl
/-- Initial inner direction $g_0 = (R + H)^{-1} g$. -/
@[simp, grind =] lemma innerStep_zero (R H : Matrix ι ι ℝ) (grad : EuclideanSpace ℝ ι) :
    innerStep R H grad 0 = WithLp.toLp 2 ((R + H)⁻¹ *ᵥ grad.ofLp) := rfl
/-- Inner recurrence step $g_{j+1} = (R + H)^{-1} (g + R g_j)$. -/
@[simp, grind =] lemma innerStep_succ (R H : Matrix ι ι ℝ) (grad : EuclideanSpace ℝ ι) (j : ℕ) :
    innerStep R H grad (j + 1) =
      WithLp.toLp 2 ((R + H)⁻¹ *ᵥ (grad.ofLp + R *ᵥ (innerStep R H grad j).ofLp)) := rfl

/-- One outer iteration step $z \mapsto z - g_i(z)$ using `Optimization.hessianMatrix J z` and
`∇ J z`. -/
noncomputable def iterStep (R : Matrix ι ι ℝ) (J : EuclideanSpace ℝ ι → ℝ)
    (i : ℕ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  z - innerStep R (Optimization.hessianMatrix J z) (∇ J z) i
/-- Definitional unfolding of `iterStep`. -/
theorem iterStep_def (R : Matrix ι ι ℝ) (J : EuclideanSpace ℝ ι → ℝ)
    (i : ℕ) (z : EuclideanSpace ℝ ι) :
    iterStep R J i z = z - innerStep R (Optimization.hessianMatrix J z) (∇ J z) i := rfl
/-- Evaluation formula for `iterStep`. -/
@[simp, grind =] lemma iterStep_apply (R : Matrix ι ι ℝ) (J : EuclideanSpace ℝ ι → ℝ)
    (i : ℕ) (z : EuclideanSpace ℝ ι) :
    iterStep R J i z = z - innerStep R (Optimization.hessianMatrix J z) (∇ J z) i := rfl

/-- Outer iterate sequence $z_0$, $z_{i+1} = z_i - g_i(z_i)$. -/
noncomputable def iterSeq (R : Matrix ι ι ℝ) (J : EuclideanSpace ℝ ι → ℝ)
    (z₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => z₀
  | i + 1 => iterStep R J i (iterSeq R J z₀ i)
/-- Definitional recursion characterization of `iterSeq`. -/
theorem iterSeq_def (R : Matrix ι ι ℝ) (J : EuclideanSpace ℝ ι → ℝ)
    (z₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    iterSeq R J z₀ i = match i with
      | 0 => z₀
      | k + 1 => iterStep R J k (iterSeq R J z₀ k) := by cases i <;> rfl
/-- Initial outer iterate $z_0$. -/
@[simp, grind =] lemma iterSeq_zero (R : Matrix ι ι ℝ) (J : EuclideanSpace ℝ ι → ℝ)
    (z₀ : EuclideanSpace ℝ ι) : iterSeq R J z₀ 0 = z₀ := rfl
/-- Outer iteration step `iterSeq R J z₀ (i + 1) = iterStep R J i (iterSeq R J z₀ i)`. -/
@[simp, grind =] lemma iterSeq_succ (R : Matrix ι ι ℝ) (J : EuclideanSpace ℝ ι → ℝ)
    (z₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    iterSeq R J z₀ (i + 1) = iterStep R J i (iterSeq R J z₀ i) := rfl

/-- For $Q(z) = c_0 + \langle g, z - z_0\rangle + \frac{1}{2}(z - z_0)^\top H (z - z_0)$ with
$R \succ 0$ and $H \succeq 0$, $\upsilon^*(0) = -\mathrm{innerStep}\,R\,H\,g\,0$ strictly minimizes
`auxCost Q R 1 z₀`. -/
theorem auxCost_quadratic_one_strict_min {R H : Matrix ι ι ℝ}
    (hR : R.PosDef) (hH : H.PosSemidef) (c₀ : ℝ) (g z₀ : EuclideanSpace ℝ ι)
    {υ : Fin 1 → EuclideanSpace ℝ ι} (hne : υ ≠ fun _ ↦ -innerStep R H g 0) :
    let Q : EuclideanSpace ℝ ι → ℝ := fun z ↦
      c₀ + ⟪g, z - z₀⟫_ℝ + (1 / 2 : ℝ) * ((z - z₀).ofLp ⬝ᵥ (H *ᵥ (z - z₀).ofLp))
    auxCost Q R 1 z₀ (fun _ ↦ -innerStep R H g 0) < auxCost Q R 1 z₀ υ := by
  intro Q
  have hHsymm : H.IsSymm := isHermitian_iff_isSymm.mp hH.isHermitian
  have hQdiff : Differentiable ℝ Q :=
    fun z ↦ (hasGradientAt_taylorQuad c₀ g z₀ hHsymm z).differentiableAt
  have hQgrad : ∀ z, ∇ Q z = g + WithLp.toLp 2 (H *ᵥ (z - z₀).ofLp) :=
    fun z ↦ (hasGradientAt_taylorQuad c₀ g z₀ hHsymm z).gradient
  have hQconv : ConvexOn ℝ Set.univ Q := convexOn_univ_of_forall_sub_nonneg (g := ∇ Q) fun x y ↦ by
    rw [hQgrad x]
    have hsub : (y - z₀) - (x - z₀) = y - x := by abel
    have hq := quadForm_sub_linear hHsymm (x - z₀) (y - z₀); rw [hsub] at hq
    have hlin : ⟪g, y - z₀⟫_ℝ - ⟪g, x - z₀⟫_ℝ = ⟪g, y - x⟫_ℝ := by rw [← inner_sub_right, hsub]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (H *ᵥ (y - x).ofLp)) := mul_nonneg (by positivity)
      (by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (y - x).ofLp)
    dsimp only [Q]
    linarith [inner_add_left (𝕜 := ℝ) g (WithLp.toLp 2 (H *ᵥ (x - z₀).ofLp)) (y - x)]
  let υStar : Fin 1 → EuclideanSpace ℝ ι := fun _ ↦ -innerStep R H g 0
  have hdetRH := (R + H).isUnit_iff_isUnit_det.mp (isUnit_add_of_posDef_posSemidef hR hH)
  refine auxCost_strict_min_of_repaired_equilibrium hQconv hQdiff hR (fun i ↦ ?_) hne
  fin_cases i
  change WithLp.toLp 2 (R *ᵥ (υStar 0).ofLp) +
    auxCostate Q 1 (auxTrajectory z₀ (extendAuxControl υStar)) 1 = 0
  rw [auxCostate_terminal, hQgrad, show auxTrajectory z₀ (extendAuxControl υStar) 1 - z₀ = υStar 0
    by change auxTrajectory z₀ (extendAuxControl υStar) (0 + 1) - z₀ = _
       rw [auxTrajectory_succ, auxTrajectory_zero, extendAuxControl_of_lt _ zero_lt_one,
         add_sub_cancel_left]]
  have hsolve : (R + H) *ᵥ (υStar 0).ofLp = -g.ofLp := by
    change (R + H) *ᵥ (-((R + H)⁻¹ *ᵥ g.ofLp)) = -g.ofLp
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv (R + H) hdetRH, one_mulVec]
  ext k; have hk : (R *ᵥ (υStar 0).ofLp) k + (H *ᵥ (υStar 0).ofLp) k = -g.ofLp k := by
    simpa [add_mulVec] using congrFun hsolve k
  change (R *ᵥ (υStar 0).ofLp) k + (g.ofLp k + (H *ᵥ (υStar 0).ofLp) k) = 0; linarith

/-- Under $R \succ 0$ and $H \succeq 0$, $\upsilon$ minimizes `auxCost Q R 1 z₀` for the quadratic
model $Q$ if and only if $\upsilon = \text{fun } \_ \mapsto -\mathrm{innerStep}\,R\,H\,g\,0$. -/
theorem auxCost_quadratic_one_isMin_iff {R H : Matrix ι ι ℝ}
    (hR : R.PosDef) (hH : H.PosSemidef) (c₀ : ℝ) (g z₀ : EuclideanSpace ℝ ι)
    (υ : Fin 1 → EuclideanSpace ℝ ι) :
    let Q : EuclideanSpace ℝ ι → ℝ := fun z ↦
      c₀ + ⟪g, z - z₀⟫_ℝ + (1 / 2 : ℝ) * ((z - z₀).ofLp ⬝ᵥ (H *ᵥ (z - z₀).ofLp))
    (∀ υ', auxCost Q R 1 z₀ υ ≤ auxCost Q R 1 z₀ υ') ↔ υ = fun _ ↦ -innerStep R H g 0 := by
  intro Q; refine ⟨fun hmin ↦ ?_, fun hυ υ' ↦ ?_⟩
  · by_contra hne; linarith [auxCost_quadratic_one_strict_min hR hH c₀ g z₀ hne,
      hmin (fun _ ↦ -innerStep R H g 0)]
  · subst hυ; exact if h : υ' = fun _ ↦ -innerStep R H g 0 then h ▸ le_rfl
      else (auxCost_quadratic_one_strict_min hR hH c₀ g z₀ h).le

/-- When $R + H$ and $H$ are invertible,
$(\mathrm{innerStep}\,R\,H\,g\,j).\mathrm{ofLp} = ((I - ((R + H)^{-1} R)^{j+1}) H^{-1}) g$. -/
theorem innerStep_ofLp_eq_sub_pow {R H : Matrix ι ι ℝ}
    (hRH : IsUnit (R + H)) (hH : IsUnit H) (grad : EuclideanSpace ℝ ι) (j : ℕ) :
    (innerStep R H grad j).ofLp = ((1 - ((R + H)⁻¹ * R) ^ (j + 1)) * H⁻¹) *ᵥ grad.ofLp := by
  set G : Matrix ι ι ℝ := (R + H)⁻¹ * R
  have hsplit : 1 - G = (R + H)⁻¹ * H := by
    rw [← nonsing_inv_mul (R + H) ((R + H).isUnit_iff_isUnit_det.mp hRH), ← Matrix.mul_sub,
      add_sub_cancel_left]
  have hbase : (R + H)⁻¹ *ᵥ grad.ofLp = ((1 - G) * H⁻¹) *ᵥ grad.ofLp := by
    rw [hsplit, Matrix.mul_assoc, mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH), Matrix.mul_one]
  induction j with
  | zero => simpa [pow_one, G] using hbase
  | succ j ih =>
    rw [innerStep_succ]
    change (R + H)⁻¹ *ᵥ (grad.ofLp + R *ᵥ (innerStep R H grad j).ofLp) = _
    rw [mulVec_add, mulVec_mulVec, ih, hbase, show ((R + H)⁻¹ * R) *ᵥ
      (((1 - G ^ (j + 1)) * H⁻¹) *ᵥ grad.ofLp) = (G * ((1 - G ^ (j + 1)) * H⁻¹)) *ᵥ grad.ofLp
      from mulVec_mulVec _ _ _, ← add_mulVec]
    congr 1; rw [← Matrix.mul_assoc, ← Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one,
      ← pow_succ' G (j + 1)]; congr 1; abel

/-! ### $R$-Quadratic Contraction and Norm Bounds -/

/-- When $R \succ 0$ and $H \succ 0$, setting $y = ((R + H)^{-1} R) x$ gives the exact $R$-quadratic
dissipation identity $x^\top R x - y^\top R y = (x - y)^\top R (x - y) + 2 y^\top H y$. -/
theorem dotProduct_mulVec_sub_inv_add_mul {R H : Matrix ι ι ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (x : ι → ℝ) :
    let y := ((R + H)⁻¹ * R) *ᵥ x
    x ⬝ᵥ (R *ᵥ x) - y ⬝ᵥ (R *ᵥ y) = (x - y) ⬝ᵥ (R *ᵥ (x - y)) + 2 * (y ⬝ᵥ (H *ᵥ y)) := by
  intro y
  have hRHy : (R + H) *ᵥ y = R *ᵥ x := by
    dsimp only [y]; rw [mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv (R + H) ((R + H).isUnit_iff_isUnit_det.mp (hR.add hH).isUnit), Matrix.one_mul]
  have hHy : H *ᵥ y = R *ᵥ x - R *ᵥ y := eq_sub_of_add_eq' (by rwa [add_mulVec] at hRHy)
  have hcross : x ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ (R *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hR.isHermitian).eq,
      dotProduct_comm]
  rw [hHy, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross]; ring

/-- When $R \succ 0$ and $H \succ 0$, there exists $\theta \in (0, 1)$ such that
$(((R + H)^{-1} R)^k v)^\top R (((R + H)^{-1} R)^k v) \le \theta^k (v^\top R v)$ for all $k, v$. -/
theorem exists_contraction_inv_add_mul {R H : Matrix ι ι ℝ} (hR : R.PosDef) (hH : H.PosDef) :
    ∃ θ, 0 < θ ∧ θ < 1 ∧ ∀ (k : ℕ) (v : ι → ℝ),
      ((((R + H)⁻¹ * R) ^ k) *ᵥ v) ⬝ᵥ (R *ᵥ ((((R + H)⁻¹ * R) ^ k) *ᵥ v)) ≤
        θ ^ k * (v ⬝ᵥ (R *ᵥ v)) := by
  by_cases hempty : IsEmpty ι
  · refine ⟨1 / 2, by norm_num, by norm_num, fun _ v ↦ ?_⟩; rw [Subsingleton.elim v 0]; simp
  · rw [not_isEmpty_iff] at hempty; obtain ⟨i₀⟩ := hempty
    set G : Matrix ι ι ℝ := (R + H)⁻¹ * R
    let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [S]⟩
    let φR : EuclideanSpace ℝ ι → ℝ := fun u ↦ u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)
    let φG : EuclideanSpace ℝ ι → ℝ := fun u ↦ (G *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ (G *ᵥ u.ofLp))
    have hφR_pos : ∀ u ∈ S, 0 < φR u := fun u hu ↦ by
      refine hR.dotProduct_mulVec_pos fun h0 ↦ ?_
      have hun : ‖u‖ = 1 := by simpa [S] using hu
      rw [show u = 0 by ext k; exact congrFun h0 k, norm_zero] at hun; norm_num at hun
    have hlt_S : ∀ u ∈ S, φG u / φR u < 1 := fun u hu ↦ by
      rw [div_lt_one (hφR_pos u hu)]
      have hident : u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) - (G *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ (G *ᵥ u.ofLp)) =
          (u.ofLp - G *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ (u.ofLp - G *ᵥ u.ofLp)) +
            2 * ((G *ᵥ u.ofLp) ⬝ᵥ (H *ᵥ (G *ᵥ u.ofLp))) :=
        dotProduct_mulVec_sub_inv_add_mul hR hH u.ofLp
      have hd1 : 0 ≤ (u.ofLp - G *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ (u.ofLp - G *ᵥ u.ofLp)) := by
        simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
      dsimp only [φR, φG]; by_cases hy0 : G *ᵥ u.ofLp = 0
      · simp only [hy0, sub_zero, zero_dotProduct, mul_zero, add_zero] at hident ⊢
        linarith [show 0 < u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) from hφR_pos u hu]
      · linarith [show 0 < (G *ᵥ u.ofLp) ⬝ᵥ (H *ᵥ (G *ᵥ u.ofLp)) from by
          simpa only [star_trivial] using hH.dotProduct_mulVec_pos hy0]
    obtain ⟨uMax, huMaxS, huMax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn
      hS_ne (((continuous_quadForm R).comp (mulVecCLM G).continuous).continuousOn.div
        (continuous_quadForm R).continuousOn fun u hu ↦ (hφR_pos u hu).ne')
    set θ : ℝ := max (φG uMax / φR uMax) (1 / 2)
    have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hone : ∀ v : ι → ℝ, (G *ᵥ v) ⬝ᵥ (R *ᵥ (G *ᵥ v)) ≤ θ * (v ⬝ᵥ (R *ᵥ v)) := fun v ↦
      two_homog_le_of_sphere (f := φG) (g := fun u ↦ θ * φR u) (by simp [φG]) (by simp [φR])
        (fun c u ↦ by change (G *ᵥ (c • u.ofLp)) ⬝ᵥ (R *ᵥ (G *ᵥ (c • u.ofLp))) = _
                      rw [mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                        smul_eq_mul]; ring)
        (fun c u ↦ by dsimp only [φR]; rw [quadForm_smul R c u]; ring)
        (fun u hu ↦ (div_le_iff₀ (hφR_pos u hu)).mp ((huMax hu).trans (le_max_left _ _)))
        (WithLp.toLp 2 v)
    refine ⟨θ, hθ0, max_lt (hlt_S uMax huMaxS) (by norm_num), fun k v ↦ ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' G k, ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (hone (G ^ k *ᵥ v)).trans (mul_le_mul_of_nonneg_left ih hθ0.le)

/-- When $R \succ 0$ and $H \succ 0$, there exist $C > 0$ and $r \in (0, 1)$ such that
$\|((R + H)^{-1} R)^k v\|_2 \le C r^k \|v\|_2$ for all $k$ and $v$. -/
theorem exists_norm_pow_inv_add_mul_le {R H : Matrix ι ι ℝ} (hR : R.PosDef) (hH : H.PosDef) :
    ∃ C > 0, ∃ r, 0 < r ∧ r < 1 ∧ ∀ (k : ℕ) (v : EuclideanSpace ℝ ι),
      ‖WithLp.toLp 2 ((((R + H)⁻¹ * R) ^ k) *ᵥ v.ofLp)‖ ≤ C * r ^ k * ‖v‖ := by
  by_cases hempty : IsEmpty ι
  · refine ⟨1, zero_lt_one, 1 / 2, by norm_num, by norm_num, fun k v ↦ ?_⟩
    rw [Subsingleton.elim v 0, Subsingleton.elim
      (WithLp.toLp 2 ((((R + H)⁻¹ * R) ^ k) *ᵥ (0 : EuclideanSpace ℝ ι).ofLp)) 0]; simp
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨m, M, hm_pos, hmM, hbounds⟩ := exists_sphere_quadForm_bounds hR
    obtain ⟨θ, hθ0, hθ1, hcontr⟩ := exists_contraction_inv_add_mul hR hH
    have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmM
    refine ⟨Real.sqrt (M / m), Real.sqrt_pos.mpr (div_pos hM_pos hm_pos), Real.sqrt θ,
      Real.sqrt_pos.mpr hθ0, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hθ0.le hθ1,
      fun k v ↦ ?_⟩
    let wk : EuclideanSpace ℝ ι := WithLp.toLp 2 ((((R + H)⁻¹ * R) ^ k) *ᵥ v.ofLp)
    have h23 := mul_le_mul_of_nonneg_left (hbounds v).2 (pow_nonneg hθ0.le k)
    have hchain : ‖wk‖ ^ 2 * m ≤ M * θ ^ k * ‖v‖ ^ 2 := by
      linarith [(hbounds wk).1, hcontr k v.ofLp]
    have hsq : ‖wk‖ ^ 2 ≤ (M / m) * θ ^ k * ‖v‖ ^ 2 :=
      ((le_div_iff₀ hm_pos).mpr hchain).trans_eq (by ring)
    have hrhs : (Real.sqrt (M / m) * Real.sqrt θ ^ k * ‖v‖) ^ 2 = (M / m) * θ ^ k * ‖v‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM_pos.le hm_pos.le), ← pow_mul,
        mul_comm k 2, pow_mul, Real.sq_sqrt hθ0.le]
    have hsqrt := Real.sqrt_le_sqrt (hrhs ▸ hsq)
    rwa [Real.sqrt_sq (norm_nonneg wk), Real.sqrt_sq (by positivity)] at hsqrt

/-! ### Global Superlinear Convergence on Positive-Definite Quadratics -/

private lemma hessianMatrix_quadratic {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (zStar : EuclideanSpace ℝ ι) (c₀ : ℝ) (z : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (fun w : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ((w - zStar).ofLp ⬝ᵥ (H *ᵥ (w - zStar).ofLp)) + c₀) z = H := by
  let J : EuclideanSpace ℝ ι → ℝ := fun w ↦
    (1 / 2 : ℝ) * ((w - zStar).ofLp ⬝ᵥ (H *ᵥ (w - zStar).ofLp)) + c₀
  have hgrad_at : ∀ y, HasGradientAt J (WithLp.toLp 2 (H *ᵥ (y - zStar).ofLp)) y := fun y ↦
    hasGradientAt_of_eq (hasGradientAt_taylorQuad c₀ 0 zStar hH y)
      (fun w ↦ by simp [J, add_comm]) (zero_add _)
  have hgrad_eq : ∇ J = fun y ↦ mulVecCLM H y - mulVecCLM H zStar := by
    funext y; rw [(hgrad_at y).gradient]; ext k; simp [mulVecCLM, mulVec_sub]
  let toDualCLM : EuclideanSpace ℝ ι →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearEquiv.toContinuousLinearMap
  have hfderiv_eq : fderiv ℝ J = toDualCLM ∘ ∇ J := by
    funext y; rw [(hgrad_at y).hasFDerivAt.fderiv]
    change _ = toDualCLM (∇ J y); rw [(hgrad_at y).gradient]; rfl
  have hgrad_fderiv : HasFDerivAt (∇ J) (mulVecCLM H) z := by
    rw [hgrad_eq]; simpa using (mulVecCLM H).hasFDerivAt.sub_const (mulVecCLM H zStar)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ J) z := by
    rw [hfderiv_eq]; exact (toDualCLM.hasFDerivAt.comp z hgrad_fderiv).differentiableAt
  ext j k; rw [Optimization.hessianMatrix_eq_fderiv_gradient hfderiv_diff j k, hgrad_fderiv.fderiv]
  change (H *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = H j k
  rw [show (H *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = H k j by simp [mulVec, dotProduct],
    hH.apply k j]

private lemma iterStep_quadratic_error {R H : Matrix ι ι ℝ} (hR : R.PosDef) (hH : H.PosDef)
    (zStar : EuclideanSpace ℝ ι) (c₀ : ℝ) (i : ℕ) (z : EuclideanSpace ℝ ι) :
    (iterStep R (fun w : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ((w - zStar).ofLp ⬝ᵥ (H *ᵥ (w - zStar).ofLp)) + c₀) i z - zStar).ofLp =
      (((R + H)⁻¹ * R) ^ (i + 1)) *ᵥ (z - zStar).ofLp := by
  let J : EuclideanSpace ℝ ι → ℝ := fun w ↦
    (1 / 2 : ℝ) * ((w - zStar).ofLp ⬝ᵥ (H *ᵥ (w - zStar).ofLp)) + c₀
  have hHsymm : H.IsSymm := isHermitian_iff_isSymm.mp hH.isHermitian
  have hgrad : ∇ J z = WithLp.toLp 2 (H *ᵥ (z - zStar).ofLp) :=
    (hasGradientAt_of_eq (hasGradientAt_taylorQuad c₀ 0 zStar hHsymm z)
      (fun w ↦ by simp [J, add_comm]) (zero_add _)).gradient
  rw [iterStep_apply, sub_right_comm, hessianMatrix_quadratic hHsymm zStar c₀ z, hgrad]
  change (z - zStar).ofLp - (innerStep R H (WithLp.toLp 2 (H *ᵥ (z - zStar).ofLp)) i).ofLp = _
  rw [innerStep_ofLp_eq_sub_pow (hR.add hH).isUnit hH.isUnit]
  change (z - zStar).ofLp -
    ((1 - ((R + H)⁻¹ * R) ^ (i + 1)) * H⁻¹) *ᵥ (H *ᵥ (z - zStar).ofLp) = _
  rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul H (H.isUnit_iff_isUnit_det.mp hH.isUnit),
    Matrix.mul_one, sub_mulVec, one_mulVec, sub_sub_cancel]

/-- On $J(z) = \frac{1}{2}(z - z^*)^\top H (z - z^*) + c_0$ with $R \succ 0$ and $H \succ 0$,
$z_M - z^* = ((R + H)^{-1} R)^{M(M+1)/2} (z_0 - z^*)$. -/
theorem iterSeq_quadratic_error {R H : Matrix ι ι ℝ} (hR : R.PosDef) (hH : H.PosDef)
    (zStar : EuclideanSpace ℝ ι) (c₀ : ℝ) (z₀ : EuclideanSpace ℝ ι) (M : ℕ) :
    (iterSeq R (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) + c₀) z₀ M - zStar).ofLp =
      ((((R + H)⁻¹ * R) ^ (M * (M + 1) / 2)) *ᵥ (z₀ - zStar).ofLp) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [iterSeq_succ, iterStep_quadratic_error hR hH zStar c₀ M, ih, mulVec_mulVec, ← pow_add,
      show (M + 1) + M * (M + 1) / 2 = (M + 1) * (M + 2) / 2 by
        rw [show (M + 1) * (M + 2) = M * (M + 1) + 2 * (M + 1) by ring,
          Nat.add_mul_div_left _ _ two_pos, add_comm]]

/-- On $J(z) = \frac{1}{2}(z - z^*)^\top H (z - z^*) + c_0$ with $R \succ 0$ and $H \succ 0$,
`iterSeq R J z₀` converges to $z^*$ from every initial point $z_0$. -/
theorem tendsto_iterSeq_quadratic {R H : Matrix ι ι ℝ} (hR : R.PosDef) (hH : H.PosDef)
    (zStar : EuclideanSpace ℝ ι) (c₀ : ℝ) (z₀ : EuclideanSpace ℝ ι) :
    Tendsto (iterSeq R (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) + c₀) z₀) atTop (𝓝 zStar) := by
  let J : EuclideanSpace ℝ ι → ℝ := fun z ↦
    (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) + c₀
  obtain ⟨C, hC_pos, r, hr_pos, hr_lt, hnorm⟩ := exists_norm_pow_inv_add_mul_le hR hH
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hup : ∀ M : ℕ, ‖iterSeq R J z₀ M - zStar‖ ≤ C * ‖z₀ - zStar‖ * r ^ M := fun M ↦ by
    have herr : iterSeq R J z₀ M - zStar =
        WithLp.toLp 2 ((((R + H)⁻¹ * R) ^ (M * (M + 1) / 2)) *ᵥ (z₀ - zStar).ofLp) := by
      ext k; exact congrFun (iterSeq_quadratic_error hR hH zStar c₀ z₀ M) k
    have hM_le : M ≤ M * (M + 1) / 2 := by
      rcases M with _ | m; · simp
      exact (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
    rw [herr]; exact (hnorm _ _).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr_pos.le hr_lt.le hM_le) hC_pos.le) (norm_nonneg _)).trans_eq
        (by ring))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hup (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul
      (C * ‖z₀ - zStar‖))

/-- On $J(z) = \frac{1}{2}(z - z^*)^\top H (z - z^*) + c_0$ with $R \succ 0$ and $H \succ 0$,
`iterSeq R J z₀` converges Q-superlinearly: $(z_{i+1} - z^*) = o(z_i - z^*)$ as $i \to \infty$. -/
theorem isLittleO_iterSeq_quadratic {R H : Matrix ι ι ℝ} (hR : R.PosDef) (hH : H.PosDef)
    (zStar : EuclideanSpace ℝ ι) (c₀ : ℝ) (z₀ : EuclideanSpace ℝ ι) :
    (fun i ↦ iterSeq R (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) + c₀) z₀ (i + 1) - zStar)
      =o[atTop]
    (fun i ↦ iterSeq R (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) + c₀) z₀ i - zStar) := by
  let J : EuclideanSpace ℝ ι → ℝ := fun z ↦
    (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (H *ᵥ (z - zStar).ofLp)) + c₀
  obtain ⟨C, _, r, hr_pos, hr_lt, hnorm⟩ := exists_norm_pow_inv_add_mul_le hR hH
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hlim : Tendsto (fun i : ℕ ↦ C * r ^ (i + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt)).const_mul C
  filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with i hi
  have hstep : iterSeq R J z₀ (i + 1) - zStar =
      WithLp.toLp 2 ((((R + H)⁻¹ * R) ^ (i + 1)) *ᵥ (iterSeq R J z₀ i - zStar).ofLp) := by
    ext k; exact congrFun (iterStep_quadratic_error hR hH zStar c₀ i (iterSeq R J z₀ i)) k
  rw [hstep]; exact (hnorm (i + 1) _).trans (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _))

/-! ### Local Q-Superlinear Convergence for General $C^2$ Objectives -/

private lemma continuousAt_matrix_inv_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    ContinuousAt Inv.inv A :=
  continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)))

private lemma eventually_isUnit_of_continuousAt {f : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {zStar : EuclideanSpace ℝ ι} (hf : ContinuousAt f zStar) (hunit : IsUnit (f zStar)) :
    ∀ᶠ z in 𝓝 zStar, IsUnit (f z) :=
  ((continuous_id.matrix_det.continuousAt.comp hf).eventually_ne
    (isUnit_iff_ne_zero.mp ((f zStar).isUnit_iff_isUnit_det.mp hunit))).mono fun z hz ↦
      (f z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hz)

private lemma hasFDerivAt_gradient_and_continuous_hessianMatrix
    {J : EuclideanSpace ℝ ι → ℝ} (hJ : ContDiff ℝ 2 J) (zStar : EuclideanSpace ℝ ι) :
    HasFDerivAt (∇ J) (mulVecCLM (Optimization.hessianMatrix J zStar)) zStar ∧
      Continuous (Optimization.hessianMatrix J) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ J) := hJ.fderiv_right (m := 1) (by norm_num)
  have hhess_cont : Continuous (Optimization.hessianMatrix J) := continuous_matrix fun j k ↦ by
    rw [show (fun z ↦ Optimization.hessianMatrix J z j k) = fun z ↦
        fderiv ℝ (fderiv ℝ J) z (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) from
      funext fun z ↦ Optimization.hessianMatrix_apply J z j k]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ ι))
        (EuclideanSpace.single j 1)).continuous.comp (hf1.continuous_fderiv one_ne_zero))
  let toDualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap
  have hf1_diff : DifferentiableAt ℝ (fderiv ℝ J) zStar := (hf1.differentiable one_ne_zero) zStar
  have hgrad0 : HasFDerivAt (∇ J) (toDualInv.comp (fderiv ℝ (fderiv ℝ J) zStar)) zStar :=
    toDualInv.hasFDerivAt.comp zStar hf1_diff.hasFDerivAt
  have hHsymm := Optimization.hessianMatrix_isSymm hJ.contDiffAt (x := zStar)
  have hfderiv_eq : fderiv ℝ (∇ J) zStar = mulVecCLM (Optimization.hessianMatrix J zStar) := by
    ext v k; have hv : v = ∑ j : ι, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    change (EuclideanSpace.proj k) (fderiv ℝ (∇ J) zStar v) =
      (Optimization.hessianMatrix J zStar *ᵥ v.ofLp) k
    conv_lhs => rw [hv, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (EuclideanSpace.proj k) (fderiv ℝ (∇ J) zStar (EuclideanSpace.single j 1)) =
      Optimization.hessianMatrix J zStar k j by
        change (fderiv ℝ (∇ J) zStar (EuclideanSpace.single j (1 : ℝ))).ofLp k = _
        rw [← Optimization.hessianMatrix_eq_fderiv_gradient hf1_diff j k, hHsymm.apply j k],
      mul_comm]
  rw [← hgrad0.fderiv, hfderiv_eq] at hgrad0; exact ⟨hgrad0, hhess_cont⟩

private lemma taylor_newton_remainder_isLittleO {J : EuclideanSpace ℝ ι → ℝ}
    {zStar : EuclideanSpace ℝ ι} (hJ : ContDiff ℝ 2 J) (hgrad : ∇ J zStar = 0)
    (hH : (Optimization.hessianMatrix J zStar).PosDef) :
    (fun z ↦ mulVecCLM (Optimization.hessianMatrix J z)⁻¹
      (∇ J z - mulVecCLM (Optimization.hessianMatrix J z) (z - zStar))) =o[𝓝 zStar]
      (fun z ↦ z - zStar) := by
  obtain ⟨hfderiv_grad, hhess_cont⟩ := hasFDerivAt_gradient_and_continuous_hessianMatrix hJ zStar
  let H := Optimization.hessianMatrix J; set Hstar := H zStar
  have ho1 : (fun z ↦ ∇ J z - mulVecCLM Hstar (z - zStar)) =o[𝓝 zStar] (fun z ↦ z - zStar) := by
    simpa [hgrad] using hfderiv_grad.isLittleO
  have ho2 : (fun z ↦ mulVecCLM (Hstar - H z) (z - zStar)) =o[𝓝 zStar] (fun z ↦ z - zStar) := by
    have hlim := tendsto_norm_mulVecCLM_of_tendsto_zero
      (sub_self Hstar ▸ ((tendsto_const_nhds (x := Hstar)).sub hhess_cont.continuousAt))
    exact Asymptotics.isLittleO_iff.mpr fun c hc ↦ (hlim.eventually (Iio_mem_nhds hc)).mono
      fun z hz ↦ ((mulVecCLM (Hstar - H z)).le_opNorm (z - zStar)).trans
        (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))
  have hrem_o : (fun z ↦ ∇ J z - mulVecCLM (H z) (z - zStar)) =o[𝓝 zStar] (fun z ↦ z - zStar) :=
    (ho1.add ho2).congr' (Eventually.of_forall fun z ↦ by
      change (∇ J z - mulVecCLMHom Hstar (z - zStar)) + mulVecCLMHom (Hstar - H z) (z - zStar) =
        ∇ J z - mulVecCLMHom (H z) (z - zStar)
      rw [map_sub mulVecCLMHom Hstar (H z), sub_apply]; abel) EventuallyEq.rfl
  have hinv_lim : Tendsto (fun z ↦ ‖mulVecCLM (H z)⁻¹‖) (𝓝 zStar) (𝓝 ‖mulVecCLM Hstar⁻¹‖) :=
    (continuous_norm.tendsto _).comp (continuous_mulVecCLM.continuousAt.tendsto.comp
      ((continuousAt_matrix_inv_of_isUnit hH.isUnit).tendsto.comp hhess_cont.continuousAt))
  set Minv := ‖mulVecCLM Hstar⁻¹‖ + 1; have hMinv : 0 < Minv := by positivity
  exact Asymptotics.isLittleO_iff.mpr fun c hc ↦ (((hinv_lim.eventually
    (Iio_mem_nhds (lt_add_one _))).mono fun _ hz ↦ hz.le).and
      ((Asymptotics.isLittleO_iff.mp hrem_o) (div_pos hc hMinv))).mono fun z ⟨hzi, hzr⟩ ↦
    ((mulVecCLM (H z)⁻¹).le_opNorm _).trans ((mul_le_mul hzi hzr (norm_nonneg _) hMinv.le).trans_eq
      (by dsimp only [Minv]; field_simp [hMinv.ne']))

private lemma quadForm_pow_perturbed_le {R Gstar : Matrix ι ι ℝ} {m M θ : ℝ}
    (hR : R.PosDef) (hm : 0 < m) (hM : 0 < M)
    (hbounds : ∀ v : EuclideanSpace ℝ ι,
      m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) ≤ M * ‖v‖ ^ 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hGstar : ∀ v : EuclideanSpace ℝ ι,
      (mulVecCLM Gstar v).ofLp ⬝ᵥ (R *ᵥ (mulVecCLM Gstar v).ofLp) ≤
        θ * (v.ofLp ⬝ᵥ (R *ᵥ v.ofLp))) :
    ∃ ε > 0, ∀ ⦃Gz : Matrix ι ι ℝ⦄, ‖mulVecCLM (Gz - Gstar)‖ ≤ ε →
      ∀ (k : ℕ) (v : EuclideanSpace ℝ ι),
        (mulVecCLM (Gz ^ k) v).ofLp ⬝ᵥ (R *ᵥ (mulVecCLM (Gz ^ k) v).ofLp) ≤
          ((θ + 3) / 4) ^ k * (v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) := by
  set s := (1 - θ) / (2 * θ); set θTilde := (θ + 3) / 4; set CG := (1 + s⁻¹) * M
  have hs_pos : 0 < s := div_pos (by linarith) (by positivity)
  have hθT0 : 0 < θTilde := by dsimp only [θTilde]; linarith
  have hCG_pos : 0 < CG := by positivity
  have ha_pos : 0 < (1 - θ) / 4 * m := mul_pos (by linarith) hm
  refine ⟨Real.sqrt (((1 - θ) / 4 * m) / CG), Real.sqrt_pos.mpr (div_pos ha_pos hCG_pos),
    fun Gz hzG k ↦ ?_⟩
  have hone : ∀ v : EuclideanSpace ℝ ι,
      (mulVecCLM Gz v).ofLp ⬝ᵥ (R *ᵥ (mulVecCLM Gz v).ofLp) ≤
        θTilde * (v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) := fun v ↦ by
    let u₁ := mulVecCLM Gstar v; let u₂ := mulVecCLM (Gz - Gstar) v
    have hd : mulVecCLM Gz v = u₁ + u₂ := by
      change mulVecCLMHom Gz v = mulVecCLMHom Gstar v + mulVecCLMHom (Gz - Gstar) v
      rw [← add_apply, ← map_add, add_sub_cancel]
    have hs_θ : (1 + s) * θ = (1 + θ) / 2 := by dsimp only [s]; field_simp [hθ0.ne']; ring
    have hu₂ := ((mulVecCLM (Gz - Gstar)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hzG (norm_nonneg v))
    have hbd : (1 + s⁻¹) * (u₂.ofLp ⬝ᵥ (R *ᵥ u₂.ofLp)) ≤
        ((1 - θ) / 4) * (v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) :=
      (mul_le_mul_of_nonneg_left (hbounds u₂).2 (by positivity)).trans
        (((mul_assoc _ _ _).symm.le.trans (mul_norm_sq_le_of_norm_le hCG_pos ha_pos.le hu₂)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbounds v).1 (by linarith)))
    rw [hd]; exact ((quadForm_add_le hR hs_pos u₁ u₂).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hGstar v) (by positivity)) hbd)).trans_eq
      (by rw [← mul_assoc, hs_θ]; dsimp only [θTilde]; ring)
  induction k with
  | zero => intro v; simp [mulVecCLM]
  | succ k ih =>
    intro v; rw [show mulVecCLM (Gz ^ (k + 1)) v = mulVecCLM Gz (mulVecCLM (Gz ^ k) v) by
      ext j; simp [mulVecCLM, pow_succ', mulVec_mulVec], pow_succ', mul_assoc]
    exact (hone (mulVecCLM (Gz ^ k) v)).trans (mul_le_mul_of_nonneg_left (ih v) hθT0.le)

/-- If $J$ is $C^2$, $\nabla J(z^*) = 0$, $\nabla^2 J(z^*) \succ 0$, and $R \succ 0$, then there
exists $\delta > 0$ such that whenever $\|z_0 - z^*\| < \delta$, `iterSeq R J z₀` converges to
$z^*$ Q-superlinearly: $(z_{i+1} - z^*) = o(z_i - z^*)$. -/
theorem exists_ball_tendsto_and_isLittleO_iterSeq {R : Matrix ι ι ℝ}
    {J : EuclideanSpace ℝ ι → ℝ} {zStar : EuclideanSpace ℝ ι}
    (hJ : ContDiff ℝ 2 J) (hgrad : ∇ J zStar = 0)
    (hH : (Optimization.hessianMatrix J zStar).PosDef) (hR : R.PosDef) :
    ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ ι, ‖z₀ - zStar‖ < δ →
      Tendsto (iterSeq R J z₀) atTop (𝓝 zStar) ∧
      ((fun i ↦ iterSeq R J z₀ (i + 1) - zStar) =o[atTop]
        (fun i ↦ iterSeq R J z₀ i - zStar)) := by
  by_cases hempty : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun z₀ _ ↦ ⟨tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _,
      by rw [show (fun i ↦ iterSeq R J z₀ (i + 1) - zStar) = fun _ ↦ 0 from
          funext fun _ ↦ Subsingleton.elim _ _]; exact Asymptotics.isLittleO_zero _ _⟩⟩
  · rw [not_isEmpty_iff] at hempty
    have hhess_cont := (hasFDerivAt_gradient_and_continuous_hessianMatrix hJ zStar).2
    let H := Optimization.hessianMatrix J
    let qR : EuclideanSpace ℝ ι → ℝ := fun v ↦ v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)
    have hqR_nn : ∀ v, 0 ≤ qR v := fun v ↦ by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    obtain ⟨m, M, hm_pos, hmM, hbounds⟩ := exists_sphere_quadForm_bounds hR
    have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmM
    obtain ⟨θ, hθ0, hθ1, hcontr⟩ := exists_contraction_inv_add_mul hR hH
    let G : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun z ↦ (R + H z)⁻¹ * R
    obtain ⟨ε₁, hε₁_pos, hpert⟩ := quadForm_pow_perturbed_le hR hm_pos hM_pos hbounds hθ0 hθ1
      (Gstar := G zStar) fun v ↦ by simpa [mulVecCLM] using hcontr 1 v.ofLp
    set θTilde := (θ + 3) / 4
    have hθT0 : 0 < θTilde := by dsimp only [θTilde]; linarith
    have hθT1 : θTilde < 1 := by dsimp only [θTilde]; linarith
    have hRH_contAt : ContinuousAt (fun z ↦ R + H z) zStar :=
      continuousAt_const.add hhess_cont.continuousAt
    have hG_contAt : ContinuousAt G zStar := (ContinuousAt.comp (f := fun z ↦ R + H z)
      (continuousAt_matrix_inv_of_isUnit (hR.add hH).isUnit) hRH_contAt).mul continuousAt_const
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.eventually_nhds_iff.mp
      ((eventually_isUnit_of_continuousAt hRH_contAt (hR.add hH).isUnit).and
        ((eventually_isUnit_of_continuousAt hhess_cont.continuousAt hH.isUnit).and
          (((tendsto_norm_mulVecCLM_of_tendsto_zero (tendsto_sub_nhds_zero_iff.mpr
            hG_contAt)).eventually (Iio_mem_nhds hε₁_pos)).mono fun _ hz ↦ hz.le)))
    let w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun z ↦ mulVecCLM (H z)⁻¹ (∇ J z - mulVecCLM (H z) (z - zStar))
    have hw_o : w =o[𝓝 zStar] (fun z ↦ z - zStar) := taylor_newton_remainder_isLittleO hJ hgrad hH
    set t₂ := (1 - θTilde) / (2 * θTilde); set Cw := (1 + t₂⁻¹) * (4 * M)
    have ht₂_pos : 0 < t₂ := div_pos (by linarith) (by positivity)
    have hCw_pos : 0 < Cw := by positivity
    have hstep_q : ∀ {z}, dist z zStar < ρ₁ → ∀ i, qR (iterStep R J i z - zStar) ≤
        (1 + t₂) * θTilde ^ (i + 1) * qR (z - zStar) + Cw * ‖w z‖ ^ 2 := by
      intro z hz i; obtain ⟨hzRH, hzH, hzG⟩ := hρ₁ hz
      let d := mulVecCLM ((G z) ^ (i + 1)) (z - zStar)
      let e := w z - mulVecCLM ((G z) ^ (i + 1)) (w z)
      have hdecomp : iterStep R J i z - zStar = d - e := by
        apply WithLp.ofLp_injective
        have hgz : (∇ J z).ofLp = (H z) *ᵥ (z - zStar).ofLp +
            (∇ J z - mulVecCLM (H z) (z - zStar)).ofLp := by ext k; simp [mulVecCLM]
        rw [iterStep_apply, sub_right_comm]
        change (z - zStar).ofLp - (innerStep R (H z) (∇ J z) i).ofLp =
          ((G z) ^ (i + 1)) *ᵥ (z - zStar).ofLp - ((w z).ofLp - ((G z) ^ (i + 1)) *ᵥ (w z).ofLp)
        rw [innerStep_ofLp_eq_sub_pow hzRH hzH, hgz, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
          nonsing_inv_mul (H z) ((H z).isUnit_iff_isUnit_det.mp hzH), Matrix.mul_one, sub_mulVec,
          one_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
        dsimp only [G, H, w, mulVecCLM]; abel
      have he_le : qR e ≤ 4 * M * ‖w z‖ ^ 2 := by
        have h1 : qR e ≤ (1 + (1 : ℝ)) * qR (w z) +
            (1 + (1 : ℝ)⁻¹) * qR (mulVecCLM ((G z) ^ (i + 1)) (w z)) :=
          quadForm_sub_le hR zero_lt_one (w z) (mulVecCLM ((G z) ^ (i + 1)) (w z))
        rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at h1
        have h2 := (hpert hzG (i + 1) (w z)).trans
          (mul_le_of_le_one_left (hqR_nn (w z)) (pow_le_one₀ hθT0.le hθT1.le))
        linarith [(hbounds (w z)).2]
      rw [hdecomp]; exact ((quadForm_sub_le hR ht₂_pos d e).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hpert hzG (i + 1) (z - zStar)) (by positivity))
        (mul_le_mul_of_nonneg_left he_le (by positivity)))).trans_eq (by dsimp only [Cw]; ring)
    have ha₂_pos : 0 < (1 - θTilde) / 4 * m := mul_pos (by linarith) hm_pos
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hw_o)
      (Real.sqrt_pos.mpr (div_pos ha₂_pos hCw_pos)))
    set rMin := min ρ₁ ρ₂; set ρ := m * rMin ^ 2; set θHat := (3 + θTilde) / 4
    have hrMin_pos : 0 < rMin := lt_min hρ₁_pos hρ₂_pos
    have hρ_pos : 0 < ρ := by positivity
    have hθH0 : 0 < θHat := by dsimp only [θHat]; linarith
    have hθH1 : θHat < 1 := by dsimp only [θHat]; linarith
    refine ⟨Real.sqrt (ρ / M), Real.sqrt_pos.mpr (div_pos hρ_pos hM_pos), fun z₀ hz₀ ↦ ?_⟩
    have hz₀_q : qR (z₀ - zStar) < ρ := (hbounds (z₀ - zStar)).2.trans_lt
      ((mul_lt_mul_of_pos_left ((pow_lt_pow_left₀ hz₀ (norm_nonneg _) two_ne_zero).trans_eq
        (Real.sq_sqrt (div_nonneg hρ_pos.le hM_pos.le))) hM_pos).trans_eq
        (mul_div_cancel₀ ρ hM_pos.ne'))
    have hinv : ∀ {z}, qR (z - zStar) < ρ → ∀ i,
        qR (iterStep R J i z - zStar) ≤ θHat * qR (z - zStar) := fun {z} hzq i ↦ by
      have hd : dist z zStar < rMin := dist_lt_of_quadForm_lt hm_pos (hbounds _).1 hzq hrMin_pos
      have hwz_sq : Cw * ‖w z‖ ^ 2 ≤ ((1 - θTilde) / 4) * qR (z - zStar) :=
        (mul_norm_sq_le_of_norm_le hCw_pos ha₂_pos.le (hρ₂ (hd.trans_le (min_le_right _ _)))).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbounds (z - zStar)).1 (by linarith))
      have hp1 : θTilde ^ (i + 1) ≤ θTilde := by
        simpa using pow_le_pow_of_le_one hθT0.le hθT1.le (Nat.succ_pos i)
      have hp : (1 + t₂) * θTilde ^ (i + 1) ≤ (1 + θTilde) / 2 :=
        (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans_eq
          (by dsimp only [t₂]; field_simp [hθT0.ne']; ring)
      exact ((hstep_q (hd.trans_le (min_le_left _ _)) i).trans (add_le_add
        (mul_le_mul_of_nonneg_right hp (hqR_nn (z - zStar))) hwz_sq)).trans_eq
          (by dsimp only [θHat]; ring)
    have hseq : ∀ i, qR (iterSeq R J z₀ i - zStar) ≤ θHat ^ i * qR (z₀ - zStar) ∧
        qR (iterSeq R J z₀ i - zStar) < ρ := fun i ↦ by
      induction i with
      | zero => simp [hz₀_q]
      | succ i ih =>
        have h12 : qR (iterSeq R J z₀ (i + 1) - zStar) ≤ θHat ^ (i + 1) * qR (z₀ - zStar) := by
          rw [iterSeq_succ, pow_succ', mul_assoc]
          exact (hinv ih.2 i).trans (mul_le_mul_of_nonneg_left ih.1 hθH0.le)
        exact ⟨h12, h12.trans_lt ((mul_le_of_le_one_left (hqR_nn (z₀ - zStar))
          (pow_le_one₀ hθH0.le hθH1.le)).trans_lt hz₀_q)⟩
    have htend : Tendsto (iterSeq R J z₀) atTop (𝓝 zStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hrhs : Tendsto (fun i ↦ (qR (z₀ - zStar) / m) * θHat ^ i) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθH0.le hθH1).const_mul
          (qR (z₀ - zStar) / m)
      have hsq_lim : Tendsto (fun i ↦ ‖iterSeq R J z₀ i - zStar‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
          linarith [(hbounds (iterSeq R J z₀ i - zStar)).1, (hseq i).1]) hrhs
      exact (Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hsq_lim).congr fun i ↦
        Real.sqrt_sq (norm_nonneg _)
    refine ⟨htend, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
    have hac_pos : 0 < m * c ^ 2 / 2 := by positivity
    have hq_lim : Tendsto (fun i : ℕ ↦ (1 + t₂) * M * θTilde ^ (i + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθT0.le hθT1)).const_mul ((1 + t₂) * M)
    filter_upwards [htend.eventually ((Asymptotics.isLittleO_iff.mp hw_o)
      (Real.sqrt_pos.mpr (div_pos hac_pos hCw_pos))), hq_lim.eventually (Iio_mem_nhds hac_pos)]
      with i hi_w hi_q
    let zi := iterSeq R J z₀ i
    have hd1 : dist zi zStar < ρ₁ :=
      (dist_lt_of_quadForm_lt hm_pos (hbounds _).1 (hseq i).2 hrMin_pos).trans_le (min_le_left _ _)
    have hw_sq := mul_norm_sq_le_of_norm_le hCw_pos hac_pos.le hi_w
    have hq_bd : (1 + t₂) * θTilde ^ (i + 1) * qR (zi - zStar) ≤
        (m * c ^ 2 / 2) * ‖zi - zStar‖ ^ 2 :=
      ((mul_le_mul_of_nonneg_left (hbounds (zi - zStar)).2 (mul_nonneg (by positivity)
        (pow_nonneg hθT0.le (i + 1)))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hi_q.le (sq_nonneg _))
    have htot : ‖iterSeq R J z₀ (i + 1) - zStar‖ ^ 2 ≤ (c * ‖zi - zStar‖) ^ 2 :=
      le_of_mul_le_mul_left (by
        have hs := (hbounds (iterSeq R J z₀ (i + 1) - zStar)).1.trans (hstep_q hd1 i)
        linarith [show m * (c * ‖zi - zStar‖) ^ 2 =
          (m * c ^ 2 / 2) * ‖zi - zStar‖ ^ 2 + (m * c ^ 2 / 2) * ‖zi - zStar‖ ^ 2 by ring]) hm_pos
    have hsqrt := Real.sqrt_le_sqrt htot
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

end IterativeAlgorithm

end Papers.arxiv_2411_01484
