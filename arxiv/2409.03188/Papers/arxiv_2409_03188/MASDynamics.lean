module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.MASTrajectories
public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Agent Systems (4.10) and (4.11), Decomposition, KKT, and Shared Lyapunov Helpers

Formalization of shared foundations for Section 4.2 (`pre9.4.tex:536-992`) of `arXiv:2409.03188`:
- Orthogonal consensus/disagreement projection (`consensusAvg`, `consensusDisagree`,
  `pre9.4.tex:606-612`) and graph Laplacian invariance.
- Equilibrium predicates and equilibrium-KKT characterizations for
  MAS (4.10) and (4.11) (Lemmas 4.8 `\label{kkt3}` and 4.11 `\label{cc2}`).
- The quadratic RAP Lyapunov energy `rapLyapunovEnergy` (`\label{L1}`, `pre9.4.tex:633-635`) with
  `_def`/`_apply` APIs, derivative/smoothness inner-product bounds, and predefined-time
  convergence helpers shared across the RAP and consensus Lyapunov modules.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_03188

/-! ### Graph Laplacian Action and Orthogonal Consensus/Disagreement Decomposition -/

section Decomposition

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Orthogonal projection onto the consensus subspace (`ξ₁` in `\label{cedw}`, `pre9.4.tex:606`):
constant across agents with value `(1 / |V|) ∑ j, v j`. -/
noncomputable def consensusAvg (v : V → AgentVec n) (_ : V) : AgentVec n :=
  (1 / (Fintype.card V : ℝ)) • ∑ j : V, v j

@[simp]
theorem consensusAvg_apply (v : V → AgentVec n) (i : V) :
    consensusAvg v i = (1 / (Fintype.card V : ℝ)) • ∑ j : V, v j := by
  unfold consensusAvg; rfl

/-- Orthogonal projection onto the zero-sum disagreement subspace (`ξ₂` in `\label{cedw}`,
`pre9.4.tex:606`): `v i - consensusAvg v i`. -/
noncomputable def consensusDisagree (v : V → AgentVec n) (i : V) : AgentVec n :=
  v i - consensusAvg v i

@[simp]
theorem consensusDisagree_apply (v : V → AgentVec n) (i : V) :
    consensusDisagree v i = v i - consensusAvg v i := by
  unfold consensusDisagree; rfl

theorem consensusAvg_add_consensusDisagree (v : V → AgentVec n) (i : V) :
    consensusAvg v i + consensusDisagree v i = v i := add_sub_cancel _ _

theorem sum_consensusDisagree (v : V → AgentVec n) : ∑ i : V, consensusDisagree v i = 0 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [consensusDisagree, consensusAvg, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, hcard]

/-- Idempotence of the orthogonal disagreement projection. -/
theorem consensusDisagree_idem (v : V → AgentVec n) :
    consensusDisagree (consensusDisagree v) = consensusDisagree v := by
  funext i; conv_lhs => rw [consensusDisagree, consensusAvg]
  rw [sum_consensusDisagree, smul_zero, sub_zero]

theorem inner_consensusAvg_consensusDisagree (u v : V → AgentVec n) :
    ∑ i : V, inner ℝ (consensusAvg u i) (consensusDisagree v i) = 0 := by
  simp only [consensusAvg, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum,
    ← inner_sum, sum_consensusDisagree, inner_zero_right, mul_zero]

/-- Pythagorean decomposition `‖x̂‖² = ‖ξ₁‖² + ‖ξ₂‖²` (`\label{cedw}`, `pre9.4.tex:606-612`). -/
theorem norm_sq_decomp (v : V → AgentVec n) : ∑ i : V, ‖v i‖ ^ 2 =
      (∑ i : V, ‖consensusAvg v i‖ ^ 2) + (∑ i : V, ‖consensusDisagree v i‖ ^ 2) := by
  have h1 : ∀ i : V, ‖v i‖ ^ 2 = ‖consensusAvg v i‖ ^ 2 +
      2 * inner ℝ (consensusAvg v i) (consensusDisagree v i) + ‖consensusDisagree v i‖ ^ 2 :=
    fun i ↦ by conv_lhs => rw [← consensusAvg_add_consensusDisagree v i]; rw [norm_add_sq_real]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, inner_consensusAvg_consensusDisagree]; ring

/-- Contraction of squared Euclidean norm under orthogonal disagreement projection. -/
theorem sum_norm_sq_consensusDisagree_le (v : V → AgentVec n) :
    ∑ i : V, ‖consensusDisagree v i‖ ^ 2 ≤ ∑ i : V, ‖v i‖ ^ 2 := by
  have : 0 ≤ ∑ i : V, ‖consensusAvg v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [norm_sq_decomp v]

/-- Comparison between the `Pi` sup-norm squared and the sum of squared agent norms. -/
theorem pi_norm_sq_le_sum_norm_sq (w : V → AgentVec n) : ‖w‖ ^ 2 ≤ ∑ i : V, ‖w i‖ ^ 2 := by
  have hle : ‖w‖ ≤ Real.sqrt (∑ i : V, ‖w i‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ i))
  calc ‖w‖ ^ 2 ≤ (Real.sqrt (∑ i : V, ‖w i‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hle 2
    _ = ∑ i : V, ‖w i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem graphLapApply_consensusDisagree [DecidableEq V] (W : WeightedGraphLaplacian V)
    (v : V → AgentVec n) : graphLapApply W (consensusDisagree v) = graphLapApply W v := by
  funext i; simp [graphLapApply_apply, consensusDisagree, consensusAvg]

theorem inner_graphLapApply_consensusDisagree [DecidableEq V] (W : WeightedGraphLaplacian V)
    (u v : V → AgentVec n) : ∑ i : V, inner ℝ (u i) (graphLapApply W v i) =
      ∑ i : V, inner ℝ (consensusDisagree u i) (graphLapApply W (consensusDisagree v) i) := by
  rw [graphLapApply_consensusDisagree W v]
  have hsplit : ∀ i, inner ℝ (u i) (graphLapApply W v i) = inner ℝ (consensusAvg u i)
      (graphLapApply W v i) + inner ℝ (consensusDisagree u i) (graphLapApply W v i) :=
    fun i ↦ by rw [← inner_add_left, consensusAvg_add_consensusDisagree]
  have havg : ∑ i, inner ℝ (consensusAvg u i) (graphLapApply W v i) = 0 := by
    simp only [consensusAvg, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum,
      ← inner_sum, sum_graphLapApply, inner_zero_right, mul_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, havg, zero_add]

private lemma graphLapApply_ofLp [DecidableEq V] (W : WeightedGraphLaplacian V)
    (v : V → AgentVec n) (i : V) (k : Fin n) :
    (graphLapApply W v i).ofLp k = (W.matrix *ᵥ fun j ↦ (v j).ofLp k) i := by
  rw [graphLapApply_apply, W.mulVec_apply]
  simp [Finset.sum_apply, smul_eq_mul]

private lemma sum_inner_eq_sum_dotProduct (u v : V → AgentVec n) :
    ∑ i : V, inner ℝ (u i) (v i) =
      ∑ k : Fin n, (fun i ↦ (u i).ofLp k) ⬝ᵥ (fun i ↦ (v i).ofLp k) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Lift of the scalar Laplacian eigenvalue bounds (`ConnectedLaplacianData.exists_eigs`) to
agent-vector stacks `V → AgentVec n`. -/
theorem ConnectedLaplacianData.exists_agentVec_eigs [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix) (n : ℕ) :
    ∃ lam2 lamN2 : ℝ, 0 < lam2 ∧ lam2 ^ 2 ≤ lamN2 ∧
      (∀ v : V → AgentVec n, ∑ i, v i = 0 →
        lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i)) ∧
      (∀ v : V → AgentVec n,
        ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2) := by
  obtain ⟨lam2, lamN2, hlam2, hle, hlow, hhigh⟩ := hL.exists_eigs
  have hnorm : ∀ v : V → AgentVec n,
      ∑ i : V, ‖v i‖ ^ 2 = ∑ k : Fin n, (fun i ↦ (v i).ofLp k) ⬝ᵥ (fun i ↦ (v i).ofLp k) := by
    intro v
    simp_rw [← real_inner_self_eq_norm_sq]
    exact sum_inner_eq_sum_dotProduct v v
  have hlap_coord : ∀ (v : V → AgentVec n) (k : Fin n),
      (fun i ↦ (graphLapApply W v i).ofLp k) = W.matrix *ᵥ (fun j ↦ (v j).ofLp k) :=
    fun v k ↦ funext fun i ↦ graphLapApply_ofLp W v i k
  refine ⟨lam2, lamN2, hlam2, hle, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · rw [hnorm v, sum_inner_eq_sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hlap_coord v k]
    have hk : ∑ i : V, (v i).ofLp k = 0 := by
      simpa [WithLp.ofLp_sum] using congrFun (congrArg WithLp.ofLp hv) k
    exact hlow (fun i ↦ (v i).ofLp k) hk
  · rw [hnorm (graphLapApply W v), hnorm v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hlap_coord v k]
    exact hhigh (fun i ↦ (v i).ofLp k)

end Decomposition

/-! ### Multi-Agent Systems (4.10) and (4.11) and Equilibrium-KKT Equivalences -/

section MASAndKKT

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Equilibrium condition (`\label{p1}`, `pre9.4.tex:584-591`) of MAS (4.10) at gain `A0`. -/
def IsRAPMASEquilibrium [DecidableEq V] (W : WeightedGraphLaplacian V) (f : V → AgentVec n → ℝ)
    (q : V → AgentVec n) (A0 varrho : ℝ) (xStar yStar zStar uStar : V → AgentVec n) : Prop :=
  ∀ i : V,
    -(varrho / A0) • gradient (f i) (xStar i) + yStar i - xStar i = 0 ∧
    -graphLapApply W yStar i + q i - xStar i + (varrho / A0) • graphLapApply W zStar i = 0 ∧
    graphLapApply W yStar i - graphLapApply W zStar i - graphLapApply W uStar i = 0 ∧
    graphLapApply W yStar i - graphLapApply W xStar i = 0

theorem isRAPMASEquilibrium_def [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A0 varrho : ℝ}
    {xStar yStar zStar uStar : V → AgentVec n} :
    IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar ↔
      ∀ i : V,
        -(varrho / A0) • gradient (f i) (xStar i) + yStar i - xStar i = 0 ∧
        -graphLapApply W yStar i + q i - xStar i +
          (varrho / A0) • graphLapApply W zStar i = 0 ∧
        graphLapApply W yStar i - graphLapApply W zStar i - graphLapApply W uStar i = 0 ∧
        graphLapApply W yStar i - graphLapApply W xStar i = 0 := by
  unfold IsRAPMASEquilibrium; rfl

@[simp]
theorem isRAPMASEquilibrium_iff [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A0 varrho : ℝ}
    {xStar yStar zStar uStar : V → AgentVec n} :
    IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar ↔
      ∀ i : V,
        -(varrho / A0) • gradient (f i) (xStar i) + yStar i - xStar i = 0 ∧
        -graphLapApply W yStar i + q i - xStar i +
          (varrho / A0) • graphLapApply W zStar i = 0 ∧
        graphLapApply W yStar i - graphLapApply W zStar i - graphLapApply W uStar i = 0 ∧
        graphLapApply W yStar i - graphLapApply W xStar i = 0 :=
  isRAPMASEquilibrium_def

/-- Lemma 4.8 (`\label{kkt3}`, `pre9.4.tex:779-787`): KKT point characterization for RAP (3.1). -/
theorem isRAPKKT_iff_grad_eq (f : V → AgentVec n → ℝ) (q : V → AgentVec n)
    (xStar : V → AgentVec n) : IsRAPKKT f q xStar ↔
      (∀ i j : V, gradient (f i) (xStar i) = gradient (f j) (xStar j)) ∧
        ∑ i : V, xStar i = ∑ i : V, q i ∧ ∀ i : V, DifferentiableAt ℝ (f i) (xStar i) := by
  rw [isRAPKKT_iff, isRAPFeasible_iff]
  constructor
  · rintro ⟨hfeas, ⟨lam, hlam⟩, hd⟩
    refine ⟨fun i j ↦ ?_, hfeas, hd⟩
    exact (eq_neg_of_add_eq_zero_left (hlam i)).trans (eq_neg_of_add_eq_zero_left (hlam j)).symm
  · rintro ⟨hgrad, hsum, hd⟩
    refine ⟨hsum, ?_, hd⟩
    rcases isEmpty_or_nonempty V with hV | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i ↦ (IsEmpty.false i).elim⟩
    · exact ⟨-gradient (f i₀) (xStar i₀), fun i ↦ by rw [hgrad i i₀, add_neg_cancel]⟩

private lemma isRAPMASEquilibrium_grad_diff [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A0 varrho : ℝ}
    {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar) (m : V) :
    (varrho / A0) • gradient (f m) (xStar m) = yStar m - xStar m := by
  calc (varrho / A0) • gradient (f m) (xStar m) = (varrho / A0) • gradient (f m) (xStar m) +
        (-(varrho / A0) • gradient (f m) (xStar m) + yStar m - xStar m) := by
        rw [(heq m).1, add_zero]
    _ = yStar m - xStar m := by module

/-- Equilibrium-to-KKT implication for MAS (4.10) (`pre9.4.tex:584-591, 779-787`). -/
theorem isRAPMASEquilibrium_to_kkt [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A0 varrho : ℝ} (hA0 : A0 ≠ 0) (hvarrho : varrho ≠ 0) {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar)
    (hd : ∀ i : V, DifferentiableAt ℝ (f i) (xStar i)) : IsRAPKKT f q xStar := by
  rw [isRAPKKT_iff_grad_eq]; refine ⟨?_, ?_, hd⟩
  · have hdiff_eq := (graphLapApply_eq_zero_iff hL (yStar - xStar)).mp
      (funext fun i ↦ by rw [graphLapApply_sub_apply]; exact (heq i).2.2.2)
    intro i j; exact smul_right_injective _ (div_ne_zero hvarrho hA0)
      ((isRAPMASEquilibrium_grad_diff heq i).trans
        ((hdiff_eq i j).trans (isRAPMASEquilibrium_grad_diff heq j).symm))
  · have hsum : ∑ i, (-graphLapApply W yStar i + q i - xStar i +
        (varrho / A0) • graphLapApply W zStar i) = 0 := Finset.sum_eq_zero fun i _ ↦ (heq i).2.1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.smul_sum, sum_graphLapApply, smul_zero, neg_zero, zero_add, add_zero] at hsum
    exact (sub_eq_zero.mp hsum).symm

/-- Equilibrium condition (`\label{c2}`, `pre9.4.tex:912-917`) of MAS (4.11) at gain `A0`. -/
def IsConsensusMASEquilibrium [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (A0 varrho : ℝ) (xStar wStar : V → AgentVec n) : Prop :=
  ∀ i : V, -(varrho / A0) • gradient (f i) (xStar i) - graphLapApply W xStar i -
      graphLapApply W wStar i = 0 ∧ graphLapApply W xStar i = 0

theorem isConsensusMASEquilibrium_def [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A0 varrho : ℝ} {xStar wStar : V → AgentVec n} :
    IsConsensusMASEquilibrium W f A0 varrho xStar wStar ↔
      ∀ i : V, -(varrho / A0) • gradient (f i) (xStar i) - graphLapApply W xStar i -
        graphLapApply W wStar i = 0 ∧ graphLapApply W xStar i = 0 := by
  unfold IsConsensusMASEquilibrium; rfl

@[simp]
theorem isConsensusMASEquilibrium_iff [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A0 varrho : ℝ} {xStar wStar : V → AgentVec n} :
    IsConsensusMASEquilibrium W f A0 varrho xStar wStar ↔
      ∀ i : V, -(varrho / A0) • gradient (f i) (xStar i) - graphLapApply W xStar i -
        graphLapApply W wStar i = 0 ∧ graphLapApply W xStar i = 0 :=
  isConsensusMASEquilibrium_def

private lemma exists_graphLapApply_eq_of_sum_zero [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) (b : V → AgentVec n) (hb : ∑ i : V, b i = 0) :
    ∃ w : V → AgentVec n, graphLapApply W w = b := by
  let Llin : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun u ↦ WithLp.toLp 2 (W.matrix *ᵥ u.ofLp)
      map_add' := fun _ _ ↦ by ext _; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext _; simp [Matrix.mulVec_smul] }
  let Lclm := Llin.toContinuousLinearMap
  have hsym : Lclm.IsSymmetric := fun u v ↦ by
    change inner ℝ (WithLp.toLp 2 (W.matrix *ᵥ u.ofLp)) v =
      inner ℝ u (WithLp.toLp 2 (W.matrix *ᵥ v.ofLp))
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hL.isSymm.apply i j]; ring
  have hrange : LinearMap.range Lclm.toLinearMap = (LinearMap.ker Lclm.toLinearMap)ᗮ := by
    have hker := Lclm.orthogonal_ker; rw [hsym.clm_adjoint_eq] at hker
    have hcl :=
      (LinearMap.range
        Lclm.toLinearMap).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
    rw [hcl] at hker; exact hker.symm
  have hcoord : ∀ k : Fin n, ∃ uk : V → ℝ, W.matrix *ᵥ uk = fun i ↦ (b i).ofLp k := fun k ↦ by
    let bk : EuclideanSpace ℝ V := WithLp.toLp 2 (fun i ↦ (b i).ofLp k)
    have hbk_mem : bk ∈ (LinearMap.ker Lclm.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hconst := (hL.ker_consensus u.ofLp).mp (congrArg WithLp.ofLp hu)
      rcases isEmpty_or_nonempty V with _ | hV
      · simp [bk, PiLp.inner_apply]
      · obtain ⟨i0⟩ := hV; simp only [bk, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        have hsum_k : ∑ i, (b i).ofLp k = 0 := by
          simpa [WithLp.ofLp_sum] using congrFun (congrArg WithLp.ofLp hb) k
        calc ∑ i, (b i).ofLp k * u.ofLp i = ∑ i, (b i).ofLp k * u.ofLp i0 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hconst i i0]
          _ = (∑ i, (b i).ofLp k) * u.ofLp i0 := (Finset.sum_mul _ _ _).symm
          _ = 0 := by rw [hsum_k, zero_mul]
    rw [← hrange] at hbk_mem; obtain ⟨uk, huk⟩ := hbk_mem
    exact ⟨uk.ofLp, congrArg WithLp.ofLp huk⟩
  choose wk hwk using hcoord
  exact ⟨fun i ↦ WithLp.toLp 2 (fun k ↦ wk k i), funext fun i ↦ by
    ext k
    have h := congrFun (hwk k) i
    rw [W.mulVec_apply] at h
    simpa [graphLapApply_apply, Finset.sum_apply, smul_eq_mul] using h⟩

/-- Lemma 4.11 (`\label{cc2}`, `pre9.4.tex:910-918`): equilibrium-KKT equivalence for MAS (4.11)
and the consensus optimization problem (3.2). -/
theorem isConsensusMASEquilibrium_iff_kkt [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ}
    {A0 varrho : ℝ} (hA0 : A0 ≠ 0) (hvarrho : varrho ≠ 0) (xStar : V → AgentVec n)
    (hd : ∀ i : V, DifferentiableAt ℝ (f i) (xStar i)) :
    (∃ wStar : V → AgentVec n, IsConsensusMASEquilibrium W f A0 varrho xStar wStar) ↔
      IsConsensusKKT f xStar := by
  have hscale : -(varrho / A0) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hvarrho hA0)
  rw [isConsensusKKT_iff, isConsensusFeasible_iff]; constructor
  · rintro ⟨wStar, heq⟩; have hLx : graphLapApply W xStar = 0 := funext fun i ↦ (heq i).2
    refine ⟨(graphLapApply_eq_zero_iff hL xStar).mp hLx, ?_, hd⟩
    have hsum : ∑ i, (-(varrho / A0) • gradient (f i) (xStar i) -
        graphLapApply W xStar i - graphLapApply W wStar i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (heq i).1
    simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_graphLapApply, sub_zero] at hsum
    exact (smul_eq_zero_iff_right hscale).mp hsum
  · rintro ⟨hcons, hgrad0, _⟩
    have hLx : graphLapApply W xStar = 0 := (graphLapApply_eq_zero_iff hL xStar).mpr hcons
    obtain ⟨wStar, hw⟩ := exists_graphLapApply_eq_of_sum_zero hL
      (fun i ↦ -(varrho / A0) • gradient (f i) (xStar i)) (by simp [← Finset.smul_sum, hgrad0])
    refine ⟨wStar, fun i ↦ ⟨?_, congrFun hLx i⟩⟩
    simp only [hLx, Pi.zero_apply, sub_zero]; exact sub_eq_zero.mpr (congrFun hw i).symm

end MASAndKKT

/-! ### Shared Lyapunov Energies, Derivative Transport, and Convergence Helpers -/

section SharedLyapunovHelpers

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Quadratic Lyapunov energy (`\label{L1}`, `pre9.4.tex:633-635`) for MAS (4.10). -/
noncomputable def rapLyapunovEnergy (rho beta gamma : ℝ)
    (xhat yhat zhat uhat : V → AgentVec n) : ℝ :=
  (rho / 2) * ((∑ i : V, ‖xhat i‖ ^ 2) + (∑ i : V, ‖yhat i‖ ^ 2)) +
    (beta / 2) * (∑ i : V, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2) +
    (gamma / 2) * (∑ i : V, ‖xhat i - yhat i‖ ^ 2)

theorem rapLyapunovEnergy_def :
    (@rapLyapunovEnergy V _ n) = fun rho beta gamma xhat yhat zhat uhat ↦
      (rho / 2) * ((∑ i : V, ‖xhat i‖ ^ 2) + (∑ i : V, ‖yhat i‖ ^ 2)) +
        (beta / 2) * (∑ i : V, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2) +
        (gamma / 2) * (∑ i : V, ‖xhat i - yhat i‖ ^ 2) := by
  unfold rapLyapunovEnergy; rfl

@[simp]
theorem rapLyapunovEnergy_apply (rho beta gamma : ℝ) (xhat yhat zhat uhat : V → AgentVec n) :
    rapLyapunovEnergy rho beta gamma xhat yhat zhat uhat =
      (rho / 2) * ((∑ i : V, ‖xhat i‖ ^ 2) + (∑ i : V, ‖yhat i‖ ^ 2)) +
        (beta / 2) * (∑ i : V, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2) +
        (gamma / 2) * (∑ i : V, ‖xhat i - yhat i‖ ^ 2) := by
  rw [rapLyapunovEnergy_def]

/-- Parallelogram upper bound `∑ ‖u i + v i‖² ≤ 2 ∑ ‖u i‖² + 2 ∑ ‖v i‖²`. -/
theorem sum_norm_add_sq_le (u v : V → AgentVec n) :
    ∑ i, ‖u i + v i‖ ^ 2 ≤ 2 * (∑ i, ‖u i‖ ^ 2) + 2 * (∑ i, ‖v i‖ ^ 2) := by
  calc ∑ i, ‖u i + v i‖ ^ 2 ≤ ∑ i, (2 * ‖u i‖ ^ 2 + 2 * ‖v i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
        have := norm_add_sq_real (u i) (v i); have := norm_sub_sq_real (u i) (v i)
        nlinarith [sq_nonneg ‖u i - v i‖]
    _ = 2 * (∑ i, ‖u i‖ ^ 2) + 2 * (∑ i, ‖v i‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Weighted Young's inequality `a * b ≤ (c / 2) * a² + (1 / (2c)) * b²` for `c > 0`. -/
theorem young_norm_mul {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    a * b ≤ (c / 2) * a ^ 2 + (1 / (2 * c)) * b ^ 2 := by
  have : 0 ≤ (c * a - b) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
  have hid : (c / 2) * a ^ 2 + (1 / (2 * c)) * b ^ 2 - a * b = (c * a - b) ^ 2 / (2 * c) := by
    field_simp [hc.ne']; ring
  linarith

/-- Derivative transport for shifted equilibrium error trajectories `v(s) - c`. -/
theorem hasDerivAt_sub_eq {v : ℝ → AgentVec n} {r_t r_star d c : AgentVec n}
    {A : ℝ → ℝ} {A0 t : ℝ} (hv : HasDerivAt v (A t • r_t) t) (hAt : A t = A0)
    (hr0 : r_star = 0) (hd : d = A0 • (r_t - r_star)) : HasDerivAt (fun s ↦ v s - c) d t := by
  convert hv.sub_const c using 1; rw [hd, hAt, hr0, sub_zero]

/-- Time derivative of half the squared Euclidean sum `(1 / 2) ∑ i, ‖v s i‖²`. -/
theorem hasDerivAt_sum_norm_sq {v : ℝ → V → AgentVec n} {v' : V → AgentVec n} {t : ℝ}
    (hv : ∀ i : V, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ i : V, ‖v s i‖ ^ 2)
      (∑ i : V, inner ℝ (v t i) (v' i)) t := by
  have heq : (∑ i : V, fun s ↦ ‖v s i‖ ^ 2) = (fun s ↦ ∑ i : V, ‖v s i‖ ^ 2) :=
    funext fun s ↦ Finset.sum_apply s Finset.univ _
  have h1 : HasDerivAt (fun s ↦ ∑ i : V, ‖v s i‖ ^ 2) (∑ i : V, 2 * inner ℝ (v t i) (v' i)) t := by
    rw [← heq]; exact HasDerivAt.sum fun i _ ↦ (hv i).norm_sq
  convert h1.const_mul (1 / 2 : ℝ) using 1; simp only [← Finset.mul_sum]; ring

/-- Time derivative of the orthogonal disagreement projection `consensusDisagree (v s) i`. -/
theorem hasDerivAt_consensusDisagree {v : ℝ → V → AgentVec n} {v' : V → AgentVec n} {t : ℝ}
    (hv : ∀ i : V, HasDerivAt (fun s ↦ v s i) (v' i) t) (i : V) :
    HasDerivAt (fun s ↦ consensusDisagree (v s) i) (consensusDisagree v' i) t := by
  have heq : (∑ j : V, fun s ↦ v s j) = (fun s ↦ ∑ j : V, v s j) :=
    funext fun s ↦ Finset.sum_apply s Finset.univ _
  have hsum : HasDerivAt (fun s ↦ ∑ j : V, v s j) (∑ j : V, v' j) t := by
    rw [← heq]; exact HasDerivAt.sum fun j _ ↦ hv j
  exact (hv i).sub (hsum.const_smul (1 / (Fintype.card V : ℝ)))

private lemma neg_inner_le_norm_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : -inner ℝ a b ≤ ‖a‖ * ‖b‖ := by
  rw [(inner_neg_left a b).symm, ← norm_neg a]; exact real_inner_le_norm (-a) b

/-- Quadratic gradient inner-product bound under `M`-smoothness. -/
theorem msmooth_neg_inner_le {f : V → AgentVec n → ℝ} {M : ℝ}
    (hf : ∀ i : V, IsMSmooth M (f i)) (x xStar : V → AgentVec n) :
    -∑ i, inner ℝ (x i - xStar i) (gradient (f i) (x i) - gradient (f i) (xStar i)) ≤
      ((1 + M ^ 2) / 2) * ∑ i, ‖x i - xStar i‖ ^ 2 := by
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs :=
    neg_inner_le_norm_mul (x i - xStar i) (gradient (f i) (x i) - gradient (f i) (xStar i))
  have hsm := (hf i).lip (x i) (xStar i)
  nlinarith [sq_nonneg (M - 1), sq_nonneg ‖x i - xStar i‖, norm_nonneg (x i - xStar i)]

/-- Affine-quadratic gradient inner-product bound under `(M, Mtilde)`-generalized smoothness. -/
theorem gensmooth_neg_inner_le {f : V → AgentVec n → ℝ} {M Mtilde : ℝ}
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (x xStar : V → AgentVec n) :
    -∑ i, inner ℝ (x i - xStar i) (gradient (f i) (x i) - gradient (f i) (xStar i)) ≤
      ((M ^ 2 + 2) / 2) * (∑ i, ‖x i - xStar i‖ ^ 2) +
        (Fintype.card V : ℝ) * ((Mtilde ^ 2 * (M ^ 2 + 1)) / 2) := by
  rw [← Finset.sum_neg_distrib]
  calc ∑ i, -inner ℝ (x i - xStar i) (gradient (f i) (x i) - gradient (f i) (xStar i))
      ≤ ∑ i, (((M ^ 2 + 2) / 2) * ‖x i - xStar i‖ ^ 2 + (Mtilde ^ 2 * (M ^ 2 + 1)) / 2) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hcs := neg_inner_le_norm_mul (x i - xStar i)
            (gradient (f i) (x i) - gradient (f i) (xStar i))
          have hsm := (hf i).lip (x i) (xStar i)
          have : Mtilde ^ 2 / 2 ≤ (Mtilde ^ 2 * (M ^ 2 + 1)) / 2 := by
            nlinarith [sq_nonneg Mtilde, sq_nonneg M]
          nlinarith [sq_nonneg (M - 1), sq_nonneg ‖x i - xStar i‖,
            sq_nonneg (‖x i - xStar i‖ - Mtilde), norm_nonneg (x i - xStar i)]
    _ = ((M ^ 2 + 2) / 2) * (∑ i, ‖x i - xStar i‖ ^ 2) +
          (Fintype.card V : ℝ) * ((Mtilde ^ 2 * (M ^ 2 + 1)) / 2) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]

/-- Weighted cross-term gradient bound under `(M, Mtilde)`-generalized smoothness. -/
theorem gensmooth_weighted_neg_inner_le {f : V → AgentVec n → ℝ} {M Mtilde c : ℝ}
    (hc : 0 < c) (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (u x xStar : V → AgentVec n) :
    -∑ i, inner ℝ (u i) (gradient (f i) (x i) - gradient (f i) (xStar i)) ≤
      (c / 2) * (∑ i, ‖u i‖ ^ 2) + (M ^ 2 / c) * (∑ i, ‖x i - xStar i‖ ^ 2) +
        (Fintype.card V : ℝ) * ((1 / c) * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  rw [← Finset.sum_neg_distrib]
  calc ∑ i, -inner ℝ (u i) (gradient (f i) (x i) - gradient (f i) (xStar i))
      ≤ ∑ i, ((c / 2) * ‖u i‖ ^ 2 + (M ^ 2 / c) * ‖x i - xStar i‖ ^ 2 +
          (1 / c) * (Mtilde ^ 2 * (M ^ 2 + 1))) := Finset.sum_le_sum fun i _ ↦ by
        have hcs := neg_inner_le_norm_mul (u i) (gradient (f i) (x i) - gradient (f i) (xStar i))
        have hsm := (hf i).lip (x i) (xStar i)
        have ha : ‖u i‖ * (M * ‖x i - xStar i‖) ≤
            (c / 4) * ‖u i‖ ^ 2 + (M ^ 2 / c) * ‖x i - xStar i‖ ^ 2 := by
          convert young_norm_mul (half_pos hc) ‖u i‖ (M * ‖x i - xStar i‖) using 1; ring
        have hb : ‖u i‖ * Mtilde ≤ (c / 4) * ‖u i‖ ^ 2 + (1 / c) * Mtilde ^ 2 := by
          convert young_norm_mul (half_pos hc) ‖u i‖ Mtilde using 1; ring
        have hmt : (1 / c) * Mtilde ^ 2 ≤ (1 / c) * (Mtilde ^ 2 * (M ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg Mtilde, sq_nonneg M])
            (one_div_nonneg.mpr hc.le)
        have hmul := mul_le_mul_of_nonneg_left hsm (norm_nonneg (u i))
        have hexp : ‖u i‖ * (M * ‖x i - xStar i‖ + Mtilde) =
            ‖u i‖ * (M * ‖x i - xStar i‖) + ‖u i‖ * Mtilde := by ring
        linarith only [hcs, ha, hb, hmt, hmul, hexp]
    _ = (c / 2) * (∑ i, ‖u i‖ ^ 2) + (M ^ 2 / c) * (∑ i, ‖x i - xStar i‖ ^ 2) +
          (Fintype.card V : ℝ) * ((1 / c) * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]

/-- Predefined-time optimization convergence from a generalized TBG envelope bound on
`‖x(t) - x*‖²` (`pre9.4.tex:760-775`). -/
theorem achievesPredefinedTimeOpt_of_genTBG_bound
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alphaEff D rho V0 eps : ℝ}
    (htp : 0 < tp) (halpha : 0 < alphaEff) (hD : 0 < D) (hrho : 0 < rho)
    (heps : 0 < eps) (hV0 : 0 ≤ V0) (hB : IsGenTBGBoundB mu mu0Deriv tp)
    (x : ℝ → V → AgentVec n) (xStar : V → AgentVec n)
    (hx : ∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ^ 2 ≤ (2 / rho) * (genTBGEnvelope mu alphaEff D t 0 * V0))
    (htp_eps : genTBGEnvelope mu alphaEff D tp 0 * V0 ≤ (rho / 2) * eps ^ 2) :
    AchievesPredefinedTimeOpt x xStar tp eps := by
  rw [achievesPredefinedTimeOpt_iff]; refine ⟨htp, heps, fun t ht ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t := le_trans htp.le ht
    have hpow := Real.rpow_le_rpow (hB.mu_pos t 0 le_rfl ht0).le
      (hB.antitone_t 0 le_rfl htp.le ht0 ht) halpha.le
    have henv_le : genTBGEnvelope mu alphaEff D t 0 * V0 ≤ (rho / 2) * eps ^ 2 := by
      have : genTBGEnvelope mu alphaEff D t 0 ≤ genTBGEnvelope mu alphaEff D tp 0 := by
        simp only [genTBGEnvelope_apply]; exact mul_le_mul_of_nonneg_left hpow hD.le
      nlinarith
    have hb := hx t ht0; rw [div_mul_eq_mul_div, le_div_iff₀ hrho] at hb
    have hsq : ‖x t - xStar‖ ^ 2 ≤ eps ^ 2 := by nlinarith
    nlinarith [sq_nonneg (‖x t - xStar‖ - eps), norm_nonneg (x t - xStar)]
  · have htend_pow : Tendsto (fun t ↦ (mu t 0) ^ alphaEff) atTop (𝓝 0) := by
      conv_rhs => rw [← Real.zero_rpow halpha.ne']
      exact (Real.continuousAt_rpow_const _ _ (Or.inr halpha.le)).tendsto.comp
        (hB.tendsto_atTop 0 le_rfl)
    have htend_env :
        Tendsto (fun t ↦ Real.sqrt ((2 / rho) * (D * (mu t 0) ^ alphaEff * V0))) atTop (𝓝 0) :=
      ((Real.continuous_sqrt.tendsto 0).comp (by
        simpa using (htend_pow.const_mul D |>.mul_const V0 |>.const_mul (2 / rho)))).trans
        (by rw [Real.sqrt_zero])
    refine squeeze_zero_norm' ?_ htend_env; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hnonneg : 0 ≤ (2 / rho) * (D * (mu t 0) ^ alphaEff * V0) := mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg (hB.mu_pos t 0 le_rfl ht).le _)) hV0)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.le_sqrt (norm_nonneg _) hnonneg]
    simpa [genTBGEnvelope_apply] using hx t ht

/-- Predefined-time neighborhood bound from an affine differential Grönwall inequality
`V'(t) ≤ -k V(t) + b` (`k > 0`, `b ≥ 0`) and coercivity `(ρ / 2) ∑ ‖x(t)_i - x*_i‖² ≤ V(t)`. -/
theorem achievesPredefinedTimeNeighborhoodConv_of_gronwall {Vfun V' : ℝ → ℝ} {rho k b tp : ℝ}
    (hrho : 0 < rho) (hk : 0 < k) (hb : 0 ≤ b) (htp : 0 < tp)
    (hV : ∀ t : ℝ, 0 ≤ t → HasDerivAt Vfun (V' t) t) (hle : ∀ t : ℝ, 0 ≤ t → V' t ≤ -k * Vfun t + b)
    (x : ℝ → V → AgentVec n) (xStar : V → AgentVec n)
    (hx : ∀ t : ℝ, 0 ≤ t → (rho / 2) * ∑ i, ‖(x t - xStar) i‖ ^ 2 ≤ Vfun t) :
    AchievesPredefinedTimeNeighborhoodConv x xStar tp
      (Real.sqrt ((2 / rho) * (b / k + max (Vfun 0) 0 * Real.exp (-k * tp)))) := by
  rw [achievesPredefinedTimeNeighborhoodConv_iff]; refine ⟨htp, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans htp.le ht; have hk_ne : k ≠ 0 := hk.ne'
  have hWle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -k * (Vfun s - b / k) := fun s hs ↦ by
    have : -k * (Vfun s - b / k) = -k * Vfun s + b := by field_simp [hk_ne]; ring
    linarith [hle s hs]
  have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
    (fun s hs ↦ (hV s hs).sub_const (b / k)) hWle ht0
  have h0_le : Vfun 0 - b / k ≤ max (Vfun 0) 0 := by
    have : 0 ≤ b / k := div_nonneg hb hk.le; linarith [le_max_left (Vfun 0) 0]
  have h1 : (Vfun 0 - b / k) * Real.exp (-(k * (t - 0))) ≤ max (Vfun 0) 0 * Real.exp (-k * t) := by
    have : -(k * (t - 0)) = -k * t := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h0_le (Real.exp_nonneg _)
  have hexp : Real.exp (-k * t) ≤ Real.exp (-k * tp) := Real.exp_le_exp.mpr (by nlinarith)
  have hpi := pi_norm_sq_le_sum_norm_sq (x t - xStar); have hVx := hx t ht0
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), div_mul_eq_mul_div, le_div_iff₀ hrho]
  nlinarith [le_max_right (Vfun 0) 0]

end SharedLyapunovHelpers

end Papers.arxiv_2409_03188
