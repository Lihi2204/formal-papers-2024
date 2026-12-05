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

public import Papers.arxiv_2409_03188.Defs
public import Papers.arxiv_2409_03188.ODEWellPosedness

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Existence, Uniqueness, and Well-Posedness of MAS (4.10) and (4.11) Trajectories

Global `[0, ∞)` and predefined-time `[0, t_p)` initial-value problem existence and uniqueness
for the time-base generator multi-agent systems (4.10) and (4.11)
(`\label{A1}`, `pre9.4.tex:538-556, 828`) of `arXiv:2409.03188`, under both
`M`-smoothness and `(M, Mtilde)`-generalized smoothness with locally Lipschitz gradients.
-/

public section

namespace Papers.arxiv_2409_03188

open Filter Matrix Function Set
open scoped Topology

/-! ### Graph Laplacian Action and Lipschitz Bound -/

section GraphLaplacianAction

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Graph Laplacian action `(L ⊗ I_n) v` on agent-indexed vectors `v : V → AgentVec n`. -/
@[expose] def graphLapApply [DecidableEq V] (W : WeightedGraphLaplacian V)
    (v : V → AgentVec n) (i : V) : AgentVec n :=
  ∑ j : V, W.weight i j • (v i - v j)

@[simp] theorem graphLapApply_apply [DecidableEq V] (W : WeightedGraphLaplacian V)
    (v : V → AgentVec n) (i : V) : graphLapApply W v i = ∑ j : V, W.weight i j • (v i - v j) := rfl

/-- Linearity of the graph Laplacian action under subtraction. -/
theorem graphLapApply_sub_apply [DecidableEq V] (W : WeightedGraphLaplacian V)
    (u v : V → AgentVec n) (i : V) :
    graphLapApply W (u - v) i = graphLapApply W u i - graphLapApply W v i := by
  simp only [graphLapApply_apply, Pi.sub_apply, sub_sub_sub_comm, smul_sub, Finset.sum_sub_distrib]

/-- Linearity of the graph Laplacian action under addition. -/
theorem graphLapApply_add_apply [DecidableEq V] (W : WeightedGraphLaplacian V)
    (u v : V → AgentVec n) (i : V) :
    graphLapApply W (u + v) i = graphLapApply W u i + graphLapApply W v i := by
  simp only [graphLapApply_apply, Pi.add_apply, add_sub_add_comm, smul_add, Finset.sum_add_distrib]

private lemma graphLapApply_coord [DecidableEq V] (W : WeightedGraphLaplacian V)
    (v : V → AgentVec n) (i : V) (k : Fin n) :
    (graphLapApply W v i).ofLp k = (W.matrix *ᵥ fun j ↦ (v j).ofLp k) i := by
  rw [graphLapApply_apply, W.mulVec_apply]; simp [Finset.sum_apply, smul_eq_mul]

/-- Zero-sum property `∑ i, (L ⊗ I_n) v i = 0` of a symmetric graph Laplacian. -/
theorem sum_graphLapApply [DecidableEq V] (W : WeightedGraphLaplacian V)
    (v : V → AgentVec n) : ∑ i : V, graphLapApply W v i = 0 := by
  ext k; rw [WithLp.ofLp_sum, WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_apply]
  simp only [graphLapApply_coord, W.mulVec_apply, mul_sub, Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [W.weight_symm j i]

/-- Symmetry `∑ i, ⟪u i, (L ⊗ I_n) v i⟫ = ∑ i, ⟪(L ⊗ I_n) u i, v i⟫` of the graph Laplacian. -/
theorem inner_graphLapApply_symm [DecidableEq V] (W : WeightedGraphLaplacian V)
    (u v : V → AgentVec n) : ∑ i : V, inner ℝ (u i) (graphLapApply W v i) =
      ∑ i : V, inner ℝ (graphLapApply W u i) (v i) := by
  have hcoord : ∀ x y : V → AgentVec n, ∑ i : V, inner ℝ (x i) (graphLapApply W y i) =
      ∑ k : Fin n, (fun i ↦ (x i).ofLp k) ⬝ᵥ (W.matrix *ᵥ fun j ↦ (y j).ofLp k) := fun x y ↦ by
    simp only [PiLp.inner_apply, graphLapApply_coord, dotProduct, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcoord u v, Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _, hcoord v u]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [dotProduct_mulVec, dotProduct_comm]; congr 1; ext i
  simp only [vecMul, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [W.matrix_apply, W.matrix_apply]; split_ifs with h1 h2 h2
  · subst h1; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [W.weight_symm]; ring

/-- Kernel characterization of `graphLapApply` from `WeightedGraphLaplacian.IsConnected`. -/
theorem graphLapApply_eq_zero_iff_of_connected [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hconn : W.IsConnected) (v : V → AgentVec n) :
    graphLapApply W v = 0 ↔ ∀ i j : V, v i = v j := by
  constructor
  · intro h i j; ext k
    exact ((W.eigenvalues_and_consensus hconn).2.2.2 _).mp
      (by ext m; rw [← graphLapApply_coord, h]; rfl) i j
  · intro h; funext i; rw [graphLapApply_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h i j, sub_self, smul_zero]

/-- Kernel characterization of `graphLapApply` on a connected weighted graph. -/
theorem graphLapApply_eq_zero_iff [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) (v : V → AgentVec n) :
    graphLapApply W v = 0 ↔ ∀ i j : V, v i = v j :=
  graphLapApply_eq_zero_iff_of_connected (W.isConnected_iff_connectedLaplacianData.mpr hL) v

/-- Global Lipschitz bound for `graphLapApply W` in the sup-norm on `V → AgentVec n`. -/
theorem norm_graphLapApply_sub_le [DecidableEq V] (W : WeightedGraphLaplacian V) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ u v : V → AgentVec n,
      ‖graphLapApply W u - graphLapApply W v‖ ≤ C_L * ‖u - v‖ := by
  have hCL : 0 ≤ 2 * ∑ i : V, ∑ j : V, W.weight i j :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      W.weight_nonneg i j)
  refine ⟨2 * ∑ i : V, ∑ j : V, W.weight i j, hCL, fun u v ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCL (norm_nonneg _))]; intro i
  rw [Pi.sub_apply, ← graphLapApply_sub_apply, graphLapApply_apply]
  calc ‖∑ j : V, W.weight i j • ((u - v) i - (u - v) j)‖
      ≤ ∑ j : V, ‖W.weight i j • ((u - v) i - (u - v) j)‖ := norm_sum_le _ _
    _ = ∑ j : V, W.weight i j * ‖(u - v) i - (u - v) j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (W.weight_nonneg i j)]
    _ ≤ ∑ j : V, W.weight i j * (2 * ‖u - v‖) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (W.weight_nonneg i j)
        calc ‖(u - v) i - (u - v) j‖ ≤ ‖(u - v) i‖ + ‖(u - v) j‖ := norm_sub_le _ _
          _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add (norm_le_pi_norm _ i) (norm_le_pi_norm _ j)
          _ = 2 * ‖u - v‖ := by ring
    _ = (2 * ∑ j : V, W.weight i j) * ‖u - v‖ := by rw [← Finset.sum_mul]; ring
    _ ≤ (2 * ∑ k : V, ∑ j : V, W.weight k j) * ‖u - v‖ := by
        have hsum_le : ∑ j : V, W.weight i j ≤ ∑ k : V, ∑ j : V, W.weight k j :=
          Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ W.weight_nonneg k j)
            (Finset.mem_univ i)
        gcongr

end GraphLaplacianAction

/-! ### Existence and Uniqueness for MAS (4.10) and MAS (4.11) -/

section MASTrajectoryWellPosedness

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Multi-agent system (4.10) (`\label{A1}`, `pre9.4.tex:538-548`) for RAP (3.1) on `[0, ∞)`. -/
def IsRAPMASTrajectory [DecidableEq V] (W : WeightedGraphLaplacian V) (f : V → AgentVec n → ℝ)
    (q : V → AgentVec n) (A : ℝ → ℝ) (varrho : ℝ) (x y z u : ℝ → V → AgentVec n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : V,
    HasDerivAt (fun s ↦ x s i)
      (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
    HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
        (varrho / A t) • graphLapApply W (z t) i)) t ∧
    HasDerivAt (fun s ↦ z s i)
      (A t • (graphLapApply W (y t) i - graphLapApply W (z t) i - graphLapApply W (u t) i)) t ∧
    HasDerivAt (fun s ↦ u s i) (A t • (graphLapApply W (y t) i - graphLapApply W (x t) i)) t

theorem isRAPMASTrajectory_def [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A : ℝ → ℝ} {varrho : ℝ}
    {x y z u : ℝ → V → AgentVec n} :
    IsRAPMASTrajectory W f q A varrho x y z u ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        HasDerivAt (fun s ↦ x s i)
          (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
        HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
            (varrho / A t) • graphLapApply W (z t) i)) t ∧
        HasDerivAt (fun s ↦ z s i)
          (A t • (graphLapApply W (y t) i - graphLapApply W (z t) i -
            graphLapApply W (u t) i)) t ∧
        HasDerivAt (fun s ↦ u s i) (A t • (graphLapApply W (y t) i -
          graphLapApply W (x t) i)) t := by
  unfold IsRAPMASTrajectory; rfl

@[simp]
theorem isRAPMASTrajectory_iff [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A : ℝ → ℝ} {varrho : ℝ}
    {x y z u : ℝ → V → AgentVec n} :
    IsRAPMASTrajectory W f q A varrho x y z u ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        HasDerivAt (fun s ↦ x s i)
          (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
        HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
            (varrho / A t) • graphLapApply W (z t) i)) t ∧
        HasDerivAt (fun s ↦ z s i)
          (A t • (graphLapApply W (y t) i - graphLapApply W (z t) i -
            graphLapApply W (u t) i)) t ∧
        HasDerivAt (fun s ↦ u s i) (A t • (graphLapApply W (y t) i - graphLapApply W (x t) i)) t :=
  isRAPMASTrajectory_def

/-- Multi-agent system (4.10) (`\label{A1}`, `pre9.4.tex:538-548`) for RAP (3.1) on `[0, t_p)`. -/
def IsRAPMASTrajectoryOnIco [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (q : V → AgentVec n) (A : ℝ → ℝ) (varrho tp : ℝ)
    (x y z u : ℝ → V → AgentVec n) : Prop :=
  ∀ t ∈ Set.Ico 0 tp, ∀ i : V,
    HasDerivAt (fun s ↦ x s i)
      (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
    HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
        (varrho / A t) • graphLapApply W (z t) i)) t ∧
    HasDerivAt (fun s ↦ z s i)
      (A t • (graphLapApply W (y t) i - graphLapApply W (z t) i - graphLapApply W (u t) i)) t ∧
    HasDerivAt (fun s ↦ u s i) (A t • (graphLapApply W (y t) i - graphLapApply W (x t) i)) t

theorem isRAPMASTrajectoryOnIco_def [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A : ℝ → ℝ} {varrho tp : ℝ}
    {x y z u : ℝ → V → AgentVec n} :
    IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ↔
      ∀ t ∈ Set.Ico 0 tp, ∀ i : V,
        HasDerivAt (fun s ↦ x s i)
          (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
        HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
            (varrho / A t) • graphLapApply W (z t) i)) t ∧
        HasDerivAt (fun s ↦ z s i)
          (A t • (graphLapApply W (y t) i - graphLapApply W (z t) i -
            graphLapApply W (u t) i)) t ∧
        HasDerivAt (fun s ↦ u s i) (A t • (graphLapApply W (y t) i -
          graphLapApply W (x t) i)) t := by
  unfold IsRAPMASTrajectoryOnIco; rfl

@[simp]
theorem isRAPMASTrajectoryOnIco_iff [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A : ℝ → ℝ} {varrho tp : ℝ}
    {x y z u : ℝ → V → AgentVec n} :
    IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ↔
      ∀ t ∈ Set.Ico 0 tp, ∀ i : V,
        HasDerivAt (fun s ↦ x s i)
          (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
        HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
            (varrho / A t) • graphLapApply W (z t) i)) t ∧
        HasDerivAt (fun s ↦ z s i)
          (A t • (graphLapApply W (y t) i - graphLapApply W (z t) i -
            graphLapApply W (u t) i)) t ∧
        HasDerivAt (fun s ↦ u s i) (A t • (graphLapApply W (y t) i - graphLapApply W (x t) i)) t :=
  isRAPMASTrajectoryOnIco_def

/-- Restriction of a global `[0, ∞)` MAS (4.10) trajectory to `[0, t_p)`. -/
theorem IsRAPMASTrajectory.toOnIco [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n} {A : ℝ → ℝ} {varrho : ℝ}
    {x y z u : ℝ → V → AgentVec n} (h : IsRAPMASTrajectory W f q A varrho x y z u) (tp : ℝ) :
    IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u :=
  fun t ht ↦ h t ht.1

private noncomputable def rapField [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (q : V → AgentVec n) (A : ℝ → ℝ) (varrho : ℝ) (t : ℝ)
    (st : (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n)) :
    (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n) :=
  (fun i ↦ -varrho • gradient (f i) (st.1 i) + A t • (st.2.1 i - st.1 i),
   fun i ↦ -A t • graphLapApply W st.2.1 i + A t • (q i - st.1 i) +
     varrho • graphLapApply W st.2.2.1 i,
   fun i ↦ A t • (graphLapApply W st.2.1 i - graphLapApply W st.2.2.1 i -
     graphLapApply W st.2.2.2 i),
   fun i ↦ A t • (graphLapApply W st.2.1 i - graphLapApply W st.1 i))

private lemma continuous_graphLapApply [DecidableEq V] (W : WeightedGraphLaplacian V) :
    Continuous (graphLapApply W : (V → AgentVec n) → (V → AgentVec n)) := by
  obtain ⟨C_L, hCL, hlip⟩ := norm_graphLapApply_sub_le (n := n) W
  exact (LipschitzWith.of_dist_le_mul (K := ⟨C_L, hCL⟩) fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hlip u v).continuous

private lemma continuous_grad_of_isMSmooth {g : AgentVec n → ℝ} {M : ℝ} (hg : IsMSmooth M g) :
    Continuous (gradient g) :=
  hg.continuous_grad

private lemma continuousOn_rapField [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M : ℝ} (hf : ∀ i : V, IsMSmooth M (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} {S : Set ℝ} (hA : ContinuousOn A S) (varrho : ℝ) :
    ContinuousOn (uncurry (rapField W f q A varrho)) (S ×ˢ univ) := by
  have hL := continuous_graphLapApply (n := n) W
  let P := ℝ × ((V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n))
  have hAt : ContinuousOn (fun p : P ↦ A p.1) (S ×ˢ univ) :=
    hA.comp continuousOn_fst fun _ hp ↦ hp.1
  have hx : ContinuousOn (fun p : P ↦ p.2.1) (S ×ˢ univ) :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hy : ContinuousOn (fun p : P ↦ p.2.2.1) (S ×ˢ univ) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn continuousOn_snd
  have hz : ContinuousOn (fun p : P ↦ p.2.2.2.1) (S ×ˢ univ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn continuousOn_snd
  have hu : ContinuousOn (fun p : P ↦ p.2.2.2.2) (S ×ˢ univ) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn continuousOn_snd
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_)
    (ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_)
      (ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_) (continuousOn_pi.mpr fun i ↦ ?_)))
  · exact (((continuous_grad_of_isMSmooth (hf i)).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hx)).const_smul (-varrho)).add
      (hAt.smul (((continuous_apply i).comp_continuousOn hy).sub
      ((continuous_apply i).comp_continuousOn hx)))
  · exact ((hAt.neg.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hy))).add
      (hAt.smul (continuousOn_const.sub ((continuous_apply i).comp_continuousOn hx)))).add
      (((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hz)).const_smul varrho)
  · exact hAt.smul ((((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hy)).sub
      ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hz))).sub
      ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hu)))
  · exact hAt.smul (((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hy)).sub
      ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hx)))

private lemma continuousOn_rapField_of_loc [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} {S : Set ℝ} (hA : ContinuousOn A S) (varrho : ℝ) :
    ContinuousOn (uncurry (rapField W f q A varrho)) (S ×ˢ univ) := by
  have hL := continuous_graphLapApply (n := n) W
  let P := ℝ × ((V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n))
  have hAt : ContinuousOn (fun p : P ↦ A p.1) (S ×ˢ univ) :=
    hA.comp continuousOn_fst fun _ hp ↦ hp.1
  have hx : ContinuousOn (fun p : P ↦ p.2.1) (S ×ˢ univ) :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hy : ContinuousOn (fun p : P ↦ p.2.2.1) (S ×ˢ univ) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn continuousOn_snd
  have hz : ContinuousOn (fun p : P ↦ p.2.2.2.1) (S ×ˢ univ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn continuousOn_snd
  have hu : ContinuousOn (fun p : P ↦ p.2.2.2.2) (S ×ˢ univ) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn continuousOn_snd
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_)
    (ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_)
      (ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_) (continuousOn_pi.mpr fun i ↦ ?_)))
  · exact (((hf_loc i).continuous_grad.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hx)).const_smul (-varrho)).add
      (hAt.smul (((continuous_apply i).comp_continuousOn hy).sub
      ((continuous_apply i).comp_continuousOn hx)))
  · exact ((hAt.neg.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hy))).add
      (hAt.smul (continuousOn_const.sub ((continuous_apply i).comp_continuousOn hx)))).add
      (((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hz)).const_smul varrho)
  · exact hAt.smul ((((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hy)).sub
      ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hz))).sub
      ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hu)))
  · exact hAt.smul (((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hy)).sub
      ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hx)))

private lemma exists_lip_comb4 [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M : ℝ} (hf : ∀ i : V, IsMSmooth M (f i))
    {A : ℝ → ℝ} {T : ℝ} (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ u v : V → AgentVec n, ∀ i : V,
      ‖(-varrho) • (gradient (f i) (u i) - gradient (f i) (v i))‖ ≤ C * ‖u - v‖ ∧
      ‖A t • (u i - v i)‖ ≤ C * ‖u - v‖ ∧
      ‖A t • (graphLapApply W u i - graphLapApply W v i)‖ ≤ C * ‖u - v‖ ∧
      ‖varrho • (graphLapApply W u i - graphLapApply W v i)‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C_A0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨C_L, hCL, hLlip⟩ := norm_graphLapApply_sub_le (n := n) W
  let C_A := max C_A0 0; let M₀ := max M 0
  have hCA : 0 ≤ C_A := le_max_right _ _; have hM₀ : 0 ≤ M₀ := le_max_right _ _
  let C := |varrho| * M₀ + C_A * (1 + C_L) + |varrho| * C_L
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun t ht u v i ↦ ?_⟩
  have hAt : ‖A t‖ ≤ C_A := (hCA0 t ht).trans (le_max_left _ _)
  have hui : ‖u i - v i‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
  have hLi : ‖graphLapApply W u i - graphLapApply W v i‖ ≤ C_L * ‖u - v‖ :=
    (norm_le_pi_norm (graphLapApply W u - graphLapApply W v) i).trans (hLlip u v)
  have hp1 : 0 ≤ |varrho| * M₀ := mul_nonneg (abs_nonneg varrho) hM₀
  have hp2 : 0 ≤ |varrho| * C_L := mul_nonneg (abs_nonneg varrho) hCL
  have hp3 : 0 ≤ C_A * C_L := mul_nonneg hCA hCL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have hgi := ((hf i).lip (u i) (v i)).trans
      (mul_le_mul (le_max_left M 0) hui (norm_nonneg _) hM₀)
    have h1 := mul_le_mul_of_nonneg_left hgi (abs_nonneg varrho)
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]
  · rw [norm_smul]
    have h1 := mul_le_mul hAt hui (norm_nonneg _) hCA
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]
  · rw [norm_smul]
    have h1 := mul_le_mul hAt hLi (norm_nonneg _) hCA
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]
  · rw [norm_smul, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left hLi (abs_nonneg varrho)
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]

private lemma rapField_sub_norm_le [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (q : V → AgentVec n) (A : ℝ → ℝ) (varrho t : ℝ)
    {st₁ st₂ : (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n)}
    {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ i, ‖(-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i))‖ ≤
      C * ‖st₁ - st₂‖)
    (h2x : ∀ i, ‖A t • (st₁.1 i - st₂.1 i)‖ ≤ C * ‖st₁ - st₂‖)
    (h2y : ∀ i, ‖A t • (st₁.2.1 i - st₂.2.1 i)‖ ≤ C * ‖st₁ - st₂‖)
    (h3x : ∀ i, ‖A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)‖ ≤ C * ‖st₁ - st₂‖)
    (h3y : ∀ i, ‖A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i)‖ ≤ C * ‖st₁ - st₂‖)
    (h3z : ∀ i, ‖A t • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i)‖ ≤
      C * ‖st₁ - st₂‖)
    (h3u : ∀ i, ‖A t • (graphLapApply W st₁.2.2.2 i - graphLapApply W st₂.2.2.2 i)‖ ≤
      C * ‖st₁ - st₂‖)
    (h4z : ∀ i, ‖varrho • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i)‖ ≤
      C * ‖st₁ - st₂‖) :
    ‖rapField W f q A varrho t st₁ - rapField W f q A varrho t st₂‖ ≤ 3 * C * ‖st₁ - st₂‖ := by
  have hnn : 0 ≤ 3 * C * ‖st₁ - st₂‖ := by positivity
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
    (max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
      (max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
        ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)))
  · have heq : (rapField W f q A varrho t st₁ - rapField W f q A varrho t st₂).1 i =
        (-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i)) +
          (A t • (st₁.2.1 i - st₂.2.1 i) - A t • (st₁.1 i - st₂.1 i)) := by
      simp only [rapField, Pi.sub_apply, Prod.fst_sub, smul_sub, neg_smul]; module
    have htri : ‖(-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i)) +
        (A t • (st₁.2.1 i - st₂.2.1 i) - A t • (st₁.1 i - st₂.1 i))‖ ≤
        ‖(-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i))‖ +
          ‖A t • (st₁.2.1 i - st₂.2.1 i)‖ + ‖A t • (st₁.1 i - st₂.1 i)‖ := by
      have := norm_add_le ((-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i)))
        (A t • (st₁.2.1 i - st₂.2.1 i) - A t • (st₁.1 i - st₂.1 i))
      have := norm_sub_le (A t • (st₁.2.1 i - st₂.2.1 i)) (A t • (st₁.1 i - st₂.1 i))
      linarith
    rw [heq]; linarith [h1 i, h2y i, h2x i]
  · have heq : (rapField W f q A varrho t st₁ - rapField W f q A varrho t st₂).2.1 i =
        (-A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
            A t • (st₁.1 i - st₂.1 i)) +
          varrho • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i) := by
      simp only [rapField, Pi.sub_apply, Prod.snd_sub, Prod.fst_sub, smul_sub, neg_smul]; module
    have htri : ‖(-A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
        A t • (st₁.1 i - st₂.1 i)) +
        varrho • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i)‖ ≤
        ‖A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i)‖ +
          ‖A t • (st₁.1 i - st₂.1 i)‖ +
          ‖varrho • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i)‖ := by
      have := norm_add_le (-A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
          A t • (st₁.1 i - st₂.1 i))
        (varrho • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i))
      have := norm_sub_le (-A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i))
        (A t • (st₁.1 i - st₂.1 i))
      rw [neg_smul, norm_neg] at *; linarith
    rw [heq]; linarith [h3y i, h2x i, h4z i]
  · have heq : (rapField W f q A varrho t st₁ - rapField W f q A varrho t st₂).2.2.1 i =
        (A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
            A t • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i)) -
          A t • (graphLapApply W st₁.2.2.2 i - graphLapApply W st₂.2.2.2 i) := by
      simp only [rapField, Pi.sub_apply, Prod.snd_sub, Prod.fst_sub, smul_sub]; module
    have htri : ‖(A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
        A t • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i)) -
        A t • (graphLapApply W st₁.2.2.2 i - graphLapApply W st₂.2.2.2 i)‖ ≤
        ‖A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i)‖ +
          ‖A t • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i)‖ +
          ‖A t • (graphLapApply W st₁.2.2.2 i - graphLapApply W st₂.2.2.2 i)‖ := by
      have := norm_sub_le (A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
          A t • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i))
        (A t • (graphLapApply W st₁.2.2.2 i - graphLapApply W st₂.2.2.2 i))
      have := norm_sub_le (A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i))
        (A t • (graphLapApply W st₁.2.2.1 i - graphLapApply W st₂.2.2.1 i))
      linarith
    rw [heq]; linarith [h3y i, h3z i, h3u i]
  · have heq : (rapField W f q A varrho t st₁ - rapField W f q A varrho t st₂).2.2.2 i =
        A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
          A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i) := by
      simp only [rapField, Pi.sub_apply, Prod.snd_sub, smul_sub]; module
    rw [heq]
    calc ‖A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i) -
            A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)‖
        ≤ ‖A t • (graphLapApply W st₁.2.1 i - graphLapApply W st₂.2.1 i)‖ +
            ‖A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)‖ := norm_sub_le _ _
      _ ≤ 3 * C * ‖st₁ - st₂‖ := by
          linarith [h3y i, h3x i, mul_nonneg hC (norm_nonneg (st₁ - st₂))]

private lemma lipschitz_rapField_on_Icc [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M : ℝ} (hf : ∀ i : V, IsMSmooth M (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} {T : ℝ} (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ st₁ st₂,
      ‖rapField W f q A varrho t st₁ - rapField W f q A varrho t st₂‖ ≤ K * ‖st₁ - st₂‖ := by
  obtain ⟨C, hC, hb⟩ := exists_lip_comb4 W hf hA varrho
  refine ⟨3 * C, fun t ht st₁ st₂ ↦ ?_⟩
  have hx : ‖(st₁ - st₂).1‖ ≤ ‖st₁ - st₂‖ := norm_fst_le (st₁ - st₂)
  have hy : ‖(st₁ - st₂).2.1‖ ≤ ‖st₁ - st₂‖ := (norm_fst_le _).trans (norm_snd_le (st₁ - st₂))
  have hz : ‖(st₁ - st₂).2.2.1‖ ≤ ‖st₁ - st₂‖ :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le (st₁ - st₂)))
  have hu : ‖(st₁ - st₂).2.2.2‖ ≤ ‖st₁ - st₂‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (st₁ - st₂)))
  exact rapField_sub_norm_le W f q A varrho t hC
    (fun i ↦ (hb t ht st₁.1 st₂.1 i).1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.1 st₂.1 i).2.1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.2.1 st₂.2.1 i).2.1.trans (mul_le_mul_of_nonneg_left hy hC))
    (fun i ↦ (hb t ht st₁.1 st₂.1 i).2.2.1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.2.1 st₂.2.1 i).2.2.1.trans (mul_le_mul_of_nonneg_left hy hC))
    (fun i ↦ (hb t ht st₁.2.2.1 st₂.2.2.1 i).2.2.1.trans (mul_le_mul_of_nonneg_left hz hC))
    (fun i ↦ (hb t ht st₁.2.2.2 st₂.2.2.2 i).2.2.1.trans (mul_le_mul_of_nonneg_left hu hC))
    (fun i ↦ (hb t ht st₁.2.2.1 st₂.2.2.1 i).2.2.2.trans (mul_le_mul_of_nonneg_left hz hC))

private lemma hasDerivAt_rapField_iff [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (q : V → AgentVec n) (A : ℝ → ℝ) (varrho : ℝ)
    (γ : ℝ → (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n) × (V → AgentVec n))
    {t : ℝ} (hAt : A t ≠ 0) :
    HasDerivAt γ (rapField W f q A varrho t (γ t)) t ↔
    ∀ i : V,
      HasDerivAt (fun s ↦ (γ s).1 i)
        (A t • (-(varrho / A t) • gradient (f i) ((γ t).1 i) + (γ t).2.1 i - (γ t).1 i)) t ∧
      HasDerivAt (fun s ↦ (γ s).2.1 i) (A t • (-graphLapApply W (γ t).2.1 i + q i - (γ t).1 i +
          (varrho / A t) • graphLapApply W (γ t).2.2.1 i)) t ∧
      HasDerivAt (fun s ↦ (γ s).2.2.1 i) (A t • (graphLapApply W (γ t).2.1 i -
          graphLapApply W (γ t).2.2.1 i - graphLapApply W (γ t).2.2.2 i)) t ∧
      HasDerivAt (fun s ↦ (γ s).2.2.2 i)
        (A t • (graphLapApply W (γ t).2.1 i - graphLapApply W (γ t).1 i)) t := by
  have heq1 : ∀ i : V, -varrho • gradient (f i) ((γ t).1 i) + A t • ((γ t).2.1 i - (γ t).1 i) =
      A t • (-(varrho / A t) • gradient (f i) ((γ t).1 i) + (γ t).2.1 i - (γ t).1 i) := fun i ↦ by
    have hmul : A t * -(varrho / A t) = -varrho := by field_simp
    calc -varrho • gradient (f i) ((γ t).1 i) + A t • ((γ t).2.1 i - (γ t).1 i)
        = (A t * -(varrho / A t)) • gradient (f i) ((γ t).1 i) +
            A t • ((γ t).2.1 i - (γ t).1 i) := by rw [hmul]
      _ = A t • (-(varrho / A t) • gradient (f i) ((γ t).1 i) + (γ t).2.1 i - (γ t).1 i) := by
            rw [add_sub_assoc, smul_add, smul_smul]
  have heq2 : ∀ i : V, -A t • graphLapApply W (γ t).2.1 i + A t • (q i - (γ t).1 i) +
      varrho • graphLapApply W (γ t).2.2.1 i = A t • (-graphLapApply W (γ t).2.1 i + q i -
        (γ t).1 i + (varrho / A t) • graphLapApply W (γ t).2.2.1 i) := fun i ↦ by
    calc -A t • graphLapApply W (γ t).2.1 i + A t • (q i - (γ t).1 i) +
            varrho • graphLapApply W (γ t).2.2.1 i
        = -A t • graphLapApply W (γ t).2.1 i + A t • (q i - (γ t).1 i) +
            (A t * (varrho / A t)) • graphLapApply W (γ t).2.2.1 i := by rw [mul_div_cancel₀ _ hAt]
      _ = A t • (-graphLapApply W (γ t).2.1 i + q i -
            (γ t).1 i + (varrho / A t) • graphLapApply W (γ t).2.2.1 i) := by
            rw [smul_add, add_sub_assoc, smul_add, smul_neg, neg_smul, smul_smul]
  constructor
  · intro h i
    refine ⟨?_, ?_, hasDerivAt_pi.mp h.snd.snd.fst i, hasDerivAt_pi.mp h.snd.snd.snd i⟩
    · have h1 := hasDerivAt_pi.mp h.fst i
      change HasDerivAt (fun s ↦ (γ s).1 i)
        (-varrho • gradient (f i) ((γ t).1 i) + A t • ((γ t).2.1 i - (γ t).1 i)) t at h1
      rwa [heq1 i] at h1
    · have h2 := hasDerivAt_pi.mp h.snd.fst i
      change HasDerivAt (fun s ↦ (γ s).2.1 i) (-A t • graphLapApply W (γ t).2.1 i +
        A t • (q i - (γ t).1 i) + varrho • graphLapApply W (γ t).2.2.1 i) t at h2
      rwa [heq2 i] at h2
  · intro h
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).prodMk
      ((hasDerivAt_pi.mpr fun i ↦ ?_).prodMk
        ((hasDerivAt_pi.mpr fun i ↦ (h i).2.2.1).prodMk
          (hasDerivAt_pi.mpr fun i ↦ (h i).2.2.2)))
    · rw [heq1 i]; exact (h i).1
    · rw [heq2 i]; exact (h i).2.1

private lemma rapMASTrajectory_of_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → Prop} (Q : (ℝ → E) → (ℝ → E) → (ℝ → E) → (ℝ → E) → Prop)
    {F : ℝ → E × E × E × E → E × E × E × E} {x0 y0 z0 u0 : E}
    (hiff : ∀ γ : ℝ → E × E × E × E,
      (∀ t, P t → HasDerivAt γ (F t (γ t)) t) ↔
      Q (fun t ↦ (γ t).1) (fun t ↦ (γ t).2.1) (fun t ↦ (γ t).2.2.1) (fun t ↦ (γ t).2.2.2))
    (hode : ∃ γ : ℝ → E × E × E × E, γ 0 = (x0, y0, z0, u0) ∧
      (∀ t, P t → HasDerivAt γ (F t (γ t)) t) ∧
      ∀ γ' : ℝ → E × E × E × E, γ' 0 = (x0, y0, z0, u0) →
        (∀ t, P t → HasDerivAt γ' (F t (γ' t)) t) → ∀ t, P t → γ' t = γ t) :
    ∃ x y z u : ℝ → E, (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧ Q x y z u ∧
      ∀ x' y' z' u' : ℝ → E, (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        Q x' y' z' u' → ∀ t, P t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t := by
  obtain ⟨γ, hγ0, hγ_deriv, hγ_uniq⟩ := hode
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2.1, fun t ↦ (γ t).2.2.1, fun t ↦ (γ t).2.2.2,
    ⟨congrArg Prod.fst hγ0, congrArg (fun p ↦ p.2.1) hγ0,
      congrArg (fun p ↦ p.2.2.1) hγ0, congrArg (fun p ↦ p.2.2.2) hγ0⟩,
    (hiff γ).mp hγ_deriv, fun x' y' z' u' hinit' htraj' t ht ↦ ?_⟩
  have heq := hγ_uniq (fun s ↦ (x' s, y' s, z' s, u' s))
    (by simp [hinit'.1, hinit'.2.1, hinit'.2.2.1, hinit'.2.2.2])
    ((hiff (fun s ↦ (x' s, y' s, z' s, u' s))).mpr htraj') t ht
  exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq,
    congrArg (fun p ↦ p.2.2.1) heq, congrArg (fun p ↦ p.2.2.2) heq⟩

/-- Global `[0, ∞)` existence and uniqueness for the MAS (4.10) initial-value problem. -/
theorem existsUnique_rapMASTrajectory [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M : ℝ} (hf : ∀ i : V, IsMSmooth M (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ici 0))
    (hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0) (varrho : ℝ) (x0 y0 z0 u0 : V → AgentVec n) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧
      ∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectory W f q A varrho x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t :=
  rapMASTrajectory_of_ode (IsRAPMASTrajectory W f q A varrho)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ici (continuousOn_rapField W hf q hA_cont varrho)
      (fun _ _ ↦ lipschitz_rapField_on_Icc W hf q (hA_cont.mono Icc_subset_Ici_self) varrho)
      (x0, y0, z0, u0))

/-- Predefined-time `[0, t_p)` existence and uniqueness for the MAS (4.10) initial-value problem. -/
theorem existsUnique_rapMASTrajectoryOnIco [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M tp : ℝ} (htp : 0 < tp) (hf : ∀ i : V, IsMSmooth M (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ico 0 tp))
    (hA_ne : ∀ t ∈ Ico 0 tp, A t ≠ 0) (varrho : ℝ) (x0 y0 z0 u0 : V → AgentVec n) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ∧
      ∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectoryOnIco W f q A varrho tp x' y' z' u' →
        ∀ t ∈ Ico 0 tp, x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t :=
  rapMASTrajectory_of_ode (IsRAPMASTrajectoryOnIco W f q A varrho tp)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ico htp (continuousOn_rapField W hf q hA_cont varrho)
      (fun _ _ hTtp ↦ lipschitz_rapField_on_Icc W hf q
        (hA_cont.mono (Icc_subset_Ico_right hTtp)) varrho) (x0, y0, z0, u0))

private lemma exists_locLip_comb4 [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    {A : ℝ → ℝ} {T R : ℝ} (hR : 0 ≤ R) (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ u v : V → AgentVec n,
      ‖u‖ ≤ R → ‖v‖ ≤ R → ∀ i : V,
      ‖(-varrho) • (gradient (f i) (u i) - gradient (f i) (v i))‖ ≤ C * ‖u - v‖ ∧
      ‖A t • (u i - v i)‖ ≤ C * ‖u - v‖ ∧
      ‖A t • (graphLapApply W u i - graphLapApply W v i)‖ ≤ C * ‖u - v‖ ∧
      ‖varrho • (graphLapApply W u i - graphLapApply W v i)‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C_A0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨C_L, hCL, hLlip⟩ := norm_graphLapApply_sub_le (n := n) W
  choose K_fn hK0 hKlip using fun i : V ↦ (hf_loc i).bound hR
  let C_A : ℝ := max C_A0 0
  let K_grad : ℝ := ∑ j : V, K_fn j
  have hCA : 0 ≤ C_A := le_max_right _ _
  have hKgrad : 0 ≤ K_grad := Finset.sum_nonneg fun j _ ↦ hK0 j
  let C : ℝ := |varrho| * K_grad + C_A * (1 + C_L) + |varrho| * C_L
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun t ht u v hu hv i ↦ ?_⟩
  have hAt : ‖A t‖ ≤ C_A := (hCA0 t ht).trans (le_max_left _ _)
  have hui : ‖u i - v i‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
  have hLi : ‖graphLapApply W u i - graphLapApply W v i‖ ≤ C_L * ‖u - v‖ :=
    (norm_le_pi_norm (graphLapApply W u - graphLapApply W v) i).trans (hLlip u v)
  have hp1 : 0 ≤ |varrho| * K_grad := mul_nonneg (abs_nonneg varrho) hKgrad
  have hp2 : 0 ≤ |varrho| * C_L := mul_nonneg (abs_nonneg varrho) hCL
  have hp3 : 0 ≤ C_A * C_L := mul_nonneg hCA hCL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have huiR : ‖u i‖ ≤ R := (norm_le_pi_norm u i).trans hu
    have hviR : ‖v i‖ ≤ R := (norm_le_pi_norm v i).trans hv
    have hKi : K_fn i ≤ K_grad :=
      Finset.single_le_sum (fun j _ ↦ hK0 j) (Finset.mem_univ i)
    have hgi : ‖gradient (f i) (u i) - gradient (f i) (v i)‖ ≤ K_grad * ‖u - v‖ :=
      (hKlip i (u i) (v i) huiR hviR).trans
        (mul_le_mul hKi hui (norm_nonneg _) hKgrad)
    have h1 := mul_le_mul_of_nonneg_left hgi (abs_nonneg varrho)
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]
  · rw [norm_smul]
    have h1 := mul_le_mul hAt hui (norm_nonneg _) hCA
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]
  · rw [norm_smul]
    have h1 := mul_le_mul hAt hLi (norm_nonneg _) hCA
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]
  · rw [norm_smul, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left hLi (abs_nonneg varrho)
    dsimp only [C]; nlinarith [norm_nonneg (u - v)]

private lemma locallyLipschitz_rapField_on_Icc [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} {T R : ℝ} (hR : 0 ≤ R)
    (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ st₁ st₂, ‖st₁‖ ≤ R → ‖st₂‖ ≤ R →
      ‖rapField W f q A varrho t st₁ - rapField W f q A varrho t st₂‖ ≤ K * ‖st₁ - st₂‖ := by
  obtain ⟨C, hC, hb⟩ := exists_locLip_comb4 W hf_loc hR hA varrho
  refine ⟨3 * C, fun t ht st₁ st₂ hst₁ hst₂ ↦ ?_⟩
  have hx₁ : ‖st₁.1‖ ≤ R := (norm_fst_le st₁).trans hst₁
  have hx₂ : ‖st₂.1‖ ≤ R := (norm_fst_le st₂).trans hst₂
  have hy₁ : ‖st₁.2.1‖ ≤ R := ((norm_fst_le _).trans (norm_snd_le st₁)).trans hst₁
  have hy₂ : ‖st₂.2.1‖ ≤ R := ((norm_fst_le _).trans (norm_snd_le st₂)).trans hst₂
  have hz₁ : ‖st₁.2.2.1‖ ≤ R :=
    ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le st₁))).trans hst₁
  have hz₂ : ‖st₂.2.2.1‖ ≤ R :=
    ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le st₂))).trans hst₂
  have hu₁ : ‖st₁.2.2.2‖ ≤ R :=
    ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le st₁))).trans hst₁
  have hu₂ : ‖st₂.2.2.2‖ ≤ R :=
    ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le st₂))).trans hst₂
  have hx : ‖(st₁ - st₂).1‖ ≤ ‖st₁ - st₂‖ := norm_fst_le (st₁ - st₂)
  have hy : ‖(st₁ - st₂).2.1‖ ≤ ‖st₁ - st₂‖ := (norm_fst_le _).trans (norm_snd_le (st₁ - st₂))
  have hz : ‖(st₁ - st₂).2.2.1‖ ≤ ‖st₁ - st₂‖ :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le (st₁ - st₂)))
  have hu : ‖(st₁ - st₂).2.2.2‖ ≤ ‖st₁ - st₂‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (st₁ - st₂)))
  exact rapField_sub_norm_le W f q A varrho t hC
    (fun i ↦ (hb t ht st₁.1 st₂.1 hx₁ hx₂ i).1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.1 st₂.1 hx₁ hx₂ i).2.1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.2.1 st₂.2.1 hy₁ hy₂ i).2.1.trans (mul_le_mul_of_nonneg_left hy hC))
    (fun i ↦ (hb t ht st₁.1 st₂.1 hx₁ hx₂ i).2.2.1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.2.1 st₂.2.1 hy₁ hy₂ i).2.2.1.trans (mul_le_mul_of_nonneg_left hy hC))
    (fun i ↦ (hb t ht st₁.2.2.1 st₂.2.2.1 hz₁ hz₂ i).2.2.1.trans (mul_le_mul_of_nonneg_left hz hC))
    (fun i ↦ (hb t ht st₁.2.2.2 st₂.2.2.2 hu₁ hu₂ i).2.2.1.trans (mul_le_mul_of_nonneg_left hu hC))
    (fun i ↦ (hb t ht st₁.2.2.1 st₂.2.2.1 hz₁ hz₂ i).2.2.2.trans (mul_le_mul_of_nonneg_left hz hC))

private lemma graphLapApply_zero [DecidableEq V] (W : WeightedGraphLaplacian V) :
    graphLapApply W (0 : V → AgentVec n) = 0 := by
  funext i
  simp [graphLapApply_apply]

private lemma norm_graphLapApply_apply_le [DecidableEq V] (W : WeightedGraphLaplacian V)
    {C_L : ℝ} (hLlip : ∀ u v : V → AgentVec n,
      ‖graphLapApply W u - graphLapApply W v‖ ≤ C_L * ‖u - v‖)
    (v : V → AgentVec n) (i : V) :
    ‖graphLapApply W v i‖ ≤ C_L * ‖v‖ := by
  have hsub : (graphLapApply W v - graphLapApply W (0 : V → AgentVec n)) i =
      graphLapApply W v i := by
    simp [graphLapApply_zero]
  rw [← hsub]
  exact (norm_le_pi_norm _ i).trans (by simpa only [sub_zero] using hLlip v 0)

private lemma norm_gradient_le_of_isGenSmooth {f : V → AgentVec n → ℝ} {M Mtilde : ℝ}
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (i : V) (w : AgentVec n) :
    ‖gradient (f i) w‖ ≤ max M 0 * ‖w‖ + max Mtilde 0 + ∑ j : V, ‖gradient (f j) 0‖ := by
  have hG : ‖gradient (f i) 0‖ ≤ ∑ j : V, ‖gradient (f j) 0‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (gradient (f j) 0)) (Finset.mem_univ i)
  calc ‖gradient (f i) w‖
      = ‖(gradient (f i) w - gradient (f i) 0) + gradient (f i) 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradient (f i) w - gradient (f i) 0‖ + ‖gradient (f i) 0‖ := norm_add_le _ _
    _ ≤ (M * ‖w - 0‖ + Mtilde) + ‖gradient (f i) 0‖ := add_le_add ((hf i).lip w 0) le_rfl
    _ = M * ‖w‖ + Mtilde + ‖gradient (f i) 0‖ := by rw [sub_zero]
    _ ≤ max M 0 * ‖w‖ + max Mtilde 0 + ∑ j : V, ‖gradient (f j) 0‖ := by
        gcongr
        · exact le_max_left M 0
        · exact le_max_left Mtilde 0

private lemma linearGrowth_rapField_on_Icc [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M Mtilde : ℝ} (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} {T : ℝ} (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ t ∈ Icc 0 T, ∀ st,
      ‖rapField W f q A varrho t st‖ ≤ a * ‖st‖ + b := by
  obtain ⟨C_A0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨C_L, hCL, hLlip⟩ := norm_graphLapApply_sub_le (n := n) W
  let C_A : ℝ := max C_A0 0
  let M₀ : ℝ := max M 0
  let Mt₀ : ℝ := max Mtilde 0
  let G₀ : ℝ := ∑ j : V, ‖gradient (f j) 0‖
  let Q₀ : ℝ := ∑ j : V, ‖q j‖
  have hCA : 0 ≤ C_A := le_max_right _ _
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hMt₀ : 0 ≤ Mt₀ := le_max_right _ _
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hQ₀ : 0 ≤ Q₀ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  let a : ℝ := |varrho| * M₀ + C_A * (2 + 3 * C_L) + |varrho| * C_L
  let b : ℝ := |varrho| * (Mt₀ + G₀) + C_A * Q₀
  refine ⟨a, b, by positivity, by positivity, fun t ht st ↦ ?_⟩
  have hAt : ‖A t‖ ≤ C_A := (hCA0 t ht).trans (le_max_left _ _)
  have hx : ‖st.1‖ ≤ ‖st‖ := norm_fst_le st
  have hy : ‖st.2.1‖ ≤ ‖st‖ := (norm_fst_le _).trans (norm_snd_le st)
  have hz : ‖st.2.2.1‖ ≤ ‖st‖ := (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le st))
  have hu : ‖st.2.2.2‖ ≤ ‖st‖ := (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le st))
  have hLv : ∀ v : V → AgentVec n, ∀ i : V, ‖graphLapApply W v i‖ ≤ C_L * ‖v‖ :=
    norm_graphLapApply_apply_le W hLlip
  have hp1 : 0 ≤ |varrho| * M₀ := mul_nonneg (abs_nonneg varrho) hM₀
  have hp2 : 0 ≤ |varrho| * C_L := mul_nonneg (abs_nonneg varrho) hCL
  have hp3 : 0 ≤ C_A * C_L := mul_nonneg hCA hCL
  have hp4 : 0 ≤ C_A * Q₀ := mul_nonneg hCA hQ₀
  have hp5 : 0 ≤ |varrho| * (Mt₀ + G₀) := mul_nonneg (abs_nonneg varrho) (add_nonneg hMt₀ hG₀)
  have hnn : 0 ≤ a * ‖st‖ + b := by positivity
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
    (max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
      (max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
        ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)))
  · have hxi : ‖st.1 i‖ ≤ ‖st‖ := (norm_le_pi_norm st.1 i).trans hx
    have hyi : ‖st.2.1 i‖ ≤ ‖st‖ := (norm_le_pi_norm st.2.1 i).trans hy
    have hg1 : ‖gradient (f i) (st.1 i)‖ ≤ M₀ * ‖st‖ + Mt₀ + G₀ :=
      (norm_gradient_le_of_isGenSmooth hf i (st.1 i)).trans (by gcongr)
    have h1 : ‖(-varrho) • gradient (f i) (st.1 i)‖ ≤ |varrho| * (M₀ * ‖st‖ + Mt₀ + G₀) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left hg1 (abs_nonneg varrho)
    have h2 : ‖A t • (st.2.1 i - st.1 i)‖ ≤ C_A * (‖st‖ + ‖st‖) := by
      rw [norm_smul]
      exact mul_le_mul hAt ((norm_sub_le _ _).trans (add_le_add hyi hxi)) (norm_nonneg _) hCA
    have htri : ‖(-varrho) • gradient (f i) (st.1 i) + A t • (st.2.1 i - st.1 i)‖ ≤
        ‖(-varrho) • gradient (f i) (st.1 i)‖ + ‖A t • (st.2.1 i - st.1 i)‖ :=
      norm_add_le _ _
    dsimp only [rapField, a, b]
    nlinarith [norm_nonneg st]
  · have hxi : ‖st.1 i‖ ≤ ‖st‖ := (norm_le_pi_norm st.1 i).trans hx
    have hqi : ‖q i‖ ≤ Q₀ := Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hLy : ‖graphLapApply W st.2.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.2.1 i).trans (mul_le_mul_of_nonneg_left hy hCL)
    have hLz : ‖graphLapApply W st.2.2.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.2.2.1 i).trans (mul_le_mul_of_nonneg_left hz hCL)
    have h1 : ‖-A t • graphLapApply W st.2.1 i‖ ≤ C_A * (C_L * ‖st‖) := by
      rw [neg_smul, norm_neg, norm_smul]
      exact mul_le_mul hAt hLy (norm_nonneg _) hCA
    have h2 : ‖A t • (q i - st.1 i)‖ ≤ C_A * (Q₀ + ‖st‖) := by
      rw [norm_smul]
      exact mul_le_mul hAt ((norm_sub_le _ _).trans (add_le_add hqi hxi)) (norm_nonneg _) hCA
    have h3 : ‖varrho • graphLapApply W st.2.2.1 i‖ ≤ |varrho| * (C_L * ‖st‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hLz (abs_nonneg varrho)
    have htri : ‖-A t • graphLapApply W st.2.1 i + A t • (q i - st.1 i) +
        varrho • graphLapApply W st.2.2.1 i‖ ≤
        ‖-A t • graphLapApply W st.2.1 i‖ + ‖A t • (q i - st.1 i)‖ +
          ‖varrho • graphLapApply W st.2.2.1 i‖ := by
      have := norm_add_le (-A t • graphLapApply W st.2.1 i + A t • (q i - st.1 i))
        (varrho • graphLapApply W st.2.2.1 i)
      have := norm_add_le (-A t • graphLapApply W st.2.1 i) (A t • (q i - st.1 i))
      linarith
    dsimp only [rapField, a, b]
    nlinarith [norm_nonneg st]
  · have hLy : ‖graphLapApply W st.2.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.2.1 i).trans (mul_le_mul_of_nonneg_left hy hCL)
    have hLz : ‖graphLapApply W st.2.2.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.2.2.1 i).trans (mul_le_mul_of_nonneg_left hz hCL)
    have hLu : ‖graphLapApply W st.2.2.2 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.2.2.2 i).trans (mul_le_mul_of_nonneg_left hu hCL)
    have h1 : ‖A t • (graphLapApply W st.2.1 i - graphLapApply W st.2.2.1 i -
        graphLapApply W st.2.2.2 i)‖ ≤ C_A * (C_L * ‖st‖ + C_L * ‖st‖ + C_L * ‖st‖) := by
      rw [norm_smul]
      refine mul_le_mul hAt ?_ (norm_nonneg _) hCA
      have := norm_sub_le (graphLapApply W st.2.1 i - graphLapApply W st.2.2.1 i)
        (graphLapApply W st.2.2.2 i)
      have := norm_sub_le (graphLapApply W st.2.1 i) (graphLapApply W st.2.2.1 i)
      linarith
    dsimp only [rapField, a, b]
    nlinarith [norm_nonneg st]
  · have hLy : ‖graphLapApply W st.2.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.2.1 i).trans (mul_le_mul_of_nonneg_left hy hCL)
    have hLx : ‖graphLapApply W st.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.1 i).trans (mul_le_mul_of_nonneg_left hx hCL)
    have h1 : ‖A t • (graphLapApply W st.2.1 i - graphLapApply W st.1 i)‖ ≤
        C_A * (C_L * ‖st‖ + C_L * ‖st‖) := by
      rw [norm_smul]
      exact mul_le_mul hAt ((norm_sub_le _ _).trans (add_le_add hLy hLx)) (norm_nonneg _) hCA
    dsimp only [rapField, a, b]
    nlinarith [norm_nonneg st]

/-- Global `[0, ∞)` existence and uniqueness for the MAS (4.10) initial-value problem with
generalized-smooth objectives having locally Lipschitz gradients. -/
theorem existsUnique_rapMASTrajectory_of_genSmooth [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M Mtilde : ℝ}
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ici 0))
    (hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0) (varrho : ℝ) (x0 y0 z0 u0 : V → AgentVec n) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧
      ∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectory W f q A varrho x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t :=
  rapMASTrajectory_of_ode (IsRAPMASTrajectory W f q A varrho)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ici_of_locallyLipschitz_linearGrowth
      (continuousOn_rapField_of_loc W hf_loc q hA_cont varrho)
      (fun _ _ _ hR ↦ locallyLipschitz_rapField_on_Icc W hf_loc q hR
        (hA_cont.mono Icc_subset_Ici_self) varrho)
      (fun _ _ ↦ linearGrowth_rapField_on_Icc W hf q
        (hA_cont.mono Icc_subset_Ici_self) varrho)
      (x0, y0, z0, u0))

/-- Predefined-time `[0, t_p)` existence and uniqueness for the MAS (4.10) initial-value problem
with generalized-smooth objectives having locally Lipschitz gradients. -/
theorem existsUnique_rapMASTrajectoryOnIco_of_genSmooth [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {M Mtilde tp : ℝ} (htp : 0 < tp)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (q : V → AgentVec n) {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ico 0 tp))
    (hA_ne : ∀ t ∈ Ico 0 tp, A t ≠ 0) (varrho : ℝ) (x0 y0 z0 u0 : V → AgentVec n) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ∧
      ∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectoryOnIco W f q A varrho tp x' y' z' u' →
        ∀ t ∈ Ico 0 tp, x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t :=
  rapMASTrajectory_of_ode (IsRAPMASTrajectoryOnIco W f q A varrho tp)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_rapField_iff W f q A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ico_of_locallyLipschitz_linearGrowth htp
      (continuousOn_rapField_of_loc W hf_loc q hA_cont varrho)
      (fun _ _ _ hTtp hR ↦ locallyLipschitz_rapField_on_Icc W hf_loc q hR
        (hA_cont.mono (Icc_subset_Ico_right hTtp)) varrho)
      (fun _ _ hTtp ↦ linearGrowth_rapField_on_Icc W hf q
        (hA_cont.mono (Icc_subset_Ico_right hTtp)) varrho)
      (x0, y0, z0, u0))

/-- Multi-agent system (4.11) (`\label{A2}`, `pre9.4.tex:550-556, 828`) for consensus (3.2) on
`[0, ∞)`. -/
def IsConsensusMASTrajectory [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (A : ℝ → ℝ) (varrho : ℝ) (x w : ℝ → V → AgentVec n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : V, HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
    HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t

theorem isConsensusMASTrajectory_def [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho : ℝ} {x w : ℝ → V → AgentVec n} :
    IsConsensusMASTrajectory W f A varrho x w ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V, HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t := by
  unfold IsConsensusMASTrajectory; rfl

@[simp]
theorem isConsensusMASTrajectory_iff [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho : ℝ} {x w : ℝ → V → AgentVec n} :
    IsConsensusMASTrajectory W f A varrho x w ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V, HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t :=
  isConsensusMASTrajectory_def

/-- Multi-agent system (4.11) (`\label{A2}`, `pre9.4.tex:550-556, 828`) for consensus (3.2) on
`[0, t_p)`. -/
def IsConsensusMASTrajectoryOnIco [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (A : ℝ → ℝ) (varrho tp : ℝ) (x w : ℝ → V → AgentVec n) : Prop :=
  ∀ t ∈ Set.Ico 0 tp, ∀ i : V, HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
    HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t

theorem isConsensusMASTrajectoryOnIco_def [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho tp : ℝ} {x w : ℝ → V → AgentVec n} :
    IsConsensusMASTrajectoryOnIco W f A varrho tp x w ↔
      ∀ t ∈ Set.Ico 0 tp, ∀ i : V, HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t := by
  unfold IsConsensusMASTrajectoryOnIco; rfl

@[simp]
theorem isConsensusMASTrajectoryOnIco_iff [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho tp : ℝ} {x w : ℝ → V → AgentVec n} :
    IsConsensusMASTrajectoryOnIco W f A varrho tp x w ↔
      ∀ t ∈ Set.Ico 0 tp, ∀ i : V, HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t :=
  isConsensusMASTrajectoryOnIco_def

/-- Restriction of a global `[0, ∞)` MAS (4.11) trajectory to `[0, t_p)`. -/
theorem IsConsensusMASTrajectory.toOnIco [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho : ℝ} {x w : ℝ → V → AgentVec n}
    (h : IsConsensusMASTrajectory W f A varrho x w) (tp : ℝ) :
    IsConsensusMASTrajectoryOnIco W f A varrho tp x w :=
  fun t ht ↦ h t ht.1

private noncomputable def consensusField [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (A : ℝ → ℝ) (varrho : ℝ) (t : ℝ)
    (st : (V → AgentVec n) × (V → AgentVec n)) : (V → AgentVec n) × (V → AgentVec n) :=
  (fun i ↦ -varrho • gradient (f i) (st.1 i) - A t • graphLapApply W st.1 i -
     A t • graphLapApply W st.2 i,
   fun i ↦ A t • graphLapApply W st.1 i)

private lemma continuousOn_consensusField [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M : ℝ} (hf : ∀ i : V, IsMSmooth M (f i))
    {A : ℝ → ℝ} {S : Set ℝ} (hA : ContinuousOn A S) (varrho : ℝ) :
    ContinuousOn (uncurry (consensusField W f A varrho)) (S ×ˢ univ) := by
  have hL := continuous_graphLapApply (n := n) W
  let P := ℝ × ((V → AgentVec n) × (V → AgentVec n))
  have hAt : ContinuousOn (fun p : P ↦ A p.1) (S ×ˢ univ) :=
    hA.comp continuousOn_fst fun _ hp ↦ hp.1
  have hx : ContinuousOn (fun p : P ↦ p.2.1) (S ×ˢ univ) :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hw : ContinuousOn (fun p : P ↦ p.2.2) (S ×ˢ univ) :=
    continuous_snd.comp_continuousOn continuousOn_snd
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_) (continuousOn_pi.mpr fun i ↦ ?_)
  · exact ((((continuous_grad_of_isMSmooth (hf i)).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hx)).const_smul (-varrho)).sub
      (hAt.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hx)))).sub
      (hAt.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hw)))
  · exact hAt.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hx))

private lemma continuousOn_consensusField_of_loc [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ}
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    {A : ℝ → ℝ} {S : Set ℝ} (hA : ContinuousOn A S) (varrho : ℝ) :
    ContinuousOn (uncurry (consensusField W f A varrho)) (S ×ˢ univ) := by
  have hL := continuous_graphLapApply (n := n) W
  let P := ℝ × ((V → AgentVec n) × (V → AgentVec n))
  have hAt : ContinuousOn (fun p : P ↦ A p.1) (S ×ˢ univ) :=
    hA.comp continuousOn_fst fun _ hp ↦ hp.1
  have hx : ContinuousOn (fun p : P ↦ p.2.1) (S ×ˢ univ) :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hw : ContinuousOn (fun p : P ↦ p.2.2) (S ×ˢ univ) :=
    continuous_snd.comp_continuousOn continuousOn_snd
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_) (continuousOn_pi.mpr fun i ↦ ?_)
  · exact ((((hf_loc i).continuous_grad.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hx)).const_smul (-varrho)).sub
      (hAt.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hx)))).sub
      (hAt.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hw)))
  · exact hAt.smul ((continuous_apply i).comp_continuousOn (hL.comp_continuousOn hx))

private lemma consensusField_sub_norm_le [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (A : ℝ → ℝ) (varrho t : ℝ)
    {st₁ st₂ : (V → AgentVec n) × (V → AgentVec n)} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ i, ‖(-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i))‖ ≤
      C * ‖st₁ - st₂‖)
    (h2x : ∀ i, ‖A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)‖ ≤ C * ‖st₁ - st₂‖)
    (h2w : ∀ i, ‖A t • (graphLapApply W st₁.2 i - graphLapApply W st₂.2 i)‖ ≤ C * ‖st₁ - st₂‖) :
    ‖consensusField W f A varrho t st₁ - consensusField W f A varrho t st₂‖ ≤
      3 * C * ‖st₁ - st₂‖ := by
  have hnn : 0 ≤ 3 * C * ‖st₁ - st₂‖ := by positivity
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
  · have heq : (consensusField W f A varrho t st₁ - consensusField W f A varrho t st₂).1 i =
        ((-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i)) -
            A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)) -
          A t • (graphLapApply W st₁.2 i - graphLapApply W st₂.2 i) := by
      simp only [consensusField, Pi.sub_apply, Prod.fst_sub, smul_sub, neg_smul]; module
    have htri : ‖((-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i)) -
        A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)) -
        A t • (graphLapApply W st₁.2 i - graphLapApply W st₂.2 i)‖ ≤
        ‖(-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i))‖ +
          ‖A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)‖ +
          ‖A t • (graphLapApply W st₁.2 i - graphLapApply W st₂.2 i)‖ := by
      have := norm_sub_le ((-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i)) -
          A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i))
        (A t • (graphLapApply W st₁.2 i - graphLapApply W st₂.2 i))
      have := norm_sub_le ((-varrho) • (gradient (f i) (st₁.1 i) - gradient (f i) (st₂.1 i)))
        (A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i))
      linarith
    rw [heq]; linarith [h1 i, h2x i, h2w i]
  · calc _ = ‖A t • (graphLapApply W st₁.1 i - graphLapApply W st₂.1 i)‖ := by
          simp only [consensusField, Pi.sub_apply, Prod.snd_sub, smul_sub]
      _ ≤ 3 * C * ‖st₁ - st₂‖ := by linarith [h2x i, mul_nonneg hC (norm_nonneg (st₁ - st₂))]

private lemma lipschitz_consensusField_on_Icc [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M : ℝ} (hf : ∀ i : V, IsMSmooth M (f i))
    {A : ℝ → ℝ} {T : ℝ} (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ st₁ st₂,
      ‖consensusField W f A varrho t st₁ - consensusField W f A varrho t st₂‖ ≤
        K * ‖st₁ - st₂‖ := by
  obtain ⟨C, hC, hb⟩ := exists_lip_comb4 W hf hA varrho
  refine ⟨3 * C, fun t ht st₁ st₂ ↦ ?_⟩
  have hx : ‖(st₁ - st₂).1‖ ≤ ‖st₁ - st₂‖ := norm_fst_le (st₁ - st₂)
  have hw : ‖(st₁ - st₂).2‖ ≤ ‖st₁ - st₂‖ := norm_snd_le (st₁ - st₂)
  exact consensusField_sub_norm_le W f A varrho t hC
    (fun i ↦ (hb t ht st₁.1 st₂.1 i).1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.1 st₂.1 i).2.2.1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.2 st₂.2 i).2.2.1.trans (mul_le_mul_of_nonneg_left hw hC))

private lemma hasDerivAt_consensusField_iff [DecidableEq V] (W : WeightedGraphLaplacian V)
    (f : V → AgentVec n → ℝ) (A : ℝ → ℝ) (varrho : ℝ)
    (γ : ℝ → (V → AgentVec n) × (V → AgentVec n)) {t : ℝ} (hAt : A t ≠ 0) :
    HasDerivAt γ (consensusField W f A varrho t (γ t)) t ↔
    ∀ i : V, HasDerivAt (fun s ↦ (γ s).1 i) (A t • (-(varrho / A t) •
          gradient (f i) ((γ t).1 i) - graphLapApply W (γ t).1 i - graphLapApply W (γ t).2 i)) t ∧
      HasDerivAt (fun s ↦ (γ s).2 i) (A t • graphLapApply W (γ t).1 i) t := by
  have heq : ∀ i : V, -varrho • gradient (f i) ((γ t).1 i) - A t • graphLapApply W (γ t).1 i -
      A t • graphLapApply W (γ t).2 i = A t • (-(varrho / A t) •
        gradient (f i) ((γ t).1 i) - graphLapApply W (γ t).1 i - graphLapApply W (γ t).2 i) :=
    fun i ↦ by
      rw [smul_sub, smul_sub, smul_smul, show A t * -(varrho / A t) = -varrho by field_simp]
  constructor
  · intro h i
    refine ⟨?_, hasDerivAt_pi.mp h.snd i⟩
    have h1 := hasDerivAt_pi.mp h.fst i
    change HasDerivAt (fun s ↦ (γ s).1 i) (-varrho • gradient (f i) ((γ t).1 i) -
      A t • graphLapApply W (γ t).1 i - A t • graphLapApply W (γ t).2 i) t at h1
    rwa [heq i] at h1
  · intro h
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).prodMk (hasDerivAt_pi.mpr fun i ↦ (h i).2)
    rw [heq i]; exact (h i).1

private lemma consensusMASTrajectory_of_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → Prop} (Q : (ℝ → E) → (ℝ → E) → Prop) {F : ℝ → E × E → E × E} {x0 w0 : E}
    (hiff : ∀ γ : ℝ → E × E, (∀ t, P t → HasDerivAt γ (F t (γ t)) t) ↔
      Q (fun t ↦ (γ t).1) (fun t ↦ (γ t).2))
    (hode : ∃ γ : ℝ → E × E, γ 0 = (x0, w0) ∧ (∀ t, P t → HasDerivAt γ (F t (γ t)) t) ∧
      ∀ γ' : ℝ → E × E, γ' 0 = (x0, w0) →
        (∀ t, P t → HasDerivAt γ' (F t (γ' t)) t) → ∀ t, P t → γ' t = γ t) :
    ∃ x w : ℝ → E, (x 0 = x0 ∧ w 0 = w0) ∧ Q x w ∧
      ∀ x' w' : ℝ → E, (x' 0 = x0 ∧ w' 0 = w0) → Q x' w' →
        ∀ t, P t → x' t = x t ∧ w' t = w t := by
  obtain ⟨γ, hγ0, hγ_deriv, hγ_uniq⟩ := hode
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2, ⟨congrArg Prod.fst hγ0, congrArg Prod.snd hγ0⟩,
    (hiff γ).mp hγ_deriv, fun x' w' hinit' htraj' t ht ↦ ?_⟩
  have heq := hγ_uniq (fun s ↦ (x' s, w' s)) (by simp [hinit'.1, hinit'.2])
    ((hiff (fun s ↦ (x' s, w' s))).mpr htraj') t ht
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Global `[0, ∞)` existence and uniqueness for the MAS (4.11) initial-value problem. -/
theorem existsUnique_consensusMASTrajectory [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M : ℝ} (hf : ∀ i : V, IsMSmooth M (f i))
    {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ici 0)) (hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0)
    (varrho : ℝ) (x0 w0 : V → AgentVec n) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      ∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t :=
  consensusMASTrajectory_of_ode (IsConsensusMASTrajectory W f A varrho)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ici (continuousOn_consensusField W hf hA_cont varrho)
      (fun _ _ ↦ lipschitz_consensusField_on_Icc W hf (hA_cont.mono Icc_subset_Ici_self) varrho)
      (x0, w0))

/-- Predefined-time `[0, t_p)` existence and uniqueness for the MAS (4.11) initial-value problem. -/
theorem existsUnique_consensusMASTrajectoryOnIco [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {M tp : ℝ} (htp : 0 < tp) (hf : ∀ i : V, IsMSmooth M (f i))
    {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ico 0 tp)) (hA_ne : ∀ t ∈ Ico 0 tp, A t ≠ 0)
    (varrho : ℝ) (x0 w0 : V → AgentVec n) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
      ∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
        ∀ t ∈ Ico 0 tp, x' t = x t ∧ w' t = w t :=
  consensusMASTrajectory_of_ode (IsConsensusMASTrajectoryOnIco W f A varrho tp)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ico htp (continuousOn_consensusField W hf hA_cont varrho)
      (fun _ _ hTtp ↦ lipschitz_consensusField_on_Icc W hf
        (hA_cont.mono (Icc_subset_Ico_right hTtp)) varrho) (x0, w0))

private lemma locallyLipschitz_consensusField_on_Icc [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ}
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    {A : ℝ → ℝ} {T R : ℝ} (hR : 0 ≤ R) (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ st₁ st₂, ‖st₁‖ ≤ R → ‖st₂‖ ≤ R →
      ‖consensusField W f A varrho t st₁ - consensusField W f A varrho t st₂‖ ≤
        K * ‖st₁ - st₂‖ := by
  obtain ⟨C, hC, hb⟩ := exists_locLip_comb4 W hf_loc hR hA varrho
  refine ⟨3 * C, fun t ht st₁ st₂ hst₁ hst₂ ↦ ?_⟩
  have hx₁ : ‖st₁.1‖ ≤ R := (norm_fst_le st₁).trans hst₁
  have hx₂ : ‖st₂.1‖ ≤ R := (norm_fst_le st₂).trans hst₂
  have hw₁ : ‖st₁.2‖ ≤ R := (norm_snd_le st₁).trans hst₁
  have hw₂ : ‖st₂.2‖ ≤ R := (norm_snd_le st₂).trans hst₂
  have hx : ‖(st₁ - st₂).1‖ ≤ ‖st₁ - st₂‖ := norm_fst_le (st₁ - st₂)
  have hw : ‖(st₁ - st₂).2‖ ≤ ‖st₁ - st₂‖ := norm_snd_le (st₁ - st₂)
  exact consensusField_sub_norm_le W f A varrho t hC
    (fun i ↦ (hb t ht st₁.1 st₂.1 hx₁ hx₂ i).1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.1 st₂.1 hx₁ hx₂ i).2.2.1.trans (mul_le_mul_of_nonneg_left hx hC))
    (fun i ↦ (hb t ht st₁.2 st₂.2 hw₁ hw₂ i).2.2.1.trans (mul_le_mul_of_nonneg_left hw hC))

private lemma linearGrowth_consensusField_on_Icc [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {M Mtilde : ℝ}
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) {A : ℝ → ℝ} {T : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (varrho : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ t ∈ Icc 0 T, ∀ st,
      ‖consensusField W f A varrho t st‖ ≤ a * ‖st‖ + b := by
  obtain ⟨C_A0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨C_L, hCL, hLlip⟩ := norm_graphLapApply_sub_le (n := n) W
  let C_A : ℝ := max C_A0 0
  let M₀ : ℝ := max M 0
  let Mt₀ : ℝ := max Mtilde 0
  let G₀ : ℝ := ∑ j : V, ‖gradient (f j) 0‖
  have hCA : 0 ≤ C_A := le_max_right _ _
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hMt₀ : 0 ≤ Mt₀ := le_max_right _ _
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  let a : ℝ := |varrho| * M₀ + 2 * C_A * C_L
  let b : ℝ := |varrho| * (Mt₀ + G₀)
  refine ⟨a, b, by positivity, by positivity, fun t ht st ↦ ?_⟩
  have hAt : ‖A t‖ ≤ C_A := (hCA0 t ht).trans (le_max_left _ _)
  have hx : ‖st.1‖ ≤ ‖st‖ := norm_fst_le st
  have hw : ‖st.2‖ ≤ ‖st‖ := norm_snd_le st
  have hLv : ∀ v : V → AgentVec n, ∀ i : V, ‖graphLapApply W v i‖ ≤ C_L * ‖v‖ :=
    norm_graphLapApply_apply_le W hLlip
  have hp1 : 0 ≤ |varrho| * M₀ := mul_nonneg (abs_nonneg varrho) hM₀
  have hp2 : 0 ≤ C_A * C_L := mul_nonneg hCA hCL
  have hp3 : 0 ≤ |varrho| * (Mt₀ + G₀) := mul_nonneg (abs_nonneg varrho) (add_nonneg hMt₀ hG₀)
  have hnn : 0 ≤ a * ‖st‖ + b := by positivity
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
  · have hg1 : ‖gradient (f i) (st.1 i)‖ ≤ M₀ * ‖st‖ + Mt₀ + G₀ :=
      (norm_gradient_le_of_isGenSmooth hf i (st.1 i)).trans
        (by gcongr; exact (norm_le_pi_norm st.1 i).trans hx)
    have hLx : ‖graphLapApply W st.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.1 i).trans (mul_le_mul_of_nonneg_left hx hCL)
    have hLw : ‖graphLapApply W st.2 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.2 i).trans (mul_le_mul_of_nonneg_left hw hCL)
    have h1 : ‖-varrho • gradient (f i) (st.1 i)‖ ≤ |varrho| * (M₀ * ‖st‖ + Mt₀ + G₀) := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hg1 (abs_nonneg varrho)
    have h2 : ‖A t • graphLapApply W st.1 i‖ ≤ C_A * (C_L * ‖st‖) := by
      rw [norm_smul]
      exact mul_le_mul hAt hLx (norm_nonneg _) hCA
    have h3 : ‖A t • graphLapApply W st.2 i‖ ≤ C_A * (C_L * ‖st‖) := by
      rw [norm_smul]
      exact mul_le_mul hAt hLw (norm_nonneg _) hCA
    have htri : ‖-varrho • gradient (f i) (st.1 i) - A t • graphLapApply W st.1 i -
        A t • graphLapApply W st.2 i‖ ≤
        ‖-varrho • gradient (f i) (st.1 i)‖ + ‖A t • graphLapApply W st.1 i‖ +
          ‖A t • graphLapApply W st.2 i‖ := by
      have := norm_sub_le (-varrho • gradient (f i) (st.1 i) - A t • graphLapApply W st.1 i)
        (A t • graphLapApply W st.2 i)
      have := norm_sub_le (-varrho • gradient (f i) (st.1 i)) (A t • graphLapApply W st.1 i)
      linarith
    dsimp only [consensusField, a, b]
    nlinarith [norm_nonneg st]
  · have hLx : ‖graphLapApply W st.1 i‖ ≤ C_L * ‖st‖ :=
      (hLv st.1 i).trans (mul_le_mul_of_nonneg_left hx hCL)
    have h1 : ‖A t • graphLapApply W st.1 i‖ ≤ C_A * (C_L * ‖st‖) := by
      rw [norm_smul]
      exact mul_le_mul hAt hLx (norm_nonneg _) hCA
    dsimp only [consensusField, a, b]
    nlinarith [norm_nonneg st]

/-- Global `[0, ∞)` existence and uniqueness for the MAS (4.11) initial-value problem with
generalized-smooth objectives having locally Lipschitz gradients. -/
theorem existsUnique_consensusMASTrajectory_of_genSmooth [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {M Mtilde : ℝ}
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ici 0)) (hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0)
    (varrho : ℝ) (x0 w0 : V → AgentVec n) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      ∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t :=
  consensusMASTrajectory_of_ode (IsConsensusMASTrajectory W f A varrho)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ici_of_locallyLipschitz_linearGrowth
      (continuousOn_consensusField_of_loc W hf_loc hA_cont varrho)
      (fun _ _ _ hR ↦ locallyLipschitz_consensusField_on_Icc W hf_loc hR
        (hA_cont.mono Icc_subset_Ici_self) varrho)
      (fun _ _ ↦ linearGrowth_consensusField_on_Icc W hf
        (hA_cont.mono Icc_subset_Ici_self) varrho)
      (x0, w0))

/-- Predefined-time `[0, t_p)` existence and uniqueness for the MAS (4.11) initial-value problem
with generalized-smooth objectives having locally Lipschitz gradients. -/
theorem existsUnique_consensusMASTrajectoryOnIco_of_genSmooth [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {M Mtilde tp : ℝ} (htp : 0 < tp)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Ico 0 tp)) (hA_ne : ∀ t ∈ Ico 0 tp, A t ≠ 0)
    (varrho : ℝ) (x0 w0 : V → AgentVec n) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
      ∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
        ∀ t ∈ Ico 0 tp, x' t = x t ∧ w' t = w t :=
  consensusMASTrajectory_of_ode (IsConsensusMASTrajectoryOnIco W f A varrho tp)
    (fun γ ↦ ⟨fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mp (h t ht),
      fun h t ht ↦ (hasDerivAt_consensusField_iff W f A varrho γ (hA_ne t ht)).mpr (h t ht)⟩)
    (existsUnique_nonautODE_Ico_of_locallyLipschitz_linearGrowth htp
      (continuousOn_consensusField_of_loc W hf_loc hA_cont varrho)
      (fun _ _ _ hTtp hR ↦ locallyLipschitz_consensusField_on_Icc W hf_loc hR
        (hA_cont.mono (Icc_subset_Ico_right hTtp)) varrho)
      (fun _ _ hTtp ↦ linearGrowth_consensusField_on_Icc W hf
        (hA_cont.mono (Icc_subset_Ico_right hTtp)) varrho)
      (x0, w0))

/-- Conservation of the aggregate agent state `∑ i, x t i = ∑ i, x 0 i` along MAS (4.11) when
the local gradients satisfy the zero-sum condition `∑ i, ∇ f_i(x_i(t)) = 0` along the trajectory. -/
theorem consensusMASTrajectory_sum_eq_const [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho : ℝ} {x w : ℝ → V → AgentVec n}
    (htraj : IsConsensusMASTrajectory W f A varrho x w)
    (hgrad0 : ∀ t : ℝ, 0 ≤ t → ∑ i : V, gradient (f i) (x t i) = 0) :
    ∀ t : ℝ, 0 ≤ t → ∑ i : V, x t i = ∑ i : V, x 0 i := by
  let g : ℝ → AgentVec n := fun s ↦ ∑ i : V, x s i
  have hg_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g 0 s := fun s hs ↦ by
    have hsum : HasDerivAt g (∑ i : V, A s • (-(varrho / A s) • gradient (f i) (x s i) -
        graphLapApply W (x s) i - graphLapApply W (w s) i)) s := by
      convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (htraj s hs i).1 using 1
      funext r; simp [g]
    have hzero : (∑ i : V, A s • (-(varrho / A s) • gradient (f i) (x s i) -
        graphLapApply W (x s) i - graphLapApply W (w s) i)) = 0 := by
      simp only [← Finset.smul_sum, Finset.sum_sub_distrib, sum_graphLapApply, hgrad0 s hs,
        smul_zero, sub_zero]
    rwa [hzero] at hsum
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 (t + 1) := ⟨le_rfl, by linarith⟩
  have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have heq1 := ODE.eq_nonautFlow_of_hasDerivAt (F := fun _ _ ↦ (0 : AgentVec n)) (K := 0)
    (x₀ := g 0) h0 continuousOn_const (fun _ _ _ _ ↦ by simp) (γ := g)
    (fun s hs ↦ (hg_deriv s hs.1).continuousAt.continuousWithinAt) rfl
    (fun s hs ↦ hg_deriv s hs.1.le) ht_mem
  have heq2 := ODE.eq_nonautFlow_of_hasDerivAt (F := fun _ _ ↦ (0 : AgentVec n)) (K := 0)
    (x₀ := g 0) h0 continuousOn_const (fun _ _ _ _ ↦ by simp) (γ := fun _ ↦ g 0)
    continuousOn_const rfl (fun s _ ↦ hasDerivAt_const s (g 0)) ht_mem
  exact heq1.trans heq2.symm

/-- Conservation of the aggregate agent state `∑ i, x t i = ∑ i, x 0 i` along a `[0, t_p)`
trajectory of the consensus MAS when the local gradients satisfy the zero-sum condition
`∑ i, ∇ f_i(x_i(t)) = 0` along the trajectory. -/
theorem consensusMASTrajectoryOnIco_sum_eq_const [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho tp : ℝ} {x w : ℝ → V → AgentVec n}
    (htraj : IsConsensusMASTrajectoryOnIco W f A varrho tp x w)
    (hgrad0 : ∀ t ∈ Set.Ico 0 tp, ∑ i : V, gradient (f i) (x t i) = 0) :
    ∀ t ∈ Set.Ico 0 tp, ∑ i : V, x t i = ∑ i : V, x 0 i := by
  let g : ℝ → AgentVec n := fun s ↦ ∑ i : V, x s i
  have hg_deriv : ∀ s ∈ Set.Ico 0 tp, HasDerivAt g 0 s := fun s hs ↦ by
    have hsum : HasDerivAt g (∑ i : V, A s • (-(varrho / A s) • gradient (f i) (x s i) -
        graphLapApply W (x s) i - graphLapApply W (w s) i)) s := by
      convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (htraj s hs i).1 using 1
      funext r; simp [g]
    have hzero : (∑ i : V, A s • (-(varrho / A s) • gradient (f i) (x s i) -
        graphLapApply W (x s) i - graphLapApply W (w s) i)) = 0 := by
      simp only [← Finset.smul_sum, Finset.sum_sub_distrib, sum_graphLapApply, hgrad0 s hs,
        smul_zero, sub_zero]
    rwa [hzero] at hsum
  intro t ht
  have hsub : Icc 0 t ⊆ Set.Ico 0 tp := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have ht_mem : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  have heq1 := ODE.eq_nonautFlow_of_hasDerivAt (F := fun _ _ ↦ (0 : AgentVec n)) (K := 0)
    (x₀ := g 0) h0 continuousOn_const (fun _ _ _ _ ↦ by simp) (γ := g)
    (fun s hs ↦ (hg_deriv s (hsub hs)).continuousAt.continuousWithinAt) rfl
    (fun s hs ↦ hg_deriv s (hsub ⟨hs.1.le, hs.2.le⟩)) ht_mem
  have heq2 := ODE.eq_nonautFlow_of_hasDerivAt (F := fun _ _ ↦ (0 : AgentVec n)) (K := 0)
    (x₀ := g 0) h0 continuousOn_const (fun _ _ _ _ ↦ by simp) (γ := fun _ ↦ g 0)
    continuousOn_const rfl (fun s _ ↦ hasDerivAt_const s (g 0)) ht_mem
  exact heq1.trans heq2.symm

/-- A real-differentiable 1D function whose derivative is Lipschitz on bounded intervals induces
a function on `AgentVec 1` with locally Lipschitz gradient. -/
theorem hasLocallyLipschitzGrad_of_deriv_lipschitz_on_Icc {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg' : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, ∀ t s : ℝ, |t| ≤ R → |s| ≤ R →
      |g' t - g' s| ≤ K * |t - s|) :
    HasLocallyLipschitzGrad (fun z : AgentVec 1 ↦ g (z 0)) := by
  let proj0 : AgentVec 1 →L[ℝ] ℝ :=
    { toFun := fun z ↦ z 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _) }
  let vec1 : ℝ → AgentVec 1 := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hinner : ∀ x y : AgentVec 1, inner ℝ x y = x 0 * y 0 := fun x y ↦ by
    simp [PiLp.inner_apply, mul_comm]
  have hnorm_sub : ∀ x y : AgentVec 1, ‖x - y‖ = |x 0 - y 0| := fun x y ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq_eq_abs (x 0 - y 0)
  have hnorm : ∀ x : AgentVec 1, ‖x‖ = |x 0| := fun x ↦ by
    simpa using hnorm_sub x 0
  have hdiff : Differentiable ℝ (fun z : AgentVec 1 ↦ g (z 0)) := fun z ↦
    ((hg (z 0)).hasFDerivAt.comp z proj0.hasFDerivAt).differentiableAt
  have hgrad : ∀ z : AgentVec 1,
      gradient (fun w : AgentVec 1 ↦ g (w 0)) z = vec1 (g' (z 0)) := fun z ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hg (z 0)).hasFDerivAt.comp z proj0.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      InnerProductSpace.toDual_apply_apply, hinner, vec1, smul_eq_mul, mul_comm]
    rfl
  rw [hasLocallyLipschitzGrad_iff]
  refine ⟨hdiff, fun R hR ↦ ?_⟩
  obtain ⟨K, hK⟩ := hg' R hR
  refine ⟨K, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  rw [hgrad z₁, hgrad z₂, hnorm_sub, hnorm_sub]
  exact hK (z₁ 0) (z₂ 0) (by rwa [← hnorm z₁]) (by rwa [← hnorm z₂])

end MASTrajectoryWellPosedness

/-! ### Concrete Non-Degenerate Trajectory Witnesses -/

section TrajectoryWitnesses

private def twoAgentLaplacian : WeightedGraphLaplacian (Fin 2) where
  weight i j := if i = j then 0 else 1
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_diag i := by simp

private lemma twoAgentLaplacian_connected :
    ConnectedLaplacianData twoAgentLaplacian.matrix :=
  twoAgentLaplacian.connectedLaplacianData_of_connected
    (WeightedGraphLaplacian.isConnected_iff.mpr ⟨by decide, ⟨fun u v ↦ by
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [twoAgentLaplacian])
      · exact SimpleGraph.Adj.reachable (by simp [twoAgentLaplacian])
      · exact SimpleGraph.Reachable.refl _⟩⟩)

private lemma halfNormSq_gradient (n : ℕ) (z : AgentVec n) :
    gradient (fun w : AgentVec n ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := by
  have hg := ((TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec n) z).hasFDerivAt.const_mul
    (1 / 2 : ℝ)).hasGradientAt
  simpa [sub_zero, smul_smul] using hg.gradient

private lemma halfNormSq_isMSmooth (n : ℕ) :
    IsMSmooth 1 (fun z : AgentVec n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  rw [isMSmooth_iff]
  refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
  · rw [halfNormSq_gradient n z₁, halfNormSq_gradient n z₂, one_mul]
  · have hfd := (TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec n) z).hasFDerivAt.const_mul
      (1 / 2 : ℝ)
    simpa [sub_zero] using hfd.differentiableAt

private noncomputable def twoAgentInitState : Fin 2 → AgentVec 1 := fun i ↦
  if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)

private lemma twoAgentInitState_ne_zero {x : ℝ → Fin 2 → AgentVec 1}
    (hx : x 0 = twoAgentInitState) : x 0 ≠ 0 := by
  intro h0; have h00 := congrFun h0 0; rw [hx] at h00
  simpa [twoAgentInitState] using congrArg (fun v : AgentVec 1 ↦ v.ofLp 0) h00

private lemma twoAgentInitState_grad_ne_zero {x : ℝ → Fin 2 → AgentVec 1}
    (hx : x 0 = twoAgentInitState) :
    ∃ i : Fin 2, gradient (fun w : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (x 0 i) ≠ 0 :=
  ⟨0, by
    rw [halfNormSq_gradient 1, hx]
    intro h0
    simpa [twoAgentInitState] using congrArg (fun v : AgentVec 1 ↦ v.ofLp 0) h0⟩

private lemma tendsto_tbg_one_div_one_sub :
    Tendsto (fun t : ℝ ↦ 1 / (1 - t)) (𝓝[<] 1) atTop := by
  have hcont : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (eventually_nhdsWithin_of_forall fun t ht ↦ sub_pos.mpr ht)
  exact (tendsto_inv_nhdsGT_zero.comp hsub).congr fun t ↦ (one_div (1 - t)).symm

/-- Non-degenerate global `[0, ∞)` trajectory witness for MAS (4.10) on a connected 2-agent
graph with nonzero initial state, `A(t) = 2`, `ϱ = 1`, and `f_i(z) = (1 / 2) ‖z‖²`. -/
theorem exists_rapMASTrajectory_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q : Fin 2 → AgentVec 1) (A : ℝ → ℝ) (varrho : ℝ) (x y z u : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧ 0 < varrho ∧ ContinuousOn A (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < A t) ∧ (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧
      (∃ i : Fin 2, gradient (f i) (x 0 i) ≠ 0) ∧ x 0 ≠ 0 ∧
      IsRAPMASTrajectory W f q A varrho x y z u := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let q : Fin 2 → AgentVec 1 := fun _ ↦ EuclideanSpace.single 0 1
  obtain ⟨x, y, z, u, hinit, htraj, _⟩ := existsUnique_rapMASTrajectory twoAgentLaplacian
    (fun _ ↦ halfNormSq_isMSmooth 1) q (A := fun _ ↦ 2) continuousOn_const
    (fun _ _ ↦ by norm_num) 1 twoAgentInitState twoAgentInitState q q
  exact ⟨twoAgentLaplacian, f, q, fun _ ↦ 2, 1, x, y, z, u, twoAgentLaplacian_connected,
    zero_lt_one, continuousOn_const, fun _ _ ↦ by norm_num, fun _ ↦ halfNormSq_isMSmooth 1,
    twoAgentInitState_grad_ne_zero hinit.1, twoAgentInitState_ne_zero hinit.1, htraj⟩

/-- Non-degenerate predefined-time `[0, 1)` trajectory witness for MAS (4.10) on a connected
2-agent graph with nonzero initial state and blowing-up TBG gain `A(t) = 1 / (1 - t)`. -/
theorem exists_rapMASTrajectoryOnIco_tbg_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q : Fin 2 → AgentVec 1) (A : ℝ → ℝ) (varrho : ℝ) (x y z u : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧ 0 < varrho ∧ ContinuousOn A (Ico 0 1) ∧
      (∀ t ∈ Ico 0 1, 0 < A t) ∧ Tendsto A (𝓝[<] 1) atTop ∧
      (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∃ i : Fin 2, gradient (f i) (x 0 i) ≠ 0) ∧
      x 0 ≠ 0 ∧ IsRAPMASTrajectoryOnIco W f q A varrho 1 x y z u := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let q : Fin 2 → AgentVec 1 := fun _ ↦ EuclideanSpace.single 0 1
  let A : ℝ → ℝ := fun t ↦ 1 / (1 - t)
  have hA_cont : ContinuousOn A (Ico 0 1) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  obtain ⟨x, y, z, u, hinit, htraj, _⟩ := existsUnique_rapMASTrajectoryOnIco twoAgentLaplacian
    zero_lt_one (fun _ ↦ halfNormSq_isMSmooth 1) q hA_cont
    (fun t ht ↦ one_div_ne_zero (sub_ne_zero.mpr ht.2.ne')) 1
    twoAgentInitState twoAgentInitState q q
  exact ⟨twoAgentLaplacian, f, q, A, 1, x, y, z, u, twoAgentLaplacian_connected, zero_lt_one,
    hA_cont, fun t ht ↦ one_div_pos.mpr (sub_pos.mpr ht.2), tendsto_tbg_one_div_one_sub,
    fun _ ↦ halfNormSq_isMSmooth 1, twoAgentInitState_grad_ne_zero hinit.1,
    twoAgentInitState_ne_zero hinit.1, htraj⟩

/-- Non-degenerate global `[0, ∞)` trajectory witness for MAS (4.11) on a connected 2-agent
graph with nonzero initial state, `A(t) = 2`, `ϱ = 1`, and `f_i(z) = (1 / 2) ‖z‖²`. -/
theorem exists_consensusMASTrajectory_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (A : ℝ → ℝ) (varrho : ℝ) (x w : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧ 0 < varrho ∧ ContinuousOn A (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < A t) ∧ (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧
      (∃ i : Fin 2, gradient (f i) (x 0 i) ≠ 0) ∧ x 0 ≠ 0 ∧
      IsConsensusMASTrajectory W f A varrho x w := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  obtain ⟨x, w, hinit, htraj, _⟩ := existsUnique_consensusMASTrajectory twoAgentLaplacian
    (fun _ ↦ halfNormSq_isMSmooth 1) (A := fun _ ↦ 2) continuousOn_const
    (fun _ _ ↦ by norm_num) 1 twoAgentInitState twoAgentInitState
  exact ⟨twoAgentLaplacian, f, fun _ ↦ 2, 1, x, w, twoAgentLaplacian_connected, zero_lt_one,
    continuousOn_const, fun _ _ ↦ by norm_num, fun _ ↦ halfNormSq_isMSmooth 1,
    twoAgentInitState_grad_ne_zero hinit.1, twoAgentInitState_ne_zero hinit.1, htraj⟩

/-- Non-degenerate predefined-time `[0, 1)` trajectory witness for MAS (4.11) on a connected
2-agent graph with nonzero initial state and blowing-up TBG gain `A(t) = 1 / (1 - t)`. -/
theorem exists_consensusMASTrajectoryOnIco_tbg_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (A : ℝ → ℝ) (varrho : ℝ) (x w : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧ 0 < varrho ∧ ContinuousOn A (Ico 0 1) ∧
      (∀ t ∈ Ico 0 1, 0 < A t) ∧ Tendsto A (𝓝[<] 1) atTop ∧
      (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∃ i : Fin 2, gradient (f i) (x 0 i) ≠ 0) ∧
      x 0 ≠ 0 ∧ IsConsensusMASTrajectoryOnIco W f A varrho 1 x w := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let A : ℝ → ℝ := fun t ↦ 1 / (1 - t)
  have hA_cont : ContinuousOn A (Ico 0 1) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  obtain ⟨x, w, hinit, htraj, _⟩ := existsUnique_consensusMASTrajectoryOnIco twoAgentLaplacian
    zero_lt_one (fun _ ↦ halfNormSq_isMSmooth 1) hA_cont
    (fun t ht ↦ one_div_ne_zero (sub_ne_zero.mpr ht.2.ne')) 1 twoAgentInitState twoAgentInitState
  exact ⟨twoAgentLaplacian, f, A, 1, x, w, twoAgentLaplacian_connected, zero_lt_one, hA_cont,
    fun t ht ↦ one_div_pos.mpr (sub_pos.mpr ht.2), tendsto_tbg_one_div_one_sub,
    fun _ ↦ halfNormSq_isMSmooth 1, twoAgentInitState_grad_ne_zero hinit.1,
    twoAgentInitState_ne_zero hinit.1, htraj⟩

end TrajectoryWitnesses

end Papers.arxiv_2409_03188
