module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v2), https://arxiv.org/abs/2403.06502v2, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06502.Algorithms
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Constructive Trajectory Existence, Eight-Agent Example, and Joint Non-Vacuity Witness

Formalizes for Kuwaranancharoen, Xin, and Sundaram (`arXiv:2403.06502v2`):
1. Constructive existence of trims, filtered sets, uniform weights (`(Fintype.card V)⁻¹`), and
   trajectories of `alg: DMM_filter` and `alg: D_filter` under arbitrary Byzantine schedules.
2. Every step of the eight-agent planar example on `Fin 8` in `EuclideanSpace ℝ (Fin 2)`.
3. A concrete eleven-agent planar witness on `Fin 11` jointly inhabiting all standing, graph,
   minimizer, and trajectory hypotheses.

## Main declarations
- `Papers.arxiv_2403_06502.exists_isUpperTrim`, `Papers.arxiv_2403_06502.exists_isLowerTrim`,
  `Papers.arxiv_2403_06502.exists_isDistFilteredSet`,
  `Papers.arxiv_2403_06502.exists_isVecMinMaxFilteredSet`,
  `Papers.arxiv_2403_06502.exists_isScalarMinMaxFilteredSet`,
  `Papers.arxiv_2403_06502.exists_isSupportedWeight`: filter and weight existence.
- `Papers.arxiv_2403_06502.exists_isDMMTrajectory`,
  `Papers.arxiv_2403_06502.exists_isDFTrajectory`: universal trajectory existence.
- `Papers.arxiv_2403_06502.demo_dist_sq`, `Papers.arxiv_2403_06502.demo_isDistFilteredSet`,
  `Papers.arxiv_2403_06502.demo_isVecMinMaxFilteredSet`,
  `Papers.arxiv_2403_06502.demo_v1_complete_step`: complete worked eight-agent example.
- `Papers.arxiv_2403_06502.joint_2d_resilient_witness`,
  `Papers.arxiv_2403_06502.exists_joint_2d_resilient_instance`: joint planar witness on `Fin 11`.

## Source correspondence
- `contents/sec-algorithm.tex`: `alg: DMM_filter`, `alg: D_filter`, worked example (`154–206`).
- `contents/sec-result.tex`: joint inhabitation of `asm: convex`–`asm: weight matrices`.

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2403_06502

/-! ### General existence of trims, filtered neighborhoods, weights, and trajectories -/

section Existence

variable {V : Type*} {d : ℕ}

/-- On any finite vertex type, an upper `F`-trimming set exists for every `U`, `val`, `i`, `F`. -/
theorem exists_isUpperTrim [Finite V] (U : Set V) (val : V → ℝ) (i : V) :
    ∀ F : ℕ, ∃ rem : Set V, IsUpperTrim U val i F rem
  | 0 => ⟨∅, isUpperTrim_iff.mpr ⟨Set.empty_subset _, by simp,
      fun h ↦ absurd h (Nat.not_lt_zero _), fun _ hj ↦ False.elim hj⟩⟩
  | F + 1 => by
    classical
    obtain ⟨rem, hrem⟩ := exists_isUpperTrim U val i F
    rcases isUpperTrim_iff.mp hrem with ⟨hsub, hcard, hlt, hord⟩
    let S : Set V := {j ∈ U | val i < val j} \ rem
    by_cases hS : S.Nonempty
    · have hfinS : S.Finite := Set.toFinite S
      obtain ⟨m, hmS, hmax⟩ :=
        hfinS.toFinset.exists_max_image val (hfinS.toFinset_nonempty.mpr hS)
      rcases hfinS.mem_toFinset.mp hmS with ⟨⟨hmU, hmi⟩, hmNot⟩
      have hcard_eq := le_antisymm hcard (Nat.not_lt.mp fun hltF ↦ hmNot ((hlt hltF) ⟨hmU, hmi⟩))
      have hcard_ins : (insert m rem).ncard = F + 1 := by
        rw [Set.ncard_insert_of_notMem hmNot (Set.toFinite rem), hcard_eq]
      refine ⟨insert m rem, isUpperTrim_iff.mpr ⟨Set.insert_subset ⟨hmU, hmi⟩ hsub, hcard_ins.le,
        fun h ↦ absurd (hcard_ins ▸ h) (lt_irrefl _), fun j hj q ⟨hqU, hqNotIns⟩ ↦ ?_⟩⟩
      have hqNotRem : q ∉ rem := fun hqr ↦ hqNotIns (Set.mem_insert_of_mem m hqr)
      rcases Set.mem_insert_iff.mp hj with rfl | hjRem
      · by_cases hqi : val i < val q
        · exact hmax q (hfinS.mem_toFinset.mpr ⟨⟨hqU, hqi⟩, hqNotRem⟩)
        · exact (le_of_not_gt hqi).trans hmi.le
      · exact hord j hjRem q ⟨hqU, hqNotRem⟩
    · exact ⟨rem, isUpperTrim_iff.mpr ⟨hsub, hcard.trans (Nat.le_succ F),
        fun _ ↦ Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hS), hord⟩⟩

/-- On any finite vertex type, a lower `F`-trimming set exists for every `U`, `val`, `i`, `F`. -/
theorem exists_isLowerTrim [Finite V] (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) :
    ∃ rem : Set V, IsLowerTrim U val i F rem :=
  let ⟨rem, h⟩ := exists_isUpperTrim U (fun j ↦ -val j) i F
  ⟨rem, isLowerTrim_iff_isUpperTrim_neg.mpr h⟩

/-- On any finite vertex type, a two-sided scalar min-max removal set exists. -/
theorem exists_isCoordMinMaxRemoved [Finite V] (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) :
    ∃ Vrem : Set V, IsCoordMinMaxRemoved U val i F Vrem :=
  let ⟨rH, hH⟩ := exists_isUpperTrim U val i F; let ⟨rL, hL⟩ := exists_isLowerTrim U val i F
  ⟨rH ∪ rL, isCoordMinMaxRemoved_iff.mpr ⟨rH, rL, hH, hL, rfl⟩⟩

/-- On any finite vertex type, a distance-filtered sender set exists at every vertex `i`. -/
theorem exists_isDistFilteredSet [Finite V] (G : Digraph V) (F : ℕ) (yi : EuclideanSpace ℝ (Fin d))
    (xRecv : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    ∃ Vdist : Set V, IsDistFilteredSet G F yi xRecv i Vdist :=
  let ⟨rem, h⟩ := exists_isUpperTrim (inClosedNeighborhood G i) (fun j ↦ ‖xRecv j - yi‖) i F
  ⟨inClosedNeighborhood G i \ rem, isDistFilteredSet_iff.mpr ⟨rem, h, rfl⟩⟩

/-- On any finite vertex type, a whole-vector min-max filtered sender set exists. -/
theorem exists_isVecMinMaxFilteredSet [Finite V] (Vdist : Set V)
    (xRecv : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    ∃ Vmm : Set V, IsVecMinMaxFilteredSet Vdist xRecv i F Vmm := by
  choose Vrem h using fun ℓ : Fin d ↦
    exists_isCoordMinMaxRemoved Vdist (fun j ↦ (xRecv j).ofLp ℓ) i F
  exact ⟨Vdist \ ⋃ ℓ : Fin d, Vrem ℓ, isVecMinMaxFilteredSet_iff.mpr ⟨Vrem, h, rfl⟩⟩

/-- On any finite vertex type, a scalar coordinate-wise min-max filtered sender set exists. -/
theorem exists_isScalarMinMaxFilteredSet [Finite V] (G : Digraph V) (F : ℕ)
    (yCoordRecv : V → ℝ) (i : V) : ∃ Ymm : Set V, IsScalarMinMaxFilteredSet G F yCoordRecv i Ymm :=
  let ⟨Vrem, h⟩ := exists_isCoordMinMaxRemoved (inClosedNeighborhood G i) yCoordRecv i F
  ⟨inClosedNeighborhood G i \ Vrem, isScalarMinMaxFilteredSet_iff.mpr ⟨Vrem, h, rfl⟩⟩

/-- Uniform weights on any nonempty `S` satisfy `IsSupportedWeight (Fintype.card V)⁻¹ S w`. -/
theorem exists_isSupportedWeight [Fintype V] {S : Set V} (hS : S.Nonempty) :
    ∃ w : V → ℝ, IsSupportedWeight (Fintype.card V : ℝ)⁻¹ S w := by
  classical
  have hfin : S.Finite := Set.toFinite S
  have hposR : (0 : ℝ) < (S.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr hS)
  have hcard_le : S.ncard ≤ Fintype.card V :=
    (Set.ncard_eq_toFinset_card S hfin).trans_le hfin.toFinset.card_le_univ
  refine ⟨fun j ↦ if j ∈ S then (S.ncard : ℝ)⁻¹ else 0,
    isSupportedWeight_iff.mpr ⟨fun j ↦ by split_ifs <;> positivity,
      fun j ↦ by by_cases hj : j ∈ S <;> simp [hj, hposR], ?_,
      fun j hj ↦ by simp only [hj, ↓reduceIte]; exact inv_anti₀ hposR (Nat.cast_le.mpr hcard_le)⟩⟩
  have hsum : (∑ j : V, if j ∈ S then (S.ncard : ℝ)⁻¹ else 0) =
      ∑ _ ∈ hfin.toFinset, (S.ncard : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S hfin,
    mul_inv_cancel₀ hposR.ne']

/-- Constructive existence of one auxiliary consensus step with weight bound `(Fintype.card V)⁻¹`.
-/
theorem exists_isAuxStep [Fintype V] (G : Digraph V) (A : Set V) (F : ℕ)
    (yk : V → EuclideanSpace ℝ (Fin d)) (yAdvk : V → V → EuclideanSpace ℝ (Fin d)) :
    ∃ yNext : V → EuclideanSpace ℝ (Fin d),
      IsAuxStep G A F (Fintype.card V : ℝ)⁻¹ yk yNext yAdvk := by
  choose Ymm hYmm using fun (i : V) (ℓ : Fin d) ↦
    exists_isScalarMinMaxFilteredSet G F (fun j ↦ (receivedVec A yk yAdvk i j).ofLp ℓ) i
  choose wy hwy using fun (i : V) (ℓ : Fin d) ↦
    exists_isSupportedWeight (V := V) ⟨i, (hYmm i ℓ).self_mem⟩
  exact ⟨fun i ↦ WithLp.toLp 2 (fun ℓ ↦ ∑ j : V, wy i ℓ j * (receivedVec A yk yAdvk i j).ofLp ℓ),
    isAuxStep_iff.mpr fun i _ ℓ ↦ ⟨Ymm i ℓ, wy i ℓ, hYmm i ℓ, hwy i ℓ, rfl⟩⟩

private lemma euclideanSubdiff_nonempty_of_convexOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanSubdiff f x).Nonempty := by
  have hep : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using
      convexOn_iff_convex_epigraph.mp hf
  have huniv : {z : EuclideanSpace ℝ (Fin d) | (f z : EReal) ≠ ⊤} = Set.univ := by ext; simp
  exact TauCeti.nonempty_subdifferential_of_mem_interior hep (fun _ ↦ EReal.coe_ne_bot _)
    (by rw [huniv, interior_univ]; exact Set.mem_univ x)

/-- Constructive existence of one Simultaneous Distance-MinMax Filtering step for convex `f_i`. -/
theorem exists_isDMMStep [Fintype V] (G : Digraph V) (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    (ηk : ℝ) (F : ℕ) (xk yk : V → EuclideanSpace ℝ (Fin d))
    (xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)) :
    ∃ zk gk xNext yNext : V → EuclideanSpace ℝ (Fin d),
      IsDMMStep G A f ηk F (Fintype.card V : ℝ)⁻¹ xk zk gk yk xNext yNext xAdvk yAdvk := by
  obtain ⟨yNext, hyNext⟩ := exists_isAuxStep G A F yk yAdvk
  choose Vd hVd using fun i : V ↦ exists_isDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i
  choose Vm hVm using fun i : V ↦
    exists_isVecMinMaxFilteredSet (Vd i) (receivedVec A xk xAdvk i) i F
  choose wx hwx using fun i : V ↦
    exists_isSupportedWeight (V := V) ⟨i, (hVm i).self_mem (hVd i).self_mem⟩
  let zk : V → EuclideanSpace ℝ (Fin d) := fun i ↦ ∑ j : V, wx i j • receivedVec A xk xAdvk i j
  choose gk hgk using fun i : V ↦ euclideanSubdiff_nonempty_of_convexOn (hf i) (zk i)
  exact ⟨zk, gk, fun i ↦ zk i - ηk • gk i, yNext, isDMMStep_iff.mpr ⟨hyNext, fun i _ ↦
    ⟨⟨Vd i, Vm i, wx i, hVd i, hVm i, hwx i, rfl⟩, hgk i, rfl⟩⟩⟩

/-- Constructive existence of one Simultaneous Distance Filtering iteration for convex `f_i`. -/
theorem exists_isDFStep [Fintype V] (G : Digraph V) (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    (ηk : ℝ) (F : ℕ) (xk yk : V → EuclideanSpace ℝ (Fin d))
    (xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)) :
    ∃ zk gk xNext yNext : V → EuclideanSpace ℝ (Fin d),
      IsDFStep G A f ηk F (Fintype.card V : ℝ)⁻¹ xk zk gk yk xNext yNext xAdvk yAdvk := by
  obtain ⟨yNext, hyNext⟩ := exists_isAuxStep G A F yk yAdvk
  choose Vd hVd using fun i : V ↦ exists_isDistFilteredSet G F (yk i) (receivedVec A xk xAdvk i) i
  choose wx hwx using fun i : V ↦ exists_isSupportedWeight (V := V) ⟨i, (hVd i).self_mem⟩
  let zk : V → EuclideanSpace ℝ (Fin d) := fun i ↦ ∑ j : V, wx i j • receivedVec A xk xAdvk i j
  choose gk hgk using fun i : V ↦ euclideanSubdiff_nonempty_of_convexOn (hf i) (zk i)
  exact ⟨zk, gk, fun i ↦ zk i - ηk • gk i, yNext,
    isDFStep_iff.mpr ⟨hyNext, fun i _ ↦ ⟨⟨Vd i, wx i, hVd i, hwx i, rfl⟩, hgk i, rfl⟩⟩⟩

private lemma exists_trajectory_of_step {α : Type*}
    {Step : ℕ → α → α → α → α → α → α → Prop} (x0 y0 : α)
    (hstep : ∀ k xk yk, ∃ zk gk xNext yNext, Step k xk zk gk yk xNext yNext) :
    ∃ x z g y : ℕ → α, x 0 = x0 ∧ y 0 = y0 ∧
      ∀ k, Step k (x k) (z k) (g k) (y k) (x (k + 1)) (y (k + 1)) := by
  choose s hs using fun (k : ℕ) (xy : α × α) ↦
    show ∃ t : α × α × α × α, Step k xy.1 t.1 t.2.1 xy.2 t.2.2.1 t.2.2.2 from
      let ⟨zk, gk, xNext, yNext, h⟩ := hstep k xy.1 xy.2; ⟨(zk, gk, xNext, yNext), h⟩
  let xy : ℕ → α × α := Nat.rec (x0, y0) fun k p ↦ ((s k p).2.2.1, (s k p).2.2.2)
  exact ⟨fun k ↦ (xy k).1, fun k ↦ (s k (xy k)).1, fun k ↦ (s k (xy k)).2.1, fun k ↦ (xy k).2,
    rfl, rfl, fun k ↦ hs k (xy k)⟩

/-- Universal existence of a Simultaneous Distance-MinMax Filtering trajectory with weight lower
bound `(Fintype.card V)⁻¹` under arbitrary Byzantine schedules. -/
theorem exists_isDMMTrajectory [Fintype V] [Nonempty V] (G : Digraph V) (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    (η : ℕ → ℝ) (F : ℕ) (x0 y0 : V → EuclideanSpace ℝ (Fin d))
    (xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) :
    ∃ x z g y : ℕ → V → EuclideanSpace ℝ (Fin d),
      x 0 = x0 ∧ y 0 = y0 ∧
        IsDMMTrajectory G A f η F (Fintype.card V : ℝ)⁻¹ x z g y xAdv yAdv :=
  let ⟨x, z, g, y, hx0, hy0, h⟩ := exists_trajectory_of_step x0 y0 fun k xk yk ↦
    exists_isDMMStep G A f hf (η k) F xk yk (xAdv k) (yAdv k)
  ⟨x, z, g, y, hx0, hy0,
    isDMMTrajectory_iff.mpr ⟨inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), h⟩⟩

/-- Universal existence of a Simultaneous Distance Filtering trajectory with weight lower bound
`(Fintype.card V)⁻¹` under arbitrary Byzantine schedules. -/
theorem exists_isDFTrajectory [Fintype V] [Nonempty V] (G : Digraph V) (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    (η : ℕ → ℝ) (F : ℕ) (x0 y0 : V → EuclideanSpace ℝ (Fin d))
    (xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) :
    ∃ x z g y : ℕ → V → EuclideanSpace ℝ (Fin d),
      x 0 = x0 ∧ y 0 = y0 ∧
        IsDFTrajectory G A f η F (Fintype.card V : ℝ)⁻¹ x z g y xAdv yAdv :=
  let ⟨x, z, g, y, hx0, hy0, h⟩ := exists_trajectory_of_step x0 y0 fun k xk yk ↦
    exists_isDFStep G A f hf (η k) F xk yk (xAdv k) (yAdv k)
  ⟨x, z, g, y, hx0, hy0,
    isDFTrajectory_iff.mpr ⟨inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), h⟩⟩

end Existence

/-! ### Worked eight-agent planar example of Simultaneous Distance-MinMax Filtering Dynamics -/

section EightAgentExample

/-- Loopless complete eight-agent directed network on `Fin 8` (agents `v_1, …, v_8`). -/
def demoGraph : Digraph (Fin 8) := (Digraph.completeDigraph (Fin 8)).loopless
/-- The eight-agent demonstration network is loopless. -/
theorem demoGraph_isLoopless : demoGraph.IsLoopless := Digraph.isLoopless_loopless _
/-- Every agent `i : Fin 8` in `demoGraph` has in-neighborhood `Set.univ \ {i}`. -/
theorem demoGraph_inNeighborSet (i : Fin 8) : demoGraph.inNeighborSet i = Set.univ \ {i} := by
  ext j; simp [demoGraph, Digraph.loopless_adj, Digraph.completeDigraph_eq_top]
/-- Every agent `i : Fin 8` in `demoGraph` has closed in-neighborhood `Set.univ`. -/
@[simp] theorem inClosedNeighborhood_demoGraph (i : Fin 8) :
    inClosedNeighborhood demoGraph i = Set.univ := by
  ext j; simp only [mem_inClosedNeighborhood_iff, demoGraph, Digraph.loopless_adj,
    Digraph.completeDigraph_eq_top, Set.mem_univ, iff_true]
  exact (eq_or_ne j i).imp id fun hne ↦ ⟨trivial, hne⟩

/-- Local quadratic objective `f_i(x) = (x^{(1)} + (i + 1))^2 + (x^{(2)} - (i + 1))^2` on `Fin 8`.
-/
noncomputable def demoFunc (i : Fin 8) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x.ofLp 0 + ((i.1 : ℝ) + 1)) ^ 2 + (x.ofLp 1 - ((i.1 : ℝ) + 1)) ^ 2
/-- Byzantine adversary set `{3, 7}` corresponding to `{v_4, v_8}`. -/
def demoAdv : Set (Fin 8) := {(3 : Fin 8), (7 : Fin 8)}
/-- The Byzantine set `{v_4, v_8}` is `2`-local in `demoGraph`. -/
theorem demoGraph_isFLocal : IsFLocal demoGraph demoAdv 2 :=
  isFLocal_iff.mpr fun _ _ ↦ (Set.ncard_le_ncard Set.inter_subset_right
    (Set.toFinite demoAdv)).trans (by rw [demoAdv, Set.ncard_pair (by decide : (3 : Fin 8) ≠ 7)])

/-- Regular agent state vectors `x_i[k̂]` in the eight-agent worked example. -/
noncomputable def demoX : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![4, 2] | 1 => WithLp.toLp 2 ![4, 1] | 2 => WithLp.toLp 2 ![3, 3]
  | 4 => WithLp.toLp 2 ![2, 1] | 5 => WithLp.toLp 2 ![1, 4] | 6 => WithLp.toLp 2 ![0, 0] | _ => 0
/-- Regular agent auxiliary vectors `y_i[k̂]` in the eight-agent worked example. -/
noncomputable def demoY : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![-1, -2] | 2 => WithLp.toLp 2 ![-2, 1]
  | 4 => WithLp.toLp 2 ![0, 2] | 5 => WithLp.toLp 2 ![1, 3] | 6 => WithLp.toLp 2 ![1, 3] | _ => 0
/-- Adversarial state messages `x_{a → i}[k̂]` sent by `v_4` (`[3, 2]`) and `v_8` (`[0, 5]`). -/
noncomputable def demoXAdv : Fin 8 → Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 3, _ => WithLp.toLp 2 ![3, 2] | 7, _ => WithLp.toLp 2 ![0, 5] | _, _ => 0
/-- Adversarial auxiliary messages `y_{a → i}[k̂]` sent by `v_4` (`[-1, 1]`) and `v_8` (`[2, 2]`).
-/
noncomputable def demoYAdv : Fin 8 → Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 3, _ => WithLp.toLp 2 ![-1, 1] | 7, _ => WithLp.toLp 2 ![2, 2] | _, _ => 0

private lemma demo_xRecv0_eq :
    (fun j ↦ (receivedVec demoAdv demoX demoXAdv 0 j).ofLp 0) = ![4, 4, 3, 3, 2, 1, 0, 0] := by
  ext j; fin_cases j <;> simp [demoAdv, demoX, demoXAdv]
private lemma demo_xRecv1_eq :
    (fun j ↦ (receivedVec demoAdv demoX demoXAdv 0 j).ofLp 1) = ![2, 1, 3, 2, 1, 4, 0, 5] := by
  ext j; fin_cases j <;> simp [demoAdv, demoX, demoXAdv]
private lemma demo_yRecv0_eq :
    (fun j ↦ (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 0) = ![0, -1, -2, -1, 0, 1, 1, 2] := by
  ext j; fin_cases j <;> simp [demoAdv, demoY, demoYAdv]
private lemma demo_yRecv1_eq :
    (fun j ↦ (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 1) = ![0, -2, 1, 1, 2, 3, 3, 2] := by
  ext j; fin_cases j <;> simp [demoAdv, demoY, demoYAdv]

/-- Squared Euclidean distances `‖x_j[k̂] - y_1[k̂]‖^2` at `v_1` equal
`20, 17, 18, 13, 5, 17, 0, 25`. -/
theorem demo_dist_sq (j : Fin 8) :
    ‖receivedVec demoAdv demoX demoXAdv 0 j - demoY 0‖ ^ 2 =
      ![20, 17, 18, 13, 5, 17, 0, 25] j := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, star_trivial, demoY, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero]
  have h0 := congrFun demo_xRecv0_eq j; have h1 := congrFun demo_xRecv1_eq j
  dsimp only at h0 h1; rw [h0, h1]; fin_cases j <;> norm_num

/-- Surviving distance-filtered sender set `Set.univ \ {7}` (`V \ {v_8}`) at agent `v_1`. -/
def demoVdist : Set (Fin 8) := Set.univ \ {(7 : Fin 8)}

/-- Unique characterization of the distance-filtered sender set at agent `v_1` (`V \ {v_8}`). -/
theorem demo_isDistFilteredSet_iff {Vdist : Set (Fin 8)} :
    IsDistFilteredSet demoGraph 2 (demoY 0) (receivedVec demoAdv demoX demoXAdv 0) 0 Vdist ↔
      Vdist = demoVdist := by
  let sq : Fin 8 → ℝ := ![20, 17, 18, 13, 5, 17, 0, 25]
  have hlt (j q : Fin 8) : ‖receivedVec demoAdv demoX demoXAdv 0 j - demoY 0‖ <
      ‖receivedVec demoAdv demoX demoXAdv 0 q - demoY 0‖ ↔ sq j < sq q := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), demo_dist_sq j, demo_dist_sq q]
  have hle (j q : Fin 8) : ‖receivedVec demoAdv demoX demoXAdv 0 j - demoY 0‖ ≤
      ‖receivedVec demoAdv demoX demoXAdv 0 q - demoY 0‖ ↔ sq j ≤ sq q := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), demo_dist_sq j, demo_dist_sq q]
  have hgt : {j ∈ (Set.univ : Set (Fin 8)) |
      ‖receivedVec demoAdv demoX demoXAdv 0 0 - demoY 0‖ <
        ‖receivedVec demoAdv demoX demoXAdv 0 j - demoY 0‖} = {(7 : Fin 8)} := by
    ext j; simp only [Set.mem_univ, true_and, Set.mem_ofPred, Set.mem_singleton_iff, hlt]
    fin_cases j <;> norm_num [sq]
  rw [isDistFilteredSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨rem, hrem, rfl⟩
    rcases isUpperTrim_iff.mp hrem with ⟨hsub, _, hlt', _⟩
    rw [inClosedNeighborhood_demoGraph, hgt] at hsub hlt'
    have hrem_eq := Set.Subset.antisymm hsub
      (hlt' ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt (by simp)))
    rw [inClosedNeighborhood_demoGraph, hrem_eq, demoVdist]
  · rintro rfl; refine ⟨{(7 : Fin 8)}, isUpperTrim_iff.mpr ?_, by simp [demoVdist]⟩
    rw [inClosedNeighborhood_demoGraph]
    refine ⟨hgt.symm.subset, by simp, fun _ ↦ hgt.subset, fun j hj q _ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hj, hle]; fin_cases q <;> norm_num [sq]

/-- Agent `v_1` retains `demoVdist = Set.univ \ {7}` after the distance filter. -/
theorem demo_isDistFilteredSet :
    IsDistFilteredSet demoGraph 2 (demoY 0) (receivedVec demoAdv demoX demoXAdv 0) 0 demoVdist :=
  demo_isDistFilteredSet_iff.mpr rfl

/-- First-coordinate min-max removal set `{5, 6}` (`{v_6, v_7}`) at agent `v_1`. -/
def demoRem0 : Set (Fin 8) := {(5 : Fin 8), (6 : Fin 8)}
/-- Second-coordinate min-max removal set `{2, 4, 5, 6}` (`{v_3, v_5, v_6, v_7}`) at agent `v_1`. -/
def demoRem1 : Set (Fin 8) := {(2 : Fin 8), (4 : Fin 8), (5 : Fin 8), (6 : Fin 8)}
/-- Surviving whole-vector min-max filtered sender set `{0, 1, 3}` (`{v_1, v_2, v_4}`) at `v_1`. -/
def demoVmm : Set (Fin 8) := {(0 : Fin 8), (1 : Fin 8), (3 : Fin 8)}
/-- State convex weights assigned by `v_1` (`0.5` on `v_1`, `0.25` on `v_2`, `0.25` on `v_4`). -/
noncomputable def demoWx : Fin 8 → ℝ := ![0.5, 0.25, 0, 0.25, 0, 0, 0, 0]
/-- Intermediate weighted average `z_1[k̂] = [3.75, 1.75]^T` at agent `v_1`. -/
noncomputable def demoZ1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3.75, 1.75]
/-- Local gradient `g_1[k̂] = ∇f_1(z_1[k̂]) = [9.5, 1.5]^T` at agent `v_1`. -/
noncomputable def demoG1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9.5, 1.5]
/-- Updated state `x_1[k̂ + 1] = [2.8, 1.6]^T` at agent `v_1` under step-size `η[k̂] = 0.1`. -/
noncomputable def demoX1Next : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2.8, 1.6]
/-- Surviving auxiliary senders `{0, 3, 4, 5}` (`{v_1, v_4, v_5, v_6}`) in coordinate `0`. -/
def demoYmm0 : Set (Fin 8) := {(0 : Fin 8), (3 : Fin 8), (4 : Fin 8), (5 : Fin 8)}
/-- Surviving auxiliary senders `{0, 2, 3, 4, 7}` (`{v_1, v_3, v_4, v_5, v_8}`) in coordinate `1`.
-/
def demoYmm1 : Set (Fin 8) := {(0 : Fin 8), (2 : Fin 8), (3 : Fin 8), (4 : Fin 8), (7 : Fin 8)}
/-- Equal weights `0.25` on `demoYmm0` for the first auxiliary coordinate of `v_1`. -/
noncomputable def demoWy0 : Fin 8 → ℝ := ![0.25, 0, 0, 0.25, 0.25, 0.25, 0, 0]
/-- Equal weights `0.2` on `demoYmm1` for the second auxiliary coordinate of `v_1`. -/
noncomputable def demoWy1 : Fin 8 → ℝ := ![0.2, 0, 0.2, 0.2, 0.2, 0, 0, 0.2]
/-- Updated auxiliary point `y_1[k̂ + 1] = [0, 1.2]^T` at agent `v_1`. -/
noncomputable def demoY1Next : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1.2]

private lemma pair_isUpperTrim_two {U : Set (Fin 8)} {val : Fin 8 → ℝ} {a b : Fin 8} (hab : a ≠ b)
    (hsub : ({a, b} : Set (Fin 8)) ⊆ {j ∈ U | val 0 < val j})
    (hord : ∀ j ∈ ({a, b} : Set (Fin 8)), ∀ q ∈ U \ {a, b}, val q ≤ val j) :
    IsUpperTrim U val 0 2 {a, b} :=
  have hcard : ({a, b} : Set (Fin 8)).ncard = 2 := Set.ncard_pair hab
  isUpperTrim_iff.mpr ⟨hsub, hcard.le, fun h ↦ absurd (hcard ▸ h) (lt_irrefl _), hord⟩

private lemma pair_isLowerTrim_two {U : Set (Fin 8)} {val : Fin 8 → ℝ} {a b : Fin 8} (hab : a ≠ b)
    (hsub : ({a, b} : Set (Fin 8)) ⊆ {j ∈ U | val j < val 0})
    (hord : ∀ j ∈ ({a, b} : Set (Fin 8)), ∀ q ∈ U \ {a, b}, val j ≤ val q) :
    IsLowerTrim U val 0 2 {a, b} :=
  isLowerTrim_iff_isUpperTrim_neg.mpr <| pair_isUpperTrim_two (val := fun j ↦ -val j) hab
    (fun _ hj ↦ let h := hsub hj; ⟨h.1, neg_lt_neg h.2⟩)
    (fun j hj q hq ↦ neg_le_neg (hord j hj q hq))

/-- Coordinate-`0` min-max removal on `demoVdist` removes `{v_6, v_7}` (`demoRem0`). -/
theorem demo_isCoordMinMaxRemoved_zero :
    IsCoordMinMaxRemoved demoVdist
      (fun j ↦ (receivedVec demoAdv demoX demoXAdv 0 j).ofLp 0) 0 2 demoRem0 := by
  rw [demo_xRecv0_eq]
  refine isCoordMinMaxRemoved_iff.mpr ⟨∅, demoRem0, isUpperTrim_iff.mpr
    ⟨Set.empty_subset _, by simp, fun _ j ⟨hjD, hjlt⟩ ↦ ?_, fun _ hj ↦ False.elim hj⟩,
    pair_isLowerTrim_two (by decide) (fun j hj ↦ ?_) (fun j hj q hq ↦ ?_),
    (Set.empty_union demoRem0).symm⟩
  · fin_cases j <;> simp_all [demoVdist] <;> linarith
  · fin_cases j <;> simp_all [demoVdist]
  · fin_cases j <;> fin_cases q <;> simp_all [demoVdist]

/-- Coordinate-`1` min-max removal on `demoVdist` removes `{v_3, v_5, v_6, v_7}` (`demoRem1`). -/
theorem demo_isCoordMinMaxRemoved_one :
    IsCoordMinMaxRemoved demoVdist
      (fun j ↦ (receivedVec demoAdv demoX demoXAdv 0 j).ofLp 1) 0 2 demoRem1 := by
  rw [demo_xRecv1_eq]
  refine isCoordMinMaxRemoved_iff.mpr ⟨{(2 : Fin 8), 5}, {(4 : Fin 8), 6},
    pair_isUpperTrim_two (by decide) (fun j hj ↦ ?_) (fun j hj q hq ↦ ?_),
    pair_isLowerTrim_two (by decide) (fun j hj ↦ ?_) (fun j hj q hq ↦ ?_),
    by ext j; fin_cases j <;> simp [demoRem1]⟩
  · fin_cases j <;> simp_all [demoVdist] <;> norm_num
  · fin_cases j <;> fin_cases q <;> simp_all [demoVdist] <;> norm_num
  · fin_cases j <;> simp_all [demoVdist]
  · fin_cases j <;> fin_cases q <;> simp_all [demoVdist]

/-- Whole-vector min-max filtering on `demoVdist` retains `{0, 1, 3}` (`{v_1, v_2, v_4}`). -/
theorem demo_isVecMinMaxFilteredSet :
    IsVecMinMaxFilteredSet demoVdist (receivedVec demoAdv demoX demoXAdv 0) 0 2 demoVmm := by
  refine isVecMinMaxFilteredSet_iff.mpr ⟨![demoRem0, demoRem1], fun ℓ ↦ ?_, ?_⟩
  · fin_cases ℓ; exacts [demo_isCoordMinMaxRemoved_zero, demo_isCoordMinMaxRemoved_one]
  · ext j; simp only [Set.mem_sdiff, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; fin_cases j <;> simp [demoVmm, demoVdist, demoRem0, demoRem1]

private lemma fin8_isSupportedWeight {ω : ℝ} {S : Set (Fin 8)} {w : Fin 8 → ℝ}
    (h0 : ∀ j, 0 ≤ w j) (hpos : ∀ j, 0 < w j ↔ j ∈ S) (hsum : ∑ j, w j = 1)
    (hω : ∀ j ∈ S, ω ≤ w j) : IsSupportedWeight ω S w :=
  isSupportedWeight_iff.mpr ⟨h0, hpos, hsum, hω⟩

/-- The weights `demoWx` satisfy `IsSupportedWeight (1 / 4) demoVmm demoWx`. -/
theorem demo_isSupportedWeight_x : IsSupportedWeight (1 / 4 : ℝ) demoVmm demoWx :=
  fin8_isSupportedWeight (fun j ↦ by fin_cases j <;> norm_num [demoWx])
    (fun j ↦ by fin_cases j <;> simp [demoWx, demoVmm] <;> norm_num)
    (by simp [Fin.sum_univ_eight, demoWx]; norm_num)
    (fun j hj ↦ by fin_cases j <;> simp_all [demoWx, demoVmm] <;> norm_num)

/-- The weighted average of surviving states under `demoWx` equals `demoZ1 = [3.75, 1.75]^T`. -/
theorem demo_weighted_average_x :
    ∑ j : Fin 8, demoWx j • receivedVec demoAdv demoX demoXAdv 0 j = demoZ1 := by
  rw [Fin.sum_univ_eight]; ext ℓ; have h0 := demo_xRecv0_eq; have h1 := demo_xRecv1_eq
  fin_cases ℓ <;> simp [congrFun h0, congrFun h1, demoWx, demoZ1] <;> norm_num

/-- `demoG1 = [9.5, 1.5]^T` belongs to the convex subdifferential `∂f_1(z_1[k̂])`. -/
theorem demo_mem_euclideanSubdiff : demoG1 ∈ euclideanSubdiff (demoFunc 0) demoZ1 := by
  rw [mem_euclideanSubdiff_iff]; intro y
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [demoFunc, demoZ1, demoG1, Fin.val_zero, CharP.cast_eq_zero, zero_add,
    PiLp.sub_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (y.ofLp 0 - 3.75), sq_nonneg (y.ofLp 1 - 1.75)]

/-- Gradient descent step at `v_1` with `η[k̂] = 0.1` produces `demoX1Next = [2.8, 1.6]^T`. -/
theorem demo_gradient_step : demoZ1 - (0.1 : ℝ) • demoG1 = demoX1Next := by
  ext ℓ; fin_cases ℓ <;> simp [demoZ1, demoG1, demoX1Next] <;> norm_num

/-- Scalar min-max filtering of coordinate `0` at `v_1` retains `demoYmm0 = {0, 3, 4, 5}`. -/
theorem demo_isScalarMinMaxFilteredSet_zero :
    IsScalarMinMaxFilteredSet demoGraph 2
      (fun j ↦ (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 0) 0 demoYmm0 := by
  rw [demo_yRecv0_eq]
  refine isScalarMinMaxFilteredSet_iff.mpr ⟨{(6 : Fin 8), 7} ∪ {(1 : Fin 8), 2},
    isCoordMinMaxRemoved_iff.mpr ⟨_, _, ?_, ?_, rfl⟩, by ext j; fin_cases j <;> simp [demoYmm0]⟩
  all_goals rw [inClosedNeighborhood_demoGraph]
  · exact pair_isUpperTrim_two (by decide) (fun j hj ↦ by fin_cases j <;> simp_all)
      (fun j hj q hq ↦ by fin_cases j <;> fin_cases q <;> simp_all <;> norm_num)
  · exact pair_isLowerTrim_two (by decide) (fun j hj ↦ by fin_cases j <;> simp_all)
      (fun j hj q hq ↦ by fin_cases j <;> fin_cases q <;> simp_all <;> norm_num)

/-- Scalar min-max filtering of coordinate `1` at `v_1` retains `demoYmm1 = {0, 2, 3, 4, 7}`. -/
theorem demo_isScalarMinMaxFilteredSet_one :
    IsScalarMinMaxFilteredSet demoGraph 2
      (fun j ↦ (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 1) 0 demoYmm1 := by
  rw [demo_yRecv1_eq]
  refine isScalarMinMaxFilteredSet_iff.mpr ⟨{(5 : Fin 8), 6} ∪ {(1 : Fin 8)},
    isCoordMinMaxRemoved_iff.mpr ⟨_, _, ?_, ?_, rfl⟩, by ext j; fin_cases j <;> simp [demoYmm1]⟩
  all_goals rw [inClosedNeighborhood_demoGraph]
  · exact pair_isUpperTrim_two (by decide) (fun j hj ↦ by fin_cases j <;> simp_all)
      (fun j hj q hq ↦ by fin_cases j <;> fin_cases q <;> simp_all <;> norm_num)
  · exact isLowerTrim_iff.mpr ⟨fun j hj ↦ by fin_cases j <;> simp_all, by simp,
      fun _ j ⟨_, hjlt⟩ ↦ by fin_cases j <;> simp_all <;> linarith,
      fun j hj q hq ↦ by fin_cases j <;> fin_cases q <;> simp_all <;> norm_num⟩

/-- Uniform weights `demoWy0` (`0.25`) satisfy `IsSupportedWeight (1 / 4) demoYmm0 demoWy0`. -/
theorem demo_isSupportedWeight_y0 : IsSupportedWeight (1 / 4 : ℝ) demoYmm0 demoWy0 :=
  fin8_isSupportedWeight (fun j ↦ by fin_cases j <;> norm_num [demoWy0])
    (fun j ↦ by fin_cases j <;> simp [demoWy0, demoYmm0] <;> norm_num)
    (by simp [Fin.sum_univ_eight, demoWy0]; norm_num)
    (fun j hj ↦ by fin_cases j <;> simp_all [demoWy0, demoYmm0] <;> norm_num)

/-- Uniform weights `demoWy1` (`0.2`) satisfy `IsSupportedWeight (1 / 5) demoYmm1 demoWy1`. -/
theorem demo_isSupportedWeight_y1 : IsSupportedWeight (1 / 5 : ℝ) demoYmm1 demoWy1 :=
  fin8_isSupportedWeight (fun j ↦ by fin_cases j <;> norm_num [demoWy1])
    (fun j ↦ by fin_cases j <;> simp [demoWy1, demoYmm1] <;> norm_num)
    (by simp [Fin.sum_univ_eight, demoWy1]; norm_num)
    (fun j hj ↦ by fin_cases j <;> simp_all [demoWy1, demoYmm1] <;> norm_num)

/-- Coordinate-wise weighted averages of surviving auxiliary values at `v_1` yield `0` and `1.2`. -/
theorem demo_weighted_average_y :
    (∑ j : Fin 8, demoWy0 j * (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 0 =
        demoY1Next.ofLp 0) ∧
      (∑ j : Fin 8, demoWy1 j * (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 1 =
        demoY1Next.ofLp 1) := by
  have h0 := demo_yRecv0_eq; have h1 := demo_yRecv1_eq
  exact ⟨by simp [Fin.sum_univ_eight, congrFun h0, demoWy0, demoY1Next],
    by simp [Fin.sum_univ_eight, congrFun h1, demoWy1, demoY1Next]; norm_num⟩

/-- Complete summary of agent `v_1`'s update in the eight-agent worked example. -/
theorem demo_v1_complete_step :
    IsDistFilteredSet demoGraph 2 (demoY 0) (receivedVec demoAdv demoX demoXAdv 0) 0 demoVdist ∧
      IsVecMinMaxFilteredSet demoVdist (receivedVec demoAdv demoX demoXAdv 0) 0 2 demoVmm ∧
      IsSupportedWeight (1 / 4 : ℝ) demoVmm demoWx ∧
      (∑ j : Fin 8, demoWx j • receivedVec demoAdv demoX demoXAdv 0 j = demoZ1) ∧
      demoG1 ∈ euclideanSubdiff (demoFunc 0) demoZ1 ∧
      demoZ1 - (0.1 : ℝ) • demoG1 = demoX1Next ∧
      IsScalarMinMaxFilteredSet demoGraph 2
        (fun j ↦ (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 0) 0 demoYmm0 ∧
      IsScalarMinMaxFilteredSet demoGraph 2
        (fun j ↦ (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 1) 0 demoYmm1 ∧
      IsSupportedWeight (1 / 4 : ℝ) demoYmm0 demoWy0 ∧
      IsSupportedWeight (1 / 5 : ℝ) demoYmm1 demoWy1 ∧
      (∑ j : Fin 8, demoWy0 j * (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 0 = 0) ∧
      (∑ j : Fin 8, demoWy1 j * (receivedVec demoAdv demoY demoYAdv 0 j).ofLp 1 = 1.2) :=
  ⟨demo_isDistFilteredSet, demo_isVecMinMaxFilteredSet, demo_isSupportedWeight_x,
    demo_weighted_average_x, demo_mem_euclideanSubdiff, demo_gradient_step,
    demo_isScalarMinMaxFilteredSet_zero, demo_isScalarMinMaxFilteredSet_one,
    demo_isSupportedWeight_y0, demo_isSupportedWeight_y1,
    demo_weighted_average_y.1, demo_weighted_average_y.2⟩

end EightAgentExample

/-! ### Joint eleven-agent planar non-vacuity witness -/

section JointWitness

/-- Eleven-agent loopless complete network on `Fin 11`. -/
def witnessGraph : Digraph (Fin 11) := (Digraph.completeDigraph (Fin 11)).loopless
/-- Nonempty `1`-local Byzantine adversary set `{(10 : Fin 11)}`. -/
def witnessAdv : Set (Fin 11) := {(10 : Fin 11)}
/-- Distinct planar minimizer centers `c_i = [i, -i]^T` for `i : Fin 11`. -/
noncomputable def witnessCenter (i : Fin 11) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i.1 : ℝ), -(i.1 : ℝ)]
/-- Smooth convex `1`-Lipschitz pseudo-Huber objective `f_i(x) = √(‖x - c_i‖^2 + 1)` on `ℝ^2`. -/
noncomputable def witnessFunc (i : Fin 11) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖x - witnessCenter i‖ ^ 2 + 1)
/-- Harmonic step-size schedule `η[k] = 1 / (k + 1)`. -/
noncomputable def witnessStepSize (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- Distinct agents in `Fin 11` have distinct minimizer centers `witnessCenter i`. -/
theorem witnessCenter_injective : Function.Injective witnessCenter := fun i j hij ↦ by
  have h0 : (i.1 : ℝ) = (j.1 : ℝ) := by simpa [witnessCenter] using congrArg (fun v ↦ v.ofLp 0) hij
  exact Fin.ext (Nat.cast_injective h0)

private noncomputable def pseudoHuber {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖u‖ ^ 2 + 1)

private lemma pseudoHuber_subgradient {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    pseudoHuber u + inner ℝ (v - u) ((pseudoHuber u)⁻¹ • u) ≤ pseudoHuber v := by
  have hpos : 0 < pseudoHuber u := Real.sqrt_pos.mpr (by positivity)
  have hsq_u : pseudoHuber u ^ 2 = ‖u‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsq_v : pseudoHuber v ^ 2 = ‖v‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hcs : (inner ℝ v u) ^ 2 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq.mpr <|
      (abs_real_inner_le_norm v u).trans_eq (abs_of_nonneg (by positivity)).symm
  have hsq : (inner ℝ v u + 1) ^ 2 ≤ (pseudoHuber v * pseudoHuber u) ^ 2 := by
    rw [mul_pow, hsq_v, hsq_u]; nlinarith [real_inner_le_norm v u, sq_nonneg (‖v‖ - ‖u‖)]
  have hkey := (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hpos.le)).2
  rw [inner_sub_left, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcalc : pseudoHuber u + ((pseudoHuber u)⁻¹ * inner ℝ v u - (pseudoHuber u)⁻¹ * ‖u‖ ^ 2) =
      (pseudoHuber u)⁻¹ * (inner ℝ v u + 1) := by field_simp [hpos.ne']; linarith
  rw [hcalc]
  exact (mul_le_mul_of_nonneg_left hkey (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp)

private lemma pseudoHuber_sub_le_norm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    pseudoHuber v - pseudoHuber u ≤ ‖v - u‖ := by
  have h := pseudoHuber_subgradient v u
  have hpos : 0 < pseudoHuber v := Real.sqrt_pos.mpr (by positivity)
  have hle : ‖v‖ ≤ pseudoHuber v :=
    (Real.sqrt_sq (norm_nonneg v)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hnorm : ‖(pseudoHuber v)⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_one₀ hpos]; exact hle
  have hinner : inner ℝ (v - u) ((pseudoHuber v)⁻¹ • v) ≤ ‖v - u‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)
  rw [← neg_sub v u, inner_neg_left] at h; linarith

private lemma witnessFunc_convexOn (i : Fin 11) : ConvexOn ℝ Set.univ (witnessFunc i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y; let g := (pseudoHuber (z - witnessCenter i))⁻¹ • (z - witnessCenter i)
  have hx := pseudoHuber_subgradient (z - witnessCenter i) (x - witnessCenter i)
  have hy := pseudoHuber_subgradient (z - witnessCenter i) (y - witnessCenter i)
  simp only [sub_sub_sub_cancel_right] at hx hy
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by
          simp only [smul_sub, add_smul]; abel
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hzero : a * inner ℝ (x - z) g + b * inner ℝ (y - z) g = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcomb, inner_zero_left]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have h1 : (a + b) * pseudoHuber (z - witnessCenter i) = witnessFunc i z := by
    rw [hab, one_mul]; rfl
  dsimp only [g] at hzero; change witnessFunc i z ≤ a * witnessFunc i x + b * witnessFunc i y
  dsimp only [witnessFunc, pseudoHuber] at *; linarith

private lemma witnessFunc_argmin_eq_singleton (i : Fin 11) :
    {x : EuclideanSpace ℝ (Fin 2) | IsMinOn (witnessFunc i) Set.univ x} = {witnessCenter i} := by
  ext x; simp only [Set.mem_ofPred, Set.mem_singleton_iff, isMinOn_iff, Set.mem_univ, forall_const]
  refine ⟨fun hx ↦ ?_, fun h y ↦ by subst h; simp [witnessFunc]⟩
  have hle : witnessFunc i x ≤ 1 := by simpa [witnessFunc] using hx (witnessCenter i)
  have hsq := (Real.sq_sqrt (by positivity)).symm.trans_le
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2).trans_eq (one_pow 2))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - witnessCenter i)]))

private lemma witnessGraph_isRRobust_six : IsRRobust witnessGraph ((2 * 2 + 1) * 1 + 1) := by
  rw [isRRobust_iff]; intro S₁ S₂ hdisj h₁ h₂
  have huniv : (Set.univ : Set (Fin 11)).ncard = 11 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  have hsum : S₁.ncard + S₂.ncard ≤ 11 :=
    (Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂)).symm.trans_le
      ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq huniv)
  have hreach : ∀ {S : Set (Fin 11)}, S.Nonempty → S.ncard ≤ 5 → IsRReachable witnessGraph 6 S := by
    intro S ⟨v, hv⟩ hcard; refine isRReachable_iff.mpr ⟨v, hv, ?_⟩
    have hset : witnessGraph.inNeighborSet v \ S = Sᶜ := by
      ext u; simp only [Set.mem_sdiff, Set.mem_compl_iff, witnessGraph,
        Digraph.mem_inNeighborSet_iff, Digraph.loopless_adj, Digraph.completeDigraph_eq_top]
      exact ⟨fun h ↦ h.2, fun hu ↦ ⟨⟨trivial, fun huv ↦ hu (huv ▸ hv)⟩, hu⟩⟩
    have hcompl : Sᶜ.ncard + S.ncard = 11 := by
      rw [← Set.ncard_union_eq disjoint_compl_left (Set.toFinite Sᶜ) (Set.toFinite S),
        Set.compl_union_self, huniv]
    rw [hset]; omega
  by_cases hle : S₁.ncard ≤ 5
  exacts [Or.inl (hreach h₁ hle), Or.inr (hreach h₂ (by omega))]

private lemma witness_exists_min_regularObjective :
    ∃ xSol : EuclideanSpace ℝ (Fin 2),
      IsMinOn (regularObjective witnessAdv witnessFunc) Set.univ xSol := by
  classical
  let s : Finset (Fin 11) := (Set.toFinite witnessAdvᶜ).toFinset
  have hreg_eq : ∀ x, regularObjective witnessAdv witnessFunc x =
      (10 : ℝ)⁻¹ * ∑ i ∈ s, witnessFunc i x := fun x ↦ by
    have hnc : witnessAdvᶜ.ncard = 10 := by
      rw [Set.ncard_compl, Nat.card_eq_fintype_card, witnessAdv, Set.ncard_singleton]; decide
    have hsum : ∑ᶠ i ∈ witnessAdvᶜ, witnessFunc i x = ∑ i ∈ s, witnessFunc i x :=
      finsum_mem_eq_finite_toFinset_sum (f := fun i ↦ witnessFunc i x) (Set.toFinite _)
    rw [regularObjective_apply, hsum, hnc]; norm_num
  have hcont_sum : ∀ t : Finset (Fin 11), Continuous (fun x ↦ ∑ i ∈ t, witnessFunc i x) :=
    Finset.induction (by simpa using continuous_const) fun i t hit ih ↦ by
      simp_rw [Finset.sum_insert hit]
      exact (Real.continuous_sqrt.comp
        (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)).add ih
  have hcont : Continuous (regularObjective witnessAdv witnessFunc) := by
    rw [funext hreg_eq]; exact continuous_const.mul (hcont_sum s)
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | regularObjective witnessAdv witnessFunc x ≤ regularObjective witnessAdv witnessFunc 0}
  have hc0 : witnessCenter 0 = 0 := by ext ℓ; fin_cases ℓ <;> simp [witnessCenter]
  have hsub_ball : K ⊆ Metric.closedBall 0
      (10 * regularObjective witnessAdv witnessFunc 0) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0_le : witnessFunc 0 x ≤ ∑ i ∈ s, witnessFunc i x := Finset.single_le_sum
      (f := fun i ↦ witnessFunc i x) (fun _ _ ↦ Real.sqrt_nonneg _) (by simp [s, witnessAdv])
    have hnorm_le : ‖x‖ ≤ witnessFunc 0 x := by simpa [witnessFunc, hc0] using
      (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hx0 : regularObjective witnessAdv witnessFunc x ≤
        regularObjective witnessAdv witnessFunc 0 := hx
    rw [hreg_eq x] at hx0; linarith
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hcont continuous_const) (Metric.isBounded_closedBall.subset hsub_ball)
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := show _ ≤ _ from le_rfl
  obtain ⟨xSol, _, hminK⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  refine ⟨xSol, isMinOn_iff.mpr fun y _ ↦ ?_⟩
  by_cases hy : regularObjective witnessAdv witnessFunc y ≤
      regularObjective witnessAdv witnessFunc 0
  · exact isMinOn_iff.mp hminK y hy
  · exact (isMinOn_iff.mp hminK 0 h0K).trans (le_of_not_ge hy)

/-- Joint planar non-vacuity theorem on `Fin 11` in `ℝ^2` (`d = 2`, `F = 1`, `A = {10}`): all
network, adversary, robustness (`6`-robust and `3`-robust), convexity, bounded-argmin, subgradient
bound (`L = 1`), harmonic step-size, global-solution, initialization, and universal trajectory
existence hypotheses hold simultaneously. -/
theorem joint_2d_resilient_witness :
    witnessGraph.IsLoopless ∧ 2 ≤ Fintype.card (Fin 11) ∧ 0 < (2 : ℕ) ∧ 0 < (1 : ℕ) ∧
      witnessAdv.Nonempty ∧ witnessAdvᶜ.Nonempty ∧ Function.Injective witnessCenter ∧
      IsFLocal witnessGraph witnessAdv 1 ∧
      IsRRobust witnessGraph ((2 * 2 + 1) * 1 + 1) ∧ IsRRobust witnessGraph (2 * 1 + 1) ∧
      HasConvexBoundedArgmin witnessFunc ∧ HasBoundedSubgradients witnessFunc 1 ∧
      IsHarmonicStepSize witnessStepSize ∧
      (∃ xSol : EuclideanSpace ℝ (Fin 2),
        IsMinOn (regularObjective witnessAdv witnessFunc) Set.univ xSol) ∧
      (∀ xAdv yAdv : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2),
        ∃ x z g y : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2),
          IsApproxMinInit witnessAdv witnessFunc witnessCenter witnessCenter 0 (x 0) (y 0) ∧
            IsDMMTrajectory witnessGraph witnessAdv witnessFunc witnessStepSize 1 (1 / 11 : ℝ)
              x z g y xAdv yAdv) ∧
      (∀ xAdv yAdv : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2),
        ∃ x z g y : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2),
          IsApproxMinInit witnessAdv witnessFunc witnessCenter witnessCenter 0 (x 0) (y 0) ∧
            IsDFTrajectory witnessGraph witnessAdv witnessFunc witnessStepSize 1 (1 / 11 : ℝ)
              x z g y xAdv yAdv) := by
  have hmin : ∀ i : Fin 11, IsMinOn (witnessFunc i) Set.univ (witnessCenter i) := fun i ↦
    (witnessFunc_argmin_eq_singleton i ▸ Set.mem_singleton (witnessCenter i) :
      witnessCenter i ∈ {x | IsMinOn (witnessFunc i) Set.univ x})
  have hinit : IsApproxMinInit witnessAdv witnessFunc witnessCenter witnessCenter 0
      witnessCenter witnessCenter :=
    isApproxMinInit_iff.mpr ⟨le_rfl, fun i _ ↦ ⟨hmin i, by simp, rfl, rfl⟩⟩
  have hcard11 : ((Fintype.card (Fin 11) : ℝ)⁻¹) = (1 / 11 : ℝ) := by norm_num
  refine ⟨Digraph.isLoopless_loopless _, by decide, Nat.zero_lt_two, Nat.zero_lt_one,
    ⟨10, rfl⟩, ⟨0, by simp [witnessAdv]⟩, witnessCenter_injective,
    isFLocal_iff.mpr fun _ _ ↦ (Set.ncard_le_ncard Set.inter_subset_right
      (Set.toFinite witnessAdv)).trans (by simp [witnessAdv]),
    witnessGraph_isRRobust_six, witnessGraph_isRRobust_six.mono (by decide),
    hasConvexBoundedArgmin_iff.mpr fun i ↦ (witnessFunc_argmin_eq_singleton i).symm ▸
      ⟨witnessFunc_convexOn i, Set.singleton_nonempty _, Bornology.isBounded_singleton⟩,
    hasBoundedSubgradients_iff.mpr ⟨zero_lt_one, fun i x g hg ↦ by
      have hsub := (mem_euclideanSubdiff_iff.mp hg) (x + g)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
      have hlip := pseudoHuber_sub_le_norm (x - witnessCenter i) (x + g - witnessCenter i)
      have hdiff : x + g - witnessCenter i - (x - witnessCenter i) = g := by abel
      rw [hdiff] at hlip; dsimp only [witnessFunc, pseudoHuber] at hsub hlip
      nlinarith [norm_nonneg g, sq_nonneg (‖g‖ - 1)]⟩,
    isHarmonicStepSize_iff.mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ rfl⟩,
    witness_exists_min_regularObjective, ?_, ?_⟩
  · intro xAdv yAdv
    obtain ⟨x, z, g, y, hx0, hy0, htraj⟩ :=
      exists_isDMMTrajectory witnessGraph witnessAdv witnessFunc witnessFunc_convexOn
        witnessStepSize 1 witnessCenter witnessCenter xAdv yAdv
    rw [hcard11] at htraj; exact ⟨x, z, g, y, hx0.symm ▸ hy0.symm ▸ hinit, htraj⟩
  · intro xAdv yAdv
    obtain ⟨x, z, g, y, hx0, hy0, htraj⟩ :=
      exists_isDFTrajectory witnessGraph witnessAdv witnessFunc witnessFunc_convexOn
        witnessStepSize 1 witnessCenter witnessCenter xAdv yAdv
    rw [hcard11] at htraj; exact ⟨x, z, g, y, hx0.symm ▸ hy0.symm ▸ hinit, htraj⟩

/-- Existential packaging of the eleven-agent two-dimensional resilient distributed optimization
instance satisfying all standing and algorithm-specific hypotheses simultaneously. -/
theorem exists_joint_2d_resilient_instance :
    ∃ (G : Digraph (Fin 11)) (A : Set (Fin 11)) (c : Fin 11 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 11 → EuclideanSpace ℝ (Fin 2) → ℝ) (η : ℕ → ℝ),
      G.IsLoopless ∧ A.Nonempty ∧ Aᶜ.Nonempty ∧ Function.Injective c ∧
        IsFLocal G A 1 ∧ IsRRobust G ((2 * 2 + 1) * 1 + 1) ∧ IsRRobust G (2 * 1 + 1) ∧
        HasConvexBoundedArgmin f ∧ HasBoundedSubgradients f 1 ∧ IsHarmonicStepSize η ∧
        (∃ xSol : EuclideanSpace ℝ (Fin 2), IsMinOn (regularObjective A f) Set.univ xSol) ∧
        (∀ xAdv yAdv : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2),
          ∃ x z g y : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2),
            IsApproxMinInit A f c c 0 (x 0) (y 0) ∧
              IsDMMTrajectory G A f η 1 (1 / 11 : ℝ) x z g y xAdv yAdv) ∧
        (∀ xAdv yAdv : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2),
          ∃ x z g y : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2),
            IsApproxMinInit A f c c 0 (x 0) (y 0) ∧
              IsDFTrajectory G A f η 1 (1 / 11 : ℝ) x z g y xAdv yAdv) := by
  rcases joint_2d_resilient_witness with
    ⟨hLoopless, -, -, -, hA, hAc, hInj, hLoc, hRob6, hRob3, hConv, hSub, hStep, hSol, hDMM, hDF⟩
  exact ⟨_, _, _, _, _,
    hLoopless, hA, hAc, hInj, hLoc, hRob6, hRob3, hConv, hSub, hStep, hSol, hDMM, hDF⟩

end JointWitness

end Papers.arxiv_2403_06502
