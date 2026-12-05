module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajitesh Srivastava, Shang-Hua Teng,
   "Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization",
   arXiv:2410.19205, https://arxiv.org/abs/2410.19205. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19205.TreeProductAnalysis

/-!
# Uniform-Unit-Utility Case-2 Refutation of Theorems `thm:small_deg` and `thm:gen-immunization`

On the concrete bounded-degree DAG `treeProductDigraph 153 144 604` (total degree at most `3`,
uniform edge probability `3/4`, corrected maximum effective degree `0 < λ ≤ 7`, uniform unit node
utilities `a_v = 1`, and budget `k = 2^144`), this module proves unconditional standard-Lean-axioms
refutations of both headline approximation theorems of arXiv:2410.19205:

* `nodeImmunization_standing_nonvacuous`: standing-hypothesis non-vacuity witness confirming
  `totalDegree ≤ 3`, `0 < maxEffectiveDegree ≤ 7`, `Disjoint S* I`, and `|S*| = 2^144`.
* `not_greedy_nodeImmunization_approx`: for EVERY valid `2^144`-step greedy sequence `S` over any
  candidate set `U` containing the target roots (in particular `U = Finset.univ` or `U = V \ I`),
  `π(S(2^144)) < (1 - exp(-φ(λ))) · π(S*)`, refuting **Theorem `thm:small_deg`**
  (`main.tex:498-500`).
* `not_submodularGreedy_nodeImmunization_approx`: specialization to `Cslib`'s `submodularGreedy`.
* `not_greedy_groupImmunization_approx`: uniform-unit-utility corollary refuting **Theorem
  `thm:gen-immunization`** (`main.tex:660-662`) via `singletonGroup`.
-/

open Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

public section

/-! ## Modular Gain Comparisons and Objective Bounds on `TreeProductDAG` -/

section GreedyStepHelpers

private lemma tp_prob_botRoot (h r w : ℕ) (m : BinLeaf h) :
    liveProb (treeProductIC h r w)
      (fun H ↦ TreeProductV.botNode m (treeRoot r) ∈ liveReachable H (treeProductSeeds h r w)) =
      1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r := by
  rw [← liveProb_upTree_not_reach (treeProductIC h r w) (upTreeIndep_treeProduct h r w m),
    ← liveProb_not]
  refine liveProb_congr_of_le (treeProductIC h r w) fun H hle ↦ ?_
  rw [tp_reach_botRoot_iff hle m]
  push Not; rfl

private lemma tp_sum_blocks {h r w : ℕ} (g : TreeProductV h r w → ℝ) :
    ∑ v : TreeProductV h r w, g v =
      (∑ j : BinLeaf r, g (.seed j)) +
      (∑ p : BinLeaf r × BinTreeNode h, g (.topNode p.1 p.2)) +
      (∑ p : BinLeaf h × BinTreeNode r, g (.botNode p.1 p.2)) +
      (∑ m : BinLeaf h, ∑ u : BinTreeNode w, g (.hangNode m u)) := by
  have hdecomp := Fintype.sum_equiv (treeProductVEquiv h r w) g
    (fun x ↦ g ((treeProductVEquiv h r w).symm x)) (fun v ↦ by simp)
  rw [hdecomp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [treeProductVEquiv_symm_seed, treeProductVEquiv_symm_topNode,
    treeProductVEquiv_symm_botNode, treeProductVEquiv_symm_hangNode]
  rw [Fintype.sum_prod_type (f := fun p : BinLeaf h × BinTreeNode w ↦ g (.hangNode p.1 p.2))]
  ring

private lemma tp_nonHang_sum_le {h r w : ℕ} (g : TreeProductV h r w → ℝ) (hg : ∀ v, g v ≤ 1) :
    (∑ j : BinLeaf r, g (.seed j)) +
    (∑ p : BinLeaf r × BinTreeNode h, g (.topNode p.1 p.2)) +
    (∑ p : BinLeaf h × BinTreeNode r, g (.botNode p.1 p.2)) ≤
      (5 : ℝ) * (2 : ℝ) ^ (r + h) := by
  have h1 : ∑ j : BinLeaf r, g (.seed j) ≤ (Fintype.card (BinLeaf r) : ℝ) := by
    calc ∑ j : BinLeaf r, g (.seed j) ≤ ∑ _ : BinLeaf r, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ hg _
      _ = (Fintype.card (BinLeaf r) : ℝ) := by simp
  have h2 : ∑ p : BinLeaf r × BinTreeNode h, g (.topNode p.1 p.2) ≤
      ((Fintype.card (BinLeaf r) * Fintype.card (BinTreeNode h) : ℕ) : ℝ) := by
    calc ∑ p : BinLeaf r × BinTreeNode h, g (.topNode p.1 p.2)
        ≤ ∑ _ : BinLeaf r × BinTreeNode h, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hg _
      _ = ((Fintype.card (BinLeaf r) * Fintype.card (BinTreeNode h) : ℕ) : ℝ) := by
          simp [Fintype.card_prod]
  have h3 : ∑ p : BinLeaf h × BinTreeNode r, g (.botNode p.1 p.2) ≤
      ((Fintype.card (BinLeaf h) * Fintype.card (BinTreeNode r) : ℕ) : ℝ) := by
    calc ∑ p : BinLeaf h × BinTreeNode r, g (.botNode p.1 p.2)
        ≤ ∑ _ : BinLeaf h × BinTreeNode r, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hg _
      _ = ((Fintype.card (BinLeaf h) * Fintype.card (BinTreeNode r) : ℕ) : ℝ) := by
          simp [Fintype.card_prod]
  have hnat : Fintype.card (BinLeaf r) +
      Fintype.card (BinLeaf r) * Fintype.card (BinTreeNode h) +
      Fintype.card (BinLeaf h) * Fintype.card (BinTreeNode r) ≤ 5 * 2 ^ (r + h) := by
    have hc1 := card_binLeaf r
    have hc2 := card_binLeaf h
    have hc3 := card_binTreeNode_le h
    have hc4 := card_binTreeNode_le r
    have hm1 : Fintype.card (BinLeaf r) * Fintype.card (BinTreeNode h) ≤ 2 ^ r * 2 ^ (h + 1) := by
      rw [hc1]; exact Nat.mul_le_mul_left _ hc3
    have hm2 : Fintype.card (BinLeaf h) * Fintype.card (BinTreeNode r) ≤ 2 ^ h * 2 ^ (r + 1) := by
      rw [hc2]; exact Nat.mul_le_mul_left _ hc4
    have hp1 : 2 ^ r ≤ 2 ^ (r + h) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ r * 2 ^ (h + 1) = 2 * 2 ^ (r + h) := by
      rw [← Nat.pow_add, show r + (h + 1) = (r + h) + 1 by omega, pow_succ']
    have hp3 : 2 ^ h * 2 ^ (r + 1) = 2 * 2 ^ (r + h) := by
      rw [← Nat.pow_add, show h + (r + 1) = (r + h) + 1 by omega, pow_succ']
    rw [hc1] at *; omega
  have hreal : ((Fintype.card (BinLeaf r) +
      Fintype.card (BinLeaf r) * Fintype.card (BinTreeNode h) +
      Fintype.card (BinLeaf h) * Fintype.card (BinTreeNode r) : ℕ) : ℝ) ≤
      (5 : ℝ) * (2 : ℝ) ^ (r + h) := by exact_mod_cast hnat
  have hcast :
      (Fintype.card (BinLeaf r) : ℝ) +
      ((Fintype.card (BinLeaf r) * Fintype.card (BinTreeNode h) : ℕ) : ℝ) +
      ((Fintype.card (BinLeaf h) * Fintype.card (BinTreeNode r) : ℕ) : ℝ) =
      ((Fintype.card (BinLeaf r) +
        Fintype.card (BinLeaf r) * Fintype.card (BinTreeNode h) +
        Fintype.card (BinLeaf h) * Fintype.card (BinTreeNode r) : ℕ) : ℝ) := by
    push_cast; ring
  linarith

private lemma tp_gain_root_ge {h r w : ℕ} {T : Finset (TreeProductV h r w)}
    (hT : IsTargetRootSet T) {m₁ : BinLeaf h}
    (hm₁ : TreeProductV.botNode m₁ (treeRoot r) ∉ T) :
    (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) * (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) ≤
      immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w)
          (insert (.botNode m₁ (treeRoot r)) T) -
        immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w) T := by
  classical
  rw [tp_marginalGain_eq_sum]
  have hT_noHang : ∀ v : BinTreeNode w, TreeProductV.hangNode m₁ v ∉ T := by
    intro v hmem; rcases hT _ hmem with ⟨_, hbad⟩; cases hbad
  have hpm1 : liveProb (treeProductIC h r w)
      (fun H ↦ marginalBlock H (treeProductSeeds h r w) (.botNode m₁ (treeRoot r))
        {.botNode m₁ (treeRoot r)} T) = 1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r := by
    rw [← tp_prob_botRoot h r w m₁]
    refine liveProb_congr_of_le (treeProductIC h r w) fun H hle ↦ ?_
    simp only [marginalBlock_iff, blocksTarget_iff, mem_savedNodes]
    rw [tp_surviving_botRoot_iff_of_targetRoots hle hT m₁]
    constructor
    · exact fun h ↦ h.1.1
    · intro hr
      refine ⟨⟨hr, fun hsurv ↦ ?_⟩, fun hblk ↦ hblk.2 ⟨hm₁, (tp_reach_botRoot_iff hle m₁).mp hr⟩⟩
      rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
      cases hp with
      | refl =>
        exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      | tail _ hstep => exact hstep.2.2 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hhang_m1 := tp_hang_marginal_factor (S := T) (x := .botNode m₁ (treeRoot r))
    (m := m₁) hT_noHang (fun _ hbad ↦ by cases hbad)
  rw [hpm1] at hhang_m1
  have hdisj_sub : Disjoint ({TreeProductV.botNode m₁ (treeRoot r)} :
      Finset (TreeProductV h r w)) (Finset.univ.image (TreeProductV.hangNode m₁)) := by
    rw [Finset.disjoint_singleton_left]
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, hbad⟩; cases hbad
  have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({TreeProductV.botNode m₁ (treeRoot r)} ∪
      Finset.univ.image (TreeProductV.hangNode m₁)))
    (fun t _ _ ↦ liveProb_nonneg (treeProductIC h r w)
      (fun H ↦ marginalBlock H (treeProductSeeds h r w) t {.botNode m₁ (treeRoot r)} T))
  rw [Finset.sum_union hdisj_sub, Finset.sum_singleton,
    Finset.sum_image (fun _ _ _ _ hEq ↦ hangNode_inj m₁ hEq), hpm1, hhang_m1] at hle_sum
  linarith

private lemma tp_gain_hangNode_lt {h r w : ℕ}
    (hq : qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r ≤ 1 / 4)
    {T : Finset (TreeProductV h r w)} (m₀ : BinLeaf h) (u₀ : BinTreeNode w) :
    immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w)
        (insert (.hangNode m₀ u₀) T) -
      immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w) T <
      (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
  classical
  set IC := treeProductIC h r w
  set I := treeProductSeeds h r w
  rw [tp_marginalGain_eq_sum, tp_sum_blocks]
  have hzero_out : ∀ t : TreeProductV h r w,
      (¬ ∃ u : BinTreeNode w, t = .hangNode m₀ u) →
      liveProb IC (fun H ↦ marginalBlock H I t {.hangNode m₀ u₀} T) = 0 := by
    intro t ht
    rw [← liveProb_false IC]
    refine liveProb_congr_of_le IC fun H hle ↦ ?_
    simp only [iff_false]
    rintro ⟨h1, h2⟩
    rcases mem_savedNodes.mp h1 with ⟨hreach, hnotSurv⟩
    refine h2 (mem_savedNodes.mpr ⟨hreach, fun hsurv ↦ hnotSurv ?_⟩)
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    have hconv : ∀ {y : TreeProductV h r w},
        Relation.ReflTransGen (removeNodes H T).Adj s y →
        (¬ ∃ u : BinTreeNode w, y = .hangNode m₀ u) →
        Relation.ReflTransGen (removeNodes H ({.hangNode m₀ u₀} ∪ T)).Adj s y := by
      intro y hpy hy
      induction hpy with
      | refl => exact .refl
      | @tail a b _ hab ihp =>
        have ha : ¬ ∃ u : BinTreeNode w, a = .hangNode m₀ u := by
          rintro ⟨u, rfl⟩
          rcases tp_hang_closed hle hab.1 with ⟨v, rfl, _⟩
          exact hy ⟨v, rfl⟩
        have ha' : a ∉ ({TreeProductV.hangNode m₀ u₀} ∪ T) := by
          rw [Finset.mem_union, Finset.mem_singleton]
          rintro (rfl | hmem)
          · exact ha ⟨u₀, rfl⟩
          · exact hab.2.1 hmem
        have hb' : b ∉ ({TreeProductV.hangNode m₀ u₀} ∪ T) := by
          rw [Finset.mem_union, Finset.mem_singleton]
          rintro (rfl | hmem)
          · exact hy ⟨u₀, rfl⟩
          · exact hab.2.2 hmem
        exact (ihp ha).tail ⟨hab.1, ha', hb'⟩
    have hs' : s ∈ I \ ({.hangNode m₀ u₀} ∪ T) := by
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, ?_⟩
      rw [Finset.mem_union, Finset.mem_singleton]
      rintro (rfl | hmem)
      · rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨_, _, hbad⟩; cases hbad
      · exact (Finset.mem_sdiff.mp hs).2 hmem
    exact mem_survivingNodes.mpr ⟨s, hs', hconv hp ht⟩
  have h01 : ∑ j : BinLeaf r,
      liveProb IC (fun H ↦ marginalBlock H I (.seed j) {.hangNode m₀ u₀} T) =
      0 := Finset.sum_eq_zero fun _ _ ↦ hzero_out _ (by rintro ⟨_, hbad⟩; cases hbad)
  have h02 : ∑ p : BinLeaf r × BinTreeNode h,
      liveProb IC (fun H ↦ marginalBlock H I (.topNode p.1 p.2) {.hangNode m₀ u₀} T) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ hzero_out _ (by rintro ⟨_, hbad⟩; cases hbad)
  have h03 : ∑ p : BinLeaf h × BinTreeNode r,
      liveProb IC (fun H ↦ marginalBlock H I (.botNode p.1 p.2) {.hangNode m₀ u₀} T) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ hzero_out _ (by rintro ⟨_, hbad⟩; cases hbad)
  have h04 : ∑ m : BinLeaf h, ∑ u : BinTreeNode w,
      liveProb IC (fun H ↦ marginalBlock H I (.hangNode m u) {.hangNode m₀ u₀} T) =
      ∑ u : BinTreeNode w,
        liveProb IC (fun H ↦ marginalBlock H I (.hangNode m₀ u) {.hangNode m₀ u₀} T) := by
    rw [Finset.sum_eq_single m₀]
    · intro m _ hne
      refine Finset.sum_eq_zero fun u _ ↦ hzero_out _ ?_
      rintro ⟨_, hEq⟩; injection hEq with hm _; exact hne hm
    · intro hmem; exact False.elim (hmem (Finset.mem_univ m₀))
  rw [h01, h02, h03, h04, zero_add, zero_add, zero_add]
  have hfac := tp_hang_blocks_factor (h := h) (r := r) (w := w)
    (T := {.botNode m₀ (treeRoot r)}) (m := m₀) (fun _ hmem ↦ by
      have := Finset.mem_singleton.mp hmem; cases this)
  have hblk_root : liveProb IC (fun H ↦ blocksTarget H I (.botNode m₀ (treeRoot r))
      {.botNode m₀ (treeRoot r)}) = 1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r := by
    rw [← tp_prob_botRoot h r w m₀]
    refine liveProb_congr_of_le IC fun H _ ↦ ?_
    simp only [blocksTarget_iff, mem_savedNodes]
    refine ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun hsurv ↦ ?_⟩⟩
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    cases hp with
    | refl => exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_singleton_self _)
    | tail _ hstep => exact hstep.2.2 (Finset.mem_singleton_self _)
  rw [hblk_root] at hfac
  have hle_reach : ∑ u : BinTreeNode w,
      liveProb IC (fun H ↦ marginalBlock H I (.hangNode m₀ u) {.hangNode m₀ u₀} T) ≤
      (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) * ((3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
    rw [← hfac]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have h1 : liveProb IC (fun H ↦ marginalBlock H I (.hangNode m₀ u) {.hangNode m₀ u₀} T) ≤
        liveProb IC (fun H ↦ TreeProductV.hangNode m₀ u ∈ liveReachable H I) :=
      liveProb_mono IC fun H h ↦ (mem_savedNodes.mp h.1).1
    have h2 : liveProb IC (fun H ↦ TreeProductV.hangNode m₀ u ∈ liveReachable H I) =
        liveProb IC (fun H ↦ blocksTarget H I (.hangNode m₀ u) {.botNode m₀ (treeRoot r)}) := by
      refine liveProb_congr_of_le IC fun H hle ↦ ?_
      simp only [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty]
      rw [tp_surviving_hangNode_iff hle (fun _ ↦ Finset.notMem_empty _) u,
        tp_surviving_hangNode_iff hle (fun _ hmem ↦ by
          have := Finset.mem_singleton.mp hmem; cases this) u]
      have hnotSurv : TreeProductV.botNode m₀ (treeRoot r) ∉
          survivingNodes H I {.botNode m₀ (treeRoot r)} := by
        intro hsurv
        rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
        cases hp with
        | refl => exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_singleton_self _)
        | tail _ hstep => exact hstep.2.2 (Finset.mem_singleton_self _)
      exact ⟨fun hA ↦ ⟨hA, fun hB ↦ hnotSurv hB.1⟩, fun hAB ↦ hAB.1⟩
    linarith
  linarith

private lemma tp_gain_botNonRoot_lt {h r w : ℕ}
    (hq_prev : qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r ≤ 1 / 4)
    (hq_cur : qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1) ≤ 1 / 4)
    (hW_big : (5 : ℝ) * (2 : ℝ) ^ (r + 1 + h) <
      (1 / 2 : ℝ) * (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w))
    {T : Finset (TreeProductV h (r + 1) w)} (hT : IsTargetRootSet T)
    (m₀ : BinLeaf h) {u₀ : BinTreeNode (r + 1)} (hu₀ : u₀ ≠ .root) :
    immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1) (treeProductSeeds h (r + 1) w)
        (insert (.botNode m₀ u₀) T) -
      immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1) (treeProductSeeds h (r + 1) w) T <
      (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
  classical
  set IC := treeProductIC h (r + 1) w
  set I := treeProductSeeds h (r + 1) w
  set q := qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)
  set W := downTreeExpVal (3 / 4) w
  have hT_noHang : ∀ (m : BinLeaf h) (v : BinTreeNode w), TreeProductV.hangNode m v ∉ T := by
    intro m v hmem; rcases hT _ hmem with ⟨_, hbad⟩; cases hbad
  have hzero_other : ∀ m : BinLeaf h, m ≠ m₀ →
      liveProb IC (fun H ↦ marginalBlock H I (.botNode m (treeRoot (r + 1)))
        {.botNode m₀ u₀} T) = 0 := by
    intro m hne
    rw [← liveProb_false IC]
    refine liveProb_congr_of_le IC fun H hle ↦ ?_
    simp only [iff_false]
    rintro ⟨h1, h2⟩
    rcases mem_savedNodes.mp h1 with ⟨hreach, hnotSurv⟩
    refine h2 (mem_savedNodes.mpr ⟨hreach, fun hsurv ↦ hnotSurv ?_⟩)
    rcases (tp_surviving_botRoot_iff_of_targetRoots hle hT m).mp hsurv with ⟨hnotS, j, hjr⟩
    refine tp_surviving_botRoot_of_leaf_avoiding hjr
      (fun hmem ↦ by
        rcases Finset.mem_union.mp hmem with h1 | h2
        · cases Finset.mem_singleton.mp h1
        · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
      (fun u hmem ↦ by
        rcases Finset.mem_union.mp hmem with h1 | h2
        · cases Finset.mem_singleton.mp h1
        · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
      (fun u _ hmem ↦ by
        rcases Finset.mem_union.mp hmem with h1 | h2
        · have hEq := Finset.mem_singleton.mp h1
          injection hEq with hm _; exact hne hm
        · rcases hT _ h2 with ⟨m', hEq⟩
          injection hEq with hm hu; subst hm; subst hu; exact hnotS h2)
  have hprob_m₀_le : liveProb IC (fun H ↦ marginalBlock H I (.botNode m₀ (treeRoot (r + 1)))
      {.botNode m₀ u₀} T) ≤ (1 - q) - 9 / 16 := by
    have hLR := liveProb_bot_left_right_reach h r w m₀
    cases u₀ with
    | root => exact False.elim (hu₀ rfl)
    | left u' =>
      have hdisj : ∀ H, H ≤ treeProductDigraph h (r + 1) w →
          ¬ (marginalBlock H I (.botNode m₀ (treeRoot (r + 1))) {.botNode m₀ (.left u')} T ∧
            ∃ l' : BinLeaf r, upTreeLeafReaches (.botNode m₀) (tpLeafAct h (r + 1) w m₀) H
              (.r l')) := by
        intro H hle ⟨hmb, l', hl'⟩
        have hmb1 := mem_savedNodes.mp hmb.1
        by_cases hmemS : TreeProductV.botNode m₀ (treeRoot (r + 1)) ∈ T
        · exact hmb.2 (mem_savedNodes.mpr ⟨hmb1.1, fun hsurv ↦ by
            rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
            cases hp with
            | refl => exact (Finset.mem_sdiff.mp hs).2 hmemS
            | tail _ hstep => exact hstep.2.2 hmemS⟩)
        · refine hmb1.2 (tp_surviving_botRoot_of_leaf_avoiding hl'
            (fun hmem ↦ by
              rcases Finset.mem_union.mp hmem with h1 | h2
              · cases Finset.mem_singleton.mp h1
              · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
            (fun v hmem ↦ by
              rcases Finset.mem_union.mp hmem with h1 | h2
              · cases Finset.mem_singleton.mp h1
              · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
            (fun v hpv hmem ↦ ?_))
          have hstayR : ∀ {z : BinTreeNode (r + 1)},
              Relation.ReflTransGen
                (fun a b : BinTreeNode (r + 1) ↦
                  upTreeAdj a b ∧ H.Adj (.botNode m₀ a) (.botNode m₀ b))
                (.right (leafNode l')) z →
              z = .root ∨ ∃ z' : BinTreeNode r, z = .right z' := by
            intro z hpz
            induction hpz with
            | refl => exact Or.inr ⟨leafNode l', rfl⟩
            | tail _ hs ihz =>
              rcases ihz with rfl | ⟨a', rfl⟩
              · exact False.elim (not_upTreeAdj_root _ hs.1)
              · rcases hs.1 with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, b', _, rfl, _⟩
                · cases h1
                · exact Or.inl rfl
                · cases h1
                · exact Or.inr ⟨b', rfl⟩
          rcases Finset.mem_union.mp hmem with h1 | h2
          · have hv : v = .left u' := by have := Finset.mem_singleton.mp h1; injection this
            rcases hstayR hpv with hbad | ⟨_, hbad⟩ <;> (rw [hv] at hbad; cases hbad)
          · rcases hT _ h2 with ⟨m', hEq⟩
            injection hEq with hm hv; subst hm; subst hv; exact hmemS h2
      have hle_sum :
          liveProb IC (fun H ↦ marginalBlock H I (.botNode m₀ (treeRoot (r + 1)))
              {.botNode m₀ (.left u')} T) +
          liveProb IC (fun H ↦ ∃ l' : BinLeaf r,
              upTreeLeafReaches (.botNode m₀) (tpLeafAct h (r + 1) w m₀) H (.r l')) ≤ 1 - q := by
        rw [← tp_prob_botRoot h (r + 1) w m₀]
        have hadd : liveProb IC (fun H ↦
            (H ≤ treeProductDigraph h (r + 1) w ∧
              marginalBlock H I (.botNode m₀ (treeRoot (r + 1))) {.botNode m₀ (.left u')} T) ∨
            (H ≤ treeProductDigraph h (r + 1) w ∧
              ∃ l' : BinLeaf r, upTreeLeafReaches (.botNode m₀)
                (tpLeafAct h (r + 1) w m₀) H (.r l'))) =
            liveProb IC (fun H ↦ marginalBlock H I (.botNode m₀ (treeRoot (r + 1)))
                {.botNode m₀ (.left u')} T) +
            liveProb IC (fun H ↦ ∃ l' : BinLeaf r,
                upTreeLeafReaches (.botNode m₀) (tpLeafAct h (r + 1) w m₀) H (.r l')) := by
          rw [liveProb_or_of_disjoint IC (fun H hb ↦ hdisj H hb.1.1 ⟨hb.1.2, hb.2.2⟩)]
          congr 1
          · exact liveProb_congr_of_le IC fun H hle ↦ by simp [hle]
          · exact liveProb_congr_of_le IC fun H hle ↦ by simp [hle]
        rw [← hadd]
        refine liveProb_mono IC fun H hOr ↦ ?_
        rcases hOr with ⟨_, hmb⟩ | ⟨hle, l', hl'⟩
        · exact (mem_savedNodes.mp hmb.1).1
        · exact (tp_reach_botRoot_iff hle m₀).mpr ⟨.r l', hl'⟩
      rw [hLR.2] at hle_sum
      linarith
    | right u' =>
      have hdisj : ∀ H, H ≤ treeProductDigraph h (r + 1) w →
          ¬ (marginalBlock H I (.botNode m₀ (treeRoot (r + 1))) {.botNode m₀ (.right u')} T ∧
            ∃ l' : BinLeaf r, upTreeLeafReaches (.botNode m₀) (tpLeafAct h (r + 1) w m₀) H
              (.l l')) := by
        intro H hle ⟨hmb, l', hl'⟩
        have hmb1 := mem_savedNodes.mp hmb.1
        by_cases hmemS : TreeProductV.botNode m₀ (treeRoot (r + 1)) ∈ T
        · exact hmb.2 (mem_savedNodes.mpr ⟨hmb1.1, fun hsurv ↦ by
            rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
            cases hp with
            | refl => exact (Finset.mem_sdiff.mp hs).2 hmemS
            | tail _ hstep => exact hstep.2.2 hmemS⟩)
        · refine hmb1.2 (tp_surviving_botRoot_of_leaf_avoiding hl'
            (fun hmem ↦ by
              rcases Finset.mem_union.mp hmem with h1 | h2
              · cases Finset.mem_singleton.mp h1
              · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
            (fun v hmem ↦ by
              rcases Finset.mem_union.mp hmem with h1 | h2
              · cases Finset.mem_singleton.mp h1
              · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
            (fun v hpv hmem ↦ ?_))
          have hstayL : ∀ {z : BinTreeNode (r + 1)},
              Relation.ReflTransGen
                (fun a b : BinTreeNode (r + 1) ↦
                  upTreeAdj a b ∧ H.Adj (.botNode m₀ a) (.botNode m₀ b))
                (.left (leafNode l')) z →
              z = .root ∨ ∃ z' : BinTreeNode r, z = .left z' := by
            intro z hpz
            induction hpz with
            | refl => exact Or.inr ⟨leafNode l', rfl⟩
            | tail _ hs ihz =>
              rcases ihz with rfl | ⟨a', rfl⟩
              · exact False.elim (not_upTreeAdj_root _ hs.1)
              · rcases hs.1 with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, b', _, rfl, _⟩ | ⟨_, _, h1, _, _⟩
                · exact Or.inl rfl
                · cases h1
                · exact Or.inr ⟨b', rfl⟩
                · cases h1
          rcases Finset.mem_union.mp hmem with h1 | h2
          · have hv : v = .right u' := by have := Finset.mem_singleton.mp h1; injection this
            rcases hstayL hpv with hbad | ⟨_, hbad⟩ <;> (rw [hv] at hbad; cases hbad)
          · rcases hT _ h2 with ⟨m', hEq⟩
            injection hEq with hm hv; subst hm; subst hv; exact hmemS h2
      have hle_sum :
          liveProb IC (fun H ↦ marginalBlock H I (.botNode m₀ (treeRoot (r + 1)))
              {.botNode m₀ (.right u')} T) +
          liveProb IC (fun H ↦ ∃ l' : BinLeaf r,
              upTreeLeafReaches (.botNode m₀) (tpLeafAct h (r + 1) w m₀) H (.l l')) ≤ 1 - q := by
        rw [← tp_prob_botRoot h (r + 1) w m₀]
        have hadd : liveProb IC (fun H ↦
            (H ≤ treeProductDigraph h (r + 1) w ∧
              marginalBlock H I (.botNode m₀ (treeRoot (r + 1))) {.botNode m₀ (.right u')} T) ∨
            (H ≤ treeProductDigraph h (r + 1) w ∧
              ∃ l' : BinLeaf r, upTreeLeafReaches (.botNode m₀)
                (tpLeafAct h (r + 1) w m₀) H (.l l'))) =
            liveProb IC (fun H ↦ marginalBlock H I (.botNode m₀ (treeRoot (r + 1)))
                {.botNode m₀ (.right u')} T) +
            liveProb IC (fun H ↦ ∃ l' : BinLeaf r,
                upTreeLeafReaches (.botNode m₀) (tpLeafAct h (r + 1) w m₀) H (.l l')) := by
          rw [liveProb_or_of_disjoint IC (fun H hb ↦ hdisj H hb.1.1 ⟨hb.1.2, hb.2.2⟩)]
          congr 1
          · exact liveProb_congr_of_le IC fun H hle ↦ by simp [hle]
          · exact liveProb_congr_of_le IC fun H hle ↦ by simp [hle]
        rw [← hadd]
        refine liveProb_mono IC fun H hOr ↦ ?_
        rcases hOr with ⟨_, hmb⟩ | ⟨hle, l', hl'⟩
        · exact (mem_savedNodes.mp hmb.1).1
        · exact (tp_reach_botRoot_iff hle m₀).mpr ⟨.l l', hl'⟩
      rw [hLR.1] at hle_sum
      linarith
  rw [tp_marginalGain_eq_sum, tp_sum_blocks]
  have hbase := tp_nonHang_sum_le
    (fun t ↦ liveProb IC (fun H ↦ marginalBlock H I t {.botNode m₀ u₀} T))
    (fun _ ↦ liveProb_le_one IC _)
  have hW_pos : (0 : ℝ) < W := lt_of_lt_of_le (by positivity) (downTreeExpVal_threeQuarters_ge w)
  have hhang : ∑ m : BinLeaf h, ∑ u : BinTreeNode w,
      liveProb IC (fun H ↦ marginalBlock H I (.hangNode m u) {.botNode m₀ u₀} T) ≤
      ((1 - q) - 9 / 16) * ((3 / 4 : ℝ) * W) := by
    have hfac_all : ∀ m : BinLeaf h, ∑ u : BinTreeNode w,
        liveProb IC (fun H ↦ marginalBlock H I (.hangNode m u) {.botNode m₀ u₀} T) =
        liveProb IC (fun H ↦ marginalBlock H I (.botNode m (treeRoot (r + 1)))
          {.botNode m₀ u₀} T) * ((3 / 4 : ℝ) * W) :=
      fun m ↦ tp_hang_marginal_factor (hT_noHang m) (fun _ hbad ↦ by cases hbad)
    simp_rw [hfac_all]
    rw [Finset.sum_eq_single m₀]
    · exact mul_le_mul_of_nonneg_right hprob_m₀_le (by positivity)
    · intro m _ hne; rw [hzero_other m hne, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ m₀))
  have h1mq : (3 / 4 : ℝ) ≤ 1 - q := by linarith
  nlinarith

private lemma tp_gain_seed_or_top_lt {h r w : ℕ}
    (hr_lt_h : r < h)
    (hq_cur : qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r ≤ 1 / 4)
    (hr_small : (2 : ℝ) ^ (h - r) * rRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r ≤ 1 / 4)
    (hW_big : (5 : ℝ) * (2 : ℝ) ^ (r + h) <
      (1 / 2 : ℝ) * (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w))
    {T : Finset (TreeProductV h r w)} (hT : IsTargetRootSet T)
    {x : TreeProductV h r w} (j₀ : BinLeaf r)
    (hx_noHang : ∀ (m : BinLeaf h) (v : BinTreeNode w), x ≠ .hangNode m v)
    (hx_noBot : ∀ (m : BinLeaf h) (v : BinTreeNode r), x ≠ .botNode m v)
    (hx_seed : ∀ l' : BinLeaf r, l' ≠ j₀ → x ≠ .seed l')
    (hx_top : ∀ (l' : BinLeaf r) (v : BinTreeNode h), l' ≠ j₀ → x ≠ .topNode l' v) :
    immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w) (insert x T) -
      immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w) T <
      (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
  classical
  set IC := treeProductIC h r w
  set I := treeProductSeeds h r w
  set q := qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r
  set rv := rRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r
  set W := downTreeExpVal (3 / 4) w
  have hT_noHang : ∀ (m : BinLeaf h) (v : BinTreeNode w), TreeProductV.hangNode m v ∉ T := by
    intro m v hmem; rcases hT _ hmem with ⟨_, hbad⟩; cases hbad
  have hprob_each : ∀ m : BinLeaf h,
      liveProb IC (fun H ↦ marginalBlock H I (.botNode m (treeRoot r)) {x} T) ≤
        rv / (2 : ℝ) ^ r := by
    intro m
    rw [← liveProb_upTree_only_leaf IC (upTreeIndep_treeProduct h r w m) j₀]
    have hle_aux : liveProb IC (fun H ↦ H ≤ treeProductDigraph h r w ∧
        marginalBlock H I (.botNode m (treeRoot r)) {x} T) =
        liveProb IC (fun H ↦ marginalBlock H I (.botNode m (treeRoot r)) {x} T) :=
      liveProb_congr_of_le IC fun H hle ↦ by simp [hle]
    rw [← hle_aux]
    refine liveProb_mono IC fun H ⟨hle, hmb⟩ ↦ ?_
    have hmb1 := mem_savedNodes.mp hmb.1
    have hnotS : TreeProductV.botNode m (treeRoot r) ∉ T := by
      intro hmemS
      exact hmb.2 (mem_savedNodes.mpr ⟨hmb1.1, fun hsurv ↦ by
        rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
        cases hp with
        | refl => exact (Finset.mem_sdiff.mp hs).2 hmemS
        | tail _ hstep => exact hstep.2.2 hmemS⟩)
    have hno_other : ∀ l' : BinLeaf r, l' ≠ j₀ →
        ¬ upTreeLeafReaches (.botNode m) (tpLeafAct h r w m) H l' := by
      intro l' hne hl'
      refine hmb1.2 (tp_surviving_botRoot_of_leaf_avoiding hl'
        (fun hmem ↦ by
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hx_seed l' hne (Finset.mem_singleton.mp h1).symm
          · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
        (fun v hmem ↦ by
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hx_top l' v hne (Finset.mem_singleton.mp h1).symm
          · rcases hT _ h2 with ⟨_, hbad⟩; cases hbad)
        (fun v _ hmem ↦ by
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hx_noBot m v (Finset.mem_singleton.mp h1).symm
          · rcases hT _ h2 with ⟨m', hEq⟩
            injection hEq with hm hv; subst hm; subst hv; exact hnotS h2))
    rcases (tp_reach_botRoot_iff hle m).mp hmb1.1 with ⟨j₁, hj₁⟩
    have heq : j₁ = j₀ := by
      by_contra hne; exact hno_other j₁ hne hj₁
    subst heq
    exact ⟨hj₁, hno_other⟩
  rw [tp_marginalGain_eq_sum, tp_sum_blocks]
  have hbase := tp_nonHang_sum_le
    (fun t ↦ liveProb IC (fun H ↦ marginalBlock H I t {x} T))
    (fun _ ↦ liveProb_le_one IC _)
  have hW_pos : (0 : ℝ) < W := lt_of_lt_of_le (by positivity) (downTreeExpVal_threeQuarters_ge w)
  have hhang : ∑ m : BinLeaf h, ∑ u : BinTreeNode w,
      liveProb IC (fun H ↦ marginalBlock H I (.hangNode m u) {x} T) ≤
      (1 / 4 : ℝ) * ((3 / 4 : ℝ) * W) := by
    have hfac_all : ∀ m : BinLeaf h, ∑ u : BinTreeNode w,
        liveProb IC (fun H ↦ marginalBlock H I (.hangNode m u) {x} T) =
        liveProb IC (fun H ↦ marginalBlock H I (.botNode m (treeRoot r)) {x} T) *
          ((3 / 4 : ℝ) * W) :=
      fun m ↦ tp_hang_marginal_factor (hT_noHang m) (hx_noHang m)
    simp_rw [hfac_all, ← Finset.sum_mul]
    have hsum_m : ∑ m : BinLeaf h,
        liveProb IC (fun H ↦ marginalBlock H I (.botNode m (treeRoot r)) {x} T) ≤ 1 / 4 := by
      calc ∑ m : BinLeaf h,
            liveProb IC (fun H ↦ marginalBlock H I (.botNode m (treeRoot r)) {x} T)
          ≤ ∑ _ : BinLeaf h, (rv / (2 : ℝ) ^ r) :=
            Finset.sum_le_sum fun m _ ↦ hprob_each m
        _ = (2 : ℝ) ^ h * (rv / (2 : ℝ) ^ r) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_binLeaf h]; push_cast; rfl
        _ = (2 : ℝ) ^ (h - r) * rv := by
            have hpos2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
            have hpow : (2 : ℝ) ^ (h - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ h := by
              rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hr_lt_h)]
            field_simp [hpos2.ne']; linarith [congrArg (· * rv) hpow]
        _ ≤ 1 / 4 := hr_small
    exact mul_le_mul_of_nonneg_right hsum_m (by positivity)
  have h1mq : (3 / 4 : ℝ) ≤ 1 - q := by linarith
  nlinarith

private lemma tp_obj_targetRootSet_le {h r w : ℕ} {T : Finset (TreeProductV h r w)}
    (hT : IsTargetRootSet T) (hcard : T.card ≤ 2 ^ r) :
    immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w) T ≤
      (2 : ℝ) ^ r * ((1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w)) := by
  classical
  set IC := treeProductIC h r w
  set I := treeProductSeeds h r w
  set q := qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r
  set W := downTreeExpVal (3 / 4) w
  rw [immunizationObj_eq_sum_savedProb]
  simp only [one_mul]
  rw [tp_sum_blocks]
  have hno_block_other : ∀ t : TreeProductV h r w,
      (¬ ∃ m : BinLeaf h, t = .botNode m (treeRoot r)) →
      (¬ ∃ (m : BinLeaf h) (u : BinTreeNode w), t = .hangNode m u) →
      liveProb IC (fun H ↦ blocksTarget H I t T) = 0 := by
    intro t ht1 ht2
    rw [← liveProb_false IC]
    refine liveProb_congr_of_le IC fun H hle ↦ ?_
    simp only [blocksTarget_iff, mem_savedNodes, iff_false, not_and, not_not]
    intro hreach
    rcases mem_survivingNodes.mp (survivingNodes_empty H I ▸ hreach) with ⟨s, hs, hp⟩
    have hconv : ∀ {y : TreeProductV h r w},
        Relation.ReflTransGen (removeNodes H ∅).Adj s y →
        (¬ ∃ m : BinLeaf h, y = .botNode m (treeRoot r)) →
        (¬ ∃ (m : BinLeaf h) (u : BinTreeNode w), y = .hangNode m u) →
        Relation.ReflTransGen (removeNodes H T).Adj s y := by
      intro y hpy hy1 hy2
      induction hpy with
      | refl => exact .refl
      | @tail a b _ hab ihp =>
        have ha1 : ¬ ∃ m : BinLeaf h, a = .botNode m (treeRoot r) := by
          rintro ⟨m, rfl⟩
          rcases hle hab.1 with ⟨_, h1, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ |
              ⟨m', a', _, h1, _, hab'⟩ | ⟨m', _, rfl⟩ | ⟨_, _, _, h1, _, _⟩
          · cases h1
          · cases h1
          · cases h1
          · injection h1 with _ ha'; subst ha'; exact not_upTreeAdj_root _ hab'
          · exact hy2 ⟨m', treeRoot w, rfl⟩
          · cases h1
        have ha2 : ¬ ∃ (m : BinLeaf h) (u : BinTreeNode w), a = .hangNode m u := by
          rintro ⟨m, u, rfl⟩
          rcases tp_hang_closed hle hab.1 with ⟨v, rfl, _⟩
          exact hy2 ⟨m, v, rfl⟩
        exact (ihp ha1 ha2).tail ⟨hab.1, fun hm ↦ ha1 (hT a hm), fun hm ↦ hy1 (hT b hm)⟩
    have hs' : s ∈ I \ T := by
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, fun hm ↦ ?_⟩
      rcases hT s hm with ⟨_, hEq⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨_, _, hEq'⟩
      rw [hEq] at hEq'; cases hEq'
    exact mem_survivingNodes.mpr ⟨s, hs', hconv hp ht1 ht2⟩
  have h01 : ∑ j : BinLeaf r, liveProb IC (fun H ↦ blocksTarget H I (.seed j) T) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ hno_block_other _
      (by rintro ⟨_, hbad⟩; cases hbad) (by rintro ⟨_, _, hbad⟩; cases hbad)
  have h02 : ∑ p : BinLeaf r × BinTreeNode h,
      liveProb IC (fun H ↦ blocksTarget H I (.topNode p.1 p.2) T) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ hno_block_other _
      (by rintro ⟨_, hbad⟩; cases hbad) (by rintro ⟨_, _, hbad⟩; cases hbad)
  have h03 : ∑ p : BinLeaf h × BinTreeNode r,
      liveProb IC (fun H ↦ blocksTarget H I (.botNode p.1 p.2) T) =
      ∑ m : BinLeaf h, liveProb IC (fun H ↦ blocksTarget H I (.botNode m (treeRoot r)) T) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single (treeRoot r)]
    · intro u _ hne
      exact hno_block_other _
        (by rintro ⟨_, hEq⟩; injection hEq with _ hu; exact hne hu)
        (by rintro ⟨_, _, hbad⟩; cases hbad)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have h04 : ∑ m : BinLeaf h, ∑ u : BinTreeNode w,
      liveProb IC (fun H ↦ blocksTarget H I (.hangNode m u) T) =
      (∑ m : BinLeaf h, liveProb IC (fun H ↦ blocksTarget H I (.botNode m (treeRoot r)) T)) *
        ((3 / 4 : ℝ) * W) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ tp_hang_blocks_factor (fun _ hmem ↦ ?_)
    rcases hT _ hmem with ⟨_, hbad⟩; cases hbad
  rw [h01, h02, h03, h04, zero_add, zero_add]
  have hbot_prob : ∀ m : BinLeaf h,
      liveProb IC (fun H ↦ blocksTarget H I (.botNode m (treeRoot r)) T) =
        if TreeProductV.botNode m (treeRoot r) ∈ T then 1 - q else 0 := by
    intro m
    by_cases hmem : TreeProductV.botNode m (treeRoot r) ∈ T
    · simp only [hmem, ↓reduceIte]
      rw [← tp_prob_botRoot h r w m]
      refine liveProb_congr_of_le IC fun H _ ↦ ?_
      simp only [blocksTarget_iff, mem_savedNodes]
      refine ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun hsurv ↦ ?_⟩⟩
      rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
      cases hp with
      | refl => exact (Finset.mem_sdiff.mp hs).2 hmem
      | tail _ hstep => exact hstep.2.2 hmem
    · simp only [hmem, ↓reduceIte]
      rw [← liveProb_false IC]
      refine liveProb_congr_of_le IC fun H hle ↦ ?_
      simp only [blocksTarget_iff, mem_savedNodes, iff_false, not_and, not_not]
      intro hr
      exact (tp_surviving_botRoot_iff_of_targetRoots hle hT m).mpr
        ⟨hmem, (tp_reach_botRoot_iff hle m).mp hr⟩
  simp_rw [hbot_prob]
  have hsum_ite : ∑ m : BinLeaf h,
      (if TreeProductV.botNode m (treeRoot r) ∈ T then 1 - q else 0) =
      ((Finset.univ.filter fun m : BinLeaf h ↦
        TreeProductV.botNode m (treeRoot r) ∈ T).card : ℝ) * (1 - q) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ite]
  have hcard_filt : (Finset.univ.filter fun m : BinLeaf h ↦
      TreeProductV.botNode m (treeRoot r) ∈ T).card ≤ 2 ^ r := by
    have hsub : (Finset.univ.filter fun m : BinLeaf h ↦
        TreeProductV.botNode m (treeRoot r) ∈ T).image
        (fun m ↦ TreeProductV.botNode (w := w) m (treeRoot r)) ⊆ T := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      exact (Finset.mem_filter.mp hm).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ by injection hEq)] at hle
    exact le_trans hle hcard
  have hcard_r : ((Finset.univ.filter fun m : BinLeaf h ↦
      TreeProductV.botNode m (treeRoot r) ∈ T).card : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast hcard_filt
  have h1mq_nonneg : 0 ≤ 1 - q := by
    have hq1 := (qRec_mem_Icc (p₀ := (3 / 4 : ℝ) ^ (h + 2)) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) r).2
    linarith
  have hW_nonneg : 0 ≤ W := le_trans (by positivity) (downTreeExpVal_threeQuarters_ge w)
  have hcomb :
      ((Finset.univ.filter fun m : BinLeaf h ↦
        TreeProductV.botNode m (treeRoot r) ∈ T).card : ℝ) * (1 - q) +
      ((Finset.univ.filter fun m : BinLeaf h ↦
        TreeProductV.botNode m (treeRoot r) ∈ T).card : ℝ) * (1 - q) * ((3 / 4 : ℝ) * W) =
      ((Finset.univ.filter fun m : BinLeaf h ↦
        TreeProductV.botNode m (treeRoot r) ∈ T).card : ℝ) * ((1 - q) * (1 + (3 / 4 : ℝ) * W)) :=
    by ring
  rw [hcomb]
  exact mul_le_mul_of_nonneg_right hcard_r (mul_nonneg h1mq_nonneg (by positivity))

private lemma tp_obj_optCut_ge (h r w : ℕ) :
    (2 : ℝ) ^ h * ((1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) *
      (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w)) ≤
      immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w)
        (treeProductOptCut h r w) := by
  classical
  set IC := treeProductIC h r w
  set I := treeProductSeeds h r w
  set q := qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r
  set W := downTreeExpVal (3 / 4) w
  rw [immunizationObj_eq_sum_savedProb]
  simp only [one_mul]
  rw [tp_sum_blocks]
  have h01 : 0 ≤ ∑ j : BinLeaf r,
      liveProb IC (fun H ↦ blocksTarget H I (.seed j) (treeProductOptCut h r w)) :=
    Finset.sum_nonneg fun _ _ ↦ liveProb_nonneg IC _
  have h02 : 0 ≤ ∑ p : BinLeaf r × BinTreeNode h,
      liveProb IC (fun H ↦ blocksTarget H I (.topNode p.1 p.2) (treeProductOptCut h r w)) :=
    Finset.sum_nonneg fun _ _ ↦ liveProb_nonneg IC _
  have hopt_blocks_botRoot : ∀ m : BinLeaf h,
      liveProb IC (fun H ↦ blocksTarget H I (.botNode m (treeRoot r))
        (treeProductOptCut h r w)) = 1 - q := by
    intro m
    rw [← tp_prob_botRoot h r w m]
    refine liveProb_congr_of_le IC fun H hle ↦ ?_
    simp only [blocksTarget_iff, mem_savedNodes]
    refine ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun hsurv ↦ ?_⟩⟩
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨j, _, rfl⟩
    rcases Relation.ReflTransGen.cases_head hp with hbad | ⟨b, hstep, _⟩
    · cases hbad
    · rcases hle hstep.1 with ⟨j', hj, rfl⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ |
          ⟨_, _, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, h1, _, _⟩
      · injection hj with hj'; subst hj'
        exact hstep.2.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
  have h03 : (2 : ℝ) ^ h * (1 - q) ≤
      ∑ p : BinLeaf h × BinTreeNode r,
        liveProb IC (fun H ↦ blocksTarget H I (.botNode p.1 p.2) (treeProductOptCut h r w)) := by
    rw [Fintype.sum_prod_type]
    calc (2 : ℝ) ^ h * (1 - q) = ∑ _ : BinLeaf h, (1 - q) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_binLeaf h]; push_cast; rfl
      _ = ∑ m : BinLeaf h, liveProb IC (fun H ↦ blocksTarget H I (.botNode m (treeRoot r))
            (treeProductOptCut h r w)) :=
            Finset.sum_congr rfl fun m _ ↦ (hopt_blocks_botRoot m).symm
      _ ≤ ∑ m : BinLeaf h, ∑ u : BinTreeNode r,
            liveProb IC (fun H ↦ blocksTarget H I (.botNode m u) (treeProductOptCut h r w)) :=
            Finset.sum_le_sum fun m _ ↦
              Finset.single_le_sum
                (f := fun u ↦ liveProb IC (fun H ↦ blocksTarget H I (.botNode m u)
                  (treeProductOptCut h r w)))
                (fun u _ ↦ liveProb_nonneg IC _) (Finset.mem_univ (treeRoot r))
  have h04 : ∑ m : BinLeaf h, ∑ u : BinTreeNode w,
      liveProb IC (fun H ↦ blocksTarget H I (.hangNode m u) (treeProductOptCut h r w)) =
      (2 : ℝ) ^ h * ((1 - q) * ((3 / 4 : ℝ) * W)) := by
    have hfac : ∀ m : BinLeaf h, ∑ u : BinTreeNode w,
        liveProb IC (fun H ↦ blocksTarget H I (.hangNode m u) (treeProductOptCut h r w)) =
        (1 - q) * ((3 / 4 : ℝ) * W) := by
      intro m
      rw [tp_hang_blocks_factor (fun _ hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨_, _, hbad⟩; cases hbad), hopt_blocks_botRoot m]
    simp_rw [hfac]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_binLeaf h]; push_cast; rfl
  linarith

/-- Parametric Node Immunization refutation on `TreeProductDAG h (r + 1) w` under abstract
quantitative conditions, keeping `(h, r, w)` abstract to avoid kernel reduction on large types. -/
private lemma treeProduct_greedy_not_approx (h r w : ℕ)
    (hr_lt_h : r + 1 < h)
    (hq_prev : qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r ≤ 1 / 4)
    (hq_cur : qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1) ≤ 1 / 4)
    (hr_small : (2 : ℝ) ^ (h - (r + 1)) * rRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1) ≤ 1 / 4)
    (hW_big : (5 : ℝ) * (2 : ℝ) ^ (r + 1 + h) <
      (1 / 2 : ℝ) * (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w))
    (hratio : (2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ h < 1 / 200)
    {U : Finset (TreeProductV h (r + 1) w)}
    (hU : ∀ m : BinLeaf h, TreeProductV.botNode m (treeRoot (r + 1)) ∈ U)
    {S : ℕ → Finset (TreeProductV h (r + 1) w)}
    (hG : IsGreedySequence
      (immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1) (treeProductSeeds h (r + 1) w))
      U (2 ^ (r + 1)) S) :
    immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1) (treeProductSeeds h (r + 1) w)
        (S (2 ^ (r + 1))) <
      approxFactor (maxEffectiveDegree (treeProductIC h (r + 1) w)) *
        immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1) (treeProductSeeds h (r + 1) w)
          (treeProductOptCut h (r + 1) w) := by
  have hall_roots : ∀ i ≤ 2 ^ (r + 1), IsTargetRootSet (S i) := by
    intro i hi
    induction i with
    | zero =>
      rw [hG.init]; intro v hv; exact False.elim (Finset.notMem_empty v hv)
    | succ k ih =>
      have hk : k < 2 ^ (r + 1) := Nat.lt_of_succ_le hi
      have ihk : IsTargetRootSet (S k) := ih (Nat.le_of_lt hk)
      have hcard_k : (S k).card ≤ k := hG.card_le k (Nat.le_of_lt hk)
      have hex_root : ∃ m₁ : BinLeaf h, TreeProductV.botNode m₁ (treeRoot (r + 1)) ∉ S k := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ.image
            (fun m : BinLeaf h ↦ TreeProductV.botNode (w := w) m (treeRoot (r + 1)))) ⊆ S k := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨m, _, rfl⟩; exact hall m
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ by injection hEq),
          Finset.card_univ, card_binLeaf h] at hle
        have hpow_lt : 2 ^ (r + 1) < 2 ^ h := Nat.pow_lt_pow_right (by omega) hr_lt_h
        omega
      rcases hex_root with ⟨m₁, hm₁⟩
      have hroot_gain := tp_gain_root_ge ihk hm₁
      rcases hG.step k hk with ⟨hall, _⟩ | ⟨v, _, _, hEq, hmax⟩
      · exact False.elim (hm₁ (hall (.botNode m₁ (treeRoot (r + 1))) (hU m₁)))
      · rw [hEq]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · by_contra hnotRoot
          have hle := hmax (.botNode m₁ (treeRoot (r + 1))) (hU m₁)
          have hlt : immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1)
              (treeProductSeeds h (r + 1) w) (insert y (S k)) -
              immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1)
                (treeProductSeeds h (r + 1) w) (S k) <
              (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)) *
                (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
            cases y with
            | hangNode m₀ u₀ => exact tp_gain_hangNode_lt hq_cur m₀ u₀
            | botNode m₀ u₀ =>
              have hu₀ : u₀ ≠ .root := fun hEq' ↦ hnotRoot ⟨m₀, by subst hEq'; rfl⟩
              exact tp_gain_botNonRoot_lt hq_prev hq_cur hW_big ihk m₀ hu₀
            | seed j₀ =>
              exact tp_gain_seed_or_top_lt hr_lt_h hq_cur hr_small hW_big ihk j₀
                (fun _ _ hbad ↦ by cases hbad) (fun _ _ hbad ↦ by cases hbad)
                (fun l' hne hEq' ↦ hne (by injection hEq' with h; exact h.symm))
                (fun _ _ _ hbad ↦ by cases hbad)
            | topNode j₀ u₀ =>
              exact tp_gain_seed_or_top_lt hr_lt_h hq_cur hr_small hW_big ihk j₀
                (fun _ _ hbad ↦ by cases hbad) (fun _ _ hbad ↦ by cases hbad)
                (fun _ _ hbad ↦ by cases hbad)
                (fun l' _ hne hEq' ↦ hne (by injection hEq' with h; exact h.symm))
          linarith
        · exact ihk y hy'
  have hgreedy_le := tp_obj_targetRootSet_le (hall_roots (2 ^ (r + 1)) le_rfl)
    (hG.card_le (2 ^ (r + 1)) le_rfl)
  have hopt_ge := tp_obj_optCut_ge h (r + 1) w
  have hbounds := maxEffectiveDegree_treeProductIC_bounds h (r + 1) w
  have hapx_gt : (1 / 200 : ℝ) < approxFactor (maxEffectiveDegree (treeProductIC h (r + 1) w)) :=
    approxFactor_gt_of_le_seven hbounds.1 hbounds.2
  have hW_pos : (0 : ℝ) < downTreeExpVal (3 / 4) w :=
    lt_of_lt_of_le (by positivity) (downTreeExpVal_threeQuarters_ge w)
  have hHval_pos : (0 : ℝ) <
      (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
    have h1mq : (3 / 4 : ℝ) ≤ 1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1) := by linarith
    positivity
  have hpowh_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hopt_pos : (0 : ℝ) < immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1)
      (treeProductSeeds h (r + 1) w) (treeProductOptCut h (r + 1) w) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ h *
        ((1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)) *
          (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w)) := mul_pos hpowh_pos hHval_pos
    linarith
  have hratio_mul : (2 : ℝ) ^ (r + 1) < (1 / 200 : ℝ) * (2 : ℝ) ^ h :=
    (div_lt_iff₀ hpowh_pos).mp hratio
  have h1 : (2 : ℝ) ^ (r + 1) * ((1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w)) <
      (1 / 200 : ℝ) * ((2 : ℝ) ^ h * ((1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w))) := by nlinarith
  have h2 : (1 / 200 : ℝ) * ((2 : ℝ) ^ h * ((1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) (r + 1)) *
        (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) w))) ≤
      (1 / 200 : ℝ) * immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1)
        (treeProductSeeds h (r + 1) w) (treeProductOptCut h (r + 1) w) := by linarith
  have h3 : (1 / 200 : ℝ) * immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1)
        (treeProductSeeds h (r + 1) w) (treeProductOptCut h (r + 1) w) <
      approxFactor (maxEffectiveDegree (treeProductIC h (r + 1) w)) *
        immunizationObj (treeProductIC h (r + 1) w) (fun _ ↦ 1)
          (treeProductSeeds h (r + 1) w) (treeProductOptCut h (r + 1) w) :=
    mul_lt_mul_of_pos_right hapx_gt hopt_pos
  linarith

private lemma treeProductOptCut_disjoint_seeds (h r w : ℕ) :
    Disjoint (treeProductOptCut h r w) (treeProductSeeds h r w) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨_, _, hbad⟩
  cases hbad

private lemma card_treeProductOptCut (h r w : ℕ) :
    (treeProductOptCut h r w).card = 2 ^ r := by
  rw [treeProductOptCut_eq_image,
    Finset.card_image_of_injective _ (fun _ _ hEq ↦ by injection hEq),
    Finset.card_univ, card_binLeaf r]

end GreedyStepHelpers

/-! ## Headline Case-2 Refutations (Concrete Instance `(h, r, w) = (153, 144, 604)`) -/

section ConcreteRefutations

/-- Standing-hypothesis non-vacuity witness for the uniform-unit-utility Node Immunization
counterexample (`treeProductDigraph 153 144 604`, `k = 2^144`):
* every vertex has total degree at most `3`,
* `0 < maxEffectiveDegree ≤ 7`,
* `treeProductOptCut 153 144 604` is disjoint from the seed set and has cardinality `2^144`. -/
theorem nodeImmunization_standing_nonvacuous :
    (∀ v : TreeProductV 153 144 604, totalDegree (treeProductDigraph 153 144 604) v ≤ 3) ∧
    0 < maxEffectiveDegree (treeProductIC 153 144 604) ∧
    maxEffectiveDegree (treeProductIC 153 144 604) ≤ 7 ∧
    Disjoint (treeProductOptCut 153 144 604) (treeProductSeeds 153 144 604) ∧
    (treeProductOptCut 153 144 604).card = 2 ^ 144 := by
  have hb := maxEffectiveDegree_treeProductIC_bounds 153 144 604
  exact ⟨totalDegree_treeProductDigraph_le_three 153 144 604, hb.1, hb.2,
    treeProductOptCut_disjoint_seeds 153 144 604, card_treeProductOptCut 153 144 604⟩

/-- **Case-2 Refutation of Theorem `thm:small_deg` (Node Immunization, `main.tex:498-500`)**:
on `treeProductDigraph 153 144 604` with max total degree `3`, uniform edge probability `3/4`,
corrected maximum effective degree `0 < λ ≤ 7`, uniform unit utilities `a_v = 1`, and budget
`k = 2^144`, EVERY valid `k`-step greedy sequence `S` over ANY candidate set `U` containing all
target roots (including `U = Finset.univ` and `U = Finset.univ \ I`) achieves strictly less than
`(1 - exp(-φ(λ))) · π(S*)`. -/
theorem not_greedy_nodeImmunization_approx
    {U : Finset (TreeProductV 153 144 604)}
    (hU : ∀ m : BinLeaf 153, TreeProductV.botNode m (treeRoot 144) ∈ U)
    {S : ℕ → Finset (TreeProductV 153 144 604)}
    (hG : IsGreedySequence
      (immunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1) (treeProductSeeds 153 144 604))
      U (2 ^ 144) S) :
    ∃ S_opt : Finset (TreeProductV 153 144 604),
      S_opt.card = 2 ^ 144 ∧ Disjoint S_opt (treeProductSeeds 153 144 604) ∧
      immunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
          (treeProductSeeds 153 144 604) (S (2 ^ 144)) <
        approxFactor (maxEffectiveDegree (treeProductIC 153 144 604)) *
          immunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
            (treeProductSeeds 153 144 604) S_opt := by
  have hp := treeProduct_concrete_params
  have hW : (5 : ℝ) * (2 : ℝ) ^ (143 + 1 + 153) <
      (1 / 2 : ℝ) * (1 + (3 / 4 : ℝ) * downTreeExpVal (3 / 4) 604) := by
    have hge := downTreeExpVal_threeQuarters_ge 604
    have hpow : (2 : ℝ) ^ 302 < (3 / 2 : ℝ) ^ 604 := by
      have hsq : ((3 / 2 : ℝ) ^ 2) ^ 302 = (3 / 2 : ℝ) ^ 604 := by rw [← pow_mul]
      rw [← hsq]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h32 : (2 : ℝ) ^ 302 = 32 * (2 : ℝ) ^ (143 + 1 + 153) := by
      have h302 : (302 : ℕ) = 5 + (143 + 1 + 153) := by omega
      rw [h302, pow_add]; norm_num
    have hW32 : 32 * (2 : ℝ) ^ (143 + 1 + 153) < downTreeExpVal (3 / 4) 604 := by
      rw [h32] at hpow
      exact lt_of_lt_of_le hpow hge
    have hlin : ∀ x d : ℝ, 0 < x → 32 * x < d →
        5 * x < (1 / 2 : ℝ) * (1 + (3 / 4 : ℝ) * d) := fun _ _ hx hd ↦ by linarith
    exact hlin _ _ (by positivity) hW32
  have hlt := treeProduct_greedy_not_approx 153 143 604 (by omega) hp.1 hp.2.1 hp.2.2 hW
    (by norm_num) hU hG
  exact ⟨treeProductOptCut 153 144 604, card_treeProductOptCut 153 144 604,
    treeProductOptCut_disjoint_seeds 153 144 604, hlt⟩

/-- Specialization of `not_greedy_nodeImmunization_approx` to the deterministic `Cslib` greedy
algorithm `submodularGreedy` on ANY candidate list `xs` containing all target roots (e.g., all
vertices or all non-seed vertices). -/
theorem not_submodularGreedy_nodeImmunization_approx
    (xs : List (TreeProductV 153 144 604))
    (hxs : ∀ m : BinLeaf 153, TreeProductV.botNode m (treeRoot 144) ∈ xs) :
    ∃ S_opt : Finset (TreeProductV 153 144 604),
      S_opt.card = 2 ^ 144 ∧ Disjoint S_opt (treeProductSeeds 153 144 604) ∧
      immunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1) (treeProductSeeds 153 144 604)
          (greedySet (immunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
            (treeProductSeeds 153 144 604)) xs (2 ^ 144)) <
        approxFactor (maxEffectiveDegree (treeProductIC 153 144 604)) *
          immunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
            (treeProductSeeds 153 144 604) S_opt := by
  have hmono := monotone_immunizationObj (treeProductIC 153 144 604)
    (fun _ ↦ by norm_num : ∀ _ : TreeProductV 153 144 604, (0 : ℝ) ≤ 1)
    (treeProductSeeds 153 144 604)
  have hG := isGreedySequence_submodularGreedy hmono xs (2 ^ 144)
  have hU : ∀ m : BinLeaf 153, TreeProductV.botNode m (treeRoot 144) ∈ xs.toFinset :=
    fun m ↦ List.mem_toFinset.mpr (hxs m)
  exact not_greedy_nodeImmunization_approx hU hG

/-- **Uniform-Unit-Utility Case-2 Refutation of Theorem `thm:gen-immunization` (Group Immunization,
`main.tex:660-662`)**: embedding `treeProductDigraph 153 144 604` into Group Immunization via
deterministic `singletonGroup`s yields a uniform-unit-utility (`a_v = 1`), max-total-degree-`3`
counterexample refuting Theorem `thm:gen-immunization` as well. -/
theorem not_greedy_groupImmunization_approx
    {S : ℕ → Finset (TreeProductV 153 144 604)}
    (hG : IsGreedySequence
      (groupImmunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
        (treeProductSeeds 153 144 604) (singletonGroup (V := TreeProductV 153 144 604)))
      Finset.univ (2 ^ 144) S) :
    ∃ S_opt : Finset (TreeProductV 153 144 604),
      S_opt.card = 2 ^ 144 ∧
      groupImmunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
          (treeProductSeeds 153 144 604) (singletonGroup (V := TreeProductV 153 144 604))
          (S (2 ^ 144)) <
        approxFactor (maxEffectiveDegree (treeProductIC 153 144 604)) *
          groupImmunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
            (treeProductSeeds 153 144 604) (singletonGroup (V := TreeProductV 153 144 604))
            S_opt := by
  have heq : groupImmunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1)
      (treeProductSeeds 153 144 604) (singletonGroup (V := TreeProductV 153 144 604)) =
      immunizationObj (treeProductIC 153 144 604) (fun _ ↦ 1) (treeProductSeeds 153 144 604) :=
    funext fun T ↦ groupImmunizationObj_singletonGroup _ _ _ T
  rw [heq] at hG ⊢
  rcases not_greedy_nodeImmunization_approx (fun _ ↦ Finset.mem_univ _) hG with
    ⟨S_opt, hcard, _, hlt⟩
  exact ⟨S_opt, hcard, hlt⟩

end ConcreteRefutations

end

end Papers.arxiv_2410_19205
