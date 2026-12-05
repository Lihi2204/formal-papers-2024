module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.UpperBound
public import Papers.arxiv_2405_07949.GreedyLowerBound
public import Papers.arxiv_2405_07949.GeneralLowerBound
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses for `arXiv:2405.07949`

This module constructs concrete, non-degenerate, intended-domain joint-hypothesis witnesses for
the main structures, predicates, and theorems formalized in `Papers.arxiv_2405_07949`:

* `witnessUnrelatedInstance`: a 3-machine, 4-job `UnrelatedInstance (Fin 3) (Fin 4)` with mixed
  finite and infinite processing loads satisfying `0 < optMakespan < ⊤` (`1 ≤ optMakespan ≤ 2`)
  jointly with `3 ≤ Fintype.card (Fin 3)`.
* `witness_badNode_and_badSubtree`: a concrete bucket assignment and embedding on
  `completeTreeGraph (2 ^ 4) 2` (`273` vertices) simultaneously satisfying `IsBadNode` and
  `IsBadSubtree`.
* `witness_bottomToTopOrder`: a concrete bottom-to-top arrival order on `completeTreeGraph 2 2`
  (`7` vertices, `6` edges) satisfying `IsBottomToTopOrder`.
* `witness_genTree_and_badPerm`: the `D = 2` tree `GenTree 2 2` (`15` vertices, Figure 2 of
  `main.tex:469-485`) together with `IsTree`, `superGenTreeGraph 2 2 1`, and a concrete
  `IsBadPerm` / `IsBadPermHung` witness.
* `witness_chernoff_pmf`: a concrete non-degenerate `PMF.pi` instance satisfying all hypotheses
  of `chernoff_lower_tail_pmf`.
-/

namespace Papers.arxiv_2405_07949

open scoped ENNReal

public section

/-! ### Unrelated-machine makespan witness (Theorem 1) -/

/-- Concrete 3-machine, 4-job unrelated-machine instance with mixed finite (`1`, `2`) and
infinite (`⊤`) processing times. -/
@[expose] def witnessUnrelatedInstance : UnrelatedInstance (Fin 3) (Fin 4) where
  procTime i j :=
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 0, 3 => 1
    | 2, 3 => ⊤
    | _, _ => 2

/-- Joint non-vacuity witness for `UnrelatedInstance` and Theorem 1 (`main.tex:360-362`):
`witnessUnrelatedInstance` has `3` machines (`≥ 3`), strictly positive finite optimal makespan
(`1 ≤ optMakespan ≤ 2 < ⊤`), and finite expected makespan under `twoPhaseDoublingAlg (Fin 3) 4`. -/
theorem witness_unrelated_instance_nonvacuous :
    3 ≤ Fintype.card (Fin 3) ∧
    0 < witnessUnrelatedInstance.optMakespan ∧
    witnessUnrelatedInstance.optMakespan ≤ 2 ∧
    witnessUnrelatedInstance.optMakespan ≠ ⊤ ∧
    (twoPhaseDoublingAlg (Fin 3) 4).expectedMakespan witnessUnrelatedInstance ≠ ⊤ := by
  have hcard : 3 ≤ Fintype.card (Fin 3) := by simp
  let σ₀ : Fin 4 → Fin 3 := fun j =>
    match j.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | _ => 0
  have hle2 : witnessUnrelatedInstance.optMakespan ≤ 2 := by
    refine (witnessUnrelatedInstance.optMakespan_le σ₀).trans ?_
    rw [UnrelatedInstance.makespan_le_iff]
    intro i
    rw [UnrelatedInstance.load_eq_sum]
    fin_cases i <;> simp [Fin.sum_univ_four, σ₀, witnessUnrelatedInstance]; norm_num
  have hne_top : witnessUnrelatedInstance.optMakespan ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hle2
  have hpos : 0 < witnessUnrelatedInstance.optMakespan := by
    obtain ⟨σ, hσ⟩ := witnessUnrelatedInstance.exists_makespan_eq_optMakespan
    rw [← hσ]
    have h0 : 1 ≤ witnessUnrelatedInstance.procTime (σ 0) 0 := by
      have hi := (σ 0).2
      rcases (show (σ 0).1 = 0 ∨ (σ 0).1 = 1 ∨ (σ 0).1 = 2 by omega) with h | h | h <;>
        simp [witnessUnrelatedInstance, h]
    exact lt_of_lt_of_le zero_lt_one (h0.trans (witnessUnrelatedInstance.procTime_le_makespan σ 0))
  have hexp_ne_top :
      (twoPhaseDoublingAlg (Fin 3) 4).expectedMakespan witnessUnrelatedInstance ≠ ⊤ := by
    have hb := twoPhaseDoublingAlg_expectedMakespan_le witnessUnrelatedInstance hpos hne_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top) hb
  exact ⟨hcard, hpos, hle2, hne_top, hexp_ne_top⟩

/-! ### Greedy lower bound witnesses (Section 4.1) -/

/-- Joint non-vacuity witness for `IsBadNode` (`main.tex:396-398`) and `IsBadSubtree`
(`main.tex:414-418`) on `completeTreeGraph (2 ^ 4) 2` (`273` vertices, depth `2`). -/
theorem witness_badNode_and_badSubtree :
    ∃ (b : (completeTreeGraph (2 ^ 4) 2).edgeSet → Fin 2)
      (φ : TreeNode (2 ^ 2) 2 → TreeNode (2 ^ 4) 2),
      IsBadNode 2 b (rootNode (2 ^ 4) 2) (by decide) ∧
      IsBadSubtree 2 b φ := by
  classical
  let depthOf (e : (completeTreeGraph (2 ^ 4) 2).edgeSet) : ℕ :=
    Sym2.lift ⟨fun u v => min u.1.1 v.1.1, fun _ _ => min_comm _ _⟩ e.1
  let b : (completeTreeGraph (2 ^ 4) 2).edgeSet → Fin 2 := fun e =>
    if h : depthOf e < 2 then ⟨2 - 1 - depthOf e, by omega⟩ else ⟨0, by norm_num⟩
  have hb_child : ∀ (u : TreeNode (2 ^ 4) 2) (hu : u.1.1 < 2) (c : Fin (2 ^ 4)),
      b (childEdge u hu c) = targetBucket 2 u hu := by
    intro u hu c
    have hd : depthOf (childEdge u hu c) = u.1.1 := by
      dsimp only [depthOf]
      rw [childEdge_val]
      change min u.1.1 (childNode u hu c).1.1 = u.1.1
      rw [childNode_depth]
      omega
    dsimp only [b]
    rw [dite_eq_left (by omega : depthOf (childEdge u hu c) < 2)]
    exact Fin.ext (by simp [targetBucket_val, hd])
  let fEmbed : Fin (2 ^ 2) ↪ Fin (2 ^ 4) :=
    ⟨fun c => Fin.castLE (by norm_num) c, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let φ : TreeNode (2 ^ 2) 2 → TreeNode (2 ^ 4) 2 := fun u =>
    ⟨u.1, fun i => fEmbed (u.2 i)⟩
  refine ⟨b, φ, ?_, ?_, ?_, ?_⟩
  · rw [isBadNode_iff]
    have hfilt : (Finset.univ.filter fun c : Fin (2 ^ 4) =>
        b (childEdge (rootNode (2 ^ 4) 2) (by decide) c) =
          targetBucket 2 (rootNode (2 ^ 4) 2) (by decide)) = Finset.univ := by
      ext c; simp [hb_child]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    norm_num
  · refine Sigma.ext rfl (heq_of_eq ?_)
    funext i; exact Fin.elim0 i
  · intro u; rfl
  · intro u hu
    refine ⟨fEmbed, fun c => ⟨hu, ?_, hb_child (φ u) hu (fEmbed c)⟩⟩
    have hdepth : (childNode u hu c).1.1 = u.1.1 + 1 := childNode_depth u hu c
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i
    change fEmbed ((childNode u hu c).2 i) = (childNode (φ u) hu (fEmbed c)).2 i
    by_cases hi : i.1 < u.1.1
    · have h1 : (childNode u hu c).2 i = u.2 ⟨i.1, hi⟩ :=
        (congrArg (childNode u hu c).2 (Fin.ext rfl)).trans (childNode_snd_lt u hu c i.1 hi)
      have h2 : (childNode (φ u) hu (fEmbed c)).2 i = (φ u).2 ⟨i.1, hi⟩ :=
        (congrArg (childNode (φ u) hu (fEmbed c)).2 (Fin.ext rfl)).trans
          (childNode_snd_lt (φ u) hu (fEmbed c) i.1 hi)
      rw [h1, h2]
    · have hi_eq : i.1 = u.1.1 := by have hlt : i.1 < (childNode u hu c).1.1 := i.2; omega
      have h1 : (childNode u hu c).2 i = c :=
        (congrArg (childNode u hu c).2 (Fin.ext hi_eq)).trans (childNode_snd_last u hu c)
      have h2 : (childNode (φ u) hu (fEmbed c)).2 i = fEmbed c :=
        (congrArg (childNode (φ u) hu (fEmbed c)).2 (Fin.ext hi_eq)).trans
          (childNode_snd_last (φ u) hu (fEmbed c))
      rw [h1, h2]

/-- Joint non-vacuity witness for `IsBottomToTopOrder` (`main.tex:418, 434`) on
`completeTreeGraph 2 2` (`7` vertices, `6` edges). -/
theorem witness_bottomToTopOrder :
    (completeTreeGraph 2 2).IsTree ∧
    Fintype.card (TreeNode 2 2) = 7 ∧
    ∃ (π : Fin 6 ≃ (completeTreeGraph 2 2).edgeSet), IsBottomToTopOrder π := by
  classical
  have htree := isTree_completeTreeGraph 2 2
  have hVcard : Fintype.card (TreeNode 2 2) = 7 := by
    rw [card_treeNode, Fin.sum_univ_three]
    norm_num
  have hEcard : Fintype.card (completeTreeGraph 2 2).edgeSet = 6 := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hVcard] at h
    omega
  -- Order edges by descending max endpoint depth so depth-2 edges precede depth-1 edges.
  let maxDepth (e : (completeTreeGraph 2 2).edgeSet) : ℕ :=
    Sym2.lift ⟨fun u v => max u.1.1 v.1.1, fun _ _ => max_comm _ _⟩ e.1
  let eFin : Fin 6 ≃ (completeTreeGraph 2 2).edgeSet :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hEcard])
  -- Sort `Finset.univ` by `(2 - maxDepth e, eFin.symm e)` strictly.
  let key (e : (completeTreeGraph 2 2).edgeSet) : ℕ ×ₗ ℕ :=
    toLex (2 - maxDepth e, (eFin.symm e).1)
  have hkey_inj : Function.Injective key := fun e₁ e₂ hEq => by
    have h2 : (eFin.symm e₁).1 = (eFin.symm e₂).1 := congrArg (fun x => (ofLex x).2) hEq
    exact eFin.symm.injective (Fin.ext h2)
  let img := Finset.univ.image key
  have himg_card : img.card = 6 := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, hEcard]
  let ordIso : Fin 6 ≃o img := img.orderIsoOfFin himg_card
  let keyEquiv : (completeTreeGraph 2 2).edgeSet ≃ img :=
    Equiv.ofBijective (fun e => ⟨key e, Finset.mem_image_of_mem key (Finset.mem_univ e)⟩)
      ⟨fun e₁ e₂ hEq => hkey_inj (congrArg Subtype.val hEq),
       fun ⟨y, hy⟩ => by
         obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
         exact ⟨e, rfl⟩⟩
  let π : Fin 6 ≃ (completeTreeGraph 2 2).edgeSet := ordIso.toEquiv.trans keyEquiv.symm
  refine ⟨htree, hVcard, π, ?_⟩
  intro u hpos hlt c
  have hch_d : maxDepth (childEdge u hlt c) = u.1.1 + 1 := by
    dsimp only [maxDepth]
    rw [childEdge_val]
    change max u.1.1 (childNode u hlt c).1.1 = u.1.1 + 1
    rw [childNode_depth]; omega
  have hpar_d : maxDepth (parentEdge u hpos) = u.1.1 := by
    dsimp only [maxDepth]
    rw [parentEdge_val]
    change max (parentNode u hpos).1.1 u.1.1 = u.1.1
    rw [parentNode_depth]; omega
  have hlt_key : key (childEdge u hlt c) < key (parentEdge u hpos) := by
    apply Prod.Lex.left
    rw [hch_d, hpar_d]
    omega
  have hlt_img : keyEquiv (childEdge u hlt c) < keyEquiv (parentEdge u hpos) := hlt_key
  have hord : ordIso.symm (keyEquiv (childEdge u hlt c)) <
      ordIso.symm (keyEquiv (parentEdge u hpos)) :=
    ordIso.symm.strictMono hlt_img
  exact hord

/-! ### General online lower bound witnesses (Section 4.2, Figure 2) -/

/-- Joint non-vacuity witness for `GenTree 2 2` (Figure 2 of `main.tex:469-485`), `genTreeGraph`,
`hungGenTreeGraph`, `superGenTreeGraph`, and `IsBadPerm` (`main.tex:499-505`). -/
theorem witness_genTree_and_badPerm :
    Fintype.card (GenTree 2 2) = 15 ∧
    (genTreeGraph 2 2).IsTree ∧
    (hungGenTreeGraph 2).IsTree ∧
    (superGenTreeGraph 2 2 1).IsTree ∧
    ∃ (eEquiv : Fin 14 ≃ (genTreeGraph 2 2).edgeSet)
      (v : GenTree 2 2) (hv : v ≠ .root) (π : Equiv.Perm (Fin 14)),
      IsBadPerm eEquiv v hv π := by
  classical
  have hc0 : Fintype.card (GenTree 2 0) = 1 := by
    rw [GenTree.card_eq]; simp
  have hc1 : Fintype.card (GenTree 2 1) = 5 := by
    rw [GenTree.card_eq, Fin.sum_univ_one]
    simp only [Fin.val_zero, hc0]; norm_num
  have hc2 : Fintype.card (GenTree 2 2) = 15 := by
    rw [GenTree.card_eq, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hc0, hc1]; norm_num
  have htree := isTree_genTreeGraph 2 2
  have hEcard : Fintype.card (genTreeGraph 2 2).edgeSet = 14 := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc2] at h
    omega
  let eEquiv : Fin 14 ≃ (genTreeGraph 2 2).edgeSet :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hEcard])
  let v : GenTree 2 2 := .child ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ .root
  have hv : v ≠ .root := by intro h; dsimp only [v] at h; cases h
  -- Place `genParentEdge v hv` at arrival time `0`, so every other (in particular forbidden) edge
  -- arrives strictly after time `0`.
  let t0 : Fin 14 := eEquiv.symm (genParentEdge v hv)
  let π : Equiv.Perm (Fin 14) := Equiv.swap ⟨0, by norm_num⟩ t0
  refine ⟨hc2, htree, isTree_hungGenTreeGraph 2, isTree_superGenTreeGraph 2 2 1,
    eEquiv, v, hv, π, ?_⟩
  intro e hf
  have hne_e : e ≠ genParentEdge v hv := by
    intro hEq
    subst hEq
    rcases hf with ⟨hu, hpar⟩ | ⟨w, hw, _, hne, _, hpar⟩
    · have hvp := genParentEdge_inj hpar
      have hd := GenTree.depth_parent v hv
      rw [← hvp] at hd; omega
    · exact hne (genParentEdge_inj hpar.symm)
  have h0 : π.symm (eEquiv.symm (genParentEdge v hv)) = ⟨0, by norm_num⟩ := by
    simp [π, t0]
  have hne0 : π.symm (eEquiv.symm e) ≠ ⟨0, by norm_num⟩ := by
    intro heq
    have h1 := π.symm.injective (heq.trans h0.symm)
    exact hne_e (eEquiv.symm.injective h1)
  rw [h0]
  exact Fin.pos_of_ne_zero hne0

/-! ### Appendix A Chernoff bound witness -/

/-- Joint non-vacuity witness for `chernoff_lower_tail_pmf` (`main.tex:723-730`): two independent
fair Bernoulli coins (`μ = 1`, `δ = 1 / 2`) satisfy all hypotheses and yield the explicit lower-tail
bound `≤ exp (-1 / 8)`. -/
theorem witness_chernoff_pmf :
    let p : Fin 2 → PMF Bool := fun _ => Cslib.Probability.PMF.uniformOfFintype Bool
    let score : Fin 2 → Bool → ℝ := fun _ b => if b then 1 else 0
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x : Fin 2 → Bool | ∑ i : Fin 2, score i (x i) < (1 - (1 / 2 : ℝ)) * 1}).toReal ≤
      Real.exp (-((1 / 2 : ℝ) ^ 2 * 1 / 2)) := by
  intro p score
  refine chernoff_lower_tail_pmf p score (fun _ b _ => by dsimp only [score]; split_ifs <;> simp)
    ?_ (by norm_num)
  have hterm : ∀ i : Fin 2, ∑ a : Bool, (p i a).toReal * score i a = 1 / 2 := fun i => by
    simp [p, score, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [hterm]
  norm_num

end

end Papers.arxiv_2405_07949
