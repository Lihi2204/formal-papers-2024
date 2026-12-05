module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.BiRegularLC
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feige `q`-Partite Hypercube Max `k`-Cover Construction

This module defines explicit uniform group-partitioned Max `k`-Cover instances
(`MaxKCoverInstance`), constructs the Feige `q`-partite hypercube set system `feigeMaxKCover`
from a dense `(dL, dR)`-bi-regular Label Cover instance (`BiRegularLC`), and establishes:
1. Polynomial-time computability (`computableInPolyTime_feigeMaxKCover`).
2. Well-formedness and exact set uniformity `|S_i| = |U| / k` (`isWellFormed_feigeMaxKCover`,
   `isUniform_feigeMaxKCover`).
3. Perfect completeness: satisfiable Label Cover instances map to `k` pairwise disjoint sets
   from distinct groups covering the full universe (`hasFullDisjointCover_feigeMaxKCover`).

The soundness bound and end-to-end NP-hardness reduction from `SAT` follow in
`MaxKCoverHardness.lean`.

## Main definitions

* `Papers.arxiv_2405_18754.MaxKCoverInstance`, `Papers.arxiv_2405_18754.encMaxKCoverInstance`.
* `Papers.arxiv_2405_18754.feigeMaxKCover`, `Papers.arxiv_2405_18754.incEdges`,
  `Papers.arxiv_2405_18754.incEdgeAt`.

## Main results

* `Papers.arxiv_2405_18754.computableInPolyTime_feigeMaxKCover`.
* `Papers.arxiv_2405_18754.isWellFormed_feigeMaxKCover`,
  `Papers.arxiv_2405_18754.isUniform_feigeMaxKCover`,
  `Papers.arxiv_2405_18754.hasFullDisjointCover_feigeMaxKCover`.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Turing.MultiTapeTM

private theorem list_eq_map_finRange {α : Type*} (l : List α) :
    (List.finRange l.length).map (fun i ↦ l[i.1]) = l :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-! ### Explicit Max `k`-Cover instances -/

/-- An explicit group-partitioned Max `k`-Cover instance with universe `0, ..., univSize - 1`,
set list `sets`, group labels `groups` in `0, ..., numGroups - 1`, and budget `numGroups = k`. -/
@[ext]
structure MaxKCoverInstance where
  /-- Universe size `|U|`. -/
  univSize : ℕ
  /-- Explicit list of subsets of `0, ..., univSize - 1`. -/
  sets : List (List ℕ)
  /-- Group index `r ∈ {0, ..., numGroups - 1}` for each set in `sets`. -/
  groups : List ℕ
  /-- Number of partition groups `k`. -/
  numGroups : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed unary encoding of `MaxKCoverInstance`. -/
enc_structure encMaxKCoverInstance : MaxKCoverInstance where
  univSize : encUnary,
  sets : (encList (encList encUnary)),
  groups : (encList encUnary),
  numGroups : encUnary

namespace MaxKCoverInstance

/-- The `i`-th set as a `Finset (Fin inst.univSize)`. -/
@[expose] def setFinset (inst : MaxKCoverInstance) (i : Fin inst.sets.length) :
    Finset (Fin inst.univSize) :=
  Finset.univ.filter fun x ↦ x.1 ∈ inst.sets.getD i.1 []

/-- Number of universe elements covered by a collection `S` of set indices. -/
@[expose] def coverCard (inst : MaxKCoverInstance) (S : Finset (Fin inst.sets.length)) : ℕ :=
  (S.biUnion inst.setFinset).card

theorem coverCard_eq_card_biUnion (inst : MaxKCoverInstance)
    (S : Finset (Fin inst.sets.length)) :
    inst.coverCard S = (S.biUnion inst.setFinset).card := rfl

/-- Well-formedness: positive sizes, matching group list, in-range group labels and elements. -/
@[expose] def IsWellFormed (inst : MaxKCoverInstance) : Prop :=
  0 < inst.univSize ∧
  0 < inst.numGroups ∧
  inst.groups.length = inst.sets.length ∧
  (∀ i : Fin inst.sets.length, inst.groups.getD i.1 0 < inst.numGroups) ∧
  (∀ i : Fin inst.sets.length, ∀ x ∈ inst.sets.getD i.1 [], x < inst.univSize)

/-- Uniformity: every set has exact size `|U| / k`. -/
@[expose] def IsUniform (inst : MaxKCoverInstance) : Prop :=
  ∀ i : Fin inst.sets.length, (inst.setFinset i).card * inst.numGroups = inst.univSize

/-- YES property: `k` pairwise disjoint sets from distinct groups cover the entire universe `U`. -/
@[expose] def HasFullDisjointCover (inst : MaxKCoverInstance) : Prop :=
  ∃ S : Finset (Fin inst.sets.length),
    S.card = inst.numGroups ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (inst.setFinset i) (inst.setFinset j) ∧
        inst.groups.getD i.1 0 ≠ inst.groups.getD j.1 0) ∧
    inst.coverCard S = inst.univSize

/-- NO property: any `ℓ ≤ c · k` sets cover at most `(1 - (1 - 1/k)^ℓ + ε) · |U|` elements. -/
@[expose] def SoundnessBound (inst : MaxKCoverInstance) (c : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (Fin inst.sets.length), S.card ≤ c * inst.numGroups →
    (inst.coverCard S : ℝ) ≤
      (1 - (1 - 1 / (inst.numGroups : ℝ)) ^ S.card + ε) * (inst.univSize : ℝ)

end MaxKCoverInstance

/-! ### Feige `q`-partite hypercube construction from bi-regular Label Cover -/

/-- Noncomputable canonical enumeration of all elements of a finite type (opaque to the kernel). -/
noncomputable def allList (α : Type) [Fintype α] : List α :=
  (Finset.univ : Finset α).toList

theorem nodup_allList (α : Type) [Fintype α] : (allList α).Nodup :=
  Finset.nodup_toList _

theorem mem_allList {α : Type} [Fintype α] (a : α) : a ∈ allList α :=
  Finset.mem_toList.2 (Finset.mem_univ a)

theorem length_allList (α : Type) [Fintype α] : (allList α).length = Fintype.card α :=
  Finset.length_toList _

/-- Enumeration of block configurations `(Fin q → Fin dR) × (γ → Fin q)`. -/
noncomputable def blkList (γ : Type) [Fintype γ] [DecidableEq γ] (q dR : ℕ) :
    List ((Fin q → Fin dR) × (γ → Fin q)) :=
  allList ((Fin q → Fin dR) × (γ → Fin q))

/-- Size of a single right-vertex block `dR^q · q^{|γ|}`. -/
noncomputable def blkSize (γ : Type) [Fintype γ] [DecidableEq γ] (q dR : ℕ) : ℕ :=
  (blkList γ q dR).length

theorem blkSize_eq (γ : Type) [Fintype γ] [DecidableEq γ] (q dR : ℕ) :
    blkSize γ q dR = dR ^ q * q ^ Fintype.card γ := by
  unfold blkSize blkList
  rw [length_allList, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

theorem blkSize_pos (γ : Type) [Fintype γ] [DecidableEq γ] {q dR : ℕ}
    (hq : 0 < q) (hdR : 0 < dR) : 0 < blkSize γ q dR := by
  rw [blkSize_eq]
  exact Nat.mul_pos (Nat.pow_pos hdR) (Nat.pow_pos hq)

/-- Enumeration of `(j, a) ∈ Fin q × β`. -/
noncomputable def qbList (β : Type) [Fintype β] (q : ℕ) : List (Fin q × β) :=
  (List.finRange q).flatMap fun j ↦ (allList β).map fun a ↦ (j, a)

theorem nodup_qbList (β : Type) [Fintype β] (q : ℕ) : (qbList β q).Nodup := by
  unfold qbList
  rw [List.nodup_flatMap]
  refine ⟨fun j _ ↦ (nodup_allList β).map fun _ _ h ↦ congrArg Prod.snd h, ?_⟩
  refine (List.nodup_finRange q).pairwise_of_forall_ne fun j1 _ j2 _ hne ↦ ?_
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  obtain ⟨_, -, rfl⟩ := hp1
  obtain ⟨_, -, heq⟩ := hp2
  exact hne (congrArg Prod.fst heq).symm

theorem mem_qbList {β : Type} [Fintype β] {q : ℕ} (p : Fin q × β) : p ∈ qbList β q := by
  unfold qbList
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨p.1, p.2, mem_allList p.2, rfl⟩

theorem length_qbList (β : Type) [Fintype β] (q : ℕ) :
    (qbList β q).length = q * Fintype.card β := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_qbList β q)]
  have heq : (qbList β q).toFinset = (Finset.univ : Finset (Fin q × β)) := by
    ext p; simp [mem_qbList]
  rw [heq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Fallback edge when indexing into filtered edge lists. -/
noncomputable def defaultEdge (β γ : Type) [Nonempty γ] : Edge (β → γ) :=
  ⟨0, 0, fun _ ↦ Classical.arbitrary γ⟩

/-- Incoming edges of right vertex `w` in `lc`. -/
@[expose] def incEdges {β γ : Type} (lc : BiRegularLC β γ) (w : ℕ) : List (Edge (β → γ)) :=
  lc.edges.filter fun e ↦ decide (e.dst = w)

/-- The `s`-th incoming edge of right vertex `w` in `lc`. -/
@[expose] noncomputable def incEdgeAt {β γ : Type} [Nonempty γ] (lc : BiRegularLC β γ)
    (w s : ℕ) : Edge (β → γ) :=
  (incEdges lc w).getD s (defaultEdge β γ)

theorem incEdgeAt_eq_getElem {β γ : Type} [Nonempty γ] (lc : BiRegularLC β γ)
    {w s : ℕ} (hs : s < (incEdges lc w).length) :
    incEdgeAt lc w s = (incEdges lc w)[s]'hs := by
  unfold incEdgeAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]

/-- Element emitted for a fixed pair `(j, a)` and fixed block configuration `cfg = ((nbrs, f), idx)`
at left vertex `u` and right vertex `w`. -/
private noncomputable def elemForCfg {β γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {q dR : ℕ} (j : Fin q) (a : β)
    (cfg : ((Fin q → Fin dR) × (γ → Fin q)) × ℕ) (lc : BiRegularLC β γ) (u w : ℕ) : List ℕ :=
  let e := incEdgeAt lc w (cfg.1.1 j).1
  if decide (e.src = u) && decide (cfg.1.2 (e.constraint a) = j) then
    [w * blkSize γ q dR + cfg.2]
  else []

/-- Explicit universe element list for set `S_{j, u, a}` in `feigeMaxKCover`. -/
private noncomputable def setForPair {β γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {q dR : ℕ} (j : Fin q) (a : β) (lc : BiRegularLC β γ) (u : ℕ) : List ℕ :=
  (List.range lc.numRight).flatMap fun w ↦
    (blkList γ q dR).zipIdx.flatMap fun cfg ↦ elemForCfg j a cfg lc u w

/-- Feige `q`-partite hypercube Max `k`-Cover instance constructed from a `(dL, dR)`-bi-regular
Label Cover instance `lc`, with `k = q · lc.numLeft` groups. -/
noncomputable def feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (q dR : ℕ) (lc : BiRegularLC β γ) : MaxKCoverInstance where
  univSize := lc.numRight * blkSize γ q dR
  sets := (qbList β q).flatMap fun p ↦ (List.range lc.numLeft).map fun u ↦
    setForPair (dR := dR) p.1 p.2 lc u
  groups := (qbList β q).flatMap fun p ↦ (List.range lc.numLeft).map fun u ↦
    p.1.1 * lc.numLeft + u
  numGroups := q * lc.numLeft

@[simp] theorem numGroups_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] (q dR : ℕ) (lc : BiRegularLC β γ) :
    (feigeMaxKCover q dR lc).numGroups = q * lc.numLeft := by
  unfold feigeMaxKCover; rfl

@[simp] theorem univSize_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] (q dR : ℕ) (lc : BiRegularLC β γ) :
    (feigeMaxKCover q dR lc).univSize = lc.numRight * blkSize γ q dR := by
  unfold feigeMaxKCover; rfl

/-! ### Polynomial-time computability of `feigeMaxKCover` -/

theorem computableInPolyTime_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] (encG : γ ↪ List Bool) (q dR : ℕ) :
    ComputableInPolyTime (feigeMaxKCover (β := β) (γ := γ) q dR)
      (BiRegularLC.encoding encG) encMaxKCoverInstance := by
  let encLC := BiRegularLC.encoding (β := β) encG
  let encEdge := Edge.encoding (encPi (Index := β) encG)
  have hL := BiRegularLC.isPolyTime_numLeft (β := β) encG
  have hR := BiRegularLC.isPolyTime_numRight (β := β) encG
  have hE := BiRegularLC.isPolyTime_edges (β := β) encG
  have huniv : ComputableInPolyTime
      (fun lc : BiRegularLC β γ ↦ lc.numRight * blkSize γ q dR) encLC encUnary :=
    ComputableInPolyTime.unary_mul' hR (.const (blkSize γ q dR))
  have hnumG : ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ q * lc.numLeft) encLC encUnary :=
    ComputableInPolyTime.unary_mul' (.const q) hL
  have hgroups_aux : ∀ l : List (Fin q × β),
      ComputableInPolyTime
        (fun lc : BiRegularLC β γ ↦
          l.flatMap fun p ↦ (List.range lc.numLeft).map fun u ↦ p.1.1 * lc.numLeft + u)
        encLC (encList encUnary) := by
    intro l
    induction l with
    | nil => exact .const []
    | cons p ps ih =>
      simp only [List.flatMap_cons]
      have hhead : ComputableInPolyTime
          (fun lc : BiRegularLC β γ ↦
            (List.range lc.numLeft).map fun u ↦ p.1.1 * lc.numLeft + u)
          encLC (encList encUnary) := by
        refine ComputableInPolyTime.mapWithInput (hL.trans ComputableInPolyTime.range) ?_
        have hlc := ComputableInPolyTime.fst encLC encUnary
        have hu := ComputableInPolyTime.snd encLC encUnary
        exact ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const p.1.1) (hlc.trans hL)) hu
      exact ComputableInPolyTime.listAppend' hhead ih
  have hinc : ComputableInPolyTime
      (fun p : BiRegularLC β γ × ℕ ↦ incEdges p.1 p.2)
      (encPair encLC encUnary) (encList encEdge) := by
    unfold incEdges
    have hlc := ComputableInPolyTime.fst encLC encUnary
    have hw := ComputableInPolyTime.snd encLC encUnary
    refine ComputableInPolyTime.filterWithInput (hlc.trans hE) ?_
    have hp := ComputableInPolyTime.fst (encPair encLC encUnary) encEdge
    have he := ComputableInPolyTime.snd (encPair encLC encUnary) encEdge
    exact ComputableInPolyTime.decide_eq' (Edge.isPolyTime_dst he) (hp.trans hw)
  have helem : ∀ (j : Fin q) (a : β) (cfg : ((Fin q → Fin dR) × (γ → Fin q)) × ℕ),
      ComputableInPolyTime
        (fun t : (BiRegularLC β γ × ℕ) × ℕ ↦ elemForCfg j a cfg t.1.1 t.1.2 t.2)
        (encPair (encPair encLC encUnary) encUnary) (encList encUnary) := by
    intro j a cfg
    unfold elemForCfg incEdgeAt
    let encT := encPair (encPair encLC encUnary) encUnary
    have h1 := ComputableInPolyTime.fst (encPair encLC encUnary) encUnary
    have hlc := h1.trans (ComputableInPolyTime.fst encLC encUnary)
    have hu := h1.trans (ComputableInPolyTime.snd encLC encUnary)
    have hw := ComputableInPolyTime.snd (encPair encLC encUnary) encUnary
    have hinc_t : ComputableInPolyTime
        (fun t : (BiRegularLC β γ × ℕ) × ℕ ↦ incEdges t.1.1 t.2) encT (encList encEdge) :=
      (hlc.prod hw).trans hinc
    have he_t : ComputableInPolyTime
        (fun t : (BiRegularLC β γ × ℕ) × ℕ ↦
          (incEdges t.1.1 t.2).getD (cfg.1.1 j).1 (defaultEdge β γ)) encT encEdge :=
      ComputableInPolyTime.listGetDWithInput hinc_t (.const (cfg.1.1 j).1) (defaultEdge β γ)
    have hc1 : ComputableInPolyTime
        (fun t : (BiRegularLC β γ × ℕ) × ℕ ↦
          decide (((incEdges t.1.1 t.2).getD (cfg.1.1 j).1 (defaultEdge β γ)).src = t.1.2))
        encT encBool :=
      ComputableInPolyTime.decide_eq' (Edge.isPolyTime_src he_t) hu
    have hc2 : ComputableInPolyTime
        (fun t : (BiRegularLC β γ × ℕ) × ℕ ↦
          decide (cfg.1.2 (((incEdges t.1.1 t.2).getD (cfg.1.1 j).1
            (defaultEdge β γ)).constraint a) = j)) encT encBool := by
      have hval := (Edge.isPolyTime_constraint he_t).trans (ComputableInPolyTime.pi_apply encG a)
      exact hval.trans (ComputableInPolyTime.of_finite (encIn := encG) (encOut := encBool)
        fun b : γ ↦ decide (cfg.1.2 b = j))
    have hcond := ComputableInPolyTime.bool_and' hc1 hc2
    have hidx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hw (.const (blkSize γ q dR))) (.const cfg.2)
    exact hcond.ite' (hidx.cons' (.const [])) (.const [])
  have hset : ∀ (j : Fin q) (a : β),
      ComputableInPolyTime (fun p : BiRegularLC β γ × ℕ ↦ setForPair (dR := dR) j a p.1 p.2)
        (encPair encLC encUnary) (encList encUnary) := by
    intro j a
    unfold setForPair
    have hcfgs : ∀ cs : List (((Fin q → Fin dR) × (γ → Fin q)) × ℕ),
        ComputableInPolyTime
          (fun t : (BiRegularLC β γ × ℕ) × ℕ ↦
            cs.flatMap fun cfg ↦ elemForCfg j a cfg t.1.1 t.1.2 t.2)
          (encPair (encPair encLC encUnary) encUnary) (encList encUnary) := by
      intro cs
      induction cs with
      | nil => exact .const []
      | cons c rest ih =>
        simp only [List.flatMap_cons]
        exact ComputableInPolyTime.listAppend' (helem j a c) ih
    have hlc := ComputableInPolyTime.fst encLC encUnary
    exact ComputableInPolyTime.flatMapWithInput ((hlc.trans hR).trans ComputableInPolyTime.range)
      (hcfgs (blkList γ q dR).zipIdx)
  have hsets_aux : ∀ l : List (Fin q × β),
      ComputableInPolyTime
        (fun lc : BiRegularLC β γ ↦
          l.flatMap fun p ↦ (List.range lc.numLeft).map fun u ↦
            setForPair (dR := dR) p.1 p.2 lc u)
        encLC (encList (encList encUnary)) := by
    intro l
    induction l with
    | nil => exact .const []
    | cons p ps ih =>
      simp only [List.flatMap_cons]
      have hhead : ComputableInPolyTime
          (fun lc : BiRegularLC β γ ↦
            (List.range lc.numLeft).map fun u ↦ setForPair (dR := dR) p.1 p.2 lc u)
          encLC (encList (encList encUnary)) :=
        ComputableInPolyTime.mapWithInput (hL.trans ComputableInPolyTime.range) (hset p.1 p.2)
      exact ComputableInPolyTime.listAppend' hhead ih
  exact encMaxKCoverInstance_mk_polyTime huniv (hsets_aux (qbList β q))
    (hgroups_aux (qbList β q)) hnumG

/-! ### Clean product-space characterization of `feigeMaxKCover` -/

theorem length_sets_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] (q dR : ℕ) (lc : BiRegularLC β γ) :
    (feigeMaxKCover q dR lc).sets.length = (qbList β q).length * lc.numLeft := by
  unfold feigeMaxKCover
  simp only [List.length_flatMap]
  have hconst : (qbList β q).map (fun p ↦
      ((List.range lc.numLeft).map fun u ↦ setForPair (dR := dR) p.1 p.2 lc u).length) =
      List.replicate (qbList β q).length lc.numLeft :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

theorem length_groups_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] (q dR : ℕ) (lc : BiRegularLC β γ) :
    (feigeMaxKCover q dR lc).groups.length = (qbList β q).length * lc.numLeft := by
  unfold feigeMaxKCover
  simp only [List.length_flatMap]
  have hconst : (qbList β q).map (fun p ↦
      ((List.range lc.numLeft).map fun u ↦ p.1.1 * lc.numLeft + u).length) =
      List.replicate (qbList β q).length lc.numLeft :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

private theorem getElem_flatMap_uniform {α δ : Type*} (l : List α) (f : α → List δ) (m : ℕ)
    (hm : 0 < m) (hflen : ∀ a ∈ l, (f a).length = m) {k : ℕ} (hk : k < (l.flatMap f).length) :
    have hlen : (l.flatMap f).length = l.length * m := by
      simp only [List.length_flatMap]
      have hc : l.map (fun a ↦ (f a).length) = List.replicate l.length m :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          have hi' : i < l.length := by simpa using hi
          simp only [List.getElem_map, List.getElem_replicate]
          exact hflen l[i] (List.getElem_mem hi')
      rw [hc, List.sum_replicate, smul_eq_mul]
    have hq : k / m < l.length := by
      rw [hlen] at hk; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : k % m < (f l[k / m]).length := by
      rw [hflen _ (List.getElem_mem hq)]; exact Nat.mod_lt k hm
    (l.flatMap f)[k] = (f l[k / m])[k % m] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    intro hlen hq hr
    simp only [List.flatMap_cons]
    have ha_len : (f a).length = m := hflen a List.mem_cons_self
    by_cases hkm : k < m
    · rw [List.getElem_append_left (by omega)]
      have hdiv0 : k / m = 0 := Nat.div_eq_of_lt hkm
      have hmod : k % m = k := Nat.mod_eq_of_lt hkm
      simp only [hdiv0, List.getElem_cons_zero, hmod]
    · rw [List.getElem_append_right (by omega)]
      have hkm' : k - m < (as.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, ha_len] at hk; omega
      have ih_eq := ih (fun x hx ↦ hflen x (List.mem_cons_of_mem a hx)) hkm'
      have hdiv : (k - m) / m + 1 = k / m := by
        have := Nat.div_add_mod k m
        have := Nat.div_add_mod (k - m) m
        have h1 : k - m + m = k := by omega
        have hmod_eq : (k - m) % m = k % m := by
          conv_rhs => rw [← h1]
          rw [Nat.add_mod_right]
        nlinarith
      have hmod_eq : (k - m) % m = k % m := by
        have h1 : k - m + m = k := by omega
        conv_rhs => rw [← h1]
        rw [Nat.add_mod_right]
      simp only [ha_len]
      rw [ih_eq]
      have hdiv_pos : k / m = (k - m) / m + 1 := hdiv.symm
      simp only [hdiv_pos, hmod_eq, List.getElem_cons_succ]

private theorem mem_setForPair_iff {β γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {q dR : ℕ} (hq : 0 < q) (hdR : 0 < dR) (j : Fin q) (a : β) (lc : BiRegularLC β γ) (u x : ℕ) :
    x ∈ setForPair (dR := dR) j a lc u ↔
      x < lc.numRight * blkSize γ q dR ∧
      let w := x / blkSize γ q dR
      let idx := x % blkSize γ q dR
      let cfg := (blkList γ q dR)[idx]'(Nat.mod_lt x (blkSize_pos γ hq hdR))
      let e := incEdgeAt lc w (cfg.1 j).1
      e.src = u ∧ cfg.2 (e.constraint a) = j := by
  have hbpos : 0 < blkSize γ q dR := blkSize_pos γ hq hdR
  unfold setForPair elemForCfg
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨w, hw, ⟨⟨nbrs, f⟩, idx⟩, hzip, hx⟩
    have hzip' := List.mem_zipIdx hzip
    simp only [Nat.zero_add] at hzip'
    obtain ⟨-, hidx_lt, hget⟩ := hzip'
    have hidx_bs : idx < blkSize γ q dR := hidx_lt
    split_ifs at hx with hcond
    · simp only [List.mem_singleton] at hx
      subst hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlt : w * blkSize γ q dR + idx < lc.numRight * blkSize γ q dR := by
        have : (w + 1) * blkSize γ q dR ≤ lc.numRight * blkSize γ q dR :=
          Nat.mul_le_mul_right _ hw
        have : w * blkSize γ q dR + blkSize γ q dR = (w + 1) * blkSize γ q dR := by ring
        omega
      have hw_eq : (w * blkSize γ q dR + idx) / blkSize γ q dR = w := by
        rw [Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hidx_bs, add_zero]
      have hidx_eq : (w * blkSize γ q dR + idx) % blkSize γ q dR = idx := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx_bs]
      refine ⟨hlt, ?_⟩
      simp only [Nat.sub_zero] at hget
      simp only [hw_eq, hidx_eq]
      rw [← hget]
      exact hcond
    · simp at hx
  · rintro ⟨hlt, hsrc, hcol⟩
    let w := x / blkSize γ q dR
    let idx := x % blkSize γ q dR
    have hw : w < lc.numRight := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hidx : idx < blkSize γ q dR := Nat.mod_lt x hbpos
    let cfg := (blkList γ q dR)[idx]'hidx
    refine ⟨w, hw, (cfg, idx), ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨idx, by rw [List.length_zipIdx]; exact hidx, ?_⟩
      simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq, and_true]
      rfl
    · have hcond : (decide ((incEdgeAt lc w (cfg.1 j).1).src = u) &&
          decide (cfg.2 ((incEdgeAt lc w (cfg.1 j).1).constraint a) = j)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hsrc, hcol⟩
      simp only [hcond, ↓reduceIte, List.mem_singleton]
      dsimp [w, idx]; rw [Nat.mul_comm]; exact (Nat.div_add_mod x (blkSize γ q dR)).symm

/-- Canonical equivalence identifying `Fin inst.univSize` with
`Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q))`. -/
noncomputable def univEquiv {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (q dR : ℕ) (hq : 0 < q) (hdR : 0 < dR) (lc : BiRegularLC β γ) :
    Fin (feigeMaxKCover (β := β) (γ := γ) q dR lc).univSize ≃
      Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q)) :=
  have hbpos : 0 < blkSize γ q dR := blkSize_pos γ hq hdR
  have hblen : 0 < (blkList γ q dR).length := hbpos
  { toFun := fun x ↦
      (⟨x.1 / blkSize γ q dR, Nat.div_lt_of_lt_mul (by
          have := x.2; change x.1 < lc.numRight * blkSize γ q dR at this; rwa [Nat.mul_comm])⟩,
       (blkList γ q dR)[x.1 % blkSize γ q dR]'(Nat.mod_lt x.1 hblen))
    invFun := fun p ↦
      ⟨p.1.1 * blkSize γ q dR + (blkList γ q dR).idxOf p.2, by
        have hmem : p.2 ∈ blkList γ q dR := mem_allList p.2
        have hlt : (blkList γ q dR).idxOf p.2 < blkSize γ q dR :=
          List.idxOf_lt_length_of_mem hmem
        have hm : (p.1.1 + 1) * blkSize γ q dR ≤ lc.numRight * blkSize γ q dR :=
          Nat.mul_le_mul_right _ p.1.2
        have hring : p.1.1 * blkSize γ q dR + blkSize γ q dR = (p.1.1 + 1) * blkSize γ q dR := by
          ring
        change p.1.1 * blkSize γ q dR + (blkList γ q dR).idxOf p.2 < lc.numRight * blkSize γ q dR
        omega⟩
    left_inv := fun x ↦ by
      apply Fin.ext
      dsimp only
      have hnd : (blkList γ q dR).Nodup := nodup_allList _
      have hidx : (blkList γ q dR).idxOf
          ((blkList γ q dR)[x.1 % blkSize γ q dR]'(Nat.mod_lt x.1 hblen)) =
          x.1 % blkSize γ q dR :=
        hnd.idxOf_getElem _ (Nat.mod_lt x.1 hblen)
      rw [hidx, Nat.mul_comm]
      exact Nat.div_add_mod x.1 (blkSize γ q dR)
    right_inv := fun ⟨w, c⟩ ↦ by
      have hmem : c ∈ blkList γ q dR := mem_allList c
      have hlt : (blkList γ q dR).idxOf c < blkSize γ q dR := List.idxOf_lt_length_of_mem hmem
      apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hlt, add_zero]
      · dsimp only
        have hmod : (w.1 * blkSize γ q dR + (blkList γ q dR).idxOf c) % blkSize γ q dR =
            (blkList γ q dR).idxOf c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        simp only [hmod]
        exact List.getElem_idxOf hlt }

/-- Canonical equivalence identifying `Fin inst.sets.length` with `(Fin q × β) × Fin lc.numLeft`. -/
noncomputable def setEquiv {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] (q dR : ℕ) (lc : BiRegularLC β γ) (hL : 0 < lc.numLeft) :
    Fin (feigeMaxKCover (β := β) (γ := γ) q dR lc).sets.length ≃
      (Fin q × β) × Fin lc.numLeft :=
  have hlen := length_sets_feigeMaxKCover (β := β) (γ := γ) q dR lc
  { toFun := fun i ↦
      ((qbList β q)[i.1 / lc.numLeft]'(by
          have hilt : i.1 < (qbList β q).length * lc.numLeft := hlen ▸ i.2
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])),
       ⟨i.1 % lc.numLeft, Nat.mod_lt i.1 hL⟩)
    invFun := fun p ↦
      ⟨(qbList β q).idxOf p.1 * lc.numLeft + p.2.1, by
        have hidx : (qbList β q).idxOf p.1 < (qbList β q).length :=
          List.idxOf_lt_length_of_mem (mem_qbList p.1)
        have hm : ((qbList β q).idxOf p.1 + 1) * lc.numLeft ≤ (qbList β q).length * lc.numLeft :=
          Nat.mul_le_mul_right _ hidx
        have hring : (qbList β q).idxOf p.1 * lc.numLeft + lc.numLeft =
            ((qbList β q).idxOf p.1 + 1) * lc.numLeft := by ring
        rw [hlen]; omega⟩
    left_inv := fun i ↦ by
      apply Fin.ext; dsimp only
      have hilt : i.1 < (qbList β q).length * lc.numLeft := hlen ▸ i.2
      have hq : i.1 / lc.numLeft < (qbList β q).length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [(nodup_qbList β q).idxOf_getElem _ hq, Nat.mul_comm]
      exact Nat.div_add_mod i.1 lc.numLeft
    right_inv := fun ⟨p, u⟩ ↦ by
      have hidx : (qbList β q).idxOf p < (qbList β q).length :=
        List.idxOf_lt_length_of_mem (mem_qbList p)
      apply Prod.ext
      · dsimp only
        have hdiv : ((qbList β q).idxOf p * lc.numLeft + u.1) / lc.numLeft =
            (qbList β q).idxOf p := by
          rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt u.2, add_zero]
        simp only [hdiv]
        exact List.getElem_idxOf hidx
      · apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2] }

private theorem getD_sets_feigeMaxKCover {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] [Nonempty γ] {q dR : ℕ} {lc : BiRegularLC β γ} (hL : 0 < lc.numLeft)
    (i : Fin (feigeMaxKCover q dR lc).sets.length) :
    let p := setEquiv q dR lc hL i
    (feigeMaxKCover q dR lc).sets.getD i.1 [] = setForPair (dR := dR) p.1.1 p.1.2 lc p.2.1 := by
  dsimp only
  have hi' : i.1 < ((qbList β q).flatMap fun p ↦
      (List.range lc.numLeft).map fun u ↦ setForPair (dR := dR) p.1 p.2 lc u).length := i.2
  change ((qbList β q).flatMap fun p ↦
      (List.range lc.numLeft).map fun u ↦ setForPair (dR := dR) p.1 p.2 lc u).getD i.1 [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    getElem_flatMap_uniform (qbList β q)
      (fun p ↦ (List.range lc.numLeft).map fun u ↦ setForPair (dR := dR) p.1 p.2 lc u)
      lc.numLeft hL (fun _ _ ↦ by simp) hi']
  simp only [List.getElem_map, List.getElem_range]
  rfl

theorem getD_groups_feigeMaxKCover {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] [Nonempty γ] {q dR : ℕ} {lc : BiRegularLC β γ} (hL : 0 < lc.numLeft)
    (i : Fin (feigeMaxKCover q dR lc).sets.length) :
    let p := setEquiv q dR lc hL i
    (feigeMaxKCover q dR lc).groups.getD i.1 0 = p.1.1.1 * lc.numLeft + p.2.1 := by
  dsimp only
  have hg_lt : i.1 < ((qbList β q).flatMap fun p ↦
      (List.range lc.numLeft).map fun u ↦ p.1.1 * lc.numLeft + u).length := by
    change i.1 < (feigeMaxKCover q dR lc).groups.length
    rw [length_groups_feigeMaxKCover, ← length_sets_feigeMaxKCover]; exact i.2
  change ((qbList β q).flatMap fun p ↦
      (List.range lc.numLeft).map fun u ↦ p.1.1 * lc.numLeft + u).getD i.1 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_lt, Option.getD_some,
    getElem_flatMap_uniform (qbList β q)
      (fun p ↦ (List.range lc.numLeft).map fun u ↦ p.1.1 * lc.numLeft + u)
      lc.numLeft hL (fun _ _ ↦ by simp) hg_lt]
  simp only [List.getElem_map, List.getElem_range]
  rfl

theorem mem_setFinset_feigeMaxKCover_iff {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] [Nonempty γ] {q dR : ℕ} (hq : 0 < q) (hdR : 0 < dR)
    {lc : BiRegularLC β γ} (hL : 0 < lc.numLeft)
    (x : Fin (feigeMaxKCover q dR lc).univSize)
    (i : Fin (feigeMaxKCover q dR lc).sets.length) :
    x ∈ (feigeMaxKCover q dR lc).setFinset i ↔
      let ⟨w, nbrs, f⟩ := univEquiv q dR hq hdR lc x
      let ⟨⟨j, a⟩, u⟩ := setEquiv q dR lc hL i
      let e := incEdgeAt lc w.1 (nbrs j).1
      e.src = u.1 ∧ f (e.constraint a) = j := by
  simp only [MaxKCoverInstance.setFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [getD_sets_feigeMaxKCover hL i, mem_setForPair_iff hq hdR]
  have hxlt : x.1 < lc.numRight * blkSize γ q dR := x.2
  simp only [hxlt, true_and]
  rfl

/-! ### Bi-regularity incidence counting for `incEdgeAt` -/

theorem length_incEdges_eq {β γ : Type} {lc : BiRegularLC β γ} {dL dR : ℕ}
    (hreg : lc.IsBiRegular dL dR) {w : ℕ} (hw : w < lc.numRight) :
    (incEdges lc w).length = dR := by
  unfold incEdges
  rw [← List.countP_eq_length_filter]
  exact hreg.2.2.2.2 w hw

theorem card_src_incEdgeAt_eq {β γ : Type} [Nonempty γ] {lc : BiRegularLC β γ} {dL dR : ℕ}
    (hreg : lc.IsBiRegular dL dR) (u : Fin lc.numLeft) :
    ((Finset.univ : Finset (Fin lc.numRight × Fin dR)).filter fun p ↦
      (incEdgeAt lc p.1.1 p.2.1).src = u.1).card = dL := by
  have hsum :
      ((Finset.univ : Finset (Fin lc.numRight × Fin dR)).filter fun p ↦
        (incEdgeAt lc p.1.1 p.2.1).src = u.1).card =
      ∑ w : Fin lc.numRight, ((incEdges lc w.1).countP fun e ↦ decide (e.src = u.1)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hlen : (incEdges lc w.1).length = dR := length_incEdges_eq hreg w.2
    have hfin := list_eq_map_finRange (incEdges lc w.1)
    conv_rhs => rw [← hfin, List.countP_map, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun s _ ↦ ⟨s.1, hlen.symm ▸ s.2⟩) ?_ ?_ ?_
    · intro s hs
      have hsrc := (Finset.mem_filter.1 hs).2
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Function.comp_apply, decide_eq_true_eq]
      have hget : incEdgeAt lc w.1 s.1 = (incEdges lc w.1)[s.1]'(hlen.symm ▸ s.2) := by
        unfold incEdgeAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ s.2),
          Option.getD_some]
      exact hget ▸ hsrc
    · intro s1 _ s2 _ h; exact Fin.ext (by injection h)
    · intro s hs
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Function.comp_apply, decide_eq_true_eq] at hs
      refine ⟨⟨s.1, hlen ▸ s.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      unfold incEdgeAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem s.2, Option.getD_some]
      exact hs
  rw [hsum]
  have hpart : ∀ l : List (Edge (β → γ)), (∀ e ∈ l, e.dst < lc.numRight) →
      ∑ w : Fin lc.numRight, ((l.filter fun e ↦ decide (e.dst = w.1)).countP fun e ↦
        decide (e.src = u.1)) = l.countP fun e ↦ decide (e.src = u.1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons e es ih =>
      intro hl
      have he_dst : e.dst < lc.numRight := hl e List.mem_cons_self
      have ih' := ih fun d hd ↦ hl d (List.mem_cons_of_mem e hd)
      simp only [List.filter_cons, List.countP_cons]
      have hsplit : ∀ w : Fin lc.numRight,
          (if decide (e.dst = w.1) = true then e :: List.filter (fun d ↦ decide (d.dst = w.1)) es
            else List.filter (fun d ↦ decide (d.dst = w.1)) es).countP
              (fun d ↦ decide (d.src = u.1)) =
          ((List.filter (fun d ↦ decide (d.dst = w.1)) es).countP fun d ↦ decide (d.src = u.1)) +
          if w = ⟨e.dst, he_dst⟩ then (if decide (e.src = u.1) = true then 1 else 0) else 0 := by
        intro w
        by_cases hw : w = ⟨e.dst, he_dst⟩
        · subst hw; simp [List.countP_cons]
        · have hne : e.dst ≠ w.1 := fun h ↦ hw (Fin.ext h.symm)
          simp [hw, hne]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih']
      simp
  rw [show (∑ w : Fin lc.numRight, (incEdges lc w.1).countP fun e ↦ decide (e.src = u.1)) =
      lc.edges.countP fun e ↦ decide (e.src = u.1) from
    hpart lc.edges (fun e he ↦ (hreg.2.2.1 e he).2)]
  exact hreg.2.2.2.1 u.1 u.2

theorem double_count_biRegular {β γ : Type} [Nonempty γ] {lc : BiRegularLC β γ} {dL dR : ℕ}
    (hreg : lc.IsBiRegular dL dR) :
    dL * lc.numLeft = dR * lc.numRight ∧ lc.edges.length = dR * lc.numRight := by
  have hcard_total :
      ∑ u : Fin lc.numLeft,
        ((Finset.univ : Finset (Fin lc.numRight × Fin dR)).filter fun p ↦
          (incEdgeAt lc p.1.1 p.2.1).src = u.1).card =
      dR * lc.numRight := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun u : Fin lc.numLeft ↦
          (Finset.univ : Finset (Fin lc.numRight × Fin dR)).filter fun p ↦
            (incEdgeAt lc p.1.1 p.2.1).src = u.1) = Finset.univ := by
        ext ⟨w, s⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        have hlen := length_incEdges_eq hreg w.2
        have he_mem : incEdgeAt lc w.1 s.1 ∈ lc.edges := by
          unfold incEdgeAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ s.2),
            Option.getD_some]
          exact (List.mem_filter.1 (List.getElem_mem (hlen.symm ▸ s.2))).1
        exact ⟨⟨(incEdgeAt lc w.1 s.1).src, (hreg.2.2.1 _ he_mem).1⟩, rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.mul_comm]
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact hne (Fin.ext (h1.symm.trans h2))
  have h1 : dL * lc.numLeft = dR * lc.numRight := by
    have hconst : ∑ _u : Fin lc.numLeft, dL = dR * lc.numRight := by
      simpa only [card_src_incEdgeAt_eq hreg] using hcard_total
    simpa [Nat.mul_comm] using hconst
  have h2 : lc.edges.length = dR * lc.numRight := by
    have hsum : ∀ l : List (Edge (β → γ)), (∀ e ∈ l, e.dst < lc.numRight) →
        ∑ w : Fin lc.numRight, (l.countP fun e ↦ decide (e.dst = w.1)) = l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons e es ih =>
        intro hl
        have he : e.dst < lc.numRight := hl e List.mem_cons_self
        simp only [List.countP_cons, List.length_cons]
        have hsp : ∀ w : Fin lc.numRight,
            es.countP (fun d ↦ decide (d.dst = w.1)) +
              (if decide (e.dst = w.1) = true then 1 else 0) =
            es.countP (fun d ↦ decide (d.dst = w.1)) + if w = ⟨e.dst, he⟩ then 1 else 0 := by
          intro w
          by_cases hw : w = ⟨e.dst, he⟩
          · subst hw; simp
          · have hne : e.dst ≠ w.1 := fun h ↦ hw (Fin.ext h.symm)
            simp [hw, hne]
        simp_rw [hsp]
        rw [Finset.sum_add_distrib, ih (fun d hd ↦ hl d (List.mem_cons_of_mem e hd))]
        simp
    have heq := hsum lc.edges (fun e he ↦ (hreg.2.2.1 e he).2)
    have hreg_sum : ∑ w : Fin lc.numRight, (lc.edges.countP fun e ↦ decide (e.dst = w.1)) =
        dR * lc.numRight := by
      have : ∀ w : Fin lc.numRight, lc.edges.countP (fun e ↦ decide (e.dst = w.1)) = dR :=
        fun w ↦ hreg.2.2.2.2 w.1 w.2
      simp [this, Nat.mul_comm]
    omega
  exact ⟨h1, h2⟩

/-- Reusable coordinate-fixing count: `|{nbrs : Fin q → Fin dR | nbrs j = s}| * dR = dR ^ q`. -/
theorem card_nbrs_fix_one {q dR : ℕ} (j : Fin q) (s : Fin dR) :
    ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦ nbrs j = s).card * dR =
      dR ^ q := by
  have hpart : ∑ s' : Fin dR,
      ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦ nbrs j = s').card = dR ^ q := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun s' : Fin dR ↦
          (Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦ nbrs j = s') = Finset.univ := by
        ext nbrs; simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro s1 _ s2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact hne (h1.symm.trans h2)
  have hsame : ∀ s' : Fin dR,
      ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦ nbrs j = s').card =
      ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦ nbrs j = s).card := by
    intro s'
    refine Finset.card_bij (fun nbrs _ ↦ fun j' ↦ if j' = j then s else nbrs j')
      (fun _ _ ↦ by simp)
      (fun n1 hn1 n2 hn2 heq ↦ funext fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'
          exact (Finset.mem_filter.1 hn1).2.trans (Finset.mem_filter.1 hn2).2.symm
        · have := congrFun heq j'; simpa [hj'] using this)
      fun g hg ↦ ⟨fun j' ↦ if j' = j then s' else g j', by simp, funext fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'; simp [(Finset.mem_filter.1 hg).2]
        · simp [hj']⟩
  simp_rw [hsame] at hpart
  simpa [Nat.mul_comm] using hpart

/-- Reusable block-incidence count for fixed `(j, u)`:
`|{(w, nbrs) | (incEdgeAt lc w (nbrs j)).src = u}| * dR = dL * dR ^ q`. -/
theorem card_blk_src_eq_mul_dR {β γ : Type} [Nonempty γ] {q dL dR : ℕ} {lc : BiRegularLC β γ}
    (hreg : lc.IsBiRegular dL dR) (j : Fin q) (u : Fin lc.numLeft) :
    ((Finset.univ : Finset (Fin lc.numRight × (Fin q → Fin dR))).filter fun blk ↦
      (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1).card * dR = dL * dR ^ q := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
  have hrow : ∀ w : Fin lc.numRight,
      (∑ nbrs : Fin q → Fin dR,
        if (incEdgeAt lc w.1 (nbrs j).1).src = u.1 then 1 else 0) * dR =
      ((Finset.univ : Finset (Fin dR)).filter fun s ↦
        (incEdgeAt lc w.1 s.1).src = u.1).card * dR ^ q := by
    intro w
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin q → Fin dR))
      (fun nbrs ↦ nbrs j), Finset.sum_mul]
    have hf : ∀ s : Fin dR,
        (∑ nbrs ∈ (Finset.univ : Finset (Fin q → Fin dR)).filter (fun nbrs ↦ nbrs j = s),
          if (incEdgeAt lc w.1 (nbrs j).1).src = u.1 then 1 else 0) * dR =
        (if (incEdgeAt lc w.1 s.1).src = u.1 then dR ^ q else 0) := by
      intro s
      have hc : ∀ nbrs ∈ (Finset.univ : Finset (Fin q → Fin dR)).filter
          (fun nbrs ↦ nbrs j = s),
          (if (incEdgeAt lc w.1 (nbrs j).1).src = u.1 then 1 else 0) =
          (if (incEdgeAt lc w.1 s.1).src = u.1 then 1 else 0) := by
        intro nbrs hnbr; rw [(Finset.mem_filter.1 hnbr).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      by_cases hs : (incEdgeAt lc w.1 s.1).src = u.1
      · simp only [hs, ↓reduceIte, mul_one]; exact card_nbrs_fix_one j s
      · simp [hs]
    simp_rw [hf]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  simp_rw [hrow]
  rw [← Finset.sum_mul]
  congr 1
  rw [← card_src_incEdgeAt_eq hreg u, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.card_filter]

/-! ### Well-formedness, Uniformity, and YES Completeness -/

theorem isWellFormed_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] {q dR dL : ℕ} (hq : 0 < q) (hdR : 0 < dR)
    {lc : BiRegularLC β γ} (hreg : lc.IsBiRegular dL dR) :
    (feigeMaxKCover q dR lc).IsWellFormed := by
  classical
  refine ⟨Nat.mul_pos hreg.2.1 (blkSize_pos γ hq hdR), Nat.mul_pos hq hreg.1, ?_, ?_, ?_⟩
  · rw [length_groups_feigeMaxKCover, length_sets_feigeMaxKCover]
  · intro i
    rw [getD_groups_feigeMaxKCover hreg.1 i]
    set p := setEquiv q dR lc hreg.1 i
    have hm : (p.1.1.1 + 1) * lc.numLeft ≤ q * lc.numLeft := Nat.mul_le_mul_right _ p.1.1.2
    have hring : p.1.1.1 * lc.numLeft + lc.numLeft = (p.1.1.1 + 1) * lc.numLeft := by ring
    change p.1.1.1 * lc.numLeft + p.2.1 < q * lc.numLeft
    omega
  · intro i x hx
    rw [getD_sets_feigeMaxKCover hreg.1 i, mem_setForPair_iff hq hdR] at hx
    exact hx.1

theorem isUniform_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] {q dR dL : ℕ} (hq : 0 < q) (hdR : 0 < dR)
    {lc : BiRegularLC β γ} (hreg : lc.IsBiRegular dL dR) :
    (feigeMaxKCover q dR lc).IsUniform := by
  classical
  intro i
  set p := setEquiv q dR lc hreg.1 i
  set j := p.1.1
  set a := p.1.2
  set u := p.2
  have hcard_eq : ((feigeMaxKCover q dR lc).setFinset i).card =
      ((Finset.univ : Finset (Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q)))).filter
        fun x ↦ (incEdgeAt lc x.1.1 (x.2.1 j).1).src = u.1 ∧
          x.2.2 ((incEdgeAt lc x.1.1 (x.2.1 j).1).constraint a) = j).card := by
    refine Finset.card_bij (fun x _ ↦ univEquiv q dR hq hdR lc x) ?_ ?_ ?_
    · intro x hx
      rw [mem_setFinset_feigeMaxKCover_iff hq hdR hreg.1] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    · intro _ _ _ _ h; exact (univEquiv q dR hq hdR lc).injective h
    · intro y hy
      refine ⟨(univEquiv q dR hq hdR lc).symm y, ?_, Equiv.apply_symm_apply _ y⟩
      rw [mem_setFinset_feigeMaxKCover_iff hq hdR hreg.1, Equiv.apply_symm_apply]
      exact (Finset.mem_filter.1 hy).2
  rw [hcard_eq]
  have hcol_card : ∀ b : γ,
      ((Finset.univ : Finset (γ → Fin q)).filter fun f ↦ f b = j).card * q =
      q ^ Fintype.card γ := by
    intro b
    have hpart : ∑ j' : Fin q,
        ((Finset.univ : Finset (γ → Fin q)).filter fun f ↦ f b = j').card =
        q ^ Fintype.card γ := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.univ.biUnion fun j' : Fin q ↦
            (Finset.univ : Finset (γ → Fin q)).filter fun f ↦ f b = j') = Finset.univ := by
          ext f; simp
        rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      · intro j1 _ j2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_filter]
        intro _ _ h1 h2; exact hne (h1.symm.trans h2)
    have hsame : ∀ j' : Fin q,
        ((Finset.univ : Finset (γ → Fin q)).filter fun f ↦ f b = j').card =
        ((Finset.univ : Finset (γ → Fin q)).filter fun f ↦ f b = j).card := by
      intro j'
      refine Finset.card_bij (fun f _ ↦ fun c ↦ if c = b then j else f c)
        (fun _ _ ↦ by simp)
        (fun f1 hf1 f2 hf2 heq ↦ funext fun c ↦ by
          by_cases hcb : c = b
          · subst hcb
            exact (Finset.mem_filter.1 hf1).2.trans (Finset.mem_filter.1 hf2).2.symm
          · have := congrFun heq c; simpa [hcb] using this)
        fun g hg ↦ ⟨fun c ↦ if c = b then j' else g c, by simp, funext fun c ↦ by
          by_cases hcb : c = b
          · subst hcb; simp [(Finset.mem_filter.1 hg).2]
          · simp [hcb]⟩
    simp_rw [hsame] at hpart
    simpa [Nat.mul_comm] using hpart
  have hmul :
      ((Finset.univ : Finset (Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q)))).filter
        fun x ↦ (incEdgeAt lc x.1.1 (x.2.1 j).1).src = u.1 ∧
          x.2.2 ((incEdgeAt lc x.1.1 (x.2.1 j).1).constraint a) = j).card * (q * dR) =
      dL * (dR ^ q * q ^ Fintype.card γ) := by
    have hstep1 :
        ((Finset.univ : Finset (Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q)))).filter
          fun x ↦ (incEdgeAt lc x.1.1 (x.2.1 j).1).src = u.1 ∧
            x.2.2 ((incEdgeAt lc x.1.1 (x.2.1 j).1).constraint a) = j).card * q =
        ((Finset.univ : Finset (Fin lc.numRight × (Fin q → Fin dR))).filter fun blk ↦
          (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1).card * q ^ Fintype.card γ := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul,
        Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun nbrs _ ↦ ?_
      by_cases hs : (incEdgeAt lc w.1 (nbrs j).1).src = u.1
      · simp only [hs, true_and, ↓reduceIte, one_mul, ← Finset.card_filter]
        exact hcol_card _
      · simp [hs]
    calc _ = (((Finset.univ : Finset (Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q)))).filter
              fun x ↦ (incEdgeAt lc x.1.1 (x.2.1 j).1).src = u.1 ∧
                x.2.2 ((incEdgeAt lc x.1.1 (x.2.1 j).1).constraint a) = j).card * q) * dR := by
            ring
      _ = (((Finset.univ : Finset (Fin lc.numRight × (Fin q → Fin dR))).filter fun blk ↦
            (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1).card * dR) * q ^ Fintype.card γ := by
            rw [hstep1]; ring
      _ = (dL * dR ^ q) * q ^ Fintype.card γ := by rw [card_blk_src_eq_mul_dR hreg j u]
      _ = dL * (dR ^ q * q ^ Fintype.card γ) := by ring
  have hdc := (double_count_biRegular hreg).1
  have hmul_eq :
      ((Finset.univ : Finset (Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q)))).filter
        fun x ↦ (incEdgeAt lc x.1.1 (x.2.1 j).1).src = u.1 ∧
          x.2.2 ((incEdgeAt lc x.1.1 (x.2.1 j).1).constraint a) = j).card *
      (q * lc.numLeft) * dR =
      (lc.numRight * blkSize γ q dR) * dR := by
    rw [blkSize_eq]
    calc _ = (((Finset.univ : Finset (Fin lc.numRight × ((Fin q → Fin dR) × (γ → Fin q)))).filter
              fun x ↦ (incEdgeAt lc x.1.1 (x.2.1 j).1).src = u.1 ∧
                x.2.2 ((incEdgeAt lc x.1.1 (x.2.1 j).1).constraint a) = j).card * (q * dR)) *
            lc.numLeft := by ring
      _ = (dL * (dR ^ q * q ^ Fintype.card γ)) * lc.numLeft := by rw [hmul]
      _ = (dL * lc.numLeft) * (dR ^ q * q ^ Fintype.card γ) := by ring
      _ = (dR * lc.numRight) * (dR ^ q * q ^ Fintype.card γ) := by rw [hdc]
      _ = (lc.numRight * (dR ^ q * q ^ Fintype.card γ)) * dR := by ring
  exact Nat.eq_of_mul_eq_mul_right hdR hmul_eq

theorem hasFullDisjointCover_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty γ] {q dR dL : ℕ} (hq : 0 < q) (hdR : 0 < dR)
    {lc : BiRegularLC β γ} (hreg : lc.IsBiRegular dL dR)
    (hsat : (lc.toPCPGraph.toGraph projectionEval).Satisfiable) :
    (feigeMaxKCover q dR lc).HasFullDisjointCover := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let inst := feigeMaxKCover (β := β) (γ := γ) q dR lc
  let pick : Fin q × Fin lc.numLeft → Fin inst.sets.length := fun p ↦
    (setEquiv q dR lc hreg.1).symm ((p.1, (σ p.2.1).1), p.2)
  have hpick_inj : Function.Injective pick := fun p1 p2 heq ↦ by
    have h1 := (setEquiv q dR lc hreg.1).symm.injective heq
    exact Prod.ext (congrArg (fun x ↦ x.1.1) h1) (congrArg (fun x ↦ x.2) h1)
  let S : Finset (Fin inst.sets.length) := Finset.univ.image pick
  have hScard : S.card = inst.numGroups := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; rfl
  have hsat_inc : ∀ (w : Fin lc.numRight) (s : Fin dR),
      (incEdgeAt lc w.1 s.1).constraint (σ (incEdgeAt lc w.1 s.1).src).1 = (σ w.1).2 := by
    intro w s
    have hlen := length_incEdges_eq hreg w.2
    have he_mem : incEdgeAt lc w.1 s.1 ∈ incEdges lc w.1 := by
      unfold incEdgeAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ s.2), Option.getD_some]
      exact List.getElem_mem (hlen.symm ▸ s.2)
    have hfilt := List.mem_filter.1 he_mem
    have hdst : (incEdgeAt lc w.1 s.1).dst = w.1 := of_decide_eq_true hfilt.2
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.1 hfilt.1
    have hsat_i := (BiRegularLC.satisfies_toPCPGraph_iff lc σ ⟨idx, hidx_lt⟩).1 (hσ ⟨idx, hidx_lt⟩)
    rw [hget, hdst] at hsat_i
    exact hsat_i
  refine ⟨S, hScard, ?_, ?_⟩
  · intro i hi i' hi' hne
    obtain ⟨⟨j1, u1⟩, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨⟨j2, u2⟩, -, rfl⟩ := Finset.mem_image.1 hi'
    have hpair_ne : (j1, u1) ≠ (j2, u2) := fun h ↦ hne (congrArg pick h)
    refine ⟨Finset.disjoint_left.2 fun x hx1 hx2 ↦ ?_, ?_⟩
    · rw [mem_setFinset_feigeMaxKCover_iff hq hdR hreg.1] at hx1 hx2
      dsimp only [pick] at hx1 hx2
      rw [Equiv.apply_symm_apply] at hx1 hx2
      dsimp only at hx1 hx2
      set y := univEquiv q dR hq hdR lc x
      have he1 := hsat_inc y.1 (y.2.1 j1)
      have he2 := hsat_inc y.1 (y.2.1 j2)
      rw [hx1.1] at he1; rw [hx2.1] at he2
      have hj_eq : j1 = j2 := by rw [← hx1.2, he1, ← he2, hx2.2]
      subst hj_eq
      have hu_eq : u1 = u2 := Fin.ext (hx1.1.symm.trans hx2.1)
      exact hpair_ne (Prod.ext rfl hu_eq)
    · rw [getD_groups_feigeMaxKCover hreg.1, getD_groups_feigeMaxKCover hreg.1]
      dsimp only [pick]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      intro heq
      have hdiv := congrArg (· / lc.numLeft) heq
      have hmod := congrArg (· % lc.numLeft) heq
      rw [Nat.mul_comm _ lc.numLeft, Nat.mul_comm _ lc.numLeft,
        Nat.mul_add_div hreg.1, Nat.mul_add_div hreg.1,
        Nat.div_eq_of_lt u1.2, Nat.div_eq_of_lt u2.2, add_zero, add_zero] at hdiv
      rw [Nat.mul_comm _ lc.numLeft, Nat.mul_comm _ lc.numLeft,
        Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt u1.2, Nat.mod_eq_of_lt u2.2] at hmod
      exact hpair_ne (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
  · unfold MaxKCoverInstance.coverCard
    have huniv : S.biUnion inst.setFinset = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      set y := univEquiv q dR hq hdR lc x
      let j : Fin q := y.2.2 (σ y.1.1).2
      have hlen := length_incEdges_eq hreg y.1.2
      have he_mem : incEdgeAt lc y.1.1 (y.2.1 j).1 ∈ lc.edges := by
        unfold incEdgeAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ (y.2.1 j).2),
          Option.getD_some]
        exact (List.mem_filter.1 (List.getElem_mem (hlen.symm ▸ (y.2.1 j).2))).1
      let u : Fin lc.numLeft := ⟨(incEdgeAt lc y.1.1 (y.2.1 j).1).src, (hreg.2.2.1 _ he_mem).1⟩
      refine ⟨pick (j, u), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [mem_setFinset_feigeMaxKCover_iff hq hdR hreg.1]
      dsimp only [pick]
      rw [Equiv.apply_symm_apply]
      refine ⟨rfl, ?_⟩
      have hs := hsat_inc y.1 (y.2.1 j)
      exact hs ▸ rfl
    rw [huniv, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_2405_18754
