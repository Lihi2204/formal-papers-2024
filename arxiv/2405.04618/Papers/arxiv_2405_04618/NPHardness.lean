module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Powell, Ann Melissa Campbell, Mojtaba
   Hosseini, "Underground Freight Transportation for Package Delivery in Urban Environments",
   arXiv:2405.04618, https://arxiv.org/abs/2405.04618. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04618.DecisionProblem
public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.RootedKCT

import Papers.arxiv_2405_04618.ForestStructure
import PaperLib.Combinatorics.Digraph.OutForest
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathrm{NP}$-Hardness of the $n_d$-UFT Network Design Problem (Proposition 1)

Formalizes Proposition 1 (`\label{props}`, `template.tex:227-238`):
the polynomial-time many-one reduction `rootedKCTToUFT` from the Rooted $k$-Cardinality Tree
decision problem (`Computability.rootedKCTLanguage`, `Fischetti et al., 1994`) to the $n_d$-UFT
decision problem (`uftDecisionLanguage`, defined in `Papers.arxiv_2405_04618.DecisionProblem`),
yielding unconditional $\mathrm{NP}$-hardness (`proposition_one_uftDecision_isNPHard`) from
`Computability.isNPHard_rootedKCT` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_04618.rootedKCTToUFT`,
  `Papers.arxiv_2405_04618.rootedKCTToUFT_mem_iff`,
  `Papers.arxiv_2405_04618.computableInPolyTime_rootedKCTToUFT`: faithful polynomial-time
  reduction from `Computability.rootedKCTLanguage` to `uftDecisionLanguage`.
- `Papers.arxiv_2405_04618.embedToKCT`,
  `Papers.arxiv_2405_04618.retractFromKCT`,
  `Papers.arxiv_2405_04618.computableInPolyTime_embedToKCT`,
  `Papers.arxiv_2405_04618.computableInPolyTime_retractFromKCT`: polynomial-time embedding and
  retraction transferring $\mathrm{NP}$-hardness across encodings.
- `Papers.arxiv_2405_04618.polyTimeManyOneReducible_rootedKCT_uftDecision`,
  `Papers.arxiv_2405_04618.isNPHard_uftDecision_of_isNPHard_rootedKCT`,
  `Papers.arxiv_2405_04618.proposition_one_uftDecision_isNPHard`: Proposition 1 establishing
  $\mathrm{NP}$-hardness of `uftDecisionLanguage` under `encodeUFTDecision`.

## Source correspondence

- `template.tex`, Section 2.1 (`\label{props}`, Proposition 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04618

open Finset Computability

/-! ### Section 1: Polynomial-Time Combinator Helpers -/

private abbrev CPoly {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  ComputableInPolyTime ea eb f

section PolyHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma padd {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea unaryUnit (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pbadd {f g : α → ℕ} (hf : CPoly ea encodeBinaryNat f)
    (hg : CPoly ea encodeBinaryNat g) : CPoly ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_binary
private lemma pbsub {f g : α → ℕ} (hf : CPoly ea encodeBinaryNat f)
    (hg : CPoly ea encodeBinaryNat g) : CPoly ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_binary
private lemma pbmul {f g : α → ℕ} (hf : CPoly ea encodeBinaryNat f)
    (hg : CPoly ea encodeBinaryNat g) : CPoly ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary
private lemma pble {f g : α → ℕ} (hf : CPoly ea encodeBinaryNat f)
    (hg : CPoly ea encodeBinaryNat g) : CPoly ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary
private lemma pblt {f g : α → ℕ} (hf : CPoly ea encodeBinaryNat f)
    (hg : CPoly ea encodeBinaryNat g) : CPoly ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binary
private lemma pbeq {f g : α → ℕ} (hf : CPoly ea encodeBinaryNat f)
    (hg : CPoly ea encodeBinaryNat g) : CPoly ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary
private lemma pbmin {f g : α → ℕ} (hf : CPoly ea encodeBinaryNat f)
    (hg : CPoly ea encodeBinaryNat g) : CPoly ea encodeBinaryNat (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (pble hf hg) hf hg).of_eq fun x ↦ by
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega

private lemma unaryToBinaryPoly : ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let encU2 := encodeProdList unaryUnit unaryUnit
  let encBinPoly : CPoly encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  let natOfBitsPoly : CPoly (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode fun L ↦
      (stripTrailingFalse_eq_encodeBinaryNat L).symm
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hstep : CPoly (encodeProdList encU2 id) id step :=
    ((((computableInPolyTime_snd encU2 id).comp natOfBitsPoly).prodMk
      (computableInPolyTime_const (encodeProdList encU2 id) encodeBinaryNat 1)).comp
      computableInPolyTime_add_binary).comp encBinPoly
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => rw [iterUnary_zero, encodeBinaryNat_zero]
    | succ k ih => rw [iterUnary_succ, ih]; dsimp only [step]; rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit id []) hstep (Polynomial.X + Polynomial.C 1)
    fun n j hj ↦ by
      change j ≤ n at hj
      rw [hinv n j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, length_unaryUnit]
      have hlog : Nat.log 2 j ≤ j := Nat.log_le_self 2 j
      exact (length_encodeBinaryNat_le j).trans (by omega)
  refine (hiter.comp natOfBitsPoly).of_eq fun n ↦ ?_
  change natOfBits (iterUnary step (fun _ ↦ []) n n) = n
  rw [hinv n n, natOfBits_encodeBinaryNat]

private lemma binaryToUnaryOfLe [Finite αΓ] {f B : α → ℕ}
    (hf : CPoly ea encodeBinaryNat f) (hB : CPoly ea unaryUnit B) (hle : ∀ x, f x ≤ B x) :
    CPoly ea unaryUnit f := by
  refine (hB.count_lt
    ((((computableInPolyTime_snd ea unaryUnit).comp unaryToBinaryPoly).prodMk
      ((computableInPolyTime_fst ea unaryUnit).comp hf)).comp
      computableInPolyTime_lt_binary)).of_eq fun x ↦ ?_
  change ((List.range (B x)).filter (fun j ↦ decide (j < f x))).length = f x
  have hcount : ∀ b, f x ≤ b → ((List.range b).filter (fun j ↦ decide (j < f x))).length = f x := by
    intro b hb; induction b with
    | zero => rw [show f x = 0 by omega]; rfl
    | succ b ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hfb : f x ≤ b
      · simp [show decide (b < f x) = false by simp; omega, ih hfb]
      · rw [show f x = b + 1 by omega, List.filter_eq_self.mpr fun j hj ↦
          decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hj)), List.length_range]; simp
  exact hcount (B x) (hle x)

end PolyHelpers

/-! ### Section 2: Polynomial-Time Reduction from Rooted $k$-Cardinality Tree to $1$-UFT -/

private abbrev kctThenUFT (R : RootedKCTInstance) : UFTDecisionInstance :=
  let M := R.weights.sum + 1
  { numMicrohubs := R.numNodes
    numDepotsPool := 1
    numDepots := 1
    arcs := ((R.numNodes, 0), 1) ::
      R.edges.map (fun e ↦
        if e.1 < R.numNodes ∧ e.2 < R.numNodes ∧ e.1 ≠ e.2 ∧ e.2 ≠ 0 then
          (e, 1)
        else
          ((0, 0), 1))
    demands := M :: R.weights.tail.map (fun w ↦ M - w)
    maxLoad := (R.cardK + 1) * M + 1
    distBudget := R.cardK + 1
    targetDemand := (R.cardK + 1) * M - min R.maxWeight R.weights.sum }

/-- Polynomial-time many-one reduction from Rooted $k$-Cardinality Tree (`RootedKCTInstance`) to
$1$-UFT (`UFTDecisionInstance`). Well-formed instances (`1 ≤ R.numNodes` and
`R.weights.length = R.numNodes`) are mapped to unit-distance instances with `numDepots = 1` where
the sole depot connects only to root `0`, the distance budget is `R.cardK + 1`, non-root demands
are `M - w_i` with `M = R.weights.sum + 1` (and `P_0 = M`), and `maxLoad = (R.cardK + 1) * M + 1`
is non-binding; malformed instances map to `noWitnessUFTDecision`. -/
def rootedKCTToUFT (R : RootedKCTInstance) : UFTDecisionInstance :=
  if 1 ≤ R.numNodes ∧ R.weights.length = R.numNodes then
    kctThenUFT R
  else
    noWitnessUFTDecision

/-- Definitional unfolding of `rootedKCTToUFT`. -/
lemma rootedKCTToUFT_def (R : RootedKCTInstance) :
    rootedKCTToUFT R =
      if 1 ≤ R.numNodes ∧ R.weights.length = R.numNodes then
        let M := R.weights.sum + 1
        { numMicrohubs := R.numNodes, numDepotsPool := 1, numDepots := 1
          arcs := ((R.numNodes, 0), 1) :: R.edges.map (fun e ↦
            if e.1 < R.numNodes ∧ e.2 < R.numNodes ∧ e.1 ≠ e.2 ∧ e.2 ≠ 0 then (e, 1)
            else ((0, 0), 1))
          demands := M :: R.weights.tail.map (fun w ↦ M - w)
          maxLoad := (R.cardK + 1) * M + 1, distBudget := R.cardK + 1
          targetDemand := (R.cardK + 1) * M - min R.maxWeight R.weights.sum }
      else { numMicrohubs := 1, numDepotsPool := 1, numDepots := 2, arcs := [],
             demands := [0], maxLoad := 1, distBudget := 0, targetDemand := 1 } := by
  unfold rootedKCTToUFT; rw [noWitnessUFTDecision_def]

section KCTReductionHelpers

private lemma list_sum_eq_sum_fin (l : List ℕ) : (∑ i : Fin l.length, l.getD i.1 0) = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons, show (∑ i : Fin (a :: as).length, (a :: as).getD i.1 0) =
      ∑ i : Fin (as.length + 1), (a :: as).getD i.1 0 from rfl, Fin.sum_univ_succ,
      show (a :: as).getD (0 : Fin (as.length + 1)).1 0 = a from rfl]
    congr 1

private lemma sum_weights_subset_le (R : RootedKCTInstance) (hwlen : R.weights.length = R.numNodes)
    (V : Finset (Fin R.numNodes)) : (∑ v ∈ V, R.weights.getD v.1 0) ≤ R.weights.sum := by
  let f : Fin R.numNodes ↪ Fin R.weights.length := ⟨Fin.cast hwlen.symm, Fin.cast_injective _⟩
  calc (∑ v ∈ V, R.weights.getD v.1 0)
      = ∑ v ∈ V.map f, R.weights.getD v.1 0 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ v : Fin R.weights.length, R.weights.getD v.1 0 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ = R.weights.sum := list_sum_eq_sum_fin R.weights

private lemma kctThenUFT_demands_getD (R : RootedKCTInstance)
    (hwlen : R.weights.length = R.numNodes) (i : Fin R.numNodes) :
    ((kctThenUFT R).demands.getD i.1 0 : ℝ) =
      if i.1 = 0 then (R.weights.sum + 1 : ℝ)
      else (R.weights.sum + 1 : ℝ) - (R.weights.getD i.1 0 : ℝ) := by
  cases hpos : i.1 with
  | zero => simp
  | succ k =>
    cases hw : R.weights with
    | nil => rw [hw, List.length_nil] at hwlen; omega
    | cons w ws =>
      have hkl : k < ws.length := by
        have : i.1 < (w :: ws).length := by rw [← hw, hwlen]; exact i.isLt
        rw [List.length_cons, hpos] at this; omega
      have hle : ws[k]'hkl ≤ (w :: ws).sum + 1 :=
        (List.le_sum_of_mem (List.getElem_mem hkl)).trans (by rw [List.sum_cons]; omega)
      dsimp only [kctThenUFT]
      rw [hw, List.tail_cons, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkl,
        Option.map_some, Option.getD_some,
        show ws.getD k 0 = ws[k]'hkl by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some],
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.cast_sub hle]
      push_cast; ring

private lemma kctThenUFT_toArc_zero_zero (I : UFTDecisionInstance) : I.toArc 0 0 = none := by
  rw [UFTDecisionInstance.toArc_def]; simp

private lemma kctThenUFT_toArc_depot (R : RootedKCTInstance) (hN : 1 ≤ R.numNodes) :
    (kctThenUFT R).toArc R.numNodes 0 =
      some (Node.depot (0 : Fin 1), Node.microhub (⟨0, hN⟩ : Fin R.numNodes)) := by
  have h0 : 0 < R.numNodes := hN
  rw [UFTDecisionInstance.toArc_def, UFTDecisionInstance.decodeNode_def]
  simp [show R.numNodes ≠ 0 by omega, h0]

private lemma kctThenUFT_toArc_edge (R : RootedKCTInstance) (u v : Fin R.numNodes) (hne : u ≠ v) :
    (kctThenUFT R).toArc u.1 v.1 = some (Node.microhub u, Node.microhub v) := by
  rw [UFTDecisionInstance.toArc_def, UFTDecisionInstance.decodeNode_def]
  simp [Fin.val_ne_of_ne hne, u.2, v.2]

private lemma mem_kctThenUFT_arcs_iff (R : RootedKCTInstance) (hN : 1 ≤ R.numNodes)
    (e : Node (Fin R.numNodes) (Fin 1) × Node (Fin R.numNodes) (Fin 1)) :
    e ∈ (kctThenUFT R).toUFTInstance.arcs ↔
      e = (Node.depot (0 : Fin 1), Node.microhub (⟨0, hN⟩ : Fin R.numNodes)) ∨
        ∃ u v : Fin R.numNodes, e = (Node.microhub u, Node.microhub v) ∧ ValidKCTEdge R (u, v) := by
  rw [toUFTInstance_arcs, List.mem_toFinset, List.mem_filterMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hae⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · rw [kctThenUFT_toArc_depot R hN] at hae; injection hae with he; exact Or.inl he.symm
    · rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; split_ifs at hae with hok
      · let u : Fin R.numNodes := ⟨p.1, hok.1⟩; let v : Fin R.numNodes := ⟨p.2, hok.2.1⟩
        have huv : u ≠ v := fun h ↦ hok.2.2.1 (congrArg Fin.val h)
        rw [kctThenUFT_toArc_edge R u v huv] at hae; injection hae with he
        exact Or.inr ⟨u, v, he.symm, validKCTEdge_iff.mpr ⟨huv, hok.2.2.2, hp⟩⟩
      · rw [kctThenUFT_toArc_zero_zero] at hae; cases hae
  · rintro (rfl | ⟨u, v, rfl, hv⟩)
    · exact ⟨((R.numNodes, 0), 1), List.mem_cons_self, kctThenUFT_toArc_depot R hN⟩
    · rw [validKCTEdge_iff] at hv
      refine ⟨((u.1, v.1), 1), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(u.1, v.1), hv.2.2, ?_⟩),
        kctThenUFT_toArc_edge R u v hv.1⟩
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨u.2, v.2, Fin.val_ne_of_ne hv.1, hv.2.1⟩ h

private lemma kctThenUFT_arcs_filter_depot (R : RootedKCTInstance) (hN : 1 ≤ R.numNodes) :
    (kctThenUFT R).toUFTInstance.arcs.filter (fun e ↦ e.1 = Node.depot (0 : Fin 1)) =
      {(Node.depot (0 : Fin 1), Node.microhub (⟨0, hN⟩ : Fin R.numNodes))} := by
  ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨he, he1⟩ ↦ ?_, fun h ↦ h ▸ ⟨(mem_kctThenUFT_arcs_iff R hN _).mpr (Or.inl rfl), rfl⟩⟩
  rcases (mem_kctThenUFT_arcs_iff R hN e).mp he with rfl | ⟨_, _, rfl, _⟩
  · rfl
  · exact False.elim (Sum.inl_ne_inr he1)

private lemma kctThenUFT_exists_in_arc {N : ℕ} {U : UFTInstance (Fin N) (Fin 1)}
    {s : UFTSolution (Fin N) (Fin 1)} (hs : U.IsFeasible s) {v : Fin N}
    (hy1 : s.y (Node.microhub v) = 1) : ∃ e ∈ U.arcs, e.2 = Node.microhub v ∧ s.x e = 1 := by
  have h1 := hs; rw [UFTInstance.isFeasible_def, UFTInstance.microhubInDegree_def] at h1
  have hdeg : (∑ e ∈ U.arcs with e.2 = Node.microhub v, s.x e) = 1 := by
    convert (h1.2.2.2.2.2.1 v).trans hy1
  by_contra hno; push Not at hno
  have hzero : (∑ e ∈ U.arcs with e.2 = Node.microhub v, s.x e) = 0 := Finset.sum_eq_zero fun e he ↦
    let hm := Finset.mem_filter.mp he
    (hs.x_mem_zero_one hm.1).elim id fun hx1 ↦ False.elim (hno e hm.1 hm.2 hx1)
  linarith

private lemma kctThenUFT_dist_eq_one (R : RootedKCTInstance)
    {e : Node (Fin R.numNodes) (Fin 1) × Node (Fin R.numNodes) (Fin 1)}
    (he : e ∈ (kctThenUFT R).toUFTInstance.arcs) : (kctThenUFT R).toUFTInstance.dist e = 1 := by
  rw [toUFTInstance_arcs, List.mem_toFinset, List.mem_filterMap] at he; rcases he with ⟨a, _, hae⟩
  rw [toUFTInstance_dist, UFTDecisionInstance.arcDist_def]
  cases hfind :
      (kctThenUFT R).arcs.find? (fun b ↦ (kctThenUFT R).toArc b.1.1 b.1.2 == some e) with
  | none => exfalso; have hnone := List.find?_eq_none.mp hfind a ‹_›; simp [hae] at hnone
  | some b =>
    have hmem := List.mem_of_find?_eq_some hfind
    rcases List.mem_cons.mp hmem with rfl | htl
    · norm_num
    · rcases List.mem_map.mp htl with ⟨_, _, rfl⟩; split_ifs <;> simp

private lemma kctThenUFT_sum_dist_eq {R : RootedKCTInstance}
    {s : UFTSolution (Fin R.numNodes) (Fin 1)}
    (hbin : ∀ e ∈ (kctThenUFT R).toUFTInstance.arcs, s.x e = 0 ∨ s.x e = 1)
    {e0 : Node (Fin R.numNodes) (Fin 1) × Node (Fin R.numNodes) (Fin 1)}
    {A : Finset (Node (Fin R.numNodes) (Fin 1) × Node (Fin R.numNodes) (Fin 1))}
    (he0 : e0 ∉ A) (hact : by classical exact
      (kctThenUFT R).toUFTInstance.arcs.filter (fun e ↦ s.x e = 1) = insert e0 A) :
    ∑ e ∈ (kctThenUFT R).toUFTInstance.arcs, (kctThenUFT R).toUFTInstance.dist e * s.x e =
      ((1 + A.card : ℕ) : ℝ) := by
  classical
  let U := (kctThenUFT R).toUFTInstance
  have h1 : (∑ e ∈ U.arcs with s.x e = 1, U.dist e * s.x e) = ((1 + A.card : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦ by
        have hm := Finset.mem_filter.mp he; rw [kctThenUFT_dist_eq_one R hm.1, hm.2, mul_one],
      Finset.sum_const, nsmul_eq_mul, mul_one, hact, Finset.card_insert_of_notMem he0]
    push_cast; ring
  have h0 : (∑ e ∈ U.arcs with ¬ s.x e = 1, U.dist e * s.x e) = 0 := Finset.sum_eq_zero fun e he ↦
    let hm := Finset.mem_filter.mp he
    (hbin e hm.1).elim (fun h ↦ by rw [h, mul_zero]) (fun h ↦ False.elim (hm.2 h))
  linarith [Finset.sum_filter_add_sum_filter_not U.arcs (fun e ↦ s.x e = 1)
    (fun e ↦ U.dist e * s.x e)]

private def ReachSteps {α : Type*} (r : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | n + 1, a, c => ∃ b, ReachSteps r n a b ∧ r b c

private lemma exists_reachSteps_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : ∃ n, ReachSteps r n a b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, _, hn, hbc⟩

end KCTReductionHelpers

/-- Correctness of the Rooted-KCT-to-$1$-UFT reduction (`template.tex:231-238`):
`rootedKCTToUFT R ∈ uftDecisionLanguage ↔ R ∈ rootedKCTLanguage`. -/
theorem rootedKCTToUFT_mem_iff (R : RootedKCTInstance) :
    rootedKCTToUFT R ∈ uftDecisionLanguage ↔ R ∈ rootedKCTLanguage := by
  by_cases hwell : 1 ≤ R.numNodes ∧ R.weights.length = R.numNodes
  · obtain ⟨hN, hwlen⟩ := hwell; classical
    have hred : rootedKCTToUFT R = kctThenUFT R := by
      unfold rootedKCTToUFT; simp only [hN, hwlen, and_self, ↓reduceIte]
    rw [hred, mem_uftDecisionLanguage_iff, mem_rootedKCTLanguage_iff]
    let U := (kctThenUFT R).toUFTInstance; let N := R.numNodes; let M := R.weights.sum + 1
    let r0 : Fin N := ⟨0, hN⟩
    let e0 : Node (Fin N) (Fin 1) × Node (Fin N) (Fin 1) := (Node.depot 0, Node.microhub r0)
    have he0_mem : e0 ∈ U.arcs := (mem_kctThenUFT_arcs_iff R hN e0).mpr (Or.inl rfl)
    have hdem_eq (v : Fin N) : U.demand v =
        if v.1 = 0 then (M : ℝ) else (M : ℝ) - (R.weights.getD v.1 0 : ℝ) := by
      dsimp only [M]; rw [toUFTInstance_demand, kctThenUFT_demands_getD R hwlen v]; push_cast; rfl
    have hB_le_KM : min R.maxWeight R.weights.sum ≤ (R.cardK + 1) * M :=
      ((min_le_right _ _).trans_lt (Nat.lt_succ_self _)).le.trans
        (Nat.le_mul_of_pos_left M (Nat.succ_pos _))
    have htgt_eq : ((kctThenUFT R).targetDemand : ℝ) =
        ((R.cardK + 1 : ℕ) : ℝ) * (M : ℝ) - min (R.maxWeight : ℝ) (R.weights.sum : ℝ) := by
      change (((R.cardK + 1) * M - min R.maxWeight R.weights.sum : ℕ) : ℝ) = _
      rw [Nat.cast_sub hB_le_KM]; push_cast; ring
    let toArcPair : Fin N × Fin N → Node (Fin N) (Fin 1) × Node (Fin N) (Fin 1) :=
      fun p ↦ (Node.microhub p.1, Node.microhub p.2)
    have htoArc_inj : Function.Injective toArcPair := fun _ _ h ↦
      Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
    have hdep_filter := kctThenUFT_arcs_filter_depot R hN
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, hobj⟩
      have hs_dep1 : s.y (Node.depot (0 : Fin 1)) = 1 := by
        have h1 := hs; rw [UFTInstance.isFeasible_def, UFTInstance.exactDepotCount_def] at h1
        simpa [U, toUFTInstance_numDepots, Fin.sum_univ_one] using h1.2.2.2.2.1
      have hx_e0 : s.x e0 = 1 := by
        have h1 := hs; rw [UFTInstance.isFeasible_def, UFTInstance.depotOutDegree_def] at h1
        have hout : (∑ e ∈ U.arcs with e.1 = Node.depot (0 : Fin 1), s.x e) =
            s.y (Node.depot (0 : Fin 1)) := by convert h1.2.2.2.1 0
        rw [hdep_filter, Finset.sum_singleton] at hout; exact hout.trans hs_dep1
      have hy_r0 : s.y (Node.microhub r0) = 1 := by
        simpa [e0] using U.y_eq_one_of_x_eq_one hs he0_mem hx_e0
      let T : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N ↦
        toArcPair p ∈ U.arcs ∧ s.x (toArcPair p) = 1
      have hT_valid : ∀ p ∈ T, ValidKCTEdge R p := fun p hp ↦ by
        rcases (mem_kctThenUFT_arcs_iff R hN _).mp (Finset.mem_filter.mp hp).2.1 with
          heq | ⟨u, v, heq, hv⟩
        · exact False.elim (Sum.inl_ne_inr (congrArg Prod.fst heq))
        · obtain rfl : u = p.1 := Sum.inl.inj (congrArg Prod.fst heq).symm
          obtain rfl : v = p.2 := Sum.inl.inj (congrArg Prod.snd heq).symm; exact hv
      have hT_indeg : ∀ v : Fin N, v.1 ≠ 0 → (T.filter (fun e ↦ e.2 = v)).card ≤ 1 := fun v _ ↦
        Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
          have h1 := Finset.mem_filter.mp hp₁; have h2 := Finset.mem_filter.mp hp₂
          have hm₁ := (Finset.mem_filter.mp h1.1).2; have hm₂ := (Finset.mem_filter.mp h2.1).2
          have heq := U.eq_of_x_eq_one_of_snd_eq hs hm₁.1 hm₂.1 hm₁.2 hm₂.2
            (congrArg Node.microhub (h1.2.trans h2.2.symm))
          exact Prod.ext (Sum.inl.inj (congrArg Prod.fst heq))
            (Sum.inl.inj (congrArg Prod.snd heq))
      have hT_snd_inj : Set.InjOn Prod.snd (T : Set (Fin N × Fin N)) := fun p₁ hp₁ p₂ hp₂ heq ↦
        Finset.card_le_one.mp (hT_indeg p₁.2 (validKCTEdge_iff.mp (hT_valid p₁ hp₁)).2.1)
          p₁ (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, heq.symm⟩)
      have hV_mem_iff (v : Fin N) :
          v ∈ T.image Prod.snd ↔ v.1 ≠ 0 ∧ s.y (Node.microhub v) = 1 :=
        ⟨fun hv ↦ by
            rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
            have hm := (Finset.mem_filter.mp hp).2
            exact ⟨(validKCTEdge_iff.mp (hT_valid p hp)).2.1, U.y_eq_one_of_x_eq_one hs hm.1 hm.2⟩,
          fun ⟨hv0, hy1⟩ ↦ by
            rcases kctThenUFT_exists_in_arc hs hy1 with ⟨e, he_mem, he2, hx1⟩
            rcases (mem_kctThenUFT_arcs_iff R hN e).mp he_mem with rfl | ⟨a, b, rfl, _⟩
            · exact False.elim (hv0 (congrArg Fin.val (Sum.inl.inj he2.symm)))
            · obtain rfl : b = v := Sum.inl.inj he2
              exact Finset.mem_image.mpr ⟨(a, b),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_mem, hx1⟩, rfl⟩⟩
      have hr0_not_mem_V : r0 ∉ T.image Prod.snd := fun h ↦ ((hV_mem_iff r0).mp h).1 rfl
      have he0_not_img : e0 ∉ T.image toArcPair := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨_, _, hp⟩; exact Sum.inl_ne_inr (congrArg Prod.fst hp)
      have harcs_act : U.arcs.filter (fun e ↦ s.x e = 1) = insert e0 (T.image toArcPair) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
        refine ⟨fun ⟨he, hx1⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases (mem_kctThenUFT_arcs_iff R hN e).mp he with rfl | ⟨u, v, rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hx1⟩, rfl⟩
        · rcases h with rfl | ⟨p, hp, rfl⟩
          · exact ⟨he0_mem, hx_e0⟩
          · exact (Finset.mem_filter.mp hp).2
      have hT_le : T.card ≤ R.cardK := by
        have h1 := hs; rw [UFTInstance.isFeasible_def, UFTInstance.withinDistBudget_def] at h1
        have hbudg : (∑ e ∈ U.arcs, U.dist e * s.x e) ≤ ((R.cardK + 1 : ℕ) : ℝ) := by
          simpa [U, toUFTInstance_distBudget] using h1.2.2.1
        have hsum_x :=
          kctThenUFT_sum_dist_eq (fun _ he ↦ hs.x_mem_zero_one he) he0_not_img harcs_act
        rw [Finset.card_image_of_injective _ htoArc_inj] at hsum_x
        have hbudg' : ∑ e ∈ (kctThenUFT R).toUFTInstance.arcs,
            (kctThenUFT R).toUFTInstance.dist e * s.x e ≤ ((R.cardK + 1 : ℕ) : ℝ) := hbudg
        have hle_nat : 1 + T.card ≤ R.cardK + 1 :=
          Nat.cast_le.mp (hsum_x.symm.trans_le hbudg')
        omega
      let W : ℕ := ∑ v ∈ T.image Prod.snd, R.weights.getD v.1 0
      have hobj_eq : U.objective s = ((T.card + 1 : ℕ) : ℝ) * (M : ℝ) - (W : ℝ) := by
        rw [UFTInstance.objective_def]
        have hsub : (∑ v : Fin N, U.demand v * s.y (Node.microhub v)) =
            ∑ v ∈ insert r0 (T.image Prod.snd), U.demand v * s.y (Node.microhub v) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hvS ↦ ?_).symm
          have hv0 : v.1 ≠ 0 :=
            fun h ↦ hvS ((Fin.ext h : v = r0).symm ▸ Finset.mem_insert_self r0 _)
          rcases hs.y_mem_zero_one (Node.microhub v) with hy0 | hy1
          · rw [hy0, mul_zero]
          · exact False.elim (hvS (Finset.mem_insert_of_mem ((hV_mem_iff v).mpr ⟨hv0, hy1⟩)))
        have h_r0 : U.demand r0 * s.y (Node.microhub r0) = (M : ℝ) := by
          rw [hdem_eq r0, hy_r0, mul_one]; rfl
        have h_rest : (∑ v ∈ T.image Prod.snd, U.demand v * s.y (Node.microhub v)) =
            ((T.card : ℕ) : ℝ) * (M : ℝ) - (W : ℝ) := by
          trans ∑ v ∈ T.image Prod.snd, ((M : ℝ) - (R.weights.getD v.1 0 : ℝ))
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hvy := (hV_mem_iff v).mp hv
            rw [hdem_eq v, ite_eq_right_iff.mpr fun h ↦ absurd h hvy.1, hvy.2, mul_one]
          · rw [Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_image_of_injOn hT_snd_inj, nsmul_eq_mul]; simp only [W, Nat.cast_sum]
        rw [hsub, Finset.sum_insert hr0_not_mem_V, h_r0, h_rest]; push_cast; ring
      have hT_card : T.card = R.cardK := by
        by_contra hne
        have hmul := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show T.card + 1 < R.cardK + 1 by omega) :
            ((T.card + 1 : ℕ) : ℝ) + 1 ≤ ((R.cardK + 1 : ℕ) : ℝ)) (Nat.cast_nonneg M)
        have hM_R : (M : ℝ) = (R.weights.sum : ℝ) + 1 := by dsimp only [M]; push_cast; rfl
        rw [htgt_eq, hobj_eq] at hobj
        linarith [min_le_right (R.maxWeight : ℝ) R.weights.sum, (Nat.cast_nonneg W : (0 : ℝ) ≤ W)]
      have hW_le_max : W ≤ R.maxWeight := by
        rw [htgt_eq, hobj_eq, hT_card] at hobj
        exact Nat.cast_le.mp ((show (W : ℝ) ≤ min (R.maxWeight : ℝ) (R.weights.sum : ℝ) by
          linarith).trans (min_le_left _ _))
      have hT_root : ∀ p ∈ T, p.1.1 = 0 ∨ ∃ p' ∈ T, p'.2 = p.1 := fun p hp ↦ by
        by_cases hp0 : p.1.1 = 0
        · exact Or.inl hp0
        · have hm := (Finset.mem_filter.mp hp).2
          have hy1 : s.y (Node.microhub p.1) = 1 := by
            linarith [U.x_le_y_tail hs hm.1 rfl, hs.y_le_one (Node.microhub p.1), hm.2]
          exact Or.inr (Finset.mem_image.mp ((hV_mem_iff p.1).mpr ⟨hp0, hy1⟩))
      let TAdj : Fin N → Fin N → Prop := fun a b ↦ (a, b) ∈ T
      have hreach : ∀ v : Fin N, s.y (Node.microhub v) = 1 → Relation.ReflTransGen TAdj r0 v := by
        intro v hyv; let D := U.toDigraph s
        obtain ⟨rt, ⟨hrt_src, hrt_reach⟩, -⟩ :=
          (U.isOutForest_of_isFeasible hs).existsUnique_root_reflTransGen (Node.microhub v)
        have hrt_dep : rt = Node.depot (0 : Fin 1) := by
          cases hrt : rt with
          | inr h => exact congrArg Node.depot (Fin.eq_zero h)
          | inl w =>
            exfalso; rcases hs.y_mem_zero_one (Node.microhub w) with hyw0 | hyw1
            · cases Relation.ReflTransGen.cases_head (by simpa [hrt] using hrt_reach :
                  Relation.ReflTransGen D.Adj (Node.microhub w) (Node.microhub v)) with
              | inl heq => rw [heq] at hyw0; linarith
              | inr hstep =>
                rcases hstep with ⟨z, hadj, _⟩; rw [UFTInstance.toDigraph_adj] at hadj
                linarith [U.x_le_y_tail hs hadj.1 rfl]
            · rcases kctThenUFT_exists_in_arc hs hyw1 with ⟨e, he_mem, he2, hx1⟩
              exact hrt_src e.1 (by
                rw [hrt]; change D.Adj e.1 (Node.microhub w)
                rw [← he2, UFTInstance.toDigraph_adj]; exact ⟨he_mem, hx1⟩)
        obtain ⟨z, hdz, hzv⟩ := Relation.TransGen.head'_iff.mp
          ((Relation.reflTransGen_iff_eq_or_transGen.mp (hrt_dep ▸ hrt_reach)).resolve_left
            Sum.inl_ne_inr)
        have hz_eq : z = Node.microhub r0 := by
          rw [UFTInstance.toDigraph_adj] at hdz
          rcases (mem_kctThenUFT_arcs_iff R hN _).mp hdz.1 with heq | ⟨_, _, heq, _⟩
          · exact congrArg Prod.snd heq
          · exact False.elim (Sum.inr_ne_inl (congrArg Prod.fst heq))
        have hlift : ∀ y, Relation.ReflTransGen D.Adj (Node.microhub r0) y →
            ∃ w : Fin N, y = Node.microhub w ∧ Relation.ReflTransGen TAdj r0 w := fun y hy ↦ by
          induction hy with
          | refl => exact ⟨r0, rfl, .refl⟩
          | @tail a b _ hab ih =>
            rcases ih with ⟨w, rfl, htw⟩; rw [UFTInstance.toDigraph_adj] at hab
            rcases (mem_kctThenUFT_arcs_iff R hN _).mp hab.1 with heq | ⟨u, w', heq, _⟩
            · exact False.elim (Sum.inl_ne_inr (congrArg Prod.fst heq))
            · obtain rfl : w = u := Sum.inl.inj (congrArg Prod.fst heq)
              obtain rfl : b = Node.microhub w' := congrArg Prod.snd heq
              exact ⟨w', rfl, htw.tail (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.1, hab.2⟩)⟩
        rcases hlift (Node.microhub v) (hz_eq ▸ hzv) with ⟨w, hvw, htw⟩
        exact (Sum.inl.inj hvw) ▸ htw
      let depth : Fin N → ℕ := fun v ↦
        if h : ∃ n, ReachSteps TAdj n r0 v then Nat.find h else 0
      have hdepth_val : ∀ v (h : ∃ n, ReachSteps TAdj n r0 v), depth v = Nat.find h :=
        fun v h ↦ by dsimp only [depth]; simp only [h, ↓reduceDIte]
      refine ⟨hN, hwlen, T, depth, hT_card, hT_valid, ?_, ?_, hT_root, hT_indeg, hW_le_max⟩
      · rw [hdepth_val r0 ⟨0, rfl⟩]; exact Nat.eq_zero_of_le_zero (Nat.find_le rfl)
      · intro p hp; have hm := (Finset.mem_filter.mp hp).2
        have hp1_y : s.y (Node.microhub p.1) = 1 := by
          linarith [U.x_le_y_tail hs hm.1 rfl, hs.y_le_one (Node.microhub p.1), hm.2]
        have hex1 := exists_reachSteps_of_reflTransGen (hreach p.1 hp1_y)
        have hex2 :=
          exists_reachSteps_of_reflTransGen (hreach p.2 (U.y_eq_one_of_x_eq_one hs hm.1 hm.2))
        have hstep1 : ReachSteps TAdj (depth p.1) r0 p.1 := hdepth_val p.1 hex1 ▸ Nat.find_spec hex1
        have hstep2 : ReachSteps TAdj (depth p.2) r0 p.2 := hdepth_val p.2 hex2 ▸ Nat.find_spec hex2
        have hle2 : depth p.2 ≤ depth p.1 + 1 :=
          (hdepth_val p.2 hex2).symm ▸ Nat.find_le ⟨p.1, hstep1, hp⟩
        have hnz2 : depth p.2 ≠ 0 := fun h0 ↦
          (validKCTEdge_iff.mp (hT_valid p hp)).2.1 (congrArg Fin.val (h0 ▸ hstep2).symm)
        obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hnz2
        rw [hm_eq] at hstep2; rcases hstep2 with ⟨u, hu_reach, hup⟩
        have hup_eq : u = p.1 := congrArg Prod.fst (Finset.card_le_one.mp
          (hT_indeg p.2 (validKCTEdge_iff.mp (hT_valid p hp)).2.1) _
          (Finset.mem_filter.mpr ⟨hup, rfl⟩) _ (Finset.mem_filter.mpr ⟨hp, rfl⟩))
        have hle1 : depth p.1 ≤ m := hdepth_val p.1 hex1 ▸ Nat.find_le (hup_eq ▸ hu_reach)
        omega
    · rintro ⟨_, _, T, depth, hcard, hvalid, _, hdepth, hroot, hindeg, hwt⟩
      let V : Finset (Fin N) := T.image Prod.snd; let S : Finset (Fin N) := insert r0 V
      have hT_snd_inj : Set.InjOn Prod.snd (T : Set (Fin N × Fin N)) := fun p₁ hp₁ p₂ hp₂ heq ↦
        Finset.card_le_one.mp (hindeg p₁.2 (validKCTEdge_iff.mp (hvalid p₁ hp₁)).2.1)
          p₁ (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, heq.symm⟩)
      have hr0_not_V : r0 ∉ V := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨p, hp, hp2⟩
        exact (validKCTEdge_iff.mp (hvalid p hp)).2.1 (congrArg Fin.val hp2)
      have hV_card : V.card = R.cardK := by
        dsimp only [V]; rw [Finset.card_image_of_injOn hT_snd_inj, hcard]
      have hS_card : S.card = R.cardK + 1 := by
        dsimp only [S]; rw [Finset.card_insert_of_notMem hr0_not_V, hV_card]
      have he0_not_img : e0 ∉ T.image toArcPair := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨_, _, hp⟩; exact Sum.inl_ne_inr (congrArg Prod.fst hp)
      let xFn : Node (Fin N) (Fin 1) × Node (Fin N) (Fin 1) → ℝ := fun e ↦
        if e = e0 ∨ ∃ p ∈ T, toArcPair p = e then 1 else 0
      let D : Digraph (Node (Fin N) (Fin 1)) :=
        { Adj := fun u w ↦ (u, w) ∈ U.arcs ∧ xFn (u, w) = 1 }
      let s : UFTSolution (Fin N) (Fin 1) :=
        { y := fun i ↦ match i with | Sum.inl v => if v ∈ S then 1 else 0 | Sum.inr _ => 1
          x := xFn
          f := fun v e ↦ if v ∈ S ∧ xFn e = 1 ∧
              Relation.ReflTransGen D.Adj e.2 (Node.microhub v) then 1 else 0 }
      have hsx_eq (e) : s.x e = 1 ↔ e = e0 ∨ ∃ p ∈ T, toArcPair p = e := by
        dsimp only [s, xFn]; split_ifs with hc
        · exact ⟨fun _ ↦ hc, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hc⟩
      have hsx_mem_U : ∀ {e}, s.x e = 1 → e ∈ U.arcs := fun {e} hx ↦ by
        rcases (hsx_eq e).mp hx with rfl | ⟨p, hp, rfl⟩
        · exact he0_mem
        · exact (mem_kctThenUFT_arcs_iff R hN _).mpr (Or.inr ⟨p.1, p.2, rfl, hvalid p hp⟩)
      let nodeDepth : Node (Fin N) (Fin 1) → ℕ :=
        fun u ↦ match u with | Sum.inr _ => 0 | Sum.inl v => depth v + 1
      have hD_depth : ∀ {u w}, D.Adj u w → nodeDepth u < nodeDepth w := fun {u w} hadj ↦ by
        rcases (hsx_eq (u, w)).mp hadj.2 with heq | ⟨p, hp, heq⟩
        · obtain rfl : u = Node.depot 0 := congrArg Prod.fst heq
          obtain rfl : w = Node.microhub r0 := congrArg Prod.snd heq; simp only [nodeDepth]; omega
        · obtain rfl : u = Node.microhub p.1 := congrArg Prod.fst heq.symm
          obtain rfl : w = Node.microhub p.2 := congrArg Prod.snd heq.symm
          have := hdepth p hp; simp only [nodeDepth]; omega
      have hForest : D.IsOutForest := by
        refine ⟨fun u hcyc ↦ ?_, fun u₁ u₂ w h₁ h₂ ↦ ?_⟩
        · have hlt : ∀ {a b}, Relation.TransGen D.Adj a b → nodeDepth a < nodeDepth b := fun h ↦ by
            induction h with
            | single h => exact hD_depth h
            | tail _ hbc ih => exact ih.trans (hD_depth hbc)
          exact Nat.lt_irrefl _ (hlt hcyc)
        · rcases (hsx_eq (u₁, w)).mp h₁.2 with heq₁ | ⟨p₁, hp₁, heq₁⟩ <;>
            rcases (hsx_eq (u₂, w)).mp h₂.2 with heq₂ | ⟨p₂, hp₂, heq₂⟩
          · exact (congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm
          · exact False.elim ((validKCTEdge_iff.mp (hvalid p₂ hp₂)).2.1 (congrArg Fin.val
              (Sum.inl.inj ((congrArg Prod.snd heq₂).trans (congrArg Prod.snd heq₁)))))
          · exact False.elim ((validKCTEdge_iff.mp (hvalid p₁ hp₁)).2.1 (congrArg Fin.val
              (Sum.inl.inj ((congrArg Prod.snd heq₁).trans (congrArg Prod.snd heq₂)))))
          · have hsnd : p₁.2 = p₂.2 :=
              Sum.inl.inj ((congrArg Prod.snd heq₁).trans (congrArg Prod.snd heq₂).symm)
            have hpeq := Finset.card_le_one.mp
              (hindeg p₁.2 (validKCTEdge_iff.mp (hvalid p₁ hp₁)).2.1) p₁
              (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, hsnd.symm⟩)
            exact (congrArg Prod.fst heq₁).symm.trans
              ((congrArg Node.microhub (congrArg Prod.fst hpeq)).trans (congrArg Prod.fst heq₂))
      have hin_uniq : ∀ i ∈ S, ∃! e : Node (Fin N) (Fin 1) × Node (Fin N) (Fin 1),
          e ∈ U.arcs ∧ e.2 = Node.microhub i ∧ s.x e = 1 := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiV
        · refine ⟨e0, ⟨he0_mem, rfl, (hsx_eq e0).mpr (Or.inl rfl)⟩, fun e ⟨_, he2, hx1⟩ ↦ ?_⟩
          rcases (hsx_eq e).mp hx1 with rfl | ⟨p, hp, rfl⟩
          · rfl
          · exact False.elim ((validKCTEdge_iff.mp (hvalid p hp)).2.1
              (congrArg Fin.val (Sum.inl.inj he2)))
        · rcases Finset.mem_image.mp hiV with ⟨p, hp, rfl⟩
          have hxp : s.x (toArcPair p) = 1 := (hsx_eq _).mpr (Or.inr ⟨p, hp, rfl⟩)
          refine ⟨toArcPair p, ⟨hsx_mem_U hxp, rfl, hxp⟩, fun e ⟨he_mem, he2, hx1⟩ ↦
            Prod.ext (hForest.eq_of_adj_right
              (by rw [← he2]; exact ⟨he_mem, hx1⟩) ⟨hsx_mem_U hxp, hxp⟩) he2⟩
      have h_in_one : ∀ {v i : Fin N}, v ∈ S → i ∈ S →
          Relation.ReflTransGen D.Adj (Node.microhub i) (Node.microhub v) →
          (∑ e ∈ U.arcs with e.2 = Node.microhub i, s.f v e) = 1 := fun {v i} hv hi hiv ↦ by
        obtain ⟨e₁, ⟨he₁, he₁2, hx₁⟩, huniq⟩ := hin_uniq i hi
        have hfe₁ : s.f v e₁ = 1 := by
          dsimp only [s]; exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hv, hx₁, he₁2 ▸ hiv⟩ hc
        refine (Finset.sum_eq_single e₁ (fun e he hne ↦ ?_) (fun hmem ↦ ?_)).trans hfe₁
        · have hm := Finset.mem_filter.mp he; dsimp only [s]
          exact ite_eq_right_iff.mpr fun hc ↦ False.elim <| hne (huniq e ⟨hm.1, hm.2, hc.2.1⟩)
        · exact False.elim (hmem (Finset.mem_filter.mpr ⟨he₁, he₁2⟩))
      have hf_unique_out : ∀ {u : Node (Fin N) (Fin 1)} {v : Fin N}
          {e₁ e₂ : Node (Fin N) (Fin 1) × Node (Fin N) (Fin 1)},
          e₁.1 = u → e₂.1 = u → s.f v e₁ = 1 → s.f v e₂ = 1 → e₁ = e₂ := by
        intro u v e₁ e₂ he₁ he₂ hf₁ hf₂; dsimp only [s] at hf₁ hf₂
        split_ifs at hf₁ with h1 <;> [skip; norm_num at hf₁]
        split_ifs at hf₂ with h2 <;> [skip; norm_num at hf₂]
        have hd1 : D.Adj u e₁.2 := by rw [← he₁]; exact ⟨hsx_mem_U h1.2.1, h1.2.1⟩
        have hd2 : D.Adj u e₂.2 := by rw [← he₂]; exact ⟨hsx_mem_U h2.2.1, h2.2.1⟩
        refine Prod.ext (he₁.trans he₂.symm) ?_
        rcases hForest.comparable_of_reflTransGen_right h1.2.2 h2.2.2 with h12 | h21
        · exact (hForest.isAntichain_outNeighborSet u).eq_of_reflTransGen hd1 hd2 h12
        · exact ((hForest.isAntichain_outNeighborSet u).eq_of_reflTransGen hd2 hd1 h21).symm
      have hS_ancestor : ∀ {i v : Fin N}, v ∈ S →
          Relation.ReflTransGen D.Adj (Node.microhub i) (Node.microhub v) → i ∈ S := by
        intro i v hv hiv
        by_cases heq : (Node.microhub i : Node (Fin N) (Fin 1)) = Node.microhub v
        · exact (Sum.inl.inj heq) ▸ hv
        · obtain ⟨w, hiw, _⟩ := Relation.TransGen.head'_iff.mp
            ((Relation.reflTransGen_iff_eq_or_transGen.mp hiv).resolve_left (fun h ↦ heq h.symm))
          rcases (hsx_eq (Node.microhub i, w)).mp hiw.2 with he0eq | ⟨p, hp, heq'⟩
          · exact False.elim (Sum.inl_ne_inr (congrArg Prod.fst he0eq))
          · obtain rfl : i = p.1 := Sum.inl.inj (congrArg Prod.fst heq').symm
            rcases hroot p hp with hp0 | ⟨p', hp', hp'eq⟩
            · exact (Fin.ext hp0 : p.1 = r0) ▸ Finset.mem_insert_self r0 V
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p', hp', hp'eq⟩)
      refine ⟨s, ?_, ?_⟩
      · change U.IsFeasible s
        rw [UFTInstance.isFeasible_def, UFTInstance.flowConservationAtTarget_def,
          UFTInstance.flowConservationAtOther_def, UFTInstance.withinDistBudget_def,
          UFTInstance.depotOutDegree_def, UFTInstance.exactDepotCount_def,
          UFTInstance.microhubInDegree_def, UFTInstance.depotLoadCapacity_def,
          UFTInstance.flowBounds_def, UFTInstance.binaryNodeVars_def, UFTInstance.binaryArcVars_def]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v; suffices hg : (∑ e ∈ U.arcs with e.2 = Node.microhub v, s.f v e) -
              (∑ e ∈ U.arcs with e.1 = Node.microhub v, s.f v e) =
              s.y (Node.microhub v) by convert hg
          by_cases hv : v ∈ S
          · have hy1 : s.y (Node.microhub v) = 1 := by simp [s, hv]
            have h_in1 := h_in_one hv hv Relation.ReflTransGen.refl
            have h_out0 : (∑ e ∈ U.arcs with e.1 = Node.microhub v, s.f v e) = 0 :=
              Finset.sum_eq_zero fun e he ↦ by
                have hm := Finset.mem_filter.mp he; dsimp only [s]
                exact ite_eq_right_iff.mpr fun hc ↦ False.elim <| hForest.isAcyclic
                  (Node.microhub v) (Relation.TransGen.head' (hm.2 ▸ ⟨hm.1, hc.2.1⟩) hc.2.2)
            linarith
          · simp [s, hv]
        · intro i v hiv; suffices hg : (∑ e ∈ U.arcs with e.2 = Node.microhub i, s.f v e) -
              (∑ e ∈ U.arcs with e.1 = Node.microhub i, s.f v e) = 0 by convert hg
          by_cases hv : v ∈ S
          · by_cases hr : Relation.ReflTransGen D.Adj (Node.microhub i) (Node.microhub v)
            · have h_in1 := h_in_one hv (hS_ancestor hv hr) hr
              have hne : (Node.microhub i : Node (Fin N) (Fin 1)) ≠ Node.microhub v :=
                fun h ↦ hiv (Sum.inl.inj h)
              obtain ⟨w, hiw, hwv⟩ := Relation.TransGen.head'_iff.mp
                ((Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left hne.symm)
              let e₁ : Node (Fin N) (Fin 1) × Node (Fin N) (Fin 1) := (Node.microhub i, w)
              have hfe₁ : s.f v e₁ = 1 := by
                dsimp only [s]; exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hv, hiw.2, hwv⟩ hc
              have h_out1 : (∑ e ∈ U.arcs with e.1 = Node.microhub i, s.f v e) = 1 := by
                refine (Finset.sum_eq_single e₁ (fun e he hne_e ↦ ?_) (fun hmem ↦ ?_)).trans hfe₁
                · dsimp only [s]; exact ite_eq_right_iff.mpr fun hc ↦ False.elim <| hne_e
                    (hf_unique_out (Finset.mem_filter.mp he).2 rfl
                      (by dsimp only [s]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h) hfe₁)
                · exact False.elim (hmem (Finset.mem_filter.mpr ⟨hiw.1, rfl⟩))
              linarith
            · have h_in0 : (∑ e ∈ U.arcs with e.2 = Node.microhub i, s.f v e) = 0 :=
                Finset.sum_eq_zero fun e he ↦ by
                  dsimp only [s]; exact ite_eq_right_iff.mpr fun hc ↦
                    False.elim (hr ((Finset.mem_filter.mp he).2 ▸ hc.2.2))
              have h_out0 : (∑ e ∈ U.arcs with e.1 = Node.microhub i, s.f v e) = 0 :=
                Finset.sum_eq_zero fun e he ↦ by
                  have hm := Finset.mem_filter.mp he; dsimp only [s]
                  exact ite_eq_right_iff.mpr fun hc ↦
                    False.elim (hr (Relation.ReflTransGen.head (hm.2 ▸ ⟨hm.1, hc.2.1⟩) hc.2.2))
              linarith
          · simp [s, hv]
        · have harcs_eq : U.arcs.filter (fun e ↦ s.x e = 1) = insert e0 (T.image toArcPair) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, hsx_eq]
            refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
            rcases h with rfl | ⟨p, hp, rfl⟩
            · exact ⟨he0_mem, Or.inl rfl⟩
            · exact ⟨hsx_mem_U ((hsx_eq _).mpr (Or.inr ⟨p, hp, rfl⟩)), Or.inr ⟨p, hp, rfl⟩⟩
          have hsum := kctThenUFT_sum_dist_eq (R := R) (s := s) (fun e _ ↦ by
            dsimp only [s, xFn]; split_ifs <;> simp) he0_not_img harcs_eq
          rw [Finset.card_image_of_injective _ htoArc_inj, hcard] at hsum
          rw [toUFTInstance_distBudget]; exact hsum.le.trans_eq (by push_cast; ring)
        · intro h; fin_cases h
          suffices hg : (∑ e ∈ U.arcs with e.1 = Node.depot (0 : Fin 1), s.x e) =
              s.y (Node.depot (0 : Fin 1)) by convert hg
          rw [hdep_filter, Finset.sum_singleton]; simp [s, xFn, e0, r0]
        · rw [toUFTInstance_numDepots, Fin.sum_univ_one]; dsimp only [s, kctThenUFT]; norm_num
        · intro j; suffices hg : (∑ e ∈ U.arcs with e.2 = Node.microhub j, s.x e) =
              s.y (Node.microhub j) by convert hg
          by_cases hj : j ∈ S
          · obtain ⟨e₁, ⟨he₁, he₁2, hx₁⟩, huniq⟩ := hin_uniq j hj
            have hsum_in : (∑ e ∈ U.arcs with e.2 = Node.microhub j, s.x e) = 1 :=
              (Finset.sum_eq_single e₁ (fun e he hne ↦ by
                have hm := Finset.mem_filter.mp he; dsimp only [s, xFn]
                exact ite_eq_right_iff.mpr fun hc ↦
                  False.elim (hne (huniq e ⟨hm.1, hm.2, (hsx_eq e).mpr hc⟩)))
                (fun hmem ↦ False.elim (hmem (Finset.mem_filter.mpr ⟨he₁, he₁2⟩)))).trans hx₁
            dsimp only [s]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]; exact hsum_in
          · have hsum_in : (∑ e ∈ U.arcs with e.2 = Node.microhub j, s.x e) = 0 :=
              Finset.sum_eq_zero fun e he ↦ by
                have hm := Finset.mem_filter.mp he; dsimp only [s, xFn]
                refine ite_eq_right_iff.mpr fun hc ↦ False.elim ?_
                rcases hc with rfl | ⟨p, hp, rfl⟩
                · exact hj (Sum.inl.inj hm.2 ▸ Finset.mem_insert_self r0 V)
                · exact hj ((Sum.inl.inj hm.2).symm ▸
                    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
            dsimp only [s]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]; exact hsum_in
        · intro h; fin_cases h
          suffices hg : (∑ v : Fin N, ∑ e ∈ U.arcs with e.1 = Node.depot (0 : Fin 1),
              U.demand v * s.f v e) ≤ U.maxLoad by convert hg
          have hbound : ∑ v : Fin N, ∑ e ∈ U.arcs with e.1 = Node.depot 0, U.demand v * s.f v e ≤
              ∑ v ∈ S, (M : ℝ) := by
            rw [Finset.sum_congr rfl fun v _ ↦ by rw [hdep_filter, Finset.sum_singleton],
              ← Finset.sum_subset (Finset.subset_univ S) fun v _ hvS ↦ by simp [s, hvS]]
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hd0 : 0 ≤ U.demand v := by rw [toUFTInstance_demand]; exact Nat.cast_nonneg _
            have hdM : U.demand v ≤ (M : ℝ) := by
              rw [hdem_eq v]; split_ifs
              · exact le_rfl
              · linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (R.weights.getD v.1 0 : ℝ))]
            have hf0 : 0 ≤ s.f v e0 := by dsimp only [s]; split_ifs <;> norm_num
            have hf1 : s.f v e0 ≤ 1 := by dsimp only [s]; split_ifs <;> norm_num
            nlinarith
          have hS_val : (∑ _ ∈ S, (M : ℝ)) = ((R.cardK + 1 : ℕ) : ℝ) * (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hS_card]
          rw [toUFTInstance_maxLoad]
          refine hbound.trans (hS_val.symm ▸ ?_)
          change _ ≤ (((R.cardK + 1) * M + 1 : ℕ) : ℝ); push_cast; linarith
        · intro e _ v; dsimp only [s, xFn]; split_ifs <;> norm_num at *
        · intro i; cases i with
          | inl _ => dsimp only [s]; split_ifs <;> simp
          | inr _ => exact Or.inr rfl
        · intro e _; dsimp only [s, xFn]; split_ifs <;> simp
      · change ((kctThenUFT R).targetDemand : ℝ) ≤ U.objective s
        have hsub : (∑ v : Fin N, U.demand v * s.y (Node.microhub v)) =
            U.demand r0 + ∑ v ∈ V, U.demand v := by
          rw [← Finset.sum_subset (Finset.subset_univ S) fun v _ hvS ↦ by simp [s, hvS],
            show (∑ v ∈ S, U.demand v * s.y (Node.microhub v)) = ∑ v ∈ S, U.demand v from
              Finset.sum_congr rfl fun v hvS ↦ by simp [s, hvS], Finset.sum_insert hr0_not_V]
        have h_V : (∑ v ∈ V, U.demand v) =
            ((R.cardK : ℕ) : ℝ) * (M : ℝ) - ((∑ v ∈ V, R.weights.getD v.1 0 : ℕ) : ℝ) := by
          rw [Finset.sum_congr rfl fun v hvV ↦ by
              have hv0 : v.1 ≠ 0 := fun h ↦ hr0_not_V ((Fin.ext h : v = r0) ▸ hvV)
              rw [hdem_eq v, ite_eq_right_iff.mpr fun h ↦ absurd h hv0],
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hV_card, Nat.cast_sum]
        have hle_real : ((∑ v ∈ V, R.weights.getD v.1 0 : ℕ) : ℝ) ≤
            min (R.maxWeight : ℝ) (R.weights.sum : ℝ) :=
          le_min (Nat.cast_le.mpr hwt) (Nat.cast_le.mpr (sum_weights_subset_le R hwlen V))
        have hKM : ((R.cardK + 1 : ℕ) : ℝ) * (M : ℝ) =
            (M : ℝ) + ((R.cardK : ℕ) : ℝ) * (M : ℝ) := by push_cast; ring
        rw [htgt_eq, UFTInstance.objective_def, hsub, hdem_eq r0, h_V, hKM]
        change _ ≤ (if r0.1 = 0 then (M : ℝ) else _) + _; simp only [r0, ↓reduceIte]; linarith
  · have hred : rootedKCTToUFT R = noWitnessUFTDecision := by
      unfold rootedKCTToUFT; exact ite_eq_right_iff.mpr fun h ↦ absurd h hwell
    rw [hred]
    exact ⟨fun h ↦ absurd h noWitnessUFTDecision_not_mem, fun h ↦ by
      rw [mem_rootedKCTLanguage_iff] at h; exact absurd ⟨h.1, h.2.1⟩ hwell⟩

/-! ### Section 3: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Hardness -/

private lemma list_map_range_add {α : Type*} (a b : ℕ) (f : ℕ → α) :
    (List.range (a + b)).map f =
      (List.range a).map f ++ (List.range b).map (fun k ↦ f (a + k)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

private lemma list_getElem_eq_getD {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l[i]'hi = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma flatMap_triple_getElem (arcs : List ((ℕ × ℕ) × ℕ)) {k : ℕ}
    (hk : k < 3 * arcs.length) :
    ((arcs.flatMap (fun a ↦ [a.1.1, a.1.2, a.2]))[k]'(by
      rw [length_flatMap_triple]; exact hk)) =
      let a := arcs[k / 3]'(Nat.div_lt_of_lt_mul hk)
      if k % 3 = 0 then a.1.1 else if k % 3 = 1 then a.1.2 else a.2 := by
  have hj : k / 3 < arcs.length := Nat.div_lt_of_lt_mul hk
  rw [list_getElem_eq_getD _ 0 (by rw [length_flatMap_triple]; exact hk)]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · conv_lhs => rw [show k = 3 * (k / 3) by omega, (flatMap_triple_getD arcs (k / 3)).1]
    simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · conv_lhs => rw [show k = 3 * (k / 3) + 1 by omega, (flatMap_triple_getD arcs (k / 3)).2.1]
    simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · conv_lhs => rw [show k = 3 * (k / 3) + 2 by omega, (flatMap_triple_getD arcs (k / 3)).2.2]
    simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Reinterpreting an encoded `UFTDecisionInstance` as `uftDecisionFlatList` under
`encodeBinaryNatList` is computable in polynomial time. -/
theorem computableInPolyTime_uftDecisionFlatList :
    ComputableInPolyTime encodeUFTDecision encodeBinaryNatList uftDecisionFlatList := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBinaryNatList) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time
       outputsFun := fun I ↦ by
         simpa only [encodeUFTDecision_def, id_eq] using M.outputsFun (uftDecisionFlatList I) }⟩

/-- The reduction `rootedKCTToUFT` is computable in polynomial time under
`(encodeRootedKCT, encodeUFTDecision)`. -/
theorem computableInPolyTime_rootedKCTToUFT :
    ComputableInPolyTime encodeRootedKCT encodeUFTDecision rootedKCTToUFT := by
  let encP := encodeProdList encodeRootedKCT unaryUnit
  let pfstP : CPoly encP encodeRootedKCT Prod.fst := computableInPolyTime_fst _ _
  let psndP : CPoly encP unaryUnit Prod.snd := computableInPolyTime_snd _ _
  let pcRU (n : ℕ) : CPoly encodeRootedKCT unaryUnit (fun _ ↦ n) := computableInPolyTime_const _ _ n
  let pcPU (n : ℕ) : CPoly encP unaryUnit (fun _ ↦ n) := computableInPolyTime_const _ _ n
  let pcPB (n : ℕ) : CPoly encP encodeBinaryNat (fun _ ↦ n) := computableInPolyTime_const _ _ n
  have hLenFlat : CPoly encodeRootedKCT unaryUnit (fun R ↦ (rootedKCTFlatList R).length) :=
    computableInPolyTime_rootedKCTFlatList.comp computableInPolyTime_length_binaryNatList
  have hNwU : CPoly encodeRootedKCT unaryUnit (fun R ↦ R.weights.length) :=
    binaryToUnaryOfLe computableInPolyTime_numWeights_rootedKCT hLenFlat
      fun R ↦ by rw [length_rootedKCTFlatList]; omega
  have hNeU : CPoly encodeRootedKCT unaryUnit (fun R ↦ R.edges.length) :=
    binaryToUnaryOfLe computableInPolyTime_numEdges_rootedKCT hLenFlat
      fun R ↦ by rw [length_rootedKCTFlatList]; omega
  have hBound : CPoly encodeRootedKCT unaryUnit
      (fun R ↦ 11 + R.weights.length + 3 * R.edges.length) :=
    padd (padd (pcRU 11) hNwU) (pmul (pcRU 3) hNeU)
  let elem : RootedKCTInstance × ℕ → ℕ := fun q ↦
    let nw := q.1.weights.length; let M := q.1.weights.sum + 1; let i := q.2
    if i < 8 then
      if i = 0 then q.1.numNodes else if i = 1 then 1 else if i = 2 then 1
      else if i = 3 then (q.1.cardK + 1) * M + 1 else if i = 4 then q.1.cardK + 1
      else if i = 5 then (q.1.cardK + 1) * M - min q.1.maxWeight q.1.weights.sum
      else if i = 6 then nw else 1 + q.1.edges.length
    else if i < 8 + nw then if i = 8 then M else M - q.1.weights.getD (i - 8) 0
    else if i < 11 + nw then if i = 8 + nw then q.1.numNodes else if i = 9 + nw then 0 else 1
    else
      let k := i - (11 + nw); let u := (q.1.edges.map Prod.fst).getD (k / 3) 0
      let v := (q.1.edges.map Prod.snd).getD (k / 3) 0
      if k % 3 = 2 then 1
      else if u < q.1.numNodes ∧ v < q.1.numNodes ∧ u ≠ v ∧ v ≠ 0 then
        (if k % 3 = 0 then u else v) else 0
  have hNwP : CPoly encP unaryUnit (fun q : RootedKCTInstance × ℕ ↦ q.1.weights.length) :=
    pfstP.comp hNwU
  have hNB := pfstP.comp computableInPolyTime_numNodes_rootedKCT
  have hKB := pfstP.comp computableInPolyTime_cardK_rootedKCT
  have hMaxB := pfstP.comp computableInPolyTime_maxWeight_rootedKCT
  have hSumB := pfstP.comp computableInPolyTime_sum_weights_rootedKCT
  have hMB := pbadd hSumB (pcPB 1)
  have hKM := pbmul (pbadd hKB (pcPB 1)) hMB
  have hWgt := ((pfstP.comp computableInPolyTime_weights_rootedKCT).prodMk
    (psub psndP (pcPU 8))).comp computableInPolyTime_getD_binaryNatList
  have hK := psub psndP (padd (pcPU 11) hNwP); have hJ := pdiv hK (pcPU 3)
  have hUB := (pfstP.prodMk hJ).comp computableInPolyTime_edgeFst_rootedKCT
  have hVB := (pfstP.prodMk hJ).comp computableInPolyTime_edgeSnd_rootedKCT
  have hOk := ((pblt hUB hNB).and (pblt hVB hNB)).and
    ((pbeq hUB hVB).not.and (pbeq hVB (pcPB 0)).not)
  have hEdge := ComputableInPolyTime.ite (peq (pmod hK (pcPU 3)) (pcPU 2)) (pcPB 1)
    (ComputableInPolyTime.ite hOk
      (ComputableInPolyTime.ite (peq (pmod hK (pcPU 3)) (pcPU 0)) hUB hVB) (pcPB 0))
  have hElem : CPoly encP encodeBinaryNat elem := by
    refine (ComputableInPolyTime.ite (plt psndP (pcPU 8))
      (ComputableInPolyTime.ite (peq psndP (pcPU 0)) hNB
      (ComputableInPolyTime.ite (peq psndP (pcPU 1)) (pcPB 1)
      (ComputableInPolyTime.ite (peq psndP (pcPU 2)) (pcPB 1)
      (ComputableInPolyTime.ite (peq psndP (pcPU 3)) (pbadd hKM (pcPB 1))
      (ComputableInPolyTime.ite (peq psndP (pcPU 4)) (pbadd hKB (pcPB 1))
      (ComputableInPolyTime.ite (peq psndP (pcPU 5)) (pbsub hKM (pbmin hMaxB hSumB))
      (ComputableInPolyTime.ite (peq psndP (pcPU 6))
        (pfstP.comp computableInPolyTime_numWeights_rootedKCT)
        (pbadd (pcPB 1) (pfstP.comp computableInPolyTime_numEdges_rootedKCT)))))))))
      (ComputableInPolyTime.ite (plt psndP (padd (pcPU 8) hNwP))
        (ComputableInPolyTime.ite (peq psndP (pcPU 8)) hMB (pbsub hMB hWgt))
      (ComputableInPolyTime.ite (plt psndP (padd (pcPU 11) hNwP))
        (ComputableInPolyTime.ite (peq psndP (padd (pcPU 8) hNwP)) hNB
          (ComputableInPolyTime.ite (peq psndP (padd (pcPU 9) hNwP)) (pcPB 0) (pcPB 1)))
        hEdge))).of_eq fun q ↦ ?_
    dsimp only [elem, hK, hJ, hKM, hMB]
    simp only [Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, and_assoc]
  have hThenBuild := hBound.build_binaryNatList hElem
  have hThenEq : ∀ R : RootedKCTInstance, 1 ≤ R.numNodes ∧ R.weights.length = R.numNodes →
      (List.range (11 + R.weights.length + 3 * R.edges.length)).map (fun i ↦ elem (R, i)) =
        uftDecisionFlatList (kctThenUFT R) := by
    rintro R ⟨hN, hwlen⟩
    have hdemLen : (kctThenUFT R).demands.length = R.weights.length := by
      cases hw : R.weights with
      | nil => simp [hw] at hwlen; omega
      | cons w₀ ws => dsimp only [kctThenUFT]; rw [hw, List.tail_cons]; simp
    have harcLen : (kctThenUFT R).arcs.length = 1 + R.edges.length := by
      dsimp only [kctThenUFT]; simp [Nat.add_comm]
    rw [uftDecisionFlatList_def, hdemLen, harcLen,
      show 11 + R.weights.length + 3 * R.edges.length =
        8 + (R.weights.length + (3 + 3 * R.edges.length)) by omega,
      list_map_range_add, list_map_range_add, list_map_range_add]
    simp only [List.flatMap_cons, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_))
    · rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]; rfl
    · cases hw : R.weights with
      | nil => simp [hw] at hwlen; omega
      | cons w₀ ws =>
        have hnw : R.weights.length = ws.length + 1 := by simp [hw]
        rw [List.tail_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ (· :: ·) ?_ (List.ext_getElem (by simp) fun j hj _ ↦ ?_)
        · dsimp only [elem]; simp only [hnw, show ¬(8 + 0 < 8) by omega,
            show 8 + 0 < 8 + (ws.length + 1) by omega, show 8 + 0 = 8 by omega, ↓reduceIte]; rw [hw]
        · simp only [List.length_map, List.length_range] at hj
          rw [List.getElem_map, List.getElem_range, List.getElem_map]
          dsimp only [elem]; simp only [Function.comp_apply, hnw,
            show ¬(8 + (j + 1) < 8) by omega, show 8 + (j + 1) < 8 + (ws.length + 1) by omega,
            show 8 + (j + 1) ≠ 8 by omega, ↓reduceIte, show 8 + (j + 1) - 8 = j + 1 by omega]
          rw [hw, List.getD_cons_succ, list_getElem_eq_getD _ 0 hj]
    · rw [show List.range 3 = [0, 1, 2] by decide]; simp only [List.map_cons, List.map_nil]
      refine congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ (congrArg₂ (· :: ·) ?_ rfl))
      · rw [Nat.add_zero]; dsimp only [elem]
        simp only [show ¬(8 + R.weights.length < 8) by omega,
          show ¬(8 + R.weights.length < 8 + R.weights.length) by omega,
          show 8 + R.weights.length < 11 + R.weights.length by omega, ↓reduceIte]
      · rw [show 8 + (R.weights.length + 1) = 9 + R.weights.length by omega]; dsimp only [elem]
        simp only [show ¬(9 + R.weights.length < 8) by omega,
          show ¬(9 + R.weights.length < 8 + R.weights.length) by omega,
          show 9 + R.weights.length < 11 + R.weights.length by omega,
          show 9 + R.weights.length ≠ 8 + R.weights.length by omega, ↓reduceIte]
      · rw [show 8 + (R.weights.length + 2) = 10 + R.weights.length by omega]; dsimp only [elem]
        simp only [show ¬(10 + R.weights.length < 8) by omega,
          show ¬(10 + R.weights.length < 8 + R.weights.length) by omega,
          show 10 + R.weights.length < 11 + R.weights.length by omega,
          show 10 + R.weights.length ≠ 8 + R.weights.length by omega,
          show 10 + R.weights.length ≠ 9 + R.weights.length by omega, ↓reduceIte]
    · refine List.ext_getElem (by rw [length_flatMap_triple]; simp) fun k hk _ ↦ ?_
      simp only [List.length_map, List.length_range] at hk
      rw [List.getElem_map, List.getElem_range, flatMap_triple_getElem _ (by simpa using hk),
        List.getElem_map]
      have hj : k / 3 < R.edges.length := Nat.div_lt_of_lt_mul hk
      have hu : (R.edges.map Prod.fst).getD (k / 3) 0 = (R.edges[k / 3]).1 := by
        rw [← list_getElem_eq_getD _ 0 (by simpa using hj)]; simp
      have hv : (R.edges.map Prod.snd).getD (k / 3) 0 = (R.edges[k / 3]).2 := by
        rw [← list_getElem_eq_getD _ 0 (by simpa using hj)]; simp
      dsimp only [elem]
      simp only [show ¬(8 + (R.weights.length + (3 + k)) < 8) by omega,
        show ¬(8 + (R.weights.length + (3 + k)) < 8 + R.weights.length) by omega,
        show ¬(8 + (R.weights.length + (3 + k)) < 11 + R.weights.length) by omega,
        show 8 + (R.weights.length + (3 + k)) - (11 + R.weights.length) = k by omega,
        ↓reduceIte, hu, hv]
      by_cases hok : (R.edges[k / 3]).1 < R.numNodes ∧ (R.edges[k / 3]).2 < R.numNodes ∧
          (R.edges[k / 3]).1 ≠ (R.edges[k / 3]).2 ∧ (R.edges[k / 3]).2 ≠ 0 <;>
        rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> simp [hok, h]
  have hCond : CPoly encodeRootedKCT encodeBool
      (fun R ↦ decide (1 ≤ R.numNodes) && decide (R.weights.length = R.numNodes)) :=
    (pble (computableInPolyTime_const _ _ 1) computableInPolyTime_numNodes_rootedKCT).and
      (pbeq computableInPolyTime_numWeights_rootedKCT computableInPolyTime_numNodes_rootedKCT)
  have hFlat : CPoly encodeRootedKCT encodeBinaryNatList
      (fun R ↦ uftDecisionFlatList (rootedKCTToUFT R)) := by
    refine (ComputableInPolyTime.ite hCond hThenBuild
      (computableInPolyTime_const _ _ (uftDecisionFlatList noWitnessUFTDecision))).of_eq fun R ↦ ?_
    rw [rootedKCTToUFT_def]; dsimp only
    by_cases hw : 1 ≤ R.numNodes ∧ R.weights.length = R.numNodes
    · have ht : (decide (1 ≤ R.numNodes) && decide (R.weights.length = R.numNodes)) = true := by
        simp [hw]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      exact hThenEq R hw
    · have hf : (decide (1 ≤ R.numNodes) && decide (R.weights.length = R.numNodes)) = false :=
        Bool.eq_false_iff.mpr (by simpa using hw)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hf.symm.trans h) Bool.false_ne_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      rw [noWitnessUFTDecision_def]
  rcases computableInPolyTime_iff.mp hFlat with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time
       outputsFun := fun R ↦ by simpa only [encodeUFTDecision_def] using M.outputsFun R }⟩

/-- Canonical embedding of `UFTDecisionInstance` into `RootedKCTInstance` via `weights`. -/
def embedToKCT (I : UFTDecisionInstance) : RootedKCTInstance :=
  { numNodes := 0, edges := [], weights := uftDecisionFlatList I, cardK := 0, maxWeight := 0 }

/-- Definitional unfolding of `embedToKCT`. -/
lemma embedToKCT_def (I : UFTDecisionInstance) :
    embedToKCT I =
      { numNodes := 0, edges := [], weights := uftDecisionFlatList I,
        cardK := 0, maxWeight := 0 } :=
  by unfold embedToKCT; rfl

/-- Canonical retraction from `RootedKCTInstance` back to `UFTDecisionInstance`. -/
def retractFromKCT (R : RootedKCTInstance) : UFTDecisionInstance :=
  let L := R.weights; let m := L.getD 6 0; let k := L.getD 7 0
  if 8 + m + 3 * k ≤ L.length then
    { numMicrohubs := L.getD 0 0, numDepotsPool := L.getD 1 0, numDepots := L.getD 2 0,
      maxLoad := L.getD 3 0, distBudget := L.getD 4 0, targetDemand := L.getD 5 0,
      demands := (List.range m).map (fun j ↦ L.getD (8 + j) 0),
      arcs := (List.range k).map fun j ↦
        ((L.getD (8 + m + 3 * j) 0, L.getD (8 + m + 3 * j + 1) 0), L.getD (8 + m + 3 * j + 2) 0) }
  else noWitnessUFTDecision

/-- `retractFromKCT` is a left inverse to `embedToKCT`. -/
lemma retractFromKCT_embedToKCT (I : UFTDecisionInstance) :
    retractFromKCT (embedToKCT I) = I := by
  unfold retractFromKCT embedToKCT; dsimp only
  rw [uftDecisionFlatList_getD_six, uftDecisionFlatList_getD_seven, length_uftDecisionFlatList,
    ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
  refine UFTDecisionInstance.ext (uftDecisionFlatList_getD_zero I) (uftDecisionFlatList_getD_one I)
    (uftDecisionFlatList_getD_two I) (List.ext_getElem (by simp) fun j hj _ ↦ ?_)
    (List.ext_getElem (by simp) fun j hj _ ↦ ?_) (uftDecisionFlatList_getD_three I)
    (uftDecisionFlatList_getD_four I) (uftDecisionFlatList_getD_five I)
  · simp only [List.length_map, List.length_range] at hj
    rw [List.getElem_map, List.getElem_range, uftDecisionFlatList_getD_arcFst,
      uftDecisionFlatList_getD_arcSnd, uftDecisionFlatList_getD_arcDist]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
  · simp only [List.length_map, List.length_range] at hj
    rw [List.getElem_map, List.getElem_range, uftDecisionFlatList_getD_demand I hj,
      ← list_getElem_eq_getD _ 0 hj]

/-- `embedToKCT` is computable in polynomial time. -/
theorem computableInPolyTime_embedToKCT :
    ComputableInPolyTime encodeUFTDecision encodeRootedKCT embedToKCT := by
  let encP := encodeProdList encodeUFTDecision unaryUnit
  let pfstP : CPoly encP encodeUFTDecision Prod.fst := computableInPolyTime_fst _ _
  let psndP : CPoly encP unaryUnit Prod.snd := computableInPolyTime_snd _ _
  let pcPU (n : ℕ) : CPoly encP unaryUnit (fun _ ↦ n) := computableInPolyTime_const _ _ n
  let pcPB (n : ℕ) : CPoly encP encodeBinaryNat (fun _ ↦ n) := computableInPolyTime_const _ _ n
  have hLen :=
    computableInPolyTime_uftDecisionFlatList.comp computableInPolyTime_length_binaryNatList
  let elem : UFTDecisionInstance × ℕ → ℕ := fun q ↦
    if q.2 < 3 then 0 else if q.2 = 3 then (uftDecisionFlatList q.1).length
    else if q.2 = 4 then 0 else (uftDecisionFlatList q.1).getD (q.2 - 5) 0
  have hElem : CPoly encP encodeBinaryNat elem := by
    have hGet := ((pfstP.comp computableInPolyTime_uftDecisionFlatList).prodMk
      (psub psndP (pcPU 5))).comp computableInPolyTime_getD_binaryNatList
    refine (ComputableInPolyTime.ite (plt psndP (pcPU 3)) (pcPB 0)
      (ComputableInPolyTime.ite (peq psndP (pcPU 3)) ((pfstP.comp hLen).comp unaryToBinaryPoly)
      (ComputableInPolyTime.ite (peq psndP (pcPU 4)) (pcPB 0) hGet))).of_eq fun q ↦ ?_
    dsimp only [elem]; simp only [Function.comp_apply, id_eq, decide_eq_true_eq]
  have hFlat : CPoly encodeUFTDecision encodeBinaryNatList
      (fun I ↦ rootedKCTFlatList (embedToKCT I)) := by
    refine ((padd (computableInPolyTime_const _ _ 5) hLen).build_binaryNatList hElem).of_eq
      fun I ↦ ?_
    dsimp only [Function.comp_apply]
    rw [embedToKCT_def, rootedKCTFlatList_def, list_map_range_add,
      show (List.range 5).map (fun i ↦ elem (I, i)) =
        [0, 0, 0, (uftDecisionFlatList I).length, 0] from by
          rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]; rfl]
    have htail : (List.range (uftDecisionFlatList I).length).map (fun j ↦ elem (I, 5 + j)) =
        uftDecisionFlatList I := List.ext_getElem (by simp) fun j hj _ ↦ by
      simp only [List.length_map, List.length_range] at hj
      rw [List.getElem_map, List.getElem_range]; dsimp only [elem]
      simp [show ¬(5 + j < 3) by omega, show 5 + j ≠ 3 by omega, show 5 + j ≠ 4 by omega,
        list_getElem_eq_getD _ 0 hj]
    rw [htail]; simp
  rcases computableInPolyTime_iff.mp hFlat with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ (encodeRootedKCT_def (embedToKCT I)).symm ▸
         M.outputsFun I }⟩

/-- `retractFromKCT` is computable in polynomial time. -/
theorem computableInPolyTime_retractFromKCT :
    ComputableInPolyTime encodeRootedKCT encodeUFTDecision retractFromKCT := by
  have hL := computableInPolyTime_weights_rootedKCT
  have hLen := hL.comp computableInPolyTime_length_binaryNatList
  let pcRU (n : ℕ) : CPoly encodeRootedKCT unaryUnit (fun _ ↦ n) := computableInPolyTime_const _ _ n
  let pcRB (n : ℕ) : CPoly encodeRootedKCT encodeBinaryNat (fun _ ↦ n) :=
    computableInPolyTime_const _ _ n
  have hmB := (hL.prodMk (pcRU 6)).comp computableInPolyTime_getD_binaryNatList
  have hkB := (hL.prodMk (pcRU 7)).comp computableInPolyTime_getD_binaryNatList
  have hTotB := pbadd (pbadd (pcRB 8) hmB) (pbmul (pcRB 3) hkB)
  have hCond := pble hTotB (hLen.comp unaryToBinaryPoly)
  have hBoundU := binaryToUnaryOfLe (ComputableInPolyTime.ite hCond hTotB (pcRB 0)) hLen fun R ↦ by
    dsimp only [Function.comp_apply, id_eq]; simp only [decide_eq_true_eq]; split_ifs <;> omega
  have hElem := (((computableInPolyTime_fst encodeRootedKCT unaryUnit).comp hL).prodMk
    (computableInPolyTime_snd encodeRootedKCT unaryUnit)).comp
      computableInPolyTime_getD_binaryNatList
  have hFlat : CPoly encodeRootedKCT encodeBinaryNatList
      (fun R ↦ uftDecisionFlatList (retractFromKCT R)) := by
    refine (ComputableInPolyTime.ite hCond (hBoundU.build_binaryNatList hElem)
      (computableInPolyTime_const _ _ (uftDecisionFlatList noWitnessUFTDecision))).of_eq fun R ↦ ?_
    dsimp only [retractFromKCT]; simp only [Function.comp_apply, id_eq, decide_eq_true_eq]
    by_cases hc : 8 + R.weights.getD 6 0 + 3 * R.weights.getD 7 0 ≤ R.weights.length
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h), uftDecisionFlatList_def]
      simp only [List.length_map, List.length_range]
      rw [show 8 + R.weights.getD 6 0 + 3 * R.weights.getD 7 0 =
          8 + (R.weights.getD 6 0 + 3 * R.weights.getD 7 0) by omega,
        list_map_range_add, list_map_range_add,
        show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, List.append_assoc]
      refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) rfl ?_)
      refine List.ext_getElem (by rw [length_flatMap_triple]; simp) fun t ht _ ↦ ?_
      simp only [List.length_map, List.length_range] at ht
      rw [List.getElem_map, List.getElem_range, flatMap_triple_getElem _ (by simpa using ht),
        List.getElem_map, List.getElem_range]
      rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h
      · simp only [h, ↓reduceIte, show 8 + (R.weights.getD 6 0 + t) =
          8 + R.weights.getD 6 0 + 3 * (t / 3) by omega]
      · simp only [h, show ¬(1 = 0) by omega, ↓reduceIte, show 8 + (R.weights.getD 6 0 + t) =
          8 + R.weights.getD 6 0 + 3 * (t / 3) + 1 by omega]
      · simp only [h, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte,
          show 8 + (R.weights.getD 6 0 + t) = 8 + R.weights.getD 6 0 + 3 * (t / 3) + 2 by omega]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  rcases computableInPolyTime_iff.mp hFlat with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time
       outputsFun := fun R ↦ by simpa only [encodeUFTDecision_def] using M.outputsFun R }⟩

/-- `rootedKCTLanguage` is polynomial-time many-one reducible to `uftDecisionLanguage`. -/
theorem polyTimeManyOneReducible_rootedKCT_uftDecision :
    PolyTimeManyOneReducible encodeRootedKCT encodeUFTDecision
      rootedKCTLanguage uftDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨rootedKCTToUFT, computableInPolyTime_rootedKCTToUFT, fun R ↦ (rootedKCTToUFT_mem_iff R).symm⟩

/-- Any $\mathrm{NP}$-hardness proof for `rootedKCTLanguage` transfers to `uftDecisionLanguage`. -/
theorem isNPHard_uftDecision_of_isNPHard_rootedKCT
    (hHard : IsNPHard encodeRootedKCT rootedKCTLanguage) :
    IsNPHard encodeUFTDecision uftDecisionLanguage :=
  hHard.of_retract_manyOneReducible polyTimeManyOneReducible_rootedKCT_uftDecision
    embedToKCT retractFromKCT computableInPolyTime_embedToKCT computableInPolyTime_retractFromKCT
    retractFromKCT_embedToKCT

/-- **Proposition 1** (`template.tex:227-238`): the $n_d$-UFT decision problem
`uftDecisionLanguage` is $\mathrm{NP}$-hard under `encodeUFTDecision`. -/
theorem proposition_one_uftDecision_isNPHard :
    IsNPHard encodeUFTDecision uftDecisionLanguage :=
  isNPHard_uftDecision_of_isNPHard_rootedKCT isNPHard_rootedKCT

end Papers.arxiv_2405_04618
