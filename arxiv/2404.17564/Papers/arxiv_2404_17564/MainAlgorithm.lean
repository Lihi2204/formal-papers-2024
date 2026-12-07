module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v3),
   https://arxiv.org/abs/2404.17564v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17564.ConnectedSepPoly

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Main Polynomial-Time Algorithm and Monophonic 2-Partition Corollary

This module formalizes the main theorem and the
monophonic $2$-partition polynomial-time corollary (`content.tex` lines 21–30, 159–184, 894–896)
of Mohammed Elaroussi, Lhouari Nourine, and Simon Vilmin, *"Half-space separation in monophonic
convexity"* (`arXiv:2404.17564v3`), on canonical `SimpleGraph` and
`SimpleGraph.FinGraphSepInstance` carriers under standard Lean axioms:

1. **Main polynomial-time algorithm (`monophonicHalfSpaceSepDecider`, Theorem 1)**:
   - Reduces arbitrary finite graphs across every vertex-induced connected component via
     `compSepInstance` and runs `connectedSepDecider`.
   - `computableInPolyTime_monophonicHalfSpaceSepDecider`,
     `monophonicHalfSpaceSepDecider_eq_true_iff`,
     `inP_monophonicHalfSpaceSeparableLanguage`, and `thm_separability_polynomial`.
   - Note that constructive separation witnesses `(H, Hᶜ)` follow immediately from
     `areMonophonicHalfSpaceSeparable_iff_forall_component`,
     `areMonophonicHalfSpaceSeparable_iff_exists_split`, `lem_saturation`, and
     `thm_linked_separability` (via `lem_convex_clique_two`, `content.tex` line 895).
2. **Monophonic $2$-partition corollary (`content.tex` lines 26–30, 896)**:
   - `IsMonophonicTwoPartition`,
     `exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair`,
     `monophonicTwoPartitionLanguage`, `monophonicTwoPartitionDecider`,
     `computableInPolyTime_monophonicTwoPartitionDecider`,
     `monophonicTwoPartitionDecider_eq_true_iff`, and `inP_monophonicTwoPartitionLanguage`.
3. **Concrete connected, disconnected, and $2$-partition witnesses**:
   - Positive/negative checks on `SimpleGraph.pathGraphThreeSepWitness`,
     `SimpleGraph.k2JoinIndepThreeSepWitness`, and a 6-vertex disconnected `P₃ ⊔ P₃` graph.
   - Positive/negative $2$-partition witnesses on `P₃`, `K₂`, and `K₁`.

## Main declarations

- `Papers.arxiv_2404_17564.monophonicHalfSpaceSepDecider`
- `Papers.arxiv_2404_17564.computableInPolyTime_monophonicHalfSpaceSepDecider`
- `Papers.arxiv_2404_17564.monophonicHalfSpaceSepDecider_eq_true_iff`
- `Papers.arxiv_2404_17564.inP_monophonicHalfSpaceSeparableLanguage`
- `Papers.arxiv_2404_17564.thm_separability_polynomial`
- `Papers.arxiv_2404_17564.IsMonophonicTwoPartition`
- `Papers.arxiv_2404_17564.exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair`
- `Papers.arxiv_2404_17564.monophonicTwoPartitionLanguage`
- `Papers.arxiv_2404_17564.monophonicTwoPartitionDecider`
- `Papers.arxiv_2404_17564.computableInPolyTime_monophonicTwoPartitionDecider`
- `Papers.arxiv_2404_17564.monophonicTwoPartitionDecider_eq_true_iff`
- `Papers.arxiv_2404_17564.inP_monophonicTwoPartitionLanguage`

## Source correspondence

Corresponds to `content.tex` (§1 lines 21–30, §3 lines 159–184,
§4 lines 894–896).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Main Polynomial-Time Algorithm (`thm:separability-polynomial`) -/

section MainTheorem

open Computability

section LocalPolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma reencode_out {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

end LocalPolyHelpers

/-- Polynomial-time decider for monophonic half-space separability on arbitrary finite simple
graphs. -/
noncomputable def monophonicHalfSpaceSepDecider (J : SimpleGraph.FinGraphSepInstance) : Bool :=
  (List.range J.graph.1).all fun r ↦ connectedSepDecider (compSepInstance J r)

/-- Definitional unfolding of `monophonicHalfSpaceSepDecider`. -/
lemma monophonicHalfSpaceSepDecider_def (J : SimpleGraph.FinGraphSepInstance) :
    monophonicHalfSpaceSepDecider J =
      (List.range J.graph.1).all fun r ↦ connectedSepDecider (compSepInstance J r) := by
  rfl

/-- `monophonicHalfSpaceSepDecider` is computable in polynomial time under
`SimpleGraph.encodeFinGraphSep`. -/
theorem computableInPolyTime_monophonicHalfSpaceSepDecider :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      Computability.encodeBool monophonicHalfSpaceSepDecider := by
  have hPair : ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun J : SimpleGraph.FinGraphSepInstance ↦
        (J.graph, ((List.finRange J.graph.1).map J.leftSet,
          (List.finRange J.graph.1).map J.rightSet))) :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  have hG : ComputableInPolyTime SimpleGraph.encodeFinGraphSep SimpleGraph.encodeFinGraph
      (fun J : SimpleGraph.FinGraphSepInstance ↦ J.graph) := hPair.comp pfst
  have hN : ComputableInPolyTime SimpleGraph.encodeFinGraphSep unaryUnit
      (fun J : SimpleGraph.FinGraphSepInstance ↦ J.graph.1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  have hComp : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraphSep unaryUnit)
      encodeBool (fun q ↦ connectedSepDecider (compSepInstance q.1 q.2)) :=
    computableInPolyTime_compSepInstance.comp computableInPolyTime_connectedSepDecider
  exact (hN.forall_lt hComp).of_eq fun _ ↦ rfl

/-- Exact correctness of `monophonicHalfSpaceSepDecider` on all `FinGraphSepInstance` inputs. -/
theorem monophonicHalfSpaceSepDecider_eq_true_iff (J : SimpleGraph.FinGraphSepInstance) :
    monophonicHalfSpaceSepDecider J = true ↔
      J ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage := by
  rw [monophonicHalfSpaceSepDecider_def, List.all_eq_true,
    SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff,
    areMonophonicHalfSpaceSeparable_iff_forall_component]
  constructor
  · intro h c
    have hex : ∃ r : Fin J.graph.1, J.graph.2.connectedComponentMk r = c := Quot.exists_rep c
    obtain ⟨r, rfl⟩ := hex
    have hr := h r.1 (List.mem_range.mpr r.2)
    change connectedSepDecider (compSepInstance J r.1) = true at hr
    rwa [connectedSepDecider_eq_true_iff _ (compSepInstance_connected J r),
      compSepInstance_separable_iff J r] at hr
  · intro h r hr
    rw [List.mem_range] at hr
    rw [connectedSepDecider_eq_true_iff _ (compSepInstance_connected J ⟨r, hr⟩),
      compSepInstance_separable_iff J ⟨r, hr⟩]
    exact h (J.graph.2.connectedComponentMk ⟨r, hr⟩)

/-- **Theorem 1 (`content.tex`)**: Deciding monophonic
half-space separability on finite graphs belongs to `Computability.InP` with respect to
`SimpleGraph.encodeFinGraphSep`. -/
theorem inP_monophonicHalfSpaceSeparableLanguage :
    Computability.InP SimpleGraph.encodeFinGraphSep
      SimpleGraph.monophonicHalfSpaceSeparableLanguage := by
  have hset : {J : SimpleGraph.FinGraphSepInstance | monophonicHalfSpaceSepDecider J = true} =
      SimpleGraph.monophonicHalfSpaceSeparableLanguage := by
    ext J
    exact monophonicHalfSpaceSepDecider_eq_true_iff J
  rw [← hset]
  exact Computability.InP.of_bool_computableInPolyTime monophonicHalfSpaceSepDecider
    computableInPolyTime_monophonicHalfSpaceSepDecider

/-- Combined packaging of Theorem 1: polynomial-time
computability and exact correctness of `monophonicHalfSpaceSepDecider`, together with
`Computability.InP` membership of `SimpleGraph.monophonicHalfSpaceSeparableLanguage`. -/
theorem thm_separability_polynomial :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSep
        Computability.encodeBool monophonicHalfSpaceSepDecider ∧
      (∀ J : SimpleGraph.FinGraphSepInstance,
        monophonicHalfSpaceSepDecider J = true ↔
          J ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage) ∧
      Computability.InP SimpleGraph.encodeFinGraphSep
        SimpleGraph.monophonicHalfSpaceSeparableLanguage :=
  ⟨computableInPolyTime_monophonicHalfSpaceSepDecider,
    monophonicHalfSpaceSepDecider_eq_true_iff,
    inP_monophonicHalfSpaceSeparableLanguage⟩

end MainTheorem

/-! ### 2. Monophonic $2$-Partition Corollary -/

section MonophonicTwoPartition

open Computability

/-- A nontrivial monophonic $2$-partition of `G` is a monophonic half-space `H` such that both
`H` and `Hᶜ` are nonempty (`content.tex` lines 26–30, 896). -/
def IsMonophonicTwoPartition {V : Type*} (G : SimpleGraph V) (H : Set V) : Prop :=
  G.IsMonophonicHalfSpace H ∧ H.Nonempty ∧ Hᶜ.Nonempty

/-- Definitional unfolding of `IsMonophonicTwoPartition`. -/
lemma isMonophonicTwoPartition_def {V : Type*} (G : SimpleGraph V) (H : Set V) :
    IsMonophonicTwoPartition G H = (G.IsMonophonicHalfSpace H ∧ H.Nonempty ∧ Hᶜ.Nonempty) := by
  rfl

/-- Characterization of `IsMonophonicTwoPartition`. -/
@[simp]
theorem isMonophonicTwoPartition_iff {V : Type*} {G : SimpleGraph V} {H : Set V} :
    IsMonophonicTwoPartition G H ↔ G.IsMonophonicHalfSpace H ∧ H.Nonempty ∧ Hᶜ.Nonempty :=
  Iff.rfl

/-- Existence of a nontrivial monophonic $2$-partition of `G` is equivalent to the existence of
two distinct vertices `u ≠ v` separated by monophonic half-spaces (`content.tex` line 29). -/
theorem exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair {V : Type*}
    (G : SimpleGraph V) :
    (∃ H : Set V, IsMonophonicTwoPartition G H) ↔
      ∃ u v : V, u ≠ v ∧ G.AreMonophonicHalfSpaceSeparable {u} {v} := by
  constructor
  · rintro ⟨H, hH, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    rw [SimpleGraph.isMonophonicHalfSpace_iff] at hH
    exact ⟨u, v, huv, (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr
      ⟨H, hH.1, hH.2, Set.singleton_subset_iff.mpr hu, Set.singleton_subset_iff.mpr hv⟩⟩
  · rintro ⟨u, v, -, hsep⟩
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep
    obtain ⟨H, hH1, hH2, hu, hv⟩ := hsep
    exact ⟨H, (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hH1, hH2⟩,
      ⟨u, hu rfl⟩, ⟨v, hv rfl⟩⟩

/-- Decision language of finite graphs admitting a nontrivial monophonic $2$-partition. -/
def monophonicTwoPartitionLanguage : Set SimpleGraph.FinGraph :=
  {I : SimpleGraph.FinGraph | ∃ H : Set (Fin I.1), IsMonophonicTwoPartition I.2 H}

/-- Definitional unfolding of `monophonicTwoPartitionLanguage`. -/
lemma monophonicTwoPartitionLanguage_def :
    monophonicTwoPartitionLanguage =
      {I : SimpleGraph.FinGraph | ∃ H : Set (Fin I.1), IsMonophonicTwoPartition I.2 H} := by
  rfl

/-- Membership characterization for `monophonicTwoPartitionLanguage`. -/
@[simp]
lemma mem_monophonicTwoPartitionLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ monophonicTwoPartitionLanguage ↔
      ∃ H : Set (Fin I.1), IsMonophonicTwoPartition I.2 H :=
  Iff.rfl

/-- Polynomial-time decider for `monophonicTwoPartitionLanguage` testing whether any pair of
distinct vertices `{u}` and `{v}` is monophonic half-space separable. -/
noncomputable def monophonicTwoPartitionDecider (I : SimpleGraph.FinGraph) : Bool :=
  (List.range I.1).any fun u ↦
    (List.range I.1).any fun v ↦
      decide (u ≠ v) &&
        monophonicHalfSpaceSepDecider
          ⟨I, (fun x ↦ decide (x.1 = u)), (fun x ↦ decide (x.1 = v))⟩

/-- Definitional unfolding of `monophonicTwoPartitionDecider`. -/
lemma monophonicTwoPartitionDecider_def (I : SimpleGraph.FinGraph) :
    monophonicTwoPartitionDecider I =
      (List.range I.1).any fun u ↦
        (List.range I.1).any fun v ↦
          decide (u ≠ v) &&
            monophonicHalfSpaceSepDecider
              ⟨I, (fun x ↦ decide (x.1 = u)), (fun x ↦ decide (x.1 = v))⟩ := by
  rfl

private lemma map_finRange_val_eq_range (n : ℕ) (f : ℕ → Bool) :
    (List.finRange n).map (fun x : Fin n ↦ f x.1) = (List.range n).map f := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp

/-- `monophonicTwoPartitionDecider` is computable in polynomial time under
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_monophonicTwoPartitionDecider :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraph
      Computability.encodeBool monophonicTwoPartitionDecider := by
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encV := encodeProdList encU unaryUnit
  have hIV : ComputableInPolyTime encV SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hnV : ComputableInPolyTime encV unaryUnit (fun q ↦ q.1.1.1) :=
    hIV.comp computableInPolyTime_numVertices_finGraph
  have huV : ComputableInPolyTime encV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hvV : ComputableInPolyTime encV unaryUnit (fun q ↦ q.2) := psnd
  have hLU : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q ↦ (List.range q.1.1.1).map fun x ↦ decide (x = q.1.2)) :=
    hnV.build_bool_list (peq psnd (pfst.comp huV))
  have hRV : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q ↦ (List.range q.1.1.1).map fun x ↦ decide (x = q.2)) :=
    hnV.build_bool_list (peq psnd (pfst.comp hvV))
  have hInst : ComputableInPolyTime encV SimpleGraph.encodeFinGraphSep
      (fun q ↦ ⟨q.1.1, (fun x ↦ decide (x.1 = q.1.2)), (fun x ↦ decide (x.1 = q.2))⟩) := by
    refine reencode_out (hIV.prodMk (hLU.prodMk hRV)) fun q ↦ ?_
    rw [SimpleGraph.encodeFinGraphSep_def]
    dsimp only
    rw [map_finRange_val_eq_range q.1.1.1 fun x ↦ decide (x = q.1.2),
      map_finRange_val_eq_range q.1.1.1 fun x ↦ decide (x = q.2)]
  have hBody : ComputableInPolyTime encV encodeBool
      (fun q ↦ decide (q.1.2 ≠ q.2) &&
        monophonicHalfSpaceSepDecider
          ⟨q.1.1, (fun x ↦ decide (x.1 = q.1.2)), (fun x ↦ decide (x.1 = q.2))⟩) :=
    ((peq huV hvV).not.and (hInst.comp computableInPolyTime_monophonicHalfSpaceSepDecider)).of_eq
      fun _ ↦ rfl
  have hInner : ComputableInPolyTime encU encodeBool
      (fun q ↦ (List.range q.1.1).any fun v ↦
        decide (q.2 ≠ v) &&
          monophonicHalfSpaceSepDecider
            ⟨q.1, (fun x ↦ decide (x.1 = q.2)), (fun x ↦ decide (x.1 = v))⟩) :=
    (pfst.comp computableInPolyTime_numVertices_finGraph).exists_lt hBody
  exact (computableInPolyTime_numVertices_finGraph.exists_lt hInner).of_eq fun _ ↦ rfl

/-- Exact correctness of `monophonicTwoPartitionDecider`. -/
theorem monophonicTwoPartitionDecider_eq_true_iff (I : SimpleGraph.FinGraph) :
    monophonicTwoPartitionDecider I = true ↔ I ∈ monophonicTwoPartitionLanguage := by
  rw [monophonicTwoPartitionDecider_def, mem_monophonicTwoPartitionLanguage_iff,
    exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, hv, huv, hdec⟩
    rw [monophonicHalfSpaceSepDecider_eq_true_iff,
      SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff] at hdec
    dsimp only at hdec
    have hL : {x : Fin I.1 | decide (x.1 = u) = true} = ({⟨u, hu⟩} : Set (Fin I.1)) := by
      ext x
      simp [Fin.ext_iff]
    have hR : {x : Fin I.1 | decide (x.1 = v) = true} = ({⟨v, hv⟩} : Set (Fin I.1)) := by
      ext x
      simp [Fin.ext_iff]
    rw [hL, hR] at hdec
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Fin.ne_of_val_ne huv, hdec⟩
  · rintro ⟨u, v, huv, hsep⟩
    refine ⟨u.1, u.2, v.1, v.2, Fin.val_ne_of_ne huv, ?_⟩
    rw [monophonicHalfSpaceSepDecider_eq_true_iff,
      SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff]
    dsimp only
    have hL : {x : Fin I.1 | decide (x.1 = u.1) = true} = ({u} : Set (Fin I.1)) := by
      ext x
      simp [Fin.ext_iff]
    have hR : {x : Fin I.1 | decide (x.1 = v.1) = true} = ({v} : Set (Fin I.1)) := by
      ext x
      simp [Fin.ext_iff]
    rwa [hL, hR]

/-- **Monophonic $2$-Partition Corollary (`content.tex` lines 29, 896)**: Deciding whether a finite
simple graph admits a nontrivial monophonic $2$-partition belongs to `Computability.InP` with
respect to `SimpleGraph.encodeFinGraph`. -/
theorem inP_monophonicTwoPartitionLanguage :
    Computability.InP SimpleGraph.encodeFinGraph monophonicTwoPartitionLanguage := by
  have hset : {I : SimpleGraph.FinGraph | monophonicTwoPartitionDecider I = true} =
      monophonicTwoPartitionLanguage := by
    ext I
    exact monophonicTwoPartitionDecider_eq_true_iff I
  rw [← hset]
  exact Computability.InP.of_bool_computableInPolyTime monophonicTwoPartitionDecider
    computableInPolyTime_monophonicTwoPartitionDecider

end MonophonicTwoPartition

/-! ### 3. Concrete Connected, Disconnected, and $2$-Partition Witnesses -/

section ConcreteWitnesses

/-- Connected positive witness: `monophonicHalfSpaceSepDecider` accepts
`SimpleGraph.pathGraphThreeSepWitness`. -/
theorem monophonicHalfSpaceSepDecider_pathGraphThree_eq_true :
    monophonicHalfSpaceSepDecider SimpleGraph.pathGraphThreeSepWitness = true :=
  (monophonicHalfSpaceSepDecider_eq_true_iff _).mpr SimpleGraph.pathGraphThreeSepWitness_mem

/-- Connected negative witness: `monophonicHalfSpaceSepDecider` rejects
`SimpleGraph.k2JoinIndepThreeSepWitness`. -/
theorem monophonicHalfSpaceSepDecider_k2JoinIndepThree_eq_false :
    monophonicHalfSpaceSepDecider SimpleGraph.k2JoinIndepThreeSepWitness = false :=
  Bool.eq_false_iff.mpr fun hT ↦
    SimpleGraph.k2JoinIndepThreeSepWitness_not_mem
      ((monophonicHalfSpaceSepDecider_eq_true_iff _).mp hT)

/-- Disconnected graph `P₃ ⊔ P₃` on `Fin 6` with components `{0, 1, 2}` and `{3, 4, 5}`. -/
def disconnectedPathPairGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j : Fin 6 ↦
    (i.1 < 3 ∧ j.1 < 3 ∧ i.1 + 1 = j.1) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1 ∧ i.1 + 1 = j.1)

/-- Definitional unfolding of `disconnectedPathPairGraph`. -/
lemma disconnectedPathPairGraph_def :
    disconnectedPathPairGraph = SimpleGraph.fromRel fun i j : Fin 6 ↦
      (i.1 < 3 ∧ j.1 < 3 ∧ i.1 + 1 = j.1) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1 ∧ i.1 + 1 = j.1) := by
  rfl

private lemma disconnectedPathPairGraph_walk_blocks {u v : Fin 6}
    (q : disconnectedPathPairGraph.Walk u v) :
    (u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) := by
  induction q with
  | nil => omega
  | @cons a b c hab _ ih =>
    rw [disconnectedPathPairGraph_def, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with (⟨ha, hb, _⟩ | ⟨ha, hb, _⟩) | (⟨ha, hb, _⟩ | ⟨ha, hb, _⟩) <;>
      rcases ih with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega

private lemma mem_support_of_isInducedPath_of_adj {V : Type*} {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} (hp : p.IsInducedPath) (huv : G.Adj u v) (hz : z ∈ p.support) :
    z = u ∨ z = v := by
  have hadj : G.Adj (p.getVert 0) (p.getVert p.length) := by simpa using huv
  have hdiff := (hp.adj_getVert_iff (Nat.zero_le _) le_rfl).mp hadj
  obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have hr01 : r = 0 ∨ r = 1 := by omega
  rcases hr01 with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by
      have hl : p.length = 1 := by omega
      rw [← hl, SimpleGraph.Walk.getVert_length])

private lemma mem_monophonicInterval_self_eq {V : Type*} {G : SimpleGraph V} {u z : V}
    (hz : z ∈ G.monophonicInterval u u) : z = u := by
  obtain ⟨p, hp, hzp⟩ := SimpleGraph.mem_monophonicInterval_iff.mp hz
  obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzp
  have h0 : 0 = p.length :=
    hp.isPath.getVert_injOn (Nat.zero_le p.length) (Nat.le_refl p.length)
      (by simp : p.getVert 0 = p.getVert p.length)
  have hr0 : r = 0 := by omega
  simp [hr0]

/-- Positive disconnected witness: `A = {0, 3}` and `B = {2, 5}` are separated in `P₃ ⊔ P₃` by
half-space `{0, 3}` (complement `{1, 2, 4, 5}`). -/
def disconnectedPathPairPosWitness : SimpleGraph.FinGraphSepInstance where
  graph := ⟨6, disconnectedPathPairGraph⟩
  leftSet i := decide (i = 0 ∨ i = 3)
  rightSet i := decide (i = 2 ∨ i = 5)

/-- `monophonicHalfSpaceSepDecider` accepts `disconnectedPathPairPosWitness`. -/
theorem disconnectedPathPairPosWitness_mem_and_decider_eq_true :
    disconnectedPathPairPosWitness ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage ∧
      monophonicHalfSpaceSepDecider disconnectedPathPairPosWitness = true := by
  have hmem :
      disconnectedPathPairPosWitness ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage := by
    rw [SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff,
      SimpleGraph.areMonophonicHalfSpaceSeparable_iff]
    dsimp only [disconnectedPathPairPosWitness]
    refine ⟨{0, 3}, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv z hz
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rw [mem_monophonicInterval_self_eq hz]; exact Or.inl rfl
      · obtain ⟨p, -, -⟩ := SimpleGraph.mem_monophonicInterval_iff.mp hz
        rcases disconnectedPathPairGraph_walk_blocks p with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
      · obtain ⟨p, -, -⟩ := SimpleGraph.mem_monophonicInterval_iff.mp hz
        rcases disconnectedPathPairGraph_walk_blocks p with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
      · rw [mem_monophonicInterval_self_eq hz]; exact Or.inr rfl
    · intro u v hu hv z hz
      by_cases huv : u = v
      · subst huv
        rwa [mem_monophonicInterval_self_eq hz]
      · obtain ⟨p, hp, hzp⟩ := SimpleGraph.mem_monophonicInterval_iff.mp hz
        have hblk := disconnectedPathPairGraph_walk_blocks p
        have hadj : disconnectedPathPairGraph.Adj u v := by
          rw [disconnectedPathPairGraph_def, SimpleGraph.fromRel_adj]
          refine ⟨huv, ?_⟩
          have hu0 : u ≠ 0 := fun h ↦ hu (by rw [h]; exact Or.inl rfl)
          have hu3 : u ≠ 3 := fun h ↦ hu (by rw [h]; exact Or.inr rfl)
          have hv0 : v ≠ 0 := fun h ↦ hv (by rw [h]; exact Or.inl rfl)
          have hv3 : v ≠ 3 := fun h ↦ hv (by rw [h]; exact Or.inr rfl)
          rcases hblk with ⟨hu3', hv3'⟩ | ⟨hu3', hv3'⟩
          · fin_cases u <;> fin_cases v <;> simp_all
          · fin_cases u <;> fin_cases v <;> simp_all
        rcases mem_support_of_isInducedPath_of_adj hp hadj hzp with rfl | rfl <;> assumption
    · intro u hu
      simp only [decide_eq_true_eq] at hu
      exact hu
    · intro u hu
      simp only [decide_eq_true_eq] at hu
      rcases hu with rfl | rfl <;> decide
  exact ⟨hmem, (monophonicHalfSpaceSepDecider_eq_true_iff _).mpr hmem⟩

/-- Negative disconnected witness: `A = {0, 2, 3}` and `B = {1, 5}` in `P₃ ⊔ P₃`, which are
separable in component `{3, 4, 5}` yet non-separable in component `{0, 1, 2}` because `1 ∈ J[0, 2]`.
-/
def disconnectedPathPairNegWitness : SimpleGraph.FinGraphSepInstance where
  graph := ⟨6, disconnectedPathPairGraph⟩
  leftSet i := decide (i = 0 ∨ i = 2 ∨ i = 3)
  rightSet i := decide (i = 1 ∨ i = 5)

/-- `monophonicHalfSpaceSepDecider` rejects `disconnectedPathPairNegWitness`. -/
theorem disconnectedPathPairNegWitness_not_mem_and_decider_eq_false :
    disconnectedPathPairNegWitness ∉ SimpleGraph.monophonicHalfSpaceSeparableLanguage ∧
      monophonicHalfSpaceSepDecider disconnectedPathPairNegWitness = false := by
  have hnot :
      disconnectedPathPairNegWitness ∉ SimpleGraph.monophonicHalfSpaceSeparableLanguage := by
    rw [SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff,
      SimpleGraph.areMonophonicHalfSpaceSeparable_iff]
    dsimp only [disconnectedPathPairNegWitness]
    rintro ⟨H, hH1, -, hA, hB⟩
    have h01 : disconnectedPathPairGraph.Adj 0 1 := by
      rw [disconnectedPathPairGraph_def, SimpleGraph.fromRel_adj]; decide
    have h12 : disconnectedPathPairGraph.Adj 1 2 := by
      rw [disconnectedPathPairGraph_def, SimpleGraph.fromRel_adj]; decide
    have hn02 : ¬ disconnectedPathPairGraph.Adj 0 2 := by
      rw [disconnectedPathPairGraph_def, SimpleGraph.fromRel_adj]; decide
    let p : disconnectedPathPairGraph.Walk 0 2 :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)
    have hp : p.IsInducedPath :=
      (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff h01 h12).mpr ⟨by decide, hn02⟩
    have h1H : (1 : Fin 6) ∈ H :=
      hH1 (hA (by change decide ((0 : Fin 6) = 0 ∨ _ = 2 ∨ _ = 3) = true; decide))
        (hA (by change decide ((2 : Fin 6) = 0 ∨ _ = 2 ∨ _ = 3) = true; decide))
        (SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩)
    exact hB (by change decide ((1 : Fin 6) = 1 ∨ _ = 5) = true; decide) h1H
  refine ⟨hnot, Bool.eq_false_iff.mpr fun hT ↦
    hnot ((monophonicHalfSpaceSepDecider_eq_true_iff _).mp hT)⟩

/-- Positive $2$-partition witness: `P₃` admits a nontrivial monophonic $2$-partition. -/
theorem pathGraphThree_mem_monophonicTwoPartitionLanguage :
    (⟨3, SimpleGraph.pathGraph 3⟩ : SimpleGraph.FinGraph) ∈ monophonicTwoPartitionLanguage ∧
      monophonicTwoPartitionDecider ⟨3, SimpleGraph.pathGraph 3⟩ = true := by
  have hmem : (⟨3, SimpleGraph.pathGraph 3⟩ : SimpleGraph.FinGraph) ∈
      monophonicTwoPartitionLanguage := by
    rw [mem_monophonicTwoPartitionLanguage_iff,
      exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair]
    exact ⟨0, 2, by decide, areMonophonicHalfSpaceSeparable_pathGraph_three_endpoints⟩
  exact ⟨hmem, (monophonicTwoPartitionDecider_eq_true_iff _).mpr hmem⟩

/-- Positive $2$-partition witness: `K₂` admits a nontrivial monophonic $2$-partition
(`{0}`, `{1}`). -/
theorem completeFinTwo_mem_monophonicTwoPartitionLanguage :
    (⟨2, SimpleGraph.completeGraph (Fin 2)⟩ : SimpleGraph.FinGraph) ∈
      monophonicTwoPartitionLanguage ∧
      monophonicTwoPartitionDecider ⟨2, SimpleGraph.completeGraph (Fin 2)⟩ = true := by
  have hmem : (⟨2, SimpleGraph.completeGraph (Fin 2)⟩ : SimpleGraph.FinGraph) ∈
      monophonicTwoPartitionLanguage := by
    rw [mem_monophonicTwoPartitionLanguage_iff]
    refine ⟨{0}, (SimpleGraph.isMonophonicHalfSpace_iff _).mpr ⟨?_, ?_⟩, ⟨0, rfl⟩, ⟨1, by decide⟩⟩
    · exact SimpleGraph.isMonophonicConvex_singleton _ 0
    · have hcompl : ({0} : Set (Fin 2))ᶜ = {1} := by ext x; fin_cases x <;> simp
      rw [hcompl]
      exact SimpleGraph.isMonophonicConvex_singleton _ 1
  exact ⟨hmem, (monophonicTwoPartitionDecider_eq_true_iff _).mpr hmem⟩

/-- Negative $2$-partition witness: `K₁` has no nontrivial monophonic $2$-partition. -/
theorem completeFinOne_not_mem_monophonicTwoPartitionLanguage :
    (⟨1, SimpleGraph.completeGraph (Fin 1)⟩ : SimpleGraph.FinGraph) ∉
      monophonicTwoPartitionLanguage ∧
      monophonicTwoPartitionDecider ⟨1, SimpleGraph.completeGraph (Fin 1)⟩ = false := by
  have hnot : (⟨1, SimpleGraph.completeGraph (Fin 1)⟩ : SimpleGraph.FinGraph) ∉
      monophonicTwoPartitionLanguage := by
    rw [mem_monophonicTwoPartitionLanguage_iff,
      exists_nontrivial_monophonicTwoPartition_iff_exists_separable_pair]
    rintro ⟨u, v, huv, -⟩
    exact huv (Subsingleton.elim u v)
  refine ⟨hnot, Bool.eq_false_iff.mpr fun hT ↦
    hnot ((monophonicTwoPartitionDecider_eq_true_iff _).mp hT)⟩

/-- Non-vacuity witness: `monophonicTwoPartitionLanguage` has both yes- and no-instances. -/
theorem exists_mem_and_not_mem_monophonicTwoPartitionLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ monophonicTwoPartitionLanguage ∧ I₂ ∉ monophonicTwoPartitionLanguage :=
  ⟨⟨3, SimpleGraph.pathGraph 3⟩, ⟨1, SimpleGraph.completeGraph (Fin 1)⟩,
    pathGraphThree_mem_monophonicTwoPartitionLanguage.1,
    completeFinOne_not_mem_monophonicTwoPartitionLanguage.1⟩

end ConcreteWitnesses

end Papers.arxiv_2404_17564
