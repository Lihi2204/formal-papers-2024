module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith

/-!
# Terminal-Steiner Connected-Subgraph Carrier, Encoding, and NP Membership

Defines the `{0, 1}`-weighted terminal-Steiner connected-subgraph decision carrier
`TerminalSteinerInstance`, its injective polynomial-size encoding `encodeTerminalSteiner`, the
decision language `terminalSteinerSubgraphLanguage`, a polynomial-time constructor bridge
`computableInPolyTime_encodeTerminalSteiner_of`, and an explicit polynomial-time verifier proof
that `terminalSteinerSubgraphLanguage ∈ NP`, under standard Lean axioms.

## Main declarations

- **Carrier & encoding**: `TerminalSteinerInstance`, `encodeTerminalSteiner`,
  `encodeTerminalSteiner_def`, `encodeTerminalSteiner_apply`, `length_encodeTerminalSteiner`,
  `encodeTerminalSteiner_injective`, `computableInPolyTime_encodeTerminalSteiner_of`.
- **Language & $\mathrm{NP}$ membership**: `terminalSteinerSubgraphLanguage`,
  `terminalSteinerSubgraphLanguage_def`, `mem_terminalSteinerSubgraphLanguage_iff`,
  `terminalSteinerSubgraphLanguage_inNP`.

## Source correspondence

- Supports the terminal-Steiner complexity formulation of Section 4 (`Complexity Analysis`,
  Theorem 1, `main.tex` lines 148–189) in `Papers/arxiv_2410_16231/Complexity.lean`.
-/

public section

namespace Papers.arxiv_2410_16231

open Computability

/-! ### Section 1: Polynomial-Time Combinator Helpers and Encoding Lemmas -/

section PolyComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pnth {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryToken
end PolyComb

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h₁ : ea a₁ = ea a₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have h₂ : eb b₁ = eb b₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (ha h₁) (hb h₂)

private lemma length_flatMap_encodeUnaryNat_le : ∀ {ts : List ℕ} {B : ℕ},
    (∀ x ∈ ts, x ≤ B) → (ts.flatMap encodeUnaryNat).length ≤ ts.length * (B + 1)
  | [], _, _ => by simp
  | x :: xs, B, hB => by
    simp only [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons]
    have hx : x ≤ B := hB x List.mem_cons_self
    have hxs := length_flatMap_encodeUnaryNat_le (ts := xs) (B := B)
      (fun y hy ↦ hB y (List.mem_cons_of_mem x hy))
    rw [Nat.add_one_mul]
    omega

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

/-! ### Section 2: Terminal-Steiner Carrier, Encoding, and Language -/

/-- Decision carrier for the `{0, 1}`-weighted terminal-Steiner connected-subgraph problem: a
finite graph `graph = ⟨m, G'⟩`, unit-cost vertex mask `costMask`, mandatory terminal vertex mask
`termMask`, and cost budget `budget`. -/
structure TerminalSteinerInstance where
  /-- Underlying finite undirected graph `⟨m, G'⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Unit-cost indicator (`true` = cost `1`, `false` = cost `0`) on vertices `Fin graph.1`. -/
  costMask : Fin graph.1 → Bool
  /-- Mandatory terminal indicator on vertices `Fin graph.1`. -/
  termMask : Fin graph.1 → Bool
  /-- Upper bound `C` on total selected vertex cost. -/
  budget : ℕ

/-- Canonical polynomial-size encoding of `TerminalSteinerInstance`: row-major adjacency bits
paired with `costMask`, `termMask`, and unary `budget`. -/
noncomputable def encodeTerminalSteiner (I : TerminalSteinerInstance) :
    List (((Bool ⊕ Bool) ⊕ Bool) ⊕ Unit) :=
  encodeProdList
    (encodeProdList
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (id : List Bool → List Bool))
    unaryUnit
    (((I.graph, (List.finRange I.graph.1).map I.costMask),
      (List.finRange I.graph.1).map I.termMask), I.budget)

/-- Definitional unfolding of `encodeTerminalSteiner`. -/
lemma encodeTerminalSteiner_def :
    encodeTerminalSteiner = fun I : TerminalSteinerInstance ↦
      encodeProdList
        (encodeProdList
          (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        unaryUnit
        (((I.graph, (List.finRange I.graph.1).map I.costMask),
          (List.finRange I.graph.1).map I.termMask), I.budget) := by
  rfl

/-- Evaluation of `encodeTerminalSteiner` on `I : TerminalSteinerInstance`. -/
lemma encodeTerminalSteiner_apply (I : TerminalSteinerInstance) :
    encodeTerminalSteiner I =
      encodeProdList
        (encodeProdList
          (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        unaryUnit
        (((I.graph, (List.finRange I.graph.1).map I.costMask),
          (List.finRange I.graph.1).map I.termMask), I.budget) := by
  rfl

/-- Length of `encodeTerminalSteiner I`: `m * m + 2 * m + budget`. -/
@[simp]
lemma length_encodeTerminalSteiner (I : TerminalSteinerInstance) :
    (encodeTerminalSteiner I).length =
      I.graph.1 * I.graph.1 + 2 * I.graph.1 + I.budget := by
  simp only [encodeTerminalSteiner, length_encodeProdList, SimpleGraph.length_encodeFinGraph,
    id_eq, List.length_map, List.length_finRange, length_unaryUnit]
  omega

/-- `encodeTerminalSteiner` is injective on `TerminalSteinerInstance`. -/
theorem encodeTerminalSteiner_injective : Function.Injective encodeTerminalSteiner := by
  rintro ⟨⟨m₁, G₁⟩, c₁, t₁, b₁⟩ ⟨⟨m₂, G₂⟩, c₂, t₂, b₂⟩ h
  have hinj_u : Function.Injective unaryUnit := fun x y hxy ↦ by
    simpa [length_unaryUnit] using congrArg List.length hxy
  have hinj_p := encodeProdList_injective
    (encodeProdList_injective
      (encodeProdList_injective SimpleGraph.encodeFinGraph_injective Function.injective_id)
      Function.injective_id)
    hinj_u h
  rcases Prod.mk.inj hinj_p with ⟨hinj_3, rfl⟩
  rcases Prod.mk.inj hinj_3 with ⟨hinj_2, ht⟩
  rcases Prod.mk.inj hinj_2 with ⟨hG, hc⟩
  cases hG
  have hc_eq : c₁ = c₂ := by
    funext v
    have hv := congrArg (fun L : List Bool ↦ L[v.1]?) hc
    simpa [v.2] using hv
  have ht_eq : t₁ = t₂ := by
    funext v
    have hv := congrArg (fun L : List Bool ↦ L[v.1]?) ht
    simpa [v.2] using hv
  subst hc_eq ht_eq
  rfl

/-- Polynomial-time constructor bridge into `encodeTerminalSteiner` from polynomial-time
computations of the graph, cost mask bits, terminal mask bits, and budget. -/
theorem computableInPolyTime_encodeTerminalSteiner_of {α αΓ : Type} {ea : α → List αΓ}
    (f : α → TerminalSteinerInstance)
    (hGraph : ComputableInPolyTime ea SimpleGraph.encodeFinGraph (fun x ↦ (f x).graph))
    (hCost : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.finRange (f x).graph.1).map (f x).costMask))
    (hTerm : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.finRange (f x).graph.1).map (f x).termMask))
    (hBudget : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).budget)) :
    ComputableInPolyTime ea encodeTerminalSteiner f := by
  let encTSRaw :=
    encodeProdList
      (encodeProdList
        (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      unaryUnit
  have hIdRaw : ComputableInPolyTime encTSRaw
      (id : List (((Bool ⊕ Bool) ⊕ Bool) ⊕ Unit) → List (((Bool ⊕ Bool) ⊕ Bool) ⊕ Unit))
      encTSRaw :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  have hQuad := ((hGraph.prodMk hCost).prodMk hTerm).prodMk hBudget
  exact (hQuad.comp hIdRaw).of_encode_eq fun x ↦ encodeTerminalSteiner_apply (f x)

/-- Decision language of the `{0, 1}`-weighted terminal-Steiner connected-subgraph problem:
instances admitting `H ⊆ Fin m` covering all `termMask` vertices, inducing a connected subgraph
of `G'`, with unit-cost count `≤ budget`. -/
def terminalSteinerSubgraphLanguage : Set TerminalSteinerInstance :=
  {I | ∃ H : Finset (Fin I.graph.1),
    (∀ v : Fin I.graph.1, I.termMask v = true → v ∈ H) ∧
    (I.graph.2.induce (H : Set (Fin I.graph.1))).Connected ∧
    (H.filter fun v ↦ I.costMask v = true).card ≤ I.budget}

/-- Definitional unfolding of `terminalSteinerSubgraphLanguage`. -/
lemma terminalSteinerSubgraphLanguage_def :
    terminalSteinerSubgraphLanguage =
      {I : TerminalSteinerInstance | ∃ H : Finset (Fin I.graph.1),
        (∀ v : Fin I.graph.1, I.termMask v = true → v ∈ H) ∧
        (I.graph.2.induce (H : Set (Fin I.graph.1))).Connected ∧
        (H.filter fun v ↦ I.costMask v = true).card ≤ I.budget} := by
  rfl

/-- Membership characterization for `terminalSteinerSubgraphLanguage`. -/
@[simp]
lemma mem_terminalSteinerSubgraphLanguage_iff {I : TerminalSteinerInstance} :
    I ∈ terminalSteinerSubgraphLanguage ↔
      ∃ H : Finset (Fin I.graph.1),
        (∀ v : Fin I.graph.1, I.termMask v = true → v ∈ H) ∧
        (I.graph.2.induce (H : Set (Fin I.graph.1))).Connected ∧
        (H.filter fun v ↦ I.costMask v = true).card ≤ I.budget :=
  Iff.rfl

/-! ### Section 3: Polynomial-Time Verification (`terminalSteinerSubgraphLanguage ∈ NP`) -/

/-- `terminalSteinerSubgraphLanguage` belongs to `InNP encodeTerminalSteiner`. -/
theorem terminalSteinerSubgraphLanguage_inNP :
    InNP encodeTerminalSteiner terminalSteinerSubgraphLanguage := by
  let encTSRaw :=
    encodeProdList
      (encodeProdList
        (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      unaryUnit
  let enc := encodeProdList encodeTerminalSteiner (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have htoRaw : ComputableInPolyTime encodeTerminalSteiner encTSRaw
      (fun I ↦ (((I.graph, (List.finRange I.graph.1).map I.costMask),
        (List.finRange I.graph.1).map I.termMask), I.budget)) :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hI : ComputableInPolyTime enc encodeTerminalSteiner
      (fun p : TerminalSteinerInstance × List Bool ↦ p.1) := pfst
  have hcert : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : TerminalSteinerInstance × List Bool ↦ p.2) := psnd
  have hgraphI : ComputableInPolyTime encodeTerminalSteiner SimpleGraph.encodeFinGraph
      (fun I ↦ I.graph) :=
    htoRaw.comp ((pfst.comp pfst).comp pfst)
  have hm0 : ComputableInPolyTime encodeTerminalSteiner unaryUnit (fun I ↦ I.graph.1) :=
    (hgraphI.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hm : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.graph.1) := hI.comp hm0
  have hadjBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.graph) := (hI.comp hgraphI).comp hbits0
  have hcostBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (List.finRange p.1.graph.1).map p.1.costMask) :=
    hI.comp (htoRaw.comp ((pfst.comp pfst).comp psnd))
  have htermBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (List.finRange p.1.graph.1).map p.1.termMask) :=
    hI.comp (htoRaw.comp (pfst.comp psnd))
  have hbudget : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.budget) :=
    hI.comp (htoRaw.comp psnd)
  have hroot : ComputableInPolyTime enc unaryUnit (fun p ↦ nthUnaryToken p.2 p.1.graph.1) :=
    pnth hcert hm
  have hRootValid := (plt hroot hm).and (peq (pnth hcert hroot) (pconst 1))
  have hcert1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp hcert
  have hv1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2) := psnd
  have hinHv1 := peq (pnth hcert1 hv1) (pconst 1)
  have hTermCov := hm.forall_lt ((pgetD (pfst.comp htermBits) hv1).not.or hinHv1)
  have hBudgetCnt := hm.count_lt (hinHv1.and (pgetD (pfst.comp hcostBits) hv1))
  have hBudgetOk := ple hBudgetCnt hbudget
  have hm1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.graph.1) := pfst.comp hm
  have hroot1 : ComputableInPolyTime enc1 unaryUnit
      (fun q ↦ nthUnaryToken q.1.2 q.1.1.graph.1) :=
    pfst.comp hroot
  have hStartOk :=
    peq (pnth hcert1 (padd (padd hm1 (pconst 1)) (pmul hv1 hm1))) hroot1
  have hEndOk :=
    peq (pnth hcert1 (padd (padd hm1 (pconst 1))
      (padd (pmul hv1 hm1) (psub hm1 (pconst 1))))) hv1
  have hcert2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp hcert
  have hm2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.1.1.graph.1) :=
    (pfst.comp pfst).comp hm
  have hadjBits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.graph) :=
    (pfst.comp pfst).comp hadjBits
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have ht2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.2) := psnd
  have hnodeVT := pnth hcert2 (padd (padd hm2 (pconst 1)) (padd (pmul hv2 hm2) ht2))
  have hnodeVT1 :=
    pnth hcert2 (padd (padd hm2 (pconst 1)) (padd (pmul hv2 hm2) (padd ht2 (pconst 1))))
  have hInAllT :=
    hm1.forall_lt ((plt hnodeVT hm2).and (peq (pnth hcert2 hnodeVT) (pconst 1)))
  have hStepAllT := (psub hm1 (pconst 1)).forall_lt
    ((peq hnodeVT hnodeVT1).or (pgetD hadjBits2 (padd (pmul hnodeVT hm2) hnodeVT1)))
  have hPathsOk := hm.forall_lt
    (hinHv1.not.or (((hStartOk.and hEndOk).and hInAllT).and hStepAllT))
  let qPoly : Polynomial ℕ := (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X + 1)
  refine inNP_iff.mpr
    ⟨qPoly, _, ((hRootValid.and hTermCov).and hBudgetOk).and hPathsOk, fun I ↦ ?_⟩
  rcases I with ⟨⟨m, G'⟩, costMask, termMask, budget⟩
  simp only [mem_terminalSteinerSubgraphLanguage_iff, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Function.comp_apply]
  constructor
  · rintro ⟨H, hterms, hconn, hcost⟩
    classical
    rcases hconn.nonempty with ⟨⟨r, hr⟩⟩
    have hm_pos : 1 ≤ m := by have := r.isLt; omega
    let pathVert (v : Fin m) (t : ℕ) : ℕ :=
      if hv : v ∈ H then
        ((Classical.choice (hconn ⟨r, hr⟩ ⟨v, hv⟩)).bypass.getVert t).1.1
      else 0
    let hList : List ℕ := (List.finRange m).map fun v ↦ if v ∈ H then 1 else 0
    let pList : List ℕ := (List.finRange m).flatMap fun v ↦ (List.range m).map (pathVert v)
    let ts : List ℕ := hList ++ [r.1] ++ pList
    let cert : List Bool := ts.flatMap encodeUnaryNat
    have hts_len : ts.length = m + 1 + m * m := by
      simp only [ts, hList, pList, List.length_append, List.length_map, List.length_finRange,
        List.length_singleton]
      have hp_len :
          ((List.finRange m).flatMap fun v ↦ (List.range m).map (pathVert v)).length =
            m * m := by
        rw [List.length_flatMap]
        simp
      rw [hp_len]
    have hts_bound : ∀ x ∈ ts, x ≤ m := by
      intro x hx
      simp only [ts, hList, pList, List.mem_append, List.mem_map, List.mem_finRange,
        true_and, List.mem_singleton, List.mem_flatMap, List.mem_range] at hx
      rcases hx with (⟨v, rfl⟩ | rfl) | ⟨v, t, _, rfl⟩
      · split_ifs <;> omega
      · exact Nat.le_of_lt r.2
      · dsimp only [pathVert]
        split_ifs with hv
        · exact Nat.le_of_lt
            ((Classical.choice (hconn ⟨r, hr⟩ ⟨v, hv⟩)).bypass.getVert t).1.2
        · omega
    have hcert_len : cert.length ≤
        qPoly.eval (encodeTerminalSteiner ⟨⟨m, G'⟩, costMask, termMask, budget⟩).length := by
      have h1 : cert.length ≤ (m + 1 + m * m) * (m + 1) := by
        rw [← hts_len]
        exact length_flatMap_encodeUnaryNat_le hts_bound
      have hm_le_L : m ≤
          (encodeTerminalSteiner ⟨⟨m, G'⟩, costMask, termMask, budget⟩).length := by
        rw [length_encodeTerminalSteiner]; dsimp only; omega
      let L := (encodeTerminalSteiner ⟨⟨m, G'⟩, costMask, termMask, budget⟩).length
      have hpoly : qPoly.eval L = (L * L + L + 1) * (L + 1) := by
        simp [qPoly, pow_two]
      rw [hpoly]
      have h2 : m + 1 + m * m ≤ L * L + L + 1 := by nlinarith
      have h3 : m + 1 ≤ L + 1 := by omega
      exact h1.trans (Nat.mul_le_mul h2 h3)
    have htok_H : ∀ u : Fin m, nthUnaryToken cert u.1 = if u ∈ H then 1 else 0 := by
      intro u
      rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD]
      have hlt1 : u.1 < hList.length := by simp [hList, u.2]
      have hlt2 : u.1 < (hList ++ [r.1]).length := by simp [hList]
      rw [List.getElem?_append_left hlt2, List.getElem?_append_left hlt1]
      simp [hList, u.2]
    have htok_root : nthUnaryToken cert m = r.1 := by
      rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD]
      have hlen1 : hList.length = m := by simp [hList]
      have hlt2 : m < (hList ++ [r.1]).length := by simp [hList]
      rw [List.getElem?_append_left hlt2, List.getElem?_append_right (by omega)]
      simp [hlen1]
    have htok_path : ∀ (v : Fin m) (t : ℕ), t < m →
        nthUnaryToken cert (m + 1 + (v.1 * m + t)) = pathVert v t := by
      intro v t ht
      rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD]
      have hlen12 : (hList ++ [r.1]).length = m + 1 := by simp [hList]
      rw [List.getElem?_append_right (by omega)]
      rw [show m + 1 + (v.1 * m + t) - (hList ++ [r.1]).length = v.1 * m + t by omega]
      rw [getElem?_flatMap_const (m := m) (fun _ ↦ by simp) _ v.1 t ht]
      simp [v.2, ht]
    refine ⟨cert, hcert_len, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [htok_root]; exact r.2
    · have hr' : r ∈ H := hr
      rw [htok_root, htok_H r]; simp [hr']
    · intro v hv
      by_cases htm : ((List.finRange m).map termMask).getD v false = true
      · right
        have htm' : termMask ⟨v, hv⟩ = true := by
          simpa [List.getD_eq_getElem?_getD, hv] using htm
        have hvH : (⟨v, hv⟩ : Fin m) ∈ H := hterms ⟨v, hv⟩ htm'
        rw [htok_H ⟨v, hv⟩]; simp [hvH]
      · left; exact Bool.eq_false_iff.mpr htm
    · have hflt : (List.range m).filter
          (fun v ↦ decide (nthUnaryToken cert v = 1) &&
            ((List.finRange m).map costMask).getD v false) =
          (List.range m).filter
            (fun v ↦ if hv : v < m then decide (⟨v, hv⟩ ∈ H) && costMask ⟨v, hv⟩ else false) := by
        refine List.filter_congr fun v hv_mem ↦ ?_
        have hv : v < m := List.mem_range.mp hv_mem
        simp [hv, htok_H ⟨v, hv⟩, List.getD_eq_getElem?_getD]
      rw [hflt, count_range_finset_filter m (fun u ↦ decide (u ∈ H) && costMask u)]
      have hfeq :
          (Finset.univ.filter fun u : Fin m ↦ (decide (u ∈ H) && costMask u) = true) =
            H.filter (fun u ↦ costMask u = true) := by
        ext u; simp
      rw [hfeq]; exact hcost
    · intro v hv
      by_cases hvH : (⟨v, hv⟩ : Fin m) ∈ H
      · right
        let W := (Classical.choice (hconn ⟨r, hr⟩ ⟨⟨v, hv⟩, hvH⟩)).bypass
        have hW_path : W.IsPath := SimpleGraph.Walk.bypass_isPath _
        have hW_len : W.length ≤ m - 1 := by
          have hnodup : W.support.Nodup := hW_path.support_nodup
          have hcard_le : W.support.length ≤ Fintype.card (H : Set (Fin m)) := by
            rw [← List.toFinset_card_of_nodup hnodup]
            exact Finset.card_le_univ _
          have hH_le : Fintype.card (H : Set (Fin m)) ≤ m :=
            (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m)
          have hsupp : W.support.length = W.length + 1 := W.length_support
          omega
        refine ⟨⟨⟨?_, ?_⟩, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
        · rw [show m + 1 + v * m = m + 1 + ((⟨v, hv⟩ : Fin m).1 * m + 0) by simp,
            htok_path ⟨v, hv⟩ 0 (by omega), htok_root]
          simp [pathVert, hvH]
        · rw [htok_path ⟨v, hv⟩ (m - 1) (by omega)]
          simp only [pathVert, hvH, ↓reduceDIte]
          change (W.getVert (m - 1)).1.1 = v
          rw [W.getVert_of_length_le hW_len]
        · rw [htok_path ⟨v, hv⟩ t ht]
          simp only [pathVert, hvH, ↓reduceDIte]
          change (W.getVert t).1.1 < m ∧ nthUnaryToken cert (W.getVert t).1.1 = 1
          refine ⟨(W.getVert t).1.2, ?_⟩
          have hwH : (W.getVert t).1 ∈ H := (W.getVert t).2
          rw [htok_H (W.getVert t).1]; simp [hwH]
        · rw [htok_path ⟨v, hv⟩ t (by omega), htok_path ⟨v, hv⟩ (t + 1) (by omega)]
          simp only [pathVert, hvH, ↓reduceDIte]
          change (W.getVert t).1.1 = (W.getVert (t + 1)).1.1 ∨ _
          by_cases hlt_W : t < W.length
          · right
            have hadj_W : (G'.induce (H : Set (Fin m))).Adj
                (W.getVert t) (W.getVert (t + 1)) := W.adj_getVert_succ hlt_W
            have hent :=
              encodeFinGraph_getD_entry ⟨m, G'⟩ (W.getVert t).1 (W.getVert (t + 1)).1
            change (SimpleGraph.encodeFinGraph ⟨m, G'⟩).getD _ false = _ at hent
            rw [hent]
            exact decide_eq_true hadj_W
          · left
            rw [W.getVert_of_length_le (by omega), W.getVert_of_length_le (by omega)]
      · left
        rw [htok_H ⟨v, hv⟩]; simp [hvH]
  · rintro ⟨cert, _, ⟨⟨⟨hroot_lt, hroot_in⟩, hterm_ok⟩, hbudget_ok⟩, hpaths_ok⟩
    let H : Finset (Fin m) := Finset.univ.filter fun u ↦ nthUnaryToken cert u.1 = 1
    let r : Fin m := ⟨nthUnaryToken cert m, hroot_lt⟩
    have hrH : r ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_in⟩
    have hm_pos : 1 ≤ m := by omega
    have hterms : ∀ v : Fin m, termMask v = true → v ∈ H := by
      intro v hv_term
      have hbit : ((List.finRange m).map termMask).getD v.1 false = true := by
        simpa [List.getD_eq_getElem?_getD, v.2] using hv_term
      rcases hterm_ok v.1 v.2 with hfalse | hin
      · exact Bool.noConfusion (hfalse.symm.trans hbit)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩
    have hcost : (H.filter fun v ↦ costMask v = true).card ≤ budget := by
      have hflt : (List.range m).filter
          (fun v ↦ decide (nthUnaryToken cert v = 1) &&
            ((List.finRange m).map costMask).getD v false) =
          (List.range m).filter
            (fun v ↦ if hv : v < m then decide (⟨v, hv⟩ ∈ H) && costMask ⟨v, hv⟩ else false) := by
        refine List.filter_congr fun v hv_mem ↦ ?_
        have hv : v < m := List.mem_range.mp hv_mem
        simp [H, hv, List.getD_eq_getElem?_getD]
      rw [hflt, count_range_finset_filter m (fun u ↦ decide (u ∈ H) && costMask u)] at hbudget_ok
      have hfeq :
          (Finset.univ.filter fun u : Fin m ↦ (decide (u ∈ H) && costMask u) = true) =
            H.filter (fun u ↦ costMask u = true) := by
        ext u; simp
      rwa [hfeq] at hbudget_ok
    have hconn : (G'.induce (H : Set (Fin m))).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨r, hrH⟩, fun ⟨v, hv⟩ ↦ ?_⟩
      have hv_tok : nthUnaryToken cert v.1 = 1 := (Finset.mem_filter.mp hv).2
      rcases hpaths_ok v.1 v.2 with
          hfalse | ⟨⟨⟨hstart, hend⟩, hin_all⟩, hstep_all⟩
      · simp [hv_tok] at hfalse
      · have hreach_t : ∀ t : ℕ, (ht : t < m) →
            (G'.induce (H : Set (Fin m))).Reachable ⟨r, hrH⟩
              ⟨⟨nthUnaryToken cert (m + 1 + (v.1 * m + t)), (hin_all t ht).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hin_all t ht).2⟩⟩ := by
          intro t
          induction t with
          | zero =>
            intro ht
            have heq :
                (⟨⟨nthUnaryToken cert (m + 1 + (v.1 * m + 0)), (hin_all 0 ht).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hin_all 0 ht).2⟩⟩ :
                  (H : Set (Fin m))) = ⟨r, hrH⟩ := by
              apply Subtype.ext; apply Fin.ext
              simpa using hstart
            rw [heq]
          | succ t ih =>
            intro ht1
            have ht : t < m := by omega
            have hprev := ih ht
            rcases hstep_all t (by omega) with heq_step | hadj_bit
            · convert hprev using 1
              apply Subtype.ext; apply Fin.ext
              exact heq_step.symm
            · let ut : Fin m :=
                ⟨nthUnaryToken cert (m + 1 + (v.1 * m + t)), (hin_all t ht).1⟩
              let ut1 : Fin m :=
                ⟨nthUnaryToken cert (m + 1 + (v.1 * m + (t + 1))), (hin_all (t + 1) ht1).1⟩
              have hent := encodeFinGraph_getD_entry ⟨m, G'⟩ ut ut1
              change (SimpleGraph.encodeFinGraph ⟨m, G'⟩).getD _ false = _ at hent
              rw [hent] at hadj_bit
              let _ := Classical.decRel G'.Adj
              have hadj_G : G'.Adj ut ut1 := of_decide_eq_true hadj_bit
              have hadj_ind : (G'.induce (H : Set (Fin m))).Adj
                  ⟨ut, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hin_all t ht).2⟩⟩
                  ⟨ut1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hin_all (t + 1) ht1).2⟩⟩ :=
                hadj_G
              exact hprev.trans hadj_ind.reachable
        have hend_reach := hreach_t (m - 1) (by omega)
        convert hend_reach using 1
        apply Subtype.ext; apply Fin.ext
        exact hend.symm
    exact ⟨H, hterms, hconn, hcost⟩

end Papers.arxiv_2410_16231
