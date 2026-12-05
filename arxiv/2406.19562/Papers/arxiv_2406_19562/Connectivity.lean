module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Graph Connectivity and Connected Independent Set

This module develops polynomial-time BFS reachability and connectivity testing for finite graphs,
together with the $\mathrm{NP}$-completeness of Connected Independent Set
(`connectedIndependentSetLanguage`), under standard Lean axioms:

1. **Polynomial-time BFS reachability and graph connectivity**: `bfsStep`, `bfsReach`,
   `bfsReach_getD_eq_true_iff`, `computableInPolyTime_bfsStep`, `computableInPolyTime_bfsReach`,
   `computableInPolyTime_isConnectedFinGraph`, and `inP_connectedFinGraph`.
2. **Connected Independent Set**: `connectedIndependentSetLanguage`,
   `connectedIndependentSetLanguage_inNP`, `addUniversalVertex`, `connected_addUniversalVertex`,
   `independentSetToConnected`, `polyTimeManyOneReducible_independentSet_connectedIndependentSet`,
   `connectedIndependentSetLanguage_isNPHard`, and `connectedIndependentSetLanguage_isNPComplete`.

## Main declarations

- `Papers.arxiv_2406_19562.bfsStep`, `Papers.arxiv_2406_19562.bfsReach`,
  `Papers.arxiv_2406_19562.bfsReach_getD_eq_true_iff`,
  `Papers.arxiv_2406_19562.computableInPolyTime_bfsReach`,
  `Papers.arxiv_2406_19562.computableInPolyTime_isConnectedFinGraph`,
  `Papers.arxiv_2406_19562.inP_connectedFinGraph`
- `Papers.arxiv_2406_19562.connectedIndependentSetLanguage`,
  `Papers.arxiv_2406_19562.connectedIndependentSetLanguage_inNP`,
  `Papers.arxiv_2406_19562.addUniversalVertex`,
  `Papers.arxiv_2406_19562.connected_addUniversalVertex`,
  `Papers.arxiv_2406_19562.independentSetToConnected`,
  `Papers.arxiv_2406_19562.polyTimeManyOneReducible_independentSet_connectedIndependentSet`,
  `Papers.arxiv_2406_19562.connectedIndependentSetLanguage_isNPHard`,
  `Papers.arxiv_2406_19562.connectedIndependentSetLanguage_isNPComplete`

## Source correspondence

Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`), Section 2.1
(`subsec:complexity`, lines 443–483, Proposition `prop:IS`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

open Computability

/-! ### Local Combinators and Graph Encoding Helpers -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

end LocalCombinators

/-- Transfer `ComputableInPolyTime` along a target re-encoding agreement `ec ∘ f = eb ∘ g`. -/
lemma computableInPolyTime_of_encode_eq_gen {α β γ αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List βΓ} {f : α → γ} {g : α → β}
    (hg : ComputableInPolyTime ea eb g) (heq : ∀ x, ec (f x) = eb (g x)) :
    ComputableInPolyTime ea ec f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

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

/-- Adjacency bit extraction at `(i, j)` from `SimpleGraph.encodeFinGraph G`. -/
lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

/-- Equivalence between filtering `List.range n` and `Finset.univ : Finset (Fin n)`. -/
lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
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

/-- Rewriting `(List.finRange n).flatMap f` as `(List.range n).flatMap g`. -/
lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

/-- Rewriting `(List.finRange n).map f` as `(List.range n).map g`. -/
lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

/-- Exposing the raw bit-string of `SimpleGraph.encodeFinGraph` in polynomial time. -/
theorem computableInPolyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting the vertex count `G.1` from `SimpleGraph.encodeFinGraph G` in polynomial time. -/
theorem computableInPolyTime_finGraph_numVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-! ### 1. Polynomial-Time BFS Reachability and Graph Connectivity -/

section Connectivity

/-- One step of Boolean BFS expansion on a finite graph `G`, marking vertices already in `L` or
adjacent to a vertex marked in `L`. -/
noncomputable def bfsStep (G : SimpleGraph.FinGraph) (L : List Bool) : List Bool :=
  (List.range G.1).map fun v ↦
    L.getD v false || (List.range G.1).any fun u ↦
      L.getD u false && (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false

theorem bfsStep_def (G : SimpleGraph.FinGraph) (L : List Bool) :
    bfsStep G L =
      (List.range G.1).map fun v ↦
        L.getD v false || (List.range G.1).any fun u ↦
          L.getD u false && (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false := rfl

@[simp, grind =]
theorem length_bfsStep (G : SimpleGraph.FinGraph) (L : List Bool) :
    (bfsStep G L).length = G.1 := by
  simp [bfsStep_def]

/-- `k` rounds of BFS expansion on `G` starting from the Boolean mask `init`. -/
noncomputable def bfsReach (G : SimpleGraph.FinGraph) (init : List Bool) : ℕ → List Bool
  | 0 => init
  | k + 1 => bfsStep G (bfsReach G init k)

theorem bfsReach_def (G : SimpleGraph.FinGraph) (init : List Bool) (k : ℕ) :
    bfsReach G init k = match k with | 0 => init | m + 1 => bfsStep G (bfsReach G init m) := by
  cases k <;> rfl

@[simp, grind =]
theorem bfsReach_zero (G : SimpleGraph.FinGraph) (init : List Bool) :
    bfsReach G init 0 = init := rfl

@[simp, grind =]
theorem bfsReach_succ (G : SimpleGraph.FinGraph) (init : List Bool) (k : ℕ) :
    bfsReach G init (k + 1) = bfsStep G (bfsReach G init k) := rfl

private lemma bfsReach_eq_iterUnary {α : Type} (fG : α → SimpleGraph.FinGraph)
    (finit : α → List Bool) (x : α) (k : ℕ) :
    bfsReach (fG x) (finit x) k =
      iterUnary (fun p : (α × ℕ) × List Bool ↦ bfsStep (fG p.1.1) p.2) finit x k := by
  induction k with
  | zero => rw [bfsReach_zero, iterUnary_zero]
  | succ k ih => rw [bfsReach_succ, iterUnary_succ, ih]

private lemma bfsStep_getD_eq_true_iff (G : SimpleGraph.FinGraph) (L : List Bool)
    (v : Fin G.1) :
    (bfsStep G L).getD v.1 false = true ↔
      L.getD v.1 false = true ∨ ∃ u : Fin G.1, L.getD u.1 false = true ∧ G.2.Adj u v := by
  rw [bfsStep_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range v.2]
  simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true]
  constructor
  · rintro (hv | ⟨u, hu, hLu, hadj⟩)
    · exact Or.inl hv
    · refine Or.inr ⟨⟨u, hu⟩, hLu, ?_⟩
      have hbit := encodeFinGraph_getD_entry G ⟨u, hu⟩ v
      change (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v.1) false = _ at hbit
      rw [hbit] at hadj
      let _ := Classical.decRel G.2.Adj
      exact of_decide_eq_true hadj
  · rintro (hv | ⟨u, hLu, hadj⟩)
    · exact Or.inl hv
    · refine Or.inr ⟨u.1, u.2, hLu, ?_⟩
      have hbit := encodeFinGraph_getD_entry G u v
      change (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false = _ at hbit
      let _ := Classical.decRel G.2.Adj
      rw [hbit]
      exact decide_eq_true hadj

private lemma bfsReach_getD_of_walk (G : SimpleGraph.FinGraph) (w : List Bool) :
    ∀ (k : ℕ) {u v : Fin G.1} (p : G.2.Walk u v),
      w.getD u.1 false = true → p.length ≤ k →
      (bfsReach G w k).getD v.1 false = true
  | 0, u, v, p, hu, hp => by
    have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
    obtain rfl : u = v := SimpleGraph.Walk.eq_of_length_eq_zero h0
    simpa [bfsReach_zero] using hu
  | k + 1, u, v, p, hu, hp => by
    rw [bfsReach_succ, bfsStep_getD_eq_true_iff]
    rcases Nat.lt_or_eq_of_le hp with hlt | hlen
    · exact Or.inl (bfsReach_getD_of_walk G w k p hu (Nat.lt_succ_iff.mp hlt))
    · have hnotnil : ¬p.reverse.Nil :=
        SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by simp [hlen])
      let x := p.reverse.snd
      have hx_adj : G.2.Adj x v := (p.reverse.adj_snd hnotnil).symm
      let q := p.reverse.tail
      have hq_len : q.reverse.length = k := by
        simp only [q, SimpleGraph.Walk.length_reverse]
        have htail : p.reverse.tail.length + 1 = p.reverse.length :=
          SimpleGraph.Walk.length_tail_add_one hnotnil
        rw [SimpleGraph.Walk.length_reverse, hlen] at htail
        omega
      refine Or.inr ⟨x, ?_, hx_adj⟩
      exact bfsReach_getD_of_walk G w k q.reverse hu (le_of_eq hq_len)

/-- After `G.1` BFS iterations from `w`, bit `v` is `true` iff `v` is reachable in `G` from
some vertex `u` whose bit in `w` is `true`. -/
theorem bfsReach_getD_eq_true_iff (G : SimpleGraph.FinGraph) (w : List Bool) (v : Fin G.1) :
    (bfsReach G w G.1).getD v.1 false = true ↔
      ∃ u : Fin G.1, w.getD u.1 false = true ∧ G.2.Reachable u v := by
  constructor
  · have hfwd : ∀ k (x : Fin G.1), (bfsReach G w k).getD x.1 false = true →
        ∃ u : Fin G.1, w.getD u.1 false = true ∧ G.2.Reachable u x := by
      intro k
      induction k with
      | zero =>
        intro x hx
        rw [bfsReach_zero] at hx
        exact ⟨x, hx, .refl x⟩
      | succ k ih =>
        intro x hx
        rw [bfsReach_succ, bfsStep_getD_eq_true_iff] at hx
        rcases hx with hx | ⟨y, hy, hadj⟩
        · exact ih x hx
        · obtain ⟨u, hu, hru⟩ := ih y hy
          exact ⟨u, hu, hru.trans hadj.reachable⟩
    exact hfwd G.1 v
  · rintro ⟨u, hu, hr⟩
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have hlen : p.length ≤ G.1 := by
      have hcard : p.support.length ≤ Fintype.card (Fin G.1) := hp.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
      omega
    exact bfsReach_getD_of_walk G w G.1 p hu hlen

/-- Single BFS expansion step `bfsStep` is computable in polynomial time. -/
theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ bfsStep p.1 p.2) := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraph_numVertices
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp computableInPolyTime_finGraph_bits
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn0
  have hL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hinner := (pgetD hL2 hu2).and (pgetD hbits2 (padd (pmul hu2 hn2) hv2))
  have hany := (pfst.comp hn0).exists_lt hinner
  have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hbit := (pgetD hL1 psnd).or hany
  exact (hn0.build_bool_list hbit).of_eq fun ⟨G, L⟩ ↦ rfl

/-- Bounded BFS reachability `fun x ↦ bfsReach (fG x) (finit x) (fbound x)` is computable in
polynomial time whenever `fG`, `finit`, and `fbound` are. -/
theorem computableInPolyTime_bfsReach {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fG : α → SimpleGraph.FinGraph} {finit : α → List Bool} {fbound : α → ℕ}
    (hG : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fG)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) finit)
    (hbound : ComputableInPolyTime ea unaryUnit fbound) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ bfsReach (fG x) (finit x) (fbound x)) := by
  let enc := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hstep : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : (α × ℕ) × List Bool ↦ bfsStep (fG p.1.1) p.2) :=
    (((pfst.comp pfst).comp hG).prodMk psnd).comp computableInPolyTime_bfsStep
  rcases hinit.exists_output_length_poly with ⟨Bi, hBi⟩
  rcases (hG.comp computableInPolyTime_finGraph_numVertices).exists_output_length_poly
    with ⟨Bn, hBn⟩
  have hiter := hbound.iterate_unary hinit hstep (Bi + Bn) fun x j _ ↦ by
    rw [← bfsReach_eq_iterUnary]
    cases j with
    | zero =>
      rw [bfsReach_zero, Polynomial.eval_add]
      have hi : (finit x).length ≤ Bi.eval (ea x).length := by simpa using hBi x
      exact hi.trans (Nat.le_add_right _ _)
    | succ k =>
      rw [bfsReach_succ, length_bfsStep, Polynomial.eval_add]
      have hn : (fG x).1 ≤ Bn.eval (ea x).length := by
        simpa [length_unaryUnit] using hBn x
      exact hn.trans (Nat.le_add_left _ _)
  exact hiter.of_eq fun x ↦ (bfsReach_eq_iterUnary fG finit x (fbound x)).symm

private lemma connected_finGraph_iff_bfsReach (G : SimpleGraph.FinGraph) :
    G.2.Connected ↔
      0 < G.1 ∧ ∀ v : Fin G.1,
        (bfsReach G ((List.range G.1).map (fun i ↦ decide (i = 0))) G.1).getD v.1 false =
          true := by
  let init : List Bool := (List.range G.1).map (fun i ↦ decide (i = 0))
  have hinit_iff : ∀ u : Fin G.1, init.getD u.1 false = true ↔ u.1 = 0 := by
    intro u
    simp [init, List.getD_eq_getElem?_getD, u.2]
  constructor
  · intro hconn
    have hne : Nonempty (Fin G.1) := hconn.nonempty
    have hpos : 0 < G.1 := Fin.pos hne.some
    refine ⟨hpos, fun v ↦ (bfsReach_getD_eq_true_iff G init v).mpr ?_⟩
    exact ⟨⟨0, hpos⟩, (hinit_iff ⟨0, hpos⟩).mpr rfl, hconn ⟨0, hpos⟩ v⟩
  · rintro ⟨hpos, hreach⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, hpos⟩, fun v ↦ ?_⟩
    obtain ⟨u, hu_init, hur⟩ := (bfsReach_getD_eq_true_iff G init v).mp (hreach v)
    have hu0 : u = ⟨0, hpos⟩ := Fin.ext ((hinit_iff u).mp hu_init)
    exact hu0 ▸ hur

/-- Deciding connectivity of a finite simple graph `G : SimpleGraph.FinGraph` is computable in
polynomial time under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_isConnectedFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph Computability.encodeBool
      (fun G ↦ let _ := Classical.dec G.2.Connected; decide G.2.Connected) := by
  have hpos : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool
      (fun G : SimpleGraph.FinGraph ↦ decide (0 < G.1)) :=
    ((pconst 0).prodMk computableInPolyTime_finGraph_numVertices).comp computableInPolyTime_lt_unary
  have hinit : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun G : SimpleGraph.FinGraph ↦ (List.range G.1).map (fun i ↦ decide (i = 0))) :=
    computableInPolyTime_finGraph_numVertices.build_bool_list
      ((psnd.prodMk (pconst 0)).comp computableInPolyTime_eq_unary)
  have hreach := computableInPolyTime_bfsReach
    (computableInPolyTime_id SimpleGraph.encodeFinGraph) hinit
    computableInPolyTime_finGraph_numVertices
  have hall := computableInPolyTime_finGraph_numVertices.forall_lt (pgetD (pfst.comp hreach) psnd)
  refine (hpos.and hall).of_eq fun G ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rw [connected_finGraph_iff_bfsReach G]
  exact ⟨fun ⟨hp, hv⟩ ↦ ⟨hp, fun v ↦ hv v.1 v.2⟩,
    fun ⟨hp, hv⟩ ↦ ⟨hp, fun v hvlt ↦ hv ⟨v, hvlt⟩⟩⟩

/-- Recognizing connected finite simple graphs belongs to `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_connectedFinGraph :
    InP SimpleGraph.encodeFinGraph {G : SimpleGraph.FinGraph | G.2.Connected} := by
  refine inP_iff.mpr ⟨fun G ↦ let _ := Classical.dec G.2.Connected; decide G.2.Connected,
    fun G ↦ ?_, computableInPolyTime_isConnectedFinGraph⟩
  let _ := Classical.dec G.2.Connected
  simp

end Connectivity

/-! ### 2. Connected Independent Set -/

section ConnectedIndependentSet

/-- The Connected Independent Set decision language: pairs `(G, k)` where `G` is connected and
contains an independent set of cardinality `k`. -/
def connectedIndependentSetLanguage : Set IndependentSetInstance :=
  {I | I.1.2.Connected ∧ I ∈ independentSetLanguage}

theorem connectedIndependentSetLanguage_def :
    connectedIndependentSetLanguage =
      {I : IndependentSetInstance | I.1.2.Connected ∧ I ∈ independentSetLanguage} := rfl

@[simp, grind =]
theorem mem_connectedIndependentSetLanguage_iff {I : IndependentSetInstance} :
    I ∈ connectedIndependentSetLanguage ↔ I.1.2.Connected ∧ I ∈ independentSetLanguage :=
  Iff.rfl

/-- `connectedIndependentSetLanguage` belongs to `InNP encodeIndependentSet`. -/
theorem connectedIndependentSetLanguage_inNP :
    InNP encodeIndependentSet connectedIndependentSetLanguage := by
  have hP : InP encodeIndependentSet {I : IndependentSetInstance | I.1.2.Connected} := by
    refine inP_iff.mpr
      ⟨fun I ↦ let _ := Classical.dec I.1.2.Connected; decide I.1.2.Connected, fun I ↦ ?_,
        computableInPolyTime_graph_independentSet.comp computableInPolyTime_isConnectedFinGraph⟩
    let _ := Classical.dec I.1.2.Connected
    simp
  have hinter := independentSetLanguage_inNP.inter_inP hP
  convert hinter using 1
  ext I
  simp [Set.mem_inter_iff, and_comm]

/-- Adjoining a universal vertex `Fin.last n` adjacent to all vertices of `G : SimpleGraph (Fin n)`.
-/
def addUniversalVertex {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    if hu : u.1 < n then
      if hv : v.1 < n then G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else True
    else
      v.1 < n
  symm := ⟨by
    intro u v h
    by_cases hu : u.1 < n <;> by_cases hv : v.1 < n <;>
      simp only [hu, hv, ↓reduceDIte] at h ⊢
    exact h.symm⟩
  loopless := ⟨by
    intro u h
    by_cases hu : u.1 < n <;> simp only [hu, ↓reduceDIte] at h
    exact G.loopless.irrefl _ h⟩

theorem addUniversalVertex_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin (n + 1)) :
    (addUniversalVertex G).Adj u v ↔
      if hu : u.1 < n then
        if hv : v.1 < n then G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else True
      else
        v.1 < n := Iff.rfl

@[simp, grind =]
theorem addUniversalVertex_adj_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (addUniversalVertex G).Adj u.castSucc v.castSucc ↔ G.Adj u v := by
  rw [addUniversalVertex_adj_iff]
  simp [u.2, v.2]

@[simp]
theorem addUniversalVertex_adj_last_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (addUniversalVertex G).Adj (Fin.last n) u.castSucc := by
  rw [addUniversalVertex_adj_iff]
  simp [u.2]

/-- Adjoining a universal vertex makes any finite graph connected. -/
theorem connected_addUniversalVertex {n : ℕ} (G : SimpleGraph (Fin n)) :
    (addUniversalVertex G).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Fin.last n, fun v ↦ ?_⟩
  by_cases hv : v.1 < n
  · have hcast : (⟨v.1, hv⟩ : Fin n).castSucc = v := Fin.ext rfl
    exact hcast ▸ (addUniversalVertex_adj_last_castSucc G ⟨v.1, hv⟩).reachable
  · have hlast : v = Fin.last n := Fin.ext (by simp; omega)
    subst hlast
    exact .refl _

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`connectedIndependentSetLanguage`, adjoining a universal vertex when `2 ≤ I.2` and routing
degenerate `k ≤ 1` inputs to constant small connected instances. -/
def independentSetToConnected (I : IndependentSetInstance) : IndependentSetInstance :=
  if I.2 = 0 then (⟨1, ⊥⟩, 0)
  else if I.2 = 1 ∧ I.1.1 = 0 then (⟨1, ⊥⟩, 2)
  else if I.2 = 1 then (⟨1, ⊥⟩, 1)
  else (⟨I.1.1 + 1, addUniversalVertex I.1.2⟩, I.2)

theorem independentSetToConnected_def (I : IndependentSetInstance) :
    independentSetToConnected I =
      (if I.2 = 0 then (⟨1, ⊥⟩, 0)
       else if I.2 = 1 ∧ I.1.1 = 0 then (⟨1, ⊥⟩, 2)
       else if I.2 = 1 then (⟨1, ⊥⟩, 1)
       else (⟨I.1.1 + 1, addUniversalVertex I.1.2⟩, I.2)) := rfl

private lemma connected_bot_fin1 : (⊥ : SimpleGraph (Fin 1)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨0, fun v ↦ by rw [Fin.eq_zero v]⟩

private lemma k1_zero_mem :
    ((⟨1, ⊥⟩, 0) : IndependentSetInstance) ∈ connectedIndependentSetLanguage :=
  ⟨connected_bot_fin1, zero_mem_independentSetLanguage ⟨1, ⊥⟩⟩

private lemma k1_one_mem :
    ((⟨1, ⊥⟩, 1) : IndependentSetInstance) ∈ connectedIndependentSetLanguage :=
  ⟨connected_bot_fin1, ⟨{0}, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩

private lemma k1_two_not_mem :
    ((⟨1, ⊥⟩, 2) : IndependentSetInstance) ∉ connectedIndependentSetLanguage := by
  rintro ⟨_, h⟩
  rw [mem_independentSetLanguage_iff] at h
  rcases h with ⟨s, hs⟩
  have hle : s.card ≤ 1 := by simpa using Finset.card_le_univ s
  have hcard : s.card = 2 := hs.card_eq
  omega

/-- Exact correctness of `independentSetToConnected`. -/
theorem independentSetToConnected_mem_iff (I : IndependentSetInstance) :
    independentSetToConnected I ∈ connectedIndependentSetLanguage ↔ I ∈ independentSetLanguage := by
  rw [independentSetToConnected_def]
  by_cases hk0 : I.2 = 0
  · rw [ite_eq_left hk0]
    refine iff_of_true k1_zero_mem ?_
    rw [show I = (I.1, 0) from Prod.ext rfl hk0]
    exact zero_mem_independentSetLanguage I.1
  · rw [ite_eq_right hk0]
    by_cases hk1n0 : I.2 = 1 ∧ I.1.1 = 0
    · rw [ite_eq_left hk1n0]
      refine iff_of_false k1_two_not_mem ?_
      rw [mem_independentSetLanguage_iff]
      rintro ⟨s, hs⟩
      have hcard : s.card = 1 := hk1n0.1 ▸ hs.card_eq
      have hle : s.card ≤ 0 := by simpa [hk1n0.2] using Finset.card_le_univ s
      omega
    · rw [ite_eq_right hk1n0]
      by_cases hk1 : I.2 = 1
      · rw [ite_eq_left hk1]
        have hn_pos : 0 < I.1.1 := Nat.pos_of_ne_zero fun hn0 ↦ hk1n0 ⟨hk1, hn0⟩
        refine iff_of_true k1_one_mem ?_
        rw [mem_independentSetLanguage_iff, hk1]
        exact ⟨{⟨0, hn_pos⟩}, by simp [SimpleGraph.isNIndepSet_iff]⟩
      · rw [ite_eq_right hk1]
        rw [mem_connectedIndependentSetLanguage_iff, mem_independentSetLanguage_iff,
          mem_independentSetLanguage_iff]
        refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨connected_addUniversalVertex I.1.2, ?_⟩⟩
        · rcases h with ⟨s, hs⟩
          dsimp only at s hs
          have hge2 : 2 ≤ s.card := by have := hs.card_eq; omega
          have hlast_not : Fin.last I.1.1 ∉ s := by
            intro hlast
            obtain ⟨v, hvs, hvne⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) (Fin.last I.1.1)
            have hvlt : v.1 < I.1.1 := by
              have hlt : v.1 < I.1.1 + 1 := v.2
              have hv_ne : v.1 ≠ I.1.1 := fun heq ↦ hvne (Fin.ext (by simp [heq]))
              omega
            have hadj : (addUniversalVertex I.1.2).Adj (Fin.last I.1.1) v := by
              have hcast : (⟨v.1, hvlt⟩ : Fin I.1.1).castSucc = v := Fin.ext rfl
              exact hcast ▸ addUniversalVertex_adj_last_castSucc I.1.2 ⟨v.1, hvlt⟩
            exact hs.isIndepSet hlast hvs hvne.symm hadj
          let t : Finset (Fin I.1.1) := Finset.univ.filter fun u : Fin I.1.1 ↦ u.castSucc ∈ s
          have himg : t.map Fin.castSuccEmb = s := by
            ext v
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.castSuccEmb_apply, t]
            refine ⟨?_, fun hvs ↦ ?_⟩
            · rintro ⟨u, hu, rfl⟩; exact hu
            · have hvlt : v.1 < I.1.1 := by
                have hlt : v.1 < I.1.1 + 1 := v.2
                have hv_last : (Fin.last I.1.1).1 = I.1.1 := Fin.val_last I.1.1
                by_contra hge
                have hveq : v = Fin.last I.1.1 := Fin.ext (by rw [hv_last]; omega)
                exact hlast_not (hveq ▸ hvs)
              exact ⟨⟨v.1, hvlt⟩, hvs, Fin.ext rfl⟩
          refine ⟨t, ⟨fun u₁ hu₁ u₂ hu₂ hne hadj ↦ ?_, ?_⟩⟩
          · simp only [Finset.mem_coe, t, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
            have hne' : u₁.castSucc ≠ u₂.castSucc := fun heq ↦ hne (Fin.castSucc_injective _ heq)
            exact hs.isIndepSet hu₁ hu₂ hne'
              ((addUniversalVertex_adj_castSucc I.1.2 u₁ u₂).mpr hadj)
          · rw [← Finset.card_map Fin.castSuccEmb, himg, hs.card_eq]
        · rcases h with ⟨s, hs⟩
          refine ⟨s.map Fin.castSuccEmb, ⟨fun u₁ hu₁ u₂ hu₂ hne hadj ↦ ?_, ?_⟩⟩
          · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
              Fin.castSuccEmb_apply] at hu₁ hu₂
            rcases hu₁ with ⟨v₁, hv₁, rfl⟩
            rcases hu₂ with ⟨v₂, hv₂, rfl⟩
            have hne' : v₁ ≠ v₂ := fun heq ↦ hne (congrArg Fin.castSucc heq)
            exact hs.isIndepSet hv₁ hv₂ hne' ((addUniversalVertex_adj_castSucc I.1.2 v₁ v₂).mp hadj)
          · rw [Finset.card_map, hs.card_eq]

/-- `independentSetToConnected` is computable in polynomial time under `encodeIndependentSet`. -/
theorem computableInPolyTime_independentSetToConnected :
    ComputableInPolyTime encodeIndependentSet encodeIndependentSet independentSetToConnected := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hk0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.2) :=
    computableInPolyTime_target_independentSet
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((pfst.comp pfst).comp computableInPolyTime_graph_independentSet).comp
      computableInPolyTime_finGraph_bits
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn0
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hadj : ComputableInPolyTime enc2 encodeBool
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦
        decide (q.1.2 ≠ q.2) &&
          (if decide (q.1.2 < q.1.1.1.1) && decide (q.2 < q.1.1.1.1) then
            (SimpleGraph.encodeFinGraph q.1.1.1).getD (q.1.2 * q.1.1.1.1 + q.2) false
          else true)) :=
    (peq hu2 hv2).not.and
      (ComputableInPolyTime.ite ((plt hu2 hn2).and (plt hv2 hn2))
        (pgetD hbits2 (padd (pmul hu2 hn2) hv2)) (pconst true))
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : IndependentSetInstance × ℕ ↦ q.1.1.1 + 1) :=
    (pfst.comp hn0).comp computableInPolyTime_succ_unary
  have hrow := hn1.build_bool_list hadj
  have hbitsUniv := (hn0.comp computableInPolyTime_succ_unary).build_flatMap_bool hrow
  have huniv : ComputableInPolyTime encodeIndependentSet encodeIndependentSet
      (fun I ↦ (⟨I.1.1 + 1, addUniversalVertex I.1.2⟩, I.2)) := by
    rcases computableInPolyTime_iff.mp (hbitsUniv.prodMk hk0) with ⟨M⟩
    have hg : ComputableInPolyTime encodeIndependentSet
        (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
        (fun I ↦
          ((List.range (I.1.1 + 1)).flatMap fun u ↦
            (List.range (I.1.1 + 1)).map fun v ↦
              decide (u ≠ v) &&
                (if decide (u < I.1.1) && decide (v < I.1.1) then
                  (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false
                else true)).map Sum.inl ++
            (unaryUnit I.2).map Sum.inr) :=
      computableInPolyTime_iff.mpr
        ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
           time := M.time, outputsFun := fun I ↦ by
             simpa [encodeProdList_apply] using M.outputsFun I }⟩
    refine hg.of_encode_eq fun I ↦ ?_
    rw [encodeIndependentSet_apply]
    congr 2
    rw [SimpleGraph.encodeFinGraph_def]
    refine flatMap_finRange_eq_range (I.1.1 + 1) _ _ fun u ↦ ?_
    refine map_finRange_eq_range (I.1.1 + 1) _ _ fun v ↦ ?_
    classical
    apply Bool.eq_iff_iff.mpr
    by_cases huv : u = v
    · subst huv
      simp [SimpleGraph.irrefl]
    · have huv_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      simp only [decide_eq_true_eq]
      change (addUniversalVertex I.1.2).Adj u v ↔ _
      rw [addUniversalVertex_adj_iff]
      by_cases hu : u.1 < I.1.1 <;> by_cases hv : v.1 < I.1.1
      · simp only [hu, hv, ↓reduceDIte, huv_val, ne_eq, not_false_eq_true, decide_true,
          Bool.and_self, Bool.true_and]
        have hbit := encodeFinGraph_getD_entry I.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩
        change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = _ at hbit
        rw [hbit]
        simp
      · simp [hu, hv, huv_val]
      · simp [hu, hv, huv_val]
      · omega
  have hkEq0 := peq hk0 (pconst 0)
  have hkEq1n0 := (peq hk0 (pconst 1)).and (peq hn0 (pconst 0))
  have hkEq1 := peq hk0 (pconst 1)
  exact (ComputableInPolyTime.ite hkEq0 (pconst (⟨1, ⊥⟩, 0))
    (ComputableInPolyTime.ite hkEq1n0 (pconst (⟨1, ⊥⟩, 2))
      (ComputableInPolyTime.ite hkEq1 (pconst (⟨1, ⊥⟩, 1)) huniv))).of_eq fun I ↦ by
    rw [independentSetToConnected_def]
    simp only [decide_eq_true_eq, Bool.and_eq_true]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`connectedIndependentSetLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_connectedIndependentSet :
    PolyTimeManyOneReducible encodeIndependentSet encodeIndependentSet
      independentSetLanguage connectedIndependentSetLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToConnected, computableInPolyTime_independentSetToConnected,
      fun I ↦ (independentSetToConnected_mem_iff I).symm⟩

/-- `connectedIndependentSetLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeIndependentSet`. -/
theorem connectedIndependentSetLanguage_isNPHard :
    IsNPHard encodeIndependentSet connectedIndependentSetLanguage :=
  independentSetLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_independentSet_connectedIndependentSet

/-- Connected Independent Set (`connectedIndependentSetLanguage`) is unconditionally
$\mathrm{NP}$-complete under `encodeIndependentSet`. -/
theorem connectedIndependentSetLanguage_isNPComplete :
    IsNPComplete encodeIndependentSet connectedIndependentSetLanguage :=
  IsNPComplete.of_threeSAT_reducible connectedIndependentSetLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_connectedIndependentSet)

/-- Non-vacuity witness for `connectedIndependentSetLanguage`. -/
theorem exists_mem_and_not_mem_connectedIndependentSetLanguage :
    ∃ I₁ I₂ : IndependentSetInstance,
      I₁ ∈ connectedIndependentSetLanguage ∧ I₂ ∉ connectedIndependentSetLanguage :=
  ⟨(⟨1, ⊥⟩, 1), (⟨1, ⊥⟩, 2), k1_one_mem, k1_two_not_mem⟩

end ConnectedIndependentSet

end Papers.arxiv_2406_19562
