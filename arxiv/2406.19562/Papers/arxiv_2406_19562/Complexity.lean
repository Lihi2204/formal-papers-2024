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

public import Papers.arxiv_2406_19562.Basic
public import Papers.arxiv_2406_19562.Connectivity
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Computational Complexity of Pinnacle Set Problems

This module formalizes the $\mathrm{NP}$-completeness theorems of Section 2.1 ("Computational
complexity results") of Bozeman, Cheng, Harris, Lasinis, and Walker, *The Pinnacle Sets of a Graph*
(`arXiv:2406.19562`), building on `Papers.arxiv_2406_19562.Connectivity` under standard Lean
axioms:

1. **Pinnacle Set Size (`pinnacleSetSizeLanguage`)**: membership in
   `InNP encodeIndependentSet`, dominating independent set characterization
   (`mem_pinnacleSetSizeLanguage_iff_exists_indep_reachable`), polynomial-time reduction
   `connectedToPinnacleSetSize` from `connectedIndependentSetLanguage`,
   $\mathrm{NP}$-completeness (`pinnacleSetSizeLanguage_isNPComplete` and
   `pinnacleSetSize_subtype_isNPComplete` on the `1 ≤ k ≤ n` domain), and the Cook–Karp collapse
   criterion.
2. **Pinnacle Set Existence (`pinnacleSetExistenceLanguage`)**: canonical instance carrier
   `PinnacleSetExistenceInstance`, bit-string encoding `encodePinnacleSetExistence` with
   injectivity, membership in `InNP encodePinnacleSetExistence`, polynomial-time reduction
   `connectedToPinnacleSetExistence` from `connectedIndependentSetLanguage`, unconditional
   $\mathrm{NP}$-completeness (`pinnacleSetExistenceLanguage_isNPComplete`), and non-vacuity
   witnesses.

## Main declarations

- `Papers.arxiv_2406_19562.pinnacleSetSizeLanguage`,
  `Papers.arxiv_2406_19562.mem_pinnacleSetSizeLanguage_iff_exists_indep_reachable`,
  `Papers.arxiv_2406_19562.pinnacleSetSizeLanguage_inNP`,
  `Papers.arxiv_2406_19562.connectedToPinnacleSetSize`,
  `Papers.arxiv_2406_19562.pinnacleSetSizeLanguage_isNPHard`,
  `Papers.arxiv_2406_19562.pinnacleSetSizeLanguage_isNPComplete`,
  `Papers.arxiv_2406_19562.inP_pinnacleSetSizeLanguage_iff_eq`,
  `Papers.arxiv_2406_19562.pinnacleSetSize_subtype_isNPComplete`
- `Papers.arxiv_2406_19562.PinnacleSetExistenceInstance`,
  `Papers.arxiv_2406_19562.subsetToLabels`,
  `Papers.arxiv_2406_19562.encodePinnacleSetExistence`,
  `Papers.arxiv_2406_19562.encodePinnacleSetExistence_injective`,
  `Papers.arxiv_2406_19562.pinnacleSetExistenceLanguage`,
  `Papers.arxiv_2406_19562.pinnacleSetExistenceLanguage_inNP`,
  `Papers.arxiv_2406_19562.connectedToPinnacleSetExistence`,
  `Papers.arxiv_2406_19562.pinnacleSetExistenceLanguage_isNPHard`,
  `Papers.arxiv_2406_19562.pinnacleSetExistenceLanguage_isNPComplete`,
  `Papers.arxiv_2406_19562.inP_pinnacleSetExistenceLanguage_iff_eq`

## Source correspondence

Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`), Section 2.1
(`subsec:complexity`, lines 443–507, Theorem `thm:complexity`):
- Part 1 (`PinnacleSetSize`): `pinnacleSetSizeLanguage`, `pinnacleSetSizeLanguage_inNP`,
  `connectedToPinnacleSetSize`, `pinnacleSetSizeLanguage_isNPComplete`,
  `pinnacleSetSize_subtype_isNPComplete`.
- Part 2 (`PinnacleSetExistence`): `PinnacleSetExistenceInstance`, `encodePinnacleSetExistence`,
  `pinnacleSetExistenceLanguage`, `pinnacleSetExistenceLanguage_inNP`,
  `connectedToPinnacleSetExistence`, `pinnacleSetExistenceLanguage_isNPComplete`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

open Computability

/-! ### Local Combinators -/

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

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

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

end LocalCombinators

/-! ### 1. Pinnacle Set Size (`pinnacleSetSizeLanguage`) -/

section PinnacleSetSize

/-- The Pinnacle Set Size decision language: pairs `(G, k)` with `1 ≤ k ≤ G.1` such that `G`
admits a pinnacle set of size at least `k`. -/
def pinnacleSetSizeLanguage : Set IndependentSetInstance :=
  {I | 1 ≤ I.2 ∧ I.2 ≤ I.1.1 ∧ ∃ S : Finset ℕ, IsPinnacleSet I.1.2 S ∧ I.2 ≤ S.card}

theorem pinnacleSetSizeLanguage_def :
    pinnacleSetSizeLanguage =
      {I : IndependentSetInstance |
        1 ≤ I.2 ∧ I.2 ≤ I.1.1 ∧ ∃ S : Finset ℕ, IsPinnacleSet I.1.2 S ∧ I.2 ≤ S.card} := rfl

@[simp, grind =]
theorem mem_pinnacleSetSizeLanguage_iff {I : IndependentSetInstance} :
    I ∈ pinnacleSetSizeLanguage ↔
      1 ≤ I.2 ∧ I.2 ≤ I.1.1 ∧ ∃ S : Finset ℕ, IsPinnacleSet I.1.2 S ∧ I.2 ≤ S.card := Iff.rfl

private lemma exists_isPinnacle_reachable_fin {n : ℕ} (G : SimpleGraph (Fin n))
    (lam : VertexLabeling (Fin n)) (v : Fin n) :
    ∃ z : Fin n, IsPinnacle G lam z ∧ G.Reachable z v := by
  classical
  let comp : Finset (Fin n) := Finset.univ.filter (G.Reachable v)
  have hv_mem : v ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl v⟩
  obtain ⟨z, hz_mem, hz_max⟩ := comp.exists_max_image (labelVal lam) ⟨v, hv_mem⟩
  have hzv : G.Reachable v z := (Finset.mem_filter.mp hz_mem).2
  refine ⟨z, ?_, hzv.symm⟩
  rw [isPinnacle_def]
  intro w hadj
  have hw_mem : w ∈ comp :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzv.trans hadj.reachable⟩
  have hle : labelVal lam w ≤ labelVal lam z := hz_max w hw_mem
  have hne : labelVal lam w ≠ labelVal lam z :=
    fun heq ↦ (G.ne_of_adj hadj).symm (labelVal_injective lam heq)
  omega

/-- Characterization of `pinnacleSetSizeLanguage` via dominating independent sets: `(G, k)` admits
a pinnacle set of size at least `k` (`1 ≤ k ≤ n`) iff `G` has an independent set `S` of size at
least `k` from which every vertex of `G` is reachable. -/
theorem mem_pinnacleSetSizeLanguage_iff_exists_indep_reachable (I : IndependentSetInstance) :
    I ∈ pinnacleSetSizeLanguage ↔
      1 ≤ I.2 ∧ I.2 ≤ I.1.1 ∧
        ∃ S : Finset (Fin I.1.1),
          I.1.2.IsIndepSet (S : Set (Fin I.1.1)) ∧ I.2 ≤ S.card ∧
            ∀ v : Fin I.1.1, ∃ u ∈ S, I.1.2.Reachable u v := by
  rw [mem_pinnacleSetSizeLanguage_iff]
  constructor
  · rintro ⟨hk1, hkn, S, hS, hcard⟩
    rw [isPinnacleSet_iff] at hS
    rcases hS with ⟨lam, rfl⟩
    refine ⟨hk1, hkn, preimagePinnacleSet I.1.2 lam, isIndepSet_preimagePinnacleSet I.1.2 lam,
      ?_, fun v ↦ ?_⟩
    · rw [← pinnacleSet_card_eq_preimage_card]
      exact hcard
    · obtain ⟨z, hz_pinn, hzv⟩ := exists_isPinnacle_reachable_fin I.1.2 lam v
      exact ⟨z, (mem_preimagePinnacleSet_iff).mpr hz_pinn, hzv⟩
  · rintro ⟨hk1, hkn, S, hS_indep, hS_card, hreach⟩
    obtain ⟨lam, hlam⟩ := exists_basic_vertexLabeling I.1.2 S hS_indep hreach
    rw [Fintype.card_fin] at hlam
    refine ⟨hk1, hkn, pinnacleSet I.1.2 lam, ⟨lam, rfl⟩, ?_⟩
    have hle : S.card ≤ I.1.1 := by simpa using Finset.card_le_univ S
    rw [hlam, card_topPinnacleSet hle]
    exact hS_card

/-- `pinnacleSetSizeLanguage` belongs to `InNP encodeIndependentSet`. -/
theorem pinnacleSetSizeLanguage_inNP :
    InNP encodeIndependentSet pinnacleSetSizeLanguage := by
  let enc := encodeProdList encodeIndependentSet (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph
      (fun p : IndependentSetInstance × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_graph_independentSet
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    hG.comp computableInPolyTime_finGraph_bits
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_independentSet
  have hk : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_independentSet
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × List Bool ↦ p.2) := psnd
  have hwlen : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦ p.2.length) :=
    hw.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hchk1 : ComputableInPolyTime enc encodeBool
      (fun p : IndependentSetInstance × List Bool ↦ decide (1 ≤ p.1.2)) :=
    ple (pconst 1) hk
  have hchkn : ComputableInPolyTime enc encodeBool
      (fun p : IndependentSetInstance × List Bool ↦ decide (p.1.2 ≤ p.1.1.1)) :=
    ple hk hn
  have hchkLen := ple hn hwlen
  have hcnt : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦
        ((List.range p.1.1.1).filter (fun u ↦ p.2.getD u false)).length) :=
    hn.count_lt (pgetD (pfst.comp hw) psnd)
  have hchkCard := ple hk hcnt
  have hbitsV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1) := (pfst.comp pfst).comp hbits
  have hnV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hwV : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hw
  have huV : ComputableInPolyTime encUV unaryUnit
      (fun q : ((IndependentSetInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hvV : ComputableInPolyTime encUV unaryUnit
      (fun q : ((IndependentSetInstance × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hadjUV := pgetD hbitsV (padd (pmul huV hnV) hvV)
  have hpairUV := ((hadjUV.and (pgetD hwV huV)).and (pgetD hwV hvV)).not
  have hchkIndep := hn.forall_lt ((pfst.comp hn).forall_lt hpairUV)
  have hbfs := computableInPolyTime_bfsReach hG hw hn
  have hchkReach := hn.forall_lt (pgetD (pfst.comp hbfs) psnd)
  refine inNP_iff.mpr ⟨Polynomial.X, _,
    ((((hchk1.and hchkn).and hchkLen).and hchkCard).and hchkIndep).and hchkReach,
    fun I ↦ ?_⟩
  simp only [mem_pinnacleSetSizeLanguage_iff_exists_indep_reachable, Polynomial.eval_X,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, Function.comp_apply]
  constructor
  · rintro ⟨hk1, hkn, S, hS_indep, hS_card, hreach⟩
    let w : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ S)
    have hw_len : w.length = I.1.1 := by simp [w]
    have hle_enc : w.length ≤ (encodeIndependentSet I).length := by
      rw [hw_len, length_encodeIndependentSet]
      have hsq : I.1.1 ≤ I.1.1 * I.1.1 := Nat.le_mul_self I.1.1
      omega
    refine ⟨w, hle_enc, ⟨⟨⟨⟨⟨hk1, hkn⟩, hw_len.ge⟩, ?_⟩, fun u hu v hv ↦ ?_⟩, fun v hv ↦ ?_⟩⟩
    · have hcnt_eq :
          ((List.range I.1.1).filter (fun idx ↦ w.getD idx false)).length = S.card := by
        have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
            (List.range I.1.1).filter
              (fun idx ↦ if h : idx < I.1.1 then decide (⟨idx, h⟩ ∈ S) else false) := by
          refine List.filter_congr fun idx hidx ↦ ?_
          have hlt : idx < I.1.1 := List.mem_range.mp hidx
          simp [w, List.getD_eq_getElem?_getD, hlt]
        rw [hflt, count_range_finset_filter I.1.1 (fun x ↦ decide (x ∈ S))]
        congr 1; ext x; simp
      exact hS_card.trans_eq hcnt_eq.symm
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false = true
      · have hbit := encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ ⟨v, hv⟩
        change (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false = _ at hbit
        rw [hbit] at hadj
        let _ := Classical.decRel I.1.2.Adj
        have hadjG : I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := of_decide_eq_true hadj
        have hne : (⟨u, hu⟩ : Fin I.1.1) ≠ ⟨v, hv⟩ := I.1.2.ne_of_adj hadjG
        by_cases hwu : w.getD u false = true
        · right
          by_contra hwv
          have hwvt : w.getD v false = true := by
            cases h : w.getD v false <;> simp_all
          have hu_mem : (⟨u, hu⟩ : Fin I.1.1) ∈ (S : Set (Fin I.1.1)) := by
            simpa [w, List.getD_eq_getElem?_getD, hu] using hwu
          have hv_mem : (⟨v, hv⟩ : Fin I.1.1) ∈ (S : Set (Fin I.1.1)) := by
            simpa [w, List.getD_eq_getElem?_getD, hv] using hwvt
          exact hS_indep hu_mem hv_mem hne hadjG
        · left; right; exact Bool.eq_false_iff.mpr hwu
      · left; left; exact Bool.eq_false_iff.mpr hadj
    · refine (bfsReach_getD_eq_true_iff I.1 w ⟨v, hv⟩).mpr ?_
      obtain ⟨u, huS, hur⟩ := hreach ⟨v, hv⟩
      exact ⟨u, by simpa [w, List.getD_eq_getElem?_getD, u.2] using huS, hur⟩
  · rintro ⟨w, _, ⟨⟨⟨⟨⟨hk1, hkn⟩, _⟩, hcard⟩, hindep⟩, hreach⟩⟩
    let S : Finset (Fin I.1.1) :=
      (Finset.univ : Finset (Fin I.1.1)).filter fun u ↦ w.getD u.1 false = true
    have hS_card : I.2 ≤ S.card := by
      have hcnt_eq :
          ((List.range I.1.1).filter (fun idx ↦ w.getD idx false)).length = S.card := by
        have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
            (List.range I.1.1).filter
              (fun idx ↦ if h : idx < I.1.1 then w.getD (⟨idx, h⟩ : Fin I.1.1).1 false
                else false) := by
          refine List.filter_congr fun idx hidx ↦ ?_
          simp [List.mem_range.mp hidx]
        rw [hflt, count_range_finset_filter I.1.1 (fun x ↦ w.getD x.1 false)]
      exact hcard.trans_eq hcnt_eq
    have hS_indep : I.1.2.IsIndepSet (S : Set (Fin I.1.1)) := by
      intro u hu v hv _ hadjG
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hbit := encodeFinGraph_getD_entry I.1 u v
      change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = _ at hbit
      let _ := Classical.decRel I.1.2.Adj
      have hadj_bit :
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
        rw [hbit]; exact decide_eq_true hadjG
      rcases hindep u.1 u.2 v.1 v.2 with (h | h) | h
      · exact Bool.noConfusion (h.symm.trans hadj_bit)
      · exact Bool.noConfusion (h.symm.trans hu)
      · exact Bool.noConfusion (h.symm.trans hv)
    refine ⟨hk1, hkn, S, hS_indep, hS_card, fun v ↦ ?_⟩
    obtain ⟨u, huw, hur⟩ := (bfsReach_getD_eq_true_iff I.1 w v).mp (hreach v.1 v.2)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw⟩, hur⟩

/-- Polynomial-time many-one reduction from `connectedIndependentSetLanguage` to
`pinnacleSetSizeLanguage`, mapping disconnected graphs to `(⟨1, ⊥⟩, 2)` and `k = 0` connected
graphs to `(⟨1, ⊥⟩, 1)`. -/
noncomputable def connectedToPinnacleSetSize
    (I : IndependentSetInstance) : IndependentSetInstance :=
  @ite _ I.1.2.Connected (Classical.propDecidable _)
    (if I.2 = 0 then (⟨1, ⊥⟩, 1) else I) (⟨1, ⊥⟩, 2)

theorem connectedToPinnacleSetSize_def (I : IndependentSetInstance) :
    connectedToPinnacleSetSize I =
      @ite _ I.1.2.Connected (Classical.propDecidable _)
        (if I.2 = 0 then (⟨1, ⊥⟩, 1) else I) (⟨1, ⊥⟩, 2) := rfl

private lemma k1_one_mem_pinnacleSetSize :
    ((⟨1, ⊥⟩, 1) : IndependentSetInstance) ∈ pinnacleSetSizeLanguage := by
  rw [mem_pinnacleSetSizeLanguage_iff_exists_indep_reachable]
  refine ⟨le_rfl, le_rfl, {0}, ?_, by decide, fun v ↦ ⟨0, by simp, by rw [Fin.eq_zero v]⟩⟩
  intro u hu v hv huv
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
  exact (huv (hu.trans hv.symm)).elim

private lemma k1_two_not_mem_pinnacleSetSize :
    ((⟨1, ⊥⟩, 2) : IndependentSetInstance) ∉ pinnacleSetSizeLanguage := by
  rw [mem_pinnacleSetSizeLanguage_iff]
  rintro ⟨_, hle, _⟩
  simp at hle

/-- Exact correctness of `connectedToPinnacleSetSize`. -/
theorem connectedToPinnacleSetSize_mem_iff (I : IndependentSetInstance) :
    connectedToPinnacleSetSize I ∈ pinnacleSetSizeLanguage ↔
      I ∈ connectedIndependentSetLanguage := by
  rw [connectedToPinnacleSetSize_def]
  by_cases hconn : I.1.2.Connected
  · rw [ite_eq_left hconn]
    by_cases hk0 : I.2 = 0
    · rw [ite_eq_left hk0]
      refine iff_of_true k1_one_mem_pinnacleSetSize ?_
      rw [mem_connectedIndependentSetLanguage_iff]
      refine ⟨hconn, ?_⟩
      rw [show I = (I.1, 0) from Prod.ext rfl hk0]
      exact zero_mem_independentSetLanguage I.1
    · rw [ite_eq_right hk0]
      have hk1 : 1 ≤ I.2 := Nat.pos_of_ne_zero hk0
      rw [mem_pinnacleSetSizeLanguage_iff_exists_indep_reachable,
        mem_connectedIndependentSetLanguage_iff,
        mem_independentSetLanguage_iff_exists_isIndepSet_le]
      constructor
      · rintro ⟨_, _, S, hS_indep, hS_card, _⟩
        exact ⟨hconn, S, hS_indep, hS_card⟩
      · rintro ⟨_, S, hS_indep, hS_card⟩
        have hS_le : S.card ≤ I.1.1 := by simpa using Finset.card_le_univ S
        refine ⟨hk1, hS_card.trans hS_le, S, hS_indep, hS_card, fun v ↦ ?_⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact ⟨u, hu, hconn u v⟩
  · rw [ite_eq_right hconn]
    refine iff_of_false k1_two_not_mem_pinnacleSetSize ?_
    rw [mem_connectedIndependentSetLanguage_iff]
    exact fun h ↦ hconn h.1

/-- `connectedToPinnacleSetSize` is computable in polynomial time under
`encodeIndependentSet`. -/
theorem computableInPolyTime_connectedToPinnacleSetSize :
    ComputableInPolyTime encodeIndependentSet encodeIndependentSet connectedToPinnacleSetSize := by
  have hconn : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦
        let _ := Classical.dec I.1.2.Connected; decide I.1.2.Connected) :=
    computableInPolyTime_graph_independentSet.comp computableInPolyTime_isConnectedFinGraph
  have hk0 : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ decide (I.2 = 0)) :=
    (computableInPolyTime_target_independentSet.prodMk (pconst 0)).comp
      computableInPolyTime_eq_unary
  have hinner := ComputableInPolyTime.ite hk0 (pconst (⟨1, ⊥⟩, 1))
    (computableInPolyTime_id encodeIndependentSet)
  refine (ComputableInPolyTime.ite hconn hinner (pconst (⟨1, ⊥⟩, 2))).of_eq fun I ↦ ?_
  rw [connectedToPinnacleSetSize_def]
  by_cases hc : I.1.2.Connected
  · have hct : (let _ := Classical.dec I.1.2.Connected; decide I.1.2.Connected) = true := by
      let _ := Classical.dec I.1.2.Connected; exact decide_eq_true hc
    rw [ite_eq_left hct, ite_eq_left hc]
    by_cases hk : I.2 = 0 <;> simp [hk]
  · have hcf : ¬((let _ := Classical.dec I.1.2.Connected; decide I.1.2.Connected) = true) := by
      let _ := Classical.dec I.1.2.Connected; simp [hc]
    rw [ite_eq_right hcf, ite_eq_right hc]

/-- Polynomial-time many-one reduction from `connectedIndependentSetLanguage` to
`pinnacleSetSizeLanguage`. -/
theorem polyTimeManyOneReducible_connected_pinnacleSetSize :
    PolyTimeManyOneReducible encodeIndependentSet encodeIndependentSet
      connectedIndependentSetLanguage pinnacleSetSizeLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨connectedToPinnacleSetSize, computableInPolyTime_connectedToPinnacleSetSize,
      fun I ↦ (connectedToPinnacleSetSize_mem_iff I).symm⟩

/-- `pinnacleSetSizeLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeIndependentSet`. -/
theorem pinnacleSetSizeLanguage_isNPHard :
    IsNPHard encodeIndependentSet pinnacleSetSizeLanguage :=
  connectedIndependentSetLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_connected_pinnacleSetSize

/-- `pinnacleSetSizeLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeIndependentSet`. -/
theorem pinnacleSetSizeLanguage_isNPComplete :
    IsNPComplete encodeIndependentSet pinnacleSetSizeLanguage :=
  IsNPComplete.of_threeSAT_reducible pinnacleSetSizeLanguage_inNP
    ((polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_connectedIndependentSet).trans
      polyTimeManyOneReducible_connected_pinnacleSetSize)

/-- Cook–Karp collapse criterion for `pinnacleSetSizeLanguage`. -/
theorem inP_pinnacleSetSizeLanguage_iff_eq :
    InP encodeIndependentSet pinnacleSetSizeLanguage ↔
      {S : Set IndependentSetInstance | InP encodeIndependentSet S} =
        {S : Set IndependentSetInstance | InNP encodeIndependentSet S} :=
  pinnacleSetSizeLanguage_isNPComplete.inP_iff_eq

/-- Non-vacuity witness for `pinnacleSetSizeLanguage`. -/
theorem exists_mem_and_not_mem_pinnacleSetSizeLanguage :
    ∃ I₁ I₂ : IndependentSetInstance,
      I₁ ∈ pinnacleSetSizeLanguage ∧ I₂ ∉ pinnacleSetSizeLanguage :=
  ⟨(⟨1, ⊥⟩, 1), (⟨1, ⊥⟩, 2), k1_one_mem_pinnacleSetSize, k1_two_not_mem_pinnacleSetSize⟩

private lemma k2_two_not_mem_pinnacleSetSize :
    ((⟨2, ⊤⟩, 2) : IndependentSetInstance) ∉ pinnacleSetSizeLanguage := by
  rw [mem_pinnacleSetSizeLanguage_iff_exists_indep_reachable]
  rintro ⟨_, _, S, hS_indep, hS_card, _⟩
  have hcard_eq : S.card = 2 :=
    le_antisymm (by simpa using Finset.card_le_univ S) hS_card
  have hsub : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard_eq)
  have h0 : (0 : Fin 2) ∈ (S : Set (Fin 2)) := by simp [hsub]
  have h1 : (1 : Fin 2) ∈ (S : Set (Fin 2)) := by simp [hsub]
  exact hS_indep h0 h1 (by decide) (by simp)

/-- Restriction of `pinnacleSetSizeLanguage` to the valid domain `1 ≤ k ≤ n`. -/
def pinnacleSetSizeSubtypeLanguage :
    Set {I : IndependentSetInstance // 1 ≤ I.2 ∧ I.2 ≤ I.1.1} :=
  {y | y.1 ∈ pinnacleSetSizeLanguage}

theorem pinnacleSetSizeSubtypeLanguage_def :
    pinnacleSetSizeSubtypeLanguage =
      {y : {I : IndependentSetInstance // 1 ≤ I.2 ∧ I.2 ≤ I.1.1} |
        y.1 ∈ pinnacleSetSizeLanguage} := rfl

@[simp, grind =]
theorem mem_pinnacleSetSizeSubtypeLanguage_iff
    {y : {I : IndependentSetInstance // 1 ≤ I.2 ∧ I.2 ≤ I.1.1}} :
    y ∈ pinnacleSetSizeSubtypeLanguage ↔ y.1 ∈ pinnacleSetSizeLanguage := Iff.rfl

/-- `pinnacleSetSizeSubtypeLanguage` is unconditionally $\mathrm{NP}$-complete on the restricted
input domain `{I : IndependentSetInstance // 1 ≤ I.2 ∧ I.2 ≤ I.1.1}`. -/
theorem pinnacleSetSize_subtype_isNPComplete :
    IsNPComplete (encodeIndependentSet ∘ Subtype.val) pinnacleSetSizeSubtypeLanguage := by
  let S : Set IndependentSetInstance := {I | 1 ≤ I.2 ∧ I.2 ≤ I.1.1}
  let eS : S → List (Bool ⊕ Unit) := encodeIndependentSet ∘ Subtype.val
  have hval : ComputableInPolyTime eS encodeIndependentSet Subtype.val :=
    (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode
      fun _ ↦ rfl
  have hNP : InNP eS pinnacleSetSizeSubtypeLanguage :=
    pinnacleSetSizeLanguage_inNP.of_manyOneReducible
      (polyTimeManyOneReducible_iff.mpr ⟨Subtype.val, hval, fun _ ↦ Iff.rfl⟩)
  have hcond : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ decide (1 ≤ I.2) && decide (I.2 ≤ I.1.1)) :=
    ((pconst 1).prodMk computableInPolyTime_target_independentSet |>.comp
      computableInPolyTime_le_unary).and
      ((computableInPolyTime_target_independentSet.prodMk
        computableInPolyTime_numVertices_independentSet).comp computableInPolyTime_le_unary)
  let retract : IndependentSetInstance → S := fun I ↦
    if h : 1 ≤ I.2 ∧ I.2 ≤ I.1.1 then ⟨I, h⟩ else ⟨(⟨1, ⊥⟩, 1), by decide⟩
  have hret_poly : ComputableInPolyTime encodeIndependentSet eS retract := by
    refine computableInPolyTime_of_encode_eq_gen
      (ComputableInPolyTime.ite hcond (computableInPolyTime_id encodeIndependentSet)
        (pconst (⟨1, ⊥⟩, 1))) fun I ↦ ?_
    change encodeIndependentSet (retract I).1 = _
    dsimp only [retract]
    by_cases h : 1 ≤ I.2 ∧ I.2 ≤ I.1.1
    · simp [h]
    · have hf : (decide (1 ≤ I.2) && decide (I.2 ≤ I.1.1)) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h ht
      simp [h, hf]
  have hinv : ∀ y : S, retract y.1 = y := fun y ↦ by
    dsimp only [retract]
    rw [dite_eq_left (show 1 ≤ y.1.2 ∧ y.1.2 ≤ y.1.1.1 from y.2)]
  let redFn : IndependentSetInstance → S := fun I ↦
    if h : 1 ≤ I.2 ∧ I.2 ≤ I.1.1 then ⟨I, h⟩ else ⟨(⟨2, ⊤⟩, 2), by decide⟩
  have hred_poly : ComputableInPolyTime encodeIndependentSet eS redFn := by
    refine computableInPolyTime_of_encode_eq_gen
      (ComputableInPolyTime.ite hcond (computableInPolyTime_id encodeIndependentSet)
        (pconst (⟨2, ⊤⟩, 2))) fun I ↦ ?_
    change encodeIndependentSet (redFn I).1 = _
    dsimp only [redFn]
    by_cases h : 1 ≤ I.2 ∧ I.2 ≤ I.1.1
    · simp [h]
    · have hf : (decide (1 ≤ I.2) && decide (I.2 ≤ I.1.1)) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h ht
      simp [h, hf]
  have hred : PolyTimeManyOneReducible encodeIndependentSet eS
      pinnacleSetSizeLanguage pinnacleSetSizeSubtypeLanguage := by
    refine polyTimeManyOneReducible_iff.mpr ⟨redFn, hred_poly, fun I ↦ ?_⟩
    change I ∈ pinnacleSetSizeLanguage ↔ (redFn I).1 ∈ pinnacleSetSizeLanguage
    dsimp only [redFn]
    by_cases h : 1 ≤ I.2 ∧ I.2 ≤ I.1.1
    · simp [h]
    · rw [dite_eq_right h]
      refine iff_of_false ?_ k2_two_not_mem_pinnacleSetSize
      rw [mem_pinnacleSetSizeLanguage_iff]
      exact fun hm ↦ h ⟨hm.1, hm.2.1⟩
  exact isNPComplete_iff.mpr
    ⟨hNP, pinnacleSetSizeLanguage_isNPHard.of_subset_manyOneReducible hred retract hret_poly hinv⟩

end PinnacleSetSize

/-! ### 2. Pinnacle Set Existence (`pinnacleSetExistenceLanguage`) -/

section PinnacleSetExistence

/-- Canonical instance of Pinnacle Set Existence: a finite simple graph `graph` on `n` vertices
together with a `0`-based subset `subset : Finset (Fin n)` representing candidate `1`-based labels
`v.1 + 1 ∈ [n]`. -/
structure PinnacleSetExistenceInstance where
  /-- The underlying finite simple graph. -/
  graph : SimpleGraph.FinGraph
  /-- Candidate pinnacle labels shifted by `-1` to lie in `Fin graph.1`. -/
  subset : Finset (Fin graph.1)

/-- Extensionality for `PinnacleSetExistenceInstance`. -/
@[ext]
theorem PinnacleSetExistenceInstance.ext {p₁ p₂ : PinnacleSetExistenceInstance}
    (hg : p₁.graph = p₂.graph) (hs : HEq p₁.subset p₂.subset) : p₁ = p₂ := by
  cases p₁; cases p₂; simp only at hg hs; subst hg; cases hs; rfl

/-- The `1`-based label set `⊆ [p.graph.1]` represented by `p.subset`. -/
def subsetToLabels (p : PinnacleSetExistenceInstance) : Finset ℕ :=
  p.subset.image (fun v ↦ v.1 + 1)

theorem subsetToLabels_def (p : PinnacleSetExistenceInstance) :
    subsetToLabels p = p.subset.image (fun v ↦ v.1 + 1) := rfl

@[simp, grind =]
theorem mem_subsetToLabels_iff {p : PinnacleSetExistenceInstance} {k : ℕ} :
    k ∈ subsetToLabels p ↔ ∃ v : Fin p.graph.1, v ∈ p.subset ∧ v.1 + 1 = k := by
  simp [subsetToLabels_def]

theorem subsetToLabels_subset_Icc (p : PinnacleSetExistenceInstance) :
    subsetToLabels p ⊆ Finset.Icc 1 p.graph.1 := by
  intro k hk
  rw [mem_subsetToLabels_iff] at hk
  rcases hk with ⟨v, _, rfl⟩
  exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, v.2⟩

/-- Canonical bit-string encoding of `p : PinnacleSetExistenceInstance`: the adjacency matrix of
`p.graph` paired with the length-`n` membership indicator bit-vector of `p.subset`. -/
noncomputable def encodePinnacleSetExistence (p : PinnacleSetExistenceInstance) :
    List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
    (p.graph, (List.finRange p.graph.1).map (fun i ↦ decide (i ∈ p.subset)))

theorem encodePinnacleSetExistence_def (p : PinnacleSetExistenceInstance) :
    encodePinnacleSetExistence p =
      encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
        (p.graph, (List.finRange p.graph.1).map (fun i ↦ decide (i ∈ p.subset))) := rfl

@[simp, grind =]
theorem length_encodePinnacleSetExistence (p : PinnacleSetExistenceInstance) :
    (encodePinnacleSetExistence p).length = p.graph.1 * p.graph.1 + p.graph.1 := by
  simp [encodePinnacleSetExistence_def]

private lemma filterMap_getLeft_encodePinnacleSetExistence (p : PinnacleSetExistenceInstance) :
    (encodePinnacleSetExistence p).filterMap Sum.getLeft? =
      SimpleGraph.encodeFinGraph p.graph := by
  rw [encodePinnacleSetExistence_def, encodeProdList_apply]
  simp [Function.comp_def]

private lemma filterMap_getRight_encodePinnacleSetExistence (p : PinnacleSetExistenceInstance) :
    (encodePinnacleSetExistence p).filterMap Sum.getRight? =
      (List.finRange p.graph.1).map (fun i ↦ decide (i ∈ p.subset)) := by
  rw [encodePinnacleSetExistence_def, encodeProdList_apply]
  simp [Function.comp_def]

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

/-- `encodePinnacleSetExistence` is injective. -/
theorem encodePinnacleSetExistence_injective :
    Function.Injective encodePinnacleSetExistence := by
  rintro ⟨G₁, s₁⟩ ⟨G₂, s₂⟩ heq
  have hg_enc : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hL := congrArg (List.filterMap Sum.getLeft?) heq
    simpa [filterMap_getLeft_encodePinnacleSetExistence] using hL
  obtain rfl : G₁ = G₂ := SimpleGraph.encodeFinGraph_injective hg_enc
  have hs_mask :
      (List.finRange G₁.1).map (fun i ↦ decide (i ∈ s₁)) =
        (List.finRange G₁.1).map (fun i ↦ decide (i ∈ s₂)) := by
    have hR := congrArg (List.filterMap Sum.getRight?) heq
    simpa [filterMap_getRight_encodePinnacleSetExistence] using hR
  have hs_eq : s₁ = s₂ := by
    ext i
    have hi := congrArg (fun L ↦ L.getD i.1 false) hs_mask
    simpa [List.getD_eq_getElem?_getD, i.2] using hi
  subst hs_eq
  rfl

/-- The Pinnacle Set Existence decision language: pairs `(G, S)` where `S ⊆ [n]` is a pinnacle set
of `G`. -/
def pinnacleSetExistenceLanguage : Set PinnacleSetExistenceInstance :=
  {p | IsPinnacleSet p.graph.2 (subsetToLabels p)}

theorem pinnacleSetExistenceLanguage_def :
    pinnacleSetExistenceLanguage =
      {p : PinnacleSetExistenceInstance | IsPinnacleSet p.graph.2 (subsetToLabels p)} := rfl

@[simp, grind =]
theorem mem_pinnacleSetExistenceLanguage_iff {p : PinnacleSetExistenceInstance} :
    p ∈ pinnacleSetExistenceLanguage ↔ IsPinnacleSet p.graph.2 (subsetToLabels p) := Iff.rfl

/-- `pinnacleSetExistenceLanguage` belongs to `InNP encodePinnacleSetExistence`. -/
theorem pinnacleSetExistenceLanguage_inNP :
    InNP encodePinnacleSetExistence pinnacleSetExistenceLanguage := by
  have hp_graph : ComputableInPolyTime encodePinnacleSetExistence SimpleGraph.encodeFinGraph
      (fun p ↦ p.graph) := by
    rcases computableInPolyTime_iff.mp
      (computableInPolyTime_fst SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      with ⟨Mfst⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := Mfst.tm, inputAlphabet := Mfst.inputAlphabet,
         outputAlphabet := Mfst.outputAlphabet, time := Mfst.time,
         outputsFun := fun p ↦ by
           simpa [encodePinnacleSetExistence_def] using
             Mfst.outputsFun
               (p.graph, (List.finRange p.graph.1).map (fun i ↦ decide (i ∈ p.subset))) }⟩
  have hp_mask : ComputableInPolyTime encodePinnacleSetExistence (id : List Bool → List Bool)
      (fun p ↦ (List.finRange p.graph.1).map (fun i ↦ decide (i ∈ p.subset))) := by
    rcases computableInPolyTime_iff.mp
      (computableInPolyTime_snd SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      with ⟨Msnd⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := Msnd.tm, inputAlphabet := Msnd.inputAlphabet,
         outputAlphabet := Msnd.outputAlphabet, time := Msnd.time,
         outputsFun := fun p ↦ by
           simpa [encodePinnacleSetExistence_def] using
             Msnd.outputsFun
               (p.graph, (List.finRange p.graph.1).map (fun i ↦ decide (i ∈ p.subset))) }⟩
  let enc := encodeProdList encodePinnacleSetExistence (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit
      (fun q : PinnacleSetExistenceInstance × List Bool ↦ q.1.graph.1) :=
    pfst.comp (hp_graph.comp computableInPolyTime_finGraph_numVertices)
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : PinnacleSetExistenceInstance × List Bool ↦ SimpleGraph.encodeFinGraph q.1.graph) :=
    pfst.comp (hp_graph.comp computableInPolyTime_finGraph_bits)
  have hmask : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : PinnacleSetExistenceInstance × List Bool ↦
        (List.finRange q.1.graph.1).map (fun i ↦ decide (i ∈ q.1.subset))) :=
    pfst.comp hp_mask
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : PinnacleSetExistenceInstance × List Bool ↦ q.2) := psnd
  have hwlen : ComputableInPolyTime enc unaryUnit
      (fun q : PinnacleSetExistenceInstance × List Bool ↦ q.2.length) :=
    hw.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hchkLen := ple (pmul hn hn) hwlen
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.graph.1) := pfst.comp hn
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp hw
  have hmask1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q ↦ (List.finRange q.1.1.graph.1).map (fun i ↦ decide (i ∈ q.1.1.subset))) :=
    pfst.comp hmask
  have ha1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (PinnacleSetExistenceInstance × List Bool) × ℕ ↦ q.2) := psnd
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.graph.1) := pfst.comp hn1
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp hw1
  have ha2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp ha1
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((PinnacleSetExistenceInstance × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hchkRow := hn.forall_lt
    (peq (hn1.count_lt (pgetD hw2 (padd (pmul ha2 hn2) hu2))) (pconst 1))
  have hchkCol := hn.forall_lt
    (peq (hn1.count_lt (pgetD hw2 (padd (pmul hu2 hn2) ha2))) (pconst 1))
  have hn3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.1.1.graph.1) := pfst.comp hn2
  have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.2) :=
    pfst.comp hw2
  have hbits3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1.graph) :=
    ((pfst.comp pfst).comp pfst).comp hbits
  have ha3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := pfst.comp ha2
  have hu3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp hu2
  have hv3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : (((PinnacleSetExistenceInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hn4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.1.1.graph.1) := pfst.comp hn3
  have hw4 : ComputableInPolyTime enc4 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1.2) :=
    pfst.comp hw3
  have ha4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.2) := pfst.comp ha3
  have hv4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.2) := pfst.comp hv3
  have hb4 : ComputableInPolyTime enc4 unaryUnit
      (fun q : ((((PinnacleSetExistenceInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hnot_wvb4 := (pgetD hw4 (padd (pmul hv4 hn4) hb4)).not
  have hb_all3 := hn3.forall_lt (hnot_wvb4.or (plt hb4 ha4))
  have hnot_adj3 := (pgetD hbits3 (padd (pmul hu3 hn3) hv3)).not
  have hv_all2 := hn2.forall_lt (hnot_adj3.or hb_all3)
  have hwua2 := pgetD hw2 (padd (pmul hu2 hn2) ha2)
  have hu_any1 := hn1.exists_lt (hwua2.and hv_all2)
  have hchkPinn := hn.forall_lt ((pgetD hmask1 ha1).beq_bool hu_any1)
  refine inNP_iff.mpr
    ⟨Polynomial.X, _, ((hchkLen.and hchkRow).and hchkCol).and hchkPinn, fun p ↦ ?_⟩
  simp only [mem_pinnacleSetExistenceLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  let n := p.graph.1
  constructor
  · intro hp
    rw [isPinnacleSet_iff] at hp
    rcases hp with ⟨lam, hlam⟩
    let e : Fin n ≃ Fin n := lam.trans (finCongr (Fintype.card_fin n))
    have he_val : ∀ u : Fin n, (e u).1 = (lam u).1 := fun _ ↦ rfl
    let w : List Bool :=
      (List.finRange n).flatMap fun u ↦ (List.finRange n).map fun a ↦ decide (e u = a)
    have hw_len : w.length = n * n := by
      simp [w, List.length_flatMap, List.map_const', List.sum_replicate]
    have hle_enc : w.length ≤ (encodePinnacleSetExistence p).length := by
      rw [hw_len, length_encodePinnacleSetExistence]
      exact Nat.le_add_right _ _
    have hw_entry : ∀ u a : Fin n, w.getD (u.1 * n + a.1) false = decide (e u = a) := by
      intro u a
      rw [List.getD_eq_getElem?_getD,
        getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ u.1 a.1 a.2]
      simp [u.2, a.2]
    refine ⟨w, hle_enc, ⟨⟨hw_len.ge, fun u hu ↦ ?_⟩, fun a ha ↦ ?_⟩, fun a ha ↦ ?_⟩
    · have hflt : (List.range n).filter (fun idx ↦ w.getD (u * n + idx) false) =
          (List.range n).filter
            (fun idx ↦ if h : idx < n then decide (e ⟨u, hu⟩ = ⟨idx, h⟩) else false) := by
        refine List.filter_congr fun idx hidx ↦ ?_
        have hlt : idx < n := List.mem_range.mp hidx
        simpa [hlt] using hw_entry ⟨u, hu⟩ ⟨idx, hlt⟩
      rw [hflt, count_range_finset_filter n (fun x ↦ decide (e ⟨u, hu⟩ = x))]
      rw [Finset.card_eq_one]
      refine ⟨e ⟨u, hu⟩, ?_⟩
      ext x
      simp [eq_comm]
    · have hflt : (List.range n).filter (fun idx ↦ w.getD (idx * n + a) false) =
          (List.range n).filter
            (fun idx ↦ if h : idx < n then decide (e ⟨idx, h⟩ = ⟨a, ha⟩) else false) := by
        refine List.filter_congr fun idx hidx ↦ ?_
        have hlt : idx < n := List.mem_range.mp hidx
        simpa [hlt] using hw_entry ⟨idx, hlt⟩ ⟨a, ha⟩
      rw [hflt, count_range_finset_filter n (fun x ↦ decide (e x = ⟨a, ha⟩))]
      rw [Finset.card_eq_one]
      refine ⟨e.symm ⟨a, ha⟩, ?_⟩
      ext x
      simp [e.eq_symm_apply, eq_comm]
    · have han : a < n := ha
      have hmask_a :
          ((List.finRange n).map (fun i ↦ decide (i ∈ p.subset))).getD a false =
            decide (⟨a, han⟩ ∈ p.subset) := by
        simp [List.getD_eq_getElem?_getD, han]
      rw [hmask_a]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      constructor
      · intro ha_mem
        have hlab_mem : a + 1 ∈ subsetToLabels p :=
          mem_subsetToLabels_iff.mpr ⟨⟨a, han⟩, ha_mem, rfl⟩
        rw [← hlam, mem_pinnacleSet_iff] at hlab_mem
        rcases hlab_mem with ⟨u, hu_val, hu_pinn⟩
        have hua : e u = ⟨a, han⟩ := by
          ext; dsimp only; rw [he_val]; rw [labelVal_def] at hu_val; omega
        refine ⟨u.1, u.2, by simpa [hua] using hw_entry u ⟨a, han⟩, ?_⟩
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq]
        intro v hv
        by_cases hadj : p.graph.2.Adj u ⟨v, hv⟩
        · right
          intro b hb
          by_cases hlamv : e ⟨v, hv⟩ = ⟨b, hb⟩
          · right
            have hlt := hu_pinn.lt_of_adj hadj
            rw [labelVal_def, labelVal_def] at hlt
            have hua1 : (lam u).1 = a := by rw [← he_val u, hua]
            have hvb1 : (lam ⟨v, hv⟩).1 = b := by rw [← he_val ⟨v, hv⟩, hlamv]
            omega
          · left
            apply Bool.eq_false_iff.mpr
            intro hwb
            rw [hw_entry ⟨v, hv⟩ ⟨b, hb⟩, decide_eq_true_eq] at hwb
            exact hlamv hwb
        · left
          apply Bool.eq_false_iff.mpr
          intro hbit
          have hget := encodeFinGraph_getD_entry p.graph u ⟨v, hv⟩
          change (SimpleGraph.encodeFinGraph p.graph).getD (u.1 * n + v) false = _ at hget
          rw [hget] at hbit
          let _ := Classical.decRel p.graph.2.Adj
          exact hadj (of_decide_eq_true hbit)
      · rintro ⟨u, hu, hwu, hall⟩
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hall
        rw [hw_entry ⟨u, hu⟩ ⟨a, han⟩, decide_eq_true_eq] at hwu
        have hu_pinn : IsPinnacle p.graph.2 lam ⟨u, hu⟩ := by
          rw [isPinnacle_def]
          intro v hadjG
          have hbit := encodeFinGraph_getD_entry p.graph ⟨u, hu⟩ v
          change (SimpleGraph.encodeFinGraph p.graph).getD (u * n + v.1) false = _ at hbit
          let _ := Classical.decRel p.graph.2.Adj
          have hbit_t :
              (SimpleGraph.encodeFinGraph p.graph).getD (u * n + v.1) false = true := by
            rw [hbit]; exact decide_eq_true hadjG
          rcases hall v.1 v.2 with hfalse | hrest
          · exact False.elim (Bool.noConfusion (hfalse.symm.trans hbit_t))
          · rcases hrest (e v).1 (e v).2 with hwb | hlt
            · have hvt : w.getD (v.1 * p.graph.1 + (e v).1) false = true := by
                simpa [n] using hw_entry v (e v)
              exact False.elim (Bool.noConfusion (hwb.symm.trans hvt))
            · simp only [labelVal_def]
              rw [← he_val ⟨u, hu⟩, ← he_val v, hwu]
              exact Nat.add_lt_add_right hlt 1
        have hlab_mem : a + 1 ∈ pinnacleSet p.graph.2 lam :=
          mem_pinnacleSet_iff.mpr
            ⟨⟨u, hu⟩, by simp [labelVal_def, ← he_val ⟨u, hu⟩, hwu], hu_pinn⟩
        rw [hlam, mem_subsetToLabels_iff] at hlab_mem
        rcases hlab_mem with ⟨v, hv_mem, hv_eq⟩
        have hva : v = ⟨a, han⟩ := Fin.ext (by
          change v.1 = a
          exact Nat.add_right_cancel hv_eq)
        exact hva ▸ hv_mem
  · rintro ⟨w, _, ⟨⟨_, hrow⟩, hcol⟩, hpinn⟩
    have hrow_card : ∀ u : Fin n,
        ((Finset.univ : Finset (Fin n)).filter
          fun a ↦ w.getD (u.1 * n + a.1) false = true).card = 1 := by
      intro u
      have hflt : (List.range n).filter (fun idx ↦ w.getD (u.1 * n + idx) false) =
          (List.range n).filter
            (fun idx ↦ if h : idx < n then w.getD (u.1 * n + (⟨idx, h⟩ : Fin n).1) false
              else false) := by
        refine List.filter_congr fun idx hidx ↦ ?_
        simp [List.mem_range.mp hidx]
      have h1 := hrow u.1 u.2
      rw [hflt, count_range_finset_filter n (fun x ↦ w.getD (u.1 * n + x.1) false)] at h1
      exact h1
    have hcol_card : ∀ a : Fin n,
        ((Finset.univ : Finset (Fin n)).filter
          fun u ↦ w.getD (u.1 * n + a.1) false = true).card = 1 := by
      intro a
      have hflt : (List.range n).filter (fun idx ↦ w.getD (idx * n + a.1) false) =
          (List.range n).filter
            (fun idx ↦ if h : idx < n then w.getD ((⟨idx, h⟩ : Fin n).1 * n + a.1) false
              else false) := by
        refine List.filter_congr fun idx hidx ↦ ?_
        simp [List.mem_range.mp hidx]
      have h1 := hcol a.1 a.2
      rw [hflt, count_range_finset_filter n (fun x ↦ w.getD (x.1 * n + a.1) false)] at h1
      exact h1
    classical
    let toFun : Fin n → Fin n := fun u ↦ (Finset.card_eq_one.mp (hrow_card u)).choose
    let invFun : Fin n → Fin n := fun a ↦ (Finset.card_eq_one.mp (hcol_card a)).choose
    have hto_spec : ∀ u : Fin n,
        (Finset.univ : Finset (Fin n)).filter (fun a ↦ w.getD (u.1 * n + a.1) false = true) =
          {toFun u} := fun u ↦ (Finset.card_eq_one.mp (hrow_card u)).choose_spec
    have hinv_spec : ∀ a : Fin n,
        (Finset.univ : Finset (Fin n)).filter (fun u ↦ w.getD (u.1 * n + a.1) false = true) =
          {invFun a} := fun a ↦ (Finset.card_eq_one.mp (hcol_card a)).choose_spec
    have hrow_iff : ∀ u a : Fin n, w.getD (u.1 * n + a.1) false = true ↔ a = toFun u := by
      intro u a
      have hmem : a ∈ (Finset.univ : Finset (Fin n)).filter
          (fun b ↦ w.getD (u.1 * n + b.1) false = true) ↔ a ∈ ({toFun u} : Finset (Fin n)) :=
        by rw [hto_spec u]
      simpa using hmem
    have hcol_iff : ∀ u a : Fin n, w.getD (u.1 * n + a.1) false = true ↔ u = invFun a := by
      intro u a
      have hmem : u ∈ (Finset.univ : Finset (Fin n)).filter
          (fun v ↦ w.getD (v.1 * n + a.1) false = true) ↔ u ∈ ({invFun a} : Finset (Fin n)) :=
        by rw [hinv_spec a]
      simpa using hmem
    let e : Fin n ≃ Fin n :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun u ↦ ((hcol_iff u (toFun u)).mp ((hrow_iff u (toFun u)).mpr rfl)).symm
        right_inv := fun a ↦ ((hrow_iff (invFun a) a).mp ((hcol_iff (invFun a) a).mpr rfl)).symm }
    let lam : VertexLabeling (Fin n) := e.trans (finCongr (Fintype.card_fin n).symm)
    have hlam_val : ∀ u : Fin n, (lam u).1 = (e u).1 := fun _ ↦ rfl
    have he_iff : ∀ u a : Fin n, w.getD (u.1 * n + a.1) false = true ↔ e u = a := by
      intro u a
      rw [hrow_iff u a, eq_comm]; rfl
    rw [isPinnacleSet_iff]
    refine ⟨lam, ?_⟩
    have ha_iff : ∀ a : Fin n, a ∈ p.subset ↔ IsPinnacle p.graph.2 lam (e.symm a) := by
      intro a
      have hp_a := hpinn a.1 a.2
      have han : a.1 < n := a.2
      have hmask_a :
          ((List.finRange n).map (fun i ↦ decide (i ∈ p.subset))).getD a.1 false =
            decide (a ∈ p.subset) := by
        simp [List.getD_eq_getElem?_getD, han]
      rw [hmask_a] at hp_a
      have hbool := Bool.eq_iff_iff.mp hp_a
      simp only [decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hbool
      rw [hbool]
      constructor
      · rintro ⟨u, hu, hwu, hall⟩
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hall
        have hua : e ⟨u, hu⟩ = a := (he_iff ⟨u, hu⟩ a).mp hwu
        have hu_symm : ⟨u, hu⟩ = e.symm a := (e.eq_symm_apply).mpr hua
        rw [← hu_symm, isPinnacle_def]
        intro v hadjG
        have hbit := encodeFinGraph_getD_entry p.graph ⟨u, hu⟩ v
        change (SimpleGraph.encodeFinGraph p.graph).getD (u * n + v.1) false = _ at hbit
        let _ := Classical.decRel p.graph.2.Adj
        have hbit_t :
            (SimpleGraph.encodeFinGraph p.graph).getD (u * n + v.1) false = true := by
          rw [hbit]; exact decide_eq_true hadjG
        rcases hall v.1 v.2 with hfalse | hrest
        · exact False.elim (Bool.noConfusion (hfalse.symm.trans hbit_t))
        · rcases hrest (e v).1 (e v).2 with hwb | hlt
          · have hvt : w.getD (v.1 * p.graph.1 + (e v).1) false = true := by
              simpa [n] using (he_iff v (e v)).mpr rfl
            exact False.elim (Bool.noConfusion (hwb.symm.trans hvt))
          · simp only [labelVal_def]
            rw [hlam_val, hlam_val, hua]
            exact Nat.add_lt_add_right hlt 1
      · intro hp_symm
        refine ⟨(e.symm a).1, (e.symm a).2, (he_iff (e.symm a) a).mpr (e.apply_symm_apply a), ?_⟩
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq]
        intro v hv
        by_cases hadjG : p.graph.2.Adj (e.symm a) ⟨v, hv⟩
        · right
          intro b hb
          by_cases hlamv : e ⟨v, hv⟩ = ⟨b, hb⟩
          · right
            have hlt := hp_symm.lt_of_adj hadjG
            simp only [labelVal_def, hlam_val, e.apply_symm_apply, hlamv] at hlt
            omega
          · left
            apply Bool.eq_false_iff.mpr
            intro hwb
            exact hlamv ((he_iff ⟨v, hv⟩ ⟨b, hb⟩).mp hwb)
        · left
          apply Bool.eq_false_iff.mpr
          intro hbit
          have hget := encodeFinGraph_getD_entry p.graph (e.symm a) ⟨v, hv⟩
          change (SimpleGraph.encodeFinGraph p.graph).getD ((e.symm a).1 * n + v) false = _
            at hget
          rw [hget] at hbit
          let _ := Classical.decRel p.graph.2.Adj
          exact hadjG (of_decide_eq_true hbit)
    ext k
    rw [mem_pinnacleSet_iff, mem_subsetToLabels_iff]
    constructor
    · rintro ⟨v, rfl, hv_pinn⟩
      refine ⟨e v, (ha_iff (e v)).mpr ?_, ?_⟩
      · simpa using hv_pinn
      · rw [labelVal_def, hlam_val]
    · rintro ⟨a, ha_sub, rfl⟩
      refine ⟨e.symm a, ?_, (ha_iff a).mp ha_sub⟩
      simp [labelVal_def, hlam_val]

/-- Polynomial-time many-one reduction from `connectedIndependentSetLanguage` to
`pinnacleSetExistenceLanguage`, sending connected `(G, k)` with `1 ≤ k ≤ n` to `(G, top k)`,
connected `(G, 0)` to `(K_1, {1})`, and out-of-range / disconnected instances to `(K_1, ∅)`. -/
noncomputable def connectedToPinnacleSetExistence
    (I : IndependentSetInstance) : PinnacleSetExistenceInstance :=
  @ite _ I.1.2.Connected (Classical.propDecidable _)
    (if I.2 = 0 then ⟨⟨1, ⊥⟩, Finset.univ⟩
     else if I.2 ≤ I.1.1 then
       ⟨I.1, Finset.univ.filter (fun v : Fin I.1.1 ↦ I.1.1 - I.2 ≤ v.1)⟩
     else ⟨⟨1, ⊥⟩, ∅⟩)
    ⟨⟨1, ⊥⟩, ∅⟩

theorem connectedToPinnacleSetExistence_def (I : IndependentSetInstance) :
    connectedToPinnacleSetExistence I =
      @ite _ I.1.2.Connected (Classical.propDecidable _)
        (if I.2 = 0 then ⟨⟨1, ⊥⟩, Finset.univ⟩
         else if I.2 ≤ I.1.1 then
           ⟨I.1, Finset.univ.filter (fun v : Fin I.1.1 ↦ I.1.1 - I.2 ≤ v.1)⟩
         else ⟨⟨1, ⊥⟩, ∅⟩)
        ⟨⟨1, ⊥⟩, ∅⟩ := rfl

private lemma empty_not_mem_pinnacleSetExistence :
    (⟨⟨1, ⊥⟩, ∅⟩ : PinnacleSetExistenceInstance) ∉ pinnacleSetExistenceLanguage := by
  rw [mem_pinnacleSetExistenceLanguage_iff]
  intro hS
  have h1 := card_mem_of_isPinnacleSet hS
  simp only [Fintype.card_fin] at h1
  rw [mem_subsetToLabels_iff] at h1
  rcases h1 with ⟨v, hv, _⟩
  exact Finset.notMem_empty v hv

private lemma univ_mem_pinnacleSetExistence :
    (⟨⟨1, ⊥⟩, Finset.univ⟩ : PinnacleSetExistenceInstance) ∈ pinnacleSetExistenceLanguage := by
  rw [mem_pinnacleSetExistenceLanguage_iff, isPinnacleSet_iff]
  refine ⟨finIdLabeling 1, ?_⟩
  ext k
  rw [mem_pinnacleSet_iff, mem_subsetToLabels_iff]
  constructor
  · rintro ⟨v, rfl, _⟩
    exact ⟨v, Finset.mem_univ v, by rw [labelVal_finIdLabeling]⟩
  · rintro ⟨v, _, rfl⟩
    refine ⟨v, labelVal_finIdLabeling 1 v, fun w hadj ↦ False.elim (by simp at hadj)⟩

private lemma subsetToLabels_top_eq (G : SimpleGraph.FinGraph) (k : ℕ) :
    subsetToLabels ⟨G, Finset.univ.filter (fun v : Fin G.1 ↦ G.1 - k ≤ v.1)⟩ =
      topPinnacleSet G.1 k := by
  ext x
  rw [mem_subsetToLabels_iff, mem_topPinnacleSet_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hvt := v.2
    omega
  · rintro ⟨hx1, hxn⟩
    refine ⟨⟨x - 1, by dsimp only; omega⟩, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show G.1 - k ≤ x - 1
    omega

/-- Exact correctness of `connectedToPinnacleSetExistence`. -/
theorem connectedToPinnacleSetExistence_mem_iff (I : IndependentSetInstance) :
    connectedToPinnacleSetExistence I ∈ pinnacleSetExistenceLanguage ↔
      I ∈ connectedIndependentSetLanguage := by
  rw [connectedToPinnacleSetExistence_def]
  by_cases hconn : I.1.2.Connected
  · rw [ite_eq_left hconn]
    by_cases hk0 : I.2 = 0
    · rw [ite_eq_left hk0]
      refine iff_of_true univ_mem_pinnacleSetExistence ?_
      rw [mem_connectedIndependentSetLanguage_iff]
      refine ⟨hconn, ?_⟩
      rw [show I = (I.1, 0) from Prod.ext rfl hk0]
      exact zero_mem_independentSetLanguage I.1
    · rw [ite_eq_right hk0]
      have hk1 : 1 ≤ I.2 := Nat.pos_of_ne_zero hk0
      by_cases hkn : I.2 ≤ I.1.1
      · rw [ite_eq_left hkn, mem_pinnacleSetExistenceLanguage_iff,
          subsetToLabels_top_eq I.1 I.2, mem_connectedIndependentSetLanguage_iff,
          mem_independentSetLanguage_iff]
        have htop := isPinnacleSet_top_iff_indep_of_connected I.1.2 hconn
          (by simpa using hk1) (by simpa using hkn)
        rw [Fintype.card_fin] at htop
        rw [htop]
        constructor
        · rintro ⟨S, hS_indep, hS_card⟩
          exact ⟨hconn, S, hS_indep, hS_card⟩
        · rintro ⟨_, S, hS⟩
          exact ⟨S, hS.isIndepSet, hS.card_eq⟩
      · rw [ite_eq_right hkn]
        refine iff_of_false empty_not_mem_pinnacleSetExistence ?_
        rw [mem_connectedIndependentSetLanguage_iff, mem_independentSetLanguage_iff]
        rintro ⟨_, S, hS⟩
        have hle : S.card ≤ I.1.1 := by simpa using Finset.card_le_univ S
        have hcard : S.card = I.2 := hS.card_eq
        omega
  · rw [ite_eq_right hconn]
    refine iff_of_false empty_not_mem_pinnacleSetExistence ?_
    rw [mem_connectedIndependentSetLanguage_iff]
    exact fun h ↦ hconn h.1

/-- `connectedToPinnacleSetExistence` is computable in polynomial time from
`encodeIndependentSet` to `encodePinnacleSetExistence`. -/
theorem computableInPolyTime_connectedToPinnacleSetExistence :
    ComputableInPolyTime encodeIndependentSet encodePinnacleSetExistence
      connectedToPinnacleSetExistence := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let pUniv : PinnacleSetExistenceInstance := ⟨⟨1, ⊥⟩, Finset.univ⟩
  let pEmpty : PinnacleSetExistenceInstance := ⟨⟨1, ⊥⟩, ∅⟩
  let fTop : IndependentSetInstance → PinnacleSetExistenceInstance :=
    fun I ↦ ⟨I.1, Finset.univ.filter (fun v : Fin I.1.1 ↦ I.1.1 - I.2 ≤ v.1)⟩
  have hn : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hk : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.2) :=
    computableInPolyTime_target_independentSet
  have hmaskTop : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I : IndependentSetInstance ↦
        (List.range I.1.1).map (fun v ↦ decide (I.1.1 - I.2 ≤ v))) :=
    hn.build_bool_list (ple (psub (pfst.comp hn) (pfst.comp hk)) psnd)
  have hfTop : ComputableInPolyTime encodeIndependentSet encodePinnacleSetExistence fTop := by
    refine computableInPolyTime_of_encode_eq_gen
      (computableInPolyTime_graph_independentSet.prodMk hmaskTop) fun I ↦ ?_
    rw [encodePinnacleSetExistence_def, encodeProdList_apply, encodeProdList_apply]
    congr 2
    exact map_finRange_eq_range I.1.1 _ _ fun v ↦ by simp [fTop]
  have hconn : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦
        let _ := Classical.dec I.1.2.Connected; decide I.1.2.Connected) :=
    computableInPolyTime_graph_independentSet.comp computableInPolyTime_isConnectedFinGraph
  have hk0 : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ decide (I.2 = 0)) :=
    (hk.prodMk (pconst 0)).comp computableInPolyTime_eq_unary
  have hkn : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ decide (I.2 ≤ I.1.1)) :=
    ple hk hn
  have hbranch := ComputableInPolyTime.ite hk0 (pconst pUniv)
    (ComputableInPolyTime.ite hkn hfTop (pconst pEmpty))
  refine (ComputableInPolyTime.ite hconn hbranch (pconst pEmpty)).of_eq fun I ↦ ?_
  rw [connectedToPinnacleSetExistence_def]
  by_cases hc : I.1.2.Connected
  · have hct : (let _ := Classical.dec I.1.2.Connected; decide I.1.2.Connected) = true := by
      let _ := Classical.dec I.1.2.Connected; exact decide_eq_true hc
    rw [ite_eq_left hct, ite_eq_left hc]
    by_cases hkz : I.2 = 0
    · simp [hkz, pUniv]
    · simp only [hkz, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hkle : I.2 ≤ I.1.1 <;> simp [hkle, fTop, pEmpty]
  · have hcf : ¬((let _ := Classical.dec I.1.2.Connected; decide I.1.2.Connected) = true) := by
      let _ := Classical.dec I.1.2.Connected; simp [hc]
    rw [ite_eq_right hcf, ite_eq_right hc]

/-- Polynomial-time many-one reduction from `connectedIndependentSetLanguage` to
`pinnacleSetExistenceLanguage`. -/
theorem polyTimeManyOneReducible_connected_pinnacleSetExistence :
    PolyTimeManyOneReducible encodeIndependentSet encodePinnacleSetExistence
      connectedIndependentSetLanguage pinnacleSetExistenceLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨connectedToPinnacleSetExistence, computableInPolyTime_connectedToPinnacleSetExistence,
      fun I ↦ (connectedToPinnacleSetExistence_mem_iff I).symm⟩

/-- `pinnacleSetExistenceLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodePinnacleSetExistence`. -/
theorem pinnacleSetExistenceLanguage_isNPHard :
    IsNPHard encodePinnacleSetExistence pinnacleSetExistenceLanguage :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_connectedIndependentSet).trans
      polyTimeManyOneReducible_connected_pinnacleSetExistence)

/-- `pinnacleSetExistenceLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodePinnacleSetExistence`. -/
theorem pinnacleSetExistenceLanguage_isNPComplete :
    IsNPComplete encodePinnacleSetExistence pinnacleSetExistenceLanguage :=
  IsNPComplete.of_threeSAT_reducible pinnacleSetExistenceLanguage_inNP
    ((polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_connectedIndependentSet).trans
      polyTimeManyOneReducible_connected_pinnacleSetExistence)

/-- Cook–Karp collapse criterion for `pinnacleSetExistenceLanguage`. -/
theorem inP_pinnacleSetExistenceLanguage_iff_eq :
    InP encodePinnacleSetExistence pinnacleSetExistenceLanguage ↔
      {S : Set PinnacleSetExistenceInstance | InP encodePinnacleSetExistence S} =
        {S : Set PinnacleSetExistenceInstance | InNP encodePinnacleSetExistence S} :=
  pinnacleSetExistenceLanguage_isNPComplete.inP_iff_eq

/-- Non-vacuity witness for `pinnacleSetExistenceLanguage`. -/
theorem exists_mem_and_not_mem_pinnacleSetExistenceLanguage :
    ∃ p₁ p₂ : PinnacleSetExistenceInstance,
      p₁ ∈ pinnacleSetExistenceLanguage ∧ p₂ ∉ pinnacleSetExistenceLanguage :=
  ⟨⟨⟨1, ⊥⟩, Finset.univ⟩, ⟨⟨1, ⊥⟩, ∅⟩,
    univ_mem_pinnacleSetExistence, empty_not_mem_pinnacleSetExistence⟩

end PinnacleSetExistence

end Papers.arxiv_2406_19562
