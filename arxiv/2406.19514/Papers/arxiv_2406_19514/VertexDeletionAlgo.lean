module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19514.ModulatorSearch

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Modulator-Assisted Solver and $3^{\delta_{\mathrm{vd}}}$ FPT Algorithms (`arXiv:2406.19514`, §3.1)

Under standard Lean axioms, this module formalizes Lemma `\label{tvd algo if set known}` and Theorem
`\label{algo tvd}` of Casteigts, Morawietz, and Wolf (`arXiv:2406.19514`):

1. **Lemma (`\label{tvd algo if set known}`, `Main-Transitivity.tex:486`)**:
   Given an `Open-TCC` instance $I = (\mathcal{G}, k)$ together with a transitivity modulator $S$ of
   its reachability digraph $G_R$, `decidableInExpTime_validModDirOpenTCC`,
   `decidableInExpTime_validModOpenTCC`, `exists_solver_dirOpenTCC_with_modulator`, and
   `exists_solver_openTCC_with_modulator` solve $I$ in time $2^{|S|} \cdot |I|^{\mathcal{O}(1)}$.
2. **Theorem (`\label{algo tvd}`, `Main-Transitivity.tex:680`)**:
   All four versions of `Open-TCC` (directed/undirected, strict/non-strict) are decidable in time
   $3^{\delta_{\mathrm{vd}}} \cdot |I|^{\mathcal{O}(1)}$ (`decidableInTimeO_dirOpenTCC_tvd`,
   `decidableInTimeO_openTCC_tvd`), and hence belong to `FPT` parameterized by
   $\delta_{\mathrm{vd}}$ (`dirOpenTCC_mem_FPT_tvd`, `openTCC_mem_FPT_tvd`).
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Lemma `\label{tvd algo if set known}`: Modulator-Assisted Solver -/

/-- Encoded `Open-TCC` instance equipped with a candidate transitivity modulator `modulator`. -/
@[ext]
structure ModulatorTCCInstance where
  /-- Input temporal graph. -/
  tgraph : TemporalGraphData
  /-- Target open TCC size `k`. -/
  k : ℕ
  /-- Given transitivity modulator vertex list `S`. -/
  modulator : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ModulatorTCCInstance`. -/
enc_structure encModulatorTCCInstance : ModulatorTCCInstance where
  tgraph : encTemporalGraphData,
  k : encNat,
  modulator : (encList encNat)

/-- Deduplicated declared-vertex projection of `J.modulator`. -/
def normModulator (J : ModulatorTCCInstance) : List ℕ :=
  J.tgraph.distinctVerts.filter fun v ↦ decide (v ∈ J.modulator)

theorem normModulator_length_le_card (J : ModulatorTCCInstance) :
    (normModulator J).length ≤ J.modulator.toFinset.card := by
  have hnd : (normModulator J).Nodup :=
    J.tgraph.nodup_distinctVerts.sublist List.filter_sublist
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [normModulator, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv ⊢
  exact hv.2

theorem normModulator_length_le (J : ModulatorTCCInstance) :
    (normModulator J).length ≤ J.modulator.length :=
  (normModulator_length_le_card J).trans J.modulator.toFinset_card_le

@[local fun_prop]
private theorem computableInPolyTime_normModulator :
    ComputableInPolyTime normModulator encModulatorTCCInstance (encList encNat) := by
  unfold normModulator
  apply filterWithInput
    (TemporalGraphData.computableInPolyTime_distinctVerts.comp
      (encModulatorTCCInstance_tgraph_polyTime id'))
  exact decide_mem
    (encModulatorTCCInstance_modulator_polyTime (fst encModulatorTCCInstance encNat))
    (snd encModulatorTCCInstance encNat)

/-- Subset of `S` selected by binary bitmask `r`. -/
def maskSublist (S : List ℕ) (r : ℕ) : List ℕ :=
  (S.zipIdx.filter fun p ↦ r.testBit p.2).map Prod.fst

private theorem maskSublist_sublist (S : List ℕ) (r : ℕ) : maskSublist S r <+ S := by
  have h1 : (S.zipIdx.filter fun p ↦ r.testBit p.2).map Prod.fst <+ S.zipIdx.map Prod.fst :=
    List.Sublist.map Prod.fst List.filter_sublist
  simpa [maskSublist] using h1

private theorem exists_maskSublist_eq_filter (S : List ℕ) (P : ℕ → Bool) :
    ∃ r < 2 ^ S.length, maskSublist S r = S.filter P := by
  induction S with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a S ih =>
    obtain ⟨r', hr', hmask⟩ := ih
    let b := if P a then 1 else 0
    have hb : b < 2 := by dsimp [b]; split_ifs <;> omega
    let r := 2 * r' + b
    refine ⟨r, by rw [List.length_cons, Nat.pow_succ']; omega, ?_⟩
    have hbit0 : r.testBit 0 = P a := by
      dsimp only [r, b]
      cases P a <;> simp [Nat.testBit_zero]
    have hbitS : ∀ i, r.testBit (i + 1) = r'.testBit i := by
      intro i
      rw [Nat.testBit_succ]
      have hdiv : r / 2 = r' := by dsimp [r]; omega
      rw [hdiv]
    unfold maskSublist at hmask ⊢
    rw [List.zipIdx_cons, List.zipIdx_succ, List.filter_cons, hbit0]
    have htail :
        ((S.zipIdx.map fun p ↦ (p.1, p.2 + 1)).filter fun p ↦ r.testBit p.2).map Prod.fst =
          S.filter P := by
      rw [List.filter_map]
      simp only [Function.comp_def, hbitS]
      rw [List.map_map]
      exact hmask
    cases hPa : P a <;> simp [hPa, htail]

/-- Bidirectional clique check on vertex list `C` against arc list `A`. -/
def isBidirCliqueBool (A : List (ℕ × ℕ)) (C : List ℕ) : Bool :=
  C.all fun u ↦ C.all fun v ↦ decide (u = v) || (decide ((u, v) ∈ A) && decide ((v, u) ∈ A))

/-- Check one subset mask `r` of `normModulator J` as in the proof of Lemma
`\label{tvd algo if set known}` (`Main-Transitivity.tex:495–506`). -/
def checkModSubset (strict : Bool) (J : ModulatorTCCInstance) (r : ℕ) : Bool :=
  let V := J.tgraph.distinctVerts
  let A := dirReachArcs strict J.tgraph
  let S := normModulator J
  let S' := maskSublist S r
  let V' := V.filter fun v ↦
    (!decide (v ∈ S)) && S'.all fun s ↦ decide ((s, v) ∈ A) && decide ((v, s) ∈ A)
  (!(findBadModTriple V A S).isSome) &&
    isBidirCliqueBool A S' &&
    (decide (J.k ≤ S'.length) ||
      V'.any fun v ↦
        decide (J.k - S'.length ≤
          (V'.filter fun w ↦ decide ((v, w) ∈ A) && decide ((w, v) ∈ A)).length))

private theorem computableInPolyTime_checkModSubset (strict : Bool) :
    ComputableInPolyTime (fun p : ModulatorTCCInstance × ℕ ↦ checkModSubset strict p.1 p.2)
      (encPair encModulatorTCCInstance encNat) encBool := by
  let encIn := encPair encModulatorTCCInstance encNat
  have hJ : ComputableInPolyTime Prod.fst encIn encModulatorTCCInstance :=
    fst encModulatorTCCInstance encNat
  have hr : ComputableInPolyTime Prod.snd encIn encNat :=
    snd encModulatorTCCInstance encNat
  have hG := encModulatorTCCInstance_tgraph_polyTime hJ
  have hk := encModulatorTCCInstance_k_polyTime hJ
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts.comp hG
  have hA := (computableInPolyTime_dirReachArcs strict).comp hG
  have hS := computableInPolyTime_normModulator.comp hJ
  have hS' : ComputableInPolyTime
      (fun p : ModulatorTCCInstance × ℕ ↦ maskSublist (normModulator p.1) p.2)
      encIn (encList encNat) := by
    unfold maskSublist
    apply mapWithInput
    · apply filterWithInput ((zipIdx encNat).comp hS)
      exact binary_testBit (hr.comp (fst encIn (encPair encNat encUnary)))
        ((snd encNat encUnary).comp (snd encIn (encPair encNat encUnary)))
    · exact (fst encNat encUnary).comp (snd encIn (encPair encNat encUnary))
  have hV' : ComputableInPolyTime
      (fun p : ModulatorTCCInstance × ℕ ↦
        p.1.tgraph.distinctVerts.filter fun v ↦
          (!decide (v ∈ normModulator p.1)) &&
            (maskSublist (normModulator p.1) p.2).all fun s ↦
              decide ((s, v) ∈ dirReachArcs strict p.1.tgraph) &&
                decide ((v, s) ∈ dirReachArcs strict p.1.tgraph))
      encIn (encList encNat) := by
    apply filterWithInput hV
    apply bool_and'
    · exact bool_not.comp (decide_mem (hS.comp (fst encIn encNat)) (snd encIn encNat))
    · apply allWithInput (hS'.comp (fst encIn encNat))
      have hA_q := (hA.comp (fst encIn encNat)).comp (fst (encPair encIn encNat) encNat)
      have hv_q := (snd encIn encNat).comp (fst (encPair encIn encNat) encNat)
      have hs_q := snd (encPair encIn encNat) encNat
      exact bool_and' (decide_mem hA_q (hs_q.prod hv_q)) (decide_mem hA_q (hv_q.prod hs_q))
  have hnoBad : ComputableInPolyTime
      (fun p : ModulatorTCCInstance × ℕ ↦
        !(findBadModTriple p.1.tgraph.distinctVerts (dirReachArcs strict p.1.tgraph)
          (normModulator p.1)).isSome)
      encIn encBool :=
    bool_not.comp (optionIsSome (computableInPolyTime_findBadModTriple.comp ((hV.prod hA).prod hS)))
  have hclique : ComputableInPolyTime
      (fun p : ModulatorTCCInstance × ℕ ↦
        isBidirCliqueBool (dirReachArcs strict p.1.tgraph) (maskSublist (normModulator p.1) p.2))
      encIn encBool := by
    unfold isBidirCliqueBool
    apply allWithInput hS'
    apply allWithInput (hS'.comp (fst encIn encNat))
    have hA_q := (hA.comp (fst encIn encNat)).comp (fst (encPair encIn encNat) encNat)
    have hu_q := (snd encIn encNat).comp (fst (encPair encIn encNat) encNat)
    have hv_q := snd (encPair encIn encNat) encNat
    exact bool_or' (decide_eq' hu_q hv_q)
      (bool_and' (decide_mem hA_q (hu_q.prod hv_q)) (decide_mem hA_q (hv_q.prod hu_q)))
  have hlenS'_bin : ComputableInPolyTime
      (fun p : ModulatorTCCInstance × ℕ ↦ (maskSublist (normModulator p.1) p.2).length)
      encIn encNat :=
    unary_to_binary.comp ((length_list encNat).comp hS')
  have htrivYes := binary_le' hk hlenS'_bin
  have hrem := binary_sub' hk hlenS'_bin
  have hanyV' : ComputableInPolyTime
      (fun p : ModulatorTCCInstance × ℕ ↦
        (p.1.tgraph.distinctVerts.filter fun v ↦
            (!decide (v ∈ normModulator p.1)) &&
              (maskSublist (normModulator p.1) p.2).all fun s ↦
                decide ((s, v) ∈ dirReachArcs strict p.1.tgraph) &&
                  decide ((v, s) ∈ dirReachArcs strict p.1.tgraph)).any fun v ↦
          decide (p.1.k - (maskSublist (normModulator p.1) p.2).length ≤
            ((p.1.tgraph.distinctVerts.filter fun u ↦
                (!decide (u ∈ normModulator p.1)) &&
                  (maskSublist (normModulator p.1) p.2).all fun s ↦
                    decide ((s, u) ∈ dirReachArcs strict p.1.tgraph) &&
                      decide ((u, s) ∈ dirReachArcs strict p.1.tgraph)).filter fun w ↦
              decide ((v, w) ∈ dirReachArcs strict p.1.tgraph) &&
                decide ((w, v) ∈ dirReachArcs strict p.1.tgraph)).length))
      encIn encBool := by
    apply anyWithInput hV'
    have hscc : ComputableInPolyTime
        (fun q : (ModulatorTCCInstance × ℕ) × ℕ ↦
          ((q.1.1.tgraph.distinctVerts.filter fun u ↦
              (!decide (u ∈ normModulator q.1.1)) &&
                (maskSublist (normModulator q.1.1) q.1.2).all fun s ↦
                  decide ((s, u) ∈ dirReachArcs strict q.1.1.tgraph) &&
                    decide ((u, s) ∈ dirReachArcs strict q.1.1.tgraph)).filter fun w ↦
            decide ((q.2, w) ∈ dirReachArcs strict q.1.1.tgraph) &&
              decide ((w, q.2) ∈ dirReachArcs strict q.1.1.tgraph)))
        (encPair encIn encNat) (encList encNat) := by
      apply filterWithInput (hV'.comp (fst encIn encNat))
      have hA_r := (hA.comp (fst encIn encNat)).comp (fst (encPair encIn encNat) encNat)
      have hv_r := (snd encIn encNat).comp (fst (encPair encIn encNat) encNat)
      have hw_r := snd (encPair encIn encNat) encNat
      exact bool_and' (decide_mem hA_r (hv_r.prod hw_r)) (decide_mem hA_r (hw_r.prod hv_r))
    exact binary_le' (hrem.comp (fst encIn encNat))
      (unary_to_binary.comp ((length_list encNat).comp hscc))
  unfold checkModSubset
  exact bool_and' (bool_and' hnoBad hclique) (bool_or' htrivYes hanyV')

/-- Language of modulator-equipped directed `Open-TCC` yes-instances where `J.modulator` is a valid
transitivity modulator of `G_R`. -/
def ValidModDirOpenTCC (strict : Bool) : Set ModulatorTCCInstance :=
  {J | Digraph.IsTransitivityModulator (J.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
      {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ J.modulator} ∧
    ⟨J.tgraph, J.k⟩ ∈ DirOpenTCC strict}

/-- Language of modulator-equipped undirected `Open-TCC` yes-instances where `J.modulator` is a
valid transitivity modulator of `G_R`. -/
def ValidModOpenTCC (strict : Bool) : Set ModulatorTCCInstance :=
  {J | Digraph.IsTransitivityModulator (J.tgraph.toTemporalGraph.reachabilityDigraph strict)
      {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ J.modulator} ∧
    ⟨J.tgraph, J.k⟩ ∈ OpenTCC strict}

private theorem mem_ValidModDirOpenTCC_iff_exists_mask (strict : Bool) (J : ModulatorTCCInstance) :
    J ∈ ValidModDirOpenTCC strict ↔
      ∃ r < 2 ^ (normModulator J).length, checkModSubset strict J r = true := by
  classical
  set V := J.tgraph.distinctVerts
  set A := dirReachArcs strict J.tgraph
  set S := normModulator J
  have hS_set : {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ S} =
      {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ J.modulator} := by
    ext v
    simp [S, normModulator, TemporalGraphData.mem_distinctVerts, v.2]
  have hS_sub : S <+ V := List.filter_sublist
  have hS_nd : S.Nodup := J.tgraph.nodup_distinctVerts.sublist hS_sub
  constructor
  · rintro ⟨hmod, C, hkC, hopenC⟩
    dsimp only at hkC hopenC
    have hcliqueC := (J.tgraph.toDirTemporalGraph.isOpenTCC_iff_isBidirectionalClique strict C).mp
      hopenC
    rw [Digraph.isBidirectionalClique_iff] at hcliqueC
    let C_val : Finset ℕ := C.map ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨r, hr, hmask⟩ := exists_maskSublist_eq_filter S (fun x ↦ decide (x ∈ C_val))
    refine ⟨r, hr, ?_⟩
    unfold checkModSubset
    have hbad_none : findBadModTriple V A S = none :=
      (findBadModTriple_eq_none_iff strict J.tgraph S).mpr (hS_set.symm ▸ hmod)
    set S' := maskSublist S r
    have hS'_eq : S' = S.filter (fun x ↦ decide (x ∈ C_val)) := hmask
    have hS'_nd : S'.Nodup := (maskSublist_sublist S r).nodup hS_nd
    have hS'_memC : ∀ x ∈ S', x ∈ C_val := by
      intro x hx
      rw [hS'_eq, List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2
    have hmemC_adj : ∀ {x y : ℕ}, x ∈ C_val → y ∈ C_val → (x, y) ∈ A ∧ (y, x) ∈ A := by
      intro x y hx hy
      obtain ⟨ux, huxC, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨uy, huyC, rfl⟩ := Finset.mem_map.mp hy
      by_cases hxy : ux = uy
      · subst hxy
        have hrefl : (J.tgraph.toDirTemporalGraph.reachabilityDigraph strict).Adj ux ux :=
          (DirectedTemporalGraph.reachabilityDigraph_adj _ _ _ _).mpr
            (J.tgraph.toDirTemporalGraph.reaches_refl strict ux)
        exact ⟨(mem_dirReachArcs_iff strict J.tgraph).mpr ⟨ux.2, ux.2, hrefl⟩,
          (mem_dirReachArcs_iff strict J.tgraph).mpr ⟨ux.2, ux.2, hrefl⟩⟩
      · obtain ⟨h1, h2⟩ := hcliqueC huxC huyC hxy
        exact ⟨(mem_dirReachArcs_iff strict J.tgraph).mpr ⟨ux.2, uy.2, h1⟩,
          (mem_dirReachArcs_iff strict J.tgraph).mpr ⟨uy.2, ux.2, h2⟩⟩
    have hS'_clique : isBidirCliqueBool A S' = true := by
      unfold isBidirCliqueBool
      rw [List.all_eq_true]
      intro u hu
      rw [List.all_eq_true]
      intro v hv
      obtain ⟨huv, hvu⟩ := hmemC_adj (hS'_memC u hu) (hS'_memC v hv)
      simp [huv, hvu]
    change (!(findBadModTriple V A S).isSome && isBidirCliqueBool A S' &&
      (decide (J.k ≤ S'.length) ||
        (V.filter fun v ↦
            (!decide (v ∈ S)) && S'.all fun s ↦ decide ((s, v) ∈ A) && decide ((v, s) ∈ A)).any
          fun v ↦ decide (J.k - S'.length ≤
            ((V.filter fun w ↦
                (!decide (w ∈ S)) && S'.all fun s ↦ decide ((s, w) ∈ A) && decide ((w,
                  s) ∈ A)).filter
              fun w ↦ decide ((v, w) ∈ A) && decide ((w, v) ∈ A)).length))) = true
    simp only [hbad_none, Option.isSome_none, Bool.not_false, hS'_clique, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    by_cases hkS' : J.k ≤ S'.length
    · exact Or.inl hkS'
    · right
      let R_fin : Finset ℕ := C_val \ S.toFinset
      have hS'_fin : S'.toFinset = C_val ∩ S.toFinset := by
        ext x
        simp only [hS'_eq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          Finset.mem_inter]
        exact and_comm
      have hcard_split : C_val.card = S'.length + R_fin.card := by
        rw [← List.toFinset_card_of_nodup hS'_nd, hS'_fin]
        exact (Finset.card_inter_add_card_sdiff C_val S.toFinset).symm
      have hC_card : C_val.card = C.card := Finset.card_map _
      have hR_pos : 0 < R_fin.card := by omega
      obtain ⟨v, hvR⟩ := Finset.card_pos.mp hR_pos
      let V' := V.filter fun u ↦
        (!decide (u ∈ S)) && S'.all fun s ↦ decide ((s, u) ∈ A) && decide ((u, s) ∈ A)
      have hR_in_V' : ∀ w ∈ R_fin, w ∈ V' := by
        intro w hwR
        obtain ⟨hwC, hwS⟩ := Finset.mem_sdiff.mp hwR
        obtain ⟨uw, _, rfl⟩ := Finset.mem_map.mp hwC
        have hwV : uw.1 ∈ V := TemporalGraphData.mem_distinctVerts.mpr uw.2
        simp only [V', List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq]
        refine ⟨hwV, by simpa using hwS, fun s hs ↦ hmemC_adj (hS'_memC s hs) hwC⟩
      refine ⟨v, hR_in_V' v hvR, ?_⟩
      let K := V'.filter fun w ↦ decide ((v, w) ∈ A) && decide ((w, v) ∈ A)
      have hK_nd : K.Nodup :=
        (J.tgraph.nodup_distinctVerts.sublist List.filter_sublist).sublist List.filter_sublist
      have hR_sub_K : R_fin ⊆ K.toFinset := by
        intro w hwR
        simp only [K, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hR_in_V' w hwR, hmemC_adj (Finset.mem_sdiff.mp hvR).1 (Finset.mem_sdiff.mp hwR).1⟩
      have hK_ge : R_fin.card ≤ K.length := by
        rw [← List.toFinset_card_of_nodup hK_nd]
        exact Finset.card_le_card hR_sub_K
      dsimp only [K, V'] at hK_ge
      omega
  · rintro ⟨r, _, hcheck⟩
    unfold checkModSubset at hcheck
    set S' := maskSublist S r
    let V' := V.filter fun u ↦
      (!decide (u ∈ S)) && S'.all fun s ↦ decide ((s, u) ∈ A) && decide ((u, s) ∈ A)
    change (!(findBadModTriple V A S).isSome && isBidirCliqueBool A S' &&
      (decide (J.k ≤ S'.length) ||
        V'.any fun v ↦ decide (J.k - S'.length ≤
          (V'.filter fun w ↦ decide ((v, w) ∈ A) && decide ((w, v) ∈ A)).length))) = true at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcheck
    rcases hcheck with ⟨⟨hbad_none, hS'_clique⟩, hbranch⟩
    have hmodS : Digraph.IsTransitivityModulator
        (J.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ S} :=
      (findBadModTriple_eq_none_iff strict J.tgraph S).mp hbad_none
    have hmodJ : Digraph.IsTransitivityModulator
        (J.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ J.modulator} :=
      hS_set ▸ hmodS
    refine ⟨hmodJ, ?_⟩
    have hS'_sub_S : S' <+ S := maskSublist_sublist S r
    have hS'_sub_V : S' <+ V := hS'_sub_S.trans hS_sub
    have hS'_nd : S'.Nodup := hS'_sub_V.nodup J.tgraph.nodup_distinctVerts
    have hS'_adj : ∀ {x y : ℕ}, x ∈ S' → y ∈ S' → x ≠ y → (x, y) ∈ A ∧ (y, x) ∈ A := by
      intro x y hx hy hne
      unfold isBidirCliqueBool at hS'_clique
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hS'_clique
      exact (hS'_clique x hx y hy).resolve_left hne
    have hex_L : ∃ L : List ℕ, L.Nodup ∧ (∀ x ∈ L, x ∈ J.tgraph.vertices) ∧ J.k ≤ L.length ∧
        ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (x, y) ∈ A ∧ (y, x) ∈ A := by
      rcases hbranch with hkS' | ⟨v, hvV', hkK⟩
      · refine ⟨S', hS'_nd,
          fun x hx ↦ TemporalGraphData.mem_distinctVerts.mp (hS'_sub_V.subset hx),
          hkS', fun x hx y hy hne ↦ hS'_adj hx hy hne⟩
      · let K := V'.filter fun w ↦ decide ((v, w) ∈ A) && decide ((w, v) ∈ A)
        have hV'_nd : V'.Nodup := J.tgraph.nodup_distinctVerts.sublist List.filter_sublist
        have hK_nd : K.Nodup := hV'_nd.sublist List.filter_sublist
        have hdisj : List.Disjoint S' K := by
          intro x hxS' hxK
          have hxS : x ∈ S := hS'_sub_S.subset hxS'
          have hxV' : x ∈ V' := (List.mem_filter.mp hxK).1
          simp only [V', List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hxV'
          exact hxV'.2.1 hxS
        have hv_info : v ∈ V ∧ v ∉ S := by
          dsimp only [V'] at hvV'
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hvV'
          exact ⟨hvV'.1, hvV'.2.1⟩
        have hv_vert : v ∈ J.tgraph.vertices := TemporalGraphData.mem_distinctVerts.mp hv_info.1
        have hK_adj : ∀ {w₁ w₂ : ℕ}, w₁ ∈ K → w₂ ∈ K → w₁ ≠ w₂ → (w₁, w₂) ∈ A ∧ (w₂, w₁) ∈ A := by
          intro w₁ w₂ hw₁ hw₂ _
          simp only [K, V', List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, decide_eq_true_eq] at hw₁ hw₂
          have hw₁V := TemporalGraphData.mem_distinctVerts.mp hw₁.1.1
          have hw₂V := TemporalGraphData.mem_distinctVerts.mp hw₂.1.1
          have hmod_iff := (Digraph.isTransitivityModulator_iff _ _).mp hmodS
          have h_w1_v := ((mem_dirReachArcs_iff strict J.tgraph).mp hw₁.2.2).2.2
          have h_v_w2 := ((mem_dirReachArcs_iff strict J.tgraph).mp hw₂.2.1).2.2
          have h_w2_v := ((mem_dirReachArcs_iff strict J.tgraph).mp hw₂.2.2).2.2
          have h_v_w1 := ((mem_dirReachArcs_iff strict J.tgraph).mp hw₁.2.1).2.2
          have h12 := hmod_iff (u := ⟨w₁, hw₁V⟩) (v := ⟨v, hv_vert⟩) (w := ⟨w₂, hw₂V⟩)
            hw₁.1.2.1 hv_info.2 hw₂.1.2.1 h_w1_v h_v_w2
          have h21 := hmod_iff (u := ⟨w₂, hw₂V⟩) (v := ⟨v, hv_vert⟩) (w := ⟨w₁, hw₁V⟩)
            hw₂.1.2.1 hv_info.2 hw₁.1.2.1 h_w2_v h_v_w1
          exact ⟨(mem_dirReachArcs_iff strict J.tgraph).mpr ⟨hw₁V, hw₂V, h12⟩,
            (mem_dirReachArcs_iff strict J.tgraph).mpr ⟨hw₂V, hw₁V, h21⟩⟩
        have hSK_adj : ∀ {s w : ℕ}, s ∈ S' → w ∈ K → (s, w) ∈ A ∧ (w, s) ∈ A := by
          intro s w hs hw
          have hwV' : w ∈ V' := (List.mem_filter.mp hw).1
          simp only [V', List.mem_filter, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq] at hwV'
          exact hwV'.2.2 s hs
        refine ⟨S' ++ K, List.nodup_append.mpr ⟨hS'_nd, hK_nd, fun a ha b hb hab ↦
            hdisj ha (hab ▸ hb)⟩, fun x hx ↦ ?_,
          by rw [List.length_append]; dsimp only [K] at hkK ⊢; omega,
          fun x hx y hy hne ↦ ?_⟩
        · rcases List.mem_append.mp hx with hxS' | hxK
          · exact TemporalGraphData.mem_distinctVerts.mp (hS'_sub_V.subset hxS')
          · exact TemporalGraphData.mem_distinctVerts.mp
              ((List.mem_filter.mp (List.mem_filter.mp hxK).1).1)
        · rcases List.mem_append.mp hx with hxS' | hxK <;>
            rcases List.mem_append.mp hy with hyS' | hyK
          · exact hS'_adj hxS' hyS' hne
          · exact hSK_adj hxS' hyK
          · exact (hSK_adj hyS' hxK).symm
          · exact hK_adj hxK hyK hne
    obtain ⟨L, hL_nd, hL_vert, hkL, hL_adj⟩ := hex_L
    let C : Finset {v // v ∈ J.tgraph.vertices} := L.toFinset.subtype (· ∈ J.tgraph.vertices)
    have hC_card : C.card = L.length := by
      have hmap : C.map ⟨Subtype.val, Subtype.val_injective⟩ = L.toFinset := by
        ext x
        simp only [C, Finset.mem_map, Finset.mem_subtype, List.mem_toFinset]
        exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hL_vert x hx⟩, hx, rfl⟩⟩
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
        List.toFinset_card_of_nodup hL_nd]
    refine ⟨C, hC_card ▸ hkL,
      (J.tgraph.toDirTemporalGraph.isOpenTCC_iff_isBidirectionalClique strict C).mpr ?_⟩
    rw [Digraph.isBidirectionalClique_iff]
    intro u hu v hv huv
    have huL : u.1 ∈ L := by simpa [C] using hu
    have hvL : v.1 ∈ L := by simpa [C] using hv
    obtain ⟨h1, h2⟩ := hL_adj u.1 huL v.1 hvL (Subtype.coe_ne_coe.mpr huv)
    exact ⟨((mem_dirReachArcs_iff strict J.tgraph).mp h1).2.2,
      ((mem_dirReachArcs_iff strict J.tgraph).mp h2).2.2⟩

/-- **Lemma (`\label{tvd algo if set known}`, directed, `Main-Transitivity.tex:486`)**:
given an `Open-TCC` instance `I = (𝒢, k)` and a transitivity modulator `S` of `G_R`, `I` is
decidable in time $2^{|S|} \cdot |I|^{\mathcal{O}(1)}$. -/
theorem decidableInExpTime_validModDirOpenTCC (strict : Bool) :
    DecidableInExpTime (ValidModDirOpenTCC strict) encModulatorTCCInstance
      (fun J ↦ J.modulator.toFinset.card) 1 := by
  let B : Set (ModulatorTCCInstance × ℕ) := {p | checkModSubset strict p.1 p.2 = true}
  have hB : DecidableInExpTime B (encPair encModulatorTCCInstance encNat) (fun _ ↦ 0) 0 :=
    DecidableInExpTime.of_computableInPolyTime (computableInPolyTime_checkModSubset strict)
      (fun _ ↦ Iff.rfl)
  have hexh := DecidableInExpTime.of_exhaustiveSearch
    (A := ValidModDirOpenTCC strict) (B := B)
    (encA := encModulatorTCCInstance) (encB := encPair encModulatorTCCInstance encNat)
    (μA := fun J ↦ J.modulator.toFinset.card) (μB := fun _ ↦ 0)
    (f := id) (ν := fun J ↦ (normModulator J).length)
    id' ((length_list encNat).comp computableInPolyTime_normModulator)
    (mem_ValidModDirOpenTCC_iff_exists_mask strict)
    (c := 0) (fun _ _ ↦ by simp)
    (M := 1) (K := 0) (fun J ↦ by simpa using normModulator_length_le_card J)
    (δ := 0) le_rfl hB
  simpa using hexh

private def symModInst (J : ModulatorTCCInstance) : ModulatorTCCInstance :=
  ⟨J.tgraph.symmetrizeSnapshots, J.k, J.modulator⟩

private theorem computableInPolyTime_symModInst :
    ComputableInPolyTime symModInst encModulatorTCCInstance encModulatorTCCInstance := by
  convert encModulatorTCCInstance_mk_polyTime
    (TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp
      (encModulatorTCCInstance_tgraph_polyTime id'))
    (encModulatorTCCInstance_k_polyTime id')
    (encModulatorTCCInstance_modulator_polyTime id') using 1
  funext _
  rfl

/-- **Lemma (`\label{tvd algo if set known}`, undirected, `Main-Transitivity.tex:486`)**:
given an undirected `Open-TCC` instance `I = (𝒢, k)` and a transitivity modulator `S` of `G_R`,
`I` is decidable in time $2^{|S|} \cdot |I|^{\mathcal{O}(1)}$. -/
theorem decidableInExpTime_validModOpenTCC (strict : Bool) :
    DecidableInExpTime (ValidModOpenTCC strict) encModulatorTCCInstance
      (fun J ↦ J.modulator.toFinset.card) 1 := by
  obtain ⟨E, hdir⟩ := decidableInExpTime_validModDirOpenTCC strict
  obtain ⟨g, hgA, hgTime⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hdir
  have hgExp : ComputableInExpTime g encModulatorTCCInstance encBool
      (fun J ↦ J.modulator.toFinset.card) 1 :=
    ⟨E, hgTime.mono 1 (fun _ ↦ by push_cast; linarith) (fun _ ↦ by positivity)⟩
  obtain ⟨E', hcompO⟩ := hgExp.of_reduction (μA := fun J ↦ J.modulator.toFinset.card)
    computableInPolyTime_symModInst (c := 1) (fun J ↦ by dsimp [symModInst]; omega) (by norm_num)
  refine ⟨E', decidableInTimeO_iff_exists_computableInTimeO.mpr ⟨g ∘ symModInst, fun J ↦ ?_,
    hcompO.mono 1 (fun _ ↦ by push_cast; rw [one_mul, one_mul]; linarith)
      (fun _ ↦ by positivity)⟩⟩
  rw [Function.comp_apply, ← hgA (symModInst J)]
  simp only [ValidModOpenTCC, ValidModDirOpenTCC, Set.mem_ofPred_eq, symModInst,
    mem_OpenTCC_iff_symmetrizeSnapshots, undir_reachabilityDigraph_eq]
  rw [← TemporalGraphData.toDirTemporalGraph_symmetrizeSnapshots]
  rfl

/-- Explicit Boolean solver for modulator-equipped directed `Open-TCC` running in time
$2^{|S|} \cdot |J|^{\mathcal{O}(1)}$ and deciding `(J.tgraph, J.k) ∈ DirOpenTCC strict` whenever
`J.modulator` is a transitivity modulator of `G_R`. -/
theorem exists_solver_dirOpenTCC_with_modulator (strict : Bool) :
    ∃ (solve : ModulatorTCCInstance → Bool) (E : ℕ),
      ComputableInTimeO solve encModulatorTCCInstance encBool
        (fun J ↦ (2 : ℝ) ^ J.modulator.toFinset.card *
          ((encModulatorTCCInstance J).length + 1) ^ E) ∧
      ∀ J : ModulatorTCCInstance,
        Digraph.IsTransitivityModulator (J.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
          {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ J.modulator} →
        (solve J = true ↔ ⟨J.tgraph, J.k⟩ ∈ DirOpenTCC strict) := by
  obtain ⟨E, hdec⟩ := decidableInExpTime_validModDirOpenTCC strict
  obtain ⟨solve, hiff, htime⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hdec
  refine ⟨solve, E, htime.mono 1 (fun J ↦ ?_) (fun _ ↦ by positivity), fun J hmod ↦ ?_⟩
  · push_cast; rw [one_mul, one_mul, Real.rpow_natCast]; linarith
  · rw [← hiff J]
    simp [ValidModDirOpenTCC, hmod]

/-- Explicit Boolean solver for modulator-equipped undirected `Open-TCC` running in time
$2^{|S|} \cdot |J|^{\mathcal{O}(1)}$. -/
theorem exists_solver_openTCC_with_modulator (strict : Bool) :
    ∃ (solve : ModulatorTCCInstance → Bool) (E : ℕ),
      ComputableInTimeO solve encModulatorTCCInstance encBool
        (fun J ↦ (2 : ℝ) ^ J.modulator.toFinset.card *
          ((encModulatorTCCInstance J).length + 1) ^ E) ∧
      ∀ J : ModulatorTCCInstance,
        Digraph.IsTransitivityModulator (J.tgraph.toTemporalGraph.reachabilityDigraph strict)
          {v : {v // v ∈ J.tgraph.vertices} | v.1 ∈ J.modulator} →
        (solve J = true ↔ ⟨J.tgraph, J.k⟩ ∈ OpenTCC strict) := by
  obtain ⟨E, hdec⟩ := decidableInExpTime_validModOpenTCC strict
  obtain ⟨solve, hiff, htime⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hdec
  refine ⟨solve, E, htime.mono 1 (fun J ↦ ?_) (fun _ ↦ by positivity), fun J hmod ↦ ?_⟩
  · push_cast; rw [one_mul, one_mul, Real.rpow_natCast]; linarith
  · rw [← hiff J]
    simp [ValidModOpenTCC, hmod]

/-! ### Theorem `\label{algo tvd}`: `Open-TCC` in $3^{\delta_{\mathrm{vd}}}$ FPT Time -/

/-- Reusable composition lemma: any polytime-sized transitivity modulator constructor running in
`B ^ (μ I) · |I|^E` time (with `B ≥ 2` and `2 ^ |mod I| ≤ B ^ (μ I)`) composes with Lemma
`\ref{tvd algo if set known}` to decide `DirOpenTCC strict` in time `B ^ (μ I) · |I|^{E'}`. -/
theorem decidableInTimeO_dirOpenTCC_of_modulator_builder (strict : Bool)
    {modFn : TemporalGraphData → List ℕ} {μ : TemporalGraphData → ℕ} {B : ℝ} {E₁ : ℕ}
    (hB : 2 ≤ B)
    (hmodO : ComputableInTimeO modFn encTemporalGraphData (encList encNat)
      (fun 𝒢 ↦ B ^ (μ 𝒢) * ((encTemporalGraphData 𝒢).length + 1) ^ E₁))
    (hsub : ∀ 𝒢, modFn 𝒢 <+ 𝒢.distinctVerts)
    (hvalid : ∀ 𝒢, Digraph.IsTransitivityModulator
      (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ modFn 𝒢})
    (hcard : ∀ 𝒢, (2 : ℝ) ^ (modFn 𝒢).toFinset.card ≤ B ^ (μ 𝒢)) :
    ∃ E : ℕ, DecidableInTimeO (DirOpenTCC strict) encTCCInstance
      (fun I ↦ B ^ (μ I.tgraph) * ((encTCCInstance I).length + 1) ^ E) := by
  obtain ⟨solve, E₂, hsolveT, hsolveSpec⟩ := exists_solver_dirOpenTCC_with_modulator strict
  obtain ⟨t_solve, k₂, hsolveO, ht_solve⟩ := hsolveT.exists_computableInO
  obtain ⟨t_mod, k₁, hmod_inO, ht_mod⟩ := hmodO.exists_computableInO
  obtain ⟨dG, _, hG_deg⟩ := (encTCCInstance_tgraph_polyTime id').exists_degree
  obtain ⟨dk, _, hk_deg⟩ := (encTCCInstance_k_polyTime id').exists_degree
  let buildPair : TCCInstance → (TemporalGraphData × ℕ) × List ℕ :=
    fun I ↦ ((I.tgraph, I.k), modFn I.tgraph)
  have hpairO := (hG_deg.inO.prod hk_deg.inO).prod (hmod_inO.comp hG_deg.inO)
  let packMod : (TemporalGraphData × ℕ) × List ℕ → ModulatorTCCInstance :=
    fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
  let encMidPair := encPair (encPair encTemporalGraphData encNat) (encList encNat)
  have hpack_poly : ComputableInPolyTime packMod encMidPair encModulatorTCCInstance :=
    encModulatorTCCInstance_mk_polyTime
      ((fst encTemporalGraphData encNat).comp
        (fst (encPair encTemporalGraphData encNat) (encList encNat)))
      ((snd encTemporalGraphData encNat).comp
        (fst (encPair encTemporalGraphData encNat) (encList encNat)))
      (snd (encPair encTemporalGraphData encNat) (encList encNat))
  obtain ⟨dP, _, hpack_deg⟩ := hpack_poly.exists_degree
  have hbuildO := hpack_deg.inO.comp hpairO
  have hfullO := hsolveO.comp hbuildO
  obtain ⟨cV, dV, hV_len⟩ :=
    TemporalGraphData.computableInPolyTime_distinctVerts.polyBounded_length.exists_le
  have hmid_poly : PolyBounded (fun I : TCCInstance ↦ (encTCCInstance I).length)
      (fun I ↦ 16 * ((encTCCInstance I).length +
        cV * ((encTCCInstance I).length + 1) ^ dV + 4)) := by
    growth_poly
  obtain ⟨cM, dM, hM_le⟩ := hmid_poly.exists_le
  have hJ_len : ∀ I : TCCInstance,
      (encModulatorTCCInstance (packMod (buildPair I))).length ≤
        cM * ((encTCCInstance I).length + 1) ^ dM := by
    intro I
    refine (?_ : _ ≤ 16 * ((encTCCInstance I).length +
      cV * ((encTCCInstance I).length + 1) ^ dV + 4)).trans (hM_le I)
    have h1 : (encTemporalGraphData I.tgraph).length ≤ (encTCCInstance I).length :=
      encTCCInstance_tgraph_length_le I
    have h2 : (encNat I.k).length ≤ (encTCCInstance I).length :=
      encTCCInstance_k_length_le I
    have h3 : (encList encNat (modFn I.tgraph)).length ≤
        cV * ((encTCCInstance I).length + 1) ^ dV :=
      (length_encList_sublist encNat (hsub I.tgraph)).trans
        ((hV_len I.tgraph).trans
          (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) dV)))
    dsimp only [packMod, buildPair]
    rw [encModulatorTCCInstance_apply]
    enc_len
  have hpair_len : ∀ I : TCCInstance,
      (encMidPair (buildPair I)).length ≤ cM * ((encTCCInstance I).length + 1) ^ dM := by
    intro I
    refine (?_ : _ ≤ 16 * ((encTCCInstance I).length +
      cV * ((encTCCInstance I).length + 1) ^ dV + 4)).trans (hM_le I)
    have h1 : (encTemporalGraphData I.tgraph).length ≤ (encTCCInstance I).length :=
      encTCCInstance_tgraph_length_le I
    have h2 : (encNat I.k).length ≤ (encTCCInstance I).length :=
      encTCCInstance_k_length_le I
    have h3 : (encList encNat (modFn I.tgraph)).length ≤
        cV * ((encTCCInstance I).length + 1) ^ dV :=
      (length_encList_sublist encNat (hsub I.tgraph)).trans
        ((hV_len I.tgraph).trans
          (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) dV)))
    dsimp only [encMidPair, buildPair]
    enc_len
  let E := dG + dk + E₁ + dM * dP + dM * E₂ + 1
  let C : ℕ := 3 + 2 * k₁ + (cM + 1) ^ dP + k₂ * (cM + 1) ^ E₂ + k₂
  refine ⟨E, (DecidableInTimeO.of_computableInO hfullO
    (fun I ↦ (hsolveSpec (packMod (buildPair I)) (hvalid I.tgraph)).symm)
    fun _ ↦ le_rfl).mono C (fun I ↦ ?_) (fun _ ↦ by positivity)⟩
  set L := (encTCCInstance I).length
  let X : ℝ := B ^ (μ I.tgraph) * ((L : ℝ) + 1) ^ E
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB1 : 1 ≤ B ^ (μ I.tgraph) := one_le_pow₀ (by linarith)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hL_ge)
  have hpow_mono : ∀ e ≤ E, ((L : ℝ) + 1) ^ e ≤ X := by
    intro e he
    dsimp only [X]
    exact (pow_le_pow_right₀ hL_ge he).trans (le_mul_of_one_le_left (by positivity) hB1)
  have h1 : ((L : ℝ) + 1) ^ dG ≤ X := hpow_mono dG (by dsimp [E]; omega)
  have h2 : ((L : ℝ) + 1) ^ dk ≤ X := hpow_mono dk (by dsimp [E]; omega)
  have ht_mod_I : (t_mod I.tgraph : ℝ) ≤ ((2 * k₁ : ℕ) : ℝ) * X := by
    have htg := ht_mod I.tgraph
    have hlenG : ((encTemporalGraphData I.tgraph).length : ℝ) + 1 ≤ (L : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (encTCCInstance_tgraph_length_le I) 1
    have hpE₁ : (((encTemporalGraphData I.tgraph).length : ℝ) + 1) ^ E₁ ≤ ((L : ℝ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) hlenG E₁).trans
        (pow_le_pow_right₀ hL_ge (by dsimp [E]; omega))
    have hm := mul_le_mul_of_nonneg_left hpE₁
      (by positivity : (0 : ℝ) ≤ (k₁ : ℝ) * B ^ (μ I.tgraph))
    have hk1_le : (k₁ : ℝ) ≤ (k₁ : ℝ) * X := le_mul_of_one_le_right (Nat.cast_nonneg k₁) hX1
    push_cast
    dsimp only [X] at hk1_le ⊢
    linarith
  have hpack_t : (((encMidPair (buildPair I)).length : ℝ) + 1) ^ dP ≤
      ((cM + 1) ^ dP : ℕ) * X := by
    have hbase : (encMidPair (buildPair I)).length + 1 ≤ (cM + 1) * (L + 1) ^ dM := by
      have hp1 := Nat.one_le_pow dM (L + 1) (Nat.succ_pos _)
      have hp2 := hpair_len I
      nlinarith
    have hp : ((encMidPair (buildPair I)).length + 1) ^ dP ≤
        (cM + 1) ^ dP * (L + 1) ^ (dM * dP) := by
      calc ((encMidPair (buildPair I)).length + 1) ^ dP
          ≤ ((cM + 1) * (L + 1) ^ dM) ^ dP := Nat.pow_le_pow_left hbase dP
        _ = (cM + 1) ^ dP * (L + 1) ^ (dM * dP) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have hp_r : (((encMidPair (buildPair I)).length : ℝ) + 1) ^ dP ≤
        ((cM + 1) ^ dP : ℕ) * ((L : ℝ) + 1) ^ (dM * dP) := by exact_mod_cast hp
    exact hp_r.trans (mul_le_mul_of_nonneg_left
      (hpow_mono (dM * dP) (by dsimp [E]; omega)) (Nat.cast_nonneg _))
  have hsolve_t : (t_solve (packMod (buildPair I)) : ℝ) ≤
      ((k₂ * (cM + 1) ^ E₂ + k₂ : ℕ) : ℝ) * X := by
    have hts := ht_solve (packMod (buildPair I))
    have hbase : (encModulatorTCCInstance (packMod (buildPair I))).length + 1 ≤
        (cM + 1) * (L + 1) ^ dM := by
      have hp1 := Nat.one_le_pow dM (L + 1) (Nat.succ_pos _)
      have hp2 := hJ_len I
      nlinarith
    have hp : ((encModulatorTCCInstance (packMod (buildPair I))).length + 1) ^ E₂ ≤
        (cM + 1) ^ E₂ * (L + 1) ^ (dM * E₂) := by
      calc ((encModulatorTCCInstance (packMod (buildPair I))).length + 1) ^ E₂
          ≤ ((cM + 1) * (L + 1) ^ dM) ^ E₂ := Nat.pow_le_pow_left hbase E₂
        _ = (cM + 1) ^ E₂ * (L + 1) ^ (dM * E₂) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have hp_r : (((encModulatorTCCInstance (packMod (buildPair I))).length : ℝ) + 1) ^ E₂ ≤
        ((cM + 1) ^ E₂ : ℕ) * ((L : ℝ) + 1) ^ (dM * E₂) := by exact_mod_cast hp
    have hp_E : (((encModulatorTCCInstance (packMod (buildPair I))).length : ℝ) + 1) ^ E₂ ≤
        ((cM + 1) ^ E₂ : ℕ) * ((L : ℝ) + 1) ^ E :=
      hp_r.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL_ge (by dsimp [E]; omega)) (Nat.cast_nonneg _))
    have hcard_I : (2 : ℝ) ^ (packMod (buildPair I)).modulator.toFinset.card ≤ B ^ (μ I.tgraph) :=
      hcard I.tgraph
    have hprod := mul_le_mul hcard_I hp_E (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg k₂)
    have hk2_le : (k₂ : ℝ) ≤ (k₂ : ℝ) * X := le_mul_of_one_le_right (Nat.cast_nonneg k₂) hX1
    dsimp only [X] at hk2_le ⊢
    push_cast at hm hts ⊢
    have hring : (k₂ : ℝ) * (B ^ (μ I.tgraph) * (((cM : ℝ) + 1) ^ E₂ * ((L : ℝ) + 1) ^ E)) +
        (k₂ : ℝ) * (B ^ (μ I.tgraph) * ((L : ℝ) + 1) ^ E) =
        ((k₂ : ℝ) * ((cM : ℝ) + 1) ^ E₂ + k₂) * (B ^ (μ I.tgraph) * ((L : ℝ) + 1) ^ E) := by ring
    linarith
  change (((((L + 1) ^ dG + (L + 1) ^ dk) + ((L + 1) ^ dG + t_mod I.tgraph)) +
    ((encMidPair (buildPair I)).length + 1) ^ dP +
    t_solve (packMod (buildPair I)) : ℕ) : ℝ) ≤ (C : ℝ) * X + C
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hCX : (C : ℝ) * X = 3 * X + ((2 * k₁ : ℕ) : ℝ) * X + (((cM + 1) ^ dP : ℕ) : ℝ) * X +
      ((k₂ * (cM + 1) ^ E₂ + k₂ : ℕ) : ℝ) * X := by
    dsimp only [C]; push_cast; ring
  rw [hCX]
  push_cast at ht_mod_I hpack_t hsolve_t hCX ⊢
  linarith

/-- **Theorem (`\label{algo tvd}`, directed, `Main-Transitivity.tex:680`)**:
directed `Open-TCC` (both strict and non-strict) can be solved in time
$3^{\delta_{\mathrm{vd}}} \cdot |I|^{\mathcal{O}(1)}$. -/
theorem decidableInTimeO_dirOpenTCC_tvd (strict : Bool) :
    ∃ E : ℕ, DecidableInTimeO (DirOpenTCC strict) encTCCInstance
      (fun I ↦ (3 : ℝ) ^ (I.tgraph.dirTvd strict) * ((encTCCInstance I).length + 1) ^ E) := by
  obtain ⟨E₁, hmod⟩ := computableInTimeO_computeDirMinModulator strict
  refine decidableInTimeO_dirOpenTCC_of_modulator_builder strict (by norm_num) hmod
    (fun 𝒢 ↦ (computeDirMinModulator_spec strict 𝒢).1)
    (fun 𝒢 ↦ (computeDirMinModulator_spec strict 𝒢).2.2.2)
    (fun 𝒢 ↦ ?_)
  have hspec := computeDirMinModulator_spec strict 𝒢
  have hcard : (computeDirMinModulator strict 𝒢).toFinset.card = 𝒢.dirTvd strict :=
    (List.toFinset_card_of_nodup hspec.2.1).trans hspec.2.2.1
  rw [hcard]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Exponential-rate form of Theorem `\label{algo tvd}` (directed): exponent $\log_2 3$. -/
theorem decidableInExpTime_dirOpenTCC_tvd (strict : Bool) :
    DecidableInExpTime (DirOpenTCC strict) encTCCInstance (fun I ↦ I.tgraph.dirTvd strict)
      (Real.logb 2 3) := by
  obtain ⟨E, h⟩ := decidableInTimeO_dirOpenTCC_tvd strict
  refine ⟨E, h.mono 1 (fun I ↦ ?_) (fun _ ↦ by positivity)⟩
  push_cast
  rw [one_mul, two_rpow_logb_eq_pow (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Directed `Open-TCC` belongs to `FPT` parameterized by `dirTvd`. -/
theorem dirOpenTCC_mem_FPT_tvd (strict : Bool) :
    DirOpenTCC strict ∈ FPT encTCCInstance (fun I ↦ I.tgraph.dirTvd strict) :=
  (decidableInExpTime_dirOpenTCC_tvd strict).mem_FPT

private def symTCCInst (I : TCCInstance) : TCCInstance :=
  ⟨I.tgraph.symmetrizeSnapshots, I.k⟩

private theorem computableInPolyTime_symTCCInst :
    ComputableInPolyTime symTCCInst encTCCInstance encTCCInstance := by
  convert encTCCInstance_mk_polyTime
    (TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp
      (encTCCInstance_tgraph_polyTime id'))
    (encTCCInstance_k_polyTime id') using 1
  funext _
  rfl

/-- Exponential-rate form of Theorem `\label{algo tvd}` (undirected): exponent $\log_2 3$. -/
theorem decidableInExpTime_openTCC_tvd (strict : Bool) :
    DecidableInExpTime (OpenTCC strict) encTCCInstance (fun I ↦ I.tgraph.tvd strict)
      (Real.logb 2 3) := by
  obtain ⟨E, hdir⟩ := decidableInExpTime_dirOpenTCC_tvd strict
  obtain ⟨g, hgA, hgT⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hdir
  have hgExp : ComputableInExpTime g encTCCInstance encBool
      (fun I ↦ I.tgraph.dirTvd strict) (Real.logb 2 3) :=
    ⟨E, hgT.mono 1 (fun _ ↦ by push_cast; linarith) (fun _ ↦ by positivity)⟩
  have hlog_pos : 0 ≤ Real.logb 2 3 :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 3)
  obtain ⟨E', hcompO⟩ := hgExp.of_reduction (μA := fun I ↦ I.tgraph.tvd strict)
    computableInPolyTime_symTCCInst (c := 1)
    (fun I ↦ by
      dsimp only [symTCCInst]
      rw [← TemporalGraphData.tvd_eq_dirTvd_symmetrizeSnapshots]
      omega)
    hlog_pos
  refine ⟨E', decidableInTimeO_iff_exists_computableInTimeO.mpr ⟨g ∘ symTCCInst, fun I ↦ ?_,
    hcompO.mono 1 (fun _ ↦ by push_cast; rw [one_mul, one_mul]; linarith)
      (fun _ ↦ by positivity)⟩⟩
  rw [Function.comp_apply, ← hgA (symTCCInst I)]
  exact mem_OpenTCC_iff_symmetrizeSnapshots

/-- **Theorem (`\label{algo tvd}`, undirected, `Main-Transitivity.tex:680`)**:
undirected `Open-TCC` (both strict and non-strict) can be solved in time
$3^{\delta_{\mathrm{vd}}} \cdot |I|^{\mathcal{O}(1)}$. -/
theorem decidableInTimeO_openTCC_tvd (strict : Bool) :
    ∃ E : ℕ, DecidableInTimeO (OpenTCC strict) encTCCInstance
      (fun I ↦ (3 : ℝ) ^ (I.tgraph.tvd strict) * ((encTCCInstance I).length + 1) ^ E) := by
  obtain ⟨E, h⟩ := decidableInExpTime_openTCC_tvd strict
  refine ⟨E, h.mono 1 (fun I ↦ ?_) (fun _ ↦ by positivity)⟩
  push_cast
  rw [one_mul, two_rpow_logb_eq_pow (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Undirected `Open-TCC` belongs to `FPT` parameterized by `tvd`. -/
theorem openTCC_mem_FPT_tvd (strict : Bool) :
    OpenTCC strict ∈ FPT encTCCInstance (fun I ↦ I.tgraph.tvd strict) :=
  (decidableInExpTime_openTCC_tvd strict).mem_FPT

/-! ### Unconditional Non-Degenerate Non-Vacuity Witness for Section 3.1 -/

/-- Non-degenerate 4-vertex temporal graph on `[0, 1, 2, 3]` with non-transitive reachability
(`tvd = 1`) and an open TCC `{0, 1, 2}` of size `3`. -/
def nonvacuityGraphSec3 : TemporalGraphData where
  vertices := [0, 1, 2, 3]
  snapshots := [[(0, 1), (1, 2), (0, 2)], [(2, 3)]]

/-- Unconditional joint-hypothesis witness for Proposition `\ref{compute tvd}`, Lemma
`\ref{tvd algo if set known}`, and Theorem `\ref{algo tvd}`: `nonvacuityGraphSec3` has `4` distinct
vertices, positive vertex-deletion distance `tvd true > 0`, and belongs to `OpenTCC true` at
`k = 3`. -/
theorem nonvacuity_sec3_algorithms :
    nonvacuityGraphSec3.distinctVerts.length = 4 ∧
      0 < nonvacuityGraphSec3.tvd true ∧
      (⟨nonvacuityGraphSec3, 3⟩ : TCCInstance) ∈ OpenTCC true := by
  have hv0 : (0 : ℕ) ∈ nonvacuityGraphSec3.vertices := by decide
  have hv1 : (1 : ℕ) ∈ nonvacuityGraphSec3.vertices := by decide
  have hv2 : (2 : ℕ) ∈ nonvacuityGraphSec3.vertices := by decide
  have hv3 : (3 : ℕ) ∈ nonvacuityGraphSec3.vertices := by decide
  have hlife : nonvacuityGraphSec3.toTemporalGraph.lifetime = 2 := rfl
  have hlifeD : nonvacuityGraphSec3.toTemporalGraph.toDirected.lifetime = 2 := rfl
  let s0 : Fin nonvacuityGraphSec3.snapshots.length := ⟨0, by dsimp [nonvacuityGraphSec3]; omega⟩
  let s1 : Fin nonvacuityGraphSec3.snapshots.length := ⟨1, by dsimp [nonvacuityGraphSec3]; omega⟩
  let t0 : Fin nonvacuityGraphSec3.toTemporalGraph.toDirected.lifetime := ⟨0, by rw [hlifeD]; omega⟩
  let t1 : Fin nonvacuityGraphSec3.toTemporalGraph.toDirected.lifetime := ⟨1, by rw [hlifeD]; omega⟩
  have mkReach0 : ∀ (u v : {v // v ∈ nonvacuityGraphSec3.vertices}),
      u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ nonvacuityGraphSec3.snapshots[0] ∨
        (v.1, u.1) ∈ nonvacuityGraphSec3.snapshots[0]) →
      (nonvacuityGraphSec3.toTemporalGraph.reachabilityDigraph true).Adj u v := by
    intro u v hmem
    have hadj : (nonvacuityGraphSec3.toTemporalGraph.snapshot s0).Adj u v :=
      (TemporalGraphData.toTemporalGraph_snapshot_adj nonvacuityGraphSec3 s0 u v).mpr hmem
    have hadjD : (nonvacuityGraphSec3.toTemporalGraph.toDirected.snapshot t0).Adj u v := hadj
    rw [TemporalGraph.reachabilityDigraph_adj, undir_reaches_iff,
      DirectedTemporalGraph.reaches_iff]
    exact ⟨DirectedTemporalGraph.TemporalPath.single true t0 hadjD⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [TemporalGraphData.length_distinctVerts]
    decide
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have htr := (Digraph.isTransitive_iff _).mp
      ((Digraph.transitivityVertexDeletionDist_eq_zero_iff _).mp h0)
    have hadj32 : (nonvacuityGraphSec3.toTemporalGraph.snapshot s1).Adj ⟨3, hv3⟩ ⟨2, hv2⟩ :=
      (TemporalGraphData.toTemporalGraph_snapshot_adj nonvacuityGraphSec3 s1
        ⟨3, hv3⟩ ⟨2, hv2⟩).mpr (by dsimp [s1]; decide)
    have h32 : (nonvacuityGraphSec3.toTemporalGraph.reachabilityDigraph true).Adj
        ⟨3, hv3⟩ ⟨2, hv2⟩ := by
      rw [TemporalGraph.reachabilityDigraph_adj, undir_reaches_iff,
        DirectedTemporalGraph.reaches_iff]
      exact ⟨DirectedTemporalGraph.TemporalPath.single true t1 hadj32⟩
    have h20 := mkReach0 ⟨2, hv2⟩ ⟨0, hv0⟩ (by dsimp; decide)
    have h30 : nonvacuityGraphSec3.toTemporalGraph.toDirected.Reaches true ⟨3, hv3⟩ ⟨0, hv0⟩ := by
      simpa only [TemporalGraph.reachabilityDigraph_adj, undir_reaches_iff] using htr h32 h20
    have hn30 : ¬nonvacuityGraphSec3.toTemporalGraph.toDirected.Reaches true
        ⟨3, hv3⟩ ⟨0, hv0⟩ := by
      have hne30 : (⟨3, hv3⟩ : {v // v ∈ nonvacuityGraphSec3.vertices}) ≠ ⟨0, hv0⟩ :=
        fun h ↦ by have hval := congrArg Subtype.val h; dsimp at hval; omega
      refine DirectedTemporalGraph.not_reaches_of_out_gt_in
        hne30 0 (fun t w hw ↦ ?_) (fun t u hu ↦ ?_)
      · have ht : t.1 < 2 := hlifeD ▸ t.2
        interval_cases h_t : t.1
        · exfalso
          have ht_eq : t = t0 := Fin.ext h_t
          rw [ht_eq] at hw
          have hw' : (nonvacuityGraphSec3.toTemporalGraph.snapshot s0).Adj ⟨3, hv3⟩ w := hw
          rw [TemporalGraphData.toTemporalGraph_snapshot_adj] at hw'
          simp [s0, nonvacuityGraphSec3] at hw'
        · omega
      · have ht : t.1 < 2 := hlifeD ▸ t.2
        interval_cases h_t : t.1
        · omega
        · exfalso
          have ht_eq : t = t1 := Fin.ext h_t
          rw [ht_eq] at hu
          have hu' : (nonvacuityGraphSec3.toTemporalGraph.snapshot s1).Adj u ⟨0, hv0⟩ := hu
          rw [TemporalGraphData.toTemporalGraph_snapshot_adj] at hu'
          simp [s1, nonvacuityGraphSec3] at hu'
    exact hn30 h30
  · refine ⟨{⟨0, hv0⟩, ⟨1, hv1⟩, ⟨2, hv2⟩}, by decide +revert, ?_⟩
    rw [TemporalGraph.isOpenTCC_iff_isBidirectionalClique, Digraph.isBidirectionalClique_iff]
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨mkReach0 _ _ (by dsimp; decide), mkReach0 _ _ (by dsimp; decide)⟩
    · exact ⟨mkReach0 _ _ (by dsimp; decide), mkReach0 _ _ (by dsimp; decide)⟩
    · exact ⟨mkReach0 _ _ (by dsimp; decide), mkReach0 _ _ (by dsimp; decide)⟩
    · exact absurd rfl hxy
    · exact ⟨mkReach0 _ _ (by dsimp; decide), mkReach0 _ _ (by dsimp; decide)⟩
    · exact ⟨mkReach0 _ _ (by dsimp; decide), mkReach0 _ _ (by dsimp; decide)⟩
    · exact ⟨mkReach0 _ _ (by dsimp; decide), mkReach0 _ _ (by dsimp; decide)⟩
    · exact absurd rfl hxy

end Papers.arxiv_2406_19514
