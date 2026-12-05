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

public import Papers.arxiv_2406_19514.ArcModCompression
public import Papers.arxiv_2406_19514.CliqueToUndirOpenTCC

import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Polynomial Kernels for `Open-TCC` Given a Modulator or Arc Set (`arXiv:2406.19514`, §4)

Under standard Lean axioms, this module formalizes the polynomial-time kernelization results of
Section 4 of Casteigts, Morawietz, and Wolf (`arXiv:2406.19514`) when an inherent transitivity
modulator, arc-modification set, or pure arc-addition set is supplied as input:

* **Theorem 12 (`Main-Transitivity.tex:948`)**: given an inherent transitivity modulator `B` of the
  reachability graph, one can compute in polynomial time an equivalent proper instance of `Open-TCC`
  of total combinatorial size `O(|B|^3)`.
* **Theorem 15 (`Main-Transitivity.tex:1242`)**: given an arc-modification set `M` towards
  transitivity, one can compute in polynomial time an equivalent proper instance of `Open-TCC` of
  total combinatorial size `O(|M|^3)`.
* **Lemma 16 (`Main-Transitivity.tex:1251`)**: given a pure arc-addition set `M` (`A ∩ M = ∅`)
  towards transitivity, one can compute in polynomial time an equivalent proper instance of
  `Open-TCC` of total combinatorial size `O(|M|^2)`.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Pure Arc-Addition Compression to `Clique` (`O(|B|)` Vertices, `O(|B|^2)` Edges) -/

/-- Additional 2-hop white-universality property induced by a pure arc-addition set `M` with
endpoints in `B` (Claim `\ref{white are universal}`). -/
def HasWhiteTwoHop (V : List ℕ) (A : List (ℕ × ℕ)) (B : List ℕ) : Prop :=
  ∀ w ∈ V, ∀ b₀ ∈ V, ∀ b₁ ∈ V, w ∉ B → w ≠ b₁ →
    biAdj A w b₀ = true → biAdj A b₀ b₁ = true → biAdj A w b₁ = true

theorem hasWhiteTwoHop_of_dir_addition (strict : Bool) (𝒢 : TemporalGraphData) (B_in : List ℕ)
    {M : Set ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices})}
    (hMB : M ⊆ {u | u.1 ∈ 𝒢.distinctVerts.filter (· ∈ B_in)} ×ˢ
      {u | u.1 ∈ 𝒢.distinctVerts.filter (· ∈ B_in)})
    (hM : Digraph.IsArcAdditionSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict) M) :
    HasWhiteTwoHop 𝒢.distinctVerts (dirReachArcs strict 𝒢)
      (𝒢.distinctVerts.filter (· ∈ B_in)) := by
  set V := 𝒢.distinctVerts
  set A := dirReachArcs strict 𝒢
  set B := V.filter (· ∈ B_in)
  set G_R := 𝒢.toDirTemporalGraph.reachabilityDigraph strict
  intro w hw b₀ hb₀ b₁ hb₁ hwB hwb₁ hwb₀ hb₀b₁
  let w' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
    ⟨⟨w, TemporalGraphData.mem_distinctVerts.mp hw⟩, trivial⟩
  let b₀' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
    ⟨⟨b₀, TemporalGraphData.mem_distinctVerts.mp hb₀⟩, trivial⟩
  let b₁' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
    ⟨⟨b₁, TemporalGraphData.mem_distinctVerts.mp hb₁⟩, trivial⟩
  obtain ⟨hne1, ha1, ha2⟩ := biAdj_eq_true_iff.mp hwb₀
  obtain ⟨hne2, hb1, hb2⟩ := biAdj_eq_true_iff.mp hb₀b₁
  have hadj1 : (G_R.toSimpleGraphStrict.induce Set.univ).Adj w' b₀' :=
    ⟨fun h ↦ hne1 (congrArg Subtype.val h),
      ((mem_dirReachArcs_iff strict 𝒢).mp ha1).2.2,
      ((mem_dirReachArcs_iff strict 𝒢).mp ha2).2.2⟩
  have hadj2 : (G_R.toSimpleGraphStrict.induce Set.univ).Adj b₀' b₁' :=
    ⟨fun h ↦ hne2 (congrArg Subtype.val h),
      ((mem_dirReachArcs_iff strict 𝒢).mp hb1).2.2,
      ((mem_dirReachArcs_iff strict 𝒢).mp hb2).2.2⟩
  have hreach : (G_R.toSimpleGraphStrict.induce Set.univ).Reachable w' b₁' :=
    hadj1.reachable.trans hadj2.reachable
  have hne_wb1 : w' ≠ b₁' := fun h ↦ hwb₁ (congrArg (fun z ↦ z.1.1) h)
  have hadj_out := claim_white_are_universal_dir 𝒢.toDirTemporalGraph strict hMB hM hwB hreach
    hne_wb1
  rw [biAdj_eq_true_iff]
  exact ⟨hwb₁, (mem_dirReachArcs_iff strict 𝒢).mpr ⟨_, _, hadj_out.2.1⟩,
    (mem_dirReachArcs_iff strict 𝒢).mpr ⟨_, _, hadj_out.2.2⟩⟩

/-- Adjacency on `Bool × ℕ` for the `G''` pure-addition compression of Lemma L1251:
`(false, i)` (`i < |U_B|`) represents blue vertex `U_B[i]`; `(true, r)` represents the `r`-th
vertex of the universal white clique `W^*`. -/
def addCompAdj (A : List (ℕ × ℕ)) (B U_star U_B : List ℕ) (p q : Bool × ℕ) : Bool :=
  decide (p ≠ q) &&
    match p.1, q.1 with
    | false, false => biAdj A (U_B.getD p.2 0) (U_B.getD q.2 0)
    | false, true => decide (q.2 < whiteDeg A B U_star (U_B.getD p.2 0))
    | true, false => decide (p.2 < whiteDeg A B U_star (U_B.getD q.2 0))
    | true, true => true

private theorem addCompAdj_symm (A : List (ℕ × ℕ)) (B U_star U_B : List ℕ) (p q : Bool × ℕ) :
    addCompAdj A B U_star U_B p q = addCompAdj A B U_star U_B q p := by
  rcases p with ⟨b₁, n₁⟩
  rcases q with ⟨b₂, n₂⟩
  have hne : decide ((b₁, n₁) ≠ (b₂, n₂)) = decide ((b₂, n₂) ≠ (b₁, n₁)) := by
    by_cases h : (b₁, n₁) = (b₂, n₂)
    · rw [h]
    · rw [decide_eq_true h, decide_eq_true (Ne.symm h)]
  unfold addCompAdj
  rw [hne]
  cases b₁ <;> cases b₂
  · dsimp only; rw [biAdj_symm]
  · rfl
  · rfl
  · rfl

/-- Pure arc-addition compression to `CliqueInstance` (`≤ 2|B| + 1` vertices, `≤ 4|B|^2` edges,
Lemma L1251, `Main-Transitivity.tex:1281–1288`). -/
def compressWithAddition (V : List ℕ) (A : List (ℕ × ℕ)) (k : ℕ) (B_in : List ℕ) :
    CliqueInstance :=
  let B := V.filter (· ∈ B_in)
  let U₁ := rr1Exhaustive A k V
  if decide (k = 0) then trivialYesClique
  else if decide (k = 1) then
    if U₁.isEmpty then trivialNoClique else trivialYesClique
  else if decide (U₁.length < k) then trivialNoClique
  else if rr2Bool A B k U₁ then trivialYesClique
  else
    let st := rr3Exhaustive A B U₁ k
    let U_star := st.1
    let k_star := st.2
    if decide (U_star.length < k_star) then trivialNoClique
    else if decide (k_star ≤ 1) then trivialYesClique
    else
      let U_B := U_star.filter (· ∈ B)
      let W_star := (rangeBin U_star.length).filter fun r ↦
        U_B.any fun b ↦ decide (r < whiteDeg A B U_star b)
      let vs := (rangeBin U_B.length).map (fun i ↦ (false, i)) ++
        W_star.map (fun r ↦ (true, r))
      ⟨Graph.ofAdj vs (addCompAdj A B U_star U_B), k_star⟩

@[scoped fun_prop]
theorem computableInPolyTime_compressWithAddition :
    ComputableInPolyTime
      (fun p : CompressInput ↦ compressWithAddition p.1.1.1 p.1.1.2 p.1.2 p.2)
      encCompressInput encCliqueInstance := by
  unfold compressWithAddition
  have hV := encCompressInput_v_polyTime
  have hA := encCompressInput_a_polyTime
  have hk := encCompressInput_k_polyTime
  have hBin := encCompressInput_b_polyTime
  have hB : ComputableInPolyTime (fun p : CompressInput ↦ p.1.1.1.filter (· ∈ p.2))
      encCompressInput (encList encNat) :=
    filterWithInput hV (decide_mem (hBin.comp (fst encCompressInput encNat))
      (snd encCompressInput encNat))
  have hU1 := computableInPolyTime_rr1Exhaustive.comp ((hA.prod hk).prod hV)
  have hU1_len := unary_to_binary.comp ((length_list encNat).comp hU1)
  have hrr2 := computableInPolyTime_rr2Bool.comp (((hA.prod hB).prod hk).prod hU1)
  have hst := computableInPolyTime_rr3Exhaustive.comp (((hA.prod hB).prod hU1).prod hk)
  have hU_star := (fst (encList encNat) encNat).comp hst
  have hk_star := (snd (encList encNat) encNat).comp hst
  have hU_star_un := (length_list encNat).comp hU_star
  have hU_star_len := unary_to_binary.comp hU_star_un
  have hUB : ComputableInPolyTime
      (fun p : CompressInput ↦
        (rr3Exhaustive p.1.1.2 (p.1.1.1.filter (· ∈ p.2))
          (rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1) p.1.2).1.filter
          (· ∈ p.1.1.1.filter (· ∈ p.2)))
      encCompressInput (encList encNat) :=
    filterWithInput hU_star
      (decide_mem (hB.comp (fst encCompressInput encNat)) (snd encCompressInput encNat))
  have hUB_un := (length_list encNat).comp hUB
  have hW_star : ComputableInPolyTime
      (fun p : CompressInput ↦
        let B := p.1.1.1.filter (· ∈ p.2)
        let U_star := (rr3Exhaustive p.1.1.2 B
          (rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1) p.1.2).1
        let U_B := U_star.filter (· ∈ B)
        (rangeBin U_star.length).filter fun r ↦
          U_B.any fun b ↦ decide (r < whiteDeg p.1.1.2 B U_star b))
      encCompressInput (encList encNat) := by
    apply filterWithInput (computableInPolyTime_rangeBin.comp hU_star_un)
    let enc1 := encPair encCompressInput encNat
    apply anyWithInput (hUB.comp (fst encCompressInput encNat))
    have hp2 := (fst encCompressInput encNat).comp (fst enc1 encNat)
    have hr2 := (snd encCompressInput encNat).comp (fst enc1 encNat)
    have hb2 := snd enc1 encNat
    exact (binary_lt' hr2
      (computableInPolyTime_whiteDeg.comp
        ((((hA.comp hp2).prod (hB.comp hp2)).prod (hU_star.comp hp2)).prod hb2))).of_enc_eq
      fun q ↦ by simp only [Function.comp_apply]
  let encBN := encPair encBool encNat
  have hvs : ComputableInPolyTime
      (fun p : CompressInput ↦
        let B := p.1.1.1.filter (· ∈ p.2)
        let U_star := (rr3Exhaustive p.1.1.2 B
          (rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1) p.1.2).1
        let U_B := U_star.filter (· ∈ B)
        let W_star := (rangeBin U_star.length).filter fun r ↦
          U_B.any fun b ↦ decide (r < whiteDeg p.1.1.2 B U_star b)
        (rangeBin U_B.length).map (fun i ↦ (false, i)) ++ W_star.map (fun r ↦ (true, r)))
      encCompressInput (encList encBN) :=
    listAppend'
      (mapWithInput (computableInPolyTime_rangeBin.comp hUB_un)
        ((const false).prod (snd encCompressInput encNat)))
      (mapWithInput hW_star ((const true).prod (snd encCompressInput encNat)))
  have hofAdj : ComputableInPolyTime
      (fun p : CompressInput ↦
        let B := p.1.1.1.filter (· ∈ p.2)
        let U_star := (rr3Exhaustive p.1.1.2 B
          (rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1) p.1.2).1
        let U_B := U_star.filter (· ∈ B)
        let W_star := (rangeBin U_star.length).filter fun r ↦
          U_B.any fun b ↦ decide (r < whiteDeg p.1.1.2 B U_star b)
        let vs := (rangeBin U_B.length).map (fun i ↦ (false, i)) ++
          W_star.map (fun r ↦ (true, r))
        Graph.ofAdj vs (addCompAdj p.1.1.2 B U_star U_B))
      encCompressInput encGraph := by
    refine Graph.computableInPolyTime_ofAdj (encV := encBN) hvs ?_
    let encVV := encPair encBN encBN
    have hp := fst encCompressInput encVV
    have hvv := snd encCompressInput encVV
    have hq1 := (fst encBN encBN).comp hvv
    have hq2 := (snd encBN encBN).comp hvv
    have hb1 := (fst encBool encNat).comp hq1
    have hi1 := (snd encBool encNat).comp hq1
    have hb2 := (fst encBool encNat).comp hq2
    have hi2 := (snd encBool encNat).comp hq2
    have hget1 := listGetD_binary (encA := encNat) 0 (hUB.comp hp) hi1
    have hget2 := listGetD_binary (encA := encNat) 0 (hUB.comp hp) hi2
    have hff := computableInPolyTime_biAdj.comp (((hA.comp hp).prod hget1).prod hget2)
    have hft := binary_lt' hi2
      (computableInPolyTime_whiteDeg.comp
        ((((hA.comp hp).prod (hB.comp hp)).prod (hU_star.comp hp)).prod hget1))
    have htf := binary_lt' hi1
      (computableInPolyTime_whiteDeg.comp
        ((((hA.comp hp).prod (hB.comp hp)).prod (hU_star.comp hp)).prod hget2))
    have hmatch := hb1.ite (hb2.ite (const true) htf) (hb2.ite hft hff)
    have hneq := bool_not.comp (decide_eq' hq1 hq2)
    refine (bool_and' hneq hmatch).of_enc_eq fun x ↦ ?_
    rcases x with ⟨_, ⟨⟨b₁, n₁⟩, ⟨b₂, n₂⟩⟩⟩
    simp only [Function.comp_apply]
    cases b₁ <;> cases b₂ <;> rfl
  have hmain := encCliqueInstance_mk_polyTime hofAdj hk_star
  have hU1_emp := decide_eq' hU1_len (const 0)
  have hfinal := (decide_eq' hk (const 0)).ite (const trivialYesClique)
    ((decide_eq' hk (const 1)).ite
      (hU1_emp.ite (const trivialNoClique) (const trivialYesClique))
      ((binary_lt' hU1_len hk).ite (const trivialNoClique)
        (hrr2.ite (const trivialYesClique)
          ((binary_lt' hU_star_len hk_star).ite (const trivialNoClique)
            ((binary_le' hk_star (const 1)).ite (const trivialYesClique) hmain)))))
  refine hfinal.of_enc_eq fun p ↦ ?_
  have hemp_eq : (rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1).isEmpty =
      decide ((rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1).length = 0) := by
    cases rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1 <;> rfl
  simp only [Function.comp_apply, hemp_eq]

private theorem ofAdj_symm_mem_Clique_iff {α : Type} {vs : List α}
    (hnd : vs.Nodup) {adj : α → α → Bool} (hsym : ∀ p q, adj p q = adj q p) (k : ℕ) :
    (⟨Graph.ofAdj vs adj, k⟩ : CliqueInstance) ∈ Clique ↔
      ∃ T : Finset α, T.card = k ∧ (∀ p ∈ T, p ∈ vs) ∧
        ∀ p ∈ T, ∀ q ∈ T, p ≠ q → adj p q = true := by
  classical
  rw [mem_Clique_iff]
  constructor
  · rintro ⟨Idx, hIdxV, hcl⟩
    rw [SimpleGraph.isNClique_iff] at hcl
    rcases hcl with ⟨hadj, hcard⟩
    have hlt : ∀ i ∈ Idx, i < vs.length := fun i hi ↦ List.mem_range.mp (hIdxV i hi)
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨∅, rfl, by simp, by simp⟩
    have hpos : 0 < Idx.card := hcard.symm ▸ Nat.pos_of_ne_zero hk0
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    let d := vs[i₀]'(hlt i₀ hi₀)
    let f : ℕ → α := fun i ↦ vs.getD i d
    have hinj : Set.InjOn f (Idx : Set ℕ) := by
      intro i hi j hj hij
      dsimp only [f] at hij
      rw [List.getD_eq_getElem _ _ (hlt i hi), List.getD_eq_getElem _ _ (hlt j hj)] at hij
      exact (hnd.getElem_inj_iff (hi := hlt i hi) (hj := hlt j hj)).mp hij
    refine ⟨Idx.image f, by rw [Finset.card_image_of_injOn hinj, hcard], fun p hp ↦ ?_,
      fun p hp q hq hpq ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      dsimp only [f]; rw [List.getD_eq_getElem _ _ (hlt i hi)]
      exact List.getElem_mem (hlt i hi)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≠ j := fun h ↦ hpq (h ▸ rfl)
      obtain ⟨_, hi', hj', hor⟩ := (Graph.ofAdj_adj (vs := vs) (adj := adj)).mp (hadj hi hj hij)
      dsimp only [f]; rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
      rw [hsym vs[j] vs[i], Bool.or_self] at hor
      exact hor
  · rintro ⟨T, hcard, hTvs, hadj⟩
    have hinj : Set.InjOn vs.idxOf (T : Set α) := fun a ha b hb hab ↦
      (List.idxOf_inj (hTvs a ha)).mp hab
    refine ⟨T.image vs.idxOf, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      exact List.mem_range.mpr (List.idxOf_lt_length_of_mem (hTvs a ha))
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun i hi j hj hij ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hcard]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have hab : a ≠ b := fun h ↦ hij (h ▸ rfl)
      have ha_lt := List.idxOf_lt_length_of_mem (hTvs a ha)
      have hb_lt := List.idxOf_lt_length_of_mem (hTvs b hb)
      rw [Graph.ofAdj_adj]
      refine ⟨hij, ha_lt, hb_lt, ?_⟩
      rw [Bool.or_eq_true]
      left
      rw [List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt]
      exact hadj a ha b hb hab

/-- Full correctness and size specification of `compressWithAddition`: preserves `HasBiClique` under
pure arc-additions and produces an instance with `≤ 2|B| + 1` vertices and `≤ 4|B|^2` edges. -/
theorem compressWithAddition_spec {V : List ℕ} (hndV : V.Nodup) {A : List (ℕ × ℕ)} {k : ℕ}
    {B_in : List ℕ}
    (hmod : IsListInherentModulator V A (V.filter (· ∈ B_in)))
    (h2hop : HasWhiteTwoHop V A (V.filter (· ∈ B_in))) :
    let B := V.filter (· ∈ B_in)
    let X := compressWithAddition V A k B_in
    (X ∈ Clique ↔ HasBiClique V A k) ∧
      X.graph.distinctVertices.length ≤ 2 * B.length + 1 ∧
      (normEdges X.graph).length ≤ 4 * B.length * B.length := by
  classical
  dsimp only
  unfold compressWithAddition
  set B := V.filter (· ∈ B_in)
  have hBV : B <+ V := List.filter_sublist
  have hndB : B.Nodup := hndV.sublist hBV
  set U₁ := rr1Exhaustive A k V with hU₁_def
  have hU₁_sub : U₁ <+ V := rr1Exhaustive_sublist A k V
  have hndU₁ : U₁.Nodup := hndV.sublist hU₁_sub
  have hrr1_iff : HasBiClique U₁ A k ↔ HasBiClique V A k := rr1Exhaustive_hasBiClique_iff hndV A k
  by_cases hk0 : k = 0
  · simp only [hk0, decide_true, ↓reduceIte]
    exact ⟨iff_of_true trivialYesClique_mem ⟨∅, rfl, by simp, by simp⟩, by simp, by simp⟩
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : k = 1
    · simp only [hk1, decide_true, ↓reduceIte]
      rw [← hk1, ← hrr1_iff, hk1]
      by_cases hemp : U₁.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        have hnil : U₁ = [] := List.isEmpty_iff.mp hemp
        refine ⟨iff_of_false trivialNoClique_notMem ?_, by simp, by simp⟩
        rintro ⟨S, hcard, hSU, _⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact List.not_mem_nil (hnil ▸ hSU x hx)
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hne : U₁ ≠ [] := fun h ↦ by simp [h] at hemp
        obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil U₁ hne
        exact ⟨iff_of_true trivialYesClique_mem ⟨{x₀}, rfl,
          fun u hu ↦ by simp only [Finset.mem_singleton] at hu; subst hu; exact hx₀,
          fun u hu v hv huv ↦ by simp only [Finset.mem_singleton] at hu hv; omega⟩,
          by simp, by simp⟩
    · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk2 : 2 ≤ k := by omega
      by_cases hlt_U1 : U₁.length < k
      · simp only [hlt_U1, decide_true, ↓reduceIte]
        rw [← hrr1_iff]
        refine ⟨iff_of_false trivialNoClique_notMem ?_, by simp, by simp⟩
        rintro ⟨S, hcard, hSU, _⟩
        have hsub : S ⊆ U₁.toFinset := fun x hx ↦ List.mem_toFinset.mpr (hSU x hx)
        have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_of_nodup hndU₁).le
        omega
      · simp only [hlt_U1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hrr2 : rr2Bool A B k U₁ = true
        · simp only [hrr2, ↓reduceIte]
          rw [← hrr1_iff]
          exact ⟨iff_of_true trivialYesClique_mem
            (rr2Bool_true_hasBiClique hU₁_sub hndV hmod hrr2), by simp, by simp⟩
        · simp only [hrr2, Bool.false_eq_true, ↓reduceIte]
          have hinv_init : RR3Inv V A B U₁ k := by
            refine ⟨hU₁_sub, by omega, fun u huU₁ huB ↦ ?_, fun u huU₁ huB ↦ ?_⟩
            · by_contra hge
              have htrue : rr2Bool A B k U₁ = true :=
                (rr2Bool_eq_true_iff A B k U₁).mpr ⟨u, huU₁, huB, by omega⟩
              exact absurd htrue (by simp [hrr2])
            · have hw_lt : whiteDeg A B U₁ u < k - 1 := by
                by_contra hge
                have htrue : rr2Bool A B k U₁ = true :=
                  (rr2Bool_eq_true_iff A B k U₁).mpr ⟨u, huU₁, huB, by omega⟩
                exact absurd htrue (by simp [hrr2])
              have hmin : k - 1 ≤ degIn A U₁ u := by
                rw [hU₁_def]; exact rr1Exhaustive_min_deg A k V u (hU₁_def ▸ huU₁)
              have hsp := degIn_le_blue_add_white A B U₁ u hndU₁
              have hpos : 0 < (U₁.filter fun b ↦ decide (b ∈ B) && biAdj A u b).length := by omega
              obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
              obtain ⟨hbU, hb_p⟩ := List.mem_filter.mp hb
              exact ⟨b, hbU, of_decide_eq_true ((Bool.and_eq_true _ _).mp hb_p).1,
                ((Bool.and_eq_true _ _).mp hb_p).2⟩
          obtain ⟨hinv_star, hrr3_iff, hstop⟩ :=
            rr3Exhaustive_props hndV hBV hmod hinv_init
          set U_star := (rr3Exhaustive A B U₁ k).1
          set k_star := (rr3Exhaustive A B U₁ k).2
          have hnd_star : U_star.Nodup := hndV.sublist hinv_star.sub_V
          by_cases hlt_star : U_star.length < k_star
          · simp only [hlt_star, decide_true, ↓reduceIte]
            rw [← hrr1_iff, ← hrr3_iff]
            refine ⟨iff_of_false trivialNoClique_notMem ?_, by simp, by simp⟩
            rintro ⟨S, hcard, hSU, _⟩
            have hsub : S ⊆ U_star.toFinset := fun x hx ↦ List.mem_toFinset.mpr (hSU x hx)
            have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_of_nodup hnd_star).le
            omega
          · simp only [hlt_star, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hk_le1 : k_star ≤ 1
            · simp only [hk_le1, decide_true, ↓reduceIte]
              have hk_pos : 1 ≤ k_star := hinv_star.k_pos
              have hk_eq1 : k_star = 1 := by omega
              have hne_star : U_star ≠ [] := List.ne_nil_of_length_pos (by omega)
              obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil U_star hne_star
              rw [← hrr1_iff, ← hrr3_iff]
              exact ⟨iff_of_true trivialYesClique_mem ⟨{x₀}, hk_eq1.symm,
                fun u hu ↦ by simp only [Finset.mem_singleton] at hu; subst hu; exact hx₀,
                fun u hu v hv huv ↦ by simp only [Finset.mem_singleton] at hu hv; omega⟩,
                by simp, by simp⟩
            simp only [hk_le1, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hk_star2 : 2 ≤ k_star := by omega
            have hk_le_B1 : k_star ≤ B.length + 1 := hstop.resolve_left hlt_star
            obtain ⟨hNW_bound, _, _⟩ := rr3_survivor_bounds hndV hBV hmod hinv_star hk_le_B1
            set U_B := U_star.filter (· ∈ B)
            set W_star := (rangeBin U_star.length).filter fun r ↦
              U_B.any fun b ↦ decide (r < whiteDeg A B U_star b)
            set vs := (rangeBin U_B.length).map (fun i ↦ (false, i)) ++
              W_star.map (fun r ↦ (true, r))
            have hndUB : U_B.Nodup := hnd_star.sublist List.filter_sublist
            have hUB_le : U_B.length ≤ B.length := by
              rw [← List.toFinset_card_of_nodup hndUB, ← List.toFinset_card_of_nodup hndB]
              exact Finset.card_le_card fun x hx ↦
                List.mem_toFinset.mpr
                  (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
            have hndW : W_star.Nodup := by
              dsimp only [W_star]; rw [rangeBin_eq]
              exact List.nodup_range.sublist List.filter_sublist
            have hmem_W_iff : ∀ r, r ∈ W_star ↔ ∃ b ∈ U_B, r < whiteDeg A B U_star b := by
              intro r
              simp only [W_star, rangeBin_eq, List.mem_filter, List.mem_range, List.any_eq_true,
                decide_eq_true_eq]
              refine ⟨fun ⟨_, b, hb, hr⟩ ↦ ⟨b, hb, hr⟩, fun ⟨b, hb, hr⟩ ↦ ⟨?_, b, hb, hr⟩⟩
              exact lt_of_lt_of_le hr (List.length_filter_le _ _)
            have hW_lt_k : ∀ r ∈ W_star, r < k_star - 1 := by
              intro r hr
              obtain ⟨b, hb, hrb⟩ := (hmem_W_iff r).mp hr
              have hbV := hinv_star.sub_V.subset (List.mem_filter.mp hb).1
              exact lt_of_lt_of_le hrb (hNW_bound b hbV)
            have hW_len : W_star.length ≤ k_star - 1 := by
              rw [← List.toFinset_card_of_nodup hndW]
              have hsub : W_star.toFinset ⊆ Finset.range (k_star - 1) :=
                fun r hr ↦ Finset.mem_range.mpr (hW_lt_k r (List.mem_toFinset.mp hr))
              exact (Finset.card_le_card hsub).trans (Finset.card_range _).le
            have hnd_vs : vs.Nodup := by
              dsimp only [vs]; rw [rangeBin_eq, List.nodup_append]
              refine ⟨List.nodup_range.map (fun _ _ h ↦ (Prod.mk.inj h).2),
                hndW.map (fun _ _ h ↦ (Prod.mk.inj h).2), fun p hp q hq hpq ↦ ?_⟩
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
              exact Bool.false_ne_true (Prod.mk.inj hpq).1
            have hvs_len : vs.length ≤ 2 * B.length := by
              simp only [vs, rangeBin_eq, List.length_append, List.length_map, List.length_range]
              omega
            set G'' := Graph.ofAdj vs (addCompAdj A B U_star U_B)
            have hdv_G'' : G''.distinctVertices.length ≤ 2 * B.length := by
              rw [Graph.length_distinctVertices]
              simpa [G'', Graph.ofAdj, List.toFinset_range, Finset.card_range] using hvs_len
            rw [← hrr1_iff, ← hrr3_iff]
            refine ⟨?_, by omega, ?_⟩
            · rw [ofAdj_symm_mem_Clique_iff hnd_vs (addCompAdj_symm A B U_star U_B) k_star]
              constructor
              · rintro ⟨T, hTcard, hTvs, hTadj⟩
                let T_F := T.filter fun p ↦ p.1 = false
                let T_T := T.filter fun p ↦ p.1 = true
                have hpartT : T.card = T_F.card + T_T.card := by
                  have hneg : (T.filter fun p ↦ ¬p.1 = false) = T_T := by
                    ext ⟨b, _⟩; cases b <;> simp [T_T]
                  rw [← hneg, card_filter_add_card_filter_not]
                have hTF_lt : ∀ p ∈ T_F, p.2 < U_B.length := by
                  intro ⟨b, i⟩ hp
                  obtain ⟨hpT, hb⟩ := Finset.mem_filter.mp hp
                  dsimp only at hb; subst hb
                  rcases List.mem_append.mp (hTvs (false, i) hpT) with h1 | h2
                  · obtain ⟨j, hj, heq⟩ := List.mem_map.mp h1
                    rw [rangeBin_eq, List.mem_range] at hj
                    exact (Prod.mk.inj heq).2 ▸ hj
                  · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
                    exact False.elim (Bool.noConfusion (Prod.mk.inj heq).1)
                have hTT_le : T_T.card ≤ k_star - 1 := by
                  have hinj_snd : Set.InjOn Prod.snd (T_T : Set (Bool × ℕ)) := by
                    intro ⟨b₁, r₁⟩ h1 ⟨b₂, r₂⟩ h2 heq
                    have hb1 : b₁ = true := (Finset.mem_filter.mp h1).2
                    have hb2 : b₂ = true := (Finset.mem_filter.mp h2).2
                    dsimp only at heq; subst hb1; subst hb2; subst heq; rfl
                  have hsub_r : T_T.image Prod.snd ⊆ Finset.range (k_star - 1) := by
                    intro r hr
                    obtain ⟨⟨b, r'⟩, hp, rfl⟩ := Finset.mem_image.mp hr
                    obtain ⟨hpT, hb⟩ := Finset.mem_filter.mp hp
                    dsimp only at hb ⊢; subst hb
                    rcases List.mem_append.mp (hTvs (true, r') hpT) with h1 | h2
                    · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1
                      exact False.elim (Bool.noConfusion (Prod.mk.inj heq).1)
                    · obtain ⟨r'', hr'', heq⟩ := List.mem_map.mp h2
                      exact Finset.mem_range.mpr ((Prod.mk.inj heq).2 ▸ hW_lt_k r'' hr'')
                  rw [← Finset.card_image_of_injOn hinj_snd]
                  exact (Finset.card_le_card hsub_r).trans (Finset.card_range _).le
                have hTF_pos : 0 < T_F.card := by omega
                obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hTF_pos
                have hi₀_lt : p₀.2 < U_B.length := hTF_lt p₀ hp₀
                have hp₀_eq : p₀ = (false, p₀.2) := Prod.ext (Finset.mem_filter.mp hp₀).2 rfl
                let b₀ := U_B[p₀.2]'hi₀_lt
                have hb₀_UB : b₀ ∈ U_B := List.getElem_mem hi₀_lt
                let φB : Bool × ℕ → ℕ := fun p ↦ U_B.getD p.2 0
                have hinjB : Set.InjOn φB (T_F : Set (Bool × ℕ)) := by
                  intro ⟨b₁, i₁⟩ h1 ⟨b₂, i₂⟩ h2 heq
                  have hb1 : b₁ = false := (Finset.mem_filter.mp h1).2
                  have hb2 : b₂ = false := (Finset.mem_filter.mp h2).2
                  have hi1 := hTF_lt _ h1
                  have hi2 := hTF_lt _ h2
                  dsimp only [φB] at heq
                  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at heq
                  have hij := (hndUB.getElem_inj_iff (hi := hi1) (hj := hi2)).mp heq
                  subst hb1; subst hb2; subst hij; rfl
                let S_B := T_F.image φB
                have hTT_le_b0 : T_T.card ≤ whiteDeg A B U_star b₀ := by
                  have hinj_snd : Set.InjOn Prod.snd (T_T : Set (Bool × ℕ)) := by
                    intro ⟨b₁, r₁⟩ h1 ⟨b₂, r₂⟩ h2 heq
                    have hb1 : b₁ = true := (Finset.mem_filter.mp h1).2
                    have hb2 : b₂ = true := (Finset.mem_filter.mp h2).2
                    dsimp only at heq; subst hb1; subst hb2; subst heq; rfl
                  have hsub_b0 : T_T.image Prod.snd ⊆
                      Finset.range (whiteDeg A B U_star b₀) := by
                    intro r hr
                    obtain ⟨⟨b, r'⟩, hp, rfl⟩ := Finset.mem_image.mp hr
                    obtain ⟨hpT, hb⟩ := Finset.mem_filter.mp hp
                    dsimp only at hb ⊢; subst hb
                    have hadj_p0 := hTadj p₀ (Finset.mem_filter.mp hp₀).1 (true, r') hpT
                      (fun h ↦ by rw [hp₀_eq] at h; exact Bool.false_ne_true (Prod.mk.inj h).1)
                    rw [hp₀_eq] at hadj_p0
                    unfold addCompAdj at hadj_p0
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj_p0
                    rw [List.getD_eq_getElem _ _ hi₀_lt] at hadj_p0
                    exact Finset.mem_range.mpr hadj_p0.2
                  rw [← Finset.card_image_of_injOn hinj_snd]
                  exact (Finset.card_le_card hsub_b0).trans (Finset.card_range _).le
                let NW_b0 := (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A b₀ w).toFinset
                have hNW_card : NW_b0.card = whiteDeg A B U_star b₀ :=
                  List.toFinset_card_of_nodup (hnd_star.sublist List.filter_sublist)
                obtain ⟨S_W, hSW_sub, hSW_card⟩ :=
                  Finset.exists_subset_card_eq (hNW_card ▸ hTT_le_b0)
                have hSB_in_B : ∀ x ∈ S_B, x ∈ U_star ∧ x ∈ B := by
                  intro x hx
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
                  dsimp only [φB]
                  rw [List.getD_eq_getElem _ _ (hTF_lt p hp)]
                  obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.getElem_mem (hTF_lt p hp))
                  exact ⟨h1, of_decide_eq_true h2⟩
                have hSW_props : ∀ w ∈ S_W, w ∈ U_star ∧ w ∉ B ∧ biAdj A b₀ w = true := by
                  intro w hw
                  obtain ⟨hwU, hwp⟩ := List.mem_filter.mp (List.mem_toFinset.mp (hSW_sub hw))
                  exact ⟨hwU, by simpa using ((Bool.and_eq_true _ _).mp hwp).1,
                    ((Bool.and_eq_true _ _).mp hwp).2⟩
                have hdisj : Disjoint S_B S_W := Finset.disjoint_left.mpr fun x hxB hxW ↦
                  (hSW_props x hxW).2.1 (hSB_in_B x hxB).2
                have hSB_adj : ∀ x ∈ S_B, ∀ y ∈ S_B, x ≠ y → biAdj A x y = true := by
                  intro x hx y hy hxy
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
                  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
                  have hpq : p ≠ q := fun h ↦ hxy (h ▸ rfl)
                  have hadj_pq := hTadj p (Finset.mem_filter.mp hp).1 q
                    (Finset.mem_filter.mp hq).1 hpq
                  have hp1 : p.1 = false := (Finset.mem_filter.mp hp).2
                  have hq1 : q.1 = false := (Finset.mem_filter.mp hq).2
                  unfold addCompAdj at hadj_pq
                  rw [hp1, hq1] at hadj_pq
                  exact ((Bool.and_eq_true _ _).mp hadj_pq).2
                have hb₀_SB : b₀ ∈ S_B := by
                  refine Finset.mem_image.mpr ⟨p₀, hp₀, ?_⟩
                  dsimp only [φB]; rw [List.getD_eq_getElem _ _ hi₀_lt]
                refine ⟨S_B ∪ S_W, ?_, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
                · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjB,
                    hSW_card, ← hpartT, hTcard]
                · rcases Finset.mem_union.mp hx with hxB | hxW
                  · exact (hSB_in_B x hxB).1
                  · exact (hSW_props x hxW).1
                · have hbw_adj : ∀ b ∈ S_B, ∀ w ∈ S_W, biAdj A w b = true := by
                    intro b hb w hw
                    obtain ⟨hwU, hwB, hb₀w⟩ := hSW_props w hw
                    have hwb₀ : biAdj A w b₀ = true := by rwa [biAdj_symm]
                    by_cases hbb₀ : b = b₀
                    · subst hbb₀; exact hwb₀
                    · have hb₀b : biAdj A b₀ b = true := hSB_adj b₀ hb₀_SB b hb (Ne.symm hbb₀)
                      have hwb_ne : w ≠ b := fun h ↦ hwB (h ▸ (hSB_in_B b hb).2)
                      exact h2hop w (hinv_star.sub_V.subset hwU)
                        b₀ (hinv_star.sub_V.subset (List.mem_filter.mp hb₀_UB).1)
                        b (hinv_star.sub_V.subset (hSB_in_B b hb).1)
                        hwB hwb_ne hwb₀ hb₀b
                  rcases Finset.mem_union.mp hx with hxB | hxW <;>
                    rcases Finset.mem_union.mp hy with hyB | hyW
                  · exact hSB_adj x hxB y hyB hxy
                  · rw [biAdj_symm]; exact hbw_adj x hxB y hyW
                  · exact hbw_adj y hyB x hxW
                  · obtain ⟨hxU, hxB, hb₀x⟩ := hSW_props x hxW
                    obtain ⟨hyU, hyB, hb₀y⟩ := hSW_props y hyW
                    exact hmod.common_white b₀
                      (hinv_star.sub_V.subset (List.mem_filter.mp hb₀_UB).1)
                      x (hinv_star.sub_V.subset hxU)
                      y (hinv_star.sub_V.subset hyU) hxB hyB hb₀x hb₀y hxy
              · rintro ⟨S, hScard, hSU, hadj⟩
                let S_B := S.filter (· ∈ B)
                let S_W := S.filter (· ∉ B)
                have hpartS : S.card = S_B.card + S_W.card :=
                  (card_filter_add_card_filter_not S (· ∈ B)).symm
                have hSB_UB : ∀ b ∈ S_B, b ∈ U_B := fun b hb ↦
                  List.mem_filter.mpr ⟨hSU b (Finset.mem_filter.mp hb).1,
                    decide_eq_true (Finset.mem_filter.mp hb).2⟩
                let ψB : ℕ → Bool × ℕ := fun b ↦ (false, U_B.idxOf b)
                have hinjψ : Set.InjOn ψB (S_B : Set ℕ) := fun a ha b hb hab ↦
                  (List.idxOf_inj (hSB_UB a ha)).mp (Prod.mk.inj hab).2
                let T_F := S_B.image ψB
                let T_T := (Finset.range S_W.card).image fun r ↦ (true, r)
                have hdisjT : Disjoint T_F T_T := Finset.disjoint_left.mpr fun p hpF hpT ↦ by
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpF
                  obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hpT
                  exact Bool.false_ne_true (Prod.mk.inj heq).1.symm
                have hSW_le_blue : ∀ b ∈ U_B, (∃ w₀ ∈ S_W, biAdj A w₀ b = true) →
                    S_W.card ≤ whiteDeg A B U_star b := by
                  intro b _ ⟨w₀, hw₀SW, hw₀b⟩
                  obtain ⟨hw₀S, hw₀B⟩ := Finset.mem_filter.mp hw₀SW
                  have hsubW : S_W ⊆
                      (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A b w).toFinset := by
                    intro w hwSW
                    obtain ⟨hwS, hwB⟩ := Finset.mem_filter.mp hwSW
                    have hbw : biAdj A b w = true := by
                      by_cases hww₀ : w = w₀
                      · subst hww₀; rwa [biAdj_symm]
                      · have hw₀w : biAdj A w₀ w = true := hadj w₀ hw₀S w hwS (Ne.symm hww₀)
                        have htw := (hmod.twins w₀ (hinv_star.sub_V.subset (hSU w₀ hw₀S))
                          w (hinv_star.sub_V.subset (hSU w hwS)) hw₀B hwB hw₀w
                          b (hinv_star.sub_V.subset (List.mem_filter.mp ‹b ∈ U_B›).1)).mp
                          (Or.inr hw₀b)
                        rw [biAdj_symm]
                        exact htw.resolve_left fun hbw_eq ↦ hwB
                          (hbw_eq ▸ of_decide_eq_true (List.mem_filter.mp ‹b ∈ U_B›).2)
                    exact List.mem_toFinset.mpr
                      (List.mem_filter.mpr ⟨hSU w hwS, by simp [hwB, hbw]⟩)
                  exact (Finset.card_le_card hsubW).trans
                    (List.toFinset_card_of_nodup (hnd_star.sublist List.filter_sublist)).le
                refine ⟨T_F ∪ T_T, ?_, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
                · have hinj_T : Set.InjOn (fun r ↦ (true, r)) (Finset.range S_W.card : Set ℕ) :=
                    fun _ _ _ _ h ↦ (Prod.mk.inj h).2
                  rw [Finset.card_union_of_disjoint hdisjT, Finset.card_image_of_injOn hinjψ,
                    Finset.card_image_of_injOn hinj_T, Finset.card_range, ← hpartS, hScard]
                · rcases Finset.mem_union.mp hp with hpF | hpT
                  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpF
                    dsimp only [vs, ψB]; rw [rangeBin_eq]
                    exact List.mem_append_left _ (List.mem_map.mpr ⟨U_B.idxOf b,
                      List.mem_range.mpr (List.idxOf_lt_length_of_mem (hSB_UB b hb)), rfl⟩)
                  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hpT
                    have hr_lt := Finset.mem_range.mp hr
                    obtain ⟨w₀, hw₀SW⟩ := Finset.card_pos.mp (by omega : 0 < S_W.card)
                    obtain ⟨hw₀S, hw₀B⟩ := Finset.mem_filter.mp hw₀SW
                    obtain ⟨b_star, hb_starU, hb_starB, hw₀b_star⟩ :=
                      hinv_star.has_blue_nbr w₀ (hSU w₀ hw₀S) hw₀B
                    have hb_star_UB : b_star ∈ U_B :=
                      List.mem_filter.mpr ⟨hb_starU, decide_eq_true hb_starB⟩
                    have hle := hSW_le_blue b_star hb_star_UB ⟨w₀, hw₀SW, hw₀b_star⟩
                    have hrW : r ∈ W_star := (hmem_W_iff r).mpr ⟨b_star, hb_star_UB, by omega⟩
                    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hrW, rfl⟩)
                · unfold addCompAdj
                  rw [Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨hpq, ?_⟩
                  rcases Finset.mem_union.mp hp with hpF | hpT <;>
                    rcases Finset.mem_union.mp hq with hqF | hqT
                  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpF
                    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqF
                    have hab : a ≠ b := fun h ↦ hpq (h ▸ rfl)
                    have ha_lt := List.idxOf_lt_length_of_mem (hSB_UB a ha)
                    have hb_lt := List.idxOf_lt_length_of_mem (hSB_UB b hb)
                    dsimp only [ψB]
                    rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt,
                      List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt]
                    exact hadj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
                  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpF
                    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqT
                    have hr_lt := Finset.mem_range.mp hr
                    obtain ⟨w₀, hw₀SW⟩ := Finset.card_pos.mp (by omega : 0 < S_W.card)
                    have hb_lt := List.idxOf_lt_length_of_mem (hSB_UB b hb)
                    dsimp only [ψB]
                    rw [List.getD_eq_getElem _ _ hb_lt, List.getElem_idxOf hb_lt,
                      decide_eq_true_eq]
                    have hw₀b : biAdj A w₀ b = true :=
                      hadj w₀ (Finset.mem_filter.mp hw₀SW).1 b (Finset.mem_filter.mp hb).1
                        (fun h ↦ (Finset.mem_filter.mp hw₀SW).2
                          (h ▸ (Finset.mem_filter.mp hb).2))
                    exact lt_of_lt_of_le hr_lt (hSW_le_blue b (hSB_UB b hb) ⟨w₀, hw₀SW, hw₀b⟩)
                  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hpT
                    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqF
                    have hr_lt := Finset.mem_range.mp hr
                    obtain ⟨w₀, hw₀SW⟩ := Finset.card_pos.mp (by omega : 0 < S_W.card)
                    have hb_lt := List.idxOf_lt_length_of_mem (hSB_UB b hb)
                    dsimp only [ψB]
                    rw [List.getD_eq_getElem _ _ hb_lt, List.getElem_idxOf hb_lt,
                      decide_eq_true_eq]
                    have hw₀b : biAdj A w₀ b = true :=
                      hadj w₀ (Finset.mem_filter.mp hw₀SW).1 b (Finset.mem_filter.mp hb).1
                        (fun h ↦ (Finset.mem_filter.mp hw₀SW).2
                          (h ▸ (Finset.mem_filter.mp hb).2))
                    exact lt_of_lt_of_le hr_lt (hSW_le_blue b (hSB_UB b hb) ⟨w₀, hw₀SW, hw₀b⟩)
                  · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hpT
                    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hqT
                    rfl
            · calc (normEdges G'').length
                  ≤ G''.distinctVertices.length * G''.distinctVertices.length :=
                    length_normEdges_le_sq G''
                _ ≤ (2 * B.length) * (2 * B.length) := Nat.mul_le_mul hdv_G'' hdv_G''
                _ = 4 * B.length * B.length := by ring

/-! ### Theorems `\ref{kernel if set given}`, `\ref{Theorem kernel if set given}`, & Lemma L1251 -/

/-- Input `(inst, modulator)` for Theorem `\ref{kernel if set given}`. -/
@[ext]
structure TCCWithModulator where
  /-- Input `Open-TCC` instance. -/
  inst : TCCInstance
  /-- Supplied inherent transitivity modulator vertex list `B`. -/
  modulator : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `TCCWithModulator`. -/
enc_structure encTCCWithModulator : TCCWithModulator where
  inst : encTCCInstance,
  modulator : (encList encNat)

attribute [scoped fun_prop] encTCCWithModulator_inst_polyTime
  encTCCWithModulator_modulator_polyTime encTCCWithModulator_mk_polyTime

/-- Input `(inst, arcs)` for Theorem `\ref{Theorem kernel if set given}` and Lemma L1251. -/
@[ext]
structure TCCWithArcSet where
  /-- Input `Open-TCC` instance. -/
  inst : TCCInstance
  /-- Supplied arc-modification or arc-addition list `M`. -/
  arcs : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `TCCWithArcSet`. -/
enc_structure encTCCWithArcSet : TCCWithArcSet where
  inst : encTCCInstance,
  arcs : (encList (encPair encNat encNat))

attribute [scoped fun_prop] encTCCWithArcSet_inst_polyTime
  encTCCWithArcSet_arcs_polyTime encTCCWithArcSet_mk_polyTime

/-- Directed kernelization algorithm given an inherent transitivity modulator `B`
(Theorem `\ref{kernel if set given}`). -/
def kernelGivenModulatorDir (strict : Bool) (X : TCCWithModulator) : TCCInstance :=
  cliqueToDirOpenTCC
    (compressWithModulator X.inst.tgraph.distinctVerts
      (dirReachArcs strict X.inst.tgraph) X.inst.k X.modulator)

/-- Undirected kernelization algorithm given an inherent transitivity modulator `B`
(Theorem `\ref{kernel if set given}`). -/
def kernelGivenModulatorUndir (strict : Bool) (X : TCCWithModulator) : TCCInstance :=
  cliqueToUndirOpenTCC
    (compressWithModulator X.inst.tgraph.distinctVerts
      (dirReachArcs strict X.inst.tgraph.symmetrizeSnapshots) X.inst.k X.modulator)

@[scoped fun_prop]
theorem computableInPolyTime_kernelGivenModulatorDir (strict : Bool) :
    ComputableInPolyTime (kernelGivenModulatorDir strict) encTCCWithModulator encTCCInstance := by
  have htg := encTCCInstance_tgraph_polyTime (encTCCWithModulator_inst_polyTime id')
  have hk := encTCCInstance_k_polyTime (encTCCWithModulator_inst_polyTime id')
  have hB := encTCCWithModulator_modulator_polyTime id'
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hA := (computableInPolyTime_dirReachArcs strict).comp htg
  exact (computableInPolyTime_cliqueToDirOpenTCC.comp
    (computableInPolyTime_compressWithModulator.comp (((hV.prod hA).prod hk).prod hB))).of_enc_eq
    fun X ↦ by simp only [Function.comp_apply]; rfl

@[scoped fun_prop]
theorem computableInPolyTime_kernelGivenModulatorUndir (strict : Bool) :
    ComputableInPolyTime (kernelGivenModulatorUndir strict) encTCCWithModulator encTCCInstance := by
  have htg := encTCCInstance_tgraph_polyTime (encTCCWithModulator_inst_polyTime id')
  have hsym := TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp htg
  have hk := encTCCInstance_k_polyTime (encTCCWithModulator_inst_polyTime id')
  have hB := encTCCWithModulator_modulator_polyTime id'
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hA := (computableInPolyTime_dirReachArcs strict).comp hsym
  exact (computableInPolyTime_cliqueToUndirOpenTCC.comp
    (computableInPolyTime_compressWithModulator.comp (((hV.prod hA).prod hk).prod hB))).of_enc_eq
    fun X ↦ by simp only [Function.comp_apply]; rfl

theorem filter_mem_length_le {V B_in : List ℕ} (hndV : V.Nodup) :
    (V.filter (· ∈ B_in)).length ≤ B_in.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (hndV.sublist List.filter_sublist)]
  exact Finset.card_le_card fun x hx ↦
    List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)

/-- **Theorem (`\label{kernel if set given}`, directed, `Main-Transitivity.tex:948`)**:
given an inherent transitivity modulator `B` of the reachability graph of `X.inst.tgraph`,
`kernelGivenModulatorDir strict` computes in polynomial time an equivalent proper instance of
`DirOpenTCC strict` of total combinatorial size `O(|B|^3)` (`≤ 26 · |B|^3 + 3`). -/
theorem kernelGivenInherentModulator_dir_spec (strict : Bool) (X : TCCWithModulator)
    (hB : Digraph.IsInherentTransitivityModulator
      (X.inst.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
      {u : {v // v ∈ X.inst.tgraph.vertices} | u.1 ∈ X.modulator}) :
    ComputableInPolyTime (kernelGivenModulatorDir strict) encTCCWithModulator encTCCInstance ∧
      (kernelGivenModulatorDir strict X ∈ DirOpenTCC strict ↔ X.inst ∈ DirOpenTCC strict) ∧
      (kernelGivenModulatorDir strict X).tgraph.toDirTemporalGraph.IsProper ∧
      totalGraphSize (kernelGivenModulatorDir strict X).tgraph ≤
        26 * X.modulator.toFinset.card ^ 3 + 3 := by
  have hB_eq : {u : {v // v ∈ X.inst.tgraph.vertices} |
      u.1 ∈ X.inst.tgraph.distinctVerts.filter (· ∈ X.modulator)} =
      {u : {v // v ∈ X.inst.tgraph.vertices} | u.1 ∈ X.modulator} := by
    ext u
    simp [TemporalGraphData.mem_distinctVerts, u.2]
  have hmod := isListInherentModulator_of_dir strict X.inst.tgraph X.modulator (hB_eq.symm ▸ hB)
  obtain ⟨hc_iff, hc_V, hc_E⟩ := compressWithModulator_spec X.inst.tgraph.nodup_distinctVerts hmod
  obtain ⟨hd_iff, hd_prop, hd_sz, _, _, _⟩ := cliqueToDirOpenTCC_spec strict
    (compressWithModulator X.inst.tgraph.distinctVerts (dirReachArcs strict X.inst.tgraph)
      X.inst.k X.modulator)
  have hb_le := filter_mem_length_le (B_in := X.modulator) X.inst.tgraph.nodup_distinctVerts
  refine ⟨computableInPolyTime_kernelGivenModulatorDir strict, ?_, hd_prop, ?_⟩
  · unfold kernelGivenModulatorDir
    rw [hd_iff, hc_iff, ← mem_DirOpenTCC_iff_hasBiClique]
  · unfold kernelGivenModulatorDir
    set b := (X.inst.tgraph.distinctVerts.filter (· ∈ X.modulator)).length
    set bm := X.modulator.toFinset.card
    generalize totalGraphSize _ = tot at hd_sz ⊢
    generalize (compressWithModulator _ _ _ _).graph.distinctVertices.length = nv at hc_V hd_sz
    generalize (normEdges (compressWithModulator _ _ _ _).graph).length = ne at hc_E hd_sz
    have hb3 : b * b * b ≤ bm ^ 3 := by
      calc b * b * b ≤ bm * bm * bm := Nat.mul_le_mul (Nat.mul_le_mul hb_le hb_le) hb_le
        _ = bm ^ 3 := by ring
    have hb2 : b * b ≤ bm ^ 3 := by
      rcases eq_or_ne b 0 with hb0 | hb0
      · simp [hb0]
      · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)).trans hb3
    have hb1 : b ≤ bm ^ 3 := by
      rcases eq_or_ne b 0 with hb0 | hb0
      · simp [hb0]
      · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)).trans hb2
    have hV_exp : b * (b + 1) = b * b + b := by ring
    have hE_exp : 2 * b * b * (b + 1) = 2 * (b * b * b) + 2 * (b * b) := by ring
    rw [hV_exp] at hc_V
    rw [hE_exp] at hc_E
    omega

/-- **Theorem (`\label{kernel if set given}`, undirected, `Main-Transitivity.tex:948`)**:
given an inherent transitivity modulator `B` of the undirected reachability graph of
`X.inst.tgraph`, `kernelGivenModulatorUndir strict` computes in polynomial time an equivalent
proper instance of `OpenTCC strict` of total combinatorial size `O(|B|^3)` (`≤ 42 · |B|^3 + 3`). -/
theorem kernelGivenInherentModulator_undir_spec (strict : Bool) (X : TCCWithModulator)
    (hB : Digraph.IsInherentTransitivityModulator
      (X.inst.tgraph.toTemporalGraph.reachabilityDigraph strict)
      {u : {v // v ∈ X.inst.tgraph.vertices} | u.1 ∈ X.modulator}) :
    ComputableInPolyTime (kernelGivenModulatorUndir strict) encTCCWithModulator encTCCInstance ∧
      (kernelGivenModulatorUndir strict X ∈ OpenTCC strict ↔ X.inst ∈ OpenTCC strict) ∧
      (kernelGivenModulatorUndir strict X).tgraph.toTemporalGraph.IsProper ∧
      totalGraphSize (kernelGivenModulatorUndir strict X).tgraph ≤
        42 * X.modulator.toFinset.card ^ 3 + 3 := by
  have hsymV : X.inst.tgraph.symmetrizeSnapshots.distinctVerts = X.inst.tgraph.distinctVerts := rfl
  have hB_dir : Digraph.IsInherentTransitivityModulator
      (X.inst.tgraph.symmetrizeSnapshots.toDirTemporalGraph.reachabilityDigraph strict)
      {u : {v // v ∈ X.inst.tgraph.symmetrizeSnapshots.vertices} |
        u.1 ∈ X.inst.tgraph.symmetrizeSnapshots.distinctVerts.filter (· ∈ X.modulator)} := by
    rw [TemporalGraphData.toDirTemporalGraph_symmetrizeSnapshots]
    have hB_eq : {u : {v // v ∈ X.inst.tgraph.vertices} |
        u.1 ∈ X.inst.tgraph.distinctVerts.filter (· ∈ X.modulator)} =
        {u : {v // v ∈ X.inst.tgraph.vertices} | u.1 ∈ X.modulator} := by
      ext u; simp [TemporalGraphData.mem_distinctVerts, u.2]
    exact hB_eq.symm ▸ hB
  have hmod := isListInherentModulator_of_dir strict X.inst.tgraph.symmetrizeSnapshots
    X.modulator hB_dir
  rw [hsymV] at hmod
  obtain ⟨hc_iff, hc_V, hc_E⟩ := compressWithModulator_spec X.inst.tgraph.nodup_distinctVerts hmod
  obtain ⟨hu_iff, hu_prop, hu_sz, _, _, _⟩ := cliqueToUndirOpenTCC_spec strict
    (compressWithModulator X.inst.tgraph.distinctVerts
      (dirReachArcs strict X.inst.tgraph.symmetrizeSnapshots) X.inst.k X.modulator)
  have hb_le := filter_mem_length_le (B_in := X.modulator) X.inst.tgraph.nodup_distinctVerts
  refine ⟨computableInPolyTime_kernelGivenModulatorUndir strict, ?_, hu_prop, ?_⟩
  · unfold kernelGivenModulatorUndir
    rw [hu_iff, hc_iff, mem_OpenTCC_iff_symmetrizeSnapshots, mem_DirOpenTCC_iff_hasBiClique, hsymV]
  · unfold kernelGivenModulatorUndir
    set b := (X.inst.tgraph.distinctVerts.filter (· ∈ X.modulator)).length
    set bm := X.modulator.toFinset.card
    generalize totalGraphSize _ = tot at hu_sz ⊢
    generalize (compressWithModulator _ _ _ _).graph.distinctVertices.length = nv at hc_V hu_sz
    generalize (normEdges (compressWithModulator _ _ _ _).graph).length = ne at hc_E hu_sz
    have hb3 : b * b * b ≤ bm ^ 3 := by
      calc b * b * b ≤ bm * bm * bm := Nat.mul_le_mul (Nat.mul_le_mul hb_le hb_le) hb_le
        _ = bm ^ 3 := by ring
    have hb2 : b * b ≤ bm ^ 3 := by
      rcases eq_or_ne b 0 with hb0 | hb0
      · simp [hb0]
      · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)).trans hb3
    have hb1 : b ≤ bm ^ 3 := by
      rcases eq_or_ne b 0 with hb0 | hb0
      · simp [hb0]
      · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)).trans hb2
    have hV_exp : b * (b + 1) = b * b + b := by ring
    have hE_exp : 2 * b * b * (b + 1) = 2 * (b * b * b) + 2 * (b * b) := by ring
    rw [hV_exp] at hc_V
    rw [hE_exp] at hc_E
    omega

/-- Endpoint extraction helper `arcEndpointsFlat M` (`≤ 2|M|` endpoints). -/
def arcEndpointsFlat (M : List (ℕ × ℕ)) : List ℕ :=
  M.flatMap fun e ↦ [e.1, e.2]

theorem mem_arcEndpointsFlat_iff {M : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ arcEndpointsFlat M ↔ ∃ e ∈ M, x = e.1 ∨ x = e.2 := by
  simp only [arcEndpointsFlat, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

@[scoped fun_prop]
theorem computableInPolyTime_arcEndpointsFlat :
    ComputableInPolyTime arcEndpointsFlat (encList (encPair encNat encNat)) (encList encNat) := by
  unfold arcEndpointsFlat
  apply flatMapWithInput id'
  have he := snd (encList (encPair encNat encNat)) (encPair encNat encNat)
  exact cons' ((fst encNat encNat).comp he) (cons' ((snd encNat encNat).comp he) (const []))

theorem arcEndpointsFlat_card_le (M : List (ℕ × ℕ)) :
    (arcEndpointsFlat M).toFinset.card ≤ 2 * M.toFinset.card := by
  classical
  have hsub : (arcEndpointsFlat M).toFinset ⊆
      M.toFinset.image Prod.fst ∪ M.toFinset.image Prod.snd := by
    intro x hx
    simp only [arcEndpointsFlat, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_image] at hx ⊢
    obtain ⟨e, he, rfl | rfl⟩ := hx
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩
  calc (arcEndpointsFlat M).toFinset.card
      ≤ (M.toFinset.image Prod.fst ∪ M.toFinset.image Prod.snd).card := Finset.card_le_card hsub
    _ ≤ (M.toFinset.image Prod.fst).card + (M.toFinset.image Prod.snd).card :=
        Finset.card_union_le _ _
    _ ≤ M.toFinset.card + M.toFinset.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * M.toFinset.card := (two_mul _).symm

/-- Directed kernelization algorithm given an arc-modification set `M`
(Theorem `\ref{Theorem kernel if set given}`). -/
def kernelGivenArcModDir (strict : Bool) (Y : TCCWithArcSet) : TCCInstance :=
  kernelGivenModulatorDir strict ⟨Y.inst, arcEndpointsFlat Y.arcs⟩

/-- Undirected kernelization algorithm given an arc-modification set `M`
(Theorem `\ref{Theorem kernel if set given}`). -/
def kernelGivenArcModUndir (strict : Bool) (Y : TCCWithArcSet) : TCCInstance :=
  kernelGivenModulatorUndir strict ⟨Y.inst, arcEndpointsFlat Y.arcs⟩

@[scoped fun_prop]
theorem computableInPolyTime_kernelGivenArcModDir (strict : Bool) :
    ComputableInPolyTime (kernelGivenArcModDir strict) encTCCWithArcSet encTCCInstance :=
  ((computableInPolyTime_kernelGivenModulatorDir strict).comp
    (encTCCWithModulator_mk_polyTime (encTCCWithArcSet_inst_polyTime id')
      (computableInPolyTime_arcEndpointsFlat.comp (encTCCWithArcSet_arcs_polyTime id')))).of_enc_eq
    fun Y ↦ by simp only [Function.comp_apply]; rfl

@[scoped fun_prop]
theorem computableInPolyTime_kernelGivenArcModUndir (strict : Bool) :
    ComputableInPolyTime (kernelGivenArcModUndir strict) encTCCWithArcSet encTCCInstance :=
  ((computableInPolyTime_kernelGivenModulatorUndir strict).comp
    (encTCCWithModulator_mk_polyTime (encTCCWithArcSet_inst_polyTime id')
      (computableInPolyTime_arcEndpointsFlat.comp (encTCCWithArcSet_arcs_polyTime id')))).of_enc_eq
    fun Y ↦ by simp only [Function.comp_apply]; rfl

/-- **Theorem (`\label{Theorem kernel if set given}`, directed, `Main-Transitivity.tex:1242`)**:
given an arc-modification set `M` towards transitivity of `G_R`, `kernelGivenArcModDir strict`
computes in polynomial time an equivalent proper instance of `DirOpenTCC strict` of total
combinatorial size `O(|M|^3)` (`≤ 208 · |M|^3 + 3`). -/
theorem kernelGivenArcModSet_dir_spec (strict : Bool) (Y : TCCWithArcSet)
    (hM : Digraph.IsArcModificationSet
      (Y.inst.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
      {p | (p.1.1, p.2.1) ∈ Y.arcs}) :
    ComputableInPolyTime (kernelGivenArcModDir strict) encTCCWithArcSet encTCCInstance ∧
      (kernelGivenArcModDir strict Y ∈ DirOpenTCC strict ↔ Y.inst ∈ DirOpenTCC strict) ∧
      (kernelGivenArcModDir strict Y).tgraph.toDirTemporalGraph.IsProper ∧
      totalGraphSize (kernelGivenArcModDir strict Y).tgraph ≤
        208 * Y.arcs.toFinset.card ^ 3 + 3 := by
  have hB : Digraph.IsInherentTransitivityModulator
      (Y.inst.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
      {u | u.1 ∈ arcEndpointsFlat Y.arcs} := by
    rw [Digraph.isInherentTransitivityModulator_iff]
    refine ⟨{p | (p.1.1, p.2.1) ∈ Y.arcs}, fun ⟨u, v⟩ hp ↦ ?_, hM⟩
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_ofPred_eq, arcEndpointsFlat, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨⟨(u.1, v.1), hp, Or.inl rfl⟩, ⟨(u.1, v.1), hp, Or.inr rfl⟩⟩
  obtain ⟨_, hiff, hprop, hsz⟩ :=
    kernelGivenInherentModulator_dir_spec strict ⟨Y.inst, arcEndpointsFlat Y.arcs⟩ hB
  have hcard := arcEndpointsFlat_card_le Y.arcs
  refine ⟨computableInPolyTime_kernelGivenArcModDir strict, hiff, hprop, ?_⟩
  unfold kernelGivenArcModDir
  calc totalGraphSize (kernelGivenModulatorDir strict ⟨Y.inst, arcEndpointsFlat Y.arcs⟩).tgraph
      ≤ 26 * (arcEndpointsFlat Y.arcs).toFinset.card ^ 3 + 3 := hsz
    _ ≤ 26 * (2 * Y.arcs.toFinset.card) ^ 3 + 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_left hcard 3)) 3
    _ = 208 * Y.arcs.toFinset.card ^ 3 + 3 := by ring

/-- **Theorem (`\label{Theorem kernel if set given}`, undirected, `Main-Transitivity.tex:1242`)**:
given an arc-modification set `M` towards transitivity of the undirected reachability graph,
`kernelGivenArcModUndir strict` computes in polynomial time an equivalent proper instance of
`OpenTCC strict` of total combinatorial size `O(|M|^3)` (`≤ 336 · |M|^3 + 3`). -/
theorem kernelGivenArcModSet_undir_spec (strict : Bool) (Y : TCCWithArcSet)
    (hM : Digraph.IsArcModificationSet
      (Y.inst.tgraph.toTemporalGraph.reachabilityDigraph strict)
      {p | (p.1.1, p.2.1) ∈ Y.arcs}) :
    ComputableInPolyTime (kernelGivenArcModUndir strict) encTCCWithArcSet encTCCInstance ∧
      (kernelGivenArcModUndir strict Y ∈ OpenTCC strict ↔ Y.inst ∈ OpenTCC strict) ∧
      (kernelGivenArcModUndir strict Y).tgraph.toTemporalGraph.IsProper ∧
      totalGraphSize (kernelGivenArcModUndir strict Y).tgraph ≤
        336 * Y.arcs.toFinset.card ^ 3 + 3 := by
  have hB : Digraph.IsInherentTransitivityModulator
      (Y.inst.tgraph.toTemporalGraph.reachabilityDigraph strict)
      {u | u.1 ∈ arcEndpointsFlat Y.arcs} := by
    rw [Digraph.isInherentTransitivityModulator_iff]
    refine ⟨{p | (p.1.1, p.2.1) ∈ Y.arcs}, fun ⟨u, v⟩ hp ↦ ?_, hM⟩
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_ofPred_eq, arcEndpointsFlat, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨⟨(u.1, v.1), hp, Or.inl rfl⟩, ⟨(u.1, v.1), hp, Or.inr rfl⟩⟩
  obtain ⟨_, hiff, hprop, hsz⟩ :=
    kernelGivenInherentModulator_undir_spec strict ⟨Y.inst, arcEndpointsFlat Y.arcs⟩ hB
  have hcard := arcEndpointsFlat_card_le Y.arcs
  refine ⟨computableInPolyTime_kernelGivenArcModUndir strict, hiff, hprop, ?_⟩
  unfold kernelGivenArcModUndir
  calc totalGraphSize (kernelGivenModulatorUndir strict ⟨Y.inst, arcEndpointsFlat Y.arcs⟩).tgraph
      ≤ 42 * (arcEndpointsFlat Y.arcs).toFinset.card ^ 3 + 3 := hsz
    _ ≤ 42 * (2 * Y.arcs.toFinset.card) ^ 3 + 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 42 (Nat.pow_le_pow_left hcard 3)) 3
    _ = 336 * Y.arcs.toFinset.card ^ 3 + 3 := by ring

/-- Directed kernelization algorithm given a pure arc-addition set `M` (`A ∩ M = ∅`,
Lemma L1251). -/
def kernelGivenArcAddDir (strict : Bool) (Y : TCCWithArcSet) : TCCInstance :=
  cliqueToDirOpenTCC
    (compressWithAddition Y.inst.tgraph.distinctVerts
      (dirReachArcs strict Y.inst.tgraph) Y.inst.k (arcEndpointsFlat Y.arcs))

/-- Undirected kernelization algorithm given a pure arc-addition set `M` (`A ∩ M = ∅`,
Lemma L1251). -/
def kernelGivenArcAddUndir (strict : Bool) (Y : TCCWithArcSet) : TCCInstance :=
  cliqueToUndirOpenTCC
    (compressWithAddition Y.inst.tgraph.distinctVerts
      (dirReachArcs strict Y.inst.tgraph.symmetrizeSnapshots) Y.inst.k (arcEndpointsFlat Y.arcs))

@[scoped fun_prop]
theorem computableInPolyTime_kernelGivenArcAddDir (strict : Bool) :
    ComputableInPolyTime (kernelGivenArcAddDir strict) encTCCWithArcSet encTCCInstance := by
  have htg := encTCCInstance_tgraph_polyTime (encTCCWithArcSet_inst_polyTime id')
  have hk := encTCCInstance_k_polyTime (encTCCWithArcSet_inst_polyTime id')
  have hB := computableInPolyTime_arcEndpointsFlat.comp (encTCCWithArcSet_arcs_polyTime id')
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hA := (computableInPolyTime_dirReachArcs strict).comp htg
  exact (computableInPolyTime_cliqueToDirOpenTCC.comp
    (computableInPolyTime_compressWithAddition.comp (((hV.prod hA).prod hk).prod hB))).of_enc_eq
    fun Y ↦ by simp only [Function.comp_apply]; rfl

@[scoped fun_prop]
theorem computableInPolyTime_kernelGivenArcAddUndir (strict : Bool) :
    ComputableInPolyTime (kernelGivenArcAddUndir strict) encTCCWithArcSet encTCCInstance := by
  have htg := encTCCInstance_tgraph_polyTime (encTCCWithArcSet_inst_polyTime id')
  have hsym := TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp htg
  have hk := encTCCInstance_k_polyTime (encTCCWithArcSet_inst_polyTime id')
  have hB := computableInPolyTime_arcEndpointsFlat.comp (encTCCWithArcSet_arcs_polyTime id')
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hA := (computableInPolyTime_dirReachArcs strict).comp hsym
  exact (computableInPolyTime_cliqueToUndirOpenTCC.comp
    (computableInPolyTime_compressWithAddition.comp (((hV.prod hA).prod hk).prod hB))).of_enc_eq
    fun Y ↦ by simp only [Function.comp_apply]; rfl

/-- **Lemma (`Main-Transitivity.tex:1251`, directed)**:
given a pure arc-addition set `M` (`A ∩ M = ∅`) towards transitivity of `G_R`,
`kernelGivenArcAddDir strict` computes in polynomial time an equivalent proper instance of
`DirOpenTCC strict` of total combinatorial size `O(|M|^2)` (`≤ 100 · |M|^2 + 2`). -/
theorem kernelGivenArcAddSet_dir_spec (strict : Bool) (Y : TCCWithArcSet)
    (hM : Digraph.IsArcAdditionSet
      (Y.inst.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
      {p | (p.1.1, p.2.1) ∈ Y.arcs}) :
    ComputableInPolyTime (kernelGivenArcAddDir strict) encTCCWithArcSet encTCCInstance ∧
      (kernelGivenArcAddDir strict Y ∈ DirOpenTCC strict ↔ Y.inst ∈ DirOpenTCC strict) ∧
      (kernelGivenArcAddDir strict Y).tgraph.toDirTemporalGraph.IsProper ∧
      totalGraphSize (kernelGivenArcAddDir strict Y).tgraph ≤
        100 * Y.arcs.toFinset.card ^ 2 + 2 := by
  set B_in := arcEndpointsFlat Y.arcs
  have hMB : {p : {v // v ∈ Y.inst.tgraph.vertices} × {v // v ∈ Y.inst.tgraph.vertices} |
      (p.1.1, p.2.1) ∈ Y.arcs} ⊆
      {u | u.1 ∈ Y.inst.tgraph.distinctVerts.filter (· ∈ B_in)} ×ˢ
        {u | u.1 ∈ Y.inst.tgraph.distinctVerts.filter (· ∈ B_in)} := by
    rintro ⟨u, v⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_ofPred_eq, List.mem_filter,
      TemporalGraphData.mem_distinctVerts, decide_eq_true_eq, B_in, arcEndpointsFlat,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨⟨u.2, (u.1, v.1), hp, Or.inl rfl⟩, ⟨v.2, (u.1, v.1), hp, Or.inr rfl⟩⟩
  have hinh : Digraph.IsInherentTransitivityModulator
      (Y.inst.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
      {u | u.1 ∈ Y.inst.tgraph.distinctVerts.filter (· ∈ B_in)} := by
    rw [Digraph.isInherentTransitivityModulator_iff]
    exact ⟨{p | (p.1.1, p.2.1) ∈ Y.arcs}, hMB, ((Digraph.isArcAdditionSet_iff _ _).mp hM).2⟩
  have hmod := isListInherentModulator_of_dir strict Y.inst.tgraph B_in hinh
  have h2hop := hasWhiteTwoHop_of_dir_addition strict Y.inst.tgraph B_in hMB hM
  obtain ⟨hc_iff, hc_V, hc_E⟩ :=
    compressWithAddition_spec Y.inst.tgraph.nodup_distinctVerts hmod h2hop
  obtain ⟨hd_iff, hd_prop, hd_sz, _, _, _⟩ := cliqueToDirOpenTCC_spec strict
    (compressWithAddition Y.inst.tgraph.distinctVerts (dirReachArcs strict Y.inst.tgraph)
      Y.inst.k B_in)
  have hb_le : (Y.inst.tgraph.distinctVerts.filter (· ∈ B_in)).length ≤
      2 * Y.arcs.toFinset.card :=
    (filter_mem_length_le Y.inst.tgraph.nodup_distinctVerts).trans
      (arcEndpointsFlat_card_le Y.arcs)
  refine ⟨computableInPolyTime_kernelGivenArcAddDir strict, ?_, hd_prop, ?_⟩
  · unfold kernelGivenArcAddDir
    rw [hd_iff, hc_iff, ← mem_DirOpenTCC_iff_hasBiClique]
  · unfold kernelGivenArcAddDir
    set b := (Y.inst.tgraph.distinctVerts.filter (· ∈ B_in)).length
    set m := Y.arcs.toFinset.card
    generalize totalGraphSize _ = tot at hd_sz ⊢
    generalize (compressWithAddition _ _ _ _).graph.distinctVertices.length = nv at hc_V hd_sz
    generalize (normEdges (compressWithAddition _ _ _ _).graph).length = ne at hc_E hd_sz
    have hb_sq : b * b ≤ 4 * m ^ 2 := by
      calc b * b ≤ (2 * m) * (2 * m) := Nat.mul_le_mul hb_le hb_le
        _ = 4 * m ^ 2 := by ring
    have hm_sq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    rw [Nat.mul_assoc] at hc_E
    omega

/-- **Lemma (`Main-Transitivity.tex:1251`, undirected)**:
given a pure arc-addition set `M` (`A ∩ M = ∅`) towards transitivity of the undirected reachability
graph, `kernelGivenArcAddUndir strict` computes in polynomial time an equivalent proper instance of
`OpenTCC strict` of total combinatorial size `O(|M|^2)` (`≤ 164 · |M|^2 + 2`). -/
theorem kernelGivenArcAddSet_undir_spec (strict : Bool) (Y : TCCWithArcSet)
    (hM : Digraph.IsArcAdditionSet
      (Y.inst.tgraph.toTemporalGraph.reachabilityDigraph strict)
      {p | (p.1.1, p.2.1) ∈ Y.arcs}) :
    ComputableInPolyTime (kernelGivenArcAddUndir strict) encTCCWithArcSet encTCCInstance ∧
      (kernelGivenArcAddUndir strict Y ∈ OpenTCC strict ↔ Y.inst ∈ OpenTCC strict) ∧
      (kernelGivenArcAddUndir strict Y).tgraph.toTemporalGraph.IsProper ∧
      totalGraphSize (kernelGivenArcAddUndir strict Y).tgraph ≤
        164 * Y.arcs.toFinset.card ^ 2 + 2 := by
  set B_in := arcEndpointsFlat Y.arcs
  have hsymV : Y.inst.tgraph.symmetrizeSnapshots.distinctVerts = Y.inst.tgraph.distinctVerts := rfl
  have hM_dir : Digraph.IsArcAdditionSet
      (Y.inst.tgraph.symmetrizeSnapshots.toDirTemporalGraph.reachabilityDigraph strict)
      {p | (p.1.1, p.2.1) ∈ Y.arcs} := by
    rw [TemporalGraphData.toDirTemporalGraph_symmetrizeSnapshots]; exact hM
  have hMB : {p : {v // v ∈ Y.inst.tgraph.symmetrizeSnapshots.vertices} ×
      {v // v ∈ Y.inst.tgraph.symmetrizeSnapshots.vertices} | (p.1.1, p.2.1) ∈ Y.arcs} ⊆
      {u | u.1 ∈ Y.inst.tgraph.symmetrizeSnapshots.distinctVerts.filter (· ∈ B_in)} ×ˢ
        {u | u.1 ∈ Y.inst.tgraph.symmetrizeSnapshots.distinctVerts.filter (· ∈ B_in)} := by
    rintro ⟨u, v⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_ofPred_eq, List.mem_filter,
      TemporalGraphData.mem_distinctVerts, decide_eq_true_eq, B_in, arcEndpointsFlat,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨⟨u.2, (u.1, v.1), hp, Or.inl rfl⟩, ⟨v.2, (u.1, v.1), hp, Or.inr rfl⟩⟩
  have hinh : Digraph.IsInherentTransitivityModulator
      (Y.inst.tgraph.symmetrizeSnapshots.toDirTemporalGraph.reachabilityDigraph strict)
      {u | u.1 ∈ Y.inst.tgraph.symmetrizeSnapshots.distinctVerts.filter (· ∈ B_in)} := by
    rw [Digraph.isInherentTransitivityModulator_iff]
    exact ⟨{p | (p.1.1, p.2.1) ∈ Y.arcs}, hMB, ((Digraph.isArcAdditionSet_iff _ _).mp hM_dir).2⟩
  have hmod := isListInherentModulator_of_dir strict Y.inst.tgraph.symmetrizeSnapshots B_in hinh
  have h2hop := hasWhiteTwoHop_of_dir_addition strict Y.inst.tgraph.symmetrizeSnapshots B_in
    hMB hM_dir
  rw [hsymV] at hmod h2hop
  obtain ⟨hc_iff, hc_V, hc_E⟩ :=
    compressWithAddition_spec Y.inst.tgraph.nodup_distinctVerts hmod h2hop
  obtain ⟨hu_iff, hu_prop, hu_sz, _, _, _⟩ := cliqueToUndirOpenTCC_spec strict
    (compressWithAddition Y.inst.tgraph.distinctVerts
      (dirReachArcs strict Y.inst.tgraph.symmetrizeSnapshots) Y.inst.k B_in)
  have hb_le : (Y.inst.tgraph.distinctVerts.filter (· ∈ B_in)).length ≤
      2 * Y.arcs.toFinset.card :=
    (filter_mem_length_le Y.inst.tgraph.nodup_distinctVerts).trans
      (arcEndpointsFlat_card_le Y.arcs)
  refine ⟨computableInPolyTime_kernelGivenArcAddUndir strict, ?_, hu_prop, ?_⟩
  · unfold kernelGivenArcAddUndir
    rw [hu_iff, hc_iff, mem_OpenTCC_iff_symmetrizeSnapshots, mem_DirOpenTCC_iff_hasBiClique, hsymV]
  · unfold kernelGivenArcAddUndir
    set b := (Y.inst.tgraph.distinctVerts.filter (· ∈ B_in)).length
    set m := Y.arcs.toFinset.card
    generalize totalGraphSize _ = tot at hu_sz ⊢
    generalize (compressWithAddition _ _ _ _).graph.distinctVertices.length = nv at hc_V hu_sz
    generalize (normEdges (compressWithAddition _ _ _ _).graph).length = ne at hc_E hu_sz
    have hb_sq : b * b ≤ 4 * m ^ 2 := by
      calc b * b ≤ (2 * m) * (2 * m) := Nat.mul_le_mul hb_le hb_le
        _ = 4 * m ^ 2 := by ring
    have hm_sq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    rw [Nat.mul_assoc] at hc_E
    omega

end Papers.arxiv_2406_19514
