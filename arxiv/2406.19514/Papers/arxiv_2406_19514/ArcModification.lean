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

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2406_19514.ArcModGivenSet

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Unconditional `O(δ_aa^2)` Polynomial Kernel for `Open-TCC` (`arXiv:2406.19514`, §4 Corollary)

Under standard Lean axioms, this module formalizes the polynomial-time computation of the unique
minimum arc-addition set `transClosureMissingArcs` and the resulting unconditional `O(δ_aa^2)`
polynomial kernel for `Open-TCC` (Corollary 18, `Main-Transitivity.tex:1313`) across all four
variants (directed/undirected, strict/non-strict), together with a non-degenerate Section 4
witness.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Transitive-Closure Missing-Arcs Computation and Corollary L1313 (`O(taa^2)` Kernel) -/

/-- One relation-squaring step towards the transitive closure on `V`. -/
def tcStep (V : List ℕ) (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (allPairs V).filter fun p ↦
    decide (p ∈ R) || V.any fun w ↦ decide ((p.1, w) ∈ R) && decide ((w, p.2) ∈ R)

/-- Transitive closure arc list on `V` (`|allPairs V| + 1` iterations). -/
def tcClosureArcs (V : List ℕ) (A₀ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (tcStep V)^[(allPairs V).length + 1] A₀

/-- Polynomial-time computation of the unique minimum arc-addition set `transClosureMissingArcs`
of `𝒢.toDirTemporalGraph.reachabilityDigraph strict`. -/
def computeDirTransClosureMissingArcs (strict : Bool) (𝒢 : TemporalGraphData) : List (ℕ × ℕ) :=
  let V := 𝒢.distinctVerts
  let A₀ := dirReachArcs strict 𝒢
  (tcClosureArcs V A₀).filter fun p ↦ !decide (p ∈ A₀)

private theorem tcStep_iter_sub_or_init (V : List ℕ) (A₀ : List (ℕ × ℕ)) :
    ∀ i, i = 0 ∨ (tcStep V)^[i] A₀ <+ allPairs V := by
  intro i
  cases i with
  | zero => exact Or.inl rfl
  | succ j =>
    right
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

@[scoped fun_prop]
theorem computableInPolyTime_computeDirTransClosureMissingArcs (strict : Bool) :
    ComputableInPolyTime (computeDirTransClosureMissingArcs strict) encTemporalGraphData
      (encList (encPair encNat encNat)) := by
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  have hstep : ComputableInPolyTime (fun q : List ℕ × List (ℕ × ℕ) ↦ tcStep q.1 q.2)
      encVA encA := by
    unfold tcStep
    apply filterWithInput (computableInPolyTime_allPairs.comp (fst (encList encNat) encA))
    let enc1 := encPair encVA (encPair encNat encNat)
    have hq := fst encVA (encPair encNat encNat)
    have hp := snd encVA (encPair encNat encNat)
    have hR := (snd (encList encNat) encA).comp hq
    refine bool_or' (decide_mem hR hp) ?_
    apply anyWithInput ((fst (encList encNat) encA).comp hq)
    have hq2 := hq.comp (fst enc1 encNat)
    have hp2 := hp.comp (fst enc1 encNat)
    have hw2 := snd enc1 encNat
    have hR2 := (snd (encList encNat) encA).comp hq2
    have hu2 := (fst encNat encNat).comp hp2
    have hv2 := (snd encNat encNat).comp hp2
    exact bool_and' (decide_mem hR2 (hu2.prod hw2)) (decide_mem hR2 (hw2.prod hv2))
  have htc : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) ↦ tcClosureArcs p.1 p.2)
      encVA encA := by
    have hall := computableInPolyTime_allPairs.comp (fst (encList encNat) encA)
    have hcnt := unary_add.comp (((length_list (encPair encNat encNat)).comp hall).prod (const 1))
    obtain ⟨cP, dP, hP_le⟩ := hall.polyBounded_length.exists_le
    refine iterateWith (encPar := encList encNat) (encState := encA)
      (par := Prod.fst) (count := fun p ↦ (allPairs p.1).length + 1) (init := Prod.snd)
      (step := tcStep) (fst _ _) hcnt (snd _ _) hstep
      (bound := fun p ↦ cP * ((encVA p).length + 1) ^ dP + (encVA p).length) (by growth_poly) ?_
    intro p i _
    rcases tcStep_iter_sub_or_init p.1 p.2 i with rfl | hsub
    · exact (length_le_encPair_right (encList encNat) encA p).trans (Nat.le_add_left _ _)
    · exact ((length_encList_sublist (encPair encNat encNat) hsub).trans (hP_le p)).trans
        (Nat.le_add_right _ _)
  unfold computeDirTransClosureMissingArcs
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts
  have hA0 := computableInPolyTime_dirReachArcs strict
  have hclos := htc.comp (hV.prod hA0)
  apply filterWithInput hclos
  exact bool_not.comp
    (decide_mem (hA0.comp (fst encTemporalGraphData _)) (snd encTemporalGraphData _))

theorem computeDirTransClosureMissingArcs_spec (strict : Bool) (𝒢 : TemporalGraphData) :
    let M := computeDirTransClosureMissingArcs strict 𝒢
    M.toFinset.card = 𝒢.dirTaa strict ∧
      Digraph.IsArcAdditionSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {p | (p.1.1, p.2.1) ∈ M} := by
  classical
  set V := 𝒢.distinctVerts
  set A₀ := dirReachArcs strict 𝒢
  set G := 𝒢.toDirTemporalGraph.reachabilityDigraph strict
  set P := allPairs V
  have hA₀_P : ∀ p ∈ A₀, p ∈ P := by
    intro ⟨u, v⟩ hp
    obtain ⟨hu, hv, _⟩ := (mem_dirReachArcs_iff strict 𝒢).mp hp
    exact mem_allPairs.mpr ⟨TemporalGraphData.mem_distinctVerts.mpr hu,
      TemporalGraphData.mem_distinctVerts.mpr hv⟩
  let R : ℕ → List (ℕ × ℕ) := fun n ↦ (tcStep V)^[n] A₀
  have hR_P : ∀ n p, p ∈ R n → p ∈ P := by
    intro n
    induction n with
    | zero => exact hA₀_P
    | succ n _ =>
      intro p hp
      dsimp only [R] at hp
      rw [Function.iterate_succ_apply'] at hp
      exact (List.mem_filter.mp hp).1
  have hR_mono : ∀ n p, p ∈ R n → p ∈ R (n + 1) := by
    intro n p hp
    dsimp only [R]
    rw [Function.iterate_succ_apply', tcStep]
    refine List.mem_filter.mpr ⟨hR_P n p hp, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    exact Or.inl hp
  have hR_mono_le : ∀ {a b} (_ : a ≤ b) p, p ∈ R a → p ∈ R b := by
    intro a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; exact fun _ h ↦ h
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact fun _ h ↦ h
      · exact fun p hp ↦ hR_mono b p (ih (Nat.lt_succ_iff.mp hlt) p hp)
  have hstep_congr : ∀ {L₁ L₂ : List (ℕ × ℕ)}, (∀ p, p ∈ L₁ ↔ p ∈ L₂) →
      tcStep V L₁ = tcStep V L₂ := by
    intro L₁ L₂ hiff
    unfold tcStep
    congr 1; funext p
    have h1 : decide (p ∈ L₁) = decide (p ∈ L₂) := Bool.eq_iff_iff.mpr (by simp [hiff])
    have h2 : (V.any fun w ↦ decide ((p.1, w) ∈ L₁) && decide ((w, p.2) ∈ L₁)) =
        (V.any fun w ↦ decide ((p.1, w) ∈ L₂) && decide ((w, p.2) ∈ L₂)) := by
      congr 1; funext w
      have ha : decide ((p.1, w) ∈ L₁) = decide ((p.1, w) ∈ L₂) :=
        Bool.eq_iff_iff.mpr (by simp [hiff])
      have hb : decide ((w, p.2) ∈ L₁) = decide ((w, p.2) ∈ L₂) :=
        Bool.eq_iff_iff.mpr (by simp [hiff])
      rw [ha, hb]
    rw [h1, h2]
  have hex_fix : ∃ n ≤ P.length, (R (n + 1)).toFinset = (R n).toFinset := by
    by_contra hno
    push Not at hno
    have hlt_card : ∀ n ≤ P.length, (R n).toFinset.card < (R (n + 1)).toFinset.card := by
      intro n hn
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun p hp ↦ List.mem_toFinset.mpr (hR_mono n p (List.mem_toFinset.mp hp)),
          (hno n hn).symm⟩)
    have hind_c : ∀ k ≤ P.length + 1, k ≤ (R k).toFinset.card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hlt_card k (by omega)
        omega
    have htop := hind_c (P.length + 1) le_rfl
    have hcap : (R (P.length + 1)).toFinset.card ≤ P.length := by
      have hsub : (R (P.length + 1)).toFinset ⊆ P.toFinset :=
        fun p hp ↦ List.mem_toFinset.mpr (hR_P _ p (List.mem_toFinset.mp hp))
      exact (Finset.card_le_card hsub).trans P.toFinset_card_le
    omega
  obtain ⟨n₀, hn₀, hfix₀⟩ := hex_fix
  have hfix_mem : ∀ m ≥ n₀, ∀ p, p ∈ R m ↔ p ∈ R n₀ := by
    intro m hm
    induction m with
    | zero =>
      have hn0 : n₀ = 0 := by omega
      rw [hn0]; exact fun _ ↦ Iff.rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact fun _ ↦ Iff.rfl
      · have ihm := ih (Nat.lt_succ_iff.mp hlt)
        have h1 : R (m + 1) = tcStep V (R m) := Function.iterate_succ_apply' _ _ _
        have h2 : R (n₀ + 1) = tcStep V (R n₀) := Function.iterate_succ_apply' _ _ _
        rw [h1, hstep_congr ihm, ← h2]
        simp [← List.mem_toFinset, hfix₀]
  set R_star := tcClosureArcs V A₀
  have hR_star_fix : ∀ p, p ∈ tcStep V R_star ↔ p ∈ R_star := by
    intro p
    have h1 := hfix_mem (P.length + 1) (by omega) p
    have h2 := hfix_mem (P.length + 2) (by omega) p
    have hstep_eq : R (P.length + 2) = tcStep V R_star := Function.iterate_succ_apply' _ _ _
    have hR_eq : R (P.length + 1) = R_star := rfl
    rw [← hstep_eq, h2, ← h1, hR_eq]
  have hR_sound : ∀ n (u v : {v // v ∈ 𝒢.vertices}), (u.1, v.1) ∈ R n →
      Relation.TransGen G.Adj u v := by
    intro n
    induction n with
    | zero =>
      intro u v hp
      exact Relation.TransGen.single (((mem_dirReachArcs_iff strict 𝒢).mp hp).2.2)
    | succ n ih =>
      intro u v hp
      dsimp only [R] at hp
      rw [Function.iterate_succ_apply', tcStep] at hp
      simp only [List.mem_filter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hp
      rcases hp.2 with hprev | ⟨w, hwV, h1, h2⟩
      · exact ih u v hprev
      · let w' : {v // v ∈ 𝒢.vertices} := ⟨w, TemporalGraphData.mem_distinctVerts.mp hwV⟩
        exact (ih u w' h1).trans (ih w' v h2)
  have hR_complete : ∀ (u v : {v // v ∈ 𝒢.vertices}),
      Relation.TransGen G.Adj u v → (u.1, v.1) ∈ R_star := by
    intro u v htr
    induction htr with
    | @single w hadj =>
      exact hR_mono_le (Nat.zero_le (P.length + 1)) _
        ((mem_dirReachArcs_iff strict 𝒢).mpr ⟨u.2, w.2, hadj⟩)
    | @tail b c _ hbc ih =>
      apply (hR_star_fix (u.1, c.1)).mp
      unfold tcStep
      refine List.mem_filter.mpr ⟨mem_allPairs.mpr ⟨TemporalGraphData.mem_distinctVerts.mpr u.2,
        TemporalGraphData.mem_distinctVerts.mpr c.2⟩, ?_⟩
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inr ⟨b.1, TemporalGraphData.mem_distinctVerts.mpr b.2, ih, ?_⟩
      exact hR_mono_le (Nat.zero_le (P.length + 1)) _
        ((mem_dirReachArcs_iff strict 𝒢).mpr ⟨b.2, c.2, hbc⟩)
  set M := computeDirTransClosureMissingArcs strict 𝒢
  have hM_mem_iff : ∀ u v : {v // v ∈ 𝒢.vertices},
      (u.1, v.1) ∈ M ↔ (u, v) ∈ Digraph.transClosureMissingArcs G := by
    intro u v
    simp only [M, computeDirTransClosureMissingArcs, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, Digraph.mem_transClosureMissingArcs_iff]
    exact ⟨fun ⟨hr, hna⟩ ↦ ⟨hR_sound _ u v hr, fun hadj ↦
        hna ((mem_dirReachArcs_iff strict 𝒢).mpr ⟨u.2, v.2, hadj⟩)⟩,
      fun ⟨htr, hna⟩ ↦ ⟨hR_complete u v htr, fun ha ↦
        hna (((mem_dirReachArcs_iff strict 𝒢).mp ha).2.2)⟩⟩
  have hM_set_eq : {p : {v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices} | (p.1.1, p.2.1) ∈ M} =
      Digraph.transClosureMissingArcs G := by
    ext ⟨u, v⟩; exact hM_mem_iff u v
  refine ⟨?_, hM_set_eq.symm ▸ Digraph.isArcAdditionSet_transClosureMissingArcs G⟩
  let F : Finset ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices}) :=
    Finset.univ.filter (· ∈ Digraph.transClosureMissingArcs G)
  let emb : ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices}) → ℕ × ℕ :=
    fun p ↦ (p.1.1, p.2.1)
  have hinj_emb : Set.InjOn emb (F : Set _) := fun _ _ _ _ h ↦
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  have himg_eq : F.image emb = M.toFinset := by
    ext ⟨a, b⟩
    simp only [F, emb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨⟨u, v⟩, hp, heq⟩
      have ha : u.1 = a := (Prod.mk.inj heq).1
      have hb : v.1 = b := (Prod.mk.inj heq).2
      subst ha; subst hb
      exact (hM_mem_iff u v).mpr hp
    · intro hm
      have hP_ab : (a, b) ∈ P := hR_P (P.length + 1) (a, b) (List.mem_filter.mp hm).1
      obtain ⟨haV, hbV⟩ := mem_allPairs.mp hP_ab
      let u : {v // v ∈ 𝒢.vertices} := ⟨a, TemporalGraphData.mem_distinctVerts.mp haV⟩
      let v : {v // v ∈ 𝒢.vertices} := ⟨b, TemporalGraphData.mem_distinctVerts.mp hbV⟩
      exact ⟨(u, v), (hM_mem_iff u v).mp hm, rfl⟩
  have hM_eq_F : M.toFinset.card = F.card := by
    rw [← himg_eq, Finset.card_image_of_injOn hinj_emb]
  rw [hM_eq_F]
  have hF_set : (F : Set _) = Digraph.transClosureMissingArcs G := by ext p; simp [F]
  have hle1 : 𝒢.dirTaa strict ≤ F.card :=
    Digraph.transitivityArcAddDist_le_card
      (hF_set ▸ Digraph.isArcAdditionSet_transClosureMissingArcs G)
  obtain ⟨M_min, hM_min_card, hM_min_add⟩ := Digraph.exists_finset_isArcAdditionSet_card_eq G
  have hsub_min : F ⊆ M_min := by
    intro p hp
    exact Digraph.transClosureMissingArcs_subset_of_isArcAdditionSet hM_min_add
      (Finset.mem_filter.mp hp).2
  have hle2 : F.card ≤ 𝒢.dirTaa strict := (Finset.card_le_card hsub_min).trans_eq hM_min_card
  exact le_antisymm hle2 hle1

/-- Directed `O(δ_aa^2)` polynomial kernelization algorithm (Corollary L1313). -/
def dirTaaKernel (strict : Bool) (I : TCCInstance) : TCCInstance :=
  cliqueToDirOpenTCC
    (compressWithAddition I.tgraph.distinctVerts
      (dirReachArcs strict I.tgraph) I.k
      (arcEndpointsFlat (computeDirTransClosureMissingArcs strict I.tgraph)))

/-- Undirected `O(δ_aa^2)` polynomial kernelization algorithm (Corollary L1313). -/
def undirTaaKernel (strict : Bool) (I : TCCInstance) : TCCInstance :=
  cliqueToUndirOpenTCC
    (compressWithAddition I.tgraph.distinctVerts
      (dirReachArcs strict I.tgraph.symmetrizeSnapshots) I.k
      (arcEndpointsFlat
        (computeDirTransClosureMissingArcs strict I.tgraph.symmetrizeSnapshots)))

@[scoped fun_prop]
theorem computableInPolyTime_dirTaaKernel (strict : Bool) :
    ComputableInPolyTime (dirTaaKernel strict) encTCCInstance encTCCInstance := by
  have htg := encTCCInstance_tgraph_polyTime id'
  have hk := encTCCInstance_k_polyTime id'
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hA := (computableInPolyTime_dirReachArcs strict).comp htg
  have hB := computableInPolyTime_arcEndpointsFlat.comp
    ((computableInPolyTime_computeDirTransClosureMissingArcs strict).comp htg)
  exact (computableInPolyTime_cliqueToDirOpenTCC.comp
    (computableInPolyTime_compressWithAddition.comp (((hV.prod hA).prod hk).prod hB))).of_enc_eq
    fun I ↦ by simp only [Function.comp_apply]; rfl

@[scoped fun_prop]
theorem computableInPolyTime_undirTaaKernel (strict : Bool) :
    ComputableInPolyTime (undirTaaKernel strict) encTCCInstance encTCCInstance := by
  have htg := encTCCInstance_tgraph_polyTime id'
  have hsym := TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp htg
  have hk := encTCCInstance_k_polyTime id'
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hA := (computableInPolyTime_dirReachArcs strict).comp hsym
  have hB := computableInPolyTime_arcEndpointsFlat.comp
    ((computableInPolyTime_computeDirTransClosureMissingArcs strict).comp hsym)
  exact (computableInPolyTime_cliqueToUndirOpenTCC.comp
    (computableInPolyTime_compressWithAddition.comp (((hV.prod hA).prod hk).prod hB))).of_enc_eq
    fun I ↦ by simp only [Function.comp_apply]; rfl

private theorem dirTaaKernel_core (strict : Bool) (I : TCCInstance) :
    (dirTaaKernel strict I ∈ DirOpenTCC strict ↔ I ∈ DirOpenTCC strict) ∧
      (dirTaaKernel strict I).tgraph.toDirTemporalGraph.IsProper ∧
      totalGraphSize (dirTaaKernel strict I).tgraph ≤ 100 * (I.tgraph.dirTaa strict) ^ 2 + 2 ∧
      (encTCCInstance (dirTaaKernel strict I)).length ≤
        256 * (100 * (I.tgraph.dirTaa strict) ^ 2 + 5) ^ 2 := by
  set M := computeDirTransClosureMissingArcs strict I.tgraph
  obtain ⟨hM_card, hM_add⟩ := computeDirTransClosureMissingArcs_spec strict I.tgraph
  set B_in := arcEndpointsFlat M
  have hMB : {p : {v // v ∈ I.tgraph.vertices} × {v // v ∈ I.tgraph.vertices} |
      (p.1.1, p.2.1) ∈ M} ⊆
      {u | u.1 ∈ I.tgraph.distinctVerts.filter (· ∈ B_in)} ×ˢ
        {u | u.1 ∈ I.tgraph.distinctVerts.filter (· ∈ B_in)} := by
    rintro ⟨u, v⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_ofPred_eq, List.mem_filter,
      TemporalGraphData.mem_distinctVerts, decide_eq_true_eq, B_in, mem_arcEndpointsFlat_iff]
    exact ⟨⟨u.2, (u.1, v.1), hp, Or.inl rfl⟩, ⟨v.2, (u.1, v.1), hp, Or.inr rfl⟩⟩
  have hinh : Digraph.IsInherentTransitivityModulator
      (I.tgraph.toDirTemporalGraph.reachabilityDigraph strict)
      {u | u.1 ∈ I.tgraph.distinctVerts.filter (· ∈ B_in)} := by
    rw [Digraph.isInherentTransitivityModulator_iff]
    exact ⟨{p | (p.1.1, p.2.1) ∈ M}, hMB, ((Digraph.isArcAdditionSet_iff _ _).mp hM_add).2⟩
  obtain ⟨hc_iff, hc_V, hc_E⟩ := compressWithAddition_spec I.tgraph.nodup_distinctVerts
    (isListInherentModulator_of_dir strict I.tgraph B_in hinh)
    (hasWhiteTwoHop_of_dir_addition strict I.tgraph B_in hMB hM_add)
  set X := compressWithAddition I.tgraph.distinctVerts (dirReachArcs strict I.tgraph) I.k B_in
  obtain ⟨hd_iff, hd_prop, hd_sz, _, _, _⟩ := cliqueToDirOpenTCC_spec strict X
  have henc := encTCCInstance_cliqueToDirOpenTCC_length_le X
  dsimp only at henc
  have hb_le : (I.tgraph.distinctVerts.filter (· ∈ B_in)).length ≤ 2 * I.tgraph.dirTaa strict :=
    (filter_mem_length_le I.tgraph.nodup_distinctVerts).trans
      ((arcEndpointsFlat_card_le M).trans_eq (congrArg (2 * ·) hM_card))
  have hlin : X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 1 ≤
      100 * (I.tgraph.dirTaa strict) ^ 2 + 2 := by
    set b := (I.tgraph.distinctVerts.filter (· ∈ B_in)).length
    set d := I.tgraph.dirTaa strict
    generalize X.graph.distinctVertices.length = nv at hc_V ⊢
    generalize (normEdges X.graph).length = ne at hc_E ⊢
    have hb_sq : b * b ≤ 4 * d ^ 2 := by
      calc b * b ≤ (2 * d) * (2 * d) := Nat.mul_le_mul hb_le hb_le
        _ = 4 * d ^ 2 := by ring
    have hd_sq : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
    rw [Nat.mul_assoc] at hc_E
    omega
  have hN_le : X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 3 ≤
      100 * (I.tgraph.dirTaa strict) ^ 2 + 5 := by omega
  have hk_eq : dirTaaKernel strict I = cliqueToDirOpenTCC X := rfl
  rw [hk_eq]
  exact ⟨hd_iff.trans (hc_iff.trans (mem_DirOpenTCC_iff_hasBiClique strict I).symm),
    hd_prop, hd_sz.trans hlin, henc.trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hN_le 2))⟩

private theorem undirTaaKernel_core (strict : Bool) (I : TCCInstance) :
    (undirTaaKernel strict I ∈ OpenTCC strict ↔ I ∈ OpenTCC strict) ∧
      (undirTaaKernel strict I).tgraph.toTemporalGraph.IsProper ∧
      totalGraphSize (undirTaaKernel strict I).tgraph ≤ 164 * (I.tgraph.taa strict) ^ 2 + 2 ∧
      (encTCCInstance (undirTaaKernel strict I)).length ≤
        256 * (164 * (I.tgraph.taa strict) ^ 2 + 5) ^ 3 := by
  set M := computeDirTransClosureMissingArcs strict I.tgraph.symmetrizeSnapshots
  obtain ⟨hM_card, hM_add⟩ :=
    computeDirTransClosureMissingArcs_spec strict I.tgraph.symmetrizeSnapshots
  rw [← TemporalGraphData.taa_eq_dirTaa_symmetrizeSnapshots] at hM_card
  set B_in := arcEndpointsFlat M
  have hsymV : I.tgraph.symmetrizeSnapshots.distinctVerts = I.tgraph.distinctVerts := rfl
  have hMB : {p : {v // v ∈ I.tgraph.symmetrizeSnapshots.vertices} ×
      {v // v ∈ I.tgraph.symmetrizeSnapshots.vertices} | (p.1.1, p.2.1) ∈ M} ⊆
      {u | u.1 ∈ I.tgraph.symmetrizeSnapshots.distinctVerts.filter (· ∈ B_in)} ×ˢ
        {u | u.1 ∈ I.tgraph.symmetrizeSnapshots.distinctVerts.filter (· ∈ B_in)} := by
    rintro ⟨u, v⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_ofPred_eq, List.mem_filter,
      TemporalGraphData.mem_distinctVerts, decide_eq_true_eq, B_in, mem_arcEndpointsFlat_iff]
    exact ⟨⟨u.2, (u.1, v.1), hp, Or.inl rfl⟩, ⟨v.2, (u.1, v.1), hp, Or.inr rfl⟩⟩
  have hinh : Digraph.IsInherentTransitivityModulator
      (I.tgraph.symmetrizeSnapshots.toDirTemporalGraph.reachabilityDigraph strict)
      {u | u.1 ∈ I.tgraph.symmetrizeSnapshots.distinctVerts.filter (· ∈ B_in)} := by
    rw [Digraph.isInherentTransitivityModulator_iff]
    exact ⟨{p | (p.1.1, p.2.1) ∈ M}, hMB, ((Digraph.isArcAdditionSet_iff _ _).mp hM_add).2⟩
  have hmod := isListInherentModulator_of_dir strict I.tgraph.symmetrizeSnapshots B_in hinh
  have h2hop := hasWhiteTwoHop_of_dir_addition strict I.tgraph.symmetrizeSnapshots B_in
    hMB hM_add
  rw [hsymV] at hmod h2hop
  obtain ⟨hc_iff, hc_V, hc_E⟩ := compressWithAddition_spec I.tgraph.nodup_distinctVerts hmod h2hop
  set X := compressWithAddition I.tgraph.distinctVerts
    (dirReachArcs strict I.tgraph.symmetrizeSnapshots) I.k B_in
  obtain ⟨hu_iff, hu_prop, hu_sz, _, _, _⟩ := cliqueToUndirOpenTCC_spec strict X
  have henc := encTCCInstance_cliqueToUndirOpenTCC_length_le X
  dsimp only at henc
  have hb_le : (I.tgraph.distinctVerts.filter (· ∈ B_in)).length ≤ 2 * I.tgraph.taa strict :=
    (filter_mem_length_le I.tgraph.nodup_distinctVerts).trans
      ((arcEndpointsFlat_card_le M).trans_eq (congrArg (2 * ·) hM_card))
  have hlin : X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 1 ≤
      164 * (I.tgraph.taa strict) ^ 2 + 2 := by
    set b := (I.tgraph.distinctVerts.filter (· ∈ B_in)).length
    set d := I.tgraph.taa strict
    generalize X.graph.distinctVertices.length = nv at hc_V ⊢
    generalize (normEdges X.graph).length = ne at hc_E ⊢
    have hb_sq : b * b ≤ 4 * d ^ 2 := by
      calc b * b ≤ (2 * d) * (2 * d) := Nat.mul_le_mul hb_le hb_le
        _ = 4 * d ^ 2 := by ring
    have hd_sq : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
    rw [Nat.mul_assoc] at hc_E
    omega
  have hN_le : X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 3 ≤
      164 * (I.tgraph.taa strict) ^ 2 + 5 := by omega
  have hk_eq : undirTaaKernel strict I = cliqueToUndirOpenTCC X := rfl
  rw [hk_eq]
  refine ⟨?_, hu_prop, hu_sz.trans hlin,
    henc.trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hN_le 3))⟩
  rw [hu_iff, hc_iff, mem_OpenTCC_iff_symmetrizeSnapshots, mem_DirOpenTCC_iff_hasBiClique, hsymV]

/-- **Corollary (`Main-Transitivity.tex:1313`, directed combinatorial size)**:
`dirTaaKernel strict` computes in polynomial time an equivalent proper instance of
`DirOpenTCC strict` of total combinatorial size `O(δ_aa^2)` (`≤ 100 · δ_aa^2 + 2`). -/
theorem taaKernel_dir_spec (strict : Bool) (I : TCCInstance) :
    ComputableInPolyTime (dirTaaKernel strict) encTCCInstance encTCCInstance ∧
      (dirTaaKernel strict I ∈ DirOpenTCC strict ↔ I ∈ DirOpenTCC strict) ∧
      (dirTaaKernel strict I).tgraph.toDirTemporalGraph.IsProper ∧
      totalGraphSize (dirTaaKernel strict I).tgraph ≤ 100 * (I.tgraph.dirTaa strict) ^ 2 + 2 := by
  obtain ⟨h1, h2, h3, _⟩ := dirTaaKernel_core strict I
  exact ⟨computableInPolyTime_dirTaaKernel strict, h1, h2, h3⟩

/-- **Corollary (`Main-Transitivity.tex:1313`, undirected combinatorial size)**:
`undirTaaKernel strict` computes in polynomial time an equivalent proper instance of
`OpenTCC strict` of total combinatorial size `O(δ_aa^2)` (`≤ 164 · δ_aa^2 + 2`). -/
theorem taaKernel_undir_spec (strict : Bool) (I : TCCInstance) :
    ComputableInPolyTime (undirTaaKernel strict) encTCCInstance encTCCInstance ∧
      (undirTaaKernel strict I ∈ OpenTCC strict ↔ I ∈ OpenTCC strict) ∧
      (undirTaaKernel strict I).tgraph.toTemporalGraph.IsProper ∧
      totalGraphSize (undirTaaKernel strict I).tgraph ≤ 164 * (I.tgraph.taa strict) ^ 2 + 2 := by
  obtain ⟨h1, h2, h3, _⟩ := undirTaaKernel_core strict I
  exact ⟨computableInPolyTime_undirTaaKernel strict, h1, h2, h3⟩

/-- **Corollary (`Main-Transitivity.tex:1313`, `HasPolyKernel` for directed `Open-TCC`)**:
both strict and non-strict directed `Open-TCC` admit a polynomial kernel when parameterized by
`dirTaa strict`. -/
theorem hasPolyKernel_dirOpenTCC_taa (strict : Bool) :
    HasPolyKernel encTCCInstance (fun I ↦ I.tgraph.dirTaa strict) (DirOpenTCC strict) := by
  refine ⟨dirTaaKernel strict, fun d ↦ 256 * (100 * d ^ 2 + 5) ^ 2, by fun_prop,
    ⟨computableInPolyTime_dirTaaKernel strict,
      fun I ↦ (dirTaaKernel_core strict I).1,
      fun I ↦ (dirTaaKernel_core strict I).2.2.2, fun I ↦ ?_⟩⟩
  have hsz := (dirTaaKernel_core strict I).2.2.1
  have hv_le : (dirTaaKernel strict I).tgraph.vertices.length ≤
      100 * (I.tgraph.dirTaa strict) ^ 2 + 2 :=
    (vertices_length_le_totalGraphSize _).trans hsz
  have htaa_out := dirTaa_le_sq_vertices strict (dirTaaKernel strict I).tgraph
  calc (dirTaaKernel strict I).tgraph.dirTaa strict
      ≤ (dirTaaKernel strict I).tgraph.vertices.length *
          (dirTaaKernel strict I).tgraph.vertices.length := htaa_out
    _ ≤ (100 * (I.tgraph.dirTaa strict) ^ 2 + 2) *
          (100 * (I.tgraph.dirTaa strict) ^ 2 + 2) := Nat.mul_le_mul hv_le hv_le
    _ ≤ 256 * (100 * (I.tgraph.dirTaa strict) ^ 2 + 5) ^ 2 := by
        generalize I.tgraph.dirTaa strict = d; nlinarith

/-- **Corollary (`Main-Transitivity.tex:1313`, `HasPolyKernel` for undirected `Open-TCC`)**:
both strict and non-strict undirected `Open-TCC` admit a polynomial kernel when parameterized by
`taa strict`. -/
theorem hasPolyKernel_openTCC_taa (strict : Bool) :
    HasPolyKernel encTCCInstance (fun I ↦ I.tgraph.taa strict) (OpenTCC strict) := by
  refine ⟨undirTaaKernel strict, fun d ↦ 256 * (164 * d ^ 2 + 5) ^ 3, by fun_prop,
    ⟨computableInPolyTime_undirTaaKernel strict,
      fun I ↦ (undirTaaKernel_core strict I).1,
      fun I ↦ (undirTaaKernel_core strict I).2.2.2, fun I ↦ ?_⟩⟩
  have hsz := (undirTaaKernel_core strict I).2.2.1
  have hv_le : (undirTaaKernel strict I).tgraph.vertices.length ≤
      164 * (I.tgraph.taa strict) ^ 2 + 2 :=
    (vertices_length_le_totalGraphSize _).trans hsz
  have htaa_out := taa_le_sq_vertices strict (undirTaaKernel strict I).tgraph
  calc (undirTaaKernel strict I).tgraph.taa strict
      ≤ (undirTaaKernel strict I).tgraph.vertices.length *
          (undirTaaKernel strict I).tgraph.vertices.length := htaa_out
    _ ≤ (164 * (I.tgraph.taa strict) ^ 2 + 2) *
          (164 * (I.tgraph.taa strict) ^ 2 + 2) := Nat.mul_le_mul hv_le hv_le
    _ ≤ 256 * (164 * (I.tgraph.taa strict) ^ 2 + 5) ^ 3 := by
        set d := I.tgraph.taa strict
        have h1 : (164 * d ^ 2 + 2) * (164 * d ^ 2 + 2) ≤ (164 * d ^ 2 + 5) ^ 2 := by nlinarith
        have h2 : (164 * d ^ 2 + 5) ^ 2 ≤ (164 * d ^ 2 + 5) ^ 3 :=
          Nat.pow_le_pow_right (by positivity) (by omega)
        exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ (by omega))

/-! ### Unconditional Non-Degenerate Non-Vacuity Witness for Section 4 -/

/-- Concrete 3-vertex directed temporal graph for the Section 4 non-vacuity witness. -/
def sec4Graph : TemporalGraphData where
  vertices := [0, 1, 2]
  snapshots := [[(0, 1), (1, 0), (1, 2)]]

/-- Unconditional non-degenerate witness for Section 4: `sec4Graph` on `3` vertices has positive
arc-modification and arc-addition distances (`0 < dirTae true ≤ dirTaa true`), admits the explicit
1-arc pure addition set `M = [(0, 2)]` and inherent modulator `B = [0, 2]`, belongs to
`DirOpenTCC true` at `k = 2`, and maps to a valid proper yes-instance under `dirTaaKernel true`. -/
theorem nonvacuity_sec4_arcMod :
    0 < sec4Graph.dirTae true ∧
      0 < sec4Graph.dirTaa true ∧
      Digraph.IsArcAdditionSet (sec4Graph.toDirTemporalGraph.reachabilityDigraph true)
        {p | (p.1.1, p.2.1) ∈ ([(0, 2)] : List (ℕ × ℕ))} ∧
      (⟨sec4Graph, 2⟩ : TCCInstance) ∈ DirOpenTCC true ∧
      dirTaaKernel true ⟨sec4Graph, 2⟩ ∈ DirOpenTCC true ∧
      (dirTaaKernel true ⟨sec4Graph, 2⟩).tgraph.toDirTemporalGraph.IsProper := by
  let u0 : {v // v ∈ sec4Graph.vertices} := ⟨0, by simp [sec4Graph]⟩
  let u1 : {v // v ∈ sec4Graph.vertices} := ⟨1, by simp [sec4Graph]⟩
  let u2 : {v // v ∈ sec4Graph.vertices} := ⟨2, by simp [sec4Graph]⟩
  let t0 : Fin sec4Graph.toDirTemporalGraph.lifetime := ⟨0, by simp [sec4Graph]⟩
  have hu0v : u0.1 = 0 := rfl
  have hu1v : u1.1 = 1 := rfl
  have hu2v : u2.1 = 2 := rfl
  have hr01 : (sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj u0 u1 := by
    rw [DirectedTemporalGraph.reachabilityDigraph_adj, DirectedTemporalGraph.reaches_iff]
    exact ⟨DirectedTemporalGraph.TemporalPath.single true t0
      (by change (0 : ℕ) ≠ 1 ∧ (0, 1) ∈ ([(0, 1), (1, 0), (1, 2)] : List (ℕ × ℕ)); decide)⟩
  have hr10 : (sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj u1 u0 := by
    rw [DirectedTemporalGraph.reachabilityDigraph_adj, DirectedTemporalGraph.reaches_iff]
    exact ⟨DirectedTemporalGraph.TemporalPath.single true t0
      (by change (1 : ℕ) ≠ 0 ∧ (1, 0) ∈ ([(0, 1), (1, 0), (1, 2)] : List (ℕ × ℕ)); decide)⟩
  have hr12 : (sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj u1 u2 := by
    rw [DirectedTemporalGraph.reachabilityDigraph_adj, DirectedTemporalGraph.reaches_iff]
    exact ⟨DirectedTemporalGraph.TemporalPath.single true t0
      (by change (1 : ℕ) ≠ 2 ∧ (1, 2) ∈ ([(0, 1), (1, 0), (1, 2)] : List (ℕ × ℕ)); decide)⟩
  have hnot02 : ¬(sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj u0 u2 := by
    rw [DirectedTemporalGraph.reachabilityDigraph_adj, DirectedTemporalGraph.reaches_iff]
    rintro ⟨p⟩
    obtain ⟨hpos, hv_s, hv_e⟩ := path_pos_and_endpoints
      (fun h ↦ by have := congrArg Subtype.val h; dsimp [u0, u2] at this; omega) p
    have hlen1 : p.times.length = 1 := by
      by_contra hgt
      have hlt := p.timeRel_of_lt (i := 0) (j := 1) (by omega) (by omega)
      simp only [timeRel_true, Fin.lt_def] at hlt
      have hhi : (p.times[1]'(by omega)).1 < 1 := by
        simpa [sec4Graph] using (p.times[1]'(by omega)).2
      omega
    have hv_end : p.verts[1]'(by have := p.length_verts; omega) = u2 := by simpa [hlen1] using hv_e
    have hadj := p.adj_step 0 hpos
    have ht_eq : p.times[0]'hpos = t0 := Fin.ext (by
      have hhi : (p.times[0]'hpos).1 < 1 := by simpa [sec4Graph] using (p.times[0]'hpos).2
      dsimp [t0]; omega)
    rw [hv_s, hv_end, ht_eq] at hadj
    change (0 : ℕ) ≠ 2 ∧ (0, 2) ∈ ([(0, 1), (1, 0), (1, 2)] : List (ℕ × ℕ)) at hadj
    exact absurd hadj (by decide)
  have hnot_tr : ¬Digraph.IsTransitive (sec4Graph.toDirTemporalGraph.reachabilityDigraph true) :=
    fun htr ↦ hnot02 ((Digraph.isTransitive_iff _).mp htr hr01 hr12)
  have htae_pos : 0 < sec4Graph.dirTae true :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot_tr ((Digraph.transitivityArcModDist_eq_zero_iff _).mp h0)
  have htaa_pos : 0 < sec4Graph.dirTaa true :=
    lt_of_lt_of_le htae_pos (Digraph.transitivityArcModDist_le_arcAddDist _)
  have hno_out2 : ∀ (y : {v // v ∈ sec4Graph.vertices}), u2 ≠ y →
      ¬(sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj u2 y := by
    intro y hne
    rw [DirectedTemporalGraph.reachabilityDigraph_adj, DirectedTemporalGraph.reaches_iff]
    rintro ⟨p⟩
    obtain ⟨hpos, hv_s, _⟩ := path_pos_and_endpoints hne p
    have hadj := p.adj_step 0 hpos
    have ht0_eq : p.times[0]'hpos = t0 := Fin.ext (by
      have hhi : (p.times[0]'hpos).1 < 1 := by simpa [sec4Graph] using (p.times[0]'hpos).2
      dsimp [t0]; omega)
    rw [hv_s, ht0_eq] at hadj
    let w1 := (p.verts[1]'(by have := p.length_verts; omega)).1
    change (2 : ℕ) ≠ w1 ∧ (2, w1) ∈ ([(0, 1), (1, 0), (1, 2)] : List (ℕ × ℕ)) at hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
    omega
  have hnot20 : ¬(sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj u2 u0 :=
    hno_out2 u0 (fun h ↦ by have := congrArg Subtype.val h; dsimp [u2, u0] at this; omega)
  have hnot21 : ¬(sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj u2 u1 :=
    hno_out2 u1 (fun h ↦ by have := congrArg Subtype.val h; dsimp [u2, u1] at this; omega)
  have hu_cases : ∀ u : {v // v ∈ sec4Graph.vertices}, u = u0 ∨ u = u1 ∨ u = u2 := by
    rintro ⟨x, hx⟩
    rcases (by simpa [sec4Graph] using hx : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hrefl : ∀ x : {v // v ∈ sec4Graph.vertices},
      (sec4Graph.toDirTemporalGraph.reachabilityDigraph true).Adj x x := fun x ↦ by
    rw [DirectedTemporalGraph.reachabilityDigraph_adj]
    exact DirectedTemporalGraph.reaches_refl _ true x
  have hadd : Digraph.IsArcAdditionSet (sec4Graph.toDirTemporalGraph.reachabilityDigraph true)
      {p | (p.1.1, p.2.1) ∈ ([(0, 2)] : List (ℕ × ℕ))} := by
    rw [Digraph.isArcAdditionSet_iff]
    refine ⟨fun a b hm ↦ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, List.mem_singleton, Prod.mk.injEq] at hm
      have ha : a = u0 := Subtype.ext hm.1
      have hb : b = u2 := Subtype.ext hm.2
      rw [ha, hb]; exact hnot02
    · rw [Digraph.isArcModificationSet_iff, Digraph.isTransitive_iff]
      intro a b c hab hbc
      by_cases hab_eq : a = b
      · subst hab_eq; exact hbc
      by_cases hbc_eq : b = c
      · subst hbc_eq; exact hab
      rcases hu_cases a with rfl | rfl | rfl <;>
        rcases hu_cases b with rfl | rfl | rfl <;>
        rcases hu_cases c with rfl | rfl | rfl
      all_goals try (exact absurd rfl hab_eq)
      all_goals try (exact absurd rfl hbc_eq)
      all_goals
        simp only [Digraph.modifyArcs_adj, Set.mem_ofPred_eq, List.mem_singleton,
          Prod.mk.injEq, hu0v, hu1v, hu2v] at hab hbc ⊢
      all_goals try (exact Or.inl ⟨hrefl _, by omega⟩)
      all_goals try (exact Or.inl ⟨hr01, by omega⟩)
      all_goals try (exact Or.inl ⟨hr10, by omega⟩)
      all_goals try (exact Or.inl ⟨hr12, by omega⟩)
      all_goals try (exact Or.inr ⟨hnot02, by decide⟩)
      all_goals
        first
        | exact False.elim (hab.elim (fun h ↦ hnot20 h.1) (fun h ↦ by omega))
        | exact False.elim (hab.elim (fun h ↦ hnot21 h.1) (fun h ↦ by omega))
  have hmemI : (⟨sec4Graph, 2⟩ : TCCInstance) ∈ DirOpenTCC true := by
    have hcard2 : ({u0, u1} : Finset {v // v ∈ sec4Graph.vertices}).card = 2 :=
      Finset.card_pair (fun h ↦ by have := congrArg Subtype.val h; dsimp [u0, u1] at this; omega)
    refine ⟨{u0, u1}, hcard2.symm.le, ?_⟩
    rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique,
      Digraph.isBidirectionalClique_iff]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst hx <;> subst hy
    · exact absurd rfl hxy
    · exact ⟨hr01, hr10⟩
    · exact ⟨hr10, hr01⟩
    · exact absurd rfl hxy
  obtain ⟨_, hiff_k, hprop_k, _⟩ := taaKernel_dir_spec true ⟨sec4Graph, 2⟩
  exact ⟨htae_pos, htaa_pos, hadd, hmemI, hiff_k.mpr hmemI, hprop_k⟩

end Papers.arxiv_2406_19514
