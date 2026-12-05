module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVDFPTState
public import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith

/-!
# `O*(2^k)` Multi-Tape TM Complexity Certificate for `UCVD` (`arXiv:2404.10023`, §2.2)

This module proves Theorem `\ref{FPTevd}` unconditionally on multi-tape Turing machines:
1. Polynomial-time Turing computability of Phase 1 (`disjointCVDOpt` via the Word-RAM Hungarian
   algorithm `Cslib.Algorithms.WordRAM.Hungarian.computesListInTime_assignment` lifted through
   `Program.ComputesListInTime.turingComputableInPolyTime_of_width`).
2. Polynomial-time Turing computability of Phase 2 (`disjointUCVDCheck` via
   `Cslib.Complexity.BipartitePerfectMatching.computableInPolyTime_decider`).
3. Polynomial-time computability of the unified step function `ucvdFPTStep` over `encUCVDState`
   (encoding `k` and `i` in `encUnary` and `mask` in `encNat`).
4. Polynomial state-size invariant along the `(n + 1) * 2^(k + 1)`-step trajectory, concluding
   `ucvd_decidableInExpTime_one : DecidableInExpTime UCVD encGraphParam Prod.snd 1` and
   `ucvd_mem_FPT : UCVD ∈ FPT encGraphParam Prod.snd`.
-/

public section

namespace Papers.arxiv_2404_10023

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity Cslib.Algorithms.WordRAM.Hungarian

/-! ### Section 1: Polynomial-Time Cluster & Type Primitives -/

private theorem graphVertices :
    ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop

private theorem listLenNat :
    ComputableInPolyTime (List.length : List ℕ → ℕ) (encList encNat) encUnary :=
  ComputableInPolyTime.length (enc := encNat)

private theorem computableInPolyTime_clOf :
    ComputableInPolyTime (fun p : Graph × ℕ => clOf p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  refine cons' (snd encGraph encNat) ?_
  refine filterWithInput (graphVertices.comp (fst encGraph encNat)) ?_
  exact Graph.computableInPolyTime_adjBool_comp
    ((fst encGraph encNat).comp (fst _ _))
    ((snd encGraph encNat).comp (fst _ _))
    (snd _ _)

private theorem computableInPolyTime_isRep :
    ComputableInPolyTime (fun p : Graph × ℕ => isRep p.1 p.2)
      (encPair encGraph encNat) encBool := by
  refine bool_and'
    (ComputableInPolyTime.contains (graphVertices.comp (fst encGraph encNat))
      (snd encGraph encNat)) ?_
  exact allWithInput computableInPolyTime_clOf
    (binary_le' ((snd encGraph encNat).comp (fst _ _)) (snd _ _))

private theorem computableInPolyTime_repsOf :
    ComputableInPolyTime repsOf encGraph (encList encNat) := by
  exact filterWithInput graphVertices computableInPolyTime_isRep

private theorem computableInPolyTime_isTypeNone :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => isTypeNone p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
  refine allWithInput ((snd encGraph (encList encNat)).comp (fst _ _)) ?_
  exact bool_not.comp (Graph.computableInPolyTime_adjBool_comp
    (((fst encGraph (encList encNat)).comp (fst _ _)).comp (fst _ _))
    ((snd (encPair encGraph (encList encNat)) encNat).comp (fst _ _))
    (snd _ _))

private abbrev encTypeCliqueIn :=
  encPair (encPair (encPair encGraph encGraph) (encList encNat)) (encPair encNat encNat)

private theorem computableInPolyTime_isTypeClique :
    ComputableInPolyTime
      (fun p : ((Graph × Graph) × List ℕ) × (ℕ × ℕ) =>
        isTypeClique p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      encTypeCliqueIn encBool := by
  refine allWithInput ((snd (encPair encGraph encGraph) (encList encNat)).comp (fst _ _)) ?_
  have hG : ComputableInPolyTime (fun q : (((Graph × Graph) × List ℕ) × (ℕ × ℕ)) × ℕ =>
      q.1.1.1.1) (encPair encTypeCliqueIn encNat) encGraph :=
    (fst encGraph encGraph).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hGA : ComputableInPolyTime (fun q : (((Graph × Graph) × List ℕ) × (ℕ × ℕ)) × ℕ =>
      q.1.1.1.2) (encPair encTypeCliqueIn encNat) encGraph :=
    (snd encGraph encGraph).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hrA : ComputableInPolyTime (fun q : (((Graph × Graph) × List ℕ) × (ℕ × ℕ)) × ℕ =>
      q.1.2.1) (encPair encTypeCliqueIn encNat) encNat :=
    (fst encNat encNat).comp ((snd _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun q : (((Graph × Graph) × List ℕ) × (ℕ × ℕ)) × ℕ =>
      q.1.2.2) (encPair encTypeCliqueIn encNat) encNat :=
    (snd encNat encNat).comp ((snd _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun q : (((Graph × Graph) × List ℕ) × (ℕ × ℕ)) × ℕ => q.2)
      (encPair encTypeCliqueIn encNat) encNat := snd _ _
  refine beq (Graph.computableInPolyTime_adjBool_comp hG hv ha) ?_
  exact ComputableInPolyTime.contains (computableInPolyTime_clOf.comp (hGA.prod hrA)) ha

private theorem computableInPolyTime_cntNone :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × Graph) × ℕ => cntNone p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encGraph) encNat) encUnary := by
  refine listLenNat.comp ?_
  have hcl : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × Graph) × ℕ => clOf p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encGraph) encNat) (encList encNat) :=
    computableInPolyTime_clOf.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  refine filterWithInput hcl ?_
  exact computableInPolyTime_isTypeNone.comp
    ((((fst _ _).comp (fst _ _)).comp (fst _ _)).prod (snd _ _))

private abbrev encCntTypeIn :=
  encPair (encPair (encPair encGraph encGraph) (encPair encGraph (encList encNat)))
    (encPair encNat encNat)

private theorem computableInPolyTime_cntType :
    ComputableInPolyTime
      (fun p : ((Graph × Graph) × (Graph × List ℕ)) × (ℕ × ℕ) =>
        cntType p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      encCntTypeIn encUnary := by
  refine listLenNat.comp ?_
  have hG : ComputableInPolyTime (fun p : ((Graph × Graph) × (Graph × List ℕ)) × (ℕ × ℕ) =>
      p.1.1.1) encCntTypeIn encGraph := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hGA : ComputableInPolyTime (fun p : ((Graph × Graph) × (Graph × List ℕ)) × (ℕ × ℕ) =>
      p.1.1.2) encCntTypeIn encGraph := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hGB : ComputableInPolyTime (fun p : ((Graph × Graph) × (Graph × List ℕ)) × (ℕ × ℕ) =>
      p.1.2.1) encCntTypeIn encGraph := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hA : ComputableInPolyTime (fun p : ((Graph × Graph) × (Graph × List ℕ)) × (ℕ × ℕ) =>
      p.1.2.2) encCntTypeIn (encList encNat) := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hrA : ComputableInPolyTime (fun p : ((Graph × Graph) × (Graph × List ℕ)) × (ℕ × ℕ) =>
      p.2.1) encCntTypeIn encNat := (fst _ _).comp (snd _ _)
  have hrB : ComputableInPolyTime (fun p : ((Graph × Graph) × (Graph × List ℕ)) × (ℕ × ℕ) =>
      p.2.2) encCntTypeIn encNat := (snd _ _).comp (snd _ _)
  refine filterWithInput (computableInPolyTime_clOf.comp (hGB.prod hrB)) ?_
  exact computableInPolyTime_isTypeClique.comp
    ((((hG.comp (fst _ _)).prod (hGA.comp (fst _ _))).prod (hA.comp (fst _ _))).prod
      ((hrA.comp (fst _ _)).prod (snd _ _)))

/-! ### Section 2: Unconditional Polytime `disjointCVDOpt` via Word-RAM Hungarian -/

/-- Unconditional clique-size bound: whenever `v ∈ H.vertices`, `(clOf H v).length ≤ |V(H)|`,
without requiring `H.vertices.Nodup`. -/
private theorem clOf_length_le_vertices_of_mem {H : Graph} {v : ℕ} (hv : v ∈ H.vertices) :
    (clOf H v).length ≤ H.vertices.length := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hv
  have hfalse : H.adjBool v v = false := by
    rw [Graph.adjBool_eq_false_iff]
    exact H.toSimpleGraph.loopless.irrefl v
  have hflt : (H.vertices.filter fun u => H.adjBool v u).length < H.vertices.length := by
    rw [hl, List.filter_append, List.filter_cons, hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
    have h1 := List.length_filter_le (fun u => H.adjBool v u) l₁
    have h2 := List.length_filter_le (fun u => H.adjBool v u) l₂
    omega
  simp only [clOf_def, List.length_cons]
  omega

/-- Unconditional cost bounds `[0, 2 * |V(G)|]` for `cvdHungarianInst G A` (no `Nodup` needed). -/
private theorem cvdHungarianInst_cost_uncond (G : Graph) (A : List ℕ)
    (e : Fin (cvdHungarianInst G A).n × Fin (cvdHungarianInst G A).n) :
    0 ≤ (cvdHungarianInst G A).cost e ∧
      (cvdHungarianInst G A).cost e ≤ 2 * (G.vertices.length : ℤ) := by
  dsimp only [cvdHungarianInst_def]
  split_ifs with h₁ h₂
  · let GB := inducedSubgraphList G (G.vertices.filter fun v => !A.contains v)
    have hrB_in : (repsOf GB)[e.2.val]'h₂ ∈ GB.vertices :=
      ((mem_repsOf_iff _).mp (List.getElem_mem h₂)).1
    have hcl_le : (clOf GB ((repsOf GB)[e.2.val]'h₂)).length ≤ G.vertices.length :=
      (clOf_length_le_vertices_of_mem hrB_in).trans (List.length_filter_le _ _)
    have hN : cntNone G A GB ((repsOf GB)[e.2.val]'h₂) ≤ G.vertices.length :=
      (List.length_filter_le _ _).trans hcl_le
    have hT : cntType G (inducedSubgraphList G A) GB A
        ((repsOf (inducedSubgraphList G A))[e.1.val]'h₁) ((repsOf GB)[e.2.val]'h₂)
        ≤ G.vertices.length := (List.length_filter_le _ _).trans hcl_le
    change 0 ≤ (G.vertices.length : ℤ) + (cntNone G A GB ((repsOf GB)[e.2.val]'h₂) : ℤ) -
        (cntType G (inducedSubgraphList G A) GB A
          ((repsOf (inducedSubgraphList G A))[e.1.val]'h₁) ((repsOf GB)[e.2.val]'h₂) : ℤ) ∧
      (G.vertices.length : ℤ) + (cntNone G A GB ((repsOf GB)[e.2.val]'h₂) : ℤ) -
        (cntType G (inducedSubgraphList G A) GB A
          ((repsOf (inducedSubgraphList G A))[e.1.val]'h₁) ((repsOf GB)[e.2.val]'h₂) : ℤ) ≤
      2 * (G.vertices.length : ℤ)
    omega
  · omega
  · omega

private theorem cvdHungarianInst_n_uncond (G : Graph) (A : List ℕ) :
    (cvdHungarianInst G A).n ≤ A.length + G.vertices.length := by
  dsimp only [cvdHungarianInst_def]
  have hp : (repsOf (inducedSubgraphList G A)).length ≤ A.length := List.length_filter_le _ _
  have hq : (repsOf (inducedSubgraphList G (G.vertices.filter fun v => !A.contains v))).length ≤
      G.vertices.length := (List.length_filter_le _ _).trans (List.length_filter_le _ _)
  omega

private theorem two_pow_add_ten_gt (s : ℕ) : 10 * s * s + 16 * s + 4 < 2 ^ (s + 10) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [show s + 1 + 10 = (s + 10) + 1 by omega, pow_succ]
    rcases s with _ | _ | s
    · norm_num
    · norm_num
    · nlinarith

/-- Unconditional word width for running the Word-RAM Hungarian program on `cvdHungarianInst`. -/
private def cvdHungWidth (x : Graph × List ℕ) : ℕ :=
  x.2.length + x.1.vertices.length + 10

private theorem cvdHungWidth_allows (x : Graph × List ℕ) :
    Cslib.WordRAM.Fits (cvdHungWidth x) (cvdHungarianInst x.1 x.2).wordBound := by
  set inst := cvdHungarianInst x.1 x.2
  set s := x.2.length + x.1.vertices.length
  have hn : inst.n ≤ s := cvdHungarianInst_n_uncond x.1 x.2
  have hmax : inst.maxMag ≤ 2 * s := by
    unfold Instance.maxMag
    refine Finset.sup_le fun e _ => ?_
    obtain ⟨hlo, hhi⟩ := cvdHungarianInst_cost_uncond x.1 x.2 e
    change 0 ≤ inst.cost e at hlo
    change inst.cost e ≤ 2 * (x.1.vertices.length : ℤ) at hhi
    omega
  have hwb : inst.wordBound ≤ 10 * s * s + 16 * s + 4 := by
    unfold Instance.wordBound
    nlinarith
  exact lt_of_le_of_lt hwb (two_pow_add_ten_gt s)

private theorem cvdHungWidth_inputFits (x : Graph × List ℕ) :
    Cslib.WordRAM.InputFits (cvdHungWidth x) (cvdHungarianInst x.1 x.2).encode := by
  set inst := cvdHungarianInst x.1 x.2
  set s := x.2.length + x.1.vertices.length
  have hn : inst.n ≤ s := cvdHungarianInst_n_uncond x.1 x.2
  have hpow := two_pow_add_ten_gt s
  refine ⟨?_, ?_⟩
  · have hlen : inst.encode.length = 1 + inst.n * inst.n := by
      unfold Instance.encode
      rw [List.length_cons, List.length_flatMap]
      have hm : ((List.finRange inst.n).map fun u =>
          ((List.finRange inst.n).map fun v =>
            Cslib.WordRAM.Signed.encode (inst.cost (u, v))).length) =
          List.replicate inst.n inst.n :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      rw [hm, List.sum_replicate, smul_eq_mul]
      omega
    change inst.encode.length < 2 ^ (s + 10)
    rw [hlen]
    nlinarith
  · intro v hv
    unfold Instance.encode at hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · change inst.n < 2 ^ (s + 10); nlinarith
    · obtain ⟨u, _, hv''⟩ := List.mem_flatMap.mp hv'
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv''
      obtain ⟨hlo, hhi⟩ := cvdHungarianInst_cost_uncond x.1 x.2 (u, w)
      change 0 ≤ inst.cost (u, w) at hlo
      change inst.cost (u, w) ≤ 2 * (x.1.vertices.length : ℤ) at hhi
      have hse : Cslib.WordRAM.Signed.encode (inst.cost (u, w)) ≤ 4 * x.1.vertices.length := by
        unfold Cslib.WordRAM.Signed.encode
        have hnot : ¬ (inst.cost (u, w) < 0) := not_lt.mpr hlo
        simp only [hnot, ↓reduceIte, Nat.add_zero]
        omega
      have hsV : x.1.vertices.length ≤ s := Nat.le_add_left _ _
      change Cslib.WordRAM.Signed.encode (inst.cost (u, w)) < 2 ^ (s + 10)
      nlinarith

/-- Pure `Nat` encoding equal to `(cvdHungarianInst G A).encode` (avoiding `ℤ` on the TM). -/
private def cvdHungEncodeNat (G : Graph) (A : List ℕ) : List ℕ :=
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  let p := repsA.length
  let q := repsB.length
  let n := p + q
  let M := G.vertices.length
  n :: (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      if i < p then
        if j < q then
          2 * (M + cntNone G A GB (repsB.getD j 0) -
            cntType G GA GB A (repsA.getD i 0) (repsB.getD j 0))
        else 2 * M
      else 2 * M

private theorem cvdHungEncodeNat_eq (G : Graph) (A : List ℕ) :
    cvdHungEncodeNat G A = (cvdHungarianInst G A).encode := by
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  let p := repsA.length
  let q := repsB.length
  let M := G.vertices.length
  set inst := cvdHungarianInst G A
  have hn_eq : inst.n = p + q := rfl
  unfold cvdHungEncodeNat Instance.encode
  change (p + q) :: _ = inst.n :: _
  rw [← hn_eq]
  congr 1
  have hrow : ∀ i : Fin inst.n,
      ((List.range inst.n).map fun j =>
        if i.val < p then
          if j < q then
            2 * (M + cntNone G A GB (repsB.getD j 0) -
              cntType G GA GB A (repsA.getD i.val 0) (repsB.getD j 0))
          else 2 * M
        else 2 * M) =
      (List.finRange inst.n).map fun j =>
        Cslib.WordRAM.Signed.encode (inst.cost (i, j)) := by
    intro i
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    let jF : Fin inst.n := ⟨j, hj⟩
    obtain ⟨hlo, _⟩ := cvdHungarianInst_cost_uncond G A (i, jF)
    change 0 ≤ inst.cost (i, jF) at hlo
    have hnot : ¬ (inst.cost (i, jF) < 0) := not_lt.mpr hlo
    have hse : Cslib.WordRAM.Signed.encode (inst.cost (i, jF)) =
        2 * (inst.cost (i, jF)).natAbs := by
      unfold Cslib.WordRAM.Signed.encode
      simp [hnot]
    change (if i.val < p then
        if j < q then
          2 * (M + cntNone G A GB (repsB.getD j 0) -
            cntType G GA GB A (repsA.getD i.val 0) (repsB.getD j 0))
        else 2 * M
      else 2 * M) = Cslib.WordRAM.Signed.encode (inst.cost (i, jF))
    rw [hse]
    dsimp only [inst, cvdHungarianInst_def, jF, p, q, M, repsA, repsB, GA, GB, B] at hlo ⊢
    by_cases hi : i.val < (repsOf (inducedSubgraphList G A)).length
    · by_cases hjq :
          j < (repsOf (inducedSubgraphList G (G.vertices.filter fun v => !A.contains v))).length
      · simp only [hi, hjq, ↓reduceDIte, ↓reduceIte] at hlo ⊢
        rw [getD_eq_getElem_of_lt _ _ hi, getD_eq_getElem_of_lt _ _ hjq]
        omega
      · simp only [hi, hjq, ↓reduceDIte, ↓reduceIte]; omega
    · simp only [hi, ↓reduceDIte, ↓reduceIte]; omega
  have hfin_map : (List.finRange inst.n).map (fun i : Fin inst.n => i.val) = List.range inst.n := by
    refine List.ext_getElem (by simp) fun k hk _ => by simp
  rw [← hfin_map, List.flatMap_map]
  refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
  rw [hfin_map]
  exact hrow i

private def cvdHungRow (x : ((Graph × List ℕ) × (Graph × Graph)) × (List ℕ × List ℕ))
    (i : ℕ) : List ℕ :=
  let G := x.1.1.1
  let A := x.1.1.2
  let GA := x.1.2.1
  let GB := x.1.2.2
  let repsA := x.2.1
  let repsB := x.2.2
  let p := repsA.length
  let q := repsB.length
  let n := p + q
  let M := G.vertices.length
  (List.range n).map fun j =>
    if i < p then
      if j < q then
        2 * (M + cntNone G A GB (repsB.getD j 0) -
          cntType G GA GB A (repsA.getD i 0) (repsB.getD j 0))
      else 2 * M
    else 2 * M

private abbrev encHungCtx :=
  encPair (encPair (encPair encGraph (encList encNat)) (encPair encGraph encGraph))
    (encPair (encList encNat) (encList encNat))

private theorem computableInPolyTime_cvdHungRow :
    ComputableInPolyTime (fun p : (((Graph × List ℕ) × (Graph × Graph)) ×
        (List ℕ × List ℕ)) × ℕ => cvdHungRow p.1 p.2)
      (encPair encHungCtx encUnary) (encList encNat) := by
  unfold cvdHungRow
  have hctx : ComputableInPolyTime (fun p : (((Graph × List ℕ) × (Graph × Graph)) ×
      (List ℕ × List ℕ)) × ℕ => p.1) (encPair encHungCtx encUnary) encHungCtx := fst _ _
  have hG : ComputableInPolyTime (fun p => p.1.1.1.1) (encPair encHungCtx encUnary) encGraph :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hctx))
  have hA : ComputableInPolyTime (fun p => p.1.1.1.2)
      (encPair encHungCtx encUnary) (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hctx))
  have hGA : ComputableInPolyTime (fun p => p.1.1.2.1) (encPair encHungCtx encUnary) encGraph :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hGB : ComputableInPolyTime (fun p => p.1.1.2.2) (encPair encHungCtx encUnary) encGraph :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hrepsA : ComputableInPolyTime (fun p => p.1.2.1)
      (encPair encHungCtx encUnary) (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp hctx)
  have hrepsB : ComputableInPolyTime (fun p => p.1.2.2)
      (encPair encHungCtx encUnary) (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp hctx)
  have hp : ComputableInPolyTime (fun p => p.1.2.1.length)
      (encPair encHungCtx encUnary) encUnary := listLenNat.comp hrepsA
  have hq : ComputableInPolyTime (fun p => p.1.2.2.length)
      (encPair encHungCtx encUnary) encUnary := listLenNat.comp hrepsB
  have hn : ComputableInPolyTime (fun p => p.1.2.1.length + p.1.2.2.length)
      (encPair encHungCtx encUnary) encUnary := unary_add' hp hq
  refine mapWithInput (range.comp hn) ?_
  have hfst : ComputableInPolyTime
      (fun q : ((((Graph × List ℕ) × (Graph × Graph)) × (List ℕ × List ℕ)) × ℕ) × ℕ => q.1)
      (encPair (encPair encHungCtx encUnary) encUnary) (encPair encHungCtx encUnary) := fst _ _
  have hG' := hG.comp hfst
  have hA' := hA.comp hfst
  have hGA' := hGA.comp hfst
  have hGB' := hGB.comp hfst
  have hrepsA' := hrepsA.comp hfst
  have hrepsB' := hrepsB.comp hfst
  have hi' : ComputableInPolyTime (fun q => q.1.2)
      (encPair (encPair encHungCtx encUnary) encUnary) encUnary := (snd _ _).comp hfst
  have hj' : ComputableInPolyTime (fun q => q.2)
      (encPair (encPair encHungCtx encUnary) encUnary) encUnary := snd _ _
  have hM' : ComputableInPolyTime (fun q => q.1.1.1.1.1.vertices.length)
      (encPair (encPair encHungCtx encUnary) encUnary) encUnary :=
    listLenNat.comp (graphVertices.comp hG')
  have h2M' : ComputableInPolyTime (fun q => 2 * q.1.1.1.1.1.vertices.length)
      (encPair (encPair encHungCtx encUnary) encUnary) encNat :=
    binary_mul.comp ((const 2).prod (unary_to_binary.comp hM'))
  refine ite_decide (unary_lt' hi' (hp.comp hfst)) ?_ h2M'
  refine ite_decide (unary_lt' hj' (hq.comp hfst)) ?_ h2M'
  have hrA' := listGetDWithInput hrepsA' hi' 0
  have hrB' := listGetDWithInput hrepsB' hj' 0
  have hcntN := computableInPolyTime_cntNone.comp (((hG'.prod hA').prod hGB').prod hrB')
  have hcntT := computableInPolyTime_cntType.comp
    (((hG'.prod hGA').prod (hGB'.prod hA')).prod (hrA'.prod hrB'))
  exact binary_mul.comp ((const 2).prod (unary_to_binary.comp
    (unary_sub' (unary_add' hM' hcntN) hcntT)))

private theorem computableInPolyTime_cvdHungEncode :
    ComputableInPolyTime (fun x : Graph × List ℕ => (cvdHungarianInst x.1 x.2).encode)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  have hctx : ComputableInPolyTime
      (fun x : Graph × List ℕ =>
        let B := x.1.vertices.filter fun v => !x.2.contains v
        let GA := inducedSubgraphList x.1 x.2
        let GB := inducedSubgraphList x.1 B
        ((x, (GA, GB)), (repsOf GA, repsOf GB)))
      (encPair encGraph (encList encNat)) encHungCtx := by
    have hB : ComputableInPolyTime
        (fun x : Graph × List ℕ => x.1.vertices.filter fun v => !x.2.contains v)
        (encPair encGraph (encList encNat)) (encList encNat) :=
      filterWithInput (graphVertices.comp (fst _ _))
        (bool_not.comp (ComputableInPolyTime.contains ((snd _ _).comp (fst _ _)) (snd _ _)))
    have hGA := computableInPolyTime_inducedSubgraphList.comp ((fst _ _).prod (snd _ _))
    have hGB := computableInPolyTime_inducedSubgraphList.comp ((fst _ _).prod hB)
    exact (id'.prod (hGA.prod hGB)).prod
      ((computableInPolyTime_repsOf.comp hGA).prod (computableInPolyTime_repsOf.comp hGB))
  have hn : ComputableInPolyTime
      (fun x : Graph × List ℕ =>
        let B := x.1.vertices.filter fun v => !x.2.contains v
        let GA := inducedSubgraphList x.1 x.2
        let GB := inducedSubgraphList x.1 B
        (repsOf GA).length + (repsOf GB).length)
      (encPair encGraph (encList encNat)) encUnary :=
    unary_add'
      (listLenNat.comp ((fst _ _).comp ((snd _ _).comp hctx)))
      (listLenNat.comp ((snd _ _).comp ((snd _ _).comp hctx)))
  have hnat : ComputableInPolyTime (fun x : Graph × List ℕ => cvdHungEncodeNat x.1 x.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
    refine cons' (unary_to_binary.comp hn) ?_
    exact flatMapWithInput (range.comp hn)
      (computableInPolyTime_cvdHungRow.comp ((hctx.comp (fst _ _)).prod (snd _ _)))
  exact hnat.of_enc_eq fun x => congrArg (encList encNat) (cvdHungEncodeNat_eq x.1 x.2).symm

private theorem graph_vertices_length_le_encGraph (G : Graph) :
    G.vertices.length ≤ (encGraph G).length := by
  have h1 := length_le_length_encList encNat G.vertices
  have h2 : (encList encNat G.vertices).length ≤ (encGraph G).length := by
    rw [encGraph_apply, length_encPair]
    dsimp only
    omega
  omega

private theorem cvdHungSum_le_enc (x : Graph × List ℕ) :
    x.2.length + x.1.vertices.length ≤ (encPair encGraph (encList encNat) x).length := by
  have h1 := graph_vertices_length_le_encGraph x.1
  have h2 := length_le_length_encList encNat x.2
  have h3 := length_encPair (enc₁ := encGraph) (enc₂ := encList encNat) x
  omega

private theorem computableInPolyTime_cvdHungarianAssign :
    ComputableInPolyTime (fun x : Graph × List ℕ => (cvdHungarianInst x.1 x.2).assignment)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  have hcomp : assignmentProgram.ComputesListInTime
      (fun _ (x : Graph × List ℕ) => (cvdHungarianInst x.1 x.2).encode)
      (fun x _ => hungarianTime (cvdHungarianInst x.1 x.2).n)
      (fun x w => Cslib.WordRAM.Fits w (cvdHungarianInst x.1 x.2).wordBound)
      (fun x => (cvdHungarianInst x.1 x.2).assignment) :=
    fun x w hw hfit => computesListInTime_assignment (cvdHungarianInst x.1 x.2) w hw hfit
  have hwidth : ComputableInPolyTime cvdHungWidth (encPair encGraph (encList encNat)) encUnary :=
    unary_add'
      (unary_add' (listLenNat.comp (snd _ _)) (listLenNat.comp (graphVertices.comp (fst _ _))))
      (const 10)
  have htime : PolyBounded (fun x => (encPair encGraph (encList encNat) x).length)
      (fun x => hungarianTime (cvdHungarianInst x.1 x.2).n) := by
    refine PolyBounded.of_forall_le 300 3 fun x => ?_
    have hn : (cvdHungarianInst x.1 x.2).n ≤ (encPair encGraph (encList encNat) x).length :=
      (cvdHungarianInst_n_uncond x.1 x.2).trans (cvdHungSum_le_enc x)
    unfold hungarianTime
    have hL : (cvdHungarianInst x.1 x.2).n ≤ (encPair encGraph (encList encNat) x).length + 1 :=
      by omega
    have h2 : (cvdHungarianInst x.1 x.2).n ^ 2 ≤
        ((encPair encGraph (encList encNat) x).length + 1) ^ 2 := Nat.pow_le_pow_left hL 2
    have h3 : (cvdHungarianInst x.1 x.2).n ^ 3 ≤
        ((encPair encGraph (encList encNat) x).length + 1) ^ 3 := Nat.pow_le_pow_left hL 3
    have h1 : 1 ≤ ((encPair encGraph (encList encNat) x).length + 1) ^ 3 :=
      Nat.one_le_pow 3 _ (Nat.succ_pos _)
    have h12 : ((encPair encGraph (encList encNat) x).length + 1) ^ 2 ≤
        ((encPair encGraph (encList encNat) x).length + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h11 : (encPair encGraph (encList encNat) x).length + 1 ≤
        ((encPair encGraph (encList encNat) x).length + 1) ^ 3 :=
      le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : 1 ≤ 3))
    omega
  have hlen : PolyBounded (fun x => (encPair encGraph (encList encNat) x).length)
      (fun x => (cvdHungarianInst x.1 x.2).assignment.length) := by
    refine PolyBounded.of_forall_le 1 1 fun x => ?_
    rw [Instance.length_assignment]
    have hn : (cvdHungarianInst x.1 x.2).n ≤ (encPair encGraph (encList encNat) x).length :=
      (cvdHungarianInst_n_uncond x.1 x.2).trans (cvdHungSum_le_enc x)
    simp only [Nat.one_mul, pow_one]
    omega
  exact hcomp.turingComputableInPolyTime_of_width Cslib.WordRAM.checkedOp_polyTime
    hwidth cvdHungWidth_allows cvdHungWidth_inputFits computableInPolyTime_cvdHungEncode
    htime hlen

private theorem getD_eq_ite_zero (l : List ℕ) (i fb : ℕ) :
    l.getD i fb = if i < l.length then l.getD i 0 else fb := by
  by_cases hi : i < l.length
  · simp [hi]
  · simp [hi, List.getD_eq_getElem?_getD]

private abbrev encKeptCtx :=
  encPair (encPair encHungCtx (encList encNat)) encUnary

private def cvdKeptBlock (ctx : (((Graph × List ℕ) × (Graph × Graph)) × (List ℕ × List ℕ)) ×
    List ℕ) (b : ℕ) : List ℕ :=
  let G := ctx.1.1.1.1
  let A := ctx.1.1.1.2
  let GA := ctx.1.1.2.1
  let GB := ctx.1.1.2.2
  let repsA := ctx.1.2.1
  let repsB := ctx.1.2.2
  let assign := ctx.2
  let p := repsA.length
  let q := repsB.length
  let rB := repsB.getD b 0
  match (List.range p).find? (fun a => assign.getD a (p + q) == b) with
  | some a => (clOf GB rB).filter (isTypeClique G GA A (repsA.getD a 0))
  | none => (clOf GB rB).filter (isTypeNone G A)

private theorem computableInPolyTime_cvdKeptBlock :
    ComputableInPolyTime (fun p => cvdKeptBlock p.1 p.2) encKeptCtx (encList encNat) := by
  have hctx : ComputableInPolyTime (fun p => p.1.1) encKeptCtx encHungCtx :=
    (fst _ _).comp (fst _ _)
  have hG : ComputableInPolyTime (fun p => p.1.1.1.1.1) encKeptCtx encGraph :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hctx))
  have hA : ComputableInPolyTime (fun p => p.1.1.1.1.2) encKeptCtx (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hctx))
  have hGA : ComputableInPolyTime (fun p => p.1.1.1.2.1) encKeptCtx encGraph :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hGB : ComputableInPolyTime (fun p => p.1.1.1.2.2) encKeptCtx encGraph :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hrepsA : ComputableInPolyTime (fun p => p.1.1.2.1) encKeptCtx (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp hctx)
  have hrepsB : ComputableInPolyTime (fun p => p.1.1.2.2) encKeptCtx (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp hctx)
  have hassign : ComputableInPolyTime (fun p => p.1.2) encKeptCtx (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime (fun p => p.2) encKeptCtx encUnary := snd _ _
  have hp : ComputableInPolyTime (fun p => p.1.1.2.1.length) encKeptCtx encUnary :=
    listLenNat.comp hrepsA
  have hq : ComputableInPolyTime (fun p => p.1.1.2.2.length) encKeptCtx encUnary :=
    listLenNat.comp hrepsB
  have hfind : ComputableInPolyTime
      (fun p => (List.range p.1.1.2.1.length).find?
        (fun a => p.1.2.getD a (p.1.1.2.1.length + p.1.1.2.2.length) == p.2))
      encKeptCtx (encOption encUnary) := by
    refine findWithInput (range.comp hp) ?_
    have hget : ComputableInPolyTime
        (fun q => if q.2 < q.1.1.2.length then q.1.1.2.getD q.2 0
          else q.1.1.1.2.1.length + q.1.1.1.2.2.length)
        (encPair encKeptCtx encUnary) encNat :=
      ite_decide (unary_lt' (snd _ _) (listLenNat.comp (hassign.comp (fst _ _))))
        (listGetDWithInput (hassign.comp (fst _ _)) (snd _ _) 0)
        (unary_to_binary.comp (unary_add' (hp.comp (fst _ _)) (hq.comp (fst _ _))))
    exact (beq hget (unary_to_binary.comp (hb.comp (fst _ _)))).of_enc_eq fun q => by
      simp only [Function.comp_apply]
      rw [getD_eq_ite_zero]
  have hrB : ComputableInPolyTime (fun p => p.1.1.2.2.getD p.2 0) encKeptCtx encNat :=
    listGetDWithInput hrepsB hb 0
  have hclB : ComputableInPolyTime (fun p => clOf p.1.1.1.2.2 (p.1.1.2.2.getD p.2 0))
      encKeptCtx (encList encNat) := computableInPolyTime_clOf.comp (hGB.prod hrB)
  have hnone : ComputableInPolyTime
      (fun p => (clOf p.1.1.1.2.2 (p.1.1.2.2.getD p.2 0)).filter
        (isTypeNone p.1.1.1.1.1 p.1.1.1.1.2))
      encKeptCtx (encList encNat) :=
    filterWithInput hclB
      (computableInPolyTime_isTypeNone.comp
        (((hG.comp (fst _ _)).prod (hA.comp (fst _ _))).prod (snd _ _)))
  have hsome : ComputableInPolyTime
      (fun q => (clOf q.1.1.1.1.2.2 (q.1.1.1.2.2.getD q.1.2 0)).filter
        (isTypeClique q.1.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.1.2 (q.1.1.1.2.1.getD q.2 0)))
      (encPair encKeptCtx encUnary) (encList encNat) := by
    refine filterWithInput (hclB.comp (fst _ _)) ?_
    let encQ := encPair encKeptCtx encUnary
    have hq1 : ComputableInPolyTime (fun x => x.1.1)
        (encPair encQ encNat) encKeptCtx := (fst encKeptCtx encUnary).comp (fst encQ encNat)
    have hq2 : ComputableInPolyTime (fun x => x.1.2)
        (encPair encQ encNat) encUnary := (snd encKeptCtx encUnary).comp (fst encQ encNat)
    have hrA' := listGetDWithInput (hrepsA.comp hq1) hq2 0
    exact (computableInPolyTime_isTypeClique.comp
      ((((hG.comp hq1).prod (hGA.comp hq1)).prod (hA.comp hq1)).prod
        (hrA'.prod (snd encQ encNat)))).of_enc_eq fun _ => rfl
  exact (optionElimWithInput hfind hnone hsome).of_enc_eq fun p => by
    unfold cvdKeptBlock
    dsimp only
    cases (List.range p.1.1.2.1.length).find?
      (fun a => p.1.2.getD a (p.1.1.2.1.length + p.1.1.2.2.length) == p.2) <;> rfl

private theorem computableInPolyTime_disjointCVDOpt :
    ComputableInPolyTime (fun x : Graph × List ℕ => disjointCVDOpt x.1 x.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  have hctx : ComputableInPolyTime
      (fun x : Graph × List ℕ =>
        let B := x.1.vertices.filter fun v => !x.2.contains v
        let GA := inducedSubgraphList x.1 x.2
        let GB := inducedSubgraphList x.1 B
        (((x, (GA, GB)), (repsOf GA, repsOf GB)), (cvdHungarianInst x.1 x.2).assignment))
      (encPair encGraph (encList encNat)) (encPair encHungCtx (encList encNat)) := by
    have hB : ComputableInPolyTime
        (fun x : Graph × List ℕ => x.1.vertices.filter fun v => !x.2.contains v)
        (encPair encGraph (encList encNat)) (encList encNat) :=
      filterWithInput (graphVertices.comp (fst _ _))
        (bool_not.comp (ComputableInPolyTime.contains ((snd _ _).comp (fst _ _)) (snd _ _)))
    have hGA := computableInPolyTime_inducedSubgraphList.comp ((fst _ _).prod (snd _ _))
    have hGB := computableInPolyTime_inducedSubgraphList.comp ((fst _ _).prod hB)
    exact ((id'.prod (hGA.prod hGB)).prod
      ((computableInPolyTime_repsOf.comp hGA).prod (computableInPolyTime_repsOf.comp hGB))).prod
      computableInPolyTime_cvdHungarianAssign
  have hq : ComputableInPolyTime
      (fun x : Graph × List ℕ =>
        let B := x.1.vertices.filter fun v => !x.2.contains v
        (repsOf (inducedSubgraphList x.1 B)).length)
      (encPair encGraph (encList encNat)) encUnary :=
    listLenNat.comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp hctx)))
  have hkept : ComputableInPolyTime
      (fun x : Graph × List ℕ =>
        cvdKeptFromAssign x.1 x.2 (cvdHungarianInst x.1 x.2).assignment)
      (encPair encGraph (encList encNat)) (encList encNat) := by
    refine (listAppend' (snd _ _)
      (flatMapWithInput (range.comp hq)
        (computableInPolyTime_cvdKeptBlock.comp ((hctx.comp (fst _ _)).prod (snd _ _))))).of_enc_eq
      fun x => rfl
  exact filterWithInput (graphVertices.comp (fst _ _))
    (bool_not.comp (ComputableInPolyTime.contains (hkept.comp (fst _ _)) (snd _ _)))

/-! ### Section 3: Polytime `disjointUCVDCheck` via `BipartitePerfectMatching.decider` -/

private abbrev encP2Ctx :=
  encPair
    (encPair (encPair encGraph (encList encNat)) (encPair encGraph encGraph))
    (encPair (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary))

private def p2EntryRow (ctx : ((Graph × List ℕ) × (Graph × Graph)) ×
    ((List ℕ × List ℕ) × (ℕ × ℕ))) (i : ℕ) : List Bool :=
  let G := ctx.1.1.1
  let A := ctx.1.1.2
  let GA := ctx.1.2.1
  let GB := ctx.1.2.2
  let smallA := ctx.2.1.1
  let repsB := ctx.2.1.2
  let c := ctx.2.2.1
  let pNeed := ctx.2.2.2
  (List.range repsB.length).map fun j =>
    disjointUCVDEntry G GA GB A smallA repsB c pNeed i j

private theorem computableInPolyTime_p2EntryRow :
    ComputableInPolyTime (fun p => p2EntryRow p.1 p.2) (encPair encP2Ctx encUnary) encBits := by
  unfold p2EntryRow
  have hrepsB : ComputableInPolyTime (fun p => p.1.2.1.2)
      (encPair encP2Ctx encUnary) (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  refine mapToBitsWithInput (range.comp (listLenNat.comp hrepsB)) ?_
  have hfst : ComputableInPolyTime
      (fun q : ((((Graph × List ℕ) × (Graph × Graph)) × ((List ℕ × List ℕ) × (ℕ × ℕ))) × ℕ) × ℕ =>
        q.1)
      (encPair (encPair encP2Ctx encUnary) encUnary) (encPair encP2Ctx encUnary) := fst _ _
  have hG : ComputableInPolyTime (fun q => q.1.1.1.1.1)
      (encPair (encPair encP2Ctx encUnary) encUnary) encGraph :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp hfst)))
  have hA : ComputableInPolyTime (fun q => q.1.1.1.1.2)
      (encPair (encPair encP2Ctx encUnary) encUnary) (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp hfst)))
  have hGA : ComputableInPolyTime (fun q => q.1.1.1.2.1)
      (encPair (encPair encP2Ctx encUnary) encUnary) encGraph :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp hfst)))
  have hGB : ComputableInPolyTime (fun q => q.1.1.1.2.2)
      (encPair (encPair encP2Ctx encUnary) encUnary) encGraph :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp hfst)))
  have hsmallA : ComputableInPolyTime (fun q => q.1.1.2.1.1)
      (encPair (encPair encP2Ctx encUnary) encUnary) (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp hfst)))
  have hrepsB' := hrepsB.comp hfst
  have hc : ComputableInPolyTime (fun q => q.1.1.2.2.1)
      (encPair (encPair encP2Ctx encUnary) encUnary) encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp hfst)))
  have hpNeed : ComputableInPolyTime (fun q => q.1.1.2.2.2)
      (encPair (encPair encP2Ctx encUnary) encUnary) encUnary :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp hfst)))
  have hi : ComputableInPolyTime (fun q => q.1.2)
      (encPair (encPair encP2Ctx encUnary) encUnary) encUnary := (snd _ _).comp hfst
  have hj : ComputableInPolyTime (fun q => q.2)
      (encPair (encPair encP2Ctx encUnary) encUnary) encUnary := snd _ _
  have hrB := listGetDWithInput hrepsB' hj 0
  have hrA := listGetDWithInput hsmallA hi 0
  refine ite_decide (unary_lt' hi (listLenNat.comp hsmallA)) ?_ ?_
  · have hclA := listLenNat.comp (computableInPolyTime_clOf.comp (hGA.prod hrA))
    have hcntT := computableInPolyTime_cntType.comp
      (((hG.prod hGA).prod (hGB.prod hA)).prod (hrA.prod hrB))
    exact unary_le' (unary_sub' hc hclA) hcntT
  · refine ite_decide (unary_lt' hi hpNeed) ?_ (const true)
    have hcntN := computableInPolyTime_cntNone.comp (((hG.prod hA).prod hGB).prod hrB)
    exact unary_le' hc hcntN

private abbrev encP2In :=
  encPair (encPair encGraph (encList encNat)) (encPair encNat (encPair encUnary encUnary))

private theorem computableInPolyTime_disjointUCVDCheckAt :
    ComputableInPolyTime
      (fun x : (Graph × List ℕ) × (ℕ × (ℕ × ℕ)) =>
        disjointUCVDCheckAt x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      encP2In encBool := by
  have hG : ComputableInPolyTime (fun x => x.1.1) encP2In encGraph := (fst _ _).comp (fst _ _)
  have hA : ComputableInPolyTime (fun x => x.1.2) encP2In (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hkRem : ComputableInPolyTime (fun x => x.2.1) encP2In encNat := (fst _ _).comp (snd _ _)
  have hc : ComputableInPolyTime (fun x => x.2.2.1) encP2In encUnary :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hpTot : ComputableInPolyTime (fun x => x.2.2.2) encP2In encUnary :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hB : ComputableInPolyTime (fun x => x.1.1.vertices.filter fun v => !x.1.2.contains v)
      encP2In (encList encNat) :=
    filterWithInput (graphVertices.comp hG)
      (bool_not.comp (ComputableInPolyTime.contains (hA.comp (fst _ _)) (snd _ _)))
  have hGA := computableInPolyTime_inducedSubgraphList.comp (hG.prod hA)
  have hGB := computableInPolyTime_inducedSubgraphList.comp (hG.prod hB)
  have hrepsA := computableInPolyTime_repsOf.comp hGA
  have hrepsB := computableInPolyTime_repsOf.comp hGB
  have hsmallA : ComputableInPolyTime
      (fun x => (repsOf (inducedSubgraphList x.1.1 x.1.2)).filter
        fun rA => decide ((clOf (inducedSubgraphList x.1.1 x.1.2) rA).length < x.2.2.1))
      encP2In (encList encNat) :=
    filterWithInput hrepsA
      (unary_lt' (listLenNat.comp
        (computableInPolyTime_clOf.comp ((hGA.comp (fst _ _)).prod (snd _ _))))
        (hc.comp (fst _ _)))
  have hfullA : ComputableInPolyTime
      (fun x => (repsOf (inducedSubgraphList x.1.1 x.1.2)).filter
        fun rA => decide ((clOf (inducedSubgraphList x.1.1 x.1.2) rA).length = x.2.2.1))
      encP2In (encList encNat) :=
    filterWithInput hrepsA
      (beq (listLenNat.comp
        (computableInPolyTime_clOf.comp ((hGA.comp (fst _ _)).prod (snd _ _))))
        (hc.comp (fst _ _)))
  have hpNeed : ComputableInPolyTime
      (fun x => x.2.2.2 - ((repsOf (inducedSubgraphList x.1.1 x.1.2)).filter
        fun rA => decide ((clOf (inducedSubgraphList x.1.1 x.1.2) rA).length = x.2.2.1)).length)
      encP2In encUnary :=
    unary_sub' hpTot (listLenNat.comp hfullA)
  have hctx : ComputableInPolyTime
      (fun x =>
        let B := x.1.1.vertices.filter fun v => !x.1.2.contains v
        let GA := inducedSubgraphList x.1.1 x.1.2
        let GB := inducedSubgraphList x.1.1 B
        let repsA := repsOf GA
        let repsB := repsOf GB
        let smallA := repsA.filter fun rA => decide ((clOf GA rA).length < x.2.2.1)
        let fullA := repsA.filter fun rA => decide ((clOf GA rA).length = x.2.2.1)
        ((x.1, (GA, GB)), ((smallA, repsB), (x.2.2.1, x.2.2.2 - fullA.length))))
      encP2In encP2Ctx :=
    ((fst _ _).prod (hGA.prod hGB)).prod ((hsmallA.prod hrepsB).prod (hc.prod hpNeed))
  have hmat : ComputableInPolyTime
      (fun x => disjointUCVDMatrix x.1.1 x.1.2 x.2.2.1 x.2.2.2) encP2In encBits := by
    refine (flatMapToBitsWithInput (range.comp (listLenNat.comp hrepsB))
      (computableInPolyTime_p2EntryRow.comp ((hctx.comp (fst _ _)).prod (snd _ _)))).of_enc_eq
      fun x => rfl
  have hdec := BipartitePerfectMatching.computableInPolyTime_decider.comp hmat
  have hVlen := unary_to_binary.comp (listLenNat.comp (graphVertices.comp hG))
  have hpc := binary_mul.comp ((unary_to_binary.comp hpTot).prod (unary_to_binary.comp hc))
  have hc1 := binary_le' hpc hVlen
  have hc2 := binary_le' hVlen (binary_add.comp (hpc.prod hkRem))
  have hc3 : ComputableInPolyTime
      (fun x => (repsOf (inducedSubgraphList x.1.1 x.1.2)).all fun rA =>
        decide ((clOf (inducedSubgraphList x.1.1 x.1.2) rA).length ≤ x.2.2.1))
      encP2In encBool :=
    allWithInput hrepsA
      (unary_le' (listLenNat.comp
        (computableInPolyTime_clOf.comp ((hGA.comp (fst _ _)).prod (snd _ _))))
        (hc.comp (fst _ _)))
  have hc4 := unary_le' (listLenNat.comp hrepsA) hpTot
  have hc5 := unary_le' hpNeed (listLenNat.comp hrepsB)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5) hdec

private theorem computableInPolyTime_disjointUCVDCheck :
    ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => disjointUCVDCheck x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
  have hG : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.1)
      (encPair (encPair encGraph (encList encNat)) encNat) encGraph := (fst _ _).comp (fst _ _)
  have hA : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hkRem : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encNat := snd _ _
  have hVlenU := listLenNat.comp (graphVertices.comp hG)
  have hEmpty : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => x.1.2.isEmpty)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
    (beq (listLenNat.comp hA) (const 0)).of_enc_eq fun x => by
      cases hA : x.1.2 <;> simp [hA]
  have hcond1 := bool_and' hEmpty (binary_le' (unary_to_binary.comp hVlenU) hkRem)
  have hcond2 := bool_not.comp
    (computableInPolyTime_isClusterBool.comp
      (computableInPolyTime_inducedSubgraphList.comp (hG.prod hA)))
  have hsearch : ComputableInPolyTime
      (fun x : (Graph × List ℕ) × ℕ =>
        (List.range x.1.1.vertices.length).any fun c0 =>
          (List.range x.1.1.vertices.length).any fun p0 =>
            disjointUCVDCheckAt x.1.1 x.1.2 x.2 (c0 + 1) (p0 + 1))
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
    refine anyWithInput (range.comp hVlenU) ?_
    refine anyWithInput (range.comp (hVlenU.comp (fst _ _))) ?_
    let encX := encPair (encPair encGraph (encList encNat)) encNat
    let encXC := encPair encX encUnary
    have hxc : ComputableInPolyTime (fun z : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => z.1.1)
        (encPair encXC encUnary) encX := (fst encX encUnary).comp (fst encXC encUnary)
    have h1 : ComputableInPolyTime (fun z : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1)
        (encPair encXC encUnary) (encPair encGraph (encList encNat)) :=
      (fst (encPair encGraph (encList encNat)) encNat).comp hxc
    have h2 : ComputableInPolyTime (fun z : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2)
        (encPair encXC encUnary) encNat :=
      (snd (encPair encGraph (encList encNat)) encNat).comp hxc
    have hc : ComputableInPolyTime (fun z : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => z.1.2 + 1)
        (encPair encXC encUnary) encUnary :=
      unary_add' ((snd encX encUnary).comp (fst encXC encUnary)) (const 1)
    have hp : ComputableInPolyTime (fun z : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => z.2 + 1)
        (encPair encXC encUnary) encUnary :=
      unary_add' (snd encXC encUnary) (const 1)
    exact (computableInPolyTime_disjointUCVDCheckAt.comp (h1.prod (h2.prod (hc.prod hp)))).of_enc_eq
      fun _ => rfl
  exact ite hcond1 (const true) (ite hcond2 (const false) hsearch)

/-! ### Section 4: Polytime `ucvdMaskSplit` and `ucvdFPTStep` over `encUCVDState` -/

private theorem computableInPolyTime_ucvdMaskSplit :
    ComputableInPolyTime (fun p : List ℕ × ℕ => ucvdMaskSplit p.1 p.2)
      (encPair (encList encNat) encNat) (encPair (encList encNat) (encList encNat)) := by
  have hidxs := range.comp (listLenNat.comp (fst (encList encNat) encNat))
  have hflt1 : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (List.range p.1.length).filter fun i => p.2.testBit i)
      (encPair (encList encNat) encNat) (encList encUnary) :=
    filterWithInput hidxs (binary_testBit ((snd _ _).comp (fst _ _)) (snd _ _))
  have hflt2 : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (List.range p.1.length).filter fun i => !p.2.testBit i)
      (encPair (encList encNat) encNat) (encList encUnary) :=
    filterWithInput hidxs (bool_not.comp (binary_testBit ((snd _ _).comp (fst _ _)) (snd _ _)))
  have hget : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1.getD q.2 0)
      (encPair (encPair (encList encNat) encNat) encUnary) encNat :=
    listGetDWithInput
      ((fst (encList encNat) encNat).comp (fst (encPair (encList encNat) encNat) encUnary))
      (snd (encPair (encList encNat) encNat) encUnary) 0
  have hmap1 : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        ((List.range p.1.length).filter fun i => p.2.testBit i).map fun i => p.1.getD i 0)
      (encPair (encList encNat) encNat) (encList encNat) :=
    mapWithInput hflt1 hget
  have hmap2 : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        ((List.range p.1.length).filter fun i => !p.2.testBit i).map fun i => p.1.getD i 0)
      (encPair (encList encNat) encNat) (encList encNat) :=
    mapWithInput hflt2 hget
  exact hmap1.prod hmap2

/-- Encoding of `UCVDFPTState`: `k` and `i` in `encUnary` so `2^(k+1)` and `List.range (i+1)`
are polynomial-time; `mask` in `encNat` (binary) so its encoded size stays `≤ k + 2`. -/
@[expose] def encUCVDState : UCVDFPTState ↪ List Bool :=
  encPair
    (encPair (encPair encGraph encUnary) (encPair encBool (encPair encUnary encNat)))
    (encPair (encPair (encOption (encList encNat)) (encOption (encList encNat))) encBool)

private def ucvdPhase1TryX (st : UCVDFPTState) (X : List ℕ) : Option (List ℕ) :=
  let G₀ := st.1.1.1
  let k := st.1.1.2
  let i := st.1.2.2.1
  let mask := st.1.2.2.2
  let X' := i :: X
  if mask < 2 ^ X'.length then
    let sp := ucvdMaskSplit X' mask
    let X_in := sp.1
    let X_out := sp.2
    if X_in.length ≤ k then
      let Vrem := (List.range (i + 1)).filter fun v => !X_in.contains v
      let Grem := inducedSubgraphList G₀ Vrem
      if isClusterBool (inducedSubgraphList Grem X_out) then
        let Y := disjointCVDOpt Grem X_out
        let cand := X_in ++ Y
        if cand.length ≤ k then some cand else none
      else none
    else none
  else none

private theorem computableInPolyTime_ucvdPhase1TryX :
    ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => ucvdPhase1TryX p.1 p.2)
      (encPair encUCVDState (encList encNat)) (encOption (encList encNat)) := by
  unfold ucvdPhase1TryX
  have hG₀ : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.1.1)
      (encPair encUCVDState (encList encNat)) encGraph :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hk : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.1.2)
      (encPair encUCVDState (encList encNat)) encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hiU : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.2.2.1)
      (encPair encUCVDState (encList encNat)) encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hmask : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.2.2.2)
      (encPair encUCVDState (encList encNat)) encNat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hX' : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.2.2.1 :: p.2)
      (encPair encUCVDState (encList encNat)) (encList encNat) :=
    cons' (unary_to_binary.comp hiU) (snd _ _)
  have hpow : ComputableInPolyTime
      (fun p : UCVDFPTState × List ℕ => 2 ^ (p.1.1.2.2.1 :: p.2).length)
      (encPair encUCVDState (encList encNat)) encNat :=
    binary_two_pow.comp (listLenNat.comp hX')
  have hsp := computableInPolyTime_ucvdMaskSplit.comp (hX'.prod hmask)
  have hXin := (fst _ _).comp hsp
  have hXout := (snd _ _).comp hsp
  have hRangeB : ComputableInPolyTime
      (fun p : UCVDFPTState × List ℕ => List.range (p.1.1.2.2.1 + 1))
      (encPair encUCVDState (encList encNat)) (encList encNat) :=
    ((map unary_to_binary).comp (range.comp (unary_add' hiU (const 1)))).of_enc_eq fun p => by
      simp
  have hVrem : ComputableInPolyTime
      (fun p : UCVDFPTState × List ℕ =>
        (List.range (p.1.1.2.2.1 +
          1)).filter fun v => !(ucvdMaskSplit (p.1.1.2.2.1 :: p.2) p.1.1.2.2.2).1.contains v)
      (encPair encUCVDState (encList encNat)) (encList encNat) :=
    filterWithInput hRangeB
      (bool_not.comp (ComputableInPolyTime.contains (hXin.comp (fst _ _)) (snd _ _)))
  have hGrem := computableInPolyTime_inducedSubgraphList.comp (hG₀.prod hVrem)
  have hcl := computableInPolyTime_isClusterBool.comp
    (computableInPolyTime_inducedSubgraphList.comp (hGrem.prod hXout))
  have hY := computableInPolyTime_disjointCVDOpt.comp (hGrem.prod hXout)
  have hcand := listAppend' hXin hY
  refine ite_decide (binary_lt' hmask hpow) ?_ (const none)
  refine ite_decide (unary_le' (listLenNat.comp hXin) hk) ?_ (const none)
  refine ite hcl ?_ (const none)
  exact ite_decide (unary_le' (listLenNat.comp hcand) hk)
    ((optionSome (encList encNat)).comp hcand) (const none)

private def ucvdPhase1BestX (st : UCVDFPTState) : Option (List ℕ) :=
  match st.2.1.2 with
  | some b => some b
  | none =>
    match st.2.1.1 with
    | none => none
    | some X => ucvdPhase1TryX st X

private theorem computableInPolyTime_ucvdPhase1BestX :
    ComputableInPolyTime ucvdPhase1BestX encUCVDState (encOption (encList encNat)) := by
  have hcurX : ComputableInPolyTime (fun st : UCVDFPTState => st.2.1.1)
      encUCVDState (encOption (encList encNat)) :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hbestX : ComputableInPolyTime (fun st : UCVDFPTState => st.2.1.2)
      encUCVDState (encOption (encList encNat)) :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hinner : ComputableInPolyTime
      (fun st : UCVDFPTState => Option.elim st.2.1.1 none (fun X => ucvdPhase1TryX st X))
      encUCVDState (encOption (encList encNat)) :=
    optionElimWithInput hcurX (const none) computableInPolyTime_ucvdPhase1TryX
  exact (optionElimWithInput hbestX hinner
    ((optionSome (encList encNat)).comp (snd _ _))).of_enc_eq fun st => by
      unfold ucvdPhase1BestX
      cases st.2.1.2 with
      | some b => rfl
      | none =>
        cases st.2.1.1 with
        | none => rfl
        | some X => rfl

private def ucvdPhase2TryX (st : UCVDFPTState) (X : List ℕ) : Bool :=
  let G₀ := st.1.1.1
  let k := st.1.1.2
  let mask := st.1.2.2.2
  if mask < 2 ^ X.length then
    let sp := ucvdMaskSplit X mask
    let X_in := sp.1
    let X_out := sp.2
    if X_in.length ≤ k then
      let Vrem := G₀.vertices.filter fun v => !X_in.contains v
      let Grem := inducedSubgraphList G₀ Vrem
      disjointUCVDCheck Grem X_out (k - X_in.length)
    else false
  else false

private theorem computableInPolyTime_ucvdPhase2TryX :
    ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => ucvdPhase2TryX p.1 p.2)
      (encPair encUCVDState (encList encNat)) encBool := by
  unfold ucvdPhase2TryX
  have hG₀ : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.1.1)
      (encPair encUCVDState (encList encNat)) encGraph :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hk : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.1.2)
      (encPair encUCVDState (encList encNat)) encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hmask : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.1.1.2.2.2)
      (encPair encUCVDState (encList encNat)) encNat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hX : ComputableInPolyTime (fun p : UCVDFPTState × List ℕ => p.2)
      (encPair encUCVDState (encList encNat)) (encList encNat) := snd _ _
  have hpow := binary_two_pow.comp (listLenNat.comp hX)
  have hsp := computableInPolyTime_ucvdMaskSplit.comp (hX.prod hmask)
  have hXin := (fst _ _).comp hsp
  have hXout := (snd _ _).comp hsp
  have hVrem : ComputableInPolyTime
      (fun p : UCVDFPTState × List ℕ =>
        p.1.1.1.1.vertices.filter fun v => !(ucvdMaskSplit p.2 p.1.1.2.2.2).1.contains v)
      (encPair encUCVDState (encList encNat)) (encList encNat) :=
    filterWithInput (graphVertices.comp hG₀)
      (bool_not.comp (ComputableInPolyTime.contains (hXin.comp (fst _ _)) (snd _ _)))
  have hGrem := computableInPolyTime_inducedSubgraphList.comp (hG₀.prod hVrem)
  have hkRem := unary_to_binary.comp (unary_sub' hk (listLenNat.comp hXin))
  refine ite_decide (binary_lt' hmask hpow) ?_ (const false)
  refine ite_decide (unary_le' (listLenNat.comp hXin) hk) ?_ (const false)
  exact computableInPolyTime_disjointUCVDCheck.comp ((hGrem.prod hXout).prod hkRem)

private def ucvdPhase2Ans (st : UCVDFPTState) : Bool :=
  if st.2.2 then true
  else
    match st.2.1.1 with
    | none => false
    | some X => ucvdPhase2TryX st X

private theorem computableInPolyTime_ucvdPhase2Ans :
    ComputableInPolyTime ucvdPhase2Ans encUCVDState encBool := by
  have hans : ComputableInPolyTime (fun st : UCVDFPTState => st.2.2) encUCVDState encBool :=
    (snd _ _).comp (snd _ _)
  have hcurX : ComputableInPolyTime (fun st : UCVDFPTState => st.2.1.1)
      encUCVDState (encOption (encList encNat)) :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hinner := optionElimWithInput hcurX (const false) computableInPolyTime_ucvdPhase2TryX
  exact (ite hans (const true) hinner).of_enc_eq fun st => by
    unfold ucvdPhase2Ans
    by_cases h : st.2.2 = true
    · simp [h]
    · simp only [h]
      cases st.2.1.1 <;> rfl

/-- The unified FPT state transition `ucvdFPTStep` is computable in polynomial time over
`encUCVDState`. -/
theorem computableInPolyTime_ucvdFPTStep :
    ComputableInPolyTime ucvdFPTStep encUCVDState encUCVDState := by
  have hGk : ComputableInPolyTime (fun st : UCVDFPTState => st.1.1)
      encUCVDState (encPair encGraph encUnary) := (fst _ _).comp (fst _ _)
  have hG₀ : ComputableInPolyTime (fun st : UCVDFPTState => st.1.1.1)
      encUCVDState encGraph := (fst _ _).comp hGk
  have hk : ComputableInPolyTime (fun st : UCVDFPTState => st.1.1.2)
      encUCVDState encUnary := (snd _ _).comp hGk
  have hph : ComputableInPolyTime (fun st : UCVDFPTState => st.1.2.1)
      encUCVDState encBool := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hi : ComputableInPolyTime (fun st : UCVDFPTState => st.1.2.2.1)
      encUCVDState encUnary := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hmask : ComputableInPolyTime (fun st : UCVDFPTState => st.1.2.2.2)
      encUCVDState encNat := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hcurX : ComputableInPolyTime (fun st : UCVDFPTState => st.2.1.1)
      encUCVDState (encOption (encList encNat)) := (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hans : ComputableInPolyTime (fun st : UCVDFPTState => st.2.2)
      encUCVDState encBool := (snd _ _).comp (snd _ _)
  have hn := listLenNat.comp (graphVertices.comp hG₀)
  have hlim := binary_two_pow.comp (unary_add' hk (const 1))
  have hmask1 := binary_add.comp (hmask.prod (const 1))
  have hltLim := binary_lt' hmask1 hlim
  have hi1 := unary_add' hi (const 1)
  have hbX := computableInPolyTime_ucvdPhase1BestX
  have ha2 := computableInPolyTime_ucvdPhase2Ans
  have hnone : ComputableInPolyTime (fun _ : UCVDFPTState => (none : Option (List ℕ)))
      encUCVDState (encOption (encList encNat)) := const none
  have hP1a : ComputableInPolyTime _ encUCVDState encUCVDState :=
    (hGk.prod ((const false).prod (hi.prod hmask1))).prod ((hcurX.prod hbX).prod hans)
  have hP1b : ComputableInPolyTime _ encUCVDState encUCVDState :=
    (hGk.prod ((const false).prod (hi1.prod (const (encOut := encNat) 0)))).prod
      ((hbX.prod hnone).prod hans)
  have hP1c : ComputableInPolyTime _ encUCVDState encUCVDState :=
    (hGk.prod ((const true).prod (hn.prod (const (encOut := encNat) 0)))).prod
      ((hbX.prod hnone).prod hans)
  have hP1d : ComputableInPolyTime _ encUCVDState encUCVDState :=
    (hGk.prod ((const true).prod (hn.prod (const (encOut := encNat) 0)))).prod
      ((hcurX.prod hnone).prod hans)
  have hP2a : ComputableInPolyTime _ encUCVDState encUCVDState :=
    (hGk.prod ((const true).prod (hn.prod hmask1))).prod ((hcurX.prod hnone).prod ha2)
  have hP2b : ComputableInPolyTime _ encUCVDState encUCVDState :=
    (hGk.prod ((const true).prod (hn.prod hmask))).prod ((hcurX.prod hnone).prod ha2)
  have hP1 := ite_decide (unary_lt' hi hn)
    (ite_decide hltLim hP1a (ite_decide (unary_lt' hi1 hn) hP1b hP1c)) hP1d
  have hP2 := ite_decide hltLim hP2a hP2b
  exact (ite (bool_not.comp hph) hP1 hP2).of_enc_eq fun st => by
    refine congrArg encUCVDState ?_
    rcases st with ⟨⟨⟨G₀, k⟩, ⟨ph, ⟨i, m⟩⟩⟩, ⟨⟨cX, bX⟩, a⟩⟩
    cases ph <;> rfl

/-! ### Section 5: Trajectory State-Size Invariant and Theorem `\ref{FPTevd}` -/

/-- Initial state for `x : Graph × ℕ`, capping `k` at `n` and pre-setting `ans = true` when
`n ≤ k` so that `0` iterations directly return `true = ucvdFPTDecider x`. -/
private def ucvdFPTInitOf (x : Graph × ℕ) : UCVDFPTState :=
  let G₀ := normalizeGraph x.1
  let n := G₀.vertices.length
  (((G₀, min n x.2), (false, (0, 0))), ((some [], none), decide (n ≤ x.2)))

private theorem ucvdFPTIter_eq_decider (x : Graph × ℕ) :
    (ucvdFPTStep^[ucvdFPTSteps x] (ucvdFPTInitOf x)).2.2 = ucvdFPTDecider x := by
  unfold ucvdFPTInitOf; rw [ucvdFPTSteps_def, ucvdFPTDecider_def]
  dsimp only
  by_cases hle : (normalizeGraph x.1).vertices.length ≤ x.2
  · simp [hle]
  · have hmin : min (normalizeGraph x.1).vertices.length x.2 = x.2 := Nat.min_eq_right (by omega)
    simp only [hle, ↓reduceIte, decide_false, hmin]
    rfl

private theorem computableInPolyTime_ucvdFPTInitOf :
    ComputableInPolyTime ucvdFPTInitOf encGraphParam encUCVDState := by
  unfold ucvdFPTInitOf
  have hG₀ := computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hn := listLenNat.comp (graphVertices.comp hG₀)
  have hk := binary_min_unary' hn (snd encGraph encNat)
  have hle := binary_le' (unary_to_binary.comp hn) (snd encGraph encNat)
  have hzU : ComputableInPolyTime (fun _ : Graph × ℕ => (0 : ℕ)) encGraphParam encUnary := const 0
  have hzB : ComputableInPolyTime (fun _ : Graph × ℕ => (0 : ℕ)) encGraphParam encNat := const 0
  have hsome : ComputableInPolyTime (fun _ : Graph × ℕ => (some [] : Option (List ℕ)))
      encGraphParam (encOption (encList encNat)) := const (some [])
  have hnone : ComputableInPolyTime (fun _ : Graph × ℕ => (none : Option (List ℕ)))
      encGraphParam (encOption (encList encNat)) := const none
  exact ((hG₀.prod hk).prod ((const false).prod (hzU.prod hzB))).prod
    ((hsome.prod hnone).prod hle)

private theorem computableInPolyTime_ucvdFPTSteps :
    ComputableInPolyTime ucvdFPTSteps encGraphParam encNat := by
  have hG₀ := computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hn := listLenNat.comp (graphVertices.comp hG₀)
  have hk := binary_min_unary' hn (snd encGraph encNat)
  have hle := binary_le' (unary_to_binary.comp hn) (snd encGraph encNat)
  have hval := binary_mul.comp
    ((unary_to_binary.comp (unary_add' hn (const 1))).prod
      (binary_two_pow.comp (unary_add' hk (const 1))))
  exact (ite hle (const 0) hval).of_enc_eq fun x => by
    rw [ucvdFPTSteps_def]
    dsimp only
    by_cases h : (normalizeGraph x.1).vertices.length ≤ x.2
    · simp [h]
    · have hmin : min (normalizeGraph x.1).vertices.length x.2 = x.2 := Nat.min_eq_right (by omega)
      simp [h, hmin]

/-- Trajectory invariant preserved by every step of `ucvdFPTStep`. -/
private def UCVDStateInv (G₀ : Graph) (k : ℕ) (st : UCVDFPTState) : Prop :=
  st.1.1 = (G₀, k) ∧
  st.1.2.2.1 ≤ G₀.vertices.length ∧
  st.1.2.2.2 < 2 ^ (k + 1) ∧
  (∀ L, st.2.1.1 = some L → L.length ≤ G₀.vertices.length ∧ ∀ v ∈ L, v < G₀.vertices.length) ∧
  (∀ L, st.2.1.2 = some L → L.length ≤ G₀.vertices.length ∧ ∀ v ∈ L, v < G₀.vertices.length)

private theorem ucvdStateInv_step {G₀ : Graph} {k : ℕ} (hk : k ≤ G₀.vertices.length)
    {st : UCVDFPTState} (hinv : UCVDStateInv G₀ k st) :
    UCVDStateInv G₀ k (ucvdFPTStep st) := by
  obtain ⟨hGk, hi, hmask, hcur, hbest⟩ := hinv
  rcases st with ⟨⟨⟨G₁, k₁⟩, ⟨ph, ⟨i, m⟩⟩⟩, ⟨⟨cX, bX⟩, a⟩⟩
  have hGeq : G₁ = G₀ := congrArg Prod.fst hGk
  have hkeq : k₁ = k := congrArg Prod.snd hGk
  subst G₁; subst k₁
  clear hGk
  let st₀ : UCVDFPTState := (((G₀, k), (ph, (i, m))), ((cX, bX), a))
  have hlim_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have hbest_inv : i < G₀.vertices.length →
      ∀ L, ucvdPhase1BestX st₀ = some L →
        L.length ≤ G₀.vertices.length ∧ ∀ v ∈ L, v < G₀.vertices.length := by
    intro hin L hL
    unfold ucvdPhase1BestX ucvdPhase1TryX at hL
    dsimp only [st₀] at hL
    cases bX with
    | some b =>
      cases hL; exact hbest L rfl
    | none =>
      cases cX with
      | none => cases hL
      | some X =>
        dsimp only at hL
        split_ifs at hL with hmLt hXinLe hcl hcandLe
        cases hL
        refine ⟨le_trans hcandLe hk, fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hv1 | hv2
        · simp_rw [ucvdMaskSplit_def] at hv1
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hv1
          have hilt := List.mem_range.mp (List.mem_filter.mp hidx).1
          rw [getD_eq_getElem_of_lt _ _ hilt]
          have hmem := List.getElem_mem hilt
          rcases List.mem_cons.mp hmem with hEq | hmemX
          · rw [hEq]; exact hin
          · exact (hcur X rfl).2 _ hmemX
        · simp_rw [disjointCVDOpt_def] at hv2
          have hvR := (List.mem_filter.mp hv2).1
          have hvRange := (List.mem_filter.mp hvR).1
          exact lt_of_lt_of_le (List.mem_range.mp hvRange) (by omega)
  have hstep_eq : ucvdFPTStep st₀ =
      if !ph then
        if i < G₀.vertices.length then
          if m + 1 < 2 ^ (k + 1) then
            (((G₀, k), (false, (i, m + 1))), ((cX, ucvdPhase1BestX st₀), a))
          else if i + 1 < G₀.vertices.length then
            (((G₀, k), (false, (i + 1, 0))), ((ucvdPhase1BestX st₀, none), a))
          else
            (((G₀, k), (true, (G₀.vertices.length, 0))), ((ucvdPhase1BestX st₀, none), a))
        else
          (((G₀, k), (true, (G₀.vertices.length, 0))), ((cX, none), a))
      else
        if m + 1 < 2 ^ (k + 1) then
          (((G₀, k), (true, (G₀.vertices.length, m + 1))), ((cX, none), ucvdPhase2Ans st₀))
        else
          (((G₀, k), (true, (G₀.vertices.length, m))), ((cX, none), ucvdPhase2Ans st₀)) := by
    rfl
  change UCVDStateInv G₀ k (ucvdFPTStep st₀)
  rw [hstep_eq]
  by_cases hph : (!ph) = true
  · simp only [hph, ↓reduceIte]
    by_cases hin : i < G₀.vertices.length
    · simp only [hin, ↓reduceIte]
      have hbest' := hbest_inv hin
      by_cases hm : m + 1 < 2 ^ (k + 1)
      · simp only [hm, ↓reduceIte]
        exact ⟨rfl, hi, hm, hcur, hbest'⟩
      · simp only [hm, ↓reduceIte]
        by_cases hi1 : i + 1 < G₀.vertices.length
        · simp only [hi1, ↓reduceIte]
          exact ⟨rfl, Nat.le_of_lt hi1, hlim_pos, hbest', fun _ h => by cases h⟩
        · simp only [hi1, ↓reduceIte]
          exact ⟨rfl, le_rfl, hlim_pos, hbest', fun _ h => by cases h⟩
    · simp only [hin, ↓reduceIte]
      exact ⟨rfl, le_rfl, hlim_pos, hcur, fun _ h => by cases h⟩
  · simp only [hph, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : m + 1 < 2 ^ (k + 1)
    · simp only [hm, ↓reduceIte]
      exact ⟨rfl, le_rfl, hm, hcur, fun _ h => by cases h⟩
    · simp only [hm, ↓reduceIte]
      exact ⟨rfl, le_rfl, hmask, hcur, fun _ h => by cases h⟩

private theorem ucvdStateInv_iterate (x : Graph × ℕ) (t : ℕ) :
    UCVDStateInv (normalizeGraph x.1) (min (normalizeGraph x.1).vertices.length x.2)
      (ucvdFPTStep^[t] (ucvdFPTInitOf x)) := by
  induction t with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    unfold ucvdFPTInitOf UCVDStateInv
    refine ⟨rfl, Nat.zero_le _, Nat.two_pow_pos _, ?_, fun _ h => by cases h⟩
    intro L hL; cases hL; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ucvdStateInv_step (Nat.min_le_left _ _) ih

private theorem encNat_length_lt_pow {m b : ℕ} (h : m < 2 ^ b) : (encNat m).length ≤ b := by
  rw [length_encNat_eq_size, Nat.size_le]
  exact h

private theorem encList_nat_length_le {L : List ℕ} {n : ℕ}
    (hlen : L.length ≤ n) (hmem : ∀ v ∈ L, v < n) :
    (encList encNat L).length ≤ n * (2 * n + 1) := by
  rw [length_encList]
  have hle : ∀ x ∈ L.map (fun a => 2 * (encNat a).length + 1), x ≤ 2 * n + 1 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 := length_encNat_le_self a
    have h2 := hmem a ha
    omega
  have hsum := List.sum_le_length_nsmul _ (2 * n + 1) hle
  simp only [List.length_map, smul_eq_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ hlen)

private theorem encOption_list_length_le {o : Option (List ℕ)} {n : ℕ}
    (ho : ∀ L, o = some L → L.length ≤ n ∧ ∀ v ∈ L, v < n) :
    (encOption (encList encNat) o).length ≤ n * (2 * n + 1) + 1 := by
  cases o with
  | none =>
    rw [encOption_none]
    simp
  | some L =>
    obtain ⟨h1, h2⟩ := ho L rfl
    rw [encOption_some, List.length_cons]
    have := encList_nat_length_le h1 h2
    omega

private theorem encUCVDState_length_le_of_inv {G₀ : Graph} {k : ℕ} (hk : k ≤ G₀.vertices.length)
    {st : UCVDFPTState} (hinv : UCVDStateInv G₀ k st) :
    (encUCVDState st).length ≤ 40 * ((encGraph G₀).length + 1) ^ 2 := by
  obtain ⟨hGk, hi, hmask, hcur, hbest⟩ := hinv
  let n := G₀.vertices.length
  let L := (encGraph G₀).length
  have hnL : n ≤ L := graph_vertices_length_le_encGraph G₀
  have h1 : (encGraph st.1.1.1).length = L := by rw [congrArg Prod.fst hGk]
  have h2 : (encUnary st.1.1.2).length ≤ L + 1 := by
    rw [congrArg Prod.snd hGk]
    change (List.replicate k true).length ≤ L + 1
    rw [List.length_replicate]; omega
  have h3 : (encBool st.1.2.1).length = 1 := rfl
  have h4 : (encUnary st.1.2.2.1).length ≤ L + 1 := by
    change (List.replicate st.1.2.2.1 true).length ≤ L + 1
    rw [List.length_replicate]; omega
  have h5 : (encNat st.1.2.2.2).length ≤ L + 1 := by
    have := encNat_length_lt_pow hmask
    omega
  have h6 : (encOption (encList encNat) st.2.1.1).length ≤ L * (2 * L + 1) + 1 := by
    have := encOption_list_length_le hcur
    nlinarith
  have h7 : (encOption (encList encNat) st.2.1.2).length ≤ L * (2 * L + 1) + 1 := by
    have := encOption_list_length_le hbest
    nlinarith
  have h8 : (encBool st.2.2).length = 1 := rfl
  unfold encUCVDState
  simp only [length_encPair, h1, h3, h8]
  nlinarith

/-- **Theorem `\ref{FPTevd}` (exponential-time form, `O*(2^k)`)**: `UCVD` is decidable on a
multi-tape Turing machine in time `O(2^k * |x|^e)` for some constant `e : ℕ`. -/
theorem ucvd_decidableInExpTime_one :
    DecidableInExpTime UCVD encGraphParam Prod.snd 1 := by
  obtain ⟨dn, _, hn⟩ := computableInPolyTime_ucvdFPTSteps.exists_degree
  obtain ⟨di, _, hi⟩ := computableInPolyTime_ucvdFPTInitOf.exists_degree
  obtain ⟨ds, _, hs⟩ := computableInPolyTime_ucvdFPTStep.exists_degree
  have hreadPT : ComputableInPolyTime (fun st : UCVDFPTState => st.2.2) encUCVDState encBool :=
    (snd _ _).comp (snd _ _)
  obtain ⟨da, _, ha⟩ := hreadPT.exists_degree
  let Cn : ℕ := 16
  let En : ℕ := 3
  have hCn : ∀ x : Graph × ℕ,
      (encGraph (normalizeGraph x.1)).length ≤ Cn * ((encGraphParam x).length + 1) ^ En := by
    intro x
    have h1 := length_encGraph_normalizeGraph_le x.1
    have h2 : x.1.distinctVertices.length ≤ x.1.vertices.length := by
      rw [Graph.length_distinctVertices]; exact List.toFinset_card_le x.1.vertices
    have h3 := graph_vertices_length_le_encGraph x.1
    have h4 : (encGraph x.1).length ≤ (encGraphParam x).length := by
      simp_rw [encGraphParam_def]; rw [length_encPair]; omega
    exact le_trans h1 (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3))
  let B : Graph × ℕ → ℕ := fun x => 40 * (Cn * ((encGraphParam x).length + 1) ^ En + 1) ^ 2
  have hstate : ∀ x t, t ≤ ucvdFPTSteps x →
      (encUCVDState (ucvdFPTStep^[t] (ucvdFPTInitOf x))).length ≤ B x := by
    intro x t _
    have hinv := ucvdStateInv_iterate x t
    have hle1 := encUCVDState_length_le_of_inv (Nat.min_le_left _ _) hinv
    have hL : (encGraph (normalizeGraph x.1)).length ≤
        Cn * ((encGraphParam x).length + 1) ^ En := hCn x
    exact le_trans hle1 (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (Nat.add_le_add_right hL 1) 2))
  let R : Graph × ℕ → ℕ := fun x => (B x + 1) ^ ds
  have hround : ∀ x t, t ≤ ucvdFPTSteps x →
      ((encUCVDState (ucvdFPTStep^[t] (ucvdFPTInitOf x))).length + 1) ^ ds ≤ R x :=
    fun x t ht => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate x t ht) 1) ds
  have hiter := ha.inO.comp (ComputableInO.iterate hn.inO hi.inO hs.inO hround hround hstate)
  have hsteps_bound : ∀ x : Graph × ℕ,
      ucvdFPTSteps x + 1 ≤ 2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) * 2 ^ x.2 := by
    intro x
    have hL : (encGraph (normalizeGraph x.1)).length ≤
        Cn * ((encGraphParam x).length + 1) ^ En := hCn x
    have hnL := graph_vertices_length_le_encGraph (normalizeGraph x.1)
    rw [ucvdFPTSteps_def]
    dsimp only
    split_ifs with hle
    · have hpos : 1 ≤ 2 ^ x.2 := Nat.one_le_two_pow
      nlinarith
    · rw [pow_succ']
      have hpos : 1 ≤ 2 ^ x.2 := Nat.one_le_two_pow
      nlinarith
  have hsteps_len : ∀ x : Graph × ℕ,
      (encNat (ucvdFPTSteps x)).length ≤ 2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) := by
    intro x
    have hL : (encGraph (normalizeGraph x.1)).length ≤
        Cn * ((encGraphParam x).length + 1) ^ En := hCn x
    have hnL := graph_vertices_length_le_encGraph (normalizeGraph x.1)
    rw [ucvdFPTSteps_def]
    dsimp only
    split_ifs with hle
    · rw [length_encNat_eq_size]; simp
    · have hlt_n : x.2 < (normalizeGraph x.1).vertices.length := by omega
      have hM_ge : (normalizeGraph x.1).vertices.length + 1 ≤
          Cn * ((encGraphParam x).length + 1) ^ En + 2 := by omega
      have hpow_lt : ∀ a b M : ℕ, a ≤ M → b ≤ M → a * 2 ^ b < 2 ^ (2 * M) := by
        intro a b M ha hb
        have h1 : a < 2 ^ M := lt_of_le_of_lt ha Nat.lt_two_pow_self
        have h2 : 2 ^ b ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hb
        rw [two_mul, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_le h1 h2 (Nat.two_pow_pos M)
      exact encNat_length_lt_pow (hpow_lt _ _ _ hM_ge (by omega))
  have hpoly : PolyBounded (fun x => (encGraphParam x).length)
      (fun x =>
        ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (B x + 1) ^ da +
        2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) *
          (R x + B x + (2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) + 1) ^ 2)) := by
    dsimp only [R, B]
    growth_poly
  obtain ⟨Cp, Ep, hCp⟩ := hpoly.exists_le
  refine DecidableInExpTime.of_computableInO hiter
    (fun x => (ucvdFPTDecider_eq_true_iff x).symm.trans
      (by dsimp only [Function.comp_apply]; rw [ucvdFPTIter_eq_decider]))
    Cp Ep fun x => ?_
  have hP := hCp x
  have hst := hstate x (ucvdFPTSteps x) le_rfl
  have hda := Nat.pow_le_pow_left (Nat.add_le_add_right hst 1) da
  have hsl := Nat.pow_le_pow_left (Nat.add_le_add_right (hsteps_len x) 1) 2
  have hsb := hsteps_bound x
  have htotal :
      (((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (ucvdFPTSteps x + 1) * (R x + B x + ((encNat (ucvdFPTSteps x)).length + 1) ^ 2)) +
        ((encUCVDState (ucvdFPTStep^[ucvdFPTSteps x] (ucvdFPTInitOf x))).length + 1) ^ da ≤
      Cp * ((encGraphParam x).length + 1) ^ Ep * 2 ^ x.2 := by
    have hterm1 :
        ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        ((encUCVDState (ucvdFPTStep^[ucvdFPTSteps x] (ucvdFPTInitOf x))).length + 1) ^ da ≤
        (((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
          (B x + 1) ^ da) * 2 ^ x.2 := by
      have h1 : ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
          ((encUCVDState (ucvdFPTStep^[ucvdFPTSteps x] (ucvdFPTInitOf x))).length + 1) ^ da ≤
          ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
            (B x + 1) ^ da := by omega
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos x.2))
    have hterm2 :
        (ucvdFPTSteps x + 1) * (R x + B x + ((encNat (ucvdFPTSteps x)).length + 1) ^ 2) ≤
        2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) *
          (R x + B x + (2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) + 1) ^ 2) * 2 ^ x.2 := by
      have hmul := Nat.mul_le_mul hsb (Nat.add_le_add_left hsl (R x + B x))
      calc (ucvdFPTSteps x + 1) * (R x + B x + ((encNat (ucvdFPTSteps x)).length + 1) ^ 2)
          ≤ (2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) * 2 ^ x.2) *
              (R x + B x + (2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) + 1) ^ 2) := hmul
        _ = 2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) *
              (R x + B x + (2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) + 1) ^ 2) *
              2 ^ x.2 := by ring
    have hsum :
        ((((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
          (B x + 1) ^ da) +
          2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) *
            (R x + B x + (2 * (Cn * ((encGraphParam x).length + 1) ^ En + 2) + 1) ^ 2)) *
          2 ^ x.2 ≤
        Cp * ((encGraphParam x).length + 1) ^ Ep * 2 ^ x.2 :=
      Nat.mul_le_mul_right (2 ^ x.2) hP
    linarith
  have hreal : ((((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
      (ucvdFPTSteps x + 1) * (R x + B x + ((encNat (ucvdFPTSteps x)).length + 1) ^ 2)) +
      ((encUCVDState (ucvdFPTStep^[ucvdFPTSteps x] (ucvdFPTInitOf x))).length + 1) ^ da : ℕ) ≤
      ((Cp * ((encGraphParam x).length + 1) ^ Ep * 2 ^ x.2 : ℕ) : ℝ) := by
    exact_mod_cast htotal
  refine le_trans hreal ?_
  rw [one_mul, Real.rpow_natCast]
  push_cast
  linarith

/-- **Theorem `\ref{FPTevd}` (FPT membership)**: Uniform Cluster Vertex Deletion (`UCVD`)
is fixed-parameter tractable when parameterized by the deletion budget `k`. -/
theorem ucvd_mem_FPT : UCVD ∈ FPT encGraphParam Prod.snd :=
  ucvd_decidableInExpTime_one.mem_FPT

end Papers.arxiv_2404_10023
