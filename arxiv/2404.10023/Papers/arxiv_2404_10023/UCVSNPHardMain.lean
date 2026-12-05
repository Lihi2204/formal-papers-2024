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

public import Papers.arxiv_2404_10023.HolyerComplete
public import Papers.arxiv_2404_10023.UCVSNPHard
public import Papers.arxiv_2404_10023.UCVSInNP
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-!
# NP-Completeness of `TriangleEdgePartition`, `UCIVS`, and `UCEVS` (`arXiv:2404.10023`, §3)

This module proves that `threeSATThreeToK3EdgePart` is computable in polynomial time on a
multi-tape Turing machine (`ComputableInPolyTime threeSATThreeToK3EdgePart encCNF encGraph`) and
combines it with `mem_triangleEdgePartition_threeSATThreeToK3EdgePart_iff`, `ThreeSATThree_npHard`,
`polyTimeReducible_TriangleEdgePartition_UCIVS`, `polyTimeReducible_TriangleEdgePartition_UCEVS`,
`UCIVS_mem_NP`, and `UCEVS_mem_NP` to obtain:

- `polyTimeReducible_ThreeSATThree_TriangleEdgePartition`
- `triangleEdgePartition_npHard : NPHard encGraph TriangleEdgePartition` (Holyer 1981)
- `ucivs_npComplete : NPComplete encGraphParam UCIVS` (**Theorem `\ref{NP-hard UCIVS}`**)
- `ucevs_npComplete : NPComplete encGraphParam UCEVS` (**Corollary `\ref{NP-hard UCEVS}`**)
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encULit : Literal ℕ ↪ List Bool := encPair encUnary encBool
private abbrev encUClause : Clause ℕ ↪ List Bool := encList encULit
private abbrev encUCNF : CNF ℕ ↪ List Bool := encCNFOver encUnary
private abbrev encAnnLit : (ℕ × Bool × ℕ) ↪ List Bool := encPair encUnary (encPair encBool encUnary)
private abbrev encAnnClause : List (ℕ × Bool × ℕ) ↪ List Bool := encList encAnnLit
private abbrev encAnnCNF : List (List (ℕ × Bool × ℕ)) ↪ List Bool := encList encAnnClause

private theorem bin_beq_u :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2) (encPair encNat encNat) encBool :=
  (ComputableInPolyTime.beq (fst encNat encNat) (snd encNat encNat)).of_enc_eq fun p => by
    simp

private theorem bool_beq_u :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2) (encPair encBool encBool) encBool :=
  (ComputableInPolyTime.beq (fst encBool encBool) (snd encBool encBool)).of_enc_eq fun p => by
    simp

private theorem bool_bne_u :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 != p.2) (encPair encBool encBool) encBool :=
  (bool_not.comp bool_beq_u).of_enc_eq fun p => by
    rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem lit_beq_u :
    ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => p.1 == p.2)
      (encPair encULit encULit) encBool := by
  have h1 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => p.1.1 == p.2.1)
      (encPair encULit encULit) encBool :=
    unary_beq' ((fst _ _).comp (fst _ _)) ((fst _ _).comp (snd _ _))
  have h2 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => p.1.2 == p.2.2)
      (encPair encULit encULit) encBool :=
    bool_beq_u.comp (((snd _ _).comp (fst _ _)).prod ((snd _ _).comp (snd _ _)))
  exact (bool_and.comp (h1.prod h2)).of_enc_eq fun p => by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

/-! ### Step 1: Guard, Simplification, and Slot Annotation -/

private theorem cpt_isThreeSATThreeGuard :
    ComputableInPolyTime isThreeSATThreeGuard encCNF encBool := by
  have hlen : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3)) encCNF encBool := by
    have htest : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (p.2.length ≤ 3))
        (encPair encCNF (encClause encNat)) encBool :=
      unary_le' (Clause.computableInPolyTime_length (snd encCNF (encClause encNat))) (const 3)
    exact ComputableInPolyTime.allWith htest id' id'
  have hvars : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  have hcnt : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.vars.count p.2)
      (encPair encCNF encNat) encUnary := by
    have hfilt : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => p.1.vars.filter fun x => x == p.2)
        (encPair encCNF encNat) (encList encNat) :=
      ComputableInPolyTime.filterWithInput (hvars.comp (fst encCNF encNat))
        (bin_beq_u.comp ((snd _ _).prod ((snd encCNF encNat).comp (fst _ _))))
    exact ((ComputableInPolyTime.length (enc := encNat)).comp hfilt).of_enc_eq fun p => by
      simp [List.count_eq_countP, List.countP_eq_length_filter]
  have hocc : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.vars.all fun v => decide (φ.vars.count v ≤ 3)) encCNF encBool :=
    ComputableInPolyTime.allWith (unary_le' hcnt (const 3)) id' hvars
  exact (bool_and.comp (hlen.prod hocc)).of_enc_eq fun _ => rfl

private theorem cpt_isTautClause :
    ComputableInPolyTime isTautClause encUClause encBool := by
  have hinner : ComputableInPolyTime
      (fun p : Clause ℕ × Literal ℕ => p.1.any fun l' => (p.2.1 == l'.1) && (p.2.2 != l'.2))
      (encPair encUClause encULit) encBool := by
    have htest : ComputableInPolyTime
        (fun q : Literal ℕ × Literal ℕ => (q.1.1 == q.2.1) && (q.1.2 != q.2.2))
        (encPair encULit encULit) encBool := by
      have h1 := unary_beq' ((fst encUnary encBool).comp (fst encULit encULit))
        ((fst encUnary encBool).comp (snd encULit encULit))
      have h2 := bool_bne_u.comp
        (((snd encUnary encBool).comp (fst encULit encULit)).prod
          ((snd encUnary encBool).comp (snd encULit encULit)))
      exact bool_and.comp (h1.prod h2)
    exact ComputableInPolyTime.anyWith htest (snd encUClause encULit) (fst encUClause encULit)
  exact (ComputableInPolyTime.anyWith hinner id' id').of_enc_eq fun _ => rfl

private def dedup2 (a b : Literal ℕ) : Clause ℕ :=
  if a == b then [a] else [a, b]

private def dedup3 (a b e : Literal ℕ) : Clause ℕ :=
  let r1 := dedup2 a b
  if r1.any (fun x => x == e) then r1 else r1 ++ [e]

private theorem cpt_dedup2 :
    ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => dedup2 p.1 p.2)
      (encPair encULit encULit) encUClause := by
  let encP := encPair encULit encULit
  have hnil : ComputableInPolyTime (fun _ : Literal ℕ × Literal ℕ => ([] : Clause ℕ))
      encP encUClause := const []
  have h1 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => [p.1]) encP encUClause :=
    ((ComputableInPolyTime.cons encULit).comp ((fst encULit encULit).prod hnil)).of_enc_eq
      fun _ => rfl
  have h2 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => [p.2]) encP encUClause :=
    ((ComputableInPolyTime.cons encULit).comp ((snd encULit encULit).prod hnil)).of_enc_eq
      fun _ => rfl
  have h12 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => [p.1, p.2]) encP encUClause :=
    ((ComputableInPolyTime.cons encULit).comp ((fst encULit encULit).prod h2)).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.ite lit_beq_u h1 h12).of_enc_eq fun _ => rfl

private theorem cpt_dedup3 :
    ComputableInPolyTime (fun p : (Literal ℕ × Literal ℕ) × Literal ℕ => dedup3 p.1.1 p.1.2 p.2)
      (encPair (encPair encULit encULit) encULit) encUClause := by
  let encP := encPair (encPair encULit encULit) encULit
  have hr1 : ComputableInPolyTime
      (fun p : (Literal ℕ × Literal ℕ) × Literal ℕ => dedup2 p.1.1 p.1.2) encP encUClause :=
    cpt_dedup2.comp (fst _ _)
  have hnil : ComputableInPolyTime
      (fun _ : (Literal ℕ × Literal ℕ) × Literal ℕ => ([] : Clause ℕ)) encP encUClause := const []
  have he : ComputableInPolyTime
      (fun p : (Literal ℕ × Literal ℕ) × Literal ℕ => [p.2]) encP encUClause :=
    ((ComputableInPolyTime.cons encULit).comp ((snd _ _).prod hnil)).of_enc_eq fun _ => rfl
  have hany : ComputableInPolyTime
      (fun p : (Literal ℕ × Literal ℕ) × Literal ℕ => (dedup2 p.1.1 p.1.2).any fun x => x == p.2)
      encP encBool := by
    have htest : ComputableInPolyTime (fun q : Literal ℕ × Literal ℕ => q.2 == q.1)
        (encPair encULit encULit) encBool :=
      lit_beq_u.comp ((snd encULit encULit).prod (fst encULit encULit))
    exact ComputableInPolyTime.anyWith htest (snd _ _) hr1
  exact (ComputableInPolyTime.ite hany hr1 (listAppend' hr1 he)).of_enc_eq fun _ => rfl

private theorem cpt_dedupClause :
    ComputableInPolyTime dedupClause encUClause encUClause := by
  have hlen : ComputableInPolyTime (fun c : Clause ℕ => c.length) encUClause encUnary :=
    ComputableInPolyTime.length (enc := encULit)
  have hg0 : ComputableInPolyTime (fun c : Clause ℕ => c.getD 0 (0, false)) encUClause encULit :=
    (ComputableInPolyTime.listGetD (0, false)).comp (id'.prod (const 0))
  have hg1 : ComputableInPolyTime (fun c : Clause ℕ => c.getD 1 (0, false)) encUClause encULit :=
    (ComputableInPolyTime.listGetD (0, false)).comp (id'.prod (const 1))
  have hg2 : ComputableInPolyTime (fun c : Clause ℕ => c.getD 2 (0, false)) encUClause encULit :=
    (ComputableInPolyTime.listGetD (0, false)).comp (id'.prod (const 2))
  have hnil : ComputableInPolyTime (fun _ : Clause ℕ => ([] : Clause ℕ))
      encUClause encUClause := const []
  have hs0 : ComputableInPolyTime (fun c : Clause ℕ => [c.getD 0 (0, false)])
      encUClause encUClause :=
    ((ComputableInPolyTime.cons encULit).comp (hg0.prod hnil)).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime
      (fun c : Clause ℕ => dedup2 (c.getD 0 (0, false)) (c.getD 1 (0, false)))
      encUClause encUClause :=
    cpt_dedup2.comp (hg0.prod hg1)
  have h3 : ComputableInPolyTime
      (fun c : Clause ℕ => dedup3 (c.getD 0 (0, false)) (c.getD 1 (0, false)) (c.getD 2 (0, false)))
      encUClause encUClause :=
    cpt_dedup3.comp ((hg0.prod hg1).prod hg2)
  have hb2 := ComputableInPolyTime.ite (unary_eq' hlen (const 2)) h2 h3
  have hb1 := ComputableInPolyTime.ite (unary_eq' hlen (const 1)) hs0 hb2
  have hb0 := ComputableInPolyTime.ite (unary_eq' hlen (const 0)) hnil hb1
  refine hb0.of_enc_eq fun c => congrArg encUClause ?_
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, t⟩⟩⟩ <;> simp [dedupClause_def, dedup2, dedup3]

private theorem cpt_simplifyCNF :
    ComputableInPolyTime simplifyCNF encCNF encUCNF := by
  have hcomp : ComputableInPolyTime (CNF.compact (V := ℕ)) encCNF encUCNF :=
    CNF.isPolyTime_compact encNat
  have hfilt : ComputableInPolyTime
      (fun φ : CNF ℕ => (CNF.compact φ).filter fun c => !isTautClause c) encCNF encUCNF :=
    ComputableInPolyTime.filterWithInput hcomp
      (bool_not.comp (cpt_isTautClause.comp (snd encCNF encUClause)))
  exact ((ComputableInPolyTime.map cpt_dedupClause).comp hfilt).of_enc_eq fun _ => rfl

private theorem cpt_litSlot :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => litSlot p.1.1 p.1.2 p.2)
      (encPair (encPair encUCNF encUnary) encUnary) encUnary := by
  let encI := encPair (encPair encUCNF encUnary) encUnary
  have hr : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => List.range p.1.2)
      encI (encList encUnary) := unary_range' ((snd _ _).comp (fst _ _))
  have hget : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.getD q.2 [])
      (encPair encI encUnary) encUClause :=
    (ComputableInPolyTime.listGetD ([] : Clause ℕ)).comp
      ((((fst _ _).comp (fst _ _)).comp (fst _ _)).prod (snd _ _))
  have hflat : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => (List.range p.1.2).flatMap fun i => p.1.1.getD i [])
      encI (encList encULit) :=
    ComputableInPolyTime.flatMapWithInput hr hget
  have hfilt : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ =>
        ((List.range p.1.2).flatMap fun i => p.1.1.getD i []).filter fun l => l.1 == p.2)
      encI (encList encULit) := by
    refine ComputableInPolyTime.filterWithInput hflat ?_
    exact unary_beq' ((fst _ _).comp (snd _ _)) ((snd _ _).comp (fst _ _))
  exact ((ComputableInPolyTime.length (enc := encULit)).comp hfilt).of_enc_eq fun _ => rfl

private theorem cpt_annotateCNF :
    ComputableInPolyTime annotateCNF encUCNF encAnnCNF := by
  have hr : ComputableInPolyTime (fun ψ : CNF ℕ => List.range ψ.length)
      encUCNF (encList encUnary) :=
    unary_range' (ComputableInPolyTime.length (enc := encUClause))
  have hrow : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => (p.1.getD p.2 []).map fun l => (l.1, l.2, litSlot p.1 p.2 l.1))
      (encPair encUCNF encUnary) encAnnClause := by
    have hcl : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.getD p.2 [])
        (encPair encUCNF encUnary) encUClause :=
      ComputableInPolyTime.listGetD ([] : Clause ℕ)
    refine ComputableInPolyTime.mapWithInput hcl ?_
    let encQ := encPair (encPair encUCNF encUnary) encULit
    have hv : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Literal ℕ => q.2.1) encQ encUnary :=
      (fst _ _).comp (snd _ _)
    have hp : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Literal ℕ => q.2.2) encQ encBool :=
      (snd _ _).comp (snd _ _)
    have hs : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Literal ℕ => litSlot q.1.1 q.1.2 q.2.1)
        encQ encUnary := cpt_litSlot.comp ((fst _ _).prod hv)
    exact hv.prod (hp.prod hs)
  exact (ComputableInPolyTime.mapWithInput hr hrow).of_enc_eq fun _ => rfl

/-! ### Step 2: Port Coordinates, Variable Tori, and Clause Gadgets -/

private theorem cpt_localPortVerts :
    ComputableInPolyTime (fun p : Bool × ℕ => localPortVerts p.1 p.2)
      (encPair encBool encUnary) (encPair encUnary (encPair encUnary encUnary)) := by
  have hr : ComputableInPolyTime (fun p : Bool × ℕ => 3 * (p.2 % 3))
      (encPair encBool encUnary) encUnary :=
    unary_mul' (const 3) (unary_mod' (snd _ _) (const 3))
  have hr1 : ComputableInPolyTime (fun p : Bool × ℕ => (3 * (p.2 % 3) + 1) % 9)
      (encPair encBool encUnary) encUnary :=
    unary_mod' (unary_add' hr (const 1)) (const 9)
  have h6r := unary_mul' (const 6) hr
  have h6r1 := unary_mul' (const 6) hr1
  have ht := h6r.prod (h6r1.prod (unary_add' h6r1 (const 1)))
  have hf := (unary_add' h6r (const 3)).prod
    ((unary_add' h6r (const 4)).prod (unary_add' h6r1 (const 4)))
  exact (ComputableInPolyTime.ite (fst _ _) ht hf).of_enc_eq fun _ => rfl

private theorem cpt_portVertsNat :
    ComputableInPolyTime (fun l : ℕ × Bool × ℕ => portVertsNat l.1 l.2.1 l.2.2)
      encAnnLit (encPair encUnary (encPair encUnary encUnary)) := by
  have h54 := unary_mul' (const 54) (fst encUnary (encPair encBool encUnary))
  have hloc := cpt_localPortVerts.comp (snd encUnary (encPair encBool encUnary))
  have h1 := unary_add' h54 ((fst _ _).comp hloc)
  have h2 := unary_add' h54 ((fst _ _).comp ((snd _ _).comp hloc))
  have h3 := unary_add' h54 ((snd _ _).comp ((snd _ _).comp hloc))
  exact (h1.prod (h2.prod h3)).of_enc_eq fun _ => rfl

private theorem cpt_inLocalPort :
    ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => inLocalPort p.1.1 p.1.2 p.2)
      (encPair (encPair encBool encUnary) encUnary) encBool := by
  have hloc := cpt_localPortVerts.comp (fst (encPair encBool encUnary) encUnary)
  have hi := snd (encPair encBool encUnary) encUnary
  have e1 := unary_beq' hi ((fst _ _).comp hloc)
  have e2 := unary_beq' hi ((fst _ _).comp ((snd _ _).comp hloc))
  have e3 := unary_beq' hi ((snd _ _).comp ((snd _ _).comp hloc))
  exact (bool_or.comp ((bool_or.comp (e1.prod e2)).prod e3)).of_enc_eq fun _ => rfl

private theorem cpt_isDeletedUnitEdge :
    ComputableInPolyTime
      (fun p : (List (List (ℕ × Bool × ℕ)) × ℕ) × (ℕ × ℕ) =>
        isDeletedUnitEdge p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encAnnCNF encUnary) (encPair encUnary encUnary)) encBool := by
  let encP := encPair (encPair encAnnCNF encUnary) (encPair encUnary encUnary)
  have htest : ComputableInPolyTime
      (fun q : ((ℕ × (ℕ × ℕ)) × List (ℕ × Bool × ℕ)) =>
        decide (q.2.length = 1) &&
          ((q.2.getD 0 (0, false, 0)).1 == q.1.1 &&
            inLocalPort (q.2.getD 0 (0, false, 0)).2.1 (q.2.getD 0 (0, false, 0)).2.2 q.1.2.1 &&
            inLocalPort (q.2.getD 0 (0, false, 0)).2.1 (q.2.getD 0 (0, false, 0)).2.2 q.1.2.2))
      (encPair (encPair encUnary (encPair encUnary encUnary)) encAnnClause) encBool := by
    let encQ := encPair (encPair encUnary (encPair encUnary encUnary)) encAnnClause
    have hlen1 : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × List (ℕ × Bool × ℕ) =>
        decide (q.2.length = 1)) encQ encBool :=
      unary_eq' ((ComputableInPolyTime.length (enc := encAnnLit)).comp (snd _ _)) (const 1)
    have hl0 : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × List (ℕ × Bool × ℕ) =>
        q.2.getD 0 (0, false, 0)) encQ encAnnLit :=
      (ComputableInPolyTime.listGetD (0, false, 0)).comp ((snd _ _).prod (const 0))
    have hv := unary_beq' ((fst _ _).comp hl0) ((fst _ _).comp (fst _ _))
    have hp1 := cpt_inLocalPort.comp
      (((snd _ _).comp hl0).prod ((fst _ _).comp ((snd _ _).comp (fst _ _))))
    have hp2 := cpt_inLocalPort.comp
      (((snd _ _).comp hl0).prod ((snd _ _).comp ((snd _ _).comp (fst _ _))))
    exact bool_and.comp (hlen1.prod (bool_and.comp ((bool_and.comp (hv.prod hp1)).prod hp2)))
  have hpar : ComputableInPolyTime
      (fun p : (List (List (ℕ × Bool × ℕ)) × ℕ) × (ℕ × ℕ) => (p.1.2, p.2))
      encP (encPair encUnary (encPair encUnary encUnary)) :=
    ((snd _ _).comp (fst _ _)).prod (snd _ _)
  have hcl : ComputableInPolyTime
      (fun p : (List (List (ℕ × Bool × ℕ)) × ℕ) × (ℕ × ℕ) => p.1.1) encP encAnnCNF :=
    (fst _ _).comp (fst _ _)
  refine (ComputableInPolyTime.anyWith htest hpar hcl).of_enc_eq fun p => ?_
  congr 1
  apply List.any_congr rfl
  intro c
  rcases c with _ | ⟨l, _ | ⟨l', t⟩⟩ <;> simp

private theorem cpt_varTorusEdges :
    ComputableInPolyTime (fun p : List (List (ℕ × Bool × ℕ)) × ℕ => varTorusEdges p.1 p.2)
      (encPair encAnnCNF encUnary) (encList (encPair encNat encNat)) := by
  have hfilt : ComputableInPolyTime
      (fun p : List (List (ℕ × Bool × ℕ)) × ℕ =>
        torusEdgePairs.filter fun e => !isDeletedUnitEdge p.1 p.2 e.1 e.2)
      (encPair encAnnCNF encUnary) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.filterWithInput (const torusEdgePairs)
      (bool_not.comp cpt_isDeletedUnitEdge)
  refine (ComputableInPolyTime.mapWithInput hfilt ?_).of_enc_eq fun _ => rfl
  let encQ := encPair (encPair encAnnCNF encUnary) (encPair encUnary encUnary)
  have h54v : ComputableInPolyTime
      (fun q : (List (List (ℕ × Bool × ℕ)) × ℕ) × (ℕ × ℕ) => 54 * q.1.2) encQ encUnary :=
    unary_mul' (const 54) ((snd _ _).comp (fst _ _))
  have h1 := unary_to_binary.comp (unary_add' h54v ((fst _ _).comp (snd _ _)))
  have h2 := unary_to_binary.comp (unary_add' h54v ((snd _ _).comp (snd _ _)))
  exact h1.prod h2

private abbrev encAuxArgs :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

private theorem cpt_auxVertMap :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        auxVertMap p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair encAuxArgs encUnary) encNat := by
  let encP := encPair encAuxArgs encUnary
  have hp0 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hr0 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1.2.1) encP encUnary :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hr1 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1.2.2.1) encP encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hr2 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1.2.2.2.1)
      encP encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))
  have hbase : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1.2.2.2.2)
      encP encUnary :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2) encP encUnary := snd _ _
  have b6 := ComputableInPolyTime.ite (unary_beq' hi (const 10)) hr2 (unary_add' hbase hi)
  have b5 := ComputableInPolyTime.ite (unary_beq' hi (const 4)) hr1 b6
  have b4 := ComputableInPolyTime.ite (unary_beq' hi (const 3)) hr0 b5
  have b3 := ComputableInPolyTime.ite (unary_beq' hi (const 7)) (unary_add' hbase (const 55)) b4
  have b2 := ComputableInPolyTime.ite (unary_beq' hi (const 6)) (unary_add' hbase (const 54)) b3
  have b1 := ComputableInPolyTime.ite (unary_beq' hi (const 0)) hp0 b2
  exact (unary_to_binary.comp b1).of_enc_eq fun _ => rfl

private abbrev encK9Args :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)

private theorem cpt_k9VertMap :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) =>
        k9VertMap q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1.1 q.1.2.1.2.1 q.1.2.1.2.2 q.1.2.2 q.2)
      (encPair encK9Args encUnary) encNat := by
  let encQ := encPair encK9Args encUnary
  have hp0 : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.1.1.1)
      encQ encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hp1 : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.1.1.2.1)
      encQ encUnary := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hp2 : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.1.1.2.2)
      encQ encUnary := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hq0 : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.1.2.1.1)
      encQ encUnary := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hq1 : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.1.2.1.2.1)
      encQ encUnary := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _))))
  have hq2 : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.1.2.1.2.2)
      encQ encUnary := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _))))
  have hbase : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.1.2.2)
      encQ encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hi : ComputableInPolyTime (fun q : (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ) => q.2)
      encQ encUnary := snd _ _
  have b7 := ComputableInPolyTime.ite (unary_beq' hi (const 7))
    (unary_add' hbase (const 55)) (unary_add' hbase (const 56))
  have b6 := ComputableInPolyTime.ite (unary_beq' hi (const 6)) (unary_add' hbase (const 54)) b7
  have b5 := ComputableInPolyTime.ite (unary_beq' hi (const 5)) hq2 b6
  have b4 := ComputableInPolyTime.ite (unary_beq' hi (const 4)) hq1 b5
  have b3 := ComputableInPolyTime.ite (unary_beq' hi (const 3)) hq0 b4
  have b2 := ComputableInPolyTime.ite (unary_beq' hi (const 2)) hp2 b3
  have b1 := ComputableInPolyTime.ite (unary_beq' hi (const 1)) hp1 b2
  have b0 := ComputableInPolyTime.ite (unary_beq' hi (const 0)) hp0 b1
  refine (unary_to_binary.comp b0).of_enc_eq fun q => ?_
  rcases q with ⟨⟨⟨p0, p1, p2⟩, ⟨q3, q4, q5⟩, base⟩, i⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

private theorem cpt_clauseGadgetEdges :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × Bool × ℕ) => clauseGadgetEdges p.1 p.2)
      (encPair encUnary encAnnClause) (encList (encPair encNat encNat)) := by
  let encP := encPair encUnary encAnnClause
  have hlen : ComputableInPolyTime (fun p : ℕ × List (ℕ × Bool × ℕ) => p.2.length)
      encP encUnary := (ComputableInPolyTime.length (enc := encAnnLit)).comp (snd _ _)
  have hl0 : ComputableInPolyTime (fun p : ℕ × List (ℕ × Bool × ℕ) => p.2.getD 0 (0, false, 0))
      encP encAnnLit :=
        (ComputableInPolyTime.listGetD (0, false, 0)).comp ((snd _ _).prod (const 0))
  have hl1 : ComputableInPolyTime (fun p : ℕ × List (ℕ × Bool × ℕ) => p.2.getD 1 (0, false, 0))
      encP encAnnLit :=
        (ComputableInPolyTime.listGetD (0, false, 0)).comp ((snd _ _).prod (const 1))
  have hl2 : ComputableInPolyTime (fun p : ℕ × List (ℕ × Bool × ℕ) => p.2.getD 2 (0, false, 0))
      encP encAnnLit :=
        (ComputableInPolyTime.listGetD (0, false, 0)).comp ((snd _ _).prod (const 2))
  have hp := cpt_portVertsNat.comp hl0
  have hq := cpt_portVertsNat.comp hl1
  have hr := cpt_portVertsNat.comp hl2
  have hp0 := unary_to_binary.comp ((fst _ _).comp hp)
  have hp1 := unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp hp))
  have hp2 := unary_to_binary.comp ((snd _ _).comp ((snd _ _).comp hp))
  have hq0 := unary_to_binary.comp ((fst _ _).comp hq)
  have hq1 := unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp hq))
  have hq2 := unary_to_binary.comp ((snd _ _).comp ((snd _ _).comp hq))
  let encE := encPair encNat encNat
  have hc2 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × Bool × ℕ) =>
        let l₀ := p.2.getD 0 (0, false, 0)
        let l₁ := p.2.getD 1 (0, false, 0)
        let pv := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let qv := portVertsNat l₁.1 l₁.2.1 l₁.2.2
        [(pv.1, qv.1), (qv.1, pv.2.1), (pv.2.1, qv.2.1),
         (qv.2.1, pv.2.2), (pv.2.2, qv.2.2), (qv.2.2, pv.1)])
      encP (encList encE) := by
    have e6 := (ComputableInPolyTime.cons encE).comp ((hq2.prod hp0).prod (const []))
    have e5 := (ComputableInPolyTime.cons encE).comp ((hp2.prod hq2).prod e6)
    have e4 := (ComputableInPolyTime.cons encE).comp ((hq1.prod hp2).prod e5)
    have e3 := (ComputableInPolyTime.cons encE).comp ((hp1.prod hq1).prod e4)
    have e2 := (ComputableInPolyTime.cons encE).comp ((hq0.prod hp1).prod e3)
    exact ((ComputableInPolyTime.cons encE).comp ((hp0.prod hq0).prod e2)).of_enc_eq fun _ => rfl
  have hauxArgs : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × Bool × ℕ) =>
        let l₀ := p.2.getD 0 (0, false, 0)
        let l₂ := p.2.getD 2 (0, false, 0)
        let pv := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let rv := portVertsNat l₂.1 l₂.2.1 l₂.2.2
        (pv.1, rv.1, rv.2.1, rv.2.2, p.1))
      encP encAuxArgs :=
    (((fst _ _).comp hp).prod (((fst _ _).comp hr).prod
      (((fst _ _).comp ((snd _ _).comp hr)).prod
        (((snd _ _).comp ((snd _ _).comp hr)).prod (fst _ _))))).of_enc_eq fun _ => rfl
  have hauxE : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × Bool × ℕ) =>
        let l₀ := p.2.getD 0 (0, false, 0)
        let l₂ := p.2.getD 2 (0, false, 0)
        let pv := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let rv := portVertsNat l₂.1 l₂.2.1 l₂.2.2
        torusEdgePairs.map fun e =>
          (auxVertMap pv.1 rv.1 rv.2.1 rv.2.2 p.1 e.1,
           auxVertMap pv.1 rv.1 rv.2.1 rv.2.2 p.1 e.2))
      encP (encList encE) := by
    have hte : ComputableInPolyTime (fun _ : ℕ × List (ℕ × Bool × ℕ) => torusEdgePairs)
        encP (encList (encPair encUnary encUnary)) := const torusEdgePairs
    refine (ComputableInPolyTime.mapWithInput hte ?_).of_enc_eq fun _ => rfl
    have h1 := cpt_auxVertMap.comp
      ((hauxArgs.comp (fst encP (encPair encUnary encUnary))).prod
        ((fst encUnary encUnary).comp (snd encP (encPair encUnary encUnary))))
    have h2 := cpt_auxVertMap.comp
      ((hauxArgs.comp (fst encP (encPair encUnary encUnary))).prod
        ((snd encUnary encUnary).comp (snd encP (encPair encUnary encUnary))))
    exact h1.prod h2
  have hk9Args : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × Bool × ℕ) =>
        let l₀ := p.2.getD 0 (0, false, 0)
        let l₁ := p.2.getD 1 (0, false, 0)
        (portVertsNat l₀.1 l₀.2.1 l₀.2.2, portVertsNat l₁.1 l₁.2.1 l₁.2.2, p.1))
      encP encK9Args := (hp.prod (hq.prod (fst _ _))).of_enc_eq fun _ => rfl
  have hk9E : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × Bool × ℕ) =>
        let l₀ := p.2.getD 0 (0, false, 0)
        let l₁ := p.2.getD 1 (0, false, 0)
        let pv := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let qv := portVertsNat l₁.1 l₁.2.1 l₁.2.2
        k9NonPortEdgePairs.map fun e =>
          (k9VertMap pv.1 pv.2.1 pv.2.2 qv.1 qv.2.1 qv.2.2 p.1 e.1,
           k9VertMap pv.1 pv.2.1 pv.2.2 qv.1 qv.2.1 qv.2.2 p.1 e.2))
      encP (encList encE) := by
    have hk9c : ComputableInPolyTime (fun _ : ℕ × List (ℕ × Bool × ℕ) => k9NonPortEdgePairs)
        encP (encList (encPair encUnary encUnary)) := const k9NonPortEdgePairs
    refine (ComputableInPolyTime.mapWithInput hk9c ?_).of_enc_eq fun _ => rfl
    have h1 := cpt_k9VertMap.comp
      ((hk9Args.comp (fst encP (encPair encUnary encUnary))).prod
        ((fst encUnary encUnary).comp (snd encP (encPair encUnary encUnary))))
    have h2 := cpt_k9VertMap.comp
      ((hk9Args.comp (fst encP (encPair encUnary encUnary))).prod
        ((snd encUnary encUnary).comp (snd encP (encPair encUnary encUnary))))
    exact h1.prod h2
  have hc3 := listAppend' hauxE hk9E
  have hite := ComputableInPolyTime.ite (unary_eq' hlen (const 2)) hc2
    (ComputableInPolyTime.ite (unary_eq' hlen (const 3)) hc3 (const []))
  refine hite.of_enc_eq fun p => ?_
  rcases p with ⟨base, c⟩
  rcases c with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, t⟩⟩⟩⟩ <;> simp [clauseGadgetEdges_def, encE]

/-! ### Step 3: Full Holyer Reduction and Headline NP-Completeness Theorems -/

private theorem cpt_buildHolyerGraph :
    ComputableInPolyTime (fun p : ℕ × List (List (ℕ × Bool × ℕ)) => buildHolyerGraph p.1 p.2)
      (encPair encUnary encAnnCNF) encGraph := by
  let encP := encPair encUnary encAnnCNF
  have hM : ComputableInPolyTime (fun p : ℕ × List (List (ℕ × Bool × ℕ)) => p.2.length)
      encP encUnary := (ComputableInPolyTime.length (enc := encAnnClause)).comp (snd _ _)
  have hVcnt := unary_add' (unary_mul' (const 54) (fst _ _)) (unary_mul' (const 57) hM)
  have hVs : ComputableInPolyTime
      (fun p : ℕ × List (List (ℕ × Bool × ℕ)) => List.range (54 * p.1 + 57 * p.2.length))
      encP (encList encNat) :=
    ((ComputableInPolyTime.map unary_to_binary).comp (unary_range' hVcnt)).of_enc_eq fun p => by
      simp
  have hVarE : ComputableInPolyTime
      (fun p : ℕ × List (List (ℕ × Bool × ℕ)) =>
        (List.range p.1).flatMap fun v => varTorusEdges p.2 v)
      encP (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput (unary_range' (fst _ _))
      (cpt_varTorusEdges.comp (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  have hClE : ComputableInPolyTime
      (fun p : ℕ × List (List (ℕ × Bool × ℕ)) =>
        (List.range p.2.length).flatMap fun j =>
          clauseGadgetEdges (54 * p.1 + 57 * j) (p.2.getD j []))
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (unary_range' hM) ?_
    let encQ := encPair encP encUnary
    have hbase : ComputableInPolyTime
        (fun q : (ℕ × List (List (ℕ × Bool × ℕ))) × ℕ => 54 * q.1.1 + 57 * q.2) encQ encUnary :=
      unary_add' (unary_mul' (const 54) ((fst encUnary encAnnCNF).comp (fst encP encUnary)))
        (unary_mul' (const 57) (snd encP encUnary))
    have hcj : ComputableInPolyTime
        (fun q : (ℕ × List (List (ℕ × Bool × ℕ))) × ℕ => q.1.2.getD q.2 [])
        encQ encAnnClause :=
      (ComputableInPolyTime.listGetD ([] : List (ℕ × Bool × ℕ))).comp
        (((snd _ _).comp (fst _ _)).prod (snd _ _))
    exact cpt_clauseGadgetEdges.comp (hbase.prod hcj)
  have hEs := listAppend' hVarE hClE
  exact (encGraph_mk_polyTime hVs hEs).of_enc_eq fun _ => rfl

/-- The Holyer reduction `threeSATThreeToK3EdgePart` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATThreeToK3EdgePart :
    ComputableInPolyTime threeSATThreeToK3EdgePart encCNF encGraph := by
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ => (simplifyCNF φ).any List.isEmpty)
      encCNF encBool := by
    have htest : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.isEmpty)
        (encPair encCNF encUClause) encBool :=
      (unary_eq' ((ComputableInPolyTime.length (enc := encULit)).comp (snd encCNF encUClause))
        (const 0)).of_enc_eq fun p => by rcases p with ⟨_, c⟩; cases c <;> rfl
    exact ComputableInPolyTime.anyWith htest id' cpt_simplifyCNF
  have hcond : ComputableInPolyTime
      (fun φ : CNF ℕ => !isThreeSATThreeGuard φ || (simplifyCNF φ).any List.isEmpty)
      encCNF encBool :=
    bool_or.comp ((bool_not.comp cpt_isThreeSATThreeGuard).prod hemp)
  have hN : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    CNF.computableInPolyTime_vars_length (encV := encNat) id'
  have hann : ComputableInPolyTime (fun φ : CNF ℕ => annotateCNF (simplifyCNF φ))
      encCNF encAnnCNF := cpt_annotateCNF.comp cpt_simplifyCNF
  have hmain := cpt_buildHolyerGraph.comp (hN.prod hann)
  exact (ComputableInPolyTime.ite hcond (const graphK2) hmain).of_enc_eq fun _ => rfl

/-- `ThreeSATThree` polynomial-time reduces to `TriangleEdgePartition` (Holyer 1981). -/
theorem polyTimeReducible_ThreeSATThree_TriangleEdgePartition :
    PolyTimeReducible encCNF encGraph ThreeSATThree TriangleEdgePartition :=
  ⟨threeSATThreeToK3EdgePart, computableInPolyTime_threeSATThreeToK3EdgePart,
    fun φ => (mem_triangleEdgePartition_threeSATThreeToK3EdgePart_iff φ).symm⟩

/-- `TriangleEdgePartition` (Partition into Triangles) is NP-hard (Holyer 1981). -/
theorem triangleEdgePartition_npHard :
    NPHard encGraph TriangleEdgePartition :=
  fun _ encA A hA =>
    (ThreeSATThree_npHard encA A hA).trans polyTimeReducible_ThreeSATThree_TriangleEdgePartition

/-- **Theorem `\ref{NP-hard UCIVS}` (`arXiv:2404.10023`, §3)**:
`Uniform Cluster Inclusive Vertex Splitting` (`UCIVS`) is NP-complete. -/
theorem ucivs_npComplete :
    NPComplete encGraphParam UCIVS :=
  ⟨UCIVS_mem_NP, fun _ encA A hA =>
    (triangleEdgePartition_npHard encA A hA).trans polyTimeReducible_TriangleEdgePartition_UCIVS⟩

/-- **Corollary `\ref{NP-hard UCEVS}` (`arXiv:2404.10023`, §3)**:
`Uniform Cluster Exclusive Vertex Splitting` (`UCEVS`) is NP-complete. -/
theorem ucevs_npComplete :
    NPComplete encGraphParam UCEVS :=
  ⟨UCEVS_mem_NP, fun _ encA A hA =>
    (triangleEdgePartition_npHard encA A hA).trans polyTimeReducible_TriangleEdgePartition_UCEVS⟩

end Papers.arxiv_2404_10023
