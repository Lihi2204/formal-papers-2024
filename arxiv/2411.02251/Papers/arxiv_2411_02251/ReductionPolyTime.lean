module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02251.Reduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-!
# Polynomial-Time Computability of the $(c, r)$-Tree Parks Reduction

Proves that `reduceExactThreeSAT c r : CNF ℕ → ParksInstance` is computable in polynomial time
under `encCNF` and `encParksInstance` for every fixed pair `(c, r)`.

## Main results

- `Papers.arxiv_2411_02251.computableInPolyTime_reduceExactThreeSAT`: polynomial-time
  computability of `reduceExactThreeSAT c r`.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-Time Computability of `reduceExactThreeSAT` -/

private lemma computableInPolyTime_firstVars :
    ComputableInPolyTime firstVars (encList encNat) (encList encNat) := by
  change ComputableInPolyTime (fun l ↦ firstVars l) _ _
  simp only [firstVars_eq]
  have hzip : ComputableInPolyTime (fun l : List ℕ ↦ l.zipIdx)
      (encList encNat) (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.zipIdx encNat
  have hfilt : ComputableInPolyTime
      (fun l : List ℕ ↦ l.zipIdx.filter fun p ↦ decide (l.idxOf p.1 = p.2))
      (encList encNat) (encList (encPair encNat encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    have hidx : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) ↦ q.1.idxOf q.2.1)
        (encPair (encList encNat) (encPair encNat encUnary)) encUnary :=
      ComputableInPolyTime.idxOfWithInput (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.decide_eq' hidx (by fun_prop)
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encUnary)).comp hfilt

private lemma computableInPolyTime_vars :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars) encCNF (encList encNat) :=
  Cslib.Complexity.SAT.computableInPolyTime_vars

private lemma computableInPolyTime_varList :
    ComputableInPolyTime varList encCNF (encList encNat) :=
  computableInPolyTime_firstVars.comp computableInPolyTime_vars

private lemma computableInPolyTime_varCount :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ varCount p.1 p.2)
      (encPair encCNF encNat) encUnary := by
  simp only [varCount_eq]
  exact ComputableInPolyTime.countWithInput
    (computableInPolyTime_vars.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

private lemma computableInPolyTime_sum_unary :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encList encUnary) (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encBool) (par := fun _ ↦ false) (list := id) (init := fun _ ↦ 0)
    (step := fun _ acc x ↦ acc + x)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
    (growth := fun l ↦ (encList encUnary l).length)
    (ComputableInPolyTime.id'.polyBounded_length)
    (fun l acc x hx ↦ by
      have hxle : (encUnary x).length ≤ (encList encUnary l).length :=
        SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) l x hx
      simp only [encUnary_apply, List.length_replicate] at hxle ⊢
      omega)
  convert h using 1
  funext l
  have aux : ∀ (l : List ℕ) (a : ℕ), l.foldl (· + ·) a = a + l.sum := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [ih]; omega
  simpa using (aux l 0).symm

private lemma computableInPolyTime_gateBlockStart :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ gateBlockStart p.1 p.2)
      (encPair encCNF encUnary) encUnary := by
  simp only [gateBlockStart_eq]
  have htake : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (varList p.1).take p.2)
      (encPair encCNF encUnary) (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_varList.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hmap : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ ((varList p.1).take p.2).map fun v ↦ varCount p.1 v + 2)
      (encPair encCNF encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput htake ?_
    have hvc : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ varCount q.1.1 q.2)
        (encPair (encPair encCNF encUnary) encNat) encUnary :=
      computableInPolyTime_varCount.comp
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.unary_add' hvc (ComputableInPolyTime.const 2)
  exact computableInPolyTime_sum_unary.comp hmap

private def sortSwap (p : (ℕ × Bool) × (ℕ × Bool)) : (ℕ × Bool) × (ℕ × Bool) :=
  if decide (p.1.1 ≤ p.2.1) = true then p else (p.2, p.1)

private def sortStep1 (t : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    ((ℕ × Bool) × (ℕ × Bool)) × (ℕ × Bool) :=
  (sortSwap (t.1, t.2.1), t.2.2)

private def sortStep2 (s : ((ℕ × Bool) × (ℕ × Bool)) × (ℕ × Bool)) :
    (ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)) :=
  (s.1.1, sortSwap (s.1.2, s.2))

private def sortReassoc (u : ((ℕ × Bool) × (ℕ × Bool)) × (ℕ × Bool)) :
    (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) :=
  (u.1.1, u.1.2, u.2)

private lemma computableInPolyTime_sortSwap :
    ComputableInPolyTime sortSwap
      (encPair (encPair encUnary encBool) (encPair encUnary encBool))
      (encPair (encPair encUnary encBool) (encPair encUnary encBool)) := by
  let encE := encPair encUnary encBool
  unfold sortSwap
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.fst encUnary encBool).comp
        (ComputableInPolyTime.fst encE encE)).prod
        ((ComputableInPolyTime.fst encUnary encBool).comp
          (ComputableInPolyTime.snd encE encE))))
    ComputableInPolyTime.id'
    ((ComputableInPolyTime.snd encE encE).prod (ComputableInPolyTime.fst encE encE))

private lemma computableInPolyTime_sortStep1 :
    ComputableInPolyTime sortStep1
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool)))
      (encPair (encPair (encPair encUnary encBool) (encPair encUnary encBool))
        (encPair encUnary encBool)) := by
  let encE := encPair encUnary encBool
  let encP := encPair encE encE
  exact (computableInPolyTime_sortSwap.comp ((ComputableInPolyTime.fst encE encP).prod
    ((ComputableInPolyTime.fst encE encE).comp (ComputableInPolyTime.snd encE encP)))).prod
    ((ComputableInPolyTime.snd encE encE).comp (ComputableInPolyTime.snd encE encP))

private lemma computableInPolyTime_sortStep2 :
    ComputableInPolyTime sortStep2
      (encPair (encPair (encPair encUnary encBool) (encPair encUnary encBool))
        (encPair encUnary encBool))
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by
  let encE := encPair encUnary encBool
  let encP := encPair encE encE
  exact ((ComputableInPolyTime.fst encE encE).comp (ComputableInPolyTime.fst encP encE)).prod
    (computableInPolyTime_sortSwap.comp (((ComputableInPolyTime.snd encE encE).comp
      (ComputableInPolyTime.fst encP encE)).prod (ComputableInPolyTime.snd encP encE)))

private lemma computableInPolyTime_sortReassoc :
    ComputableInPolyTime sortReassoc
      (encPair (encPair (encPair encUnary encBool) (encPair encUnary encBool))
        (encPair encUnary encBool))
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by
  let encE := encPair encUnary encBool
  let encP := encPair encE encE
  exact ((ComputableInPolyTime.fst encE encE).comp (ComputableInPolyTime.fst encP encE)).prod
    (((ComputableInPolyTime.snd encE encE).comp (ComputableInPolyTime.fst encP encE)).prod
      (ComputableInPolyTime.snd encP encE))

private lemma computableInPolyTime_sortTriple :
    ComputableInPolyTime
      (fun t : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) ↦ sortTriple t.1 t.2.1 t.2.2)
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool)))
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by
  have heq : (fun t : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) ↦ sortTriple t.1 t.2.1 t.2.2) =
      sortReassoc ∘ sortStep1 ∘ sortStep2 ∘ sortStep1 := by
    funext ⟨a, b, d⟩
    change sortTriple a b d = sortReassoc (sortStep1 (sortStep2 (sortStep1 (a, b, d))))
    rw [sortTriple_eq]
    generalize hxy : (if a.1 ≤ b.1 then (a, b) else (b, a)) = xy
    have hs1 : sortStep1 (a, b, d) = (xy, d) := by simp [sortStep1, sortSwap, ← hxy]
    rw [hs1]
    generalize hyz : (if xy.2.1 ≤ d.1 then (xy.2, d) else (d, xy.2)) = yz
    have hs2 : sortStep2 (xy, d) = (xy.1, yz) := by simp [sortStep2, sortSwap, ← hyz]
    rw [hs2]
    simp [sortReassoc, sortStep1, sortSwap, hyz]
  rw [heq]
  exact computableInPolyTime_sortReassoc.comp
    (computableInPolyTime_sortStep1.comp
      (computableInPolyTime_sortStep2.comp computableInPolyTime_sortStep1))

private lemma computableInPolyTime_occBlock (t : ℕ) :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ occBlock p.1 p.2 t)
      (encPair encCNF encUnary) encUnary := by
  simp only [occBlock_eq]
  have hcl : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.getD p.2 [])
      (encPair encCNF encUnary) (encList (encPair encNat encBool)) :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst encCNF encUnary)
      (ComputableInPolyTime.snd encCNF encUnary) []
  have hlit : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (p.1.getD p.2 []).getD t (0, false))
      (encPair encCNF encUnary) (encPair encNat encBool) :=
    ComputableInPolyTime.listGetDWithInput hcl (ComputableInPolyTime.const t) (0, false)
  have hv : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ ((p.1.getD p.2 []).getD t (0, false)).1)
      (encPair encCNF encUnary) encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp hlit
  have hvi : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ (varList p.1).idxOf ((p.1.getD p.2 []).getD t (0, false)).1)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.idxOfWithInput
      (computableInPolyTime_varList.comp (ComputableInPolyTime.fst encCNF encUnary)) hv
  have htake : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.vars.take (3 * p.2 + t))
      (encPair encCNF encUnary) (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_vars.comp (ComputableInPolyTime.fst encCNF encUnary))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
          (ComputableInPolyTime.snd encCNF encUnary))
        (ComputableInPolyTime.const t))
  have hk : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ (p.1.vars.take (3 * p.2 + t)).count
        ((p.1.getD p.2 []).getD t (0, false)).1)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.countWithInput htake hv
  have hgbs : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ gateBlockStart p.1
        ((varList p.1).idxOf ((p.1.getD p.2 []).getD t (0, false)).1))
      (encPair encCNF encUnary) encUnary :=
    computableInPolyTime_gateBlockStart.comp ((ComputableInPolyTime.fst encCNF encUnary).prod hvi)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hgbs (ComputableInPolyTime.const 1)) hk

private lemma computableInPolyTime_clauseSpec :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ clauseSpec p.1 p.2)
      (encPair encCNF encUnary)
      (encPair (encPair encUnary encBool)
        (encPair (encPair encUnary encBool) (encPair encUnary encBool))) := by
  have hpol (t : ℕ) : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ ((p.1.getD p.2 []).getD t (0, false)).2)
      (encPair encCNF encUnary) encBool := by
    have hcl : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.getD p.2 [])
        (encPair encCNF encUnary) (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst encCNF encUnary)
        (ComputableInPolyTime.snd encCNF encUnary) []
    exact (ComputableInPolyTime.snd encNat encBool).comp
      (ComputableInPolyTime.listGetDWithInput hcl (ComputableInPolyTime.const t) (0, false))
  have htri := ((computableInPolyTime_occBlock 0).prod (hpol 0)).prod
    (((computableInPolyTime_occBlock 1).prod (hpol 1)).prod
      ((computableInPolyTime_occBlock 2).prod (hpol 2)))
  have heq : (fun p : CNF ℕ × ℕ ↦ clauseSpec p.1 p.2) =
      (fun t : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) ↦ sortTriple t.1 t.2.1 t.2.2) ∘
        fun p ↦ ((occBlock p.1 p.2 0, ((p.1.getD p.2 []).getD 0 (0, false)).2),
          ((occBlock p.1 p.2 1, ((p.1.getD p.2 []).getD 1 (0, false)).2),
           (occBlock p.1 p.2 2, ((p.1.getD p.2 []).getD 2 (0, false)).2))) := rfl
  rw [heq]
  exact computableInPolyTime_sortTriple.comp htri

private lemma computableInPolyTime_interval {γ : Type} {encIn : γ ↪ List Bool} {lo hi : γ → ℕ}
    (hlo : ComputableInPolyTime lo encIn encUnary)
    (hhi : ComputableInPolyTime hi encIn encUnary) :
    ComputableInPolyTime (fun q : γ × ℕ ↦ decide (lo q.1 ≤ q.2 ∧ q.2 < hi q.1))
      (encPair encIn encUnary) encBool := by
  have h := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_le.comp
      ((hlo.comp (ComputableInPolyTime.fst encIn encUnary)).prod
        (ComputableInPolyTime.snd encIn encUnary)))
    (ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.snd encIn encUnary).prod
        (hhi.comp (ComputableInPolyTime.fst encIn encUnary))))
  convert h using 1
  funext q
  simp

private lemma computableInPolyTime_row_pred {γ : Type} {encIn : γ ↪ List Bool}
    {cols : γ → List ℕ} {pred : γ × ℕ → Bool} {val : γ → ℕ}
    (hcols : ComputableInPolyTime cols encIn (encList encUnary))
    (hpred : ComputableInPolyTime pred (encPair encIn encUnary) encBool)
    (hval : ComputableInPolyTime val encIn encUnary) :
    ComputableInPolyTime
      (fun x ↦ (cols x).map fun j ↦ if pred (x, j) then val x else 0)
      encIn (encList encNat) :=
  ComputableInPolyTime.mapWithInput hcols
    (ComputableInPolyTime.ite' hpred
      (ComputableInPolyTime.unary_to_binary.comp
        (hval.comp (ComputableInPolyTime.fst encIn encUnary)))
      (ComputableInPolyTime.const 0))

private lemma computableInPolyTime_row_interval {γ : Type} {encIn : γ ↪ List Bool}
    {cols : γ → List ℕ} {lo hi val : γ → ℕ}
    (hcols : ComputableInPolyTime cols encIn (encList encUnary))
    (hlo : ComputableInPolyTime lo encIn encUnary)
    (hhi : ComputableInPolyTime hi encIn encUnary)
    (hval : ComputableInPolyTime val encIn encUnary) :
    ComputableInPolyTime
      (fun x ↦ (cols x).map fun j ↦ if decide (lo x ≤ j ∧ j < hi x) then val x else 0)
      encIn (encList encNat) :=
  ComputableInPolyTime.mapWithInput hcols
    (ComputableInPolyTime.ite' (computableInPolyTime_interval hlo hhi)
      (ComputableInPolyTime.unary_to_binary.comp
        (hval.comp (ComputableInPolyTime.fst encIn encUnary)))
      (ComputableInPolyTime.const 0))

private lemma computableInPolyTime_row_two_intervals {γ : Type} {encIn : γ ↪ List Bool}
    {cols : γ → List ℕ} {lo1 hi1 val1 lo2 hi2 val2 : γ → ℕ}
    (hcols : ComputableInPolyTime cols encIn (encList encUnary))
    (hlo1 : ComputableInPolyTime lo1 encIn encUnary)
    (hhi1 : ComputableInPolyTime hi1 encIn encUnary)
    (hval1 : ComputableInPolyTime val1 encIn encUnary)
    (hlo2 : ComputableInPolyTime lo2 encIn encUnary)
    (hhi2 : ComputableInPolyTime hi2 encIn encUnary)
    (hval2 : ComputableInPolyTime val2 encIn encUnary) :
    ComputableInPolyTime
      (fun x ↦ (cols x).map fun j ↦
        if decide (lo1 x ≤ j ∧ j < hi1 x) then val1 x
        else if decide (lo2 x ≤ j ∧ j < hi2 x) then val2 x else 0)
      encIn (encList encNat) :=
  ComputableInPolyTime.mapWithInput hcols
    (ComputableInPolyTime.ite' (computableInPolyTime_interval hlo1 hhi1)
      (ComputableInPolyTime.unary_to_binary.comp
        (hval1.comp (ComputableInPolyTime.fst encIn encUnary)))
      (ComputableInPolyTime.ite' (computableInPolyTime_interval hlo2 hhi2)
        (ComputableInPolyTime.unary_to_binary.comp
          (hval2.comp (ComputableInPolyTime.fst encIn encUnary)))
        (ComputableInPolyTime.const 0)))

private lemma computableInPolyTime_inBlock {γ : Type} {encIn : γ ↪ List Bool}
    (r : ℕ) {fb fj : γ → ℕ}
    (hfb : ComputableInPolyTime fb encIn encUnary)
    (hfj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x ↦ inBlock r (fb x) (fj x)) encIn encBool := by
  have h := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r)) hfb).prod hfj))
    (ComputableInPolyTime.unary_lt.comp
      (hfj.prod (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r))
        (ComputableInPolyTime.unary_add' hfb (ComputableInPolyTime.const 1)))))
  convert h using 1
  funext x
  simp [inBlock_eq]

private lemma computableInPolyTime_inTooth {γ : Type} {encIn : γ ↪ List Bool}
    (r : ℕ) {fb fj : γ → ℕ} {fo : γ → Bool}
    (hfb : ComputableInPolyTime fb encIn encUnary)
    (hfo : ComputableInPolyTime fo encIn encBool)
    (hfj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x ↦ inTooth r (fb x) (fo x) (fj x)) encIn encBool := by
  simp only [inTooth_eq]
  refine ComputableInPolyTime.anyWithInput (encA := encUnary)
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range r)) ?_
  have h1 := hfb.comp (ComputableInPolyTime.fst encIn encUnary)
  have h2 := hfo.comp (ComputableInPolyTime.fst encIn encUnary)
  have h3 := hfj.comp (ComputableInPolyTime.fst encIn encUnary)
  have hs := ComputableInPolyTime.snd encIn encUnary
  have hrhs := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r)) h1)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hs))
    (ComputableInPolyTime.ite' h2 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
  exact ComputableInPolyTime.decide_eq' h3 hrhs

private lemma computableInPolyTime_cols (r : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ List.range (4 * r * (3 * φ.length + (varList φ).length + 1)))
      encCNF (encList encUnary) := by
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun φ : CNF ℕ ↦ (varList φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_varList
  exact ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (4 * r))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN) hM)
        (ComputableInPolyTime.const 1)))

private lemma computableInPolyTime_cIFF (r : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 2 * r * (3 * φ.length + 2 * (varList φ).length))
      encCNF encUnary := by
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun φ : CNF ℕ ↦ (varList φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_varList
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r))
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hM))

private lemma computableInPolyTime_band0 (c r : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (List.range (4 * c)).map fun i ↦
          if decide (i = 0) then
            (List.range (4 * r * (3 * φ.length + (varList φ).length + 1))).map (fun _ ↦ 0)
          else (List.range (4 * r * (3 * φ.length + (varList φ).length + 1))).map fun j ↦
            if decide (2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length ≤ j)
            then i else 0)
      encCNF (encList (encList encNat)) := by
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  have hc0 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_cIFF r)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (6 * r)) hN)
  have hcols := computableInPolyTime_cols r
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (4 * c))) ?_
  refine ComputableInPolyTime.ite'
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encCNF encUnary)
      (ComputableInPolyTime.const 0)) ?_ ?_
  · exact ComputableInPolyTime.mapWithInput
      (hcols.comp (ComputableInPolyTime.fst encCNF encUnary)) (ComputableInPolyTime.const 0)
  · refine ComputableInPolyTime.mapWithInput
      (hcols.comp (ComputableInPolyTime.fst encCNF encUnary)) ?_
    have hcond := ComputableInPolyTime.unary_le.comp
      ((hc0.comp ((ComputableInPolyTime.fst encCNF encUnary).comp
        (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))).prod
        (ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary))
    exact ComputableInPolyTime.ite' hcond
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encCNF encUnary).comp
          (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)))
      (ComputableInPolyTime.const 0)

private lemma computableInPolyTime_band1_gcol (r : ℕ) :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ 2 * r * (3 * p.1.length + 2 * (varList p.1).length) + 6 * r * p.2)
      (encPair encCNF encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    ((computableInPolyTime_cIFF r).comp (ComputableInPolyTime.fst encCNF encUnary))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (6 * r))
      (ComputableInPolyTime.snd encCNF encUnary))

private lemma computableInPolyTime_band1_base (c : ℕ) :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 4 * c + 9 * p.2)
      (encPair encCNF encUnary) encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (4 * c))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9)
      (ComputableInPolyTime.snd encCNF encUnary))

private lemma computableInPolyTime_band1_baseAdd (c k : ℕ) :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 4 * c + 9 * p.2 + k)
      (encPair encCNF encUnary) encUnary :=
  ComputableInPolyTime.unary_add' (computableInPolyTime_band1_base c)
    (ComputableInPolyTime.const k)

private lemma computableInPolyTime_band1_gcolAdd (r k : ℕ) :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ 2 * r * (3 * p.1.length + 2 * (varList p.1).length) + 6 * r * p.2 + k)
      (encPair encCNF encUnary) encUnary :=
  ComputableInPolyTime.unary_add' (computableInPolyTime_band1_gcol r)
    (ComputableInPolyTime.const k)

private lemma computableInPolyTime_band1_mul2r (r : ℕ) {f : CNF ℕ × ℕ → ℕ}
    (hf : ComputableInPolyTime f (encPair encCNF encUnary) encUnary) :
    ComputableInPolyTime (fun p ↦ 2 * r * f p) (encPair encCNF encUnary) encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r)) hf

private lemma computableInPolyTime_band1_mul2r1 (r : ℕ) {f : CNF ℕ × ℕ → ℕ}
    (hf : ComputableInPolyTime f (encPair encCNF encUnary) encUnary) :
    ComputableInPolyTime (fun p ↦ 2 * r * (f p + 1)) (encPair encCNF encUnary) encUnary :=
  computableInPolyTime_band1_mul2r r
    (ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1))

private lemma computableInPolyTime_band1_top (c r : ℕ) :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        let spec := clauseSpec p.1 p.2
        let gcol := 2 * r * (3 * p.1.length + 2 * (varList p.1).length) + 6 * r * p.2
        let cols := List.range (4 * r * (3 * p.1.length + (varList p.1).length + 1))
        let baseOR := 4 * c + 9 * p.2
        [ cols.map (fun j ↦ if inBlock r spec.1.1 j || inTooth r spec.2.1.1 (!spec.2.1.2) j
            then baseOR else 0),
          cols.map (fun j ↦ if decide (2 * r * spec.1.1 ≤ j ∧ j < 2 * r * (spec.2.1.1 + 1))
            then baseOR
            else if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1)) then baseOR + 3 else 0),
          cols.map (fun j ↦ if decide (gcol + 2 * r ≤ j ∧ j < gcol + 2 * r + (2 * r - 1))
            then baseOR + 4 else 0) ])
      (encPair encCNF encUnary) (encList (encList encNat)) := by
  let encQ := encPair encCNF encUnary
  have hspec := computableInPolyTime_clauseSpec
  have hb0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encBool).comp (ComputableInPolyTime.fst _ _)).comp hspec
  have hb1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hp1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.1.2) encQ encBool :=
    ((ComputableInPolyTime.snd encUnary encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hcolsQ := (computableInPolyTime_cols r).comp (ComputableInPolyTime.fst encCNF encUnary)
  have hr0 := computableInPolyTime_row_pred hcolsQ
    (ComputableInPolyTime.bool_or'
      (computableInPolyTime_inBlock r (hb0.comp (ComputableInPolyTime.fst encQ encUnary))
        (ComputableInPolyTime.snd encQ encUnary))
      (computableInPolyTime_inTooth r (hb1.comp (ComputableInPolyTime.fst encQ encUnary))
        (ComputableInPolyTime.bool_not.comp (hp1.comp (ComputableInPolyTime.fst encQ encUnary)))
        (ComputableInPolyTime.snd encQ encUnary)))
    (computableInPolyTime_band1_base c)
  have hr1 := computableInPolyTime_row_two_intervals hcolsQ
    (computableInPolyTime_band1_mul2r r hb0) (computableInPolyTime_band1_mul2r1 r hb1)
    (computableInPolyTime_band1_base c) (computableInPolyTime_band1_gcol r)
    (computableInPolyTime_band1_gcolAdd r (2 * r - 1)) (computableInPolyTime_band1_baseAdd c 3)
  have hr2 := computableInPolyTime_row_interval hcolsQ
    (computableInPolyTime_band1_gcolAdd r (2 * r))
    (ComputableInPolyTime.unary_add' (computableInPolyTime_band1_gcolAdd r (2 * r))
      (ComputableInPolyTime.const (2 * r - 1)))
    (computableInPolyTime_band1_baseAdd c 4)
  exact ComputableInPolyTime.cons' hr0 (ComputableInPolyTime.cons' hr1
    (ComputableInPolyTime.cons' hr2 (ComputableInPolyTime.const [])))

private lemma computableInPolyTime_band1_mid (c r : ℕ) :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        let spec := clauseSpec p.1 p.2
        let gcol := 2 * r * (3 * p.1.length + 2 * (varList p.1).length) + 6 * r * p.2
        let cols := List.range (4 * r * (3 * p.1.length + (varList p.1).length + 1))
        let baseOR := 4 * c + 9 * p.2
        [ cols.map (fun j ↦ if inBlock r spec.2.1.1 j || inTooth r spec.2.2.1 (!spec.2.2.2) j
            then baseOR + 1 else 0),
          cols.map (fun j ↦ if decide (2 * r * spec.2.1.1 ≤ j ∧ j < 2 * r * (spec.2.2.1 + 1))
            then baseOR + 1
            else if decide (gcol + 4 * r ≤ j ∧ j < gcol + 4 * r + (2 * r - 1))
            then baseOR + 5 else 0),
          cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r)
            then baseOR + 6 else 0) ])
      (encPair encCNF encUnary) (encList (encList encNat)) := by
  let encQ := encPair encCNF encUnary
  have hspec := computableInPolyTime_clauseSpec
  have hb1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hb2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.2.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encBool).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hp2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.2.2) encQ encBool :=
    ((ComputableInPolyTime.snd encUnary encBool).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hcolsQ := (computableInPolyTime_cols r).comp (ComputableInPolyTime.fst encCNF encUnary)
  have hr3 := computableInPolyTime_row_pred hcolsQ
    (ComputableInPolyTime.bool_or'
      (computableInPolyTime_inBlock r (hb1.comp (ComputableInPolyTime.fst encQ encUnary))
        (ComputableInPolyTime.snd encQ encUnary))
      (computableInPolyTime_inTooth r (hb2.comp (ComputableInPolyTime.fst encQ encUnary))
        (ComputableInPolyTime.bool_not.comp (hp2.comp (ComputableInPolyTime.fst encQ encUnary)))
        (ComputableInPolyTime.snd encQ encUnary)))
    (computableInPolyTime_band1_baseAdd c 1)
  have hr4 := computableInPolyTime_row_two_intervals hcolsQ
    (computableInPolyTime_band1_mul2r r hb1) (computableInPolyTime_band1_mul2r1 r hb2)
    (computableInPolyTime_band1_baseAdd c 1)
    (computableInPolyTime_band1_gcolAdd r (4 * r))
    (ComputableInPolyTime.unary_add' (computableInPolyTime_band1_gcolAdd r (4 * r))
      (ComputableInPolyTime.const (2 * r - 1)))
    (computableInPolyTime_band1_baseAdd c 5)
  have hr5 := computableInPolyTime_row_interval hcolsQ
    (computableInPolyTime_band1_gcolAdd r 1) (computableInPolyTime_band1_gcolAdd r (2 * r))
    (computableInPolyTime_band1_baseAdd c 6)
  exact ComputableInPolyTime.cons' hr3 (ComputableInPolyTime.cons' hr4
    (ComputableInPolyTime.cons' hr5 (ComputableInPolyTime.const [])))

private lemma computableInPolyTime_band1_bot (c r : ℕ) :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        let spec := clauseSpec p.1 p.2
        let gcol := 2 * r * (3 * p.1.length + 2 * (varList p.1).length) + 6 * r * p.2
        let cols := List.range (4 * r * (3 * p.1.length + (varList p.1).length + 1))
        let baseOR := 4 * c + 9 * p.2
        [ cols.map (fun j ↦ if inTooth r spec.1.1 spec.1.2 j ||
            inTooth r spec.2.1.1 spec.2.1.2 j || inTooth r spec.2.2.1 spec.2.2.2 j
            then baseOR + 2 else 0),
          cols.map (fun j ↦ if decide (2 * r * spec.1.1 ≤ j ∧ j < 2 * r * (spec.2.2.1 + 1))
            then baseOR + 2
            else if decide (gcol + 2 * r + 1 ≤ j ∧ j < gcol + 4 * r) then baseOR + 7 else 0),
          cols.map (fun j ↦ if decide (gcol + 4 * r + 1 ≤ j ∧ j < gcol + 6 * r)
            then baseOR + 8 else 0) ])
      (encPair encCNF encUnary) (encList (encList encNat)) := by
  let encQ := encPair encCNF encUnary
  have hspec := computableInPolyTime_clauseSpec
  have hb0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encBool).comp (ComputableInPolyTime.fst _ _)).comp hspec
  have hp0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).1.2) encQ encBool :=
    ((ComputableInPolyTime.snd encUnary encBool).comp (ComputableInPolyTime.fst _ _)).comp hspec
  have hb1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hp1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.1.2) encQ encBool :=
    ((ComputableInPolyTime.snd encUnary encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hb2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.2.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encBool).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hp2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (clauseSpec p.1 p.2).2.2.2) encQ encBool :=
    ((ComputableInPolyTime.snd encUnary encBool).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hspec
  have hcolsQ := (computableInPolyTime_cols r).comp (ComputableInPolyTime.fst encCNF encUnary)
  have hr6 := computableInPolyTime_row_pred hcolsQ
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or'
        (computableInPolyTime_inTooth r (hb0.comp (ComputableInPolyTime.fst encQ encUnary))
          (hp0.comp (ComputableInPolyTime.fst encQ encUnary))
          (ComputableInPolyTime.snd encQ encUnary))
        (computableInPolyTime_inTooth r (hb1.comp (ComputableInPolyTime.fst encQ encUnary))
          (hp1.comp (ComputableInPolyTime.fst encQ encUnary))
          (ComputableInPolyTime.snd encQ encUnary)))
      (computableInPolyTime_inTooth r (hb2.comp (ComputableInPolyTime.fst encQ encUnary))
        (hp2.comp (ComputableInPolyTime.fst encQ encUnary))
        (ComputableInPolyTime.snd encQ encUnary)))
    (computableInPolyTime_band1_baseAdd c 2)
  have hr7 := computableInPolyTime_row_two_intervals hcolsQ
    (computableInPolyTime_band1_mul2r r hb0) (computableInPolyTime_band1_mul2r1 r hb2)
    (computableInPolyTime_band1_baseAdd c 2)
    (ComputableInPolyTime.unary_add' (computableInPolyTime_band1_gcolAdd r (2 * r))
      (ComputableInPolyTime.const 1))
    (computableInPolyTime_band1_gcolAdd r (4 * r)) (computableInPolyTime_band1_baseAdd c 7)
  have hr8 := computableInPolyTime_row_interval hcolsQ
    (ComputableInPolyTime.unary_add' (computableInPolyTime_band1_gcolAdd r (4 * r))
      (ComputableInPolyTime.const 1))
    (computableInPolyTime_band1_gcolAdd r (6 * r)) (computableInPolyTime_band1_baseAdd c 8)
  exact ComputableInPolyTime.cons' hr6 (ComputableInPolyTime.cons' hr7
    (ComputableInPolyTime.cons' hr8 (ComputableInPolyTime.const [])))

private lemma computableInPolyTime_band1 (c r : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (List.range φ.length).flatMap fun q ↦
          buildORGateRows r (4 * r * (3 * φ.length + (varList φ).length + 1))
            (2 * r * (3 * φ.length + 2 * (varList φ).length)) (4 * c + 9 * q) q
            (clauseSpec φ q))
      encCNF (encList (encList encNat)) := by
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
  have hcat := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (computableInPolyTime_band1_top c r)
      (computableInPolyTime_band1_mid c r))
    (computableInPolyTime_band1_bot c r)
  simpa only [buildORGateRows_eq, List.cons_append, List.nil_append] using hcat

private lemma computableInPolyTime_band2 (c r : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (List.range (c - 1)).flatMap fun d ↦
          (List.range φ.length).flatMap fun q ↦
            buildGrayFillerRows r (4 * r * (3 * φ.length + (varList φ).length + 1))
              (2 * r * (3 * φ.length + 2 * (varList φ).length))
              (4 * c + 9 * φ.length + 6 * (d * φ.length + q)) q)
      encCNF (encList (encList encNat)) := by
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (c - 1))) ?_
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp (hN.comp (ComputableInPolyTime.fst encCNF encUnary))) ?_
  simp only [buildGrayFillerRows_eq]
  let encDQ := encPair (encPair encCNF encUnary) encUnary
  have hN' := hN.comp ((ComputableInPolyTime.fst encCNF encUnary).comp
    (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
  have hcolsDQ := (computableInPolyTime_cols r).comp
    ((ComputableInPolyTime.fst encCNF encUnary).comp
      (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
  have hgcolDQ : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ ↦
        2 * r * (3 * p.1.1.length + 2 * (varList p.1.1).length) + 6 * r * p.2)
      encDQ encUnary :=
    ComputableInPolyTime.unary_add'
      ((computableInPolyTime_cIFF r).comp ((ComputableInPolyTime.fst encCNF encUnary).comp
        (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (6 * r))
        (ComputableInPolyTime.snd _ _))
  have hbaseDQ : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ ↦ 4 * c + 9 * p.1.1.length + 6 * (p.1.2 * p.1.1.length + p.2))
      encDQ encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (4 * c))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) hN'))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            ((ComputableInPolyTime.snd encCNF encUnary).comp
              (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)) hN')
          (ComputableInPolyTime.snd _ _)))
  have hgAdd (k : ℕ) := ComputableInPolyTime.unary_add' hgcolDQ (ComputableInPolyTime.const k)
  have hbAdd (k : ℕ) := ComputableInPolyTime.unary_add' hbaseDQ (ComputableInPolyTime.const k)
  have hr0 := computableInPolyTime_row_interval hcolsDQ
    (ComputableInPolyTime.unary_add' (hgAdd (2 * r)) (ComputableInPolyTime.const 1))
    (hgAdd (4 * r)) hbaseDQ
  have hr1 := computableInPolyTime_row_interval hcolsDQ
    (ComputableInPolyTime.unary_add' (hgAdd (4 * r)) (ComputableInPolyTime.const 1))
    (hgAdd (6 * r)) (hbAdd 1)
  have hr2 := computableInPolyTime_row_interval hcolsDQ
    hgcolDQ (hgAdd (2 * r - 1)) (hbAdd 2)
  have hr3 := computableInPolyTime_row_interval hcolsDQ
    (hgAdd (2 * r)) (ComputableInPolyTime.unary_add' (hgAdd (2 * r))
      (ComputableInPolyTime.const (2 * r - 1))) (hbAdd 3)
  have hr4 := computableInPolyTime_row_interval hcolsDQ
    (hgAdd (4 * r)) (ComputableInPolyTime.unary_add' (hgAdd (4 * r))
      (ComputableInPolyTime.const (2 * r - 1))) (hbAdd 4)
  have hr5 := computableInPolyTime_row_interval hcolsDQ
    (hgAdd 1) (hgAdd (2 * r)) (hbAdd 5)
  exact ComputableInPolyTime.cons' hr0 (ComputableInPolyTime.cons' hr1
    (ComputableInPolyTime.cons' hr2 (ComputableInPolyTime.cons' hr3
      (ComputableInPolyTime.cons' hr4 (ComputableInPolyTime.cons' hr5
        (ComputableInPolyTime.const []))))))

private lemma computableInPolyTime_iffBaseRow (c : ℕ) :
    ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦ iffBaseRow c p.1 p.2.2)
      (encPair encCNF (encPair encNat encUnary)) encUnary := by
  let encV := encPair encCNF (encPair encNat encUnary)
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
  simp only [iffBaseRow_eq, iffGateRowCount_eq]
  have htake : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦ (varList p.1).take p.2.2) encV (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_varList.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hmap : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦
        ((varList p.1).take p.2.2).map fun v ↦
          (varCount p.1 v + 4) + (c - 1) * (2 * (varCount p.1 v + 2)))
      encV (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput htake ?_
    have hvc : ComputableInPolyTime
        (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ ↦ varCount q.1.1 q.2)
        (encPair encV encNat) encUnary :=
      computableInPolyTime_varCount.comp
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hvc (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (c - 1))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.unary_add' hvc (ComputableInPolyTime.const 2))))
  have hsum := computableInPolyTime_sum_unary.comp hmap
  have hNv := hN.comp (ComputableInPolyTime.fst encCNF (encPair encNat encUnary))
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (4 * c))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) hNv))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (6 * (c - 1))) hNv))
    hsum

private lemma computableInPolyTime_band3_core (c r : ℕ) :
    ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦
        let gcol := 2 * r * gateBlockStart p.1 p.2.2
        let cols := List.range (4 * r * (3 * p.1.length + (varList p.1).length + 1))
        let a := varCount p.1 p.2.1
        let baseIFF := iffBaseRow c p.1 p.2.2
        [ cols.map (fun j ↦ if decide (j = gcol + (2 * r - 1)) then baseIFF
            else if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
            then baseIFF + 1 else 0),
          cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseIFF
            else if decide (j = gcol + 2 * r * (a + 2) - 1) then baseIFF + 1 else 0) ] ++
        ((List.range a).map fun t ↦
          cols.map (fun j ↦ if decide (gcol + 2 * r * (t + 1) ≤ j ∧ j < gcol + 2 * r * (t + 2))
            then baseIFF + 2 + t else 0)) ++
        [ cols.map (fun j ↦ if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
            then baseIFF + a + 2 else 0),
          cols.map (fun j ↦ if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1))
            then baseIFF + a + 3 else 0) ])
      (encPair encCNF (encPair encNat encUnary)) (encList (encList encNat)) := by
  let encV := encPair encCNF (encPair encNat encUnary)
  have hbsV := computableInPolyTime_gateBlockStart.comp
    ((ComputableInPolyTime.fst encCNF (encPair encNat encUnary)).prod
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
  have haV := computableInPolyTime_varCount.comp
    ((ComputableInPolyTime.fst encCNF (encPair encNat encUnary)).prod
      ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
  have hbaseV := computableInPolyTime_iffBaseRow c
  have hcolsV := (computableInPolyTime_cols r).comp
    (ComputableInPolyTime.fst encCNF (encPair encNat encUnary))
  have hgcolV := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r)) hbsV
  have hgAdd (k : ℕ) := ComputableInPolyTime.unary_add' hgcolV (ComputableInPolyTime.const k)
  have haAdd (k : ℕ) := ComputableInPolyTime.unary_add' haV (ComputableInPolyTime.const k)
  have h2ra1 := ComputableInPolyTime.unary_add' hgcolV
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r)) (haAdd 1))
  have h2ra2 := ComputableInPolyTime.unary_add' hgcolV
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r)) (haAdd 2))
  have hbase1 := ComputableInPolyTime.unary_add' hbaseV (ComputableInPolyTime.const 1)
  have hr0 : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦
        (List.range (4 * r * (3 * p.1.length + (varList p.1).length + 1))).map fun j ↦
          if decide (j = 2 * r * gateBlockStart p.1 p.2.2 + (2 * r - 1)) then iffBaseRow c p.1 p.2.2
          else if decide (2 * r * gateBlockStart p.1 p.2.2 + 2 * r * (varCount p.1 p.2.1 + 1) ≤ j ∧
            j < 2 * r * gateBlockStart p.1 p.2.2 + 2 * r * (varCount p.1 p.2.1 + 2))
          then iffBaseRow c p.1 p.2.2 + 1 else 0) encV (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hcolsV ?_
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encV encUnary)
        ((hgAdd (2 * r - 1)).comp (ComputableInPolyTime.fst encV encUnary)))
      (ComputableInPolyTime.unary_to_binary.comp
        (hbaseV.comp (ComputableInPolyTime.fst encV encUnary)))
      (ComputableInPolyTime.ite' (computableInPolyTime_interval h2ra1 h2ra2)
        (ComputableInPolyTime.unary_to_binary.comp
          (hbase1.comp (ComputableInPolyTime.fst encV encUnary)))
        (ComputableInPolyTime.const 0))
  have hr1 : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦
        (List.range (4 * r * (3 * p.1.length + (varList p.1).length + 1))).map fun j ↦
          if decide (2 * r * gateBlockStart p.1 p.2.2 + 1 ≤ j ∧
            j < 2 * r * gateBlockStart p.1 p.2.2 + 2 * r) then iffBaseRow c p.1 p.2.2
          else if decide (j = 2 * r * gateBlockStart p.1 p.2.2 +
            2 * r * (varCount p.1 p.2.1 + 2) - 1)
          then iffBaseRow c p.1 p.2.2 + 1 else 0) encV (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hcolsV ?_
    exact ComputableInPolyTime.ite' (computableInPolyTime_interval (hgAdd 1) (hgAdd (2 * r)))
      (ComputableInPolyTime.unary_to_binary.comp
        (hbaseV.comp (ComputableInPolyTime.fst encV encUnary)))
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encV encUnary)
          ((ComputableInPolyTime.unary_sub' h2ra2 (ComputableInPolyTime.const 1)).comp
            (ComputableInPolyTime.fst encV encUnary)))
        (ComputableInPolyTime.unary_to_binary.comp
          (hbase1.comp (ComputableInPolyTime.fst encV encUnary)))
        (ComputableInPolyTime.const 0))
  have hvars_r : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) ↦
      (List.range (varCount p.1 p.2.1)).map fun t ↦
        (List.range (4 * r * (3 * p.1.length + (varList p.1).length + 1))).map fun j ↦
          if decide (2 * r * gateBlockStart p.1 p.2.2 + 2 * r * (t + 1) ≤ j ∧
            j < 2 * r * gateBlockStart p.1 p.2.2 + 2 * r * (t + 2))
          then iffBaseRow c p.1 p.2.2 + 2 + t else 0) encV (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp haV) ?_
    have hgT := hgcolV.comp (ComputableInPolyTime.fst encV encUnary)
    have hbT := hbaseV.comp (ComputableInPolyTime.fst encV encUnary)
    have hT := ComputableInPolyTime.snd encV encUnary
    exact computableInPolyTime_row_interval (hcolsV.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_add' hgT
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r))
          (ComputableInPolyTime.unary_add' hT (ComputableInPolyTime.const 1))))
      (ComputableInPolyTime.unary_add' hgT
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r))
          (ComputableInPolyTime.unary_add' hT (ComputableInPolyTime.const 2))))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hbT (ComputableInPolyTime.const 2)) hT)
  have hpurp := computableInPolyTime_row_interval hcolsV h2ra1 h2ra2
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbaseV haV)
      (ComputableInPolyTime.const 2))
  have hbl := computableInPolyTime_row_interval hcolsV hgcolV (hgAdd (2 * r - 1))
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbaseV haV)
      (ComputableInPolyTime.const 3))
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.cons' hr0
        (ComputableInPolyTime.cons' hr1 (ComputableInPolyTime.const [])))
      hvars_r)
    (ComputableInPolyTime.cons' hpurp
      (ComputableInPolyTime.cons' hbl (ComputableInPolyTime.const [])))

private lemma computableInPolyTime_band3 (c r : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        ((varList φ).zipIdx).flatMap fun p ↦
          buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
            (gateBlockStart φ p.2) (varCount φ p.1) (iffBaseRow c φ p.2))
      encCNF (encList (encList encNat)) := by
  refine ComputableInPolyTime.flatMapWithInput
    ((ComputableInPolyTime.zipIdx encNat).comp computableInPolyTime_varList) ?_
  simp only [buildIFFGateRows_eq]
  let encV := encPair encCNF (encPair encNat encUnary)
  have hbsV := computableInPolyTime_gateBlockStart.comp
    ((ComputableInPolyTime.fst encCNF (encPair encNat encUnary)).prod
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
  have haV := computableInPolyTime_varCount.comp
    ((ComputableInPolyTime.fst encCNF (encPair encNat encUnary)).prod
      ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
  have hbaseV := computableInPolyTime_iffBaseRow c
  have hcolsV := (computableInPolyTime_cols r).comp
    (ComputableInPolyTime.fst encCNF (encPair encNat encUnary))
  have hgcolV := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r)) hbsV
  refine ComputableInPolyTime.listAppend' (computableInPolyTime_band3_core c r) ?_
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (c - 1))) ?_
  let encVD := encPair encV encUnary
  have haD := haV.comp (ComputableInPolyTime.fst encV encUnary)
  have hgD := hgcolV.comp (ComputableInPolyTime.fst encV encUnary)
  have hcolsD := hcolsV.comp (ComputableInPolyTime.fst encV encUnary)
  have hb0D := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (hbaseV.comp (ComputableInPolyTime.fst encV encUnary))
      (ComputableInPolyTime.unary_add' haD (ComputableInPolyTime.const 4)))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd encV encUnary)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' haD (ComputableInPolyTime.const 2))))
  have h1 : ComputableInPolyTime (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ ↦
      (List.range (varCount q.1.1 q.1.2.1 + 1)).map fun t ↦
        (List.range (4 * r * (3 * q.1.1.length + (varList q.1.1).length + 1))).map fun j ↦
          if decide (2 * r * gateBlockStart q.1.1 q.1.2.2 + 2 * r * (t + 1) + 1 ≤ j ∧
            j < 2 * r * gateBlockStart q.1.1 q.1.2.2 + 2 * r * (t + 2))
          then iffBaseRow c q.1.1 q.1.2.2 + (varCount q.1.1 q.1.2.1 + 4) +
            q.2 * (2 * (varCount q.1.1 q.1.2.1 + 2)) + t else 0)
      encVD (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' haD (ComputableInPolyTime.const 1))) ?_
    exact computableInPolyTime_row_interval (hcolsD.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hgD.comp (ComputableInPolyTime.fst encVD encUnary))
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r))
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encVD encUnary)
              (ComputableInPolyTime.const 1))))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add' (hgD.comp (ComputableInPolyTime.fst encVD encUnary))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r))
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encVD encUnary)
            (ComputableInPolyTime.const 2))))
      (ComputableInPolyTime.unary_add' (hb0D.comp (ComputableInPolyTime.fst encVD encUnary))
        (ComputableInPolyTime.snd encVD encUnary))
  have h2 : ComputableInPolyTime (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ ↦
      (List.range (varCount q.1.1 q.1.2.1 + 2)).map fun t ↦
        (List.range (4 * r * (3 * q.1.1.length + (varList q.1.1).length + 1))).map fun j ↦
          if decide (2 * r * gateBlockStart q.1.1 q.1.2.2 + 2 * r * t ≤ j ∧
            j < 2 * r * gateBlockStart q.1.1 q.1.2.2 + 2 * r * t + (2 * r - 1))
          then iffBaseRow c q.1.1 q.1.2.2 + (varCount q.1.1 q.1.2.1 + 4) +
            q.2 * (2 * (varCount q.1.1 q.1.2.1 + 2)) + (varCount q.1.1 q.1.2.1 + 1) + t else 0)
      encVD (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' haD (ComputableInPolyTime.const 2))) ?_
    have hlo2 := ComputableInPolyTime.unary_add'
      (hgD.comp (ComputableInPolyTime.fst encVD encUnary))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * r))
        (ComputableInPolyTime.snd encVD encUnary))
    exact computableInPolyTime_row_interval (hcolsD.comp (ComputableInPolyTime.fst _ _)) hlo2
      (ComputableInPolyTime.unary_add' hlo2 (ComputableInPolyTime.const (2 * r - 1)))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hb0D.comp (ComputableInPolyTime.fst encVD encUnary))
          (ComputableInPolyTime.unary_add' (haD.comp (ComputableInPolyTime.fst encVD encUnary))
            (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.snd encVD encUnary))
  have h3 := computableInPolyTime_row_interval hcolsD
    (ComputableInPolyTime.unary_add' hgD (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_add' hgD (ComputableInPolyTime.const (2 * r)))
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hb0D
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) haD))
      (ComputableInPolyTime.const 3))
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' h1 h2)
    (ComputableInPolyTime.cons' h3 (ComputableInPolyTime.const []))

/-- Polynomial-time computability of `reduceExactThreeSAT c r` for any fixed `c, r`. -/
@[fun_prop]
theorem computableInPolyTime_reduceExactThreeSAT (c r : ℕ) :
    ComputableInPolyTime (reduceExactThreeSAT c r) encCNF encParksInstance := by
  have hbuild : ComputableInPolyTime (buildNonemptyReduced c r) encCNF encParksInstance := by
    change ComputableInPolyTime (fun φ ↦ buildNonemptyReduced c r φ) _ _
    simp only [buildNonemptyReduced_eq]
    have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by fun_prop
    have hM : ComputableInPolyTime (fun φ : CNF ℕ ↦ (varList φ).length) encCNF encUnary :=
      (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_varList
    have hC := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (4 * r))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN) hM)
        (ComputableInPolyTime.const 1))
    have hR := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (4 * c))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN) hM)
        (ComputableInPolyTime.const 1))
    have hall_rows := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (computableInPolyTime_band0 c r)
          (computableInPolyTime_band1 c r))
        (computableInPolyTime_band2 c r))
      (computableInPolyTime_band3 c r)
    have hflat := (ComputableInPolyTime.flatten encNat).comp hall_rows
    exact encParksInstance_mk_polyTime
      (ComputableInPolyTime.unary_to_binary.comp hR)
      (ComputableInPolyTime.unary_to_binary.comp hC)
      hflat
  have hsyn : ComputableInPolyTime exact3SyntaxCheck encCNF encBool := by
    change ComputableInPolyTime (fun φ ↦ exact3SyntaxCheck φ) _ _
    simp only [exact3SyntaxCheck_eq]
    fun_prop
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool := by fun_prop
  change ComputableInPolyTime (fun φ ↦ reduceExactThreeSAT c r φ) _ _
  simp only [reduceExactThreeSAT_eq]
  exact ComputableInPolyTime.ite' hsyn
    (ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const (emptySatParksInstance c r)) hbuild)
    (ComputableInPolyTime.const unsatParksInstance)

end Papers.arxiv_2411_02251
