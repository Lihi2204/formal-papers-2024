module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Multiplicative-Weights Covering LP Solver

This module implements a self-contained, exact-integer multiplicative-weights (Garg–Könemann)
solver `mwuSolve` for `{0, 1}` covering linear programs of the form
`min ∑_e x_e` subject to `∑_{e ∈ Q} x_e ≥ 1` for all `Q ∈ sets` and `x_e ≥ 0`.

It proves:
1. `computableInPolyTime_mwuSolve`: `mwuSolve` runs in polynomial time in the multi-tape
   Turing-machine model (`Turing.MultiTapeTM.ComputableInPolyTime`).
2. `mwuSolve_approx`: for any nonempty family `sets` of nonempty deduplicated subsets of
   `{0, ..., eCount - 1}`, the integer weights returned by `mwuSolve` define a feasible fractional
   covering whose objective is strictly below `opt + 1 / 4` for every feasible covering with
   objective `opt ≤ eCount`.
-/

namespace Papers.arxiv_2409_08440

open Turing.MultiTapeTM

public section

/-- Inverse step-size parameter `K = 16 * eCount` for the integer MWU solver. -/
@[expose] def mwuK (eCount : ℕ) : ℕ := 16 * eCount

/-- Target multiplicity `M = 256 * eCount ^ 3` for the integer MWU solver. -/
@[expose] def mwuM (eCount : ℕ) : ℕ := 256 * eCount ^ 3

/-- Exact integer weight `(K + 1) ^ v * K ^ (M - v)` corresponding to `K ^ M * (1 + 1 / K) ^ v`. -/
@[expose] def mwuWeightInt (K M v : ℕ) : ℕ := (K + 1) ^ v * K ^ (M - v)

/-- Sum of integer weights across all count entries in `c`. -/
@[expose] def mwuTotalWeight (K M : ℕ) (c : List ℕ) : ℕ :=
  (c.map (mwuWeightInt K M)).sum

/-- Sum of integer weights over all indices `e ∈ Q`. -/
@[expose] def mwuSetWeight (K M : ℕ) (c Q : List ℕ) : ℕ :=
  (Q.map (fun e ↦ mwuWeightInt K M (c.getD e 0))).sum

/-- Select a set `Q ∈ sets` minimizing `mwuSetWeight K M c Q`. -/
@[expose] def mwuMinSet (K M : ℕ) (c : List ℕ) (sets : List (List ℕ)) : List ℕ :=
  sets.foldl
    (fun best Q ↦ if mwuSetWeight K M c Q < mwuSetWeight K M c best then Q else best)
    (sets.headD [])

/-- Minimum constraint integer weight `α(c) = min_{Q ∈ sets} mwuSetWeight K M c Q`. -/
@[expose] def mwuAlphaInt (K M : ℕ) (c : List ℕ) (sets : List (List ℕ)) : ℕ :=
  mwuSetWeight K M c (mwuMinSet K M c sets)

/-- Increment `c[e]` by `1` for every `e ∈ Q` (keeping length `eCount`). -/
@[expose] def mwuIncCounts (eCount : ℕ) (c Q : List ℕ) : List ℕ :=
  (List.range eCount).map fun e ↦
    if Q.any (fun x ↦ x == e) then c.getD e 0 + 1 else c.getD e 0

/-- Single iteration of the integer MWU solver maintaining `(counts, bestCounts)`. -/
@[expose] def mwuStep (p : ℕ × List (List ℕ)) (state : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  let eCount := p.1
  let sets := p.2
  let K := mwuK eCount
  let M := mwuM eCount
  let c := state.1
  let best := state.2
  if c.any (fun v ↦ decide (M ≤ v)) then
    (c, best)
  else
    let qMin := mwuMinSet K M c sets
    let c' := mwuIncCounts eCount c qMin
    let best' :=
      if mwuTotalWeight K M c' * mwuAlphaInt K M best sets <
          mwuTotalWeight K M best * mwuAlphaInt K M c' sets then
        c'
      else
        best
    (c', best')

/-- Integer Garg–Könemann / MWU solver returning the best count vector of length `p.1`. -/
@[expose] def mwuSolve (p : ℕ × List (List ℕ)) : List ℕ :=
  let eCount := p.1
  let M := mwuM eCount
  let init := (List.replicate eCount 0, List.replicate eCount 0)
  ((mwuStep p)^[eCount * M] init).2

/-! ### Polynomial-time computability of `mwuSolve` -/

private lemma getD_zero_eq_getElem (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma cpt_congr {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f e₁ e₂) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g e₁ e₂ := by
  have heq : f = g := funext h
  exact heq ▸ hf

private lemma length_encList_mem_le {α : Type} {enc : α ↪ List Bool} {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  rw [length_encList]
  have hmem : 2 * (enc a).length + 1 ∈ l.map (fun x ↦ 2 * (enc x).length + 1) :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hle := List.le_sum_of_mem hmem
  omega

private lemma length_encList_unary_le_of_all_le {c : List ℕ} {M : ℕ}
    (hc : ∀ v ∈ c, v ≤ M) :
    (encList encUnary c).length ≤ c.length * (2 * M + 1) := by
  induction c with
  | nil => simp [encList_nil]
  | cons a t ih =>
    rw [length_encList]
    simp only [List.map_cons, List.sum_cons, List.length_cons, encUnary_apply,
      List.length_replicate]
    have ha : a ≤ M := hc a (by simp)
    have ht : (encList encUnary t).length ≤ t.length * (2 * M + 1) :=
      ih (fun v hv ↦ hc v (by simp [hv]))
    rw [length_encList] at ht
    simp only [encUnary_apply, List.length_replicate] at ht
    nlinarith

/-- Exact integer MWU edge weight `mwuWeightInt` is computable in polynomial time. -/
theorem computableInPolyTime_mwuWeightInt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ mwuWeightInt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
  unfold mwuWeightInt
  have hK : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hK1_bin : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 + 1)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hK (ComputableInPolyTime.const 1))
  have hK_bin : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hK
  have hpow1 := ComputableInPolyTime.binary_pow' hK1_bin hv
  have hpow2 := ComputableInPolyTime.binary_pow' hK_bin
    (ComputableInPolyTime.unary_sub' hM hv)
  exact ComputableInPolyTime.binary_mul.comp (hpow1.prod hpow2)

private theorem computableInPolyTime_mwuTotalWeight :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ ↦ mwuTotalWeight p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) encNat := by
  unfold mwuTotalWeight
  refine ComputableInPolyTime.binary_sum.comp ?_
  exact ComputableInPolyTime.mapWith computableInPolyTime_mwuWeightInt
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

private theorem computableInPolyTime_mwuSetWeight :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ mwuSetWeight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary))
      encNat := by
  unfold mwuSetWeight
  refine ComputableInPolyTime.binary_sum.comp ?_
  have hget : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × ℕ ↦
        mwuWeightInt p.1.1.1 p.1.1.2 (p.1.2.getD p.2 0))
      (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary) encNat := by
    have hKM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary)
        (encPair encUnary encUnary) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary)
        (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have he : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ ↦ p.2)
        (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hval := ComputableInPolyTime.listGetDWithInput hc he 0
    exact computableInPolyTime_mwuWeightInt.comp (hKM.prod hval)
  exact ComputableInPolyTime.mapWith hget
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

private def mwuMinSetStep (par : (ℕ × ℕ) × List ℕ) (best Q : List ℕ) : List ℕ :=
  if mwuSetWeight par.1.1 par.1.2 par.2 Q < mwuSetWeight par.1.1 par.1.2 par.2 best then
    Q
  else
    best

private theorem computableInPolyTime_mwuMinSetStep :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ ↦ mwuMinSetStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList encUnary))
        (encList encUnary)) (encList encUnary))
      (encList encUnary) := by
  let encP := encPair (encPair encUnary encUnary) (encList encUnary)
  let encA := encList encUnary
  let encStep := encPair (encPair encP encA) encA
  have hpar : ComputableInPolyTime (fun p : (((ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ ↦ p.1.1)
      encStep encP :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hbest : ComputableInPolyTime (fun p : (((ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ ↦ p.1.2)
      encStep encA :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hQ : ComputableInPolyTime (fun p : (((ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ ↦ p.2)
      encStep encA :=
    ComputableInPolyTime.snd _ _
  have hwQ : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ ↦
        mwuSetWeight p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2) encStep encNat :=
    cpt_congr (computableInPolyTime_mwuSetWeight.comp (hpar.prod hQ)) (fun _ ↦ rfl)
  have hwB : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List ℕ) × List ℕ) × List ℕ ↦
        mwuSetWeight p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2) encStep encNat :=
    cpt_congr (computableInPolyTime_mwuSetWeight.comp (hpar.prod hbest)) (fun _ ↦ rfl)
  have hcmp := ComputableInPolyTime.binary_lt' hwQ hwB
  refine cpt_congr (ComputableInPolyTime.ite' hcmp hQ hbest) (fun p ↦ ?_)
  simp [mwuMinSetStep]

private theorem computableInPolyTime_mwuMinSet :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List (List ℕ) ↦ mwuMinSet p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encUnary))
        (encList (encList encUnary)))
      (encList encUnary) := by
  let encP := encPair (encPair encUnary encUnary) (encList encUnary)
  let encA := encList encUnary
  let encIn := encPair encP (encList encA)
  have hinit : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List ℕ) × List (List ℕ) ↦ x.2.headD []) encIn encA :=
    cpt_congr ((ComputableInPolyTime.headD (encA := encA) (encL := encList encA) []).comp
      (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  have hsize : PolyBounded (fun x : ((ℕ × ℕ) × List ℕ) × List (List ℕ) ↦ (encIn x).length)
      (fun x ↦ (encIn x).length) :=
    (ComputableInPolyTime.encoding_length encIn).polyBounded
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (par := fun x ↦ x.1) (list := fun x ↦ x.2) (init := fun x ↦ x.2.headD [])
    (step := mwuMinSetStep)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) hinit
    computableInPolyTime_mwuMinSetStep
    (fun x _ best ↦ best = [] ∨ best ∈ x.2)
    (fun x ↦ by
      cases h : x.2 with
      | nil => left; simp
      | cons a t => right; simp)
    (fun x consumed best Q hpref hinv ↦ by
      dsimp only [mwuMinSetStep]
      split_ifs
      · right; exact hpref.subset (by simp)
      · exact hinv)
    hsize
    (fun x _ best _ hinv ↦ by
      rcases hinv with rfl | hmem
      · simp [encList_nil]
      · have h1 : (encA best).length ≤ (encList encA x.2).length :=
          length_encList_mem_le hmem
        have h2 : (encList encA x.2).length ≤ (encIn x).length := by
          simp only [encIn, length_encPair]
          omega
        exact h1.trans h2)).1
  exact cpt_congr hfold (fun _ ↦ rfl)

/-- Exact integer MWU minimum constraint weight `mwuAlphaInt` is computable in polynomial time. -/
theorem computableInPolyTime_mwuAlphaInt :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List (List ℕ) ↦ mwuAlphaInt p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encUnary))
        (encList (encList encUnary)))
      encNat :=
  cpt_congr (computableInPolyTime_mwuSetWeight.comp
    ((ComputableInPolyTime.fst _ _).prod computableInPolyTime_mwuMinSet)) (fun _ ↦ rfl)

private theorem computableInPolyTime_mwuIncCounts :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ ↦ mwuIncCounts p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary))
      (encList encUnary) := by
  unfold mwuIncCounts
  let encPar := encPair (encPair encUnary (encList encUnary)) (encList encUnary)
  have hrange : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ List.range p.1.1)
      encPar (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      (cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        (fun _ ↦ rfl))
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
        if q.1.2.any (fun x ↦ x == q.2) then q.1.1.2.getD q.2 0 + 1 else q.1.1.2.getD q.2 0)
      (encPair encPar encUnary) encUnary := by
    have hQ : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ q.1.2)
        (encPair encPar encUnary) (encList encUnary) :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (fun _ ↦ rfl)
    have hc : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ q.1.1.2)
        (encPair encPar encUnary) (encList encUnary) :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have he : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ q.2)
        (encPair encPar encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hmem : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ q.1.2.any (fun x ↦ x == q.2))
        (encPair encPar encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput hQ ?_
      exact ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.snd _ _)
        (cpt_congr (he.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl))
    have hval := ComputableInPolyTime.listGetDWithInput hc he 0
    have hinc := ComputableInPolyTime.unary_add' hval (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.ite' hmem hinc hval
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrange

/-- The MWU precision denominator `mwuK` is computable in polynomial time. -/
theorem computableInPolyTime_mwuK :
    ComputableInPolyTime mwuK encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 16) ComputableInPolyTime.id'

/-- The MWU stopping threshold `mwuM` is computable in polynomial time. -/
theorem computableInPolyTime_mwuM :
    ComputableInPolyTime mwuM encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 256)
    (ComputableInPolyTime.unary_pow 3)

private theorem computableInPolyTime_mwuStep :
    ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦ mwuStep q.1 q.2)
      (encPair (encPair encUnary (encList (encList encUnary)))
        (encPair (encList encUnary) (encList encUnary)))
      (encPair (encList encUnary) (encList encUnary)) := by
  let encP := encPair encUnary (encList (encList encUnary))
  let encS := encPair (encList encUnary) (encList encUnary)
  let encQ := encPair encP encS
  have heCount : ComputableInPolyTime (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦ q.1.1)
      encQ encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hsets : ComputableInPolyTime (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦ q.1.2)
      encQ (encList (encList encUnary)) :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hc : ComputableInPolyTime (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦ q.2.1)
      encQ (encList encUnary) :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  have hbest : ComputableInPolyTime (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦ q.2.2)
      encQ (encList encUnary) :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  have hK : ComputableInPolyTime (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦ mwuK q.1.1)
      encQ encUnary := cpt_congr (computableInPolyTime_mwuK.comp heCount) (fun _ ↦ rfl)
  have hM : ComputableInPolyTime (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦ mwuM q.1.1)
      encQ encUnary := cpt_congr (computableInPolyTime_mwuM.comp heCount) (fun _ ↦ rfl)
  have hKM := hK.prod hM
  have hdone : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        q.2.1.any (fun v ↦ decide (mwuM q.1.1 ≤ v))) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hc ?_
    exact ComputableInPolyTime.unary_le'
      (cpt_congr (hM.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl))
      (ComputableInPolyTime.snd _ _)
  have hqMin : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)
      encQ (encList encUnary) :=
    cpt_congr (computableInPolyTime_mwuMinSet.comp ((hKM.prod hc).prod hsets)) (fun _ ↦ rfl)
  have hc' : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2))
      encQ (encList encUnary) :=
    cpt_congr (computableInPolyTime_mwuIncCounts.comp ((heCount.prod hc).prod hqMin)) (fun _ ↦ rfl)
  have hDc' : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuTotalWeight (mwuK q.1.1) (mwuM q.1.1)
          (mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)))
      encQ encNat :=
    cpt_congr (computableInPolyTime_mwuTotalWeight.comp (hKM.prod hc')) (fun _ ↦ rfl)
  have hDbest : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuTotalWeight (mwuK q.1.1) (mwuM q.1.1) q.2.2)
      encQ encNat :=
    cpt_congr (computableInPolyTime_mwuTotalWeight.comp (hKM.prod hbest)) (fun _ ↦ rfl)
  have hAbest : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuAlphaInt (mwuK q.1.1) (mwuM q.1.1) q.2.2 q.1.2)
      encQ encNat :=
    cpt_congr (computableInPolyTime_mwuAlphaInt.comp ((hKM.prod hbest).prod hsets)) (fun _ ↦ rfl)
  have hAc' : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuAlphaInt (mwuK q.1.1) (mwuM q.1.1)
          (mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)) q.1.2)
      encQ encNat :=
    cpt_congr (computableInPolyTime_mwuAlphaInt.comp ((hKM.prod hc').prod hsets)) (fun _ ↦ rfl)
  have hL : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuTotalWeight (mwuK q.1.1) (mwuM q.1.1)
            (mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)) *
          mwuAlphaInt (mwuK q.1.1) (mwuM q.1.1) q.2.2 q.1.2) encQ encNat :=
    cpt_congr (ComputableInPolyTime.binary_mul.comp (hDc'.prod hAbest)) (fun _ ↦ rfl)
  have hR : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        mwuTotalWeight (mwuK q.1.1) (mwuM q.1.1) q.2.2 *
          mwuAlphaInt (mwuK q.1.1) (mwuM q.1.1)
            (mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)) q.1.2)
      encQ encNat :=
    cpt_congr (ComputableInPolyTime.binary_mul.comp (hDbest.prod hAc')) (fun _ ↦ rfl)
  have hcmp := ComputableInPolyTime.binary_lt' hL hR
  have hbest' : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List ℕ) ↦
        if mwuTotalWeight (mwuK q.1.1) (mwuM q.1.1)
              (mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)) *
            mwuAlphaInt (mwuK q.1.1) (mwuM q.1.1) q.2.2 q.1.2 <
          mwuTotalWeight (mwuK q.1.1) (mwuM q.1.1) q.2.2 *
            mwuAlphaInt (mwuK q.1.1) (mwuM q.1.1)
              (mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)) q.1.2
        then mwuIncCounts q.1.1 q.2.1 (mwuMinSet (mwuK q.1.1) (mwuM q.1.1) q.2.1 q.1.2)
        else q.2.2) encQ (encList encUnary) := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hcmp hc' hbest
  have hbranch := hc'.prod hbest'
  exact cpt_congr (ComputableInPolyTime.ite' hdone (hc.prod hbest) hbranch) (fun _ ↦ rfl)

private def mwuStateInv (eCount : ℕ) (state : List ℕ × List ℕ) : Prop :=
  state.1.length = eCount ∧ state.2.length = eCount ∧
    (∀ v ∈ state.1, v ≤ mwuM eCount) ∧ (∀ v ∈ state.2, v ≤ mwuM eCount)

private lemma mwuStateInv_init (eCount : ℕ) :
    mwuStateInv eCount (List.replicate eCount 0, List.replicate eCount 0) := by
  refine ⟨List.length_replicate, List.length_replicate, ?_, ?_⟩
  · intro v hv; simp [List.mem_replicate.mp hv]
  · intro v hv; simp [List.mem_replicate.mp hv]

private lemma mwuStateInv_step (p : ℕ × List (List ℕ)) (state : List ℕ × List ℕ)
    (h : mwuStateInv p.1 state) :
    mwuStateInv p.1 (mwuStep p state) := by
  rcases h with ⟨hcLen, hbLen, hcLe, hbLe⟩
  unfold mwuStep
  dsimp only
  split_ifs with hdone hcmp
  · exact ⟨hcLen, hbLen, hcLe, hbLe⟩
  · have hlt : ∀ v ∈ state.1, v < mwuM p.1 := by
      intro v hv
      by_contra hge
      push Not at hge
      have htrue : (state.1.any fun w ↦ decide (mwuM p.1 ≤ w)) = true :=
        List.any_eq_true.mpr ⟨v, hv, decide_eq_true hge⟩
      exact hdone htrue
    have hc'Len : (mwuIncCounts p.1 state.1
        (mwuMinSet (mwuK p.1) (mwuM p.1) state.1 p.2)).length = p.1 := by
      simp [mwuIncCounts]
    have hc'Le : ∀ v ∈ mwuIncCounts p.1 state.1
        (mwuMinSet (mwuK p.1) (mwuM p.1) state.1 p.2), v ≤ mwuM p.1 := by
      intro v hv
      simp only [mwuIncCounts, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨e, he, rfl⟩
      have he' : e < state.1.length := hcLen.symm ▸ he
      have hget : state.1.getD e 0 = state.1[e] := getD_zero_eq_getElem state.1 e he'
      have hlt_e : state.1[e] < mwuM p.1 := hlt _ (List.getElem_mem he')
      rw [hget]
      split_ifs <;> omega
    exact ⟨hc'Len, hc'Len, hc'Le, hc'Le⟩
  · have hlt : ∀ v ∈ state.1, v < mwuM p.1 := by
      intro v hv
      by_contra hge
      push Not at hge
      have htrue : (state.1.any fun w ↦ decide (mwuM p.1 ≤ w)) = true :=
        List.any_eq_true.mpr ⟨v, hv, decide_eq_true hge⟩
      exact hdone htrue
    have hc'Len : (mwuIncCounts p.1 state.1
        (mwuMinSet (mwuK p.1) (mwuM p.1) state.1 p.2)).length = p.1 := by
      simp [mwuIncCounts]
    have hc'Le : ∀ v ∈ mwuIncCounts p.1 state.1
        (mwuMinSet (mwuK p.1) (mwuM p.1) state.1 p.2), v ≤ mwuM p.1 := by
      intro v hv
      simp only [mwuIncCounts, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨e, he, rfl⟩
      have he' : e < state.1.length := hcLen.symm ▸ he
      have hget : state.1.getD e 0 = state.1[e] := getD_zero_eq_getElem state.1 e he'
      have hlt_e : state.1[e] < mwuM p.1 := hlt _ (List.getElem_mem he')
      rw [hget]
      split_ifs <;> omega
    exact ⟨hc'Len, hbLen, hc'Le, hbLe⟩

/-- The integer MWU covering-LP solver `mwuSolve` runs in polynomial time. -/
theorem computableInPolyTime_mwuSolve :
    ComputableInPolyTime mwuSolve
      (encPair encUnary (encList (encList encUnary))) (encList encUnary) := by
  let encIn := encPair encUnary (encList (encList encUnary))
  let encS := encPair (encList encUnary) (encList encUnary)
  have heCount : ComputableInPolyTime (fun p : ℕ × List (List ℕ) ↦ p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hM : ComputableInPolyTime (fun p : ℕ × List (List ℕ) ↦ mwuM p.1) encIn encUnary :=
    computableInPolyTime_mwuM.comp heCount
  have hcount : ComputableInPolyTime (fun p : ℕ × List (List ℕ) ↦ p.1 * mwuM p.1) encIn encUnary :=
    ComputableInPolyTime.unary_mul' heCount hM
  have hrep : ComputableInPolyTime (fun p : ℕ × List (List ℕ) ↦ List.replicate p.1 0)
      encIn (encList encUnary) :=
    ComputableInPolyTime.replicate heCount (ComputableInPolyTime.const 0)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) ↦ (List.replicate p.1 0, List.replicate p.1 0)) encIn encS :=
    hrep.prod hrep
  let sizeFn : ℕ × List (List ℕ) → ℕ :=
    fun p ↦ 3 * (p.1 * (2 * mwuM p.1 + 1)) + 1
  have hsize_comp : ComputableInPolyTime sizeFn encIn encUnary := by
    have h2M1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hM)
      (ComputableInPolyTime.const 1)
    have hprod := ComputableInPolyTime.unary_mul' heCount h2M1
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hprod)
      (ComputableInPolyTime.const 1)
  have hsize : PolyBounded (fun p ↦ (encIn p).length) sizeFn := hsize_comp.polyBounded
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (par := fun p ↦ p) (count := fun p ↦ p.1 * mwuM p.1)
    (init := fun p ↦ (List.replicate p.1 0, List.replicate p.1 0))
    (step := mwuStep)
    ComputableInPolyTime.id' hcount hinit computableInPolyTime_mwuStep
    (fun p _ state ↦ mwuStateInv p.1 state)
    (fun p ↦ mwuStateInv_init p.1)
    (fun p _ state _ hinv ↦ mwuStateInv_step p state hinv)
    hsize
    (fun p _ state _ hinv ↦ by
      rcases hinv with ⟨hcLen, hbLen, hcLe, hbLe⟩
      have h1 := length_encList_unary_le_of_all_le hcLe
      have h2 := length_encList_unary_le_of_all_le hbLe
      rw [hcLen] at h1
      rw [hbLen] at h2
      simp only [length_encPair, sizeFn]
      omega)).1
  exact (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hiter

/-! ### Mathematical approximation guarantee for `mwuSolve` -/

private lemma mwuWeightInt_pos {K M v : ℕ} (hK : 1 ≤ K) : 0 < mwuWeightInt K M v := by
  unfold mwuWeightInt
  positivity

private lemma mwuWeightInt_cast {K M v : ℕ} (hK : 1 ≤ K) (hv : v ≤ M) :
    (mwuWeightInt K M v : ℝ) = (K : ℝ) ^ M * (1 + 1 / (K : ℝ)) ^ v := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have h1 : (1 + 1 / (K : ℝ)) = ((K : ℝ) + 1) / (K : ℝ) := by field_simp
  rw [h1, div_pow, mwuWeightInt]
  push_cast
  have hpow : (K : ℝ) ^ M = (K : ℝ) ^ (M - v) * (K : ℝ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  rw [hpow]
  field_simp

private lemma mwuMinSet_spec {K M : ℕ} {c : List ℕ} {sets : List (List ℕ)}
    (hne : sets ≠ []) :
    mwuMinSet K M c sets ∈ sets ∧
      ∀ Q ∈ sets, mwuSetWeight K M c (mwuMinSet K M c sets) ≤ mwuSetWeight K M c Q := by
  unfold mwuMinSet
  let f : List ℕ → List ℕ → List ℕ :=
    fun best Q ↦ if mwuSetWeight K M c Q < mwuSetWeight K M c best then Q else best
  have hfold : ∀ (l : List (List ℕ)) (init : List ℕ),
      (init ∈ sets → (∀ Q ∈ l, Q ∈ sets) →
        l.foldl f init ∈ sets ∧
        mwuSetWeight K M c (l.foldl f init) ≤ mwuSetWeight K M c init ∧
        ∀ Q ∈ l, mwuSetWeight K M c (l.foldl f init) ≤ mwuSetWeight K M c Q) := by
    intro l
    induction l with
    | nil =>
      intro init hinit _
      exact ⟨hinit, le_rfl, by simp⟩
    | cons a t ih =>
      intro init hinit hsub
      simp only [List.foldl_cons]
      have ha : a ∈ sets := hsub a (by simp)
      have ht : ∀ Q ∈ t, Q ∈ sets := fun Q hQ ↦ hsub Q (by simp [hQ])
      have hf_mem : f init a ∈ sets := by
        dsimp only [f]; split_ifs <;> assumption
      have hf_le_init : mwuSetWeight K M c (f init a) ≤ mwuSetWeight K M c init := by
        dsimp only [f]; split_ifs with hlt
        · exact hlt.le
        · exact le_rfl
      have hf_le_a : mwuSetWeight K M c (f init a) ≤ mwuSetWeight K M c a := by
        dsimp only [f]; split_ifs with hlt
        · exact le_rfl
        · omega
      obtain ⟨hmem, hle_f, hle_t⟩ := ih (f init a) hf_mem ht
      refine ⟨hmem, hle_f.trans hf_le_init, fun Q hQ ↦ ?_⟩
      rcases List.mem_cons.mp hQ with rfl | hQt
      · exact hle_f.trans hf_le_a
      · exact hle_t Q hQt
  cases hsets : sets with
  | nil => exact absurd hsets hne
  | cons a t =>
    have hhead : sets.headD [] = a := by simp [hsets]
    rw [← hsets, hhead]
    have ha : a ∈ sets := by simp [hsets]
    obtain ⟨hmem, _, hle⟩ := hfold sets a ha (fun _ h ↦ h)
    exact ⟨hmem, hle⟩

/-- `mwuTotalWeight K M c` equals the `Finset.range c.length` sum of individual edge weights. -/
theorem mwuTotalWeight_eq_sum_range (K M : ℕ) (c : List ℕ) :
    mwuTotalWeight K M c = ∑ e ∈ Finset.range c.length, mwuWeightInt K M (c.getD e 0) := by
  unfold mwuTotalWeight
  induction c with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [add_comm]
    congr 1

/-- `mwuSetWeight K M c Q` equals the `Finset` sum over `Q.toFinset` when `Q.Nodup`. -/
theorem mwuSetWeight_eq_sum_finset (K M : ℕ) (c Q : List ℕ) [DecidableEq ℕ] (hnd : Q.Nodup) :
    mwuSetWeight K M c Q = ∑ e ∈ Q.toFinset, mwuWeightInt K M (c.getD e 0) := by
  unfold mwuSetWeight
  rw [List.sum_toFinset _ hnd]

private lemma mwuTotalWeight_real {K M : ℕ} {c : List ℕ} (hK : 1 ≤ K)
    (hc : ∀ v ∈ c, v ≤ M) :
    (mwuTotalWeight K M c : ℝ) =
      (K : ℝ) ^ M * ∑ e ∈ Finset.range c.length, (1 + 1 / (K : ℝ)) ^ (c.getD e 0) := by
  rw [mwuTotalWeight_eq_sum_range, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' : e < c.length := Finset.mem_range.mp he
  have hget : c.getD e 0 = c[e] := getD_zero_eq_getElem c e he'
  rw [hget]
  exact mwuWeightInt_cast hK (hc _ (List.getElem_mem he'))

private lemma mwuSetWeight_real {K M : ℕ} {c Q : List ℕ} (hK : 1 ≤ K)
    (hc : ∀ v ∈ c, v ≤ M) (hQ : ∀ e ∈ Q, e < c.length) :
    (mwuSetWeight K M c Q : ℝ) =
      (K : ℝ) ^ M * (Q.map (fun e ↦ (1 + 1 / (K : ℝ)) ^ (c.getD e 0))).sum := by
  unfold mwuSetWeight
  have hsum : ∀ (l : List ℕ), (∀ e ∈ l, e < c.length) →
      ((l.map (fun e ↦ mwuWeightInt K M (c.getD e 0))).sum : ℝ) =
        (K : ℝ) ^ M * (l.map (fun e ↦ (1 + 1 / (K : ℝ)) ^ (c.getD e 0))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
      have ha : a < c.length := hl a (by simp)
      have hget : c.getD a 0 = c[a] := getD_zero_eq_getElem c a ha
      rw [hget, mwuWeightInt_cast hK (hc _ (List.getElem_mem ha)),
        ih (fun e he ↦ hl e (by simp [he]))]
  exact hsum Q hQ

private lemma mwuTotalWeight_inc_real {eCount K : ℕ} {c Q : List ℕ}
    (hQnd : Q.Nodup) (hQsub : ∀ e ∈ Q, e < eCount) :
    (∑ e ∈ Finset.range eCount,
        (1 + 1 / (K : ℝ)) ^ ((mwuIncCounts eCount c Q).getD e 0)) =
      (∑ e ∈ Finset.range eCount, (1 + 1 / (K : ℝ)) ^ (c.getD e 0)) +
        (1 / (K : ℝ)) * (Q.map (fun e ↦ (1 + 1 / (K : ℝ)) ^ (c.getD e 0))).sum := by
  have hterm : ∀ e ∈ Finset.range eCount,
      (1 + 1 / (K : ℝ)) ^ ((mwuIncCounts eCount c Q).getD e 0) =
        (1 + 1 / (K : ℝ)) ^ (c.getD e 0) +
          if e ∈ Q then (1 / (K : ℝ)) * (1 + 1 / (K : ℝ)) ^ (c.getD e 0) else 0 := by
    intro e he
    have he' : e < eCount := Finset.mem_range.mp he
    have hlen : (mwuIncCounts eCount c Q).length = eCount := by simp [mwuIncCounts]
    have hget : (mwuIncCounts eCount c Q).getD e 0 =
        if Q.any (fun x ↦ x == e) then c.getD e 0 + 1 else c.getD e 0 := by
      rw [getD_zero_eq_getElem _ _ (hlen.symm ▸ he')]
      simp [mwuIncCounts]
    rw [hget]
    by_cases hmem : e ∈ Q
    · have hany : Q.any (fun x ↦ x == e) = true :=
        List.any_eq_true.mpr ⟨e, hmem, beq_self_eq_true e⟩
      simp only [hany, ↓reduceIte, hmem, pow_succ]
      ring
    · have hany : Q.any (fun x ↦ x == e) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp htrue
        exact hmem ((beq_iff_eq.mp hxe) ▸ hx)
      simp only [hany, Bool.false_eq_true, ↓reduceIte, hmem, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hsub : (Finset.range eCount).filter (· ∈ Q) = Q.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQsub e h, h⟩⟩
  rw [hsub, List.sum_toFinset _ hQnd]

private lemma mwuIncCounts_sum_ge {eCount : ℕ} {c Q : List ℕ}
    (hcLen : c.length = eCount) (hQne : Q ≠ []) (hQsub : ∀ e ∈ Q, e < eCount) :
    c.sum + 1 ≤ (mwuIncCounts eCount c Q).sum := by
  have hsum_eq : ∀ (l : List ℕ), l.length = eCount →
      l.sum = ∑ e ∈ Finset.range eCount, l.getD e 0 := by
    intro l hl
    rw [← hl]
    clear hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [add_comm, ih]
      rfl
  have hlen : (mwuIncCounts eCount c Q).length = eCount := by simp [mwuIncCounts]
  rw [hsum_eq c hcLen, hsum_eq _ hlen]
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil Q hQne
  have he₀_range : e₀ ∈ Finset.range eCount := Finset.mem_range.mpr (hQsub e₀ he₀)
  have hle : ∀ e ∈ Finset.range eCount,
      c.getD e 0 + (if e = e₀ then 1 else 0) ≤ (mwuIncCounts eCount c Q).getD e 0 := by
    intro e he
    have he' : e < eCount := Finset.mem_range.mp he
    rw [getD_zero_eq_getElem (mwuIncCounts eCount c Q) e (hlen.symm ▸ he')]
    simp only [mwuIncCounts, List.getElem_map, List.getElem_range]
    split_ifs with heq hany
    · omega
    · subst heq
      exfalso
      exact hany (List.any_eq_true.mpr ⟨e, he₀, beq_self_eq_true e⟩)
    · omega
    · omega
  have hsum := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', he₀_range, ↓reduceIte] at hsum
  exact hsum

private lemma mwuIncCounts_dot_ge {eCount : ℕ} {c Q : List ℕ} {xOpt : ℕ → ℝ}
    (hQnd : Q.Nodup) (hQsub : ∀ e ∈ Q, e < eCount)
    (hxQ : 1 ≤ (Q.map xOpt).sum) :
    (∑ e ∈ Finset.range eCount, (c.getD e 0 : ℝ) * xOpt e) + 1 ≤
      ∑ e ∈ Finset.range eCount, ((mwuIncCounts eCount c Q).getD e 0 : ℝ) * xOpt e := by
  have hlen : (mwuIncCounts eCount c Q).length = eCount := by simp [mwuIncCounts]
  have hterm : ∀ e ∈ Finset.range eCount,
      ((mwuIncCounts eCount c Q).getD e 0 : ℝ) * xOpt e =
        (c.getD e 0 : ℝ) * xOpt e + if e ∈ Q then xOpt e else 0 := by
    intro e he
    have he' : e < eCount := Finset.mem_range.mp he
    rw [getD_zero_eq_getElem _ _ (hlen.symm ▸ he')]
    simp only [mwuIncCounts, List.getElem_map, List.getElem_range]
    by_cases hmem : e ∈ Q
    · have hany : Q.any (fun x ↦ x == e) = true :=
        List.any_eq_true.mpr ⟨e, hmem, beq_self_eq_true e⟩
      simp only [hany, ↓reduceIte, hmem, Nat.cast_add, Nat.cast_one]
      ring
    · have hany : Q.any (fun x ↦ x == e) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp htrue
        exact hmem ((beq_iff_eq.mp hxe) ▸ hx)
      simp only [hany, Bool.false_eq_true, ↓reduceIte, hmem, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hsub : (Finset.range eCount).filter (· ∈ Q) = Q.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQsub e h, h⟩⟩
  rw [hsub, List.sum_toFinset _ hQnd]
  linarith

private lemma mwuAlphaInt_pos {K M : ℕ} {c : List ℕ} {sets : List (List ℕ)}
    (hK : 1 ≤ K) (hsets_ne : sets ≠ []) (hQne : ∀ Q ∈ sets, Q ≠ []) :
    0 < mwuAlphaInt K M c sets := by
  unfold mwuAlphaInt
  have hmem := (mwuMinSet_spec (K := K) (M := M) (c := c) hsets_ne).1
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (hQne _ hmem)
  unfold mwuSetWeight
  have hpos := mwuWeightInt_pos (K := K) (M := M) (v := c.getD e 0) hK
  have hle : mwuWeightInt K M (c.getD e 0) ≤
      ((mwuMinSet K M c sets).map (fun x ↦ mwuWeightInt K M (c.getD x 0))).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  omega

/-- Main correctness and approximation theorem for `mwuSolve`: for any nonempty family `sets` of
nonempty deduplicated subsets of `{0, ..., eCount - 1}` (`eCount ≥ 1`), `mwuSolve` returns a count
vector `best` of length `eCount` whose integer weights `w(e) = mwuWeightInt K M (best.getD e 0)`
and denominator `α = mwuAlphaInt K M best sets > 0` satisfy:
1. `∀ v ∈ best, v ≤ mwuM eCount`,
2. `∀ Q ∈ sets, α ≤ mwuSetWeight K M best Q` (feasibility of `x(e) = w(e) / α`), and
3. for every feasible fractional covering `xOpt` with `∑_{e < eCount} xOpt e ≤ eCount`,
   `mwuTotalWeight K M best / α < (∑_{e < eCount} xOpt e) + 1 / 4`. -/
theorem mwuSolve_approx (eCount : ℕ) (he : 1 ≤ eCount) (sets : List (List ℕ))
    (hsets_ne : sets ≠ [])
    (hsets_valid : ∀ Q ∈ sets, Q ≠ [] ∧ Q.Nodup ∧ ∀ e ∈ Q, e < eCount) :
    let best := mwuSolve (eCount, sets)
    let K := mwuK eCount
    let M := mwuM eCount
    let α := mwuAlphaInt K M best sets
    best.length = eCount ∧
      (∀ v ∈ best, v ≤ M) ∧
      0 < α ∧
      (∀ Q ∈ sets, α ≤ mwuSetWeight K M best Q) ∧
      ∀ xOpt : ℕ → ℝ,
        (∀ e < eCount, 0 ≤ xOpt e) →
        (∀ Q ∈ sets, 1 ≤ (Q.map xOpt).sum) →
        (∑ e ∈ Finset.range eCount, xOpt e) ≤ (eCount : ℝ) →
        (mwuTotalWeight K M best : ℝ) / (α : ℝ) <
          (∑ e ∈ Finset.range eCount, xOpt e) + 1 / 4 := by
  dsimp only
  set K := mwuK eCount
  set M := mwuM eCount
  set p : ℕ × List (List ℕ) := (eCount, sets)
  set init : List ℕ × List ℕ := (List.replicate eCount 0, List.replicate eCount 0)
  set st : ℕ → List ℕ × List ℕ := fun t ↦ (mwuStep p)^[t] init
  have hK_ge : 16 ≤ K := by dsimp [K, mwuK]; omega
  have hK1 : 1 ≤ K := by omega
  have hM_pos : 1 ≤ M := by
    dsimp [M, mwuM]
    have : 1 ≤ eCount ^ 3 := one_le_pow₀ he
    omega
  have hinv : ∀ t, mwuStateInv eCount (st t) := by
    intro t
    induction t with
    | zero => exact mwuStateInv_init eCount
    | succ t ih =>
      simp only [st, Function.iterate_succ_apply']
      exact mwuStateInv_step p (st t) ih
  have hbest_eq : mwuSolve p = (st (eCount * M)).2 := rfl
  rw [hbest_eq]
  have hfin_inv := hinv (eCount * M)
  have hα_pos : ∀ t, 0 < mwuAlphaInt K M (st t).1 sets ∧ 0 < mwuAlphaInt K M (st t).2 sets := by
    intro t
    exact ⟨mwuAlphaInt_pos hK1 hsets_ne (fun Q hQ ↦ (hsets_valid Q hQ).1),
      mwuAlphaInt_pos hK1 hsets_ne (fun Q hQ ↦ (hsets_valid Q hQ).1)⟩
  refine ⟨hfin_inv.2.1, hfin_inv.2.2.2, (hα_pos (eCount * M)).2, ?_, ?_⟩
  · intro Q hQ
    exact (mwuMinSet_spec (K := K) (M := M) (c := (st (eCount * M)).2) hsets_ne).2 Q hQ
  intro xOpt hxOpt_nn hxOpt_cov hxOpt_le
  -- Real potential `D(c)` and minimum set weight `A(c)`.
  let D : List ℕ → ℝ := fun c ↦
    ∑ e ∈ Finset.range eCount, (1 + 1 / (K : ℝ)) ^ (c.getD e 0)
  let A : List ℕ → ℝ := fun c ↦
    ((mwuMinSet K M c sets).map (fun e ↦ (1 + 1 / (K : ℝ)) ^ (c.getD e 0))).sum
  have hK_pow_pos : (0 : ℝ) < (K : ℝ) ^ M := by positivity
  have hD_rel : ∀ c : List ℕ, c.length = eCount → (∀ v ∈ c, v ≤ M) →
      (mwuTotalWeight K M c : ℝ) = (K : ℝ) ^ M * D c := by
    intro c hcl hcm
    simpa only [D, hcl] using mwuTotalWeight_real hK1 hcm
  have hA_rel : ∀ c : List ℕ, c.length = eCount → (∀ v ∈ c, v ≤ M) →
      (mwuAlphaInt K M c sets : ℝ) = (K : ℝ) ^ M * A c := by
    intro c hcl hcm
    unfold mwuAlphaInt A
    have hmem := (mwuMinSet_spec (K := K) (M := M) (c := c) hsets_ne).1
    exact mwuSetWeight_real hK1 hcm (fun e he' ↦ hcl.symm ▸ (hsets_valid _ hmem).2.2 e he')
  -- `best` achieves ratio ≤ `st t` for all `t ≤ fuel`.
  have hbest_le : ∀ t₁ t₂, t₁ ≤ t₂ →
      mwuTotalWeight K M (st t₂).2 * mwuAlphaInt K M (st t₁).1 sets ≤
        mwuTotalWeight K M (st t₁).1 * mwuAlphaInt K M (st t₂).2 sets := by
    have hbest_all : ∀ t,
        ∀ s ≤ t,
          mwuTotalWeight K M (st t).2 * mwuAlphaInt K M (st s).1 sets ≤
            mwuTotalWeight K M (st s).1 * mwuAlphaInt K M (st t).2 sets := by
      intro t
      induction t with
      | zero =>
        intro s hs
        have : s = 0 := Nat.le_zero.mp hs
        subst this
        exact le_rfl
      | succ t ih =>
        intro s hs
        have hstep_eq : st (t + 1) = mwuStep p (st t) := by
          simp only [st, Function.iterate_succ_apply']
        rcases Nat.lt_or_eq_of_le hs with hlt | rfl
        · rw [hstep_eq]
          unfold mwuStep
          dsimp only
          split_ifs with hdone hcmp
          · exact ih s (Nat.lt_succ_iff.mp hlt)
          · have hs_le := ih s (Nat.lt_succ_iff.mp hlt)
            have hαb : 0 < mwuAlphaInt K M (st t).2 sets := (hα_pos t).2
            set c' := mwuIncCounts eCount (st t).1 (mwuMinSet K M (st t).1 sets)
            have h1 : mwuTotalWeight K M c' * mwuAlphaInt K M (st s).1 sets *
                mwuAlphaInt K M (st t).2 sets ≤
              mwuTotalWeight K M (st s).1 * mwuAlphaInt K M c' sets *
                mwuAlphaInt K M (st t).2 sets := by
              calc
                mwuTotalWeight K M c' * mwuAlphaInt K M (st s).1 sets *
                    mwuAlphaInt K M (st t).2 sets
                  = (mwuTotalWeight K M c' * mwuAlphaInt K M (st t).2 sets) *
                      mwuAlphaInt K M (st s).1 sets := by ring
                _ ≤ (mwuTotalWeight K M (st t).2 * mwuAlphaInt K M c' sets) *
                    mwuAlphaInt K M (st s).1 sets :=
                    Nat.mul_le_mul_right _ (Nat.le_of_lt hcmp)
                _ = (mwuTotalWeight K M (st t).2 * mwuAlphaInt K M (st s).1 sets) *
                    mwuAlphaInt K M c' sets := by ring
                _ ≤ (mwuTotalWeight K M (st s).1 * mwuAlphaInt K M (st t).2 sets) *
                    mwuAlphaInt K M c' sets :=
                    Nat.mul_le_mul_right _ hs_le
                _ = mwuTotalWeight K M (st s).1 * mwuAlphaInt K M c' sets *
                    mwuAlphaInt K M (st t).2 sets := by ring
            exact Nat.le_of_mul_le_mul_right h1 hαb
          · exact ih s (Nat.lt_succ_iff.mp hlt)
        · rw [hstep_eq]
          unfold mwuStep
          dsimp only
          split_ifs with hdone hcmp
          · exact ih t le_rfl
          · exact le_rfl
          · exact Nat.le_of_not_lt hcmp
    exact fun t₁ t₂ hle ↦ hbest_all t₂ t₁ hle
  -- Stopping time: some `t ≤ eCount * M` has `st t` hitting `M`.
  let done : ℕ → Prop := fun t ↦ ((st t).1.any fun v ↦ decide (M ≤ v)) = true
  have hex_done : ∃ t ≤ eCount * M, done t := by
    by_contra hno
    push Not at hno
    have hnot : ∀ t ≤ eCount * M, ((st t).1.any fun v ↦ decide (M ≤ v)) = false := by
      intro t ht
      cases hval : ((st t).1.any fun v ↦ decide (M ≤ v))
      · rfl
      · exact absurd hval (hno t ht)
    have hsum_ge : ∀ t ≤ eCount * M, t ≤ (st t).1.sum := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hstep_eq : st (t + 1) = mwuStep p (st t) := by
          simp only [st, Function.iterate_succ_apply']
        have h1eq : (st (t + 1)).1 =
            mwuIncCounts eCount (st t).1 (mwuMinSet K M (st t).1 sets) := by
          rw [hstep_eq]
          unfold mwuStep
          simp only [p, K, M, hnot t (by omega), Bool.false_eq_true, ↓reduceIte]
        rw [h1eq]
        have hmem := (mwuMinSet_spec (K := K) (M := M) (c := (st t).1) hsets_ne).1
        have hinc := mwuIncCounts_sum_ge (hinv t).1 (hsets_valid _ hmem).1
          (hsets_valid _ hmem).2.2
        have hprev := ih (by omega)
        omega
    have hsum_le : (st (eCount * M)).1.sum < eCount * M := by
      have hlt_all : ∀ v ∈ (st (eCount * M)).1, v < M := by
        intro v hv
        by_contra hge
        push Not at hge
        have ht : ((st (eCount * M)).1.any fun w ↦ decide (M ≤ w)) = true :=
          List.any_eq_true.mpr ⟨v, hv, decide_eq_true hge⟩
        rw [hnot (eCount * M) le_rfl] at ht
        exact Bool.false_ne_true ht
      have hle_mul : ∀ (l : List ℕ), (∀ v ∈ l, v < M) → l.length ≥ 1 → l.sum < l.length * M := by
        intro l
        induction l with
        | nil => intro _ hlen; simp at hlen
        | cons a t ih =>
          intro hlt _
          have ha : a < M := hlt a (by simp)
          cases t with
          | nil => simp; omega
          | cons b t' =>
            have ht := ih (fun v hv ↦ hlt v (by simp [hv])) (by simp)
            simp only [List.sum_cons, List.length_cons] at ht ⊢
            nlinarith
      have hlen : (st (eCount * M)).1.length = eCount := (hinv (eCount * M)).1
      have hlt := hle_mul (st (eCount * M)).1 hlt_all (hlen.symm ▸ he)
      rwa [hlen] at hlt
    have hge := hsum_ge (eCount * M) le_rfl
    omega
  -- Choose the least `T` where `done T` holds.
  classical
  let T := Nat.find (⟨hex_done.choose, hex_done.choose_spec.2⟩ : ∃ t, done t)
  have hT_done : done T := Nat.find_spec _
  have hT_le : T ≤ eCount * M :=
    (Nat.find_min' _ hex_done.choose_spec.2).trans hex_done.choose_spec.1
  have hT_min : ∀ t < T, ¬done t := fun t ht ↦ Nat.find_min _ ht
  -- Define `β = D(best) / A(best) = mwuTotalWeight / mwuAlphaInt`.
  set β : ℝ := (mwuTotalWeight K M (st (eCount * M)).2 : ℝ) /
    (mwuAlphaInt K M (st (eCount * M)).2 sets : ℝ)
  have hD_pos : ∀ t, 0 < D (st t).1 := by
    intro t
    have h0 : 0 ∈ Finset.range eCount := Finset.mem_range.mpr (by omega)
    have hnn : ∀ e ∈ Finset.range eCount, (0 : ℝ) ≤ (1 + 1 / (K : ℝ)) ^ ((st t).1.getD e 0) :=
      fun _ _ ↦ by positivity
    have hpos0 : (0 : ℝ) < (1 + 1 / (K : ℝ)) ^ ((st t).1.getD 0 0) := by positivity
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnn h0)
  have hA_pos : ∀ t, 0 < A (st t).1 := by
    intro t
    have hrel := hA_rel (st t).1 (hinv t).1 (hinv t).2.2.1
    have hpos : (0 : ℝ) < (mwuAlphaInt K M (st t).1 sets : ℝ) := by
      exact_mod_cast (hα_pos t).1
    nlinarith
  have hβ_pos : 0 < β := by
    have hDb : (0 : ℝ) < (mwuTotalWeight K M (st (eCount * M)).2 : ℝ) := by
      rw [hD_rel _ hfin_inv.2.1 hfin_inv.2.2.2]
      have h0 : 0 ∈ Finset.range eCount := Finset.mem_range.mpr (by omega)
      have hnn : ∀ e ∈ Finset.range eCount,
          (0 : ℝ) ≤ (1 + 1 / (K : ℝ)) ^ ((st (eCount * M)).2.getD e 0) :=
        fun _ _ ↦ by positivity
      have hpos0 : (0 : ℝ) < (1 + 1 / (K : ℝ)) ^ ((st (eCount * M)).2.getD 0 0) := by positivity
      have hDp : 0 < D (st (eCount * M)).2 := lt_of_lt_of_le hpos0 (Finset.single_le_sum hnn h0)
      positivity
    have hAb : (0 : ℝ) < (mwuAlphaInt K M (st (eCount * M)).2 sets : ℝ) := by
      exact_mod_cast (hα_pos (eCount * M)).2
    exact div_pos hDb hAb
  -- For all `t ≤ T`, `A(st t) ≤ D(st t) / β`.
  have hA_le : ∀ t ≤ T, A (st t).1 ≤ D (st t).1 / β := by
    intro t ht
    have hle_nat := hbest_le t (eCount * M) (ht.trans hT_le)
    have hle_r : (mwuTotalWeight K M (st (eCount * M)).2 : ℝ) *
        (mwuAlphaInt K M (st t).1 sets : ℝ) ≤
      (mwuTotalWeight K M (st t).1 : ℝ) *
        (mwuAlphaInt K M (st (eCount * M)).2 sets : ℝ) := by
      exact_mod_cast hle_nat
    have hAb_pos : (0 : ℝ) < (mwuAlphaInt K M (st (eCount * M)).2 sets : ℝ) := by
      exact_mod_cast (hα_pos (eCount * M)).2
    have hβ_le : β ≤ D (st t).1 / A (st t).1 := by
      rw [hD_rel _ (hinv t).1 (hinv t).2.2.1, hA_rel _ (hinv t).1 (hinv t).2.2.1] at hle_r
      have h1 : β ≤ ((K : ℝ) ^ M * D (st t).1) / ((K : ℝ) ^ M * A (st t).1) := by
        dsimp [β]
        rw [div_le_div_iff₀ hAb_pos (mul_pos hK_pow_pos (hA_pos t))]
        linarith
      rwa [mul_div_mul_left _ _ hK_pow_pos.ne'] at h1
    rw [le_div_iff₀ hβ_pos]
    have hAt := hA_pos t
    rw [le_div_iff₀ hAt] at hβ_le
    linarith
  -- Step growth: for all `t ≤ T`, `D(st t) ≤ eCount * (1 + (1 / K) / β) ^ t`,
  -- and `t ≤ ∑_{e < eCount} c_t[e] * xOpt e`.
  have hgrowth : ∀ t ≤ T,
      D (st t).1 ≤ (eCount : ℝ) * (1 + (1 / (K : ℝ)) / β) ^ t ∧
      (t : ℝ) ≤ ∑ e ∈ Finset.range eCount, ((st t).1.getD e 0 : ℝ) * xOpt e := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · simp only [pow_zero, mul_one, D, st, Function.iterate_zero, id_eq, init]
        have h0 : ∀ e ∈ Finset.range eCount,
            (1 + 1 / (K : ℝ)) ^ ((List.replicate eCount 0).getD e 0) = 1 := by
          intro e he'
          have hlt : e < eCount := Finset.mem_range.mp he'
          rw [getD_zero_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate, pow_zero]
        rw [Finset.sum_congr rfl h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · simp only [Nat.cast_zero, st, Function.iterate_zero, id_eq, init]
        refine Finset.sum_nonneg fun e he' ↦ ?_
        have hlt : e < eCount := Finset.mem_range.mp he'
        exact mul_nonneg (Nat.cast_nonneg _) (hxOpt_nn e hlt)
    | succ t ih =>
      intro ht
      obtain ⟨hD_prev, hdot_prev⟩ := ih (by omega)
      have hnot_done : ((st t).1.any fun v ↦ decide (M ≤ v)) = false := by
        cases hval : ((st t).1.any fun v ↦ decide (M ≤ v))
        · rfl
        · exact absurd hval (hT_min t (by omega))
      have hstep_eq : (st (t + 1)).1 =
          mwuIncCounts eCount (st t).1 (mwuMinSet K M (st t).1 sets) := by
        have h1 : st (t + 1) = mwuStep p (st t) := by
          simp only [st, Function.iterate_succ_apply']
        rw [h1]
        unfold mwuStep
        simp only [p, K, M, hnot_done, Bool.false_eq_true, ↓reduceIte]
      have hmem := (mwuMinSet_spec (K := K) (M := M) (c := (st t).1) hsets_ne).1
      have hvalid := hsets_valid _ hmem
      constructor
      · have hD_succ : D (st (t + 1)).1 = D (st t).1 + (1 / (K : ℝ)) * A (st t).1 := by
          rw [hstep_eq]
          exact mwuTotalWeight_inc_real hvalid.2.1 hvalid.2.2
        have hAt := hA_le t (by omega)
        have hK_inv_nn : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
        have h1 : D (st (t + 1)).1 ≤ D (st t).1 * (1 + (1 / (K : ℝ)) / β) := by
          rw [hD_succ]
          have hmul := mul_le_mul_of_nonneg_left hAt hK_inv_nn
          have : (1 / (K : ℝ)) * (D (st t).1 / β) = D (st t).1 * ((1 / (K : ℝ)) / β) := by ring
          linarith
        have hfac_nn : (0 : ℝ) ≤ 1 + (1 / (K : ℝ)) / β := by positivity
        calc
          D (st (t + 1)).1 ≤ D (st t).1 * (1 + (1 / (K : ℝ)) / β) := h1
          _ ≤ ((eCount : ℝ) * (1 + (1 / (K : ℝ)) / β) ^ t) * (1 + (1 / (K : ℝ)) / β) :=
              mul_le_mul_of_nonneg_right hD_prev hfac_nn
          _ = (eCount : ℝ) * (1 + (1 / (K : ℝ)) / β) ^ (t + 1) := by rw [pow_succ]; ring
      · rw [hstep_eq]
        have hdot := mwuIncCounts_dot_ge (c := (st t).1) hvalid.2.1 hvalid.2.2 (hxOpt_cov _ hmem)
        push_cast
        linarith
  obtain ⟨hD_T_le, hT_le_dot⟩ := hgrowth T le_rfl
  -- Lower bound on `D(st T)`: some entry equals `M`, so `(1 + 1 / K) ^ M ≤ D(st T)`.
  have hD_T_ge : (1 + 1 / (K : ℝ)) ^ M ≤ D (st T).1 := by
    obtain ⟨v, hv_mem, hv_ge⟩ := List.any_eq_true.mp hT_done
    have hv_ge' : M ≤ v := of_decide_eq_true hv_ge
    have hv_le' : v ≤ M := (hinv T).2.2.1 v hv_mem
    have hv_eq : v = M := le_antisymm hv_le' hv_ge'
    obtain ⟨e, he_lt, he_eq⟩ := List.getElem_of_mem hv_mem
    have he_range : e ∈ Finset.range eCount := Finset.mem_range.mpr ((hinv T).1 ▸ he_lt)
    have hget : (st T).1.getD e 0 = M := by
      rw [getD_zero_eq_getElem _ _ he_lt, he_eq, hv_eq]
    rw [← hget]
    dsimp only [D]
    exact Finset.single_le_sum (f := fun j ↦ (1 + 1 / (K : ℝ)) ^ ((st T).1.getD j 0))
      (fun _ _ ↦ by positivity) he_range
  -- Upper bound on `T`: `T ≤ M * opt`.
  set opt : ℝ := ∑ e ∈ Finset.range eCount, xOpt e
  have hT_le_Mopt : (T : ℝ) ≤ (M : ℝ) * opt := by
    have hsum_le : ∑ e ∈ Finset.range eCount, ((st T).1.getD e 0 : ℝ) * xOpt e ≤
        ∑ e ∈ Finset.range eCount, (M : ℝ) * xOpt e := by
      refine Finset.sum_le_sum fun e he' ↦ ?_
      have he_lt : e < (st T).1.length := (hinv T).1.symm ▸ Finset.mem_range.mp he'
      have hget : (st T).1.getD e 0 ≤ M := by
        rw [getD_zero_eq_getElem _ _ he_lt]
        exact (hinv T).2.2.1 _ (List.getElem_mem he_lt)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hget)
        (hxOpt_nn e (Finset.mem_range.mp he'))
    rw [← Finset.mul_sum] at hsum_le
    exact hT_le_dot.trans hsum_le
  -- Combine via `Real.log`:
  -- `M * log(1 + 1/K) ≤ log(eCount) + T * log(1 + (1/K)/β)`.
  set ε : ℝ := 1 / (K : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hlog_ineq : (M : ℝ) * Real.log (1 + ε) ≤
      Real.log (eCount : ℝ) + (T : ℝ) * Real.log (1 + ε / β) := by
    have hpow_le : (1 + ε) ^ M ≤ (eCount : ℝ) * (1 + ε / β) ^ T := hD_T_ge.trans hD_T_le
    have hlhs_pos : (0 : ℝ) < (1 + ε) ^ M := by positivity
    have hlog := Real.log_le_log hlhs_pos hpow_le
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    exact hlog
  have hlog_lb : ε / (1 + ε) ≤ Real.log (1 + ε) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + ε by positivity)
    have h2 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    linarith
  have hlog_ub1 : Real.log (eCount : ℝ) ≤ (eCount : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < eCount by positivity)
    linarith
  have hlog_ub2 : Real.log (1 + ε / β) ≤ ε / β := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε / β by positivity)
    linarith
  have hcomb : (M : ℝ) * (ε / (1 + ε)) ≤ (eCount : ℝ) + (M : ℝ) * opt * (ε / β) := by
    have h1 : (M : ℝ) * (ε / (1 + ε)) ≤ (M : ℝ) * Real.log (1 + ε) :=
      mul_le_mul_of_nonneg_left hlog_lb (by positivity)
    have h2 : (T : ℝ) * Real.log (1 + ε / β) ≤ (T : ℝ) * (ε / β) :=
      mul_le_mul_of_nonneg_left hlog_ub2 (by positivity)
    have h3 : (T : ℝ) * (ε / β) ≤ ((M : ℝ) * opt) * (ε / β) :=
      mul_le_mul_of_nonneg_right hT_le_Mopt (by positivity)
    linarith
  -- Plug in `K = 16 * eCount`, `M = 256 * eCount ^ 3`, `ε = 1 / (16 * eCount)` to finish!
  have he_pos : (0 : ℝ) < eCount := by positivity
  have he_ge1 : (1 : ℝ) ≤ eCount := by exact_mod_cast he
  have hK_eq : (K : ℝ) = 16 * (eCount : ℝ) := by dsimp [K, mwuK]; push_cast; ring
  have hM_eq : (M : ℝ) = 256 * (eCount : ℝ) ^ 3 := by dsimp [M, mwuM]; push_cast; ring
  have hMε_pos : (0 : ℝ) < (M : ℝ) * ε := by positivity
  -- Divide `hcomb` by `M * ε > 0`:
  -- `1 / (1 + ε) ≤ eCount / (M * ε) + opt / β`.
  have hdiv : 1 / (1 + ε) ≤ (eCount : ℝ) / ((M : ℝ) * ε) + opt / β := by
    have h1 : ((M : ℝ) * ε) * (1 / (1 + ε)) ≤
        ((M : ℝ) * ε) * ((eCount : ℝ) / ((M : ℝ) * ε) + opt / β) := by
      have hL : ((M : ℝ) * ε) * (1 / (1 + ε)) = (M : ℝ) * (ε / (1 + ε)) := by ring
      have hR : ((M : ℝ) * ε) * ((eCount : ℝ) / ((M : ℝ) * ε) + opt / β) =
          (eCount : ℝ) + (M : ℝ) * opt * (ε / β) := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left h1 hMε_pos
  have hterm1 : 1 - 1 / (16 * (eCount : ℝ)) < 1 / (1 + ε) := by
    dsimp [ε]
    rw [hK_eq]
    have hpos1 : (0 : ℝ) < 16 * (eCount : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < 1 + 1 / (16 * (eCount : ℝ)) := by positivity
    rw [lt_div_iff₀ hpos2]
    have hcalc : (1 - 1 / (16 * (eCount : ℝ))) * (1 + 1 / (16 * (eCount : ℝ))) =
        1 - (1 / (16 * (eCount : ℝ))) ^ 2 := by ring
    rw [hcalc]
    have hsq : (0 : ℝ) < (1 / (16 * (eCount : ℝ))) ^ 2 := by positivity
    linarith
  have hterm2 : (eCount : ℝ) / ((M : ℝ) * ε) = 1 / (16 * (eCount : ℝ)) := by
    dsimp [ε]
    rw [hM_eq, hK_eq]
    field_simp
    ring
  have hratio : 1 - 1 / (8 * (eCount : ℝ)) < opt / β := by
    have h1 : (1 - 1 / (16 * (eCount : ℝ))) - 1 / (16 * (eCount : ℝ)) =
        1 - 1 / (8 * (eCount : ℝ)) := by ring
    linarith
  have hmulβ : β * (1 - 1 / (8 * (eCount : ℝ))) < opt := by
    rw [lt_div_iff₀ hβ_pos] at hratio
    linarith
  have hopt_margin : opt < (opt + 1 / 4) * (1 - 1 / (8 * (eCount : ℝ))) := by
    have h1 : opt / (8 * (eCount : ℝ)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h2 : 1 / (32 * (eCount : ℝ)) ≤ 1 / 32 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : (opt + 1 / 4) * (1 - 1 / (8 * (eCount : ℝ))) =
        opt + 1 / 4 - opt / (8 * (eCount : ℝ)) - 1 / (32 * (eCount : ℝ)) := by ring
    linarith
  have hfac_pos : (0 : ℝ) < 1 - 1 / (8 * (eCount : ℝ)) := by
    have h1 : 1 / (8 * (eCount : ℝ)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  exact lt_of_mul_lt_mul_right (hmulβ.trans hopt_margin) hfac_pos.le

end

end Papers.arxiv_2409_08440
