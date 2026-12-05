module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Billboard Slot Selection under Zonal Influence Constraint", arXiv:2404.12913,
   https://arxiv.org/abs/2404.12913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2404_12913.Defs
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Papers.arxiv_2404_12913.SetCoverHardness

/-!
# Theorem 1: NP-Hardness and Constant-Factor Inapproximability of IBSSP

Formalizes Theorem 1 (`\label{Theorem1}`, `main.tex:92-94`) of Dildar Ali, Suman Banerjee, and
Yamuna Prasad, *Influential Billboard Slot Selection under Zonal Influence Constraint*
(`arXiv:2404.12913`):

> The Influential Billboard Slot Selection Problem Under Zonal Influence Constraint is NP-hard and
> hard to approximate with a constant factor algorithm.

We construct a polynomial-time gap-producing reduction `setCoverToIBSSP M` from
`Cslib.Complexity.SetCover` to bitstring-encoded IBSSP instances `EncodedIBSSP` (mapped to
`ZonalBillboardProblem` via `EncodedIBSSP.toProblem`) that are always well-formed, feasible,
zone-disjoint, and `{0, 1}`-valued, with optimal value `(M + 1) * n` on YES instances and `n` on
NO instances. This establishes:

* `theorem1_ibsspDecision_npHard`: `IBSSPDecision` is `NP`-hard (`Cslib.Complexity.NPHard`).
* `theorem1_gapIBSSP_npHard`: for every constant `c ∈ (0, 1)`, the gap promise problem `GapIBSSP c`
  is `NP`-hard (`Cslib.Complexity.PromiseProblem.NPHard`).
* `theorem1_P_eq_NP_of_const_approx` and `theorem1_no_const_approx_of_P_ne_NP`: for every constant
  `c > 0`, no polynomial-time `c`-approximation algorithm for IBSSP exists unless `P = NP`.
-/

public section

namespace Papers.arxiv_2404_12913

open Finset BigOperators Cslib.Complexity Turing.MultiTapeTM

/-! ### Bitstring-Encodable Rational IBSSP Instances -/

/-- A bitstring-encodable billboard slot with zone index, positive integer cost, and rational
trajectory influence probabilities `(num, den)` representing `num / den ∈ [0, 1]`. -/
@[ext]
structure EncodedSlot where
  /-- Zone index `z < numZones` to which this slot belongs. -/
  zone : ℕ
  /-- Positive integer selection cost `C(s)`. -/
  cost : ℕ
  /-- Rational influence probabilities `(num, den)` for each trajectory. -/
  probs : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- A bitstring-encodable IBSSP instance with rational influence probabilities and rational zonal
demands. -/
@[ext]
structure EncodedIBSSP where
  /-- Number of trajectories `|U|`. -/
  numTraj : ℕ
  /-- Number of geographic zones `|Z|`. -/
  numZones : ℕ
  /-- Available billboard slots. -/
  slots : List EncodedSlot
  /-- Total budget `B`. -/
  budget : ℕ
  /-- Rational zonal influence demands `(num, den)` for each zone. -/
  demands : List (ℕ × ℕ)
  deriving DecidableEq, Repr

private def slotToTuple (s : EncodedSlot) : ℕ × ℕ × List (ℕ × ℕ) :=
  (s.zone, s.cost, s.probs)

private def tupleToSlot (t : ℕ × ℕ × List (ℕ × ℕ)) : EncodedSlot :=
  ⟨t.1, t.2.1, t.2.2⟩

private abbrev encSlotTuple : ℕ × ℕ × List (ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat (encList (encPair encNat encNat)))

/-- Binary framing encoding of an `EncodedSlot`. -/
def encEncodedSlot : EncodedSlot ↪ List Bool :=
  ⟨fun s ↦ encSlotTuple (slotToTuple s), by
    intro a b h
    have ht := encSlotTuple.injective h
    cases a; cases b
    simp only [slotToTuple, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    rfl⟩

private def ibsspToTuple (x : EncodedIBSSP) :
    ℕ × ℕ × List EncodedSlot × ℕ × List (ℕ × ℕ) :=
  (x.numTraj, x.numZones, x.slots, x.budget, x.demands)

private def tupleToIBSSP (t : ℕ × ℕ × List EncodedSlot × ℕ × List (ℕ × ℕ)) : EncodedIBSSP :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

private abbrev encIBSSPTuple :
    ℕ × ℕ × List EncodedSlot × ℕ × List (ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat
    (encPair (encList encEncodedSlot) (encPair encNat (encList (encPair encNat encNat)))))

/-- Binary framing encoding of an `EncodedIBSSP`. -/
def encEncodedIBSSP : EncodedIBSSP ↪ List Bool :=
  ⟨fun x ↦ encIBSSPTuple (ibsspToTuple x), by
    intro a b h
    have ht := encIBSSPTuple.injective h
    cases a; cases b
    simp only [ibsspToTuple, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
    rfl⟩

/-- Binary encoding of a decision instance `(x, τ) : EncodedIBSSP × ℕ`. -/
abbrev encIBSSPDecision : EncodedIBSSP × ℕ ↪ List Bool :=
  encPair encEncodedIBSSP encNat

namespace EncodedIBSSP

/-- Well-formedness of an `EncodedIBSSP`: valid zone indices, positive slot costs, matching
probability/demand lengths, and rational probabilities in `[0, 1]` with positive denominators. -/
def WellFormed (x : EncodedIBSSP) : Prop :=
  x.demands.length = x.numZones ∧
  (∀ d ∈ x.demands, 0 < d.2) ∧
  ∀ s ∈ x.slots,
    s.zone < x.numZones ∧ 0 < s.cost ∧ s.probs.length = x.numTraj ∧
      ∀ p ∈ s.probs, p.1 ≤ p.2 ∧ 0 < p.2

/-- Interpret a well-formed `EncodedIBSSP` as a `ZonalBillboardProblem`. -/
noncomputable def toProblem (x : EncodedIBSSP) (hx : x.WellFormed) :
    ZonalBillboardProblem (Fin x.slots.length) (Fin x.numTraj) (Fin x.numZones) where
  prob s u :=
    let hs := hx.2.2 x.slots[s.1] (List.getElem_mem s.2)
    let p := x.slots[s.1].probs[u.1]'(by omega)
    (p.1 : ℝ) / (p.2 : ℝ)
  prob_nonneg s u := by
    dsimp only
    positivity
  prob_le_one s u := by
    dsimp only
    have hs := hx.2.2 x.slots[s.1] (List.getElem_mem s.2)
    have hp := hs.2.2.2 (x.slots[s.1].probs[u.1]'(by omega)) (List.getElem_mem _)
    have hpos : (0 : ℝ) < (x.slots[s.1].probs[u.1]'(by omega)).2 := by exact_mod_cast hp.2
    have hle : ((x.slots[s.1].probs[u.1]'(by omega)).1 : ℝ) ≤
        ((x.slots[s.1].probs[u.1]'(by omega)).2 : ℝ) := by exact_mod_cast hp.1
    exact (div_le_one hpos).2 hle
  cost s := x.slots[s.1].cost
  cost_pos s := (hx.2.2 x.slots[s.1] (List.getElem_mem s.2)).2.1
  zone s := ⟨x.slots[s.1].zone, (hx.2.2 x.slots[s.1] (List.getElem_mem s.2)).1⟩
  budget := x.budget
  demand z :=
    let d := x.demands[z.1]'(by have := hx.1; omega)
    (d.1 : ℝ) / (d.2 : ℝ)
  demand_nonneg z := by
    dsimp only
    positivity

/-- Convert a list of slot indices into the selected `Finset (Fin x.slots.length)`. -/
def selectSlots (x : EncodedIBSSP) (I : List ℕ) : Finset (Fin x.slots.length) :=
  Finset.univ.filter fun i : Fin x.slots.length ↦ (i : ℕ) ∈ I

/-- Membership characterization for `selectSlots`. -/
@[simp]
theorem mem_selectSlots (x : EncodedIBSSP) (I : List ℕ) (i : Fin x.slots.length) :
    i ∈ x.selectSlots I ↔ (i : ℕ) ∈ I := by
  simp [selectSlots]

end EncodedIBSSP

/-! ### Decision, Gap, and Approximation Problem Definitions -/

/-- **Decision version of IBSSP**: pairs `(x, τ)` such that `x` is well-formed and admits a
feasible billboard slot allocation of total influence at least `τ`. -/
def IBSSPDecision : Set (EncodedIBSSP × ℕ) :=
  {p | ∃ hx : p.1.WellFormed, ∃ S : Finset (Fin p.1.slots.length),
    (p.1.toProblem hx).IsFeasible S ∧ (p.2 : ℝ) ≤ (p.1.toProblem hx).influence S}

/-- **Gap promise version of IBSSP** with approximation factor `c`:
* YES: well-formed, feasible, zone-disjoint instances with `optInfluence ≥ τ`.
* NO: well-formed, feasible, zone-disjoint instances with `optInfluence ≤ c * τ < τ`. -/
def GapIBSSP (c : ℝ) : PromiseProblem (EncodedIBSSP × ℕ) where
  yes := {p | ∃ hx : p.1.WellFormed,
    (p.1.toProblem hx).IsZoneDisjoint ∧
    (p.1.toProblem hx).HasFeasible ∧
    (p.2 : ℝ) ≤ (p.1.toProblem hx).optInfluence}
  no := {p | ∃ hx : p.1.WellFormed,
    (p.1.toProblem hx).IsZoneDisjoint ∧
    (p.1.toProblem hx).HasFeasible ∧
    (p.1.toProblem hx).optInfluence ≤ c * (p.2 : ℝ) ∧
    c * (p.2 : ℝ) < (p.2 : ℝ)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro ⟨x, τ⟩ ⟨hx₁, -, -, hge⟩ ⟨hx₂, -, -, hle, hlt⟩
    have hEq : x.toProblem hx₁ = x.toProblem hx₂ := rfl
    rw [hEq] at hge
    linarith

/-- An algorithm `A : EncodedIBSSP → List ℕ` is a **`c`-approximation algorithm for IBSSP** if on
every well-formed feasible instance `x`, `A x` specifies a feasible slot subset whose influence is
at least `c * optInfluence`. -/
def IsIBSSPApprox (c : ℝ) (A : EncodedIBSSP → List ℕ) : Prop :=
  ∀ (x : EncodedIBSSP) (hx : x.WellFormed),
    (x.toProblem hx).HasFeasible →
      (x.toProblem hx).IsFeasible (x.selectSlots (A x)) ∧
        c * (x.toProblem hx).optInfluence ≤
          (x.toProblem hx).influence (x.selectSlots (A x))

/-! ### Auxiliary Polynomial-Time Building Blocks -/

private theorem computableInPolyTime_tupleToSlot :
    ComputableInPolyTime tupleToSlot encSlotTuple encEncodedSlot :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_ibsspToTuple :
    ComputableInPolyTime ibsspToTuple encEncodedIBSSP encIBSSPTuple :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_tupleToIBSSP :
    ComputableInPolyTime tupleToIBSSP encIBSSPTuple encEncodedIBSSP :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_encodedSlotMk {γ : Type} {enc : γ ↪ List Bool}
    {z c : γ → ℕ} {ps : γ → List (ℕ × ℕ)}
    (hz : ComputableInPolyTime z enc encNat)
    (hc : ComputableInPolyTime c enc encNat)
    (hps : ComputableInPolyTime ps enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ EncodedSlot.mk (z x) (c x) (ps x)) enc encEncodedSlot :=
  computableInPolyTime_tupleToSlot.comp (hz.prod (hc.prod hps))

private theorem computableInPolyTime_encodedIBSSPMk {γ : Type} {enc : γ ↪ List Bool}
    {nt nz b : γ → ℕ} {sl : γ → List EncodedSlot} {dm : γ → List (ℕ × ℕ)}
    (hnt : ComputableInPolyTime nt enc encNat)
    (hnz : ComputableInPolyTime nz enc encNat)
    (hsl : ComputableInPolyTime sl enc (encList encEncodedSlot))
    (hb : ComputableInPolyTime b enc encNat)
    (hdm : ComputableInPolyTime dm enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ EncodedIBSSP.mk (nt x) (nz x) (sl x) (b x) (dm x))
      enc encEncodedIBSSP :=
  computableInPolyTime_tupleToIBSSP.comp (hnt.prod (hnz.prod (hsl.prod (hb.prod hdm))))

private theorem computableInPolyTime_encodedIBSSPSlots :
    ComputableInPolyTime EncodedIBSSP.slots encEncodedIBSSP (encList encEncodedSlot) := by
  have h1 := (ComputableInPolyTime.snd encNat _).comp computableInPolyTime_ibsspToTuple
  have h2 := (ComputableInPolyTime.snd encNat _).comp h1
  exact (ComputableInPolyTime.fst (encList encEncodedSlot) _).comp h2

private def repeatAppend {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | m + 1, l => l ++ repeatAppend m l

private theorem length_repeatAppend {α : Type*} (M : ℕ) (l : List α) :
    (repeatAppend M l).length = M * l.length := by
  induction M with
  | zero => simp [repeatAppend]
  | succ m ih =>
    simp [repeatAppend, List.length_append, ih, Nat.succ_mul]
    omega

private theorem mem_repeatAppend_iff {α : Type*} {M : ℕ} {l : List α} {a : α} :
    a ∈ repeatAppend M l ↔ 0 < M ∧ a ∈ l := by
  induction M with
  | zero => simp [repeatAppend]
  | succ m ih =>
    simp only [repeatAppend, List.mem_append, ih, Nat.succ_pos, true_and]
    constructor
    · rintro (h | ⟨-, h⟩) <;> exact h
    · intro h; exact Or.inl h

private theorem computableInPolyTime_repeatAppend {α : Type} (enc : α ↪ List Bool) (M : ℕ) :
    ComputableInPolyTime (repeatAppend (α := α) M) (encList enc) (encList enc) := by
  induction M with
  | zero => exact ComputableInPolyTime.const ([] : List α)
  | succ m ih =>
    exact (ComputableInPolyTime.listAppend enc).comp (ComputableInPolyTime.id'.prod ih)

/-! ### Gap-Producing Polynomial-Time Reduction from `SetCover` to `IBSSP` -/

private def trivialYesIBSSP (M : ℕ) : EncodedIBSSP where
  numTraj := M + 1
  numZones := 2
  slots :=
    [ ⟨0, 1, (1, 1) :: List.replicate M (0, 1)⟩,
      ⟨1, 1, (0, 1) :: List.replicate M (1, 1)⟩ ]
  budget := 2
  demands := [(1, 1), (0, 1)]

private def mkCoverSlot (g : List ℕ) (zerosRew : List (ℕ × ℕ)) (A : List ℕ) : EncodedSlot :=
  ⟨0, 1, (g.map fun u ↦ if decide (u ∈ A) then (1, 1) else (0, 1)) ++ zerosRew⟩

private def mkFallbackSlot (M : ℕ) (p : SetSystem × ℕ) : EncodedSlot :=
  ⟨0, p.2 + 1,
    (p.1.ground.map fun _ ↦ (1, 1)) ++ repeatAppend M (p.1.ground.map fun _ ↦ (0, 1))⟩

private def mkRewardSlot (M : ℕ) (p : SetSystem × ℕ) : EncodedSlot :=
  ⟨1, 1,
    (p.1.ground.map fun _ ↦ (0, 1)) ++ repeatAppend M (p.1.ground.map fun _ ↦ (1, 1))⟩

private def setCoverToIBSSPNonempty (M : ℕ) (p : SetSystem × ℕ) : EncodedIBSSP where
  numTraj := (M + 1) * p.1.ground.length
  numZones := 2
  slots :=
    (p.1.sets.map (mkCoverSlot p.1.ground (repeatAppend M (p.1.ground.map fun _ ↦ (0, 1))))) ++
      [mkFallbackSlot M p, mkRewardSlot M p]
  budget := p.2 + 1
  demands := [(p.1.ground.length, 1), (0, 1)]

/-- Full polynomial-time gap-producing reduction `SetCover → EncodedIBSSP` with reward multiplier
`M`. -/
def setCoverToIBSSP (M : ℕ) (p : SetSystem × ℕ) : EncodedIBSSP :=
  if p.1.ground.isEmpty then trivialYesIBSSP M else setCoverToIBSSPNonempty M p

/-- Base trajectory scale `n = max 1 |S.ground|` of the reduction image. -/
def baseScale (p : SetSystem × ℕ) : ℕ :=
  if p.1.ground.isEmpty then 1 else p.1.ground.length

/-- Target influence threshold `(M + 1) * baseScale p` for the decision/gap reduction. -/
def setCoverThreshold (M : ℕ) (p : SetSystem × ℕ) : ℕ :=
  (M + 1) * baseScale p

private theorem baseScale_pos (p : SetSystem × ℕ) : 0 < baseScale p := by
  unfold baseScale
  split_ifs with h
  · exact Nat.one_pos
  · exact List.length_pos_iff.2 (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 h))

private abbrev encGroundZeros :=
  encPair (encList encNat) (encList (encPair encNat encNat))

private theorem computableInPolyTime_coverRow :
    ComputableInPolyTime
      (fun q : List ℕ × List ℕ ↦
        q.1.map fun u ↦ if decide (u ∈ q.2) then ((1 : ℕ), (1 : ℕ)) else (0, 1))
      (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat)) := by
  have hbit : ComputableInPolyTime
      (fun r : List ℕ × ℕ ↦ if decide (r.2 ∈ r.1) then ((1 : ℕ), (1 : ℕ)) else (0, 1))
      (encPair (encList encNat) encNat) (encPair encNat encNat) :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const ((1 : ℕ), (1 : ℕ)))
      (ComputableInPolyTime.const ((0 : ℕ), (1 : ℕ)))
  exact ComputableInPolyTime.mapWith hbit
    (ComputableInPolyTime.snd (encList encNat) (encList encNat))
    (ComputableInPolyTime.fst (encList encNat) (encList encNat))

private theorem computableInPolyTime_mkCoverSlot :
    ComputableInPolyTime
      (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ mkCoverSlot q.1.1 q.1.2 q.2)
      (encPair encGroundZeros (encList encNat)) encEncodedSlot := by
  have hg : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ q.1.1)
      (encPair encGroundZeros (encList encNat)) (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ q.1.2)
      (encPair encGroundZeros (encList encNat)) (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hA : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ q.2)
      (encPair encGroundZeros (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hrow := computableInPolyTime_coverRow.comp (hg.prod hA)
  exact computableInPolyTime_encodedSlotMk
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const 1)
    ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hrow.prod hz))

private theorem computableInPolyTime_mkFallbackSlot (M : ℕ) :
    ComputableInPolyTime (mkFallbackSlot M) encSetCover encEncodedSlot := by
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2 + 1) encSetCover encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 1)
  have honesG : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.map fun _ ↦ (1, 1))
      encSetCover (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const ((1 : ℕ), (1 : ℕ)))).comp hground
  have hzerosG : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.map fun _ ↦ (0, 1))
      encSetCover (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const ((0 : ℕ), (1 : ℕ)))).comp hground
  have hzerosRew := (computableInPolyTime_repeatAppend (encPair encNat encNat) M).comp hzerosG
  exact computableInPolyTime_encodedSlotMk (ComputableInPolyTime.const 0) hb
    ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (honesG.prod hzerosRew))

private theorem computableInPolyTime_mkRewardSlot (M : ℕ) :
    ComputableInPolyTime (mkRewardSlot M) encSetCover encEncodedSlot := by
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (ComputableInPolyTime.fst _ _)
  have hzerosG : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.map fun _ ↦ (0, 1))
      encSetCover (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const ((0 : ℕ), (1 : ℕ)))).comp hground
  have honesG : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.map fun _ ↦ (1, 1))
      encSetCover (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const ((1 : ℕ), (1 : ℕ)))).comp hground
  have honesRew := (computableInPolyTime_repeatAppend (encPair encNat encNat) M).comp honesG
  exact computableInPolyTime_encodedSlotMk (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const 1)
    ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hzerosG.prod honesRew))

private theorem computableInPolyTime_nonemptyCoverSlots (M : ℕ) :
    ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦
        p.1.sets.map (mkCoverSlot p.1.ground (repeatAppend M (p.1.ground.map fun _ ↦ (0, 1)))))
      encSetCover (encList encEncodedSlot) := by
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (ComputableInPolyTime.fst _ _)
  have hsets : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets)
      encSetCover (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets.comp (ComputableInPolyTime.fst _ _)
  have hzerosG : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.map fun _ ↦ (0, 1))
      encSetCover (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const ((0 : ℕ), (1 : ℕ)))).comp hground
  have hzerosRew := (computableInPolyTime_repeatAppend (encPair encNat encNat) M).comp hzerosG
  exact ComputableInPolyTime.mapWith computableInPolyTime_mkCoverSlot (hground.prod hzerosRew) hsets

private theorem computableInPolyTime_nonemptyTailSlots (M : ℕ) :
    ComputableInPolyTime (fun p : SetSystem × ℕ ↦ [mkFallbackSlot M p, mkRewardSlot M p])
      encSetCover (encList encEncodedSlot) :=
  (computableInPolyTime_mkFallbackSlot M).cons'
    ((computableInPolyTime_mkRewardSlot M).cons'
      (ComputableInPolyTime.const (encOut := encList encEncodedSlot) ([] : List EncodedSlot)))

private theorem computableInPolyTime_setCoverToIBSSPNonempty (M : ℕ) :
    ComputableInPolyTime (setCoverToIBSSPNonempty M) encSetCover encEncodedIBSSP := by
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (ComputableInPolyTime.fst _ _)
  have hlen : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.length)
      encSetCover encNat :=
    ComputableInPolyTime.length_list_binary' hground
  have hnt : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ (M + 1) * p.1.ground.length)
      encSetCover encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const (M + 1)).prod hlen)
  have hb : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2 + 1) encSetCover encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 1)
  have hslots : ComputableInPolyTime (fun p ↦ (setCoverToIBSSPNonempty M p).slots)
      encSetCover (encList encEncodedSlot) :=
    (computableInPolyTime_nonemptyCoverSlots M).listAppend'
      (computableInPolyTime_nonemptyTailSlots M)
  have hdem : ComputableInPolyTime
      (fun p : SetSystem × ℕ ↦ [(p.1.ground.length, (1 : ℕ)), ((0 : ℕ), (1 : ℕ))])
      encSetCover (encList (encPair encNat encNat)) :=
    (hlen.prod (ComputableInPolyTime.const 1)).cons'
      (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat))
        ([((0 : ℕ), (1 : ℕ))] : List (ℕ × ℕ)))
  exact computableInPolyTime_encodedIBSSPMk hnt (ComputableInPolyTime.const 2) hslots hb hdem

/-- The reduction `setCoverToIBSSP M` is polynomial-time computable for every fixed `M : ℕ`. -/
theorem computableInPolyTime_setCoverToIBSSP (M : ℕ) :
    ComputableInPolyTime (setCoverToIBSSP M) encSetCover encEncodedIBSSP := by
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (ComputableInPolyTime.fst _ _)
  have hempty : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.isEmpty)
      encSetCover encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hground
  exact ComputableInPolyTime.ite' hempty (ComputableInPolyTime.const (trivialYesIBSSP M))
    (computableInPolyTime_setCoverToIBSSPNonempty M)

/-- The threshold function `setCoverThreshold M` is polynomial-time computable. -/
theorem computableInPolyTime_setCoverThreshold (M : ℕ) :
    ComputableInPolyTime (setCoverThreshold M) encSetCover encNat := by
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (ComputableInPolyTime.fst _ _)
  have hempty : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.isEmpty)
      encSetCover encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hground
  have hlen : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.length)
      encSetCover encNat :=
    ComputableInPolyTime.length_list_binary' hground
  have hbase : ComputableInPolyTime baseScale encSetCover encNat :=
    ComputableInPolyTime.ite' hempty (ComputableInPolyTime.const 1) hlen
  exact ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const (M + 1)).prod hbase)

/-! ### Correctness Properties of `trivialYesIBSSP` and `setCoverToIBSSPNonempty` -/

private theorem trivialYesIBSSP_wellFormed (M : ℕ) : (trivialYesIBSSP M).WellFormed := by
  refine ⟨rfl, ?_, ?_⟩
  · intro d hd
    simp only [trivialYesIBSSP, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  · intro s hs
    simp only [trivialYesIBSSP, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨by simp [trivialYesIBSSP], by simp, by simp [trivialYesIBSSP], ?_⟩
      intro p hp
      simp only [List.mem_cons, List.mem_replicate] at hp
      rcases hp with rfl | ⟨-, rfl⟩ <;> omega
    · refine ⟨by simp [trivialYesIBSSP], by simp, by simp [trivialYesIBSSP], ?_⟩
      intro p hp
      simp only [List.mem_cons, List.mem_replicate] at hp
      rcases hp with rfl | ⟨-, rfl⟩ <;> omega

private theorem setCoverToIBSSPNonempty_wellFormed (M : ℕ) (p : SetSystem × ℕ) :
    (setCoverToIBSSPNonempty M p).WellFormed := by
  refine ⟨rfl, ?_, ?_⟩
  · intro d hd
    simp only [setCoverToIBSSPNonempty, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  · intro s hs
    simp only [setCoverToIBSSPNonempty, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with ⟨A, -, rfl⟩ | rfl | rfl
    · refine ⟨by simp [setCoverToIBSSPNonempty, mkCoverSlot], by simp [mkCoverSlot], ?_, ?_⟩
      · simp [setCoverToIBSSPNonempty, mkCoverSlot, List.length_append, length_repeatAppend,
          Nat.succ_mul]
        omega
      · intro q hq
        simp only [mkCoverSlot, List.mem_append, List.mem_map, mem_repeatAppend_iff] at hq
        rcases hq with ⟨u, -, rfl⟩ | ⟨-, -, -, rfl⟩
        · split_ifs <;> omega
        · omega
    · refine ⟨by simp [setCoverToIBSSPNonempty, mkFallbackSlot], by simp [mkFallbackSlot], ?_, ?_⟩
      · simp [setCoverToIBSSPNonempty, mkFallbackSlot, List.length_append, length_repeatAppend,
          Nat.succ_mul]
        omega
      · intro q hq
        simp only [mkFallbackSlot, List.mem_append, List.mem_map, mem_repeatAppend_iff] at hq
        rcases hq with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> omega
    · refine ⟨by simp [setCoverToIBSSPNonempty, mkRewardSlot], by simp [mkRewardSlot], ?_, ?_⟩
      · simp [setCoverToIBSSPNonempty, mkRewardSlot, List.length_append, length_repeatAppend,
          Nat.succ_mul]
        omega
      · intro q hq
        simp only [mkRewardSlot, List.mem_append, List.mem_map, mem_repeatAppend_iff] at hq
        rcases hq with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> omega

/-- Every reduction output `setCoverToIBSSP M p` is well-formed. -/
theorem setCoverToIBSSP_wellFormed (M : ℕ) (p : SetSystem × ℕ) :
    (setCoverToIBSSP M p).WellFormed := by
  unfold setCoverToIBSSP
  split_ifs
  · exact trivialYesIBSSP_wellFormed M
  · exact setCoverToIBSSPNonempty_wellFormed M p

private theorem setCoverToIBSSP_cases {M : ℕ} {p : SetSystem × ℕ}
    (Q : ∀ x : EncodedIBSSP, x.WellFormed → Prop)
    (h1 : p.1.ground.isEmpty = true → Q (trivialYesIBSSP M) (trivialYesIBSSP_wellFormed M))
    (h2 : p.1.ground.isEmpty = false →
      Q (setCoverToIBSSPNonempty M p) (setCoverToIBSSPNonempty_wellFormed M p)) :
    Q (setCoverToIBSSP M p) (setCoverToIBSSP_wellFormed M p) := by
  cases he : p.1.ground.isEmpty
  · have hEq : setCoverToIBSSP M p = setCoverToIBSSPNonempty M p := by
      simp [setCoverToIBSSP, he]
    exact Eq.ndrec (motive := fun x ↦ ∀ hx : x.WellFormed, Q x hx)
      (fun _ ↦ h2 he) hEq.symm (setCoverToIBSSP_wellFormed M p)
  · have hEq : setCoverToIBSSP M p = trivialYesIBSSP M := by
      simp [setCoverToIBSSP, he]
    exact Eq.ndrec (motive := fun x ↦ ∀ hx : x.WellFormed, Q x hx)
      (fun _ ↦ h1 he) hEq.symm (setCoverToIBSSP_wellFormed M p)

private theorem getElem_repeatAppend_map_const {α β : Type*} (M : ℕ) (l : List α) (c : β)
    {j : ℕ} (hj : j < (repeatAppend M (l.map fun _ ↦ c)).length) :
    (repeatAppend M (l.map fun _ ↦ c))[j]'hj = c := by
  have hmem := List.getElem_mem hj
  rw [mem_repeatAppend_iff, List.mem_map] at hmem
  obtain ⟨-, -, -, hc⟩ := hmem
  exact hc.symm

private theorem card_ground_filter (M : ℕ) (p : SetSystem × ℕ) :
    (Finset.univ.filter fun u : Fin (setCoverToIBSSPNonempty M p).numTraj ↦
      u.1 < p.1.ground.length).card = p.1.ground.length := by
  have hle : p.1.ground.length ≤ (setCoverToIBSSPNonempty M p).numTraj := by
    simp only [setCoverToIBSSPNonempty]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos M)
  refine (Finset.card_bij (fun (u : Fin (setCoverToIBSSPNonempty M p).numTraj) _ ↦ u.1)
    (fun u hu ↦ Finset.mem_range.2 (Finset.mem_filter.1 hu).2)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.1 hj) hle⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩, rfl⟩)).trans
    (Finset.card_range _)

private theorem trivialYesIBSSP_prob_slot0 (M : ℕ) (u : Fin (trivialYesIBSSP M).numTraj) :
    ((trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)).prob
      ⟨0, by simp [trivialYesIBSSP]⟩ u =
      if u.1 = 0 then 1 else 0 := by
  simp only [EncodedIBSSP.toProblem, trivialYesIBSSP]
  cases u with
  | mk j hj =>
    cases j with
    | zero => simp
    | succ k => simp

private theorem trivialYesIBSSP_prob_slot1 (M : ℕ) (u : Fin (trivialYesIBSSP M).numTraj) :
    ((trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)).prob
      ⟨1, by simp [trivialYesIBSSP]⟩ u =
      if u.1 = 0 then 0 else 1 := by
  simp only [EncodedIBSSP.toProblem, trivialYesIBSSP]
  cases u with
  | mk j hj =>
    cases j with
    | zero => simp
    | succ k => simp

private theorem nonempty_slots_length (M : ℕ) (p : SetSystem × ℕ) :
    (setCoverToIBSSPNonempty M p).slots.length = p.1.sets.length + 2 := by
  simp [setCoverToIBSSPNonempty]

private theorem nonempty_slot_cover (M : ℕ) (p : SetSystem × ℕ)
    {s : Fin (setCoverToIBSSPNonempty M p).slots.length} (hlt : s.1 < p.1.sets.length) :
    (setCoverToIBSSPNonempty M p).slots[s.1] =
      mkCoverSlot p.1.ground (repeatAppend M (p.1.ground.map fun _ ↦ (0, 1)))
        (p.1.sets[s.1]'hlt) := by
  simp only [setCoverToIBSSPNonempty]
  rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]

private theorem nonempty_slot_fallback (M : ℕ) (p : SetSystem × ℕ)
    {s : Fin (setCoverToIBSSPNonempty M p).slots.length} (hfall : s.1 = p.1.sets.length) :
    (setCoverToIBSSPNonempty M p).slots[s.1] = mkFallbackSlot M p := by
  simp only [setCoverToIBSSPNonempty]
  rw [List.getElem_append_right (by simp [hfall])]
  simp [hfall]

private theorem nonempty_slot_reward (M : ℕ) (p : SetSystem × ℕ)
    {s : Fin (setCoverToIBSSPNonempty M p).slots.length} (hlast : s.1 = p.1.sets.length + 1) :
    (setCoverToIBSSPNonempty M p).slots[s.1] = mkRewardSlot M p := by
  simp only [setCoverToIBSSPNonempty]
  rw [List.getElem_append_right (by simp [hlast])]
  have hidx : s.1 - p.1.sets.length = 1 := by omega
  simp [hidx]

private theorem nonempty_prob_coverSlot (M : ℕ) (p : SetSystem × ℕ)
    {s : Fin (setCoverToIBSSPNonempty M p).slots.length} (hlt : s.1 < p.1.sets.length)
    (u : Fin (setCoverToIBSSPNonempty M p).numTraj) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).prob s u =
      if hu : u.1 < p.1.ground.length then
        if p.1.ground[u.1]'hu ∈ p.1.sets[s.1]'hlt then 1 else 0
      else 0 := by
  simp only [EncodedIBSSP.toProblem, nonempty_slot_cover M p hlt, mkCoverSlot]
  split_ifs with hu hmem
  · rw [List.getElem_append_left (by simp [hu]), List.getElem_map]
    simp [hmem]
  · rw [List.getElem_append_left (by simp [hu]), List.getElem_map]
    simp [hmem]
  · rw [List.getElem_append_right (by simp; omega), getElem_repeatAppend_map_const]
    norm_num

private theorem nonempty_prob_fallback (M : ℕ) (p : SetSystem × ℕ)
    {s : Fin (setCoverToIBSSPNonempty M p).slots.length} (hfall : s.1 = p.1.sets.length)
    (u : Fin (setCoverToIBSSPNonempty M p).numTraj) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).prob s u =
      if u.1 < p.1.ground.length then 1 else 0 := by
  simp only [EncodedIBSSP.toProblem, nonempty_slot_fallback M p hfall, mkFallbackSlot]
  split_ifs with hu
  · rw [List.getElem_append_left (by simp [hu]), List.getElem_map]
    norm_num
  · rw [List.getElem_append_right (by simp; omega), getElem_repeatAppend_map_const]
    norm_num

private theorem nonempty_prob_reward (M : ℕ) (p : SetSystem × ℕ)
    {s : Fin (setCoverToIBSSPNonempty M p).slots.length} (hlast : s.1 = p.1.sets.length + 1)
    (u : Fin (setCoverToIBSSPNonempty M p).numTraj) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).prob s u =
      if u.1 < p.1.ground.length then 0 else 1 := by
  simp only [EncodedIBSSP.toProblem, nonempty_slot_reward M p hlast, mkRewardSlot]
  split_ifs with hu
  · rw [List.getElem_append_left (by simp [hu]), List.getElem_map]
    norm_num
  · rw [List.getElem_append_right (by simp; omega), getElem_repeatAppend_map_const]
    norm_num

private theorem nonempty_prob_zero_one (M : ℕ) (p : SetSystem × ℕ)
    (s : Fin (setCoverToIBSSPNonempty M p).slots.length)
    (u : Fin (setCoverToIBSSPNonempty M p).numTraj) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).prob s u =
      0 ∨
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).prob s u =
      1 := by
  have hlen := nonempty_slots_length M p
  by_cases hlast : s.1 = p.1.sets.length + 1
  · rw [nonempty_prob_reward M p hlast]; split_ifs <;> simp
  · by_cases hfall : s.1 = p.1.sets.length
    · rw [nonempty_prob_fallback M p hfall]; split_ifs <;> simp
    · have hlt : s.1 < p.1.sets.length := by omega
      rw [nonempty_prob_coverSlot M p hlt]; split_ifs <;> simp

private theorem nonempty_zone_eq (M : ℕ) (p : SetSystem × ℕ)
    (s : Fin (setCoverToIBSSPNonempty M p).slots.length) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).zone s =
      if s.1 = p.1.sets.length + 1 then ⟨1, by simp [setCoverToIBSSPNonempty]⟩
      else ⟨0, by simp [setCoverToIBSSPNonempty]⟩ := by
  have hlen := nonempty_slots_length M p
  ext
  simp only [EncodedIBSSP.toProblem]
  by_cases hlast : s.1 = p.1.sets.length + 1
  · rw [ite_eq_left hlast, nonempty_slot_reward M p hlast]; simp [mkRewardSlot]
  · rw [ite_eq_right hlast]
    by_cases hfall : s.1 = p.1.sets.length
    · rw [nonempty_slot_fallback M p hfall]; simp [mkFallbackSlot]
    · have hlt : s.1 < p.1.sets.length := by omega
      rw [nonempty_slot_cover M p hlt]; simp [mkCoverSlot]

private theorem nonempty_cost_eq (M : ℕ) (p : SetSystem × ℕ)
    (s : Fin (setCoverToIBSSPNonempty M p).slots.length) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).cost s =
      if s.1 = p.1.sets.length then p.2 + 1 else 1 := by
  have hlen := nonempty_slots_length M p
  simp only [EncodedIBSSP.toProblem]
  by_cases hfall : s.1 = p.1.sets.length
  · rw [ite_eq_left hfall, nonempty_slot_fallback M p hfall]; simp [mkFallbackSlot]
  · rw [ite_eq_right hfall]
    by_cases hlast : s.1 = p.1.sets.length + 1
    · rw [nonempty_slot_reward M p hlast]; simp [mkRewardSlot]
    · have hlt : s.1 < p.1.sets.length := by omega
      rw [nonempty_slot_cover M p hlt]; simp [mkCoverSlot]

private theorem trivialYesIBSSP_isZoneDisjoint (M : ℕ) :
    ((trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)).IsZoneDisjoint := by
  rw [ZonalBillboardProblem.isZoneDisjoint_iff]
  intro u s₁ s₂ h₁ h₂
  have hcases : ∀ s : Fin (trivialYesIBSSP M).slots.length,
      s = ⟨0, by simp [trivialYesIBSSP]⟩ ∨ s = ⟨1, by simp [trivialYesIBSSP]⟩ := by
    intro ⟨i, hi⟩
    have hi2 : i < 2 := by simpa [trivialYesIBSSP] using hi
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases s₁ with rfl | rfl <;> rcases hcases s₂ with rfl | rfl
  · rfl
  · rw [trivialYesIBSSP_prob_slot0] at h₁
    rw [trivialYesIBSSP_prob_slot1] at h₂
    split_ifs at h₁ h₂ <;> contradiction
  · rw [trivialYesIBSSP_prob_slot1] at h₁
    rw [trivialYesIBSSP_prob_slot0] at h₂
    split_ifs at h₁ h₂ <;> contradiction
  · rfl

private theorem nonempty_isZoneDisjoint (M : ℕ) (p : SetSystem × ℕ) :
    ((setCoverToIBSSPNonempty M p).toProblem
      (setCoverToIBSSPNonempty_wellFormed M p)).IsZoneDisjoint := by
  rw [ZonalBillboardProblem.isZoneDisjoint_iff]
  intro u s₁ s₂ h₁ h₂
  have hlen := nonempty_slots_length M p
  have hprob_lt : ∀ s : Fin (setCoverToIBSSPNonempty M p).slots.length,
      ((setCoverToIBSSPNonempty M p).toProblem
        (setCoverToIBSSPNonempty_wellFormed M p)).prob s u ≠ 0 →
      (s.1 = p.1.sets.length + 1 ↔ ¬ u.1 < p.1.ground.length) := by
    intro s hs
    by_cases hlast : s.1 = p.1.sets.length + 1
    · rw [nonempty_prob_reward M p hlast] at hs
      constructor
      · intro _ hu; rw [ite_eq_left hu] at hs; exact hs rfl
      · intro _; exact hlast
    · by_cases hfall : s.1 = p.1.sets.length
      · rw [nonempty_prob_fallback M p hfall] at hs
        constructor
        · intro h; exact (hlast h).elim
        · intro hnu; rw [ite_eq_right hnu] at hs; exact (hs rfl).elim
      · have hlt : s.1 < p.1.sets.length := by omega
        rw [nonempty_prob_coverSlot M p hlt] at hs
        constructor
        · intro h; exact (hlast h).elim
        · intro hnu; rw [dite_eq_right hnu] at hs; exact (hs rfl).elim
  have heq : (s₁.1 = p.1.sets.length + 1) ↔ (s₂.1 = p.1.sets.length + 1) :=
    (hprob_lt s₁ h₁).trans (hprob_lt s₂ h₂).symm
  rw [nonempty_zone_eq, nonempty_zone_eq]
  by_cases h1 : s₁.1 = p.1.sets.length + 1
  · rw [ite_eq_left h1, ite_eq_left (heq.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt heq.2 h1)]

/-- Every reduction output `setCoverToIBSSP M p` is zone-disjoint. -/
theorem setCoverToIBSSP_isZoneDisjoint (M : ℕ) (p : SetSystem × ℕ) :
    ((setCoverToIBSSP M p).toProblem (setCoverToIBSSP_wellFormed M p)).IsZoneDisjoint :=
  setCoverToIBSSP_cases (fun x hx ↦ (x.toProblem hx).IsZoneDisjoint)
    (fun _ ↦ trivialYesIBSSP_isZoneDisjoint M) (fun _ ↦ nonempty_isZoneDisjoint M p)

private theorem trivialYesIBSSP_univ_feasible (M : ℕ) :
    ((trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)).IsFeasible Finset.univ := by
  let P := (trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)
  rw [ZonalBillboardProblem.isFeasible_iff]
  refine ⟨?_, ?_⟩
  · rw [P.totalCost_eq_sum]
    have huniv : (Finset.univ : Finset (Fin (trivialYesIBSSP M).slots.length)) =
        {⟨0, by simp [trivialYesIBSSP]⟩, ⟨1, by simp [trivialYesIBSSP]⟩} := by
      ext ⟨i, hi⟩
      have hi2 : i < 2 := by simpa [trivialYesIBSSP] using hi
      have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl <;> simp
    have hne01 : (⟨0, by simp [trivialYesIBSSP]⟩ : Fin (trivialYesIBSSP M).slots.length) ≠
        ⟨1, by simp [trivialYesIBSSP]⟩ := fun h ↦ by
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    rw [huniv, Finset.sum_pair hne01]
    simp [P, EncodedIBSSP.toProblem, trivialYesIBSSP]
  · intro ⟨z, hz⟩
    have hz2 : z < 2 := by simpa [trivialYesIBSSP] using hz
    have h01 : z = 0 ∨ z = 1 := by omega
    rcases h01 with rfl | rfl
    · have hzs : P.zoneSlots ⟨0, hz⟩ Finset.univ = {⟨0, by simp [trivialYesIBSSP]⟩} := by
        ext ⟨i, hi⟩
        have hi2 : i < 2 := by simpa [trivialYesIBSSP] using hi
        have hi01 : i = 0 ∨ i = 1 := by omega
        rw [ZonalBillboardProblem.mem_zoneSlots]
        rcases hi01 with rfl | rfl
        · simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
          exact iff_of_true
            (Fin.ext (by simp [P, EncodedIBSSP.toProblem, trivialYesIBSSP])) trivial
        · simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
          · intro h; have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
      rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
        ZonalBillboardProblem.zonalInfluence_eq, hzs, BillboardInfluenceModel.influence_singleton]
      have hsum : ∑ u : Fin (trivialYesIBSSP M).numTraj,
          P.prob ⟨0, by simp [trivialYesIBSSP]⟩ u = 1 := by
        dsimp only [P]
        simp_rw [trivialYesIBSSP_prob_slot0]
        let u0 : Fin (trivialYesIBSSP M).numTraj := ⟨0, by change 0 < M + 1; omega⟩
        have hite : ∀ x : Fin (trivialYesIBSSP M).numTraj,
            (if x.1 = 0 then (1 : ℝ) else 0) = if x = u0 then 1 else 0 := fun x ↦ by
          simp [u0, Fin.ext_iff]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ u0]
        simp
      rw [hsum]
      simp [EncodedIBSSP.toProblem, trivialYesIBSSP]
    · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff]
      have hd0 : P.demand ⟨1, hz⟩ = 0 := by
        simp [P, EncodedIBSSP.toProblem, trivialYesIBSSP]
      rw [hd0]
      exact P.zonalInfluence_nonneg _ _

private theorem nonempty_fallback_feasible (M : ℕ) (p : SetSystem × ℕ) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).IsFeasible
      {⟨p.1.sets.length, by rw [nonempty_slots_length]; omega⟩} := by
  let P := (setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)
  let fall : Fin (setCoverToIBSSPNonempty M p).slots.length :=
    ⟨p.1.sets.length, by rw [nonempty_slots_length]; omega⟩
  rw [ZonalBillboardProblem.isFeasible_iff]
  refine ⟨?_, ?_⟩
  · rw [P.totalCost_singleton, nonempty_cost_eq]
    simp [EncodedIBSSP.toProblem, setCoverToIBSSPNonempty]
  · intro ⟨z, hz⟩
    have hz2 : z < 2 := by simpa [setCoverToIBSSPNonempty] using hz
    have h01 : z = 0 ∨ z = 1 := by omega
    rcases h01 with rfl | rfl
    · have hzs : P.zoneSlots ⟨0, hz⟩ {fall} = {fall} := by
        ext s
        simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · rintro rfl
          refine ⟨rfl, ?_⟩
          rw [nonempty_zone_eq]
          simp [fall]
      rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
        ZonalBillboardProblem.zonalInfluence_eq, hzs, BillboardInfluenceModel.influence_singleton]
      have hsum : ∑ u : Fin (setCoverToIBSSPNonempty M p).numTraj, P.prob fall u =
          (p.1.ground.length : ℝ) := by
        dsimp only [P]
        simp_rw [nonempty_prob_fallback M p (rfl : fall.1 = p.1.sets.length)]
        rw [Finset.sum_boole]
        exact_mod_cast card_ground_filter M p
      rw [hsum]
      simp [EncodedIBSSP.toProblem, setCoverToIBSSPNonempty]
    · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff]
      have hd0 : P.demand ⟨1, hz⟩ = 0 := by
        simp [P, EncodedIBSSP.toProblem, setCoverToIBSSPNonempty]
      rw [hd0]
      exact P.zonalInfluence_nonneg _ _

/-- Every reduction output `setCoverToIBSSP M p` is always feasible. -/
theorem setCoverToIBSSP_hasFeasible (M : ℕ) (p : SetSystem × ℕ) :
    ((setCoverToIBSSP M p).toProblem (setCoverToIBSSP_wellFormed M p)).HasFeasible :=
  setCoverToIBSSP_cases (fun x hx ↦ (x.toProblem hx).HasFeasible)
    (fun _ ↦ (ZonalBillboardProblem.hasFeasible_iff _).2
      ⟨Finset.univ, trivialYesIBSSP_univ_feasible M⟩)
    (fun _ ↦ (ZonalBillboardProblem.hasFeasible_iff _).2 ⟨_, nonempty_fallback_feasible M p⟩)

/-- Every reduction output `setCoverToIBSSP M p` has at least one slot. -/
theorem setCoverToIBSSP_slots_length_pos (M : ℕ) (p : SetSystem × ℕ) :
    0 < (setCoverToIBSSP M p).slots.length := by
  unfold setCoverToIBSSP
  split_ifs
  · simp [trivialYesIBSSP]
  · rw [nonempty_slots_length]; omega

private theorem trivialYesIBSSP_influence_le_of_last_notMem (M : ℕ)
    {C : Finset (Fin (trivialYesIBSSP M).slots.length)}
    (hnot : (⟨1, by simp [trivialYesIBSSP]⟩ : Fin (trivialYesIBSSP M).slots.length) ∉ C) :
    ((trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)).influence C ≤ 1 := by
  let P := (trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)
  have hsub : C ⊆ {⟨0, by simp [trivialYesIBSSP]⟩} := by
    intro ⟨i, hi⟩ hmem
    have hi2 : i < 2 := by simpa [trivialYesIBSSP] using hi
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · simp
    · exact (hnot hmem).elim
  calc
    P.influence C ≤ P.influence {⟨0, by simp [trivialYesIBSSP]⟩} := P.influence_mono hsub
    _ = ∑ u : Fin (trivialYesIBSSP M).numTraj, P.prob ⟨0, by simp [trivialYesIBSSP]⟩ u :=
      P.influence_singleton _
    _ = 1 := by
      dsimp only [P]
      simp_rw [trivialYesIBSSP_prob_slot0]
      let u0 : Fin (trivialYesIBSSP M).numTraj := ⟨0, by change 0 < M + 1; omega⟩
      have hite : ∀ x : Fin (trivialYesIBSSP M).numTraj,
          (if x.1 = 0 then (1 : ℝ) else 0) = if x = u0 then 1 else 0 := fun x ↦ by
        simp [u0, Fin.ext_iff]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ u0]
      simp

private theorem nonempty_influence_le_of_last_notMem (M : ℕ) (p : SetSystem × ℕ)
    {C : Finset (Fin (setCoverToIBSSPNonempty M p).slots.length)}
    (hnot : (⟨p.1.sets.length + 1, by rw [nonempty_slots_length]; omega⟩ :
      Fin (setCoverToIBSSPNonempty M p).slots.length) ∉ C) :
    ((setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)).influence C ≤
      (p.1.ground.length : ℝ) := by
  let P := (setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)
  have hlen := nonempty_slots_length M p
  have hzero : ∀ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
      ¬ u.1 < p.1.ground.length → P.trajInfluence C u = 0 := by
    intro u hnu
    refine P.trajInfluence_eq_zero_of_prob_zero fun s hs ↦ ?_
    have hsne : s.1 ≠ p.1.sets.length + 1 := fun heq ↦ by
      have hs_eq : s = ⟨p.1.sets.length + 1, by rw [hlen]; omega⟩ := Fin.ext heq
      exact hnot (hs_eq ▸ hs)
    by_cases hfall : s.1 = p.1.sets.length
    · rw [nonempty_prob_fallback M p hfall, ite_eq_right hnu]
    · have hlt : s.1 < p.1.sets.length := by omega
      rw [nonempty_prob_coverSlot M p hlt, dite_eq_right hnu]
  calc
    P.influence C = ∑ u : Fin (setCoverToIBSSPNonempty M p).numTraj, P.trajInfluence C u :=
      P.influence_eq_sum C
    _ ≤ ∑ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
        if u.1 < p.1.ground.length then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      split_ifs with hu
      · exact P.trajInfluence_le_one C u
      · rw [hzero u hu]
    _ = (p.1.ground.length : ℝ) := by
      rw [Finset.sum_boole]
      exact_mod_cast card_ground_filter M p

private theorem setCoverToIBSSP_influence_le_baseScale_of_last_notMem (M : ℕ) (p : SetSystem × ℕ) :
    ∀ (C : Finset (Fin (setCoverToIBSSP M p).slots.length)),
      (⟨(setCoverToIBSSP M p).slots.length - 1,
        Nat.sub_lt (setCoverToIBSSP_slots_length_pos M p) Nat.one_pos⟩ :
        Fin (setCoverToIBSSP M p).slots.length) ∉ C →
      ((setCoverToIBSSP M p).toProblem (setCoverToIBSSP_wellFormed M p)).influence C ≤
        (baseScale p : ℝ) :=
  setCoverToIBSSP_cases
    (fun x hx ↦ ∀ (hl : 0 < x.slots.length) (C : Finset (Fin x.slots.length)),
      (⟨x.slots.length - 1, Nat.sub_lt hl Nat.one_pos⟩ : Fin x.slots.length) ∉ C →
      (x.toProblem hx).influence C ≤ (baseScale p : ℝ))
    (fun he hl C hnot ↦ by
      have hb : baseScale p = 1 := by simp [baseScale, he]
      rw [hb, Nat.cast_one]
      exact trivialYesIBSSP_influence_le_of_last_notMem M (by
        have hidx : (⟨1, by simp [trivialYesIBSSP]⟩ : Fin (trivialYesIBSSP M).slots.length) =
            ⟨(trivialYesIBSSP M).slots.length - 1, Nat.sub_lt hl Nat.one_pos⟩ :=
          Fin.ext (by simp [trivialYesIBSSP])
        exact fun hm ↦ hnot (hidx ▸ hm)))
    (fun he hl C hnot ↦ by
      have hb : baseScale p = p.1.ground.length := by simp [baseScale, he]
      rw [hb]
      exact nonempty_influence_le_of_last_notMem M p (by
        have hidx : (⟨p.1.sets.length + 1, by rw [nonempty_slots_length]; omega⟩ :
            Fin (setCoverToIBSSPNonempty M p).slots.length) =
            ⟨(setCoverToIBSSPNonempty M p).slots.length - 1, Nat.sub_lt hl Nat.one_pos⟩ :=
          Fin.ext (by dsimp only; rw [nonempty_slots_length]; omega)
        exact fun hm ↦ hnot (hidx ▸ hm)))
    (setCoverToIBSSP_slots_length_pos M p)

private theorem trivialYesIBSSP_optInfluence (M : ℕ) :
    ((trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)).optInfluence =
      ((M + 1 : ℕ) : ℝ) := by
  let P := (trivialYesIBSSP M).toProblem (trivialYesIBSSP_wellFormed M)
  have hfeas := trivialYesIBSSP_univ_feasible M
  have hle : P.optInfluence ≤ ((M + 1 : ℕ) : ℝ) := by
    rw [P.optInfluence_le_iff ((ZonalBillboardProblem.hasFeasible_iff P).2 ⟨_, hfeas⟩)]
    intro S _
    have hc := P.influence_le_card S
    rw [Fintype.card_fin] at hc
    simpa [P, trivialYesIBSSP] using hc
  have hinf : P.influence Finset.univ = ((M + 1 : ℕ) : ℝ) := by
    rw [P.influence_eq_sum]
    have hall : ∀ u : Fin (trivialYesIBSSP M).numTraj, P.trajInfluence Finset.univ u = 1 := by
      intro u
      by_cases hu : u.1 = 0
      · exact P.trajInfluence_eq_one_of_prob_one
          (Finset.mem_univ ⟨0, by simp [trivialYesIBSSP]⟩)
          (by rw [trivialYesIBSSP_prob_slot0, ite_eq_left hu])
      · exact P.trajInfluence_eq_one_of_prob_one
          (Finset.mem_univ ⟨1, by simp [trivialYesIBSSP]⟩)
          (by rw [trivialYesIBSSP_prob_slot1, ite_eq_right hu])
    simp_rw [hall]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp [trivialYesIBSSP]
  have hge := P.influence_le_optInfluence hfeas
  linarith

private theorem nonempty_optInfluence_of_mem (M : ℕ) {p : SetSystem × ℕ} (hp : p ∈ SetCover) :
    ((setCoverToIBSSPNonempty M p).toProblem
      (setCoverToIBSSPNonempty_wellFormed M p)).optInfluence =
      (((M + 1) * p.1.ground.length : ℕ) : ℝ) := by
  let P := (setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)
  have hlen := nonempty_slots_length M p
  have hle : P.optInfluence ≤ (((M + 1) * p.1.ground.length : ℕ) : ℝ) := by
    rw [P.optInfluence_le_iff
      ((ZonalBillboardProblem.hasFeasible_iff P).2 ⟨_, nonempty_fallback_feasible M p⟩)]
    intro S _
    have hc := P.influence_le_card S
    rw [Fintype.card_fin] at hc
    simpa [P, setCoverToIBSSPNonempty] using hc
  obtain ⟨C, hCcov, hCcard⟩ := mem_SetCover_iff.1 hp
  let rew : Fin (setCoverToIBSSPNonempty M p).slots.length :=
    ⟨p.1.sets.length + 1, by rw [hlen]; omega⟩
  let emb : Fin p.1.sets.length ↪ Fin (setCoverToIBSSPNonempty M p).slots.length :=
    ⟨fun i ↦ ⟨i.1, by rw [hlen]; omega⟩, fun a b heq ↦ by
      dsimp only at heq
      exact Fin.ext (Fin.mk.inj heq)⟩
  let S : Finset (Fin (setCoverToIBSSPNonempty M p).slots.length) := insert rew (C.map emb)
  have hrew_not : rew ∉ C.map emb := by
    intro hm
    rw [Finset.mem_map] at hm
    obtain ⟨i, -, hi⟩ := hm
    have hval : i.1 = p.1.sets.length + 1 := congrArg Fin.val hi
    omega
  have hcost : P.totalCost S ≤ P.budget := by
    rw [P.totalCost_insert hrew_not]
    have hrewc : P.cost rew = 1 := by rw [nonempty_cost_eq]; simp [rew]
    have hmapc : P.totalCost (C.map emb) = C.card := by
      rw [P.totalCost_eq_sum, Finset.sum_map]
      have h1 : ∀ i ∈ C, P.cost (emb i) = 1 := fun i _ ↦ by
        rw [nonempty_cost_eq]
        have hne : (emb i).1 ≠ p.1.sets.length := by change i.1 ≠ p.1.sets.length; omega
        rw [ite_eq_right hne]
      rw [Finset.sum_congr rfl h1]
      simp
    rw [hrewc, hmapc]
    change 1 + C.card ≤ p.2 + 1
    omega
  have hcov_traj : ∀ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
      u.1 < p.1.ground.length →
      P.trajInfluence (P.zoneSlots ⟨0, by simp [setCoverToIBSSPNonempty]⟩ S) u = 1 := by
    intro u hu
    obtain ⟨i, hiC, himem⟩ := hCcov (p.1.ground[u.1]'hu) (List.getElem_mem hu)
    have hmemZ : emb i ∈ P.zoneSlots ⟨0, by simp [setCoverToIBSSPNonempty]⟩ S := by
      rw [ZonalBillboardProblem.mem_zoneSlots]
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, hiC, rfl⟩), ?_⟩
      rw [nonempty_zone_eq]
      have hne : (emb i).1 ≠ p.1.sets.length + 1 := by change i.1 ≠ p.1.sets.length + 1; omega
      rw [ite_eq_right hne]
    have himem' : p.1.ground[u.1]'hu ∈ p.1.sets[(emb i).1]'i.2 := himem
    exact P.trajInfluence_eq_one_of_prob_one hmemZ (by
      rw [nonempty_prob_coverSlot M p i.2, dite_eq_left hu]
      simp [himem'])
  have hfeas : P.IsFeasible S := by
    rw [ZonalBillboardProblem.isFeasible_iff]
    refine ⟨hcost, ?_⟩
    intro ⟨z, hz⟩
    have hz2 : z < 2 := by simpa [setCoverToIBSSPNonempty] using hz
    have h01 : z = 0 ∨ z = 1 := by omega
    rcases h01 with rfl | rfl
    · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
        ZonalBillboardProblem.zonalInfluence_eq]
      have hgeZ : (p.1.ground.length : ℝ) ≤ P.influence (P.zoneSlots ⟨0, hz⟩ S) := by
        rw [P.influence_eq_sum]
        calc
          (p.1.ground.length : ℝ)
            = ∑ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
                if u.1 < p.1.ground.length then (1 : ℝ) else 0 := by
              rw [Finset.sum_boole]
              exact_mod_cast (card_ground_filter M p).symm
          _ ≤ ∑ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
                P.trajInfluence (P.zoneSlots ⟨0, hz⟩ S) u := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              split_ifs with hu
              · rw [hcov_traj u hu]
              · exact P.trajInfluence_nonneg _ u
      simpa [P, EncodedIBSSP.toProblem, setCoverToIBSSPNonempty] using hgeZ
    · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff]
      have hd0 : P.demand ⟨1, hz⟩ = 0 := by
        simp [P, EncodedIBSSP.toProblem, setCoverToIBSSPNonempty]
      rw [hd0]
      exact P.zonalInfluence_nonneg _ _
  have hall : P.influence S = (((M + 1) * p.1.ground.length : ℕ) : ℝ) := by
    rw [P.influence_eq_sum]
    have h1 : ∀ u : Fin (setCoverToIBSSPNonempty M p).numTraj, P.trajInfluence S u = 1 := by
      intro u
      by_cases hu : u.1 < p.1.ground.length
      · have hge1 : 1 ≤ P.trajInfluence S u := by
          rw [← hcov_traj u hu]
          exact P.trajInfluence_monotone u (P.zoneSlots_subset _ S)
        exact le_antisymm (P.trajInfluence_le_one S u) hge1
      · exact P.trajInfluence_eq_one_of_prob_one (Finset.mem_insert_self rew _)
          (by rw [nonempty_prob_reward M p (rfl : rew.1 = p.1.sets.length + 1), ite_eq_right hu])
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp [setCoverToIBSSPNonempty]
  have hge := P.influence_le_optInfluence hfeas
  linarith

/-- On YES instances of `SetCover`, the optimal influence of `setCoverToIBSSP M p` equals
`(M + 1) * baseScale p`. -/
theorem setCoverToIBSSP_optInfluence_of_mem (M : ℕ) {p : SetSystem × ℕ} (hp : p ∈ SetCover) :
    ((setCoverToIBSSP M p).toProblem (setCoverToIBSSP_wellFormed M p)).optInfluence =
      (setCoverThreshold M p : ℝ) :=
  setCoverToIBSSP_cases (fun x hx ↦ (x.toProblem hx).optInfluence = (setCoverThreshold M p : ℝ))
    (fun he ↦ by
      have ht : setCoverThreshold M p = M + 1 := by simp [setCoverThreshold, baseScale, he]
      rw [ht]
      exact trivialYesIBSSP_optInfluence M)
    (fun he ↦ by
      have ht : setCoverThreshold M p = (M + 1) * p.1.ground.length := by
        simp [setCoverThreshold, baseScale, he]
      rw [ht]
      exact nonempty_optInfluence_of_mem M hp)

private theorem nonempty_lastSlot_notMem_of_notMem (M : ℕ) {p : SetSystem × ℕ}
    (hp : p ∉ SetCover) {S : Finset (Fin (setCoverToIBSSPNonempty M p).slots.length)}
    (hS : ((setCoverToIBSSPNonempty M p).toProblem
      (setCoverToIBSSPNonempty_wellFormed M p)).IsFeasible S) :
    (⟨p.1.sets.length + 1, by rw [nonempty_slots_length]; omega⟩ :
      Fin (setCoverToIBSSPNonempty M p).slots.length) ∉ S := by
  intro hrew_mem
  let P := (setCoverToIBSSPNonempty M p).toProblem (setCoverToIBSSPNonempty_wellFormed M p)
  have hlen := nonempty_slots_length M p
  let rew : Fin (setCoverToIBSSPNonempty M p).slots.length :=
    ⟨p.1.sets.length + 1, by rw [hlen]; omega⟩
  let fall : Fin (setCoverToIBSSPNonempty M p).slots.length :=
    ⟨p.1.sets.length, by rw [hlen]; omega⟩
  have hS_parts := (ZonalBillboardProblem.isFeasible_iff P S).1 hS
  have hfall_not : fall ∉ S := by
    intro hfall_mem
    have hne_rf : rew ≠ fall := fun heq ↦ by
      have hval : p.1.sets.length + 1 = p.1.sets.length := congrArg Fin.val heq
      omega
    have hsub : ({rew, fall} : Finset _) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hrew_mem
      · exact hfall_mem
    have hcost := P.totalCost_mono hsub
    rw [P.totalCost_insert (by simp [hne_rf]), P.totalCost_singleton,
      nonempty_cost_eq, nonempty_cost_eq] at hcost
    simp only [rew, fall] at hcost
    simp at hcost
    have hbud : P.totalCost S ≤ p.2 + 1 := hS_parts.1
    omega
  let Z0 := P.zoneSlots ⟨0, by simp [setCoverToIBSSPNonempty]⟩ S
  have hrew_not_Z0 : rew ∉ Z0 := by
    intro hm
    have hz := (ZonalBillboardProblem.mem_zoneSlots P).1 hm |>.2
    rw [nonempty_zone_eq] at hz
    have hval := congrArg Fin.val hz
    simp [rew] at hval
  have hZ0_cost : P.totalCost Z0 = Z0.card := by
    rw [P.totalCost_eq_sum]
    have h1 : ∀ s ∈ Z0, P.cost s = 1 := fun s hs ↦ by
      have hsS : s ∈ S := P.zoneSlots_subset _ S hs
      have hne_f : s.1 ≠ p.1.sets.length := fun heq ↦ by
        have hsf : s = fall := Fin.ext heq
        exact hfall_not (hsf ▸ hsS)
      rw [nonempty_cost_eq, ite_eq_right hne_f]
    rw [Finset.sum_congr rfl h1]
    simp
  have hZ0_card : Z0.card ≤ p.2 := by
    have hsub : insert rew Z0 ⊆ S := by
      intro s hs
      simp only [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact hrew_mem
      · exact P.zoneSlots_subset _ S hs
    have hcost := P.totalCost_mono hsub
    rw [P.totalCost_insert hrew_not_Z0, hZ0_cost, nonempty_cost_eq] at hcost
    have hne1 : rew.1 ≠ p.1.sets.length := by change p.1.sets.length + 1 ≠ p.1.sets.length; omega
    rw [ite_eq_right hne1] at hcost
    have hbud : P.totalCost S ≤ p.2 + 1 := hS_parts.1
    omega
  have hZ0_inf : (p.1.ground.length : ℝ) ≤ P.influence Z0 := by
    have hz := hS_parts.2 ⟨0, by simp [setCoverToIBSSPNonempty]⟩
    rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
      ZonalBillboardProblem.zonalInfluence_eq] at hz
    simpa [P, EncodedIBSSP.toProblem, setCoverToIBSSPNonempty, Z0] using hz
  have hleN : p.1.ground.length ≤ (setCoverToIBSSPNonempty M p).numTraj := by
    simp only [setCoverToIBSSPNonempty]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos M)
  have hcov_all : ∀ j : Fin p.1.ground.length,
      ∃ s ∈ Z0, P.prob s ⟨j.1, lt_of_lt_of_le j.2 hleN⟩ = 1 := by
    intro j
    by_contra hnone
    push Not at hnone
    let uj : Fin (setCoverToIBSSPNonempty M p).numTraj := ⟨j.1, lt_of_lt_of_le j.2 hleN⟩
    have huj0 : P.trajInfluence Z0 uj = 0 := by
      refine P.trajInfluence_eq_zero_of_prob_zero fun s hs ↦ ?_
      exact (nonempty_prob_zero_one M p s uj).resolve_right (hnone s hs)
    have hzero_hi : ∀ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
        ¬ u.1 < p.1.ground.length → P.trajInfluence Z0 u = 0 := by
      intro u hnu
      refine P.trajInfluence_eq_zero_of_prob_zero fun s hs ↦ ?_
      have hsne : s.1 ≠ p.1.sets.length + 1 := fun heq ↦ by
        have hsr : s = rew := Fin.ext heq
        exact hrew_not_Z0 (hsr ▸ hs)
      have hsnef : s.1 ≠ p.1.sets.length := fun heq ↦ by
        have hsf : s = fall := Fin.ext heq
        exact hfall_not (hsf ▸ P.zoneSlots_subset _ S hs)
      have hlt : s.1 < p.1.sets.length := by omega
      rw [nonempty_prob_coverSlot M p hlt, dite_eq_right hnu]
    have hle_sum : P.influence Z0 ≤
        ∑ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
          if u.1 < p.1.ground.length ∧ u ≠ uj then (1 : ℝ) else 0 := by
      rw [P.influence_eq_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      split_ifs with hu
      · exact P.trajInfluence_le_one Z0 u
      · by_cases hult : u.1 < p.1.ground.length
        · have hueq : u = uj := by tauto
          rw [hueq, huj0]
        · rw [hzero_hi u hult]
    have hsum_eq : (∑ u : Fin (setCoverToIBSSPNonempty M p).numTraj,
        if u.1 < p.1.ground.length ∧ u ≠ uj then (1 : ℝ) else 0) =
        (p.1.ground.length : ℝ) - 1 := by
      rw [Finset.sum_boole]
      let A := Finset.univ.filter fun u : Fin (setCoverToIBSSPNonempty M p).numTraj ↦
        u.1 < p.1.ground.length
      have hujA : uj ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
      have hfilt : (Finset.univ.filter fun u : Fin (setCoverToIBSSPNonempty M p).numTraj ↦
          u.1 < p.1.ground.length ∧ u ≠ uj) = A.erase uj := by
        ext u
        simp [A, and_comm]
      rw [hfilt, Finset.card_erase_of_mem hujA, card_ground_filter M p]
      have hjpos : 1 ≤ p.1.ground.length := by have := j.2; omega
      rw [Nat.cast_sub hjpos, Nat.cast_one]
    linarith
  let C : Finset (Fin p.1.sets.length) :=
    Finset.univ.filter fun i : Fin p.1.sets.length ↦
      (⟨i.1, by rw [hlen]; omega⟩ : Fin (setCoverToIBSSPNonempty M p).slots.length) ∈ Z0
  have hCcard : C.card ≤ Z0.card := by
    let emb : Fin p.1.sets.length ↪ Fin (setCoverToIBSSPNonempty M p).slots.length :=
      ⟨fun i ↦ ⟨i.1, by rw [hlen]; omega⟩, fun a b heq ↦ by
        dsimp only at heq
        exact Fin.ext (Fin.mk.inj heq)⟩
    have hsub : C.map emb ⊆ Z0 := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨i, hiC, rfl⟩ := hx
      exact (Finset.mem_filter.1 hiC).2
    simpa using Finset.card_le_card hsub
  have hCcov : p.1.IsCover C := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hu
    obtain ⟨s, hsZ0, hprob1⟩ := hcov_all ⟨j, hj⟩
    have hsne_r : s.1 ≠ p.1.sets.length + 1 := fun heq ↦ by
      have hsr : s = rew := Fin.ext heq
      exact hrew_not_Z0 (hsr ▸ hsZ0)
    have hsne_f : s.1 ≠ p.1.sets.length := fun heq ↦ by
      have hsf : s = fall := Fin.ext heq
      exact hfall_not (hsf ▸ P.zoneSlots_subset _ S hsZ0)
    have hlt : s.1 < p.1.sets.length := by omega
    have hs_eq : (⟨s.1, s.2⟩ : Fin (setCoverToIBSSPNonempty M p).slots.length) = s := Fin.ext rfl
    refine ⟨⟨s.1, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hs_eq]⟩, ?_⟩
    rw [nonempty_prob_coverSlot M p hlt, dite_eq_left hj] at hprob1
    dsimp only at hprob1
    by_contra hnotm
    have hnotm' : p.1.ground[j]'hj ∉ p.1.sets[s.1]'hlt := hnotm
    rw [ite_eq_right hnotm'] at hprob1
    norm_num at hprob1
  exact hp ((mem_SetCover_iff).2 ⟨C, hCcov, hCcard.trans hZ0_card⟩)

private theorem setCoverToIBSSP_lastSlot_notMem_of_notMem (M : ℕ) {p : SetSystem × ℕ}
    (hp : p ∉ SetCover) :
    ∀ (S : Finset (Fin (setCoverToIBSSP M p).slots.length)),
      ((setCoverToIBSSP M p).toProblem (setCoverToIBSSP_wellFormed M p)).IsFeasible S →
      (⟨(setCoverToIBSSP M p).slots.length - 1,
        Nat.sub_lt (setCoverToIBSSP_slots_length_pos M p) Nat.one_pos⟩ :
        Fin (setCoverToIBSSP M p).slots.length) ∉ S :=
  setCoverToIBSSP_cases
    (fun x hx ↦ ∀ (hl : 0 < x.slots.length) (S : Finset (Fin x.slots.length)),
      (x.toProblem hx).IsFeasible S →
      (⟨x.slots.length - 1, Nat.sub_lt hl Nat.one_pos⟩ : Fin x.slots.length) ∉ S)
    (fun he _ _ _ ↦ by
      have hg : p.1.ground = [] := List.isEmpty_iff.1 he
      exact (hp ((mem_SetCover_iff).2 ⟨∅, fun u hu ↦ by simp [hg] at hu, Nat.zero_le _⟩)).elim)
    (fun _ hl S hS hmem ↦ by
      have hidx : (⟨(setCoverToIBSSPNonempty M p).slots.length - 1, Nat.sub_lt hl Nat.one_pos⟩ :
          Fin (setCoverToIBSSPNonempty M p).slots.length) =
          ⟨p.1.sets.length + 1, by rw [nonempty_slots_length]; omega⟩ :=
        Fin.ext (by dsimp only; rw [nonempty_slots_length]; omega)
      exact nonempty_lastSlot_notMem_of_notMem M hp hS (hidx ▸ hmem))
    (setCoverToIBSSP_slots_length_pos M p)

/-- On NO instances of `SetCover`, the optimal influence of `setCoverToIBSSP M p` is at most
`baseScale p`. -/
theorem setCoverToIBSSP_optInfluence_le_of_notMem (M : ℕ) {p : SetSystem × ℕ}
    (hp : p ∉ SetCover) :
    ((setCoverToIBSSP M p).toProblem (setCoverToIBSSP_wellFormed M p)).optInfluence ≤
      (baseScale p : ℝ) := by
  rw [ZonalBillboardProblem.optInfluence_le_iff _ (setCoverToIBSSP_hasFeasible M p)]
  intro S hS
  exact setCoverToIBSSP_influence_le_baseScale_of_last_notMem M p S
    (setCoverToIBSSP_lastSlot_notMem_of_notMem M hp S hS)

/-! ### Theorem 1 (`\label{Theorem1}`, `main.tex:92-94`) -/

/-- **Theorem 1 (Part 1, `main.tex:92-94`)**: the decision version of the
Influential Billboard Slot Selection Problem under Zonal Influence Constraint is `NP`-hard. -/
theorem theorem1_ibsspDecision_npHard : NPHard encIBSSPDecision IBSSPDecision := by
  refine setCover_npHard.trans ?_
  refine ⟨fun p ↦ (setCoverToIBSSP 1 p, setCoverThreshold 1 p),
    (computableInPolyTime_setCoverToIBSSP 1).prod (computableInPolyTime_setCoverThreshold 1), ?_⟩
  intro p
  constructor
  · intro hp
    have hwf := setCoverToIBSSP_wellFormed 1 p
    have hopt := setCoverToIBSSP_optInfluence_of_mem 1 hp
    obtain ⟨OPT, hOPT_feas, hOPT_eq⟩ :=
      ((setCoverToIBSSP 1 p).toProblem hwf).exists_isFeasible_eq_optInfluence
        (setCoverToIBSSP_hasFeasible 1 p)
    exact ⟨hwf, OPT, hOPT_feas, by linarith⟩
  · rintro ⟨hwf, S, hS, hge⟩
    by_contra hnot
    have hle := setCoverToIBSSP_optInfluence_le_of_notMem 1 hnot
    have hS_le := ((setCoverToIBSSP 1 p).toProblem hwf).influence_le_optInfluence hS
    have hEq : (setCoverToIBSSP 1 p).toProblem hwf =
        (setCoverToIBSSP 1 p).toProblem (setCoverToIBSSP_wellFormed 1 p) := rfl
    rw [hEq] at hS_le
    have hpos : (0 : ℝ) < (baseScale p : ℝ) := by exact_mod_cast baseScale_pos p
    have hthr : (setCoverThreshold 1 p : ℝ) = 2 * (baseScale p : ℝ) := by
      unfold setCoverThreshold
      push_cast
      ring
    linarith

/-- **Theorem 1 (Part 2a, Gap `NP`-hardness, `main.tex:92-94`)**: for every
constant `c ∈ (0, 1)`, the gap promise problem `GapIBSSP c` (restricted to always-feasible,
zone-disjoint instances) is `NP`-hard. -/
theorem theorem1_gapIBSSP_npHard {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    PromiseProblem.NPHard encIBSSPDecision (GapIBSSP c) := by
  let M : ℕ := Nat.ceil (1 / c) + 1
  have hM : 1 < c * ((M + 1 : ℕ) : ℝ) := by
    have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
    have hlt : 1 / c < ((M + 1 : ℕ) : ℝ) := by
      have hcast : ((M + 1 : ℕ) : ℝ) = (Nat.ceil (1 / c) : ℝ) + 2 := by
        simp only [M]
        push_cast
        ring
      linarith
    have := mul_lt_mul_of_pos_left hlt hc0
    rwa [mul_one_div_cancel (ne_of_gt hc0)] at this
  have hsc : PromiseProblem.NPHard encSetCover (PromiseProblem.ofSet SetCover) :=
    (PromiseProblem.npHard_ofSet_iff).2 setCover_npHard
  refine hsc.trans ?_
  refine ⟨fun p ↦ (setCoverToIBSSP M p, setCoverThreshold M p),
    (computableInPolyTime_setCoverToIBSSP M).prod (computableInPolyTime_setCoverThreshold M),
    ?_, ?_⟩
  · intro p hp
    have hwf := setCoverToIBSSP_wellFormed M p
    refine ⟨hwf, setCoverToIBSSP_isZoneDisjoint M p, setCoverToIBSSP_hasFeasible M p, ?_⟩
    rw [setCoverToIBSSP_optInfluence_of_mem M hp]
  · intro p hp
    have hwf := setCoverToIBSSP_wellFormed M p
    have hpos : (0 : ℝ) < (baseScale p : ℝ) := by exact_mod_cast baseScale_pos p
    have hthr : (setCoverThreshold M p : ℝ) = ((M + 1 : ℕ) : ℝ) * (baseScale p : ℝ) := by
      unfold setCoverThreshold
      push_cast
      rfl
    have hopt := setCoverToIBSSP_optInfluence_le_of_notMem M hp
    have h1 : (baseScale p : ℝ) < c * (setCoverThreshold M p : ℝ) := by
      rw [hthr]
      have := mul_lt_mul_of_pos_right hM hpos
      linarith
    have h2 : c * (setCoverThreshold M p : ℝ) < (setCoverThreshold M p : ℝ) := by
      have hthr_pos : (0 : ℝ) < (setCoverThreshold M p : ℝ) := by
        rw [hthr]
        exact mul_pos (by positivity) hpos
      nlinarith
    exact ⟨hwf, setCoverToIBSSP_isZoneDisjoint M p, setCoverToIBSSP_hasFeasible M p,
      le_of_lt (lt_of_le_of_lt hopt h1), h2⟩

/-- **Theorem 1 (Part 2b, Inapproximability, `main.tex:92-94`)**:
for every constant `c > 0`, the existence of a polynomial-time `c`-approximation algorithm for
IBSSP implies `P = NP`. -/
theorem theorem1_P_eq_NP_of_const_approx {c : ℝ} (hc : 0 < c)
    {A : EncodedIBSSP → List ℕ}
    (hA : ComputableInPolyTime A encEncodedIBSSP (encList encNat))
    (happrox : IsIBSSPApprox c A)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  let M : ℕ := Nat.ceil (1 / c) + 1
  have hM : 1 < c * ((M + 1 : ℕ) : ℝ) := by
    have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
    have hlt : 1 / c < ((M + 1 : ℕ) : ℝ) := by
      have hcast : ((M + 1 : ℕ) : ℝ) = (Nat.ceil (1 / c) : ℝ) + 2 := by
        simp only [M]
        push_cast
        ring
      linarith
    have := mul_lt_mul_of_pos_left hlt hc
    rwa [mul_one_div_cancel (ne_of_gt hc)] at this
  let f : SetSystem × ℕ → EncodedIBSSP := setCoverToIBSSP M
  let lastIdx : SetSystem × ℕ → ℕ := fun p ↦ (f p).slots.length - 1
  let decider : SetSystem × ℕ → Bool := fun p ↦ decide (lastIdx p ∈ A (f p))
  have hf : ComputableInPolyTime f encSetCover encEncodedIBSSP :=
    computableInPolyTime_setCoverToIBSSP M
  have hlastIdx : ComputableInPolyTime lastIdx encSetCover encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.length_list_binary' (computableInPolyTime_encodedIBSSPSlots.comp hf))
      (ComputableInPolyTime.const 1)
  have hdec : ComputableInPolyTime decider encSetCover encBool :=
    ComputableInPolyTime.decide_mem (hA.comp hf) hlastIdx
  have hcorrect : ∀ p : SetSystem × ℕ, p ∈ SetCover ↔ decider p = true := by
    intro p
    simp only [decider, decide_eq_true_eq]
    have hwf := setCoverToIBSSP_wellFormed M p
    have hfeas := setCoverToIBSSP_hasFeasible M p
    obtain ⟨hA_feas, hA_val⟩ := happrox (f p) hwf hfeas
    let lastFin : Fin (f p).slots.length :=
      ⟨(f p).slots.length - 1, Nat.sub_lt (setCoverToIBSSP_slots_length_pos M p) Nat.one_pos⟩
    constructor
    · intro hp
      have hopt := setCoverToIBSSP_optInfluence_of_mem M hp
      have hpos : (0 : ℝ) < (baseScale p : ℝ) := by exact_mod_cast baseScale_pos p
      have hthr : (setCoverThreshold M p : ℝ) = ((M + 1 : ℕ) : ℝ) * (baseScale p : ℝ) := by
        unfold setCoverThreshold
        push_cast
        rfl
      have h1 : (baseScale p : ℝ) < c * ((setCoverThreshold M p : ℕ) : ℝ) := by
        rw [hthr]
        have := mul_lt_mul_of_pos_right hM hpos
        linarith
      have hgt : (baseScale p : ℝ) <
          ((f p).toProblem hwf).influence ((f p).selectSlots (A (f p))) := by
        have hopt' : ((f p).toProblem hwf).optInfluence = (setCoverThreshold M p : ℝ) := hopt
        rw [hopt'] at hA_val
        linarith
      have hmem : lastFin ∈ (f p).selectSlots (A (f p)) := by
        by_contra hnot
        have hle := setCoverToIBSSP_influence_le_baseScale_of_last_notMem M p
          ((f p).selectSlots (A (f p))) hnot
        linarith
      exact (EncodedIBSSP.mem_selectSlots (f p) (A (f p)) lastFin).1 hmem
    · intro hin
      by_contra hnot
      have hnot_mem := setCoverToIBSSP_lastSlot_notMem_of_notMem M hnot
        ((f p).selectSlots (A (f p))) hA_feas
      exact hnot_mem ((EncodedIBSSP.mem_selectSlots (f p) (A (f p)) lastFin).2 hin)
  have hmemP : SetCover ∈ P encSetCover := mem_P.2 ⟨decider, hdec, hcorrect⟩
  have hnpc : NPComplete encSetCover SetCover := ⟨SetCover_mem_NP, setCover_npHard⟩
  exact hnpc.P_eq_NP_of_mem_P hmemP enc

/-- **Theorem 1 (Contrapositive)**: assuming `P ≠ NP`, no polynomial-time constant-factor
approximation algorithm exists for IBSSP under zonal influence constraints. -/
theorem theorem1_no_const_approx_of_P_ne_NP {c : ℝ} (hc : 0 < c)
    {α : Type} {enc : α ↪ List Bool} (hpne : P enc ≠ NP enc) :
    ¬ ∃ A : EncodedIBSSP → List ℕ,
        ComputableInPolyTime A encEncodedIBSSP (encList encNat) ∧ IsIBSSPApprox c A := by
  rintro ⟨A, hA, happrox⟩
  exact hpne (theorem1_P_eq_NP_of_const_approx hc hA happrox enc)

end Papers.arxiv_2404_12913
