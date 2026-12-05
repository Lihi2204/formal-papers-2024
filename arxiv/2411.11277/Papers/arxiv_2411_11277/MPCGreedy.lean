module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.MWU
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic MPC Simulation of Submodular Greedy

This file formalizes the deterministic greedy fallback (`main.tex:140`: "We can also assume that
`1/ε < n/10`; otherwise, we can simulate the greedy algorithm in `O(1/ε)` rounds") in the strict-
bandwidth MPC model. It simulates `Cslib.Algorithms.Lean.Submodular.submodularGreedy` exactly in
`k * (4 * Nat.clog 2 m + 3)` rounds under `WithinStrictBandwidth O(n + m)` bits and derives the
deterministic `(1 - e⁻¹) OPT_k` guarantee directly from
`Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy` and
`isSubmodular_coverage`.

## Main definitions

* `greedyCarrierLen`, `mpcGreedyStepRounds`, `mpcGreedyProtocol`, `mpcGreedyBandwidth`:
  constructive deterministic `k * (4 * Nat.clog 2 m + 3)`-round MPC greedy protocol.

## Main results

* `mpcGreedyProtocol_spec`: proves exact equivalence with
  `Cslib.Algorithms.Lean.Submodular.submodularGreedy`, cardinality `≤ k`, strict bandwidth bound,
  and deterministic `(1 - e⁻¹) * optCoverage S k ≤ coverage S out`.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular

/-! ### Commutative ArgMax Monoid Matching `submodularGreedyStep` -/

/-- Commutative argmax monoid over `Option (ℕ × Fin m)` breaking ties toward smaller indices,
matching `Cslib.Algorithms.Lean.Submodular.submodularGreedyStep` on `List.finRange m`. -/
private structure ArgMaxGain (m : ℕ) where
  val : Option (ℕ × Fin m)

private def argMaxMerge {m : ℕ} : Option (ℕ × Fin m) → Option (ℕ × Fin m) → Option (ℕ × Fin m)
  | none, b => b
  | some a, none => some a
  | some (g1, i1), some (g2, i2) =>
    if g1 > g2 ∨ (g1 = g2 ∧ i1.val ≤ i2.val) then some (g1, i1) else some (g2, i2)

private local instance instZeroArgMaxGain (m : ℕ) : Zero (ArgMaxGain m) where
  zero := ⟨none⟩

private local instance instAddArgMaxGain (m : ℕ) : Add (ArgMaxGain m) where
  add a b := ⟨argMaxMerge a.val b.val⟩

private local instance instAddCommMonoidArgMaxGain (m : ℕ) : AddCommMonoid (ArgMaxGain m) where
  nsmul := nsmulRec
  zero_add a := by cases a; rfl
  add_zero a := by cases a with | mk v => cases v <;> rfl
  add_assoc a b c := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases c with | mk vc =>
    change ArgMaxGain.mk _ = ArgMaxGain.mk _
    congr 1
    cases va with
    | none => rfl
    | some p1 =>
      cases vb with
      | none => rfl
      | some p2 =>
        rcases p1 with ⟨g1, i1⟩; rcases p2 with ⟨g2, i2⟩
        cases vc with
        | none =>
          dsimp only [HAdd.hAdd, Add.add, argMaxMerge]
          split_ifs <;> rfl
        | some p3 =>
          rcases p3 with ⟨g3, i3⟩
          dsimp only [HAdd.hAdd, Add.add, argMaxMerge]
          split_ifs <;> dsimp only [argMaxMerge] <;> split_ifs <;> first | rfl | (exfalso; omega)
  add_comm a b := by
    cases a with | mk va =>
    cases b with | mk vb =>
    change ArgMaxGain.mk _ = ArgMaxGain.mk _
    congr 1
    cases va with
    | none => cases vb <;> rfl
    | some p1 =>
      cases vb with
      | none => rfl
      | some p2 =>
        rcases p1 with ⟨g1, i1⟩; rcases p2 with ⟨g2, i2⟩
        dsimp only [argMaxMerge]
        split_ifs with h1 h2
        · have hi : i1 = i2 := Fin.ext (by omega)
          have hg : g1 = g2 := by omega
          rw [hi, hg]
        · rfl
        · rfl
        · exfalso; omega

/-- Bounded-gain variant `ArgMaxBounded m n` whose gains are always `< 2 ^ wGain`, so
bitstring encoding/decoding is an exact monoid homomorphism. -/
private structure ArgMaxBounded (m B : ℕ) where
  val : Option (Fin B × Fin m)

private def argMaxBoundedMerge {m B : ℕ} :
    Option (Fin B × Fin m) → Option (Fin B × Fin m) → Option (Fin B × Fin m)
  | none, b => b
  | some a, none => some a
  | some (g1, i1), some (g2, i2) =>
    if g1.val > g2.val ∨ (g1.val = g2.val ∧ i1.val ≤ i2.val) then some (g1, i1) else some (g2, i2)

private local instance instZeroArgMaxBounded (m B : ℕ) : Zero (ArgMaxBounded m B) where
  zero := ⟨none⟩

private local instance instAddArgMaxBounded (m B : ℕ) : Add (ArgMaxBounded m B) where
  add a b := ⟨argMaxBoundedMerge a.val b.val⟩

private local instance instAddCommMonoidArgMaxBounded (m B : ℕ) :
    AddCommMonoid (ArgMaxBounded m B) where
  nsmul := nsmulRec
  zero_add a := by cases a; rfl
  add_zero a := by cases a with | mk v => cases v <;> rfl
  add_assoc a b c := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases c with | mk vc =>
    change ArgMaxBounded.mk _ = ArgMaxBounded.mk _
    congr 1
    cases va with
    | none => rfl
    | some p1 =>
      cases vb with
      | none => rfl
      | some p2 =>
        rcases p1 with ⟨g1, i1⟩; rcases p2 with ⟨g2, i2⟩
        cases vc with
        | none =>
          dsimp only [HAdd.hAdd, Add.add, argMaxBoundedMerge]
          split_ifs <;> rfl
        | some p3 =>
          rcases p3 with ⟨g3, i3⟩
          dsimp only [HAdd.hAdd, Add.add, argMaxBoundedMerge]
          split_ifs <;> dsimp only [argMaxBoundedMerge] <;> split_ifs <;>
            first | rfl | (exfalso; omega)
  add_comm a b := by
    cases a with | mk va =>
    cases b with | mk vb =>
    change ArgMaxBounded.mk _ = ArgMaxBounded.mk _
    congr 1
    cases va with
    | none => cases vb <;> rfl
    | some p1 =>
      cases vb with
      | none => rfl
      | some p2 =>
        rcases p1 with ⟨g1, i1⟩; rcases p2 with ⟨g2, i2⟩
        dsimp only [argMaxBoundedMerge]
        split_ifs with h1 h2
        · have hi : i1 = i2 := Fin.ext (by omega)
          have hg : g1 = g2 := Fin.ext (by omega)
          rw [hi, hg]
        · rfl
        · rfl
        · exfalso; omega

/-- Bitwise-OR monoid on `n` bits for broadcasting the winning set `S j*`. -/
private structure SetOrVec (n : ℕ) where
  val : Fin n → Bool

private local instance instZeroSetOrVec (n : ℕ) : Zero (SetOrVec n) where
  zero := ⟨fun _ ↦ false⟩

private local instance instAddSetOrVec (n : ℕ) : Add (SetOrVec n) where
  add a b := ⟨fun i ↦ a.val i || b.val i⟩

private local instance instAddCommMonoidSetOrVec (n : ℕ) : AddCommMonoid (SetOrVec n) where
  nsmul := nsmulRec
  zero_add a := by cases a; rfl
  add_zero a := by
    cases a with | mk f =>
    change SetOrVec.mk _ = SetOrVec.mk _
    congr 1; funext i; exact Bool.or_false (f i)
  add_assoc a b c := by
    cases a with | mk fa =>
    cases b with | mk fb =>
    cases c with | mk fc =>
    change SetOrVec.mk _ = SetOrVec.mk _
    congr 1; funext i; exact Bool.or_assoc (fa i) (fb i) (fc i)
  add_comm a b := by
    cases a with | mk fa =>
    cases b with | mk fb =>
    change SetOrVec.mk _ = SetOrVec.mk _
    congr 1; funext i; exact Bool.or_comm (fa i) (fb i)

private theorem zipWith_or_setOr {n : ℕ} (a b : SetOrVec n) :
    List.zipWith (· || ·) (List.ofFn a.val) (List.ofFn b.val) = List.ofFn (a + b).val := by
  apply List.ext_getElem
  · simp
  · intro i hi _; simp [HAdd.hAdd, Add.add]

/-- Encode `ArgMaxGain m` into `1 + wGain + wIdx` bits. -/
private def encodeArgMax {m : ℕ} (wGain wIdx : ℕ) (x : ArgMaxGain m) : List Bool :=
  match x.val with
  | none => false :: List.replicate (wGain + wIdx) false
  | some (g, i) => true :: encodeNat wGain g ++ encodeNat wIdx i.val

/-- Decode `ArgMaxGain m` from `1 + wGain + wIdx` bits. -/
private def decodeArgMax (m wGain wIdx : ℕ) (bits : List Bool) : ArgMaxGain m :=
  if bits.headD false then
    let g := decodeNat ((bits.drop 1).take wGain)
    let iv := decodeNat (((bits.drop 1).drop wGain).take wIdx)
    if hi : iv < m then ⟨some (g, ⟨iv, hi⟩)⟩ else ⟨none⟩
  else ⟨none⟩

private theorem length_encodeArgMax {m : ℕ} (wGain wIdx : ℕ) (x : ArgMaxGain m) :
    (encodeArgMax wGain wIdx x).length = 1 + wGain + wIdx := by
  cases x with | mk v =>
  cases v with
  | none => simp [encodeArgMax]; omega
  | some p => simp [encodeArgMax]; omega

private theorem decodeArgMax_encodeArgMax {m wGain wIdx : ℕ} (x : ArgMaxGain m)
    (hg : ∀ g i, x.val = some (g, i) → g < 2 ^ wGain) (hm : m ≤ 2 ^ wIdx) :
    decodeArgMax m wGain wIdx (encodeArgMax wGain wIdx x) = x := by
  cases x with | mk v =>
  cases v with
  | none => simp [encodeArgMax, decodeArgMax]
  | some p =>
    rcases p with ⟨g, i⟩
    have hg' : g < 2 ^ wGain := hg g i rfl
    have hi' : i.val < 2 ^ wIdx := lt_of_lt_of_le i.isLt hm
    unfold encodeArgMax decodeArgMax
    simp only [List.cons_append, List.headD_cons, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
      List.take_left' (length_encodeNat wGain g), List.drop_left' (length_encodeNat wGain g),
      List.take_of_length_le (length_encodeNat wIdx i.val).le,
      decodeNat_encodeNat hg', decodeNat_encodeNat hi', i.isLt, ↓reduceDIte]

/-- Bitstring combiner for `ArgMaxGain m` used inside `convergeCastSteps`. -/
private def combineArgMaxBits (m wGain wIdx : ℕ) (a b : List Bool) : List Bool :=
  encodeArgMax wGain wIdx (decodeArgMax m wGain wIdx a + decodeArgMax m wGain wIdx b)

/-- Concatenate `k` copies of a step list `steps`. -/
private def repeatSteps {m : ℕ} (steps : List (MPCRound m)) : ℕ → List (MPCRound m)
  | 0 => []
  | k + 1 => steps ++ repeatSteps steps k

private theorem length_repeatSteps {m : ℕ} (steps : List (MPCRound m)) (k : ℕ) :
    (repeatSteps steps k).length = k * steps.length := by
  induction k with
  | zero => simp [repeatSteps]
  | succ k ih =>
    simp only [repeatSteps, List.length_append, ih]
    ring

/-- Persistent carrier length for MPC greedy: `(S_u, coveredMask, chosenMask)` = `2 * n + m`
bits. -/
@[expose] def greedyCarrierLen (n m : ℕ) : ℕ :=
  n + n + m

/-- One deterministic greedy iteration in the MPC model (`4 * Nat.clog 2 m + 3` rounds):
1. Compute local marginal gain `ArgMaxGain m`.
2. `convergeCastSteps` finds the unique winning `(gain, j*)` matching `submodularGreedyStep`.
3. `broadcastTreeSteps` broadcasts the winner bits `(1 + wGain + wIdx)` to all machines.
4. Machine `j*` puts the characteristic vector of `S j*` (`n` bits); others put `n` `false` bits.
5. Bitwise-OR `convergeCastSteps` + `broadcastTreeSteps` deliver `S j*` to all machines.
6. Every machine updates `(coveredMask, chosenMask)` locally. -/
noncomputable def mpcGreedyStepRounds (n m : ℕ) : List (MPCRound m) :=
  let wGain := Nat.clog 2 (n + 1) + 1
  let wIdx := Nat.clog 2 (m + 1) + 1
  let carLen := greedyCarrierLen n m
  let r1 := localComputeRound m fun u mem ↦
    let setU := decodeFinset n (mem.take n)
    let covSet := decodeFinset n ((mem.drop n).take n)
    let chosen := decodeFinset m (mem.drop (n + n))
    let item : ArgMaxGain m :=
      if u ∈ chosen then ⟨none⟩ else ⟨some ((setU \ covSet).card, u)⟩
    mem ++ encodeArgMax wGain wIdx item
  let r2 := carryStateSteps carLen (convergeCastSteps m (combineArgMaxBits m wGain wIdx))
  let r3 := carryStateSteps carLen (broadcastTreeSteps m)
  let r4 := localComputeRound m fun u mem ↦
    let car := mem.take carLen
    let win := decodeArgMax m wGain wIdx (mem.drop carLen)
    let setU := decodeFinset n (car.take n)
    let contrib : List Bool :=
      match win.val with
      | some (_, jStar) =>
        if u = jStar then List.ofFn (fun i : Fin n ↦ decide (i ∈ setU))
        else List.replicate n false
      | none => List.replicate n false
    mem ++ contrib
  let r5 := carryStateSteps (carLen + (1 + wGain + wIdx))
    (convergeCastSteps m (List.zipWith (· || ·)))
  let r6 := carryStateSteps (carLen + (1 + wGain + wIdx)) (broadcastTreeSteps m)
  let r7 := localComputeRound m fun _ mem ↦
    let car := mem.take carLen
    let winBits := (mem.drop carLen).take (1 + wGain + wIdx)
    let setBits := mem.drop (carLen + (1 + wGain + wIdx))
    let win := decodeArgMax m wGain wIdx winBits
    let setU := decodeFinset n (car.take n)
    let covSet := decodeFinset n ((car.drop n).take n)
    let chosen := decodeFinset m (car.drop (n + n))
    match win.val with
    | some (_, jStar) =>
      let addedSet := Finset.univ.filter fun i : Fin n ↦ setBits.getD i.val false
      encodeFinset setU ++ encodeFinset (covSet ∪ addedSet) ++ encodeFinset (insert jStar chosen)
    | none => car
  [r1] ++ r2 ++ r3 ++ [r4] ++ r5 ++ r6 ++ [r7]

/-- Exact round count of one MPC greedy iteration: `4 * Nat.clog 2 m + 3`. -/
@[simp] theorem length_mpcGreedyStepRounds (n m : ℕ) :
    (mpcGreedyStepRounds n m).length = 4 * Nat.clog 2 m + 3 := by
  simp only [mpcGreedyStepRounds, List.length_append, List.length_singleton,
    length_carryStateSteps, length_convergeCastSteps, length_broadcastTreeSteps]
  omega

/-- Constructive deterministic MPC greedy protocol (`main.tex:140`) simulating `k` steps of
`Cslib.Algorithms.Lean.Submodular.submodularGreedy`. -/
noncomputable def mpcGreedyProtocol (n m k : ℕ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  { init := fun _ setJ ↦
      encodeFinset setJ ++ encodeFinset (∅ : Finset (Fin n)) ++ encodeFinset (∅ : Finset (Fin m))
    steps := repeatSteps (mpcGreedyStepRounds n m) k
    output := fun _ mem ↦ decodeFinset m (mem.drop (n + n)) }

/-- Strict bandwidth bound for `mpcGreedyProtocol`. -/
@[expose] def mpcGreedyBandwidth (n m : ℕ) : ℕ :=
  greedyCarrierLen n m + (1 + (Nat.clog 2 (n + 1) + 1) + (Nat.clog 2 (m + 1) + 1)) + n

/-- Exact initial memory encoding for `mpcGreedyProtocol`. -/
theorem mpcGreedyProtocol_init (n m k : ℕ) (u : Fin m) (s : Finset (Fin n)) :
    (mpcGreedyProtocol n m k).init u s =
      encodeFinset s ++ encodeFinset (∅ : Finset (Fin n)) ++ encodeFinset (∅ : Finset (Fin m)) := by
  rfl

/-- Every round of `mpcGreedyProtocol` is deterministic (`Subsingleton` coin type). -/
theorem mpcGreedyProtocol_det (n m k : ℕ) :
    ∀ r ∈ (mpcGreedyProtocol n m k).steps, ∀ u, Subsingleton (r.Coin u) := by
  have hstep : ∀ r ∈ mpcGreedyStepRounds n m, ∀ u, Subsingleton (r.Coin u) := by
    intro r hr u
    unfold mpcGreedyStepRounds at hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (((((rfl | h1) | h2) | rfl) | h3) | h4) | rfl
    · exact localComputeRound_det _ u
    · exact carryStateSteps_det _ (convergeCastSteps_det m _) r h1 u
    · exact carryStateSteps_det _ (broadcastTreeSteps_det m) r h2 u
    · exact localComputeRound_det _ u
    · exact carryStateSteps_det _ (convergeCastSteps_det m _) r h3 u
    · exact carryStateSteps_det _ (broadcastTreeSteps_det m) r h4 u
    · exact localComputeRound_det _ u
  have hrep : ∀ t r, r ∈ repeatSteps (mpcGreedyStepRounds n m) t →
    ∀ u, Subsingleton (r.Coin u) := by
    intro t
    induction t with
    | zero => intro r hr; simp [repeatSteps] at hr
    | succ t ih =>
      intro r hr u
      simp only [repeatSteps, List.mem_append] at hr
      rcases hr with h1 | h2
      · exact hstep r h1 u
      · exact ih r h2 u
  exact hrep k

/-! ### Exact Match Between `ArgMaxBounded` Sum and `submodularGreedyStep` -/

private theorem coverage_insert_eq {n m : ℕ} (S : Fin m → Finset (Fin n))
    (chosen : Finset (Fin m)) (j : Fin m) :
    coverage S (insert j chosen) = coverage S chosen + (S j \ covered S chosen).card :=
  coverage_insert_sdiff S chosen j

private theorem sum_argMaxBounded_eq_scan {n m B : ℕ} (S : Fin m → Finset (Fin n))
    (chosen : Finset (Fin m))
    (hB : ∀ u : Fin m, (S u \ covered S chosen).card < B) :
    let vals : Fin m → ArgMaxBounded m B := fun u ↦
      if u ∈ chosen then ⟨none⟩ else ⟨some (⟨(S u \ covered S chosen).card, hB u⟩, u)⟩
    let res := ∑ u : Fin m, vals u
    (match res.val with
      | some (_, jStar) => insert jStar chosen
      | none => chosen) =
      submodularGreedyStep (fun I ↦ (coverage S I : ℝ)) (List.finRange m) chosen := by
  intro vals res
  let f : Finset (Fin m) → ℝ := fun I ↦ (coverage S I : ℝ)
  have hfold_scan : ∀ (cs : List (Fin m)) (best : Fin m),
      (∀ c ∈ cs, best.val < c.val) →
      cs.Pairwise (fun a b ↦ a.val < b.val) →
      let init : ArgMaxBounded m B := ⟨some (⟨(S best \ covered S chosen).card, hB best⟩, best)⟩
      let acc := cs.foldl
        (fun a c ↦ a + ⟨some (⟨(S c \ covered S chosen).card, hB c⟩, c)⟩) init
      ∃ gStar, acc.val =
        some (gStar, (scanCandidates f chosen best (f (insert best chosen)) cs).1) := by
    intro cs
    induction cs with
    | nil =>
      intro best _ _
      exact ⟨⟨(S best \ covered S chosen).card, hB best⟩, rfl⟩
    | cons c rest ih =>
      intro best hlt hpw
      have hbc : best.val < c.val := hlt c (List.mem_cons_self ..)
      have hpw_cons := List.pairwise_cons.mp hpw
      have hcov_lt :
          f (insert best chosen) < f (insert c chosen) ↔
            (S best \ covered S chosen).card < (S c \ covered S chosen).card := by
        simp only [f, coverage_insert_eq, Nat.cast_add, add_lt_add_iff_left, Nat.cast_lt]
      simp only [List.foldl_cons, scanCandidates]
      change ∃ gStar : Fin B,
        (rest.foldl
          (fun (a : ArgMaxBounded m B) x ↦
            a + ⟨some (⟨(S x \ covered S chosen).card, hB x⟩, x)⟩)
          (⟨argMaxBoundedMerge (some (⟨(S best \ covered S chosen).card, hB best⟩, best))
            (some (⟨(S c \ covered S chosen).card, hB c⟩, c))⟩ : ArgMaxBounded m B)).val = _
      dsimp only [argMaxBoundedMerge]
      by_cases hlt_gain : (S best \ covered S chosen).card < (S c \ covered S chosen).card
      · have h1 : ¬ ((S best \ covered S chosen).card > (S c \ covered S chosen).card ∨
            ((S best \ covered S chosen).card = (S c \ covered S chosen).card ∧
              best.val ≤ c.val)) := by omega
        have h2 : f (insert best chosen) < f (insert c chosen) := hcov_lt.mpr hlt_gain
        simp only [h1, h2, ↓reduceIte]
        exact ih c hpw_cons.1 hpw_cons.2
      · have h1 : (S best \ covered S chosen).card > (S c \ covered S chosen).card ∨
            ((S best \ covered S chosen).card = (S c \ covered S chosen).card ∧
              best.val ≤ c.val) := by omega
        have h2 : ¬ f (insert best chosen) < f (insert c chosen) := fun h ↦ hlt_gain (hcov_lt.mp h)
        simp only [h1, h2, ↓reduceIte]
        exact ih best (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)) hpw_cons.2
  -- Express `∑ u : Fin m, vals u` as foldl over `(List.finRange m).filter (· ∉ chosen)`
  let rem := (List.finRange m).filter (fun u : Fin m ↦ decide (u ∉ chosen))
  have hrem_nodup : rem.Nodup := (List.nodup_finRange m).filter _
  have hrem_pw : rem.Pairwise (fun a b ↦ a.val < b.val) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  have hsum_eq_fold :
      res = rem.foldl (fun a c ↦ a + ⟨some (⟨(S c \ covered S chosen).card, hB c⟩, c)⟩) 0 := by
    have hfilt_eq : Finset.univ.filter (fun u : Fin m ↦ u ∉ chosen) = rem.toFinset := by
      ext u; simp [rem]
    have hsum_filt : res = ∑ u ∈ rem.toFinset, vals u := by
      rw [← hfilt_eq]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      simp [vals, hu]
      rfl
    rw [hsum_filt]
    have hsum_list : ∀ (l : List (Fin m)) (acc : ArgMaxBounded m B),
        l.Nodup → (∀ u ∈ l, u ∉ chosen) →
        acc + ∑ u ∈ l.toFinset, vals u =
          l.foldl (fun a c ↦ a + ⟨some (⟨(S c \ covered S chosen).card, hB c⟩, c)⟩) acc := by
      intro l
      induction l with
      | nil => intro acc _ _; simp
      | cons c cs ih =>
        intro acc hnd hnot
        rcases List.nodup_cons.mp hnd with ⟨hc_not, hcs_nd⟩
        have hc_not_c : c ∉ chosen := hnot c (List.mem_cons_self ..)
        have hc_not_f : c ∉ cs.toFinset := by simpa using hc_not
        rw [List.toFinset_cons, Finset.sum_insert hc_not_f, List.foldl_cons, ← add_assoc]
        have hvalc : vals c = ⟨some (⟨(S c \ covered S chosen).card, hB c⟩, c)⟩ := by
          simp [vals, hc_not_c]
        rw [hvalc]
        exact ih _ hcs_nd (fun u hu ↦ hnot u (List.mem_cons_of_mem _ hu))
    have h0 := hsum_list rem 0 hrem_nodup (fun u hu ↦ by
      simp only [rem, List.mem_filter, decide_eq_true_eq] at hu
      exact hu.2)
    simpa using h0
  unfold submodularGreedyStep
  dsimp only
  have hrem_def : (List.finRange m).filter (fun c ↦ decide (c ∉ chosen)) = rem := rfl
  rw [hrem_def]
  cases hrem : rem with
  | nil =>
    rw [hsum_eq_fold, hrem, List.foldl_nil]
  | cons c₀ cs =>
    rw [hsum_eq_fold, hrem, List.foldl_cons, zero_add]
    rw [hrem] at hrem_pw
    have hpw_c := List.pairwise_cons.mp hrem_pw
    obtain ⟨gStar, hgStar⟩ := hfold_scan cs c₀ hpw_c.1 hpw_c.2
    rw [hgStar]

/-- Correctness, round count (`k * (4 * Nat.clog 2 m + 3)`), strict symmetric bandwidth
(`mpcGreedyBandwidth n m`), and deterministic `(1 - e⁻¹) OPT_k` guarantee for `mpcGreedyProtocol`
(`main.tex:140`). -/
theorem mpcGreedyProtocol_spec {n m k : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin n)) :
    let proto := mpcGreedyProtocol n m k
    let greedyOut := submodularGreedy (fun I ↦ (coverage S I : ℝ)) (List.finRange m) k
    proto.rounds = k * (4 * Nat.clog 2 m + 3) ∧
    proto.WithinStrictBandwidth (mpcGreedyBandwidth n m) S ∧
    proto.run S = PMF.pure (fun _ ↦ greedyOut) ∧
    greedyOut.card ≤ k ∧
    (1 - Real.exp (-1)) * (optCoverage S k : ℝ) ≤ (coverage S greedyOut : ℝ) ∧
    runSteps proto.steps (fun u ↦ encodeFinset (S u) ++
        encodeFinset (∅ : Finset (Fin n)) ++ encodeFinset (∅ : Finset (Fin m))) =
      PMF.pure (fun u ↦ encodeFinset (S u) ++
        encodeFinset (covered S greedyOut) ++ encodeFinset greedyOut) := by
  intro proto greedyOut
  let wGain := Nat.clog 2 (n + 1) + 1
  let wIdx := Nat.clog 2 (m + 1) + 1
  let carLen := greedyCarrierLen n m
  let B := mpcGreedyBandwidth n m
  have hn_lt : n < 2 ^ wGain := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ wGain :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hm_le : m ≤ 2 ^ wIdx := by
    have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ wIdx :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  let memOf : Finset (Fin m) → Fin m → List Bool := fun chosen u ↦
    encodeFinset (S u) ++ encodeFinset (covered S chosen) ++ encodeFinset chosen
  have hcar_len : ∀ chosen u, (memOf chosen u).length = carLen := fun chosen u ↦ by
    simp only [memOf, List.length_append, length_encodeFinset, carLen, greedyCarrierLen]
  have hdec_car : ∀ chosen u,
      decodeFinset n ((memOf chosen u).take n) = S u ∧
      decodeFinset n (((memOf chosen u).drop n).take n) = covered S chosen ∧
      decodeFinset m ((memOf chosen u).drop (n + n)) = chosen := by
    intro chosen u
    have h1 := length_encodeFinset (S u)
    have h2 := length_encodeFinset (covered S chosen)
    refine ⟨?_, ?_, ?_⟩
    · simp only [memOf, List.append_assoc, List.take_left' h1, decodeFinset_encodeFinset]
    · simp only [memOf, List.append_assoc, List.drop_left' h1, List.take_left' h2,
        decodeFinset_encodeFinset]
    · simp only [memOf]
      rw [List.drop_left' (by simp [h1, h2]), decodeFinset_encodeFinset]
  -- Single-step correctness & bandwidth of mpcGreedyStepRounds
  have hone : ∀ chosen : Finset (Fin m),
      let chosen' := submodularGreedyStep (fun I ↦ (coverage S I : ℝ)) (List.finRange m) chosen
      runSteps (mpcGreedyStepRounds n m) (memOf chosen) = PMF.pure (memOf chosen') ∧
      WithinStrictBandwidth B (mpcGreedyStepRounds n m) (memOf chosen) := by
    intro chosen chosen'
    let r1 := localComputeRound m fun u mem ↦
      let setU := decodeFinset n (mem.take n)
      let covSet := decodeFinset n ((mem.drop n).take n)
      let ch := decodeFinset m (mem.drop (n + n))
      let item : ArgMaxGain m := if u ∈ ch then ⟨none⟩ else ⟨some ((setU \ covSet).card, u)⟩
      mem ++ encodeArgMax wGain wIdx item
    let r2 := carryStateSteps carLen (convergeCastSteps m (combineArgMaxBits m wGain wIdx))
    let r3 := carryStateSteps carLen (broadcastTreeSteps m)
    let r4 := localComputeRound m fun u mem ↦
      let car := mem.take carLen
      let win := decodeArgMax m wGain wIdx (mem.drop carLen)
      let setU := decodeFinset n (car.take n)
      let contrib : List Bool :=
        match win.val with
        | some (_, jStar) =>
          if u = jStar then List.ofFn (fun i : Fin n ↦ decide (i ∈ setU))
          else List.replicate n false
        | none => List.replicate n false
      mem ++ contrib
    let r5 := carryStateSteps (carLen + (1 + wGain + wIdx))
      (convergeCastSteps m (List.zipWith (· || ·)))
    let r6 := carryStateSteps (carLen + (1 + wGain + wIdx)) (broadcastTreeSteps m)
    let r7 := localComputeRound m fun _ mem ↦
      let car := mem.take carLen
      let winBits := (mem.drop carLen).take (1 + wGain + wIdx)
      let setBits := mem.drop (carLen + (1 + wGain + wIdx))
      let win := decodeArgMax m wGain wIdx winBits
      let setU := decodeFinset n (car.take n)
      let covSet := decodeFinset n ((car.drop n).take n)
      let ch := decodeFinset m (car.drop (n + n))
      match win.val with
      | some (_, jStar) =>
        let addedSet := Finset.univ.filter fun i : Fin n ↦ setBits.getD i.val false
        encodeFinset setU ++ encodeFinset (covSet ∪ addedSet) ++ encodeFinset (insert jStar ch)
      | none => car
    have hgain_lt : ∀ u : Fin m, (S u \ covered S chosen).card < 2 ^ wGain := fun u ↦ by
      have : (S u \ covered S chosen).card ≤ n := (Finset.card_le_univ _).trans (by simp)
      omega
    let toUnb : ArgMaxBounded m (2 ^ wGain) → ArgMaxGain m := fun x ↦
      ⟨x.val.map fun p ↦ (p.1.val, p.2)⟩
    let encAM : ArgMaxBounded m (2 ^ wGain) → List Bool := fun x ↦ encodeArgMax wGain wIdx (toUnb x)
    have hcombAM : ∀ a b : ArgMaxBounded m (2 ^ wGain),
        combineArgMaxBits m wGain wIdx (encAM a) (encAM b) = encAM (a + b) := by
      intro a b
      unfold combineArgMaxBits encAM
      have hda : decodeArgMax m wGain wIdx (encodeArgMax wGain wIdx (toUnb a)) = toUnb a := by
        apply decodeArgMax_encodeArgMax _ _ hm_le
        intro g i hgi
        cases ha : a.val with
        | none => simp [toUnb, ha] at hgi
        | some p =>
          simp only [toUnb, ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hgi
          exact hgi.1 ▸ p.1.isLt
      have hdb : decodeArgMax m wGain wIdx (encodeArgMax wGain wIdx (toUnb b)) = toUnb b := by
        apply decodeArgMax_encodeArgMax _ _ hm_le
        intro g i hgi
        cases hb : b.val with
        | none => simp [toUnb, hb] at hgi
        | some p =>
          simp only [toUnb, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hgi
          exact hgi.1 ▸ p.1.isLt
      rw [hda, hdb]
      congr 1
      cases a with | mk va =>
      cases b with | mk vb =>
      cases va with
      | none => cases vb <;> rfl
      | some p1 =>
        cases vb with
        | none => rfl
        | some p2 =>
          rcases p1 with ⟨g1, i1⟩; rcases p2 with ⟨g2, i2⟩
          dsimp only [toUnb, HAdd.hAdd, Add.add, argMaxMerge, argMaxBoundedMerge, Option.map_some]
          split_ifs <;> rfl
    let amVals : Fin m → ArgMaxBounded m (2 ^ wGain) := fun u ↦
      if u ∈ chosen then ⟨none⟩ else ⟨some (⟨(S u \ covered S chosen).card, hgain_lt u⟩, u)⟩
    let winAM : ArgMaxBounded m (2 ^ wGain) := ∑ u : Fin m, amVals u
    have hwin_eq :
        (match (toUnb winAM).val with | some (_, jStar) => insert jStar chosen | none => chosen) =
          chosen' := by
      have hspec := sum_argMaxBounded_eq_scan S chosen hgain_lt
      cases hval : winAM.val with
      | none => simpa [toUnb, winAM, amVals, hval] using hspec
      | some p => simpa [toUnb, winAM, amVals, hval] using hspec
    have hmem1_eq : ∀ u,
        (let setU := decodeFinset n ((memOf chosen u).take n)
         let covSet := decodeFinset n (((memOf chosen u).drop n).take n)
         let ch := decodeFinset m ((memOf chosen u).drop (n + n))
         let item : ArgMaxGain m := if u ∈ ch then ⟨none⟩ else ⟨some ((setU \ covSet).card, u)⟩
         memOf chosen u ++ encodeArgMax wGain wIdx item) = memOf chosen u ++ encAM (amVals u) := by
      intro u
      obtain ⟨hd1, hd2, hd3⟩ := hdec_car chosen u
      simp only [hd1, hd2, hd3, encAM, toUnb, amVals]
      split_ifs <;> rfl
    let mem1 : Fin m → List Bool := fun u ↦ memOf chosen u ++ encAM (amVals u)
    have hrun1 : runSteps [r1] (memOf chosen) = PMF.pure mem1 := by
      rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
      congr 1; funext u; exact hmem1_eq u
    have hbw1 : WithinStrictBandwidth B [r1] (memOf chosen) := by
      refine withinStrictBandwidth_localComputeRound _ (memOf chosen)
        (fun u ↦ by rw [hcar_len]; unfold B mpcGreedyBandwidth; omega)
        (fun u ↦ by
          rw [hmem1_eq u, List.length_append, hcar_len, show (encAM (amVals u)).length =
            1 + wGain + wIdx from length_encodeArgMax ..]
          unfold B mpcGreedyBandwidth; omega)
    obtain ⟨aggAM, haggAM_run, haggAM_root, haggAM_bw⟩ :=
      convergeCastSteps_spec (B := 1 + wGain + wIdx) hm encAM
        (combineArgMaxBits m wGain wIdx) amVals hcombAM
        (fun a ↦ by simp [encAM, length_encodeArgMax])
    let mem2 : Fin m → List Bool := fun u ↦ memOf chosen u ++ aggAM u
    have hrun2 : runSteps r2 mem1 = PMF.pure mem2 := by
      rw [runSteps_carryStateSteps _ (memOf chosen) (fun u ↦ encAM (amVals u)) (hcar_len chosen),
        haggAM_run]
      simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem2]
    have hbw2 : WithinStrictBandwidth B r2 mem1 :=
      withinStrictBandwidth_mono (by unfold B mpcGreedyBandwidth; omega)
        (withinStrictBandwidth_carryStateSteps _ (memOf chosen) (fun u ↦ encAM (amVals u))
          (hcar_len chosen) haggAM_bw)
    have haggAM_len : ∀ u, (aggAM u).length ≤ 1 + wGain + wIdx :=
      final_length_le_of_withinStrictBandwidth haggAM_bw (by rw [haggAM_run]; simp)
    obtain ⟨hb3_run, hb3_bw⟩ := broadcastTreeSteps_spec (B := 1 + wGain + wIdx) hm
      (encAM winAM) aggAM haggAM_root haggAM_len
    let mem3 : Fin m → List Bool := fun u ↦ memOf chosen u ++ encAM winAM
    have hrun3 : runSteps r3 mem2 = PMF.pure mem3 := by
      rw [runSteps_carryStateSteps _ (memOf chosen) aggAM (hcar_len chosen), hb3_run]
      simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem3]
    have hbw3 : WithinStrictBandwidth B r3 mem2 :=
      withinStrictBandwidth_mono (by unfold B mpcGreedyBandwidth; omega)
        (withinStrictBandwidth_carryStateSteps _ (memOf chosen) aggAM (hcar_len chosen) hb3_bw)
    have hdec_win : decodeArgMax m wGain wIdx (encAM winAM) = toUnb winAM := by
      apply decodeArgMax_encodeArgMax _ _ hm_le
      intro g i hgi
      cases hw : winAM.val with
      | none => simp [toUnb, hw] at hgi
      | some p =>
        simp only [toUnb, hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hgi
        exact hgi.1 ▸ p.1.isLt
    let setVecs : Fin m → SetOrVec n := fun u ↦
      match (toUnb winAM).val with
      | some (_, jStar) => ⟨fun i ↦ if u = jStar then decide (i ∈ S u) else false⟩
      | none => ⟨fun _ ↦ false⟩
    have hcontrib_eq : ∀ u : Fin m,
        (match (toUnb winAM).val with
          | some (_, jStar) =>
            if u = jStar then List.ofFn (fun i : Fin n ↦ decide (i ∈ S u))
            else List.replicate n false
          | none => List.replicate n false) = List.ofFn (setVecs u).val := by
      intro u
      cases hv : (toUnb winAM).val with
      | none =>
        simp only [setVecs, hv]
        apply List.ext_getElem
        · simp
        · intro i hi _; simp
      | some p =>
        rcases p with ⟨g, jStar⟩
        simp only [setVecs, hv]
        by_cases hu : u = jStar
        · simp only [hu, ↓reduceIte]
        · simp only [hu, ↓reduceIte]
          apply List.ext_getElem
          · simp
          · intro i hi _; simp
    let mem4 : Fin m → List Bool := fun u ↦ mem3 u ++ List.ofFn (setVecs u).val
    have hrun4 : runSteps [r4] mem3 = PMF.pure mem4 := by
      rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
      congr 1; funext u
      simp only [mem3, List.take_left' (hcar_len chosen u), List.drop_left' (hcar_len chosen u),
        hdec_win, (hdec_car chosen u).1, hcontrib_eq u, mem4]
    have hmem3_len : ∀ u, (mem3 u).length = carLen + (1 + wGain + wIdx) := fun u ↦ by
      simp [mem3, hcar_len chosen u, encAM, length_encodeArgMax]
    have hbw4 : WithinStrictBandwidth B [r4] mem3 := by
      refine withinStrictBandwidth_localComputeRound _ mem3
        (fun u ↦ by rw [hmem3_len u]; unfold B mpcGreedyBandwidth; omega)
        (fun u ↦ by
          simp only [mem3, List.take_left' (hcar_len chosen u), List.drop_left' (hcar_len chosen u),
            hdec_win, (hdec_car chosen u).1, hcontrib_eq u, List.length_append, hmem3_len u,
            List.length_ofFn, B, mpcGreedyBandwidth]
          omega)
    obtain ⟨aggSet, haggSet_run, haggSet_root, haggSet_bw⟩ :=
      convergeCastSteps_spec (B := n) hm (fun v : SetOrVec n ↦ List.ofFn v.val)
        (List.zipWith (· || ·)) setVecs zipWith_or_setOr (fun _ ↦ by simp)
    let mem5 : Fin m → List Bool := fun u ↦ mem3 u ++ aggSet u
    have hrun5 : runSteps r5 mem4 = PMF.pure mem5 := by
      rw [runSteps_carryStateSteps _ mem3 (fun u ↦ List.ofFn (setVecs u).val) hmem3_len,
        haggSet_run]
      simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem5]
    have hbw5 : WithinStrictBandwidth B r5 mem4 :=
      withinStrictBandwidth_carryStateSteps _ mem3 (fun u ↦ List.ofFn (setVecs u).val) hmem3_len
        haggSet_bw
    have haggSet_len : ∀ u, (aggSet u).length ≤ n :=
      final_length_le_of_withinStrictBandwidth haggSet_bw (by rw [haggSet_run]; simp)
    obtain ⟨hb6_run, hb6_bw⟩ := broadcastTreeSteps_spec (B := n) hm
      (List.ofFn (∑ u : Fin m, setVecs u).val) aggSet haggSet_root haggSet_len
    let mem6 : Fin m → List Bool := fun u ↦ mem3 u ++ List.ofFn (∑ u : Fin m, setVecs u).val
    have hrun6 : runSteps r6 mem5 = PMF.pure mem6 := by
      rw [runSteps_carryStateSteps _ mem3 aggSet hmem3_len, hb6_run]
      simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem6]
    have hbw6 : WithinStrictBandwidth B r6 mem5 :=
      withinStrictBandwidth_carryStateSteps _ mem3 aggSet hmem3_len hb6_bw
    have hsum_setOr : ∀ (g : ℕ) (jStar : Fin m), (toUnb winAM).val = some (g, jStar) →
        List.ofFn (∑ u : Fin m, setVecs u).val =
          List.ofFn (fun i : Fin n ↦ decide (i ∈ S jStar)) := by
      intro g jStar hv
      have hsum_j : ∑ u : Fin m, setVecs u = setVecs jStar := by
        rw [Finset.sum_eq_single jStar]
        · intro u _ hne
          change setVecs u = ⟨fun _ ↦ false⟩
          simp [setVecs, hv, hne]
        · intro h; exact absurd (Finset.mem_univ jStar) h
      rw [hsum_j]
      simp [setVecs, hv]
    have hrun7 : runSteps [r7] mem6 = PMF.pure (memOf chosen') := by
      rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
      congr 1; funext u
      have htake_car : (mem6 u).take carLen = memOf chosen u := by
        simp only [mem6, mem3, List.append_assoc, List.take_left' (hcar_len chosen u)]
      have hwin_bits : ((mem6 u).drop carLen).take (1 + wGain + wIdx) = encAM winAM := by
        simp only [mem6, mem3, List.append_assoc, List.drop_left' (hcar_len chosen u)]
        exact List.take_left' (length_encodeArgMax wGain wIdx (toUnb winAM))
      have hset_bits : (mem6 u).drop (carLen + (1 + wGain + wIdx)) =
          List.ofFn (∑ v : Fin m, setVecs v).val := List.drop_left' (hmem3_len u)
      obtain ⟨hd1, hd2, hd3⟩ := hdec_car chosen u
      simp only [htake_car, hwin_bits, hset_bits, hdec_win, hd1, hd2, hd3]
      cases hv : (toUnb winAM).val with
      | none =>
        have hch : chosen = chosen' := by simpa [hv] using hwin_eq
        rw [hch]
      | some p =>
        rcases p with ⟨g, jStar⟩
        have hch : insert jStar chosen = chosen' := by simpa [hv] using hwin_eq
        have hfilt_eq :
            (Finset.univ.filter fun i : Fin n ↦
              (List.ofFn (fun i : Fin n ↦ decide (i ∈ S jStar))).getD i.val false) = S jStar := by
          ext i
          simp [List.getD_eq_getElem?_getD]
        have hcov_eq : covered S chosen ∪ S jStar = covered S (insert jStar chosen) := by
          rw [covered_insert, Finset.union_comm]
        dsimp only
        rw [hsum_setOr g jStar hv, hfilt_eq, hcov_eq, hch]
    have hbw7 : WithinStrictBandwidth B [r7] mem6 := by
      refine withinStrictBandwidth_localComputeRound _ mem6
        (fun u ↦ by
          simp only [mem6, List.length_append, hmem3_len u, List.length_ofFn, B, mpcGreedyBandwidth]
          omega)
        (fun u ↦ by
          have htake_car : (mem6 u).take carLen = memOf chosen u := by
            simp only [mem6, mem3, List.append_assoc, List.take_left' (hcar_len chosen u)]
          have hwin_bits : ((mem6 u).drop carLen).take (1 + wGain + wIdx) = encAM winAM := by
            simp only [mem6, mem3, List.append_assoc, List.drop_left' (hcar_len chosen u)]
            exact List.take_left' (length_encodeArgMax wGain wIdx (toUnb winAM))
          simp only [htake_car, hwin_bits, hdec_win]
          cases (toUnb winAM).val with
          | none => rw [hcar_len]; unfold B mpcGreedyBandwidth; omega
          | some p =>
            simp only [List.length_append, length_encodeFinset, B, mpcGreedyBandwidth,
              greedyCarrierLen]
            omega)
    have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
      intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
    have hsteps_eq : mpcGreedyStepRounds n m = [r1] ++ r2 ++ r3 ++ [r4] ++ r5 ++ r6 ++ [r7] := rfl
    rw [hsteps_eq]
    refine ⟨?_, ?_⟩
    · rw [runSteps_append, runSteps_append, runSteps_append, runSteps_append,
        runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind,
        hrun3, PMF.pure_bind, hrun4, PMF.pure_bind, hrun5, PMF.pure_bind, hrun6, PMF.pure_bind,
        hrun7]
    · refine withinStrictBandwidth_append (withinStrictBandwidth_append
        (withinStrictBandwidth_append (withinStrictBandwidth_append
          (withinStrictBandwidth_append (withinStrictBandwidth_append hbw1 ?_) ?_) ?_) ?_) ?_) ?_
      · intro m1 hm1; have := hsupp (hrun1 ▸ hm1); subst this; exact hbw2
      · intro m2 hm2
        rw [runSteps_append, hrun1, PMF.pure_bind, hrun2] at hm2
        have := hsupp hm2; subst this; exact hbw3
      · intro m3 hm3
        rw [runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind, hrun3]
          at hm3
        have := hsupp hm3; subst this; exact hbw4
      · intro m4 hm4
        rw [runSteps_append, runSteps_append, runSteps_append, hrun1, PMF.pure_bind,
          hrun2, PMF.pure_bind, hrun3, PMF.pure_bind, hrun4] at hm4
        have := hsupp hm4; subst this; exact hbw5
      · intro m5 hm5
        rw [runSteps_append, runSteps_append, runSteps_append, runSteps_append, hrun1,
          PMF.pure_bind, hrun2, PMF.pure_bind, hrun3, PMF.pure_bind, hrun4, PMF.pure_bind, hrun5]
          at hm5
        have := hsupp hm5; subst this; exact hbw6
      · intro m6 hm6
        rw [runSteps_append, runSteps_append, runSteps_append, runSteps_append, runSteps_append,
          hrun1, PMF.pure_bind, hrun2, PMF.pure_bind, hrun3, PMF.pure_bind, hrun4, PMF.pure_bind,
          hrun5, PMF.pure_bind, hrun6] at hm6
        have := hsupp hm6; subst this; exact hbw7
  -- Inductive execution over t steps
  have hloop : ∀ (t : ℕ) (chosen : Finset (Fin m)),
      runSteps (repeatSteps (mpcGreedyStepRounds n m) t) (memOf chosen) =
        PMF.pure (memOf (submodularGreedyLoop (fun I ↦ (coverage S I : ℝ))
          (List.finRange m) t chosen)) ∧
      WithinStrictBandwidth B (repeatSteps (mpcGreedyStepRounds n m) t) (memOf chosen) := by
    intro t
    induction t with
    | zero =>
      intro chosen
      refine ⟨runSteps_nil _, fun u ↦ by
        simp only [hcar_len]; unfold B mpcGreedyBandwidth; omega⟩
    | succ t ih =>
      intro chosen
      obtain ⟨h1, hb1⟩ := hone chosen
      obtain ⟨h2, hb2⟩ := ih (submodularGreedyStep (fun I ↦ (coverage S I : ℝ))
        (List.finRange m) chosen)
      refine ⟨?_, ?_⟩
      · simp only [repeatSteps]
        rw [runSteps_append, h1, PMF.pure_bind]
        exact h2
      · simp only [repeatSteps]
        refine withinStrictBandwidth_append hb1 fun m' hm' ↦ ?_
        rw [h1, PMF.support_pure, Set.mem_singleton_iff] at hm'
        subst hm'
        exact hb2
  have herase : (List.finRange m).eraseDups = List.finRange m := by
    have haux : ∀ (l : List (Fin m)), l.Nodup → l.eraseDups = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, hr⟩
        have hfilt : rest.filter (fun b ↦ !(b == a)) = rest := by
          refine List.filter_eq_self.mpr fun b hb ↦ ?_
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
          rintro rfl
          exact ha hb
        simp only [List.eraseDups_cons, hfilt, ih hr]
    exact haux _ (List.nodup_finRange m)
  have hgreedy_eq :
      submodularGreedyLoop (fun I ↦ (coverage S I : ℝ)) (List.finRange m) k ∅ = greedyOut := by
    simp [greedyOut, submodularGreedy, herase]
  have hinit_eq : (fun u ↦ (mpcGreedyProtocol n m k).init u (S u)) = memOf ∅ := by
    funext u; simp [mpcGreedyProtocol, memOf]
  obtain ⟨hrun_all, hbw_all⟩ := hloop k ∅
  rw [hgreedy_eq] at hrun_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MPCProtocol.rounds_eq_length]; simp [proto, mpcGreedyProtocol, length_repeatSteps]
  · rw [MPCProtocol.withinStrictBandwidth_iff]
    rw [hinit_eq]
    exact hbw_all
  · rw [MPCProtocol.run_eq_map]; unfold proto mpcGreedyProtocol
    dsimp only
    rw [show (fun u ↦ encodeFinset (S u) ++ encodeFinset (∅ : Finset (Fin n)) ++
        encodeFinset (∅ : Finset (Fin m))) = memOf ∅ from hinit_eq, hrun_all]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
    congr 1; funext u
    exact (hdec_car greedyOut u).2.2
  · exact card_submodularGreedy_le (fun I ↦ (coverage S I : ℝ)) (List.finRange m) k
  · obtain ⟨Istar, hIstar_card, hIstar_cov⟩ := exists_optCoverage S k
    rw [← hIstar_cov]
    have hmono : Monotone (fun I : Finset (Fin m) ↦ (coverage S I : ℝ)) := by
      intro A B hAB
      change (coverage S A : ℝ) ≤ (coverage S B : ℝ)
      exact Nat.cast_le.mpr
        (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left S hAB))
    have hsub : Istar ⊆ (List.finRange m).toFinset := by
      intro x _; simp
    exact one_sub_exp_neg_one_mul_le_submodularGreedy (isSubmodular_coverage S) hmono
      (by simp [coverage_empty]) (List.finRange m) k hsub hIstar_card
  · exact hinit_eq ▸ hrun_all


/-! ### Semantic Bandwidth API for `mpcGreedyBandwidth` and `greedyCarrierLen` -/

/-- `n` is bounded above by `mpcGreedyBandwidth n m`. -/
theorem n_le_mpcGreedyBandwidth (n m : ℕ) : n ≤ mpcGreedyBandwidth n m := by
  unfold mpcGreedyBandwidth greedyCarrierLen; omega

/-- `n + n + m` is bounded above by `mpcGreedyBandwidth n m`. -/
theorem greedyCarrierLen_le_mpcGreedyBandwidth (n m : ℕ) :
    n + n + m ≤ mpcGreedyBandwidth n m := by
  unfold mpcGreedyBandwidth greedyCarrierLen; omega

/-- `mpcGreedyBandwidth` is monotone in `n`. -/
theorem mpcGreedyBandwidth_mono_n {n₁ n₂ m : ℕ} (hn : n₁ ≤ n₂) :
    mpcGreedyBandwidth n₁ m ≤ mpcGreedyBandwidth n₂ m := by
  unfold mpcGreedyBandwidth greedyCarrierLen
  have hcl := Nat.clog_mono_right 2 (show n₁ + 1 ≤ n₂ + 1 by omega)
  omega

end Papers.arxiv_2411_11277

end
