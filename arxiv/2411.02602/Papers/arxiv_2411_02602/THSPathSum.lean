module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Papers.arxiv_2411_02602.SpectralAndGap

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Path-Sum Expansion for `{Toffoli, H, S}` Verifier Families

This module formalizes the exact five-state phase-algebra path-sum expansion underlying Theorem 3 of
Rhodes, Slezak, Chowdhury, and Subaşı (`arXiv:2411.02602`, Section 3, `main.tex:353-379`):

* For every gate `g` in `{NOT, CNOT, Toffoli, H, S}`, scaling Hadamard gates by `√2` produces
  matrix entries in `{0, 1, -1, i, -i}`, represented canonically by codes `{0, 1, 2, 3, 4}`
  (`qEntryCode_eq_matrix`).
* Expanding the amplitude `√2^h ⟨y | U | init⟩` along `T - 1` intermediate basis states yields
  `circuit_run_phaseCodes_eq_sum_ketChainFn`, which agrees with the iterative bit-sliced evaluator
  `ketChainCode` (`ketChainCode_eq_ketChainFn`).
* Summing `|⟨y | U | x, u, 0⟩|²` over witnesses `u` and accepting outputs `y` yields the exact
  trace formula `Re(Tr[𝒱_x]) = (g(x) - f(x)) / 2^{h_r(|x|)}` over
  `N* = 2 t_r (w_r + a_tot) - (a_tot + 1)`-bit paths (`re_trace_ths_eq_pathGap_div`).

## Main definitions

* `Papers.arxiv_2411_02602.phaseCodeToComplex`, `mulPhaseCode`, `conjPhaseCode`, `phaseCodeSign`
* `Papers.arxiv_2411_02602.qEntryCode`, `ketChainCode`, `ketChainFn`
* `Papers.arxiv_2411_02602.thsPathBits`, `thsPathCode`, `thsPosPathCount`, `thsNegPathCount`,
  `thsPathTraceGap`

## Main results

* `Papers.arxiv_2411_02602.qEntryCode_eq_matrix`
* `Papers.arxiv_2411_02602.ketChainCode_eq_ketChainFn`
* `Papers.arxiv_2411_02602.circuit_run_phaseCodes_eq_sum_ketChainFn`
* `Papers.arxiv_2411_02602.re_trace_ths_eq_pathGap_div`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum

/-! ### Part 1: Five-state phase algebra (`{0, 1, i, -1, -i}`) and single-gate matrix entries -/

section PhaseAlgebra

/-- Complex amplitude represented by a 5-state phase code:
`0 ↦ 0`, `1 ↦ 1`, `2 ↦ i`, `3 ↦ -1`, `4 ↦ -i`. -/
@[expose] noncomputable def phaseCodeToComplex : ℕ → ℂ
  | 1 => 1
  | 2 => Complex.I
  | 3 => -1
  | 4 => -Complex.I
  | _ => 0

/-- Product of two 5-state phase codes in `{0, 1, 2, 3, 4}`. -/
@[expose] def mulPhaseCode (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else ((a - 1 + (b - 1)) % 4) + 1

/-- Complex conjugate of a 5-state phase code in `{0, 1, 2, 3, 4}`. -/
@[expose] def conjPhaseCode (a : ℕ) : ℕ :=
  if a = 0 then 0 else ((4 - (a - 1)) % 4) + 1

/-- Signed real part `Re(phaseCodeToComplex a) ∈ {-1, 0, 1}` as an integer. -/
@[expose] def phaseCodeSign (a : ℕ) : ℤ :=
  if a = 1 then 1 else if a = 3 then -1 else 0

theorem mulPhaseCode_eq (a b : ℕ) :
    mulPhaseCode a b = if a = 0 ∨ b = 0 then 0 else ((a - 1 + (b - 1)) % 4) + 1 := rfl

theorem conjPhaseCode_eq (a : ℕ) :
    conjPhaseCode a = if a = 0 then 0 else ((4 - (a - 1)) % 4) + 1 := rfl

theorem phaseCodeSign_eq (a : ℕ) :
    phaseCodeSign a = if a = 1 then 1 else if a = 3 then -1 else 0 := rfl

theorem mulPhaseCode_le_four (a b : ℕ) : mulPhaseCode a b ≤ 4 := by
  unfold mulPhaseCode
  split_ifs <;> omega

theorem conjPhaseCode_le_four (a : ℕ) : conjPhaseCode a ≤ 4 := by
  unfold conjPhaseCode
  split_ifs <;> omega

theorem phaseCodeToComplex_mul {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    phaseCodeToComplex (mulPhaseCode a b) = phaseCodeToComplex a * phaseCodeToComplex b := by
  interval_cases a <;> interval_cases b <;>
    simp [mulPhaseCode, phaseCodeToComplex, Complex.I_mul_I]

theorem phaseCodeToComplex_conj {a : ℕ} (ha : a ≤ 4) :
    phaseCodeToComplex (conjPhaseCode a) = star (phaseCodeToComplex a) := by
  interval_cases a <;> simp [conjPhaseCode, phaseCodeToComplex]

theorem re_phaseCodeToComplex {a : ℕ} (ha : a ≤ 4) :
    (phaseCodeToComplex a).re = (phaseCodeSign a : ℝ) := by
  interval_cases a <;> simp [phaseCodeToComplex, phaseCodeSign]

theorem abs_phaseCodeSign_le_one (a : ℕ) : |phaseCodeSign a| ≤ 1 := by
  unfold phaseCodeSign
  split_ifs <;> norm_num

/-- Scaled matrix entry `⟨u | q_g | v⟩` encoded in `{0, 1, 2, 3, 4}` for a `{Toffoli, H, S}`
gate code `g` on bitstrings `u, v` of length `m` (`q_H = √2 H`, `q_g = g` otherwise). -/
@[expose] def qEntryCode (g : PhaseGateCode) (u v : List Bool) : ℕ :=
  if g.1 then
    if g.2.1 then
      if decide (u = v) then (if v.getD g.2.2.1 false then 4 else 1) else 0
    else
      if decide (u = v) then (if v.getD g.2.2.1 false then 2 else 1) else 0
  else if g.2.1 then
    if (List.range u.length).all fun j =>
        decide (j = g.2.2.1) || decide (u.getD j false = v.getD j false) then
      if u.getD g.2.2.1 false && v.getD g.2.2.1 false then 3 else 1
    else 0
  else
    let ctrl := g.2.2.2.all fun c => v.getD c false
    if (List.range u.length).all fun j =>
        decide (u.getD j false =
          if j = g.2.2.1 then v.getD g.2.2.1 false ^^ ctrl else v.getD j false) then
      1
    else 0

theorem qEntryCode_eq (g : PhaseGateCode) (u v : List Bool) :
    qEntryCode g u v =
      if g.1 then
        if g.2.1 then
          if decide (u = v) then (if v.getD g.2.2.1 false then 4 else 1) else 0
        else
          if decide (u = v) then (if v.getD g.2.2.1 false then 2 else 1) else 0
      else if g.2.1 then
        if (List.range u.length).all fun j =>
            decide (j = g.2.2.1) || decide (u.getD j false = v.getD j false) then
          if u.getD g.2.2.1 false && v.getD g.2.2.1 false then 3 else 1
        else 0
      else
        let ctrl := g.2.2.2.all fun c => v.getD c false
        if (List.range u.length).all fun j =>
            decide (u.getD j false =
              if j = g.2.2.1 then v.getD g.2.2.1 false ^^ ctrl else v.getD j false) then
          1
        else 0 := rfl

theorem qEntryCode_le_four (g : PhaseGateCode) (u v : List Bool) : qEntryCode g u v ≤ 4 := by
  unfold qEntryCode
  dsimp only
  split_ifs <;> omega

/-- Complex scaling factor `√2` for Hadamard codes and `1` for classical/`S` codes. -/
@[expose] noncomputable def thsScale (g : PhaseGateCode) : ℂ :=
  if g.1 = false ∧ g.2.1 = true then ((Real.sqrt 2 : ℝ) : ℂ) else 1

theorem thsScale_prod_eq {gs : List PhaseGateCode} :
    (gs.map thsScale).prod = (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount gs) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.prod_cons, ih, phaseHadamardCount_cons]
    rcases g with ⟨isP, isH, t, cs⟩
    cases isP <;> cases isH <;> simp [thsScale, pow_succ, mul_comm]

/-- Single-gate entry identity: for every well-formed `{Toffoli, H, S}` gate code `g` denoting
placed gate `p`, multiplying `p.matrix u v` by `thsScale g` yields `qEntryCode g (ofFn u) (ofFn v)`.
-/
theorem qEntryCode_eq_matrix {m : ℕ} {g : PhaseGateCode} {p : PlacedGate m}
    (hg : g.WellFormed m) (hths : IsTHSGateCode g) (hp : g.toPlacedGate? m = some p)
    (u v : Fin m → Bool) :
    (p.eval (ket v)).ofLp u * thsScale g =
      phaseCodeToComplex (qEntryCode g (List.ofFn u) (List.ofFn v)) := by
  have hgetD (w : Fin m → Bool) {j : ℕ} (hj : j < m) :
      (List.ofFn w).getD j false = w ⟨j, hj⟩ := by
    simp [List.getD_eq_getElem?_getD, hj]
  rcases g with ⟨isP, isH, t, cs⟩
  cases isP
  · -- Standard GateCode: Hadamard or classical NOT/CNOT/Toffoli
    cases isH
    · -- Classical gate `(false, false, t, cs)`
      have ht : t < m := hg.2.2 t List.mem_cons_self
      have hgate : GateCode.toPlacedGate? m (false, t, cs) = some p := hp
      rw [GateCode.eval_toPlacedGate_ket hgate ht v, thsScale]
      simp only [Bool.false_eq_true, and_false, ↓reduceIte, mul_one, ket_apply, qEntryCode,
        List.length_ofFn]
      have hall_iff :
          ((List.range m).all fun j =>
            decide ((List.ofFn u).getD j false =
              if j = t then (List.ofFn v).getD t false ^^
                (cs.all fun c => (List.ofFn v).getD c false)
              else (List.ofFn v).getD j false)) = true ↔
            u = Function.update v ⟨t, ht⟩
              (v ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn v).getD c false) := by
        rw [List.all_eq_true]
        constructor
        · intro h
          funext j
          have hj := h j.1 (List.mem_range.mpr j.2)
          simp only [decide_eq_true_eq, hgetD u j.2, hgetD v j.2, hgetD v ht] at hj
          rw [hj]
          by_cases hjt : j = ⟨t, ht⟩
          · subst hjt; simp
          · have hne : j.1 ≠ t := fun h' => hjt (Fin.ext h')
            simp [hne, Function.update_of_ne hjt]
        · intro h j hj
          have hjm : j < m := List.mem_range.mp hj
          simp only [decide_eq_true_eq, hgetD u hjm, hgetD v hjm, hgetD v ht]
          have h1 := congrFun h ⟨j, hjm⟩
          rw [h1]
          by_cases hjt : j = t
          · subst hjt; simp
          · have hne : (⟨j, hjm⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h' => hjt (congrArg Fin.val h')
            rw [Function.update_of_ne hne]
            simp [hjt]
      by_cases heq : u = Function.update v ⟨t, ht⟩
          (v ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn v).getD c false)
      · rw [ite_eq_left heq, hall_iff.mpr heq]; rfl
      · have hfalse : ((List.range m).all fun j =>
            decide ((List.ofFn u).getD j false =
              if j = t then (List.ofFn v).getD t false ^^
                (cs.all fun c => (List.ofFn v).getD c false)
              else (List.ofFn v).getD j false)) = false :=
          Bool.eq_false_iff.mpr (mt hall_iff.mp heq)
        rw [ite_eq_right heq, hfalse]; rfl
    · -- Hadamard gate `(false, true, t, cs)` with `cs = []`
      obtain ⟨ht, rfl⟩ := hg
      have hgate : GateCode.toPlacedGate? m (true, t, []) = some p := hp
      rw [GateCode.eval_toPlacedGate_hadamard_ket hgate ht v, thsScale]
      simp only [and_self, ↓reduceIte, qEntryCode, Bool.false_eq_true, List.length_ofFn,
        hgetD u ht, hgetD v ht]
      have hsum_apply :
          (∑ c : Bool, ((if v ⟨t, ht⟩ && c then -1 else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (Function.update v ⟨t, ht⟩ c)).ofLp u =
          if ∀ j : Fin m, j ≠ ⟨t, ht⟩ → u j = v j then
            (if v ⟨t, ht⟩ && u ⟨t, ht⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0 := by
        rw [Fintype.sum_bool]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Function.eq_update_iff]
        by_cases hagree : ∀ j : Fin m, j ≠ ⟨t, ht⟩ → u j = v j
        · rw [ite_eq_left hagree]
          cases hu : u ⟨t, ht⟩
          · simp only [Bool.false_eq_true, false_and, ↓reduceIte, true_and, zero_add,
              Bool.and_false]
            rw [ite_eq_left hagree]
          · simp only [true_and, Bool.true_eq_false, false_and, ↓reduceIte, add_zero,
              Bool.and_true]
            rw [ite_eq_left hagree]
        · rw [ite_eq_right hagree]
          simp [hagree]
      rw [hsum_apply]
      have hall_iff :
          ((List.range m).all fun j =>
            decide (j = t) || decide ((List.ofFn u).getD j false = (List.ofFn v).getD j false)) =
            true ↔ ∀ j : Fin m, j ≠ ⟨t, ht⟩ → u j = v j := by
        rw [List.all_eq_true]
        constructor
        · intro h j hj
          have h1 := h j.1 (List.mem_range.mpr j.2)
          simp only [Bool.or_eq_true, decide_eq_true_eq, hgetD u j.2, hgetD v j.2] at h1
          exact h1.resolve_left (fun h' => hj (Fin.ext h'))
        · intro h j hj
          have hjm : j < m := List.mem_range.mp hj
          simp only [Bool.or_eq_true, decide_eq_true_eq, hgetD u hjm, hgetD v hjm]
          by_cases hjt : j = t
          · exact Or.inl hjt
          · exact Or.inr (h ⟨j, hjm⟩ fun h' => hjt (congrArg Fin.val h'))
      have hsqrt_cancel : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
        exact Complex.ofReal_one
      by_cases hagree : ∀ j : Fin m, j ≠ ⟨t, ht⟩ → u j = v j
      · rw [ite_eq_left hagree, hall_iff.mpr hagree, ite_eq_left rfl, mul_assoc, hsqrt_cancel,
          mul_one, Bool.and_comm (u ⟨t, ht⟩) (v ⟨t, ht⟩)]
        cases v ⟨t, ht⟩ && u ⟨t, ht⟩ <;> simp [phaseCodeToComplex]
      · have hfalse : ((List.range m).all fun j =>
            decide (j = t) || decide ((List.ofFn u).getD j false = (List.ofFn v).getD j false)) =
            false := Bool.eq_false_iff.mpr (mt hall_iff.mp hagree)
        rw [ite_eq_right hagree, hfalse, zero_mul]
        rfl
  · -- Phase gate `S = (true, false, t, [])`
    obtain ⟨rfl, rfl⟩ := hths
    have ht : t < m := hg.2.2 t List.mem_cons_self
    simp only [PhaseGateCode.toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hp
    subst hp
    rw [PlacedGate.eval_ctrlPhase_ket, thsScale]
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, mul_one, WithLp.ofLp_smul,
      Pi.smul_apply, ket_apply, smul_eq_mul, Fin.forall_fin_one, qEntryCode, List.ofFn_inj,
      hgetD v ht]
    by_cases heq : u = v
    · subst heq
      have htarget :
          ({ toFun := ![⟨t, ht⟩],
             inj' := fun i j _ => Subsingleton.elim i j } : Fin 1 ↪ Fin m) 0 = ⟨t, ht⟩ := rfl
      rw [htarget]
      cases hu : u ⟨t, ht⟩ <;> simp [phaseCodeToComplex]
    · simp [heq, phaseCodeToComplex]

end PhaseAlgebra

/-! ### Part 2: Path-sum trace expansion (`Re(Tr[𝒱_x]) = (g(x) - f(x)) / 2^{h_r}`) -/

section THSPathSum

/-- Evaluate the ket-chain phase code in `{0, 1, 2, 3, 4}` along `gs` (`T = gs.length ≥ 1`) from
`initBits` through `T - 1` intermediate bitstrings `zs` (packed into `zBits`) to `yBits`. -/
@[expose] def ketChainCode (m : ℕ) (gs : List PhaseGateCode) (initBits yBits zBits : List Bool) :
    ℕ :=
  let T := gs.length
  (List.range T).foldl (fun acc j =>
    let cur := if j = 0 then initBits else (zBits.drop ((j - 1) * m)).take m
    let nxt := if j + 1 = T then yBits else (zBits.drop (j * m)).take m
    let g := gs.getD j (false, false, 0, [])
    mulPhaseCode acc (qEntryCode g nxt cur)) 1

theorem ketChainCode_eq (m : ℕ) (gs : List PhaseGateCode) (initBits yBits zBits : List Bool) :
    ketChainCode m gs initBits yBits zBits =
      (List.range gs.length).foldl (fun acc j =>
        let cur := if j = 0 then initBits else (zBits.drop ((j - 1) * m)).take m
        let nxt := if j + 1 = gs.length then yBits else (zBits.drop (j * m)).take m
        let g := gs.getD j (false, false, 0, [])
        mulPhaseCode acc (qEntryCode g nxt cur)) 1 := rfl

theorem ketChainCode_le_four (m : ℕ) (gs : List PhaseGateCode)
    (initBits yBits zBits : List Bool) :
    ketChainCode m gs initBits yBits zBits ≤ 4 := by
  unfold ketChainCode
  have hstep : ∀ (l : List ℕ) (acc : ℕ), acc ≤ 4 →
      l.foldl (fun acc j =>
        let cur := if j = 0 then initBits else (zBits.drop ((j - 1) * m)).take m
        let nxt := if j + 1 = gs.length then yBits else (zBits.drop (j * m)).take m
        let g := gs.getD j (false, false, 0, [])
        mulPhaseCode acc (qEntryCode g nxt cur)) acc ≤ 4 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons a l ih => intro acc _; exact ih _ (mulPhaseCode_le_four _ _)
  exact hstep _ 1 (by omega)

/-- Recursive phase-chain evaluation on an explicit tuple of `T - 1` intermediate basis states. -/
@[expose] def ketChainFn {m : ℕ} :
    (gs : List PhaseGateCode) → (Fin m → Bool) → (Fin m → Bool) →
      (Fin (gs.length - 1) → (Fin m → Bool)) → ℕ
  | [], _, _, _ => 1
  | [g], init, y, _ => qEntryCode g (List.ofFn y) (List.ofFn init)
  | g :: g' :: gs, init, y, zs =>
      let z0 := zs ⟨0, Nat.zero_lt_succ _⟩
      mulPhaseCode (qEntryCode g (List.ofFn z0) (List.ofFn init))
        (ketChainFn (g' :: gs) z0 y (fun j => zs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

theorem ketChainFn_le_four {m : ℕ} (gs : List PhaseGateCode) (init y : Fin m → Bool)
    (zs : Fin (gs.length - 1) → (Fin m → Bool)) :
    ketChainFn gs init y zs ≤ 4 := by
  match gs with
  | [] => simp [ketChainFn]
  | [g] => exact qEntryCode_le_four g _ _
  | g :: g' :: gs => exact mulPhaseCode_le_four _ _

private theorem mulPhaseCode_assoc {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    mulPhaseCode (mulPhaseCode a b) c = mulPhaseCode a (mulPhaseCode b c) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private theorem mulPhaseCode_one_left {a : ℕ} (ha : a ≤ 4) : mulPhaseCode 1 a = a := by
  interval_cases a <;> decide

private theorem mulPhaseCode_one_right {a : ℕ} (ha : a ≤ 4) : mulPhaseCode a 1 = a := by
  interval_cases a <;> decide

private theorem list_drop_take_ofFn_blocks {m k : ℕ} (hm : 0 < m)
    (zs : Fin k → (Fin m → Bool)) (j : ℕ) (hj : j < k) :
    ((List.ofFn fun idx : Fin (k * m) =>
        zs ⟨idx.1 / m, Nat.div_lt_of_lt_mul (mul_comm k m ▸ idx.2)⟩
          ⟨idx.1 % m, Nat.mod_lt _ hm⟩).drop (j * m)).take m =
      List.ofFn (zs ⟨j, hj⟩) := by
  refine List.ext_getElem (by
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    have hmul : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
    have hadd : j * m + m ≤ k * m := by linarith
    omega) fun r hr1 hr2 => ?_
  have hrm : r < m := by simpa using hr2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have hdiv : (j * m + r) / m = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hrm, zero_add]
  have hmod : (j * m + r) % m = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- The iterative `ketChainCode` agrees with `ketChainFn` on packed intermediate basis states. -/
theorem ketChainCode_eq_ketChainFn {m : ℕ} (hm : 0 < m) (gs : List PhaseGateCode)
    (hgs : 0 < gs.length) (init y : Fin m → Bool)
    (zs : Fin (gs.length - 1) → (Fin m → Bool)) :
    let zBits := List.ofFn fun idx : Fin ((gs.length - 1) * m) =>
      zs ⟨idx.1 / m, Nat.div_lt_of_lt_mul (mul_comm (gs.length - 1) m ▸ idx.2)⟩
        ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    ketChainCode m gs (List.ofFn init) (List.ofFn y) zBits = ketChainFn gs init y zs := by
  intro zBits
  unfold ketChainCode
  have hfold_congr : ∀ (l : List ℕ) (f₁ f₂ : ℕ → ℕ → ℕ) (a : ℕ),
      (∀ x ∈ l, ∀ b, f₁ b x = f₂ b x) → l.foldl f₁ a = l.foldl f₂ a := by
    intro l f₁ f₂ a h
    induction l generalizing a with
    | nil => rfl
    | cons x l ihl =>
      simp only [List.foldl_cons, h x List.mem_cons_self a]
      exact ihl _ fun y hy => h y (List.mem_cons_of_mem _ hy)
  have hsuff : ∀ (gs' : List PhaseGateCode) (hpos : 0 < gs'.length)
      (init' y' : Fin m → Bool) (zs' : Fin (gs'.length - 1) → (Fin m → Bool)),
      (List.range gs'.length).foldl (fun acc j =>
        let cur := if j = 0 then List.ofFn init'
          else if h1 : j - 1 < gs'.length - 1 then List.ofFn (zs' ⟨j - 1, h1⟩) else []
        let nxt := if j + 1 = gs'.length then List.ofFn y'
          else if h2 : j < gs'.length - 1 then List.ofFn (zs' ⟨j, h2⟩) else []
        let g := gs'.getD j (false, false, 0, [])
        mulPhaseCode acc (qEntryCode g nxt cur)) 1 =
      ketChainFn gs' init' y' zs' := by
    intro gs'
    induction gs' with
    | nil => intro hpos; simp at hpos
    | cons g rest ih =>
      intro _ init' y' zs'
      cases rest with
      | nil =>
        simp [ketChainFn, mulPhaseCode_one_left (qEntryCode_le_four _ _ _)]
      | cons g' rest' =>
        rw [show List.range (g :: g' :: rest').length = List.range ((g' :: rest').length + 1)
            from rfl, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have h0_ne : ¬ (0 + 1 = (g :: g' :: rest').length) := by simp
        simp only [↓reduceIte, h0_ne, List.getD_cons_zero,
          mulPhaseCode_one_left (qEntryCode_le_four _ _ _)]
        have hacc_factor : ∀ (l : List ℕ) (step : ℕ → ℕ) (hstep : ∀ j ∈ l, step j ≤ 4)
            (a : ℕ) (ha : a ≤ 4),
            l.foldl (fun acc j => mulPhaseCode acc (step j)) a =
              mulPhaseCode a (l.foldl (fun acc j => mulPhaseCode acc (step j)) 1) := by
          intro l step hstep a ha
          have hl4 : ∀ (l' : List ℕ) (u : ℕ), u ≤ 4 →
              l'.foldl (fun acc j => mulPhaseCode acc (step j)) u ≤ 4 := by
            intro l'
            induction l' with
            | nil => intro u hu; exact hu
            | cons _ l' ihl' => intro u _; exact ihl' _ (mulPhaseCode_le_four _ _)
          induction l generalizing a with
          | nil => simp [mulPhaseCode_one_right ha]
          | cons x l ihl =>
            simp only [List.foldl_cons]
            have hx : step x ≤ 4 := hstep x List.mem_cons_self
            have htail : ∀ j ∈ l, step j ≤ 4 := fun j hj => hstep j (List.mem_cons_of_mem _ hj)
            rw [ihl htail _ (mulPhaseCode_le_four _ _), ihl htail _ (mulPhaseCode_le_four _ _),
              mulPhaseCode_one_left hx]
            exact mulPhaseCode_assoc ha hx (hl4 l 1 (by omega))
        let z0 := zs' ⟨0, Nat.zero_lt_succ _⟩
        let zsTail : Fin ((g' :: rest').length - 1) → (Fin m → Bool) :=
          fun j => zs' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        have h0_lt : 0 < (g :: g' :: rest').length - 1 := Nat.zero_lt_succ _
        have hnxt0 : (if h2 : 0 < (g :: g' :: rest').length - 1 then List.ofFn (zs' ⟨0, h2⟩)
            else []) = List.ofFn z0 := by
          rw [dite_eq_left h0_lt]
        rw [hnxt0]
        have hcongr_fold :
            (List.range (g' :: rest').length).foldl (fun acc j =>
              let cur := if j + 1 = 0 then List.ofFn init'
                else if h1 : j + 1 - 1 < (g :: g' :: rest').length - 1 then
                  List.ofFn (zs' ⟨j + 1 - 1, h1⟩)
                else []
              let nxt := if j + 1 + 1 = (g :: g' :: rest').length then List.ofFn y'
                else if h2 : j + 1 < (g :: g' :: rest').length - 1 then
                  List.ofFn (zs' ⟨j + 1, h2⟩)
                else []
              let gc := (g :: g' :: rest').getD (j + 1) (false, false, 0, [])
              mulPhaseCode acc (qEntryCode gc nxt cur))
              (qEntryCode g (List.ofFn z0) (List.ofFn init')) =
            (List.range (g' :: rest').length).foldl (fun acc j =>
              let cur := if j = 0 then List.ofFn z0
                else if h1 : j - 1 < (g' :: rest').length - 1 then
                  List.ofFn (zsTail ⟨j - 1, h1⟩)
                else []
              let nxt := if j + 1 = (g' :: rest').length then List.ofFn y'
                else if h2 : j < (g' :: rest').length - 1 then
                  List.ofFn (zsTail ⟨j, h2⟩)
                else []
              let gc := (g' :: rest').getD j (false, false, 0, [])
              mulPhaseCode acc (qEntryCode gc nxt cur))
              (qEntryCode g (List.ofFn z0) (List.ofFn init')) := by
          refine hfold_congr _ _ _ _ fun j hj b => ?_
          have hjm : j < (g' :: rest').length := List.mem_range.mp hj
          have hcur : (if j + 1 = 0 then List.ofFn init'
              else if h1 : j + 1 - 1 < (g :: g' :: rest').length - 1 then
                List.ofFn (zs' ⟨j + 1 - 1, h1⟩)
              else []) =
            (if j = 0 then List.ofFn z0
              else if h1 : j - 1 < (g' :: rest').length - 1 then
                List.ofFn (zsTail ⟨j - 1, h1⟩)
              else []) := by
            have hj_lt : j < (g :: g' :: rest').length - 1 := hjm
            by_cases hj0 : j = 0
            · subst hj0
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel, h0_lt, ↓reduceDIte, z0]
            · have hj1 : j - 1 < (g' :: rest').length - 1 := by simp at hjm ⊢; omega
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel, hj_lt, ↓reduceDIte, hj0, hj1, zsTail]
              congr 2; apply Fin.ext; dsimp only; omega
          have hnxt : (if j + 1 + 1 = (g :: g' :: rest').length then List.ofFn y'
              else if h2 : j + 1 < (g :: g' :: rest').length - 1 then
                List.ofFn (zs' ⟨j + 1, h2⟩)
              else []) =
            (if j + 1 = (g' :: rest').length then List.ofFn y'
              else if h2 : j < (g' :: rest').length - 1 then
                List.ofFn (zsTail ⟨j, h2⟩)
              else []) := by
            have heq_len : (j + 1 + 1 = (g :: g' :: rest').length) ↔
                (j + 1 = (g' :: rest').length) := by simp
            by_cases h1 : j + 1 = (g' :: rest').length
            · simp [h1]
            · have hlen1 : (g :: g' :: rest').length - 1 = rest'.length + 1 := rfl
              have hlen2 : (g' :: rest').length = rest'.length + 1 := rfl
              have hlen3 : (g' :: rest').length - 1 = rest'.length := rfl
              have h2a : j + 1 < (g :: g' :: rest').length - 1 := by omega
              have h2b : j < (g' :: rest').length - 1 := by omega
              simp only [heq_len, h1, ↓reduceIte, h2a, h2b, ↓reduceDIte, zsTail]
          rw [hcur, hnxt, List.getD_cons_succ]
        rw [hcongr_fold]
        rw [hacc_factor _ _ (fun j _ => qEntryCode_le_four _ _ _) _ (qEntryCode_le_four _ _ _)]
        rw [ih (by simp) z0 y' zsTail]
        rfl
  rw [← hsuff gs hgs init y zs]
  refine hfold_congr _ _ _ 1 fun j hj b => ?_
  have hjm : j < gs.length := List.mem_range.mp hj
  have hcur : (if j = 0 then List.ofFn init else (zBits.drop ((j - 1) * m)).take m) =
      if j = 0 then List.ofFn init
      else if h1 : j - 1 < gs.length - 1 then List.ofFn (zs ⟨j - 1, h1⟩) else [] := by
    by_cases hj0 : j = 0
    · simp [hj0]
    · have h1 : j - 1 < gs.length - 1 := by omega
      simp only [hj0, ↓reduceIte, h1, ↓reduceDIte]
      exact list_drop_take_ofFn_blocks hm zs (j - 1) h1
  have hnxt : (if j + 1 = gs.length then List.ofFn y else (zBits.drop (j * m)).take m) =
      if j + 1 = gs.length then List.ofFn y
      else if h2 : j < gs.length - 1 then List.ofFn (zs ⟨j, h2⟩) else [] := by
    by_cases h1 : j + 1 = gs.length
    · simp [h1]
    · have h2 : j < gs.length - 1 := by omega
      simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
      exact list_drop_take_ofFn_blocks hm zs j h2
  rw [hcur, hnxt]

/-- **Amplitude path-sum identity** for any non-empty well-formed `{Toffoli, H, S}` circuit `gs` on
`m` qubits: `√2^h · ⟨y | U | init⟩ = ∑_{zs} phaseCodeToComplex (ketChainFn gs init y zs)`. -/
theorem circuit_run_phaseCodes_eq_sum_ketChainFn {m : ℕ} (gs : List PhaseGateCode)
    (hpos : 0 < gs.length) (hwf : ∀ g ∈ gs, g.WellFormed m) (hths : ∀ g ∈ gs, IsTHSGateCode g)
    (init y : Fin m → Bool) :
    (Circuit.run (Circuit.ofPhaseCodes m gs) init).ofLp y *
        (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount gs) =
      ∑ zs : Fin (gs.length - 1) → (Fin m → Bool),
        phaseCodeToComplex (ketChainFn gs init y zs) := by
  induction gs generalizing init with
  | nil => simp at hpos
  | cons g rest ih =>
    have hg_wf : g.WellFormed m := hwf g List.mem_cons_self
    have hg_ths : IsTHSGateCode g := hths g List.mem_cons_self
    obtain ⟨p, hp⟩ : ∃ p, g.toPlacedGate? m = some p :=
      Option.isSome_iff_exists.mp (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hg_wf)
    cases rest with
    | nil =>
      have hof : Circuit.ofPhaseCodes m [g] = [p] := by
        simp [Circuit.ofPhaseCodes, hp]
      have hscale : (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount [g]) = thsScale g := by
        rw [← thsScale_prod_eq]; simp
      rw [hof, Circuit.run, Circuit.eval_cons, Circuit.eval_nil, hscale,
        qEntryCode_eq_matrix hg_wf hg_ths hp y init]
      have huniq : (Finset.univ : Finset (Fin ([g].length - 1) → (Fin m → Bool))) =
          {Fin.elim0} := by
        ext f; simp [funext_iff]
      rw [huniq, Finset.sum_singleton]
      rfl
    | cons g' rest' =>
      have hof : Circuit.ofPhaseCodes m (g :: g' :: rest') =
          p :: Circuit.ofPhaseCodes m (g' :: rest') := by
        simp [Circuit.ofPhaseCodes, hp]
      have hscale : (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount (g :: g' :: rest')) =
          thsScale g * (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount (g' :: rest')) := by
        rw [← thsScale_prod_eq, ← thsScale_prod_eq, List.map_cons, List.prod_cons]
      rw [hof, Circuit.run, Circuit.eval_cons, hscale]
      have hexp : p.eval (ket init) = ∑ z : Fin m → Bool, (p.eval (ket init)).ofLp z • ket z :=
        (sum_smul_ket (p.eval (ket init))).symm
      rw [hexp, map_sum]
      simp_rw [map_smul]
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
      have hterm (z : Fin m → Bool) :
          ((p.eval (ket init)).ofLp z •
              (Circuit.eval (Circuit.ofPhaseCodes m (g' :: rest')) (ket z))).ofLp y *
            (thsScale g * (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount (g' :: rest'))) =
          phaseCodeToComplex (qEntryCode g (List.ofFn z) (List.ofFn init)) *
            ∑ zs' : Fin ((g' :: rest').length - 1) → (Fin m → Bool),
              phaseCodeToComplex (ketChainFn (g' :: rest') z y zs') := by
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        change (p.eval (ket init)).ofLp z *
            (Circuit.run (Circuit.ofPhaseCodes m (g' :: rest')) z).ofLp y *
            (thsScale g * (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount (g' :: rest'))) = _
        rw [show (p.eval (ket init)).ofLp z *
              (Circuit.run (Circuit.ofPhaseCodes m (g' :: rest')) z).ofLp y *
              (thsScale g * (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount (g' :: rest'))) =
            ((p.eval (ket init)).ofLp z * thsScale g) *
              ((Circuit.run (Circuit.ofPhaseCodes m (g' :: rest')) z).ofLp y *
                (((Real.sqrt 2 : ℝ) : ℂ) ^ phaseHadamardCount (g' :: rest'))) by ring,
          qEntryCode_eq_matrix hg_wf hg_ths hp z init,
          ih (by simp) (fun c hc => hwf c (List.mem_cons_of_mem _ hc))
            (fun c hc => hths c (List.mem_cons_of_mem _ hc)) z]
      simp_rw [hterm, Finset.mul_sum]
      have hlen_eq : (g :: g' :: rest').length - 1 = ((g' :: rest').length - 1) + 1 := by simp
      let e : ((Fin m → Bool) × (Fin ((g' :: rest').length - 1) → (Fin m → Bool))) ≃
          (Fin ((g :: g' :: rest').length - 1) → (Fin m → Bool)) :=
        (Fin.consEquiv (fun _ : Fin (((g' :: rest').length - 1) + 1) => (Fin m → Bool))).trans
          (Equiv.piCongrLeft' (fun _ => (Fin m → Bool)) (finCongr hlen_eq.symm))
      rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e]
      intro ⟨z, zs'⟩
      dsimp only [ketChainFn]
      rw [phaseCodeToComplex_mul (qEntryCode_le_four _ _ _) (ketChainFn_le_four _ _ _ _)]
      have he0 : e (z, zs') ⟨0, Nat.zero_lt_succ _⟩ = z := by
        simp [e, finCongr, Fin.consEquiv]
      have heS (j : Fin ((g' :: rest').length - 1)) :
          e (z, zs') ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = zs' j := by
        simp only [e, Equiv.trans_apply, Equiv.piCongrLeft'_apply, finCongr_symm,
          finCongr_apply, Fin.cast_mk, Fin.consEquiv_apply]
        exact Fin.cons_succ (α := fun _ => Fin m → Bool) z zs' j
      simp_rw [he0, heS]

/-- Path bit-length `N* = w + (m - 1) + 2 (T - 1) m = 2 T m - ((m - w) + 1)` (`main.tex:380`). -/
@[expose] def thsPathBits (V : UniformTHSVerifierFamily) (n : ℕ) : ℕ :=
  V.witnessLength n + (V.width n - 1) + 2 * (V.gateCount n - 1) * V.width n

theorem thsPathBits_eq_sum (V : UniformTHSVerifierFamily) (n : ℕ) :
    thsPathBits V n =
      V.witnessLength n + (V.width n - 1) + 2 * (V.gateCount n - 1) * V.width n := rfl

theorem thsPathBits_eq (V : UniformTHSVerifierFamily) {n : ℕ} (hT : 1 ≤ V.gateCount n) :
    thsPathBits V n =
      2 * V.gateCount n * (V.witnessLength n + (V.width n - V.witnessLength n)) -
        ((V.width n - V.witnessLength n) + 1) := by
  have hm := V.width_pos n
  have hle : V.witnessLength n ≤ V.width n := by have := V.add_witnessLength_le n; omega
  rw [Nat.add_sub_of_le hle]
  unfold thsPathBits
  have hmul : 2 * (V.gateCount n - 1) * V.width n + 2 * V.width n =
      2 * V.gateCount n * V.width n := by
    have : V.gateCount n - 1 + 1 = V.gateCount n := by omega
    calc 2 * (V.gateCount n - 1) * V.width n + 2 * V.width n
        = 2 * ((V.gateCount n - 1) + 1) * V.width n := by ring
      _ = 2 * V.gateCount n * V.width n := by rw [this]
  omega

/-- Full trace path code in `{0, 1, 2, 3, 4}` for a `{Toffoli, H, S}` verifier `V` on input `x`
and packed `N*`-bit path `p = (u, y_tail, zs_ket, zs_bra)`. -/
@[expose] def thsPathCode (V : UniformTHSVerifierFamily) (x p : List Bool) : ℕ :=
  let n := x.length
  let m := V.width n
  let w := V.witnessLength n
  let gs := V.gates n
  let T := gs.length
  let halfLen := (T - 1) * m
  let uBits := p.take w
  let yBits := true :: (p.drop w).take (m - 1)
  let zKet := (p.drop (w + (m - 1))).take halfLen
  let zBra := (p.drop (w + (m - 1) + halfLen)).take halfLen
  let initBits := (x ++ uBits ++ List.replicate (m - (n + w)) false).take m
  let kCode := ketChainCode m gs initBits yBits zKet
  let bCode := ketChainCode m gs initBits yBits zBra
  mulPhaseCode (conjPhaseCode bCode) kCode

theorem thsPathCode_eq (V : UniformTHSVerifierFamily) (x p : List Bool) :
    thsPathCode V x p =
      let n := x.length
      let m := V.width n
      let w := V.witnessLength n
      let gs := V.gates n
      let halfLen := (gs.length - 1) * m
      let uBits := p.take w
      let yBits := true :: (p.drop w).take (m - 1)
      let zKet := (p.drop (w + (m - 1))).take halfLen
      let zBra := (p.drop (w + (m - 1) + halfLen)).take halfLen
      let initBits := (x ++ uBits ++ List.replicate (m - (n + w)) false).take m
      mulPhaseCode (conjPhaseCode (ketChainCode m gs initBits yBits zBra))
        (ketChainCode m gs initBits yBits zKet) := rfl

theorem thsPathCode_le_four (V : UniformTHSVerifierFamily) (x p : List Bool) :
    thsPathCode V x p ≤ 4 :=
  mulPhaseCode_le_four _ _

/-- Positive (`+1`) path count `g(x)` (`main.tex:371`). -/
@[expose] def thsPosPathCount (V : UniformTHSVerifierFamily) (x : List Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin (thsPathBits V x.length) → Bool =>
    thsPathCode V x (List.ofFn p) = 1).card

/-- Negative (`-1`) path count `f(x)` (`main.tex:376`). -/
@[expose] def thsNegPathCount (V : UniformTHSVerifierFamily) (x : List Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin (thsPathBits V x.length) → Bool =>
    thsPathCode V x (List.ofFn p) = 3).card

/-- Signed path gap `r(x) = g(x) - f(x)` (`main.tex:376`). -/
@[expose] def thsPathTraceGap (V : UniformTHSVerifierFamily) (x : List Bool) : ℤ :=
  (thsPosPathCount V x : ℤ) - (thsNegPathCount V x : ℤ)

theorem sum_phaseCodeSign_thsPathCode (V : UniformTHSVerifierFamily) (x : List Bool) :
    ∑ p : Fin (thsPathBits V x.length) → Bool, phaseCodeSign (thsPathCode V x (List.ofFn p)) =
      thsPathTraceGap V x := by
  have hpart (p : Fin (thsPathBits V x.length) → Bool) :
      phaseCodeSign (thsPathCode V x (List.ofFn p)) =
        (if thsPathCode V x (List.ofFn p) = 1 then (1 : ℤ) else 0) -
        (if thsPathCode V x (List.ofFn p) = 3 then (1 : ℤ) else 0) := by
    unfold phaseCodeSign
    split_ifs with h1 h3 <;> omega
  simp_rw [hpart, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rfl

private theorem list_take_drop_append_exact {α : Type*} (a b c d : List α)
    {la lb lc ld : ℕ} (ha : a.length = la) (hb : b.length = lb) (hc : c.length = lc)
    (hd : d.length = ld) :
    (a ++ b ++ c ++ d).take la = a ∧
    ((a ++ b ++ c ++ d).drop la).take lb = b ∧
    ((a ++ b ++ c ++ d).drop (la + lb)).take lc = c ∧
    ((a ++ b ++ c ++ d).drop (la + lb + lc)).take ld = d := by
  subst ha hb hc hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.take_left]
  · rw [List.append_assoc, List.append_assoc, List.drop_left, List.take_left]
  · rw [← List.length_append, List.append_assoc (a ++ b), List.drop_left, List.take_left]
  · rw [← List.length_append, ← List.length_append, List.drop_left, List.take_length]

/-- **Exact trace path-sum formula (`main.tex`, Eq. (367)–(378))**:
for any `{Toffoli, H, S}` verifier family `V` with `1 ≤ V.gateCount x.length`,
`Re(Tr[𝒱_x]) = (g(x) - f(x)) / 2^{h_r(|x|)}`. -/
theorem re_trace_ths_eq_pathGap_div (V : UniformTHSVerifierFamily) (x : List Bool)
    (hT : 1 ≤ V.gateCount x.length) :
    RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x)) =
      (thsPathTraceGap V x : ℝ) / (2 : ℝ) ^ (V.hadamardCount x.length) := by
  set n := x.length
  set m := V.width n
  set w := V.witnessLength n
  set gs := V.gates n
  set h := V.hadamardCount n
  have hm : 0 < m := V.width_pos n
  have hnw : n + w ≤ m := V.add_witnessLength_le n
  have hgs_pos : 0 < gs.length := hT
  have htr : RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x)) =
      ∑ u : Fin w → Bool, ∑ y ∈ accepting m,
        Complex.re (star ((Circuit.run (Circuit.ofPhaseCodes m gs)
            (inputState m (x ++ List.ofFn u))).ofLp y) *
          (Circuit.run (Circuit.ofPhaseCodes m gs)
            (inputState m (x ++ List.ofFn u))).ofLp y) := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin w → Bool) ℂ), map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hb : EuclideanSpace.basisFun (Fin w → Bool) ℂ u = ket u := by
      ext v; simp [ket]
    rw [hb, V.inner_ket_acceptOp_ket x u u, RCLike.re_to_complex, Complex.re_sum]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  rw [eq_div_iff h2pos.ne', htr, Finset.sum_mul]
  have hscale_sq : (((Real.sqrt 2 : ℝ) : ℂ) ^ h) * (((Real.sqrt 2 : ℝ) : ℂ) ^ h) =
      (((2 : ℝ) ^ h : ℝ) : ℂ) := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  have hscale_star : star (((Real.sqrt 2 : ℝ) : ℂ) ^ h) = ((Real.sqrt 2 : ℝ) : ℂ) ^ h := by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal]
  let yOfTail : (Fin (m - 1) → Bool) → Fin m → Bool := fun yt j =>
    if hj : j.1 = 0 then true else yt ⟨j.1 - 1, by omega⟩
  have hyOfTail_left (y : Fin m → Bool) (hy : y ∈ accepting m) :
      yOfTail (fun r : Fin (m - 1) => y ⟨r.1 + 1, by omega⟩) = y := by
    rw [mem_accepting hm] at hy
    funext j
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, hm⟩ := Fin.ext hj
      subst hj0; simp [yOfTail, hy]
    · simp only [yOfTail, hj, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  have hyOfTail_bij :
      ∀ F : (Fin m → Bool) → ℝ,
        ∑ y ∈ accepting m, F y = ∑ yt : Fin (m - 1) → Bool, F (yOfTail yt) := by
    intro F
    refine Finset.sum_nbij'
      (fun y => fun r : Fin (m - 1) => y ⟨r.1 + 1, by omega⟩)
      yOfTail
      (fun _ _ => Finset.mem_univ _)
      (fun yt _ => by
        rw [mem_accepting hm]
        simp [yOfTail])
      (fun y hy => hyOfTail_left y hy)
      (fun yt _ => by
        funext r; simp [yOfTail])
      (fun y hy => congrArg F (hyOfTail_left y hy).symm)
  have hterm_u (u : Fin w → Bool) :
      (∑ y ∈ accepting m,
        Complex.re (star ((Circuit.run (Circuit.ofPhaseCodes m gs)
            (inputState m (x ++ List.ofFn u))).ofLp y) *
          (Circuit.run (Circuit.ofPhaseCodes m gs)
            (inputState m (x ++ List.ofFn u))).ofLp y)) * (2 : ℝ) ^ h =
      ∑ yt : Fin (m - 1) → Bool,
        ∑ zs_k : Fin (gs.length - 1) → (Fin m → Bool),
          ∑ zs_b : Fin (gs.length - 1) → (Fin m → Bool),
            (phaseCodeSign (mulPhaseCode
              (conjPhaseCode (ketChainFn gs (inputState m (x ++ List.ofFn u)) (yOfTail yt) zs_b))
              (ketChainFn gs (inputState m (x ++ List.ofFn u)) (yOfTail yt) zs_k)) : ℝ) := by
    rw [hyOfTail_bij, Finset.sum_mul]
    refine Finset.sum_congr rfl fun yt _ => ?_
    set a : ℂ := (Circuit.run (Circuit.ofPhaseCodes m gs)
      (inputState m (x ++ List.ofFn u))).ofLp (yOfTail yt)
    have hmul : (star a * a).re * (2 : ℝ) ^ h =
        (star (a * ((Real.sqrt 2 : ℝ) : ℂ) ^ h) * (a * ((Real.sqrt 2 : ℝ) : ℂ) ^ h)).re := by
      have hc : star (a * ((Real.sqrt 2 : ℝ) : ℂ) ^ h) * (a * ((Real.sqrt 2 : ℝ) : ℂ) ^ h) =
          (star a * a) * (((2 : ℝ) ^ h : ℝ) : ℂ) := by
        rw [star_mul, hscale_star]
        rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ h * star a * (a * ((Real.sqrt 2 : ℝ) : ℂ) ^ h) =
            (star a * a) * ((((Real.sqrt 2 : ℝ) : ℂ) ^ h) * (((Real.sqrt 2 : ℝ) : ℂ) ^ h)) by
              ring, hscale_sq]
      rw [hc]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hmul]
    have hamp : a * ((Real.sqrt 2 : ℝ) : ℂ) ^ h =
        ∑ zs : Fin (gs.length - 1) → (Fin m → Bool),
          phaseCodeToComplex (ketChainFn gs (inputState m (x ++ List.ofFn u)) (yOfTail yt) zs) := by
      exact circuit_run_phaseCodes_eq_sum_ketChainFn gs hgs_pos (V.wellFormed n) (V.isTHS n)
        (inputState m (x ++ List.ofFn u)) (yOfTail yt)
    rw [hamp, star_sum, Finset.sum_mul, Complex.re_sum]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zs_k _ => Finset.sum_congr rfl fun zs_b _ => ?_
    rw [← phaseCodeToComplex_conj (ketChainFn_le_four _ _ _ _),
      ← phaseCodeToComplex_mul (conjPhaseCode_le_four _) (ketChainFn_le_four _ _ _ _),
      re_phaseCodeToComplex (mulPhaseCode_le_four _ _)]
  simp_rw [hterm_u]
  let halfLen := (gs.length - 1) * m
  have hbits_eq : thsPathBits V n = w + (m - 1) + halfLen + halfLen := by
    unfold thsPathBits halfLen
    rw [V.gateCount_eq_length n]
    dsimp only [m, w, gs]
    ring
  let pack : ((Fin w → Bool) × (Fin (m - 1) → Bool) ×
      (Fin (gs.length - 1) → (Fin m → Bool)) × (Fin (gs.length - 1) → (Fin m → Bool))) →
      (Fin (thsPathBits V n) → Bool) := fun ⟨u, yt, zk, zb⟩ idx =>
    if h1 : idx.1 < w then u ⟨idx.1, h1⟩
    else if h2 : idx.1 < w + (m - 1) then yt ⟨idx.1 - w, by omega⟩
    else if h3 : idx.1 < w + (m - 1) + halfLen then
      let off := idx.1 - (w + (m - 1))
      zk ⟨off / m, Nat.div_lt_of_lt_mul (by
          have : off < (gs.length - 1) * m := by omega
          rw [mul_comm]; exact this)⟩
        ⟨off % m, Nat.mod_lt _ hm⟩
    else
      let off := idx.1 - (w + (m - 1) + halfLen)
      zb ⟨off / m, Nat.div_lt_of_lt_mul (by
          have : off < (gs.length - 1) * m := by omega
          rw [mul_comm]; exact this)⟩
        ⟨off % m, Nat.mod_lt _ hm⟩
  let unpack : (Fin (thsPathBits V n) → Bool) →
      ((Fin w → Bool) × (Fin (m - 1) → Bool) ×
        (Fin (gs.length - 1) → (Fin m → Bool)) × (Fin (gs.length - 1) → (Fin m → Bool))) :=
    fun p =>
      (fun j => p ⟨j.1, by omega⟩,
       fun j => p ⟨w + j.1, by omega⟩,
       fun t j => p ⟨w + (m - 1) + t.1 * m + j.1, by
         have : (t.1 + 1) * m ≤ halfLen := Nat.mul_le_mul_right m (Nat.succ_le_of_lt t.2)
         nlinarith [j.2]⟩,
       fun t j => p ⟨w + (m - 1) + halfLen + t.1 * m + j.1, by
         have : (t.1 + 1) * m ≤ halfLen := Nat.mul_le_mul_right m (Nat.succ_le_of_lt t.2)
         nlinarith [j.2]⟩)
  have hpack_left : Function.LeftInverse unpack pack := by
    rintro ⟨u, yt, zk, zb⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_)
      (Prod.ext (funext fun t => funext fun j => ?_) (funext fun t => funext fun j => ?_)))
    · simp [unpack, pack, j.2]
    · simp only [unpack, pack, show ¬ (w + j.1 < w) by omega, ↓reduceDIte,
        show w + j.1 < w + (m - 1) by omega, Nat.add_sub_cancel_left]
    · have hlt : t.1 * m + j.1 < halfLen := by
        have : (t.1 + 1) * m ≤ halfLen := Nat.mul_le_mul_right m (Nat.succ_le_of_lt t.2)
        nlinarith [j.2]
      have hdiv : (t.1 * m + j.1) / m = t.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (t.1 * m + j.1) % m = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      simp only [unpack, pack, show ¬ (w + (m - 1) + t.1 * m + j.1 < w) by omega, ↓reduceDIte,
        show ¬ (w + (m - 1) + t.1 * m + j.1 < w + (m - 1)) by omega,
        show w + (m - 1) + t.1 * m + j.1 < w + (m - 1) + halfLen by omega,
        show w + (m - 1) + t.1 * m + j.1 - (w + (m - 1)) = t.1 * m + j.1 by omega]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
    · have hlt : t.1 * m + j.1 < halfLen := by
        have : (t.1 + 1) * m ≤ halfLen := Nat.mul_le_mul_right m (Nat.succ_le_of_lt t.2)
        nlinarith [j.2]
      have hdiv : (t.1 * m + j.1) / m = t.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (t.1 * m + j.1) % m = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      simp only [unpack, pack, show ¬ (w + (m - 1) + halfLen + t.1 * m + j.1 < w) by omega,
        ↓reduceDIte, show ¬ (w + (m - 1) + halfLen + t.1 * m + j.1 < w + (m - 1)) by omega,
        show ¬ (w + (m - 1) + halfLen + t.1 * m + j.1 < w + (m - 1) + halfLen) by omega,
        show w + (m - 1) + halfLen + t.1 * m + j.1 - (w + (m - 1) + halfLen) =
          t.1 * m + j.1 by omega]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
  have hpack_right : Function.RightInverse unpack pack := by
    intro p
    funext idx
    dsimp only [pack, unpack]
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
    · congr 1; apply Fin.ext; dsimp only
      have := Nat.div_add_mod (idx.1 - (w + (m - 1))) m
      rw [mul_comm] at this; omega
    · congr 1; apply Fin.ext; dsimp only
      have := Nat.div_add_mod (idx.1 - (w + (m - 1) + halfLen)) m
      rw [mul_comm] at this; omega
  let ePack : ((Fin w → Bool) × (Fin (m - 1) → Bool) ×
      (Fin (gs.length - 1) → (Fin m → Bool)) × (Fin (gs.length - 1) → (Fin m → Bool))) ≃
      (Fin (thsPathBits V n) → Bool) := ⟨pack, unpack, hpack_left, hpack_right⟩
  have hpack_list (u : Fin w → Bool) (yt : Fin (m - 1) → Bool)
      (zk zb : Fin (gs.length - 1) → (Fin m → Bool)) :
      List.ofFn (ePack (u, yt, zk, zb)) =
        List.ofFn u ++ List.ofFn yt ++
          (List.ofFn fun idx : Fin halfLen =>
            zk ⟨idx.1 / m, Nat.div_lt_of_lt_mul (mul_comm (gs.length - 1) m ▸ idx.2)⟩
              ⟨idx.1 % m, Nat.mod_lt _ hm⟩) ++
          (List.ofFn fun idx : Fin halfLen =>
            zb ⟨idx.1 / m, Nat.div_lt_of_lt_mul (mul_comm (gs.length - 1) m ▸ idx.2)⟩
              ⟨idx.1 % m, Nat.mod_lt _ hm⟩) := by
    refine List.ext_getElem (by simp [hbits_eq]; omega) fun r hr1 hr2 => ?_
    simp only [List.getElem_ofFn, ePack, Equiv.coe_fn_mk, pack, List.getElem_append,
      List.length_append, List.length_ofFn]
    by_cases h1 : r < w
    · have h1a : r < w + (m - 1) + halfLen := by omega
      have h1b : r < w + (m - 1) := by omega
      simp [h1, h1a, h1b]
    · by_cases h2 : r < w + (m - 1)
      · have h2a : r < w + (m - 1) + halfLen := by omega
        simp [h1, h2, h2a]
      · by_cases h3 : r < w + (m - 1) + halfLen
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  have hpack_code (u : Fin w → Bool) (yt : Fin (m - 1) → Bool)
      (zk zb : Fin (gs.length - 1) → (Fin m → Bool)) :
      thsPathCode V x (List.ofFn (ePack (u, yt, zk, zb))) =
        mulPhaseCode
          (conjPhaseCode (ketChainFn gs (inputState m (x ++ List.ofFn u)) (yOfTail yt) zb))
          (ketChainFn gs (inputState m (x ++ List.ofFn u)) (yOfTail yt) zk) := by
    unfold thsPathCode
    dsimp only
    rw [hpack_list]
    have hsplit := list_take_drop_append_exact
      (List.ofFn u) (List.ofFn yt)
      (List.ofFn fun idx : Fin halfLen =>
        zk ⟨idx.1 / m, Nat.div_lt_of_lt_mul (mul_comm (gs.length - 1) m ▸ idx.2)⟩
          ⟨idx.1 % m, Nat.mod_lt _ hm⟩)
      (List.ofFn fun idx : Fin halfLen =>
        zb ⟨idx.1 / m, Nat.div_lt_of_lt_mul (mul_comm (gs.length - 1) m ▸ idx.2)⟩
          ⟨idx.1 % m, Nat.mod_lt _ hm⟩)
      (List.length_ofFn) (List.length_ofFn) (List.length_ofFn) (List.length_ofFn)
    change mulPhaseCode
      (conjPhaseCode (ketChainCode m gs
        ((x ++ (List.ofFn u ++ List.ofFn yt ++ _ ++ _).take w ++
          List.replicate (m - (n + w)) false).take m)
        (true :: ((List.ofFn u ++ List.ofFn yt ++ _ ++ _).drop w).take (m - 1))
        (((List.ofFn u ++ List.ofFn yt ++ _ ++ _).drop (w + (m - 1) + halfLen)).take halfLen)))
      (ketChainCode m gs
        ((x ++ (List.ofFn u ++ List.ofFn yt ++ _ ++ _).take w ++
          List.replicate (m - (n + w)) false).take m)
        (true :: ((List.ofFn u ++ List.ofFn yt ++ _ ++ _).drop w).take (m - 1))
        (((List.ofFn u ++ List.ofFn yt ++ _ ++ _).drop (w + (m - 1))).take halfLen)) = _
    rw [hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2]
    have hinit_eq : (x ++ List.ofFn u ++ List.replicate (m - (n + w)) false).take m =
        List.ofFn (inputState m (x ++ List.ofFn u)) := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
      have hrm : r < m := by simpa using hr2
      simp only [List.getElem_take, List.getElem_ofFn, inputState, List.getD_eq_getElem?_getD]
      by_cases hrnw : r < n + w
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)]
        rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
          List.getElem?_eq_none (by simp; omega)]
        rfl
    have hy_eq : true :: List.ofFn yt = List.ofFn (yOfTail yt) := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
      cases r with
      | zero => simp [yOfTail]
      | succ r => simp [yOfTail]
    rw [hinit_eq, hy_eq, ketChainCode_eq_ketChainFn hm gs hgs_pos,
      ketChainCode_eq_ketChainFn hm gs hgs_pos]
  rw [← sum_phaseCodeSign_thsPathCode V x, Int.cast_sum]
  rw [← Fintype.sum_equiv ePack
    (fun p => (phaseCodeSign (mulPhaseCode
      (conjPhaseCode (ketChainFn gs (inputState m (x ++ List.ofFn p.1)) (yOfTail p.2.1) p.2.2.2))
      (ketChainFn gs (inputState m (x ++ List.ofFn p.1)) (yOfTail p.2.1) p.2.2.1)) : ℝ))
    (fun p => (phaseCodeSign (thsPathCode V x (List.ofFn p)) : ℝ))
    (fun ⟨u, yt, zk, zb⟩ => by rw [hpack_code])]
  simp_rw [Fintype.sum_prod_type]

end THSPathSum

end Papers.arxiv_2411_02602
