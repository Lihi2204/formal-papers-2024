module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeToFOTape

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dlogtime-Uniformity Implies `FO(≤, +, ×, BIT)`-Uniformity (Barrington–Immerman–Straubing, →)

Arithmetizes `O(binLen n + 1)`-time deterministic random-access Turing machine verification of
direct connection languages (`dclVerifierFormula`) using the bounded `binLen` and `bcount`
formulas from `DlogtimeToFOBcount`, proving:
- `isFOUniform_of_isDlogtimeUniform` (`F.IsDlogtimeUniform → F.IsFOUniform`),
- `inFOUniformFAC0_of_inFAC0` (`InFAC0 f → InFOUniformFAC0 f`), and
- `inFOUniformFTC0_of_inFTC0` (`InFTC0 f → InFOUniformFTC0 f`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Helper Lemmas for Finite-Environment Evaluation -/

private theorem fin_cons_comp_succ {α : Type*} {m : ℕ} (x : α) (f : Fin m → α) :
    Fin.cons x f ∘ Fin.succ = f := by
  funext i; rfl

private theorem fin_ofNat_eq_succ {m k : ℕ} (hk : k + 1 < m + 2) :
    (OfNat.ofNat (k + 1) : Fin (m + 2)) = Fin.succ (OfNat.ofNat k) := by
  apply Fin.ext
  change (k + 1) % (m + 2) = (k % (m + 1)) + 1
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]

private theorem fin_cons_1 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 1) → α) :
    Fin.cons (α := fun _ ↦ α) v f 1 = f 0 := by
  rw [fin_ofNat_eq_succ (k := 0) (by omega), Fin.cons_succ]

private theorem fin_cons_2 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 2) → α) :
    Fin.cons (α := fun _ ↦ α) v f 2 = f 1 := by
  rw [fin_ofNat_eq_succ (k := 1) (by omega), Fin.cons_succ]

private theorem fin_cons_3 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 3) → α) :
    Fin.cons (α := fun _ ↦ α) v f 3 = f 2 := by
  rw [fin_ofNat_eq_succ (k := 2) (by omega), Fin.cons_succ]

private theorem fin_cons_4 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 4) → α) :
    Fin.cons (α := fun _ ↦ α) v f 4 = f 3 := by
  rw [fin_ofNat_eq_succ (k := 3) (by omega), Fin.cons_succ]

private theorem fin_cons_5 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 5) → α) :
    Fin.cons (α := fun _ ↦ α) v f 5 = f 4 := by
  rw [fin_ofNat_eq_succ (k := 4) (by omega), Fin.cons_succ]

private theorem fin_cons_6 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 6) → α) :
    Fin.cons (α := fun _ ↦ α) v f 6 = f 5 := by
  rw [fin_ofNat_eq_succ (k := 5) (by omega), Fin.cons_succ]

private theorem fin_cons_7 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 7) → α) :
    Fin.cons (α := fun _ ↦ α) v f 7 = f 6 := by
  rw [fin_ofNat_eq_succ (k := 6) (by omega), Fin.cons_succ]

private theorem fin_cons_8 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 8) → α) :
    Fin.cons (α := fun _ ↦ α) v f 8 = f 7 := by
  rw [fin_ofNat_eq_succ (k := 7) (by omega), Fin.cons_succ]

private theorem fin_cons_9 {m : ℕ} {α : Type*} (v : α) (f : Fin (m + 9) → α) :
    Fin.cons (α := fun _ ↦ α) v f 9 = f 8 := by
  rw [fin_ofNat_eq_succ (k := 8) (by omega), Fin.cons_succ]

private theorem fin_cons_comp_succ4 {α : Type*} {a : ℕ} (v0 v1 v2 v3 : α) (env : Fin a → α) :
    Fin.cons v0 (Fin.cons v1 (Fin.cons v2 (Fin.cons v3 env))) ∘
      (fun i : Fin a ↦ (((i.succ).succ).succ).succ) = env := by
  funext i; rfl

private theorem fin_cons_comp_succ9 {α : Type*} {a : ℕ}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 : α) (env : Fin a → α) :
    Fin.cons v0 (Fin.cons v1 (Fin.cons v2 (Fin.cons v3 (Fin.cons v4
      (Fin.cons v5 (Fin.cons v6 (Fin.cons v7 (Fin.cons v8 env)))))))) ∘
      (fun i : Fin a ↦ ((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ) =
    env := by
  funext i; rfl

private theorem testBit_eq_false_of_lt {x b : ℕ} (h : x < 2 ^ b) : x.testBit b = false := by
  simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]


/-! ### Compiled Uniformity Verifier Formula (`dclVerifierFormula`) -/

/-- Arithmetic formula checking that step `t` on tape `idx` performs head movement `mv`. -/
@[expose] def moveOkFormula {a : ℕ} (R L T : ArithTerm a) (idx : ℕ) (t : ArithTerm a)
    (mv : TapeMove) : ArithFormula a :=
  let pos := .add (.mul (.const idx) T) t
  match mv with
  | .right => .and (.bit R pos) (.not (.bit L pos))
  | .left => .and (.not (.bit R pos)) (.bit L pos)
  | .stay => .and (.not (.bit R pos)) (.not (.bit L pos))

private theorem eval_moveOkFormula {a : ℕ} (n : ℕ) (env : Fin a → ℕ)
    (R L T : ArithTerm a) (idx : ℕ) (t : ArithTerm a) (mv : TapeMove) :
    (moveOkFormula R L T idx t mv).eval n env = true ↔
      ((R.eval n env).testBit (idx * T.eval n env + t.eval n env) = decide (mv = .right) ∧
       (L.eval n env).testBit (idx * T.eval n env + t.eval n env) = decide (mv = .left)) := by
  cases mv <;> simp [moveOkFormula, ArithFormula.eval, ArithTerm.eval]

private theorem eval_ex_iff {a : ℕ} (n : ℕ) (env : Fin a → ℕ) (bound : ArithTerm a)
    (φ : ArithFormula (a + 1)) :
    (ArithFormula.ex bound φ).eval n env = true ↔
      ∃ x < bound.eval n env, φ.eval n (Fin.cons x env) = true := by
  simp [ArithFormula.eval]

/-- Step body formula for one step of `M` inside `dclVerifierFormula`. -/
@[expose] def dclStepBody {arity k p : ℕ} (F : LayeredCircuitFam p) (M : RandomAccessTM k)
    (c : ℕ) (tag : DCLTag) (e : ℕ) (aTerm bTerm : ArithTerm arity) :
    ArithFormula (arity + 9) :=
  let sBits := binLen M.numStates + 1
  let stride := sBits + 2 * (k + 1)
  let E := max (10 * c + 1000) (max (c * stride) ((k + 1) * c)) + 1
  let K := 3 * E
  let f9 : Fin arity → Fin (arity + 9) := fun i ↦
    ((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ
  let l9 := ArithTerm.var (8 : Fin (arity + 9))
  let W9 := ArithTerm.var (6 : Fin (arity + 9))
  let R9 := ArithTerm.var (5 : Fin (arity + 9))
  let L9 := ArithTerm.var (4 : Fin (arity + 9))
  let t9 := ArithTerm.var (3 : Fin (arity + 9))
  let idxPos9 := ArithTerm.var (2 : Fin (arity + 9))
  let len9 := ArithTerm.var (1 : Fin (arity + 9))
  let addr9 := ArithTerm.var (0 : Fin (arity + 9))
  let T9 : ArithTerm (arity + 9) := .mul (.const c) (.add l9 (.const 1))
  let B9 : ArithTerm (arity + 9) := dlogPowAdd2Term K
  let a9 := aTerm.relabel f9
  let b9 := bTerm.relabel f9
  .and (headPosFormula B9 T9 R9 L9 k t9 idxPos9)
  (.and (idxLenEqFormula B9 T9 W9 R9 L9 stride sBits k t9 len9)
  (.and (readIdxEqFormula B9 T9 W9 R9 L9 stride sBits k t9 len9 addr9)
  (disjList
    ((List.finRange M.numStates).flatMap fun s ↦
      allRATMSyms.flatMap fun inpSym ↦
        (allWorkSyms k).flatMap fun ws ↦
          allRATMSyms.map fun ix ↦
            let res := M.delta s inpSym ws ix
            let s' := res.1
            let wa := res.2.1
            let ia := res.2.2
            .and (eqConstBitsFormula W9 (.mul t9 (.const stride)) sBits s.1)
            (.and (dclInputSymFormula F tag e a9 b9 addr9 l9 inpSym)
            (.and
              (conjList ((List.finRange k).map fun i ↦
                .ex (.add (.mul (.const 2) T9) (.const 1))
                  (.and
                    (headPosFormula (B9.relabel Fin.succ) (T9.relabel Fin.succ)
                      (R9.relabel Fin.succ) (L9.relabel Fin.succ) i.1
                      (t9.relabel Fin.succ) (.var 0))
                    (symAtFormula (B9.relabel Fin.succ) (T9.relabel Fin.succ)
                      (W9.relabel Fin.succ) (R9.relabel Fin.succ)
                      (L9.relabel Fin.succ) stride sBits i.1
                      (t9.relabel Fin.succ) (.var 0) (ws i)))))
            (.and (symAtFormula B9 T9 W9 R9 L9 stride sBits k t9 idxPos9 ix)
            (.and
              (conjList ((List.finRange k).map fun i ↦
                .and
                  (eqConstBitsFormula W9
                    (.add (.mul t9 (.const stride)) (.const (sBits + 2 * i.1)))
                    2 (symCode (wa i).1))
                  (moveOkFormula R9 L9 T9 i.1 t9 (wa i).2)))
            (.and
              (eqConstBitsFormula W9
                (.add (.mul t9 (.const stride)) (.const (sBits + 2 * k)))
                2 (symCode ia.1))
            (.and (moveOkFormula R9 L9 T9 k t9 ia.2)
              (.or
                (.and (.lt (.add t9 (.const 1)) T9)
                  (eqConstBitsFormula W9
                    (.mul (.add t9 (.const 1)) (.const stride)) sBits s'.1))
                (.and (.eq (.add t9 (.const 1)) T9)
                  (if s'.1 = 1 then .verum else .falsum)))))))))))))

/-- Per-step witness quantification formula inside `dclVerifierFormula`. -/
@[expose] def dclStepCheck {arity k p : ℕ} (F : LayeredCircuitFam p) (M : RandomAccessTM k)
    (c : ℕ) (tag : DCLTag) (e : ℕ) (aTerm bTerm : ArithTerm arity) :
    ArithFormula (arity + 6) :=
  let T6 : ArithTerm (arity + 6) := .mul (.const c) (.add (.var (5 : Fin (arity + 6))) (.const 1))
  let powT8 : ArithTerm (arity + 8) := .var (6 : Fin (arity + 8))
  .ex (.add (.mul (.const 2) T6) (.const 1))
    (.ex (.add (.var 1) (.const 2))
      (.ex powT8 (dclStepBody F M c tag e aTerm bTerm)))

/-- Compiled `ArithFormula` deciding
`(M.run (F.dclInput n tag e a b) (c * (binLen n + 1))).state = 1`. -/
@[expose] def dclVerifierFormula {arity k p : ℕ} (F : LayeredCircuitFam p) (M : RandomAccessTM k)
    (c : ℕ) (tag : DCLTag) (e : ℕ) (aTerm bTerm : ArithTerm arity) : ArithFormula arity :=
  if c = 0 then .falsum else
  let sBits := binLen M.numStates + 1
  let stride := sBits + 2 * (k + 1)
  let E := max (10 * c + 1000) (max (c * stride) ((k + 1) * c)) + 1
  let K := 3 * E
  let BTerm : ArithTerm (arity + 1) := dlogPowAdd2Term K
  .ex (.add .nParam (.const 1))
    (.and (binLenFormula .nParam (.var 0))
      (.ex BTerm (.ex (BTerm.relabel Fin.succ)
        (.ex (BTerm.relabel (Fin.succ ∘ Fin.succ))
          (.ex (BTerm.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ))
            (let l5 := ArithTerm.var (4 : Fin (arity + 5))
             let powT5 := ArithTerm.var (3 : Fin (arity + 5))
             let W5 := ArithTerm.var (2 : Fin (arity + 5))
             let T5 : ArithTerm (arity + 5) := .mul (.const c) (.add l5 (.const 1))
             .and (isPow2EqFormula powT5 T5)
             (.and (eqConstBitsFormula W5 (.const 0) sBits 0)
               (.all T5 (dclStepCheck F M c tag e aTerm bTerm)))))))))

theorem eval_dclVerifierFormula {arity k p : ℕ} (F : LayeredCircuitFam p) (M : RandomAccessTM k)
    (c tag_idx : ℕ) (tag : DCLTag) (n : ℕ) (env : Fin arity → ℕ)
    (aTerm bTerm : ArithTerm arity) :
    (dclVerifierFormula F M c tag tag_idx aTerm bTerm).eval n env =
      decide ((M.run (F.dclInput n tag tag_idx (aTerm.eval n env) (bTerm.eval n env))
        (c * (binLen n + 1))).state.1 = 1) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [dclVerifierFormula, ArithFormula.eval, RandomAccessTM.run, RandomAccessTM.runFrom,
      RandomAccessTM.initCfg]
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
  set inp := F.dclInput n tag tag_idx (aTerm.eval n env) (bTerm.eval n env)
  set sBits := binLen M.numStates + 1
  set stride := sBits + 2 * (k + 1)
  set E := max (10 * c + 1000) (max (c * stride) ((k + 1) * c)) + 1
  set K := 3 * E
  set T := c * (binLen n + 1)
  have hT1 : 1 ≤ T := Nat.mul_pos hc1 (Nat.succ_pos _)
  have hsBits_lt : M.numStates < 2 ^ sBits := by
    have h1 := lt_two_pow_binLen M.numStates
    have h2 : 2 ^ binLen M.numStates ≤ 2 ^ sBits := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hB_pow : 2 ^ (E * (binLen n + 1)) ≤ (n + 2) ^ K := by
    dsimp only [K]
    rw [mul_comm E (binLen n + 1), pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_binLen_add_one_le n) E
  have hB_dom10 : 2 ^ (10 * T + 1000) < (n + 2) ^ K := by
    have hexp : 10 * T + 1000 < E * (binLen n + 1) := by
      have h1 : 10 * T = (10 * c) * (binLen n + 1) := by dsimp [T]; ring
      have h2 : 1000 ≤ 1000 * (binLen n + 1) := Nat.le_mul_of_pos_right 1000 (Nat.succ_pos _)
      have h3 : (10 * c + 1000) * (binLen n + 1) < E * (binLen n + 1) :=
        Nat.mul_lt_mul_of_pos_right (by dsimp [E]; omega) (Nat.succ_pos _)
      rw [add_mul] at h3
      linarith
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hexp) hB_pow
  have hB_powT : 2 ^ T < (n + 2) ^ K := by
    have hlt1 : T < E * (binLen n + 1) := by
      have : c * 1 ≤ c * stride := Nat.mul_le_mul_left c (by dsimp [stride, sBits]; omega)
      have : c < E := by dsimp [E]; omega
      exact Nat.mul_lt_mul_of_pos_right this (Nat.succ_pos _)
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hlt1) hB_pow
  have hB_W : 2 ^ (T * stride) < (n + 2) ^ K := by
    have hlt1 : T * stride < E * (binLen n + 1) := by
      have h1 : T * stride = (c * stride) * (binLen n + 1) := by dsimp [T]; ring
      have h2 : c * stride < E := by dsimp [E]; omega
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_right h2 (Nat.succ_pos _)
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hlt1) hB_pow
  have hB_RL : 2 ^ ((k + 1) * T) < (n + 2) ^ K := by
    have hlt1 : (k + 1) * T < E * (binLen n + 1) := by
      have h1 : (k + 1) * T = ((k + 1) * c) * (binLen n + 1) := by dsimp [T]; ring
      have h2 : (k + 1) * c < E := by dsimp [E]; omega
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_right h2 (Nat.succ_pos _)
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hlt1) hB_pow
  rw [Bool.eq_iff_iff]
  simp only [dclVerifierFormula, hc0, ↓reduceIte, eval_ex_iff,
    ArithFormula.eval_and, eval_binLenFormula, ArithTerm.eval, ArithTerm.eval_relabel,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, _, hl_eq, powT, _, W, _, R, _, L, _, hrest⟩
    simp only [Fin.cons_zero, decide_eq_true_eq] at hl_eq
    subst hl_eq
    simp only [eval_isPow2EqFormula, ArithFormula.eval_all,
      eval_eqConstBitsFormula, ArithTerm.eval,
      Fin.cons_zero, fin_cons_1, fin_cons_2,
      fin_cons_3, fin_cons_4, decide_eq_true_eq] at hrest
    rcases hrest with ⟨hpowT, hW0, hsteps⟩
    have hT_ev : c * (binLen n + 1) = T := rfl
    have hB_val : (dlogPowAdd2Term K : ArithTerm (arity + 9)).eval n
        (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons L (Fin.cons R (Fin.cons W
          (Fin.cons powT (Fin.cons (binLen n) env))))))))) = (n + 2) ^ K :=
      eval_dlogPowAdd2Term n _ K
    let inv (m : ℕ) : Prop :=
      (∀ u < m, u < T →
        (∀ j < sBits, W.testBit (u * stride + j) = (M.run inp u).state.1.testBit j) ∧
        (∀ idx ≤ k, ∀ j < 2,
          W.testBit (u * stride + sBits + 2 * idx + j) =
            (symCode (tmWriteSym M inp u idx)).testBit j) ∧
        (∀ idx ≤ k,
          R.testBit (idx * T + u) = decide (tmMove M inp u idx = .right) ∧
          L.testBit (idx * T + u) = decide (tmMove M inp u idx = .left))) ∧
      (m < T → ∀ j < sBits, W.testBit (m * stride + j) = (M.run inp m).state.1.testBit j) ∧
      (m = T → (M.run inp T).state.1 = 1)
    have hinv : ∀ m ≤ T, inv m := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun u hu _ ↦ absurd hu (Nat.not_lt_zero _), ?_, fun h0 ↦ absurd h0 (by omega)⟩
        intro _ j hj
        simpa [RandomAccessTM.run, RandomAccessTM.runFrom, RandomAccessTM.initCfg] using hW0 j hj
      | succ t ih =>
        intro ht_le
        have ht : t < T := Nat.lt_of_succ_le ht_le
        obtain ⟨hpref, hst_t, _⟩ := ih (le_of_lt ht)
        have hstep_t := hsteps t ht
        dsimp only [dclStepCheck] at hstep_t
        rw [eval_ex_iff] at hstep_t
        rcases hstep_t with ⟨idxPos, _, hstep_t⟩
        rw [eval_ex_iff] at hstep_t
        rcases hstep_t with ⟨len, hlen_lt, hstep_t⟩
        rw [eval_ex_iff] at hstep_t
        rcases hstep_t with ⟨addr, haddr_lt, hbody⟩
        dsimp only [dclStepBody] at hbody
        rw [ArithFormula.eval_and, ArithFormula.eval_and, ArithFormula.eval_and,
          Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hbody
        rcases hbody with ⟨hidxPos, hlenF, haddrF, hdisj⟩
        let env9 : Fin (arity + 9) → ℕ :=
          Fin.cons addr (Fin.cons len (Fin.cons idxPos (Fin.cons t
            (Fin.cons L (Fin.cons R (Fin.cons W (Fin.cons powT (Fin.cons (binLen n) env))))))))
        have he0 : env9 0 = addr := rfl
        have he1 : env9 1 = len := by simp only [env9, fin_cons_1, Fin.cons_zero]
        have he2 : env9 2 = idxPos := by simp only [env9, fin_cons_2, fin_cons_1, Fin.cons_zero]
        have he3 : env9 3 = t := by
          simp only [env9, fin_cons_3, fin_cons_2, fin_cons_1, Fin.cons_zero]
        have he4 : env9 4 = L := by
          simp only [env9, fin_cons_4, fin_cons_3, fin_cons_2, fin_cons_1, Fin.cons_zero]
        have he5 : env9 5 = R := by
          simp only [env9, fin_cons_5, fin_cons_4, fin_cons_3, fin_cons_2, fin_cons_1,
            Fin.cons_zero]
        have he6 : env9 6 = W := by
          simp only [env9, fin_cons_6, fin_cons_5, fin_cons_4, fin_cons_3, fin_cons_2,
            fin_cons_1, Fin.cons_zero]
        have he8 : env9 8 = binLen n := by
          simp only [env9, fin_cons_8, fin_cons_7, fin_cons_6, fin_cons_5, fin_cons_4,
            fin_cons_3, fin_cons_2, fin_cons_1, Fin.cons_zero]
        have hlen_le : len ≤ t + 1 := by
          simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1] using Nat.lt_succ_iff.mp hlen_lt
        have haddr_lt_pow : addr < 2 ^ T := by
          rw [← hpowT]
          simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
            fin_cons_5, fin_cons_6] using haddr_lt
        have hB9 : ((dlogPowAdd2Term K : ArithTerm (arity + 9)).eval n env9) = (n + 2) ^ K :=
          eval_dlogPowAdd2Term n env9 K
        have hT9 : ((.mul (.const c) (.add (.var (8 : Fin (arity + 9))) (.const 1)) :
            ArithTerm (arity + 9)).eval n env9) = T := by
          simp only [ArithTerm.eval, he8, T]
        have hR_t : ∀ idx ≤ k, ∀ u < t,
            R.testBit (idx * T + u) = decide (tmMove M inp u idx = .right) := fun idx hi u hut ↦
          ((hpref u hut (lt_trans hut ht)).2.2 idx hi).1
        have hL_t : ∀ idx ≤ k, ∀ u < t,
            L.testBit (idx * T + u) = decide (tmMove M inp u idx = .left) := fun idx hi u hut ↦
          ((hpref u hut (lt_trans hut ht)).2.2 idx hi).2
        have hW_t : ∀ idx ≤ k, ∀ u < t, ∀ sym : RATMSym,
            (∀ j < 2, W.testBit (u * stride + (sBits + 2 * idx) + j) = (symCode sym).testBit j) ↔
            tmWriteSym M inp u idx = sym := by
          intro idx hidx u hut sym
          have hW0 := (hpref u hut (lt_trans hut ht)).2.1 idx hidx
          constructor
          · intro hbits
            symm; apply symCode_inj; apply Nat.eq_of_testBit_eq; intro j
            by_cases hj : j < 2
            · rw [← hbits j hj, ← add_assoc, hW0 j hj]
            · have hge : 2 ≤ j := Nat.le_of_not_lt hj
              have hl1 := symCode_lt (tmWriteSym M inp u idx)
              have hl2 := symCode_lt sym
              rw [testBit_eq_false_of_lt (lt_of_lt_of_le (by omega)
                  (Nat.pow_le_pow_right (by omega) hge)),
                testBit_eq_false_of_lt (lt_of_lt_of_le (by omega)
                  (Nat.pow_le_pow_right (by omega) hge))]
          · rintro rfl j hj
            rw [show u * stride + (sBits + 2 * idx) + j = u * stride + sBits + 2 * idx + j by ring]
            exact hW0 j hj
        have hidxPos_eq : (idxPos : ℤ) = (T : ℤ) + tmHeadPos M inp t k := by
          change (headPosFormula _ _ _ _ k _ _).eval n env9 = true at hidxPos
          rw [eval_headPosFormula] at hidxPos
          · have hR' : (∑ u ∈ Finset.range t,
                if R.testBit (k * T + u) then (1 : ℤ) else 0) =
                ∑ u ∈ Finset.range t, if tmMove M inp u k = .right then (1 : ℤ) else 0 :=
              Finset.sum_congr rfl fun u hu ↦ by
                rw [Finset.mem_range] at hu; rw [hR_t k le_rfl u hu]; simp
            have hL' : (∑ u ∈ Finset.range t,
                if L.testBit (k * T + u) then (1 : ℤ) else 0) =
                ∑ u ∈ Finset.range t, if tmMove M inp u k = .left then (1 : ℤ) else 0 :=
              Finset.sum_congr rfl fun u hu ↦ by
                rw [Finset.mem_range] at hu; rw [hL_t k le_rfl u hu]; simp
            simp only [ArithTerm.eval, he2, he3, he4, he5, he8] at hidxPos
            rw [hR', hL'] at hidxPos
            rw [tmHeadPos_eq_sum]; omega
          · simpa [ArithTerm.eval, he8, T] using hT1
          · simp only [ArithTerm.eval, he3, he8]; exact le_of_lt ht
          · simpa [eval_dlogPowAdd2Term, ArithTerm.eval, he8, T] using hB_dom10
        have hlen_eq : len = idxLenAux (tmTapeFun M inp t k) (t + 1) 0 := by
          change (idxLenEqFormula _ _ _ _ _ stride sBits k _ _).eval n env9 = true at hlenF
          rw [eval_idxLenEqFormula M inp n env9 (dlogPowAdd2Term K)
            (.mul (.const c) (.add (.var 8) (.const 1))) (.var 6) (.var 5) (.var 4)
            stride sBits (.var 3) (.var 1)] at hlenF
          · simpa [ArithTerm.eval, he1, he3] using hlenF
          · simpa [hT9] using hT1
          · simp only [ArithTerm.eval, he3, he8]; exact le_of_lt ht
          · simpa [ArithTerm.eval, he1, he3] using hlen_le
          · simpa [hB9, hT9] using hB_dom10
          · intro u hu; simpa [ArithTerm.eval, he3, he5, he8, T] using
              hR_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu)
          · intro u hu; simpa [ArithTerm.eval, he3, he4, he8, T] using
              hL_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu)
          · intro u hu sym; simpa [ArithTerm.eval, he3, he6] using
              hW_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu) sym
        have haddr_eq : addr = readIdxAddr (t + 1) (tmTapeFun M inp t k) := by
          change (readIdxEqFormula _ _ _ _ _ stride sBits k _ _ _).eval n env9 = true at haddrF
          rw [eval_readIdxEqFormula M inp n env9 (dlogPowAdd2Term K)
            (.mul (.const c) (.add (.var 8) (.const 1))) (.var 6) (.var 5) (.var 4)
            stride sBits (.var 3) (.var 1) (.var 0)] at haddrF
          · simpa [ArithTerm.eval, he0, he3] using haddrF
          · simpa [hT9] using hT1
          · simp only [ArithTerm.eval, he3, he8]; exact ht
          · simpa [ArithTerm.eval, he0, he8, T] using haddr_lt_pow
          · simpa [ArithTerm.eval, he1, he3] using hlen_eq
          · simpa [hB9, hT9] using hB_dom10
          · intro u hu; simpa [ArithTerm.eval, he3, he5, he8, T] using
              hR_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu)
          · intro u hu; simpa [ArithTerm.eval, he3, he4, he8, T] using
              hL_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu)
          · intro u hu sym; simpa [ArithTerm.eval, he3, he6] using
              hW_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu) sym
        change (disjList _).eval n env9 = true at hdisj
        rw [eval_disjList] at hdisj
        rcases hdisj with ⟨φ, hφ_mem, hφ_ev⟩
        simp only [List.mem_flatMap, List.mem_map] at hφ_mem
        rcases hφ_mem with ⟨s, _, inpSym, _, ws, _, ix, _, rfl⟩
        simp only [ArithFormula.eval_and, Bool.and_eq_true] at hφ_ev
        rcases hφ_ev with ⟨hs_bits, hinp_f, hws_f, hix_f, hwMoves_f, hiWrite_f, hiMove_f, hnext_f⟩
        have hs_eq : s = (M.run inp t).state := by
          rw [eval_eqConstBitsFormula] at hs_bits
          apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
          by_cases hj : j < sBits
          · have h1 := hs_bits j hj
            have h2 := hst_t ht j hj
            simp only [ArithTerm.eval, he3, he6] at h1
            rw [← h1, h2]
          · have hge : sBits ≤ j := Nat.le_of_not_lt hj
            rw [testBit_eq_false_of_lt (lt_of_lt_of_le (lt_trans s.2 hsBits_lt)
                (Nat.pow_le_pow_right (by omega) hge)),
              testBit_eq_false_of_lt (lt_of_lt_of_le
                (lt_trans (M.run inp t).state.2 hsBits_lt)
                (Nat.pow_le_pow_right (by omega) hge))]
        have hinp_eq : inpSym = inp addr := by
          have ha9 : (aTerm.relabel (fun i : Fin arity ↦
              ((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ)).eval n env9 =
              aTerm.eval n env := by
            rw [ArithTerm.eval_relabel, fin_cons_comp_succ9]
          have hb9 : (bTerm.relabel (fun i : Fin arity ↦
              ((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ)).eval n env9 =
              bTerm.eval n env := by
            rw [ArithTerm.eval_relabel, fin_cons_comp_succ9]
          rw [eval_dclInputSymFormula F tag tag_idx n env9 _ _ _ _
            (by simp [ArithTerm.eval, he8]) inpSym] at hinp_f
          simp only [ArithTerm.eval, he0, ha9, hb9, decide_eq_true_eq] at hinp_f
          exact hinp_f.symm
        have hws_eq :
            ws = fun i ↦ (M.run inp t).tapes.workTapes i ((M.run inp t).tapes.workHeads i) := by
          funext i
          rw [eval_conjList] at hws_f
          have hi_ev := hws_f _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
          rw [eval_ex_iff] at hi_ev
          rcases hi_ev with ⟨p, _, hp_and⟩
          rw [ArithFormula.eval_and, Bool.and_eq_true] at hp_and
          rcases hp_and with ⟨hp_pos, hp_sym⟩
          have hp_eq : (p : ℤ) = (T : ℤ) + tmHeadPos M inp t i.1 := by
            rw [eval_headPosFormula] at hp_pos
            · have hR' : (∑ u ∈ Finset.range t,
                  if R.testBit (i.1 * T + u) then (1 : ℤ) else 0) =
                  ∑ u ∈ Finset.range t, if tmMove M inp u i.1 = .right then (1 : ℤ) else 0 :=
                Finset.sum_congr rfl fun u hu ↦ by
                  rw [Finset.mem_range] at hu; rw [hR_t i.1 i.2.le u hu]; simp
              have hL' : (∑ u ∈ Finset.range t,
                  if L.testBit (i.1 * T + u) then (1 : ℤ) else 0) =
                  ∑ u ∈ Finset.range t, if tmMove M inp u i.1 = .left then (1 : ℤ) else 0 :=
                Finset.sum_congr rfl fun u hu ↦ by
                  rw [Finset.mem_range] at hu; rw [hL_t i.1 i.2.le u hu]; simp
              simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                Fin.cons_zero, he3, he4, he5, he8] at hp_pos
              rw [hR', hL'] at hp_pos
              rw [tmHeadPos_eq_sum]; omega
            · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                he8, T] using hT1
            · simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                he3, he8]; exact le_of_lt ht
            · simpa [ArithTerm.eval_relabel, fin_cons_comp_succ, eval_dlogPowAdd2Term, hT9]
                using hB_dom10
          rw [eval_symAtFormula M inp n (Fin.cons p env9) _ _ _ _ _ stride sBits i.1 _ _ (ws i)]
            at hp_sym
          · simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
              Fin.cons_zero, he3, he8] at hp_sym
            rw [show (p : ℤ) - (T : ℤ) = tmHeadPos M inp t i.1 by omega] at hp_sym
            have : tmTapeFun M inp t i.1 (tmHeadPos M inp t i.1) =
                (M.run inp t).tapes.workTapes i ((M.run inp t).tapes.workHeads i) := by
              simp [tmTapeFun, tmHeadPos, i.2]
            rw [this] at hp_sym; exact hp_sym.symm
          · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
              he8, T] using hT1
          · simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
              he3, he8]; exact le_of_lt ht
          · simpa [ArithTerm.eval_relabel, fin_cons_comp_succ, eval_dlogPowAdd2Term, hT9]
              using hB_dom10
          · intro u hu; simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
              he3, he5, he8, T] using hR_t i.1 i.2.le u (by simpa [ArithTerm.eval,
                ArithTerm.eval_relabel, fin_cons_comp_succ, he3] using hu)
          · intro u hu; simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
              he3, he4, he8, T] using hL_t i.1 i.2.le u (by simpa [ArithTerm.eval,
                ArithTerm.eval_relabel, fin_cons_comp_succ, he3] using hu)
          · intro u hu sym; simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
              he3, he6] using hW_t i.1 i.2.le u (by simpa [ArithTerm.eval,
                ArithTerm.eval_relabel, fin_cons_comp_succ, he3] using hu) sym
        have hix_eq : ix = (M.run inp t).tapes.idxTape (M.run inp t).tapes.idxHead := by
          rw [eval_symAtFormula M inp n env9 _ _ _ _ _ stride sBits k _ _ ix] at hix_f
          · simp only [ArithTerm.eval, he2, he3, he8] at hix_f
            rw [show (idxPos : ℤ) - (T : ℤ) = tmHeadPos M inp t k by omega] at hix_f
            have : tmTapeFun M inp t k (tmHeadPos M inp t k) =
                (M.run inp t).tapes.idxTape (M.run inp t).tapes.idxHead := by
              simp [tmTapeFun, tmHeadPos]
            rw [this] at hix_f; exact hix_f.symm
          · simpa [hT9] using hT1
          · simp only [ArithTerm.eval, he3, he8]; exact le_of_lt ht
          · simpa [eval_dlogPowAdd2Term, ArithTerm.eval, he8, T] using hB_dom10
          · intro u hu; simpa [ArithTerm.eval, he3, he5, he8, T] using
              hR_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu)
          · intro u hu; simpa [ArithTerm.eval, he3, he4, he8, T] using
              hL_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu)
          · intro u hu sym; simpa [ArithTerm.eval, he3, he6] using
              hW_t k le_rfl u (by simpa [ArithTerm.eval, he3] using hu) sym
        have hres_eq : M.delta s inpSym ws ix = tmStepRes M inp t := by
          dsimp only [tmStepRes]
          have hkt : tmTapeFun M inp t k = (M.run inp t).tapes.idxTape := by
            simp [tmTapeFun]
          rw [hs_eq, hinp_eq, haddr_eq, hkt, hws_eq, hix_eq]
        have ht_wr : ∀ idx ≤ k, ∀ j < 2,
            W.testBit (t * stride + sBits + 2 * idx + j) =
              (symCode (tmWriteSym M inp t idx)).testBit j := by
          intro idx hidx j hj
          rcases Nat.lt_or_eq_of_le hidx with hi_lt | h_eq
          · rw [eval_conjList] at hwMoves_f
            have hw_i := hwMoves_f _ (List.mem_map.mpr
              ⟨⟨idx, hi_lt⟩, List.mem_finRange ⟨idx, hi_lt⟩, rfl⟩)
            rw [ArithFormula.eval_and, Bool.and_eq_true, eval_eqConstBitsFormula] at hw_i
            have hbit := hw_i.1 j hj
            simp only [ArithTerm.eval, he3, he6] at hbit
            have hsym_eq : ((M.delta s inpSym ws ix).2.1 ⟨idx, hi_lt⟩).1 =
                tmWriteSym M inp t idx := by
              rw [hres_eq]; simp [tmWriteSym, hi_lt]
            rw [← hsym_eq]
            simpa [show t * stride + sBits + 2 * idx + j =
              t * stride + (sBits + 2 * idx) + j by ring] using hbit
          · subst h_eq
            rw [eval_eqConstBitsFormula] at hiWrite_f
            have hbit := hiWrite_f j hj
            simp only [ArithTerm.eval, he3, he6] at hbit
            have hsym_eq : (M.delta s inpSym ws ix).2.2.1 = tmWriteSym M inp t idx := by
              rw [hres_eq]; simp [tmWriteSym]
            rw [← hsym_eq]
            simpa [show t * stride + sBits + 2 * idx + j =
              t * stride + (sBits + 2 * idx) + j by ring] using hbit
        have ht_mv : ∀ idx ≤ k,
            R.testBit (idx * T + t) = decide (tmMove M inp t idx = .right) ∧
            L.testBit (idx * T + t) = decide (tmMove M inp t idx = .left) := by
          intro idx hidx
          rcases Nat.lt_or_eq_of_le hidx with hi_lt | h_eq
          · rw [eval_conjList] at hwMoves_f
            have hw_i := hwMoves_f _ (List.mem_map.mpr
              ⟨⟨idx, hi_lt⟩, List.mem_finRange ⟨idx, hi_lt⟩, rfl⟩)
            rw [ArithFormula.eval_and, Bool.and_eq_true, eval_moveOkFormula] at hw_i
            have hmv_eq : ((M.delta s inpSym ws ix).2.1 ⟨idx, hi_lt⟩).2 =
                tmMove M inp t idx := by
              rw [hres_eq]; simp [tmMove, hi_lt]
            rw [← hmv_eq]
            simpa [ArithTerm.eval, he3, he4, he5, he8, T] using hw_i.2
          · subst h_eq
            rw [eval_moveOkFormula] at hiMove_f
            have hmv_eq : (M.delta s inpSym ws ix).2.2.2 = tmMove M inp t idx := by
              rw [hres_eq]; simp [tmMove]
            rw [← hmv_eq]
            simpa [ArithTerm.eval, he3, he4, he5, he8, T] using hiMove_f
        have hst_next_eq : (M.run inp (t + 1)).state = (M.delta s inpSym ws ix).1 := by
          rw [hres_eq, run_succ]; rfl
        refine ⟨fun u hu huT ↦ ?_, ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hut | rfl
          · exact hpref u hut (lt_trans hut ht)
          · exact ⟨hst_t ht, ht_wr, ht_mv⟩
        · intro ht1 j hj
          simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
            Bool.or_eq_true, Bool.and_eq_true, eval_eqConstBitsFormula, ArithTerm.eval,
            he3, he6, he8, decide_eq_true_eq] at hnext_f
          rcases hnext_f with ⟨_, hW_next⟩ | ⟨heqT, _⟩
          · rw [hst_next_eq]; exact hW_next j hj
          · omega
        · intro heqT
          simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
            Bool.or_eq_true, Bool.and_eq_true, ArithTerm.eval, he3, he8,
            decide_eq_true_eq] at hnext_f
          rcases hnext_f with ⟨hltT, _⟩ | ⟨_, hacc⟩
          · omega
          · rw [← heqT, hst_next_eq]
            split_ifs at hacc with hs1
            · exact hs1
            · simp [ArithFormula.eval] at hacc
    exact (hinv T le_rfl).2.2 rfl
  · intro hacc
    let wBit (q : ℕ) : ℕ :=
      let u := q / stride
      let r := q % stride
      if r < sBits then if (M.run inp u).state.1.testBit r then 1 else 0
      else
        let rem := r - sBits
        let idx := rem / 2
        let j := rem % 2
        if (symCode (tmWriteSym M inp u idx)).testBit j then 1 else 0
    let W₀ : ℕ := ∑ q ∈ Finset.range (T * stride), wBit q * 2 ^ q
    let R₀ : ℕ := ∑ q ∈ Finset.range ((k + 1) * T),
      (if tmMove M inp (q % T) (q / T) = .right then 1 else 0) * 2 ^ q
    let L₀ : ℕ := ∑ q ∈ Finset.range ((k + 1) * T),
      (if tmMove M inp (q % T) (q / T) = .left then 1 else 0) * 2 ^ q
    have hW₀_lt_pow : W₀ < 2 ^ (T * stride) := by
      simpa using pow_sum_mul_two_pow_lt (N := T * stride) (W := 1) wBit
        (fun _ _ ↦ by dsimp [wBit]; split_ifs <;> omega)
    have hR₀_lt_pow : R₀ < 2 ^ ((k + 1) * T) := by
      simpa [R₀, ite_mul, one_mul, zero_mul] using
        pow_sum_mul_two_pow_lt (N := (k + 1) * T) (W := 1)
          (fun q ↦ if tmMove M inp (q % T) (q / T) = .right then 1 else 0)
          (fun _ _ ↦ by split_ifs <;> omega)
    have hL₀_lt_pow : L₀ < 2 ^ ((k + 1) * T) := by
      simpa [L₀, ite_mul, one_mul, zero_mul] using
        pow_sum_mul_two_pow_lt (N := (k + 1) * T) (W := 1)
          (fun q ↦ if tmMove M inp (q % T) (q / T) = .left then 1 else 0)
          (fun _ _ ↦ by split_ifs <;> omega)
    have hW₀_bit : ∀ q < T * stride, W₀.testBit q = decide (wBit q = 1) := fun q hq ↦ by
      have hbo := LayeredCircuit.bitOf_sum_mul_two_pow (T * stride) wBit
        (fun _ ↦ by dsimp [wBit]; split_ifs <;> omega) q
      change (if W₀.testBit q then 1 else 0) = if q < T * stride then wBit q else 0 at hbo
      simp only [hq, ↓reduceIte] at hbo
      cases htb : W₀.testBit q
      · rw [htb] at hbo; change 0 = wBit q at hbo; rw [← hbo]; decide
      · rw [htb] at hbo; change 1 = wBit q at hbo; rw [← hbo]; decide
    have hR₀_bit : ∀ idx ≤ k, ∀ u < T,
        R₀.testBit (idx * T + u) = decide (tmMove M inp u idx = .right) := fun idx hi u hu ↦ by
      have hq : idx * T + u < (k + 1) * T := by nlinarith
      have hbo := LayeredCircuit.bitOf_sum_mul_two_pow ((k + 1) * T)
        (fun q ↦ if tmMove M inp (q % T) (q / T) = .right then 1 else 0)
        (fun _ ↦ by split_ifs <;> omega) (idx * T + u)
      change (if R₀.testBit (idx * T + u) then 1 else 0) =
        if idx * T + u < (k + 1) * T then
          (if tmMove M inp ((idx * T + u) % T) ((idx * T + u) / T) = .right then 1 else 0)
        else 0 at hbo
      have hdiv : (idx * T + u) / T = idx := by
        rw [mul_comm, Nat.mul_add_div hT1, Nat.div_eq_of_lt hu, add_zero]
      have hmod : (idx * T + u) % T = u := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      simp only [hq, ↓reduceIte, hdiv, hmod] at hbo
      cases htb : R₀.testBit (idx * T + u) <;>
        cases hmv : tmMove M inp u idx <;> rw [htb, hmv] at hbo <;> simp at hbo ⊢
    have hL₀_bit : ∀ idx ≤ k, ∀ u < T,
        L₀.testBit (idx * T + u) = decide (tmMove M inp u idx = .left) := fun idx hi u hu ↦ by
      have hq : idx * T + u < (k + 1) * T := by nlinarith
      have hbo := LayeredCircuit.bitOf_sum_mul_two_pow ((k + 1) * T)
        (fun q ↦ if tmMove M inp (q % T) (q / T) = .left then 1 else 0)
        (fun _ ↦ by split_ifs <;> omega) (idx * T + u)
      change (if L₀.testBit (idx * T + u) then 1 else 0) =
        if idx * T + u < (k + 1) * T then
          (if tmMove M inp ((idx * T + u) % T) ((idx * T + u) / T) = .left then 1 else 0)
        else 0 at hbo
      have hdiv : (idx * T + u) / T = idx := by
        rw [mul_comm, Nat.mul_add_div hT1, Nat.div_eq_of_lt hu, add_zero]
      have hmod : (idx * T + u) % T = u := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      simp only [hq, ↓reduceIte, hdiv, hmod] at hbo
      cases htb : L₀.testBit (idx * T + u) <;>
        cases hmv : tmMove M inp u idx <;> rw [htb, hmv] at hbo <;> simp at hbo ⊢
    have hW₀_st : ∀ u < T, ∀ j < sBits,
        W₀.testBit (u * stride + j) = (M.run inp u).state.1.testBit j := by
      intro u hu j hj
      have hst : 0 < stride := by dsimp [stride, sBits]; omega
      have hj_lt : j < stride := lt_of_lt_of_le hj (by dsimp [stride]; omega)
      have hlt : u * stride + j < T * stride := by nlinarith
      rw [hW₀_bit _ hlt]
      have hdiv : (u * stride + j) / stride = u := by
        rw [mul_comm, Nat.mul_add_div hst, Nat.div_eq_of_lt hj_lt, add_zero]
      have hmod : (u * stride + j) % stride = j := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
      dsimp [wBit]; simp [hdiv, hmod, hj]
    have hW₀_wr : ∀ u < T, ∀ idx ≤ k, ∀ j < 2,
        W₀.testBit (u * stride + (sBits + 2 * idx) + j) =
          (symCode (tmWriteSym M inp u idx)).testBit j := by
      intro u hu idx hidx j hj
      have hst : 0 < stride := by dsimp [stride, sBits]; omega
      have hr : sBits + 2 * idx + j < stride := by dsimp [stride]; omega
      have hlt : u * stride + (sBits + 2 * idx) + j < T * stride := by nlinarith
      rw [hW₀_bit _ hlt, show u * stride + (sBits + 2 * idx) + j =
        u * stride + (sBits + 2 * idx + j) by ring]
      have hdiv : (u * stride + (sBits + 2 * idx + j)) / stride = u := by
        rw [mul_comm, Nat.mul_add_div hst, Nat.div_eq_of_lt hr, add_zero]
      have hmod : (u * stride + (sBits + 2 * idx + j)) % stride = sBits + 2 * idx + j := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      dsimp [wBit]
      have hns : ¬(sBits + 2 * idx + j < sBits) := by omega
      have hrem1 : (sBits + 2 * idx + j - sBits) / 2 = idx := by omega
      have hrem2 : (sBits + 2 * idx + j - sBits) % 2 = j := by omega
      simp [hdiv, hmod, hns, hrem1, hrem2]
    refine ⟨binLen n, Nat.lt_succ_of_le (binLen_le_iff.mpr Nat.lt_two_pow_self),
      decide_eq_true rfl, 2 ^ T, ?_, W₀, ?_, R₀, ?_, L₀, ?_, ?_⟩
    · simpa [ArithTerm.eval, eval_dlogPowAdd2Term] using hB_powT
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, eval_dlogPowAdd2Term] using
        lt_trans hW₀_lt_pow hB_W
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, eval_dlogPowAdd2Term] using
        lt_trans hR₀_lt_pow hB_RL
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, eval_dlogPowAdd2Term] using
        lt_trans hL₀_lt_pow hB_RL
    simp only [eval_isPow2EqFormula, ArithFormula.eval_all,
      eval_eqConstBitsFormula, ArithTerm.eval,
      Fin.cons_zero, fin_cons_1, fin_cons_2,
      fin_cons_3, fin_cons_4, decide_eq_true_eq]
    refine ⟨rfl, ?_, fun t ht ↦ ?_⟩
    · intro j hj
      simpa [RandomAccessTM.run, RandomAccessTM.runFrom, RandomAccessTM.initCfg] using
        hW₀_st 0 hT1 j hj
    · have hbd_idx := tmHeadPos_abs_le M inp t k
      let idxPos₀ : ℕ := Int.toNat ((T : ℤ) + tmHeadPos M inp t k)
      have hidxPos₀_eq : (idxPos₀ : ℤ) = (T : ℤ) + tmHeadPos M inp t k := by
        dsimp [idxPos₀]; omega
      have hidxPos₀_lt : idxPos₀ < 2 * T + 1 := by omega
      let len₀ : ℕ := idxLenAux (tmTapeFun M inp t k) (t + 1) 0
      have hlen₀_le : len₀ ≤ t + 1 := by
        have : ∀ b j, idxLenAux (tmTapeFun M inp t k) b j ≤ b := by
          intro b; induction b with
          | zero => intro j; simp [idxLenAux]
          | succ b ih =>
            intro j; dsimp only [idxLenAux]
            cases tmTapeFun M inp t k j <;> dsimp
            · exact Nat.zero_le _
            · have := ih (j + 1); omega
            · have := ih (j + 1); omega
            · exact Nat.zero_le _
        exact this (t + 1) 0
      let addr₀ : ℕ := readIdxAddr (t + 1) (tmTapeFun M inp t k)
      have haddr₀_lt_len : addr₀ < 2 ^ len₀ := by
        dsimp only [addr₀, readIdxAddr]
        have := pow_sum_mul_two_pow_lt (N := len₀) (W := 1)
          (fun j ↦ if tmTapeFun M inp t k j = .one then 1 else 0)
          (fun _ _ ↦ by split_ifs <;> omega)
        simpa using this
      have haddr₀_lt_pow : addr₀ < 2 ^ T :=
        lt_of_lt_of_le haddr₀_lt_len (Nat.pow_le_pow_right (by omega) (by omega))
      dsimp only [dclStepCheck]
      rw [eval_ex_iff]
      refine ⟨idxPos₀, ?_, ?_⟩
      · simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
          fin_cons_5, T] using hidxPos₀_lt
      rw [eval_ex_iff]
      refine ⟨len₀, ?_, ?_⟩
      · simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1] using (by omega : len₀ < t + 2)
      rw [eval_ex_iff]
      refine ⟨addr₀, ?_, ?_⟩
      · simpa [ArithTerm.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
          fin_cons_5, fin_cons_6] using haddr₀_lt_pow
      let env9 : Fin (arity + 9) → ℕ :=
        Fin.cons addr₀ (Fin.cons len₀ (Fin.cons idxPos₀ (Fin.cons t
          (Fin.cons L₀ (Fin.cons R₀ (Fin.cons W₀ (Fin.cons (2 ^ T) (Fin.cons (binLen n) env))))))))
      have he0 : env9 0 = addr₀ := rfl
      have he1 : env9 1 = len₀ := by simp only [env9, fin_cons_1, Fin.cons_zero]
      have he2 : env9 2 = idxPos₀ := by simp only [env9, fin_cons_2, fin_cons_1, Fin.cons_zero]
      have he3 : env9 3 = t := by
        simp only [env9, fin_cons_3, fin_cons_2, fin_cons_1, Fin.cons_zero]
      have he4 : env9 4 = L₀ := by
        simp only [env9, fin_cons_4, fin_cons_3, fin_cons_2, fin_cons_1, Fin.cons_zero]
      have he5 : env9 5 = R₀ := by
        simp only [env9, fin_cons_5, fin_cons_4, fin_cons_3, fin_cons_2, fin_cons_1,
          Fin.cons_zero]
      have he6 : env9 6 = W₀ := by
        simp only [env9, fin_cons_6, fin_cons_5, fin_cons_4, fin_cons_3, fin_cons_2,
          fin_cons_1, Fin.cons_zero]
      have he8 : env9 8 = binLen n := by
        simp only [env9, fin_cons_8, fin_cons_7, fin_cons_6, fin_cons_5, fin_cons_4,
          fin_cons_3, fin_cons_2, fin_cons_1, Fin.cons_zero]
      have hB9 : ((dlogPowAdd2Term K : ArithTerm (arity + 9)).eval n env9) = (n + 2) ^ K :=
        eval_dlogPowAdd2Term n env9 K
      have hT9 : ((.mul (.const c) (.add (.var (8 : Fin (arity + 9))) (.const 1)) :
          ArithTerm (arity + 9)).eval n env9) = T := by
        simp only [ArithTerm.eval, he8, T]
      have hW_match : ∀ idx ≤ k, ∀ u < t, ∀ sym : RATMSym,
          (∀ j < 2, W₀.testBit (u * stride + (sBits + 2 * idx) + j) = (symCode sym).testBit j) ↔
          tmWriteSym M inp u idx = sym := by
        intro idx hidx u hut sym
        have hW0 := hW₀_wr u (lt_trans hut ht) idx hidx
        constructor
        · intro hbits
          symm; apply symCode_inj; apply Nat.eq_of_testBit_eq; intro j
          by_cases hj : j < 2
          · rw [← hbits j hj, hW0 j hj]
          · have hge : 2 ≤ j := Nat.le_of_not_lt hj
            have hl1 := symCode_lt (tmWriteSym M inp u idx)
            have hl2 := symCode_lt sym
            rw [testBit_eq_false_of_lt (lt_of_lt_of_le (by omega)
                (Nat.pow_le_pow_right (by omega) hge)),
              testBit_eq_false_of_lt (lt_of_lt_of_le (by omega)
                (Nat.pow_le_pow_right (by omega) hge))]
        · rintro rfl j hj; exact hW0 j hj
      dsimp only [dclStepBody]
      rw [ArithFormula.eval_and, ArithFormula.eval_and, ArithFormula.eval_and,
        Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (headPosFormula _ _ _ _ k _ _).eval n env9 = true
        rw [eval_headPosFormula]
        · have hR' : (∑ u ∈ Finset.range t, if R₀.testBit (k * T + u) then (1 : ℤ) else 0) =
              ∑ u ∈ Finset.range t, if tmMove M inp u k = .right then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [Finset.mem_range] at hu; rw [hR₀_bit k le_rfl u (lt_trans hu ht)]; simp
          have hL' : (∑ u ∈ Finset.range t, if L₀.testBit (k * T + u) then (1 : ℤ) else 0) =
              ∑ u ∈ Finset.range t, if tmMove M inp u k = .left then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [Finset.mem_range] at hu; rw [hL₀_bit k le_rfl u (lt_trans hu ht)]; simp
          simp only [ArithTerm.eval, he2, he3, he4, he5, he8]
          rw [hR', hL']
          rw [tmHeadPos_eq_sum] at hidxPos₀_eq
          dsimp only [T] at hidxPos₀_eq
          omega
        · simpa [hT9] using hT1
        · simp only [ArithTerm.eval, he3, he8]; exact le_of_lt ht
        · simpa [eval_dlogPowAdd2Term, ArithTerm.eval, he8, T] using hB_dom10
      · change (idxLenEqFormula _ _ _ _ _ stride sBits k _ _).eval n env9 = true
        rw [eval_idxLenEqFormula M inp n env9]
        · simp [ArithTerm.eval, he1, he3, len₀]
        · simpa [hT9] using hT1
        · simp only [ArithTerm.eval, he3, he8]; exact le_of_lt ht
        · simpa [ArithTerm.eval, he1, he3] using hlen₀_le
        · simpa [eval_dlogPowAdd2Term, ArithTerm.eval, he8, T] using hB_dom10
        · intro u hu; simpa [ArithTerm.eval, he3, he5, he8, T] using
            hR₀_bit k le_rfl u (lt_trans (by simpa [ArithTerm.eval, he3] using hu) ht)
        · intro u hu; simpa [ArithTerm.eval, he3, he4, he8, T] using
            hL₀_bit k le_rfl u (lt_trans (by simpa [ArithTerm.eval, he3] using hu) ht)
        · intro u hu sym; simpa [ArithTerm.eval, he3, he6] using
            hW_match k le_rfl u (by simpa [ArithTerm.eval, he3] using hu) sym
      · change (readIdxEqFormula _ _ _ _ _ stride sBits k _ _ _).eval n env9 = true
        rw [eval_readIdxEqFormula M inp n env9]
        · simp [ArithTerm.eval, he0, he3, addr₀]
        · simpa [hT9] using hT1
        · simp only [ArithTerm.eval, he3, he8]; exact ht
        · simpa [ArithTerm.eval, he0, he8, T] using haddr₀_lt_pow
        · simp [ArithTerm.eval, he1, he3, len₀]
        · simpa [eval_dlogPowAdd2Term, ArithTerm.eval, he8, T] using hB_dom10
        · intro u hu; simpa [ArithTerm.eval, he3, he5, he8, T] using
            hR₀_bit k le_rfl u (lt_trans (by simpa [ArithTerm.eval, he3] using hu) ht)
        · intro u hu; simpa [ArithTerm.eval, he3, he4, he8, T] using
            hL₀_bit k le_rfl u (lt_trans (by simpa [ArithTerm.eval, he3] using hu) ht)
        · intro u hu sym; simpa [ArithTerm.eval, he3, he6] using
            hW_match k le_rfl u (by simpa [ArithTerm.eval, he3] using hu) sym
      · change (disjList _).eval n env9 = true
        rw [eval_disjList]
        let s := (M.run inp t).state
        let inpSym := inp addr₀
        let ws : Fin k → RATMSym := fun i ↦ (M.run inp t).tapes.workTapes i
          ((M.run inp t).tapes.workHeads i)
        let ix := (M.run inp t).tapes.idxTape (M.run inp t).tapes.idxHead
        refine ⟨_, List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
            List.mem_flatMap.mpr ⟨inpSym, mem_allRATMSyms _,
              List.mem_flatMap.mpr ⟨ws, mem_allWorkSyms _,
                List.mem_map.mpr ⟨ix, mem_allRATMSyms _, rfl⟩⟩⟩⟩, ?_⟩
        · have hres_eq : M.delta s inpSym ws ix = tmStepRes M inp t := by
            dsimp only [tmStepRes, s, inpSym, addr₀, ws, ix]
            simp [tmTapeFun]
          simp only [ArithFormula.eval_and, Bool.and_eq_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [eval_eqConstBitsFormula]
            simpa [ArithTerm.eval, he3, he6, sBits, stride, s, Nat.lt_succ_iff] using hW₀_st t ht
          · have ha9 : (aTerm.relabel (fun i : Fin arity ↦
                ((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ)).eval n env9 =
                aTerm.eval n env := by
              rw [ArithTerm.eval_relabel, fin_cons_comp_succ9]
            have hb9 : (bTerm.relabel (fun i : Fin arity ↦
                ((((((((i.succ).succ).succ).succ).succ).succ).succ).succ).succ)).eval n env9 =
                bTerm.eval n env := by
              rw [ArithTerm.eval_relabel, fin_cons_comp_succ9]
            rw [eval_dclInputSymFormula F tag tag_idx n env9 _ _ _ _
              (by simp [ArithTerm.eval, he8]) inpSym]
            simp [ArithTerm.eval, he0, ha9, hb9, inpSym, inp]
          · rw [eval_conjList]
            intro φ hφ
            rw [List.mem_map] at hφ
            rcases hφ with ⟨i, _, rfl⟩
            rw [eval_ex_iff]
            have hbd_i := tmHeadPos_abs_le M inp t i.1
            let pos_i : ℕ := Int.toNat ((T : ℤ) + tmHeadPos M inp t i.1)
            have hpos_i_eq : (pos_i : ℤ) = (T : ℤ) + tmHeadPos M inp t i.1 := by
              dsimp [pos_i]; omega
            refine ⟨pos_i, by simpa [ArithTerm.eval, he8, T] using (by omega :
                pos_i < 2 * T + 1), ?_⟩
            rw [ArithFormula.eval_and, Bool.and_eq_true]
            constructor
            · rw [eval_headPosFormula]
              · have hR' : (∑ u ∈ Finset.range t,
                    if R₀.testBit (i.1 * T + u) then (1 : ℤ) else 0) =
                    ∑ u ∈ Finset.range t, if tmMove M inp u i.1 = .right then (1 : ℤ) else 0 :=
                  Finset.sum_congr rfl fun u hu ↦ by
                    rw [Finset.mem_range] at hu
                    rw [hR₀_bit i.1 i.2.le u (lt_trans hu ht)]; simp
                have hL' : (∑ u ∈ Finset.range t,
                    if L₀.testBit (i.1 * T + u) then (1 : ℤ) else 0) =
                    ∑ u ∈ Finset.range t, if tmMove M inp u i.1 = .left then (1 : ℤ) else 0 :=
                  Finset.sum_congr rfl fun u hu ↦ by
                    rw [Finset.mem_range] at hu
                    rw [hL₀_bit i.1 i.2.le u (lt_trans hu ht)]; simp
                simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  Fin.cons_zero, he3, he4, he5, he8]
                rw [hR', hL']
                rw [tmHeadPos_eq_sum] at hpos_i_eq
                dsimp only [T] at hpos_i_eq
                omega
              · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  he8, T] using hT1
              · simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  he3, he8]; exact le_of_lt ht
              · simpa [ArithTerm.eval_relabel, fin_cons_comp_succ, eval_dlogPowAdd2Term, hT9]
                  using hB_dom10
            · rw [eval_symAtFormula M inp n (Fin.cons pos_i env9) _ _ _ _ _ stride sBits i.1 _ _
                (ws i)]
              · simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  Fin.cons_zero, he3, he8]
                rw [show (pos_i : ℤ) - (T : ℤ) = tmHeadPos M inp t i.1 by omega]
                simp [tmTapeFun, tmHeadPos, i.2, ws]
              · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  he8, T] using hT1
              · simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  he3, he8]; exact le_of_lt ht
              · simpa [ArithTerm.eval_relabel, fin_cons_comp_succ, eval_dlogPowAdd2Term, hT9]
                  using hB_dom10
              · intro u hu; simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  he3, he5, he8, T] using hR₀_bit i.1 i.2.le u
                    (lt_trans (by simpa [ArithTerm.eval, ArithTerm.eval_relabel,
                      fin_cons_comp_succ, he3] using hu) ht)
              · intro u hu; simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  he3, he4, he8, T] using hL₀_bit i.1 i.2.le u
                    (lt_trans (by simpa [ArithTerm.eval, ArithTerm.eval_relabel,
                      fin_cons_comp_succ, he3] using hu) ht)
              · intro u hu sym; simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                  he3, he6] using hW_match i.1 i.2.le u
                    (by simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ,
                      he3] using hu) sym
          · rw [eval_symAtFormula M inp n env9 _ _ _ _ _ stride sBits k _ _ ix]
            · simp only [ArithTerm.eval, he2, he3, he8]
              rw [show (idxPos₀ : ℤ) - (T : ℤ) = tmHeadPos M inp t k by omega]
              simp [tmTapeFun, tmHeadPos, ix]
            · simpa [hT9] using hT1
            · simp only [ArithTerm.eval, he3, he8]; exact le_of_lt ht
            · simpa [eval_dlogPowAdd2Term, ArithTerm.eval, he8, T] using hB_dom10
            · intro u hu; simpa [ArithTerm.eval, he3, he5, he8, T] using
                hR₀_bit k le_rfl u (lt_trans (by simpa [ArithTerm.eval, he3] using hu) ht)
            · intro u hu; simpa [ArithTerm.eval, he3, he4, he8, T] using
                hL₀_bit k le_rfl u (lt_trans (by simpa [ArithTerm.eval, he3] using hu) ht)
            · intro u hu sym; simpa [ArithTerm.eval, he3, he6] using
                hW_match k le_rfl u (by simpa [ArithTerm.eval, he3] using hu) sym
          · rw [eval_conjList]
            intro φ hφ
            rw [List.mem_map] at hφ
            rcases hφ with ⟨i, _, rfl⟩
            rw [ArithFormula.eval_and, Bool.and_eq_true, eval_eqConstBitsFormula,
              eval_moveOkFormula]
            have hwr_i : ((M.delta s inpSym ws ix).2.1 i).1 = tmWriteSym M inp t i.1 := by
              rw [hres_eq]; simp [tmWriteSym, i.2]
            have hmv_i : ((M.delta s inpSym ws ix).2.1 i).2 = tmMove M inp t i.1 := by
              rw [hres_eq]; simp [tmMove, i.2]
            refine ⟨?_, ?_⟩
            · rw [hwr_i]
              simpa [ArithTerm.eval, he3, he6] using
                hW₀_wr t ht i.1 i.2.le
            · rw [hmv_i]
              simpa [ArithTerm.eval, he3, he4, he5, he8, T]
                using ⟨hR₀_bit i.1 i.2.le t ht, hL₀_bit i.1 i.2.le t ht⟩
          · rw [eval_eqConstBitsFormula]
            have hwr_k : (M.delta s inpSym ws ix).2.2.1 = tmWriteSym M inp t k := by
              rw [hres_eq]; simp [tmWriteSym]
            rw [hwr_k]
            simpa [ArithTerm.eval, he3, he6] using hW₀_wr t ht k le_rfl
          · rw [eval_moveOkFormula]
            have hmv_k : (M.delta s inpSym ws ix).2.2.2 = tmMove M inp t k := by
              rw [hres_eq]; simp [tmMove]
            rw [hmv_k]
            simpa [ArithTerm.eval, he3, he4, he5, he8, T]
              using ⟨hR₀_bit k le_rfl t ht, hL₀_bit k le_rfl t ht⟩
          · have hst1_eq : (M.delta s inpSym ws ix).1 = (M.run inp (t + 1)).state := by
              rw [hres_eq, run_succ]; rfl
            rw [hst1_eq]
            simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
              Bool.or_eq_true, Bool.and_eq_true, eval_eqConstBitsFormula, ArithTerm.eval,
              he3, he6, he8, decide_eq_true_eq]
            rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht) with hlt1 | heq1
            · left; refine ⟨hlt1, ?_⟩
              exact hW₀_st (t + 1) hlt1
            · right; refine ⟨heq1, ?_⟩
              rw [show t + 1 = T from heq1, hacc]
              simp [ArithFormula.eval_verum]

/-- **Barrington–Immerman–Straubing (1990), forward direction**: every Dlogtime-uniform layered
circuit family is `FO(≤, +, ×, BIT)`-uniform. -/
theorem isFOUniform_of_isDlogtimeUniform {p : ℕ} {F : LayeredCircuitFam p}
    (h : F.IsDlogtimeUniform) : F.IsFOUniform := by
  rcases h with ⟨k, M, c, hdec⟩
  refine ⟨⟨dclVerifierFormula F M c .outLt 0 (.var 0) (.const 0), ?_⟩,
    ⟨dclVerifierFormula F M c .gate0In 0 (.var 0) (.var 1), ?_⟩,
    ⟨dclVerifierFormula F M c .gate0Not 0 (.var 0) (.var 1), ?_⟩,
    ⟨dclVerifierFormula F M c .gate0ConstTrue 0 (.var 0) (.const 0), ?_⟩,
    fun e ↦ ⟨dclVerifierFormula F M c .gateLayerAnd e.1 (.var 0) (.const 0), ?_⟩,
    fun e ↦ ⟨dclVerifierFormula F M c .gateLayerOr e.1 (.var 0) (.const 0), ?_⟩,
    fun e ↦ ⟨dclVerifierFormula F M c .edge e.1 (.var 0) (.var 1), ?_⟩⟩
  · intro n a
    rw [eval_dclVerifierFormula]
    have hd := hdec n .outLt 0 a.1 0 ⟨a.2, rfl⟩
    dsimp [RandomAccessTM.DecidesIn] at hd
    simp only [ArithTerm.eval]
    simp only [hd]
    dsimp [LayeredCircuitFam.dclPred]
    simp [a.2]
  · intro n a pos
    rw [eval_dclVerifierFormula]
    have hd := hdec n .gate0In 0 a.1 pos.1 ⟨a.2, pos.2⟩
    dsimp [RandomAccessTM.DecidesIn] at hd
    simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [hd]
    dsimp [LayeredCircuitFam.dclPred]
    simp [a.2, pos.2]
  · intro n a pos
    rw [eval_dclVerifierFormula]
    have hd := hdec n .gate0Not 0 a.1 pos.1 ⟨a.2, pos.2⟩
    dsimp [RandomAccessTM.DecidesIn] at hd
    simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [hd]
    dsimp [LayeredCircuitFam.dclPred]
    simp [a.2, pos.2]
  · intro n a
    rw [eval_dclVerifierFormula]
    have hd := hdec n .gate0ConstTrue 0 a.1 0 ⟨a.2, rfl⟩
    dsimp [RandomAccessTM.DecidesIn] at hd
    simp only [ArithTerm.eval]
    simp only [hd]
    dsimp [LayeredCircuitFam.dclPred]
    simp [a.2]
  · intro n a
    rw [eval_dclVerifierFormula]
    have hd := hdec n .gateLayerAnd e.1 a.1 0 ⟨e.2, a.2, rfl⟩
    dsimp [RandomAccessTM.DecidesIn] at hd
    simp only [ArithTerm.eval]
    simp only [hd]
    dsimp [LayeredCircuitFam.dclPred]
    simp [e.2, a.2]
  · intro n a
    rw [eval_dclVerifierFormula]
    have hd := hdec n .gateLayerOr e.1 a.1 0 ⟨e.2, a.2, rfl⟩
    dsimp [RandomAccessTM.DecidesIn] at hd
    simp only [ArithTerm.eval]
    simp only [hd]
    dsimp [LayeredCircuitFam.dclPred]
    simp [e.2, a.2]
  · intro n a b
    rw [eval_dclVerifierFormula]
    have hd := hdec n .edge e.1 a.1 b.1 ⟨e.2, a.2, b.2⟩
    dsimp [RandomAccessTM.DecidesIn] at hd
    simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [hd]
    dsimp [LayeredCircuitFam.dclPred]
    simp [e.2, a.2, b.2]

theorem inFOUniformFAC0_of_inFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0 f) :
    InFOUniformFAC0 f :=
  let ⟨F, hAC, hU, hC⟩ := hf
  ⟨F, hAC, isFOUniform_of_isDlogtimeUniform hU, hC⟩

theorem inFOUniformFTC0_of_inFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFTC0 f) :
    InFOUniformFTC0 f :=
  let ⟨F, hU, hC⟩ := hf
  ⟨F, isFOUniform_of_isDlogtimeUniform hU, hC⟩

end Papers.lipics_mfcs_2024_10
