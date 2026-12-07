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

public import «Papers».lipics_mfcs_2024_10.DlogtimeToFOBcount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TM Tape and Input-Access Arithmetization for Dlogtime Verifiers

Arithmetizes `dclInput`, shifted head positions (`headPosFormula`), tape cell symbols
(`symAtFormula`), and index-tape address decoding (`idxLenEqFormula`, `readIdxEqFormula`) in
`FO(≤, +, ×, BIT)` for `DlogtimeToFO`.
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

/-! ### Finite-Domain Combinators and Alphabet Encodings -/

/-- Exhaustive list of the `4` tape symbols in `RATMSym`. -/
@[expose] def allRATMSyms : List RATMSym := [.blank, .zero, .one, .sep]

theorem mem_allRATMSyms (s : RATMSym) : s ∈ allRATMSyms := by
  cases s <;> simp [allRATMSyms]

/-- Exhaustive list of all `k`-tuples of `RATMSym` tape symbols. -/
@[expose] def allWorkSyms : ∀ k : ℕ, List (Fin k → RATMSym)
  | 0 => [finZeroElim]
  | k + 1 => allRATMSyms.flatMap fun s ↦ (allWorkSyms k).map fun f ↦ Fin.cons s f

theorem mem_allWorkSyms : ∀ {k : ℕ} (f : Fin k → RATMSym), f ∈ allWorkSyms k
  | 0, f => by simp [allWorkSyms, Subsingleton.elim f finZeroElim]
  | k + 1, f => by
    simp only [allWorkSyms, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, mem_allRATMSyms _, Fin.tail f, mem_allWorkSyms _, ?_⟩
    funext i; induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- Encode a `RATMSym` symbol as a `2`-bit natural number in `{0, 1, 2, 3}`. -/
@[expose] def symCode : RATMSym → ℕ
  | .blank => 0
  | .zero => 1
  | .one => 2
  | .sep => 3

theorem symCode_lt (s : RATMSym) : symCode s < 4 := by
  cases s <;> decide

theorem symCode_inj {s₁ s₂ : RATMSym} (h : symCode s₁ = symCode s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [symCode]

/-- Disjunction of a finite list of `ArithFormula a` formulas. -/
@[expose] def disjList {a : ℕ} : List (ArithFormula a) → ArithFormula a
  | [] => .falsum
  | φ :: fs => .or φ (disjList fs)

theorem eval_disjList {a : ℕ} (n : ℕ) (env : Fin a → ℕ) (fs : List (ArithFormula a)) :
    (disjList fs).eval n env = true ↔ ∃ φ ∈ fs, φ.eval n env = true := by
  induction fs with
  | nil => simp [disjList, ArithFormula.eval]
  | cons φ fs ih =>
    simp only [disjList, ArithFormula.eval, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨ψ, hmem, hψ⟩)
      · exact ⟨φ, Or.inl rfl, h⟩
      · exact ⟨ψ, Or.inr hmem, hψ⟩
    · rintro ⟨ψ, rfl | hmem, hψ⟩
      · exact Or.inl hψ
      · exact Or.inr ⟨ψ, hmem, hψ⟩

/-- Conjunction of a finite list of `ArithFormula a` formulas. -/
@[expose] def conjList {a : ℕ} : List (ArithFormula a) → ArithFormula a
  | [] => .verum
  | φ :: fs => .and φ (conjList fs)

theorem eval_conjList {a : ℕ} (n : ℕ) (env : Fin a → ℕ) (fs : List (ArithFormula a)) :
    (conjList fs).eval n env = true ↔ ∀ φ ∈ fs, φ.eval n env = true := by
  induction fs with
  | nil => simp [conjList, ArithFormula.eval_verum]
  | cons φ fs ih =>
    simp only [conjList, ArithFormula.eval_and, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ ψ (rfl | hmem)
      · exact h1
      · exact h2 ψ hmem
    · intro h
      exact ⟨h φ (Or.inl rfl), fun ψ hmem ↦ h ψ (Or.inr hmem)⟩

/-- Arithmetic formula asserting that bits `off .. off + len - 1` of `w` match `val`. -/
@[expose] def eqConstBitsFormula {a : ℕ} (w off : ArithTerm a) (len val : ℕ) : ArithFormula a :=
  conjList ((List.range len).map fun j ↦
    if val.testBit j then .bit w (.add off (.const j))
    else .not (.bit w (.add off (.const j))))

theorem eval_eqConstBitsFormula {a : ℕ} (n : ℕ) (env : Fin a → ℕ)
    (w off : ArithTerm a) (len val : ℕ) :
    (eqConstBitsFormula w off len val).eval n env = true ↔
      ∀ j < len, (w.eval n env).testBit (off.eval n env + j) = val.testBit j := by
  simp only [eqConstBitsFormula, eval_conjList, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h j hj
    have h1 := h j hj
    cases htb : val.testBit j
    · simp only [htb, Bool.false_eq_true, ↓reduceIte, ArithFormula.eval, ArithTerm.eval,
        Bool.not_eq_true'] at h1
      exact h1
    · simp only [htb, ↓reduceIte, ArithFormula.eval, ArithTerm.eval] at h1
      exact h1
  · intro h j hj
    have h1 := h j hj
    cases htb : val.testBit j
    · simp only [Bool.false_eq_true, ↓reduceIte, ArithFormula.eval, ArithTerm.eval,
        Bool.not_eq_true']
      rw [h1, htb]
    · simp only [↓reduceIte, ArithFormula.eval, ArithTerm.eval]
      rw [h1, htb]

/-- Arithmetic term computing `(n + 2) ^ m`. -/
@[expose] def dlogPowAdd2Term {a : ℕ} : ℕ → ArithTerm a
  | 0 => .const 1
  | m + 1 => .mul (dlogPowAdd2Term m) (.add .nParam (.const 2))

theorem eval_dlogPowAdd2Term {a : ℕ} (n : ℕ) (env : Fin a → ℕ) (m : ℕ) :
    (dlogPowAdd2Term m).eval n env = (n + 2) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [dlogPowAdd2Term, ArithTerm.eval, ih, pow_succ]

/-! ### Arithmetizing `dclInput` -/

/-- Arithmetic formula deciding `F.dclInput tag e a b n l addr = sym`. -/
@[expose] def dclInputSymFormula {arity p : ℕ} (F : LayeredCircuitFam p) (tag : DCLTag)
    (e : ℕ) (aTerm bTerm addr lTerm : ArithTerm arity) (sym : RATMSym) :
    ArithFormula arity :=
  let wE := F.dclDepthWidth
  let wA := .add (.mul (.const (F.deg + 1)) (.add lTerm (.const 2))) (.const (binLen p + 2))
  let offE := .add .nParam (.const (1 + 3))
  let offA := .add .nParam (.const (1 + 3 + wE))
  let offB := .add (.add .nParam (.const (1 + 3 + wE))) wA
  let offEnd := .add (.add .nParam (.const (1 + 3 + wE))) (.mul (.const 2) wA)
  let inTag := .and (.le (.add .nParam (.const 1)) addr) (.lt addr offE)
  let inE := .and (.le offE addr) (.lt addr offA)
  let inA := .and (.le offA addr) (.lt addr offB)
  let inB := .and (.le offB addr) (.lt addr offEnd)
  match sym with
  | .sep => .eq addr .nParam
  | .blank => .le offEnd addr
  | .one =>
      .or (.lt addr .nParam)
      (.or (.and inTag (.ex offE (.and (.eq (.add (.add .nParam (.const 1)) (.var 0))
          (addr.relabel Fin.succ)) (.bit (.const tag.code) (.var 0)))))
      (.or (.and inE (.ex (.const wE) (.and (.eq (.add (offE.relabel Fin.succ) (.var 0))
          (addr.relabel Fin.succ)) (.bit (.const e) (.var 0)))))
      (.or (.and inA (.ex wA (.and (.eq (.add (offA.relabel Fin.succ) (.var 0))
          (addr.relabel Fin.succ)) (.bit (aTerm.relabel Fin.succ) (.var 0)))))
        (.and inB (.ex wA (.and (.eq (.add (offB.relabel Fin.succ) (.var 0))
          (addr.relabel Fin.succ)) (.bit (bTerm.relabel Fin.succ) (.var 0))))))))
  | .zero =>
      .or (.and inTag (.ex offE (.and (.eq (.add (.add .nParam (.const 1)) (.var 0))
          (addr.relabel Fin.succ)) (.not (.bit (.const tag.code) (.var 0))))))
      (.or (.and inE (.ex (.const wE) (.and (.eq (.add (offE.relabel Fin.succ) (.var 0))
          (addr.relabel Fin.succ)) (.not (.bit (.const e) (.var 0))))))
      (.or (.and inA (.ex wA (.and (.eq (.add (offA.relabel Fin.succ) (.var 0))
          (addr.relabel Fin.succ)) (.not (.bit (aTerm.relabel Fin.succ) (.var 0))))))
        (.and inB (.ex wA (.and (.eq (.add (offB.relabel Fin.succ) (.var 0))
          (addr.relabel Fin.succ)) (.not (.bit (bTerm.relabel Fin.succ) (.var 0))))))))

private theorem ite_bitOf_eq_zero_iff (x k : ℕ) :
    ((if bitOf x k = 1 then RATMSym.one else RATMSym.zero) = RATMSym.zero) ↔
      x.testBit k = false := by
  dsimp only [bitOf]; by_cases h : x.testBit k = true <;> simp [h]

private theorem ite_bitOf_eq_one_iff (x k : ℕ) :
    ((if bitOf x k = 1 then RATMSym.one else RATMSym.zero) = RATMSym.one) ↔
      x.testBit k = true := by
  dsimp only [bitOf]; by_cases h : x.testBit k = true <;> simp [h]

theorem eval_dclInputSymFormula {arity p : ℕ} (F : LayeredCircuitFam p)
    (tag : DCLTag) (e n : ℕ) (env : Fin arity → ℕ)
    (aTerm bTerm addr lTerm : ArithTerm arity) (hl : lTerm.eval n env = binLen n)
    (sym : RATMSym) :
    (dclInputSymFormula F tag e aTerm bTerm addr lTerm sym).eval n env =
      decide (F.dclInput n tag e (aTerm.eval n env) (bTerm.eval n env) (addr.eval n env) = sym) :=
  by
  set j := addr.eval n env
  set av := aTerm.eval n env
  set bv := bTerm.eval n env
  set wA := F.dclArgWidth n
  have hj_eq : addr.eval n env = j := rfl
  have hav_eq : aTerm.eval n env = av := rfl
  have hbv_eq : bTerm.eval n env = bv := rfl
  have hwA_eq : (F.deg + 1) * (binLen n + 2) + (binLen p + 2) = wA := by
    dsimp [wA, LayeredCircuitFam.dclArgWidth]; omega
  have hwA_eq' : (F.deg + 1) * (binLen n + 2) + binLen p + 2 = wA := by
    dsimp [wA, LayeredCircuitFam.dclArgWidth]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  cases sym <;>
    dsimp only [dclInputSymFormula, LayeredCircuitFam.dclInput, LayeredCircuitFam.dclArgWidth]
  · simp only [ArithFormula.eval, ArithTerm.eval, hj_eq, hl, hwA_eq, hwA_eq', decide_eq_true_eq]
    by_cases h1 : j < n
    · simp only [eq_true h1, ↓reduceIte, reduceCtorEq, iff_false]; omega
    · by_cases h2 : j = n
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, reduceCtorEq, iff_false]; omega
      · by_cases h3 : j - (n + 1) < 3
        · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte]
          constructor <;> intro hc
          · omega
          · exfalso; split_ifs at hc
        · by_cases h4 : j - (n + 1) < 3 + F.dclDepthWidth
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte]
            constructor <;> intro hc
            · omega
            · exfalso; split_ifs at hc
          · by_cases h5 : j - (n + 1) < 3 + F.dclDepthWidth + wA
            · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_true h5, ↓reduceIte]
              constructor <;> intro hc
              · omega
              · exfalso; split_ifs at hc
            · by_cases h6 : j - (n + 1) < 3 + F.dclDepthWidth + 2 * wA
              · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
                  eq_true h6, ↓reduceIte]
                constructor <;> intro hc
                · omega
                · exfalso; split_ifs at hc
              · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
                  eq_false h6, ↓reduceIte, eq_self, iff_true]; omega
  · simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval,
      ArithTerm.eval_relabel, fin_cons_comp_succ, Fin.cons_zero, hj_eq, hav_eq, hbv_eq, hl,
      hwA_eq, hwA_eq', Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    by_cases h1 : j < n
    · simp only [eq_true h1, ↓reduceIte, reduceCtorEq, iff_false]
      rintro (⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩) <;>
        exact absurd (lt_of_le_of_lt ha hb) (by omega)
    · by_cases h2 : j = n
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, reduceCtorEq, iff_false]
        rintro (⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩) <;>
          exact absurd (lt_of_le_of_lt ha hb) (by omega)
      · by_cases h3 : j - (n + 1) < 3
        · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte, ite_bitOf_eq_zero_iff]
          constructor
          · rintro (⟨_, ⟨k, _, hk, hbit⟩⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩)
            · have hkeq : k = j - (n + 1) := by omega
              subst hkeq; exact hbit
            all_goals omega
          · intro hc
            left; exact ⟨⟨by omega, by omega⟩, j - (n + 1), by omega, by omega, hc⟩
        · by_cases h4 : j - (n + 1) < 3 + F.dclDepthWidth
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte,
              ite_bitOf_eq_zero_iff]
            constructor
            · rintro (⟨⟨_, hb⟩, _⟩ | ⟨_, ⟨k, _, hk, hbit⟩⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩)
              · omega
              · have hkeq : k = j - (n + 1 + 3) := by omega
                subst hkeq
                rw [show j - (n + 1) - 3 = j - (n + 1 + 3) by omega]; exact hbit
              all_goals omega
            · intro hc
              right; left; refine ⟨⟨by omega, by omega⟩, j - (n + 1 + 3), by omega, by omega, ?_⟩
              rw [show j - (n + 1 + 3) = j - (n + 1) - 3 by omega]; exact hc
          · by_cases h5 : j - (n + 1) < 3 + F.dclDepthWidth + wA
            · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_true h5,
                ↓reduceIte, ite_bitOf_eq_zero_iff]
              constructor
              · rintro (⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩ | ⟨_, ⟨k, _, hk, hbit⟩⟩ | ⟨⟨ha, _⟩, _⟩)
                · omega
                · omega
                · have hkeq : k = j - (n + 1 + 3 + F.dclDepthWidth) := by omega
                  subst hkeq
                  rw [show j - (n + 1) - (3 + F.dclDepthWidth) =
                    j - (n + 1 + 3 + F.dclDepthWidth) by omega]; exact hbit
                · omega
              · intro hc
                right; right; left
                refine ⟨⟨by omega, by omega⟩, j - (n + 1 + 3 + F.dclDepthWidth), by omega,
                  by omega, ?_⟩
                rw [show j - (n + 1 + 3 + F.dclDepthWidth) =
                  j - (n + 1) - (3 + F.dclDepthWidth) by omega]; exact hc
            · by_cases h6 : j - (n + 1) < 3 + F.dclDepthWidth + 2 * wA
              · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
                  eq_true h6, ↓reduceIte, ite_bitOf_eq_zero_iff]
                constructor
                · rintro (⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩ | ⟨_, ⟨k, _, hk, hbit⟩⟩)
                  · omega
                  · omega
                  · omega
                  · have hkeq : k = j - (n + 1 + 3 + F.dclDepthWidth + wA) := by omega
                    subst hkeq
                    rw [show j - (n + 1) - (3 + F.dclDepthWidth + wA) =
                      j - (n + 1 + 3 + F.dclDepthWidth + wA) by omega]; exact hbit
                · intro hc
                  right; right; right
                  refine ⟨⟨by omega, by omega⟩, j - (n + 1 + 3 + F.dclDepthWidth + wA),
                    by omega, by omega, ?_⟩
                  rw [show j - (n + 1 + 3 + F.dclDepthWidth + wA) =
                    j - (n + 1) - (3 + F.dclDepthWidth + wA) by omega]; exact hc
              · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
                  eq_false h6, ↓reduceIte, reduceCtorEq, iff_false]
                rintro (⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩) <;>
                  exact absurd (lt_of_le_of_lt ha hb) (by omega)
  · simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval,
      ArithTerm.eval_relabel, fin_cons_comp_succ, Fin.cons_zero, hj_eq, hav_eq, hbv_eq, hl,
      hwA_eq, hwA_eq', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : j < n
    · simp only [eq_true h1, ↓reduceIte, eq_self, iff_true]; exact Or.inl trivial
    · by_cases h2 : j = n
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, reduceCtorEq, iff_false]
        rintro (h | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩)
        · exact False.elim h
        all_goals omega
      · by_cases h3 : j - (n + 1) < 3
        · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte, ite_bitOf_eq_one_iff]
          constructor
          · rintro (h | ⟨_, ⟨k, _, hk, hbit⟩⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩)
            · exact False.elim h
            · have hkeq : k = j - (n + 1) := by omega
              subst hkeq; exact hbit
            all_goals omega
          · intro hc
            right; left; exact ⟨⟨by omega, by omega⟩, j - (n + 1), by omega, by omega, hc⟩
        · by_cases h4 : j - (n + 1) < 3 + F.dclDepthWidth
          · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte,
              ite_bitOf_eq_one_iff]
            constructor
            · rintro (h | ⟨⟨_, hb⟩, _⟩ | ⟨_, ⟨k, _, hk, hbit⟩⟩ | ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩)
              · exact False.elim h
              · omega
              · have hkeq : k = j - (n + 1 + 3) := by omega
                subst hkeq
                rw [show j - (n + 1) - 3 = j - (n + 1 + 3) by omega]; exact hbit
              all_goals omega
            · intro hc
              right; right; left
              refine ⟨⟨by omega, by omega⟩, j - (n + 1 + 3), by omega, by omega, ?_⟩
              rw [show j - (n + 1 + 3) = j - (n + 1) - 3 by omega]; exact hc
          · by_cases h5 : j - (n + 1) < 3 + F.dclDepthWidth + wA
            · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_true h5,
                ↓reduceIte, ite_bitOf_eq_one_iff]
              constructor
              · rintro (h | ⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩ | ⟨_, ⟨k, _, hk, hbit⟩⟩ | ⟨⟨ha, _⟩, _⟩)
                · exact False.elim h
                · omega
                · omega
                · have hkeq : k = j - (n + 1 + 3 + F.dclDepthWidth) := by omega
                  subst hkeq
                  rw [show j - (n + 1) - (3 + F.dclDepthWidth) =
                    j - (n + 1 + 3 + F.dclDepthWidth) by omega]; exact hbit
                · omega
              · intro hc
                right; right; right; left
                refine ⟨⟨by omega, by omega⟩, j - (n + 1 + 3 + F.dclDepthWidth), by omega,
                  by omega, ?_⟩
                rw [show j - (n + 1 + 3 + F.dclDepthWidth) =
                  j - (n + 1) - (3 + F.dclDepthWidth) by omega]; exact hc
            · by_cases h6 : j - (n + 1) < 3 + F.dclDepthWidth + 2 * wA
              · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
                  eq_true h6, ↓reduceIte, ite_bitOf_eq_one_iff]
                constructor
                · rintro (h | ⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩ | ⟨_, ⟨k, _, hk, hbit⟩⟩)
                  · exact False.elim h
                  · omega
                  · omega
                  · omega
                  · have hkeq : k = j - (n + 1 + 3 + F.dclDepthWidth + wA) := by omega
                    subst hkeq
                    rw [show j - (n + 1) - (3 + F.dclDepthWidth + wA) =
                      j - (n + 1 + 3 + F.dclDepthWidth + wA) by omega]; exact hbit
                · intro hc
                  right; right; right; right
                  refine ⟨⟨by omega, by omega⟩, j - (n + 1 + 3 + F.dclDepthWidth + wA),
                    by omega, by omega, ?_⟩
                  rw [show j - (n + 1 + 3 + F.dclDepthWidth + wA) =
                    j - (n + 1) - (3 + F.dclDepthWidth + wA) by omega]; exact hc
              · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, eq_false h5,
                  eq_false h6, ↓reduceIte, reduceCtorEq, iff_false]
                rintro (h | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩)
                · exact False.elim h
                all_goals exact absurd (lt_of_le_of_lt ha hb) (by omega)
  · simp only [ArithFormula.eval, ArithTerm.eval, hj_eq, decide_eq_true_eq]
    by_cases h1 : j < n
    · simp only [eq_true h1, ↓reduceIte, reduceCtorEq, iff_false]; omega
    · by_cases h2 : j = n
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, eq_self]
      · simp only [eq_false h1, eq_false h2, ↓reduceIte]
        constructor
        · intro heq; exact False.elim heq
        · intro hc; exfalso
          split_ifs at hc

/-! ### Arithmetizing Shifted Head Positions and Tape Contents -/

/-- Arithmetic formula asserting that head `idx` at step `t` is at shifted position `pos`. -/
@[expose] def headPosFormula {a : ℕ} (B T R L : ArithTerm a) (idx : ℕ)
    (t pos : ArithTerm a) : ArithFormula a :=
  .ex B (.ex (B.relabel Fin.succ)
    (.ex (.add (T.relabel (Fin.succ ∘ Fin.succ)) (.const 1))
    (.ex (.add (T.relabel (Fin.succ ∘ Fin.succ ∘ Fin.succ)) (.const 1))
    (let f4 : Fin a → Fin (a + 4) := fun i ↦ (((i.succ).succ).succ).succ
     let rPref := ArithTerm.var (3 : Fin (a + 4))
     let lPref := ArithTerm.var (2 : Fin (a + 4))
     let rCnt := ArithTerm.var (1 : Fin (a + 4))
     let lCnt := ArithTerm.var (0 : Fin (a + 4))
     let B4 := B.relabel f4
     let T4 := T.relabel f4
     let R4 := R.relabel f4
     let L4 := L.relabel f4
     let t4 := t.relabel f4
     let pos4 := pos.relabel f4
     .and
       (.all T4
         (.and
           (.or
             (.and (.bit (rPref.relabel Fin.succ) (.var 0))
               (.and (.lt (.var 0) (t4.relabel Fin.succ))
                 (.bit (R4.relabel Fin.succ)
                   (.add (.mul (.const idx) (T4.relabel Fin.succ)) (.var 0)))))
             (.and (.not (.bit (rPref.relabel Fin.succ) (.var 0)))
               (.or (.le (t4.relabel Fin.succ) (.var 0))
                 (.not (.bit (R4.relabel Fin.succ)
                   (.add (.mul (.const idx) (T4.relabel Fin.succ)) (.var 0)))))))
           (.or
             (.and (.bit (lPref.relabel Fin.succ) (.var 0))
               (.and (.lt (.var 0) (t4.relabel Fin.succ))
                 (.bit (L4.relabel Fin.succ)
                   (.add (.mul (.const idx) (T4.relabel Fin.succ)) (.var 0)))))
             (.and (.not (.bit (lPref.relabel Fin.succ) (.var 0)))
               (.or (.le (t4.relabel Fin.succ) (.var 0))
                 (.not (.bit (L4.relabel Fin.succ)
                   (.add (.mul (.const idx) (T4.relabel Fin.succ)) (.var 0)))))))))
     (.and
       (.ex B4
         (.and (isPow2EqFormula (.var 0) (T4.relabel Fin.succ))
           (.and (.lt (rPref.relabel Fin.succ) (.var 0))
             (.lt (lPref.relabel Fin.succ) (.var 0)))))
     (.and (bcountEqFormula B4 rPref rCnt T4)
     (.and (bcountEqFormula B4 lPref lCnt T4)
       (.eq (.add pos4 lCnt) (.add T4 rCnt)))))))))

theorem eval_headPosFormula {a : ℕ} (n : ℕ) (env : Fin a → ℕ)
    (B T R L : ArithTerm a) (idx : ℕ) (t pos : ArithTerm a)
    (hT1 : 1 ≤ T.eval n env) (ht : t.eval n env ≤ T.eval n env)
    (hB : 2 ^ (10 * T.eval n env + 1000) < B.eval n env) :
    (headPosFormula B T R L idx t pos).eval n env = true ↔
      (pos.eval n env : ℤ) = (T.eval n env : ℤ) +
        (∑ u ∈ Finset.range (t.eval n env),
          if (R.eval n env).testBit (idx * T.eval n env + u) then (1 : ℤ) else 0) -
        (∑ u ∈ Finset.range (t.eval n env),
          if (L.eval n env).testBit (idx * T.eval n env + u) then (1 : ℤ) else 0) := by
  set Bv := B.eval n env
  set Tv := T.eval n env
  set Rv := R.eval n env
  set Lv := L.eval n env
  set tv := t.eval n env
  set pv := pos.eval n env
  let rSum : ℕ := ∑ u ∈ Finset.range tv, if Rv.testBit (idx * Tv + u) then 1 else 0
  let lSum : ℕ := ∑ u ∈ Finset.range tv, if Lv.testBit (idx * Tv + u) then 1 else 0
  have hrSum_le : rSum ≤ Tv := by
    dsimp [rSum]
    calc ∑ u ∈ Finset.range tv, (if Rv.testBit (idx * Tv + u) then 1 else 0)
        ≤ ∑ _ ∈ Finset.range tv, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = tv := by simp
      _ ≤ Tv := ht
  have hlSum_le : lSum ≤ Tv := by
    dsimp [lSum]
    calc ∑ u ∈ Finset.range tv, (if Lv.testBit (idx * Tv + u) then 1 else 0)
        ≤ ∑ _ ∈ Finset.range tv, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = tv := by simp
      _ ≤ Tv := ht
  let rPref₀ :=
    ∑ u ∈ Finset.range Tv, (if u < tv ∧ Rv.testBit (idx * Tv + u) then 1 else 0) * 2 ^ u
  let lPref₀ :=
    ∑ u ∈ Finset.range Tv, (if u < tv ∧ Lv.testBit (idx * Tv + u) then 1 else 0) * 2 ^ u
  have hrPref₀_lt : rPref₀ < 2 ^ Tv := by
    have := pow_sum_mul_two_pow_lt (N := Tv) (W := 1)
      (fun u ↦ if u < tv ∧ Rv.testBit (idx * Tv + u) then 1 else 0)
      (fun _ _ ↦ by split_ifs <;> omega)
    dsimp only [rPref₀]; simpa using this
  have hlPref₀_lt : lPref₀ < 2 ^ Tv := by
    have := pow_sum_mul_two_pow_lt (N := Tv) (W := 1)
      (fun u ↦ if u < tv ∧ Lv.testBit (idx * Tv + u) then 1 else 0)
      (fun _ _ ↦ by split_ifs <;> omega)
    dsimp only [lPref₀]; simpa using this
  have hrPref₀_bc : bcount rPref₀ = rSum := by
    have hbl : binLen rPref₀ ≤ Tv := binLen_le_iff.mpr hrPref₀_lt
    dsimp only [bcount, rSum]
    rw [Finset.sum_subset (Finset.range_mono hbl) (fun u _ hu ↦ by
      rw [Finset.mem_range] at hu; exact bitOf_eq_zero_of_ge (by omega))]
    have hbit : ∀ u < Tv, bitOf rPref₀ u = if u < tv ∧ Rv.testBit (idx * Tv + u) then 1 else 0 :=
      fun u hu ↦ by
        dsimp only [rPref₀]
        rw [LayeredCircuit.bitOf_sum_mul_two_pow Tv
          (fun u ↦ if u < tv ∧ Rv.testBit (idx * Tv + u) then 1 else 0)
          (fun _ ↦ by split_ifs <;> omega) u, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
    rw [Finset.sum_congr rfl (fun u hu ↦ hbit u (Finset.mem_range.mp hu))]
    have hsub : Finset.range tv ⊆ Finset.range Tv := Finset.range_mono ht
    rw [← Finset.sum_subset hsub (fun u hu hnt ↦ by
      rw [Finset.mem_range] at hu hnt; simp [hnt])]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu; simp [hu]
  have hlPref₀_bc : bcount lPref₀ = lSum := by
    have hbl : binLen lPref₀ ≤ Tv := binLen_le_iff.mpr hlPref₀_lt
    dsimp only [bcount, lSum]
    rw [Finset.sum_subset (Finset.range_mono hbl) (fun u _ hu ↦ by
      rw [Finset.mem_range] at hu; exact bitOf_eq_zero_of_ge (by omega))]
    have hbit : ∀ u < Tv, bitOf lPref₀ u = if u < tv ∧ Lv.testBit (idx * Tv + u) then 1 else 0 :=
      fun u hu ↦ by
        dsimp only [lPref₀]
        rw [LayeredCircuit.bitOf_sum_mul_two_pow Tv
          (fun u ↦ if u < tv ∧ Lv.testBit (idx * Tv + u) then 1 else 0)
          (fun _ ↦ by split_ifs <;> omega) u, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
    rw [Finset.sum_congr rfl (fun u hu ↦ hbit u (Finset.mem_range.mp hu))]
    have hsub : Finset.range tv ⊆ Finset.range Tv := Finset.range_mono ht
    rw [← Finset.sum_subset hsub (fun u hu hnt ↦ by
      rw [Finset.mem_range] at hu hnt; simp [hnt])]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu; simp [hu]
  simp only [headPosFormula, ArithFormula.eval]
  simp only [ArithTerm.eval_relabel, decide_eq_true_eq]
  constructor
  · intro hev
    rcases hev with ⟨rP, _, lP, _, rC, _, lC, _, hev⟩
    simp only [ArithFormula.eval_and, ArithFormula.eval_all, ArithFormula.eval_lt,
      eval_isPow2EqFormula, ArithFormula.eval, ArithTerm.eval, ArithTerm.eval_relabel,
      fin_cons_comp_succ, fin_cons_comp_succ4, Fin.cons_zero,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hev
    simp only [Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3] at hev
    rcases hev with ⟨hbits, ⟨powT, _, hpowT, hrPlt, hlPlt⟩, hbcR, hbcL, heqPos⟩
    rw [hpowT] at hrPlt hlPlt
    have hrPeq : rP = rPref₀ := by
      apply Nat.eq_of_testBit_eq
      intro u
      by_cases hu : u < Tv
      · have hbt := (hbits u hu).1
        have hbt0 : rPref₀.testBit u = decide (u < tv ∧ Rv.testBit (idx * Tv + u) = true) := by
          have := LayeredCircuit.bitOf_sum_mul_two_pow Tv
            (fun u ↦ if u < tv ∧ Rv.testBit (idx * Tv + u) then 1 else 0)
            (fun _ ↦ by split_ifs <;> omega) u
          simp only [hu, ↓reduceIte, bitOf] at this
          change (if rPref₀.testBit u = true then 1 else 0) =
            if u < tv ∧ Rv.testBit (idx * Tv + u) = true then 1 else 0 at this
          cases htb : rPref₀.testBit u <;> simp_all [decide_eq_true_eq]
        rw [hbt0]
        rcases hbt with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · rw [h1]; symm; simp [tv, Rv, Tv, h2, h3]
        · rw [h1]; symm; simp only [decide_eq_false_iff_not, not_and]; intro hlt
          rcases h2 with hge | hf
          · dsimp [tv] at hlt; omega
          · rw [Bool.not_eq_true]; exact hf
      · have hge := Nat.le_of_not_lt hu
        rw [testBit_eq_false_of_lt (lt_of_lt_of_le hrPlt (Nat.pow_le_pow_right (by omega) hge)),
          testBit_eq_false_of_lt (lt_of_lt_of_le hrPref₀_lt (Nat.pow_le_pow_right (by omega) hge))]
    have hlPeq : lP = lPref₀ := by
      apply Nat.eq_of_testBit_eq
      intro u
      by_cases hu : u < Tv
      · have hbt := (hbits u hu).2
        have hbt0 : lPref₀.testBit u = decide (u < tv ∧ Lv.testBit (idx * Tv + u) = true) := by
          have := LayeredCircuit.bitOf_sum_mul_two_pow Tv
            (fun u ↦ if u < tv ∧ Lv.testBit (idx * Tv + u) then 1 else 0)
            (fun _ ↦ by split_ifs <;> omega) u
          simp only [hu, ↓reduceIte, bitOf] at this
          change (if lPref₀.testBit u = true then 1 else 0) =
            if u < tv ∧ Lv.testBit (idx * Tv + u) = true then 1 else 0 at this
          cases htb : lPref₀.testBit u <;> simp_all [decide_eq_true_eq]
        rw [hbt0]
        rcases hbt with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · rw [h1]; symm; simp [tv, Lv, Tv, h2, h3]
        · rw [h1]; symm; simp only [decide_eq_false_iff_not, not_and]; intro hlt
          rcases h2 with hge | hf
          · dsimp [tv] at hlt; omega
          · rw [Bool.not_eq_true]; exact hf
      · have hge := Nat.le_of_not_lt hu
        rw [testBit_eq_false_of_lt (lt_of_lt_of_le hlPlt (Nat.pow_le_pow_right (by omega) hge)),
          testBit_eq_false_of_lt (lt_of_lt_of_le hlPref₀_lt (Nat.pow_le_pow_right (by omega) hge))]
    subst hrPeq; subst hlPeq
    rw [eval_bcountEqFormula] at hbcR hbcL
    · rw [decide_eq_true_eq] at hbcR hbcL
      have hrC_eq : rC = rSum := by
        simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4, Fin.cons_zero,
          fin_cons_1, fin_cons_2, fin_cons_3, hrPref₀_bc] using hbcR.symm
      have hlC_eq : lC = lSum := by
        simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4, Fin.cons_zero,
          fin_cons_1, fin_cons_2, fin_cons_3, hlPref₀_bc] using hbcL.symm
      rw [hrC_eq, hlC_eq] at heqPos
      zify at heqPos
      have h1 : (rSum : ℤ) = ∑ u ∈ Finset.range tv,
          if Rv.testBit (idx * Tv + u) then (1 : ℤ) else 0 := by
        dsimp [rSum]; push_cast; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      have h2 : (lSum : ℤ) = ∑ u ∈ Finset.range tv,
          if Lv.testBit (idx * Tv + u) then (1 : ℤ) else 0 := by
        dsimp [lSum]; push_cast; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      omega
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4, Fin.cons_zero,
        fin_cons_1, fin_cons_2, fin_cons_3] using hlPlt
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hT1
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hB
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4, Fin.cons_zero,
        fin_cons_1, fin_cons_2, fin_cons_3] using hrPlt
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hT1
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hB
  · intro hpos_eq
    have h2T_lt : 2 ^ Tv < Bv :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hB
    have hrP_lt : rPref₀ < Bv := lt_trans hrPref₀_lt h2T_lt
    have hlP_lt : lPref₀ < Bv := lt_trans hlPref₀_lt h2T_lt
    refine ⟨rPref₀, hrP_lt, lPref₀, hlP_lt, rSum,
      by simp only [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
        fin_cons_comp_succ]; exact Nat.lt_succ_of_le hrSum_le,
      lSum, by simp only [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
        fin_cons_comp_succ]; exact Nat.lt_succ_of_le hlSum_le, ?_⟩
    simp only [ArithFormula.eval_and, ArithFormula.eval_all, ArithFormula.eval_lt,
      eval_isPow2EqFormula, ArithFormula.eval, ArithTerm.eval, ArithTerm.eval_relabel,
      fin_cons_comp_succ, fin_cons_comp_succ4, Fin.cons_zero,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    simp only [Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3]
    refine ⟨fun u hu ↦ ⟨?_, ?_⟩, ⟨2 ^ Tv, h2T_lt, rfl, hrPref₀_lt, hlPref₀_lt⟩, ?_, ?_, ?_⟩
    · have hu' : u < Tv := hu
      have hbit : rPref₀.testBit u = decide (u < tv ∧ Rv.testBit (idx * Tv + u) = true) := by
        have := LayeredCircuit.bitOf_sum_mul_two_pow Tv
          (fun u ↦ if u < tv ∧ Rv.testBit (idx * Tv + u) then 1 else 0)
          (fun _ ↦ by split_ifs <;> omega) u
        simp only [hu', ↓reduceIte, bitOf] at this
        change (if rPref₀.testBit u = true then 1 else 0) =
          if u < tv ∧ Rv.testBit (idx * Tv + u) = true then 1 else 0 at this
        cases htb : rPref₀.testBit u <;> simp_all [decide_eq_true_eq]
      by_cases hc : u < tv ∧ Rv.testBit (idx * Tv + u) = true
      · left; exact ⟨by simp [hbit, hc], hc.1, hc.2⟩
      · right; refine ⟨by simp [hbit, hc], ?_⟩
        by_cases hut : u < tv
        · right; rw [Bool.eq_false_iff]; intro heq; exact hc ⟨hut, heq⟩
        · left; dsimp [tv] at hut; omega
    · have hu' : u < Tv := hu
      have hbit : lPref₀.testBit u = decide (u < tv ∧ Lv.testBit (idx * Tv + u) = true) := by
        have := LayeredCircuit.bitOf_sum_mul_two_pow Tv
          (fun u ↦ if u < tv ∧ Lv.testBit (idx * Tv + u) then 1 else 0)
          (fun _ ↦ by split_ifs <;> omega) u
        simp only [hu', ↓reduceIte, bitOf] at this
        change (if lPref₀.testBit u = true then 1 else 0) =
          if u < tv ∧ Lv.testBit (idx * Tv + u) = true then 1 else 0 at this
        cases htb : lPref₀.testBit u <;> simp_all [decide_eq_true_eq]
      by_cases hc : u < tv ∧ Lv.testBit (idx * Tv + u) = true
      · left; exact ⟨by simp [hbit, hc], hc.1, hc.2⟩
      · right; refine ⟨by simp [hbit, hc], ?_⟩
        by_cases hut : u < tv
        · right; rw [Bool.eq_false_iff]; intro heq; exact hc ⟨hut, heq⟩
        · left; dsimp [tv] at hut; omega
    · rw [eval_bcountEqFormula]
      · simp only [ArithTerm.eval, fin_cons_3, fin_cons_2, fin_cons_1, Fin.cons_zero,
          hrPref₀_bc, decide_true]
      · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4, Fin.cons_zero,
          fin_cons_1, fin_cons_2, fin_cons_3] using hrPref₀_lt
      · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hT1
      · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hB
    · rw [eval_bcountEqFormula]
      · simp only [ArithTerm.eval, fin_cons_2, fin_cons_1, Fin.cons_zero,
          hlPref₀_bc, decide_true]
      · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4, Fin.cons_zero,
          fin_cons_1, fin_cons_2, fin_cons_3] using hlPref₀_lt
      · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hT1
      · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ4] using hB
    · zify
      have h1 : (rSum : ℤ) = ∑ u ∈ Finset.range tv,
          if Rv.testBit (idx * Tv + u) then (1 : ℤ) else 0 := by
        dsimp [rSum]; push_cast; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      have h2 : (lSum : ℤ) = ∑ u ∈ Finset.range tv,
          if Lv.testBit (idx * Tv + u) then (1 : ℤ) else 0 := by
        dsimp [lSum]; push_cast; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      omega

/-! ### `RandomAccessTM` Trace Recurrence and Tape-Symbol Formula -/

/-- Single transition step result `(nextState, workActs, idxAct)` of `M` at time `t`. -/
@[expose] def tmStepRes {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t : ℕ) :
    Fin M.numStates × (Fin k → RATMSym × TapeMove) × (RATMSym × TapeMove) :=
  let cfg := M.run inp t
  let addr := readIdxAddr (t + 1) cfg.tapes.idxTape
  let ws := fun i ↦ cfg.tapes.workTapes i (cfg.tapes.workHeads i)
  let ix := cfg.tapes.idxTape cfg.tapes.idxHead
  M.delta cfg.state (inp addr) ws ix

/-- Head position of tape `idx` (`idx < k` work tape, `k` index tape) of `M` at time `t`. -/
@[expose] def tmHeadPos {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t idx : ℕ) : ℤ :=
  if h : idx < k then (M.run inp t).tapes.workHeads ⟨idx, h⟩
  else (M.run inp t).tapes.idxHead

/-- Tape contents of tape `idx` (`idx < k` work tape, `k` index tape) of `M` at time `t`. -/
@[expose] def tmTapeFun {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t idx : ℕ) :
    ℤ → RATMSym :=
  if h : idx < k then (M.run inp t).tapes.workTapes ⟨idx, h⟩
  else (M.run inp t).tapes.idxTape

/-- Symbol written to tape `idx` by `M` during step `t`. -/
@[expose] def tmWriteSym {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t idx : ℕ) : RATMSym :=
  if h : idx < k then ((tmStepRes M inp t).2.1 ⟨idx, h⟩).1
  else (tmStepRes M inp t).2.2.1

/-- Head movement executed on tape `idx` by `M` during step `t`. -/
@[expose] def tmMove {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t idx : ℕ) : TapeMove :=
  if h : idx < k then ((tmStepRes M inp t).2.1 ⟨idx, h⟩).2
  else (tmStepRes M inp t).2.2.2

theorem run_succ {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t : ℕ) :
    M.run inp (t + 1) = M.stepCfg inp t (M.run inp t) := by
  dsimp only [RandomAccessTM.run]
  rw [RandomAccessTM.runFrom_add M inp 0 t 1 M.initCfg, zero_add]
  rfl

private theorem tmHeadPos_zero {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (idx : ℕ) :
    tmHeadPos M inp 0 idx = 0 := by
  dsimp only [tmHeadPos, RandomAccessTM.run, RandomAccessTM.runFrom, RandomAccessTM.initCfg,
    RATMTapes.init]
  split_ifs <;> rfl

private theorem tmHeadPos_succ {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t idx : ℕ) :
    tmHeadPos M inp (t + 1) idx = tmHeadPos M inp t idx + (tmMove M inp t idx).delta := by
  dsimp only [tmHeadPos, tmMove]
  rw [run_succ]
  dsimp only [RandomAccessTM.stepCfg, tmStepRes]
  split_ifs <;> rfl

private theorem tmTapeFun_zero {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (idx : ℕ)
    (z : ℤ) : tmTapeFun M inp 0 idx z = .blank := by
  dsimp only [tmTapeFun, RandomAccessTM.run, RandomAccessTM.runFrom, RandomAccessTM.initCfg,
    RATMTapes.init]
  split_ifs <;> rfl

private theorem tmTapeFun_succ {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t idx : ℕ) :
    tmTapeFun M inp (t + 1) idx =
      Function.update (tmTapeFun M inp t idx) (tmHeadPos M inp t idx) (tmWriteSym M inp t idx) :=
  by
  dsimp only [tmTapeFun, tmHeadPos, tmWriteSym]
  rw [run_succ]
  dsimp only [RandomAccessTM.stepCfg, tmStepRes]
  split_ifs <;> rfl

theorem tmHeadPos_eq_sum {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (t idx : ℕ) :
    tmHeadPos M inp t idx =
      (∑ u ∈ Finset.range t, if tmMove M inp u idx = .right then (1 : ℤ) else 0) -
      (∑ u ∈ Finset.range t, if tmMove M inp u idx = .left then (1 : ℤ) else 0) := by
  induction t with
  | zero => simp [tmHeadPos_zero]
  | succ t ih =>
    rw [tmHeadPos_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    cases tmMove M inp t idx <;> simp [TapeMove.delta] <;> omega

theorem tmHeadPos_abs_le {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (t idx : ℕ) :
    -(t : ℤ) ≤ tmHeadPos M inp t idx ∧ tmHeadPos M inp t idx ≤ (t : ℤ) := by
  induction t with
  | zero => simp [tmHeadPos_zero]
  | succ t ih =>
    rw [tmHeadPos_succ]
    cases tmMove M inp t idx <;> dsimp [TapeMove.delta] <;> omega

private theorem tmTapeFun_eq_iff {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (t idx T pos : ℕ) (sym : RATMSym) :
    tmTapeFun M inp t idx ((pos : ℤ) - (T : ℤ)) = sym ↔
      match sym with
      | .blank =>
          (∀ u < t, (T : ℤ) + tmHeadPos M inp u idx ≠ (pos : ℤ)) ∨
          (∃ u < t, (T : ℤ) + tmHeadPos M inp u idx = (pos : ℤ) ∧
            (∀ v < t, v ≤ u ∨ (T : ℤ) + tmHeadPos M inp v idx ≠ (pos : ℤ)) ∧
            tmWriteSym M inp u idx = .blank)
      | _ =>
          ∃ u < t, (T : ℤ) + tmHeadPos M inp u idx = (pos : ℤ) ∧
            (∀ v < t, v ≤ u ∨ (T : ℤ) + tmHeadPos M inp v idx ≠ (pos : ℤ)) ∧
            tmWriteSym M inp u idx = sym := by
  induction t with
  | zero =>
    rw [tmTapeFun_zero]
    cases sym <;> simp
  | succ t ih =>
    rw [tmTapeFun_succ]
    by_cases hhit : (T : ℤ) + tmHeadPos M inp t idx = (pos : ℤ)
    · have hpt : tmHeadPos M inp t idx = (pos : ℤ) - (T : ℤ) := by omega
      rw [← hpt, Function.update_self]
      have huniq : ∀ u < t + 1,
          ((T : ℤ) + tmHeadPos M inp u idx = (pos : ℤ) ∧
            ∀ v < t + 1, v ≤ u ∨ (T : ℤ) + tmHeadPos M inp v idx ≠ (pos : ℤ)) ↔ u = t := by
        intro u hu
        constructor
        · rintro ⟨_, hmax⟩
          by_contra hne
          have hvt := hmax t (Nat.lt_succ_self t)
          rcases hvt with hle | hne2
          · omega
          · exact hne2 hhit
        · rintro rfl
          exact ⟨hhit, fun v hv ↦ Or.inl (Nat.lt_succ_iff.mp hv)⟩
      cases sym with
      | blank =>
        constructor
        · intro h
          right
          exact ⟨t, Nat.lt_succ_self t, hhit, fun v hv ↦ Or.inl (Nat.lt_succ_iff.mp hv), h⟩
        · rintro (hall | ⟨u, hu, heq, hmax, hw⟩)
          · exact absurd hhit (hall t (Nat.lt_succ_self t))
          · have hut := (huniq u hu).mp ⟨heq, hmax⟩; subst hut; exact hw
      | zero | one | sep =>
        constructor
        · intro h
          exact ⟨t, Nat.lt_succ_self t, hhit, fun v hv ↦ Or.inl (Nat.lt_succ_iff.mp hv), h⟩
        · rintro ⟨u, hu, heq, hmax, hw⟩
          have hut := (huniq u hu).mp ⟨heq, hmax⟩; subst hut; exact hw
    · have hne : (pos : ℤ) - (T : ℤ) ≠ tmHeadPos M inp t idx := by omega
      rw [Function.update_of_ne hne, ih]
      have hlift : ∀ u < t,
          (∀ v < t, v ≤ u ∨ (T : ℤ) + tmHeadPos M inp v idx ≠ (pos : ℤ)) ↔
          (∀ v < t + 1, v ≤ u ∨ (T : ℤ) + tmHeadPos M inp v idx ≠ (pos : ℤ)) := by
        intro u _
        constructor
        · intro h v hv
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | rfl
          · exact h v hv'
          · exact Or.inr hhit
        · intro h v hv
          exact h v (Nat.lt_succ_of_lt hv)
      cases sym with
      | blank =>
        constructor
        · rintro (hall | ⟨u, hu, heq, hmax, hw⟩)
          · left; intro u hu
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
            · exact hall u hu'
            · exact hhit
          · right; exact ⟨u, Nat.lt_succ_of_lt hu, heq, (hlift u hu).mp hmax, hw⟩
        · rintro (hall | ⟨u, hu, heq, hmax, hw⟩)
          · left; intro u hu; exact hall u (Nat.lt_succ_of_lt hu)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
            · right; exact ⟨u, hu', heq, (hlift u hu').mpr hmax, hw⟩
            · exact absurd heq hhit
      | zero | one | sep =>
        constructor
        · rintro ⟨u, hu, heq, hmax, hw⟩
          exact ⟨u, Nat.lt_succ_of_lt hu, heq, (hlift u hu).mp hmax, hw⟩
        · rintro ⟨u, hu, heq, hmax, hw⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
          · exact ⟨u, hu', heq, (hlift u hu').mpr hmax, hw⟩
          · exact absurd heq hhit

/-- Arithmetic formula deciding whether tape `idx` at step `t`, shifted cell `pos`, holds `sym`. -/
@[expose] def symAtFormula {a : ℕ} (B T W R L : ArithTerm a) (stride sBits idx : ℕ)
    (t pos : ArithTerm a) (sym : RATMSym) : ArithFormula a :=
  let writeCheck (uTerm : ArithTerm (a + 1)) : ArithFormula (a + 1) :=
    eqConstBitsFormula (W.relabel Fin.succ)
      (.add (.mul uTerm (.const stride)) (.const (sBits + 2 * idx))) 2 (symCode sym)
  let hitAt1 (uTerm posTerm : ArithTerm (a + 1)) : ArithFormula (a + 1) :=
    headPosFormula (B.relabel Fin.succ) (T.relabel Fin.succ) (R.relabel Fin.succ)
      (L.relabel Fin.succ) idx uTerm posTerm
  let hitAt2 (uTerm posTerm : ArithTerm (a + 2)) : ArithFormula (a + 2) :=
    headPosFormula (B.relabel (Fin.succ ∘ Fin.succ)) (T.relabel (Fin.succ ∘ Fin.succ))
      (R.relabel (Fin.succ ∘ Fin.succ)) (L.relabel (Fin.succ ∘ Fin.succ)) idx uTerm posTerm
  let lastWrite :=
    .ex t
      (.and (hitAt1 (.var 0) (pos.relabel Fin.succ))
      (.and
        (.all (t.relabel Fin.succ)
          (.or (.le (.var 0) (.var 1))
            (.not (hitAt2 (.var 0) (pos.relabel (Fin.succ ∘ Fin.succ))))))
        (writeCheck (.var 0))))
  match sym with
  | .blank =>
      .or (.all t (.not (hitAt1 (.var 0) (pos.relabel Fin.succ)))) lastWrite
  | _ => lastWrite

theorem eval_symAtFormula {a k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (n : ℕ) (env : Fin a → ℕ) (B T W R L : ArithTerm a) (stride sBits idx : ℕ)
    (t pos : ArithTerm a) (sym : RATMSym)
    (hT1 : 1 ≤ T.eval n env) (ht : t.eval n env ≤ T.eval n env)
    (hB : 2 ^ (10 * T.eval n env + 1000) < B.eval n env)
    (hR : ∀ u < t.eval n env,
      (R.eval n env).testBit (idx * T.eval n env + u) = decide (tmMove M inp u idx = .right))
    (hL : ∀ u < t.eval n env,
      (L.eval n env).testBit (idx * T.eval n env + u) = decide (tmMove M inp u idx = .left))
    (hW : ∀ u < t.eval n env, ∀ s : RATMSym,
      (∀ j < 2,
        (W.eval n env).testBit (u * stride + (sBits + 2 * idx) + j) = (symCode s).testBit j) ↔
      tmWriteSym M inp u idx = s) :
    (symAtFormula B T W R L stride sBits idx t pos sym).eval n env = true ↔
      tmTapeFun M inp (t.eval n env) idx ((pos.eval n env : ℤ) - (T.eval n env : ℤ)) = sym := by
  set Tv := T.eval n env
  set tv := t.eval n env
  set pv := pos.eval n env
  have hHit1 : ∀ (u : ℕ), u < tv →
      ((headPosFormula (B.relabel Fin.succ) (T.relabel Fin.succ) (R.relabel Fin.succ)
        (L.relabel Fin.succ) idx (.var 0) (pos.relabel Fin.succ)).eval n (Fin.cons u env) = true ↔
      (T.eval n env : ℤ) + tmHeadPos M inp u idx = (pv : ℤ)) := by
    intro u hu
    rw [eval_headPosFormula]
    · simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ, Fin.cons_zero]
      rw [tmHeadPos_eq_sum]
      have hR' : (∑ w ∈ Finset.range u,
          if (R.eval n env).testBit (idx * Tv + w) then (1 : ℤ) else 0) =
          ∑ w ∈ Finset.range u, if tmMove M inp w idx = .right then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun w hw ↦ by
          rw [Finset.mem_range] at hw
          rw [hR w (lt_trans hw hu)]; simp
      have hL' : (∑ w ∈ Finset.range u,
          if (L.eval n env).testBit (idx * Tv + w) then (1 : ℤ) else 0) =
          ∑ w ∈ Finset.range u, if tmMove M inp w idx = .left then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun w hw ↦ by
          rw [Finset.mem_range] at hw
          rw [hL w (lt_trans hw hu)]; simp
      rw [hR', hL']
      omega
    · simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hT1
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ] using
        le_trans (le_of_lt hu) ht
    · simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hB
  have hHit2 : ∀ (u v : ℕ), v < tv →
      ((headPosFormula (B.relabel (Fin.succ ∘ Fin.succ)) (T.relabel (Fin.succ ∘ Fin.succ))
        (R.relabel (Fin.succ ∘ Fin.succ)) (L.relabel (Fin.succ ∘ Fin.succ)) idx (.var 0)
        (pos.relabel (Fin.succ ∘ Fin.succ))).eval n (Fin.cons v (Fin.cons u env)) = true ↔
      (T.eval n env : ℤ) + tmHeadPos M inp v idx = (pv : ℤ)) := by
    intro u v hv
    rw [eval_headPosFormula]
    · simp only [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
        fin_cons_comp_succ, Fin.cons_zero]
      rw [tmHeadPos_eq_sum]
      have hR' : (∑ w ∈ Finset.range v,
          if (R.eval n env).testBit (idx * Tv + w) then (1 : ℤ) else 0) =
          ∑ w ∈ Finset.range v, if tmMove M inp w idx = .right then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun w hw ↦ by
          rw [Finset.mem_range] at hw
          rw [hR w (lt_trans hw hv)]; simp
      have hL' : (∑ w ∈ Finset.range v,
          if (L.eval n env).testBit (idx * Tv + w) then (1 : ℤ) else 0) =
          ∑ w ∈ Finset.range v, if tmMove M inp w idx = .left then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun w hw ↦ by
          rw [Finset.mem_range] at hw
          rw [hL w (lt_trans hw hv)]; simp
      rw [hR', hL']
      omega
    · simp only [ArithTerm.eval_relabel, ← Function.comp_assoc, fin_cons_comp_succ]; exact hT1
    · simpa [ArithTerm.eval, ArithTerm.eval_relabel, ← Function.comp_assoc,
        fin_cons_comp_succ] using le_trans (le_of_lt hv) ht
    · simp only [ArithTerm.eval_relabel, ← Function.comp_assoc, fin_cons_comp_succ]; exact hB
  rw [tmTapeFun_eq_iff]
  have hLW : (ArithFormula.ex t
      (.and (headPosFormula (B.relabel Fin.succ) (T.relabel Fin.succ) (R.relabel Fin.succ)
        (L.relabel Fin.succ) idx (.var 0) (pos.relabel Fin.succ))
      (.and
        (.all (t.relabel Fin.succ)
          (.or (.le (.var 0) (.var 1))
            (.not (headPosFormula (B.relabel (Fin.succ ∘ Fin.succ))
              (T.relabel (Fin.succ ∘ Fin.succ)) (R.relabel (Fin.succ ∘ Fin.succ))
              (L.relabel (Fin.succ ∘ Fin.succ)) idx (.var 0)
              (pos.relabel (Fin.succ ∘ Fin.succ))))))
        (eqConstBitsFormula (W.relabel Fin.succ)
          (.add (.mul (.var 0) (.const stride)) (.const (sBits + 2 * idx)))
          2 (symCode sym))))).eval n env = true ↔
      ∃ u < tv, (Tv : ℤ) + tmHeadPos M inp u idx = (pv : ℤ) ∧
        (∀ v < tv, v ≤ u ∨ (Tv : ℤ) + tmHeadPos M inp v idx ≠ (pv : ℤ)) ∧
        tmWriteSym M inp u idx = sym := by
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_all,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    simp only [eval_eqConstBitsFormula, ArithTerm.eval, ArithTerm.eval_relabel,
      fin_cons_comp_succ, Fin.cons_zero, fin_cons_1]
    constructor
    · rintro ⟨u, hu, hhit, hmax, hwr⟩
      refine ⟨u, hu, (hHit1 u hu).mp hhit, fun v hv ↦ ?_, (hW u hu sym).mp hwr⟩
      rcases hmax v (by simpa using hv) with hle | hnot
      · exact Or.inl hle
      · right; intro heq; exact absurd ((hHit2 u v hv).mpr heq) (by simp [hnot])
    · rintro ⟨u, hu, hhit, hmax, hwr⟩
      refine ⟨u, hu, (hHit1 u hu).mpr hhit, fun v hv ↦ ?_, (hW u hu sym).mpr hwr⟩
      rcases hmax v (by simpa using hv) with hle | hne
      · exact Or.inl hle
      · right
        have hnot : ¬((headPosFormula (B.relabel (Fin.succ ∘ Fin.succ))
            (T.relabel (Fin.succ ∘ Fin.succ)) (R.relabel (Fin.succ ∘ Fin.succ))
            (L.relabel (Fin.succ ∘ Fin.succ)) idx (.var 0)
            (pos.relabel (Fin.succ ∘ Fin.succ))).eval n (Fin.cons v (Fin.cons u env)) = true) :=
          fun h ↦ hne ((hHit2 u v (by simpa using hv)).mp h)
        exact Bool.eq_false_iff.mpr hnot
  cases sym
  · dsimp only [symAtFormula]
    rw [ArithFormula.eval, Bool.or_eq_true]
    have hAll : (ArithFormula.all t (.not (headPosFormula (B.relabel Fin.succ)
        (T.relabel Fin.succ) (R.relabel Fin.succ) (L.relabel Fin.succ)
        idx (.var 0) (pos.relabel Fin.succ)))).eval n env = true ↔
        ∀ u < tv, (Tv : ℤ) + tmHeadPos M inp u idx ≠ (pv : ℤ) := by
      simp only [ArithFormula.eval_all, ArithFormula.eval, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · intro h u hu heq
        have h1 := h u hu
        have h2 := (hHit1 u hu).mpr heq
        simp_all
      · intro h u hu
        have hnot : ¬((headPosFormula (B.relabel Fin.succ) (T.relabel Fin.succ)
            (R.relabel Fin.succ) (L.relabel Fin.succ) idx (.var 0)
            (pos.relabel Fin.succ)).eval n (Fin.cons u env) = true) :=
          fun h1 ↦ h u hu ((hHit1 u hu).mp h1)
        exact Bool.eq_false_iff.mpr hnot
    constructor
    · rintro (h | h)
      · left; exact hAll.mp h
      · right; exact hLW.mp h
    · rintro (h | h)
      · left; exact hAll.mpr h
      · right; exact hLW.mpr h
  · exact hLW
  · exact hLW
  · exact hLW

/-! ### Arithmetizing `idxLenAux` and `readIdxAddr` -/

private theorem idxLenAux_eq_iff (f : ℤ → RATMSym) (bound len : ℕ) (hlen : len ≤ bound) :
    len = idxLenAux f bound 0 ↔
      (∀ j < len, f j = .zero ∨ f j = .one) ∧
      (len = bound ∨ (f len ≠ .zero ∧ f len ≠ .one)) := by
  have hgen : ∀ (b j l : ℕ), l ≤ b →
      (l = idxLenAux f b j ↔
        (∀ i < l, f (j + i : ℕ) = .zero ∨ f (j + i : ℕ) = .one) ∧
        (l = b ∨ (f (j + l : ℕ) ≠ .zero ∧ f (j + l : ℕ) ≠ .one))) := by
    intro b
    induction b with
    | zero =>
      intro j l hl
      have : l = 0 := by omega
      subst this
      simp [idxLenAux]
    | succ b ih =>
      intro j l hl
      cases l with
      | zero =>
        simp only [idxLenAux, Nat.add_zero]
        cases hfj : f j
        · simp
        · dsimp only
          constructor
          · intro h; omega
          · rintro ⟨_, h0 | ⟨hn0, _⟩⟩
            · omega
            · exact absurd rfl hn0
        · dsimp only
          constructor
          · intro h; omega
          · rintro ⟨_, h0 | ⟨_, hn1⟩⟩
            · omega
            · exact absurd rfl hn1
        · simp
      | succ l =>
        have ih' := ih (j + 1) l (by omega)
        dsimp only [idxLenAux]
        cases hfj : f j
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff,
            not_and, not_or]
          intro hall
          exfalso
          rcases hall 0 (Nat.zero_lt_succ l) with h | h <;> simp [hfj] at h
        · simp only
          constructor
          · intro heq
            have hl_eq : l = idxLenAux f b (j + 1) := by omega
            obtain ⟨h1, h2⟩ := ih'.mp hl_eq
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · cases i with
              | zero => left; simpa using hfj
              | succ i =>
                have hi' := h1 i (by omega)
                rwa [show (j + 1 + i : ℕ) = (j + (i + 1) : ℕ) by omega] at hi'
            · rcases h2 with rfl | hne
              · left; rfl
              · right; rwa [show (j + 1 + l : ℕ) = (j + (l + 1) : ℕ) by omega] at hne
          · rintro ⟨h1, h2⟩
            have hl_eq : l = idxLenAux f b (j + 1) := by
              apply ih'.mpr
              refine ⟨fun i hi ↦ ?_, ?_⟩
              · have := h1 (i + 1) (by omega)
                rwa [show (j + 1 + i : ℕ) = (j + (i + 1) : ℕ) by omega]
              · rcases h2 with h | h
                · left; omega
                · right; rwa [show (j + 1 + l : ℕ) = (j + (l + 1) : ℕ) by omega]
            omega
        · simp only
          constructor
          · intro heq
            have hl_eq : l = idxLenAux f b (j + 1) := by omega
            obtain ⟨h1, h2⟩ := ih'.mp hl_eq
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · cases i with
              | zero => right; simpa using hfj
              | succ i =>
                have hi' := h1 i (by omega)
                rwa [show (j + 1 + i : ℕ) = (j + (i + 1) : ℕ) by omega] at hi'
            · rcases h2 with rfl | hne
              · left; rfl
              · right; rwa [show (j + 1 + l : ℕ) = (j + (l + 1) : ℕ) by omega] at hne
          · rintro ⟨h1, h2⟩
            have hl_eq : l = idxLenAux f b (j + 1) := by
              apply ih'.mpr
              refine ⟨fun i hi ↦ ?_, ?_⟩
              · have := h1 (i + 1) (by omega)
                rwa [show (j + 1 + i : ℕ) = (j + (i + 1) : ℕ) by omega]
              · rcases h2 with h | h
                · left; omega
                · right; rwa [show (j + 1 + l : ℕ) = (j + (l + 1) : ℕ) by omega]
            omega
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff,
            not_and, not_or]
          intro hall
          exfalso
          rcases hall 0 (Nat.zero_lt_succ l) with h | h <;> simp [hfj] at h
  simpa using hgen bound 0 len hlen

private theorem readIdxAddr_eq_iff (f : ℤ → RATMSym) (t T addr : ℕ) (_ht : t < T)
    (haddr : addr < 2 ^ T) :
    addr = readIdxAddr (t + 1) f ↔
      (∀ j < idxLenAux f (t + 1) 0, addr.testBit j = true ↔ f j = .one) ∧
      (∀ j < T + 1, j < idxLenAux f (t + 1) 0 ∨ addr.testBit j = false) := by
  set len := idxLenAux f (t + 1) 0
  have hlen_le : len ≤ t + 1 := by
    have : ∀ b j, idxLenAux f b j ≤ b := by
      intro b; induction b with
      | zero => intro j; simp [idxLenAux]
      | succ b ih =>
        intro j; dsimp only [idxLenAux]
        cases f j
        · exact Nat.zero_le _
        · have := ih (j + 1); dsimp only; omega
        · have := ih (j + 1); dsimp only; omega
        · exact Nat.zero_le _
    exact this (t + 1) 0
  have hlt_pow : readIdxAddr (t + 1) f < 2 ^ len := by
    dsimp only [readIdxAddr]
    have := pow_sum_mul_two_pow_lt (N := len) (W := 1) (fun j ↦ if f j = .one then 1 else 0)
      (fun _ _ ↦ by split_ifs <;> omega)
    simpa using this
  have hbit_rhs : ∀ j < len, (readIdxAddr (t + 1) f).testBit j = true ↔ f j = .one := by
    intro j hj
    have hbo := LayeredCircuit.bitOf_sum_mul_two_pow len (fun j ↦ if f j = .one then 1 else 0)
      (fun _ ↦ by split_ifs <;> omega) j
    simp only [hj, ↓reduceIte, bitOf] at hbo
    change (if (readIdxAddr (t + 1) f).testBit j = true then 1 else 0) =
      if f j = RATMSym.one then 1 else 0 at hbo
    cases htb : (readIdxAddr (t + 1) f).testBit j <;>
      cases hfj : f j <;> simp [htb, hfj] at hbo ⊢
  constructor
  · rintro rfl
    refine ⟨hbit_rhs, fun j _ ↦ ?_⟩
    by_cases hj : j < len
    · exact Or.inl hj
    · exact Or.inr (testBit_eq_false_of_lt (lt_of_lt_of_le hlt_pow
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))))
  · rintro ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < len
    · rw [Bool.eq_iff_iff, h1 j hj, hbit_rhs j hj]
    · have hf1 : addr.testBit j = false := by
        by_cases hjT : j < T + 1
        · exact (h2 j hjT).resolve_left hj
        · exact testBit_eq_false_of_lt (lt_of_lt_of_le haddr
            (Nat.pow_le_pow_right (by omega) (by omega)))
      have hf2 : (readIdxAddr (t + 1) f).testBit j = false :=
        testBit_eq_false_of_lt (lt_of_lt_of_le hlt_pow
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))
      rw [hf1, hf2]

/-- Arithmetic formula deciding that the index tape at step `t` has binary length `len`. -/
@[expose] def idxLenEqFormula {a : ℕ} (B T W R L : ArithTerm a) (stride sBits k : ℕ)
    (t len : ArithTerm a) : ArithFormula a :=
  let zeroOrOne : ∀ {b : ℕ},
      ArithTerm b → ArithTerm b → ArithTerm b → ArithTerm b → ArithTerm b →
      ArithTerm b → ArithTerm b → ArithFormula b :=
    fun B' T' W' R' L' t' pos' ↦
      .or (symAtFormula B' T' W' R' L' stride sBits k t' pos' .zero)
        (symAtFormula B' T' W' R' L' stride sBits k t' pos' .one)
  .and
    (.all len
      (zeroOrOne (B.relabel Fin.succ) (T.relabel Fin.succ) (W.relabel Fin.succ)
        (R.relabel Fin.succ) (L.relabel Fin.succ) (t.relabel Fin.succ)
        (.add (T.relabel Fin.succ) (.var 0))))
    (.or (.eq len (.add t (.const 1)))
      (.not (zeroOrOne B T W R L t (.add T len))))

/-- Arithmetic formula deciding that the index tape at step `t` of length `len` encodes `addr`. -/
@[expose] def readIdxEqFormula {a : ℕ} (B T W R L : ArithTerm a) (stride sBits k : ℕ)
    (t len addr : ArithTerm a) : ArithFormula a :=
  let symOne := symAtFormula (B.relabel Fin.succ) (T.relabel Fin.succ) (W.relabel Fin.succ)
    (R.relabel Fin.succ) (L.relabel Fin.succ) stride sBits k (t.relabel Fin.succ)
    (.add (T.relabel Fin.succ) (.var 0)) .one
  .and
    (.all len
      (.or (.and (.bit (addr.relabel Fin.succ) (.var 0)) symOne)
        (.and (.not (.bit (addr.relabel Fin.succ) (.var 0))) (.not symOne))))
    (.all (.add T (.const 1))
      (.or (.lt (.var 0) (len.relabel Fin.succ))
        (.not (.bit (addr.relabel Fin.succ) (.var 0)))))

theorem eval_idxLenEqFormula {a k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (n : ℕ) (env : Fin a → ℕ) (B T W R L : ArithTerm a) (stride sBits : ℕ)
    (t len : ArithTerm a)
    (hT1 : 1 ≤ T.eval n env) (ht : t.eval n env ≤ T.eval n env)
    (hlen : len.eval n env ≤ t.eval n env + 1)
    (hB : 2 ^ (10 * T.eval n env + 1000) < B.eval n env)
    (hR : ∀ u < t.eval n env,
      (R.eval n env).testBit (k * T.eval n env + u) = decide (tmMove M inp u k = .right))
    (hL : ∀ u < t.eval n env,
      (L.eval n env).testBit (k * T.eval n env + u) = decide (tmMove M inp u k = .left))
    (hW : ∀ u < t.eval n env, ∀ s : RATMSym,
      (∀ j < 2,
        (W.eval n env).testBit (u * stride + (sBits + 2 * k) + j) = (symCode s).testBit j) ↔
      tmWriteSym M inp u k = s) :
    (idxLenEqFormula B T W R L stride sBits k t len).eval n env = true ↔
      len.eval n env = idxLenAux (tmTapeFun M inp (t.eval n env) k) (t.eval n env + 1) 0 := by
  set f := tmTapeFun M inp (t.eval n env) k
  rw [idxLenAux_eq_iff f (t.eval n env + 1) (len.eval n env) hlen]
  have h1 : ∀ j,
      ((symAtFormula (B.relabel Fin.succ) (T.relabel Fin.succ) (W.relabel Fin.succ)
          (R.relabel Fin.succ) (L.relabel Fin.succ) stride sBits k (t.relabel Fin.succ)
          (.add (T.relabel Fin.succ) (.var 0)) .zero).eval n (Fin.cons j env) = true ∨
       (symAtFormula (B.relabel Fin.succ) (T.relabel Fin.succ) (W.relabel Fin.succ)
          (R.relabel Fin.succ) (L.relabel Fin.succ) stride sBits k (t.relabel Fin.succ)
          (.add (T.relabel Fin.succ) (.var 0)) .one).eval n (Fin.cons j env) = true) ↔
      f j = .zero ∨ f j = .one := by
    intro j
    rw [eval_symAtFormula M inp n (Fin.cons j env) (B.relabel Fin.succ) (T.relabel Fin.succ)
        (W.relabel Fin.succ) (R.relabel Fin.succ) (L.relabel Fin.succ) stride sBits k
        (t.relabel Fin.succ) (.add (T.relabel Fin.succ) (.var 0)) .zero
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hT1)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using ht)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hB)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hR)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hL)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hW),
      eval_symAtFormula M inp n (Fin.cons j env) (B.relabel Fin.succ) (T.relabel Fin.succ)
        (W.relabel Fin.succ) (R.relabel Fin.succ) (L.relabel Fin.succ) stride sBits k
        (t.relabel Fin.succ) (.add (T.relabel Fin.succ) (.var 0)) .one
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hT1)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using ht)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hB)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hR)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hL)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hW)]
    simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ, Fin.cons_zero]
    rw [show ((T.eval n env + j : ℕ) : ℤ) - (T.eval n env : ℤ) = (j : ℤ) by omega]
  have h2 : ((symAtFormula B T W R L stride sBits k t (.add T len) .zero).eval n env = true ∨
       (symAtFormula B T W R L stride sBits k t (.add T len) .one).eval n env = true) ↔
      f (len.eval n env) = .zero ∨ f (len.eval n env) = .one := by
    rw [eval_symAtFormula M inp n env B T W R L stride sBits k t (.add T len) .zero
        hT1 ht hB hR hL hW,
      eval_symAtFormula M inp n env B T W R L stride sBits k t (.add T len) .one
        hT1 ht hB hR hL hW]
    simp only [ArithTerm.eval]
    rw [show ((T.eval n env + len.eval n env : ℕ) : ℤ) - (T.eval n env : ℤ) =
      (len.eval n env : ℤ) by omega]
  simp only [idxLenEqFormula, ArithFormula.eval_and, ArithFormula.eval_all, ArithFormula.eval,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun j hj ↦ (h1 j).mp (ha j hj), ?_⟩
    rcases hb with heq | hnot
    · exact Or.inl heq
    · right
      rw [Bool.not_eq_true', Bool.or_eq_false_iff] at hnot
      have hnot' : ¬(f (len.eval n env) = .zero ∨ f (len.eval n env) = .one) := by
        intro hzo
        rcases (h2.mpr hzo) with h' | h'
        · rw [hnot.1] at h'; cases h'
        · rw [hnot.2] at h'; cases h'
      tauto
  · rintro ⟨ha, hb⟩
    refine ⟨fun j hj ↦ (h1 j).mpr (ha j hj), ?_⟩
    rcases hb with heq | ⟨hn0, hn1⟩
    · exact Or.inl heq
    · right
      have hfz : (symAtFormula B T W R L stride sBits k t (.add T len) .zero).eval n env = false :=
        Bool.eq_false_iff.mpr fun h ↦ hn0 (by
          rw [eval_symAtFormula M inp n env B T W R L stride sBits k t (.add T len) .zero
            hT1 ht hB hR hL hW] at h
          simpa [ArithTerm.eval, f] using h)
      have hfo : (symAtFormula B T W R L stride sBits k t (.add T len) .one).eval n env = false :=
        Bool.eq_false_iff.mpr fun h ↦ hn1 (by
          rw [eval_symAtFormula M inp n env B T W R L stride sBits k t (.add T len) .one
            hT1 ht hB hR hL hW] at h
          simpa [ArithTerm.eval, f] using h)
      rw [Bool.not_eq_true', Bool.or_eq_false_iff]
      exact ⟨hfz, hfo⟩

theorem eval_readIdxEqFormula {a k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (n : ℕ) (env : Fin a → ℕ) (B T W R L : ArithTerm a) (stride sBits : ℕ)
    (t len addr : ArithTerm a)
    (hT1 : 1 ≤ T.eval n env) (ht : t.eval n env < T.eval n env)
    (haddr : addr.eval n env < 2 ^ T.eval n env)
    (hlen : len.eval n env = idxLenAux (tmTapeFun M inp (t.eval n env) k) (t.eval n env + 1) 0)
    (hB : 2 ^ (10 * T.eval n env + 1000) < B.eval n env)
    (hR : ∀ u < t.eval n env,
      (R.eval n env).testBit (k * T.eval n env + u) = decide (tmMove M inp u k = .right))
    (hL : ∀ u < t.eval n env,
      (L.eval n env).testBit (k * T.eval n env + u) = decide (tmMove M inp u k = .left))
    (hW : ∀ u < t.eval n env, ∀ s : RATMSym,
      (∀ j < 2,
        (W.eval n env).testBit (u * stride + (sBits + 2 * k) + j) = (symCode s).testBit j) ↔
      tmWriteSym M inp u k = s) :
    (readIdxEqFormula B T W R L stride sBits k t len addr).eval n env = true ↔
      addr.eval n env = readIdxAddr (t.eval n env + 1) (tmTapeFun M inp (t.eval n env) k) := by
  set f := tmTapeFun M inp (t.eval n env) k
  rw [readIdxAddr_eq_iff f (t.eval n env) (T.eval n env) (addr.eval n env) ht haddr]
  have hOne : ∀ j,
      (symAtFormula (B.relabel Fin.succ) (T.relabel Fin.succ) (W.relabel Fin.succ)
          (R.relabel Fin.succ) (L.relabel Fin.succ) stride sBits k (t.relabel Fin.succ)
          (.add (T.relabel Fin.succ) (.var 0)) .one).eval n (Fin.cons j env) = true ↔
      f j = .one := by
    intro j
    rw [eval_symAtFormula M inp n (Fin.cons j env) (B.relabel Fin.succ) (T.relabel Fin.succ)
        (W.relabel Fin.succ) (R.relabel Fin.succ) (L.relabel Fin.succ) stride sBits k
        (t.relabel Fin.succ) (.add (T.relabel Fin.succ) (.var 0)) .one
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hT1)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using le_of_lt ht)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hB)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hR)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hL)
        (by simpa [ArithTerm.eval_relabel, fin_cons_comp_succ] using hW)]
    simp only [ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ, Fin.cons_zero]
    rw [show ((T.eval n env + j : ℕ) : ℤ) - (T.eval n env : ℤ) = (j : ℤ) by omega]
  simp only [readIdxEqFormula, ArithFormula.eval_and, ArithFormula.eval_all, ArithFormula.eval_lt,
    ArithFormula.eval, ArithTerm.eval, ArithTerm.eval_relabel, fin_cons_comp_succ, Fin.cons_zero,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [← hlen]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases ha j hj with ⟨hbit, ho⟩ | ⟨hbit, ho⟩
      · exact ⟨fun _ ↦ (hOne j).mp ho, fun _ ↦ hbit⟩
      · constructor
        · intro ht'; rw [hbit] at ht'; cases ht'
        · intro hf
          have htrue := (hOne j).mpr hf
          rw [htrue] at ho; cases ho
    · exact hb j hj
  · rintro ⟨ha, hb⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hbit : (addr.eval n env).testBit j = true
      · left; exact ⟨hbit, (hOne j).mpr ((ha j hj).mp hbit)⟩
      · right
        have hbf : (addr.eval n env).testBit j = false := Bool.eq_false_iff.mpr hbit
        have hnf : ¬(symAtFormula _ _ _ _ _ _ _ _ _ _ .one).eval n (Fin.cons j env) = true :=
          fun h ↦ hbit ((ha j hj).mpr ((hOne j).mp h))
        exact ⟨hbf, Bool.eq_false_iff.mpr hnf⟩
    · exact hb j hj

end Papers.lipics_mfcs_2024_10
