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

public import «Papers».lipics_mfcs_2024_10.CircuitModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Quantified Arithmetic Formulas and Tile-Multiplication Reduction (`DlogtimePosFO`)

Translates arbitrary `FO(≤, +, ×, BIT)` formulas (`ArithFormula`) with polynomially bounded inputs
into positive bounded quantifier formulas over Dlogtime-decidable atomic predicates (`PosFO`), and
eliminates multiplication atoms `x * y = z` via `O(√M)`-tile summation (`MulTilePred`,
`DlogQuantFormula`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Bit-Width Polynomial Bounds -/

theorem add_two_lt_two_pow_binLen_add_two (n : ℕ) :
    n + 2 < 2 ^ (binLen n + 2) := by
  by_cases hn : n = 0
  · subst hn; decide
  · have h1 : n < 2 ^ binLen n := lt_two_pow_binLen n
    have h2 : 1 ≤ binLen n := Nat.succ_le_of_lt (binLen_pos_iff.mpr (Nat.pos_of_ne_zero hn))
    have h3 : 2 ≤ 2 ^ binLen n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ binLen n := Nat.pow_le_pow_right (by omega) h2
    rw [pow_add, show (2 ^ 2 : ℕ) = 4 by norm_num]
    omega

theorem pow_add_two_lt_two_pow (n K : ℕ) (hK : 1 ≤ K) :
    (n + 2) ^ K < 2 ^ (K * (binLen n + 2)) := by
  have hlt : n + 2 < 2 ^ (binLen n + 2) := add_two_lt_two_pow_binLen_add_two n
  induction K with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hlt
    · have ih' := ih (Nat.pos_of_ne_zero hk0)
      rw [pow_succ, Nat.succ_mul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ih' hlt

theorem two_pow_binLen_add_two_le_sq (n : ℕ) :
    2 ^ (binLen n + 2) ≤ (n + 2) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · have hge : 2 ^ (binLen n - 1) ≤ n := two_pow_pred_le_of_pos (Nat.pos_of_ne_zero hn)
    have h1 : 1 ≤ binLen n := Nat.succ_le_of_lt (binLen_pos_iff.mpr (Nat.pos_of_ne_zero hn))
    have h2 : 2 ^ (binLen n + 2) = 8 * 2 ^ (binLen n - 1) := by
      have heq : binLen n + 2 = (binLen n - 1) + 3 := by omega
      rw [heq, pow_add]; ring
    have h8 : 8 * n ≤ (n + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((n : ℤ) - 2)]
    omega

theorem two_pow_mult_le_pow (n m : ℕ) :
    2 ^ (m * (binLen n + 2)) ≤ (n + 2) ^ (2 * m) := by
  rw [mul_comm m (binLen n + 2), pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (two_pow_binLen_add_two_le_sq n) m

/-! ### Positive Flat Atomic Formulas (`PosAtom`, `PosFO`) -/

/-- Flat atomic predicates on variables `Fin arity` (plus `c` and `n`). -/
inductive PosAtom (arity : ℕ) : Type
  | eqVar (i j : Fin arity)
  | neVar (i j : Fin arity)
  | leVar (i j : Fin arity)
  | ltVar (i j : Fin arity)
  | bitVar (i j : Fin arity)
  | nbitVar (i j : Fin arity)
  | eqConst (i : Fin arity) (c : ℕ)
  | eqN (i : Fin arity)
  | addEq (i j k : Fin arity)
  | mulEq (i j k : Fin arity)
  deriving DecidableEq

namespace PosAtom

/-- Evaluate a `PosAtom` on `(n, env)`. -/
@[expose] def eval {arity : ℕ} (n : ℕ) (env : Fin arity → ℕ) : PosAtom arity → Bool
  | .eqVar i j => decide (env i = env j)
  | .neVar i j => decide (env i ≠ env j)
  | .leVar i j => decide (env i ≤ env j)
  | .ltVar i j => decide (env i < env j)
  | .bitVar i j => (env i).testBit (env j)
  | .nbitVar i j => !(env i).testBit (env j)
  | .eqConst i c => decide (env i = c)
  | .eqN i => decide (env i = n)
  | .addEq i j k => decide (env i + env j = env k)
  | .mulEq i j k => decide (env i * env j = env k)

/-- Relabel variables in a `PosAtom`. -/
@[expose] def relabel {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) : PosAtom a₁ → PosAtom a₂
  | .eqVar i j => .eqVar (ρ i) (ρ j)
  | .neVar i j => .neVar (ρ i) (ρ j)
  | .leVar i j => .leVar (ρ i) (ρ j)
  | .ltVar i j => .ltVar (ρ i) (ρ j)
  | .bitVar i j => .bitVar (ρ i) (ρ j)
  | .nbitVar i j => .nbitVar (ρ i) (ρ j)
  | .eqConst i c => .eqConst (ρ i) c
  | .eqN i => .eqN (ρ i)
  | .addEq i j k => .addEq (ρ i) (ρ j) (ρ k)
  | .mulEq i j k => .mulEq (ρ i) (ρ j) (ρ k)

@[simp] theorem eval_relabel {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) (n : ℕ) (env : Fin a₂ → ℕ)
    (a : PosAtom a₁) : (a.relabel ρ).eval n env = a.eval n (env ∘ ρ) := by
  cases a <;> rfl

end PosAtom

/-- Positive bounded quantifier formulas over `PosAtom`, where quantifiers range over
`< 2 ^ (bitsMult * (binLen n + 2))`. -/
inductive PosFO : ℕ → Type
  | atom {arity : ℕ} (a : PosAtom arity) : PosFO arity
  | falsum {arity : ℕ} : PosFO arity
  | verum {arity : ℕ} : PosFO arity
  | and {arity : ℕ} (φ ψ : PosFO arity) : PosFO arity
  | or {arity : ℕ} (φ ψ : PosFO arity) : PosFO arity
  | ex {arity : ℕ} (bitsMult : ℕ) (φ : PosFO (arity + 1)) : PosFO arity
  | all {arity : ℕ} (bitsMult : ℕ) (φ : PosFO (arity + 1)) : PosFO arity

namespace PosFO

/-- Evaluate a `PosFO` formula on `(n, env)`. -/
@[expose] def eval : ∀ {arity : ℕ}, ℕ → (Fin arity → ℕ) → PosFO arity → Bool
  | _, n, env, .atom a => a.eval n env
  | _, _, _, .falsum => false
  | _, _, _, .verum => true
  | _, n, env, .and φ ψ => φ.eval n env && ψ.eval n env
  | _, n, env, .or φ ψ => φ.eval n env || ψ.eval n env
  | _, n, env, .ex m φ =>
      decide (∃ x < 2 ^ (m * (binLen n + 2)), φ.eval n (Fin.cons x env) = true)
  | _, n, env, .all m φ =>
      decide (∀ x < 2 ^ (m * (binLen n + 2)), φ.eval n (Fin.cons x env) = true)

/-- Maximum `bitsMult` bound appearing anywhere in a `PosFO` formula. -/
@[expose] def maxMult : ∀ {arity : ℕ}, PosFO arity → ℕ
  | _, .atom _ => 0
  | _, .falsum => 0
  | _, .verum => 0
  | _, .and φ ψ => max φ.maxMult ψ.maxMult
  | _, .or φ ψ => max φ.maxMult ψ.maxMult
  | _, .ex m φ => max m φ.maxMult
  | _, .all m φ => max m φ.maxMult

/-- Relabel free variables of a `PosFO` formula. -/
@[expose] def relabel : ∀ {a₁ a₂ : ℕ}, (Fin a₁ → Fin a₂) → PosFO a₁ → PosFO a₂
  | _, _, ρ, .atom a => .atom (a.relabel ρ)
  | _, _, _, .falsum => .falsum
  | _, _, _, .verum => .verum
  | _, _, ρ, .and φ ψ => .and (φ.relabel ρ) (ψ.relabel ρ)
  | _, _, ρ, .or φ ψ => .or (φ.relabel ρ) (ψ.relabel ρ)
  | _, _, ρ, .ex m φ => .ex m (φ.relabel (Fin.cases 0 (fun i ↦ (ρ i).succ)))
  | _, _, ρ, .all m φ => .all m (φ.relabel (Fin.cases 0 (fun i ↦ (ρ i).succ)))

theorem maxMult_relabel : ∀ {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) (φ : PosFO a₁),
    (φ.relabel ρ).maxMult = φ.maxMult
  | _, _, _, .atom _ => rfl
  | _, _, _, .falsum => rfl
  | _, _, _, .verum => rfl
  | _, _, ρ, .and φ ψ => by simp [relabel, maxMult, maxMult_relabel ρ φ, maxMult_relabel ρ ψ]
  | _, _, ρ, .or φ ψ => by simp [relabel, maxMult, maxMult_relabel ρ φ, maxMult_relabel ρ ψ]
  | _, _, ρ, .ex _ φ => by simp [relabel, maxMult, maxMult_relabel _ φ]
  | _, _, ρ, .all _ φ => by simp [relabel, maxMult, maxMult_relabel _ φ]

theorem eval_relabel : ∀ {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) (n : ℕ) (env : Fin a₂ → ℕ)
    (φ : PosFO a₁), (φ.relabel ρ).eval n env = φ.eval n (env ∘ ρ)
  | _, _, ρ, n, env, .atom a => by simp [relabel, eval]
  | _, _, _, _, _, .falsum => rfl
  | _, _, _, _, _, .verum => rfl
  | _, _, ρ, n, env, .and φ ψ => by simp [relabel, eval, eval_relabel ρ n env φ,
      eval_relabel ρ n env ψ]
  | _, _, ρ, n, env, .or φ ψ => by simp [relabel, eval, eval_relabel ρ n env φ,
      eval_relabel ρ n env ψ]
  | _, _, ρ, n, env, .ex m φ => by
    simp only [relabel, eval, decide_eq_decide]
    constructor <;> rintro ⟨x, hx, h⟩ <;> refine ⟨x, hx, ?_⟩
    · rw [eval_relabel] at h
      convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
    · rw [eval_relabel]
      convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
  | _, _, ρ, n, env, .all m φ => by
    simp only [relabel, eval, decide_eq_decide]
    constructor <;> intro h x hx
    · have h' := h x hx; rw [eval_relabel] at h'
      convert h' using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
    · have h' := h x hx; rw [eval_relabel]
      convert h' using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i

end PosFO

/-! ### Compiling `ArithTerm` and `ArithFormula` into `PosFO` -/

/-- Polynomial degree bound `D` for an `ArithTerm` when all free variables are `< (n + 2)^D`. -/
@[expose] def termDeg {arity : ℕ} (D : ℕ) : ArithTerm arity → ℕ
  | .var _ => max 1 D
  | .const c => max 1 c
  | .nParam => 1
  | .add a b => max (termDeg D a) (termDeg D b) + 1
  | .mul a b => termDeg D a + termDeg D b

theorem termDeg_pos {arity : ℕ} (D : ℕ) : ∀ t : ArithTerm arity, 1 ≤ termDeg D t
  | .var _ => le_max_left 1 D
  | .const c => le_max_left 1 c
  | .nParam => le_rfl
  | .add _ _ => Nat.le_add_left 1 _
  | .mul a _ => le_trans (termDeg_pos D a) (Nat.le_add_right _ _)

theorem eval_lt_pow_termDeg {arity : ℕ} (D n : ℕ) (env : Fin arity → ℕ)
    (henv : ∀ i, env i < (n + 2) ^ D) :
    ∀ t : ArithTerm arity, t.eval n env < (n + 2) ^ (termDeg D t)
  | .var i => lt_of_lt_of_le (henv i) (Nat.pow_le_pow_right (by omega) (le_max_right 1 D))
  | .const c => by
    have h2 : 2 ≤ n + 2 := by omega
    calc c < 2 ^ c := Nat.lt_two_pow_self
      _ ≤ (n + 2) ^ c := Nat.pow_le_pow_left h2 c
      _ ≤ (n + 2) ^ (max 1 c) := Nat.pow_le_pow_right (by omega) (le_max_right 1 c)
  | .nParam => by dsimp [ArithTerm.eval, termDeg]; rw [pow_one]; omega
  | .add a b => by
    have ha := eval_lt_pow_termDeg D n env henv a
    have hb := eval_lt_pow_termDeg D n env henv b
    dsimp only [ArithTerm.eval, termDeg]
    have hpos : 2 ≤ n + 2 := by omega
    have ha' : a.eval n env < (n + 2) ^ max (termDeg D a) (termDeg D b) :=
      lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hb' : b.eval n env < (n + 2) ^ max (termDeg D a) (termDeg D b) :=
      lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    rw [pow_succ]
    nlinarith
  | .mul a b => by
    have ha := eval_lt_pow_termDeg D n env henv a
    have hb := eval_lt_pow_termDeg D n env henv b
    dsimp only [ArithTerm.eval, termDeg]
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb

private theorem fin_cons_one {n : ℕ} (a b : ℕ) (f : Fin n → ℕ) :
    Fin.cons (α := fun _ ↦ ℕ) a (Fin.cons (α := fun _ ↦ ℕ) b f) 1 = b := by
  have h1 : (1 : Fin (n + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h1]; rfl

private theorem fin_cons_two {n : ℕ} (a b c : ℕ) (f : Fin n → ℕ) :
    Fin.cons (α := fun _ ↦ ℕ) a (Fin.cons (α := fun _ ↦ ℕ) b
      (Fin.cons (α := fun _ ↦ ℕ) c f)) 2 = c := by
  have h2 : (2 : Fin (n + 3)) = Fin.succ (Fin.succ 0) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h2]; rfl

private theorem fin_cons_three {n : ℕ} (a b c d : ℕ) (f : Fin n → ℕ) :
    Fin.cons (α := fun _ ↦ ℕ) a (Fin.cons (α := fun _ ↦ ℕ) b
      (Fin.cons (α := fun _ ↦ ℕ) c (Fin.cons (α := fun _ ↦ ℕ) d f))) 3 = d := by
  have h3 : (3 : Fin (n + 4)) = Fin.succ (Fin.succ (Fin.succ 0)) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h3]; rfl

private theorem fin_cons_lt {arity B : ℕ} {env : Fin arity → ℕ} {x : ℕ}
    (hx : x < B) (henv : ∀ i, env i < B) :
    ∀ i, Fin.cons (α := fun _ ↦ ℕ) x env i < B := by
  intro i
  refine Fin.cases (motive := fun i ↦ Fin.cons (α := fun _ ↦ ℕ) x env i < B) hx henv i

/-- `compileTerm D t` is a `PosFO (arity + 1)` formula asserting `var 0 = t.eval n (env ∘ succ)`.
-/
@[expose] def compileTerm {arity : ℕ} (D : ℕ) : ArithTerm arity → PosFO (arity + 1)
  | .var i => .atom (.eqVar 0 i.succ)
  | .const c => .atom (.eqConst 0 c)
  | .nParam => .atom (.eqN 0)
  | .add a b =>
      .ex (termDeg D a)
        (.ex (termDeg D b)
          (.and ((compileTerm D a).relabel (fun i ↦ Fin.cases 1 (fun j ↦ j.succ.succ.succ) i))
            (.and ((compileTerm D b).relabel (fun i ↦ Fin.cases 0 (fun j ↦ j.succ.succ.succ) i))
              (.atom (.addEq 1 0 2)))))
  | .mul a b =>
      .ex (termDeg D a)
        (.ex (termDeg D b)
          (.and ((compileTerm D a).relabel (fun i ↦ Fin.cases 1 (fun j ↦ j.succ.succ.succ) i))
            (.and ((compileTerm D b).relabel (fun i ↦ Fin.cases 0 (fun j ↦ j.succ.succ.succ) i))
              (.atom (.mulEq 1 0 2)))))

theorem compileTerm_eval {arity : ℕ} (D n : ℕ) (env : Fin arity → ℕ)
    (henv : ∀ i, env i < (n + 2) ^ D) :
    ∀ (t : ArithTerm arity) (v : ℕ),
      (compileTerm D t).eval n (Fin.cons v env) = decide (v = t.eval n env)
  | .var i, v => rfl
  | .const c, v => rfl
  | .nParam, v => rfl
  | .add a b, v => by
    have haLt : a.eval n env < 2 ^ (termDeg D a * (binLen n + 2)) :=
      lt_trans (eval_lt_pow_termDeg D n env henv a) (pow_add_two_lt_two_pow n _ (termDeg_pos D a))
    have hbLt : b.eval n env < 2 ^ (termDeg D b * (binLen n + 2)) :=
      lt_trans (eval_lt_pow_termDeg D n env henv b) (pow_add_two_lt_two_pow n _ (termDeg_pos D b))
    simp only [compileTerm, PosFO.eval, Bool.and_eq_true, decide_eq_true_eq, decide_eq_decide]
    constructor
    · rintro ⟨va, _, vb, _, hca, hcb, hadd⟩
      rw [PosFO.eval_relabel] at hca hcb
      have hca' : (compileTerm D a).eval n (Fin.cons va env) = true := by
        convert hca using 2; funext i; refine Fin.cases (fin_cons_one _ _ _).symm (fun j ↦ rfl) i
      have hcb' : (compileTerm D b).eval n (Fin.cons vb env) = true := by
        convert hcb using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      rw [compileTerm_eval D n env henv a va] at hca'
      rw [compileTerm_eval D n env henv b vb] at hcb'
      simp only [decide_eq_true_eq] at hca' hcb'
      dsimp only [PosAtom.eval] at hadd
      rw [fin_cons_one, Fin.cons_zero, fin_cons_two] at hadd
      simp only [decide_eq_true_eq] at hadd
      dsimp only [ArithTerm.eval]; omega
    · intro hv
      refine ⟨a.eval n env, haLt, b.eval n env, hbLt, ?_, ?_, ?_⟩
      · rw [PosFO.eval_relabel]
        have h := compileTerm_eval D n env henv a (a.eval n env)
        simp only [decide_true] at h
        convert h using 2; funext i
        refine Fin.cases (by dsimp; rw [fin_cons_one]; rfl) (fun j ↦ rfl) i
      · rw [PosFO.eval_relabel]
        have h := compileTerm_eval D n env henv b (b.eval n env)
        simp only [decide_true] at h
        convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      · dsimp only [PosAtom.eval]
        rw [fin_cons_one, Fin.cons_zero, fin_cons_two]
        simp only [decide_eq_true_eq]
        exact hv.symm
  | .mul a b, v => by
    have haLt : a.eval n env < 2 ^ (termDeg D a * (binLen n + 2)) :=
      lt_trans (eval_lt_pow_termDeg D n env henv a) (pow_add_two_lt_two_pow n _ (termDeg_pos D a))
    have hbLt : b.eval n env < 2 ^ (termDeg D b * (binLen n + 2)) :=
      lt_trans (eval_lt_pow_termDeg D n env henv b) (pow_add_two_lt_two_pow n _ (termDeg_pos D b))
    simp only [compileTerm, PosFO.eval, Bool.and_eq_true, decide_eq_true_eq, decide_eq_decide]
    constructor
    · rintro ⟨va, _, vb, _, hca, hcb, hmul⟩
      rw [PosFO.eval_relabel] at hca hcb
      have hca' : (compileTerm D a).eval n (Fin.cons va env) = true := by
        convert hca using 2; funext i; refine Fin.cases (fin_cons_one _ _ _).symm (fun j ↦ rfl) i
      have hcb' : (compileTerm D b).eval n (Fin.cons vb env) = true := by
        convert hcb using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      rw [compileTerm_eval D n env henv a va] at hca'
      rw [compileTerm_eval D n env henv b vb] at hcb'
      simp only [decide_eq_true_eq] at hca' hcb'
      dsimp only [PosAtom.eval] at hmul
      rw [fin_cons_one, Fin.cons_zero, fin_cons_two] at hmul
      simp only [decide_eq_true_eq] at hmul
      dsimp only [ArithTerm.eval]; subst hca' hcb'; exact hmul.symm
    · intro hv
      refine ⟨a.eval n env, haLt, b.eval n env, hbLt, ?_, ?_, ?_⟩
      · rw [PosFO.eval_relabel]
        have h := compileTerm_eval D n env henv a (a.eval n env)
        simp only [decide_true] at h
        convert h using 2; funext i
        refine Fin.cases (by dsimp; rw [fin_cons_one]; rfl) (fun j ↦ rfl) i
      · rw [PosFO.eval_relabel]
        have h := compileTerm_eval D n env henv b (b.eval n env)
        simp only [decide_true] at h
        convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      · dsimp only [PosAtom.eval]
        rw [fin_cons_one, Fin.cons_zero, fin_cons_two]
        simp only [decide_eq_true_eq]
        exact hv.symm

/-- Binary comparison helper combining two compiled `ArithTerm`s with a `PosAtom` on `(1, 0)`. -/
@[expose] def compileBinTerms {arity : ℕ} (D : ℕ) (a b : ArithTerm arity)
    (rel : PosAtom (arity + 2)) : PosFO arity :=
  .ex (termDeg D a)
    (.ex (termDeg D b)
      (.and ((compileTerm D a).relabel (fun i ↦ Fin.cases 1 (fun j ↦ j.succ.succ) i))
        (.and ((compileTerm D b).relabel (fun i ↦ Fin.cases 0 (fun j ↦ j.succ.succ) i))
          (.atom rel))))

theorem compileBinTerms_eval {arity : ℕ} (D n : ℕ) (env : Fin arity → ℕ)
    (henv : ∀ i, env i < (n + 2) ^ D) (a b : ArithTerm arity)
    (rel : PosAtom (arity + 2)) :
    (compileBinTerms D a b rel).eval n env =
      rel.eval n (Fin.cons (b.eval n env) (Fin.cons (a.eval n env) env)) := by
  have haLt : a.eval n env < 2 ^ (termDeg D a * (binLen n + 2)) :=
    lt_trans (eval_lt_pow_termDeg D n env henv a) (pow_add_two_lt_two_pow n _ (termDeg_pos D a))
  have hbLt : b.eval n env < 2 ^ (termDeg D b * (binLen n + 2)) :=
    lt_trans (eval_lt_pow_termDeg D n env henv b) (pow_add_two_lt_two_pow n _ (termDeg_pos D b))
  dsimp only [compileBinTerms, PosFO.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨va, _, vb, _, hca, hcb, hr⟩
    rw [PosFO.eval_relabel] at hca hcb
    have hca' : (compileTerm D a).eval n (Fin.cons va env) = true := by
      convert hca using 2; funext i; refine Fin.cases (fin_cons_one _ _ _).symm (fun j ↦ rfl) i
    have hcb' : (compileTerm D b).eval n (Fin.cons vb env) = true := by
      convert hcb using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
    rw [compileTerm_eval D n env henv a va] at hca'
    rw [compileTerm_eval D n env henv b vb] at hcb'
    simp only [decide_eq_true_eq] at hca' hcb'
    subst hca' hcb'; exact hr
  · intro hr
    refine ⟨a.eval n env, haLt, b.eval n env, hbLt, ?_, ?_, hr⟩
    · rw [PosFO.eval_relabel]
      have h := compileTerm_eval D n env henv a (a.eval n env)
      simp only [decide_true] at h
      convert h using 2; funext i
      refine Fin.cases (by dsimp; rw [fin_cons_one]; rfl) (fun j ↦ rfl) i
    · rw [PosFO.eval_relabel]
      have h := compileTerm_eval D n env henv b (b.eval n env)
      simp only [decide_true] at h
      convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i

/-- Compile any `ArithFormula arity` with polarity `pol` into `PosFO arity`. -/
@[expose] def compileFormula : ∀ {arity : ℕ}, ℕ → Bool → ArithFormula arity → PosFO arity
  | _, _, true, .falsum => .falsum
  | _, _, false, .falsum => .verum
  | _, D, true, .eq a b => compileBinTerms D a b (.eqVar 1 0)
  | _, D, false, .eq a b => compileBinTerms D a b (.neVar 1 0)
  | _, D, true, .le a b => compileBinTerms D a b (.leVar 1 0)
  | _, D, false, .le a b => compileBinTerms D a b (.ltVar 0 1)
  | _, D, true, .bit a b => compileBinTerms D a b (.bitVar 1 0)
  | _, D, false, .bit a b => compileBinTerms D a b (.nbitVar 1 0)
  | _, D, pol, .not φ => compileFormula D (!pol) φ
  | _, D, true, .or φ ψ => .or (compileFormula D true φ) (compileFormula D true ψ)
  | _, D, false, .or φ ψ => .and (compileFormula D false φ) (compileFormula D false ψ)
  | _, D, true, .ex bound φ =>
      let Db := termDeg D bound
      let D' := max D Db
      .ex Db
        (.and ((compileTerm D bound).relabel (fun i ↦ Fin.cases 0 (fun j ↦ j.succ) i))
          (.ex Db
            (.and (.atom (.ltVar 0 1))
              ((compileFormula D' true φ).relabel (fun i ↦ Fin.cases 0 (fun j ↦ j.succ.succ) i)))))
  | _, D, false, .ex bound φ =>
      let Db := termDeg D bound
      let D' := max D Db
      .ex Db
        (.and ((compileTerm D bound).relabel (fun i ↦ Fin.cases 0 (fun j ↦ j.succ) i))
          (.all Db
            (.or (.atom (.leVar 1 0))
              ((compileFormula D' false φ).relabel
                (fun i ↦ Fin.cases 0 (fun j ↦ j.succ.succ) i)))))

theorem compileFormula_eval : ∀ {arity : ℕ} (D n : ℕ) (env : Fin arity → ℕ),
    (∀ i, env i < (n + 2) ^ D) → ∀ (pol : Bool) (φ : ArithFormula arity),
    (compileFormula D pol φ).eval n env = if pol then φ.eval n env else !φ.eval n env
  | _, _, _, _, _, true, .falsum => rfl
  | _, _, _, _, _, false, .falsum => rfl
  | _, D, n, env, henv, true, .eq a b => by
    dsimp only [compileFormula]
    rw [compileBinTerms_eval D n env henv a b (.eqVar 1 0)]
    simp [PosAtom.eval, ArithFormula.eval]
  | _, D, n, env, henv, false, .eq a b => by
    dsimp only [compileFormula]
    rw [compileBinTerms_eval D n env henv a b (.neVar 1 0)]
    simp [PosAtom.eval, ArithFormula.eval]
  | _, D, n, env, henv, true, .le a b => by
    dsimp only [compileFormula]
    rw [compileBinTerms_eval D n env henv a b (.leVar 1 0)]
    simp [PosAtom.eval, ArithFormula.eval]
  | _, D, n, env, henv, false, .le a b => by
    dsimp only [compileFormula]
    rw [compileBinTerms_eval D n env henv a b (.ltVar 0 1)]
    simp only [PosAtom.eval, Fin.cons_zero, fin_cons_one, ArithFormula.eval]
    by_cases h : a.eval n env ≤ b.eval n env <;> simp [h, Nat.not_lt_of_ge, Nat.lt_of_not_ge]
  | _, D, n, env, henv, true, .bit a b => by
    dsimp only [compileFormula]
    rw [compileBinTerms_eval D n env henv a b (.bitVar 1 0)]
    simp [PosAtom.eval, ArithFormula.eval]
  | _, D, n, env, henv, false, .bit a b => by
    dsimp only [compileFormula]
    rw [compileBinTerms_eval D n env henv a b (.nbitVar 1 0)]
    simp [PosAtom.eval, ArithFormula.eval]
  | _, D, n, env, henv, pol, .not φ => by
    cases pol
    · simp [compileFormula, compileFormula_eval D n env henv true φ, ArithFormula.eval]
    · simp [compileFormula, compileFormula_eval D n env henv false φ, ArithFormula.eval]
  | _, D, n, env, henv, true, .or φ ψ => by
    simp [compileFormula, PosFO.eval, compileFormula_eval D n env henv true φ,
      compileFormula_eval D n env henv true ψ, ArithFormula.eval]
  | _, D, n, env, henv, false, .or φ ψ => by
    simp [compileFormula, PosFO.eval, compileFormula_eval D n env henv false φ,
      compileFormula_eval D n env henv false ψ, ArithFormula.eval]
  | _, D, n, env, henv, true, .ex bound φ => by
    let Db := termDeg D bound
    let D' := max D Db
    have hbPow : bound.eval n env < (n + 2) ^ Db := eval_lt_pow_termDeg D n env henv bound
    have hbBin : bound.eval n env < 2 ^ (Db * (binLen n + 2)) :=
      lt_trans hbPow (pow_add_two_lt_two_pow n Db (termDeg_pos D bound))
    dsimp only [compileFormula]
    apply Bool.eq_iff_iff.mpr
    simp only [PosFO.eval, Bool.and_eq_true, decide_eq_true_eq, ArithFormula.eval, ite_true]
    constructor
    · rintro ⟨bv, _, hcb, x, _, hlt, hφ⟩
      rw [PosFO.eval_relabel] at hcb hφ
      have hcb' : (compileTerm D bound).eval n (Fin.cons bv env) = true := by
        convert hcb using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      rw [compileTerm_eval D n env henv bound bv] at hcb'
      simp only [decide_eq_true_eq] at hcb'
      dsimp only [PosAtom.eval] at hlt
      rw [Fin.cons_zero, fin_cons_one] at hlt
      simp only [decide_eq_true_eq] at hlt
      have hxPow : x < (n + 2) ^ D' := by
        have hxb : x < (n + 2) ^ Db := lt_trans (hcb' ▸ hlt) hbPow
        exact lt_of_lt_of_le hxb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have henv' := @fin_cons_lt _ ((n + 2) ^ D') env x hxPow
        (fun j ↦ lt_of_lt_of_le (henv j) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      have hφ' : (compileFormula D' true φ).eval n (Fin.cons x env) = true := by
        convert hφ using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      rw [compileFormula_eval D' n (Fin.cons x env) henv' true φ] at hφ'
      simp only [ite_true] at hφ'
      exact ⟨x, hcb' ▸ hlt, hφ'⟩
    · rintro ⟨x, hx, hφ⟩
      have hxPow : x < (n + 2) ^ D' := by
        have hxb : x < (n + 2) ^ Db := lt_trans hx hbPow
        exact lt_of_lt_of_le hxb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have hxBin : x < 2 ^ (Db * (binLen n + 2)) := lt_trans hx hbBin
      have henv' := @fin_cons_lt _ ((n + 2) ^ D') env x hxPow
        (fun j ↦ lt_of_lt_of_le (henv j) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      refine ⟨bound.eval n env, hbBin, ?_, x, hxBin, ?_, ?_⟩
      · rw [PosFO.eval_relabel]
        have h := compileTerm_eval D n env henv bound (bound.eval n env)
        simp only [decide_true] at h
        convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      · dsimp only [PosAtom.eval]; rw [Fin.cons_zero, fin_cons_one]
        exact decide_eq_true hx
      · rw [PosFO.eval_relabel]
        have h := compileFormula_eval D' n (Fin.cons x env) henv' true φ
        simp only [hφ, ite_true] at h
        convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
  | _, D, n, env, henv, false, .ex bound φ => by
    let Db := termDeg D bound
    let D' := max D Db
    have hbPow : bound.eval n env < (n + 2) ^ Db := eval_lt_pow_termDeg D n env henv bound
    have hbBin : bound.eval n env < 2 ^ (Db * (binLen n + 2)) :=
      lt_trans hbPow (pow_add_two_lt_two_pow n Db (termDeg_pos D bound))
    dsimp only [compileFormula]
    apply Bool.eq_iff_iff.mpr
    simp only [PosFO.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      ArithFormula.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨bv, _, hcb, hall⟩
      rw [PosFO.eval_relabel] at hcb
      have hcb' : (compileTerm D bound).eval n (Fin.cons bv env) = true := by
        convert hcb using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      rw [compileTerm_eval D n env henv bound bv] at hcb'
      simp only [decide_eq_true_eq] at hcb'
      rintro ⟨x, hx, hφ_true⟩
      have hxBin : x < 2 ^ (Db * (binLen n + 2)) := lt_trans (hcb'.symm ▸ hx) hbBin
      rcases hall x hxBin with hle | hφ
      · dsimp only [PosAtom.eval] at hle
        rw [fin_cons_one, Fin.cons_zero] at hle
        simp only [decide_eq_true_eq] at hle
        omega
      · rw [PosFO.eval_relabel] at hφ
        have hxPow : x < (n + 2) ^ D' := by
          have hxb : x < (n + 2) ^ Db := lt_trans hx hbPow
          exact lt_of_lt_of_le hxb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        have henv' := @fin_cons_lt _ ((n + 2) ^ D') env x hxPow
          (fun j ↦ lt_of_lt_of_le (henv j) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
        have hφ' : (compileFormula D' false φ).eval n (Fin.cons x env) = true := by
          convert hφ using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
        rw [compileFormula_eval D' n (Fin.cons x env) henv' false φ] at hφ'
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hφ'
        rw [hφ_true] at hφ'; exact Bool.false_ne_true hφ'.symm
    · intro hall
      refine ⟨bound.eval n env, hbBin, ?_, fun x _ ↦ ?_⟩
      · rw [PosFO.eval_relabel]
        have h := compileTerm_eval D n env henv bound (bound.eval n env)
        simp only [decide_true] at h
        convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i
      · by_cases hle : bound.eval n env ≤ x
        · left; dsimp only [PosAtom.eval]; rw [fin_cons_one, Fin.cons_zero]
          exact decide_eq_true hle
        · right
          have hx : x < bound.eval n env := Nat.lt_of_not_le hle
          have hxPow : x < (n + 2) ^ D' := by
            have hxb : x < (n + 2) ^ Db := lt_trans hx hbPow
            exact lt_of_lt_of_le hxb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
          have henv' := @fin_cons_lt _ ((n + 2) ^ D') env x hxPow
            (fun j ↦ lt_of_lt_of_le (henv j)
              (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
          rw [PosFO.eval_relabel]
          have h := compileFormula_eval D' n (Fin.cons x env) henv' false φ
          have hfalse : φ.eval n (Fin.cons x env) = false :=
            Bool.eq_false_iff.mpr (fun ht ↦ hall ⟨x, hx, ht⟩)
          simp only [Bool.false_eq_true, ↓reduceIte, hfalse, Bool.not_false] at h
          convert h using 2; funext i; refine Fin.cases rfl (fun j ↦ rfl) i

/-! ### Tile-Multiplication Equivalence (`MulTilePred`) -/

/-- Extract the `idx`-th `width`-bit chunk of `val`. -/
@[expose] def binChunk (val width idx : ℕ) : ℕ :=
  (val / 2 ^ (idx * width)) % 2 ^ width

theorem binChunk_lt (val width idx : ℕ) : binChunk val width idx < 2 ^ width :=
  Nat.mod_lt _ (Nat.two_pow_pos width)

private theorem sum_binChunk_eq (val width r : ℕ) (hval : val < 2 ^ (r * width)) :
    ∑ i ∈ Finset.range r, binChunk val width i * 2 ^ (i * width) = val := by
  induction r generalizing val with
  | zero =>
    simp only [Nat.zero_mul, pow_zero] at hval
    simp [show val = 0 by omega]
  | succ r ih =>
    have hsplit : (r + 1) * width = width + r * width := by ring
    rw [Finset.sum_range_succ]
    have hdiv : val / 2 ^ (r * width) < 2 ^ width := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, ← hsplit]
      exact hval
    have hmod : val % 2 ^ (r * width) < 2 ^ (r * width) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hih := ih (val % 2 ^ (r * width)) hmod
    have hcongr : ∑ i ∈ Finset.range r, binChunk (val % 2 ^ (r * width)) width i * 2 ^ (i * width) =
        ∑ i ∈ Finset.range r, binChunk val width i * 2 ^ (i * width) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hsub : ∃ d, r * width = i * width + width + d := by
        refine ⟨(r - i - 1) * width, ?_⟩
        have : r = i + 1 + (r - i - 1) := by omega
        calc r * width = (i + 1 + (r - i - 1)) * width := by rw [← this]
          _ = i * width + width + (r - i - 1) * width := by ring
      rcases hsub with ⟨d, hd⟩
      dsimp only [binChunk]
      have hdivmod : (val % 2 ^ (r * width)) / 2 ^ (i * width) % 2 ^ width =
          (val / 2 ^ (i * width)) % 2 ^ width := by
        rw [hd, pow_add, pow_add, mul_assoc (2 ^ (i * width)),
          Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      rw [hdivmod]
    rw [hcongr] at hih
    have hlast : binChunk val width r = val / 2 ^ (r * width) := by
      dsimp only [binChunk]; exact Nat.mod_eq_of_lt hdiv
    rw [hih, hlast]
    have := Nat.div_add_mod val (2 ^ (r * width))
    linarith

private theorem binChunk_sum_pack (f : ℕ → ℕ) (w N : ℕ) (hf : ∀ j < N, f j < 2 ^ w) :
    ∀ k < N, binChunk (∑ j ∈ Finset.range N, f j * 2 ^ (j * w)) w k = f k := by
  intro k hk
  let S := ∑ j ∈ Finset.range N, f j * 2 ^ (j * w)
  have hsplit : S = (∑ j ∈ Finset.range k, f j * 2 ^ (j * w)) +
      f k * 2 ^ (k * w) +
      ∑ j ∈ Finset.Ico (k + 1) N, f j * 2 ^ (j * w) := by
    have h1 : Finset.range N = Finset.range (k + 1) ∪ Finset.Ico (k + 1) N := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    dsimp only [S]
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range k, f j * 2 ^ (j * w) < 2 ^ (k * w) := by
    clear hsplit S
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < N := by omega
      have ih' := ih hk'
      rw [Finset.sum_range_succ, Nat.succ_mul, pow_add]
      have hfk := hf k hk'
      calc ∑ j ∈ Finset.range k, f j * 2 ^ (j * w) + f k * 2 ^ (k * w)
          < 2 ^ (k * w) + f k * 2 ^ (k * w) := by omega
        _ = (f k + 1) * 2 ^ (k * w) := by ring
        _ ≤ 2 ^ w * 2 ^ (k * w) := Nat.mul_le_mul_right _ hfk
        _ = 2 ^ (k * w) * 2 ^ w := mul_comm _ _
  have hhigh : 2 ^ ((k + 1) * w) ∣ ∑ j ∈ Finset.Ico (k + 1) N, f j * 2 ^ (j * w) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj' : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow : 2 ^ ((k + 1) * w) ∣ 2 ^ (j * w) :=
      Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right w hj')
    exact dvd_mul_of_dvd_right hpow _
  rcases hhigh with ⟨Q, hQ⟩
  have hS : S = (∑ j ∈ Finset.range k, f j * 2 ^ (j * w)) +
      (f k + Q * 2 ^ w) * 2 ^ (k * w) := by
    rw [hsplit, hQ, Nat.succ_mul, pow_add]; ring
  dsimp only [binChunk]
  change (S / 2 ^ (k * w)) % 2 ^ w = f k
  rw [hS, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k hk)]

/-- Tile-multiplication verification predicate for `(M, x, y, z, W, k, P, i)`. -/
@[expose] def MulTilePred (M x y z W k P i : ℕ) : Prop :=
  let b := max 1 (Nat.sqrt M)
  let r := b + 2
  let Sk := binChunk W (4 * b) k
  let ck := binChunk W (4 * b) (2 * r + k)
  let ck1 := binChunk W (4 * b) (2 * r + k + 1)
  let c0 := binChunk W (4 * b) (2 * r)
  let c2r := binChunk W (4 * b) (4 * r)
  let zk := if k < r then binChunk z b k else 0
  let P0 := binChunk P (4 * b) 0
  let Pr := binChunk P (4 * b) r
  let Pi := binChunk P (4 * b) i
  let Pi1 := binChunk P (4 * b) (i + 1)
  let term := if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0
  c0 = 0 ∧ c2r = 0 ∧ ck + Sk = zk + ck1 * 2 ^ b ∧ P0 = 0 ∧ Pr = Sk ∧ Pi1 = Pi + term

private theorem r_mul_b_ge (M : ℕ) : M ≤ (max 1 (Nat.sqrt M) + 2) * max 1 (Nat.sqrt M) := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hge1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hM)
    have hb : max 1 (Nat.sqrt M) = Nat.sqrt M := max_eq_right hge1
    rw [hb]
    have hlt := Nat.lt_succ_sqrt M
    nlinarith

private theorem b_add_two_mul_lt_two_pow_four_b (b : ℕ) (hb : 1 ≤ b) :
    (b + 2) * 2 ^ (2 * b) < 2 ^ (4 * b) := by
  have h1 : b + 2 < 2 ^ (2 * b) := by
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_ne b 0 with rfl | hb0
      · decide
      · have ih' := ih (Nat.pos_of_ne_zero hb0)
        rw [Nat.mul_succ, pow_add]; omega
  rw [show 4 * b = 2 * b + 2 * b by omega, pow_add]
  exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)

private theorem mul_eq_iff_tile_witness {M x y z : ℕ} (hM : 2 ≤ M)
    (hx : x < 2 ^ M) (hy : y < 2 ^ M) (hz : z < 2 ^ M) :
    let b := max 1 (Nat.sqrt M)
    let r := b + 2
    x * y = z ↔
      ∃ W < 2 ^ (52 * M), ∀ k < 2 * r, ∃ P < 2 ^ (16 * M), ∀ i < r,
        MulTilePred M x y z W k P i := by
  intro b r
  have hb1 : 1 ≤ b := le_max_left 1 _
  have hbsq : b * b ≤ M := by
    have h1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.mpr (by omega)
    have hb : b = Nat.sqrt M := max_eq_right h1
    rw [hb]; exact Nat.sqrt_le M
  have hbM : b ≤ M := le_trans (Nat.le_mul_of_pos_left b hb1) hbsq
  have hMrb : M ≤ r * b := r_mul_b_ge M
  have hx' : x < 2 ^ (r * b) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hMrb)
  have hy' : y < 2 ^ (r * b) := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hMrb)
  have hz' : z < 2 ^ (r * b) := lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hMrb)
  have hWbits : (4 * r + 1) * (4 * b) ≤ 52 * M := by
    dsimp only [r]; nlinarith
  have hPbits : (r + 1) * (4 * b) ≤ 16 * M := by
    dsimp only [r]; nlinarith
  have hSbound : ∀ k, ∑ i ∈ Finset.range r,
      (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0) < 2 ^ (4 * b) := by
    intro k
    calc ∑ i ∈ Finset.range r,
          (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0)
        ≤ ∑ _i ∈ Finset.range r, (2 ^ (2 * b) - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · have h1 : binChunk x b i < 2 ^ b := binChunk_lt x b i
            have h2 : binChunk y b (k - i) < 2 ^ b := binChunk_lt y b (k - i)
            have hp : binChunk x b i * binChunk y b (k - i) < 2 ^ (2 * b) := by
              rw [show 2 * b = b + b by omega, pow_add]
              exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
            omega
          · omega
      _ = r * (2 ^ (2 * b) - 1) := by simp
      _ ≤ r * 2 ^ (2 * b) := Nat.mul_le_mul_left r (Nat.sub_le _ _)
      _ < 2 ^ (4 * b) := b_add_two_mul_lt_two_pow_four_b b hb1
  have hprod_sum :
      x * y = ∑ k ∈ Finset.range (2 * r),
        (∑ i ∈ Finset.range r,
          (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0)) *
        2 ^ (k * b) := by
    have hxsum := sum_binChunk_eq x b r hx'
    have hysum := sum_binChunk_eq y b r hy'
    conv_lhs => rw [← hxsum, ← hysum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ i j, binChunk x b i * 2 ^ (i * b) * (binChunk y b j * 2 ^ (j * b)) =
        (binChunk x b i * binChunk y b j) * 2 ^ ((i + j) * b) := fun i j ↦ by
      rw [show (i + j) * b = i * b + j * b by ring, pow_add]; ring
    simp_rw [hterm]
    have hswap :
        ∑ k ∈ Finset.range (2 * r),
          (∑ i ∈ Finset.range r,
            (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0)) *
          2 ^ (k * b) =
        ∑ i ∈ Finset.range r, ∑ k ∈ Finset.range (2 * r),
          (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0) *
          2 ^ (k * b) := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i < r := Finset.mem_range.mp hi
    simp_rw [ite_mul, zero_mul]
    conv_rhs => rw [← Finset.sum_filter]
    have hfilt : (Finset.range (2 * r)).filter (fun k ↦ i ≤ k ∧ k - i < r) =
        (Finset.range r).image (fun j ↦ i + j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hik, hki⟩; exact ⟨k - i, hki, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega, by omega⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel_left]
  constructor
  · intro hxyz
    let S : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range r,
      (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0)
    let Z : ℕ → ℕ := fun k ↦ if k < r then binChunk z b k else 0
    let C : ℕ → ℕ := Nat.rec 0 (fun k c ↦ (c + S k) / 2 ^ b)
    have hsum_Z : ∑ k ∈ Finset.range (2 * r), Z k * 2 ^ (k * b) = z := by
      have hsub : Finset.range r ⊆ Finset.range (2 * r) := Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff hsub]
      have hrest : ∑ k ∈ Finset.range (2 * r) \ Finset.range r, Z k * 2 ^ (k * b) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := (Finset.mem_sdiff.mp hk).2
        simp only [Finset.mem_range] at hk'
        simp [Z, hk']
      rw [hrest, zero_add]
      have h1 : ∑ k ∈ Finset.range r, Z k * 2 ^ (k * b) =
          ∑ k ∈ Finset.range r, binChunk z b k * 2 ^ (k * b) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Z, Finset.mem_range.mp hk]
      rw [h1, sum_binChunk_eq z b r hz']
    have hC_eq : ∀ k ≤ 2 * r,
        ∑ j ∈ Finset.range k, S j * 2 ^ (j * b) =
          ∑ j ∈ Finset.range k, Z j * 2 ^ (j * b) + C k * 2 ^ (k * b) ∧
        (k < 2 * r → (C k + S k) % 2 ^ b = Z k) := by
      intro k hk
      have hprefix : ∀ m ≤ 2 * r,
          ∑ j ∈ Finset.range m, S j * 2 ^ (j * b) =
            ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) + C m * 2 ^ (m * b) ∧
          (∀ j < m, C j + S j = Z j + C (j + 1) * 2 ^ b) := by
        intro m hm
        induction m with
        | zero => simp [C]
        | succ m ih =>
          rcases ih (by omega) with ⟨ih_sum, ih_step⟩
          have hrem : (∑ j ∈ Finset.range (2 * r), S j * 2 ^ (j * b)) % 2 ^ ((m + 1) * b) =
              (∑ j ∈ Finset.range (2 * r), Z j * 2 ^ (j * b)) % 2 ^ ((m + 1) * b) := by
            rw [← hprod_sum, hsum_Z, hxyz]
          have hS_split : ∑ j ∈ Finset.range (2 * r), S j * 2 ^ (j * b) =
              ∑ j ∈ Finset.range (m + 1), S j * 2 ^ (j * b) +
              ∑ j ∈ Finset.Ico (m + 1) (2 * r), S j * 2 ^ (j * b) := by
            have hu : Finset.range (2 * r) =
                Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * r) := by
              ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            have hd : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (2 * r)) := by
              rw [Finset.disjoint_left]; intro j h1 h2
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
            rw [hu, Finset.sum_union hd]
          have hZ_split : ∑ j ∈ Finset.range (2 * r), Z j * 2 ^ (j * b) =
              ∑ j ∈ Finset.range (m + 1), Z j * 2 ^ (j * b) +
              ∑ j ∈ Finset.Ico (m + 1) (2 * r), Z j * 2 ^ (j * b) := by
            have hu : Finset.range (2 * r) =
                Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * r) := by
              ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            have hd : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (2 * r)) := by
              rw [Finset.disjoint_left]; intro j h1 h2
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
            rw [hu, Finset.sum_union hd]
          have hdvdS : 2 ^ ((m + 1) * b) ∣ ∑ j ∈ Finset.Ico (m + 1) (2 * r), S j * 2 ^ (j * b) :=
            Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
              (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right b (Finset.mem_Ico.mp hj).1)) _
          have hdvdZ : 2 ^ ((m + 1) * b) ∣ ∑ j ∈ Finset.Ico (m + 1) (2 * r), Z j * 2 ^ (j * b) :=
            Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
              (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right b (Finset.mem_Ico.mp hj).1)) _
          rcases hdvdS with ⟨qS, hqS⟩
          rcases hdvdZ with ⟨qZ, hqZ⟩
          rw [hS_split, hqS, Nat.add_mul_mod_self_left] at hrem
          rw [hZ_split, hqZ, Nat.add_mul_mod_self_left] at hrem
          have hZ_bound : ∀ t, ∑ j ∈ Finset.range t, Z j * 2 ^ (j * b) < 2 ^ (t * b) := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              rw [Finset.sum_range_succ, Nat.succ_mul, pow_add]
              have hZt : Z t < 2 ^ b := by
                dsimp only [Z]; split_ifs
                · exact binChunk_lt z b t
                · exact Nat.two_pow_pos b
              calc ∑ j ∈ Finset.range t, Z j * 2 ^ (j * b) + Z t * 2 ^ (t * b)
                  < 2 ^ (t * b) + Z t * 2 ^ (t * b) := by omega
                _ = (Z t + 1) * 2 ^ (t * b) := by ring
                _ ≤ 2 ^ b * 2 ^ (t * b) := Nat.mul_le_mul_right _ hZt
                _ = 2 ^ (t * b) * 2 ^ b := mul_comm _ _
          have hZ_lt : ∑ j ∈ Finset.range (m + 1), Z j * 2 ^ (j * b) < 2 ^ ((m + 1) * b) :=
            hZ_bound (m + 1)
          rw [Nat.mod_eq_of_lt hZ_lt] at hrem
          have hSm : ∑ j ∈ Finset.range (m + 1), S j * 2 ^ (j * b) =
              ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) + (C m + S m) * 2 ^ (m * b) := by
            rw [Finset.sum_range_succ, ih_sum]; ring
          have hZm : ∑ j ∈ Finset.range (m + 1), Z j * 2 ^ (j * b) =
              ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) + Z m * 2 ^ (m * b) := by
            rw [Finset.sum_range_succ]
          have hZ_mod : Z m < 2 ^ b := by
            dsimp only [Z]; split_ifs
            · exact binChunk_lt z b m
            · exact Nat.two_pow_pos b
          have hlowZ : ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) < 2 ^ (m * b) := hZ_bound m
          have hdiv_mod : (∑ j ∈ Finset.range (m + 1), S j * 2 ^ (j * b)) / 2 ^ (m * b) % 2 ^ b =
              (C m + S m) % 2 ^ b := by
            rw [hSm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlowZ,
              Nat.zero_add]
          have hdiv_modZ : (∑ j ∈ Finset.range (m + 1), Z j * 2 ^ (j * b)) / 2 ^ (m * b) % 2 ^ b =
              Z m := by
            rw [hZm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlowZ,
              Nat.zero_add, Nat.mod_eq_of_lt hZ_mod]
          have hmodEq : (C m + S m) % 2 ^ b = Z m := by
            rw [← hdiv_mod, ← hdiv_modZ]
            have hp : 2 ^ ((m + 1) * b) = 2 ^ (m * b) * 2 ^ b := by
              rw [Nat.succ_mul, pow_add]
            have hrem' : ((∑ j ∈ Finset.range (m + 1), S j * 2 ^ (j * b)) %
                (2 ^ (m * b) * 2 ^ b)) / 2 ^ (m * b) =
                ((∑ j ∈ Finset.range (m + 1), Z j * 2 ^ (j * b)) %
                (2 ^ (m * b) * 2 ^ b)) / 2 ^ (m * b) := by
              rw [← hp, hrem, Nat.mod_eq_of_lt (hp ▸ hZ_lt)]
            simpa [Nat.mod_mul_right_div_self] using hrem'
          have hstepm : C m + S m = Z m + C (m + 1) * 2 ^ b := by
            have hdm := Nat.div_add_mod (C m + S m) (2 ^ b)
            have hCm1 : C (m + 1) = (C m + S m) / 2 ^ b := rfl
            rw [← hCm1, mul_comm (2 ^ b), hmodEq] at hdm
            omega
          refine ⟨?_, fun j hj ↦ ?_⟩
          · rw [Finset.sum_range_succ, ih_sum, Finset.sum_range_succ]
            have hpow : 2 ^ ((m + 1) * b) = 2 ^ b * 2 ^ (m * b) := by
              rw [Nat.succ_mul, pow_add, mul_comm]
            calc ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) + C m * 2 ^ (m * b) + S m * 2 ^ (m * b)
                = ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) + (C m + S m) * 2 ^ (m * b) := by ring
              _ = ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) +
                    (Z m + C (m + 1) * 2 ^ b) * 2 ^ (m * b) := by rw [hstepm]
              _ = ∑ j ∈ Finset.range m, Z j * 2 ^ (j * b) + Z m * 2 ^ (m * b) +
                    C (m + 1) * 2 ^ ((m + 1) * b) := by rw [hpow]; ring
          · by_cases hjm : j = m
            · subst hjm; exact hstepm
            · exact ih_step j (by omega)
      have hp := hprefix k hk
      refine ⟨hp.1, fun hklt ↦ ?_⟩
      have h2 := (hprefix (k + 1) hklt).2 k (by omega)
      have hZ_lt : Z k < 2 ^ b := by
        dsimp only [Z]; split_ifs
        · exact binChunk_lt z b k
        · exact Nat.two_pow_pos b
      have hC1 : C (k + 1) = (C k + S k) / 2 ^ b := rfl
      have hdm := Nat.div_add_mod (C k + S k) (2 ^ b)
      rw [← hC1, mul_comm (2 ^ b)] at hdm
      omega
    have hC2r : C (2 * r) = 0 := by
      have h2r := (hC_eq (2 * r) le_rfl).1
      rw [← hprod_sum, hsum_Z, hxyz] at h2r
      have hpos : 0 < 2 ^ ((2 * r) * b) := Nat.two_pow_pos _
      nlinarith
    have hC_lt : ∀ k, C k < 2 ^ (4 * b) := by
      intro k
      induction k with
      | zero => exact Nat.two_pow_pos _
      | succ k ih =>
        have hSk : S k < 2 ^ (4 * b) := hSbound k
        have h2b : 2 ≤ 2 ^ b := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb1
        have hCk1 : C (k + 1) = (C k + S k) / 2 ^ b := rfl
        rw [hCk1, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)]
        have hpow : 2 ^ (4 * b) + 2 ^ (4 * b) ≤ 2 ^ (4 * b) * 2 ^ b := by
          have : 2 * 2 ^ (4 * b) ≤ 2 ^ b * 2 ^ (4 * b) := Nat.mul_le_mul_right _ h2b
          linarith
        omega
    let Wval : ℕ :=
      (∑ k ∈ Finset.range (2 * r), S k * 2 ^ (k * (4 * b))) +
      ∑ k ∈ Finset.range (2 * r + 1), C k * 2 ^ ((2 * r + k) * (4 * b))
    let wf : ℕ → ℕ := fun idx ↦
      if idx < 2 * r then S idx else C (idx - 2 * r)
    have hW_eq : Wval = ∑ idx ∈ Finset.range (4 * r + 1), wf idx * 2 ^ (idx * (4 * b)) := by
      have h1 : Finset.range (4 * r + 1) =
          Finset.range (2 * r) ∪ Finset.Ico (2 * r) (4 * r + 1) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (2 * r)) (Finset.Ico (2 * r) (4 * r + 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [h1, Finset.sum_union hd]
      have ha : ∑ idx ∈ Finset.range (2 * r), wf idx * 2 ^ (idx * (4 * b)) =
          ∑ k ∈ Finset.range (2 * r), S k * 2 ^ (k * (4 * b)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [wf, Finset.mem_range.mp hk]
      have hb : ∑ idx ∈ Finset.Ico (2 * r) (4 * r + 1), wf idx * 2 ^ (idx * (4 * b)) =
          ∑ k ∈ Finset.range (2 * r + 1), C k * 2 ^ ((2 * r + k) * (4 * b)) := by
        have him : Finset.Ico (2 * r) (4 * r + 1) =
            (Finset.range (2 * r + 1)).image (fun k ↦ 2 * r + k) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hj; exact ⟨j - 2 * r, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [him, Finset.sum_image (fun a _ b _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [wf]
      rw [ha, hb]
    have hwf_lt : ∀ idx < 4 * r + 1, wf idx < 2 ^ (4 * b) := fun idx _ ↦ by
      dsimp only [wf]; split_ifs
      · exact hSbound idx
      · exact hC_lt _
    have hW_lt : Wval < 2 ^ (52 * M) := by
      have hlt_aux : ∀ N ≤ 4 * r + 1,
          ∑ idx ∈ Finset.range N, wf idx * 2 ^ (idx * (4 * b)) < 2 ^ (N * (4 * b)) := by
        intro N hN
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ,
            show (N + 1) * (4 * b) = N * (4 * b) + 4 * b by ring, pow_add]
          have hNlt := hwf_lt N (by omega)
          have ih' := ih (by omega)
          calc ∑ idx ∈ Finset.range N, wf idx * 2 ^ (idx * (4 * b)) + wf N * 2 ^ (N * (4 * b))
              < 2 ^ (N * (4 * b)) + wf N * 2 ^ (N * (4 * b)) := by omega
            _ = (wf N + 1) * 2 ^ (N * (4 * b)) := by ring
            _ ≤ 2 ^ (4 * b) * 2 ^ (N * (4 * b)) := Nat.mul_le_mul_right _ hNlt
            _ = 2 ^ (N * (4 * b)) * 2 ^ (4 * b) := mul_comm _ _
      have hlt : Wval < 2 ^ ((4 * r + 1) * (4 * b)) := by
        rw [hW_eq]; exact hlt_aux (4 * r + 1) le_rfl
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hWbits)
    refine ⟨Wval, hW_lt, fun k hk ↦ ?_⟩
    have hW_chunk : ∀ idx < 4 * r + 1, binChunk Wval (4 * b) idx = wf idx := by
      rw [hW_eq]; exact binChunk_sum_pack wf (4 * b) (4 * r + 1) hwf_lt
    let Pseq : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i,
      (if j ≤ k ∧ k - j < r then binChunk x b j * binChunk y b (k - j) else 0)
    have hP_lt : ∀ i ≤ r, Pseq i < 2 ^ (4 * b) := fun i hi ↦ by
      have hle : Pseq i ≤ S k := by
        dsimp only [Pseq, S]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hi)
      exact lt_of_le_of_lt hle (hSbound k)
    let Pval : ℕ := ∑ i ∈ Finset.range (r + 1), Pseq i * 2 ^ (i * (4 * b))
    have hPval_lt : Pval < 2 ^ (16 * M) := by
      have hlt_aux : ∀ N ≤ r + 1,
          ∑ i ∈ Finset.range N, Pseq i * 2 ^ (i * (4 * b)) < 2 ^ (N * (4 * b)) := by
        intro N hN
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ,
            show (N + 1) * (4 * b) = N * (4 * b) + 4 * b by ring, pow_add]
          have hNlt := hP_lt N (by omega)
          have ih' := ih (by omega)
          calc ∑ i ∈ Finset.range N, Pseq i * 2 ^ (i * (4 * b)) + Pseq N * 2 ^ (N * (4 * b))
              < 2 ^ (N * (4 * b)) + Pseq N * 2 ^ (N * (4 * b)) := by omega
            _ = (Pseq N + 1) * 2 ^ (N * (4 * b)) := by ring
            _ ≤ 2 ^ (4 * b) * 2 ^ (N * (4 * b)) := Nat.mul_le_mul_right _ hNlt
            _ = 2 ^ (N * (4 * b)) * 2 ^ (4 * b) := mul_comm _ _
      have hlt : Pval < 2 ^ ((r + 1) * (4 * b)) := hlt_aux (r + 1) le_rfl
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hPbits)
    have hP_chunk : ∀ idx < r + 1, binChunk Pval (4 * b) idx = Pseq idx :=
      binChunk_sum_pack Pseq (4 * b) (r + 1) (fun j hj ↦ hP_lt j (by omega))
    refine ⟨Pval, hPval_lt, fun i hi ↦ ?_⟩
    dsimp only [MulTilePred]
    have hSk : binChunk Wval (4 * b) k = S k := by
      rw [hW_chunk k (by omega)]; simp [wf, hk]
    have hck : binChunk Wval (4 * b) (2 * r + k) = C k := by
      rw [hW_chunk (2 * r + k) (by omega)]; simp [wf]
    have hck1 : binChunk Wval (4 * b) (2 * r + k + 1) = C (k + 1) := by
      rw [hW_chunk (2 * r + k + 1) (by omega)]; simp [wf, show ¬(2 * r + k + 1 < 2 * r) by omega,
        show 2 * r + k + 1 - 2 * r = k + 1 by omega]
    have hc0 : binChunk Wval (4 * b) (2 * r) = C 0 := by
      rw [hW_chunk (2 * r) (by omega)]; simp [wf]
    have hc2r : binChunk Wval (4 * b) (4 * r) = C (2 * r) := by
      rw [hW_chunk (4 * r) (by omega)]
      simp [wf, show ¬(4 * r < 2 * r) by omega, show 4 * r - 2 * r = 2 * r by omega]
    have hP0 : binChunk Pval (4 * b) 0 = Pseq 0 := hP_chunk 0 (by omega)
    have hPr : binChunk Pval (4 * b) r = Pseq r := hP_chunk r (by omega)
    have hPi : binChunk Pval (4 * b) i = Pseq i := hP_chunk i (by omega)
    have hPi1 : binChunk Pval (4 * b) (i + 1) = Pseq (i + 1) := hP_chunk (i + 1) (by omega)
    have hstep_C : C k + S k = Z k + C (k + 1) * 2 ^ b := by
      have hkmod := (hC_eq k (by omega)).2 hk
      have hdm := Nat.div_add_mod (C k + S k) (2 ^ b)
      have hC1 : C (k + 1) = (C k + S k) / 2 ^ b := rfl
      rw [← hC1, mul_comm (2 ^ b), hkmod] at hdm; omega
    refine ⟨by rw [hc0]; rfl, by rw [hc2r, hC2r], ?_, ?_, ?_, ?_⟩
    · rw [hck, hSk, hck1]; exact hstep_C
    · rw [hP0]; simp [Pseq]
    · rw [hPr, hSk]
    · rw [hPi1, hPi]; dsimp only [Pseq]; rw [Finset.sum_range_succ]
  · rintro ⟨W, _, hW⟩
    let S : ℕ → ℕ := fun k ↦ binChunk W (4 * b) k
    let C : ℕ → ℕ := fun k ↦ binChunk W (4 * b) (2 * r + k)
    let Z : ℕ → ℕ := fun k ↦ if k < r then binChunk z b k else 0
    have hS_eq : ∀ k < 2 * r, S k = ∑ i ∈ Finset.range r,
        (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0) := by
      intro k hk
      obtain ⟨P, _, hP⟩ := hW k hk
      have hrpos : 0 < r := by omega
      have hP0 : binChunk P (4 * b) 0 = 0 := (hP 0 hrpos).2.2.2.1
      have hPr : binChunk P (4 * b) r = S k := (hP 0 hrpos).2.2.2.2.1
      have hrec : ∀ m ≤ r, binChunk P (4 * b) m = ∑ i ∈ Finset.range m,
          (if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0) := by
        intro m hm
        induction m with
        | zero => simp [hP0]
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih (by omega)]
          exact (hP m (by omega)).2.2.2.2.2
      rw [← hPr, hrec r le_rfl]
    have hC0 : C 0 = 0 := by
      obtain ⟨P, _, hP⟩ := hW 0 (by omega)
      exact (hP 0 (by omega)).1
    have hC2r : C (2 * r) = 0 := by
      obtain ⟨P, _, hP⟩ := hW 0 (by omega)
      dsimp only [C]
      rw [show 2 * r + 2 * r = 4 * r by omega]
      exact (hP 0 (by omega)).2.1
    have hstep : ∀ k < 2 * r, C k + S k = Z k + C (k + 1) * 2 ^ b := by
      intro k hk
      obtain ⟨P, _, hP⟩ := hW k hk
      exact (hP 0 (by omega)).2.2.1
    have htele : ∀ m ≤ 2 * r,
        C 0 + ∑ k ∈ Finset.range m, S k * 2 ^ (k * b) =
          ∑ k ∈ Finset.range m, Z k * 2 ^ (k * b) + C m * 2 ^ (m * b) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hsm := hstep m (by omega)
        have hpow : 2 ^ ((m + 1) * b) = 2 ^ b * 2 ^ (m * b) := by
          rw [Nat.succ_mul, pow_add, mul_comm]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih (by omega)]
        calc ∑ k ∈ Finset.range m, Z k * 2 ^ (k * b) + C m * 2 ^ (m * b) + S m * 2 ^ (m * b)
            = ∑ k ∈ Finset.range m, Z k * 2 ^ (k * b) + (C m + S m) * 2 ^ (m * b) := by ring
          _ = ∑ k ∈ Finset.range m, Z k * 2 ^ (k * b) +
                (Z m + C (m + 1) * 2 ^ b) * 2 ^ (m * b) := by rw [hsm]
          _ = ∑ k ∈ Finset.range m, Z k * 2 ^ (k * b) + Z m * 2 ^ (m * b) +
                C (m + 1) * 2 ^ ((m + 1) * b) := by rw [hpow]; ring
    have hfin := htele (2 * r) le_rfl
    rw [hC0, hC2r, zero_add, zero_mul, add_zero] at hfin
    have hsum_S : ∑ k ∈ Finset.range (2 * r), S k * 2 ^ (k * b) = x * y := by
      rw [hprod_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hS_eq k (Finset.mem_range.mp hk)]
    have hsum_Z : ∑ k ∈ Finset.range (2 * r), Z k * 2 ^ (k * b) = z := by
      have hsub : Finset.range r ⊆ Finset.range (2 * r) := Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff hsub]
      have hrest : ∑ k ∈ Finset.range (2 * r) \ Finset.range r, Z k * 2 ^ (k * b) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' := (Finset.mem_sdiff.mp hk).2
          simp only [Finset.mem_range] at hk'
          simp [Z, hk']
      rw [hrest, zero_add]
      have h1 : ∑ k ∈ Finset.range r, Z k * 2 ^ (k * b) =
          ∑ k ∈ Finset.range r, binChunk z b k * 2 ^ (k * b) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [Z, Finset.mem_range.mp hk]
      rw [h1, sum_binChunk_eq z b r hz']
    rw [hsum_S, hsum_Z] at hfin
    exact hfin

/-! ### Dlogtime Leaf Operations and Quantified Leaf Formulas (`DlogLeafOp`, `DlogQuantFormula`) -/

/-- Atomic Dlogtime-decidable predicates on field-width-`B` variable tuples `Fin arity → ℕ`. -/
inductive DlogLeafOp (arity : ℕ) : Type
  | eqVar (i j : Fin arity)
  | neVar (i j : Fin arity)
  | leVar (i j : Fin arity)
  | ltVar (i j : Fin arity)
  | bitVar (i j : Fin arity)
  | nbitVar (i j : Fin arity)
  | eqConst (i : Fin arity) (c : ℕ)
  | eqN (i : Fin arity)
  | addEq (i j k : Fin arity)
  | ltTwoPow (mult : ℕ) (i : Fin arity)
  | geTwoPow (mult : ℕ) (i : Fin arity)
  | lt2r (kDeg : ℕ) (i : Fin arity)
  | ge2r (kDeg : ℕ) (i : Fin arity)
  | ltR (kDeg : ℕ) (i : Fin arity)
  | geR (kDeg : ℕ) (i : Fin arity)
  | mulTile (kDeg : ℕ) (ix iy iz iW ik iP ii : Fin arity)
  deriving DecidableEq

namespace DlogLeafOp

/-- Evaluate a `DlogLeafOp` on `(n, env)`. -/
@[expose] def eval {arity : ℕ} (n : ℕ) (env : Fin arity → ℕ) : DlogLeafOp arity → Bool
  | .eqVar i j => decide (env i = env j)
  | .neVar i j => decide (env i ≠ env j)
  | .leVar i j => decide (env i ≤ env j)
  | .ltVar i j => decide (env i < env j)
  | .bitVar i j => (env i).testBit (env j)
  | .nbitVar i j => !(env i).testBit (env j)
  | .eqConst i c => decide (env i = c)
  | .eqN i => decide (env i = n)
  | .addEq i j k => decide (env i + env j = env k)
  | .ltTwoPow mult i => decide (env i < 2 ^ (mult * (binLen n + 2)))
  | .geTwoPow mult i => decide (2 ^ (mult * (binLen n + 2)) ≤ env i)
  | .lt2r kDeg i =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (env i < 2 * r)
  | .ge2r kDeg i =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (2 * r ≤ env i)
  | .ltR kDeg i =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (env i < r)
  | .geR kDeg i =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (r ≤ env i)
  | .mulTile kDeg ix iy iz iW ik iP ii =>
      let M := kDeg * (binLen n + 2)
      let b := max 1 (Nat.sqrt M)
      let r := b + 2
      let x := env ix
      let y := env iy
      let z := env iz
      let W := env iW
      let k := env ik
      let P := env iP
      let i := env ii
      let Sk := binChunk W (4 * b) k
      let ck := binChunk W (4 * b) (2 * r + k)
      let ck1 := binChunk W (4 * b) (2 * r + k + 1)
      let c0 := binChunk W (4 * b) (2 * r)
      let c2r := binChunk W (4 * b) (4 * r)
      let zk := if k < r then binChunk z b k else 0
      let P0 := binChunk P (4 * b) 0
      let Pr := binChunk P (4 * b) r
      let Pi := binChunk P (4 * b) i
      let Pi1 := binChunk P (4 * b) (i + 1)
      let term := if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0
      decide (c0 = 0 ∧ c2r = 0 ∧ ck + Sk = zk + ck1 * 2 ^ b ∧ P0 = 0 ∧ Pr = Sk ∧ Pi1 = Pi + term)

/-- Relabel variable indices in a `DlogLeafOp`. -/
@[expose] def relabel {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) : DlogLeafOp a₁ → DlogLeafOp a₂
  | .eqVar i j => .eqVar (ρ i) (ρ j)
  | .neVar i j => .neVar (ρ i) (ρ j)
  | .leVar i j => .leVar (ρ i) (ρ j)
  | .ltVar i j => .ltVar (ρ i) (ρ j)
  | .bitVar i j => .bitVar (ρ i) (ρ j)
  | .nbitVar i j => .nbitVar (ρ i) (ρ j)
  | .eqConst i c => .eqConst (ρ i) c
  | .eqN i => .eqN (ρ i)
  | .addEq i j k => .addEq (ρ i) (ρ j) (ρ k)
  | .ltTwoPow m i => .ltTwoPow m (ρ i)
  | .geTwoPow m i => .geTwoPow m (ρ i)
  | .lt2r kDeg i => .lt2r kDeg (ρ i)
  | .ge2r kDeg i => .ge2r kDeg (ρ i)
  | .ltR kDeg i => .ltR kDeg (ρ i)
  | .geR kDeg i => .geR kDeg (ρ i)
  | .mulTile kDeg ix iy iz iW ik iP ii =>
      .mulTile kDeg (ρ ix) (ρ iy) (ρ iz) (ρ iW) (ρ ik) (ρ iP) (ρ ii)

@[simp] theorem eval_relabel {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) (n : ℕ) (env : Fin a₂ → ℕ)
    (op : DlogLeafOp a₁) : (op.relabel ρ).eval n env = op.eval n (env ∘ ρ) := by
  cases op <;> rfl

end DlogLeafOp

/-- Positive uniform quantifier formulas over `DlogLeafOp`, where every quantifier ranges over
`< 2 ^ (fieldMult * (binLen n + 2))`. -/
inductive DlogQuantFormula : ℕ → Type
  | leaf {arity : ℕ} (op : DlogLeafOp arity) : DlogQuantFormula arity
  | falsum {arity : ℕ} : DlogQuantFormula arity
  | verum {arity : ℕ} : DlogQuantFormula arity
  | and {arity : ℕ} (φ ψ : DlogQuantFormula arity) : DlogQuantFormula arity
  | or {arity : ℕ} (φ ψ : DlogQuantFormula arity) : DlogQuantFormula arity
  | ex {arity : ℕ} (φ : DlogQuantFormula (arity + 1)) : DlogQuantFormula arity
  | all {arity : ℕ} (φ : DlogQuantFormula (arity + 1)) : DlogQuantFormula arity

namespace DlogQuantFormula

/-- Evaluate a `DlogQuantFormula` on `(fieldMult, n, env)`. -/
@[expose] def eval : ∀ {arity : ℕ}, ℕ → ℕ → (Fin arity → ℕ) → DlogQuantFormula arity → Bool
  | _, _, n, env, .leaf op => op.eval n env
  | _, _, _, _, .falsum => false
  | _, _, _, _, .verum => true
  | _, fm, n, env, .and φ ψ => φ.eval fm n env && ψ.eval fm n env
  | _, fm, n, env, .or φ ψ => φ.eval fm n env || ψ.eval fm n env
  | _, fm, n, env, .ex φ =>
      decide (∃ x < 2 ^ (fm * (binLen n + 2)), φ.eval fm n (Fin.cons x env) = true)
  | _, fm, n, env, .all φ =>
      decide (∀ x < 2 ^ (fm * (binLen n + 2)), φ.eval fm n (Fin.cons x env) = true)

end DlogQuantFormula

/-- Expand `PosAtom` into a `DlogQuantFormula` eliminating `mulEq` via `MulTilePred` with bound
`M = kDeg * (binLen n + 2)`. -/
@[expose] def expandAtom {arity : ℕ} (kDeg : ℕ) : PosAtom arity → DlogQuantFormula arity
  | .eqVar i j => .leaf (.eqVar i j)
  | .neVar i j => .leaf (.neVar i j)
  | .leVar i j => .leaf (.leVar i j)
  | .ltVar i j => .leaf (.ltVar i j)
  | .bitVar i j => .leaf (.bitVar i j)
  | .nbitVar i j => .leaf (.nbitVar i j)
  | .eqConst i c => .leaf (.eqConst i c)
  | .eqN i => .leaf (.eqN i)
  | .addEq i j k => .leaf (.addEq i j k)
  | .mulEq ix iy iz =>
      .ex
        (.and (.leaf (.ltTwoPow (52 * kDeg) 0))
          (.all
            (.or (.leaf (.ge2r kDeg 0))
              (.ex
                (.and (.leaf (.ltTwoPow (16 * kDeg) 0))
                  (.all
                    (.or (.leaf (.geR kDeg 0))
                      (.leaf (.mulTile kDeg
                        ix.succ.succ.succ.succ iy.succ.succ.succ.succ iz.succ.succ.succ.succ
                        3 2 1 0)))))))))

/-- Expand `PosFO` into `DlogQuantFormula` (with uniform field bit-width `fm * (binLen n + 2)`). -/
@[expose] def expandPosFO : ∀ {arity : ℕ}, ℕ → PosFO arity → DlogQuantFormula arity
  | _, kDeg, .atom a => expandAtom kDeg a
  | _, _, .falsum => .falsum
  | _, _, .verum => .verum
  | _, kDeg, .and φ ψ => .and (expandPosFO kDeg φ) (expandPosFO kDeg ψ)
  | _, kDeg, .or φ ψ => .or (expandPosFO kDeg φ) (expandPosFO kDeg ψ)
  | _, kDeg, .ex m φ => .ex (.and (.leaf (.ltTwoPow m 0)) (expandPosFO kDeg φ))
  | _, kDeg, .all m φ => .all (.or (.leaf (.geTwoPow m 0)) (expandPosFO kDeg φ))

private theorem add_four_lt_two_pow : ∀ t : ℕ, 4 ≤ t → t + 4 < 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_ne t 3 with rfl | ht3
    · decide
    · have := ih (by omega)
      rw [pow_succ]; omega

theorem expandAtom_eval {arity : ℕ} (kDeg fm n : ℕ) (hk : 1 ≤ kDeg)
    (hfm : 52 * kDeg ≤ fm) (env : Fin arity → ℕ)
    (henv : ∀ i, env i < 2 ^ (kDeg * (binLen n + 2))) (a : PosAtom arity) :
    (expandAtom kDeg a).eval fm n env = a.eval n env := by
  cases a with
  | mulEq ix iy iz =>
    let M := kDeg * (binLen n + 2)
    have hM2 : 2 ≤ M :=
      le_trans (by omega : 2 ≤ binLen n + 2) (Nat.le_mul_of_pos_left (binLen n + 2) hk)
    have h2r_lt : 2 * (max 1 (Nat.sqrt M) + 2) < 2 ^ (fm * (binLen n + 2)) := by
      have hm1 : 2 * (max 1 (Nat.sqrt M) + 2) < 2 ^ (2 * M) := by
        have hsq : Nat.sqrt M ≤ M := Nat.sqrt_le_self M
        have hle : 2 * (max 1 (Nat.sqrt M) + 2) ≤ 2 * M + 4 := by omega
        have hpow : 2 * M + 4 < 2 ^ (2 * M) := add_four_lt_two_pow (2 * M) (by omega)
        omega
      exact lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by omega) (by
        dsimp only [M]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)))
    have hr_lt : max 1 (Nat.sqrt M) + 2 < 2 ^ (fm * (binLen n + 2)) := by omega
    have hW_pow : 52 * M ≤ fm * (binLen n + 2) := by
      dsimp only [M]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hfm
    have hP_pow : 16 * M ≤ fm * (binLen n + 2) := by
      dsimp only [M]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have heqv := mul_eq_iff_tile_witness hM2 (henv ix) (henv iy) (henv iz)
    dsimp only at heqv
    dsimp only [expandAtom, DlogQuantFormula.eval, PosAtom.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]
    rw [heqv]
    have h52 : 52 * kDeg * (binLen n + 2) = 52 * M := by dsimp only [M]; ring
    have h16 : 16 * kDeg * (binLen n + 2) = 16 * M := by dsimp only [M]; ring
    constructor
    · rintro ⟨W, _, hW_lt, hW⟩
      simp only [DlogLeafOp.eval, decide_eq_true_eq, Fin.cons_zero] at hW_lt
      rw [h52] at hW_lt
      refine ⟨W, hW_lt, fun k hk ↦ ?_⟩
      rcases hW k (lt_trans hk h2r_lt) with hge | ⟨P, _, hP_lt, hP⟩
      · simp only [DlogLeafOp.eval, decide_eq_true_eq, Fin.cons_zero] at hge
        dsimp only [M] at hk; omega
      · simp only [DlogLeafOp.eval, decide_eq_true_eq, Fin.cons_zero] at hP_lt
        rw [h16] at hP_lt
        refine ⟨P, hP_lt, fun i hi ↦ ?_⟩
        rcases hP i (lt_trans hi hr_lt) with hge | htile
        · simp only [DlogLeafOp.eval, decide_eq_true_eq, Fin.cons_zero] at hge
          dsimp only [M] at hi; omega
        · dsimp only [DlogLeafOp.eval] at htile
          simp only [decide_eq_true_eq, Fin.cons_zero] at htile
          rw [fin_cons_one, fin_cons_two, fin_cons_three] at htile
          exact htile
    · rintro ⟨W, hW_lt, hW⟩
      refine ⟨W, lt_of_lt_of_le hW_lt (Nat.pow_le_pow_right (by omega) hW_pow), ?_, ?_⟩
      · simp only [DlogLeafOp.eval, decide_eq_true_eq, Fin.cons_zero, h52]; exact hW_lt
      · intro k _
        by_cases hkr : k < 2 * (max 1 (Nat.sqrt M) + 2)
        · right
          obtain ⟨P, hP_lt, hP⟩ := hW k hkr
          refine ⟨P, lt_of_lt_of_le hP_lt (Nat.pow_le_pow_right (by omega) hP_pow), ?_, ?_⟩
          · simp only [DlogLeafOp.eval, decide_eq_true_eq, Fin.cons_zero, h16]; exact hP_lt
          · intro i _
            by_cases hir : i < max 1 (Nat.sqrt M) + 2
            · right
              dsimp only [DlogLeafOp.eval]
              simp only [decide_eq_true_eq, Fin.cons_zero]
              rw [fin_cons_one, fin_cons_two, fin_cons_three]
              exact hP i hir
            · left
              simpa [DlogLeafOp.eval, M] using Nat.le_of_not_lt hir
        · left
          simpa [DlogLeafOp.eval, M] using Nat.le_of_not_lt hkr
  | eqVar _ _ | neVar _ _ | leVar _ _ | ltVar _ _ | bitVar _ _ | nbitVar _ _
  | eqConst _ _ | eqN _ | addEq _ _ _ => rfl

theorem expandPosFO_eval (kDeg fm n : ℕ) (hk : 1 ≤ kDeg) (hfm : 52 * kDeg ≤ fm) :
    ∀ {arity : ℕ} (φ : PosFO arity), φ.maxMult ≤ kDeg →
      ∀ (env : Fin arity → ℕ), (∀ i, env i < 2 ^ (kDeg * (binLen n + 2))) →
        (expandPosFO kDeg φ).eval fm n env = φ.eval n env
  | _, .atom a, _, env, henv =>
      expandAtom_eval kDeg fm n hk hfm env henv a
  | _, .falsum, _, _, _ => rfl
  | _, .verum, _, _, _ => rfl
  | _, .and φ ψ, hmax, env, henv => by
      simp only [PosFO.maxMult, max_le_iff] at hmax
      simp [expandPosFO, DlogQuantFormula.eval, PosFO.eval,
        expandPosFO_eval kDeg fm n hk hfm φ hmax.1 env henv,
        expandPosFO_eval kDeg fm n hk hfm ψ hmax.2 env henv]
  | _, .or φ ψ, hmax, env, henv => by
      simp only [PosFO.maxMult, max_le_iff] at hmax
      simp [expandPosFO, DlogQuantFormula.eval, PosFO.eval,
        expandPosFO_eval kDeg fm n hk hfm φ hmax.1 env henv,
        expandPosFO_eval kDeg fm n hk hfm ψ hmax.2 env henv]
  | _, .ex m φ, hmax, env, henv => by
      simp only [PosFO.maxMult, max_le_iff] at hmax
      dsimp only [expandPosFO, DlogQuantFormula.eval, PosFO.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      have hmfm : m * (binLen n + 2) ≤ fm * (binLen n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmk : m * (binLen n + 2) ≤ kDeg * (binLen n + 2) :=
        Nat.mul_le_mul_right _ hmax.1
      constructor
      · rintro ⟨x, _, hx, hφ⟩
        simp only [DlogLeafOp.eval, Fin.cons_zero, decide_eq_true_eq] at hx
        have hx' : x < 2 ^ (kDeg * (binLen n + 2)) :=
          lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hmk)
        have henv' := @fin_cons_lt _ (2 ^ (kDeg * (binLen n + 2))) env x hx' henv
        rw [expandPosFO_eval kDeg fm n hk hfm φ hmax.2 (Fin.cons x env) henv'] at hφ
        exact ⟨x, hx, hφ⟩
      · rintro ⟨x, hx, hφ⟩
        have hxfm : x < 2 ^ (fm * (binLen n + 2)) :=
          lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hmfm)
        have hx' : x < 2 ^ (kDeg * (binLen n + 2)) :=
          lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hmk)
        have henv' := @fin_cons_lt _ (2 ^ (kDeg * (binLen n + 2))) env x hx' henv
        refine ⟨x, hxfm, by simpa [DlogLeafOp.eval] using hx, ?_⟩
        rw [expandPosFO_eval kDeg fm n hk hfm φ hmax.2 (Fin.cons x env) henv']
        exact hφ
  | _, .all m φ, hmax, env, henv => by
      simp only [PosFO.maxMult, max_le_iff] at hmax
      dsimp only [expandPosFO, DlogQuantFormula.eval, PosFO.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      have hmfm : m * (binLen n + 2) ≤ fm * (binLen n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmk : m * (binLen n + 2) ≤ kDeg * (binLen n + 2) :=
        Nat.mul_le_mul_right _ hmax.1
      constructor
      · intro hall x hx
        have hxfm : x < 2 ^ (fm * (binLen n + 2)) :=
          lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hmfm)
        rcases hall x hxfm with hge | hφ
        · simp only [DlogLeafOp.eval, Fin.cons_zero, decide_eq_true_eq] at hge; omega
        · have hx' : x < 2 ^ (kDeg * (binLen n + 2)) :=
            lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hmk)
          have henv' := @fin_cons_lt _ (2 ^ (kDeg * (binLen n + 2))) env x hx' henv
          rw [expandPosFO_eval kDeg fm n hk hfm φ hmax.2 (Fin.cons x env) henv'] at hφ
          exact hφ
      · intro hall x hxfm
        by_cases hx : x < 2 ^ (m * (binLen n + 2))
        · right
          have hx' : x < 2 ^ (kDeg * (binLen n + 2)) :=
            lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hmk)
          have henv' := @fin_cons_lt _ (2 ^ (kDeg * (binLen n + 2))) env x hx' henv
          rw [expandPosFO_eval kDeg fm n hk hfm φ hmax.2 (Fin.cons x env) henv']
          exact hall x hx
        · left
          simpa [DlogLeafOp.eval] using Nat.le_of_not_lt hx

end Papers.lipics_mfcs_2024_10

