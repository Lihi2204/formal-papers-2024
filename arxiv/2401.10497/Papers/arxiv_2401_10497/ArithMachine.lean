module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Register Arithmetic Straight-Line Machines

Elementary bounded-register operational complexity model for modular exponentiation over `ℕ`
supporting Section 3 of Anay Aggarwal and Manu Isaacs, *An Elementary Method For Fast Modular
Exponentiation With Factored Modulus* (`arXiv:2401.10497`), formalized under standard Lean axioms.

The machine (`Nat.ArithInstr k W`) executes branchless straight-line programs over `W`
natural-number registers with read-only input slots (`Nat.ArithSlot k`) and strictly elementary
operations (`0`, `1`, slot load, `copy`, `+`, `-`, `*`, `/`, `%` — no built-in exponentiation,
GCD, modular inversion, or arbitrary constant-loading instructions). All constant synthesis,
binary powering, modular powering, Euclidean GCD, and extended Euclidean modular inversion
routines are constructed explicitly as straight-line instruction lists with verified
register-write footprints, functional correctness theorems, and explicit logarithmic
instruction-count bounds.

## Main declarations

- **Machine syntax and semantics**:
  - `Nat.ArithSlot`, `Nat.ArithEnv`, `Nat.ArithEnv.read`, `Nat.ArithInstr`, `Nat.ArithInstr.dst`,
    `Nat.ArithInstr.step`, `Nat.evalArithProgFrom`, `Nat.evalArithProg`, `Nat.runArithProg`,
    `Nat.evalArithProgFrom_eq_of_forall_dst_ne`.
- **Constant synthesis and binary powering**:
  - `Nat.loadNatConstProg`, `Nat.loadNatConstProg_dst_mem`,
    `Nat.evalArithProgFrom_loadNatConstProg`, `Nat.loadNatConstProg_length_le`.
  - `Nat.constPowLoop`, `Nat.constPowProg`, `Nat.constPowProg_dst_mem`,
    `Nat.evalArithProgFrom_constPowProg`, `Nat.constPowProg_length_le`.
  - `Nat.constModPowLoop`, `Nat.constModPowProg`, `Nat.constModPowProg_dst_mem`,
    `Nat.evalArithProgFrom_constModPowProg`, `Nat.constModPowProg_length_le`.
  - `Nat.varModPowStep`, `Nat.varModPowProg`, `Nat.varModPowProg_dst_mem`,
    `Nat.evalArithProgFrom_varModPowProg`, `Nat.varModPowProg_length_le`.
- **Branchless Euclidean GCD and modular inversion**:
  - `Nat.gcdStepProg`, `Nat.boundedGcdProg`, `Nat.boundedGcdProg_dst_mem`,
    `Nat.evalArithProgFrom_boundedGcdProg`, `Nat.boundedGcdProg_length_le`.
  - `Nat.invModStepProg`, `Nat.boundedInvModProg`, `Nat.boundedInvModProg_dst_mem`,
    `Nat.evalArithProgFrom_boundedInvModProg`, `Nat.boundedInvModProg_length_le`.

## Source correspondence

- Section 1 & Section 3: operational step-count
  and $O(1)$-register memory model for integer modular exponentiation with factored modulus in
  `arXiv:2401.10497`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10497



/-- Read-only input slots for a modular exponentiation problem with `k` prime-power factors. -/
inductive Nat.ArithSlot (k : ℕ) : Type
  /-- The modulus `m`. -/ | slotM
  /-- The base `a`. -/ | slotA
  /-- The exponent `n`. -/ | slotN
  /-- The `i`-th prime factor `p_i`. -/ | slotP (i : Fin k)
  /-- The `i`-th prime-power exponent `e_i`. -/ | slotE (i : Fin k)
  /-- The `i`-th algorithm parameter `t_i`. -/ | slotT (i : Fin k)
  deriving DecidableEq

/-- Read-only input environment for an arithmetic register machine with `k` factors. -/
@[ext]
structure Nat.ArithEnv (k : ℕ) : Type where
  /-- The modulus `m`. -/ m : ℕ
  /-- The base `a`. -/ a : ℕ
  /-- The exponent `n`. -/ n : ℕ
  /-- Prime factors `p_i`. -/ primes : Fin k → ℕ
  /-- Prime-power exponents `e_i`. -/ exps : Fin k → ℕ
  /-- Algorithm parameters `t_i`. -/ params : Fin k → ℕ

/-- Read the value of a read-only input slot from an arithmetic environment. -/
def Nat.ArithEnv.read {k : ℕ} (env : ArithEnv k) : ArithSlot k → ℕ
  | .slotM => env.m | .slotA => env.a | .slotN => env.n
  | .slotP i => env.primes i | .slotE i => env.exps i | .slotT i => env.params i

@[simp, grind =] lemma Nat.ArithEnv.read_slotM {k : ℕ} (e : ArithEnv k) : e.read .slotM = e.m := rfl
@[simp, grind =] lemma Nat.ArithEnv.read_slotA {k : ℕ} (e : ArithEnv k) : e.read .slotA = e.a := rfl
@[simp, grind =] lemma Nat.ArithEnv.read_slotN {k : ℕ} (e : ArithEnv k) : e.read .slotN = e.n := rfl
@[simp, grind =] lemma Nat.ArithEnv.read_slotP {k : ℕ} (e : ArithEnv k) (i : Fin k) :
    e.read (.slotP i) = e.primes i := rfl
@[simp, grind =] lemma Nat.ArithEnv.read_slotE {k : ℕ} (e : ArithEnv k) (i : Fin k) :
    e.read (.slotE i) = e.exps i := rfl
@[simp, grind =] lemma Nat.ArithEnv.read_slotT {k : ℕ} (e : ArithEnv k) (i : Fin k) :
    e.read (.slotT i) = e.params i := rfl

/-- Elementary instructions for a `W`-register arithmetic straight-line machine over `ℕ`. -/
inductive Nat.ArithInstr (k W : ℕ) : Type
  /-- Write `0` into `dst`. -/ | loadZero (dst : Fin W)
  /-- Write `1` into `dst`. -/ | loadOne (dst : Fin W)
  /-- Load read-only input slot `slot` into `dst`. -/ | loadSlot (dst : Fin W) (slot : ArithSlot k)
  /-- Copy `src` into `dst`. -/ | copy (dst src : Fin W)
  /-- Write `regs s₁ + regs s₂` into `dst`. -/ | add (dst s₁ s₂ : Fin W)
  /-- Write truncated subtraction `regs s₁ - regs s₂` into `dst`. -/ | sub (dst s₁ s₂ : Fin W)
  /-- Write `regs s₁ * regs s₂` into `dst`. -/ | mul (dst s₁ s₂ : Fin W)
  /-- Write natural division `regs s₁ / regs s₂` into `dst`. -/ | div (dst s₁ s₂ : Fin W)
  /-- Write natural remainder `regs s₁ % regs s₂` into `dst`. -/ | mod (dst s₁ s₂ : Fin W)
  deriving DecidableEq

/-- The destination register written by an arithmetic instruction. -/
def Nat.ArithInstr.dst {k W : ℕ} : ArithInstr k W → Fin W
  | .loadZero d | .loadOne d | .loadSlot d _ | .copy d _
  | .add d _ _ | .sub d _ _ | .mul d _ _ | .div d _ _ | .mod d _ _ => d

@[simp, grind =] lemma Nat.ArithInstr.dst_loadZero {k W : ℕ} (d : Fin W) :
    (ArithInstr.loadZero (k := k) d).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_loadOne {k W : ℕ} (d : Fin W) :
    (ArithInstr.loadOne (k := k) d).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_loadSlot {k W : ℕ} (d : Fin W) (s : ArithSlot k) :
    (ArithInstr.loadSlot d s).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_copy {k W : ℕ} (d s : Fin W) :
    (ArithInstr.copy (k := k) d s).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_add {k W : ℕ} (d s₁ s₂ : Fin W) :
    (ArithInstr.add (k := k) d s₁ s₂).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_sub {k W : ℕ} (d s₁ s₂ : Fin W) :
    (ArithInstr.sub (k := k) d s₁ s₂).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_mul {k W : ℕ} (d s₁ s₂ : Fin W) :
    (ArithInstr.mul (k := k) d s₁ s₂).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_div {k W : ℕ} (d s₁ s₂ : Fin W) :
    (ArithInstr.div (k := k) d s₁ s₂).dst = d := rfl
@[simp, grind =] lemma Nat.ArithInstr.dst_mod {k W : ℕ} (d s₁ s₂ : Fin W) :
    (ArithInstr.mod (k := k) d s₁ s₂).dst = d := rfl

/-- Single-instruction state transition of a `W`-register arithmetic machine. -/
def Nat.ArithInstr.step {k W : ℕ} (env : ArithEnv k) (regs : Fin W → ℕ)
    (ins : ArithInstr k W) : Fin W → ℕ :=
  match ins with
  | .loadZero d => Function.update regs d 0
  | .loadOne d => Function.update regs d 1
  | .loadSlot d s => Function.update regs d (env.read s)
  | .copy d s => Function.update regs d (regs s)
  | .add d s₁ s₂ => Function.update regs d (regs s₁ + regs s₂)
  | .sub d s₁ s₂ => Function.update regs d (regs s₁ - regs s₂)
  | .mul d s₁ s₂ => Function.update regs d (regs s₁ * regs s₂)
  | .div d s₁ s₂ => Function.update regs d (regs s₁ / regs s₂)
  | .mod d s₁ s₂ => Function.update regs d (regs s₁ % regs s₂)

@[simp, grind =] lemma Nat.ArithInstr.step_loadZero {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d : Fin W) : ArithInstr.step e r (.loadZero d) = Function.update r d 0 := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_loadOne {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d : Fin W) : ArithInstr.step e r (.loadOne d) = Function.update r d 1 := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_loadSlot {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d : Fin W) (s : ArithSlot k) :
    ArithInstr.step e r (.loadSlot d s) = Function.update r d (e.read s) := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_copy {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d s : Fin W) : ArithInstr.step e r (.copy d s) = Function.update r d (r s) := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_add {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d s₁ s₂ : Fin W) :
    ArithInstr.step e r (.add d s₁ s₂) = Function.update r d (r s₁ + r s₂) := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_sub {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d s₁ s₂ : Fin W) :
    ArithInstr.step e r (.sub d s₁ s₂) = Function.update r d (r s₁ - r s₂) := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_mul {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d s₁ s₂ : Fin W) :
    ArithInstr.step e r (.mul d s₁ s₂) = Function.update r d (r s₁ * r s₂) := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_div {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d s₁ s₂ : Fin W) :
    ArithInstr.step e r (.div d s₁ s₂) = Function.update r d (r s₁ / r s₂) := rfl
@[simp, grind =] lemma Nat.ArithInstr.step_mod {k W : ℕ} (e : ArithEnv k) (r : Fin W → ℕ)
    (d s₁ s₂ : Fin W) :
    ArithInstr.step e r (.mod d s₁ s₂) = Function.update r d (r s₁ % r s₂) := rfl

lemma Nat.ArithInstr.step_eq_of_dst_ne {k W : ℕ} (env : ArithEnv k) (regs : Fin W → ℕ)
    (ins : ArithInstr k W) {r : Fin W} (hr : ins.dst ≠ r) : ins.step env regs r = regs r := by
  cases ins <;> exact Function.update_of_ne (Ne.symm hr) _ _

/-- Execute a straight-line arithmetic program starting from initial register state `init`. -/
def Nat.evalArithProgFrom {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    (prog : List (ArithInstr k W)) : Fin W → ℕ := prog.foldl (ArithInstr.step env) init

lemma Nat.evalArithProgFrom_def {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    (prog : List (ArithInstr k W)) :
    evalArithProgFrom env init prog = prog.foldl (ArithInstr.step env) init := rfl

/-- Execute a straight-line arithmetic program starting from the all-zero register file. -/
def Nat.evalArithProg {k W : ℕ} (env : ArithEnv k) (prog : List (ArithInstr k W)) : Fin W → ℕ :=
  evalArithProgFrom env (fun _ ↦ 0) prog

lemma Nat.evalArithProg_def {k W : ℕ} (env : ArithEnv k) (prog : List (ArithInstr k W)) :
    evalArithProg env prog = evalArithProgFrom env (fun _ ↦ 0) prog := rfl

/-- Run a straight-line arithmetic program from zero-initialized registers and read `outReg`. -/
def Nat.runArithProg {k W : ℕ} (env : ArithEnv k) (prog : List (ArithInstr k W))
    (outReg : Fin W) : ℕ := evalArithProg env prog outReg

lemma Nat.runArithProg_def {k W : ℕ} (env : ArithEnv k) (prog : List (ArithInstr k W))
    (outReg : Fin W) : runArithProg env prog outReg = evalArithProg env prog outReg := rfl

@[simp, grind =] lemma Nat.evalArithProgFrom_nil {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ) :
    evalArithProgFrom env init [] = init := rfl
@[simp, grind =] lemma Nat.evalArithProgFrom_cons {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    (ins : ArithInstr k W) (prog : List (ArithInstr k W)) :
    evalArithProgFrom env init (ins :: prog) = evalArithProgFrom env (ins.step env init) prog := rfl
@[simp, grind =] lemma Nat.evalArithProgFrom_append {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    (p₁ p₂ : List (ArithInstr k W)) :
    evalArithProgFrom env init (p₁ ++ p₂) =
      evalArithProgFrom env (evalArithProgFrom env init p₁) p₂ := List.foldl_append

/-- Any register not appearing as the destination of any instruction in `prog` is preserved. -/
theorem Nat.evalArithProgFrom_eq_of_forall_dst_ne {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    (prog : List (ArithInstr k W)) {r : Fin W} (hr : ∀ ins ∈ prog, ins.dst ≠ r) :
    evalArithProgFrom env init prog r = init r := by
  induction prog generalizing init with
  | nil => rfl
  | cons ins rest ih =>
    rw [evalArithProgFrom_cons, ih _ (fun x hx ↦ hr x (List.mem_cons_of_mem ins hx)),
      ArithInstr.step_eq_of_dst_ne _ _ _ (hr ins List.mem_cons_self)]

private lemma Nat.isPos_nat_formula (x : ℕ) : 1 - 1 / (x + 1) = if x = 0 then 0 else 1 := by
  cases x with
  | zero => simp
  | succ m => have : 1 / (m + 1 + 1) = 0 := Nat.div_eq_of_lt (by omega); simp [this]

private lemma Nat.eval_select_triple {k W : ℕ} (env : ArithEnv k) (regs : Fin W → ℕ)
    {dst t2R qR fR nfR xR yR : Fin W} (htq : t2R ≠ qR) (hn_t : nfR ≠ t2R) (hy_t : yR ≠ t2R) :
    evalArithProgFrom env regs [.mul t2R fR xR, .mul qR nfR yR, .add dst t2R qR] dst =
      regs fR * regs xR + regs nfR * regs yR := by
  simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
    ArithInstr.step_add, Function.update_self, Function.update_of_ne htq,
    Function.update_of_ne hn_t, Function.update_of_ne hy_t]

private lemma Nat.eval_isPos_quad {k W : ℕ} (env : ArithEnv k) (regs : Fin W → ℕ)
    (bR : Fin W) {oneR fR nfR t1R t2R : Fin W} (h1 : regs oneR = 1) (hfn : fR ≠ nfR)
    (h1f : oneR ≠ fR) (h1t2 : oneR ≠ t2R) (h1t1 : oneR ≠ t1R) :
    let regs' := evalArithProgFrom env regs
      [.add t1R bR oneR, .div t2R oneR t1R, .sub fR oneR t2R, .sub nfR oneR fR]
    regs' fR = (if regs bR = 0 then 0 else 1) ∧
    regs' nfR = 1 - (if regs bR = 0 then 0 else 1) := by
  dsimp only; constructor <;>
    simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_add,
      ArithInstr.step_div, ArithInstr.step_sub, Function.update_self, Function.update_of_ne hfn,
      Function.update_of_ne h1f, Function.update_of_ne h1t2, Function.update_of_ne h1t1,
      h1, isPos_nat_formula]

private lemma Nat.list_repeat_length {α : Type*} (step : List α) :
    ∀ n, (List.flatten (List.replicate n step)).length = n * step.length
  | 0 => by simp
  | n + 1 => by simp [List.replicate_succ, list_repeat_length step n]; ring

private lemma Nat.list_repeat_dst_mem {k W : ℕ} {P : Fin W → Prop} (step : List (ArithInstr k W))
    (hs : ∀ ins ∈ step, P ins.dst) (n : ℕ) :
    ∀ ins ∈ (List.replicate n step).flatten, P ins.dst := by
  intro ins hins; rw [List.mem_flatten] at hins
  rcases hins with ⟨l, hl, hmem⟩; rw [List.mem_replicate] at hl; exact hs ins (hl.2 ▸ hmem)

/-! ### Constant Loader, Known-Exponent and Variable-Exponent Powering -/

/-- Build natural constant `v` into `dst` (using `scratch` to hold `1`) via binary doubling. -/
def Nat.loadNatConstProg {k W : ℕ} (dst scratch : Fin W) : ℕ → List (ArithInstr k W)
  | 0 => [.loadZero dst] | 1 => [.loadOne dst]
  | v + 2 =>
    let n := v + 2
    if n % 2 = 0 then loadNatConstProg dst scratch (n / 2) ++ [.add dst dst dst]
    else loadNatConstProg dst scratch (n / 2) ++
      [.add dst dst dst, .loadOne scratch, .add dst dst scratch]
termination_by v => v
decreasing_by all_goals omega

/-- Every instruction in `loadNatConstProg dst scratch v` writes only to `dst` or `scratch`. -/
theorem Nat.loadNatConstProg_dst_mem {k W : ℕ} (dst scratch : Fin W) (v : ℕ) :
    ∀ ins ∈ loadNatConstProg (k := k) dst scratch v, ins.dst = dst ∨ ins.dst = scratch := by
  induction v using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [loadNatConstProg]
    | m + 2 =>
      rw [loadNatConstProg]; split_ifs <;> intro ins hins <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
      · rcases hins with h | rfl
        all_goals first | simp | exact ih ((m + 2) / 2) (by omega) ins h
      · rcases hins with h | rfl | rfl | rfl
        all_goals first | simp | exact ih ((m + 2) / 2) (by omega) ins h

/-- Correctness of `loadNatConstProg`: writes `v` into `dst` whenever `dst ≠ scratch`. -/
theorem Nat.evalArithProgFrom_loadNatConstProg {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    {dst scratch : Fin W} (hne : dst ≠ scratch) (v : ℕ) :
    evalArithProgFrom env init (loadNatConstProg dst scratch v) dst = v := by
  induction v using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [loadNatConstProg]
    | m + 2 =>
      rw [loadNatConstProg]; split_ifs with hmod
      · rw [evalArithProgFrom_append, evalArithProgFrom_cons, evalArithProgFrom_nil]
        simp only [ArithInstr.step_add, Function.update_self]
        rw [ih ((m + 2) / 2) (by omega)]; omega
      · rw [evalArithProgFrom_append]
        simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_add,
          ArithInstr.step_loadOne, Function.update_self, Function.update_of_ne hne]
        rw [ih ((m + 2) / 2) (by omega)]; omega

/-- Instruction count bound for `loadNatConstProg`: at most `3 * Nat.log2 v + 4`. -/
theorem Nat.loadNatConstProg_length_le {k W : ℕ} (dst scratch : Fin W) (v : ℕ) :
    (loadNatConstProg (k := k) dst scratch v).length ≤ 3 * Nat.log2 v + 4 := by
  have htight : ∀ n, (loadNatConstProg (k := k) dst scratch n).length ≤ 3 * Nat.log2 n + 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 | 1 => simp [loadNatConstProg]
      | m + 2 =>
        rw [loadNatConstProg]; have hrec := ih ((m + 2) / 2) (by omega)
        have hlog : Nat.log2 (m + 2) = Nat.log2 ((m + 2) / 2) + 1 := by
          rw [Nat.log2_def]; simp [show 2 ≤ m + 2 by omega]
        split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  exact (htight v).trans (by omega)

/-- Auxiliary binary powering loop accumulating `(init accR) * (init sqR) ^ E` into `accR`. -/
def Nat.constPowLoop {k W : ℕ} (accR sqR : Fin W) : ℕ → List (ArithInstr k W)
  | 0 => []
  | E + 1 =>
    let n := E + 1
    if n % 2 = 1 then [.mul accR accR sqR, .mul sqR sqR sqR] ++ constPowLoop accR sqR (n / 2)
    else [.mul sqR sqR sqR] ++ constPowLoop accR sqR (n / 2)
termination_by E => E
decreasing_by all_goals omega

/-- Compute `(init baseR) ^ E` into `dst` using scratch register `sqR`. -/
def Nat.constPowProg {k W : ℕ} (dst baseR sqR : Fin W) (E : ℕ) : List (ArithInstr k W) :=
  [.copy sqR baseR, .loadOne dst] ++ constPowLoop dst sqR E

/-- Every instruction in `constPowProg dst baseR sqR E` writes only to `dst` or `sqR`. -/
theorem Nat.constPowProg_dst_mem {k W : ℕ} (dst baseR sqR : Fin W) (E : ℕ) :
    ∀ ins ∈ constPowProg (k := k) dst baseR sqR E, ins.dst = dst ∨ ins.dst = sqR := by
  have hloop : ∀ n ins, ins ∈ constPowLoop (k := k) dst sqR n → ins.dst = dst ∨ ins.dst = sqR := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [constPowLoop]
      | m + 1 =>
        rw [constPowLoop]; split_ifs <;> intro ins hins <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
        · rcases hins with (rfl | rfl) | h
          all_goals first | simp | exact ih ((m + 1) / 2) (by omega) ins h
        · rcases hins with rfl | h
          all_goals first | simp | exact ih ((m + 1) / 2) (by omega) ins h
  intro ins hins
  simp only [constPowProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with (rfl | rfl) | h
  all_goals first | simp | exact hloop E ins h

/-- Correctness of `constPowProg`: writes `(init baseR) ^ E` into `dst`. -/
theorem Nat.evalArithProgFrom_constPowProg {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    {dst baseR sqR : Fin W} (hds : dst ≠ sqR) (E : ℕ) :
    evalArithProgFrom env init (constPowProg dst baseR sqR E) dst = init baseR ^ E := by
  have hloop : ∀ n regs, evalArithProgFrom env regs (constPowLoop dst sqR n) dst =
      regs dst * regs sqR ^ n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro regs; match n with
      | 0 => simp [constPowLoop]
      | m + 1 =>
        rw [constPowLoop]; split_ifs with hmod
        · rw [evalArithProgFrom_append, ih ((m + 1) / 2) (by omega)]
          simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
            Function.update_self, Function.update_of_ne hds, Function.update_of_ne hds.symm]
          rw [show regs sqR ^ (m + 1) = regs sqR * (regs sqR * regs sqR) ^ ((m + 1) / 2) by
            rw [← sq, ← pow_mul, ← pow_succ']; congr 1; omega]; ring
        · rw [evalArithProgFrom_append, ih ((m + 1) / 2) (by omega)]
          simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
            Function.update_self, Function.update_of_ne hds]
          rw [show regs sqR ^ (m + 1) = (regs sqR * regs sqR) ^ ((m + 1) / 2) by
            rw [← sq, ← pow_mul]; congr 1; omega]
  rw [constPowProg, evalArithProgFrom_append, hloop]; simp [Function.update_of_ne hds.symm]

/-- Instruction count bound for `constPowProg`: at most `4 * Nat.log2 E + 6`. -/
theorem Nat.constPowProg_length_le {k W : ℕ} (dst baseR sqR : Fin W) (E : ℕ) :
    (constPowProg (k := k) dst baseR sqR E).length ≤ 4 * Nat.log2 E + 6 := by
  have hloop : ∀ n, (constPowLoop (k := k) dst sqR n).length ≤ 2 * Nat.log2 n + 2 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 | 1 => simp [constPowLoop]
      | m + 2 =>
        have hm2 : m + 1 + 1 = m + 2 := rfl; rw [constPowLoop]
        have hrec := ih ((m + 1 + 1) / 2) (by omega)
        have hlog : Nat.log2 (m + 2) = Nat.log2 ((m + 1 + 1) / 2) + 1 := by
          rw [Nat.log2_def]; simp [show 2 ≤ m + 2 by omega, hm2]
        split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have h := hloop E
  simp only [constPowProg, List.length_append, List.length_cons, List.length_nil]; omega

/-- Auxiliary binary modular powering loop reducing modulo `modR` at each step. -/
def Nat.constModPowLoop {k W : ℕ} (accR sqR modR : Fin W) : ℕ → List (ArithInstr k W)
  | 0 => []
  | E + 1 =>
    let n := E + 1
    if n % 2 = 1 then
      [.mul accR accR sqR, .mod accR accR modR, .mul sqR sqR sqR, .mod sqR sqR modR] ++
        constModPowLoop accR sqR modR (n / 2)
    else [.mul sqR sqR sqR, .mod sqR sqR modR] ++ constModPowLoop accR sqR modR (n / 2)
termination_by E => E
decreasing_by all_goals omega

/-- Compute `((init baseR) ^ E) % (init modR)` into `dst` using scratch register `sqR`. -/
def Nat.constModPowProg {k W : ℕ} (dst baseR modR sqR : Fin W) (E : ℕ) : List (ArithInstr k W) :=
  [.mod sqR baseR modR, .loadOne dst, .mod dst dst modR] ++ constModPowLoop dst sqR modR E

/-- Every instruction in `constModPowProg dst baseR modR sqR E` writes only to `dst` or `sqR`. -/
theorem Nat.constModPowProg_dst_mem {k W : ℕ} (dst baseR modR sqR : Fin W) (E : ℕ) :
    ∀ ins ∈ constModPowProg (k := k) dst baseR modR sqR E, ins.dst = dst ∨ ins.dst = sqR := by
  have hloop : ∀ n ins, ins ∈ constModPowLoop (k := k) dst sqR modR n →
      ins.dst = dst ∨ ins.dst = sqR := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [constModPowLoop]
      | m + 1 =>
        rw [constModPowLoop]; split_ifs <;> intro ins hins <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
        · rcases hins with (rfl | rfl | rfl | rfl) | h
          all_goals first | simp | exact ih ((m + 1) / 2) (by omega) ins h
        · rcases hins with (rfl | rfl) | h
          all_goals first | simp | exact ih ((m + 1) / 2) (by omega) ins h
  intro ins hins
  simp only [constModPowProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with (rfl | rfl | rfl) | h
  all_goals first | simp | exact hloop E ins h

/-- Correctness of `constModPowProg`: computes `((init baseR) ^ E) % (init modR)` into `dst`
when `0 < init modR`. -/
theorem Nat.evalArithProgFrom_constModPowProg {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    {dst baseR modR sqR : Fin W} (hds : dst ≠ sqR) (hdm : dst ≠ modR) (hsm : sqR ≠ modR)
    (hm : 0 < init modR) (E : ℕ) :
    evalArithProgFrom env init (constModPowProg dst baseR modR sqR E) dst =
      init baseR ^ E % init modR := by
  have hloop : ∀ n regs, regs dst < regs modR →
      evalArithProgFrom env regs (constModPowLoop dst sqR modR n) dst =
        (regs dst * regs sqR ^ n) % regs modR := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro regs hacc; match n with
      | 0 => simp only [constModPowLoop, evalArithProgFrom_nil, pow_zero, mul_one]
             exact (Nat.mod_eq_of_lt hacc).symm
      | m + 1 =>
        have hmpos : 0 < regs modR := Nat.lt_of_le_of_lt (Nat.zero_le _) hacc
        rw [constModPowLoop]; split_ifs with hmod
        · rw [evalArithProgFrom_append]
          have hstep : evalArithProgFrom env regs
              [.mul dst dst sqR, .mod dst dst modR, .mul sqR sqR sqR, .mod sqR sqR modR] dst <
              evalArithProgFrom env regs [.mul dst dst sqR, .mod dst dst modR,
                .mul sqR sqR sqR, .mod sqR sqR modR] modR := by
            simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
              ArithInstr.step_mod, Function.update_self, Function.update_of_ne hds,
              Function.update_of_ne hdm.symm, Function.update_of_ne hsm.symm]
            exact Nat.mod_lt _ hmpos
          rw [ih ((m + 1) / 2) (by omega) _ hstep]
          simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
            ArithInstr.step_mod, Function.update_self, Function.update_of_ne hds,
            Function.update_of_ne hds.symm, Function.update_of_ne hdm.symm,
            Function.update_of_ne hsm.symm]
          rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          congr 1; rw [show regs sqR ^ (m + 1) = regs sqR * (regs sqR * regs sqR) ^ ((m + 1) / 2)
            by rw [← sq, ← pow_mul, ← pow_succ']; congr 1; omega]; ring
        · rw [evalArithProgFrom_append]
          have hstep : evalArithProgFrom env regs [.mul sqR sqR sqR, .mod sqR sqR modR] dst <
              evalArithProgFrom env regs [.mul sqR sqR sqR, .mod sqR sqR modR] modR := by
            simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
              ArithInstr.step_mod, Function.update_of_ne hds, Function.update_of_ne hsm.symm]
            exact hacc
          rw [ih ((m + 1) / 2) (by omega) _ hstep]
          simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
            ArithInstr.step_mod, Function.update_self, Function.update_of_ne hds,
            Function.update_of_ne hsm.symm]
          rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          congr 1; rw [show regs sqR ^ (m + 1) = (regs sqR * regs sqR) ^ ((m + 1) / 2)
            by rw [← sq, ← pow_mul]; congr 1; omega]
  rw [constModPowProg, evalArithProgFrom_append]
  have hlt : evalArithProgFrom env init [.mod sqR baseR modR, .loadOne dst, .mod dst dst modR] dst <
      evalArithProgFrom env init [.mod sqR baseR modR, .loadOne dst, .mod dst dst modR] modR := by
    simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mod,
      ArithInstr.step_loadOne, Function.update_self, Function.update_of_ne hdm.symm,
      Function.update_of_ne hsm.symm]; exact Nat.mod_lt _ hm
  rw [hloop E _ hlt]
  simp only [evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mod,
    ArithInstr.step_loadOne, Function.update_self, Function.update_of_ne hds.symm,
    Function.update_of_ne hdm.symm, Function.update_of_ne hsm.symm]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

/-- Instruction count bound for `constModPowProg`: at most `6 * Nat.log2 E + 8`. -/
theorem Nat.constModPowProg_length_le {k W : ℕ} (dst baseR modR sqR : Fin W) (E : ℕ) :
    (constModPowProg (k := k) dst baseR modR sqR E).length ≤ 6 * Nat.log2 E + 8 := by
  have hloop : ∀ n, (constModPowLoop (k := k) dst sqR modR n).length ≤ 4 * Nat.log2 n + 4 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 | 1 => simp [constModPowLoop]
      | m + 2 =>
        have hm2 : m + 1 + 1 = m + 2 := rfl; rw [constModPowLoop]
        have hrec := ih ((m + 1 + 1) / 2) (by omega)
        have hlog : Nat.log2 (m + 2) = Nat.log2 ((m + 1 + 1) / 2) + 1 := by
          rw [Nat.log2_def]; simp [show 2 ≤ m + 2 by omega, hm2]
        split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have h := hloop E
  simp only [constModPowProg, List.length_append, List.length_cons, List.length_nil]; omega

/-- One branchless binary-squaring round for variable exponent `remR` modulo `modR`, assuming
`oneR = 1` and `twoR = 2`. -/
def Nat.varModPowStep {k W : ℕ} (dst modR sqR remR oneR twoR bitR tmpR : Fin W) :
    List (ArithInstr k W) :=
  [.mod bitR remR twoR, .div remR remR twoR, .sub tmpR oneR bitR, .mul bitR bitR sqR,
   .add tmpR bitR tmpR, .mul dst dst tmpR, .mod dst dst modR, .mul sqR sqR sqR, .mod sqR sqR modR]

/-- Branchless variable-exponent modular exponentiation computing `((init baseR) ^ (init expR)) %
(init modR)` into `dst` for any `init expR < 2 ^ B` and `0 < init modR`, using 6 scratch registers
`sqR, remR, oneR, twoR, bitR, tmpR`. -/
def Nat.varModPowProg {k W : ℕ} (dst baseR expR modR sqR remR oneR twoR bitR tmpR : Fin W)
    (B : ℕ) : List (ArithInstr k W) :=
  [.mod sqR baseR modR, .copy remR expR, .loadOne oneR, .add twoR oneR oneR, .mod dst oneR modR] ++
    (List.replicate B (varModPowStep dst modR sqR remR oneR twoR bitR tmpR)).flatten

/-- Every instruction in `varModPowProg` writes only to `dst` or the 6 scratch registers. -/
theorem Nat.varModPowProg_dst_mem {k W : ℕ}
    (dst baseR expR modR sqR remR oneR twoR bitR tmpR : Fin W) (B : ℕ) :
    ∀ ins ∈ varModPowProg (k := k) dst baseR expR modR sqR remR oneR twoR bitR tmpR B,
      ins.dst = dst ∨ ins.dst = sqR ∨ ins.dst = remR ∨
      ins.dst = oneR ∨ ins.dst = twoR ∨ ins.dst = bitR ∨ ins.dst = tmpR := by
  intro ins hins
  simp only [varModPowProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  have hrep := list_repeat_dst_mem (k := k)
    (P := fun d ↦ d = dst ∨ d = sqR ∨ d = remR ∨ d = oneR ∨ d = twoR ∨ d = bitR ∨ d = tmpR)
    (varModPowStep dst modR sqR remR oneR twoR bitR tmpR)
    (by
      intro x hx; simp only [varModPowStep, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) B
  rcases hins with (rfl | rfl | rfl | rfl | rfl) | h
  all_goals first | simp | exact hrep ins h

private lemma Nat.evalArithProgFrom_varModPowStep {k W : ℕ} (env : ArithEnv k)
    {dst modR sqR remR oneR twoR bitR tmpR : Fin W}
    (hnd : List.Nodup [dst, modR, sqR, remR, oneR, twoR, bitR, tmpR])
    (regs : Fin W → ℕ) (h1 : regs oneR = 1) (h2 : regs twoR = 2) :
    let regs' := evalArithProgFrom env regs
      (varModPowStep dst modR sqR remR oneR twoR bitR tmpR)
    regs' modR = regs modR ∧ regs' oneR = 1 ∧ regs' twoR = 2 ∧
    regs' remR = regs remR / 2 ∧ regs' sqR = (regs sqR * regs sqR) % regs modR ∧
    regs' dst = (regs dst * (regs sqR ^ (regs remR % 2))) % regs modR := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hdm, hds, hdr, hd1, hd2, hdb, hdt⟩, ⟨hms, hmr, hm1, hm2, hmb, hmt⟩,
    ⟨hsr, hs1, hs2, hsb, hst⟩, ⟨hr1, hr2, hrb, hrt⟩, ⟨h12, h1b, h1t⟩, ⟨h2b, h2t⟩, hbt, _⟩
  let p1 : List (ArithInstr k W) := [.mod bitR remR twoR, .div remR remR twoR,
    .sub tmpR oneR bitR, .mul bitR bitR sqR, .add tmpR bitR tmpR]
  let p2 : List (ArithInstr k W) := [.mul dst dst tmpR, .mod dst dst modR]
  let p3 : List (ArithInstr k W) := [.mul sqR sqR sqR, .mod sqR sqR modR]
  have hsplit : varModPowStep dst modR sqR remR oneR twoR bitR tmpR = p1 ++ p2 ++ p3 := rfl
  dsimp only; rw [hsplit, evalArithProgFrom_append, evalArithProgFrom_append]
  set s1 := evalArithProgFrom env regs p1
  have hp1 : ∀ r, r ≠ bitR → r ≠ remR → r ≠ tmpR → s1 r = regs r := by
    intro r h1' h2' h3'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [p1, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hs1_rem : s1 remR = regs remR / 2 := by
    simp only [s1, p1, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mod,
      ArithInstr.step_div, ArithInstr.step_sub, ArithInstr.step_mul, ArithInstr.step_add,
      Function.update_self, Function.update_of_ne hrt, Function.update_of_ne hrb,
      Function.update_of_ne h2b, h2]
  have hs1_tmp : s1 tmpR = (regs remR % 2) * regs sqR + (1 - regs remR % 2) := by
    simp only [s1, p1, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mod,
      ArithInstr.step_div, ArithInstr.step_sub, ArithInstr.step_mul, ArithInstr.step_add,
      Function.update_self, Function.update_of_ne (Ne.symm hbt), Function.update_of_ne hbt,
      Function.update_of_ne hst, Function.update_of_ne hsr, Function.update_of_ne hsb,
      Function.update_of_ne (Ne.symm hrb), Function.update_of_ne (Ne.symm hr1),
      Function.update_of_ne h1b, h1, h2]
  set s2 := evalArithProgFrom env s1 p2
  have hp2 : ∀ r, r ≠ dst → s2 r = s1 r := by
    intro r h1'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [p2, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl <;> exact Ne.symm h1'
  have hs2_dst : s2 dst =
      (regs dst * ((regs remR % 2) * regs sqR + (1 - regs remR % 2))) % regs modR := by
    simp only [s2, p2, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
      ArithInstr.step_mod, Function.update_self, Function.update_of_ne (Ne.symm hdm),
      hp1 dst hdb hdr hdt, hp1 modR hmb hmr hmt, hs1_tmp]
  set s3 := evalArithProgFrom env s2 p3
  have hp3 : ∀ r, r ≠ sqR → s3 r = s2 r := by
    intro r h1'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [p3, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl <;> exact Ne.symm h1'
  have hs3_sq : s3 sqR = (regs sqR * regs sqR) % regs modR := by
    simp only [s3, p3, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
      ArithInstr.step_mod, Function.update_self, Function.update_of_ne hms,
      hp2 sqR (Ne.symm hds), hp1 sqR hsb hsr hst, hp2 modR (Ne.symm hdm), hp1 modR hmb hmr hmt]
  refine ⟨by rw [hp3 modR hms, hp2 modR (Ne.symm hdm), hp1 modR hmb hmr hmt],
    by rw [hp3 oneR (Ne.symm hs1), hp2 oneR (Ne.symm hd1), hp1 oneR h1b (Ne.symm hr1) h1t, h1],
    by rw [hp3 twoR (Ne.symm hs2), hp2 twoR (Ne.symm hd2), hp1 twoR h2b (Ne.symm hr2) h2t, h2],
    by rw [hp3 remR (Ne.symm hsr), hp2 remR (Ne.symm hdr), hs1_rem], hs3_sq, ?_⟩
  rw [hp3 dst hds, hs2_dst]
  rcases Nat.mod_two_eq_zero_or_one (regs remR) with hb | hb <;> rw [hb] <;> simp

/-- Correctness of `varModPowProg`: computes `((init baseR) ^ (init expR)) % (init modR)` into
`dst` whenever `init expR < 2 ^ B` and `0 < init modR`, with pairwise distinct working registers
`[dst, modR, sqR, remR, oneR, twoR, bitR, tmpR]` and `expR ≠ sqR`. -/
theorem Nat.evalArithProgFrom_varModPowProg {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    {dst baseR expR modR sqR remR oneR twoR bitR tmpR : Fin W}
    (hnd : List.Nodup [dst, modR, sqR, remR, oneR, twoR, bitR, tmpR])
    (he_sq : expR ≠ sqR) (hm : 0 < init modR) {B : ℕ} (hB : init expR < 2 ^ B) :
    evalArithProgFrom env init
      (varModPowProg dst baseR expR modR sqR remR oneR twoR bitR tmpR B) dst =
      init baseR ^ init expR % init modR := by
  have hrounds : ∀ b regs, regs oneR = 1 → regs twoR = 2 → regs dst < regs modR →
      regs remR < 2 ^ b → evalArithProgFrom env regs
        (List.replicate b (varModPowStep dst modR sqR remR oneR twoR bitR tmpR)).flatten dst =
        (regs dst * regs sqR ^ regs remR) % regs modR := by
    intro b; induction b with
    | zero =>
      intro regs _ _ hdst hrem; have hrem0 : regs remR = 0 := by simp at hrem; omega
      simp only [List.replicate_zero, List.flatten_nil, evalArithProgFrom_nil, hrem0, pow_zero,
        mul_one]; exact (Nat.mod_eq_of_lt hdst).symm
    | succ b ih =>
      intro regs h1 h2 hdst hrem
      rw [List.replicate_succ, List.flatten_cons, evalArithProgFrom_append]
      rcases evalArithProgFrom_varModPowStep env hnd regs h1 h2 with
        ⟨hm', h1', h2', hrem', hsq', hdst'⟩
      have hmpos : 0 < regs modR := Nat.lt_of_le_of_lt (Nat.zero_le _) hdst
      let step := varModPowStep (k := k) dst modR sqR remR oneR twoR bitR tmpR
      have hdst_lt' : evalArithProgFrom env regs step dst <
          evalArithProgFrom env regs step modR := by
        rw [hdst', hm']; exact Nat.mod_lt _ hmpos
      have hrem_lt' : evalArithProgFrom env regs step remR < 2 ^ b := by
        rw [hrem']; have : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b; omega
      rw [ih _ h1' h2' hdst_lt' hrem_lt', hdst', hsq', hrem', hm']
      rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      congr 1; rw [show regs sqR ^ regs remR = regs sqR ^ (regs remR % 2) *
        (regs sqR * regs sqR) ^ (regs remR / 2) by
          rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega]; ring
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  rcases hnd' with ⟨⟨hdm, hds, hdr, hd1, hd2, _, _⟩, ⟨hms, hmr, hm1, hm2, _, _⟩,
    ⟨hsr, hs1, hs2, _, _⟩, ⟨hr1, hr2, _, _⟩, ⟨h12, _, _⟩, _, _, _⟩
  rw [varModPowProg, evalArithProgFrom_append]
  set regs₀ := evalArithProgFrom env init
    [.mod sqR baseR modR, .copy remR expR, .loadOne oneR, .add twoR oneR oneR, .mod dst oneR modR]
  have hregs₀ : regs₀ modR = init modR ∧ regs₀ sqR = init baseR % init modR ∧
      regs₀ remR = init expR ∧ regs₀ oneR = 1 ∧ regs₀ twoR = 2 ∧
      regs₀ dst = 1 % init modR := by
    simp only [regs₀, evalArithProgFrom_cons, evalArithProgFrom_nil,
      ArithInstr.step_mod, ArithInstr.step_copy, ArithInstr.step_loadOne, ArithInstr.step_add,
      Function.update_self, Function.update_of_ne he_sq,
      Function.update_of_ne (Ne.symm hdm), Function.update_of_ne (Ne.symm hds),
      Function.update_of_ne (Ne.symm hdr), Function.update_of_ne (Ne.symm hd1),
      Function.update_of_ne (Ne.symm hd2), Function.update_of_ne hms,
      Function.update_of_ne hmr, Function.update_of_ne hm1, Function.update_of_ne hm2,
      Function.update_of_ne hsr, Function.update_of_ne hs1, Function.update_of_ne hs2,
      Function.update_of_ne hr1, Function.update_of_ne hr2, Function.update_of_ne h12, and_self]
  rcases hregs₀ with ⟨hm₀, hsq₀, hrem₀, h1₀, h2₀, hdst₀⟩
  rw [hrounds B regs₀ h1₀ h2₀ (by rw [hdst₀, hm₀]; exact Nat.mod_lt _ hm) (by rw [hrem₀]; exact hB),
    hdst₀, hsq₀, hrem₀, hm₀]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

/-- Instruction count bound for `varModPowProg`: at most `14 * B + 8`. -/
theorem Nat.varModPowProg_length_le {k W : ℕ}
    (dst baseR expR modR sqR remR oneR twoR bitR tmpR : Fin W) (B : ℕ) :
    (varModPowProg (k := k) dst baseR expR modR sqR remR oneR twoR bitR tmpR B).length ≤
      14 * B + 8 := by
  simp only [varModPowProg, List.length_append, List.length_cons, List.length_nil,
    list_repeat_length, varModPowStep]; omega

/-! ### Unsigned Branchless Bounded GCD and Modular Inversion -/

private def Nat.euclidPairStep (p : ℕ × ℕ) : ℕ × ℕ := if p.2 = 0 then p else (p.2, p.1 % p.2)

private lemma Nat.euclidPairStep_iter_snd_eq_zero (t : ℕ) (p : ℕ × ℕ) (hp : p.2 < 2 ^ t) :
    (euclidPairStep^[2 * t] p).2 = 0 := by
  have hmod_half : ∀ x y : ℕ, 0 < y → y ≤ x → x % y ≤ x / 2 := by
    intro x y hy hyx; by_cases h : 2 * y ≤ x
    · have := Nat.mod_lt x hy; omega
    · have hq : x / y = 1 := by apply Nat.div_eq_of_lt_le <;> omega
      have hdiv := Nat.div_add_mod x y; rw [hq, mul_one] at hdiv; omega
  have hhalf : ∀ q : ℕ × ℕ, (euclidPairStep (euclidPairStep q)).2 ≤ q.2 / 2 := by
    intro q; unfold euclidPairStep; by_cases h0 : q.2 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; by_cases h1 : q.1 % q.2 = 0
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        exact hmod_half q.2 (q.1 % q.2) (Nat.pos_of_ne_zero h1)
          (le_of_lt (Nat.mod_lt q.1 (Nat.pos_of_ne_zero h0)))
  induction t generalizing p with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hp; simpa using hp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, Function.iterate_add_apply]
    have h2 : (euclidPairStep^[2] p).2 < 2 ^ t := by
      have hh := hhalf p; have hpow : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
      change (euclidPairStep (euclidPairStep p)).2 < 2 ^ t; omega
    exact ih (euclidPairStep^[2] p) h2

private lemma Nat.euclidPairStep_iter_gcd (n : ℕ) (p : ℕ × ℕ) :
    Nat.gcd (euclidPairStep^[n] p).1 (euclidPairStep^[n] p).2 = Nat.gcd p.1 p.2 := by
  have h1 : ∀ q, Nat.gcd (euclidPairStep q).1 (euclidPairStep q).2 = Nat.gcd q.1 q.2 := by
    intro q; unfold euclidPairStep; split_ifs with h
    · rfl
    · dsimp only; rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, h1]

/-- One branchless Euclidean GCD step updating `(aR, bR)` to `(bR, aR % bR)` if `bR > 0`, and
leaving `(aR, bR)` unchanged if `bR = 0`, assuming `oneR = 1`. -/
def Nat.gcdStepProg {k W : ℕ} (aR bR oneR fR nfR rR t1R t2R : Fin W) : List (ArithInstr k W) :=
  [.add t1R bR oneR, .div t2R oneR t1R, .sub fR oneR t2R, .sub nfR oneR fR,
   .mod rR aR bR, .mul t1R fR bR, .mul t2R nfR aR, .add aR t1R t2R, .mul bR fR rR]

/-- Branchless bounded GCD program computing `Nat.gcd (init xR) (init yR)` into `dst` whenever
`init yR ≤ L`, using 7 scratch registers `bR, oneR, fR, nfR, rR, t1R, t2R`. -/
def Nat.boundedGcdProg {k W : ℕ} (dst xR yR bR oneR fR nfR rR t1R t2R : Fin W) (L : ℕ) :
    List (ArithInstr k W) :=
  [.copy bR yR, .copy dst xR, .loadOne oneR] ++
    (List.replicate (2 * (Nat.log2 L + 1)) (gcdStepProg dst bR oneR fR nfR rR t1R t2R)).flatten

/-- Every instruction in `boundedGcdProg` writes only to `dst` or the 7 scratch registers. -/
theorem Nat.boundedGcdProg_dst_mem {k W : ℕ}
    (dst xR yR bR oneR fR nfR rR t1R t2R : Fin W) (L : ℕ) :
    ∀ ins ∈ boundedGcdProg (k := k) dst xR yR bR oneR fR nfR rR t1R t2R L,
      ins.dst = dst ∨ ins.dst = bR ∨ ins.dst = oneR ∨ ins.dst = fR ∨
      ins.dst = nfR ∨ ins.dst = rR ∨ ins.dst = t1R ∨ ins.dst = t2R := by
  intro ins hins
  simp only [boundedGcdProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  have hrep := list_repeat_dst_mem (k := k)
    (P := fun d ↦ d = dst ∨ d = bR ∨ d = oneR ∨ d = fR ∨ d = nfR ∨ d = rR ∨ d = t1R ∨ d = t2R)
    (gcdStepProg dst bR oneR fR nfR rR t1R t2R)
    (by
      intro x hx; simp only [gcdStepProg, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (2 * (Nat.log2 L + 1))
  rcases hins with (rfl | rfl | rfl) | h
  all_goals first | simp | exact hrep ins h

private lemma Nat.evalArithProgFrom_gcdStepProg {k W : ℕ} (env : ArithEnv k)
    {aR bR oneR fR nfR rR t1R t2R : Fin W}
    (hnd : List.Nodup [aR, bR, oneR, fR, nfR, rR, t1R, t2R])
    (regs : Fin W → ℕ) (h1 : regs oneR = 1) :
    let regs' := evalArithProgFrom env regs (gcdStepProg aR bR oneR fR nfR rR t1R t2R)
    regs' oneR = 1 ∧ (regs' aR, regs' bR) = euclidPairStep (regs aR, regs bR) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hab, ha1, haf, han, har, ha_t1, ha_t2⟩, ⟨hb1, hbf, hbn, hbr, hb_t1, hb_t2⟩,
    ⟨h1f, h1n, h1r, h1_t1, h1_t2⟩, ⟨hfn, hfr, hf_t1, hf_t2⟩, ⟨hnr, hn_t1, hn_t2⟩,
    ⟨hr_t1, hr_t2⟩, ht12, _⟩
  let p1 : List (ArithInstr k W) :=
    [.add t1R bR oneR, .div t2R oneR t1R, .sub fR oneR t2R, .sub nfR oneR fR]
  let p2 : List (ArithInstr k W) := [.mod rR aR bR]
  let p3 : List (ArithInstr k W) := [.mul t1R fR bR, .mul t2R nfR aR, .add aR t1R t2R]
  let p4 : List (ArithInstr k W) := [.mul bR fR rR]
  have hsplit : gcdStepProg aR bR oneR fR nfR rR t1R t2R = p1 ++ p2 ++ p3 ++ p4 := rfl
  dsimp only
  rw [hsplit, evalArithProgFrom_append, evalArithProgFrom_append, evalArithProgFrom_append]
  set s1 := evalArithProgFrom env regs p1
  have hp1 : ∀ r, r ≠ t1R → r ≠ t2R → r ≠ fR → r ≠ nfR → s1 r = regs r := by
    intro r h1' h2' h3' h4'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [p1, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hs1_fn : s1 fR = (if regs bR = 0 then 0 else 1) ∧
      s1 nfR = 1 - (if regs bR = 0 then 0 else 1) :=
    eval_isPos_quad env regs bR h1 hfn h1f h1_t2 h1_t1
  set s2 := evalArithProgFrom env s1 p2
  have hp2 : ∀ r, r ≠ rR → s2 r = s1 r := by
    intro r h1'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [p2, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl; exact Ne.symm h1'
  have hs2_r : s2 rR = regs aR % regs bR := by
    simp only [s2, p2, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mod,
      Function.update_self, hp1 aR ha_t1 ha_t2 haf han, hp1 bR hb_t1 hb_t2 hbf hbn]
  set s3 := evalArithProgFrom env s2 p3
  have hp3 : ∀ r, r ≠ t1R → r ≠ t2R → r ≠ aR → s3 r = s2 r := by
    intro r h1' h2' h3'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [p3, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hs3_a : s3 aR = s2 fR * s2 bR + s2 nfR * s2 aR := eval_select_triple env s2 ht12 hn_t1 ha_t1
  have hs3_1 : s3 oneR = 1 := by
    rw [hp3 oneR h1_t1 h1_t2 (Ne.symm ha1), hp2 oneR h1r, hp1 oneR h1_t1 h1_t2 h1f h1n, h1]
  have hs3_f : s3 fR = if regs bR = 0 then 0 else 1 := by
    rw [hp3 fR hf_t1 hf_t2 (Ne.symm haf), hp2 fR hfr]; exact hs1_fn.1
  have hs3_r : s3 rR = regs aR % regs bR := by rw [hp3 rR hr_t1 hr_t2 (Ne.symm har), hs2_r]
  refine ⟨by simp only [p4, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
      Function.update_of_ne (Ne.symm hb1), hs3_1], ?_⟩
  simp only [p4, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
    Function.update_of_ne hab, Function.update_self, hs3_a, hs3_f, hs3_r,
    hp2 fR hfr, hp2 nfR hnr, hp2 aR har, hp2 bR hbr,
    hp1 aR ha_t1 ha_t2 haf han, hp1 bR hb_t1 hb_t2 hbf hbn, hs1_fn.1, hs1_fn.2]
  unfold euclidPairStep; split_ifs with hb0 <;> simp [hb0]

/-- Correctness of `boundedGcdProg`: computes `Nat.gcd (init xR) (init yR)` into `dst` whenever
`init yR ≤ L`, with pairwise distinct working registers `[dst, bR, oneR, fR, nfR, rR, t1R, t2R]`
and `xR ≠ bR`. -/
theorem Nat.evalArithProgFrom_boundedGcdProg {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    {dst xR yR bR oneR fR nfR rR t1R t2R : Fin W}
    (hnd : List.Nodup [dst, bR, oneR, fR, nfR, rR, t1R, t2R])
    (hxb : xR ≠ bR) {L : ℕ} (hyL : init yR ≤ L) :
    evalArithProgFrom env init (boundedGcdProg dst xR yR bR oneR fR nfR rR t1R t2R L) dst =
      Nat.gcd (init xR) (init yR) := by
  have hrounds_fn : ∀ N regs, regs oneR = 1 →
      let regs' := evalArithProgFrom env regs
        (List.replicate N (gcdStepProg dst bR oneR fR nfR rR t1R t2R)).flatten
      (regs' dst, regs' bR) = euclidPairStep^[N] (regs dst, regs bR) := by
    intro N; induction N with
    | zero => intro regs _; simp
    | succ N ih =>
      intro regs h1; dsimp only
      rw [List.replicate_succ, List.flatten_cons, evalArithProgFrom_append]
      have hstep := evalArithProgFrom_gcdStepProg env hnd regs h1
      rw [ih _ hstep.1, hstep.2, Function.iterate_succ_apply]
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  rcases hnd' with ⟨⟨hdb, hd1, _, _, _, _, _⟩, ⟨hb1, _, _, _, _, _⟩, _, _, _, _, _, _⟩
  rw [boundedGcdProg, evalArithProgFrom_append]
  set regs₀ := evalArithProgFrom env init [.copy bR yR, .copy dst xR, .loadOne oneR]
  have hregs₀ : regs₀ dst = init xR ∧ regs₀ bR = init yR ∧ regs₀ oneR = 1 := by
    simp only [regs₀, evalArithProgFrom_cons, evalArithProgFrom_nil,
      ArithInstr.step_copy, ArithInstr.step_loadOne, Function.update_self,
      Function.update_of_ne hxb, Function.update_of_ne hd1, Function.update_of_ne hb1,
      Function.update_of_ne (Ne.symm hdb), and_self]
  have hrounds := hrounds_fn (2 * (Nat.log2 L + 1)) regs₀ hregs₀.2.2
  have hL_lt : init yR < 2 ^ (Nat.log2 L + 1) := by
    have hlog : L < 2 ^ (Nat.log2 L + 1) := by
      cases L with | zero => simp | succ m => exact Nat.lt_log2_self
    exact lt_of_le_of_lt hyL hlog
  have hpair : (regs₀ dst, regs₀ bR) = (init xR, init yR) := Prod.ext hregs₀.1 hregs₀.2.1
  have hsnd0 : (euclidPairStep^[2 * (Nat.log2 L + 1)] (init xR, init yR)).2 = 0 :=
    euclidPairStep_iter_snd_eq_zero (Nat.log2 L + 1) (init xR, init yR) hL_lt
  have hgcd := euclidPairStep_iter_gcd (2 * (Nat.log2 L + 1)) (init xR, init yR)
  rw [hsnd0, Nat.gcd_zero_right] at hgcd
  have hfst := congrArg Prod.fst hrounds; dsimp only at hfst; rw [hfst, hpair, hgcd]

/-- Instruction count bound for `boundedGcdProg`: at most `18 * Nat.log2 L + 21`. -/
theorem Nat.boundedGcdProg_length_le {k W : ℕ}
    (dst xR yR bR oneR fR nfR rR t1R t2R : Fin W) (L : ℕ) :
    (boundedGcdProg (k := k) dst xR yR bR oneR fR nfR rR t1R t2R L).length ≤
      18 * Nat.log2 L + 21 := by
  simp only [boundedGcdProg, List.length_append, List.length_cons, List.length_nil,
    list_repeat_length, gcdStepProg]; omega

private def Nat.invModStateStep (M : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if s.2.1 = 0 then s
  else (s.2.1, s.1 % s.2.1, s.2.2.2, (s.2.2.1 + (M - ((s.1 / s.2.1 % M) * s.2.2.2) % M)) % M)

private lemma Nat.invModStateStep_iter_pair (M n : ℕ) (s : ℕ × ℕ × ℕ × ℕ) :
    (((invModStateStep M)^[n] s).1, ((invModStateStep M)^[n] s).2.1) =
      euclidPairStep^[n] (s.1, s.2.1) := by
  have h1 : ∀ t, ((invModStateStep M t).1, (invModStateStep M t).2.1) =
      euclidPairStep (t.1, t.2.1) := by
    intro t; unfold invModStateStep euclidPairStep; split_ifs <;> rfl
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h1]

private lemma Nat.invModStateStep_iter_preserves_inv {M w : ℕ} (hM : 0 < M) (n : ℕ)
    {s : ℕ × ℕ × ℕ × ℕ} (hu₀ : s.2.2.1 < M) (hu₁ : s.2.2.2 < M)
    (hinv₀ : s.2.2.1 * w ≡ s.1 [MOD M]) (hinv₁ : s.2.2.2 * w ≡ s.2.1 [MOD M]) :
    let s' := (invModStateStep M)^[n] s
    s'.2.2.1 < M ∧ s'.2.2.2 < M ∧
    s'.2.2.1 * w ≡ s'.1 [MOD M] ∧ s'.2.2.2 * w ≡ s'.2.1 [MOD M] := by
  have hstep : ∀ a b u₀ u₁, u₀ < M → u₁ < M → u₀ * w ≡ a [MOD M] → u₁ * w ≡ b [MOD M] →
      let s' := invModStateStep M (a, b, u₀, u₁)
      s'.2.2.1 < M ∧ s'.2.2.2 < M ∧
      s'.2.2.1 * w ≡ s'.1 [MOD M] ∧ s'.2.2.2 * w ≡ s'.2.1 [MOD M] := by
    intro a b u₀ u₁ hu₀' hu₁' h0' h1'; dsimp only [invModStateStep]; split_ifs with hb
    · exact ⟨hu₀', hu₁', h0', h1'⟩
    · refine ⟨hu₁', Nat.mod_lt _ hM, h1', ?_⟩
      set q := a / b; set r := a % b; set qu₁ := ((q % M) * u₁) % M
      have hq_mod : q * (u₁ * w) ≡ qu₁ * w [MOD M] := by
        have h1 : q * u₁ ≡ qu₁ [MOD M] :=
          ((Nat.mod_modEq q M).symm.mul_right u₁).trans (Nat.mod_modEq _ M).symm
        simpa [mul_assoc] using h1.mul_right w
      have hdiv : q * b + r = a := by simpa [q, r, mul_comm] using Nat.div_add_mod a b
      have hsum : (u₀ + (M - qu₁)) * w + qu₁ * w = u₀ * w + M * w := by
        have hsub : (M - qu₁) * w + qu₁ * w = M * w := by
          rw [← add_mul, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hM))]
        linarith [add_mul u₀ (M - qu₁) w]
      have htarget : ((u₀ + (M - qu₁)) % M) * w + q * b ≡ u₀ * w + M * w [MOD M] := by
        have hL : ((u₀ + (M - qu₁)) % M) * w ≡ (u₀ + (M - qu₁)) * w [MOD M] :=
          (Nat.mod_modEq _ M).mul_right w
        have hR : q * b ≡ qu₁ * w [MOD M] := (h1'.symm.mul_left q).trans hq_mod
        rw [← hsum]; exact hL.add hR
      have hMw : u₀ * w + M * w ≡ u₀ * w [MOD M] := by
        change (u₀ * w + M * w) % M = (u₀ * w) % M; rw [Nat.add_mul_mod_self_left]
      have htarget2 := htarget.trans (hMw.trans h0')
      rw [← hdiv, add_comm (q * b) r] at htarget2
      exact Nat.ModEq.add_right_cancel' (q * b) htarget2
  induction n generalizing s with
  | zero => exact ⟨hu₀, hu₁, hinv₀, hinv₁⟩
  | succ n ih =>
    rcases s with ⟨a, b, u₀, u₁⟩; dsimp only at hu₀ hu₁ hinv₀ hinv₁ ⊢
    rw [Function.iterate_succ_apply]
    have h1 := hstep a b u₀ u₁ hu₀ hu₁ hinv₀ hinv₁; exact ih h1.1 h1.2.1 h1.2.2.1 h1.2.2.2

/-- One branchless extended Euclidean step maintaining `(aR, bR, u0R, u1R)` modulo `mR`, assuming
`oneR = 1`. -/
def Nat.invModStepProg {k W : ℕ}
    (mR aR bR u0R u1R oneR fR nfR qR rR t1R t2R : Fin W) : List (ArithInstr k W) :=
  [.add t1R bR oneR, .div t2R oneR t1R, .sub fR oneR t2R, .sub nfR oneR fR,
   .div qR aR bR, .mod rR aR bR, .mod qR qR mR, .mul t1R qR u1R,
   .mod t1R t1R mR, .sub t1R mR t1R, .add t1R u0R t1R, .mod t1R t1R mR,
   .mul t2R fR bR, .mul qR nfR aR, .add aR t2R qR, .mul bR fR rR,
   .mul t2R fR u1R, .mul qR nfR u0R, .add u0R t2R qR,
   .mul t2R fR t1R, .mul qR nfR u1R, .add u1R t2R qR]

/-- Branchless bounded modular inversion program computing `((init wR : ZMod (init mR))⁻¹).val`
into `dst` whenever `init wR ≤ L`, `1 ≤ init mR`, and `Nat.Coprime (init wR) (init mR)` (returning
`0` when `init mR = 1`). Uses 10 scratch registers `aR, bR, u1R, oneR, fR, nfR, qR, rR, t1R, t2R`
and stores the tracking variable `u₀` directly in `dst`. -/
def Nat.boundedInvModProg {k W : ℕ}
    (dst wR mR aR bR u1R oneR fR nfR qR rR t1R t2R : Fin W) (L : ℕ) :
    List (ArithInstr k W) :=
  [.copy aR mR, .mod bR wR mR, .loadZero dst, .loadOne oneR, .mod u1R oneR mR] ++
    (List.replicate (2 * (Nat.log2 L + 1))
      (invModStepProg mR aR bR dst u1R oneR fR nfR qR rR t1R t2R)).flatten ++
    [.sub t1R mR oneR, .add t1R t1R oneR, .div t2R oneR t1R, .sub fR oneR t2R, .mul dst dst fR]

/-- Every instruction in `boundedInvModProg` writes only to `dst` or the 10 scratch registers. -/
theorem Nat.boundedInvModProg_dst_mem {k W : ℕ}
    (dst wR mR aR bR u1R oneR fR nfR qR rR t1R t2R : Fin W) (L : ℕ) :
    ∀ ins ∈ boundedInvModProg (k := k) dst wR mR aR bR u1R oneR fR nfR qR rR t1R t2R L,
      ins.dst = dst ∨ ins.dst = aR ∨ ins.dst = bR ∨ ins.dst = u1R ∨
      ins.dst = oneR ∨ ins.dst = fR ∨ ins.dst = nfR ∨ ins.dst = qR ∨
      ins.dst = rR ∨ ins.dst = t1R ∨ ins.dst = t2R := by
  intro ins hins
  simp only [boundedInvModProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  have hrep := list_repeat_dst_mem (k := k)
    (P := fun d ↦ d = dst ∨ d = aR ∨ d = bR ∨ d = u1R ∨ d = oneR ∨ d = fR ∨
      d = nfR ∨ d = qR ∨ d = rR ∨ d = t1R ∨ d = t2R)
    (invModStepProg mR aR bR dst u1R oneR fR nfR qR rR t1R t2R)
    (by
      intro x hx; simp only [invModStepProg, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (2 * (Nat.log2 L + 1))
  rcases hins with ((rfl | rfl | rfl | rfl | rfl) | h) | (rfl | rfl | rfl | rfl | rfl)
  all_goals first | simp | exact hrep ins h

private lemma Nat.evalArithProgFrom_invModStepProg {k W : ℕ} (env : ArithEnv k)
    {mR aR bR u0R u1R oneR fR nfR qR rR t1R t2R : Fin W}
    (hnd : List.Nodup [mR, aR, bR, u0R, u1R, oneR, fR, nfR, qR, rR, t1R, t2R])
    (regs : Fin W → ℕ) (h1 : regs oneR = 1) :
    let regs' := evalArithProgFrom env regs
      (invModStepProg mR aR bR u0R u1R oneR fR nfR qR rR t1R t2R)
    regs' mR = regs mR ∧ regs' oneR = 1 ∧
    (regs' aR, regs' bR, regs' u0R, regs' u1R) =
      invModStateStep (regs mR) (regs aR, regs bR, regs u0R, regs u1R) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hma, hmb, hmu0, hmu1, hm1, hmf, hmn, hmq, hmr, hmt1, hmt2⟩,
    ⟨hab, hau0, hau1, ha1, haf, han, haq, har, hat1, hat2⟩,
    ⟨hbu0, hbu1, hb1, hbf, hbn, hbq, hbr, hbt1, hbt2⟩,
    ⟨hu01, hu0_1, hu0f, hu0n, hu0q, hu0r, hu0t1, hu0t2⟩,
    ⟨hu1_1, hu1f, hu1n, hu1q, hu1r, hu1t1, hu1t2⟩, ⟨h1f, h1n, h1q, h1r, h1t1, h1t2⟩,
    ⟨hfn, hfq, hfr, hft1, hft2⟩, ⟨hnq, hnr, hnt1, hnt2⟩, ⟨hqr, hqt1, hqt2⟩,
    ⟨hrt1, hrt2⟩, ht12, _⟩
  let pA : List (ArithInstr k W) :=
    [.add t1R bR oneR, .div t2R oneR t1R, .sub fR oneR t2R, .sub nfR oneR fR]
  let pB : List (ArithInstr k W) :=
    [.div qR aR bR, .mod rR aR bR, .mod qR qR mR, .mul t1R qR u1R,
     .mod t1R t1R mR, .sub t1R mR t1R, .add t1R u0R t1R, .mod t1R t1R mR]
  let pC1 : List (ArithInstr k W) := [.mul t2R fR bR, .mul qR nfR aR, .add aR t2R qR]
  let pC2 : List (ArithInstr k W) := [.mul bR fR rR]
  let pC3 : List (ArithInstr k W) := [.mul t2R fR u1R, .mul qR nfR u0R, .add u0R t2R qR]
  let pC4 : List (ArithInstr k W) := [.mul t2R fR t1R, .mul qR nfR u1R, .add u1R t2R qR]
  have hsplit : invModStepProg mR aR bR u0R u1R oneR fR nfR qR rR t1R t2R =
      pA ++ pB ++ pC1 ++ pC2 ++ pC3 ++ pC4 := rfl
  dsimp only
  rw [hsplit, evalArithProgFrom_append, evalArithProgFrom_append, evalArithProgFrom_append,
    evalArithProgFrom_append, evalArithProgFrom_append]
  set sA := evalArithProgFrom env regs pA
  have hpA : ∀ r, r ≠ t1R → r ≠ t2R → r ≠ fR → r ≠ nfR → sA r = regs r := by
    intro r h1' h2' h3' h4'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [pA, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hsA_fn := eval_isPos_quad env regs bR h1 hfn h1f h1t2 h1t1
  set sB := evalArithProgFrom env sA pB
  have hpB : ∀ r, r ≠ qR → r ≠ rR → r ≠ t1R → sB r = sA r := by
    intro r h1' h2' h3'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [pB, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hsB_m : sB mR = regs mR := (hpB mR hmq hmr hmt1).trans (hpA mR hmt1 hmt2 hmf hmn)
  have hsB_1 : sB oneR = 1 := (hpB oneR h1q h1r h1t1).trans ((hpA oneR h1t1 h1t2 h1f h1n).trans h1)
  have hsB_a : sB aR = regs aR := (hpB aR haq har hat1).trans (hpA aR hat1 hat2 haf han)
  have hsB_b : sB bR = regs bR := (hpB bR hbq hbr hbt1).trans (hpA bR hbt1 hbt2 hbf hbn)
  have hsB_u0 : sB u0R = regs u0R := (hpB u0R hu0q hu0r hu0t1).trans (hpA u0R hu0t1 hu0t2 hu0f hu0n)
  have hsB_u1 : sB u1R = regs u1R := (hpB u1R hu1q hu1r hu1t1).trans (hpA u1R hu1t1 hu1t2 hu1f hu1n)
  have hsB_f : sB fR = if regs bR = 0 then 0 else 1 := (hpB fR hfq hfr hft1).trans hsA_fn.1
  have hsB_nf : sB nfR = 1 - (if regs bR = 0 then 0 else 1) := (hpB nfR hnq hnr hnt1).trans hsA_fn.2
  have hsB_r : sB rR = regs aR % regs bR := by
    simp only [sB, pB, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_div,
      ArithInstr.step_mod, ArithInstr.step_mul, ArithInstr.step_sub, ArithInstr.step_add,
      Function.update_self, Function.update_of_ne hrt1, Function.update_of_ne (Ne.symm hqr),
      Function.update_of_ne haq, Function.update_of_ne hbq,
      hpA aR hat1 hat2 haf han, hpA bR hbt1 hbt2 hbf hbn]
  have hsB_t1 : sB t1R =
      (regs u0R + (regs mR - ((regs aR / regs bR) % regs mR * regs u1R) % regs mR)) % regs mR := by
    simp only [sB, pB, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_div,
      ArithInstr.step_mod, ArithInstr.step_mul, ArithInstr.step_sub, ArithInstr.step_add,
      Function.update_self, Function.update_of_ne hqr, Function.update_of_ne hmr,
      Function.update_of_ne hmq, Function.update_of_ne hmt1, Function.update_of_ne hu1q,
      Function.update_of_ne hu1r, Function.update_of_ne hu0t1, Function.update_of_ne hu0q,
      Function.update_of_ne hu0r, hpA aR hat1 hat2 haf han, hpA bR hbt1 hbt2 hbf hbn,
      hpA mR hmt1 hmt2 hmf hmn, hpA u0R hu0t1 hu0t2 hu0f hu0n, hpA u1R hu1t1 hu1t2 hu1f hu1n]
  set sC1 := evalArithProgFrom env sB pC1
  have hpC1 : ∀ r, r ≠ t2R → r ≠ qR → r ≠ aR → sC1 r = sB r := by
    intro r h1' h2' h3'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [pC1, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hsC1_a : sC1 aR = sB fR * sB bR + sB nfR * sB aR :=
    eval_select_triple env sB (Ne.symm hqt2) hnt2 hat2
  set sC2 := evalArithProgFrom env sC1 pC2
  have hpC2 : ∀ r, r ≠ bR → sC2 r = sC1 r := by
    intro r h1'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [pC2, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl; exact Ne.symm h1'
  have hsC2_b : sC2 bR = sB fR * sB rR := by
    simp only [sC2, pC2, evalArithProgFrom_cons, evalArithProgFrom_nil, ArithInstr.step_mul,
      Function.update_self, hpC1 fR hft2 hfq (Ne.symm haf),
      hpC1 rR hrt2 (Ne.symm hqr) (Ne.symm har)]
  set sC3 := evalArithProgFrom env sC2 pC3
  have hpC3 : ∀ r, r ≠ t2R → r ≠ qR → r ≠ u0R → sC3 r = sC2 r := by
    intro r h1' h2' h3'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [pC3, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hsC3_u0 : sC3 u0R = sB fR * sB u1R + sB nfR * sB u0R := by
    have hsel : sC3 u0R = sC2 fR * sC2 u1R + sC2 nfR * sC2 u0R :=
      eval_select_triple env sC2 (Ne.symm hqt2) hnt2 hu0t2
    rw [hsel, hpC2 fR (Ne.symm hbf), hpC1 fR hft2 hfq (Ne.symm haf),
      hpC2 u1R (Ne.symm hbu1), hpC1 u1R hu1t2 hu1q (Ne.symm hau1),
      hpC2 nfR (Ne.symm hbn), hpC1 nfR hnt2 hnq (Ne.symm han),
      hpC2 u0R (Ne.symm hbu0), hpC1 u0R hu0t2 hu0q (Ne.symm hau0)]
  set sC4 := evalArithProgFrom env sC3 pC4
  have hpC4 : ∀ r, r ≠ t2R → r ≠ qR → r ≠ u1R → sC4 r = sC3 r := by
    intro r h1' h2' h3'; apply evalArithProgFrom_eq_of_forall_dst_ne
    intro ins hins; simp only [pC4, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl <;> exact Ne.symm ‹_›
  have hsC4_u1 : sC4 u1R = sB fR * sB t1R + sB nfR * sB u1R := by
    have hsel : sC4 u1R = sC3 fR * sC3 t1R + sC3 nfR * sC3 u1R :=
      eval_select_triple env sC3 (Ne.symm hqt2) hnt2 hu1t2
    rw [hsel, hpC3 fR hft2 hfq (Ne.symm hu0f), hpC2 fR (Ne.symm hbf),
      hpC1 fR hft2 hfq (Ne.symm haf), hpC3 t1R ht12 (Ne.symm hqt1) (Ne.symm hu0t1),
      hpC2 t1R (Ne.symm hbt1), hpC1 t1R ht12 (Ne.symm hqt1) (Ne.symm hat1),
      hpC3 nfR hnt2 hnq (Ne.symm hu0n), hpC2 nfR (Ne.symm hbn),
      hpC1 nfR hnt2 hnq (Ne.symm han), hpC3 u1R hu1t2 hu1q (Ne.symm hu01),
      hpC2 u1R (Ne.symm hbu1), hpC1 u1R hu1t2 hu1q (Ne.symm hau1)]
  refine ⟨by rw [hpC4 mR hmt2 hmq hmu1, hpC3 mR hmt2 hmq hmu0,
      hpC2 mR hmb, hpC1 mR hmt2 hmq hma, hsB_m],
    by rw [hpC4 oneR h1t2 h1q (Ne.symm hu1_1), hpC3 oneR h1t2 h1q (Ne.symm hu0_1),
      hpC2 oneR (Ne.symm hb1), hpC1 oneR h1t2 h1q (Ne.symm ha1), hsB_1], ?_⟩
  rw [hpC4 aR hat2 haq hau1, hpC3 aR hat2 haq hau0, hpC2 aR hab, hsC1_a,
    hpC4 bR hbt2 hbq hbu1, hpC3 bR hbt2 hbq hbu0, hsC2_b,
    hpC4 u0R hu0t2 hu0q hu01, hsC3_u0, hsC4_u1,
    hsB_f, hsB_nf, hsB_a, hsB_b, hsB_u0, hsB_u1, hsB_r, hsB_t1]
  unfold invModStateStep; split_ifs with hb0 <;> simp [hb0]

/-- Correctness of `boundedInvModProg`: computes `((init wR : ZMod (init mR))⁻¹).val` into `dst`
whenever `init wR ≤ L`, `1 ≤ init mR`, and `Nat.Coprime (init wR) (init mR)`, with pairwise
distinct registers `[mR, aR, bR, dst, u1R, oneR, fR, nfR, qR, rR, t1R, t2R]` and `wR ≠ aR`. -/
theorem Nat.evalArithProgFrom_boundedInvModProg {k W : ℕ} (env : ArithEnv k) (init : Fin W → ℕ)
    {dst wR mR aR bR u1R oneR fR nfR qR rR t1R t2R : Fin W}
    (hnd : List.Nodup [mR, aR, bR, dst, u1R, oneR, fR, nfR, qR, rR, t1R, t2R])
    (hwa : wR ≠ aR) {L : ℕ} (hwL : init wR ≤ L) (hm : 1 ≤ init mR)
    (hcop : Nat.Coprime (init wR) (init mR)) :
    evalArithProgFrom env init
      (boundedInvModProg dst wR mR aR bR u1R oneR fR nfR qR rR t1R t2R L) dst =
      ((init wR : ZMod (init mR))⁻¹).val := by
  have hrounds_fn : ∀ N regs, regs oneR = 1 →
      let regs' := evalArithProgFrom env regs
        (List.replicate N (invModStepProg mR aR bR dst u1R oneR fR nfR qR rR t1R t2R)).flatten
      regs' mR = regs mR ∧ regs' oneR = 1 ∧
      (regs' aR, regs' bR, regs' dst, regs' u1R) =
        (invModStateStep (regs mR))^[N] (regs aR, regs bR, regs dst, regs u1R) := by
    intro N; induction N with
    | zero => intro regs h1; exact ⟨rfl, h1, rfl⟩
    | succ N ih =>
      intro regs h1; dsimp only
      rw [List.replicate_succ, List.flatten_cons, evalArithProgFrom_append]
      have hstep := evalArithProgFrom_invModStepProg env hnd regs h1
      rcases ih _ hstep.2.1 with ⟨hm', h1', hs'⟩
      refine ⟨hm'.trans hstep.1, h1', ?_⟩
      rw [hs', hstep.1, hstep.2.2, Function.iterate_succ_apply]
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  rcases hnd' with ⟨⟨hma, hmb, hmd, hmu1, hm1, hmf, _, _, _, hmt1, hmt2⟩,
    ⟨hab, had, hau1, ha1, _, _, _, _, _, _⟩, ⟨hbd, hbu1, hb1, _, _, _, _, _, _⟩,
    ⟨hdu1, hd1, hdf, _, _, _, hdt1, hdt2⟩, ⟨hu1_1, _, _, _, _, _, _⟩,
    ⟨h1f, _, _, _, h1t1, h1t2⟩, _, _, _, _, _, _⟩
  rw [boundedInvModProg, evalArithProgFrom_append, evalArithProgFrom_append]
  set regs₀ := evalArithProgFrom env init
    [.copy aR mR, .mod bR wR mR, .loadZero dst, .loadOne oneR, .mod u1R oneR mR]
  have hregs₀ : regs₀ mR = init mR ∧ regs₀ aR = init mR ∧ regs₀ bR = init wR % init mR ∧
      regs₀ dst = 0 ∧ regs₀ u1R = 1 % init mR ∧ regs₀ oneR = 1 := by
    simp only [regs₀, evalArithProgFrom_cons, evalArithProgFrom_nil,
      ArithInstr.step_copy, ArithInstr.step_mod, ArithInstr.step_loadZero, ArithInstr.step_loadOne,
      Function.update_self, Function.update_of_ne hwa,
      Function.update_of_ne hma, Function.update_of_ne hmb, Function.update_of_ne hmd,
      Function.update_of_ne hmu1, Function.update_of_ne hm1,
      Function.update_of_ne hab, Function.update_of_ne had, Function.update_of_ne hau1,
      Function.update_of_ne ha1, Function.update_of_ne hbd, Function.update_of_ne hbu1,
      Function.update_of_ne hb1, Function.update_of_ne hdu1, Function.update_of_ne hd1,
      Function.update_of_ne (Ne.symm hu1_1), and_self]
  rcases hregs₀ with ⟨hm₀, ha₀, hb₀, hd₀, hu1₀, h1₀⟩
  set N := 2 * (Nat.log2 L + 1)
  set regs₁ := evalArithProgFrom env regs₀
    (List.replicate N (invModStepProg mR aR bR dst u1R oneR fR nfR qR rR t1R t2R)).flatten
    with hregs₁_def
  have hrounds := hrounds_fn N regs₀ h1₀; rw [← hregs₁_def] at hrounds
  rcases hrounds with ⟨hm₁, h1₁, hstate₁⟩
  have hm₁' : regs₁ mR = init mR := hm₁.trans hm₀
  have hpost : evalArithProgFrom env regs₁
      [.sub t1R mR oneR, .add t1R t1R oneR, .div t2R oneR t1R,
       .sub fR oneR t2R, .mul dst dst fR] dst =
      regs₁ dst * (if init mR - 1 = 0 then 0 else 1) := by
    simp only [evalArithProgFrom_cons, evalArithProgFrom_nil,
      ArithInstr.step_sub, ArithInstr.step_add, ArithInstr.step_div, ArithInstr.step_mul,
      Function.update_self, Function.update_of_ne h1t1, Function.update_of_ne h1t2,
      Function.update_of_ne hdf, Function.update_of_ne hdt2,
      Function.update_of_ne hdt1, hm₁', h1₁, isPos_nat_formula]
  rw [hpost]; by_cases hm1eq : init mR = 1
  · rw [hm1eq]; simp only [Nat.sub_self, ↓reduceIte, mul_zero]
    exact (ZMod.val_eq_zero ((init wR : ZMod 1)⁻¹) |>.mpr (Subsingleton.elim _ _)).symm
  · have hsubne : init mR - 1 ≠ 0 := by omega
    simp only [hsubne, ↓reduceIte, mul_one]; have hmpos : 0 < init mR := by omega
    have hinit_inv : regs₀ dst < init mR ∧ regs₀ u1R < init mR ∧
        regs₀ dst * init wR ≡ regs₀ aR [MOD init mR] ∧
        regs₀ u1R * init wR ≡ regs₀ bR [MOD init mR] := by
      refine ⟨by rw [hd₀]; exact hmpos, by rw [hu1₀]; exact Nat.mod_lt _ hmpos, ?_, ?_⟩
      · rw [hd₀, ha₀, zero_mul]; change 0 % init mR = init mR % init mR; simp
      · rw [hu1₀, hb₀]
        change ((1 % init mR) * init wR) % init mR = (init wR % init mR) % init mR
        rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul]
    have hinv_final :=
      invModStateStep_iter_preserves_inv (s := (regs₀ aR, regs₀ bR, regs₀ dst, regs₀ u1R))
        hmpos N hinit_inv.1 hinit_inv.2.1 hinit_inv.2.2.1 hinit_inv.2.2.2
    rw [hm₀] at hstate₁; rw [← hstate₁] at hinv_final; dsimp only at hinv_final
    have hpair_final := invModStateStep_iter_pair (init mR) N
      (regs₀ aR, regs₀ bR, regs₀ dst, regs₀ u1R)
    rw [← hstate₁] at hpair_final; dsimp only at hpair_final
    have hb0_lt : regs₀ bR < 2 ^ (Nat.log2 L + 1) := by
      have hlog : L < 2 ^ (Nat.log2 L + 1) := by
        cases L with | zero => simp | succ m => exact Nat.lt_log2_self
      have hmod_le : init wR % init mR ≤ init wR := Nat.mod_le _ _
      rw [hb₀]; omega
    have hb_final_zero : regs₁ bR = 0 := by
      have hsnd := congrArg Prod.snd hpair_final; dsimp only at hsnd; rw [hsnd]
      exact euclidPairStep_iter_snd_eq_zero (Nat.log2 L + 1) (regs₀ aR, regs₀ bR) hb0_lt
    have ha_final_one : regs₁ aR = 1 := by
      have hgcd := euclidPairStep_iter_gcd N (regs₀ aR, regs₀ bR)
      rw [← hpair_final] at hgcd; dsimp only at hgcd
      rw [hb_final_zero, Nat.gcd_zero_right, ha₀, hb₀] at hgcd
      have hcop' : Nat.gcd (init mR) (init wR % init mR) = 1 := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
      exact hgcd.trans hcop'
    have hmod_eq : regs₁ dst * init wR ≡ 1 [MOD init mR] := by
      rw [ha_final_one] at hinv_final; exact hinv_final.2.2.1
    have hcast : ((regs₁ dst : ℕ) : ZMod (init mR)) * (init wR : ZMod (init mR)) = 1 := by
      rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod (init mR))]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_eq
    have hinv_eq : (init wR : ZMod (init mR))⁻¹ = (regs₁ dst : ZMod (init mR)) :=
      ZMod.inv_eq_of_mul_eq_one (init mR) (init wR) (regs₁ dst) (by rw [mul_comm]; exact hcast)
    rw [hinv_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hinv_final.1]

/-- Instruction count bound for `boundedInvModProg`: at most `44 * Nat.log2 L + 54`. -/
theorem Nat.boundedInvModProg_length_le {k W : ℕ}
    (dst wR mR aR bR u1R oneR fR nfR qR rR t1R t2R : Fin W) (L : ℕ) :
    (boundedInvModProg (k := k) dst wR mR aR bR u1R oneR fR nfR qR rR t1R t2R L).length ≤
      44 * Nat.log2 L + 54 := by
  simp only [boundedInvModProg, List.length_append, List.length_cons, List.length_nil,
    list_repeat_length, invModStepProg]; omega




end Papers.arxiv_2401_10497

end
