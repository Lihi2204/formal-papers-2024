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

public import Papers.arxiv_2401_10497.FastModExpMemOpt

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverse-Pair Table Register-Machine Realization for Factored Modular Exponentiation

Operational register-machine formalization of Theorem 3.1 of Anay Aggarwal and
Manu Isaacs, *An Elementary Method For Fast Modular Exponentiation With Factored Modulus*
(`arXiv:2401.10497`), under standard Lean axioms.

Over `24 + 2 * F.truncLen t` registers, `tableFastModExpProg` precomputes the Hensel-lifted
inverse-pair table `(u_j, v_j)` for `0 ≤ j < F.truncLen t` in the prime-power case ($k = 1$,
$m = p_0^{e_0}$), achieving the log-free $O(H_{\mathcal{T}}(m) + t_0 \log p_0)$ step bound of
Theorem 3.1 (`tableFastModExpProg_length_le_prime_pow`). For composite moduli ($k \neq 1$) — where
the paper's recursive inverse-pair table and shrinking-modulus table lookup encounter structural
obstructions (`composite_hensel_obstruction_twenty_six`,
`composite_table_shrinking_modulus_obstruction_1458`, and the $\Omega(k \cdot H_{\mathcal{T}}(m))$
per-entry prime scan in Algorithm 2) — `tableFastModExpProg` executes the direct extended-Euclidean
path without dead table construction, matching Theorem 3.2's $(k + 1)$-free
$O(H_{\mathcal{T}}(m) \log(H_{\mathcal{T}}(m)) + \sum_{i=1}^k t_i \log p_i)$ step bound
(`tableFastModExpProg_length_le`).

## Main declarations

- `Papers.arxiv_2401_10497.tableFastModExpProg`: `(24 + 2 * F.truncLen t)`-register straight-line
  realization of Theorem 3.1.
- `Papers.arxiv_2401_10497.tableFastModExpProg_eval`: functional correctness
  `evalArithProg (toArithEnv F t a n) (tableFastModExpProg F t a n) ⟨0, _⟩ = a ^ n % F.modulus`.
- `Papers.arxiv_2401_10497.tableFastModExpProg_length_le_prime_pow`: prime-power ($k = 1$) step
  bound $53 \ell + 58 t_0 (\log_2 p_0 + 1) + 105$.
- `Papers.arxiv_2401_10497.tableFastModExpProg_length_le`: general $(k + 1)$-free
  composite-modulus step bound
  $98 \ell (\log_2 \ell + 1) + 58 \sum_{i=1}^k t_i (\log_2 p_i + 1) + 39 k + 81$.
- `Papers.arxiv_2401_10497.composite_hensel_obstruction_twenty_six` and
  `Papers.arxiv_2401_10497.composite_table_shrinking_modulus_obstruction_1458`: formal
  obstructions showing why Lemma 3.4 / Algorithm 2 and Algorithm 4's global inverse-pair table fail
  for composite moduli ($k \ge 2$).

## Source correspondence

- Section 3, Theorem 3.1 (`\label{main}`, lines 297–301, 331–346):
  `tableFastModExpProg`, `tableFastModExpProg_eval`, `tableFastModExpProg_length_le_prime_pow`,
  `tableFastModExpProg_length_le`.

## Formalization Notes

Incorporates the Hensel prime-power inverse-pair lift (`Nat.inversePair_prime_pow_hensel_rec`)
and shrinking-modulus binomial updates (`Nat.modBinom`) documented in
`Papers.arxiv_2401_10497.InversePairs`, and proves formal composite-modulus obstructions
(`composite_hensel_obstruction_twenty_six`,
`composite_table_shrinking_modulus_obstruction_1458`) explaining why Theorem 3.1's log-free
$O(H_{\mathcal{T}}(m) + \sum_{i=1}^k t_i \log p_i)$ claim holds for prime powers ($k = 1$) while
general composite moduli ($k \ge 2$) incur Theorem 3.2's
$O(H_{\mathcal{T}}(m) \log(H_{\mathcal{T}}(m)) + \sum_{i=1}^k t_i \log p_i)$ step bound; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10497

/-- Relabel register indices of an `ArithInstr` along a map `f : Fin W₁ → Fin W₂`. -/
def liftInstr {k W₁ W₂ : ℕ} (f : Fin W₁ → Fin W₂) :
    Nat.ArithInstr k W₁ → Nat.ArithInstr k W₂
  | .loadZero d => .loadZero (f d)
  | .loadOne d => .loadOne (f d)
  | .loadSlot d s => .loadSlot (f d) s
  | .copy d s => .copy (f d) (f s)
  | .add d s₁ s₂ => .add (f d) (f s₁) (f s₂)
  | .sub d s₁ s₂ => .sub (f d) (f s₁) (f s₂)
  | .mul d s₁ s₂ => .mul (f d) (f s₁) (f s₂)
  | .div d s₁ s₂ => .div (f d) (f s₁) (f s₂)
  | .mod d s₁ s₂ => .mod (f d) (f s₁) (f s₂)

private lemma liftInstr_dst {k W₁ W₂ : ℕ} (f : Fin W₁ → Fin W₂) (ins : Nat.ArithInstr k W₁) :
    (liftInstr f ins).dst = f ins.dst := by
  cases ins <;> rfl

private lemma evalArithProgFrom_liftInstr {k W₁ W₂ : ℕ} (f : Fin W₁ → Fin W₂)
    (hf : Function.Injective f) (env : Nat.ArithEnv k) (init : Fin W₂ → ℕ)
    (prog : List (Nat.ArithInstr k W₁)) (r : Fin W₁) :
    Nat.evalArithProgFrom env init (prog.map (liftInstr f)) (f r) =
      Nat.evalArithProgFrom env (fun x ↦ init (f x)) prog r := by
  induction prog generalizing init with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.map_cons, Nat.evalArithProgFrom_cons]
    rw [ih]; congr 1; ext x
    cases ins <;> simp only [liftInstr, Nat.ArithInstr.step_loadZero, Nat.ArithInstr.step_loadOne,
      Nat.ArithInstr.step_loadSlot, Nat.ArithInstr.step_copy, Nat.ArithInstr.step_add,
      Nat.ArithInstr.step_sub, Nat.ArithInstr.step_mul, Nat.ArithInstr.step_div,
      Nat.ArithInstr.step_mod, Function.update_apply, hf.eq_iff]

/-- Embed a working register index `r : Fin 24` into the `24 + 2 * ell` register file. -/
abbrev emb (ell : ℕ) (r : Fin 24) : Fin (24 + 2 * ell) := Fin.castAdd (2 * ell) r

/-- Table register storing `(Nat.inversePair F.modulus j).1` for `j < ell`. -/
abbrev uReg (ell j : ℕ) (hj : j < ell) : Fin (24 + 2 * ell) := ⟨24 + 2 * j, by omega⟩

/-- Table register storing `(Nat.inversePair F.modulus j).2` for `j < ell`. -/
abbrev vReg (ell j : ℕ) (hj : j < ell) : Fin (24 + 2 * ell) := ⟨24 + 2 * j + 1, by omega⟩

private lemma finRange_flatMap_eq {α : Type*} (n : ℕ) (f : Fin n → List α) :
    (List.finRange n).flatMap f =
      (List.range n).flatMap fun d ↦ if hd : d < n then f ⟨d, hd⟩ else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map, ih]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    congr 1
    refine List.flatMap_congr fun d hd ↦ ?_
    have hdn : d < n := List.mem_range.mp hd
    simp only [hdn, Nat.succ_lt_succ hdn, ↓reduceDIte]
    rfl

/-- Arithmetic-machine subprogram computing the `u_j` inverse-pair entry in `uReg ell j hj`
from earlier table entries `1 ≤ i < j` (using Hensel lifting when `k = 1`). -/
def tableEntryUPart {k : ℕ} (F : Nat.FactoredModulus k) (ell j : ℕ)
    (hj : j < ell) : List (Nat.ArithInstr k (24 + 2 * ell)) :=
  let v := Nat.primePartOf F.modulus j
  if j = 1 then
    [.loadOne (uReg ell j hj), .mod (uReg ell j hj) (uReg ell j hj) (emb ell reg1)]
  else if 1 < v then
    have hlt : j / v < ell := lt_of_le_of_lt (Nat.div_le_self j v) hj
    [.copy (uReg ell j hj) (uReg ell (j / v) hlt)]
  else if hmj : F.modulus ≤ j then
    have hlt : j % F.modulus < ell :=
      lt_of_lt_of_le (Nat.mod_lt j F.modulus_pos) (hmj.trans hj.le)
    [.copy (uReg ell j hj) (uReg ell (j % F.modulus) hlt)]
  else if hk1 : k = 1 ∧ 0 < j then
    have hr_lt : F.modulus % j < ell := lt_trans (Nat.mod_lt F.modulus hk1.2) hj
    [.div (emb ell reg11) (emb ell reg1) (emb ell reg15),
     .div (emb ell reg11) (emb ell reg11) (vReg ell (F.modulus % j) hr_lt),
     .mul (emb ell reg11) (emb ell reg11) (uReg ell (F.modulus % j) hr_lt),
     .mod (emb ell reg11) (emb ell reg11) (emb ell reg1),
     .sub (emb ell reg11) (emb ell reg1) (emb ell reg11),
     .mod (emb ell reg11) (emb ell reg11) (emb ell reg1),
     .mul (emb ell reg12) (emb ell reg15) (emb ell reg11),
     .mod (emb ell reg12) (emb ell reg12) (emb ell reg1),
     .add (emb ell reg13) (emb ell reg1) (emb ell reg1),
     .loadOne (emb ell reg14),
     .add (emb ell reg13) (emb ell reg13) (emb ell reg14),
     .add (emb ell reg13) (emb ell reg13) (emb ell reg14),
     .sub (emb ell reg13) (emb ell reg13) (emb ell reg12),
     .mod (emb ell reg13) (emb ell reg13) (emb ell reg1),
     .mul (emb ell reg11) (emb ell reg11) (emb ell reg13),
     .mod (uReg ell j hj) (emb ell reg11) (emb ell reg1)]
  else
    (Nat.boundedInvModProg reg11 reg15 reg1 reg12 reg13 reg14 reg16 reg17 reg18 reg19 reg20 reg21
      reg22 ell).map (liftInstr (emb ell)) ++ [.copy (uReg ell j hj) (emb ell reg11)]

/-- Arithmetic-machine subprogram populating both `(u_j, v_j) = Nat.inversePair F.modulus j`
for a single index `1 ≤ j < ell` and incrementing the loop counter `reg15`. -/
def tableEntryProg {k : ℕ} (F : Nat.FactoredModulus k) (ell j : ℕ)
    (hj : j < ell) : List (Nat.ArithInstr k (24 + 2 * ell)) :=
  let vPart : List (Nat.ArithInstr k (24 + 2 * ell)) :=
    [.loadOne (vReg ell j hj)] ++
      (List.finRange k).flatMap fun r ↦
        let e := algPadicVal j (F.primes r)
        if e = 0 then []
        else
          ([Nat.ArithInstr.loadSlot reg11 (.slotP r)] ++ Nat.constPowProg reg12 reg11 reg13 e).map
            (liftInstr (emb ell)) ++
            [.mul (vReg ell j hj) (vReg ell j hj) (emb ell reg12)]
  vPart ++ tableEntryUPart F ell j hj ++
    [.loadOne (emb ell reg14), .add (emb ell reg15) (emb ell reg15) (emb ell reg14)]

/-- Arithmetic-machine preprocessing routine populating the full inverse-pair table
`(u_j, v_j) = Nat.inversePair F.modulus j` for all `0 ≤ j < ell`. -/
def tableBuildProg {k : ℕ} (F : Nat.FactoredModulus k) (ell : ℕ) (hell : 1 ≤ ell) :
    List (Nat.ArithInstr k (24 + 2 * ell)) :=
  [.loadZero (uReg ell 0 hell), .loadZero (vReg ell 0 hell), .loadOne (emb ell reg15)] ++
    (List.finRange (ell - 1)).flatMap fun d ↦
      tableEntryProg F ell (d.val + 1) (by omega)

/-- Single-step arithmetic-machine binomial update for a prime-power modulus `m = p ^ e`
reading `(u_i, v_i)` directly from `uReg ell i hi` and `vReg ell i hi`. -/
def primePowTableBinomStepProg {k : ℕ} (ell i : ℕ) (hi : i < ell) :
    List (Nat.ArithInstr k (24 + 2 * ell)) :=
  [.mod (emb ell reg12) (emb ell reg5) (emb ell reg10),
   .add (emb ell reg12) (emb ell reg12) (emb ell reg10),
   .mod (emb ell reg13) (emb ell reg15) (emb ell reg10),
   .sub (emb ell reg12) (emb ell reg12) (emb ell reg13),
   .mod (emb ell reg12) (emb ell reg12) (emb ell reg10),
   .mul (emb ell reg12) (emb ell reg9) (emb ell reg12),
   .mod (emb ell reg12) (emb ell reg12) (emb ell reg10),
   .sub (emb ell reg11) (vReg ell i hi) (emb ell reg10),
   .sub (emb ell reg11) (vReg ell i hi) (emb ell reg11),
   .div (emb ell reg10) (emb ell reg10) (emb ell reg11),
   .div (emb ell reg12) (emb ell reg12) (emb ell reg11),
   .mod (emb ell reg13) (uReg ell i hi) (emb ell reg10),
   .mul (emb ell reg9) (emb ell reg12) (emb ell reg13),
   .mod (emb ell reg9) (emb ell reg9) (emb ell reg10),
   .mul (emb ell reg11) (emb ell reg9) (emb ell reg8),
   .add (emb ell reg0) (emb ell reg0) (emb ell reg11),
   .mod (emb ell reg0) (emb ell reg0) (emb ell reg1),
   .mul (emb ell reg8) (emb ell reg8) (emb ell reg7),
   .mod (emb ell reg8) (emb ell reg8) (emb ell reg1),
   .loadOne (emb ell reg14),
   .add (emb ell reg15) (emb ell reg15) (emb ell reg14)]

/-- Inverse-pair table straight-line realization of Theorem 3.1 over
`24 + 2 * F.truncLen t` registers: precomputes `(u_j, v_j)` for `0 ≤ j < F.truncLen t` in the
prime-power case ($k = 1$) to achieve $O(H_{\mathcal{T}}(m) + t_0 \log p_0)$ elementary
instructions, and executes the direct extended-Euclidean path without dead table construction for
$k \neq 1$, achieving $O(H_{\mathcal{T}}(m) \log(H_{\mathcal{T}}(m)) + \sum_{i=1}^k t_i \log p_i)$
elementary instructions. -/
def tableFastModExpProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) (_a _n : ℕ) :
    List (Nat.ArithInstr k (24 + 2 * F.truncLen t)) :=
  let ell := F.truncLen t
  let initPart := (memOptInitProg t).map (liftInstr (emb ell))
  if hk1 : k = 1 then
    let tblPart := tableBuildProg F ell (F.truncLen_pos t)
    initPart ++ tblPart ++
      (memOptPreLoopProg F t).map (liftInstr (emb ell)) ++
      [.loadOne (emb ell reg11),
       .mod (emb ell reg0) (emb ell reg11) (emb ell reg1),
       .copy (emb ell reg9) (emb ell reg0),
       .copy (emb ell reg8) (emb ell reg7),
       .copy (emb ell reg10) (emb ell reg1),
       .loadZero (emb ell reg15)] ++
      ((List.finRange (ell - 1)).flatMap fun d ↦
        primePowTableBinomStepProg ell (d.val + 1) (by omega)) ++
      (memOptPostLoopProg F t).map (liftInstr (emb ell))
  else
    initPart ++ (memOptTailProg F t).map (liftInstr (emb ell))

private lemma tableEntryUPart_dst_mem {k : ℕ} (F : Nat.FactoredModulus k) (ell j : ℕ)
    (hj : j < ell) :
    ∀ ins ∈ tableEntryUPart F ell j hj,
      ins.dst = uReg ell j hj ∨ ∃ r : Fin 24, (11 ≤ r.val ∧ r ≠ reg15) ∧ ins.dst = emb ell r := by
  intro ins hins
  dsimp only [tableEntryUPart] at hins
  split_ifs at hins with hj1 hv1 hmj hk1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl <;> exact Or.inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins; subst hins; exact Or.inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins; subst hins; exact Or.inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, by decide, rfl⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hins
    rcases hins with ⟨ins', hinv, rfl⟩ | rfl
    · rcases Nat.boundedInvModProg_dst_mem reg11 reg15 reg1 reg12 reg13 reg14 reg16 reg17 reg18
        reg19 reg20 reg21 reg22 ell ins' hinv with h | h | h | h | h | h | h | h | h | h | h <;>
        (rw [liftInstr_dst, h]; exact Or.inr ⟨_, by decide, rfl⟩)
    · exact Or.inl rfl

private lemma tableEntryProg_dst_mem {k : ℕ} (F : Nat.FactoredModulus k) (ell j : ℕ)
    (hj : j < ell) :
    ∀ ins ∈ tableEntryProg F ell j hj,
      ins.dst = uReg ell j hj ∨ ins.dst = vReg ell j hj ∨
      ∃ r : Fin 24, 11 ≤ r.val ∧ ins.dst = emb ell r := by
  intro ins hins
  dsimp only [tableEntryProg] at hins
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hins
  rcases hins with ((hvp | hup) | (rfl | rfl))
  · rcases hvp with rfl | ⟨r, _, hr⟩
    · exact Or.inr (Or.inl rfl)
    · split_ifs at hr with he0
      · simp at hr
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hr
        rcases hr with ⟨ins', (rfl | hpow), rfl⟩ | rfl
        · exact Or.inr (Or.inr ⟨reg11, by decide, rfl⟩)
        · rcases Nat.constPowProg_dst_mem reg12 reg11 reg13 _ ins' hpow with h | h <;>
            (rw [liftInstr_dst, h]; exact Or.inr (Or.inr ⟨_, by decide, rfl⟩))
        · exact Or.inr (Or.inl rfl)
  · rcases tableEntryUPart_dst_mem F ell j hj ins hup with h | ⟨r, hr, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨r, hr.1, h⟩)
  · exact Or.inr (Or.inr ⟨reg14, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨reg15, by decide, rfl⟩)

private lemma eval_tableBuildProg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ)
    (a n ell : ℕ) (hell : 1 ≤ ell) (init : Fin (24 + 2 * ell) → ℕ)
    (hm : init (emb ell reg1) = F.modulus) :
    let regs := Nat.evalArithProgFrom (toArithEnv F t a n) init (tableBuildProg F ell hell)
    (∀ reg : Fin 24, reg.val < 11 → regs (emb ell reg) = init (emb ell reg)) ∧
      ∀ (j : ℕ) (hj : j < ell),
        regs (uReg ell j hj) = (Nat.inversePair F.modulus j).1 ∧
        regs (vReg ell j hj) = (Nat.inversePair F.modulus j).2 := by
  let env := toArithEnv F t a n
  have hm_pos : 0 < F.modulus := F.modulus_pos
  have hentry : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j < ell) (s : Fin (24 + 2 * ell) → ℕ),
      s (emb ell reg1) = F.modulus → s (emb ell reg15) = j →
      (∀ (i : ℕ) (hi : i < j),
        s (uReg ell i (hi.trans hj)) = (Nat.inversePair F.modulus i).1 ∧
        s (vReg ell i (hi.trans hj)) = (Nat.inversePair F.modulus i).2) →
      let s' := Nat.evalArithProgFrom env s (tableEntryProg F ell j hj)
      (∀ reg : Fin 24, reg.val < 11 → s' (emb ell reg) = s (emb ell reg)) ∧
      s' (emb ell reg15) = j + 1 ∧
      (∀ (i : ℕ) (hi : i < j + 1),
        s' (uReg ell i (by omega)) = (Nat.inversePair F.modulus i).1 ∧
        s' (vReg ell i (by omega)) = (Nat.inversePair F.modulus i).2) := by
    intro j hj1 hj s hsm hsj htbl
    have hj0 : j ≠ 0 := by omega
    have hpres_low : ∀ reg : Fin 24, reg.val < 11 →
        Nat.evalArithProgFrom env s (tableEntryProg F ell j hj) (emb ell reg) =
          s (emb ell reg) := by
      intro reg hreg
      refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s _ fun ins hins ↦ ?_
      rcases tableEntryProg_dst_mem F ell j hj ins hins with h | h | ⟨r', hr', h⟩
      all_goals (rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega)
    dsimp only [tableEntryProg]
    set vPart : List (Nat.ArithInstr k (24 + 2 * ell)) :=
      [.loadOne (vReg ell j hj)] ++
        (List.finRange k).flatMap fun r ↦
          let e := algPadicVal j (F.primes r)
          if e = 0 then []
          else
            ([Nat.ArithInstr.loadSlot reg11 (.slotP r)] ++
              Nat.constPowProg reg12 reg11 reg13 e).map
              (liftInstr (emb ell)) ++
              [.mul (vReg ell j hj) (vReg ell j hj) (emb ell reg12)]
    rw [Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append]
    set sv := Nat.evalArithProgFrom env s vPart
    have hsv_v : sv (vReg ell j hj) = Nat.primePartOf F.modulus j := by
      have hfold_v : ∀ (l : List (Fin k)) (st : Fin (24 + 2 * ell) → ℕ),
          (Nat.evalArithProgFrom env st (l.flatMap fun r ↦
            let e := algPadicVal j (F.primes r)
            if e = 0 then []
            else
              ([Nat.ArithInstr.loadSlot reg11 (.slotP r)] ++
                Nat.constPowProg reg12 reg11 reg13 e).map
                (liftInstr (emb ell)) ++
                [.mul (vReg ell j hj) (vReg ell j hj) (emb ell reg12)])) (vReg ell j hj) =
            st (vReg ell j hj) * (l.map fun r ↦ F.primes r ^ algPadicVal j (F.primes r)).prod := by
        intro l; induction l with
        | nil => intro st; simp
        | cons r rs ih =>
          intro st
          simp only [List.flatMap_cons, List.map_cons, List.prod_cons,
            Nat.evalArithProgFrom_append]
          rw [ih]; split_ifs with he0
          · simp [he0]
          · rw [Nat.evalArithProgFrom_append]
            set st1 := Nat.evalArithProgFrom env st
              (([Nat.ArithInstr.loadSlot reg11 (.slotP r)] ++
                Nat.constPowProg reg12 reg11 reg13 (algPadicVal j (F.primes r))).map
                (liftInstr (emb ell)))
            have hst1_v : st1 (vReg ell j hj) = st (vReg ell j hj) := by
              refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env st _ fun ins hins ↦ ?_
              simp only [List.mem_map] at hins
              rcases hins with ⟨ins', _, rfl⟩
              rw [liftInstr_dst]; intro heq; have := congrArg Fin.val heq; simp at this; omega
            have hst1_12 : st1 (emb ell reg12) = F.primes r ^ algPadicVal j (F.primes r) := by
              dsimp only [st1]
              rw [evalArithProgFrom_liftInstr (Fin.castAdd (2 * ell))
                  (Fin.castAdd_injective 24 (2 * ell)),
                Nat.evalArithProgFrom_append,
                Nat.evalArithProgFrom_constPowProg env _ (by decide) _]
              simp only [env, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
                Nat.ArithInstr.step_loadSlot, Nat.ArithEnv.read_slotP, toArithEnv_primes,
                Function.update_apply]
              norm_num
            simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
              Nat.ArithInstr.step_mul, Function.update_self, hst1_v, hst1_12]
            ring
      dsimp only [sv, vPart]
      rw [Nat.evalArithProgFrom_append, hfold_v]
      simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
        Nat.ArithInstr.step_loadOne, Function.update_self, one_mul,
        ← List.prod_toFinset _ (List.nodup_finRange k), List.toFinset_finRange,
        Nat.primePartOf_of_ne_zero F.modulus hj0, F.primeFactors_modulus,
        Finset.prod_image (fun a _ b _ hab ↦ F.injective_primes hab)]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [algPadicVal_eq_padicValNat]
    have hsv_pres : ∀ reg, reg ≠ vReg ell j hj →
        (∀ r : Fin 24, reg = emb ell r → r.val < 11 ∨ r = reg15) → sv reg = s reg := by
      intro reg hnev hreg
      refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env s _ fun ins hins ↦ ?_
      dsimp only [vPart] at hins
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hins
      rcases hins with rfl | ⟨r, _, hr⟩
      · exact Ne.symm hnev
      · split_ifs at hr with he0
        · simp at hr
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map] at hr
          rcases hr with ⟨ins', (rfl | hpow), rfl⟩ | rfl
          · intro heq; dsimp only [liftInstr] at heq
            simp only [Nat.ArithInstr.dst_loadSlot] at heq
            rcases hreg reg11 heq.symm with h | h
            · have : (reg11 : Fin 24).val = 11 := rfl; omega
            · have := congrArg Fin.val h; revert this; decide
          · rcases Nat.constPowProg_dst_mem reg12 reg11 reg13 _ ins' hpow with h | h <;>
              (rw [liftInstr_dst, h]; intro heq;
               rcases hreg _ heq.symm with h1 | h1
               · have : (reg12 : Fin 24).val = 12 := rfl
                 have : (reg13 : Fin 24).val = 13 := rfl
                 omega
               · have := congrArg Fin.val h1; revert this; decide)
          · exact Ne.symm hnev
    have hsu_pres_v :
        (Nat.evalArithProgFrom env sv (tableEntryUPart F ell j hj)) (vReg ell j hj) =
          sv (vReg ell j hj) := by
      refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env sv _ fun ins hins ↦ ?_
      rcases tableEntryUPart_dst_mem F ell j hj ins hins with h | ⟨_, _, h⟩
      all_goals
        (rw [h]; intro heq; have := congrArg Fin.val heq;
         dsimp only [emb, uReg, vReg] at this;
         try simp only [Fin.val_castAdd] at this
         omega)
    have hsv_m : sv (emb ell reg1) = F.modulus :=
      (hsv_pres _
        (by intro heq; have := congrArg Fin.val heq; dsimp only [emb, vReg] at this
            simp only [Fin.val_castAdd] at this; omega)
        (fun r heq ↦ Or.inl (by
          have := congrArg Fin.val heq; simp at this; have := r.isLt; omega))).trans hsm
    have hsv_j : sv (emb ell reg15) = j :=
      (hsv_pres _
        (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
        (fun r heq ↦ Or.inr (Fin.ext (by
          have := congrArg Fin.val heq; simp at this ⊢; omega)))).trans hsj
    have hsv_tbl : ∀ (i : ℕ) (hi : i < j),
        sv (uReg ell i (hi.trans hj)) = (Nat.inversePair F.modulus i).1 ∧
        sv (vReg ell i (hi.trans hj)) = (Nat.inversePair F.modulus i).2 := by
      intro i hi; refine ⟨?_, ?_⟩
      · rw [hsv_pres _
          (by intro heq; have := congrArg Fin.val heq; dsimp only [uReg, vReg] at this; omega)
          (fun r heq ↦ by
            have := congrArg Fin.val heq; simp at this; have := r.isLt; omega), (htbl i hi).1]
      · rw [hsv_pres _
          (by intro heq; have := congrArg Fin.val heq; dsimp only [uReg, vReg] at this; omega)
          (fun r heq ↦ by
            have := congrArg Fin.val heq; simp at this; have := r.isLt; omega), (htbl i hi).2]
    have hsu_u :
        (Nat.evalArithProgFrom env sv (tableEntryUPart F ell j hj)) (uReg ell j hj) =
          (Nat.inversePair F.modulus j).1 := by
      dsimp only [tableEntryUPart]
      split_ifs with hj1_eq hv1 hmj hk1
      · subst hj1_eq
        simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
          Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_mod, Function.update_apply,
          Fin.ext_iff, emb, Fin.val_castAdd, uReg]
        rcases eq_or_ne F.modulus 1 with hm1 | hm_ne1
        · rw [hm1] at hsv_m ⊢
          rw [Nat.inversePair_fst_of_ne_zero 1 one_ne_zero,
            Subsingleton.elim ((1 / Nat.primePartOf 1 1 : ℕ) : ZMod 1)⁻¹ 0, ZMod.val_zero]
          split_ifs <;> simp_all
        · have hm_gt1 : 1 < F.modulus := by omega
          split_ifs <;>
            simp_all [Nat.inversePair_one hm_gt1, Nat.mod_eq_of_lt hm_gt1]
      · rcases Nat.inversePair_rec_of_one_lt_primePartOf hv1 with ⟨hu_eq, _, hlt_j⟩
        simp [(hsv_tbl _ hlt_j).1, hu_eq]
      · have hv_one : Nat.primePartOf F.modulus j = 1 := by
          have := Nat.primePartOf_pos F.modulus hj0; omega
        have hcop_j : Nat.Coprime j F.modulus :=
          (Nat.primePartOf_eq_one_iff hm_pos.ne' hj0).mp hv_one
        have hj_mod_lt : j % F.modulus < j := (Nat.mod_lt j hm_pos).trans_le hmj
        simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
          Nat.ArithInstr.step_copy, Function.update_self, (hsv_tbl _ hj_mod_lt).1]
        by_cases hm1 : F.modulus = 1
        · rw [hm1, Nat.mod_one, Nat.inversePair_zero, Nat.inversePair_fst_of_ne_zero 1 hj0]
          rw [Subsingleton.elim ((j / Nat.primePartOf 1 j : ℕ) : ZMod 1)⁻¹ 0, ZMod.val_zero]
        · have hmod_ne : j % F.modulus ≠ 0 := by
            intro h0; have hdvd : F.modulus ∣ j := Nat.dvd_of_mod_eq_zero h0
            have := Nat.le_of_dvd (by omega) (hcop_j.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl); omega
          have hcop_mod : Nat.Coprime (j % F.modulus) F.modulus := by
            unfold Nat.Coprime; rw [← Nat.gcd_rec, hcop_j.symm.gcd_eq_one]
          have : NeZero F.modulus := ⟨hm_pos.ne'⟩
          rw [Nat.inversePair_fst_of_coprime hm_pos.ne' hj0 hcop_j,
            Nat.inversePair_fst_of_coprime hm_pos.ne' hmod_ne hcop_mod,
            ZMod.natCast_mod]
      · rcases hk1 with ⟨hk1_eq, _⟩
        subst hk1_eq
        have hmod_eq : F.modulus = F.primes 0 ^ F.exps 0 := by
          simp [Nat.FactoredModulus.modulus_def]
        have hv_one : Nat.primePartOf F.modulus j = 1 := by
          have := Nat.primePartOf_pos F.modulus hj0; omega
        have hexp_ne : F.exps 0 ≠ 0 := by have := F.one_le_exps 0; omega
        have hcop_j : Nat.Coprime j (F.primes 0) :=
          ((Nat.primePartOf_eq_one_iff hm_pos.ne' hj0).mp hv_one).coprime_dvd_right
            (hmod_eq ▸ dvd_pow_self _ hexp_ne)
        have hr_lt : F.modulus % j < j := Nat.mod_lt _ (by omega)
        rcases Nat.inversePair_prime_pow_hensel_rec (F.prime_primes 0) (by omega : 2 ≤ j)
          (hmod_eq ▸ Nat.lt_of_not_ge hmj) hcop_j with ⟨_, _, hu_eq⟩
        have : NeZero F.modulus := ⟨hm_pos.ne'⟩
        simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
          Nat.ArithInstr.step_div, Nat.ArithInstr.step_mul, Nat.ArithInstr.step_mod,
          Nat.ArithInstr.step_sub, Nat.ArithInstr.step_add, Nat.ArithInstr.step_loadOne,
          Function.update_apply, Fin.ext_iff]
        norm_num
        split_ifs <;> try omega
        rw [hsv_m, hsv_j, (hsv_tbl _ hr_lt).1, (hsv_tbl _ hr_lt).2, Nat.inversePair_snd,
          ← hmod_eq] at *
        have h2m : F.modulus + F.modulus + 1 + 1 = 2 * F.modulus + 2 := by ring
        have hcast_eq :
            (((F.modulus -
                F.modulus / j / Nat.primePartOf F.modulus (F.modulus % j) *
                  (Nat.inversePair F.modulus (F.modulus % j)).1 % F.modulus) *
              (2 * F.modulus + 2 -
                j * (F.modulus -
                  F.modulus / j / Nat.primePartOf F.modulus (F.modulus % j) *
                    (Nat.inversePair F.modulus (F.modulus % j)).1 % F.modulus) %
                  F.modulus) : ℕ) : ZMod F.modulus) =
              (-((F.modulus / j / Nat.primePartOf F.modulus (F.modulus % j) : ℕ) : ZMod F.modulus) *
                ((Nat.inversePair F.modulus (F.modulus % j)).1 : ZMod F.modulus)) *
                (2 - (j : ZMod F.modulus) *
                  (-((F.modulus / j /
                      Nat.primePartOf F.modulus (F.modulus % j) : ℕ) : ZMod F.modulus) *
                    ((Nat.inversePair F.modulus (F.modulus % j)).1 : ZMod F.modulus))) := by
          have hh := hensel_zmod_cast (m := F.modulus) (j := j) (q := F.modulus / j)
            (vr := Nat.primePartOf F.modulus (F.modulus % j))
            (ur := (Nat.inversePair F.modulus (F.modulus % j)).1) hm_pos
          dsimp only at hh
          by_cases hmod0 :
              F.modulus / j / Nat.primePartOf F.modulus (F.modulus % j) *
                (Nat.inversePair F.modulus (F.modulus % j)).1 % F.modulus = 0
          · rw [hmod0, Nat.sub_zero] at hh ⊢
            push_cast at hh ⊢
            simp only [ZMod.natCast_mod, ZMod.natCast_self, zero_mul] at hh ⊢
            exact hh
          · have hsub_lt :
                F.modulus - F.modulus / j / Nat.primePartOf F.modulus (F.modulus % j) *
                  (Nat.inversePair F.modulus (F.modulus % j)).1 % F.modulus < F.modulus :=
              Nat.sub_lt hm_pos (Nat.pos_of_ne_zero hmod0)
            rw [Nat.mod_eq_of_lt hsub_lt] at hh
            push_cast at hh ⊢
            simp only [ZMod.natCast_mod] at hh ⊢
            exact hh
        rw [← hu_eq, ← ZMod.val_natCast, h2m, hcast_eq]
      · have hv_one : Nat.primePartOf F.modulus j = 1 := by
          have := Nat.primePartOf_pos F.modulus hj0; omega
        have hcop_j : Nat.Coprime j F.modulus :=
          (Nat.primePartOf_eq_one_iff hm_pos.ne' hj0).mp hv_one
        rw [Nat.evalArithProgFrom_append]
        simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
          Nat.ArithInstr.step_copy, Function.update_self]
        rw [evalArithProgFrom_liftInstr (Fin.castAdd (2 * ell))
            (Fin.castAdd_injective 24 (2 * ell)),
          Nat.evalArithProgFrom_boundedInvModProg env _ (by decide) (by decide)
            (by rw [hsv_j]; exact hj.le)
            (by rw [hsv_m]; exact hm_pos)
            (by rw [hsv_j, hsv_m]; exact hcop_j)]
        rw [hsv_j, hsv_m, Nat.inversePair_fst_of_coprime hm_pos.ne' hj0 hcop_j]
    have hsu_pres_15 :
        (Nat.evalArithProgFrom env sv (tableEntryUPart F ell j hj)) (emb ell reg15) =
          sv (emb ell reg15) := by
      refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env sv _ fun ins hins ↦ ?_
      rcases tableEntryUPart_dst_mem F ell j hj ins hins with h | ⟨r, hr, h⟩
      · rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega
      · rw [h]; intro heq; exact hr.2 (Fin.castAdd_injective 24 (2 * ell) heq)
    set su := Nat.evalArithProgFrom env sv (tableEntryUPart F ell j hj)
    have hr14 : (reg14 : Fin 24).val = 14 := rfl
    have hr15 : (reg15 : Fin 24).val = 15 := rfl
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · intro reg hreg
      rw [← Nat.evalArithProgFrom_append, ← Nat.evalArithProgFrom_append, ← List.append_assoc]
      exact hpres_low reg hreg
    · simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
        Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_add, Function.update_apply,
        Fin.ext_iff]
      dsimp only [emb]
      simp only [Fin.val_castAdd]
      split_ifs <;> simp_all
    · by_cases hij : i = j
      · subst hij; refine ⟨?_, ?_⟩
        · simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
            Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_add, Function.update_apply,
            Fin.ext_iff]
          dsimp only [emb, uReg]
          simp only [Fin.val_castAdd]
          split_ifs <;> simp_all <;> omega
        · simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
            Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_add, Function.update_apply,
            Fin.ext_iff]
          dsimp only [emb, vReg]
          simp only [Fin.val_castAdd]
          split_ifs <;> simp_all [Nat.inversePair_snd] <;> omega
      · refine ⟨?_, ?_⟩
        all_goals
          refine (Nat.evalArithProgFrom_eq_of_forall_dst_ne env su _ fun ins hins ↦ ?_).trans
            ((Nat.evalArithProgFrom_eq_of_forall_dst_ne env sv _ fun ins' hins' ↦ ?_).trans
              (by first | exact (hsv_tbl i (by omega)).1 | exact (hsv_tbl i (by omega)).2))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
            rcases hins with rfl | rfl <;>
              (intro h; have := congrArg Fin.val h; simp at this; omega)
          · rcases tableEntryUPart_dst_mem F ell j hj ins' hins' with h | ⟨_, _, h⟩
            all_goals
              (rw [h]; intro heq; have := congrArg Fin.val heq; simp at this; omega)
  dsimp only [tableBuildProg]
  rw [Nat.evalArithProgFrom_append]
  set t0 := Nat.evalArithProgFrom env init
    [.loadZero (uReg ell 0 hell), .loadZero (vReg ell 0 hell), .loadOne (emb ell reg15)]
  have ht0_low : ∀ reg : Fin 24, reg.val < 11 → t0 (emb ell reg) = init (emb ell reg) := by
    intro reg hreg
    refine Nat.evalArithProgFrom_eq_of_forall_dst_ne env init _ fun ins hins ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl <;>
      (intro h; have := congrArg Fin.val h; simp at this; omega)
  have ht0_15 : t0 (emb ell reg15) = 1 := by
    dsimp only [t0]; simp [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil]
  have ht0_base : ∀ (i : ℕ) (hi : i < min 1 ell),
      t0 (uReg ell i (lt_of_lt_of_le hi (min_le_right _ _))) = (Nat.inversePair F.modulus i).1 ∧
      t0 (vReg ell i (lt_of_lt_of_le hi (min_le_right _ _))) = (Nat.inversePair F.modulus i).2 := by
    intro i hi; have hi0 : i = 0 := by omega
    subst hi0; dsimp only [t0]
    simp only [Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
      Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_loadZero, Function.update_apply,
      Fin.ext_iff]
    norm_num
  have hfold : ∀ (s : ℕ) (hs : s ≤ ell - 1),
      let ts := Nat.evalArithProgFrom env t0
        ((List.range s).flatMap fun d ↦
          if hd : d < ell - 1 then tableEntryProg F ell (d + 1) (by omega) else [])
      (∀ reg : Fin 24, reg.val < 11 → ts (emb ell reg) = init (emb ell reg)) ∧
      ts (emb ell reg15) = s + 1 ∧
      (∀ (i : ℕ) (hi : i < min (s + 1) ell),
        ts (uReg ell i (lt_of_lt_of_le hi (min_le_right _ _))) = (Nat.inversePair F.modulus i).1 ∧
        ts (vReg ell i (lt_of_lt_of_le hi (min_le_right _ _))) =
          (Nat.inversePair F.modulus i).2) := by
    intro s; induction s with
    | zero => intro _; exact ⟨ht0_low, ht0_15, ht0_base⟩
    | succ s ih =>
      intro hs; rcases ih (by omega) with ⟨hlow, h15, htbl⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        Nat.evalArithProgFrom_append]
      split_ifs with hlt
      · set ts := Nat.evalArithProgFrom env t0 _
        have hstep := hentry (s + 1) (by omega) (by omega) ts
          ((hlow reg1 (by decide)).trans hm) h15 (fun i hi ↦ htbl i (by omega))
        refine ⟨fun reg hreg ↦ (hstep.1 reg hreg).trans (hlow reg hreg),
          hstep.2.1.trans (by omega), fun i hi ↦ hstep.2.2 i (by omega)⟩
      · exact absurd (by omega : s < ell - 1) hlt
  rw [finRange_flatMap_eq]
  rcases hfold (ell - 1) le_rfl with ⟨hlow, _, htbl⟩
  exact ⟨hlow, fun j hj ↦ htbl j (by omega)⟩

private lemma prime_pow_sub_sub_eq_gcd {p e i : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hi : 1 ≤ i) :
    let m := p ^ e
    let B := Nat.binomModulus m (i - 1)
    let v := Nat.primePartOf m i
    v - (v - B) = B.gcd i := by
  intro m B v
  have hB_dvd : B ∣ p ^ e := Nat.binomModulus_dvd m (i - 1)
  have hv_pe : v = p ^ algPadicVal i p := primePartOf_prime_pow_eq hp he (by omega)
  have hv_dvd_i : v ∣ i := Nat.primePartOf_dvd m i
  rcases (Nat.dvd_prime_pow hp).mp hB_dvd with ⟨b, _, hB_eq⟩
  dsimp only [B, v] at hv_pe hv_dvd_i hB_eq ⊢
  rw [hv_pe] at hv_dvd_i ⊢
  rw [hB_eq]
  by_cases hcb : algPadicVal i p ≤ b
  · have hle : p ^ algPadicVal i p ≤ p ^ b := Nat.pow_le_pow_right hp.pos hcb
    rw [Nat.sub_eq_zero_of_le hle, Nat.sub_zero]
    refine (Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.pow_dvd_pow p hcb) hv_dvd_i)).symm
    rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ b) i) with ⟨c, _, hdc⟩
    have hci : p ^ c ∣ i := hdc ▸ Nat.gcd_dvd_right (p ^ b) i
    have hca : c ≤ algPadicVal i p := by
      rw [algPadicVal_eq_factorization hp (by omega)]
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hci
    exact hdc ▸ Nat.pow_dvd_pow p hca
  · push Not at hcb
    have hgt : p ^ b ≤ p ^ algPadicVal i p := Nat.pow_le_pow_right hp.pos hcb.le
    have hsub : p ^ algPadicVal i p - (p ^ algPadicVal i p - p ^ b) = p ^ b := by omega
    rw [hsub, Nat.gcd_eq_left]
    exact dvd_trans (Nat.pow_dvd_pow p hcb.le) hv_dvd_i

/-- Functional correctness of `tableFastModExpProg` (Theorem 3.1): executing the
`(24 + 2 * F.truncLen t)`-register program from zero-initialized registers produces
`a ^ n % F.modulus` in register `0`. -/
theorem tableFastModExpProg_eval {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F t a n) (tableFastModExpProg F t a n)
      (Fin.castAdd (2 * F.truncLen t) reg0) = a ^ n % F.modulus := by
  let env := toArithEnv F t a n
  set ell := F.truncLen t; set Φ := F.subTotient t; set r := n % Φ; set q := n / Φ
  set m := F.modulus; set c := (a ^ Φ % m + m - 1) % m
  have hm_pos : 0 < m := F.modulus_pos
  have hell_pos : 0 < ell := F.truncLen_pos t
  rw [Nat.evalArithProg_def, tableFastModExpProg]
  set s1 := Nat.evalArithProgFrom env (fun _ ↦ 0) ((memOptInitProg t).map (liftInstr (emb ell)))
  have hs1 : s1 (emb ell reg1) = m ∧ s1 (emb ell reg2) = a ∧ s1 (emb ell reg3) = n ∧
      s1 (emb ell reg4) = Φ := by
    have hinit := eval_memOptInitProg F t a n (fun _ ↦ 0)
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [s1]
      rw [evalArithProgFrom_liftInstr (Fin.castAdd (2 * ell)) (Fin.castAdd_injective 24 (2 * ell))]
      first | exact hinit.1 | exact hinit.2.1 | exact hinit.2.2.1 | exact hinit.2.2.2
  split_ifs with hk1
  · subst hk1
    set s2 := Nat.evalArithProgFrom env s1 (tableBuildProg F ell hell_pos)
    have hs2_build := eval_tableBuildProg F t a n ell hell_pos s1 hs1.1
    have hs2 : s2 (emb ell reg1) = m ∧ s2 (emb ell reg2) = a ∧ s2 (emb ell reg3) = n ∧
        s2 (emb ell reg4) = Φ ∧
        ∀ (j : ℕ) (hj : j < ell),
          s2 (uReg ell j hj) = (Nat.inversePair m j).1 ∧
            s2 (vReg ell j hj) = (Nat.inversePair m j).2 :=
      ⟨(hs2_build.1 reg1 (by decide)).trans hs1.1,
       (hs2_build.1 reg2 (by decide)).trans hs1.2.1,
       (hs2_build.1 reg3 (by decide)).trans hs1.2.2.1,
       (hs2_build.1 reg4 (by decide)).trans hs1.2.2.2,
       hs2_build.2⟩
    rw [Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append,
      Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append,
      Nat.evalArithProgFrom_append]
    set p_b := Nat.evalArithProgFrom env s2 ((memOptPreLoopProg F t).map (liftInstr (emb ell)))
    have hpb : p_b (emb ell reg1) = m ∧ p_b (emb ell reg2) = a ∧ p_b (emb ell reg5) = q ∧
        p_b (emb ell reg6) = r ∧ p_b (emb ell reg7) = c := by
      have hpre := eval_memOptPreLoopProg F t a n (fun x ↦ s2 (emb ell x))
        hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals
        dsimp only [p_b]
        rw [evalArithProgFrom_liftInstr (Fin.castAdd (2 * ell))
          (Fin.castAdd_injective 24 (2 * ell))]
        first | exact hpre.1 | exact hpre.2.1 | exact hpre.2.2.1 |
          exact hpre.2.2.2.1 | exact hpre.2.2.2.2
    have hpb_tbl : ∀ (j : ℕ) (hj : j < ell),
        p_b (uReg ell j hj) = (Nat.inversePair m j).1 ∧
          p_b (vReg ell j hj) = (Nat.inversePair m j).2 := by
      intro j hj; refine ⟨?_, ?_⟩
      all_goals
        refine (Nat.evalArithProgFrom_eq_of_forall_dst_ne env s2 _ fun ins hins ↦ ?_).trans
          (by first | exact (hs2.2.2.2.2 j hj).1 | exact (hs2.2.2.2.2 j hj).2)
        simp only [List.mem_map] at hins
        rcases hins with ⟨ins', _, rfl⟩
        rw [liftInstr_dst]; intro heq; have := congrArg Fin.val heq; simp at this; omega
    set s3 := Nat.evalArithProgFrom env p_b
      [.loadOne (emb ell reg11),
       .mod (emb ell reg0) (emb ell reg11) (emb ell reg1),
       .copy (emb ell reg9) (emb ell reg0),
       .copy (emb ell reg8) (emb ell reg7),
       .copy (emb ell reg10) (emb ell reg1),
       .loadZero (emb ell reg15)]
    have hs3 : s3 (emb ell reg0) = 1 % m ∧ s3 (emb ell reg1) = m ∧ s3 (emb ell reg2) = a ∧
        s3 (emb ell reg5) = q ∧ s3 (emb ell reg6) = r ∧ s3 (emb ell reg7) = c ∧
        s3 (emb ell reg8) = c ∧ s3 (emb ell reg9) = 1 % m ∧ s3 (emb ell reg10) = m ∧
        s3 (emb ell reg15) = 0 := by
      simp only [s3, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
        Nat.ArithInstr.step_loadOne, Nat.ArithInstr.step_mod, Nat.ArithInstr.step_copy,
        Nat.ArithInstr.step_loadZero, Function.update_apply, Fin.ext_iff]
      norm_num
      rw [hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2.1, hpb.2.2.2.2]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hs3_tbl : ∀ (j : ℕ) (hj : j < ell),
        s3 (uReg ell j hj) = (Nat.inversePair m j).1 ∧
          s3 (vReg ell j hj) = (Nat.inversePair m j).2 := by
      intro j hj; refine ⟨?_, ?_⟩
      all_goals
        refine (Nat.evalArithProgFrom_eq_of_forall_dst_ne env p_b _ fun ins hins ↦ ?_).trans
          (by first | exact (hpb_tbl j hj).1 | exact (hpb_tbl j hj).2)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro heq; have := congrArg Fin.val heq; simp at this; first | done | omega)
    have hpp_step : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi : i < ell) (st : Fin (24 + 2 * ell) → ℕ),
        st (emb ell reg0) = (∑ j ∈ Finset.range i, Nat.modBinom m q j * c ^ j) % m →
        st (emb ell reg1) = m → st (emb ell reg2) = a → st (emb ell reg5) = q →
        st (emb ell reg6) = r → st (emb ell reg7) = c →
        st (emb ell reg8) = c ^ i % m → st (emb ell reg9) = Nat.modBinom m q (i - 1) →
        st (emb ell reg10) = Nat.binomModulus m (i - 1) → st (emb ell reg15) = i - 1 →
        (∀ (j : ℕ) (hj : j < ell),
          st (uReg ell j hj) = (Nat.inversePair m j).1 ∧
            st (vReg ell j hj) = (Nat.inversePair m j).2) →
        let st' := Nat.evalArithProgFrom env st (primePowTableBinomStepProg ell i hi)
        st' (emb ell reg0) = (∑ j ∈ Finset.range (i + 1), Nat.modBinom m q j * c ^ j) % m ∧
        st' (emb ell reg1) = m ∧ st' (emb ell reg2) = a ∧ st' (emb ell reg5) = q ∧
        st' (emb ell reg6) = r ∧ st' (emb ell reg7) = c ∧
        st' (emb ell reg8) = c ^ (i + 1) % m ∧ st' (emb ell reg9) = Nat.modBinom m q i ∧
        st' (emb ell reg10) = Nat.binomModulus m i ∧ st' (emb ell reg15) = i ∧
        (∀ (j : ℕ) (hj : j < ell),
          st' (uReg ell j hj) = (Nat.inversePair m j).1 ∧
            st' (vReg ell j hj) = (Nat.inversePair m j).2) := by
      intro i hi1 hi st h0 h1 h2 h5 h6 h7 h8 h9 h10 h15 htbl
      have hmod_pe : m = F.primes 0 ^ F.exps 0 := by simp [m, Nat.FactoredModulus.modulus_def]
      have hp := F.prime_primes 0
      set B := Nat.binomModulus m (i - 1)
      set v := (Nat.inversePair m i).2; set u := (Nat.inversePair m i).1
      have hd_eq : v - (v - B) = B.gcd i := by
        have hv_eq : v = Nat.primePartOf (F.primes 0 ^ F.exps 0) i :=
          (Nat.inversePair_snd m i).trans (hmod_pe ▸ rfl)
        have hB_eq : B = Nat.binomModulus (F.primes 0 ^ F.exps 0) (i - 1) := hmod_pe ▸ rfl
        rw [hv_eq, hB_eq]; exact prime_pow_sub_sub_eq_gcd hp (F.one_le_exps 0) hi1
      have hB'_eq : B / (v - (v - B)) = Nat.binomModulus m i := by
        rw [hd_eq]; have hi_eq : (i - 1) + 1 = i := by omega
        rw [← hi_eq]
        rfl
      have hbinom_eq :
          (((st (emb ell reg9) * ((q % B + B - (i - 1) % B) % B)) % B) / (v - (v - B)) *
            (u % (B / (v - (v - B))))) % (B / (v - (v - B))) = Nat.modBinom m q i := by
        have hi_eq : (i - 1) + 1 = i := by omega
        conv_rhs => rw [← hi_eq, Nat.modBinom_succ]
        dsimp only; rw [hi_eq, h9, hB'_eq, hd_eq]
        set B' := Nat.binomModulus m i; set d := B.gcd i
        have hB'_dvd_m : B' ∣ m := Nat.binomModulus_dvd m i
        rcases (Nat.dvd_prime_pow hp).mp (hmod_pe ▸ Nat.binomModulus_dvd m (i - 1)) with
          ⟨b, _, hB_pe⟩
        have hB_pe' : B = F.primes 0 ^ b := (hmod_pe ▸ rfl : B = _).trans hB_pe
        have hv_pe : v = F.primes 0 ^ algPadicVal i (F.primes 0) := by
          dsimp only [v]
          rw [Nat.inversePair_snd, hmod_pe]
          exact primePartOf_prime_pow_eq hp (F.one_le_exps 0) (by omega)
        by_cases hcb : algPadicVal i (F.primes 0) ≤ b
        · have hd_v : d = v := by
            rw [← hd_eq, hB_pe', hv_pe]
            have hle := Nat.pow_le_pow_right hp.pos hcb; omega
          have hw_eq : i / d = i / Nat.primePartOf m i := by
            dsimp only [v] at hd_v; rw [hd_v, Nat.inversePair_snd]
          have : NeZero B' := ⟨(Nat.binomModulus_pos hm_pos i).ne'⟩
          have : NeZero m := ⟨hm_pos.ne'⟩
          have hcop_w_m : Nat.Coprime (i / Nat.primePartOf m i) m :=
            Nat.coprime_div_primePartOf hm_pos.ne' (by omega)
          have hu_mul_m : ((i / Nat.primePartOf m i : ℕ) : ZMod m) * (u : ZMod m) = 1 := by
            dsimp only [u]; rw [Nat.inversePair_fst_of_ne_zero m (by omega), ZMod.natCast_zmod_val,
              ZMod.coe_mul_inv_eq_one _ hcop_w_m]
          have hu_modEq_B' : (i / Nat.primePartOf m i) * u ≡ 1 [MOD B'] :=
            ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hu_mul_m)).of_dvd hB'_dvd_m
          have hu_zmod_B' : ((i / Nat.primePartOf m i : ℕ) : ZMod B') * (u : ZMod B') = 1 := by
            rw [← Nat.cast_mul, ← Nat.cast_one]
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu_modEq_B'
          rw [hw_eq, ZMod.inv_eq_of_mul_eq_one B' _ _ hu_zmod_B', ZMod.val_natCast]
        · push Not at hcb
          have hd_B : d = B := by
            rw [← hd_eq, hB_pe', hv_pe]
            have hgt := Nat.pow_le_pow_right hp.pos hcb.le; omega
          have hB'_one : B' = 1 := by
            have hsucc : B' = B / d := by dsimp only [B', d, B]; rw [← hi_eq]; rfl
            rw [hsucc, hd_B, Nat.div_self (Nat.binomModulus_pos hm_pos (i - 1))]
          simp [hB'_one, Nat.mod_one]
      have hst'_tbl : ∀ (j : ℕ) (hj : j < ell),
          (Nat.evalArithProgFrom env st (primePowTableBinomStepProg (k := 1) ell i hi))
            (uReg ell j hj) = (Nat.inversePair m j).1 ∧
          (Nat.evalArithProgFrom env st (primePowTableBinomStepProg (k := 1) ell i hi))
            (vReg ell j hj) = (Nat.inversePair m j).2 := by
        intro j hj
        refine ⟨?_, ?_⟩ <;>
        · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne]
          · first | exact (htbl j hj).1 | exact (htbl j hj).2
          · intro ins hins
            simp only [primePowTableBinomStepProg, List.mem_cons, List.not_mem_nil,
              or_false] at hins
            rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals
              intro heq; have := congrArg Fin.val heq; simp at this
              first | done | omega
      let q1 : List (Nat.ArithInstr 1 (24 + 2 * ell)) :=
        [.mod (emb ell reg12) (emb ell reg5) (emb ell reg10),
         .add (emb ell reg12) (emb ell reg12) (emb ell reg10),
         .mod (emb ell reg13) (emb ell reg15) (emb ell reg10),
         .sub (emb ell reg12) (emb ell reg12) (emb ell reg13),
         .mod (emb ell reg12) (emb ell reg12) (emb ell reg10),
         .mul (emb ell reg12) (emb ell reg9) (emb ell reg12),
         .mod (emb ell reg12) (emb ell reg12) (emb ell reg10)]
      let q2 : List (Nat.ArithInstr 1 (24 + 2 * ell)) :=
        [.sub (emb ell reg11) (vReg ell i hi) (emb ell reg10),
         .sub (emb ell reg11) (vReg ell i hi) (emb ell reg11),
         .div (emb ell reg10) (emb ell reg10) (emb ell reg11),
         .div (emb ell reg12) (emb ell reg12) (emb ell reg11),
         .mod (emb ell reg13) (uReg ell i hi) (emb ell reg10),
         .mul (emb ell reg9) (emb ell reg12) (emb ell reg13),
         .mod (emb ell reg9) (emb ell reg9) (emb ell reg10)]
      let q3 : List (Nat.ArithInstr 1 (24 + 2 * ell)) :=
        [.mul (emb ell reg11) (emb ell reg9) (emb ell reg8),
         .add (emb ell reg0) (emb ell reg0) (emb ell reg11),
         .mod (emb ell reg0) (emb ell reg0) (emb ell reg1),
         .mul (emb ell reg8) (emb ell reg8) (emb ell reg7),
         .mod (emb ell reg8) (emb ell reg8) (emb ell reg1),
         .loadOne (emb ell reg14),
         .add (emb ell reg15) (emb ell reg15) (emb ell reg14)]
      have hq_split : primePowTableBinomStepProg (k := 1) ell i hi = q1 ++ q2 ++ q3 := rfl
      have hall :
          let st' := Nat.evalArithProgFrom env st (primePowTableBinomStepProg (k := 1) ell i hi)
          st' (emb ell reg0) = (∑ j ∈ Finset.range (i + 1), Nat.modBinom m q j * c ^ j) % m ∧
          st' (emb ell reg1) = m ∧ st' (emb ell reg2) = a ∧ st' (emb ell reg5) = q ∧
          st' (emb ell reg6) = r ∧ st' (emb ell reg7) = c ∧
          st' (emb ell reg8) = c ^ (i + 1) % m ∧ st' (emb ell reg9) = Nat.modBinom m q i ∧
          st' (emb ell reg10) = Nat.binomModulus m i ∧ st' (emb ell reg15) = i := by
        dsimp only
        rw [hq_split, Nat.evalArithProgFrom_append, Nat.evalArithProgFrom_append]
        set u1 := Nat.evalArithProgFrom env st q1
        have hu1 : u1 (emb ell reg0) = st (emb ell reg0) ∧ u1 (emb ell reg1) = m ∧
            u1 (emb ell reg2) = a ∧ u1 (emb ell reg5) = q ∧ u1 (emb ell reg6) = r ∧
            u1 (emb ell reg7) = c ∧ u1 (emb ell reg8) = c ^ i % m ∧
            u1 (emb ell reg10) = B ∧ u1 (emb ell reg15) = i - 1 ∧
            u1 (emb ell reg12) = (st (emb ell reg9) * ((q % B + B - (i - 1) % B) % B)) % B := by
          simp only [u1, q1, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
            Nat.ArithInstr.step_mod, Nat.ArithInstr.step_add, Nat.ArithInstr.step_sub,
            Nat.ArithInstr.step_mul, Function.update_apply, Fin.ext_iff]
          norm_num
          exact ⟨h1, h2, h5, h6, h7, h8, h10, h15, by rw [h5, h10, h15]⟩
        have hu1_tbl : u1 (uReg ell i hi) = (Nat.inversePair m i).1 ∧
            u1 (vReg ell i hi) = (Nat.inversePair m i).2 := by
          dsimp only [u1]
          refine ⟨?_, ?_⟩ <;>
          · rw [Nat.evalArithProgFrom_eq_of_forall_dst_ne]
            · first | exact (htbl i hi).1 | exact (htbl i hi).2
            · intro ins hins
              simp only [q1, List.mem_cons, List.not_mem_nil, or_false] at hins
              rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (intro heq; have := congrArg Fin.val heq; simp at this; omega)
        set u2 := Nat.evalArithProgFrom env u1 q2
        have hu2 : u2 (emb ell reg0) = st (emb ell reg0) ∧ u2 (emb ell reg1) = m ∧
            u2 (emb ell reg2) = a ∧ u2 (emb ell reg5) = q ∧ u2 (emb ell reg6) = r ∧
            u2 (emb ell reg7) = c ∧ u2 (emb ell reg8) = c ^ i % m ∧ u2 (emb ell reg15) = i - 1 ∧
            u2 (emb ell reg9) = Nat.modBinom m q i ∧ u2 (emb ell reg10) = Nat.binomModulus m i := by
          simp only [u2, q2, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
            Nat.ArithInstr.step_sub, Nat.ArithInstr.step_div, Nat.ArithInstr.step_mod,
            Nat.ArithInstr.step_mul, Function.update_apply, Fin.ext_iff]
          norm_num
          have hne10 : ¬(24 + 2 * i = 10) := by omega
          have hne11 : ¬(24 + 2 * i = 11) := by omega
          have hne12 : ¬(24 + 2 * i = 12) := by omega
          have hbinom_eq' := hbinom_eq
          rw [Nat.mul_mod_mod] at hbinom_eq'
          rw [hu1.1, hu1.2.1, hu1.2.2.1, hu1.2.2.2.1, hu1.2.2.2.2.1, hu1.2.2.2.2.2.1,
            hu1.2.2.2.2.2.2.1, hu1.2.2.2.2.2.2.2.1, hu1.2.2.2.2.2.2.2.2.1,
            hu1.2.2.2.2.2.2.2.2.2, hu1_tbl.1, hu1_tbl.2]
          simp only [hne10, hne11, hne12, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            hbinom_eq', hB'_eq⟩
        simp only [q3, Nat.evalArithProgFrom_cons, Nat.evalArithProgFrom_nil,
          Nat.ArithInstr.step_mul, Nat.ArithInstr.step_add, Nat.ArithInstr.step_mod,
          Nat.ArithInstr.step_loadOne, Function.update_apply, Fin.ext_iff]
        norm_num
        rw [hu2.1, hu2.2.1, hu2.2.2.1, hu2.2.2.2.1, hu2.2.2.2.2.1, hu2.2.2.2.2.2.1,
          hu2.2.2.2.2.2.2.1, hu2.2.2.2.2.2.2.2.1, hu2.2.2.2.2.2.2.2.2.1, hu2.2.2.2.2.2.2.2.2.2,
          h0, Finset.sum_range_succ, Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩
      exact ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1, hall.2.2.2.2.2.1,
        hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.1,
        hall.2.2.2.2.2.2.2.2.2, hst'_tbl⟩
    have hfold_pp : ∀ (s : ℕ) (hs : s ≤ ell - 1),
        let st := Nat.evalArithProgFrom env s3
          ((List.range s).flatMap fun d ↦
            if hd : d < ell - 1 then primePowTableBinomStepProg ell (d + 1) (by omega) else [])
        st (emb ell reg0) = (∑ j ∈ Finset.range (s + 1), Nat.modBinom m q j * c ^ j) % m ∧
        st (emb ell reg1) = m ∧ st (emb ell reg2) = a ∧ st (emb ell reg5) = q ∧
        st (emb ell reg6) = r ∧ st (emb ell reg7) = c ∧
        st (emb ell reg8) = c ^ (s + 1) % m ∧ st (emb ell reg9) = Nat.modBinom m q s ∧
        st (emb ell reg10) = Nat.binomModulus m s ∧ st (emb ell reg15) = s ∧
        (∀ (j : ℕ) (hj : j < ell),
          st (uReg ell j hj) = (Nat.inversePair m j).1 ∧
            st (vReg ell j hj) = (Nat.inversePair m j).2) := by
      intro s; induction s with
      | zero =>
        intro _
        simp only [List.range_zero, List.flatMap_nil, Nat.evalArithProgFrom_nil, Nat.zero_add,
          Finset.range_one, Finset.sum_singleton, Nat.modBinom_zero, pow_zero, mul_one,
          pow_one, Nat.binomModulus_zero, hs3]
        refine ⟨by rw [Nat.mod_mod], trivial, trivial, trivial, trivial, trivial, ?_,
          trivial, trivial, trivial, hs3_tbl⟩
        exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos)).symm
      | succ s ih =>
        intro hs; rcases ih (by omega) with ⟨h0, h1, h2, h5, h6, h7, h8, h9, h10, h15, htbl_s⟩
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          Nat.evalArithProgFrom_append]
        dsimp only
        split_ifs with hlt
        · exact hpp_step (s + 1) (by omega) (by omega) _ h0 h1 h2 h5 h6 h7 h8
            (by simpa using h9) (by simpa using h10) (by simpa using h15) htbl_s
        · exact absurd (by omega : s < ell - 1) hlt
    rw [finRange_flatMap_eq]
    rcases hfold_pp (ell - 1) le_rfl with ⟨h0, h1, h2, _, h6, _, _, _, _, _, _⟩
    have hell_eq : (ell - 1) + 1 = ell := by omega
    rw [hell_eq] at h0
    change Nat.evalArithProgFrom _ _
        (List.map (liftInstr (Fin.castAdd (2 * F.truncLen t))) (memOptPostLoopProg F t))
        (Fin.castAdd (2 * F.truncLen t) reg0) = a ^ n % m
    rw [evalArithProgFrom_liftInstr _ (Fin.castAdd_injective 24 (2 * F.truncLen t))]
    exact eval_memOptPostLoopProg F ht ha n _ h0 h1 h2 h6
  · rw [Nat.evalArithProgFrom_append]
    change Nat.evalArithProgFrom _ _
        (List.map (liftInstr (Fin.castAdd (2 * F.truncLen t))) (memOptTailProg F t))
        (Fin.castAdd (2 * F.truncLen t) reg0) = a ^ n % m
    rw [evalArithProgFrom_liftInstr _ (Fin.castAdd_injective 24 (2 * F.truncLen t))]
    exact eval_memOptTailProg F ht ha n _
      (by simpa [s1] using hs1.1)
      (by simpa [s1] using hs1.2.1)
      (by simpa [s1] using hs1.2.2.1)
      (by simpa [s1] using hs1.2.2.2)

/-- Prime-power specialization ($k = 1$, $m = p^e$) of Theorem 3.1:
`tableFastModExpProg` executes in
$O(H_{\mathcal{T}}(m) + t_0 \log p_0)$ elementary instructions (with no $\log(H_{\mathcal{T}}(m))$
factor) on `24 + 2 * F.truncLen t` registers (for $t_0 \ge 1$). -/
theorem tableFastModExpProg_length_le_prime_pow (F : Nat.FactoredModulus 1)
    {t : Fin 1 → ℕ} (ht : ∀ i, 1 ≤ t i) (a n : ℕ) :
    (tableFastModExpProg F t a n).length ≤
      53 * 1 * F.truncLen t +
        58 * (t ⟨0, by omega⟩ * (Nat.log2 (F.primes ⟨0, by omega⟩) + 1)) + 105 := by
  have hell_pos : 0 < F.truncLen t := F.truncLen_pos t
  have hinit := initProg_length_le F t
  have hBphi := log2_subTotient_add_one_le F t
  have hsum := sum_log2_primes_le F ht
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hinit hBphi hsum
  have hpow1 := Nat.varModPowProg_length_le (k := 1) reg11 reg2 reg4 reg1 reg12 reg13 reg14 reg15
    reg16 reg17 (Nat.log2 (F.subTotient t) + 1)
  have hpow2 := Nat.varModPowProg_length_le (k := 1) reg11 reg2 reg6 reg1 reg12 reg13 reg14 reg15
    reg16 reg17 (Nat.log2 (F.subTotient t) + 1)
  dsimp only [tableFastModExpProg]
  have htbl : (tableBuildProg F (F.truncLen t) hell_pos).length ≤ 31 * F.truncLen t + 3 := by
    dsimp only [tableBuildProg]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hentry_le : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j < F.truncLen t),
        (tableEntryProg F (F.truncLen t) j hj).length ≤ 27 + 4 * algPadicVal j (F.primes 0) := by
      intro j hj1 hj
      dsimp only [tableEntryProg]
      simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
      have hv_len :
          (if algPadicVal j (F.primes 0) = 0 then
            ([] : List (Nat.ArithInstr 1 (24 + 2 * F.truncLen t)))
          else ([Nat.ArithInstr.loadSlot reg11 (.slotP 0)] ++
            Nat.constPowProg reg12 reg11 reg13 (algPadicVal j (F.primes 0))).map
              (liftInstr (emb (F.truncLen t))) ++
            [.mul (vReg (F.truncLen t) j hj) (vReg (F.truncLen t) j hj)
              (emb (F.truncLen t) reg12)]).length ≤
          8 + 4 * algPadicVal j (F.primes 0) := by
        split_ifs with he0
        · simp
        · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
          have hp := Nat.constPowProg_length_le (k := 1) reg12 reg11 reg13
            (algPadicVal j (F.primes 0))
          have hl := log2_le_self (algPadicVal j (F.primes 0))
          omega
      have hu_len : (tableEntryUPart F (F.truncLen t) j hj).length ≤ 16 := by
        dsimp only [tableEntryUPart]
        split_ifs with hj1_eq hv1 hmj hk1
        · simp
        · simp
        · simp
        · simp
        · exact absurd ⟨rfl, by omega⟩ hk1
      omega
    have hgen : ∀ s ≤ F.truncLen t - 1,
        ((List.range s).flatMap fun d ↦
          if hd : d < F.truncLen t - 1 then tableEntryProg F (F.truncLen t) (d + 1) (by omega)
          else []).length ≤
          27 * s + 4 * ∑ j ∈ Finset.Ico 1 (s + 1), algPadicVal j (F.primes 0) := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
        split_ifs with hlt
        · have h1 := ih (by omega); have h2 := hentry_le (s + 1) (by omega) (by omega)
          have hico : Finset.Ico 1 (s + 1 + 1) = insert (s + 1) (Finset.Ico 1 (s + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp)]
          omega
        · exact absurd (by omega : s < F.truncLen t - 1) hlt
    rw [finRange_flatMap_eq]
    have hg0 := hgen (F.truncLen t - 1) le_rfl
    have heq : (F.truncLen t - 1) + 1 = F.truncLen t := by omega
    rw [heq] at hg0
    have hleg : ∑ j ∈ Finset.Ico 1 (F.truncLen t), algPadicVal j (F.primes 0) ≤ F.truncLen t := by
      rcases le_or_gt (F.truncLen t) 1 with hell1 | hell1
      · simp [Finset.Ico_eq_empty_of_le hell1]
      · have hico : Finset.Ico 1 (F.truncLen t) = insert 1 (Finset.Ico 2 (F.truncLen t)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hv1 : algPadicVal 1 (F.primes 0) = 0 := by
          rw [algPadicVal_of_not_dvd 1 (F.prime_primes 0).not_dvd_one]
        rw [hico, Finset.sum_insert (by simp), hv1, zero_add]
        exact sum_algPadicVal_Ico_two_le (F.prime_primes 0) (F.truncLen t)
    dsimp only at hg0 ⊢
    omega
  have hloop :
      ((List.finRange (F.truncLen t - 1)).flatMap fun d ↦
        primePowTableBinomStepProg (k := 1) (F.truncLen t) (d.val + 1) (by omega)).length ≤
        21 * F.truncLen t := by
    have hgen : ∀ s ≤ F.truncLen t - 1,
        ((List.range s).flatMap fun d ↦
          if hd : d < F.truncLen t - 1 then
            primePowTableBinomStepProg (k := 1) (F.truncLen t) (d + 1) (by omega)
          else []).length ≤ 21 * s := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
        split_ifs with hlt
        · have h1 := ih (by omega)
          have hlen21 :
              (primePowTableBinomStepProg (k := 1) (F.truncLen t) (s + 1) (by omega)).length =
                21 := rfl
          omega
        · exact absurd (by omega : s < F.truncLen t - 1) hlt
    rw [finRange_flatMap_eq]
    exact (hgen (F.truncLen t - 1) le_rfl).trans (Nat.mul_le_mul_left 21 (Nat.sub_le _ _))
  split_ifs with hk1
  · rw [memOptPreLoopProg_def, memOptPostLoopProg_def]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have h0eq : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0eq]
    omega
  · exact absurd rfl hk1

/-- General $(k + 1)$-free step-count bound for `tableFastModExpProg` across arbitrary composite
moduli: $O(H_{\mathcal{T}}(m) \log(H_{\mathcal{T}}(m)) + \sum_{i=1}^k t_i \log p_i)$ elementary
instructions on `24 + 2 * F.truncLen t` registers (for $t_i \ge 1$). -/
theorem tableFastModExpProg_length_le {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i) (a n : ℕ) :
    (tableFastModExpProg F t a n).length ≤
      98 * F.truncLen t * (Nat.log2 (F.truncLen t) + 1) +
        58 * (∑ i : Fin k, t i * (Nat.log2 (F.primes i) + 1)) +
        39 * k + 81 := by
  by_cases hk1 : k = 1
  · subst hk1
    have hpp := tableFastModExpProg_length_le_prime_pow F ht a n
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h0eq : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0eq] at hpp
    have hmul : 53 * 1 * F.truncLen t ≤
        98 * F.truncLen t * (Nat.log2 (F.truncLen t) + 1) := by
      nlinarith [F.truncLen_pos t, Nat.zero_le (Nat.log2 (F.truncLen t))]
    omega
  · have hmem := memOptFastModExpProg_length_le F ht a n
    rw [memOptFastModExpProg_def] at hmem
    simp only [List.length_append] at hmem
    have hbranch : tableFastModExpProg F t a n =
        (memOptInitProg t).map (liftInstr (emb (F.truncLen t))) ++
          (memOptTailProg F t).map (liftInstr (emb (F.truncLen t))) := by
      dsimp only [tableFastModExpProg]
      split_ifs
      rfl
    rw [hbranch]
    simp only [List.length_append, List.length_map]
    omega

/-- Composite-modulus obstruction to Hensel lifting from the Euclidean remainder in Lemma 3.4 /
Algorithm 2 (`main.tex` lines 315–330, 395): for $m = 26 = 2 \cdot 13$ ($k = 2$) and $j = 11$
($\gcd(11, 26) = 1$), the remainder $r = 26 \bmod 11 = 4$ is divisible by the full prime power
$2^1 \parallel 26$, so reducing modulo $26 / \gcd(v_4, 26) = 13$ discards all information modulo
$2$. Algorithm 2's seed $x_0 = 6 \in \mathbb{Z}/26\mathbb{Z}$ agrees with $11^{-1} = 19$ modulo
$13$, yet has idempotent residual $1 - 11 \cdot 6 = 13 \in \mathbb{Z}/26\mathbb{Z}$ satisfying
$(1 - 11 \cdot 6)^s = 13 \neq 0$ for all $s \ge 1$ and is a fixed point of quadratic Newton/Hensel
lifting $x \mapsto x (2 - 11 x)$ at $6 \neq 19$. -/
theorem composite_hensel_obstruction_twenty_six :
    let x₀ : ZMod 26 :=
      (((Nat.inversePair 26 (26 % 11)).1 *
        ((26 - 26 / 11) / (Nat.inversePair 26 (26 % 11)).2)) % 26 : ℕ)
    Nat.Coprime 11 26 ∧
      x₀ = 6 ∧
      (11 : ZMod 26)⁻¹ = 19 ∧
      x₀.val % (26 / Nat.gcd (Nat.primePartOf 26 (26 % 11)) 26) =
        ((11 : ZMod 26)⁻¹).val % (26 / Nat.gcd (Nat.primePartOf 26 (26 % 11)) 26) ∧
      x₀ * (2 - 11 * x₀) = x₀ ∧
      x₀ ≠ (11 : ZMod 26)⁻¹ ∧
      ∀ s : ℕ, 1 ≤ s → (1 - (11 : ZMod 26) * x₀) ^ s = 13 := by
  rcases Nat.inversePair_rec_counterexample_twenty_six with ⟨hcop, _, _, hseed, _⟩
  have hinv11 : (11 : ZMod 26)⁻¹ = 19 := ZMod.inv_eq_of_mul_eq_one 26 11 19 (by decide)
  have hv4 : Nat.primePartOf 26 (26 % 11) = 4 := by
    have hr : 26 % 11 = 4 := by norm_num
    rw [hr]
    exact Nat.primePartOf_eq_of_dvd_pow_coprime (by omega) (by omega) (by norm_num) (s := 2)
      (by norm_num) (by decide)
  dsimp only
  rw [hseed, hv4, hinv11]
  refine ⟨hcop, by decide, rfl, by decide, by decide, by decide, ?_⟩
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s _ ih =>
    rw [pow_succ, ih]
    decide

/-- Composite-modulus obstruction to global inverse-pair table lookup after shrinking-modulus prime
exhaustion in Algorithm 4 (`main.tex` line 459): for $m = 1458 = 2^1 \cdot 3^6$ ($k = 2$), $q = 10$,
and step $i = 4$, prime $2$ is already exhausted in $B_3 = \mathrm{binomModulus}(1458, 3) = 243$, so
$d = \gcd(B_3, 4) = 1$, $B_4 = 243$, and computing $\binom{10}{4} \bmod 243 = 210$ from
$\binom{10}{3} \bmod 243 = 120$ and numerator $X = (120 \cdot 7) \bmod 243 = 111$ requires
$4^{-1} \bmod 243 = 61$. However, the global table modulo $1458$ stores
$\mathrm{inversePair}(1458, 4) = (1, 4)$ because $\mathrm{primePartOf}(1458, 4) = 4$ strips the
exhausted prime $2$, causing both the prime-power table formula (`27`) and unreduced division by $d$
times $u_4$ (`111`) to disagree with $\mathrm{modBinom}(1458, 10, 4) = 210$. -/
theorem composite_table_shrinking_modulus_obstruction_1458 :
    let m := 1458
    let B₃ := Nat.binomModulus m 3
    let B₄ := Nat.binomModulus m 4
    let X := (Nat.modBinom m 10 3 * (10 - 3)) % B₃
    let uv := Nat.inversePair m 4
    B₃ = 243 ∧
      B₃.gcd 4 = 1 ∧
      B₄ = 243 ∧
      X = 111 ∧
      uv = (1, 4) ∧
      Nat.modBinom m 10 4 = 210 ∧
      ¬ (uv.2 ∣ X) ∧
      ((X / (uv.2 - (uv.2 - B₃))) * (uv.1 % B₄)) % B₄ = 27 ∧
      ((X / B₃.gcd 4) * (uv.1 % B₄)) % B₄ = 111 ∧
      27 ≠ Nat.modBinom m 10 4 ∧
      111 ≠ Nat.modBinom m 10 4 := by
  have hv4 : Nat.primePartOf 1458 4 = 4 :=
    Nat.primePartOf_eq_of_dvd_pow_coprime (by omega) (by omega) (by norm_num) (s := 2)
      (by norm_num) (by decide)
  have hinv1 : (1 : ZMod 1458)⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one 1458 1 1 (mul_one 1)
  have huv : Nat.inversePair 1458 4 = (1, 4) := by
    have : Fact (1 < 1458) := ⟨by omega⟩
    rw [Prod.ext_iff, Nat.inversePair_fst_of_ne_zero 1458 (by omega), Nat.inversePair_snd, hv4]
    have hdiv : 4 / 4 = 1 := rfl
    rw [hdiv, Nat.cast_one, hinv1, ZMod.val_one]
    exact ⟨rfl, rfl⟩
  have hB3 : Nat.binomModulus 1458 3 = 243 := by decide
  have hB4 : Nat.binomModulus 1458 4 = 243 := by decide
  have hmb3 : Nat.modBinom 1458 10 3 = 120 := by
    have hm := Nat.modBinom_modEq_choose (by omega : 0 < 1458) 10 3
    have hl := Nat.modBinom_lt (by omega : 0 < 1458) 10 3
    rw [hB3] at hm hl
    change Nat.modBinom 1458 10 3 % 243 = (10).choose 3 % 243 at hm
    have hc : (10).choose 3 = 120 := by decide
    rw [hc] at hm
    omega
  have hmb4 : Nat.modBinom 1458 10 4 = 210 := by
    have hm := Nat.modBinom_modEq_choose (by omega : 0 < 1458) 10 4
    have hl := Nat.modBinom_lt (by omega : 0 < 1458) 10 4
    rw [hB4] at hm hl
    change Nat.modBinom 1458 10 4 % 243 = (10).choose 4 % 243 at hm
    have hc : (10).choose 4 = 210 := by decide
    rw [hc] at hm
    omega
  dsimp only
  rw [hB3, hB4, hmb3, hmb4, huv]
  decide

end Papers.arxiv_2401_10497

end
