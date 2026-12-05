/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Tzameret, Lu-Ming Zhang, "Stretching
   Demi-Bits and Nondeterministic-Secure Pseudorandomness", lipics-itcs-2024-95, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2024_95.Defs
public import Papers.lipics_itcs_2024_95.DemiBitStretch
public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Computability.Complexity.ProofSystem
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof Complexity Generators via Demi-Bit Stretching (Section 2.1.3)

This module formalizes the proof-complexity application in Section 2.1.3 of Iddo Tzameret and
Lu-Ming Zhang, *"Stretching Demi-Bits and Nondeterministic-Secure Pseudorandomness"* (LIPIcs ITCS
2024, Article 95, `doi:10.4230/LIPIcs.ITCS.2024.95`).

## Main definitions

* `generatorImageCNF`: the Tseitin CNF formula encoding `r ∈ Im(C)` for a De Morgan circuit `C`
  and target vector `r` (so unsatisfiable iff `r ∉ Im(C)`, matching the refutation form of
  `τ(g)_r` in Section 2.1.3).

## Main results

* `generatorImageCNF_satisfiable_iff`, `generatorImageCNF_mem_UNSAT_iff`: `generatorImageCNF C r`
  is satisfiable iff `r ∈ Im(C)`, and lies in `UNSAT` iff `r ∉ Im(C)`.
* `length_generatorImageCNF`, `length_of_mem_generatorImageCNF`,
  `length_encCNF_generatorImageCNF_le`: exact clause count (`l + 3 * C.code.1.length`), uniform
  3-CNF width, and quadratic bit-length bound on `encCNF (generatorImageCNF C r)`.
* `exists_nondetCircuit_proofSystem_generatorImageCNF`: for any Cook–Reckhow propositional proof
  system `P` for `UNSAT`, checking whether `generatorImageCNF C r` has a `P`-proof of length at
  most `Q` is computable by a nondeterministic circuit on `r` of size polynomial in
  `n + l + Q + C.size`.
* `corollary_2_1_3_proof_complexity_generator`: **Section 2.1.3 Corollary** — stretching a
  `P/poly`-computable 1-demi-bit `b` with `0 < c < 1` yields a `P/poly` generator
  `g : {0, 1}^n → {0, 1}^l` (`l = n + max 1 ⌈n^c⌉`) whose `generatorImageCNF` formulas have no
  polynomial-size proofs in any propositional proof system with probability at least
  `1 - 1 / l^k` for every `k` and all sufficiently large `n`.
* `nonvacuity_generatorImageCNF`: concrete non-degenerate witness of `generatorImageCNF` being
  satisfiable on the image and unsatisfiable outside the image.
-/

public section

namespace Papers.lipics_itcs_2024_95

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter
open Turing.MultiTapeTM
open scoped ENNReal

/-! ### Tseitin CNF encoding of the generator image -/

/-- The Tseitin CNF formula encoding `r ∈ Im(C)` for a De Morgan circuit `C` on `n` inputs and `l`
outputs: unit clauses fixing each output wire `C.outputs i` to `r i`, followed by the Tseitin
clauses of `C.code.1`. Unsatisfiable iff `r ∉ Set.range (C.eval interpretation)`. -/
def generatorImageCNF {n l : ℕ} (C : Circuit signature n l) (r : BitString l) : CNF ℕ :=
  (List.ofFn fun i : Fin l => unitClause ((C.outputs i).toNat, r i)) ++ tseitinCNF n C.code.1

/-- An assignment satisfies `generatorImageCNF C r` iff it sets every output wire `C.outputs i` to
`r i` and satisfies the Tseitin clauses of `C.code.1`. -/
theorem eval_generatorImageCNF_eq_true_iff {n l : ℕ} (C : Circuit signature n l)
    (r : BitString l) (σ : ℕ → Bool) :
    (generatorImageCNF C r).eval σ = true ↔
      (∀ i : Fin l, σ (C.outputs i).toNat = r i) ∧ (tseitinCNF n C.code.1).eval σ = true := by
  simp only [generatorImageCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, eval_unitClause,
    Literal.eval_eq_true_iff]

/-- `generatorImageCNF C r` is satisfiable iff `r` lies in the image of `C`. -/
theorem generatorImageCNF_satisfiable_iff {n l : ℕ} (C : Circuit signature n l)
    (r : BitString l) :
    (generatorImageCNF C r).Satisfiable ↔ ∃ x : BitString n, C.eval interpretation x = r := by
  have hcode := (Circuit.isSome_ofCode_iff (n := n) (m := l) (code := C.code)).1
    (by simp [Circuit.ofCode_code])
  have hout_lt : ∀ i : Fin l, (C.outputs i).toNat < n + C.code.1.length := fun i =>
    hcode.2.2 _ (by simp [Circuit.code])
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hσout, hσts⟩ := (eval_generatorImageCNF_eq_true_iff C r σ).1 hσ
    have hwire := (eval_tseitinCNF_eq_true_iff_evalCode hcode.1 σ).1 hσts
    refine ⟨fun j : Fin n => σ j, funext fun i => ?_⟩
    rw [Circuit.eval_eq_evalOutput, evalOutput, ← hwire _ (hout_lt i), hσout i]
  · rintro ⟨x, hx⟩
    let σ : ℕ → Bool := fun w => (evalCode interpretation false (List.ofFn x) C.code.1).getD w false
    have hσin : ∀ j : Fin n, σ j = x j := fun j => by
      obtain ⟨rest, hrest⟩ := prefix_evalCode interpretation false (List.ofFn x) C.code.1
      dsimp only [σ]
      rw [← hrest, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
        List.getElem_ofFn]
    have hofFn : (List.ofFn fun j : Fin n => σ j) = List.ofFn x :=
      List.ext_getElem (by simp) fun j h₁ _ => by
        simp only [List.getElem_ofFn]
        exact hσin ⟨j, by simpa using h₁⟩
    refine ⟨σ, (eval_generatorImageCNF_eq_true_iff C r σ).2 ⟨fun i => ?_, ?_⟩⟩
    · have hi : C.eval interpretation x i = r i := congrFun hx i
      rw [Circuit.eval_eq_evalOutput, evalOutput] at hi
      exact hi
    · rw [eval_tseitinCNF_eq_true_iff_evalCode hcode.1, hofFn]
      exact fun _ _ => rfl

/-- `generatorImageCNF C r` belongs to `UNSAT` iff `r` is not in the image of `C`. -/
theorem generatorImageCNF_mem_UNSAT_iff {n l : ℕ} (C : Circuit signature n l) (r : BitString l) :
    generatorImageCNF C r ∈ UNSAT ↔ r ∉ Set.range (C.eval interpretation) := by
  rw [mem_UNSAT, generatorImageCNF_satisfiable_iff]
  simp [Set.mem_range]

/-- `generatorImageCNF C r` has `l` output unit clauses and `3` clauses per gate of `C`. -/
theorem length_generatorImageCNF {n l : ℕ} (C : Circuit signature n l) (r : BitString l) :
    (generatorImageCNF C r).length = l + 3 * C.code.1.length := by
  simp only [generatorImageCNF, tseitinCNF, gateClauses, List.length_append, List.length_ofFn,
    List.length_flatMap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  omega

/-- Every clause of `generatorImageCNF C r` has exactly three literals. -/
theorem length_of_mem_generatorImageCNF {n l : ℕ} {C : Circuit signature n l} {r : BitString l}
    {cl : Clause ℕ} (hcl : cl ∈ generatorImageCNF C r) : cl.length = 3 := by
  simp only [generatorImageCNF, List.mem_append, List.mem_ofFn, tseitinCNF, List.mem_flatMap,
    gateClauses] at hcl
  rcases hcl with ⟨_, rfl⟩ | ⟨_, -, _, rfl⟩ <;> simp [unitClause]

/-! ### Bit-level substitution structure and size of `encCNF (generatorImageCNF C r)` -/

private theorem length_bits_le (v : ℕ) : v.bits.length ≤ v := by
  induction v using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Nat.bit_false, Nat.bit0_bits n hn.ne', List.length_cons]
        dsimp only
        omega
    · rw [Nat.bit_true, Nat.bit1_bits, List.length_cons]
      dsimp only
      omega

private theorem var_lt_of_mem_tseitinCNF {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {cl : Clause ℕ} (hcl : cl ∈ tseitinCNF n gates)
    {v : ℕ} {b : Bool} (hlit : (v, b) ∈ cl) : v < n + gates.length := by
  simp only [tseitinCNF, List.mem_flatMap, List.mem_finRange, true_and, gateClauses,
    List.mem_ofFn] at hcl
  obtain ⟨⟨g, hg⟩, j, rfl⟩ := hcl
  simp only [Fin.getElem_fin] at hlit
  obtain ⟨hlen, hlt⟩ := h.getElem g hg
  have hmem := mem_tseitinClause hlit
  rcases hmem with rfl | hmem
  · omega
  · have harg : ∀ (k : ℕ), k < signature.Arity gates[g].1 →
        gates[g].2.getD k 0 < n + g := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hlt _ (List.getElem_mem (by omega))
    cases op_eq : gates[g].1 with
    | const s =>
      rw [op_eq] at hlit
      fin_cases j <;> simp [tseitinClause] at hlit <;> omega
    | not =>
      rw [op_eq] at hlit
      have h0 : gates[g].2.getD 0 0 < n + g := harg 0 (by rw [op_eq]; decide)
      fin_cases j <;>
        (simp only [tseitinClause, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hlit) <;>
        rcases hlit with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    | and =>
      have h0 : gates[g].2.getD 0 0 < n + g := harg 0 (by rw [op_eq]; decide)
      have h1 : gates[g].2.getD 1 0 < n + g := harg 1 (by rw [op_eq]; decide)
      rcases hmem with rfl | rfl <;> omega
    | or =>
      have h0 : gates[g].2.getD 0 0 < n + g := harg 0 (by rw [op_eq]; decide)
      have h1 : gates[g].2.getD 1 0 < n + g := harg 1 (by rw [op_eq]; decide)
      rcases hmem with rfl | rfl <;> omega

private theorem sum_map_le_length_mul {α : Type*} (L : List α) (f : α → ℕ) (K : ℕ)
    (h : ∀ a ∈ L, f a ≤ K) : (L.map f).sum ≤ L.length * K := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem length_encCNF_clause_le {B : ℕ} {cl : Clause ℕ} (hcl3 : cl.length = 3)
    (hvars : ∀ v b, (v, b) ∈ cl → v ≤ B) :
    (encList (encPair encNat encBool) cl).length ≤ 12 * B + 15 := by
  rw [length_encList]
  have hsum_le := sum_map_le_length_mul cl
    (fun lit : ℕ × Bool => 2 * (encPair encNat encBool lit).length + 1) (4 * B + 5)
    fun lit hlit => by
      rcases lit with ⟨v, b⟩
      have hv : v ≤ B := hvars v b hlit
      have hbits : v.bits.length ≤ B := (length_bits_le v).trans hv
      simp only [length_encPair, encNat_apply, encBool_apply, List.length_singleton]
      omega
  rw [hcl3] at hsum_le
  omega

/-- The binary encoding length of `generatorImageCNF C r` is quadratically bounded in
`n + l + C.size`, uniformly in `r`. -/
theorem length_encCNF_generatorImageCNF_le {n l : ℕ} (C : Circuit signature n l)
    (r : BitString l) :
    (encCNF (generatorImageCNF C r)).length ≤
      (l + 3 * C.size) * (24 * (n + C.size) + 31) := by
  have hcode := (Circuit.isSome_ofCode_iff (n := n) (m := l) (code := C.code)).1
    (by simp [Circuit.ofCode_code])
  have hlen_code : C.code.1.length = C.size := by
    change C.program.code.length = C.size
    exact Program.length_code C.program
  have hvars : ∀ cl ∈ generatorImageCNF C r, ∀ v b, (v, b) ∈ cl → v ≤ n + C.size := by
    intro cl hcl v b hlit
    simp only [generatorImageCNF, List.mem_append, List.mem_ofFn] at hcl
    rcases hcl with ⟨i, rfl⟩ | hts
    · simp only [unitClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlit
      have hv : v = (C.outputs i).toNat := by tauto
      rw [hv]
      have hlt : (C.outputs i).toNat < n + C.code.1.length :=
        hcode.2.2 _ (by simp [Circuit.code])
      omega
    · have hlt := var_lt_of_mem_tseitinCNF hcode.1 hts hlit
      omega
  change (encList (encList (encPair encNat encBool)) (generatorImageCNF C r)).length ≤ _
  rw [length_encList]
  have htotal := sum_map_le_length_mul (generatorImageCNF C r)
    (fun cl => 2 * (encList (encPair encNat encBool) cl).length + 1) (24 * (n + C.size) + 31)
    fun cl hcl => by
      have h3 := length_of_mem_generatorImageCNF hcl
      have hle := length_encCNF_clause_le h3 (hvars cl hcl)
      omega
  rw [length_generatorImageCNF, hlen_code] at htotal
  exact htotal

/-- A word family `w : BitString l → List Bool` is substitution-represented of length `M` if every
bit of `w r` is either a constant or a bit of `r`, at positions independent of `r`. -/
private def IsSubstWord {l : ℕ} (M : ℕ) (w : BitString l → List Bool) : Prop :=
  ∃ ρ : Fin M → Fin l ⊕ Bool, ∀ r : BitString l, w r = List.ofFn (substitute ρ r)

private theorem isSubstWord_const {l : ℕ} (u : List Bool) :
    IsSubstWord (l := l) u.length (fun _ => u) := by
  refine ⟨fun j => .inr u[j.val], fun r => ?_⟩
  refine List.ext_getElem (by simp) fun j h₁ _ => ?_
  simp [substitute]

private theorem isSubstWord_bit {l : ℕ} (i : Fin l) :
    IsSubstWord 1 (fun r : BitString l => [r i]) := by
  refine ⟨fun _ => .inl i, fun r => ?_⟩
  simp [substitute]

private theorem isSubstWord_append {l M₁ M₂ : ℕ} {w₁ w₂ : BitString l → List Bool}
    (h₁ : IsSubstWord M₁ w₁) (h₂ : IsSubstWord M₂ w₂) :
    IsSubstWord (M₁ + M₂) (fun r => w₁ r ++ w₂ r) := by
  obtain ⟨ρ₁, hρ₁⟩ := h₁
  obtain ⟨ρ₂, hρ₂⟩ := h₂
  refine ⟨Fin.append ρ₁ ρ₂, fun r => ?_⟩
  dsimp only
  rw [hρ₁ r, hρ₂ r]
  refine List.ext_getElem (by simp) fun j h₁' h₂' => ?_
  simp only [List.length_ofFn] at h₂'
  rw [List.getElem_ofFn]
  by_cases hj : j < M₁
  · rw [List.getElem_append_left (by simp [hj]), List.getElem_ofFn]
    have hcast : (⟨j, h₂'⟩ : Fin (M₁ + M₂)) = Fin.castAdd M₂ ⟨j, hj⟩ := rfl
    rw [hcast]
    simp only [substitute, Fin.append_left]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    have hcast : (⟨j, h₂'⟩ : Fin (M₁ + M₂)) = Fin.natAdd M₁ ⟨j - M₁, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hcast]
    simp only [substitute, Fin.append_right, List.length_ofFn]

private theorem isSubstWord_frame {l M : ℕ} {w : BitString l → List Bool}
    (h : IsSubstWord M w) :
    IsSubstWord (2 * M + 1) (fun r => frame (w r)) := by
  obtain ⟨ρ, hρ⟩ := h
  let ρ' : Fin (2 * M + 1) → Fin l ⊕ Bool := fun j =>
    if h1 : j.val < 2 * M then
      if j.val % 2 = 0 then .inr true else ρ ⟨j.val / 2, by omega⟩
    else .inr false
  refine ⟨ρ', fun r => ?_⟩
  have hlen : (w r).length = M := by rw [hρ r, List.length_ofFn]
  refine List.ext_getElem (by simp [hlen]) fun j h₁ _ => ?_
  rw [getElem_frame (w r) j h₁, List.getElem_ofFn]
  simp only [substitute, ρ', hlen]
  by_cases hlt : j < 2 * M
  · simp only [hlt, dite_true]
    split_ifs with hmod
    · simp
    · simp only [hρ r, List.getElem_ofFn]
      rfl
  · simp [hlt]

private theorem isSubstWord_encList_ofFn {l k : ℕ} (F : Fin k → BitString l → List Bool)
    (hF : ∀ i : Fin k, ∃ M, IsSubstWord M (F i)) :
    ∃ M, IsSubstWord M (fun r => (List.ofFn fun i : Fin k => F i r).flatMap frame) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simpa using isSubstWord_const (l := l) []
  | succ k ih =>
    obtain ⟨M₀, hM₀⟩ := hF 0
    obtain ⟨Mrest, hMrest⟩ := ih (fun i => F i.succ) (fun i => hF i.succ)
    refine ⟨(2 * M₀ + 1) + Mrest, ?_⟩
    have heq : (fun r => (List.ofFn fun i : Fin (k + 1) => F i r).flatMap frame) =
        fun r => frame (F 0 r) ++ (List.ofFn fun i : Fin k => F i.succ r).flatMap frame := by
      funext r
      rw [List.ofFn_succ, List.flatMap_cons]
    rw [heq]
    exact isSubstWord_append (isSubstWord_frame hM₀) hMrest

private theorem exists_substWord_encCNF_generatorImageCNF {n l : ℕ} (C : Circuit signature n l) :
    ∃ (M : ℕ) (ρ : Fin M → Fin l ⊕ Bool),
      M ≤ (l + 3 * C.size) * (24 * (n + C.size) + 31) ∧
      ∀ r : BitString l, encCNF (generatorImageCNF C r) = List.ofFn (substitute ρ r) := by
  have hunit : ∀ i : Fin l, ∃ M,
      IsSubstWord M (fun r : BitString l =>
        encList (encPair encNat encBool) (unitClause ((C.outputs i).toNat, r i))) := by
    intro i
    have hlit : ∃ m, IsSubstWord m
        (fun r : BitString l => encPair encNat encBool ((C.outputs i).toNat, r i)) := by
      refine ⟨(frame (encNat (C.outputs i).toNat)).length + 1, ?_⟩
      have h1 := isSubstWord_const (l := l) (frame (encNat (C.outputs i).toNat))
      have h2 := isSubstWord_bit i
      exact isSubstWord_append h1 h2
    obtain ⟨m, hm⟩ := hlit
    have hfr := isSubstWord_frame hm
    have h3 : IsSubstWord ((2 * m + 1) + ((2 * m + 1) + ((2 * m + 1) + 0)))
        (fun r => frame (encPair encNat encBool ((C.outputs i).toNat, r i)) ++
          (frame (encPair encNat encBool ((C.outputs i).toNat, r i)) ++
            (frame (encPair encNat encBool ((C.outputs i).toNat, r i)) ++ []))) :=
      isSubstWord_append hfr (isSubstWord_append hfr (isSubstWord_append hfr
        (isSubstWord_const (l := l) [])))
    have h3_eq : (fun r : BitString l =>
        encList (encPair encNat encBool) (unitClause ((C.outputs i).toNat, r i))) =
      fun r => frame (encPair encNat encBool ((C.outputs i).toNat, r i)) ++
        (frame (encPair encNat encBool ((C.outputs i).toNat, r i)) ++
          (frame (encPair encNat encBool ((C.outputs i).toNat, r i)) ++ [])) := by
      funext r
      simp only [unitClause, encList_cons, encList_nil]
    refine ⟨(2 * m + 1) + ((2 * m + 1) + ((2 * m + 1) + 0)), ?_⟩
    rw [h3_eq]
    exact h3
  obtain ⟨M₁, hM₁⟩ := isSubstWord_encList_ofFn
    (fun i r => encList (encPair encNat encBool) (unitClause ((C.outputs i).toNat, r i))) hunit
  have hts : IsSubstWord (encCNF (tseitinCNF n C.code.1)).length
      (fun _ : BitString l => encCNF (tseitinCNF n C.code.1)) :=
    isSubstWord_const (encCNF (tseitinCNF n C.code.1))
  have hall := isSubstWord_append hM₁ hts
  have heq : (fun r : BitString l => encCNF (generatorImageCNF C r)) =
      fun r => ((List.ofFn fun i : Fin l =>
        encList (encPair encNat encBool) (unitClause ((C.outputs i).toNat, r i))).flatMap frame) ++
          encCNF (tseitinCNF n C.code.1) := by
    funext r
    simp only [generatorImageCNF, encCNF, encList_append]
    congr 1
    change (List.ofFn fun i : Fin l => unitClause ((C.outputs i).toNat, r i)).flatMap
      (frame ∘ encList (encPair encNat encBool)) = _
    symm
    rw [show (fun i : Fin l =>
        encList (encPair encNat encBool) (unitClause ((C.outputs i).toNat, r i))) =
      encList (encPair encNat encBool) ∘
        fun i : Fin l => unitClause ((C.outputs i).toNat, r i) from rfl,
      ← List.map_ofFn, List.flatMap_map]
    rfl
  obtain ⟨ρ, hρ⟩ := hall
  rw [← heq] at hρ
  have hρ' : ∀ r : BitString l, encCNF (generatorImageCNF C r) = List.ofFn (substitute ρ r) :=
    fun r => hρ r
  have hlen : M₁ + (encCNF (tseitinCNF n C.code.1)).length ≤
      (l + 3 * C.size) * (24 * (n + C.size) + 31) := by
    let r0 : BitString l := fun _ => false
    have hlen_eq : (encCNF (generatorImageCNF C r0)).length =
        M₁ + (encCNF (tseitinCNF n C.code.1)).length := by
      rw [hρ' r0, List.length_ofFn]
    rw [← hlen_eq]
    exact length_encCNF_generatorImageCNF_le C r0
  exact ⟨M₁ + (encCNF (tseitinCNF n C.code.1)).length, ρ, hlen, hρ'⟩

/-! ### Nondeterministic circuit complexity of proof checking -/

private theorem exists_proof_le_iff_exists_unframe {P : ProofSystem encCNF UNSAT} {Q : ℕ}
    {φ : CNF ℕ} :
    (∃ π : List Bool, π.length ≤ Q ∧ P π = φ) ↔
      ∃ u : BitString (2 * Q + 1), P (unframe (List.ofFn u)) = φ := by
  constructor
  · rintro ⟨π, hlen, hP⟩
    let w : List Bool := frame π ++ List.replicate (2 * Q - 2 * π.length) false
    have hw_len : w.length = 2 * Q + 1 := by
      simp only [w, List.length_append, length_frame, List.length_replicate]
      omega
    let u : BitString (2 * Q + 1) := fun j => w[j.val]'(by omega)
    have hu : List.ofFn u = w :=
      List.ext_getElem (by simp [hw_len]) fun j h₁ _ => by
        simp only [List.getElem_ofFn, u]
    refine ⟨u, ?_⟩
    rw [hu, unframe_frame_append, hP]
  · rintro ⟨u, hP⟩
    refine ⟨unframe (List.ofFn u), ?_, hP⟩
    have hle := length_unframe_add_dropFrame_le (List.ofFn u)
    rw [List.length_ofFn] at hle
    omega

/-- For any Cook–Reckhow propositional proof system `P` for `UNSAT`, there exist constants `K, e`
(depending only on `P`) such that for any circuit `C : Circuit signature n l` and proof-length
bound `Q`, there is a nondeterministic circuit `D` on `l` bits of size at most
`K * (n + l + Q + C.size + 1) ^ e` accepting `r` iff `generatorImageCNF C r` has a `P`-proof of
length at most `Q`. -/
theorem exists_nondetCircuit_proofSystem_generatorImageCNF (P : ProofSystem encCNF UNSAT) :
    ∃ K e : ℕ, ∀ (n l Q : ℕ) (C : Circuit signature n l),
      ∃ D : NondetCircuit l,
        (∀ r : BitString l,
          D.accepts r = true ↔ ∃ π : List Bool, π.length ≤ Q ∧ P π = generatorImageCNF C r) ∧
        D.size ≤ K * (n + l + Q + C.size + 1) ^ e := by
  have hcheck : ComputableInPolyTime
      (fun x : CNF ℕ × List Bool => decide (P (unframe x.2) = x.1))
      (encPair encCNF encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      ((P.computable.comp ComputableInPolyTime.unframe).comp
        (ComputableInPolyTime.snd encCNF encBits))
      (ComputableInPolyTime.fst encCNF encBits)
  obtain ⟨L, hL, hVL⟩ := PPoly.exists_of_polyTime hcheck
  obtain ⟨A, d, hA⟩ := polynomiallyBounded_iff_le.1 hL
  refine ⟨A * 191 ^ d + 3, 2 * d + 1, fun n l Q C => ?_⟩
  obtain ⟨M, ρ_cnf, hM_le, hρ_cnf⟩ := exists_substWord_encCNF_generatorImageCNF C
  obtain ⟨ρ_fr, hρ_fr⟩ := isSubstWord_frame ⟨ρ_cnf, hρ_cnf⟩
  have hρ_fr' : ∀ r : BitString l,
      frame (encCNF (generatorImageCNF C r)) = List.ofFn (substitute ρ_fr r) :=
    fun r => hρ_fr r
  let W := 2 * Q + 1
  let N := (2 * M + 1) + W
  let ρ_all : Fin N → Fin (l + W) ⊕ Bool := fun j =>
    if h : j.val < 2 * M + 1 then
      (ρ_fr ⟨j.val, h⟩).map (Fin.castAdd W) id
    else
      .inl (Fin.natAdd l ⟨j.val - (2 * M + 1), by omega⟩)
  have hρ_all : ∀ (r : BitString l) (u : BitString W),
      List.ofFn (substitute ρ_all (Fin.append r u)) =
        frame (encCNF (generatorImageCNF C r)) ++ List.ofFn u := by
    intro r u
    have hfr_len : (frame (encCNF (generatorImageCNF C r))).length = 2 * M + 1 := by
      rw [hρ_fr' r, List.length_ofFn]
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append, hfr_len, N])
      fun j h₁ h₂ => ?_
    simp only [List.length_ofFn] at h₁
    rw [List.getElem_ofFn]
    by_cases hj : j < 2 * M + 1
    · rw [List.getElem_append_left (by omega)]
      have hfr_j : (frame (encCNF (generatorImageCNF C r)))[j]'(by omega) =
          substitute ρ_fr r ⟨j, hj⟩ := by
        simp only [hρ_fr' r, List.getElem_ofFn]
      rw [hfr_j]
      simp only [substitute, ρ_all, hj, dite_true]
      cases hval : ρ_fr ⟨j, hj⟩ with
      | inl i => simp [Fin.append_left]
      | inr b => simp
    · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      simp only [substitute, ρ_all, hj, dite_false, Sum.elim_inl, hfr_len, Fin.append_right]
  let V : BooleanFunction (l + W) := fun z => L.slice N (substitute ρ_all z)
  let D : NondetCircuit l := NondetCircuit.ofVerifier V
  refine ⟨D, fun r => ?_, ?_⟩
  · rw [NondetCircuit.ofVerifier_accepts]
    simp only [existsGuess, decide_eq_true_eq]
    rw [exists_proof_le_iff_exists_unframe]
    refine exists_congr fun u => ?_
    change L.slice N (substitute ρ_all (Fin.append r u)) = true ↔ _
    rw [Language.slice_eq_true_iff, hρ_all r u]
    have hiff := hVL (generatorImageCNF C r, List.ofFn u)
    simpa [encPair_apply, encBits_apply] using hiff.symm
  · have hD_size : D.size = l + W + complexity interpretation (single V) :=
      NondetCircuit.ofVerifier_size V
    have hV_comp : complexity interpretation (single V) ≤
        complexity interpretation (single (L.slice N)) + 2 :=
      complexity_substitute_le ρ_all (L.slice N)
    have hslice_comp : complexity interpretation (single (L.slice N)) ≤ A * (N + 1) ^ d := hA N
    set B := n + l + Q + C.size + 1
    have hB_pos : 1 ≤ B := by omega
    have hM_B : M ≤ 93 * B ^ 2 := by
      have h1 : l + 3 * C.size ≤ 3 * B := by omega
      have h2 : 24 * (n + C.size) + 31 ≤ 31 * B := by omega
      calc M ≤ (l + 3 * C.size) * (24 * (n + C.size) + 31) := hM_le
        _ ≤ (3 * B) * (31 * B) := Nat.mul_le_mul h1 h2
        _ = 93 * B ^ 2 := by ring
    have hB_le_sq : B ≤ B ^ 2 := by nlinarith
    have hN1_le : N + 1 ≤ 191 * B ^ 2 := by
      have hN_eq : N + 1 = 2 * M + 2 * Q + 3 := by dsimp [N, W]; omega
      have hQ3 : 2 * Q + 3 ≤ 5 * B := by omega
      nlinarith
    have hpow_le : (N + 1) ^ d ≤ 191 ^ d * B ^ (2 * d) := by
      calc (N + 1) ^ d ≤ (191 * B ^ 2) ^ d := Nat.pow_le_pow_left hN1_le d
        _ = 191 ^ d * (B ^ 2) ^ d := Nat.mul_pow _ _ _
        _ = 191 ^ d * B ^ (2 * d) := by rw [← pow_mul]
    have hB2d_le : B ^ (2 * d) ≤ B ^ (2 * d + 1) :=
      Nat.pow_le_pow_right hB_pos (Nat.le_succ (2 * d))
    have hB1_le : B ≤ B ^ (2 * d + 1) := by
      simpa using Nat.pow_le_pow_right hB_pos (show 1 ≤ 2 * d + 1 by omega)
    have hlin : l + W + 2 ≤ 3 * B := by dsimp [W]; omega
    calc D.size = l + W + complexity interpretation (single V) := hD_size
      _ ≤ l + W + (A * (N + 1) ^ d + 2) := by omega
      _ = A * (N + 1) ^ d + (l + W + 2) := by omega
      _ ≤ A * (191 ^ d * B ^ (2 * d)) + 3 * B := by
          exact Nat.add_le_add (Nat.mul_le_mul_left A hpow_le) hlin
      _ ≤ A * (191 ^ d * B ^ (2 * d + 1)) + 3 * B ^ (2 * d + 1) := by
          exact Nat.add_le_add
            (Nat.mul_le_mul_left A (Nat.mul_le_mul_left (191 ^ d) hB2d_le))
            (Nat.mul_le_mul_left 3 hB1_le)
      _ = (A * 191 ^ d + 3) * B ^ (2 * d + 1) := by ring

/-! ### Section 2.1.3 Corollary: Stretching proof complexity generators -/

private theorem eventually_poly_lt_rpow_two_aux (C k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (C : ℝ) * ((N : ℝ) + 1) ^ k < (2 : ℝ) ^ ((N : ℝ) ^ δ) := by
  obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt hδ
  set K := K0 + 1
  have hK_pos : 0 < K := Nat.succ_pos K0
  have hK_le : (1 : ℝ) / (K : ℝ) ≤ δ := by
    simpa [K, Nat.cast_add, Nat.cast_one] using hK0.le
  let P : ℕ → ℕ := fun u => C * ((u + 1) ^ K + 1) ^ k
  have hP_poly : PolynomiallyBounded P := by
    have h1 : PolynomiallyBounded (fun u : ℕ => u + 1) :=
      PolynomiallyBounded.id.add (.const 1)
    have h2 : PolynomiallyBounded (fun u : ℕ => ((u + 1) ^ K + 1) ^ k) :=
      ((h1.pow K).add (.const 1)).pow k
    exact (PolynomiallyBounded.const C).mul h2
  obtain ⟨U0, hU0⟩ := eventually_atTop.mp hP_poly.eventually_lt_two_pow
  refine (eventually_ge_atTop (max 1 (U0 ^ K))).mono fun N hN => ?_
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_U : U0 ^ K ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let u := ⌊(N : ℝ) ^ ((1 : ℝ) / (K : ℝ))⌋₊
  have hu_ge : U0 ≤ u := by
    apply Nat.le_floor
    have hU_le : (U0 : ℝ) ^ (K : ℝ) ≤ (N : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hN_U
    have hpow := Real.rpow_le_rpow (by positivity) hU_le
      (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
    rw [← Real.rpow_mul (Nat.cast_nonneg U0),
      mul_one_div_cancel (by positivity : (K : ℝ) ≠ 0), Real.rpow_one] at hpow
    exact hpow
  have hu_le : (u : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
  have hN_lt_u : N ≤ (u + 1) ^ K := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow := pow_lt_pow_left₀ hlt (by positivity) hK_pos.ne'
    have hlhs : ((N : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ K = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        one_div_mul_cancel (by positivity : (K : ℝ) ≠ 0), Real.rpow_one]
    rw [hlhs] at hpow
    have hpow_nat : N < (u + 1) ^ K := by exact_mod_cast hpow
    exact hpow_nat.le
  have hpoly_lt : (C : ℝ) * ((N : ℝ) + 1) ^ k < (2 : ℝ) ^ u := by
    have hle_nat : C * (N + 1) ^ k ≤ P u := by
      dsimp only [P]
      gcongr
    have hlt_nat : C * (N + 1) ^ k < 2 ^ u := lt_of_le_of_lt hle_nat (hU0 u hu_ge)
    exact_mod_cast hlt_nat
  have hu_rpow : (u : ℝ) ≤ (N : ℝ) ^ δ :=
    hu_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hK_le)
  have htwo_le : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((N : ℝ) ^ δ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_rpow
  exact hpoly_lt.trans_le htwo_le

private theorem eventually_polynomiallyBounded_lt_rpow_two {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (f n : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ δ) := by
  obtain ⟨C, k, hC⟩ := polynomiallyBounded_iff_le.1 hf
  refine (eventually_poly_lt_rpow_two_aux C k hδ).mono fun n hn => ?_
  have hle : (f n : ℝ) ≤ (C : ℝ) * ((n : ℝ) + 1) ^ k := by exact_mod_cast hC n
  exact hle.trans_lt hn

/-- **Section 2.1.3 Corollary (Stretching proof complexity generators)**: given a `P/poly`
1-demi-bit generator `b` and `0 < c < 1`, the stretched generator `g = demiStretch b hb c hc0 hc1`
(with output length `l n = n + max 1 ⌈n^c⌉`) is computed by a polynomial-size circuit family `C`
such that for every Cook–Reckhow propositional proof system `P` for `UNSAT`, every polynomial
proof-size bound `q`, and every exponent `k`, for all sufficiently large `n`, the uniform
probability over `r ∈ {0, 1}^{l n}` that `generatorImageCNF (C n) r` has a `P`-proof of length
at most `q(n)` is strictly less than `1 / (l n)^k`. -/
theorem corollary_2_1_3_proof_complexity_generator
    (b : PolyCircuitGenerator) (hb : ∀ n, b.outLen n = n + 1) (hb_demi : IsDemiBit b)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    let g := demiStretch b hb c hc0 hc1
    ∃ C : ∀ n, Circuit signature n (g.outLen n),
      (∀ n, (C n).Computes interpretation (g.eval n)) ∧
      PolynomiallyBounded (fun n => (C n).size) ∧
      ∀ (P : ProofSystem encCNF UNSAT) (q : Polynomial ℕ) (k : ℕ),
        ∀ᶠ n : ℕ in atTop,
          uniformProb (fun r : BitString (g.outLen n) =>
            decide (∃ m : Fin (q.eval n + 1), ∃ π : BitString m.val,
              P (List.ofFn π) = generatorImageCNF (C n) r)) <
            1 / ((g.outLen n : ℝ) ^ k) := by
  let g := demiStretch b hb c hc0 hc1
  choose C hC_comp hC_size using fun n =>
    exists_computes_size_eq_complexity (I := interpretation) (f := g.eval n)
  have hC_poly : PolynomiallyBounded (fun n => (C n).size) := by
    simpa [hC_size] using g.inPPoly
  have hg_demi : IsDemiBit g := theorem25_demiBitStretch b hb hb_demi c hc0 hc1
  obtain ⟨ε, hε, hfreq⟩ := hg_demi
  have hl_poly : PolynomiallyBounded g.outLen := by
    refine PolynomiallyBounded.mono_of_le (g := fun n => 2 * n + 1)
      (((PolynomiallyBounded.const 2).mul .id).add (.const 1)) fun n => ?_
    have hbc : stretchBlockCount c n ≤ n + 1 := stretchBlockCount_le_succ hc0.le hc1.le n
    dsimp only [g]
    rw [demiStretch_outLen]
    omega
  refine ⟨C, hC_comp, hC_poly, fun P q k => ?_⟩
  obtain ⟨K, e, hD_exists⟩ := exists_nondetCircuit_proofSystem_generatorImageCNF P
  choose D hD_acc hD_size using fun n => hD_exists n (g.outLen n) (q.eval n) (C n)
  have hq_poly : PolynomiallyBounded (fun n => q.eval n) := by
    have : PolynomiallyBounded (fun n => q.eval n) := by fun_prop
    exact this
  let s : ℕ → ℕ := fun n => max (D n).size ((g.outLen n) ^ k)
  have hs_poly : PolynomiallyBounded s := by
    have hB_poly : PolynomiallyBounded (fun n => n + g.outLen n + q.eval n + (C n).size + 1) :=
      (((PolynomiallyBounded.id.add hl_poly).add hq_poly).add hC_poly).add (.const 1)
    have hD_poly : PolynomiallyBounded (fun n => (D n).size) :=
      ((PolynomiallyBounded.const K).mul (hB_poly.pow e)).mono_of_le hD_size
    have hlk_poly : PolynomiallyBounded (fun n => (g.outLen n) ^ k) := hl_poly.pow k
    exact (hD_poly.add hlk_poly).mono_of_le fun n => by
      dsimp only [s]
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  filter_upwards [hfreq, eventually_polynomiallyBounded_lt_rpow_two hs_poly hε] with n hn_demi hn_lt
  have hacc_eq : ∀ r : BitString (g.outLen n),
      (D n).accepts r =
        decide (∃ m : Fin (q.eval n + 1), ∃ π : BitString m.val,
          P (List.ofFn π) = generatorImageCNF (C n) r) := by
    intro r
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hD_acc n r]
    exact ⟨fun ⟨π, hlen, hP⟩ =>
        ⟨⟨π.length, Nat.lt_succ_of_le hlen⟩, fun i => π[i], by simpa using hP⟩,
      fun ⟨m, π, hP⟩ => ⟨List.ofFn π, by simp; omega, hP⟩⟩
  rw [← uniformProb_congr hacc_eq]
  have hzero : uniformProb (fun x : BitString n => (D n).accepts (g.eval n x)) = 0 := by
    rw [uniformProb_eq_zero_iff]
    intro x
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨π, -, hπ⟩ := (hD_acc n (g.eval n x)).1 htrue
    have hunsat : generatorImageCNF (C n) (g.eval n x) ∈ UNSAT := hπ ▸ P.mem π
    rw [generatorImageCNF_mem_UNSAT_iff] at hunsat
    exact hunsat ⟨x, hC_comp n x⟩
  have hlk_pos : 0 < (g.outLen n) ^ k := Nat.pow_pos (Nat.zero_lt_of_lt (g.stretching n))
  have hs_pos : 0 < s n := lt_of_lt_of_le hlk_pos (le_max_right _ _)
  have hnot_break : ¬ BreaksDemi (g.eval n) (s n) := by
    intro hbr
    have hge := (ofReal_le_demiHardness_iff.mp hn_demi) (s n) hbr
    linarith
  have hlt_inv : uniformProb (D n).accepts < (1 : ℝ) / (s n : ℝ) := by
    by_contra hge
    push Not at hge
    exact hnot_break ⟨hs_pos, D n, le_max_left _ _, hge, hzero⟩
  have hinv_le : (1 : ℝ) / (s n : ℝ) ≤ 1 / ((g.outLen n : ℝ) ^ k) := by
    have hpos_r : (0 : ℝ) < ((g.outLen n : ℝ) ^ k) := by
      exact_mod_cast hlk_pos
    have hle_r : ((g.outLen n : ℝ) ^ k) ≤ (s n : ℝ) := by
      exact_mod_cast (le_max_right (D n).size ((g.outLen n) ^ k))
    exact one_div_le_one_div_of_le hpos_r hle_r
  exact hlt_inv.trans_le hinv_le

/-! ### Non-vacuity witness -/

/-- Concrete non-degenerate witness of `generatorImageCNF`: the circuit `x ↦ (x 0, !x 0)` on 1
input and 2 outputs (with 1 NOT gate) yields a satisfiable `generatorImageCNF` on its image and an
unsatisfiable `generatorImageCNF` outside its image. -/
theorem nonvacuity_generatorImageCNF :
    ∃ (C : Circuit signature 1 2) (x : BitString 1) (rOff : BitString 2),
      0 < C.size ∧
      (generatorImageCNF C (C.eval interpretation x)).Satisfiable ∧
      generatorImageCNF C rOff ∈ UNSAT := by
  let cId : Circuit signature 1 1 := Circuit.id signature 1
  let cNot : Circuit signature 1 1 := (Formula.not (Formula.input 0)).toCircuit
  let C : Circuit signature 1 2 := cId.append cNot
  have hC_eval : ∀ x : BitString 1,
      C.eval interpretation x 0 = x 0 ∧ C.eval interpretation x 1 = !(x 0) := by
    intro x
    constructor
    · change (cId.append cNot).eval interpretation x (Fin.castAdd 1 0) = x 0
      rw [Circuit.eval_append, Fin.append_left]
      simp [cId]
    · change (cId.append cNot).eval interpretation x (Fin.natAdd 1 0) = !(x 0)
      rw [Circuit.eval_append, Fin.append_right]
      simp [cNot]
  have hC_pos : 0 < C.size := by
    have hsz : C.size = cId.size + cNot.size := Circuit.size_append cId cNot
    have hnot : cNot.size = 1 := by
      simp [cNot, Formula.size_toCircuit, Formula.not, Formula.size]
    omega
  refine ⟨C, fun _ => true, fun _ => true, hC_pos, ?_, ?_⟩
  · exact (generatorImageCNF_satisfiable_iff C _).2 ⟨fun _ => true, rfl⟩
  · rw [generatorImageCNF_mem_UNSAT_iff]
    rintro ⟨x, hx⟩
    have h0 : C.eval interpretation x 0 = true := congrFun hx 0
    have h1 : C.eval interpretation x 1 = true := congrFun hx 1
    have ⟨he0, he1⟩ := hC_eval x
    rw [he0] at h0
    rw [he1, h0] at h1
    simp at h1

end Papers.lipics_itcs_2024_95
