module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, Leo Lobski, Fabio
   Zanasi, "Learning Closed Signal Flow Graphs", arXiv:2407.00245,
   https://arxiv.org/abs/2407.00245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00245.SignalFlowGraphs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Companion cSFG Construction and Stream-to-cSFG Equivalence

Formalizes the `i`-register hypothesis cSFG construction in Section 3 (`main.tex:158-171`), the
register stream equations and duality with the companion WSA in Theorem `thm:correctness`
(`main.tex:172-194, 247-258`), Theorem (`\label{Stream to SFG}`, `main.tex:104-106`), and the
Fibonacci and `a + n + 1` cSFG examples (`main.tex:53-57, 101-102`) of *Learning Closed Signal
Flow Graphs* (`arXiv:2407.00245`).

## Main definitions

* `Papers.arxiv_2407_00245.companionRegStream`: register output streams `τ⁰, ..., τⁱ⁻¹` solving
  the linear stream system in `main.tex:249-254`.
* `Papers.arxiv_2407_00245.canonicalRegInit`: canonical register initialization `(1, 0, ..., 0)`.
* `Papers.arxiv_2407_00245.hypothesisCSFG`: the `i`-register closed signal flow graph
  constructed from stream prefixes, feedback coefficients, and initial register values
  (`main.tex:158-168`).
* `Papers.arxiv_2407_00245.linearStreamCSFG` and `fibonacciCSFG`: paper example cSFGs.

## Main results

* `companionRegStream_output_eq_wsa` and `hypothesisCSFG_stream_eq_wsa`: exact duality between
  the companion cSFG and `companionWSA`.
* `isRationalStream_iff_exists_csfg`: Theorem (`\label{Stream to SFG}`, `main.tex:104-106`): a
  stream `σ ∈ k^ω` is rational iff there exists a cSFG implementing `σ`.
* `linearStreamCSFG_stream` and `fibonacciCSFG_stream`: verification of the paper's cSFG examples.
-/

public section

namespace Papers.arxiv_2407_00245

universe u

section CompanionConstruction

variable {k : Type u} [Field k]

/-- Canonical initial register vector `(1, 0, ..., 0)` of length `i ≥ 1`. -/
def canonicalRegInit (i : ℕ) : Fin i → k :=
  fun j ↦ if j.1 = 0 then 1 else 0

@[simp]
theorem canonicalRegInit_zero (i : ℕ) (hi : 0 < i) :
    canonicalRegInit (k := k) i ⟨0, hi⟩ = 1 := by
  rfl

theorem canonicalRegInit_ne_zero (i : ℕ) {j : Fin i} (hj : j.1 ≠ 0) :
    canonicalRegInit (k := k) i j = 0 := by
  change (if j.1 = 0 then (1 : k) else 0) = 0
  simp [hj]

/-- One step of the register state vector update from `main.tex:249-254`:
`(regStep coeffs r) 0 = coeffs 0 * r (last)` and
`(regStep coeffs r) (j + 1) = r j + coeffs (j + 1) * r (last)`. -/
def companionRegStep (i : ℕ) (hi : 0 < i) (coeffs regInit : Fin i → k) : Fin i → k :=
  fun j ↦
    if hj : j.1 = 0 then
      coeffs j * regInit ⟨i - 1, by omega⟩
    else
      regInit ⟨j.1 - 1, by omega⟩ + coeffs j * regInit ⟨i - 1, by omega⟩

/-- The `i` register output streams `τ⁰, ..., τⁱ⁻¹` solving the system of equations in
`main.tex:249-254`: `τʲ = rʲ + X · (τʲ⁻¹ + cⱼ · τⁱ⁻¹)` (with `τ⁰ = r⁰ + X · (c₀ · τⁱ⁻¹)`). -/
def companionRegStream (i : ℕ) (hi : 0 < i) (coeffs regInit : Fin i → k) : Fin i → ℕ → k
  | j, 0 => regInit j
  | j, m + 1 => companionRegStream i hi coeffs (companionRegStep i hi coeffs regInit) j m

@[simp]
theorem companionRegStream_zero (i : ℕ) (hi : 0 < i) (coeffs regInit : Fin i → k) (j : Fin i) :
    companionRegStream i hi coeffs regInit j 0 = regInit j := by
  rfl

theorem companionRegStream_succ_zero (i : ℕ) (hi : 0 < i) (coeffs regInit : Fin i → k) (m : ℕ) :
    companionRegStream i hi coeffs regInit ⟨0, hi⟩ (m + 1) =
      coeffs ⟨0, hi⟩ * companionRegStream i hi coeffs regInit ⟨i - 1, by omega⟩ m := by
  induction m generalizing regInit with
  | zero =>
    simp [companionRegStream, companionRegStep]
  | succ m ih =>
    exact ih (companionRegStep i hi coeffs regInit)

theorem companionRegStream_succ_pos (i : ℕ) (hi : 0 < i) (coeffs regInit : Fin i → k)
    {j : Fin i} (hj : 0 < j.1) (m : ℕ) :
    companionRegStream i hi coeffs regInit j (m + 1) =
      companionRegStream i hi coeffs regInit ⟨j.1 - 1, by omega⟩ m +
        coeffs j * companionRegStream i hi coeffs regInit ⟨i - 1, by omega⟩ m := by
  induction m generalizing regInit with
  | zero =>
    have hne : j.1 ≠ 0 := by omega
    simp [companionRegStream, companionRegStep, hne]
  | succ m ih =>
    exact ih (companionRegStep i hi coeffs regInit)

/-- Exact duality between the register streams `τʲ` (`main.tex:249-257`) and the companion WSA
streams (`main.tex:172-194`):
`∑ j, vals j * τʲ m = ∑ j, regInit j * (companionWSA i vals coeffs).stream j m`. -/
theorem companionRegStream_output_eq_wsa (i : ℕ) (hi : 0 < i) (vals coeffs regInit : Fin i → k)
    (m : ℕ) :
    ∑ j : Fin i, vals j * companionRegStream i hi coeffs regInit j m =
      ∑ j : Fin i, regInit j * (companionWSA i vals coeffs).stream j m := by
  induction m generalizing regInit with
  | zero =>
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [companionRegStream, companionWSA_output, mul_comm]
  | succ m ih =>
    calc
      ∑ j : Fin i, vals j * companionRegStream i hi coeffs regInit j (m + 1)
          = ∑ j : Fin i,
              vals j * companionRegStream i hi coeffs (companionRegStep i hi coeffs regInit) j m :=
        rfl
      _ = ∑ j : Fin i,
            companionRegStep i hi coeffs regInit j * (companionWSA i vals coeffs).stream j m :=
        ih (companionRegStep i hi coeffs regInit)
      _ = ∑ j : Fin i, regInit j * (companionWSA i vals coeffs).stream j (m + 1) := by
        set W := companionWSA i vals coeffs
        have hstep :
            ∑ j : Fin i, companionRegStep i hi coeffs regInit j * W.stream j m =
              (∑ j : Fin i,
                if hj : j.1 = 0 then 0 else regInit ⟨j.1 - 1, by omega⟩ * W.stream j m) +
              regInit ⟨i - 1, by omega⟩ * (∑ j : Fin i, coeffs j * W.stream j m) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.1 = 0
          · simp only [companionRegStep, hj, ↓reduceDIte, zero_add]
            ring
          · simp only [companionRegStep, hj, ↓reduceDIte]
            ring
        have hshift :
            (∑ j : Fin i,
              if hj : j.1 = 0 then (0 : k) else regInit ⟨j.1 - 1, by omega⟩ * W.stream j m) =
            ∑ j : Fin i, if hj : j.1 + 1 < i then
              regInit j * W.stream ⟨j.1 + 1, hj⟩ m else 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin i ↦ j.1 = 0)]
          have hz1 : ∑ j ∈ Finset.univ.filter (fun j : Fin i ↦ j.1 = 0),
              (if hj : j.1 = 0 then (0 : k) else regInit ⟨j.1 - 1, by omega⟩ * W.stream j m) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              simp [hj.2]
          rw [hz1, zero_add]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin i ↦ j.1 + 1 < i)]
          have hz2 : ∑ j ∈ Finset.univ.filter (fun j : Fin i ↦ ¬ j.1 + 1 < i),
              (if hj : j.1 + 1 < i then regInit j * W.stream ⟨j.1 + 1, hj⟩ m else (0 : k)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              simp [hj.2]
          rw [hz2, add_zero]
          refine Finset.sum_bij (fun j hj ↦ ⟨j.1 + 1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
          · intro j₁ _ j₂ _ h
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact Fin.ext (by omega)
          · intro s hs
            rw [Finset.mem_filter] at hs
            have hs2 : s.1 < i := s.2
            have hsne : s.1 ≠ 0 := hs.2
            refine ⟨⟨s.1 - 1, by omega⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
            · ext
              dsimp only
              omega
          · intro j hj
            rw [Finset.mem_filter] at hj
            have hlt : j.1 + 1 < i := hj.2
            have hne : (⟨j.1 + 1, hlt⟩ : Fin i).1 ≠ 0 := by dsimp only; omega
            simp only [hlt, ↓reduceDIte, hne]
            have hpred : (⟨(⟨j.1 + 1, hlt⟩ : Fin i).1 - 1, by dsimp only; omega⟩ : Fin i) = j := by
              ext; dsimp only; omega
            rw [hpred]
        have hrhs :
            ∑ j : Fin i, regInit j * W.stream j (m + 1) =
              (∑ j : Fin i, if hj : j.1 + 1 < i then
                regInit j * W.stream ⟨j.1 + 1, hj⟩ m else 0) +
              regInit ⟨i - 1, by omega⟩ * (∑ s' : Fin i, coeffs s' * W.stream s' m) := by
          let last : Fin i := ⟨i - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          rw [add_comm]
          congr 1
          · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin i ↦ j.1 + 1 < i)]
            have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin i ↦ ¬ j.1 + 1 < i),
                (if hj : j.1 + 1 < i then regInit j * W.stream ⟨j.1 + 1, hj⟩ m else (0 : k)) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                rw [Finset.mem_filter] at hj
                simp [hj.2]
            rw [hz, add_zero]
            have hset : Finset.univ.erase last =
                Finset.univ.filter (fun j : Fin i ↦ j.1 + 1 < i) := by
              ext j
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
              constructor
              · intro hne
                have hj2 : j.1 < i := j.2
                have hneval : j.1 ≠ i - 1 := fun h ↦ hne (Fin.ext h)
                omega
              · intro hlt hEq
                have hv := congrArg Fin.val hEq
                dsimp only [last] at hv
                omega
            rw [hset]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_filter] at hj
            simp only [hj.2, ↓reduceDIte]
            exact congrArg (regInit j * ·) (companionWSA_stream_succ_of_lt vals coeffs hj.2 m)
          · exact congrArg (regInit last * ·) (companionWSA_stream_succ_last hi vals coeffs m)
        rw [hstep, hshift, hrhs]

/-- Vertices of the 1-register companion cSFG (omitting the unary final adder so every adder
strictly satisfies in-degree `≥ 2` per `main.tex:90`). -/
inductive SingleRegV
  | reg0
  | cop0
  | mulM0
  | mulN0
  | out
  deriving DecidableEq

/-- Edges of the 1-register companion cSFG. -/
inductive SingleRegE
  | r0_q0
  | q0_m0
  | q0_n0
  | n0_r0
  | m0_o
  deriving DecidableEq

instance instFintypeSingleRegV : Fintype SingleRegV := by
  let e : SingleRegV ≃ Fin 5 :=
    { toFun
        | .reg0 => 0
        | .cop0 => 1
        | .mulM0 => 2
        | .mulN0 => 3
        | .out => 4
      invFun
        | ⟨0, _⟩ => .reg0
        | ⟨1, _⟩ => .cop0
        | ⟨2, _⟩ => .mulM0
        | ⟨3, _⟩ => .mulN0
        | ⟨4, _⟩ => .out
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  exact Fintype.ofEquiv _ e.symm

instance instFintypeSingleRegE : Fintype SingleRegE := by
  let e : SingleRegE ≃ Fin 5 :=
    { toFun
        | .r0_q0 => 0
        | .q0_m0 => 1
        | .q0_n0 => 2
        | .n0_r0 => 3
        | .m0_o => 4
      invFun
        | ⟨0, _⟩ => .r0_q0
        | ⟨1, _⟩ => .q0_m0
        | ⟨2, _⟩ => .q0_n0
        | ⟨3, _⟩ => .n0_r0
        | ⟨4, _⟩ => .m0_o
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- The 1-register closed signal flow graph for `i = 1` with multiplier `val0`, feedback weight
`coeff0`, and initial register value `init0`. -/
def singleRegCSFG (val0 coeff0 init0 : k) : ClosedSFG k SingleRegV SingleRegE where
  src
    | .r0_q0 => .reg0
    | .q0_m0 => .cop0
    | .q0_n0 => .cop0
    | .n0_r0 => .mulN0
    | .m0_o => .mulM0
  tgt
    | .r0_q0 => .cop0
    | .q0_m0 => .mulM0
    | .q0_n0 => .mulN0
    | .n0_r0 => .reg0
    | .m0_o => .out
  label
    | .reg0 => .reg init0
    | .cop0 => .copier
    | .mulM0 => .mul val0
    | .mulN0 => .mul coeff0
    | .out => .output
  deg_spec v := by
    cases v
    · exact ⟨⟨.n0_r0, rfl, fun e he ↦ by cases e <;> simp_all⟩,
        ⟨.r0_q0, rfl, fun e he ↦ by cases e <;> simp_all⟩⟩
    · exact ⟨⟨.r0_q0, rfl, fun e he ↦ by cases e <;> simp_all⟩,
        ⟨.q0_m0, .q0_n0, by decide, rfl, rfl⟩⟩
    · exact ⟨⟨.q0_m0, rfl, fun e he ↦ by cases e <;> simp_all⟩,
        ⟨.m0_o, rfl, fun e he ↦ by cases e <;> simp_all⟩⟩
    · exact ⟨⟨.q0_n0, rfl, fun e he ↦ by cases e <;> simp_all⟩,
        ⟨.n0_r0, rfl, fun e he ↦ by cases e <;> simp_all⟩⟩
    · exact ⟨⟨.m0_o, rfl, fun e he ↦ by cases e <;> simp_all⟩,
        fun e he ↦ by cases e <;> simp_all⟩
  no_nonReg_cycle := by
    let rank : SingleRegV → ℕ
      | .reg0 => 0
      | .cop0 => 1
      | .mulM0 => 2
      | .mulN0 => 2
      | .out => 3
    exact SignalFlowGraph.noNonRegCycle_of_rank (k := k)
      (src := fun e : SingleRegE ↦ match e with
        | .r0_q0 => .reg0 | .q0_m0 => .cop0 | .q0_n0 => .cop0
        | .n0_r0 => .mulN0 | .m0_o => .mulM0)
      (tgt := fun e : SingleRegE ↦ match e with
        | .r0_q0 => .cop0 | .q0_m0 => .mulM0 | .q0_n0 => .mulN0
        | .n0_r0 => .reg0 | .m0_o => .out)
      (label := fun v : SingleRegV ↦ match v with
        | .reg0 => .reg init0 | .cop0 => .copier | .mulM0 => .mul val0
        | .mulN0 => .mul coeff0 | .out => .output)
      rank fun e he ↦ by cases e <;> simp [rank] at he ⊢
  no_inputs v := by cases v <;> simp
  existsUnique_output := ⟨.out, rfl, fun v hv ↦ by cases v <;> simp_all⟩

omit [Field k] in
theorem singleRegCSFG_numRegisters (val0 coeff0 init0 : k) :
    (singleRegCSFG val0 coeff0 init0).numRegisters = 1 := by
  let e : (singleRegCSFG val0 coeff0 init0).RegVertex ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨.reg0, rfl⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        cases v with
        | reg0 => rfl
        | _ => simp [singleRegCSFG] at hv
      right_inv := fun _ ↦ rfl }
  rw [(singleRegCSFG val0 coeff0 init0).numRegisters_eq_card_of_equiv e, Fintype.card_unit]

theorem singleRegCSFG_stream (vals coeffs regInit : Fin 1 → k) (m : ℕ) :
    (singleRegCSFG (vals 0) (coeffs 0) (regInit 0)).stream m =
      ∑ j : Fin 1, vals j * companionRegStream 1 Nat.zero_lt_one coeffs regInit j m := by
  let G := singleRegCSFG (vals 0) (coeffs 0) (regInit 0)
  let τ := companionRegStream 1 Nat.zero_lt_one coeffs regInit 0
  let val : SingleRegV → ℕ → k
    | .reg0, n => τ n
    | .cop0, n => τ n
    | .mulM0, n => vals 0 * τ n
    | .mulN0, n => coeffs 0 * τ n
    | .out, n => vals 0 * τ n
  have hsem : G.IsSemantics val := by
    rw [G.isSemantics_iff]
    intro v n
    cases v
    · dsimp only [G, singleRegCSFG]
      cases n with
      | zero => rfl
      | succ r =>
        have huniq : ∀ e : SingleRegE, G.tgt e = .reg0 ↔ e = .n0_r0 :=
          fun e ↦ by cases e <;> simp [G, singleRegCSFG]
        change τ (r + 1) = G.inSum (fun u ↦ val u r) .reg0
        rw [G.inSum_eq_of_unique _ huniq]
        exact companionRegStream_succ_zero 1 Nat.zero_lt_one coeffs regInit r
    · dsimp only [G, singleRegCSFG]
      have huniq : ∀ e : SingleRegE, G.tgt e = .cop0 ↔ e = .r0_q0 :=
        fun e ↦ by cases e <;> simp [G, singleRegCSFG]
      change val .cop0 n = G.inSum (fun u ↦ val u n) .cop0
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
    · dsimp only [G, singleRegCSFG]
      have huniq : ∀ e : SingleRegE, G.tgt e = .mulM0 ↔ e = .q0_m0 :=
        fun e ↦ by cases e <;> simp [G, singleRegCSFG]
      change val .mulM0 n = vals 0 * G.inSum (fun u ↦ val u n) .mulM0
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
    · dsimp only [G, singleRegCSFG]
      have huniq : ∀ e : SingleRegE, G.tgt e = .mulN0 ↔ e = .q0_n0 :=
        fun e ↦ by cases e <;> simp [G, singleRegCSFG]
      change val .mulN0 n = coeffs 0 * G.inSum (fun u ↦ val u n) .mulN0
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
    · dsimp only [G, singleRegCSFG]
      have huniq : ∀ e : SingleRegE, G.tgt e = .out ↔ e = .m0_o :=
        fun e ↦ by cases e <;> simp [G, singleRegCSFG]
      change val .out n = G.inSum (fun u ↦ val u n) .out
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
  have hval := G.evalVertex_unique hsem
  have hstream : G.stream = G.evalVertex .out := G.stream_eq_evalVertex (v := .out) rfl
  change G.stream m = _
  rw [hstream, ← hval]
  simp [val, τ]

/-- Vertices of the `(m + 2)`-register companion cSFG constructed in `main.tex:158-168`:
registers `r₀..r_{m+1}`, copiers `q₀..q_{m+1}`, output multipliers `m₀..m_{m+1}`, feedback
multipliers `n₀..n_{m+1}`, feedback adders `a₀..a_m`, final adder `a_final`, and output `o`. -/
inductive MultiRegV (m : ℕ)
  | reg (j : Fin (m + 2))
  | cop (j : Fin (m + 2))
  | mulM (j : Fin (m + 2))
  | mulN (j : Fin (m + 2))
  | addFb (j : Fin (m + 1))
  | addFinal
  | out
  deriving DecidableEq

/-- Edges of the `(m + 2)`-register companion cSFG (`main.tex:164-167`, with `(n_{j+1}, a_j)`
feeding `r_{j+1}` to match `main.tex:249-254`). -/
inductive MultiRegE (m : ℕ)
  | regToCop (j : Fin (m + 2))
  | copToMulM (j : Fin (m + 2))
  | mulMToFinal (j : Fin (m + 2))
  | copToAdd (j : Fin (m + 1))
  | addToReg (j : Fin (m + 1))
  | copLastToMulN (j : Fin (m + 2))
  | mulN0ToReg0
  | mulNToAdd (j : Fin (m + 1))
  | finalToOut
  deriving DecidableEq

instance instFintypeMultiRegV (m : ℕ) : Fintype (MultiRegV m) := by
  let e : MultiRegV m ≃
      ((((Fin (m + 2) ⊕ Fin (m + 2)) ⊕ (Fin (m + 2) ⊕ Fin (m + 2))) ⊕ Fin (m + 1)) ⊕
        (Unit ⊕ Unit)) :=
    { toFun
        | .reg j => .inl (.inl (.inl (.inl j)))
        | .cop j => .inl (.inl (.inl (.inr j)))
        | .mulM j => .inl (.inl (.inr (.inl j)))
        | .mulN j => .inl (.inl (.inr (.inr j)))
        | .addFb j => .inl (.inr j)
        | .addFinal => .inr (.inl ())
        | .out => .inr (.inr ())
      invFun
        | .inl (.inl (.inl (.inl j))) => .reg j
        | .inl (.inl (.inl (.inr j))) => .cop j
        | .inl (.inl (.inr (.inl j))) => .mulM j
        | .inl (.inl (.inr (.inr j))) => .mulN j
        | .inl (.inr j) => .addFb j
        | .inr (.inl ()) => .addFinal
        | .inr (.inr ()) => .out
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun x ↦ by
        rcases x with (((j | j) | (j | j)) | j) | (⟨⟩ | ⟨⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

instance instFintypeMultiRegE (m : ℕ) : Fintype (MultiRegE m) := by
  let e : MultiRegE m ≃
      ((((Fin (m + 2) ⊕ Fin (m + 2)) ⊕ (Fin (m + 2) ⊕ Fin (m + 2))) ⊕
        ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Fin (m + 1))) ⊕ (Unit ⊕ Unit)) :=
    { toFun
        | .regToCop j => .inl (.inl (.inl (.inl j)))
        | .copToMulM j => .inl (.inl (.inl (.inr j)))
        | .mulMToFinal j => .inl (.inl (.inr (.inl j)))
        | .copLastToMulN j => .inl (.inl (.inr (.inr j)))
        | .copToAdd j => .inl (.inr (.inl (.inl j)))
        | .addToReg j => .inl (.inr (.inl (.inr j)))
        | .mulNToAdd j => .inl (.inr (.inr j))
        | .mulN0ToReg0 => .inr (.inl ())
        | .finalToOut => .inr (.inr ())
      invFun
        | .inl (.inl (.inl (.inl j))) => .regToCop j
        | .inl (.inl (.inl (.inr j))) => .copToMulM j
        | .inl (.inl (.inr (.inl j))) => .mulMToFinal j
        | .inl (.inl (.inr (.inr j))) => .copLastToMulN j
        | .inl (.inr (.inl (.inl j))) => .copToAdd j
        | .inl (.inr (.inl (.inr j))) => .addToReg j
        | .inl (.inr (.inr j)) => .mulNToAdd j
        | .inr (.inl ()) => .mulN0ToReg0
        | .inr (.inr ()) => .finalToOut
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by
        rcases x with (((j | j) | (j | j)) | ((j | j) | j)) | (⟨⟩ | ⟨⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- The `(m + 2)`-register closed signal flow graph constructed in `main.tex:158-168`. -/
def multiRegCSFG (m : ℕ) (vals coeffs regInit : Fin (m + 2) → k) :
    ClosedSFG k (MultiRegV m) (MultiRegE m) where
  src
    | .regToCop j => .reg j
    | .copToMulM j => .cop j
    | .mulMToFinal j => .mulM j
    | .copToAdd j => .cop j.castSucc
    | .addToReg j => .addFb j
    | .copLastToMulN _ => .cop (Fin.last (m + 1))
    | .mulN0ToReg0 => .mulN 0
    | .mulNToAdd j => .mulN j.succ
    | .finalToOut => .addFinal
  tgt
    | .regToCop j => .cop j
    | .copToMulM j => .mulM j
    | .mulMToFinal _ => .addFinal
    | .copToAdd j => .addFb j
    | .addToReg j => .reg j.succ
    | .copLastToMulN j => .mulN j
    | .mulN0ToReg0 => .reg 0
    | .mulNToAdd j => .addFb j
    | .finalToOut => .out
  label
    | .reg j => .reg (regInit j)
    | .cop _ => .copier
    | .mulM j => .mul (vals j)
    | .mulN j => .mul (coeffs j)
    | .addFb _ => .adder
    | .addFinal => .adder
    | .out => .output
  deg_spec v := by
    cases v with
    | reg j =>
      refine ⟨?_, ⟨.regToCop j, rfl, fun e he ↦ by cases e <;> simp_all⟩⟩
      refine Fin.cases ?_ ?_ j
      · exact ⟨.mulN0ToReg0, rfl, fun e he ↦ by
          cases e with
          | mulN0ToReg0 => rfl
          | addToReg j' => exact absurd (MultiRegV.reg.inj he) (Fin.succ_ne_zero j')
          | _ => simp at he⟩
      · intro j'
        exact ⟨.addToReg j', rfl, fun e he ↦ by
          cases e with
          | addToReg r =>
            exact congrArg MultiRegE.addToReg (Fin.succ_injective _ (MultiRegV.reg.inj he))
          | mulN0ToReg0 => exact absurd (MultiRegV.reg.inj he).symm (Fin.succ_ne_zero j')
          | _ => simp at he⟩
    | cop j =>
      refine ⟨⟨.regToCop j, rfl, fun e he ↦ by cases e <;> simp_all⟩, ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · exact ⟨.copToMulM (Fin.last (m + 1)), .copLastToMulN 0, by simp, rfl, rfl⟩
      · intro j'
        exact ⟨.copToMulM j'.castSucc, .copToAdd j', by simp, rfl, rfl⟩
    | mulM j =>
      exact ⟨⟨.copToMulM j, rfl, fun e he ↦ by cases e <;> simp_all⟩,
        ⟨.mulMToFinal j, rfl, fun e he ↦ by cases e <;> simp_all⟩⟩
    | mulN j =>
      refine ⟨⟨.copLastToMulN j, rfl, fun e he ↦ by cases e <;> simp_all⟩, ?_⟩
      refine Fin.cases ?_ ?_ j
      · exact ⟨.mulN0ToReg0, rfl, fun e he ↦ by
          cases e with
          | mulN0ToReg0 => rfl
          | mulNToAdd j' => exact absurd (MultiRegV.mulN.inj he) (Fin.succ_ne_zero j')
          | _ => simp at he⟩
      · intro j'
        exact ⟨.mulNToAdd j', rfl, fun e he ↦ by
          cases e with
          | mulNToAdd r =>
            exact congrArg MultiRegE.mulNToAdd (Fin.succ_injective _ (MultiRegV.mulN.inj he))
          | mulN0ToReg0 => exact absurd (MultiRegV.mulN.inj he).symm (Fin.succ_ne_zero j')
          | _ => simp at he⟩
    | addFb j =>
      exact ⟨⟨.copToAdd j, .mulNToAdd j, by simp, rfl, rfl⟩,
        ⟨.addToReg j, rfl, fun e he ↦ by cases e <;> simp_all⟩⟩
    | addFinal =>
      exact ⟨⟨.mulMToFinal 0, .mulMToFinal 1, by simp, rfl, rfl⟩,
        ⟨.finalToOut, rfl, fun e he ↦ by cases e <;> simp_all⟩⟩
    | out =>
      exact ⟨⟨.finalToOut, rfl, fun e he ↦ by cases e <;> simp_all⟩,
        fun e he ↦ by cases e <;> simp_all⟩
  no_nonReg_cycle := by
    let rank : MultiRegV m → ℕ
      | .reg _ => 0
      | .cop _ => 1
      | .mulM _ => 2
      | .mulN _ => 2
      | .addFb _ => 3
      | .addFinal => 3
      | .out => 4
    exact SignalFlowGraph.noNonRegCycle_of_rank (k := k)
      (src := fun e : MultiRegE m ↦ match e with
        | .regToCop j => .reg j | .copToMulM j => .cop j
        | .mulMToFinal j => .mulM j | .copToAdd j => .cop j.castSucc
        | .addToReg j => .addFb j | .copLastToMulN _ => .cop (Fin.last (m + 1))
        | .mulN0ToReg0 => .mulN 0 | .mulNToAdd j => .mulN j.succ
        | .finalToOut => .addFinal)
      (tgt := fun e : MultiRegE m ↦ match e with
        | .regToCop j => .cop j | .copToMulM j => .mulM j
        | .mulMToFinal _ => .addFinal | .copToAdd j => .addFb j
        | .addToReg j => .reg j.succ | .copLastToMulN j => .mulN j
        | .mulN0ToReg0 => .reg 0 | .mulNToAdd j => .addFb j
        | .finalToOut => .out)
      (label := fun v : MultiRegV m ↦ match v with
        | .reg j => .reg (regInit j) | .cop _ => .copier
        | .mulM j => .mul (vals j) | .mulN j => .mul (coeffs j)
        | .addFb _ => .adder | .addFinal => .adder | .out => .output)
      rank fun e he ↦ by cases e <;> simp [rank] at he ⊢
  no_inputs v := by cases v <;> simp
  existsUnique_output := ⟨.out, rfl, fun v hv ↦ by cases v <;> simp_all⟩

omit [Field k] in
theorem multiRegCSFG_numRegisters (m : ℕ) (vals coeffs regInit : Fin (m + 2) → k) :
    (multiRegCSFG m vals coeffs regInit).numRegisters = m + 2 := by
  let e : (multiRegCSFG m vals coeffs regInit).RegVertex ≃ Fin (m + 2) :=
    { toFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .reg j, _ => j
        | .cop _, hv => absurd hv (by simp [multiRegCSFG])
        | .mulM _, hv => absurd hv (by simp [multiRegCSFG])
        | .mulN _, hv => absurd hv (by simp [multiRegCSFG])
        | .addFb _, hv => absurd hv (by simp [multiRegCSFG])
        | .addFinal, hv => absurd hv (by simp [multiRegCSFG])
        | .out, hv => absurd hv (by simp [multiRegCSFG])
      invFun := fun j ↦ ⟨.reg j, rfl⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        cases v with
        | reg j => rfl
        | _ => simp [multiRegCSFG] at hv
      right_inv := fun _ ↦ rfl }
  rw [(multiRegCSFG m vals coeffs regInit).numRegisters_eq_card_of_equiv e, Fintype.card_fin]

theorem multiRegCSFG_stream (m : ℕ) (vals coeffs regInit : Fin (m + 2) → k) (n : ℕ) :
    (multiRegCSFG m vals coeffs regInit).stream n =
      ∑ j : Fin (m + 2),
        vals j * companionRegStream (m + 2) (Nat.succ_pos _) coeffs regInit j n := by
  let G := multiRegCSFG m vals coeffs regInit
  let τ := companionRegStream (m + 2) (Nat.succ_pos _) coeffs regInit
  let last : Fin (m + 2) := Fin.last (m + 1)
  let val : MultiRegV m → ℕ → k
    | .reg j, t => τ j t
    | .cop j, t => τ j t
    | .mulM j, t => vals j * τ j t
    | .mulN j, t => coeffs j * τ last t
    | .addFb j, t => τ j.castSucc t + coeffs j.succ * τ last t
    | .addFinal, t => ∑ j : Fin (m + 2), vals j * τ j t
    | .out, t => ∑ j : Fin (m + 2), vals j * τ j t
  have hsem : G.IsSemantics val := by
    rw [G.isSemantics_iff]
    intro v t
    cases v with
    | reg j =>
      dsimp only [G, multiRegCSFG]
      cases t with
      | zero => rfl
      | succ r =>
        refine Fin.cases ?_ ?_ j
        · have huniq : ∀ e : MultiRegE m, G.tgt e = .reg 0 ↔ e = .mulN0ToReg0 := fun e ↦ by
            cases e <;> simp [G, multiRegCSFG]
          change val (.reg 0) (r + 1) = G.inSum (fun u ↦ val u r) (.reg 0)
          rw [G.inSum_eq_of_unique _ huniq]
          change τ 0 (r + 1) = coeffs 0 * τ last r
          have hrec := companionRegStream_succ_zero (m + 2) (Nat.succ_pos _) coeffs regInit r
          have hlast_eq : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = last := by
            ext; simp [last]
          rw [hlast_eq] at hrec
          exact hrec
        · intro j'
          have huniq : ∀ e : MultiRegE m, G.tgt e = .reg j'.succ ↔ e = .addToReg j' := fun e ↦ by
            cases e with
            | addToReg s => simp [G, multiRegCSFG]
            | mulN0ToReg0 =>
              simp only [G, multiRegCSFG, MultiRegV.reg.injEq, reduceCtorEq, iff_false]
              exact (Fin.succ_ne_zero j').symm
            | _ => simp [G, multiRegCSFG]
          change val (.reg j'.succ) (r + 1) = G.inSum (fun u ↦ val u r) (.reg j'.succ)
          rw [G.inSum_eq_of_unique _ huniq]
          change τ j'.succ (r + 1) = τ j'.castSucc r + coeffs j'.succ * τ last r
          have hpos : 0 < j'.succ.1 := Nat.succ_pos j'.1
          have hrec := companionRegStream_succ_pos (m + 2) (Nat.succ_pos _) coeffs regInit hpos r
          have hpred : (⟨j'.succ.1 - 1, by omega⟩ : Fin (m + 2)) = j'.castSucc := by
            ext; simp
          have hlast_eq : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = last := by
            ext; simp [last]
          rw [hpred, hlast_eq] at hrec
          exact hrec
    | cop j =>
      dsimp only [G, multiRegCSFG]
      have huniq : ∀ e : MultiRegE m, G.tgt e = .cop j ↔ e = .regToCop j := fun e ↦ by
        cases e <;> simp [G, multiRegCSFG]
      change val (.cop j) t = G.inSum (fun u ↦ val u t) (.cop j)
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
    | mulM j =>
      dsimp only [G, multiRegCSFG]
      have huniq : ∀ e : MultiRegE m, G.tgt e = .mulM j ↔ e = .copToMulM j := fun e ↦ by
        cases e <;> simp [G, multiRegCSFG]
      change val (.mulM j) t = vals j * G.inSum (fun u ↦ val u t) (.mulM j)
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
    | mulN j =>
      dsimp only [G, multiRegCSFG]
      have huniq : ∀ e : MultiRegE m, G.tgt e = .mulN j ↔ e = .copLastToMulN j := fun e ↦ by
        cases e <;> simp [G, multiRegCSFG]
      change val (.mulN j) t = coeffs j * G.inSum (fun u ↦ val u t) (.mulN j)
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
    | addFb j =>
      dsimp only [G, multiRegCSFG]
      change val (.addFb j) t = G.inSum (fun u ↦ val u t) (.addFb j)
      rw [G.inSum_eq_sum_filter]
      have hfilt : Finset.univ.filter (fun e : MultiRegE m ↦ G.tgt e = .addFb j) =
          {.copToAdd j, .mulNToAdd j} := by
        ext e
        cases e <;> simp [G, multiRegCSFG]
      rw [hfilt, Finset.sum_pair (by simp)]
      rfl
    | addFinal =>
      dsimp only [G, multiRegCSFG]
      change val .addFinal t = G.inSum (fun u ↦ val u t) .addFinal
      rw [G.inSum_eq_sum_filter]
      have hfilt : Finset.univ.filter (fun e : MultiRegE m ↦ G.tgt e = .addFinal) =
          Finset.univ.image MultiRegE.mulMToFinal := by
        ext e
        cases e <;> simp [G, multiRegCSFG]
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ MultiRegE.mulMToFinal.inj h)]
      rfl
    | out =>
      dsimp only [G, multiRegCSFG]
      have huniq : ∀ e : MultiRegE m, G.tgt e = .out ↔ e = .finalToOut := fun e ↦ by
        cases e <;> simp [G, multiRegCSFG]
      change val .out t = G.inSum (fun u ↦ val u t) .out
      rw [G.inSum_eq_of_unique _ huniq]
      rfl
  have hval := G.evalVertex_unique hsem
  have hstream : G.stream = G.evalVertex .out := G.stream_eq_evalVertex (v := .out) rfl
  change G.stream n = _
  rw [hstream, ← hval]

/-- Unified vertex type for the `i`-register hypothesis cSFG (`main.tex:158-168`). -/
@[expose]
def HypCSFGV : ℕ → Type
  | 0 => Empty
  | 1 => SingleRegV
  | m + 2 => MultiRegV m

/-- Unified edge type for the `i`-register hypothesis cSFG (`main.tex:158-168`). -/
@[expose]
def HypCSFGE : ℕ → Type
  | 0 => Empty
  | 1 => SingleRegE
  | m + 2 => MultiRegE m

instance instFintypeHypCSFGV (i : ℕ) : Fintype (HypCSFGV i) := by
  cases i with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ i' =>
    cases i' with
    | zero => exact inferInstanceAs (Fintype SingleRegV)
    | succ m => exact inferInstanceAs (Fintype (MultiRegV m))

instance instFintypeHypCSFGE (i : ℕ) : Fintype (HypCSFGE i) := by
  cases i with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ i' =>
    cases i' with
    | zero => exact inferInstanceAs (Fintype SingleRegE)
    | succ m => exact inferInstanceAs (Fintype (MultiRegE m))

/-- The `i`-register hypothesis cSFG (`i ≥ 1`) constructed from stream prefix values `vals`,
recurrence coefficients `coeffs`, and initial register values `regInit`
(`main.tex:158-168, 247-258`). -/
def hypothesisCSFG (i : ℕ) (hi : 0 < i) (vals coeffs regInit : Fin i → k) :
    ClosedSFG k (HypCSFGV i) (HypCSFGE i) :=
  match i, hi, vals, coeffs, regInit with
  | 1, _, vals, coeffs, regInit => singleRegCSFG (k := k) (vals 0) (coeffs 0) (regInit 0)
  | m + 2, _, vals, coeffs, regInit => multiRegCSFG (k := k) m vals coeffs regInit

omit [Field k] in
/-- `hypothesisCSFG` has exactly `i` registers. -/
theorem hypothesisCSFG_numRegisters (i : ℕ) (hi : 0 < i) (vals coeffs regInit : Fin i → k) :
    (hypothesisCSFG i hi vals coeffs regInit).numRegisters = i := by
  match i, hi, vals, coeffs, regInit with
  | 1, _, vals, coeffs, regInit => exact singleRegCSFG_numRegisters _ _ _
  | m + 2, _, vals, coeffs, regInit => exact multiRegCSFG_numRegisters m _ _ _

/-- Output stream of `hypothesisCSFG` in terms of the register streams `τ⁰, ..., τⁱ⁻¹`
(`main.tex:257`). -/
theorem hypothesisCSFG_stream (i : ℕ) (hi : 0 < i) (vals coeffs regInit : Fin i → k) (n : ℕ) :
    (hypothesisCSFG i hi vals coeffs regInit).stream n =
      ∑ j : Fin i, vals j * companionRegStream i hi coeffs regInit j n := by
  match i, hi, vals, coeffs, regInit with
  | 1, _, vals, coeffs, regInit => exact singleRegCSFG_stream vals coeffs regInit n
  | m + 2, _, vals, coeffs, regInit => exact multiRegCSFG_stream m vals coeffs regInit n

/-- Output stream of `hypothesisCSFG` in terms of `companionWSA` streams (`main.tex:172-194`). -/
theorem hypothesisCSFG_stream_eq_wsa (i : ℕ) (hi : 0 < i) (vals coeffs regInit : Fin i → k)
    (n : ℕ) :
    (hypothesisCSFG i hi vals coeffs regInit).stream n =
      ∑ j : Fin i, regInit j * (companionWSA i vals coeffs).stream j n := by
  rw [hypothesisCSFG_stream, companionRegStream_output_eq_wsa]

/-- Canonical initial register assignment `r = (1, 0, ..., 0)` makes `hypothesisCSFG` compute the
exact same stream as state `0` of `companionWSA` (`main.tex:172-194, 247-258`). -/
theorem hypothesisCSFG_stream_canonical (i : ℕ) (hi : 0 < i) (vals coeffs : Fin i → k) :
    (hypothesisCSFG i hi vals coeffs (canonicalRegInit i)).stream =
      (companionWSA i vals coeffs).stream ⟨0, hi⟩ := by
  funext n
  rw [hypothesisCSFG_stream_eq_wsa]
  have hterm : ∀ j : Fin i,
      canonicalRegInit (k := k) i j * (companionWSA i vals coeffs).stream j n =
        if j = ⟨0, hi⟩ then (companionWSA i vals coeffs).stream j n else 0 := by
    intro j
    by_cases hj : j = ⟨0, hi⟩
    · subst hj; simp [canonicalRegInit]
    · have hne : j.1 ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      simp [canonicalRegInit, hne, hj]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
  simp

/-- **Theorem (`\label{Stream to SFG}`, `main.tex:104-106`)**: a stream `σ ∈ k^ω` is rational if
and only if there exists a closed signal flow graph implementing `σ`. -/
theorem isRationalStream_iff_exists_csfg {σ : ℕ → k} :
    IsRationalStream σ ↔
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : ClosedSFG k V E),
        G.stream = σ := by
  constructor
  · intro hσ
    by_cases h0 : σ = 0
    · subst h0
      refine ⟨HypCSFGV 1, HypCSFGE 1, inferInstance, inferInstance,
        hypothesisCSFG 1 Nat.zero_lt_one (fun _ ↦ 0) 0 (canonicalRegInit 1), ?_⟩
      rw [hypothesisCSFG_stream_canonical]
      funext m
      have hrec : iterDeriv (0 : ℕ → k) 1 = ∑ s : Fin 1, (0 : Fin 1 → k) s • iterDeriv 0 s.1 := by
        simp
      simpa using companionWSA_stream_eq_of_recurrence (n := 1) (σ := 0) (coeffs := 0) hrec m 0
    · have hpos : 0 < rationalOrder σ := (one_le_rationalOrder_iff hσ).mpr h0
      rcases (rationalOrder_spec hσ).2.2 with ⟨c, hc, _⟩
      refine ⟨HypCSFGV (rationalOrder σ), HypCSFGE (rationalOrder σ), inferInstance, inferInstance,
        hypothesisCSFG (rationalOrder σ) hpos (fun j ↦ σ j.1) c
          (canonicalRegInit (rationalOrder σ)), ?_⟩
      rw [hypothesisCSFG_stream_canonical]
      funext m
      simpa using companionWSA_stream_eq_of_recurrence hc m ⟨0, hpos⟩
  · rintro ⟨V, E, _, _, G, rfl⟩
    exact G.isRationalStream_of_csfg

/-- The 2-register cSFG example implementing `σₙ = a + n + 1` (`main.tex:101-102`). -/
def linearStreamCSFG (a : k) : ClosedSFG k (HypCSFGV 2) (HypCSFGE 2) :=
  hypothesisCSFG 2 (by omega) ![a + 1, a + 2] ![-1, 2] (canonicalRegInit 2)

/-- `linearStreamCSFG a` implements the stream `σₙ = a + n + 1` (`main.tex:101-102`). -/
theorem linearStreamCSFG_stream (a : k) :
    (linearStreamCSFG a).stream = fun n : ℕ ↦ a + (n : k) + 1 := by
  unfold linearStreamCSFG
  rw [hypothesisCSFG_stream_canonical, companionWSA_eq_linearStreamWSA]
  exact linearStreamWSA_stream_zero a

end CompanionConstruction

section FibonacciExample

/-- The Fibonacci sequence `1, 1, 2, 3, 5, ...` over any semiring `k` (`main.tex:56`). -/
def fibStream (k : Type u) [Semiring k] : ℕ → k
  | 0 => 1
  | 1 => 1
  | n + 2 => fibStream k n + fibStream k (n + 1)

@[simp]
theorem fibStream_zero (k : Type u) [Semiring k] : fibStream k 0 = 1 := by
  rfl

@[simp]
theorem fibStream_one (k : Type u) [Semiring k] : fibStream k 1 = 1 := by
  rfl

theorem fibStream_add_two (k : Type u) [Semiring k] (n : ℕ) :
    fibStream k (n + 2) = fibStream k n + fibStream k (n + 1) := by
  rfl

/-- The 2-register cSFG implementing the Fibonacci sequence (`main.tex:53-57`). -/
def fibonacciCSFG (k : Type u) [Field k] : ClosedSFG k (HypCSFGV 2) (HypCSFGE 2) :=
  hypothesisCSFG 2 (by omega) ![1, 1] ![1, 1] (canonicalRegInit 2)

/-- `fibonacciCSFG k` implements the Fibonacci stream `1, 1, 2, 3, 5, ...` (`main.tex:53-57`). -/
theorem fibonacciCSFG_stream {k : Type u} [Field k] :
    (fibonacciCSFG k).stream = fibStream k := by
  unfold fibonacciCSFG
  rw [hypothesisCSFG_stream_canonical]
  have hrec : iterDeriv (fibStream k) 2 =
      ∑ s : Fin 2, (![1, 1] : Fin 2 → k) s • iterDeriv (fibStream k) s.1 := by
    funext n
    rw [Finset.sum_apply, Fin.sum_univ_two]
    simp only [iterDeriv_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
    have h0 : (0 : Fin 2).1 + n = n := by simp
    have h1 : (1 : Fin 2).1 + n = n + 1 := by simp [add_comm]
    have h2 : 2 + n = n + 2 := by omega
    rw [h0, h1, h2, fibStream]
  have hvals : (fun j : Fin 2 ↦ fibStream k j.1) = ![1, 1] := by
    funext j
    fin_cases j <;> rfl
  funext m
  have hst := companionWSA_stream_eq_of_recurrence hrec m 0
  rw [hvals] at hst
  simpa using hst

end FibonacciExample

end Papers.arxiv_2407_00245
