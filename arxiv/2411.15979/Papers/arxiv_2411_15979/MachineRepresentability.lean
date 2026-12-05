module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15979.BoundedOutput
public import Papers.arxiv_2411_15979.TwoCounterMachine

/-!
# Prefix-Freeness, Representability, and Soundness for Two-Counter Machines

This module formalizes Section 3 and the representability half of
Section 5.3 of `arXiv:2411.15979v1` under standard
Lean axioms:

* Trace-list characterization of `runningConfigs Q` (`ofS_le_runningConfigs_iff`) and
  `allConfigs Q` (`ofS_le_allConfigs_iff`), and prefix-freeness of `allConfigs Q`
  (`allConfigs_isPrefixFree`).
* Projection bounds (`transitionRel_projLeft_le_runningConfigs`, `transitionRel_projLeft_le`,
  `transitionRel_projRight_le`), finite-stateness (`transitionRel_isFiniteState`), bounded output
  (`transitionRel_hasBoundedOutput`), and representability (`transitionRel_representable`) of
  `M.transitionRel`.
* Mismatch disjointness (`not_mem_mismatch_of_isTracePrefix`) and language-level soundness
  `soundness_halt` (`\label{thm:soundness}`, `main.tex:774–810`).
* Compiling counterexample `transitionRel_not_representableUnconstrained` showing that omitting
  `Λ ≤ L` in condition 4 of `\label{def:representable-relation}` breaks representability even on a
  1-state machine.

## Main declarations

* `Papers.arxiv_2411_15979.allConfigs_isPrefixFree`: prefix-freeness of `allConfigs Q`.
* `Papers.arxiv_2411_15979.TwoCounterMachine.transitionRel_projLeft_le`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.transitionRel_projRight_le`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.transitionRel_isFiniteState`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.transitionRel_hasBoundedOutput`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.transitionRel_representable`: representability
  of `M.transitionRel`.
* `Papers.arxiv_2411_15979.TwoCounterMachine.soundness_halt`: machine soundness.
* `Papers.arxiv_2411_15979.transitionRel_not_representableUnconstrained`: erratum witness for
  condition 4 of `\label{def:representable-relation}`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (`\label{thm:soundness}`, `main.tex:774–810`), Section 4
  (`\label{def:representable-relation}`, `main.tex:1015–1028`), and Section 5.3
  (`\label{lem:transition-is-representable}`, `main.tex:1610–1670`).
-/

public section

namespace Papers.arxiv_2411_15979

open scoped Computability

universe u

/-! ### Discrete Trace Lists and Shared Algebraic Helpers -/

section Helpers

theorem preKleeneHom_map_finset_sum {α β ι : Type*} [PreKleeneAlgebra α]
    [PreKleeneAlgebra β] (f : α →ₚₖ β) (s : Finset ι) (g : ι → α) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, map_add, ih, Finset.sum_insert hi]

theorem mem_langHom_finset_sum_iff' {X : CommSet.{u}} {ι : Type*} (U : Finset ι)
    (f : ι → FreePreKA X) (s : TraceMonoid X) :
    s ∈ langHom (∑ i ∈ U, f i) ↔ ∃ i ∈ U, s ∈ langHom (f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
      rw [Finset.sum_insert hi, map_add, RegMonoidLang.mem_add]
      constructor
      · rintro (h | h)
        · exact ⟨i, Finset.mem_insert_self i U, h⟩
        · obtain ⟨j, hj, hm⟩ := ih.mp h; exact ⟨j, Finset.mem_insert_of_mem hj, hm⟩
      · rintro ⟨j, hj, hm⟩
        rcases Finset.mem_insert.mp hj with rfl | hjU
        · exact Or.inl hm
        · exact Or.inr (ih.mpr ⟨j, hjU, hm⟩)

/-- Canonical monoid homomorphism embedding a discrete trace monoid into the free monoid. -/
def discreteToFree {X : CommSet.{u}} (hX : X.IsDiscrete) :
    TraceMonoid X →* FreeMonoid X.carrier :=
  TraceMonoid.lift ⟨FreeMonoid.of, fun {x y} hxy ↦ by
    exact monoidToCommSet_comm_iff.mpr (by rw [(CommSet.isDiscrete_iff.mp hX x y).mp hxy])⟩

/-- Canonical monoid homomorphism from `FreeMonoid X.carrier` into `TraceMonoid X`. -/
def discreteFromFree {X : CommSet.{u}} :
    FreeMonoid X.carrier →* TraceMonoid X :=
  FreeMonoid.lift TraceMonoid.of

theorem discreteToFree_of {X : CommSet.{u}} (hX : X.IsDiscrete) (x : X) :
    discreteToFree hX (TraceMonoid.of x) = FreeMonoid.of x :=
  (TraceMonoid.lift_of _ x).trans rfl

theorem discreteFromFree_toFree {X : CommSet.{u}} (hX : X.IsDiscrete)
    (t : TraceMonoid X) : discreteFromFree (discreteToFree hX t) = t := by
  have h : discreteFromFree.comp (discreteToFree hX) = MonoidHom.id (TraceMonoid X) := by
    ext x
    change discreteFromFree (discreteToFree hX (TraceMonoid.of x)) = TraceMonoid.of x
    rw [discreteToFree_of hX x]
    exact FreeMonoid.lift_eval_of TraceMonoid.of x
  exact DFunLike.congr_fun h t

theorem discreteToFree_fromFree {X : CommSet.{u}} (hX : X.IsDiscrete)
    (w : FreeMonoid X.carrier) : discreteToFree hX (discreteFromFree w) = w := by
  have h : (discreteToFree hX).comp discreteFromFree = MonoidHom.id (FreeMonoid X.carrier) := by
    refine FreeMonoid.hom_eq fun x ↦ ?_
    change discreteToFree hX (discreteFromFree (FreeMonoid.of x)) = FreeMonoid.of x
    rw [show discreteFromFree (FreeMonoid.of x) = TraceMonoid.of x from
      FreeMonoid.lift_eval_of TraceMonoid.of x, discreteToFree_of hX x]
  exact DFunLike.congr_fun h w

theorem discreteToFree_injective {X : CommSet.{u}} (hX : X.IsDiscrete) :
    Function.Injective (discreteToFree hX) :=
  Function.LeftInverse.injective (discreteFromFree_toFree hX)

theorem wordLength_discreteToFree {X : CommSet.{u}} (hX : X.IsDiscrete)
    (t : TraceMonoid X) :
    (FreeMonoid.toList (discreteToFree hX t)).length = TraceMonoid.wordLength t := by
  induction t using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x w ih =>
      rw [map_mul (TraceMonoid.mk X), TraceMonoid.mk_of, map_mul, TraceMonoid.wordLength_mul,
        TraceMonoid.wordLength_of, FreeMonoid.toList_mul, List.length_append, ih,
        discreteToFree_of hX x, FreeMonoid.toList_of, List.length_singleton]

end Helpers

/-! ### Prefix-Freeness of `allConfigs Q` -/

section PrefixFreeConfigs

/-- Convert a machine trace `s : TraceMonoid (machineCommSet Q)` to its underlying symbol list. -/
def machineList {Q : Type u} (s : TraceMonoid (machineCommSet Q)) : List (MachineSym Q) :=
  FreeMonoid.toList (discreteToFree (machineCommSet_isDiscrete Q) s)

theorem machineList_one {Q : Type u} :
    machineList (1 : TraceMonoid (machineCommSet Q)) = [] := by
  rw [machineList, map_one, FreeMonoid.toList_one]; rfl

theorem machineList_mul {Q : Type u} (s t : TraceMonoid (machineCommSet Q)) :
    machineList (s * t) = machineList s ++ machineList t := by
  rw [machineList, map_mul, FreeMonoid.toList_mul]; rfl

theorem machineList_of {Q : Type u} (sym : MachineSym Q) :
    machineList (TraceMonoid.of (X := machineCommSet Q) sym) = [sym] := by
  change FreeMonoid.toList (discreteToFree (machineCommSet_isDiscrete Q)
    (TraceMonoid.of (X := machineCommSet Q) sym)) = [sym]
  rw [discreteToFree_of (X := machineCommSet Q) (machineCommSet_isDiscrete Q) sym]
  exact FreeMonoid.toList_of (sym : (machineCommSet Q).carrier)

theorem machineList_pow_of {Q : Type u} (sym : MachineSym Q) (n : ℕ) :
    machineList ((TraceMonoid.of (X := machineCommSet Q) sym) ^ n) = List.replicate n sym := by
  induction n with
  | zero => rw [pow_zero, machineList_one, List.replicate_zero]
  | succ n ih => rw [pow_succ, machineList_mul, ih, machineList_of, List.replicate_succ']

theorem machineList_configTrace {Q : Type u} (n m : ℕ) (q : Q) :
    machineList (configTrace n m q) =
      List.replicate n .symA ++ List.replicate m .symB ++ [.state q] := by
  rw [configTrace_def, machineList_mul, machineList_mul, machineList_pow_of, machineList_pow_of,
    machineList_of]

theorem machineList_haltTrace {Q : Type u} (x : Bool) :
    machineList (haltTrace (Q := Q) x) = [.haltSym x] := by
  rw [haltTrace_def, machineList_of]

theorem machineList_injective {Q : Type u} :
    Function.Injective (machineList (Q := Q)) := by
  intro s₁ s₂ h
  refine discreteToFree_injective (machineCommSet_isDiscrete Q) ?_
  rw [← FreeMonoid.ofList_toList (discreteToFree (machineCommSet_isDiscrete Q) s₁),
    ← FreeMonoid.ofList_toList (discreteToFree (machineCommSet_isDiscrete Q) s₂)]
  exact congrArg FreeMonoid.ofList h

private def isTerminalMachineSym {Q : Type u} : MachineSym Q → Bool
  | .state _ => true
  | .haltSym _ => true
  | _ => false

theorem mem_langHom_of_machine {Q : Type u} (sym : MachineSym Q)
    {t : TraceMonoid (machineCommSet Q)} :
    t ∈ langHom (FreePreKA.of (X := machineCommSet Q) sym) ↔
      t = TraceMonoid.of (X := machineCommSet Q) sym := by
  rw [langHom_of (X := machineCommSet Q) sym]
  exact RegLang.mem_of

private theorem mem_langHom_of_kstar_machine {Q : Type u} (sym : MachineSym Q)
    {t : TraceMonoid (machineCommSet Q)} :
    t ∈ langHom ((FreePreKA.of (X := machineCommSet Q) sym)∗) ↔
      ∃ k : ℕ, t = (TraceMonoid.of (X := machineCommSet Q) sym) ^ k := by
  rw [langHom.map_kstar, RegMonoidLang.mem_kstar]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    induction k generalizing t with
    | zero => rw [pow_zero, RegMonoidLang.mem_one] at hk; rw [hk, pow_zero]
    | succ k ih =>
        rw [pow_succ, RegMonoidLang.mem_mul] at hk
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hk
        rw [mem_langHom_of_machine] at ht₂; rw [ih ht₁, ht₂, pow_succ]
  · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact RegMonoidLang.mem_one.mpr rfl
    | succ k ih =>
        rw [pow_succ, pow_succ, RegMonoidLang.mem_mul]
        exact ⟨_, ih, _, (mem_langHom_of_machine sym).mpr rfl, rfl⟩

/-- A trace `s` satisfies `FreePreKA.ofS s ≤ runningConfigs Q` iff `s = configTrace n m q` for
some `(n, m, q)`. -/
theorem ofS_le_runningConfigs_iff {Q : Type u} [Fintype Q]
    (s : TraceMonoid (machineCommSet Q)) :
    FreePreKA.ofS s ≤ runningConfigs Q ↔ ∃ n m : ℕ, ∃ q : Q, s = configTrace n m q := by
  constructor
  · intro hs
    have hmem := ofS_le_iff_mem_langHom.mp hs
    rw [runningConfigs_def, termA_def, termB_def, map_mul, map_mul] at hmem
    obtain ⟨s₁₂, hs₁₂, s₃, hs₃, rfl⟩ := RegMonoidLang.mem_mul.mp hmem
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := RegMonoidLang.mem_mul.mp hs₁₂
    rw [mem_langHom_of_kstar_machine] at hs₁ hs₂
    rw [mem_langHom_finset_sum_iff'] at hs₃
    obtain ⟨n, rfl⟩ := hs₁; obtain ⟨m, rfl⟩ := hs₂; obtain ⟨q, _, hq⟩ := hs₃
    rw [mem_langHom_of_machine] at hq
    exact ⟨n, m, q, by rw [hq, configTrace_def]⟩
  · rintro ⟨n, m, q, rfl⟩
    exact ofS_configTrace_le_runningConfigs n m q

/-- A trace `s` satisfies `FreePreKA.ofS s ≤ allConfigs Q` iff `s` is either a running
configuration `configTrace n m q` or a halting trace `haltTrace x`. -/
theorem ofS_le_allConfigs_iff {Q : Type u} [Fintype Q] (s : TraceMonoid (machineCommSet Q)) :
    FreePreKA.ofS s ≤ allConfigs Q ↔
      (∃ n m : ℕ, ∃ q : Q, s = configTrace n m q) ∨ (∃ x : Bool, s = haltTrace x) := by
  constructor
  · intro hs
    have hmem := ofS_le_iff_mem_langHom.mp hs
    rw [allConfigs_def, map_add, map_add, RegMonoidLang.mem_add, RegMonoidLang.mem_add] at hmem
    rcases hmem with (hrun | hf) | ht
    · exact Or.inl ((ofS_le_runningConfigs_iff s).mp (ofS_le_iff_mem_langHom.mpr hrun))
    · rw [mem_langHom_of_machine] at hf; exact Or.inr ⟨false, by rw [hf, haltTrace_def]⟩
    · rw [mem_langHom_of_machine] at ht; exact Or.inr ⟨true, by rw [ht, haltTrace_def]⟩
  · rintro (⟨n, m, q, rfl⟩ | ⟨x, rfl⟩)
    · exact ofS_configTrace_le_allConfigs n m q
    · exact ofS_haltTrace_le_allConfigs x

private theorem isTerminal_getLast_of_allConfigs {Q : Type u} [Fintype Q]
    {s : TraceMonoid (machineCommSet Q)} (hs : FreePreKA.ofS s ≤ allConfigs Q) :
    (∃ pref z, machineList s = pref ++ [z] ∧ isTerminalMachineSym z = true) ∧
      ∀ i : ℕ, (hi : i + 1 < (machineList s).length) →
        isTerminalMachineSym (machineList s)[i] = false := by
  rcases (ofS_le_allConfigs_iff s).mp hs with ⟨n, m, q, rfl⟩ | ⟨x, rfl⟩
  · have hL := machineList_configTrace n m q
    let prefA : List (MachineSym Q) := List.replicate n .symA
    let prefB : List (MachineSym Q) := List.replicate m .symB
    refine ⟨⟨prefA ++ prefB, .state q, hL, rfl⟩, fun i hi ↦ ?_⟩
    have hlt : i < (prefA ++ prefB).length := by
      dsimp only [prefA, prefB]
      rw [hL, List.length_append, List.length_singleton] at hi; omega
    have heq : (machineList (configTrace n m q))[i] = (prefA ++ prefB)[i]'hlt := by
      simp only [hL, prefA, prefB, List.getElem_append_left hlt]
    rw [heq]
    by_cases hia : i < n
    · have hltA : i < prefA.length := by simpa [prefA] using hia
      rw [List.getElem_append_left hltA]; simp [prefA, isTerminalMachineSym]
    · have hgeA : prefA.length ≤ i := by simp [prefA]; omega
      rw [List.getElem_append_right hgeA]; simp [prefB, isTerminalMachineSym]
  · have hL := machineList_haltTrace (Q := Q) x
    refine ⟨⟨[], .haltSym x, hL, rfl⟩, fun i hi ↦ ?_⟩
    rw [hL, List.length_singleton] at hi; omega

/-- **Prefix-freeness of `allConfigs Q` (`lem:transition-is-representable`)**:
every trace `s ≤ T_M` ends in a unique terminal symbol in `Q ∪ {c₀, c₁}` and has no earlier
terminal symbols, so `allConfigs Q` is prefix-free. -/
theorem allConfigs_isPrefixFree {Q : Type u} [Fintype Q] : IsPrefixFree (allConfigs Q) := by
  rw [isPrefixFree_iff]
  intro s₁ s₂ hs₁ hs₂ hpfx
  rw [isTracePrefix_iff] at hpfx
  obtain ⟨t, rfl⟩ := hpfx
  by_cases ht : t = 1
  · rw [ht, mul_one]
  · exfalso
    have hlen_t : 0 < (machineList t).length := by
      by_contra h0
      have h0' : machineList t = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
      exact ht (machineList_injective (h0'.trans machineList_one.symm))
    obtain ⟨⟨pref, z, hL₁, hz⟩, _⟩ := isTerminal_getLast_of_allConfigs hs₁
    obtain ⟨_, hnot⟩ := isTerminal_getLast_of_allConfigs hs₂
    have hL₂ : machineList (s₁ * t) = (pref ++ [z]) ++ machineList t := by
      rw [machineList_mul, hL₁]
    have hidx : pref.length + 1 < (machineList (s₁ * t)).length := by
      rw [hL₂, List.length_append, List.length_append, List.length_singleton]; omega
    have hfalse := hnot pref.length hidx
    have hget : (machineList (s₁ * t))[pref.length]'(by omega) = z := by
      simp only [hL₂, List.append_assoc, List.singleton_append]
      rw [List.getElem_append_right le_rfl]; simp
    rw [hget, hz] at hfalse
    cases hfalse

end PrefixFreeConfigs

/-! ### Projection Bounds, Finite-Stateness, Bounded Output, and Representability -/

namespace TwoCounterMachine

section TransitionProperties

private theorem projLeftT_inrT_sym {Q : Type u} (sym : MachineSym Q) :
    projLeftT (inrT (X := machineCommSet Q)
      (FreePreKA.of (X := machineCommSet Q) sym)) = 1 := by
  let s : (machineCommSet Q).carrier := sym
  change projLeftT (inrT (X := machineCommSet Q) (FreePreKA.of (X := machineCommSet Q) s)) = 1
  rw [inrT_of (X := machineCommSet Q) (Y := machineCommSet Q) s, projLeftT_of_inr]

private theorem projRightT_inlT_sym {Q : Type u} (sym : MachineSym Q) :
    projRightT (inlT (Y := machineCommSet Q)
      (FreePreKA.of (X := machineCommSet Q) sym)) = 1 := by
  let s : (machineCommSet Q).carrier := sym
  change projRightT (inlT (Y := machineCommSet Q) (FreePreKA.of (X := machineCommSet Q) s)) = 1
  rw [inlT_of (X := machineCommSet Q) (Y := machineCommSet Q) s, projRightT_of_inl]

private theorem projLeftT_inrT_termA {Q : Type u} :
    projLeftT (inrT (X := machineCommSet Q) (termA Q)) = 1 := by
  rw [termA_def]; exact projLeftT_inrT_sym .symA

private theorem projLeftT_inrT_termB {Q : Type u} :
    projLeftT (inrT (X := machineCommSet Q) (termB Q)) = 1 := by
  rw [termB_def]; exact projLeftT_inrT_sym .symB

private theorem projRightT_inlT_termA {Q : Type u} :
    projRightT (inlT (Y := machineCommSet Q) (termA Q)) = 1 := by
  rw [termA_def]; exact projRightT_inlT_sym .symA

private theorem projRightT_inlT_termB {Q : Type u} :
    projRightT (inlT (Y := machineCommSet Q) (termB Q)) = 1 := by
  rw [termB_def]; exact projRightT_inlT_sym .symB

private theorem encodeInstr_projLeft_le {Q : Type u} [Fintype Q] (i : TwoCounterInstr Q)
    (q : Q) :
    projLeftT (encodeInstr i * inlT (FreePreKA.of (MachineSym.state q))) ≤
      runningConfigs Q := by
  let qTerm : FreePreKA (machineCommSet Q) := FreePreKA.of (MachineSym.state q)
  have ha1 : (1 : FreePreKA (machineCommSet Q)) ≤ (termA Q)∗ := one_le_preKstar _
  have hb1 : (1 : FreePreKA (machineCommSet Q)) ≤ (termB Q)∗ := one_le_preKstar _
  have ha_mul : termA Q * (termA Q)∗ ≤ (termA Q)∗ := mul_preKstar_le _
  have hb_mul : termB Q * (termB Q)∗ ≤ (termB Q)∗ := mul_preKstar_le _
  have hq : qTerm ≤ ∑ j : Q, FreePreKA.of (X := machineCommSet Q) (MachineSym.state j) :=
    le_finset_sum_of_mem (f := fun j : Q ↦ FreePreKA.of (X := machineCommSet Q) (.state j))
      (Finset.mem_univ q)
  have hrun_q : (termA Q)∗ * (termB Q)∗ * qTerm ≤ runningConfigs Q := by
    rw [runningConfigs_def]; exact mul_right_mono hq
  cases i with
  | inc r q' =>
      cases r
      · simp only [encodeInstr_inc_one, map_mul, projLeftT.map_kstar, projLeftT_diagT,
          projLeftT_inrT_termA, projLeftT_inrT_sym, projLeftT_inlT, one_mul, mul_one]
        exact hrun_q
      · simp only [encodeInstr_inc_two, map_mul, projLeftT.map_kstar, projLeftT_diagT,
          projLeftT_inrT_termB, projLeftT_inrT_sym, projLeftT_inlT, mul_one]
        exact hrun_q
  | jzdec r q₁ q₂ =>
      cases r
      · simp only [encodeInstr_jzdec_one, add_mul, map_add, map_mul, projLeftT.map_kstar,
          projLeftT_diagT, projLeftT_inrT_sym, projLeftT_inlT, mul_one]
        refine sup_le ?_ ((mul_left_mono (mul_left_mono ha_mul)).trans hrun_q)
        calc
          (termB Q)∗ * qTerm = 1 * (termB Q)∗ * qTerm := by rw [one_mul]
          _ ≤ (termA Q)∗ * (termB Q)∗ * qTerm := mul_left_mono (mul_left_mono ha1)
          _ ≤ runningConfigs Q := hrun_q
      · simp only [encodeInstr_jzdec_two, add_mul, map_add, map_mul, projLeftT.map_kstar,
          projLeftT_diagT, projLeftT_inrT_sym, projLeftT_inlT, mul_one]
        refine sup_le ?_ ?_
        · calc
            (termA Q)∗ * qTerm = (termA Q)∗ * 1 * qTerm := by rw [mul_one]
            _ ≤ (termA Q)∗ * (termB Q)∗ * qTerm := mul_left_mono (mul_right_mono hb1)
            _ ≤ runningConfigs Q := hrun_q
        · calc
            (termA Q)∗ * termB Q * (termB Q)∗ * qTerm
              = (termA Q)∗ * (termB Q * (termB Q)∗) * qTerm := by rw [mul_assoc (termA Q)∗]
            _ ≤ (termA Q)∗ * (termB Q)∗ * qTerm := mul_left_mono (mul_right_mono hb_mul)
            _ ≤ runningConfigs Q := hrun_q
  | halt x =>
      simp only [encodeInstr_halt, map_mul, projLeftT_inrT_sym, projLeftT_inlT, one_mul]
      calc
        qTerm = 1 * 1 * qTerm := by rw [one_mul, one_mul]
        _ ≤ (termA Q)∗ * (termB Q)∗ * qTerm := mul_left_mono (mul_le_mul' ha1 hb1)
        _ ≤ runningConfigs Q := hrun_q

private theorem encodeInstr_projRight_le {Q : Type u} [Fintype Q] (i : TwoCounterInstr Q)
    (q : Q) :
    projRightT (encodeInstr i * inlT (FreePreKA.of (MachineSym.state q))) ≤ allConfigs Q := by
  have ha1 : (1 : FreePreKA (machineCommSet Q)) ≤ (termA Q)∗ := one_le_preKstar _
  have hb1 : (1 : FreePreKA (machineCommSet Q)) ≤ (termB Q)∗ := one_le_preKstar _
  have ha_mul : termA Q * (termA Q)∗ ≤ (termA Q)∗ := mul_preKstar_le _
  have hb_mul : termB Q * (termB Q)∗ ≤ (termB Q)∗ := mul_preKstar_le _
  have hrun : ∀ j : Q,
      (termA Q)∗ * (termB Q)∗ * FreePreKA.of (X := machineCommSet Q) (MachineSym.state j) ≤
        allConfigs Q := fun j ↦ by
    have hq' : FreePreKA.of (X := machineCommSet Q) (MachineSym.state j) ≤
        ∑ k : Q, FreePreKA.of (X := machineCommSet Q) (MachineSym.state k) :=
      le_finset_sum_of_mem (Finset.mem_univ j)
        (f := fun k : Q ↦ FreePreKA.of (X := machineCommSet Q) (MachineSym.state k))
    have hr1 : (termA Q)∗ * (termB Q)∗ *
        FreePreKA.of (X := machineCommSet Q) (MachineSym.state j) ≤ runningConfigs Q :=
      (mul_right_mono hq').trans (by rw [runningConfigs_def])
    exact hr1.trans (by rw [allConfigs_def]; exact le_sup_left.trans le_sup_left)
  cases i with
  | inc r q' =>
      cases r
      · simp only [encodeInstr_inc_one, map_mul, projRightT.map_kstar, projRightT_diagT,
          projRightT_inrT, projRightT_inlT_sym, mul_one]
        exact (mul_left_mono (mul_left_mono ha_mul)).trans (hrun q')
      · simp only [encodeInstr_inc_two, map_mul, projRightT.map_kstar, projRightT_diagT,
          projRightT_inrT, projRightT_inlT_sym, mul_one]
        calc
          (termA Q)∗ * termB Q * (termB Q)∗ *
              FreePreKA.of (X := machineCommSet Q) (MachineSym.state q')
            = (termA Q)∗ * (termB Q * (termB Q)∗) *
                FreePreKA.of (X := machineCommSet Q) (MachineSym.state q') := by
                rw [mul_assoc (termA Q)∗]
          _ ≤ (termA Q)∗ * (termB Q)∗ *
                FreePreKA.of (X := machineCommSet Q) (MachineSym.state q') :=
                mul_left_mono (mul_right_mono hb_mul)
          _ ≤ allConfigs Q := hrun q'
  | jzdec r q₁ q₂ =>
      cases r
      · simp only [encodeInstr_jzdec_one, add_mul, map_add, map_mul, projRightT.map_kstar,
          projRightT_diagT, projRightT_inrT, projRightT_inlT_termA, projRightT_inlT_sym,
          mul_one, one_mul]
        refine sup_le ?_ (hrun q₂)
        calc
          (termB Q)∗ * FreePreKA.of (X := machineCommSet Q) (MachineSym.state q₁)
            = 1 * (termB Q)∗ * FreePreKA.of (X := machineCommSet Q) (MachineSym.state q₁) := by
                rw [one_mul]
          _ ≤ (termA Q)∗ * (termB Q)∗ *
                FreePreKA.of (X := machineCommSet Q) (MachineSym.state q₁) :=
                mul_left_mono (mul_left_mono ha1)
          _ ≤ allConfigs Q := hrun q₁
      · simp only [encodeInstr_jzdec_two, add_mul, map_add, map_mul, projRightT.map_kstar,
          projRightT_diagT, projRightT_inrT, projRightT_inlT_termB, projRightT_inlT_sym, mul_one]
        refine sup_le ?_ (hrun q₂)
        calc
          (termA Q)∗ * FreePreKA.of (X := machineCommSet Q) (MachineSym.state q₁)
            = (termA Q)∗ * 1 * FreePreKA.of (X := machineCommSet Q) (MachineSym.state q₁) := by
                rw [mul_one]
          _ ≤ (termA Q)∗ * (termB Q)∗ *
                FreePreKA.of (X := machineCommSet Q) (MachineSym.state q₁) :=
                mul_left_mono (mul_right_mono hb1)
          _ ≤ allConfigs Q := hrun q₁
  | halt x =>
      simp only [encodeInstr_halt, map_mul, projRightT_inrT, projRightT_inlT_sym, mul_one]
      rw [← FreePreKA.ofS_of (X := machineCommSet Q) (.haltSym x), ← haltTrace_def]
      exact ofS_haltTrace_le_allConfigs x

/-- Left projection of `M.transitionRel` lies below `runningConfigs Q` (`π_l(R_M) ≤ C_M`). -/
theorem transitionRel_projLeft_le_runningConfigs {Q : Type u} [Fintype Q]
    (M : TwoCounterMachine Q) : projLeftT M.transitionRel ≤ runningConfigs Q := by
  rw [transitionRel_def, preKleeneHom_map_finset_sum]
  exact finset_sum_le_iff.mpr fun q _ ↦ encodeInstr_projLeft_le (M.instr q) q

/-- Left projection of `M.transitionRel` lies below `allConfigs Q` (`π_l(R_M) ≤ T_M`). -/
theorem transitionRel_projLeft_le {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q) :
    projLeftT M.transitionRel ≤ allConfigs Q := by
  refine (transitionRel_projLeft_le_runningConfigs M).trans ?_
  rw [allConfigs_def]; exact le_sup_left.trans le_sup_left

/-- Right projection of `M.transitionRel` lies below `allConfigs Q` (`π_r(R_M) ≤ T_M`). -/
theorem transitionRel_projRight_le {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q) :
    projRightT M.transitionRel ≤ allConfigs Q := by
  rw [transitionRel_def, preKleeneHom_map_finset_sum]
  exact finset_sum_le_iff.mpr fun q _ ↦ encodeInstr_projRight_le (M.instr q) q

private theorem isFiniteState_inl_machine {Q : Type u} [Fintype (machineCommSet Q).double]
    (sym : MachineSym Q) :
    IsFiniteState (inlT (Y := machineCommSet Q) (FreePreKA.of (X := machineCommSet Q) sym)) := by
  rw [inlT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym]; exact isFiniteState_of _

private theorem isFiniteState_inr_machine {Q : Type u} [Fintype (machineCommSet Q).double]
    (sym : MachineSym Q) :
    IsFiniteState (inrT (X := machineCommSet Q) (FreePreKA.of (X := machineCommSet Q) sym)) := by
  rw [inrT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym]; exact isFiniteState_of _

private theorem isFiniteState_diag_kstar {Q : Type u} [Fintype (machineCommSet Q).double]
    (sym : MachineSym Q) :
    IsFiniteState ((diagT (FreePreKA.of (X := machineCommSet Q) sym))∗) := by
  let s : (machineCommSet Q).carrier := sym
  change IsFiniteState ((diagT (FreePreKA.of (X := machineCommSet Q) s))∗)
  rw [diagT_of (X := machineCommSet Q) s,
    inlT_of (X := machineCommSet Q) (Y := machineCommSet Q) s,
    inrT_of (X := machineCommSet Q) (Y := machineCommSet Q) s]
  refine ((isFiniteState_of _).mul (isFiniteState_of _)).kstar ?_
  let sl : ((machineCommSet Q).oplus (machineCommSet Q)).carrier := Sum.inl s
  let sr : ((machineCommSet Q).oplus (machineCommSet Q)).carrier := Sum.inr s
  change nullHom (FreePreKA.of (X := (machineCommSet Q).double) sl *
    FreePreKA.of (X := (machineCommSet Q).double) sr) = false
  rw [nullHom_mul_eq_and, nullHom_of, nullHom_of, Bool.false_and]

/-- `M.transitionRel` is finite-state (`lem:transition-is-representable`). -/
theorem transitionRel_isFiniteState {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q).double] (M : TwoCounterMachine Q) :
    IsFiniteState M.transitionRel := by
  rw [transitionRel_def]
  refine isFiniteState_finset_sum Finset.univ _ fun q _ ↦
    IsFiniteState.mul ?_ (isFiniteState_inl_machine (.state q))
  cases M.instr q with
  | inc r q' =>
      cases r <;> simp only [encodeInstr_inc_one, encodeInstr_inc_two, termA_def, termB_def]
      · exact (((isFiniteState_inr_machine .symA).mul (isFiniteState_diag_kstar .symA)).mul
          (isFiniteState_diag_kstar .symB)).mul (isFiniteState_inr_machine (.state q'))
      · exact (((isFiniteState_diag_kstar .symA).mul (isFiniteState_inr_machine .symB)).mul
          (isFiniteState_diag_kstar .symB)).mul (isFiniteState_inr_machine (.state q'))
  | jzdec r q₁ q₂ =>
      cases r <;> simp only [encodeInstr_jzdec_one, encodeInstr_jzdec_two, termA_def, termB_def]
      · exact ((isFiniteState_diag_kstar .symB).mul (isFiniteState_inr_machine (.state q₁))).add
          ((((isFiniteState_inl_machine .symA).mul (isFiniteState_diag_kstar .symA)).mul
            (isFiniteState_diag_kstar .symB)).mul (isFiniteState_inr_machine (.state q₂)))
      · exact ((isFiniteState_diag_kstar .symA).mul (isFiniteState_inr_machine (.state q₁))).add
          ((((isFiniteState_diag_kstar .symA).mul (isFiniteState_inl_machine .symB)).mul
            (isFiniteState_diag_kstar .symB)).mul (isFiniteState_inr_machine (.state q₂)))
  | halt x =>
      rw [encodeInstr_halt]; exact isFiniteState_inr_machine (.haltSym x)

private theorem hasBoundedOutput_inl_machine {Q : Type u} (sym : MachineSym Q) :
    HasBoundedOutput (inlT (Y := machineCommSet Q)
      (FreePreKA.of (X := machineCommSet Q) sym)) := by
  rw [inlT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym]; exact hasBoundedOutput_of _

private theorem hasBoundedOutput_inr_machine {Q : Type u} (sym : MachineSym Q) :
    HasBoundedOutput (inrT (X := machineCommSet Q)
      (FreePreKA.of (X := machineCommSet Q) sym)) := by
  rw [inrT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym]; exact hasBoundedOutput_of _

private theorem hasBoundedOutput_diag_kstar {Q : Type u} (sym : MachineSym Q) :
    HasBoundedOutput ((diagT (FreePreKA.of (X := machineCommSet Q) sym))∗) := by
  let a : (machineCommSet Q).carrier := sym
  change HasBoundedOutput ((diagT (FreePreKA.of (X := machineCommSet Q) a))∗)
  rw [diagT_of (X := machineCommSet Q) a,
    inlT_of (X := machineCommSet Q) (Y := machineCommSet Q) a,
    inrT_of (X := machineCommSet Q) (Y := machineCommSet Q) a]
  refine ((hasBoundedOutput_of _).mul (hasBoundedOutput_of _)).kstar fun s hs ↦ ?_
  have hmem := ofS_le_iff_mem_langHom.mp hs
  let xl : ((machineCommSet Q).oplus (machineCommSet Q)).carrier := Sum.inl a
  let xr : ((machineCommSet Q).oplus (machineCommSet Q)).carrier := Sum.inr a
  change s ∈ langHom (FreePreKA.of (X := (machineCommSet Q).double) xl *
    FreePreKA.of (X := (machineCommSet Q).double) xr) at hmem
  rw [map_mul, langHom_of (X := (machineCommSet Q).double) xl,
    langHom_of (X := (machineCommSet Q).double) xr, RegMonoidLang.mem_mul] at hmem
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hmem
  rw [RegLang.mem_of] at hs₁ hs₂; subst hs₁ hs₂
  change 1 ≤ TraceMonoid.wordLength (projLeftS
    (TraceMonoid.of (Sum.inl a : (machineCommSet Q).oplus (machineCommSet Q)) *
      TraceMonoid.of (Sum.inr a : (machineCommSet Q).oplus (machineCommSet Q))))
  rw [map_mul, projLeftS_of_inl, projLeftS_of_inr, mul_one, TraceMonoid.wordLength_of]

private theorem hasBoundedOutput_finset_sum {X : CommSet.{u}} {Y : CommSet.{u}} {ι : Type*}
    (s : Finset ι) (f : ι → FreePreKA (X.oplus Y)) (hf : ∀ i ∈ s, HasBoundedOutput (f i)) :
    HasBoundedOutput (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hasBoundedOutput_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `M.transitionRel` has bounded output (`lem:transition-is-representable`). -/
theorem transitionRel_hasBoundedOutput {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q) :
    HasBoundedOutput M.transitionRel := by
  rw [transitionRel_def]
  refine hasBoundedOutput_finset_sum Finset.univ _ fun q _ ↦
    HasBoundedOutput.mul ?_ (hasBoundedOutput_inl_machine (.state q))
  cases M.instr q with
  | inc r q' =>
      cases r <;> simp only [encodeInstr_inc_one, encodeInstr_inc_two, termA_def, termB_def]
      · exact (((hasBoundedOutput_inr_machine .symA).mul (hasBoundedOutput_diag_kstar .symA)).mul
          (hasBoundedOutput_diag_kstar .symB)).mul (hasBoundedOutput_inr_machine (.state q'))
      · exact (((hasBoundedOutput_diag_kstar .symA).mul (hasBoundedOutput_inr_machine .symB)).mul
          (hasBoundedOutput_diag_kstar .symB)).mul (hasBoundedOutput_inr_machine (.state q'))
  | jzdec r q₁ q₂ =>
      cases r <;> simp only [encodeInstr_jzdec_one, encodeInstr_jzdec_two, termA_def, termB_def]
      · exact ((hasBoundedOutput_diag_kstar .symB).mul
            (hasBoundedOutput_inr_machine (.state q₁))).add
          ((((hasBoundedOutput_inl_machine .symA).mul (hasBoundedOutput_diag_kstar .symA)).mul
            (hasBoundedOutput_diag_kstar .symB)).mul (hasBoundedOutput_inr_machine (.state q₂)))
      · exact ((hasBoundedOutput_diag_kstar .symA).mul
            (hasBoundedOutput_inr_machine (.state q₁))).add
          ((((hasBoundedOutput_diag_kstar .symA).mul (hasBoundedOutput_inl_machine .symB)).mul
            (hasBoundedOutput_diag_kstar .symB)).mul (hasBoundedOutput_inr_machine (.state q₂)))
  | halt x =>
      rw [encodeInstr_halt]; exact hasBoundedOutput_inr_machine (.haltSym x)

/-- Equivalence showing `MachineSym Q` is finite whenever `Q` is finite. -/
def machineSymEquiv (Q : Type u) : MachineSym Q ≃ Q ⊕ Unit ⊕ Unit ⊕ Bool where
  toFun
    | .state q => .inl q
    | .symA => .inr (.inl ())
    | .symB => .inr (.inr (.inl ()))
    | .haltSym x => .inr (.inr (.inr x))
  invFun
    | .inl q => .state q
    | .inr (.inl ()) => .symA
    | .inr (.inr (.inl ())) => .symB
    | .inr (.inr (.inr x)) => .haltSym x
  left_inv s := by cases s <;> rfl
  right_inv v := by rcases v with q | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | x <;> rfl

/-- `M.transitionRel` is a representable relation on `allConfigs Q`
(`lem:transition-is-representable`). -/
theorem transitionRel_representable {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q)] [DecidableEq (machineCommSet Q)]
    (M : TwoCounterMachine Q) :
    RepresentableRel (allConfigs Q) M.transitionRel := by
  classical
  have hfinSym : Finite (MachineSym Q) := Finite.of_equiv _ (machineSymEquiv Q).symm
  let _ : Fintype (machineCommSet Q).double.carrier :=
    Fintype.ofFinite (MachineSym Q ⊕ MachineSym Q)
  exact representable_of_prefixFree_of_finiteState_of_boundedOutput
    (transitionRel_projLeft_le M) (transitionRel_projRight_le M)
    allConfigs_isPrefixFree (transitionRel_isFiniteState M) (transitionRel_hasBoundedOutput M)

end TransitionProperties

end TwoCounterMachine

/-! ### Mismatch Disjointness and Machine Soundness (`thm:soundness`) -/

section Soundness

theorem mem_langHom_neqTerm_iff {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {m : TraceMonoid X.double} :
    m ∈ langHom (neqTerm X) ↔
      ∃ x y : X, x ≠ y ∧ m = inlS (TraceMonoid.of x) * inrS (TraceMonoid.of y) := by
  rw [neqTerm_def, mem_langHom_finset_sum_iff']
  constructor
  · rintro ⟨x, _, hx⟩
    rw [mem_langHom_finset_sum_iff'] at hx
    obtain ⟨y, hy, hm⟩ := hx; rw [Finset.mem_erase] at hy
    let xl : X.double.carrier := Sum.inl x
    let yr : X.double.carrier := Sum.inr y
    change m ∈ langHom (FreePreKA.of (X := X.double) xl * FreePreKA.of (X := X.double) yr) at hm
    rw [map_mul, langHom_of (X := X.double) xl, langHom_of (X := X.double) yr,
      RegMonoidLang.mem_mul] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hm
    rw [RegLang.mem_of] at hm₁ hm₂; subst hm₁ hm₂
    exact ⟨x, y, hy.1.symm, by rw [inlS_of, inrS_of]⟩
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨x, Finset.mem_univ x, ?_⟩
    rw [mem_langHom_finset_sum_iff']
    refine ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩, ?_⟩
    let xl : X.double.carrier := Sum.inl x
    let yr : X.double.carrier := Sum.inr y
    change inlS (TraceMonoid.of x) * inrS (TraceMonoid.of y) ∈
      langHom (FreePreKA.of (X := X.double) xl * FreePreKA.of (X := X.double) yr)
    rw [map_mul, langHom_of (X := X.double) xl, langHom_of (X := X.double) yr,
      RegMonoidLang.mem_mul]
    exact ⟨TraceMonoid.of xl, RegLang.mem_of.mpr rfl,
      TraceMonoid.of yr, RegLang.mem_of.mpr rfl, by rw [inlS_of, inrS_of]⟩

theorem not_mem_mismatch_of_isTracePrefix {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    (hX : X.IsDiscrete) {t : TraceMonoid X.double}
    (hpfx : IsTracePrefix (projLeftS t) (projRightS t)) (ρ : FreePreKA X.double) :
    t ∉ langHom (diagT (allTrace X) * neqTerm X * ρ) := by
  intro ht
  rw [map_mul, map_mul, RegMonoidLang.mem_mul] at ht
  obtain ⟨dm, hdm, z, _, rfl⟩ := ht
  obtain ⟨d, hd, m, hm, rfl⟩ := RegMonoidLang.mem_mul.mp hdm
  rw [langHom_diagT] at hd
  change d ∈ ((diagL (langHom (allTrace X)) : RegLang X.double) : Set (TraceMonoid X.double)) at hd
  rw [coe_diagL] at hd
  obtain ⟨w, _, rfl⟩ := hd
  obtain ⟨a, b, hab, rfl⟩ := mem_langHom_neqTerm_iff.mp hm
  have hL : projLeftS (diagS w * (inlS (TraceMonoid.of a) * inrS (TraceMonoid.of b)) * z) =
      w * TraceMonoid.of a * projLeftS z := by simp [map_mul, mul_assoc]
  have hR : projRightS (diagS w * (inlS (TraceMonoid.of a) * inrS (TraceMonoid.of b)) * z) =
      w * TraceMonoid.of b * projRightS z := by simp [map_mul, mul_assoc]
  rw [hL, hR, isTracePrefix_iff] at hpfx
  obtain ⟨suf, hsuf⟩ := hpfx
  let e := discreteToFree hX
  let L₁ := FreeMonoid.toList (e w)
  let L₂ := FreeMonoid.toList (e (projLeftS z * suf))
  let R₂ := FreeMonoid.toList (e (projRightS z))
  have hea : e (TraceMonoid.of a) = FreeMonoid.of a := discreteToFree_of hX a
  have heb : e (TraceMonoid.of b) = FreeMonoid.of b := discreteToFree_of hX b
  have hconc := congrArg (fun u ↦ FreeMonoid.toList (e u)) hsuf
  simp only [map_mul, mul_assoc, FreeMonoid.toList_mul] at hconc
  rw [hea, heb, FreeMonoid.toList_of, FreeMonoid.toList_of] at hconc
  have heq' : L₁ ++ ([a] ++ L₂) = L₁ ++ ([b] ++ R₂) := by
    simpa [L₁, L₂, R₂, List.append_assoc] using hconc
  have hget := congrArg (fun l : List X.carrier ↦ l[L₁.length]?) heq'
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    List.getElem_append_right le_rfl, List.getElem_append_right le_rfl] at hget
  simp only [Nat.sub_self, Option.some.injEq] at hget
  exact hab hget

namespace TwoCounterMachine

private theorem exists_trace_of_reflTransGen {Q : Type u} [Fintype Q]
    (M : TwoCounterMachine Q) {s₀ sₙ : TraceMonoid (machineCommSet Q)}
    (h : Relation.ReflTransGen (Relates M.transitionRel) s₀ sₙ) :
    ∃ (n : ℕ) (p : TraceMonoid (machineCommSet Q).double) (u : TraceMonoid (machineCommSet Q)),
      FreePreKA.ofS p ≤ inrT (FreePreKA.ofS s₀) * (M.transitionRel) ^ n ∧
        projLeftS p = u ∧ projRightS p = u * sₙ := by
  induction h with
  | refl =>
      refine ⟨0, inrS s₀, 1, ?_, projLeftS_inrS s₀, ?_⟩
      · rw [pow_zero, mul_one, inrT_ofS]
      · rw [one_mul, projRightS_inrS]
  | @tail b c _ hbc ih =>
      obtain ⟨n, p, u, hp, hl, hr⟩ := ih
      have htrans : FreePreKA.ofS (inlS b * inrS c) ≤ M.transitionRel := relates_iff.mp hbc
      refine ⟨n + 1, p * (inlS b * inrS c), u * b, ?_, ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc (inrT (FreePreKA.ofS s₀)), map_mul FreePreKA.ofS]
        exact mul_le_mul' hp htrans
      · rw [map_mul, map_mul, projLeftS_inlS, projLeftS_inrS, mul_one, hl]
      · rw [map_mul, map_mul, projRightS_inlS, projRightS_inrS, one_mul, hr, mul_assoc]

private theorem list_getLast?_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).getLast? = some a := by
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []), List.getLast?_singleton]

private theorem soundness_halt_aux {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q)] [DecidableEq (machineCommSet Q)]
    [Fintype (machineCommSet Q).double]
    (M : TwoCounterMachine Q) {s : TraceMonoid (machineCommSet Q)}
    (hle : langHom (inrT (FreePreKA.ofS s) * (M.transitionRel)∗) ≤
      langHom (diagT (allTrace (machineCommSet Q)) *
          inrT (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true)) +
        diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
          allTrace (machineCommSet Q).double))
    {x : Bool}
    (hreach : Relation.ReflTransGen (Relates M.transitionRel) s (haltTrace x)) :
    x = true := by
  obtain ⟨n, p, u, hp, hl, hr⟩ := exists_trace_of_reflTransGen M hreach
  have hp_star : FreePreKA.ofS p ≤ inrT (FreePreKA.ofS s) * (M.transitionRel)∗ :=
    hp.trans (mul_right_mono (pow_le_preKstar _ n))
  have hp_mem := (RegMonoidLang.le_iff_subset.mp hle) (ofS_le_iff_mem_langHom.mp hp_star)
  rw [map_add (langHom (X := (machineCommSet Q).double))] at hp_mem
  rcases RegMonoidLang.mem_add.mp hp_mem with hgood | hmismatch
  · have hr_mem : projRightS p ∈
        langHom (allTrace (machineCommSet Q) *
          (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true))) := by
      have hproj : projRightS p ∈ projRightL
          (langHom (diagT (allTrace (machineCommSet Q)) *
            inrT (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true)))) :=
        ⟨p, hgood, rfl⟩
      rwa [← langHom_projRightT, map_mul, projRightT_diagT, projRightT_inrT] at hproj
    rw [hr, map_mul, RegMonoidLang.mem_mul] at hr_mem
    obtain ⟨w, _, v, hv, hwv⟩ := hr_mem
    have hlast_r : (machineList (u * haltTrace (Q := Q) x)).getLast? = some (.haltSym x) := by
      rw [machineList_mul, machineList_haltTrace]; exact list_getLast?_append_singleton _ _
    rw [map_add, RegMonoidLang.mem_add] at hv
    rcases hv with hv_run | hv_halt
    · exfalso
      obtain ⟨n', m', q', rfl⟩ :=
        (ofS_le_runningConfigs_iff v).mp (ofS_le_iff_mem_langHom.mpr hv_run)
      have hlast_l : (machineList (w * configTrace n' m' q')).getLast? = some (.state q') := by
        rw [machineList_mul, machineList_configTrace, ← List.append_assoc]
        exact list_getLast?_append_singleton _ _
      rw [hwv, hlast_r] at hlast_l; cases hlast_l
    · rw [mem_langHom_of_machine] at hv_halt
      have hlast_l : (machineList (w * v)).getLast? = some (.haltSym true) := by
        rw [hv_halt, machineList_mul, ← haltTrace_def, machineList_haltTrace]
        exact list_getLast?_append_singleton _ _
      rw [hwv, hlast_r, Option.some.injEq, MachineSym.haltSym.injEq] at hlast_l
      exact hlast_l
  · exfalso
    have hpfx : IsTracePrefix (projLeftS p) (projRightS p) :=
      isTracePrefix_iff.mpr ⟨haltTrace x, by rw [hl, hr]⟩
    exact not_mem_mismatch_of_isTracePrefix (machineCommSet_isDiscrete Q) hpfx _ hmismatch

/-- **Soundness (`thm:soundness`, `main.tex:774–810`)**: if `s ≤ allConfigs Q`,
`s_r R_M^* ≤ Σ_M^*(C_M + c₁)_r + Σ_M^* Σ_M^{≠} (Σ_M ⊕ Σ_M)^*` holds in the language algebra
`RegLang (machineCommSet Q).double`, and `s →^*_{R_M} c_x`, then `x = true`. -/
theorem soundness_halt {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q)] [DecidableEq (machineCommSet Q)]
    [Fintype (machineCommSet Q).double]
    (M : TwoCounterMachine Q) {s : TraceMonoid (machineCommSet Q)}
    (hs : FreePreKA.ofS s ≤ allConfigs Q)
    (hle : langHom (inrT (FreePreKA.ofS s) * (M.transitionRel)∗) ≤
      langHom (diagT (allTrace (machineCommSet Q)) *
          inrT (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true)) +
        diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
          allTrace (machineCommSet Q).double))
    {x : Bool}
    (hreach : Relation.ReflTransGen (Relates M.transitionRel) s (haltTrace x)) :
    x = true := by
  rcases (ofS_le_allConfigs_iff s).mp hs with ⟨n₀, m₀, q₀, rfl⟩ | ⟨x₀, rfl⟩
  · exact soundness_halt_aux M hle hreach
  · exact soundness_halt_aux M hle hreach

end TwoCounterMachine

end Soundness

/-! ### Canonical `Unit` Machine Instances and Unconstrained Representability Refutation -/

section ErratumUnconstrained

/-- Canonical `Fintype` data on `(machineCommSet Unit).carrier`. -/
@[instance_reducible]
def machineCommSetUnitFintype : Fintype (machineCommSet Unit).carrier :=
  inferInstanceAs (Fintype (MachineSym Unit))

/-- Canonical `DecidableEq` data on `(machineCommSet Unit).carrier`. -/
def machineCommSetUnitDecEq : DecidableEq (machineCommSet Unit).carrier :=
  inferInstanceAs (DecidableEq (MachineSym Unit))

/-- **Erratum witness (omitted `Λ ≤ L` constraint in `def:representable-relation`,
`main.tex:1024–1025`)**: `M.transitionRel` fails the unconstrained representability condition on
`allConfigs Unit` at `Λ = {TraceMonoid.of .symA} ≰ allConfigs Unit`. -/
theorem transitionRel_not_representableUnconstrained :
    let M : TwoCounterMachine Unit := { init := (), instr := fun _ ↦ .jzdec .one () () }
    ¬ @RepresentableRelUnconstrained (machineCommSet Unit)
        machineCommSetUnitFintype machineCommSetUnitDecEq (allConfigs Unit) M.transitionRel := by
  let _ := machineCommSetUnitFintype
  let _ := machineCommSetUnitDecEq
  dsimp only
  intro hrep
  obtain ⟨_, _, hfin_all, ρ, hρ⟩ := representableRelUnconstrained_iff.mp hrep
  let a : TraceMonoid (machineCommSet Unit) := TraceMonoid.of (X := machineCommSet Unit) .symA
  let Λ : Finset (TraceMonoid (machineCommSet Unit)) := {a}
  have hfin := hfin_all Λ
  have hempty : hfin.toFinset = ∅ := by
    ext t
    simp only [Set.Finite.mem_toFinset, mem_nextTraces, Finset.mem_coe, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_exists, not_and, Λ]
    rintro s rfl hrel
    obtain ⟨q, n, m, hcfg, _⟩ := (TwoCounterMachine.transitionRel_step_iff _ a t).mp hrel
    have hlast := congrArg List.getLast? (congrArg machineList hcfg)
    rw [machineList_of, machineList_configTrace, List.getLast?_singleton,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at hlast
    cases hlast
  have hbound := hρ Λ hfin
  rw [hempty, finsetSumOfS_empty, map_zero, mul_zero, zero_add, finsetSumOfS_singleton] at hbound
  have hstep : Relates ({ init := (), instr := fun _ ↦ .jzdec .one () () } :
      TwoCounterMachine Unit).transitionRel (configTrace 1 0 ()) (configTrace 0 0 ()) :=
    (TwoCounterMachine.transitionRel_step_iff _ _ _).mpr
      ⟨(), 1, 0, rfl, by simp [TwoCounterMachine.evalInstrFun_jzdec_one_succ], fun _ h ↦ by cases h⟩
  let t : TraceMonoid (machineCommSet Unit).double :=
    inrS a * (inlS (configTrace 1 0 ()) * inrS (configTrace 0 0 ()))
  have ht_le : FreePreKA.ofS t ≤ inrT (FreePreKA.ofS a) *
      ({ init := (), instr := fun _ ↦ .jzdec .one () () } :
        TwoCounterMachine Unit).transitionRel := by
    rw [map_mul, ← inrT_ofS]
    exact mul_right_mono (relates_iff.mp hstep)
  have ht_mem := ofS_le_iff_mem_langHom.mp (ht_le.trans hbound)
  have heq_proj : projLeftS t = projRightS t := by
    have hL : projLeftS t = configTrace 1 0 () := by
      simp [t, map_mul, projLeftS_inrS, projLeftS_inlS]
    have hR : projRightS t = a * configTrace 0 0 () := by
      simp [t, map_mul, projRightS_inrS, projRightS_inlS]
    rw [hL, hR, configTrace_def, configTrace_def]
    simp only [pow_one, pow_zero, mul_one, one_mul]
    rfl
  exact not_mem_mismatch_of_isTracePrefix (machineCommSet_isDiscrete Unit)
    (isTracePrefix_iff.mpr ⟨1, by rw [heq_proj, mul_one]⟩) ρ ht_mem

end ErratumUnconstrained

end Papers.arxiv_2411_15979
