module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.OrderedPowerSum

import Mathlib.Algebra.BigOperators.Fin

/-!
# Step 1: Substitution automaton, `ξ`-pattern paths, and small-degree automaton

This module formalizes Section 3.1 (`main.tex:445-610, 700-721`) and Appendix F.2
(`main.tex:1712-1747`) of `arXiv:2411.06569`:

1. The `s`-state Step-1 substitution automaton (`stepOneAutomaton`, Figure 1 `fig1`,
   `main.tex:450-546`) over `FreeAlgebra (MvPolynomial (CommVar n s) K) (Fin s)`.
2. Explicit path-sum expansion (`stepOneAutomaton_evalWord`) and **Proposition `m-rho-form`**
   (`main.tex:569-573`): every accepting path from `q₀` to `q_{s-1}` emits a monomial of the form
   `c_m · m'₁ · ⋯ · m'_N` where each `m'_ℓ` is a `XiPattern`.
3. Case-1 (boundary-respecting) vs. Case-2 (spurious) path classification (`main.tex:582-596`),
   **Claim `obs-good-mon`** (`main.tex:598-602`), and **Claim `obs-bad-mon`** (`main.tex:605-609`,
   correcting the range typo `ℓ ∈ [D₂]` to `ℓ ∈ [N]`).
4. Unique `ξ`-pattern decoding (`decodeXiBlocks`, `xiPatterns_prod_injective`) and disjointness
   of Case-1 and Case-2 `ξ`-words (`caseOne_xi_ne_caseTwo_xi`) for `s ≥ 3`.
5. The small-degree cyclic substitution automaton (`smallDegAutomaton`, Appendix F.2
   `main.tex:1712-1747`, Section `small-degree-case` `main.tex:700-721`), proving both the
   bijective preservation **Proposition** (`main.tex:714-716`: `Q̂_{ij} = 0 ↔ Q_{ij} = 0`),
   **Observation** (`main.tex:719-721`: `Q̂_{ij} ≠ 0 ↔ abelianize Q̂_{ij} ≠ 0`), and exact
   multiplicativity (zero spurious monomials, `F = 0`).
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

/-! ### Part 1: Step-1 substitution automaton (Figure 1, `main.tex:450-546`) -/

/-- Commutative variables `Z ⊔ Y` introduced in Step 1 (`main.tex:448`):
`Sum.inl a` is `z_a` (`a ∈ Fin n`) and `Sum.inr (r, a)` is `y_{r,a}` (`r ∈ Fin (s - 1)`). -/
abbrev CommVar (n s : ℕ) : Type := Fin n ⊕ (Fin (s - 1) × Fin n)

/-- Coefficient ring `K[Y ⊔ Z]` for the Step-1 substitution automaton. -/
abbrev StepOneCoeff (K : Type*) [CommSemiring K] (n s : ℕ) : Type _ :=
  MvPolynomial (CommVar n s) K

/-- Target non-commutative algebra `K[Y ⊔ Z]⟨ξ₀, ..., ξ_{s-1}⟩` for Step 1 (`main.tex:546`). -/
abbrev StepOneAlg (K : Type*) [CommSemiring K] (n s : ℕ) : Type _ :=
  FreeAlgebra (StepOneCoeff K n s) (Fin s)

/-- The four transition kinds of the Step-1 substitution automaton (`fig1`, `main.tex:450-519`):
* `stay`: self-loop `q → q` emitting `z_a · ξ_q`;
* `advance`: forward edge `q → q + 1` (`q < s - 1`) emitting `y_{q,a} · ξ_q`;
* `resetPenult`: boundary-guess edge `q_{s-2} → q₀` emitting `y_{s-2,a} · ξ_{s-2}`;
* `resetLast`: boundary-guess edge `q_{s-1} → q₀` emitting `z_a · ξ_{s-1}`. -/
inductive StepOneKind
  | stay
  | advance
  | resetPenult
  | resetLast
  deriving DecidableEq

/-- Equivalence `StepOneKind ≃ Fin 4`, giving `Fintype StepOneKind`. -/
def stepOneKindEquivFin4 : StepOneKind ≃ Fin 4 where
  toFun
    | .stay => 0
    | .advance => 1
    | .resetPenult => 2
    | .resetLast => 3
  invFun
    | ⟨0, _⟩ => .stay
    | ⟨1, _⟩ => .advance
    | ⟨2, _⟩ => .resetPenult
    | ⟨3, _⟩ => .resetLast
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeStepOneKind : Fintype StepOneKind :=
  Fintype.ofEquiv (Fin 4) stepOneKindEquivFin4.symm

/-- Predicate identifying the two boundary-reset edges returning to `q₀`. -/
def StepOneKind.isReset : StepOneKind → Bool
  | .resetPenult => true
  | .resetLast => true
  | _ => false

/-- `StepOneKind.stay` is not a reset transition. -/
@[simp] theorem StepOneKind.isReset_stay : StepOneKind.stay.isReset = false := by
  simp [StepOneKind.isReset]

/-- `StepOneKind.advance` is not a reset transition. -/
@[simp] theorem StepOneKind.isReset_advance : StepOneKind.advance.isReset = false := by
  simp [StepOneKind.isReset]

/-- `StepOneKind.resetPenult` is a reset transition. -/
@[simp] theorem StepOneKind.isReset_resetPenult : StepOneKind.resetPenult.isReset = true := by
  rw [StepOneKind.isReset]

/-- `StepOneKind.resetLast` is a reset transition. -/
@[simp] theorem StepOneKind.isReset_resetLast : StepOneKind.resetLast.isReset = true := by
  rw [StepOneKind.isReset]

/-- Deterministic target state of a `StepOneKind` transition from state `p : Fin s` (`hs : 2 ≤ s`),
or `none` if the transition is unavailable from `p`. -/
def stepOneNext {s : ℕ} (hs : 2 ≤ s) (p : Fin s) : StepOneKind → Option (Fin s)
  | .stay => some p
  | .advance => if h : p.1 + 1 < s then some ⟨p.1 + 1, h⟩ else none
  | .resetPenult => if p.1 = s - 2 then some ⟨0, by omega⟩ else none
  | .resetLast => if p.1 = s - 1 then some ⟨0, by omega⟩ else none

/-- Target state of `.stay` from `p`. -/
@[simp] theorem stepOneNext_stay {s : ℕ} (hs : 2 ≤ s) (p : Fin s) :
    stepOneNext hs p .stay = some p := by
  rw [stepOneNext]

/-- Target state of `.advance` from `p`. -/
@[simp] theorem stepOneNext_advance {s : ℕ} (hs : 2 ≤ s) (p : Fin s) :
    stepOneNext hs p .advance = if h : p.1 + 1 < s then some ⟨p.1 + 1, h⟩ else none := by
  rw [stepOneNext]

/-- Target state of `.resetPenult` from `p`. -/
@[simp] theorem stepOneNext_resetPenult {s : ℕ} (hs : 2 ≤ s) (p : Fin s) :
    stepOneNext hs p .resetPenult = if p.1 = s - 2 then some ⟨0, by omega⟩ else none := by
  rw [stepOneNext]

/-- Target state of `.resetLast` from `p`. -/
@[simp] theorem stepOneNext_resetLast {s : ℕ} (hs : 2 ≤ s) (p : Fin s) :
    stepOneNext hs p .resetLast = if p.1 = s - 1 then some ⟨0, by omega⟩ else none := by
  rw [stepOneNext]

/-- Commutative variable weight emitted by transition `k` from state `p` on input letter `a`. -/
noncomputable def stepOneCommWeight (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (a : Fin n) : StepOneKind → StepOneCoeff K n s
  | .stay => MvPolynomial.X (Sum.inl a)
  | .advance => if h : p.1 < s - 1 then MvPolynomial.X (Sum.inr (⟨p.1, h⟩, a)) else 0
  | .resetPenult => MvPolynomial.X (Sum.inr (⟨s - 2, by omega⟩, a))
  | .resetLast => MvPolynomial.X (Sum.inl a)

/-- Commutative weight emitted by `.stay`. -/
@[simp] theorem stepOneCommWeight_stay (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (a : Fin n) :
    stepOneCommWeight K hs p a .stay = MvPolynomial.X (Sum.inl a) := by
  rw [stepOneCommWeight]

/-- Commutative weight emitted by `.advance`. -/
@[simp] theorem stepOneCommWeight_advance (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (a : Fin n) :
    stepOneCommWeight K hs p a .advance =
      if h : p.1 < s - 1 then MvPolynomial.X (Sum.inr (⟨p.1, h⟩, a)) else 0 := by
  rw [stepOneCommWeight]

/-- Commutative weight emitted by `.resetPenult`. -/
@[simp] theorem stepOneCommWeight_resetPenult (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (a : Fin n) :
    stepOneCommWeight K hs p a .resetPenult =
      MvPolynomial.X (Sum.inr (⟨s - 2, by omega⟩, a)) := by
  rw [stepOneCommWeight]

/-- Commutative weight emitted by `.resetLast`. -/
@[simp] theorem stepOneCommWeight_resetLast (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (a : Fin n) :
    stepOneCommWeight K hs p a .resetLast = MvPolynomial.X (Sum.inl a) := by
  rw [stepOneCommWeight]

/-- Full algebra weight `c · ξ_p` emitted by transition `k` from state `p` on letter `a`. -/
noncomputable def stepOneWeight (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (a : Fin n) (k : StepOneKind) : StepOneAlg K n s :=
  stepOneCommWeight K hs p a k • FreeAlgebra.ι (StepOneCoeff K n s) p

/-- The `s`-state Step-1 substitution automaton (`fig1`, `main.tex:450-546`).
Each matrix entry `M_{x_a}[p, q]` sums the transition weights from `p` to `q`; the output entry
is `M[q₀, q_{s-1}]` (`main.tex:545`). -/
noncomputable def stepOneAutomaton (K : Type*) [CommSemiring K] (n s : ℕ) (hs : 2 ≤ s) :
    SubstitutionNFA (Fin s) (Fin n) (StepOneAlg K n s) where
  mat a := Matrix.of fun p q =>
    ∑ k : StepOneKind, if stepOneNext hs p k = some q then stepOneWeight K hs p a k else 0
  start := ⟨0, by omega⟩
  accept := {⟨s - 1, by omega⟩}

/-- Start state of `stepOneAutomaton` is `q₀ = ⟨0, _⟩`. -/
@[simp] theorem stepOneAutomaton_start (K : Type*) [CommSemiring K] (n s : ℕ) (hs : 2 ≤ s) :
    (stepOneAutomaton K n s hs).start = ⟨0, by omega⟩ := by
  rw [stepOneAutomaton]

/-- Accepting set of `stepOneAutomaton` is `{q_{s-1}}`. -/
@[simp] theorem stepOneAutomaton_accept (K : Type*) [CommSemiring K] (n s : ℕ) (hs : 2 ≤ s) :
    (stepOneAutomaton K n s hs).accept = {⟨s - 1, by omega⟩} := by
  rw [stepOneAutomaton]

/-- Run a sequence of transition kinds `ρ` starting from state `p`, returning the final state
(or `none` if some transition is invalid). -/
def stepOneRunState {s : ℕ} (hs : 2 ≤ s) : Fin s → List StepOneKind → Option (Fin s)
  | p, [] => some p
  | p, k :: ks =>
    match stepOneNext hs p k with
    | none => none
    | some p' => stepOneRunState hs p' ks

/-- `stepOneRunState` on the empty path stays at `p`. -/
@[simp] theorem stepOneRunState_nil {s : ℕ} (hs : 2 ≤ s) (p : Fin s) :
    stepOneRunState hs p [] = some p := by
  rw [stepOneRunState]

/-- `stepOneRunState` on a non-empty path `k :: ks`. -/
@[simp] theorem stepOneRunState_cons {s : ℕ} (hs : 2 ≤ s) (p : Fin s) (k : StepOneKind)
    (ks : List StepOneKind) :
    stepOneRunState hs p (k :: ks) =
      match stepOneNext hs p k with
      | none => none
      | some p' => stepOneRunState hs p' ks := by
  rw [stepOneRunState]
  rfl

/-- Commutative monomial `c_m ∈ K[Y ⊔ Z]` accumulated along a transition list `ρ` on word `l`. -/
noncomputable def stepOnePathComm (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s) :
    Fin s → List (Fin n) → List StepOneKind → StepOneCoeff K n s
  | _, [], _ => 1
  | _, _ :: _, [] => 1
  | p, a :: as, k :: ks =>
    match stepOneNext hs p k with
    | none => 0
    | some p' => stepOneCommWeight K hs p a k * stepOnePathComm K hs p' as ks

/-- `stepOnePathComm` on an empty word is `1`. -/
@[simp] theorem stepOnePathComm_nil_left (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (ρ : List StepOneKind) :
    stepOnePathComm K hs p ([] : List (Fin n)) ρ = 1 := by
  rw [stepOnePathComm]

/-- `stepOnePathComm` on `a :: as` and `k :: ks`. -/
@[simp] theorem stepOnePathComm_cons_cons (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (a : Fin n) (as : List (Fin n)) (k : StepOneKind) (ks : List StepOneKind) :
    stepOnePathComm K hs p (a :: as) (k :: ks) =
      match stepOneNext hs p k with
      | none => 0
      | some p' => stepOneCommWeight K hs p a k * stepOnePathComm K hs p' as ks := by
  rw [stepOnePathComm]
  rfl

/-- Non-commutative `ξ`-word emitted along a transition list `ρ` from state `p`. -/
def stepOnePathXi {s : ℕ} (hs : 2 ≤ s) : Fin s → List StepOneKind → FreeMonoid (Fin s)
  | _, [] => 1
  | p, k :: ks =>
    match stepOneNext hs p k with
    | none => 1
    | some p' => FreeMonoid.of p * stepOnePathXi hs p' ks

/-- `stepOnePathXi` on the empty path is `1`. -/
@[simp] theorem stepOnePathXi_nil {s : ℕ} (hs : 2 ≤ s) (p : Fin s) :
    stepOnePathXi hs p [] = 1 := by
  rw [stepOnePathXi]

/-- `stepOnePathXi` on a non-empty path `k :: ks`. -/
@[simp] theorem stepOnePathXi_cons {s : ℕ} (hs : 2 ≤ s) (p : Fin s) (k : StepOneKind)
    (ks : List StepOneKind) :
    stepOnePathXi hs p (k :: ks) =
      match stepOneNext hs p k with
      | none => 1
      | some p' => FreeMonoid.of p * stepOnePathXi hs p' ks := by
  rw [stepOnePathXi]
  rfl

/-- Full monomial `m_ρ = c_m · ξ(ρ)` emitted by path `ρ` from `p` on word `l`. -/
noncomputable def stepOnePathMonomial (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (l : List (Fin n)) (ρ : List StepOneKind) : StepOneAlg K n s :=
  stepOnePathComm K hs p l ρ •
    FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s)) (stepOnePathXi hs p ρ)

/-- Explicit formula for `stepOnePathMonomial`. -/
theorem stepOnePathMonomial_eq (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p : Fin s) (l : List (Fin n)) (ρ : List StepOneKind) :
    stepOnePathMonomial K hs p l ρ =
      stepOnePathComm K hs p l ρ •
        FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s)) (stepOnePathXi hs p ρ) := by
  rw [stepOnePathMonomial]

/-- `stepOneRunState` on an appended transition list. -/
theorem stepOneRunState_append {s : ℕ} (hs : 2 ≤ s) (p : Fin s) (ρ₁ ρ₂ : List StepOneKind) :
    stepOneRunState hs p (ρ₁ ++ ρ₂) =
      match stepOneRunState hs p ρ₁ with
      | none => none
      | some mid => stepOneRunState hs mid ρ₂ := by
  induction ρ₁ generalizing p with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, stepOneRunState]
    cases stepOneNext hs p k with
    | none => rfl
    | some p' => exact ih p'

/-- `stepOnePathComm` multiplies across aligned list appends. -/
theorem stepOnePathComm_append {K : Type*} [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p mid : Fin s) (l₁ l₂ : List (Fin n)) (ρ₁ ρ₂ : List StepOneKind)
    (hlen : l₁.length = ρ₁.length) (hrun : stepOneRunState hs p ρ₁ = some mid) :
    stepOnePathComm K hs p (l₁ ++ l₂) (ρ₁ ++ ρ₂) =
      stepOnePathComm K hs p l₁ ρ₁ * stepOnePathComm K hs mid l₂ ρ₂ := by
  induction l₁ generalizing p ρ₁ with
  | nil =>
    cases ρ₁ with
    | nil =>
      simp only [stepOneRunState, Option.some.injEq] at hrun
      subst hrun
      simp [stepOnePathComm]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ρ₁ with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [stepOneRunState] at hrun
      cases hst : stepOneNext hs p k with
      | none => simp [hst] at hrun
      | some p' =>
        rw [hst] at hrun
        simp only [List.cons_append, stepOnePathComm, hst]
        rw [ih p' ks hlen hrun, mul_assoc]

/-- `stepOnePathXi` concatenates across transition-list appends. -/
theorem stepOnePathXi_append {s : ℕ} (hs : 2 ≤ s) (p mid : Fin s)
    (ρ₁ ρ₂ : List StepOneKind) (hrun : stepOneRunState hs p ρ₁ = some mid) :
    stepOnePathXi hs p (ρ₁ ++ ρ₂) = stepOnePathXi hs p ρ₁ * stepOnePathXi hs mid ρ₂ := by
  induction ρ₁ generalizing p with
  | nil =>
    simp only [stepOneRunState, Option.some.injEq] at hrun
    subst hrun
    simp [stepOnePathXi]
  | cons k ks ih =>
    simp only [stepOneRunState] at hrun
    cases hst : stepOneNext hs p k with
    | none => simp [hst] at hrun
    | some p' =>
      rw [hst] at hrun
      simp only [List.cons_append, stepOnePathXi, hst]
      rw [ih p' hrun, mul_assoc]

/-- `stepOnePathMonomial` multiplies across aligned appends. -/
theorem stepOnePathMonomial_append {K : Type*} [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (p mid : Fin s) (l₁ l₂ : List (Fin n)) (ρ₁ ρ₂ : List StepOneKind)
    (hlen : l₁.length = ρ₁.length) (hrun : stepOneRunState hs p ρ₁ = some mid) :
    stepOnePathMonomial K hs p (l₁ ++ l₂) (ρ₁ ++ ρ₂) =
      stepOnePathMonomial K hs p l₁ ρ₁ * stepOnePathMonomial K hs mid l₂ ρ₂ := by
  simp only [stepOnePathMonomial]
  rw [stepOnePathComm_append hs p mid l₁ l₂ ρ₁ ρ₂ hlen hrun,
    stepOnePathXi_append hs p mid ρ₁ ρ₂ hrun, map_mul, smul_mul_smul_comm]

/-- Path-sum expansion of `(stepOneAutomaton K n s hs).evalWord` (`main.tex:561`):
`M_m[p, q] = ∑_{ρ : p ⇝^m q} m_ρ`. -/
theorem stepOneAutomaton_evalWord {K : Type*} [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (l : List (Fin n)) (p q : Fin s) :
    (stepOneAutomaton K n s hs).evalWord (FreeMonoid.ofList l) p q =
      ∑ ρ : Fin l.length → StepOneKind,
        if stepOneRunState hs p (List.ofFn ρ) = some q then
          stepOnePathMonomial K hs p l (List.ofFn ρ)
        else 0 := by
  induction l generalizing p with
  | nil =>
    rw [FreeMonoid.ofList_nil, SubstitutionNFA.evalWord_one]
    have huniq : (Finset.univ : Finset (Fin 0 → StepOneKind)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    rw [huniq, Finset.sum_singleton]
    simp only [List.length_nil, List.ofFn_zero, stepOneRunState, Option.some.injEq,
      stepOnePathMonomial, stepOnePathComm, stepOnePathXi, map_one, one_smul, Matrix.one_apply]
  | cons a as ih =>
    rw [FreeMonoid.ofList_cons, SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of,
      Matrix.mul_apply]
    have hmat_eq : ∀ t : Fin s, (stepOneAutomaton K n s hs).mat a p t =
        ∑ k : StepOneKind, if stepOneNext hs p k = some t then stepOneWeight K hs p a k else 0 :=
      fun _ => rfl
    simp_rw [hmat_eq, ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsplit : ∀ k : StepOneKind,
        ∑ t : Fin s,
          (if stepOneNext hs p k = some t then stepOneWeight K hs p a k else 0) *
            ∑ ρ' : Fin as.length → StepOneKind,
              (if stepOneRunState hs t (List.ofFn ρ') = some q then
                stepOnePathMonomial K hs t as (List.ofFn ρ') else 0) =
        ∑ ρ' : Fin as.length → StepOneKind,
          if stepOneRunState hs p (k :: List.ofFn ρ') = some q then
            stepOnePathMonomial K hs p (a :: as) (k :: List.ofFn ρ')
          else 0 := by
      intro k
      cases hst : stepOneNext hs p k with
      | none =>
        simp [stepOneRunState, hst]
      | some p' =>
        have heq : ∀ t : Fin s,
            (if some p' = some t then stepOneWeight K hs p a k else 0) *
              ∑ ρ' : Fin as.length → StepOneKind,
                (if stepOneRunState hs t (List.ofFn ρ') = some q then
                  stepOnePathMonomial K hs t as (List.ofFn ρ') else 0) =
            if t = p' then stepOneWeight K hs p a k *
              ∑ ρ' : Fin as.length → StepOneKind,
                (if stepOneRunState hs t (List.ofFn ρ') = some q then
                  stepOnePathMonomial K hs t as (List.ofFn ρ') else 0)
            else 0 := by
          intro t
          by_cases ht : t = p'
          · subst ht; simp
          · have hne : some p' ≠ some t := fun h => ht (Option.some.inj h).symm
            simp [ht, hne]
        rw [Finset.sum_congr rfl fun t _ => heq t]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ' _ => ?_
        simp only [stepOneRunState, hst]
        split_ifs with hrun
        · simp only [stepOneWeight, stepOnePathMonomial, stepOnePathComm, stepOnePathXi, hst,
            map_mul, FreeMonoid.lift_eval_of, smul_mul_smul_comm]
        · simp
    simp_rw [hsplit]
    let e : (StepOneKind × (Fin as.length → StepOneKind)) ≃ (Fin (a :: as).length → StepOneKind) :=
      { toFun := fun ⟨k, ρ'⟩ => Fin.cons k ρ'
        invFun := fun ρ => (ρ 0, fun i => ρ i.succ)
        left_inv := fun ⟨k, ρ'⟩ => by ext <;> simp
        right_inv := fun ρ => by funext i; cases i using Fin.cases <;> simp }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨k, ρ'⟩ => ?_
    simp [e, List.ofFn_succ]

/-! ### Part 2: `ξ`-pattern decomposition (Proposition `m-rho-form`, Claims `obs-good/bad-mon`) -/

/-- Split a transition list `ρ` into reset-delimited blocks: every `isReset = true` step ends the
current block and starts a new block. -/
def splitByReset : List StepOneKind → List (List StepOneKind)
  | [] => []
  | k :: ks =>
    if k.isReset then
      [k] :: splitByReset ks
    else
      match splitByReset ks with
      | [] => [[k]]
      | b :: bs => (k :: b) :: bs

/-- `splitByReset` on the empty path is `[]`. -/
@[simp] theorem splitByReset_nil : splitByReset [] = [] := by
  rw [splitByReset]

/-- `splitByReset` on a non-empty path `k :: ks`. -/
theorem splitByReset_cons (k : StepOneKind) (ks : List StepOneKind) :
    splitByReset (k :: ks) =
      if k.isReset then [k] :: splitByReset ks
      else match splitByReset ks with
        | [] => [[k]]
        | b :: bs => (k :: b) :: bs := by
  rw [splitByReset]
  rfl

/-- Concatenating `splitByReset ρ` recovers `ρ`. -/
theorem flatten_splitByReset (ρ : List StepOneKind) : (splitByReset ρ).flatten = ρ := by
  induction ρ with
  | nil => rfl
  | cons k ks ih =>
    simp only [splitByReset]
    split_ifs with hr
    · simp [ih]
    · cases hsp : splitByReset ks with
      | nil =>
        rw [hsp] at ih
        simp only [List.flatten_nil] at ih
        subst ih
        simp
      | cons b bs =>
        rw [hsp] at ih
        simp [← ih]

/-- Every block returned by `splitByReset` is nonempty. -/
theorem splitByReset_ne_nil {ρ : List StepOneKind} {b : List StepOneKind}
    (hb : b ∈ splitByReset ρ) : b ≠ [] := by
  induction ρ generalizing b with
  | nil => simp [splitByReset] at hb
  | cons k ks ih =>
    simp only [splitByReset] at hb
    split_ifs at hb with hr
    · rcases List.mem_cons.mp hb with rfl | hmem
      · simp
      · exact ih hmem
    · cases hsp : splitByReset ks with
      | nil =>
        rw [hsp] at hb
        simp only [List.mem_singleton] at hb
        subst hb
        simp
      | cons b' bs =>
        rw [hsp] at hb
        rcases List.mem_cons.mp hb with rfl | hmem
        · simp
        · exact ih (hsp ▸ List.mem_cons_of_mem b' hmem)

/-- Splitting `List.finRange s` around `p : Fin s`. -/
private theorem finRange_split {s : ℕ} (p : Fin s) :
    List.finRange s =
      (List.finRange s).take p.1 ++ (p :: (List.finRange s).drop (p.1 + 1)) := by
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  simp only [List.length_finRange] at h1
  by_cases hi : i < p.1
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_take, List.length_finRange, Nat.min_eq_left (le_of_lt p.2)]
    by_cases hie : i = p.1
    · subst hie; simp
    · obtain ⟨d, hd⟩ : ∃ d, i - p.1 = d + 1 := ⟨i - p.1 - 1, by omega⟩
      simp only [hd, List.getElem_cons_succ, List.getElem_drop, List.getElem_finRange]
      ext
      simp only [Fin.val_cast]
      omega

/-- Helper: adding `1` at `p` to an exponent vector adds `1` to the total sum. -/
private theorem sum_update_succ {s : ℕ} (p : Fin s) (e' : Fin s → ℕ) :
    (∑ r : Fin s, if r = p then e' r + 1 else e' r) = (∑ r : Fin s, e' r) + 1 := by
  have hadd : ∀ r : Fin s,
      (if r = p then e' r + 1 else e' r) = e' r + (if r = p then 1 else 0) := by
    intro r; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun r _ => hadd r, Finset.sum_add_distrib]
  simp

/-- A non-reset block starting at state `p` and ending at `q` via `stepOneRunState` visits states
in non-decreasing order, stepping by at most `1` at each step. -/
private theorem noReset_xi_eq_orderedWord {s : ℕ} (hs : 2 ≤ s) (p q : Fin s)
    (b : List StepOneKind)
    (hno : ∀ k ∈ b, k.isReset = false)
    (hrun : stepOneRunState hs p b = some q) :
    p.1 ≤ q.1 ∧
    ∃ e : Fin s → ℕ,
      stepOnePathXi hs p b = orderedWord e ∧
      (∀ r : Fin s, r.1 < p.1 → e r = 0) ∧
      (∀ r : Fin s, q.1 < r.1 → e r = 0) ∧
      (∀ r : Fin s, p.1 ≤ r.1 → r.1 < q.1 → 0 < e r) ∧
      (∑ r : Fin s, e r = b.length) := by
  induction b generalizing p with
  | nil =>
    simp only [stepOneRunState, Option.some.injEq] at hrun
    subst hrun
    refine ⟨le_rfl, fun _ => 0, ?_, fun _ _ => rfl, fun _ _ => rfl, fun r h1 h2 => by omega,
      by simp⟩
    rw [stepOnePathXi, orderedWord_eq_prod]
    simp [List.ofFn_const]
  | cons k ks ih =>
    have hk_nr : k.isReset = false := hno k (by simp)
    have hks_nr : ∀ k' ∈ ks, k'.isReset = false := fun k' hk' => hno k' (List.mem_cons_of_mem k hk')
    simp only [stepOneRunState] at hrun
    cases hst : stepOneNext hs p k with
    | none => simp [hst] at hrun
    | some p' =>
      rw [hst] at hrun
      obtain ⟨hpq, e', hxi', hlt', hgt', hpos', hsum'⟩ := ih p' hks_nr hrun
      have hinc : p' = p ∨ (p'.1 = p.1 + 1) := by
        cases k with
        | stay =>
          simp only [stepOneNext, Option.some.injEq] at hst
          exact Or.inl hst.symm
        | advance =>
          simp only [stepOneNext] at hst
          split_ifs at hst with hlt
          · injection hst with h
            exact Or.inr (by rw [← h])
        | resetPenult => simp [StepOneKind.isReset] at hk_nr
        | resetLast => simp [StepOneKind.isReset] at hk_nr
      have hp_le_q : p.1 ≤ q.1 := by rcases hinc with rfl | h1 <;> omega
      let e : Fin s → ℕ := fun r => if r = p then e' r + 1 else e' r
      have hord : FreeMonoid.of p * orderedWord e' = orderedWord e := by
        have htake_e' : ∀ r ∈ (List.finRange s).take p.1, e' r = 0 := by
          intro r hr
          rw [List.mem_iff_getElem] at hr
          obtain ⟨i, hi, rfl⟩ := hr
          simp only [List.length_take, List.length_finRange,
            Nat.min_eq_left (le_of_lt p.2)] at hi
          simp only [List.getElem_take, List.getElem_finRange]
          refine hlt' _ ?_
          rcases hinc with rfl | h1 <;> dsimp <;> omega
        have htake_e : ∀ r ∈ (List.finRange s).take p.1, e r = 0 := by
          intro r hr
          have hlt_r : r.1 < p.1 := by
            rw [List.mem_iff_getElem] at hr
            obtain ⟨i, hi, rfl⟩ := hr
            simp only [List.length_take, List.length_finRange,
              Nat.min_eq_left (le_of_lt p.2)] at hi
            simpa using hi
          have hne : r ≠ p := fun h => by subst h; omega
          simp [e, hne, htake_e' r hr]
        have hdrop_eq : ∀ r ∈ (List.finRange s).drop (p.1 + 1), e r = e' r := by
          intro r hr
          rw [List.mem_iff_getElem] at hr
          obtain ⟨i, hi, rfl⟩ := hr
          simp only [List.length_drop, List.length_finRange] at hi
          simp only [List.getElem_drop, List.getElem_finRange]
          have hne : (⟨p.1 + 1 + i, by omega⟩ : Fin s) ≠ p := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [e, hne]
        have hprod_one_take : ∀ (f : Fin s → ℕ),
            (∀ r ∈ (List.finRange s).take p.1, f r = 0) →
            (((List.finRange s).take p.1).map fun r => (FreeMonoid.of r) ^ (f r)).prod = 1 := by
          intro f hf
          refine List.prod_eq_one fun y hy => ?_
          rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
          rw [hf r hr, pow_zero]
        have hofFn : ∀ f : Fin s → ℕ,
            orderedWord f = ((List.finRange s).map fun r => (FreeMonoid.of r) ^ (f r)).prod := by
          intro f
          rw [orderedWord_eq_prod]
          congr 1
          exact List.ext_getElem (by simp) fun i _ _ => by simp
        rw [hofFn e', hofFn e, finRange_split p]
        simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
          hprod_one_take e' htake_e', hprod_one_take e htake_e, one_mul]
        have hdrop_map :
            ((List.finRange s).drop (p.1 + 1)).map (fun r => (FreeMonoid.of r) ^ (e r)) =
            ((List.finRange s).drop (p.1 + 1)).map (fun r => (FreeMonoid.of r) ^ (e' r)) :=
          List.map_congr_left fun r hr => by rw [hdrop_eq r hr]
        rw [hdrop_map, ← mul_assoc, ← pow_succ']
        simp [e]
      refine ⟨hp_le_q, e, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stepOnePathXi, hst, hxi', hord]
      · intro r hr
        have hne : r ≠ p := fun h => by subst h; omega
        simp only [e, hne, ↓reduceIte]
        exact hlt' r (by rcases hinc with rfl | h1 <;> omega)
      · intro r hr
        have hne : r ≠ p := fun h => by subst h; omega
        simp only [e, hne, ↓reduceIte]
        exact hgt' r hr
      · intro r h1 h2
        by_cases hrp : r = p
        · simp [e, hrp]
        · simp only [e, hrp, ↓reduceIte]
          exact hpos' r (by rcases hinc with rfl | hinc1 <;> omega) h2
      · simp only [e, List.length_cons]
        rw [sum_update_succ p e', hsum']

/-- A single reset-terminated block `b` (or final accepting block ending at `q_{s-1}` with no
resets) starting from `q₀` emits a `XiPattern` whose exponent sum equals `b.length`. -/
theorem block_xi_eq_xiPattern {s : ℕ} (hs : 2 ≤ s) (b : List StepOneKind)
    (hinit : ∀ k ∈ b.dropLast, k.isReset = false)
    (hrun : (∃ hne : b ≠ [], (b.getLast hne).isReset = true ∧
        stepOneRunState hs ⟨0, by omega⟩ b = some ⟨0, by omega⟩) ∨
      (∀ k ∈ b, k.isReset = false) ∧
        stepOneRunState hs ⟨0, by omega⟩ b = some ⟨s - 1, by omega⟩) :
    ∃ pat : XiPattern s,
      stepOnePathXi hs ⟨0, by omega⟩ b = pat.toWord ∧
      (∑ r : Fin s, pat.exp r) = b.length := by
  rcases hrun with ⟨hne, hlast_r, hrun0⟩ | ⟨hno, hrun_end⟩
  · have hsplit : b = b.dropLast ++ [b.getLast hne] := (List.dropLast_append_getLast hne).symm
    rw [hsplit, stepOneRunState_append] at hrun0
    cases hmid : stepOneRunState hs ⟨0, by omega⟩ b.dropLast with
    | none => simp [hmid] at hrun0
    | some p =>
      rw [hmid] at hrun0
      simp only [stepOneRunState] at hrun0
      cases hst : stepOneNext hs p (b.getLast hne) with
      | none => simp [hst] at hrun0
      | some p0 =>
        obtain ⟨_, e', hxi', _, hgt', hpos', hsum'⟩ :=
          noReset_xi_eq_orderedWord hs ⟨0, by omega⟩ p b.dropLast hinit hmid
        have hp_cases : (p.1 = s - 2 ∧ b.getLast hne = .resetPenult) ∨
            (p.1 = s - 1 ∧ b.getLast hne = .resetLast) := by
          cases hlast_k : b.getLast hne with
          | stay => simp [hlast_k, StepOneKind.isReset] at hlast_r
          | advance => simp [hlast_k, StepOneKind.isReset] at hlast_r
          | resetPenult =>
            rw [hlast_k] at hst
            simp only [stepOneNext] at hst
            split_ifs at hst with hp2
            exact Or.inl ⟨hp2, rfl⟩
          | resetLast =>
            rw [hlast_k] at hst
            simp only [stepOneNext] at hst
            split_ifs at hst with hp1
            exact Or.inr ⟨hp1, rfl⟩
        let e : Fin s → ℕ := fun r => if r = p then e' r + 1 else e' r
        have hpos_all : ∀ r : Fin s, r.1 + 1 < s → 0 < e r := by
          intro r hr
          rcases hp_cases with ⟨hp2, _⟩ | ⟨hp1, _⟩
          · by_cases hrp : r = p
            · simp [e, hrp]
            · simp only [e, hrp, ↓reduceIte]
              exact hpos' r (Nat.zero_le _) (by omega)
          · by_cases hrp : r = p
            · simp [e, hrp]
            · simp only [e, hrp, ↓reduceIte]
              exact hpos' r (Nat.zero_le _) (by omega)
        have hxi_full : stepOnePathXi hs ⟨0, by omega⟩ b = orderedWord e := by
          rw [hsplit, stepOnePathXi_append hs ⟨0, by omega⟩ p _ _ hmid, hxi']
          simp only [stepOnePathXi, hst, mul_one]
          have hofFn : ∀ f : Fin s → ℕ,
              orderedWord f = ((List.finRange s).map fun r => (FreeMonoid.of r) ^ (f r)).prod := by
            intro f; rw [orderedWord_eq_prod]; congr 1
            exact List.ext_getElem (by simp) fun i _ _ => by simp
          have hdrop_one : ∀ f : Fin s → ℕ, (∀ r : Fin s, p.1 < r.1 → f r = 0) →
              (((List.finRange s).drop (p.1 + 1)).map fun r => (FreeMonoid.of r) ^ (f r)).prod =
                1 := by
            intro f hf
            refine List.prod_eq_one fun y hy => ?_
            rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
            rw [List.mem_iff_getElem] at hr
            obtain ⟨i, hi, rfl⟩ := hr
            simp only [List.length_drop, List.length_finRange] at hi
            simp only [List.getElem_drop, List.getElem_finRange]
            rw [hf _ (by dsimp; omega), pow_zero]
          have htake_eq :
              ((List.finRange s).take p.1).map (fun r => (FreeMonoid.of r) ^ (e r)) =
              ((List.finRange s).take p.1).map (fun r => (FreeMonoid.of r) ^ (e' r)) := by
            refine List.map_congr_left fun r hr => ?_
            rw [List.mem_iff_getElem] at hr
            obtain ⟨i, hi, rfl⟩ := hr
            simp only [List.length_take, List.length_finRange,
              Nat.min_eq_left (le_of_lt p.2)] at hi
            simp only [List.getElem_take, List.getElem_finRange]
            have hne' : (⟨i, by omega⟩ : Fin s) ≠ p := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [e, hne']
          have hdrop_e : ∀ r : Fin s, p.1 < r.1 → e r = 0 := by
            intro r hr
            have hne' : r ≠ p := fun h => by subst h; omega
            simp [e, hne', hgt' r hr]
          rw [hofFn e', hofFn e, finRange_split p]
          simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
            hdrop_one e' hgt', hdrop_one e hdrop_e, mul_one, htake_eq, mul_assoc, ← pow_succ]
          simp [e]
        refine ⟨⟨e, hpos_all⟩, by rw [XiPattern.toWord_eq]; exact hxi_full, ?_⟩
        simp only [e]
        rw [sum_update_succ p e', hsum', List.length_dropLast]
        have hbpos : 0 < b.length := List.length_pos_of_ne_nil hne
        omega
  · obtain ⟨_, e, hxi, _, _, hpos, hsum⟩ :=
      noReset_xi_eq_orderedWord hs ⟨0, by omega⟩ ⟨s - 1, by omega⟩ b hno hrun_end
    refine ⟨⟨e, fun r hr => hpos r (Nat.zero_le _) (by dsimp; omega)⟩,
      by rw [XiPattern.toWord_eq]; exact hxi, hsum⟩

/-- Every accepting path `ρ` from `q₀` to `q_{s-1}` decomposes via `splitByReset ρ` into a
nonempty list of `XiPattern`s whose total exponents match the block lengths of `splitByReset ρ`. -/
theorem splitByReset_xiPatterns {s : ℕ} (hs : 2 ≤ s) (ρ : List StepOneKind)
    (hrun : stepOneRunState hs ⟨0, by omega⟩ ρ = some ⟨s - 1, by omega⟩) :
    ∃ pats : List (XiPattern s),
      0 < pats.length ∧
      stepOnePathXi hs ⟨0, by omega⟩ ρ = (pats.map XiPattern.toWord).prod ∧
      pats.map (fun pat => ∑ r : Fin s, pat.exp r) = (splitByReset ρ).map List.length := by
  have hgen : ∀ (bs : List (List StepOneKind)),
      (∀ b ∈ bs, b ≠ []) →
      (∀ (i : ℕ) (hi : i < bs.length),
        (∀ k ∈ bs[i].dropLast, k.isReset = false) ∧
        (i + 1 < bs.length → ∃ hne : bs[i] ≠ [], (bs[i].getLast hne).isReset = true) ∧
        (i + 1 = bs.length → ∀ k ∈ bs[i], k.isReset = false)) →
      stepOneRunState hs ⟨0, by omega⟩ bs.flatten = some ⟨s - 1, by omega⟩ →
      ∃ pats : List (XiPattern s),
        0 < pats.length ∧
        stepOnePathXi hs ⟨0, by omega⟩ bs.flatten = (pats.map XiPattern.toWord).prod ∧
        pats.map (fun pat => ∑ r : Fin s, pat.exp r) = bs.map List.length := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ h0
      simp only [List.flatten_nil, stepOneRunState, Option.some.injEq] at h0
      have := congrArg Fin.val h0
      dsimp at this
      omega
    | cons b bs' ih =>
      intro hne hall hrun_f
      rw [List.flatten_cons, stepOneRunState_append] at hrun_f
      cases bs' with
      | nil =>
        have h0 := hall 0 (by simp)
        simp only [List.length_singleton, List.getElem_cons_zero, Nat.lt_irrefl,
          IsEmpty.forall_iff, true_and, forall_const] at h0
        simp only [List.flatten_nil] at hrun_f ⊢
        cases hmid : stepOneRunState hs ⟨0, by omega⟩ b with
        | none => simp [hmid] at hrun_f
        | some q =>
          rw [hmid] at hrun_f
          simp only [stepOneRunState, Option.some.injEq] at hrun_f
          subst hrun_f
          obtain ⟨pat, hpat_xi, hpat_sum⟩ :=
            block_xi_eq_xiPattern hs b h0.1 (Or.inr ⟨h0.2, hmid⟩)
          refine ⟨[pat], Nat.zero_lt_one, by simpa using hpat_xi, by simp [hpat_sum]⟩
      | cons b2 bs2 =>
        have h0 := hall 0 (by simp)
        simp only [List.getElem_cons_zero, List.length_cons] at h0
        obtain ⟨hb_ne, hlast_r⟩ := h0.2.1 (by omega)
        cases hmid : stepOneRunState hs ⟨0, by omega⟩ b with
        | none => simp [hmid] at hrun_f
        | some q =>
          rw [hmid] at hrun_f
          have hq0 : q = ⟨0, by omega⟩ := by
            have hsp : b = b.dropLast ++ [b.getLast hb_ne] :=
              (List.dropLast_append_getLast hb_ne).symm
            rw [hsp, stepOneRunState_append] at hmid
            cases hpre : stepOneRunState hs ⟨0, by omega⟩ b.dropLast with
            | none => simp [hpre] at hmid
            | some p =>
              rw [hpre] at hmid
              simp only [stepOneRunState] at hmid
              cases hkl : b.getLast hb_ne with
              | stay => simp [hkl, StepOneKind.isReset] at hlast_r
              | advance => simp [hkl, StepOneKind.isReset] at hlast_r
              | resetPenult =>
                rw [hkl] at hmid; simp only [stepOneNext] at hmid
                split_ifs at hmid; injection hmid with h; exact h.symm
              | resetLast =>
                rw [hkl] at hmid; simp only [stepOneNext] at hmid
                split_ifs at hmid; injection hmid with h; exact h.symm
          subst hq0
          obtain ⟨pat, hpat_xi, hpat_sum⟩ :=
            block_xi_eq_xiPattern hs b h0.1 (Or.inl ⟨hb_ne, hlast_r, hmid⟩)
          obtain ⟨pats', _, hxi', hmap'⟩ := ih
            (fun x hx => hne x (List.mem_cons_of_mem b hx))
            (fun i hi => by
              have hi' := hall (i + 1) (by simp at hi ⊢; omega)
              simpa using hi')
            hrun_f
          refine ⟨pat :: pats', by simp, ?_, by simp [hpat_sum, hmap']⟩
          rw [List.flatten_cons, stepOnePathXi_append hs ⟨0, by omega⟩ ⟨0, by omega⟩ _ _ hmid,
            hpat_xi, hxi', List.map_cons, List.prod_cons]
  have hlast_not_reset : ∀ (k : StepOneKind),
      (∃ p : Fin s, stepOneNext hs p k = some ⟨s - 1, by omega⟩) → k.isReset = false := by
    intro k ⟨p, hk⟩
    cases k with
    | stay => rfl
    | advance => rfl
    | resetPenult =>
      simp only [stepOneNext] at hk
      split_ifs at hk
      injection hk with h; have := congrArg Fin.val h; dsimp at this; omega
    | resetLast =>
      simp only [stepOneNext] at hk
      split_ifs at hk
      injection hk with h; have := congrArg Fin.val h; dsimp at this; omega
  have hprops : ∀ (ρ' : List StepOneKind),
      (∀ b ∈ splitByReset ρ', b ≠ []) ∧
      (∀ (i : ℕ) (hi : i < (splitByReset ρ').length),
        (∀ k ∈ (splitByReset ρ')[i].dropLast, k.isReset = false) ∧
        (i + 1 < (splitByReset ρ').length →
          ∃ hne : (splitByReset ρ')[i] ≠ [], ((splitByReset ρ')[i].getLast hne).isReset = true) ∧
        (i + 1 = (splitByReset ρ').length →
          (∀ hne : ρ' ≠ [], (ρ'.getLast hne).isReset = false) →
          ∀ k ∈ (splitByReset ρ')[i], k.isReset = false)) := by
    intro ρ'
    refine ⟨fun b hb => splitByReset_ne_nil hb, ?_⟩
    induction ρ' with
    | nil => intro i hi; simp [splitByReset] at hi
    | cons k ks ih =>
      by_cases hkr : k.isReset = true
      · intro i hi
        simp only [splitByReset, hkr, ↓reduceIte] at hi ⊢
        cases i with
        | zero =>
          refine ⟨by simp, fun _ => ⟨by simp, by simpa using hkr⟩, fun heq hlast => ?_⟩
          have hks_nil : splitByReset ks = [] := by
            simp only [List.length_cons, Nat.add_right_cancel_iff] at heq
            exact List.eq_nil_of_length_eq_zero heq.symm
          have hks_e : ks = [] := by
            have := flatten_splitByReset ks
            rw [hks_nil] at this
            simpa using this.symm
          subst hks_e
          have hfalse := hlast (by simp)
          simp [hkr] at hfalse
        | succ j =>
          have hj : j < (splitByReset ks).length := by simpa using hi
          obtain ⟨h1, h2, h3⟩ := ih j hj
          refine ⟨by simpa using h1, fun hlt => by simpa using h2 (by simpa using hlt),
            fun heq hlast => ?_⟩
          have hks_ne : ks ≠ [] := by
            intro h0; subst h0; simp [splitByReset] at hj
          have hlast_ks : ∀ h : ks ≠ [], (ks.getLast h).isReset = false := fun _ => by
            have := hlast (by simp)
            rwa [List.getLast_cons hks_ne] at this
          simpa using h3 (by simpa using heq) hlast_ks
      · have hkr_f : k.isReset = false := Bool.eq_false_iff.mpr hkr
        cases hsp : splitByReset ks with
        | nil =>
          intro i hi
          have hsp_eq : splitByReset (k :: ks) = [[k]] := by simp [splitByReset, hkr, hsp]
          simp only [hsp_eq] at hi ⊢
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          refine ⟨by simp, fun hlt => by simp at hlt, fun _ _ x hx => ?_⟩
          simp only [List.getElem_cons_zero, List.mem_singleton] at hx
          exact hx ▸ hkr_f
        | cons b bs =>
          intro i hi
          have hsp_eq : splitByReset (k :: ks) = (k :: b) :: bs := by simp [splitByReset, hkr, hsp]
          simp only [hsp_eq] at hi ⊢
          cases i with
          | zero =>
            have h0 := ih 0 (by rw [hsp]; simp)
            simp only [hsp, List.getElem_cons_zero, List.length_cons] at h0
            have hb_ne : b ≠ [] := splitByReset_ne_nil (hsp ▸ List.mem_cons_self)
            refine ⟨?_, fun hlt => ?_, fun heq hlast x hx => ?_⟩
            · intro x hx
              simp only [List.getElem_cons_zero] at hx
              rw [List.dropLast_cons_of_ne_nil hb_ne] at hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact hkr_f
              · exact h0.1 x hmem
            · obtain ⟨_, hl⟩ := h0.2.1 (by simpa using hlt)
              refine ⟨by simp, ?_⟩
              simp only [List.getElem_cons_zero]
              rw [List.getLast_cons hb_ne]
              exact hl
            · simp only [List.getElem_cons_zero] at hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact hkr_f
              · have hks_ne : ks ≠ [] := by
                  intro h0'; subst h0'; simp [splitByReset] at hsp
                have hlast_ks : ∀ h : ks ≠ [], (ks.getLast h).isReset = false := fun _ => by
                  have := hlast (by simp)
                  rwa [List.getLast_cons hks_ne] at this
                exact h0.2.2 (by simpa using heq) hlast_ks x hmem
          | succ j =>
            have hj := ih (j + 1) (by rw [hsp]; simpa using hi)
            simp only [hsp, List.getElem_cons_succ, List.length_cons] at hj ⊢
            refine ⟨hj.1, fun hlt => hj.2.1 (by omega), fun heq hlast => ?_⟩
            have hks_ne : ks ≠ [] := by
              intro h0'; subst h0'; simp [splitByReset] at hsp
            have hlast_ks : ∀ h : ks ≠ [], (ks.getLast h).isReset = false := fun _ => by
              have := hlast (by simp)
              rwa [List.getLast_cons hks_ne] at this
            exact hj.2.2 (by omega) hlast_ks
  have hρ_last : ∀ hne : ρ ≠ [], (ρ.getLast hne).isReset = false := by
    intro hne
    have hsp : ρ = ρ.dropLast ++ [ρ.getLast hne] := (List.dropLast_append_getLast hne).symm
    rw [hsp, stepOneRunState_append] at hrun
    cases hmid : stepOneRunState hs ⟨0, by omega⟩ ρ.dropLast with
    | none => simp [hmid] at hrun
    | some p =>
      rw [hmid] at hrun
      simp only [stepOneRunState] at hrun
      cases hst : stepOneNext hs p (ρ.getLast hne) with
      | none => simp [hst] at hrun
      | some q =>
        rw [hst] at hrun
        simp only [Option.some.injEq] at hrun
        subst hrun
        exact hlast_not_reset _ ⟨p, hst⟩
  obtain ⟨hne_b, hblock⟩ := hprops ρ
  have hrun_flat : stepOneRunState hs ⟨0, by omega⟩ (splitByReset ρ).flatten =
      some ⟨s - 1, by omega⟩ := by rwa [flatten_splitByReset]
  have hres := hgen (splitByReset ρ) hne_b
    (fun i hi => ⟨(hblock i hi).1, (hblock i hi).2.1, fun heq => (hblock i hi).2.2 heq hρ_last⟩)
    hrun_flat
  rwa [flatten_splitByReset] at hres

/-- **Proposition `m-rho-form`** (`main.tex:569-573`): every accepting path `ρ` from `q₀` to
`q_{s-1}` of the Step-1 automaton on a monomial `m` produces a transformed monomial
`m_ρ = c_m · m'₁ · ⋯ · m'_N` where `N ≥ 1`, `c_m ∈ K[Y ⊔ Z]`, and each `m'_ℓ` is a `XiPattern`. -/
theorem prop_m_rho_form {K : Type*} [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (l : List (Fin n)) (ρ : List StepOneKind)
    (hrun : stepOneRunState hs ⟨0, by omega⟩ ρ = some ⟨s - 1, by omega⟩) :
    ∃ (c : StepOneCoeff K n s) (pats : List (XiPattern s)),
      0 < pats.length ∧
      stepOnePathMonomial K hs ⟨0, by omega⟩ l ρ =
        c • FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
          (pats.map XiPattern.toWord).prod := by
  obtain ⟨pats, hpos, hxi, _⟩ := splitByReset_xiPatterns hs ρ hrun
  exact ⟨stepOnePathComm K hs ⟨0, by omega⟩ l ρ, pats, hpos, by rw [stepOnePathMonomial, hxi]⟩

/-- **Case 1** (`main.tex:583-587`): a transition list `ρ` of length `D₁ * D₂` respects every
boundary between sub-monomials `m₁, ..., m_{D₂}` of length `D₁` iff the reset-delimited blocks
all have length `D₁` (there are `D₂` blocks, each of length `D₁`). -/
def IsCaseOnePath (D₁ D₂ : ℕ) (ρ : List StepOneKind) : Prop :=
  (splitByReset ρ).map List.length = List.replicate D₂ D₁

/-- Characterization of `IsCaseOnePath`. -/
theorem isCaseOnePath_iff (D₁ D₂ : ℕ) (ρ : List StepOneKind) :
    IsCaseOnePath D₁ D₂ ρ ↔ (splitByReset ρ).map List.length = List.replicate D₂ D₁ := by
  rw [IsCaseOnePath]

/-- `IsCaseOnePath` is decidable. -/
instance instDecidableIsCaseOnePath (D₁ D₂ : ℕ) (ρ : List StepOneKind) :
    Decidable (IsCaseOnePath D₁ D₂ ρ) := decidable_of_iff _ (isCaseOnePath_iff D₁ D₂ ρ).symm

/-- **Case 2** (`main.tex:589-592`): a transition list `ρ` violates at least one boundary. -/
def IsCaseTwoPath (D₁ D₂ : ℕ) (ρ : List StepOneKind) : Prop :=
  ¬ IsCaseOnePath D₁ D₂ ρ

/-- Characterization of `IsCaseTwoPath`. -/
theorem isCaseTwoPath_iff (D₁ D₂ : ℕ) (ρ : List StepOneKind) :
    IsCaseTwoPath D₁ D₂ ρ ↔ ¬ IsCaseOnePath D₁ D₂ ρ := by
  rw [IsCaseTwoPath]

/-- `IsCaseTwoPath` is decidable. -/
instance instDecidableIsCaseTwoPath (D₁ D₂ : ℕ) (ρ : List StepOneKind) :
    Decidable (IsCaseTwoPath D₁ D₂ ρ) := decidable_of_iff _ (isCaseTwoPath_iff D₁ D₂ ρ).symm

/-- **Claim `obs-good-mon`** (`main.tex:598-602`): for any Case-1 accepting path `ρ` on a degree
`D₁ * D₂` monomial, there are `N = D₂` `ξ`-patterns `m'₁, ..., m'_{D₂}` and every `m'_ℓ` has total
`ξ`-degree equal to `D₁`. -/
theorem claim_obs_good_mon {s D₁ D₂ : ℕ} (hs : 2 ≤ s) (ρ : List StepOneKind)
    (hrun : stepOneRunState hs ⟨0, by omega⟩ ρ = some ⟨s - 1, by omega⟩)
    (hc1 : IsCaseOnePath D₁ D₂ ρ) :
    ∃ pats : List (XiPattern s),
      pats.length = D₂ ∧
      stepOnePathXi hs ⟨0, by omega⟩ ρ = (pats.map XiPattern.toWord).prod ∧
      ∀ pat ∈ pats, (∑ r : Fin s, pat.exp r) = D₁ := by
  obtain ⟨pats, _, hxi, hmap⟩ := splitByReset_xiPatterns hs ρ hrun
  rw [IsCaseOnePath] at hc1
  rw [hc1] at hmap
  have hlen : pats.length = D₂ := by
    have := congrArg List.length hmap; simpa using this
  refine ⟨pats, hlen, hxi, fun pat hpat => ?_⟩
  have hmem : (∑ r : Fin s, pat.exp r) ∈ List.replicate D₂ D₁ :=
    hmap ▸ List.mem_map.mpr ⟨pat, hpat, rfl⟩
  exact (List.mem_replicate.mp hmem).2

/-- **Claim `obs-bad-mon`** (`main.tex:605-609`, correcting the range typo `ℓ ∈ [D₂]` to
`ℓ ∈ [N]`): for any Case-2 accepting path `ρ` of length `D₁ * D₂` (`D₁ > 0`), there exists at
least one `ξ`-pattern `m'_ℓ` in the `N`-block decomposition whose total `ξ`-degree is `≠ D₁`. -/
theorem claim_obs_bad_mon {s D₁ D₂ : ℕ} (hs : 2 ≤ s) (hD₁ : 0 < D₁) (ρ : List StepOneKind)
    (hlen_ρ : ρ.length = D₁ * D₂)
    (hrun : stepOneRunState hs ⟨0, by omega⟩ ρ = some ⟨s - 1, by omega⟩)
    (hc2 : IsCaseTwoPath D₁ D₂ ρ) :
    ∃ pats : List (XiPattern s),
      0 < pats.length ∧
      stepOnePathXi hs ⟨0, by omega⟩ ρ = (pats.map XiPattern.toWord).prod ∧
      ∃ pat ∈ pats, (∑ r : Fin s, pat.exp r) ≠ D₁ := by
  obtain ⟨pats, hpos, hxi, hmap⟩ := splitByReset_xiPatterns hs ρ hrun
  refine ⟨pats, hpos, hxi, ?_⟩
  by_contra hall
  push Not at hall
  have hmap_rep : pats.map (fun pat => ∑ r : Fin s, pat.exp r) =
      List.replicate pats.length D₁ := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map] at hi
    simp [hall pats[i] (List.getElem_mem hi)]
  have hsum_lens : ((splitByReset ρ).map List.length).sum = D₁ * D₂ := by
    rw [← List.length_flatten, flatten_splitByReset, hlen_ρ]
  rw [← hmap, hmap_rep, List.sum_replicate, smul_eq_mul, mul_comm] at hsum_lens
  have hN_eq : pats.length = D₂ := Nat.eq_of_mul_eq_mul_left hD₁ hsum_lens
  exact hc2 (by rw [IsCaseOnePath, ← hmap, hmap_rep, hN_eq])

/-! ### Part 3: Unique `ξ`-pattern decoding and support disjointness (`s ≥ 3`) -/

/-- Recover the reset-split blocks of a `XiPattern` product word when `s ≥ 3`:
a new `XiPattern` starts at every strict descent (`a.1 > 0` followed by `0`), which occurs iff
a previous `XiPattern` ended (at `s - 2 ≥ 1` or `s - 1 ≥ 2`) and the next `XiPattern` began at
`0`. -/
def decodeXiBlocks {s : ℕ} : List (Fin s) → List (List (Fin s))
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
    if 0 < x.1 ∧ y.1 = 0 then
      [x] :: decodeXiBlocks (y :: rest)
    else
      match decodeXiBlocks (y :: rest) with
      | [] => [[x]]
      | b :: bs => (x :: b) :: bs

/-- Helper: every `XiPattern` word is nonempty, starts with `0`, ends with a letter `> 0`
(for `s ≥ 3`), and has no internal strict descent to `0`. -/
private theorem xiPattern_toList_props {s : ℕ} (hs : 3 ≤ s) (pat : XiPattern s) :
    pat.toWord.toList ≠ [] ∧
    (∀ h : pat.toWord.toList ≠ [], (pat.toWord.toList.head h).1 = 0) ∧
    (∀ h : pat.toWord.toList ≠ [], 0 < (pat.toWord.toList.getLast h).1) ∧
    (∀ (i : ℕ) (hi : i + 1 < pat.toWord.toList.length),
      pat.toWord.toList[i] ≤ pat.toWord.toList[i + 1]) := by
  have hpow_list : ∀ (r : Fin s) (m : ℕ),
      ((FreeMonoid.of r) ^ m).toList = List.replicate m r := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl
  have hlist : pat.toWord.toList =
      ((List.finRange s).map fun r => List.replicate (pat.exp r) r).flatten := by
    rw [XiPattern.toWord_eq, orderedWord_eq_prod]
    have hofFn : List.ofFn (fun r : Fin s => (FreeMonoid.of r) ^ (pat.exp r)) =
        (List.finRange s).map (fun r : Fin s => (FreeMonoid.of r) ^ (pat.exp r)) :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hofFn]
    have hgen : ∀ l : List (Fin s),
        ((l.map fun r => (FreeMonoid.of r) ^ (pat.exp r)).prod).toList =
          (l.map fun r => List.replicate (pat.exp r) r).flatten := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, hpow_list, ih,
          List.map_cons, List.flatten_cons]
    exact hgen (List.finRange s)
  have h0_pos : 0 < pat.exp ⟨0, by omega⟩ := pat.pos_init ⟨0, by omega⟩ (by dsimp; omega)
  have h1_pos : 0 < pat.exp ⟨1, by omega⟩ := pat.pos_init ⟨1, by omega⟩ (by dsimp; omega)
  have h0_mem : (⟨0, by omega⟩ : Fin s) ∈ pat.toWord.toList := by
    rw [hlist, List.mem_flatten]
    exact ⟨List.replicate (pat.exp ⟨0, by omega⟩) ⟨0, by omega⟩,
      List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩,
      List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  have h1_mem : (⟨1, by omega⟩ : Fin s) ∈ pat.toWord.toList := by
    rw [hlist, List.mem_flatten]
    exact ⟨List.replicate (pat.exp ⟨1, by omega⟩) ⟨1, by omega⟩,
      List.mem_map.mpr ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩,
      List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  have hne : pat.toWord.toList ≠ [] := fun h0 => by rw [h0] at h0_mem; simp at h0_mem
  have hsorted : pat.toWord.toList.Pairwise (· ≤ ·) := by
    have hgen : ∀ l : List (Fin s), l.Pairwise (· ≤ ·) →
        ((l.map fun r => List.replicate (pat.exp r) r).flatten).Pairwise (· ≤ ·) := by
      intro l hp
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.pairwise_cons] at hp
        rw [List.map_cons, List.flatten_cons, List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hp.2, ?_⟩
        intro x hx y hy
        rcases List.mem_replicate.mp hx with ⟨_, hxa⟩
        subst hxa
        rw [List.mem_flatten] at hy
        obtain ⟨l', hl', hyl'⟩ := hy
        rcases List.mem_map.mp hl' with ⟨b, hb, rfl⟩
        rcases List.mem_replicate.mp hyl' with ⟨_, hyb⟩
        exact hyb ▸ hp.1 b hb
    have hfin : (List.finRange s).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j _ _ hlt
      simp only [List.getElem_finRange]
      exact Fin.le_def.mpr (le_of_lt hlt)
    rw [hlist]
    exact hgen (List.finRange s) hfin
  have hhead : ∀ h : pat.toWord.toList ≠ [], (pat.toWord.toList.head h).1 = 0 := by
    have hgen : ∀ (l : List (Fin s)), l.Pairwise (· ≤ ·) → (⟨0, by omega⟩ : Fin s) ∈ l →
        ∀ h : l ≠ [], (l.head h).1 = 0 := by
      intro l hpw hm h
      cases l with
      | nil => exact (h rfl).elim
      | cons a t =>
        rw [List.pairwise_cons] at hpw
        simp only [List.head_cons]
        rcases List.mem_cons.mp hm with h0a | h0t
        · rw [← h0a]
        · exact Nat.eq_zero_of_le_zero (hpw.1 ⟨0, by omega⟩ h0t)
    exact hgen _ hsorted h0_mem
  have hlast : ∀ h : pat.toWord.toList ≠ [], 0 < (pat.toWord.toList.getLast h).1 := by
    intro h
    rw [List.mem_iff_getElem] at h1_mem
    obtain ⟨i, hi, h1i⟩ := h1_mem
    have hlen_pos : 0 < pat.toWord.toList.length := List.length_pos_of_ne_nil h
    rw [List.getLast_eq_getElem]
    by_cases heq : i = pat.toWord.toList.length - 1
    · have helem : pat.toWord.toList[pat.toWord.toList.length - 1] = pat.toWord.toList[i] := by
        congr 1; exact heq.symm
      rw [helem, h1i]; exact Nat.zero_lt_one
    · have hlt : i < pat.toWord.toList.length - 1 := by omega
      have hle := List.pairwise_iff_getElem.mp hsorted i (pat.toWord.toList.length - 1) hi
        (by omega) hlt
      rw [h1i] at hle
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
  refine ⟨hne, hhead, hlast, fun i hi => ?_⟩
  exact List.pairwise_iff_getElem.mp hsorted i (i + 1) (by omega) hi (Nat.lt_succ_self i)

/-- `decodeXiBlocks` recovers the exact list of `XiPattern` words from their concatenation
when `s ≥ 3`. -/
theorem decodeXiBlocks_prod {s : ℕ} (hs : 3 ≤ s) (pats : List (XiPattern s)) :
    decodeXiBlocks ((pats.map XiPattern.toWord).prod).toList =
      pats.map (fun pat => pat.toWord.toList) := by
  have happend : ∀ (u v : List (Fin s)),
      u ≠ [] →
      (∀ (i : ℕ) (hi : i + 1 < u.length), u[i] ≤ u[i + 1]) →
      (∀ h : u ≠ [], 0 < (u.getLast h).1) →
      (v ≠ [] → ∀ h : v ≠ [], (v.head h).1 = 0) →
      decodeXiBlocks (u ++ v) = u :: decodeXiBlocks v := by
    intro u
    induction u with
    | nil => intro _ hne; exact (hne rfl).elim
    | cons x xs ih =>
      intro v _ hinc hlast hv_head
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append]
        have hx_pos : 0 < x.1 := by simpa using hlast (by simp)
        cases v with
        | nil => simp [decodeXiBlocks]
        | cons y ys =>
          have hy0 : y.1 = 0 := by simpa using hv_head (by simp) (by simp)
          simp [decodeXiBlocks, hx_pos, hy0]
      | cons x2 xs2 =>
        have hx_le : x ≤ x2 := by simpa using hinc 0 (by simp)
        have hnot : ¬ (0 < x.1 ∧ x2.1 = 0) := by
          intro ⟨h1, h2⟩
          have : x.1 ≤ x2.1 := hx_le
          omega
        simp only [List.cons_append, decodeXiBlocks, hnot, ↓reduceIte]
        have hinc' : ∀ (i : ℕ) (hi : i + 1 < (x2 :: xs2).length),
            (x2 :: xs2)[i] ≤ (x2 :: xs2)[i + 1] := by
          intro i hi
          have h := hinc (i + 1) (by simp at hi ⊢; omega)
          simpa only [List.getElem_cons_succ] using h
        have hih := ih v (by simp) hinc'
          (fun _ => by
            have := hlast (by simp)
            rwa [List.getLast_cons (by simp)] at this)
          hv_head
        rw [List.cons_append] at hih
        rw [hih]
  induction pats with
  | nil => simp [decodeXiBlocks]
  | cons pat rest ih =>
    rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, List.map_cons]
    obtain ⟨hne, _, hlast, hinc⟩ := xiPattern_toList_props hs pat
    rw [happend pat.toWord.toList ((rest.map XiPattern.toWord).prod).toList hne hinc hlast]
    · rw [ih]
    · intro hrest_ne h
      cases rest with
      | nil => simp at hrest_ne
      | cons p2 ps2 =>
        obtain ⟨hne2, hhead2, _, _⟩ := xiPattern_toList_props hs p2
        have hlist_eq : (((p2 :: ps2).map XiPattern.toWord).prod).toList =
            p2.toWord.toList ++ ((ps2.map XiPattern.toWord).prod).toList := by
          rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul]
        have hhead_congr : ∀ (l₁ l₂ : List (Fin s)) (heq : l₁ = l₂) (h₁ : l₁ ≠ []),
            (l₁.head h₁).1 = (l₂.head (heq ▸ h₁)).1 := fun _ _ heq _ => by subst heq; rfl
        rw [hhead_congr _ _ hlist_eq h, List.head_append_of_ne_nil hne2]
        exact hhead2 hne2

/-- **Unique `ξ`-pattern decomposition (`s ≥ 3`)**: if two lists of `XiPattern`s concatenate to
the same `ξ`-word, they are identical! -/
theorem xiPatterns_prod_injective {s : ℕ} (hs : 3 ≤ s) (pats₁ pats₂ : List (XiPattern s))
    (heq : (pats₁.map XiPattern.toWord).prod = (pats₂.map XiPattern.toWord).prod) :
    pats₁ = pats₂ := by
  have hdec := congrArg (fun w : FreeMonoid (Fin s) => decodeXiBlocks w.toList) heq
  rw [decodeXiBlocks_prod hs pats₁, decodeXiBlocks_prod hs pats₂] at hdec
  have hlen : pats₁.length = pats₂.length := by
    have := congrArg List.length hdec
    simpa using this
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hget := congrArg (fun l : List (List (Fin s)) => l[i]?) hdec
  simp only [List.getElem?_eq_getElem (by simp; omega : i < (pats₁.map _).length),
    List.getElem?_eq_getElem (by simp; omega : i < (pats₂.map _).length),
    List.getElem_map, Option.some.injEq] at hget
  have hw : pats₁[i].toWord = pats₂[i].toWord := by
    rw [← FreeMonoid.ofList_toList pats₁[i].toWord, ← FreeMonoid.ofList_toList pats₂[i].toWord,
      hget]
  rw [XiPattern.toWord_eq, XiPattern.toWord_eq] at hw
  have hexp : pats₁[i].exp = pats₂[i].exp := orderedWord_injective hw
  cases hp1 : pats₁[i]
  cases hp2 : pats₂[i]
  rw [hp1, hp2] at hexp
  dsimp at hexp
  subst hexp
  rfl

/-- **Disjointness of Case-1 and Case-2 `ξ`-words (`s ≥ 3`)**: no Case-1 accepting path and
Case-2 accepting path on words of length `D₁ * D₂` (`D₁ > 0`) can emit the same `ξ`-word. -/
theorem caseOne_xi_ne_caseTwo_xi {s D₁ D₂ : ℕ} (hs : 3 ≤ s) (hD₁ : 0 < D₁)
    (ρ₁ ρ₂ : List StepOneKind)
    (hlen₂ : ρ₂.length = D₁ * D₂)
    (hrun₁ : stepOneRunState (Nat.le_of_succ_le hs) (⟨0, by omega⟩ : Fin s) ρ₁ =
      some ⟨s - 1, by omega⟩)
    (hrun₂ : stepOneRunState (Nat.le_of_succ_le hs) (⟨0, by omega⟩ : Fin s) ρ₂ =
      some ⟨s - 1, by omega⟩)
    (hc1 : IsCaseOnePath D₁ D₂ ρ₁) (hc2 : IsCaseTwoPath D₁ D₂ ρ₂) :
    stepOnePathXi (Nat.le_of_succ_le hs) ⟨0, by omega⟩ ρ₁ ≠
      stepOnePathXi (Nat.le_of_succ_le hs) ⟨0, by omega⟩ ρ₂ := by
  intro heq
  obtain ⟨pats₁, _, hxi₁, hall₁⟩ := claim_obs_good_mon (Nat.le_of_succ_le hs) ρ₁ hrun₁ hc1
  obtain ⟨pats₂, _, hxi₂, ⟨pat, hpat_mem, hpat_ne⟩⟩ :=
    claim_obs_bad_mon (Nat.le_of_succ_le hs) hD₁ ρ₂ hlen₂ hrun₂ hc2
  have hpats : pats₁ = pats₂ :=
    xiPatterns_prod_injective hs pats₁ pats₂ (hxi₁.symm.trans (heq.trans hxi₂))
  subst hpats
  exact hpat_ne (hall₁ pat hpat_mem)

/-! ### Part 4: Small-degree cyclic automaton (Section `small-degree-case`, Appendix F.2) -/

/-- The `c`-state cyclic substitution automaton for the small-degree case (`D₁ < s - 1`,
Section `small-degree-case` `main.tex:700-721`, Appendix F.2 `main.tex:1712-1747`).
From state `p : Fin c`, reading `x_a` transitions deterministically to `(p + 1) mod c` while
emitting the position-tagged non-commutative variable `z_{p, a}`. -/
noncomputable def smallDegAutomaton (K : Type*) [CommSemiring K] (c n : ℕ) (hc : 0 < c) :
    SubstitutionNFA (Fin c) (Fin n) (FreeAlgebra K (Fin c × Fin n)) where
  mat a := Matrix.of fun p q =>
    if q = ⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩ then FreeAlgebra.ι K (p, a) else 0
  start := ⟨0, hc⟩
  accept := {⟨0, hc⟩}

/-- Position-tagged word emitted by `smallDegAutomaton` starting at state `p` along list `l`. -/
def smallDegTagWord {c n : ℕ} (hc : 0 < c) (p : Fin c) :
    List (Fin n) → FreeMonoid (Fin c × Fin n)
  | [] => 1
  | a :: as =>
    FreeMonoid.of (p, a) * smallDegTagWord hc ⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩ as

/-- Matrix evaluation of `smallDegAutomaton` on any list word `l`. -/
theorem smallDegAutomaton_evalWord {K : Type*} [CommSemiring K] {c n : ℕ} (hc : 0 < c)
    (l : List (Fin n)) (p q : Fin c) :
    (smallDegAutomaton K c n hc).evalWord (FreeMonoid.ofList l) p q =
      if q = ⟨(p.1 + l.length) % c, Nat.mod_lt _ hc⟩ then
        FreeMonoid.lift (FreeAlgebra.ι K) (smallDegTagWord hc p l)
      else 0 := by
  induction l generalizing p with
  | nil =>
    rw [FreeMonoid.ofList_nil, SubstitutionNFA.evalWord_one]
    simp only [Matrix.one_apply, List.length_nil, add_zero, Nat.mod_eq_of_lt p.2,
      smallDegTagWord, map_one]
    exact if_congr eq_comm rfl rfl
  | cons a as ih =>
    rw [FreeMonoid.ofList_cons, SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of,
      Matrix.mul_apply]
    have hmat : ∀ t : Fin c, (smallDegAutomaton K c n hc).mat a p t =
        if t = ⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩ then FreeAlgebra.ι K (p, a) else 0 :=
      fun _ => rfl
    simp_rw [hmat, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ih ⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩]
    have hmod : ((p.1 + 1) % c + as.length) % c = (p.1 + (a :: as).length) % c := by
      rw [Nat.mod_add_mod, List.length_cons]
      congr 1; omega
    simp only [hmod, mul_ite, mul_zero, smallDegTagWord, map_mul, FreeMonoid.lift_eval_of]

/-- On a word of length `c`, `smallDegTagWord` tags index `t` with `(t, l[t])` and is injective
even after abelianization (`wordDegree`). -/
theorem wordDegree_smallDegTagWord_injective {c n : ℕ} (hc : 0 < c)
    (l₁ l₂ : List (Fin n)) (h₁ : l₁.length = c) (h₂ : l₂.length = c)
    (heq : wordDegree (smallDegTagWord hc ⟨0, hc⟩ l₁) =
      wordDegree (smallDegTagWord hc ⟨0, hc⟩ l₂)) : l₁ = l₂ := by
  have hdeg : ∀ (l : List (Fin n)) (p : Fin c) (hle : p.1 + l.length ≤ c)
      (i : ℕ) (hi : i < l.length) (a : Fin n),
        wordDegree (smallDegTagWord hc p l) (⟨p.1 + i, by omega⟩, a) =
          if l[i] = a then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _ _ _ hi; simp at hi
    | cons x xs ih =>
      intro p hle i hi a
      simp only [smallDegTagWord, wordDegree_mul, wordDegree_of, Finsupp.add_apply,
        Finsupp.single_apply]
      cases i with
      | zero =>
        have htail_zero : ∀ (t : List (Fin n)) (q : Fin c),
            p.1 < q.1 → q.1 + t.length ≤ c →
            wordDegree (smallDegTagWord hc q t) (⟨p.1 + 0, by omega⟩, a) = 0 := by
          intro t
          induction t with
          | nil => intro _ _ _; simp [smallDegTagWord]
          | cons y ys iht =>
            intro q hlt hqle
            simp only [smallDegTagWord, wordDegree_mul, wordDegree_of, Finsupp.add_apply,
              Finsupp.single_apply]
            have hne : (q, y) ≠ (⟨p.1 + 0, by omega⟩, a) := by
              intro h; have := congrArg (fun z : Fin c × Fin n => z.1.1) h; dsimp at this; omega
            simp only [hne, ↓reduceIte, zero_add]
            by_cases hys : ys = []
            · subst hys; simp [smallDegTagWord]
            · have hq1 : q.1 + 1 < c := by
                have := List.length_pos_of_ne_nil hys; simp at hqle; omega
              have hmod : (q.1 + 1) % c = q.1 + 1 := Nat.mod_eq_of_lt hq1
              exact iht ⟨(q.1 + 1) % c, Nat.mod_lt _ hc⟩ (by dsimp; omega)
                (by dsimp; simp at hqle; omega)
        have htail0 : wordDegree (smallDegTagWord hc ⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩ xs)
            (⟨p.1 + 0, by omega⟩, a) = 0 := by
          cases xs with
          | nil => simp [smallDegTagWord]
          | cons y ys =>
            have hp1 : p.1 + 1 < c := by simp at hle; omega
            have hmod : (p.1 + 1) % c = p.1 + 1 := Nat.mod_eq_of_lt hp1
            exact htail_zero (y :: ys) ⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩ (by dsimp; omega)
              (by dsimp; simp at hle; omega)
        rw [htail0, add_zero]
        have hpair : (p, x) = (⟨p.1 + 0, by omega⟩, a) ↔ x = a := by
          simp [Prod.ext_iff, Fin.ext_iff]
        exact if_congr hpair rfl rfl
      | succ j =>
        have hp1 : p.1 + 1 < c := by simp at hi hle; omega
        have hmod : (p.1 + 1) % c = p.1 + 1 := Nat.mod_eq_of_lt hp1
        have hne : (p, x) ≠ (⟨p.1 + (j + 1), by omega⟩, a) := by
          intro h; have := congrArg (fun z : Fin c × Fin n => z.1.1) h; dsimp at this; omega
        simp only [hne, ↓reduceIte, zero_add]
        have hih := ih ⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩ (by dsimp; rw [hmod]; simp at hle; omega) j
          (by simp at hi; omega) a
        have hidx : (⟨((⟨(p.1 + 1) % c, Nat.mod_lt _ hc⟩ : Fin c).1 + j), by
            dsimp; rw [hmod]; simp at hle hi; omega⟩ : Fin c) = ⟨p.1 + (j + 1), by omega⟩ := by
          ext; dsimp; omega
        simpa [hidx] using hih
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  have h1' := hdeg l₁ ⟨0, hc⟩ (by dsimp; omega) i hi1 l₁[i]
  have h2' := hdeg l₂ ⟨0, hc⟩ (by dsimp; omega) i hi2 l₁[i]
  have hfe := congrArg (fun f : (Fin c × Fin n) →₀ ℕ => f (⟨0 + i, by omega⟩, l₁[i])) heq
  rw [h1', h2'] at hfe
  simp only [↓reduceIte] at hfe
  by_contra hne
  have hne' : l₂[i] ≠ l₁[i] := fun h => hne h.symm
  simp [hne'] at hfe

/-- **Small-degree Proposition** (`main.tex:714-716`) and **Small-degree Observation**
(`main.tex:719-721`): for any homogeneous polynomial `Q ∈ FreeAlgebra K (Fin n)` of degree `c`
(`0 < c`), let `Q̂ = (smallDegAutomaton K c n hc).output Q`. Then:
1. `Q̂ ≠ 0 ↔ Q ≠ 0` (`main.tex:714-716`);
2. `Q̂ ≠ 0 ↔ abelianize Q̂ ≠ 0` (`main.tex:719-721`). -/
theorem smallDeg_preserves_nonzero_and_abelianize {K : Type*} [CommSemiring K] {c n : ℕ}
    (hc : 0 < c) {Q : FreeAlgebra K (Fin n)} (hQ : Q.IsHomogeneous c) :
    ((smallDegAutomaton K c n hc).output Q ≠ 0 ↔ Q ≠ 0) ∧
    ((smallDegAutomaton K c n hc).output Q ≠ 0 ↔
      abelianize ((smallDegAutomaton K c n hc).output Q) ≠ 0) := by
  classical
  have hout_word : ∀ w : FreeMonoid (Fin n), w.toList.length = c →
      (smallDegAutomaton K c n hc).output (FreeMonoid.lift (FreeAlgebra.ι K) w) =
        FreeMonoid.lift (FreeAlgebra.ι K) (smallDegTagWord hc ⟨0, hc⟩ w.toList) := by
    intro w hw
    rw [SubstitutionNFA.output_eq_sum]
    change ∑ q ∈ ({⟨0, hc⟩} : Finset (Fin c)),
        (smallDegAutomaton K c n hc).evalPoly (FreeMonoid.lift (FreeAlgebra.ι K) w) ⟨0, hc⟩ q = _
    rw [Finset.sum_singleton, SubstitutionNFA.evalPoly_monomial]
    have he := smallDegAutomaton_evalWord (K := K) hc w.toList ⟨0, hc⟩ ⟨0, hc⟩
    rw [FreeMonoid.ofList_toList] at he
    rw [he, hw]
    simp
  have hcoeff_ab : ∀ w₀ : FreeMonoid (Fin n), w₀.toList.length = c →
      (abelianize ((smallDegAutomaton K c n hc).output Q)).coeff
        (wordDegree (smallDegTagWord hc ⟨0, hc⟩ w₀.toList)) =
      FreeAlgebra.coeff w₀ Q := by
    intro w₀ hw₀
    conv_lhs => rw [freeAlgebra_eq_sum_monomials Q]
    have hlin : ∀ (t : Finset (FreeMonoid (Fin n))) (f : FreeMonoid (Fin n) → K),
        (smallDegAutomaton K c n hc).output
          (∑ w ∈ t, f w • FreeMonoid.lift (FreeAlgebra.ι K) w) =
        ∑ w ∈ t, f w • (smallDegAutomaton K c n hc).output
          (FreeMonoid.lift (FreeAlgebra.ι K) w) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.sum_insert ha, SubstitutionNFA.output_add, SubstitutionNFA.output_smul, ih,
          Finset.sum_insert ha]
    rw [hlin, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ w ∈ wordSupport Q,
        (abelianize (FreeAlgebra.coeff w Q •
          (smallDegAutomaton K c n hc).output (FreeMonoid.lift (FreeAlgebra.ι K) w))).coeff
            (wordDegree (smallDegTagWord hc ⟨0, hc⟩ w₀.toList)) =
        if w = w₀ then FreeAlgebra.coeff w Q else 0 := by
      intro w hw
      have hlen_w : w.toList.length = c := hQ w (mem_wordSupport.mp hw)
      rw [hout_word w hlen_w, map_smul, abelianize_monomial, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hiff : wordDegree (smallDegTagWord hc ⟨0, hc⟩ w.toList) =
          wordDegree (smallDegTagWord hc ⟨0, hc⟩ w₀.toList) ↔ w = w₀ := by
        constructor
        · intro heq
          have hl := wordDegree_smallDegTagWord_injective hc w.toList w₀.toList hlen_w hw₀ heq
          rw [← FreeMonoid.ofList_toList w, ← FreeMonoid.ofList_toList w₀, hl]
        · rintro rfl; rfl
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [mem_wordSupport, not_not] at hmem; exact hmem.symm
  have hQ_to_ab : Q ≠ 0 → abelianize ((smallDegAutomaton K c n hc).output Q) ≠ 0 := by
    intro hne hab
    obtain ⟨w₀, hw₀⟩ := FreeAlgebra.exists_coeff_ne_zero hne
    have hc0 := hcoeff_ab w₀ (hQ w₀ hw₀)
    rw [hab] at hc0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc0
    exact hw₀ hc0.symm
  have hab_to_out : abelianize ((smallDegAutomaton K c n hc).output Q) ≠ 0 →
      (smallDegAutomaton K c n hc).output Q ≠ 0 := fun hab h0 => hab (by rw [h0, map_zero])
  have hout_to_Q : (smallDegAutomaton K c n hc).output Q ≠ 0 → Q ≠ 0 :=
    fun hout h0 => hout (by rw [h0, SubstitutionNFA.output_zero])
  exact ⟨⟨hout_to_Q, fun h => hab_to_out (hQ_to_ab h)⟩,
    ⟨fun h => hQ_to_ab (hout_to_Q h), hab_to_out⟩⟩

/-- **Exact multiplicativity in the small-degree case (`F = 0`, `main.tex:710`)**:
on a product `Q₁ * Q₂` where `Q₁` is homogeneous of degree `c`, `smallDegAutomaton.output` is
strictly multiplicative (zero spurious monomials). -/
theorem smallDeg_output_mul_of_isHomogeneous {K : Type*} [CommSemiring K] {c n : ℕ}
    (hc : 0 < c) {Q₁ Q₂ : FreeAlgebra K (Fin n)} (hQ₁ : Q₁.IsHomogeneous c) :
    (smallDegAutomaton K c n hc).output (Q₁ * Q₂) =
      (smallDegAutomaton K c n hc).output Q₁ * (smallDegAutomaton K c n hc).output Q₂ := by
  classical
  have heval_zero : ∀ q : Fin c, q ≠ ⟨0, hc⟩ →
      (smallDegAutomaton K c n hc).evalPoly Q₁ ⟨0, hc⟩ q = 0 := by
    intro q hq
    conv_lhs => rw [freeAlgebra_eq_sum_monomials Q₁]
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [map_smul, Matrix.smul_apply, SubstitutionNFA.evalPoly_monomial]
    have he := smallDegAutomaton_evalWord (K := K) hc w.toList ⟨0, hc⟩ q
    rw [FreeMonoid.ofList_toList] at he
    rw [he, hQ₁ w (mem_wordSupport.mp hw)]
    simp only [zero_add, Nat.mod_self, hq, ↓reduceIte, smul_zero]
  have hout_eq : ∀ g : FreeAlgebra K (Fin n),
      (smallDegAutomaton K c n hc).output g =
        (smallDegAutomaton K c n hc).evalPoly g ⟨0, hc⟩ ⟨0, hc⟩ := fun g => by
    rw [SubstitutionNFA.output_eq_sum]
    exact Finset.sum_singleton _ _
  rw [hout_eq, hout_eq, hout_eq, map_mul, Matrix.mul_apply, Fintype.sum_eq_single ⟨0, hc⟩]
  intro t ht; rw [heval_zero t ht, zero_mul]

end Papers.arxiv_2411_06569
