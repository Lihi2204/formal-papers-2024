module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.LinearSystems
public import Papers.arxiv_2407_09097.HomOrTractable
public import CslibFrontier.Logics.FirstOrder.Operator.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Characteristic-`P` Rank Logic (`FPR_P`) and Definability of `OR_T[ℤ_2^[3], ℤ_3^[3]]`

This module formalizes:
- Characteristic-`P` rank logic `FPR_P` (inflationary fixed-point logic extended with matrix-rank
  operators over `ZMod q` for primes `q ∈ P`) built directly on `Cslib.Logic.FO.Operator.Formula`.
- Isomorphism invariance (`fprFormula_realize_equiv`, `FPRDefinable.isoClosed`) and pullback along
  parameterized `FPR_P`-interpretations (`fprPullback`, `FPRDefinable.of_fprInterpretation`,
  `FPRDefinable.of_foReduces`).
- Definability of `LinearSystemClass q` and `CSP(ℤ_q^[r])` in `FPR_P` for every prime `q ∈ P`
  (`fprDefinable_linearSystemClass`, `fprDefinable_cosetCSP_zmod`).
- Order-free `FPR_P`-definability of the tractable homomorphism OR-construction
  (`fprDefinable_orTractable`, yielding `FPR_{2, 3}`-definability of
  `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset CategoryTheory
open Cslib.Logic Cslib.Logic.FO

/-! ### Characteristic-`P` Rank Logic (`FPR_P`) -/

/-- Operators of characteristic-`P` rank logic `FPR_P`:
- `ifp k`: inflationary fixed point of arity `k` (1 slot binding a `k`-ary relation and `k` vars).
- `rankPred q hq hp m dims pred`: predicate `pred` on the `ZMod q`-ranks of `m` definable
  `ZMod q`-valued matrices of dimensions `M^(dims i).1 × M^(dims i).2` (for prime `q ∈ P`). -/
inductive FPROp (P : Set ℕ) : Type
  | ifp (k : ℕ) : FPROp P
  | rankPred (q : ℕ) (hq : q ∈ P) (hp : q.Prime) (m : ℕ) (dims : Fin m → ℕ × ℕ)
      (pred : (Fin m → ℕ) → Prop) : FPROp P

/-- Operator shapes for `FPROp P`. -/
abbrev fprShape (P : Set ℕ) : FPROp P → Operator.Shape
  | .ifp k =>
      { arity := k
        slots := 1
        binder := fun _ ↦ { relations := [k], vars := k } }
  | .rankPred q _ _ m dims _ =>
      { arity := 0
        slots := m * q
        binder := fun s ↦
          let i : Fin m := ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩
          { relations := [], vars := (dims i).1 + (dims i).2 } }

/-- Finite inflationary fixed point: iterates `R ↦ R ∪ step R` starting from `∅` for
`Fintype.card M ^ k + 1` steps on finite `M`. -/
noncomputable def ifpFixedPoint {M : Type*} {k : ℕ}
    (step : Set (Fin k → M) → Set (Fin k → M)) : Set (Fin k → M) :=
  let _ : Decidable (Finite M) := Classical.dec _
  if _h : Finite M then
    let _ : Fintype M := Fintype.ofFinite M
    (fun R ↦ R ∪ step R)^[Fintype.card M ^ k + 1] ∅
  else ∅

/-- On finite `M`, the inflationary iteration stabilizes at or before `|M|^k` steps, so any iterate
at `N ≥ |M|^k` equals `ifpFixedPoint step`. -/
theorem ifpFixedPoint_eq_iterate {M : Type*} [Finite M] {k : ℕ}
    (step : Set (Fin k → M) → Set (Fin k → M)) {N : ℕ}
    (hN : let _ : Fintype M := Fintype.ofFinite M; Fintype.card M ^ k ≤ N) :
    ifpFixedPoint step = (fun R ↦ R ∪ step R)^[N] ∅ := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let f : Set (Fin k → M) → Set (Fin k → M) := fun R ↦ R ∪ step R
  have hf_le : ∀ R, R ⊆ f R := fun R ↦ Set.subset_union_left
  have hmono_iter : ∀ n, f^[n] ∅ ⊆ f^[n + 1] ∅ := fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hf_le _
  have hstab : ∃ n ≤ Fintype.card M ^ k, f^[n + 1] ∅ = f^[n] ∅ := by
    by_contra hno
    push Not at hno
    have hcard : ∀ n ≤ Fintype.card M ^ k + 1,
        n ≤ (Finset.univ.filter (fun x : Fin k → M ↦ x ∈ f^[n] ∅)).card := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hle := ih (Nat.le_of_succ_le hn)
        have hsub : Finset.univ.filter (fun x : Fin k → M ↦ x ∈ f^[n] ∅) ⊆
            Finset.univ.filter (fun x : Fin k → M ↦ x ∈ f^[n + 1] ∅) := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hmono_iter n hx.2⟩
        have hneq : f^[n + 1] ∅ ≠ f^[n] ∅ := hno n (Nat.lt_succ_iff.mp hn)
        have hssub : Finset.univ.filter (fun x : Fin k → M ↦ x ∈ f^[n] ∅) ⊂
            Finset.univ.filter (fun x : Fin k → M ↦ x ∈ f^[n + 1] ∅) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hneq ?_⟩
          ext x
          have hmem := Finset.ext_iff.mp heq x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem.symm
        have hlt := Finset.card_lt_card hssub
        omega
    have hbig := hcard (Fintype.card M ^ k + 1) le_rfl
    have hle_univ :
        (Finset.univ.filter (fun x : Fin k → M ↦ x ∈ f^[Fintype.card M ^ k + 1] ∅)).card ≤
          Fintype.card M ^ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k → M)).card := Finset.card_filter_le _ _
        _ = Fintype.card M ^ k := by simp
    omega
  obtain ⟨n, hn, hfix⟩ := hstab
  have hconst : ∀ m ≥ n, f^[m] ∅ = f^[n] ∅ := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right n d)]
      rwa [Function.iterate_succ_apply'] at hfix
  unfold ifpFixedPoint
  rw [dite_eq_left_of_eq_true (eq_true ‹Finite M›)]
  have hfeq : Fintype.ofFinite M = ‹Fintype M› := Subsingleton.elim _ _
  rw [hfeq]
  have h1 := hconst (Fintype.card M ^ k + 1) (by omega)
  have h2 := hconst N (by omega)
  change f^[Fintype.card M ^ k + 1] ∅ = f^[N] ∅
  rw [h1, h2]

/-- `ifpFixedPoint` is always closed under `step` on finite `M`. -/
theorem step_subset_ifpFixedPoint {M : Type*} [Finite M] {k : ℕ}
    (step : Set (Fin k → M) → Set (Fin k → M)) :
    step (ifpFixedPoint step) ⊆ ifpFixedPoint step := by
  let _ : Fintype M := Fintype.ofFinite M
  have h1 := ifpFixedPoint_eq_iterate (k := k) step (N := Fintype.card M ^ k) le_rfl
  have h2 := ifpFixedPoint_eq_iterate (k := k) step (N := Fintype.card M ^ k + 1) (Nat.le_succ _)
  intro x hx
  rw [h2, Function.iterate_succ_apply', ← h1]
  exact Or.inr hx

/-- Minimality of `ifpFixedPoint` for monotone `step`: if `step R ⊆ R`, then
`ifpFixedPoint step ⊆ R`. -/
theorem ifpFixedPoint_subset {M : Type*} [Finite M] {k : ℕ}
    {step : Set (Fin k → M) → Set (Fin k → M)} (hmono : Monotone step)
    {R : Set (Fin k → M)} (hR : step R ⊆ R) :
    ifpFixedPoint step ⊆ R := by
  unfold ifpFixedPoint
  rw [dite_eq_left_of_eq_true (eq_true ‹Finite M›)]
  have hiter : ∀ n, (fun S ↦ S ∪ step S)^[n] ∅ ⊆ R := by
    intro n
    induction n with
    | zero => exact Set.empty_subset R
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Set.union_subset ih ((hmono ih).trans hR)
  exact hiter _

/-- Matrix extracted from the `q` formula-slots of a `rankPred` operator for matrix `i`. -/
noncomputable def fprSlotMatrix {M : Type*} {q m : ℕ} (hq : q.Prime) (dims : Fin m → ℕ × ℕ)
    (bodies : ∀ s : Fin (m * q),
      Operator.BodyValue
        { relations := [],
          vars := (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1 +
                  (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2 } M)
    (i : Fin m) :
    Matrix (Fin (dims i).1 → M) (Fin (dims i).2 → M) (ZMod q) :=
  fun x y ↦
    ∑ c : Fin q,
      have hs : i.1 * q + c.1 < m * q := by
        have h1 : (i.1 + 1) * q ≤ m * q := Nat.mul_le_mul_right q i.2
        have h2 : i.1 * q + c.1 < (i.1 + 1) * q := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le h2 h1
      let s : Fin (m * q) := ⟨i.1 * q + c.1, hs⟩
      have hi : (⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩ : Fin m) = i := by
        apply Fin.ext
        dsimp only [s]
        rw [mul_comm i.1 q, Nat.mul_add_div hq.pos, Nat.div_eq_of_lt c.2, add_zero]
      let hdim : (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1 +
          (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2 =
          (dims i).1 + (dims i).2 := congrArg (fun j : Fin m ↦ (dims j).1 + (dims j).2) hi
      let arg := fun t ↦ Fin.append x y (Fin.cast hdim t)
      let _ : Decidable (bodies s Operator.RelEnv.empty arg) := Classical.dec _
      if bodies s Operator.RelEnv.empty arg then (c.1 : ZMod q) else 0

/-- Entry formula for `fprSlotMatrix`. -/
theorem fprSlotMatrix_apply {M : Type*} {q m : ℕ} (hq : q.Prime) (dims : Fin m → ℕ × ℕ)
    (bodies : ∀ s : Fin (m * q),
      Operator.BodyValue
        { relations := [],
          vars := (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1 +
                  (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2 } M)
    (i : Fin m) (x : Fin (dims i).1 → M) (y : Fin (dims i).2 → M) :
    fprSlotMatrix hq dims bodies i x y =
      ∑ c : Fin q,
        have hs : i.1 * q + c.1 < m * q := by
          have h1 : (i.1 + 1) * q ≤ m * q := Nat.mul_le_mul_right q i.2
          have h2 : i.1 * q + c.1 < (i.1 + 1) * q := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le h2 h1
        let s : Fin (m * q) := ⟨i.1 * q + c.1, hs⟩
        have hi : (⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩ : Fin m) = i := by
          apply Fin.ext; dsimp only [s]
          rw [mul_comm i.1 q, Nat.mul_add_div hq.pos, Nat.div_eq_of_lt c.2, add_zero]
        let hdim : (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1 +
            (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2 =
            (dims i).1 + (dims i).2 := congrArg (fun j : Fin m ↦ (dims j).1 + (dims j).2) hi
        let arg := fun t ↦ Fin.append x y (Fin.cast hdim t)
        let _ : Decidable (bodies s Operator.RelEnv.empty arg) := Classical.dec _
        if bodies s Operator.RelEnv.empty arg then (c.1 : ZMod q) else 0 := by
  rfl

/-- Standard interpretation of `FPROp P` on any type `M`. -/
noncomputable def fprInterp (P : Set ℕ) (M : Type*) :
    Operator.Interpretation (fprShape P) M
  | .ifp _, bodies, args =>
      args ∈ ifpFixedPoint
        (fun R ↦ {xs | bodies 0 (Operator.RelEnv.cons R Operator.RelEnv.empty) xs})
  | .rankPred q _ hp _ dims pred, bodies, _ =>
      let _ : Decidable (Finite M) := Classical.dec _
      if _h : Finite M then
        let _ : Fintype M := Fintype.ofFinite M
        let _ : Fact q.Prime := ⟨hp⟩
        pred (fun i ↦ (fprSlotMatrix hp dims bodies i).rank)
      else False

/-- Evaluation of `fprInterp` on an `ifp` operator. -/
theorem fprInterp_ifp (P : Set ℕ) (M : Type*) (k : ℕ) (bodies) (args : Fin k → M) :
    fprInterp P M (FPROp.ifp k) bodies args ↔
      args ∈ ifpFixedPoint
        (fun R ↦ {xs | bodies 0 (Operator.RelEnv.cons R Operator.RelEnv.empty) xs}) := by
  rfl

/-- Evaluation of `fprInterp` on a `rankPred` operator over a finite domain. -/
theorem fprInterp_rankPred (P : Set ℕ) (M : Type*) [Fintype M] (q : ℕ) (hq : q ∈ P) (hp : q.Prime)
    (m : ℕ) (dims : Fin m → ℕ × ℕ) (pred : (Fin m → ℕ) → Prop) (bodies) (args : Fin 0 → M) :
    let _ : Fact q.Prime := ⟨hp⟩
    fprInterp P M (FPROp.rankPred q hq hp m dims pred) bodies args ↔
      pred (fun i ↦ (fprSlotMatrix hp dims bodies i).rank) := by
  dsimp only [fprInterp]
  rw [dite_eq_left_of_eq_true (eq_true (Finite.of_fintype M))]
  have hfeq : Fintype.ofFinite M = ‹Fintype M› := Subsingleton.elim _ _
  rw [hfeq]

/-- Formulas of characteristic-`P` rank logic `FPR_P` in signature `L`. -/
abbrev FPRFormula (L : Language.{0, 0}) (P : Set ℕ) (Γ : List ℕ) (α : Type) : Type 1 :=
  Operator.Formula L (fprShape P) Γ α

/-- Sentences of characteristic-`P` rank logic `FPR_P` in signature `L`. -/
abbrev FPRSentence (L : Language.{0, 0}) (P : Set ℕ) : Type 1 :=
  FPRFormula L P [] Empty

/-- Satisfaction of an `FPR_P` sentence in an `L`-structure `M`. -/
def FPRSentence.Realize {L : Language.{0, 0}} {P : Set ℕ} (φ : FPRSentence L P)
    (M : Type*) [L.Structure M] : Prop :=
  Operator.Formula.Realize (fprInterp P M) φ Operator.RelEnv.empty Empty.elim

/-- Unfolding lemma for `FPRSentence.Realize`. -/
theorem fprSentence_realize_iff {L : Language.{0, 0}} {P : Set ℕ} (φ : FPRSentence L P)
    (M : Type*) [L.Structure M] :
    φ.Realize M ↔
      Operator.Formula.Realize (fprInterp P M) φ Operator.RelEnv.empty Empty.elim := by
  rfl

/-- A class `K` of finite `L`-structures is definable in characteristic-`P` rank logic `FPR_P`. -/
def FPRDefinable {L : Language.{0, 0}} (P : Set ℕ) (K : Set (Bundled.{0} L.Structure)) : Prop :=
  ∃ φ : FPRSentence L P, ∀ (M : Bundled.{0} L.Structure) [Finite M],
    M ∈ K ↔ φ.Realize M

/-- Unfolding lemma for `FPRDefinable`. -/
theorem fprDefinable_iff {L : Language.{0, 0}} {P : Set ℕ}
    {K : Set (Bundled.{0} L.Structure)} :
    FPRDefinable P K ↔
      ∃ φ : FPRSentence L P, ∀ (M : Bundled.{0} L.Structure) [Finite M],
        M ∈ K ↔ φ.Realize M := Iff.rfl

/-! ### Boolean and Tuple-Quantifier Combinators for `FPRFormula` -/

private def fprTrue {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type} :
    FPRFormula L P Γ α :=
  .ofFO ⊤

private def fprFalse {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type} :
    FPRFormula L P Γ α :=
  .ofFO ⊥

private def fprImp {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type}
    (φ ψ : FPRFormula L P Γ α) : FPRFormula L P Γ α :=
  .disj (.neg φ) ψ

private theorem realize_fprImp {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} {α : Type} (φ ψ : FPRFormula L P Γ α) (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (fprImp φ ψ).Realize (fprInterp P M) ρ v ↔
      (φ.Realize (fprInterp P M) ρ v → ψ.Realize (fprInterp P M) ρ v) := by
  simp only [fprImp, Operator.Formula.realize_disj, Operator.Formula.realize_neg, imp_iff_not_or]

private def fprAndList {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type} :
    List (FPRFormula L P Γ α) → FPRFormula L P Γ α
  | [] => fprTrue
  | φ :: fs => .conj φ (fprAndList fs)

private theorem realize_fprAndList {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} {α : Type} (fs : List (FPRFormula L P Γ α)) (ρ : Operator.RelEnv Γ M)
    (v : α → M) :
    (fprAndList fs).Realize (fprInterp P M) ρ v ↔
      ∀ φ ∈ fs, φ.Realize (fprInterp P M) ρ v := by
  induction fs with
  | nil => simp [fprAndList, fprTrue, Operator.Formula.realize_ofFO]
  | cons φ fs ih =>
    simp only [fprAndList, Operator.Formula.realize_conj, ih, List.mem_cons, forall_eq_or_imp]

private def fprFinAnd {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type} {n : ℕ}
    (f : Fin n → FPRFormula L P Γ α) : FPRFormula L P Γ α :=
  fprAndList (List.ofFn f)

private theorem realize_fprFinAnd {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} {α : Type} {n : ℕ} (f : Fin n → FPRFormula L P Γ α) (ρ : Operator.RelEnv Γ M)
    (v : α → M) :
    (fprFinAnd f).Realize (fprInterp P M) ρ v ↔
      ∀ i : Fin n, (f i).Realize (fprInterp P M) ρ v := by
  rw [fprFinAnd, realize_fprAndList]
  simp

/-- Existential quantification over a `d`-tuple of variables in `FPR_P`. -/
private def fprExTuple {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} :
    (d : ℕ) → {α : Type} → FPRFormula L P Γ (α ⊕ Fin d) → FPRFormula L P Γ α
  | 0, _, φ => φ.relabel (Sum.elim id Fin.elim0)
  | d + 1, _, φ =>
      .ex (fprExTuple d (φ.relabel fun
        | .inl a => .inl (some a)
        | .inr j => Fin.cases (.inl none) (fun k ↦ .inr k) j))

private theorem realize_fprExTuple {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} (d : ℕ) :
    ∀ {α : Type} (φ : FPRFormula L P Γ (α ⊕ Fin d)) (ρ : Operator.RelEnv Γ M) (v : α → M),
      (fprExTuple d φ).Realize (fprInterp P M) ρ v ↔
        ∃ t : Fin d → M, φ.Realize (fprInterp P M) ρ (Sum.elim v t) := by
  induction d with
  | zero =>
    intro α φ ρ v
    simp only [fprExTuple, Operator.Formula.realize_relabel]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have heq : Sum.elim v Fin.elim0 = v ∘ Sum.elim id Fin.elim0 := by
        funext x
        rcases x with a | j
        · rfl
        · exact Fin.elim0 j
      rwa [heq]
    · rintro ⟨t, ht⟩
      have heq : v ∘ Sum.elim id Fin.elim0 = Sum.elim v t := by
        funext x
        rcases x with a | j
        · rfl
        · exact Fin.elim0 j
      rwa [heq]
  | succ d ih =>
    intro α φ ρ v
    simp only [fprExTuple, Operator.Formula.realize_ex, ih, Operator.Formula.realize_relabel]
    constructor
    · rintro ⟨x, t, ht⟩
      refine ⟨Fin.cons x t, ?_⟩
      have heq : Sum.elim v (Fin.cons x t) =
          (Sum.elim (fun o ↦ Option.elim o x v) t) ∘ (fun
            | .inl a => .inl (some a)
            | .inr j => Fin.cases (.inl none) (fun k ↦ .inr k) j) := by
        funext u
        rcases u with a | j
        · rfl
        · refine Fin.cases ?_ ?_ j <;> simp
      rwa [heq]
    · rintro ⟨t, ht⟩
      refine ⟨t 0, Fin.tail t, ?_⟩
      have heq : (Sum.elim (fun o ↦ Option.elim o (t 0) v) (Fin.tail t)) ∘ (fun
            | .inl a => .inl (some a)
            | .inr j => Fin.cases (.inl none) (fun k ↦ .inr k) j) =
          Sum.elim v t := by
        funext u
        rcases u with a | j
        · rfl
        · refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
      rwa [heq]

/-- Universal quantification over a `d`-tuple of variables in `FPR_P`. -/
private def fprAllTuple {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} (d : ℕ) {α : Type}
    (φ : FPRFormula L P Γ (α ⊕ Fin d)) : FPRFormula L P Γ α :=
  .neg (fprExTuple d (.neg φ))

private theorem realize_fprAllTuple {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} (d : ℕ) {α : Type} (φ : FPRFormula L P Γ (α ⊕ Fin d))
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (fprAllTuple d φ).Realize (fprInterp P M) ρ v ↔
      ∀ t : Fin d → M, φ.Realize (fprInterp P M) ρ (Sum.elim v t) := by
  simp only [fprAllTuple, Operator.Formula.realize_neg, realize_fprExTuple, not_exists, not_not]

/-! ### Isomorphism Invariance of `FPR_P` -/

/-- `FPR_P` formulas are invariant under structure isomorphisms. -/
theorem fprFormula_realize_equiv {L : Language.{0, 0}} {P : Set ℕ}
    {M N : Type*} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    ∀ {Γ : List ℕ} {α : Type} (φ : FPRFormula L P Γ α)
      (ρM : Operator.RelEnv Γ M) (ρN : Operator.RelEnv Γ N),
      (∀ {k} (r : Operator.RelVar Γ k) (xs : Fin k → M), xs ∈ ρM r ↔ (e ∘ xs) ∈ ρN r) →
      ∀ (v : α → M),
      φ.Realize (fprInterp P M) ρM v ↔ φ.Realize (fprInterp P N) ρN (e ∘ v) := by
  intro Γ α φ
  induction φ with
  | ofFO ψ =>
    intro ρM ρN _ v
    simp only [Operator.Formula.realize_ofFO]
    exact (StrongHomClass.realize_formula e ψ).symm
  | rel r args =>
    intro ρM ρN hρ v
    simp only [Operator.Formula.realize_rel]
    have hcomp : (fun i ↦ (args i).realize (e ∘ v)) = e ∘ (fun i ↦ (args i).realize v) := by
      funext i; exact HomClass.realize_term e
    rw [hcomp]
    exact hρ r _
  | neg ψ ih =>
    intro ρM ρN hρ v
    simp only [Operator.Formula.realize_neg]
    exact not_congr (ih ρM ρN hρ v)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro ρM ρN hρ v
    simp only [Operator.Formula.realize_conj]
    exact and_congr (ih₁ ρM ρN hρ v) (ih₂ ρM ρN hρ v)
  | ex ψ ih =>
    intro ρM ρN hρ v
    simp only [Operator.Formula.realize_ex]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e x, ?_⟩
      have heq : (fun o ↦ Option.elim o (e x) (e ∘ v)) = e ∘ (fun o ↦ Option.elim o x v) := by
        funext o; cases o <;> rfl
      rw [heq]
      exact (ih ρM ρN hρ _).mp hx
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      have heq : e ∘ (fun o ↦ Option.elim o (e.symm y) v) =
          (fun o ↦ Option.elim o y (e ∘ v)) := by
        funext o; cases o <;> simp
      exact (ih ρM ρN hρ _).mpr (heq.symm ▸ hy)
  | op o body args ih =>
    intro ρM ρN hρ v
    cases o with
    | ifp k =>
      simp only [Operator.Formula.Realize, fprInterp]
      by_cases hfinM : Finite M
      · have hfinN : Finite N := Finite.of_equiv M e.toEquiv
        let _ : Fintype M := Fintype.ofFinite M
        let _ : Fintype N := Fintype.ofFinite N
        have hcard : Fintype.card M = Fintype.card N := Fintype.card_congr e.toEquiv
        let fM : Set (Fin k → M) → Set (Fin k → M) := fun R ↦ R ∪ {ys | (body 0).Realize
          (fprInterp P M) (Operator.RelEnv.append (Operator.RelEnv.cons R Operator.RelEnv.empty) ρM)
          (Sum.elim v ys)}
        let fN : Set (Fin k → N) → Set (Fin k → N) := fun R ↦ R ∪ {ys | (body 0).Realize
          (fprInterp P N) (Operator.RelEnv.append (Operator.RelEnv.cons R Operator.RelEnv.empty) ρN)
          (Sum.elim (e ∘ v) ys)}
        have hiter : ∀ n (xs : Fin k → M), xs ∈ fM^[n] ∅ ↔ (e ∘ xs) ∈ fN^[n] ∅ := by
          intro n
          induction n with
          | zero => intro xs; simp
          | succ n ihn =>
            intro xs
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            refine or_congr (ihn xs) ?_
            have hrel_step : ∀ {k'} (r : Operator.RelVar _ k') (zs : Fin k' → M),
                zs ∈ Operator.RelEnv.append
                  (Operator.RelEnv.cons (fM^[n] ∅) Operator.RelEnv.empty) ρM r ↔
                (e ∘ zs) ∈ Operator.RelEnv.append
                  (Operator.RelEnv.cons (fN^[n] ∅) Operator.RelEnv.empty) ρN r := by
              intro k' r zs
              cases r with
              | here => exact ihn zs
              | there r' =>
                change zs ∈ ρM r' ↔ (e ∘ zs) ∈ ρN r'
                exact hρ r' zs
            have hsum : Sum.elim (e ∘ v) (e ∘ xs) = e ∘ Sum.elim v xs := by
              funext u; cases u <;> rfl
            rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsum]
            exact ih 0 _ _ hrel_step (Sum.elim v xs)
        have harg : (fun j ↦ (args j).realize (e ∘ v)) = e ∘ (fun j ↦ (args j).realize v) := by
          funext j; exact HomClass.realize_term e
        rw [harg]
        unfold ifpFixedPoint
        rw [dite_eq_left_of_eq_true (eq_true hfinM), dite_eq_left_of_eq_true (eq_true hfinN)]
        have hfeq : Fintype.ofFinite M = ‹Fintype M› := Subsingleton.elim _ _
        have hfeqN : Fintype.ofFinite N = ‹Fintype N› := Subsingleton.elim _ _
        rw [hfeq, hfeqN]
        dsimp only
        rw [hcard]
        exact hiter (Fintype.card N ^ k + 1) _
      · have hnotN : ¬ Finite N := fun h ↦ hfinM (Finite.of_equiv N e.symm.toEquiv)
        unfold ifpFixedPoint
        rw [dite_eq_right_of_eq_false (eq_false hfinM), dite_eq_right_of_eq_false (eq_false hnotN)]
        rfl
    | rankPred q hq hp m dims pred =>
      simp only [Operator.Formula.Realize, fprInterp]
      by_cases hfinM : Finite M
      · have hfinN : Finite N := Finite.of_equiv M e.toEquiv
        rw [dite_eq_left_of_eq_true (eq_true hfinM), dite_eq_left_of_eq_true (eq_true hfinN)]
        let _ : Fintype M := Fintype.ofFinite M
        let _ : Fintype N := Fintype.ofFinite N
        let _ : Fact q.Prime := ⟨hp⟩
        have hrank_eq : ∀ i : Fin m,
            (fprSlotMatrix hp dims
              (fun s δ xs ↦ (body s).Realize (fprInterp P M)
                (Operator.RelEnv.append δ ρM) (Sum.elim v xs))
                i).rank =
            (fprSlotMatrix hp dims
              (fun s δ xs ↦ (body s).Realize (fprInterp P N)
                (Operator.RelEnv.append δ ρN)
                (Sum.elim (e ∘ v) xs)) i).rank := by
          intro i
          let eRow : (Fin (dims i).1 → M) ≃ (Fin (dims i).1 → N) :=
            Equiv.arrowCongr (Equiv.refl _) e.toEquiv
          let eCol : (Fin (dims i).2 → M) ≃ (Fin (dims i).2 → N) :=
            Equiv.arrowCongr (Equiv.refl _) e.toEquiv
          have hsub : fprSlotMatrix hp dims
                (fun s δ xs ↦ (body s).Realize (fprInterp P M)
                  (Operator.RelEnv.append δ ρM) (Sum.elim v xs)) i =
              (fprSlotMatrix hp dims
                (fun s δ xs ↦ (body s).Realize (fprInterp P N)
                  (Operator.RelEnv.append δ ρN)
                  (Sum.elim (e ∘ v) xs)) i).submatrix eRow eCol := by
            ext x y
            simp only [Matrix.submatrix_apply, fprSlotMatrix]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hs : i.1 * q + c.1 < m * q := by
              have h1 : (i.1 + 1) * q ≤ m * q := Nat.mul_le_mul_right q i.2
              have h2 : i.1 * q + c.1 < (i.1 + 1) * q := by rw [Nat.succ_mul]; omega
              exact lt_of_lt_of_le h2 h1
            let s : Fin (m * q) := ⟨i.1 * q + c.1, hs⟩
            have hi : (⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩ : Fin m) =
                i := by
              apply Fin.ext; dsimp only [s]
              rw [mul_comm i.1 q, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt c.2, add_zero]
            let hdim : (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1 +
                (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2 =
                (dims i).1 + (dims i).2 :=
              congrArg (fun j : Fin m ↦ (dims j).1 + (dims j).2) hi
            have hiff : (body s).Realize (fprInterp P M)
                  (Operator.RelEnv.append Operator.RelEnv.empty ρM)
                  (Sum.elim v fun t ↦ Fin.append x y (Fin.cast hdim t)) ↔
                (body s).Realize (fprInterp P N)
                  (Operator.RelEnv.append Operator.RelEnv.empty ρN)
                  (Sum.elim (e ∘ v) fun t ↦ Fin.append (eRow x) (eCol y) (Fin.cast hdim t)) := by
              have hsum :
                  (Sum.elim (e ∘ v) fun t ↦ Fin.append (eRow x) (eCol y) (Fin.cast hdim t)) =
                  e ∘ Sum.elim v (fun t ↦ Fin.append x y (Fin.cast hdim t)) := by
                funext u
                cases u with
                | inl a => rfl
                | inr b =>
                  dsimp only [Sum.elim_inr, Function.comp_apply, eRow, eCol,
                    Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply]
                  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) (Fin.cast hdim b) <;>
                    simp [Fin.append_left, Fin.append_right] <;> rfl
              rw [hsum]
              exact ih s (Operator.RelEnv.append Operator.RelEnv.empty ρM)
                (Operator.RelEnv.append Operator.RelEnv.empty ρN)
                (fun r zs ↦ by
                  change zs ∈ ρM r ↔ (e ∘ zs) ∈ ρN r
                  exact hρ r zs) _
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h2) h1
            · rfl
          rw [hsub, Matrix.rank_submatrix]
        have hfun : (fun i ↦ (fprSlotMatrix hp dims
              (fun s δ xs ↦ (body s).Realize (fprInterp P M)
                (Operator.RelEnv.append δ ρM) (Sum.elim v xs))
                i).rank) =
            (fun i ↦ (fprSlotMatrix hp dims
              (fun s δ xs ↦ (body s).Realize (fprInterp P N)
                (Operator.RelEnv.append δ ρN)
                (Sum.elim (e ∘ v) xs)) i).rank) := funext hrank_eq
        rw [hfun]
      · have hnotN : ¬ Finite N := fun h ↦ hfinM (Finite.of_equiv N e.symm.toEquiv)
        rw [dite_eq_right_of_eq_false (eq_false hfinM), dite_eq_right_of_eq_false (eq_false hnotN)]

/-- Every `FPR_P`-definable class is closed under isomorphism. -/
theorem FPRDefinable.isoClosed {L : Language.{0, 0}} {P : Set ℕ}
    {K : Set (Bundled.{0} L.Structure)} (hK : FPRDefinable P K) : IsoClosed K := by
  refine IsoClosed.of_forall_imp fun M N _ e hM ↦ ?_
  have : Finite N := Finite.of_equiv M e.toEquiv
  obtain ⟨φ, hφ⟩ := hK
  rw [hφ M] at hM
  rw [hφ N]
  have heq : (e ∘ Empty.elim : Empty → N) = Empty.elim := funext fun x ↦ Empty.elim x
  have h1 := (fprFormula_realize_equiv e φ Operator.RelEnv.empty Operator.RelEnv.empty
    (fun r ↦ nomatch r) Empty.elim).mp hM
  rwa [heq] at h1

/-! ### Pullback of `FPR_P` Formulas along Parameterized `FPR_P`-Interpretations -/

/-- A `d`-dimensional `FPR_P`-interpretation of a relational signature `L'` in `L`, optionally
parameterized by free variables `π` (set `π = Empty` for parameter-free reductions). -/
structure FPRInterpretation (L L' : Language.{0, 0}) (P : Set ℕ) (d : ℕ) (π : Type := Empty) where
  /-- Formula defining the `d`-tuple domain inside `M^d`. -/
  domain : FPRFormula L P [] (π ⊕ Fin d)
  /-- Formula defining each `n`-ary relation of `L'` on `n` tuples of length `d`. -/
  rel : ∀ {n : ℕ}, L'.Relations n → FPRFormula L P [] (π ⊕ (Fin n × Fin d))

/-- The interpreted `L'`-structure on `{x : Fin d → M // I.domain x}` at parameter `p : π → M`. -/
abbrev FPRInterpretation.Model {L L' : Language.{0, 0}} {P : Set ℕ} {d : ℕ} {π : Type}
    (I : FPRInterpretation L L' P d π) (M : Type*) [L.Structure M] (p : π → M) : Type _ :=
  {x : Fin d → M // I.domain.Realize (fprInterp P M) Operator.RelEnv.empty (Sum.elim p x)}

instance instFiniteFPRInterpretationModel {L L' : Language.{0, 0}} {P : Set ℕ} {d : ℕ} {π : Type}
    (I : FPRInterpretation L L' P d π) (M : Type*) [L.Structure M] [Finite M] (p : π → M) :
    Finite (I.Model M p) :=
  Subtype.finite

instance instStructureFPRInterpretationModel {L L' : Language.{0, 0}} [L'.IsRelational]
    {P : Set ℕ} {d : ℕ} {π : Type} (I : FPRInterpretation L L' P d π) (M : Type*) [L.Structure M]
    (p : π → M) : L'.Structure (I.Model M p) where
  funMap fn := isEmptyElim fn
  RelMap R xs :=
    (I.rel R).Realize (fprInterp P M) Operator.RelEnv.empty (Sum.elim p fun q ↦ (xs q.1).1 q.2)

private def liftRel {Γ₁ Γ₂ : List ℕ} : (Δ : List ℕ) →
    (∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) →
    ∀ {k}, Operator.RelVar (Δ ++ Γ₁) k → Operator.RelVar (Δ ++ Γ₂) k
  | [], f, _, r => f r
  | _ :: _, _, _, .here => .here
  | _ :: Δ, f, _, .there r => .there (liftRel Δ f r)

private theorem liftRel_split {Γ₁ Γ₂ : List ℕ} (Δ : List ℕ)
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) {k : ℕ}
    (r : Operator.RelVar (Δ ++ Γ₁) k) :
    (liftRel Δ f r).split Δ = Sum.map id (fun r' ↦ f r') (r.split Δ) := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih =>
    cases r with
    | here => rfl
    | there r =>
      simp only [liftRel, Operator.RelVar.split, ih]
      cases r.split Δ <;> rfl

private def fprMapRelVar {L : Language.{0, 0}} {P : Set ℕ} {Γ₁ Γ₂ : List ℕ}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) :
    {α : Type} → FPRFormula L P Γ₁ α → FPRFormula L P Γ₂ α
  | _, .ofFO φ => .ofFO φ
  | _, .rel r args => .rel (f r) args
  | _, .neg φ => .neg (fprMapRelVar f φ)
  | _, .conj φ ψ => .conj (fprMapRelVar f φ) (fprMapRelVar f ψ)
  | _, .ex φ => .ex (fprMapRelVar f φ)
  | _, .op o body args =>
      .op o (fun i ↦ fprMapRelVar (liftRel ((fprShape P o).binder i).relations f) (body i)) args

private theorem realize_fprMapRelVar {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ₁ Γ₂ : List ℕ} (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    {α : Type} (φ : FPRFormula L P Γ₁ α) (ρ : Operator.RelEnv Γ₂ M) (v : α → M) :
    (fprMapRelVar f φ).Realize (fprInterp P M) ρ v ↔
      φ.Realize (fprInterp P M) (fun {_} r ↦ ρ (f r)) v := by
  induction φ generalizing Γ₂ with
  | ofFO _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact not_congr (ih f ρ v)
  | conj _ _ ih₁ ih₂ => exact and_congr (ih₁ f ρ v) (ih₂ f ρ v)
  | ex _ ih => exact exists_congr fun x ↦ ih f ρ _
  | op o body args ih =>
    have hbody : ∀ (i : Fin (fprShape P o).slots)
        (δ : Operator.RelEnv ((fprShape P o).binder i).relations M)
        (xs : Fin ((fprShape P o).binder i).vars → M),
        (fprMapRelVar (liftRel ((fprShape P o).binder i).relations f) (body i)).Realize
          (fprInterp P M) (Operator.RelEnv.append δ ρ) (Sum.elim v xs) ↔
        (body i).Realize (fprInterp P M)
          (Operator.RelEnv.append δ (fun {_} r ↦ ρ (f r))) (Sum.elim v xs) := by
      intro i δ xs
      rw [ih i _ (Operator.RelEnv.append δ ρ) (Sum.elim v xs)]
      have henv : (fun {k : ℕ} (r : Operator.RelVar (((fprShape P o).binder i).relations ++ _) k) ↦
            Operator.RelEnv.append δ ρ (liftRel ((fprShape P o).binder i).relations f r)) =
          (fun {k : ℕ} (r : Operator.RelVar (((fprShape P o).binder i).relations ++ _) k) ↦
            Operator.RelEnv.append δ (fun {_} r' ↦ ρ (f r')) r) := by
        funext k r
        simp only [Operator.RelEnv.append, liftRel_split]
        cases r.split ((fprShape P o).binder i).relations <;> rfl
      rw [henv]
    have hfun : (fun i δ xs ↦ (fprMapRelVar
            (liftRel ((fprShape P o).binder i).relations f) (body i)).Realize
          (fprInterp P M) (Operator.RelEnv.append δ ρ) (Sum.elim v xs)) =
        (fun i δ xs ↦ (body i).Realize (fprInterp P M)
          (Operator.RelEnv.append δ (fun {_} r ↦ ρ (f r))) (Sum.elim v xs)) := by
      funext i δ xs; exact propext (hbody i δ xs)
    simp only [fprMapRelVar, Operator.Formula.Realize]
    rw [hfun]

private def fprWeakenRel {L : Language.{0, 0}} {P : Set ℕ} {Γ : List ℕ} {α : Type}
    (φ : FPRFormula L P [] α) : FPRFormula L P Γ α :=
  fprMapRelVar (fun {k} (r : Operator.RelVar [] k) ↦ nomatch r) φ

private theorem realize_fprWeakenRel {L : Language.{0, 0}} {P : Set ℕ} {M : Type*} [L.Structure M]
    {Γ : List ℕ} {α : Type} (φ : FPRFormula L P [] α) (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (fprWeakenRel (Γ := Γ) φ).Realize (fprInterp P M) ρ v ↔
      φ.Realize (fprInterp P M) Operator.RelEnv.empty v := by
  rw [fprWeakenRel, realize_fprMapRelVar]
  have henv : (fun {k} (r : Operator.RelVar [] k) ↦ ρ (nomatch r)) =
      (fun {k} (r : Operator.RelVar [] k) ↦ Operator.RelEnv.empty r) := by
    funext k r; nomatch r
  rw [henv]

/-- Zero-padding preserves matrix rank over any field. -/
private theorem rank_zeroPad {K : Type*} [Field K] {α α' β β' : Type*}
    [Fintype β] [Fintype β']
    (eR : α ↪ α') (eC : β ↪ β') (A : Matrix α β K) (B : Matrix α' β' K)
    (hmatch : ∀ i j, B (eR i) (eC j) = A i j)
    (hzeroR : ∀ i' j', i' ∉ Set.range eR → B i' j' = 0)
    (hzeroC : ∀ i' j', j' ∉ Set.range eC → B i' j' = 0) :
    B.rank = A.rank := by
  classical
  let ι : (α → K) →ₗ[K] (α' → K) :=
    { toFun := fun v i' ↦ if h : ∃ i, eR i = i' then v h.choose else 0
      map_add' := fun v w ↦ funext fun i' ↦ by
        dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c v ↦ funext fun i' ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hι_inj : Function.Injective ι := by
    intro v w hvw
    funext i
    have hi := congrFun hvw (eR i)
    have hex : ∃ i₀, eR i₀ = eR i := ⟨i, rfl⟩
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left_of_eq_true (eq_true hex)] at hi
    have hch : hex.choose = i := eR.injective hex.choose_spec
    rwa [hch] at hi
  let π : (β' → K) →ₗ[K] (β → K) :=
    { toFun := fun w j ↦ w (eC j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_surj : Function.Surjective π := fun u ↦
    ⟨fun j' ↦ if h : ∃ j, eC j = j' then u h.choose else 0, funext fun j ↦ by
      have hex : ∃ j₀, eC j₀ = eC j := ⟨j, rfl⟩
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left_of_eq_true (eq_true hex)]
      rw [eC.injective hex.choose_spec]⟩
  have hfac : B.mulVecLin = ι.comp (A.mulVecLin.comp π) := by
    ext w i'
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply,
      ι, π, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hex : ∃ i, eR i = i'
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      obtain ⟨i, rfl⟩ := hex
      have hch : (⟨i, rfl⟩ : ∃ i₀, eR i₀ = eR i).choose = i :=
        eR.injective (⟨i, rfl⟩ : ∃ i₀, eR i₀ = eR i).choose_spec
      rw [hch]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image eC))]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ eC.injective hab)]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hmatch]
      · intro j' _ hj'
        have hnot : j' ∉ Set.range eC := by
          rintro ⟨j, rfl⟩; exact hj' (Finset.mem_image_of_mem eC (Finset.mem_univ j))
        simp [hzeroC (eR i) j' hnot]
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      have hnot : i' ∉ Set.range eR := fun ⟨i, hi⟩ ↦ hex ⟨i, hi⟩
      refine Finset.sum_eq_zero fun j' _ ↦ by simp [hzeroR i' j' hnot]
  rw [Matrix.rank, Matrix.rank, hfac]
  have hrange : LinearMap.range (ι.comp (A.mulVecLin.comp π)) =
      Submodule.map ι (LinearMap.range A.mulVecLin) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hπ_surj,
      Submodule.map_top]
  rw [hrange]
  exact (Submodule.equivMapOfInjective ι hι_inj (LinearMap.range A.mulVecLin)).symm.finrank_eq

/-- Scales relation-variable arities by `d` along a `d`-dimensional `FPR_P`-interpretation. -/
def mapRelVar (d : ℕ) :
    ∀ {Γ : List ℕ} {k : ℕ}, Operator.RelVar Γ k → Operator.RelVar (Γ.map (· * d)) (k * d)
  | _ :: _, _, .here => .here
  | _ :: _, _, .there r => .there (mapRelVar d r)

private def packTuple {k d : ℕ} {M : Type*} (xs : Fin k → Fin d → M) : Fin (k * d) → M :=
  fun idx ↦ xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

private def unpackTuple {k d : ℕ} {M : Type*} (ys : Fin (k * d) → M) : Fin k → Fin d → M :=
  fun i j ↦ ys (finProdFinEquiv (i, j))

private theorem unpack_pack {k d : ℕ} {M : Type*} (xs : Fin k → Fin d → M) :
    unpackTuple (packTuple xs) = xs := by
  funext i j; simp [unpackTuple, packTuple]

private theorem pack_unpack {k d : ℕ} {M : Type*} (ys : Fin (k * d) → M) :
    packTuple (unpackTuple ys) = ys := by
  funext idx
  simp only [packTuple, unpackTuple, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Encoding of a `k`-ary relation on `I.Model M p` as a `(k * d)`-ary relation on `M`. -/
def encodeRel {L L' : Language.{0, 0}} {P : Set ℕ} {d : ℕ} {π : Type}
    (I : FPRInterpretation L L' P d π) (M : Type*) [L.Structure M] (p : π → M)
    {k : ℕ} (R : Set (Fin k → I.Model M p)) : Set (Fin (k * d) → M) :=
  {ys | ∃ hdom : ∀ i : Fin k, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
      (Sum.elim p (unpackTuple ys i)), (fun i ↦ ⟨unpackTuple ys i, hdom i⟩) ∈ R}

/-- Pullback of a relational `L'`-bounded formula along `I`. -/
private def fprPullbackFO {L L' : Language.{0, 0}} [L'.IsRelational] {P : Set ℕ}
    {d : ℕ} {π : Type} (I : FPRInterpretation L L' P d π) :
    {α : Type} → {n : ℕ} → L'.BoundedFormula α n →
      FPRFormula L P [] (π ⊕ ((α ⊕ Fin n) × Fin d))
  | _, _, .falsum => fprFalse
  | _, _, .equal t₁ t₂ =>
      let v₁ := termVar t₁
      let v₂ := termVar t₂
      fprFinAnd fun j : Fin d ↦
        .ofFO (Term.equal (Term.var (Sum.inr (v₁, j))) (Term.var (Sum.inr (v₂, j))))
  | _, _, .rel R ts =>
      (I.rel R).relabel fun
        | .inl q => .inl q
        | .inr (i, j) => .inr (termVar (ts i), j)
  | _, _, .imp φ ψ => fprImp (fprPullbackFO I φ) (fprPullbackFO I ψ)
  | _, n, .all φ =>
      fprAllTuple d
        (fprImp
          (I.domain.relabel fun
            | .inl q => .inl (.inl q)
            | .inr j => .inr j)
          ((fprPullbackFO I φ).relabel fun
            | .inl q => .inl (.inl q)
            | .inr (.inl a, j) => .inl (.inr (.inl a, j))
            | .inr (.inr m, j) =>
                Fin.lastCases (.inr j) (fun k ↦ .inl (.inr (.inr k, j))) m))

private theorem realize_fprPullbackFO {L L' : Language.{0, 0}} [L'.IsRelational] {P : Set ℕ}
    {d : ℕ} {π : Type} (I : FPRInterpretation L L' P d π) {M : Type*} [L.Structure M]
    (p : π → M) :
    ∀ {α : Type} {n : ℕ} (φ : L'.BoundedFormula α n)
      (v : α → I.Model M p) (xs : Fin n → I.Model M p),
      (fprPullbackFO I φ).Realize (fprInterp P M) Operator.RelEnv.empty
        (Sum.elim p fun q ↦ (Sum.elim v xs q.1).1 q.2) ↔
      φ.Realize v xs := by
  intro α n φ
  induction φ with
  | falsum =>
    intro v xs
    simp [fprPullbackFO, fprFalse, Operator.Formula.realize_ofFO, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro v xs
    simp only [fprPullbackFO, realize_fprFinAnd, Operator.Formula.realize_ofFO,
      Formula.Realize, BoundedFormula.Realize]
    have ht : ∀ (t : L'.Term _), t.realize (Sum.elim v xs) = Sum.elim v xs (termVar t) := by
      intro t; cases t with
      | var x => rfl
      | func f _ => exact isEmptyElim f
    rw [ht t₁, ht t₂, Subtype.ext_iff]
    constructor
    · intro h; funext j; exact h j
    · intro h j; exact congrFun h j
  | rel R ts =>
    intro v xs
    simp only [fprPullbackFO, Operator.Formula.realize_relabel]
    have hts : ∀ i, (ts i).realize (Sum.elim v xs) = Sum.elim v xs (termVar (ts i)) := by
      intro i; cases ts i with
      | var x => rfl
      | func f _ => exact isEmptyElim f
    change (I.rel R).Realize (fprInterp P M) Operator.RelEnv.empty _ ↔
      (I.rel R).Realize (fprInterp P M) Operator.RelEnv.empty _
    have heq : (Sum.elim p fun q : (_ ⊕ Fin _) × Fin d ↦ (Sum.elim v xs q.1).1 q.2) ∘ (fun
          | .inl q => .inl q
          | .inr (i, j) => .inr (termVar (ts i), j)) =
        Sum.elim p fun q : Fin _ × Fin d ↦ ((ts q.1).realize (Sum.elim v xs)).1 q.2 := by
      funext u
      rcases u with q | ⟨i, j⟩
      · rfl
      · simp [hts i]
    rw [heq]
  | imp φ ψ ihφ ihψ =>
    intro v xs
    simp only [fprPullbackFO, realize_fprImp, BoundedFormula.realize_imp]
    exact imp_congr (ihφ v xs) (ihψ v xs)
  | all φ ih =>
    intro v xs
    simp only [fprPullbackFO, realize_fprAllTuple, realize_fprImp,
      Operator.Formula.realize_relabel, BoundedFormula.realize_all]
    constructor
    · intro h a
      have hdom : I.domain.Realize (fprInterp P M) Operator.RelEnv.empty (Sum.elim p a.1) := a.2
      have h1 := h a.1 (by
        have heq : (Sum.elim (Sum.elim p fun q : (_ ⊕ Fin _) × Fin d ↦ (Sum.elim v xs q.1).1 q.2)
            a.1) ∘ (fun | .inl q => .inl (.inl q) | .inr j => .inr j) = Sum.elim p a.1 := by
          funext u; cases u <;> rfl
        rwa [heq])
      have hsnoc : (Sum.elim (Sum.elim p fun q : (_ ⊕ Fin _) × Fin d ↦ (Sum.elim v xs q.1).1 q.2)
          a.1) ∘ (fun
            | .inl q => .inl (.inl q)
            | .inr (.inl b, j) => .inl (.inr (.inl b, j))
            | .inr (.inr m, j) => Fin.lastCases (.inr j) (fun k ↦ .inl (.inr (.inr k, j))) m) =
          Sum.elim p fun q : (_ ⊕ Fin _) × Fin d ↦ (Sum.elim v (Fin.snoc xs a) q.1).1 q.2 := by
        funext u
        rcases u with q | ⟨b | m, j⟩
        · rfl
        · rfl
        · refine Fin.lastCases ?_ ?_ m <;> simp
      rw [hsnoc] at h1
      exact (ih v (Fin.snoc xs a)).mp h1
    · intro h t hdom
      have hdom' : I.domain.Realize (fprInterp P M) Operator.RelEnv.empty (Sum.elim p t) := by
        have heq : (Sum.elim (Sum.elim p fun q : (_ ⊕ Fin _) × Fin d ↦ (Sum.elim v xs q.1).1 q.2)
            t) ∘ (fun | .inl q => .inl (.inl q) | .inr j => .inr j) = Sum.elim p t := by
          funext u; cases u <;> rfl
        rwa [heq] at hdom
      let a : I.Model M p := ⟨t, hdom'⟩
      have hsnoc : (Sum.elim (Sum.elim p fun q : (_ ⊕ Fin _) × Fin d ↦ (Sum.elim v xs q.1).1 q.2)
          t) ∘ (fun
            | .inl q => .inl (.inl q)
            | .inr (.inl b, j) => .inl (.inr (.inl b, j))
            | .inr (.inr m, j) => Fin.lastCases (.inr j) (fun k ↦ .inl (.inr (.inr k, j))) m) =
          Sum.elim p fun q : (_ ⊕ Fin _) × Fin d ↦ (Sum.elim v (Fin.snoc xs a) q.1).1 q.2 := by
        funext u
        rcases u with q | ⟨b | m, j⟩
        · rfl
        · rfl
        · refine Fin.lastCases ?_ ?_ m <;> simp [a]
      rw [hsnoc]
      exact (ih v (Fin.snoc xs a)).mpr (h a)

private def fprPullbackRankWrap {L : Language.{0, 0}} {P : Set ℕ} {d : ℕ} {π : Type}
    (dom : FPRFormula L P [] (π ⊕ Fin d)) {Γ : List ℕ} {α : Type} (r c : ℕ)
    (ψ : FPRFormula L P Γ (π ⊕ ((α ⊕ Fin (r + c)) × Fin d))) :
    FPRFormula L P Γ ((π ⊕ (α × Fin d)) ⊕ Fin (r * d + c * d)) :=
  let domRow : FPRFormula L P Γ ((π ⊕ (α × Fin d)) ⊕ Fin (r * d + c * d)) :=
    fprFinAnd fun i : Fin r ↦
      fprWeakenRel (dom.relabel fun
        | .inl p₀ => .inl (.inl p₀)
        | .inr j => .inr (Fin.castAdd (c * d) (finProdFinEquiv (i, j))))
  let domCol : FPRFormula L P Γ ((π ⊕ (α × Fin d)) ⊕ Fin (r * d + c * d)) :=
    fprFinAnd fun i : Fin c ↦
      fprWeakenRel (dom.relabel fun
        | .inl p₀ => .inl (.inl p₀)
        | .inr j => .inr (Fin.natAdd (r * d) (finProdFinEquiv (i, j))))
  .conj (.conj domRow domCol)
    (ψ.relabel fun
      | .inl p₀ => .inl (.inl p₀)
      | .inr (.inl a, j) => .inl (.inr (a, j))
      | .inr (.inr idx, j) =>
          Fin.addCases
            (fun i ↦ .inr (Fin.castAdd (c * d) (finProdFinEquiv (i, j))))
            (fun i ↦ .inr (Fin.natAdd (r * d) (finProdFinEquiv (i, j))))
            idx)

/-- Pullback of an arbitrary `FPR_P` formula along a parameterized `d`-dimensional
`FPR_P`-interpretation `I`. -/
def fprPullback {L L' : Language.{0, 0}} [L'.IsRelational] {P : Set ℕ} {d : ℕ} {π : Type}
    (I : FPRInterpretation L L' P d π) :
    {Γ : List ℕ} → {α : Type} → FPRFormula L' P Γ α →
      FPRFormula L P (Γ.map (· * d)) (π ⊕ (α × Fin d))
  | _, _, .ofFO φ =>
      fprWeakenRel ((fprPullbackFO I φ).relabel fun
        | .inl q => .inl q
        | .inr (.inl a, j) => .inr (a, j)
        | .inr (.inr j, _) => Fin.elim0 j)
  | _, _, .rel r args =>
      .rel (mapRelVar d r) fun idx ↦
        let p := finProdFinEquiv.symm idx
        Term.var (Sum.inr (termVar (args p.1), p.2))
  | _, _, .neg φ => .neg (fprPullback I φ)
  | _, _, .conj φ ψ => .conj (fprPullback I φ) (fprPullback I ψ)
  | _, _, .ex φ =>
      fprExTuple d
        (.conj
          (fprWeakenRel (I.domain.relabel fun
            | .inl q => .inl (.inl q)
            | .inr j => .inr j))
          ((fprPullback I φ).relabel fun
            | .inl q => .inl (.inl q)
            | .inr (none, j) => .inr j
            | .inr (some a, j) => .inl (.inr (a, j))))
  | _, _, .op (.ifp k) body args =>
      .op (.ifp (k * d))
        (fun _ ↦
          .conj
            (fprFinAnd fun i : Fin k ↦
              fprWeakenRel (I.domain.relabel fun
                | .inl q => .inl (.inl q)
                | .inr j => .inr (finProdFinEquiv (i, j))))
            ((fprPullback I (body 0)).relabel fun
              | .inl q => .inl (.inl q)
              | .inr (.inl a, j) => .inl (.inr (a, j))
              | .inr (.inr i, j) => .inr (finProdFinEquiv (i, j))))
        (fun idx ↦
          let p := finProdFinEquiv.symm idx
          Term.var (Sum.inr (termVar (args p.1), p.2)))
  | _, _, .op (.rankPred q hq hp m dims pred) body _ =>
      let dims' : Fin m → ℕ × ℕ := fun i ↦ ((dims i).1 * d, (dims i).2 * d)
      .op (.rankPred q hq hp m dims' pred)
        (fun s ↦
          let i : Fin m := ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩
          fprPullbackRankWrap I.domain (dims i).1 (dims i).2 (fprPullback I (body s)))
        Fin.elim0

private theorem realize_fprPullbackRankWrap {L L' : Language.{0, 0}} {P : Set ℕ}
    {d : ℕ} {π : Type} (I : FPRInterpretation L L' P d π) {M : Type*} [L.Structure M]
    (p : π → M) {Γ : List ℕ} {α : Type} {r c : ℕ}
    (ψ : FPRFormula L P (Γ.map (· * d)) (π ⊕ ((α ⊕ Fin (r + c)) × Fin d)))
    (ρ' : Operator.RelEnv (Γ.map (· * d)) M) (v : α → I.Model M p)
    (x' : Fin (r * d) → M) (y' : Fin (c * d) → M) :
    (fprPullbackRankWrap I.domain r c ψ).Realize (fprInterp P M) ρ'
        (Sum.elim (Sum.elim p fun q : α × Fin d ↦ (v q.1).1 q.2) (Fin.append x' y')) ↔
      (∀ i : Fin r, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
          (Sum.elim p (unpackTuple x' i))) ∧
      (∀ j : Fin c, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
          (Sum.elim p (unpackTuple y' j))) ∧
      ψ.Realize (fprInterp P M) ρ'
        (Sum.elim p fun q : (α ⊕ Fin (r + c)) × Fin d ↦ match q.1 with
          | .inl a => (v a).1 q.2
          | .inr idx => Fin.addCases (fun i ↦ unpackTuple x' i q.2)
              (fun j ↦ unpackTuple y' j q.2) idx) := by
  simp only [fprPullbackRankWrap, Operator.Formula.realize_conj, realize_fprFinAnd,
    realize_fprWeakenRel, Operator.Formula.realize_relabel, and_assoc]
  refine and_congr (forall_congr' fun i ↦ ?_) (and_congr (forall_congr' fun j ↦ ?_) ?_)
  · have heq : (Sum.elim (Sum.elim p fun q : α × Fin d ↦ (v q.1).1 q.2) (Fin.append x' y')) ∘
        (fun | .inl p₀ => .inl (.inl p₀)
             | .inr k => .inr (Fin.castAdd (c * d) (finProdFinEquiv (i, k)))) =
        Sum.elim p (unpackTuple x' i) := by
      funext u; rcases u with p₀ | k
      · rfl
      · simp [unpackTuple, Fin.append_left]
    rw [heq]
  · have heq : (Sum.elim (Sum.elim p fun q : α × Fin d ↦ (v q.1).1 q.2) (Fin.append x' y')) ∘
        (fun | .inl p₀ => .inl (.inl p₀)
             | .inr k => .inr (Fin.natAdd (r * d) (finProdFinEquiv (j, k)))) =
        Sum.elim p (unpackTuple y' j) := by
      funext u; rcases u with p₀ | k
      · rfl
      · simp [unpackTuple, Fin.append_right]
    rw [heq]
  · have heq : (Sum.elim (Sum.elim p fun q : α × Fin d ↦ (v q.1).1 q.2) (Fin.append x' y')) ∘
        (fun | .inl p₀ => .inl (.inl p₀)
             | .inr (.inl a, k) => .inl (.inr (a, k))
             | .inr (.inr idx, k) =>
                 Fin.addCases
                   (fun i ↦ .inr (Fin.castAdd (c * d) (finProdFinEquiv (i, k))))
                   (fun j ↦ .inr (Fin.natAdd (r * d) (finProdFinEquiv (j, k)))) idx) =
        Sum.elim p fun q : (α ⊕ Fin (r + c)) × Fin d ↦ match q.1 with
          | .inl a => (v a).1 q.2
          | .inr idx => Fin.addCases (fun i ↦ unpackTuple x' i q.2)
              (fun j ↦ unpackTuple y' j q.2) idx := by
      funext u
      rcases u with p₀ | ⟨a | idx, k⟩
      · rfl
      · rfl
      · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;>
          simp [unpackTuple, Fin.append_left, Fin.append_right]
    rw [heq]

/-- Semantic correctness of `fprPullback` on finite structures. -/
theorem realize_fprPullback {L L' : Language.{0, 0}} [L'.IsRelational] {P : Set ℕ} {d : ℕ}
    {π : Type} (I : FPRInterpretation L L' P d π) {M : Type*} [L.Structure M] [Finite M]
    (p : π → M) :
    ∀ {Γ : List ℕ} {α : Type} (φ : FPRFormula L' P Γ α)
      (ρ : Operator.RelEnv Γ (I.Model M p))
      (ρ' : Operator.RelEnv (Γ.map (· * d)) M),
      (∀ {k} (r : Operator.RelVar Γ k), ρ' (mapRelVar d r) = encodeRel I M p (ρ r)) →
      ∀ (v : α → I.Model M p),
      (fprPullback I φ).Realize (fprInterp P M) ρ' (Sum.elim p fun q ↦ (v q.1).1 q.2) ↔
      φ.Realize (fprInterp P (I.Model M p)) ρ v := by
  intro Γ α φ
  induction φ with
  | ofFO ψ =>
    intro ρ ρ' _ v
    simp only [fprPullback, realize_fprWeakenRel, Operator.Formula.realize_relabel,
      Operator.Formula.realize_ofFO]
    have h := realize_fprPullbackFO I p ψ v Fin.elim0
    have heq : (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) ∘ (fun
          | .inl q => .inl q
          | .inr (.inl a, j) => .inr (a, j)
          | .inr (.inr j, _) => Fin.elim0 j) =
        Sum.elim p fun q : (_ ⊕ Fin 0) × Fin d ↦ (Sum.elim v Fin.elim0 q.1).1 q.2 := by
      funext u
      rcases u with q | ⟨a | j, _⟩
      · rfl
      · rfl
      · exact Fin.elim0 j
    rw [heq]
    exact h
  | rel r args =>
    intro ρ ρ' hρ v
    simp only [fprPullback, Operator.Formula.realize_rel, hρ r, encodeRel, Set.mem_ofPred_eq]
    have hts : ∀ i, (args i).realize v = v (termVar (args i)) := by
      intro i; cases args i with
      | var x => rfl
      | func f _ => exact isEmptyElim f
    have hdom : ∀ i, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
        (Sum.elim p (unpackTuple
          (fun idx ↦ (Term.var (L := L) (Sum.inr (termVar (args (finProdFinEquiv.symm idx).1),
            (finProdFinEquiv.symm idx).2))).realize (Sum.elim p fun q ↦ (v q.1).1 q.2)) i)) := by
      intro i
      have hunp : unpackTuple
          (fun idx ↦ (Term.var (L := L) (Sum.inr (termVar (args (finProdFinEquiv.symm idx).1),
            (finProdFinEquiv.symm idx).2))).realize (Sum.elim p fun q ↦ (v q.1).1 q.2)) i =
          (v (termVar (args i))).1 := by
        funext j; simp [unpackTuple]
      rw [hunp]
      exact (v (termVar (args i))).2
    constructor
    · rintro ⟨hd, hmem⟩
      have heq : (fun i ↦ (args i).realize v) = (fun i ↦ ⟨_, hd i⟩) := by
        funext i
        apply Subtype.ext
        rw [hts i]
        funext j
        simp [unpackTuple]
      rwa [heq]
    · intro hmem
      refine ⟨hdom, ?_⟩
      have heq : (fun i ↦ (⟨_, hdom i⟩ : I.Model M p)) = (fun i ↦ (args i).realize v) := by
        funext i
        apply Subtype.ext
        rw [hts i]
        funext j
        simp [unpackTuple]
      rwa [heq]
  | neg ψ ih =>
    intro ρ ρ' hρ v
    simp only [fprPullback, Operator.Formula.realize_neg]
    exact not_congr (ih ρ ρ' hρ v)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro ρ ρ' hρ v
    simp only [fprPullback, Operator.Formula.realize_conj]
    exact and_congr (ih₁ ρ ρ' hρ v) (ih₂ ρ ρ' hρ v)
  | ex ψ ih =>
    intro ρ ρ' hρ v
    simp only [fprPullback, realize_fprExTuple, Operator.Formula.realize_conj,
      realize_fprWeakenRel, Operator.Formula.realize_relabel, Operator.Formula.realize_ex]
    constructor
    · rintro ⟨t, hdom, hbody⟩
      have hdom' : I.domain.Realize (fprInterp P M) Operator.RelEnv.empty (Sum.elim p t) := by
        have heq : (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) t) ∘
            (fun | .inl q => .inl (.inl q) | .inr j => .inr j) = Sum.elim p t := by
          funext u; cases u <;> rfl
        rwa [heq] at hdom
      refine ⟨⟨t, hdom'⟩, ?_⟩
      have heq : (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) t) ∘
          (fun | .inl q => .inl (.inl q) | .inr (none, j) => .inr j
               | .inr (some a, j) => .inl (.inr (a, j))) =
          Sum.elim p fun q : Option _ × Fin d ↦ (Option.elim q.1 ⟨t, hdom'⟩ v).1 q.2 := by
        funext u; rcases u with q | ⟨_ | a, j⟩ <;> rfl
      rw [heq] at hbody
      exact (ih ρ ρ' hρ _).mp hbody
    · rintro ⟨a, ha⟩
      refine ⟨a.1, ?_, ?_⟩
      · have heq : (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) a.1) ∘
            (fun | .inl q => .inl (.inl q) | .inr j => .inr j) = Sum.elim p a.1 := by
          funext u; cases u <;> rfl
        rw [heq]; exact a.2
      · have heq : (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) a.1) ∘
            (fun | .inl q => .inl (.inl q) | .inr (none, j) => .inr j
                 | .inr (some a', j) => .inl (.inr (a', j))) =
            Sum.elim p fun q : Option _ × Fin d ↦ (Option.elim q.1 a v).1 q.2 := by
          funext u; rcases u with q | ⟨_ | a', j⟩ <;> rfl
        rw [heq]
        exact (ih ρ ρ' hρ _).mpr ha
  | op o body args ih =>
    intro ρ ρ' hρ v
    cases o with
    | ifp k =>
      simp only [fprPullback, Operator.Formula.Realize, fprInterp]
      let stepM : Set (Fin (k * d) → M) → Set (Fin (k * d) → M) := fun S ↦
        {ys | (∀ i : Fin k, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
            (Sum.elim p (unpackTuple ys i))) ∧
          (fprPullback I (body 0)).Realize (fprInterp P M)
            (Operator.RelEnv.append (Operator.RelEnv.cons S Operator.RelEnv.empty) ρ')
            (Sum.elim p fun q ↦ match q.1 with
              | .inl a => (v a).1 q.2
              | .inr i => unpackTuple ys i q.2)}
      let stepI : Set (Fin k → I.Model M p) → Set (Fin k → I.Model M p) := fun R ↦
        {xs | (body 0).Realize (fprInterp P (I.Model M p))
          (Operator.RelEnv.append (Operator.RelEnv.cons R Operator.RelEnv.empty) ρ) (Sum.elim v xs)}
      have hstep_eq : (fun S ↦ {ys |
          (fprFinAnd fun i : Fin k ↦
              fprWeakenRel (I.domain.relabel fun
                | .inl q => .inl (.inl q)
                | .inr j => .inr (finProdFinEquiv (i, j)))).Realize
            (fprInterp P M)
            (Operator.RelEnv.append (Operator.RelEnv.cons S Operator.RelEnv.empty) ρ')
            (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) ys) ∧
          ((fprPullback I (body 0)).relabel fun
              | .inl q => .inl (.inl q)
              | .inr (.inl a, j) => .inl (.inr (a, j))
              | .inr (.inr i, j) => .inr (finProdFinEquiv (i, j))).Realize
            (fprInterp P M)
            (Operator.RelEnv.append (Operator.RelEnv.cons S Operator.RelEnv.empty) ρ')
            (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) ys)}) = stepM := by
        funext S
        ext ys
        simp only [Set.mem_ofPred_eq, realize_fprFinAnd,
          realize_fprWeakenRel, Operator.Formula.realize_relabel, stepM]
        refine and_congr (forall_congr' fun i ↦ ?_) ?_
        · have heq : (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) ys) ∘
              (fun | .inl q => .inl (.inl q) | .inr j => .inr (finProdFinEquiv (i, j))) =
              Sum.elim p (unpackTuple ys i) := by
            funext u; rcases u with q | j <;> rfl
          rw [heq]
        · refine (congrArg _ (funext fun u ↦ ?_)).to_iff
          rcases u with q | ⟨a | i, j⟩ <;> rfl
      rw [hstep_eq]
      have hiter : ∀ n, (fun S ↦ S ∪ stepM S)^[n] ∅ =
          encodeRel I M p ((fun R ↦ R ∪ stepI R)^[n] ∅) := by
        intro n
        induction n with
        | zero => ext ys; simp [encodeRel]
        | succ n ihn =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn]
          have hrel_step : ∀ {k'} (r : Operator.RelVar (k :: _) k'),
              Operator.RelEnv.append
                (Operator.RelEnv.cons (encodeRel I M p ((fun R ↦ R ∪ stepI R)^[n] ∅))
                  Operator.RelEnv.empty) ρ' (mapRelVar d r) =
              encodeRel I M p (Operator.RelEnv.append
                (Operator.RelEnv.cons ((fun R ↦ R ∪ stepI R)^[n] ∅)
                  Operator.RelEnv.empty) ρ r) := fun r ↦ by
            cases r with
            | here => rfl
            | there r' => exact hρ r'
          ext ys
          simp only [Set.mem_union, encodeRel, Set.mem_ofPred_eq, stepM, stepI]
          constructor
          · rintro (⟨hdom, hmem⟩ | ⟨hdom, hbody⟩)
            · exact ⟨hdom, Or.inl hmem⟩
            · refine ⟨hdom, Or.inr ?_⟩
              let xs : Fin k → I.Model M p := fun i ↦ ⟨unpackTuple ys i, hdom i⟩
              exact (ih 0 _ _ hrel_step (Sum.elim v xs)).mp
                ((congrArg (Operator.Formula.Realize (fprInterp P M) (fprPullback I (body 0)) _)
                  (funext fun u ↦ by rcases u with q | ⟨a | i, j⟩ <;> rfl)).mpr hbody)
          · rintro ⟨hdom, hmem | hbody⟩
            · exact Or.inl ⟨hdom, hmem⟩
            · refine Or.inr ⟨hdom, ?_⟩
              let xs : Fin k → I.Model M p := fun i ↦ ⟨unpackTuple ys i, hdom i⟩
              exact (congrArg (Operator.Formula.Realize (fprInterp P M) (fprPullback I (body 0)) _)
                (funext fun u ↦ by rcases u with q | ⟨a | i, j⟩ <;> rfl)).mp
                ((ih 0 _ _ hrel_step (Sum.elim v xs)).mpr hbody)
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (I.Model M p) := Fintype.ofFinite (I.Model M p)
      have hcard_le : Fintype.card (I.Model M p) ≤ Fintype.card M ^ d := by
        calc Fintype.card (I.Model M p)
            ≤ Fintype.card (Fin d → M) := Fintype.card_subtype_le _
          _ = Fintype.card M ^ d := by simp
      have hpow_le : Fintype.card (I.Model M p) ^ k ≤ Fintype.card M ^ (k * d) := by
        calc Fintype.card (I.Model M p) ^ k
            ≤ (Fintype.card M ^ d) ^ k := Nat.pow_le_pow_left hcard_le k
          _ = Fintype.card M ^ (k * d) := by rw [← pow_mul, mul_comm]
      have hfixM := ifpFixedPoint_eq_iterate (k := k * d) stepM
        (N := Fintype.card M ^ (k * d)) (by
          have hfeq : Fintype.ofFinite M = ‹Fintype M› := Subsingleton.elim _ _
          rw [hfeq])
      have hfixI := ifpFixedPoint_eq_iterate (k := k) stepI
        (N := Fintype.card M ^ (k * d)) (by
          have hfeq : Fintype.ofFinite (I.Model M p) = ‹Fintype (I.Model M p)› :=
            Subsingleton.elim _ _
          rw [hfeq]; exact hpow_le)
      rw [hfixM, hfixI, hiter]
      simp only [encodeRel, Set.mem_ofPred_eq]
      have hts : ∀ i, (args i).realize v = v (termVar (args i)) := by
        intro i; cases args i with
        | var x => rfl
        | func f _ => exact isEmptyElim f
      have hdom : ∀ i, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
          (Sum.elim p (unpackTuple
            (fun idx ↦ (Term.var (L := L) (Sum.inr (termVar (args (finProdFinEquiv.symm idx).1),
              (finProdFinEquiv.symm idx).2))).realize (Sum.elim p fun q ↦ (v q.1).1 q.2)) i)) := by
        intro i
        have hunp : unpackTuple
            (fun idx ↦ (Term.var (L := L) (Sum.inr (termVar (args (finProdFinEquiv.symm idx).1),
              (finProdFinEquiv.symm idx).2))).realize (Sum.elim p fun q ↦ (v q.1).1 q.2)) i =
            (v (termVar (args i))).1 := by
          funext j; simp [unpackTuple]
        rw [hunp]
        exact (v (termVar (args i))).2
      constructor
      · rintro ⟨hd, hmem⟩
        have heq : (fun i ↦ (args i).realize v) = (fun i ↦ ⟨_, hd i⟩) := by
          funext i; apply Subtype.ext; rw [hts i]; funext j; simp [unpackTuple]
        rwa [heq]
      · intro hmem
        refine ⟨hdom, ?_⟩
        have heq : (fun i ↦ (⟨_, hdom i⟩ : I.Model M p)) = (fun i ↦ (args i).realize v) := by
          funext i; apply Subtype.ext; rw [hts i]; funext j; simp [unpackTuple]
        rwa [heq]
    | rankPred q hq hp m dims pred =>
      simp only [fprPullback, Operator.Formula.Realize, fprInterp]
      rw [dite_eq_left_of_eq_true (eq_true ‹Finite M›),
        dite_eq_left_of_eq_true (eq_true (inferInstance : Finite (I.Model M p)))]
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (I.Model M p) := Fintype.ofFinite (I.Model M p)
      let _ : Fact q.Prime := ⟨hp⟩
      let dims' : Fin m → ℕ × ℕ := fun i ↦ ((dims i).1 * d, (dims i).2 * d)
      have hrank_eq : ∀ i : Fin m,
          (fprSlotMatrix hp dims'
            (fun s δ xs ↦ (fprPullbackRankWrap I.domain
                (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1
                (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2
                (fprPullback I (body s))).Realize
              (fprInterp P M) (Operator.RelEnv.append δ ρ')
              (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) xs)) i).rank =
          (fprSlotMatrix hp dims
            (fun s δ xs ↦ (body s).Realize (fprInterp P (I.Model M p))
              (Operator.RelEnv.append δ ρ) (Sum.elim v xs)) i).rank := by
        intro i
        let eR : (Fin (dims i).1 → I.Model M p) ↪ (Fin ((dims i).1 * d) → M) :=
          ⟨fun x ↦ packTuple (fun r ↦ (x r).1), fun x₁ x₂ h ↦ funext fun r ↦ Subtype.ext <| by
            have := congrArg unpackTuple h
            simpa [unpack_pack] using congrFun this r⟩
        let eC : (Fin (dims i).2 → I.Model M p) ↪ (Fin ((dims i).2 * d) → M) :=
          ⟨fun y ↦ packTuple (fun c ↦ (y c).1), fun y₁ y₂ h ↦ funext fun c ↦ Subtype.ext <| by
            have := congrArg unpackTuple h
            simpa [unpack_pack] using congrFun this c⟩
        have hslot : ∀ (s : Fin (m * q)) (j : Fin m)
            (hi : (⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩ : Fin m) = j)
            (x' : Fin ((dims j).1 * d) → M) (y' : Fin ((dims j).2 * d) → M),
            let hdim' : (dims' ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1 +
                (dims' ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2 =
                (dims' j).1 + (dims' j).2 :=
              congrArg (fun k : Fin m ↦ (dims' k).1 + (dims' k).2) hi
            let hdim : (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1 +
                (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2 =
                (dims j).1 + (dims j).2 :=
              congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi
            ((fprPullbackRankWrap I.domain
                (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).1
                (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩).2
                (fprPullback I (body s))).Realize
              (fprInterp P M) (Operator.RelEnv.append Operator.RelEnv.empty ρ')
              (Sum.elim (Sum.elim p fun q ↦ (v q.1).1 q.2)
                fun t ↦ Fin.append x' y' (Fin.cast hdim' t))) ↔
            ∃ (hx : ∀ r : Fin (dims j).1,
                I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
                  (Sum.elim p (unpackTuple x' r)))
              (hy : ∀ c' : Fin (dims j).2,
                I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
                  (Sum.elim p (unpackTuple y' c'))),
              (body s).Realize (fprInterp P (I.Model M p))
                (Operator.RelEnv.append Operator.RelEnv.empty ρ)
                (Sum.elim v fun t ↦ Fin.append (fun r ↦ ⟨unpackTuple x' r, hx r⟩)
                  (fun c' ↦ ⟨unpackTuple y' c', hy c'⟩) (Fin.cast hdim t)) := by
          intro s j hi x' y'
          subst hi
          simp only [Fin.cast_refl, id_eq]
          rw [realize_fprPullbackRankWrap I p (fprPullback I (body s))
            (Operator.RelEnv.append Operator.RelEnv.empty ρ') v x' y']
          constructor
          · rintro ⟨hx, hy, hψ⟩
            refine ⟨hx, hy, (ih s (Operator.RelEnv.append Operator.RelEnv.empty ρ)
              (Operator.RelEnv.append Operator.RelEnv.empty ρ') (fun r ↦ hρ r)
              (Sum.elim v (Fin.append (fun r ↦ ⟨unpackTuple x' r, hx r⟩)
                (fun c' ↦ ⟨unpackTuple y' c', hy c'⟩)))).mp ?_⟩
            convert hψ using 1
            funext u; rcases u with p₀ | ⟨a | idx, k⟩
            · rfl
            · rfl
            · refine Fin.addCases (fun r ↦ ?_) (fun c' ↦ ?_) idx <;>
                simp [Fin.append_left, Fin.append_right]
          · rintro ⟨hx, hy, hψ⟩
            refine ⟨hx, hy, ?_⟩
            have hψ' := (ih s (Operator.RelEnv.append Operator.RelEnv.empty ρ)
              (Operator.RelEnv.append Operator.RelEnv.empty ρ') (fun r ↦ hρ r)
              (Sum.elim v (Fin.append (fun r ↦ ⟨unpackTuple x' r, hx r⟩)
                (fun c' ↦ ⟨unpackTuple y' c', hy c'⟩)))).mpr hψ
            convert hψ' using 1
            funext u; rcases u with p₀ | ⟨a | idx, k⟩
            · rfl
            · rfl
            · refine Fin.addCases (fun r ↦ ?_) (fun c' ↦ ?_) idx <;>
                simp [Fin.append_left, Fin.append_right]
        have hslot_idx : ∀ (c : Fin q),
            ∃ (hs : i.1 * q + c.1 < m * q),
              (⟨(i.1 * q + c.1) / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ hs)⟩ : Fin m) = i :=
          fun c ↦
            ⟨by have h1 : (i.1 + 1) * q ≤ m * q := Nat.mul_le_mul_right q i.2
                have h2 : i.1 * q + c.1 < (i.1 + 1) * q := by rw [Nat.succ_mul]; omega
                exact lt_of_lt_of_le h2 h1,
             Fin.ext (show (i.1 * q + c.1) / q = i.1 by
               rw [mul_comm i.1 q, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt c.2, add_zero])⟩
        let A : Matrix (Fin (dims i).1 → I.Model M p) (Fin (dims i).2 → I.Model M p) (ZMod q) :=
          fprSlotMatrix hp dims
            (fun s δ xs ↦ (body s).Realize (fprInterp P (I.Model M p))
              (Operator.RelEnv.append δ ρ) (Sum.elim v xs)) i
        let B : Matrix (Fin (dims' i).1 → M) (Fin (dims' i).2 → M) (ZMod q) :=
          fprSlotMatrix hp dims'
            (fun s δ xs ↦ (fprPullbackRankWrap I.domain _ _ (fprPullback I (body s))).Realize
              (fprInterp P M) (Operator.RelEnv.append δ ρ')
              (Sum.elim (Sum.elim p fun q : _ × Fin d ↦ (v q.1).1 q.2) xs)) i
        change B.rank = A.rank
        refine rank_zeroPad eR eC A B ?_ ?_ ?_
        · intro x y
          simp only [A, B, fprSlotMatrix]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          obtain ⟨hs, hi⟩ := hslot_idx c
          let s : Fin (m * q) := ⟨i.1 * q + c.1, hs⟩
          have hiff := hslot s i hi (eR x) (eC y)
          have hx_eq : unpackTuple (eR x) = fun r ↦ (x r).1 := unpack_pack (fun r ↦ (x r).1)
          have hy_eq : unpackTuple (eC y) = fun c' ↦ (y c').1 := unpack_pack (fun c' ↦ (y c').1)
          have hiff2 : (∃ (hx : ∀ r, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
                  (Sum.elim p (unpackTuple (eR x) r)))
                (hy : ∀ c', I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
                  (Sum.elim p (unpackTuple (eC y) c'))),
                (body s).Realize (fprInterp P (I.Model M p))
                  (Operator.RelEnv.append Operator.RelEnv.empty ρ)
                  (Sum.elim v fun t ↦ Fin.append (fun r ↦ ⟨unpackTuple (eR x) r, hx r⟩)
                    (fun c' ↦ ⟨unpackTuple (eC y) c', hy c'⟩)
                    (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t))) ↔
              (body s).Realize (fprInterp P (I.Model M p))
                (Operator.RelEnv.append Operator.RelEnv.empty ρ)
                (Sum.elim v fun t ↦ Fin.append x y
                  (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t)) := by
            constructor
            · rintro ⟨hx, hy, hψ⟩
              have hfx : (fun r ↦ (⟨unpackTuple (eR x) r, hx r⟩ : I.Model M p)) = x := by
                funext r; apply Subtype.ext; exact congrFun hx_eq r
              have hfy : (fun c' ↦ (⟨unpackTuple (eC y) c', hy c'⟩ : I.Model M p)) = y := by
                funext c'; apply Subtype.ext; exact congrFun hy_eq c'
              rwa [hfx, hfy] at hψ
            · intro hψ
              have hx : ∀ r, I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
                  (Sum.elim p (unpackTuple (eR x) r)) := fun r ↦ by
                rw [congrFun hx_eq r]; exact (x r).2
              have hy : ∀ c', I.domain.Realize (fprInterp P M) Operator.RelEnv.empty
                  (Sum.elim p (unpackTuple (eC y) c')) := fun c' ↦ by
                rw [congrFun hy_eq c']; exact (y c').2
              refine ⟨hx, hy, ?_⟩
              have hfx : (fun r ↦ (⟨unpackTuple (eR x) r, hx r⟩ : I.Model M p)) = x := by
                funext r; apply Subtype.ext; exact congrFun hx_eq r
              have hfy : (fun c' ↦ (⟨unpackTuple (eC y) c', hy c'⟩ : I.Model M p)) = y := by
                funext c'; apply Subtype.ext; exact congrFun hy_eq c'
              rwa [hfx, hfy]
          have htot := hiff.trans hiff2
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (htot.mp h1) h2
          · exact absurd (htot.mpr h2) h1
          · rfl
        · intro x' y' hx'
          simp only [B, fprSlotMatrix]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          obtain ⟨hs, hi⟩ := hslot_idx c
          have hnot : ¬ (fprPullbackRankWrap I.domain _ _
              (fprPullback I (body ⟨i.1 * q + c.1, hs⟩))).Realize
              (fprInterp P M) (Operator.RelEnv.append Operator.RelEnv.empty ρ')
              (Sum.elim (Sum.elim p fun q ↦ (v q.1).1 q.2) fun t ↦
                Fin.append x' y' (Fin.cast
                  (congrArg (fun k : Fin m ↦ (dims' k).1 + (dims' k).2) hi) t)) := fun h ↦ by
            obtain ⟨hx, _, _⟩ := (hslot ⟨i.1 * q + c.1, hs⟩ i hi x' y').mp h
            exact hx' ⟨fun r ↦ ⟨unpackTuple x' r, hx r⟩, pack_unpack x'⟩
          split_ifs with h
          · exact absurd h hnot
          · rfl
        · intro x' y' hy'
          simp only [B, fprSlotMatrix]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          obtain ⟨hs, hi⟩ := hslot_idx c
          have hnot : ¬ (fprPullbackRankWrap I.domain _ _
              (fprPullback I (body ⟨i.1 * q + c.1, hs⟩))).Realize
              (fprInterp P M) (Operator.RelEnv.append Operator.RelEnv.empty ρ')
              (Sum.elim (Sum.elim p fun q ↦ (v q.1).1 q.2) fun t ↦
                Fin.append x' y' (Fin.cast
                  (congrArg (fun k : Fin m ↦ (dims' k).1 + (dims' k).2) hi) t)) := fun h ↦ by
            obtain ⟨_, hy, _⟩ := (hslot ⟨i.1 * q + c.1, hs⟩ i hi x' y').mp h
            exact hy' ⟨fun c' ↦ ⟨unpackTuple y' c', hy c'⟩, pack_unpack y'⟩
          split_ifs with h
          · exact absurd h hnot
          · rfl
      exact (congrArg pred (funext hrank_eq)).to_iff

/-- `FPR_P`-definability pulls back along any parameter-free `FPR_P`-interpretation. -/
theorem FPRDefinable.of_fprInterpretation {L L' : Language.{0, 0}} [L'.IsRelational] {P : Set ℕ}
    {d : ℕ} (I : FPRInterpretation L L' P d Empty)
    {K : Set (Bundled.{0} L.Structure)} {K' : Set (Bundled.{0} L'.Structure)}
    (hred : ∀ (M : Bundled.{0} L.Structure) [Finite M],
      M ∈ K ↔ Bundled.of (c := L'.Structure) (I.Model M Empty.elim) ∈ K')
    (hK' : FPRDefinable P K') : FPRDefinable P K := by
  obtain ⟨φ, hφ⟩ := hK'
  refine ⟨(fprPullback I φ).relabel (fun | .inl e => e | .inr (e, _) => e), fun M _ ↦ ?_⟩
  have hmem := @hφ (Bundled.of (c := L'.Structure) (I.Model M Empty.elim))
    (instFiniteFPRInterpretationModel I M Empty.elim)
  rw [hred M, hmem]
  simp only [FPRSentence.Realize, Operator.Formula.realize_relabel]
  have h := realize_fprPullback (M := M) I Empty.elim φ Operator.RelEnv.empty Operator.RelEnv.empty
    (fun r ↦ nomatch r) Empty.elim
  have heq : Empty.elim ∘ (fun | .inl e => e | .inr (e, _) => e) =
      (Sum.elim Empty.elim fun q : Empty × Fin d ↦ (Empty.elim q.1 : I.Model M Empty.elim).1 q.2) :=
    funext fun u ↦ by rcases u with e | ⟨e, _⟩ <;> exact Empty.elim e
  rw [heq]
  exact h.symm

end Papers.arxiv_2407_09097
