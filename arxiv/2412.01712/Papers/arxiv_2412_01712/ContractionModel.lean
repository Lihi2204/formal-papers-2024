module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Yaroslav Petrukhin,
   "Bisequent Calculi for Neutral Free Logic with Definite Descriptions", arXiv:2412.01712,
   https://arxiv.org/abs/2412.01712. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01712.Calculus
import Papers.arxiv_2412_01712.Structural
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Counterexample Formulas and Three-Valued Height-Bounded Model for `(⇒ C |)`

This module defines the concrete counterexample bisequents `contrB₂` and `contrB` witnessing the
failure of height-preserving `(⇒ C |)` contraction in Lemma 6 (`main.tex:731-733`) of Indrzejczak
and Petrukhin (`arXiv:2412.01712`), gives the height-4 derivation `derivableH_contrB₂`, and builds
the 3-valued height-bounded invariant `ContractionAux.Bad` used to rule out height-4 derivations
of `contrB`.

## Main definitions

- `ddCtrBody`, `contrF`, `contrU`, `contrB₂`, `contrB`: counterexample formulas and bisequents.
- `ContractionAux.Val3`, `ContractionAux.evalV`, `ContractionAux.Bad`, `ContractionAux.StepClean`:
  unified 1-element / 2-element strong-Kleene height-bounded invariant for `k ≤ 3`.

## Main results

- `derivableH_contrB₂`: explicit height-4 derivation `DerivableH .strong 4 contrB₂`.
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Concrete counterexample formulas and height-4 derivation of `contrB₂` -/

/-- Definite-description body `¬¬(x = x)` used to refute height-preserving `(⇒ C |)`. -/
@[expose]
def ddCtrBody : BaseFormula 1 :=
  .neg (.neg (.eq (.bvar 0) (.bvar 0)))

/-- Formula characterization of `ddCtrBody`. -/
theorem ddCtrBody_eq : ddCtrBody = .neg (.neg (.eq (.bvar 0) (.bvar 0))) := rfl

/-- Definite-description identity `0 = ιx (¬¬(x = x))`. -/
@[expose]
def contrF : Sentence :=
  .eq (.param 0) (.iota ddCtrBody)

/-- Formula characterization of `contrF`. -/
theorem contrF_eq : contrF = .eq (.param 0) (.iota ddCtrBody) := rfl

/-- Universal hypothesis `∀x (¬(x = 0) → (0 = ιx (¬¬(x = x))))`. -/
@[expose]
def contrU : Sentence :=
  .all (.imp (.neg (.eq (.bvar 0) (.param 0))) (.eq (.param 0) (.iota ddCtrBody)))

/-- Formula characterization of `contrU`. -/
theorem contrU_eq :
    contrU = .all (.imp (.neg (.eq (.bvar 0) (.param 0))) (.eq (.param 0) (.iota ddCtrBody))) := rfl

/-- Uncontracted bisequent `E 0, U ⇒ F, F | ⇒`. -/
@[expose]
def contrB₂ : Bisequent :=
  ⟨.existsE (.param 0) ::ₘ contrU ::ₘ 0, contrF ::ₘ contrF ::ₘ 0, 0, 0⟩

/-- Contracted bisequent `E 0, U ⇒ F | ⇒`. -/
@[expose]
def contrB : Bisequent :=
  ⟨.existsE (.param 0) ::ₘ contrU ::ₘ 0, contrF ::ₘ 0, 0, 0⟩

/-- Bisequent characterization of `contrB`. -/
theorem contrB_eq : contrB = ⟨.existsE (.param 0) ::ₘ contrU ::ₘ 0, contrF ::ₘ 0, 0, 0⟩ := rfl

/-- `contrB₂` is derivable in `K₃` at height `4`. -/
theorem derivableH_contrB₂ : DerivableH .strong 4 contrB₂ := by
  have hfr : Bisequent.Fresh 1 contrB₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro χ hχ
      simp only [contrB₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ
      rcases hχ with rfl | rfl <;> simp [contrU, ddCtrBody]
    · intro χ hχ
      simp only [contrB₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ
      rcases hχ with rfl | rfl <;> simp [contrF, ddCtrBody]
    · intro χ hχ; simp [contrB₂] at hχ
    · intro χ hχ; simp [contrB₂] at hχ
  refine .ddDelta (a := 1) (by simp) hfr ?_ ?_
  · refine .negDelta (.negPi (.idRefl (t := .param 0) (by simp)
      (.ax (Or.inr (Or.inl ⟨.eq (.param 0) (.param 0), trivial, by simp, by simp⟩)))))
  · refine .allGamma (b := 1) (φ := .imp (.neg (.eq (.bvar 0) (.param 0)))
        (.eq (.param 0) (.iota ddCtrBody))) (by simp) (by simp [contrU]) ?_
    refine .impGammaStrong rfl ?_ ?_
    · refine .negSigma ?_
      exact .ax (Or.inr (Or.inl ⟨.eq (.param 1) (.param 0), trivial, by simp, by simp⟩))
    · exact (DerivableH.ax (Or.inr (Or.inl ⟨contrF, trivial,
        by simp [contrF], by simp [contrF]⟩))).mono (Nat.zero_le _)

namespace ContractionAux

/-! ### Unified 3-valued strong-Kleene semantics for `M₁` (`isM2 = false`) and `M_false` (`true`) -/

/-- Three-valued strong-Kleene truth value used in the height-bounded countermodel. -/
inductive Val3 where
  | t | u | f
  deriving DecidableEq

/-- Countermodel semantic auxiliary `Val3.neg`. -/
@[expose]
def Val3.neg : Val3 → Val3
  | .t => .f
  | .u => .u
  | .f => .t

@[simp] theorem Val3.neg_t : Val3.neg .t = .f := rfl
@[simp] theorem Val3.neg_u : Val3.neg .u = .u := rfl
@[simp] theorem Val3.neg_f : Val3.neg .f = .t := rfl

/-- Countermodel semantic auxiliary `Val3.and`. -/
@[expose]
def Val3.and : Val3 → Val3 → Val3
  | .t, .t => .t
  | .f, _ => .f
  | _, .f => .f
  | _, _ => .u

@[simp] theorem Val3.and_t_t : Val3.and .t .t = .t := rfl
@[simp] theorem Val3.and_f_left (b : Val3) : Val3.and .f b = .f := rfl
@[simp] theorem Val3.and_f_right (a : Val3) : Val3.and a .f = .f := by cases a <;> rfl
@[simp] theorem Val3.and_t_u : Val3.and .t .u = .u := rfl
@[simp] theorem Val3.and_u_t : Val3.and .u .t = .u := rfl
@[simp] theorem Val3.and_u_u : Val3.and .u .u = .u := rfl

/-- Countermodel semantic auxiliary `Val3.imp`. -/
@[expose]
def Val3.imp : Val3 → Val3 → Val3
  | .f, _ => .t
  | _, .t => .t
  | .t, .f => .f
  | _, _ => .u

@[simp] theorem Val3.imp_f_left (b : Val3) : Val3.imp .f b = .t := rfl
@[simp] theorem Val3.imp_t_right (a : Val3) : Val3.imp a .t = .t := by cases a <;> rfl
@[simp] theorem Val3.imp_t_f : Val3.imp .t .f = .f := rfl
@[simp] theorem Val3.imp_t_u : Val3.imp .t .u = .u := rfl
@[simp] theorem Val3.imp_u_f : Val3.imp .u .f = .u := rfl
@[simp] theorem Val3.imp_u_u : Val3.imp .u .u = .u := rfl

/-- Countermodel semantic auxiliary `domVal`. -/
@[expose]
def domVal (isM2 : Bool) (d : Bool) : Bool :=
  if isM2 then d else false

@[simp] theorem domVal_true (d : Bool) : domVal true d = d := rfl
@[simp] theorem domVal_false (d : Bool) : domVal false d = false := rfl

/-- Countermodel semantic auxiliary `evalBT`. -/
@[expose]
def evalBT (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) : BaseTerm n → Bool
  | .param a => domVal isM2 (env a)
  | .bvar i => domVal isM2 (ρ i)

@[simp] theorem evalBT_param (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) (a : ℕ) :
    evalBT isM2 env ρ (.param a) = domVal isM2 (env a) := rfl
@[simp] theorem evalBT_bvar (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) (i : Fin n) :
    evalBT isM2 env ρ (.bvar i) = domVal isM2 (ρ i) := rfl

/-- Countermodel semantic auxiliary `evalBF`. -/
@[expose]
def evalBF (isM2 : Bool) : ∀ {n : ℕ}, (ℕ → Bool) → (Fin n → Bool) → BaseFormula n → Bool
  | _, _, _, .pred _ _ _ => false
  | _, _, _, .existsE _ => true
  | _, env, ρ, .eq t₁ t₂ => evalBT isM2 env ρ t₁ == evalBT isM2 env ρ t₂
  | _, env, ρ, .neg φ => !(evalBF isM2 env ρ φ)
  | _, env, ρ, .and φ ψ => evalBF isM2 env ρ φ && evalBF isM2 env ρ ψ
  | _, env, ρ, .imp φ ψ => !(evalBF isM2 env ρ φ) || evalBF isM2 env ρ ψ
  | _, env, ρ, .all φ =>
      if isM2 then
        evalBF isM2 env (Fin.cons false ρ) φ && evalBF isM2 env (Fin.cons true ρ) φ
      else
        evalBF isM2 env (Fin.cons false ρ) φ

/-- Countermodel semantic auxiliary `evalT`. -/
@[expose]
noncomputable def evalT (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) :
    Term n → Option Bool
  | .param a => some (domVal isM2 (env a))
  | .bvar i => some (domVal isM2 (ρ i))
  | .iota ψ =>
      @ite _ (ψ = ddCtrBody) (Classical.propDecidable _)
        (if isM2 then some false else none)
        (if isM2 then
          match evalBF true env (fun _ ↦ false) ψ, evalBF true env (fun _ ↦ true) ψ with
          | true, false => some false
          | false, true => some true
          | _, _ => none
        else
          if evalBF false env (fun _ ↦ false) ψ then some false else none)

@[simp] theorem evalT_param (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) (a : ℕ) :
    evalT isM2 env ρ (.param a) = some (domVal isM2 (env a)) := rfl
@[simp] theorem evalT_bvar (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) (i : Fin n) :
    evalT isM2 env ρ (.bvar i) = some (domVal isM2 (ρ i)) := rfl
@[simp] theorem evalT_iota_ddCtrBody_true {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) :
    evalT true env ρ (.iota ddCtrBody) = some false := by
  simp [evalT]
@[simp] theorem evalT_iota_ddCtrBody_false {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) :
    evalT false env ρ (.iota ddCtrBody) = none := by
  simp [evalT]

/-- Explicit equation for `evalT` on definite descriptions. -/
theorem evalT_iota (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool) (ψ : BaseFormula 1) :
    evalT isM2 env ρ (.iota ψ) =
      @ite _ (ψ = ddCtrBody) (Classical.propDecidable _)
        (if isM2 then some false else none)
        (if isM2 then
          match evalBF true env (fun _ ↦ false) ψ, evalBF true env (fun _ ↦ true) ψ with
          | true, false => some false
          | false, true => some true
          | _, _ => none
        else
          if evalBF false env (fun _ ↦ false) ψ then some false else none) := rfl

/-- Countermodel semantic auxiliary `evalV`. -/
@[expose]
noncomputable def evalV (isM2 : Bool) :
    ∀ {n : ℕ}, (ℕ → Bool) → (Fin n → Bool) → Formula n → Val3
  | _, env, ρ, .pred _ _ ts =>
      @ite _ (∀ i, (evalT isM2 env ρ (ts i)).isSome) (Classical.propDecidable _) .f .u
  | _, env, ρ, .existsE t =>
      if (evalT isM2 env ρ t).isSome then .t else .f
  | _, env, ρ, .eq t₁ t₂ =>
      match evalT isM2 env ρ t₁, evalT isM2 env ρ t₂ with
      | some d₁, some d₂ => if d₁ == d₂ then .t else .f
      | _, _ => .u
  | _, env, ρ, .neg φ => (evalV isM2 env ρ φ).neg
  | _, env, ρ, .and φ ψ => (evalV isM2 env ρ φ).and (evalV isM2 env ρ ψ)
  | _, env, ρ, .imp φ ψ => (evalV isM2 env ρ φ).imp (evalV isM2 env ρ ψ)
  | _, env, ρ, .all φ =>
      if isM2 then
        (evalV isM2 env (Fin.cons false ρ) φ).and (evalV isM2 env (Fin.cons true ρ) φ)
      else
        evalV isM2 env (Fin.cons false ρ) φ

/-- Explicit equation for `evalV` on predicate atoms. -/
theorem evalV_pred (isM2 : Bool) {n k p : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (ts : Fin k → Term n) :
    evalV isM2 env ρ (.pred k p ts) =
      @ite _ (∀ i, (evalT isM2 env ρ (ts i)).isSome) (Classical.propDecidable _) .f .u := rfl
@[simp] theorem evalV_existsE (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (t : Term n) :
    evalV isM2 env ρ (.existsE t) = if (evalT isM2 env ρ t).isSome then .t else .f := rfl
@[simp] theorem evalV_eq (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (t₁ t₂ : Term n) :
    evalV isM2 env ρ (.eq t₁ t₂) =
      match evalT isM2 env ρ t₁, evalT isM2 env ρ t₂ with
      | some d₁, some d₂ => if d₁ == d₂ then .t else .f
      | _, _ => .u := rfl
@[simp] theorem evalV_neg (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (φ : Formula n) :
    evalV isM2 env ρ (.neg φ) = (evalV isM2 env ρ φ).neg := rfl
@[simp] theorem evalV_and (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (φ ψ : Formula n) :
    evalV isM2 env ρ (.and φ ψ) = (evalV isM2 env ρ φ).and (evalV isM2 env ρ ψ) := rfl
@[simp] theorem evalV_imp (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (φ ψ : Formula n) :
    evalV isM2 env ρ (.imp φ ψ) = (evalV isM2 env ρ φ).imp (evalV isM2 env ρ ψ) := rfl
@[simp] theorem evalV_all (isM2 : Bool) {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (φ : Formula (n + 1)) :
    evalV isM2 env ρ (.all φ) =
      if isM2 then
        (evalV isM2 env (Fin.cons false ρ) φ).and (evalV isM2 env (Fin.cons true ρ) φ)
      else
        evalV isM2 env (Fin.cons false ρ) φ := rfl

/-- Countermodel invariant helper `evalBF_congr`. -/
theorem evalBF_congr {isM2 : Bool} {n : ℕ} {env₁ env₂ : ℕ → Bool} {ρ : Fin n → Bool}
    (φ : BaseFormula n) (h : ∀ a ∈ φ.params, env₁ a = env₂ a) :
    evalBF isM2 env₁ ρ φ = evalBF isM2 env₂ ρ φ := by
  have ht : ∀ {k : ℕ} {σ : Fin k → Bool} (t : BaseTerm k),
      (∀ a ∈ t.params, env₁ a = env₂ a) → evalBT isM2 env₁ σ t = evalBT isM2 env₂ σ t := by
    intro k σ t ht'; cases t with
    | param a => simp [evalBT, ht' a (by simp)]
    | bvar _ => rfl
  induction φ with
  | pred _ _ _ => rfl
  | existsE _ => rfl
  | eq t₁ t₂ =>
      simp only [evalBF]
      rw [ht t₁ (fun a ha ↦ h a (by simp [ha])), ht t₂ (fun a ha ↦ h a (by simp [ha]))]
  | neg _ ih => simp [evalBF, ih (fun a ha ↦ h a (by simp [ha]))]
  | and _ _ ih₁ ih₂ =>
      simp only [evalBF]
      rw [ih₁ (fun a ha ↦ h a (by simp [ha])), ih₂ (fun a ha ↦ h a (by simp [ha]))]
  | imp _ _ ih₁ ih₂ =>
      simp only [evalBF]
      rw [ih₁ (fun a ha ↦ h a (by simp [ha])), ih₂ (fun a ha ↦ h a (by simp [ha]))]
  | all _ ih =>
      simp only [evalBF]
      split
      · rw [ih (ρ := Fin.cons false ρ) (fun a ha ↦ h a (by simp [ha])),
            ih (ρ := Fin.cons true ρ) (fun a ha ↦ h a (by simp [ha]))]
      · rw [ih (ρ := Fin.cons false ρ) (fun a ha ↦ h a (by simp [ha]))]

/-- Countermodel invariant helper `evalT_congr`. -/
theorem evalT_congr {isM2 : Bool} {n : ℕ} {env₁ env₂ : ℕ → Bool} {ρ : Fin n → Bool}
    (t : Term n) (h : ∀ a ∈ t.params, env₁ a = env₂ a) :
    evalT isM2 env₁ ρ t = evalT isM2 env₂ ρ t := by
  cases t with
  | param a => simp [evalT, h a (by simp)]
  | bvar _ => rfl
  | iota ψ =>
      have hψ : ∀ a ∈ ψ.params, env₁ a = env₂ a := fun a ha ↦ h a (by simp [ha])
      simp only [evalT]; split
      · rfl
      · split
        · rw [evalBF_congr ψ hψ, evalBF_congr ψ hψ]
        · rw [evalBF_congr ψ hψ]

/-- Countermodel invariant helper `evalV_congr`. -/
theorem evalV_congr {isM2 : Bool} {n : ℕ} {env₁ env₂ : ℕ → Bool} {ρ : Fin n → Bool}
    (φ : Formula n) (h : ∀ a ∈ φ.params, env₁ a = env₂ a) :
    evalV isM2 env₁ ρ φ = evalV isM2 env₂ ρ φ := by
  induction φ with
  | pred _ _ ts =>
      simp only [evalV]
      have hts : ∀ i, evalT isM2 env₁ ρ (ts i) = evalT isM2 env₂ ρ (ts i) := fun i ↦
        evalT_congr (ts i) (fun a ha ↦ h a (by
          simp only [Formula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨i, ha⟩))
      simp [hts]
  | existsE t => simp [evalV, evalT_congr t (fun a ha ↦ h a (by simp [ha]))]
  | eq t₁ t₂ =>
      simp only [evalV]
      rw [evalT_congr t₁ (fun a ha ↦ h a (by simp [ha])),
          evalT_congr t₂ (fun a ha ↦ h a (by simp [ha]))]
  | neg _ ih => simp [evalV, ih (fun a ha ↦ h a (by simp [ha]))]
  | and _ _ ih₁ ih₂ =>
      simp only [evalV]
      rw [ih₁ (fun a ha ↦ h a (by simp [ha])), ih₂ (fun a ha ↦ h a (by simp [ha]))]
  | imp _ _ ih₁ ih₂ =>
      simp only [evalV]
      rw [ih₁ (fun a ha ↦ h a (by simp [ha])), ih₂ (fun a ha ↦ h a (by simp [ha]))]
  | all _ ih =>
      simp only [evalV]; split
      · rw [ih (ρ := Fin.cons false ρ) (fun a ha ↦ h a (by simp [ha])),
            ih (ρ := Fin.cons true ρ) (fun a ha ↦ h a (by simp [ha]))]
      · rw [ih (ρ := Fin.cons false ρ) (fun a ha ↦ h a (by simp [ha]))]

/-- Countermodel invariant helper `evalV_toFormula`. -/
theorem evalV_toFormula {isM2 : Bool} {n : ℕ} (env : ℕ → Bool) (ρ : Fin n → Bool)
    (φ : BaseFormula n) :
    evalV isM2 env ρ φ.toFormula = if evalBF isM2 env ρ φ then .t else .f := by
  have ht : ∀ {k : ℕ} (σ : Fin k → Bool) (t : BaseTerm k),
      evalT isM2 env σ t.toTerm = some (evalBT isM2 env σ t) := by
    intro k σ t; cases t <;> rfl
  induction φ with
  | pred _ _ ts => simp [evalV, evalBF, ht]
  | existsE t => simp [evalBF, ht]
  | eq t₁ t₂ => simp [evalBF, ht]
  | neg φ ih =>
      simp only [BaseFormula.toFormula_neg, evalV, evalBF, ih]
      by_cases h : evalBF isM2 env ρ φ = true <;> simp [h, Val3.neg]
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_and, evalV, evalBF, ih₁, ih₂]
      by_cases h1 : evalBF isM2 env ρ φ = true <;>
        by_cases h2 : evalBF isM2 env ρ ψ = true <;> simp [h1, h2, Val3.and]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_imp, evalV, evalBF, ih₁, ih₂]
      by_cases h1 : evalBF isM2 env ρ φ = true <;>
        by_cases h2 : evalBF isM2 env ρ ψ = true <;> simp [h1, h2, Val3.imp]
  | all φ ih =>
      simp only [BaseFormula.toFormula_all, evalV, evalBF]; split
      · rw [ih, ih]
        by_cases h1 : evalBF isM2 env (Fin.cons false ρ) φ = true <;>
          by_cases h2 : evalBF isM2 env (Fin.cons true ρ) φ = true <;> simp [h1, h2, Val3.and]
      · rw [ih]

/-- Countermodel invariant helper `evalBF_bind`. -/
theorem evalBF_bind {isM2 : Bool} {n m : ℕ} (env : ℕ → Bool) (σ : Fin m → Bool)
    (ρ : Fin n → BaseTerm m) (φ : BaseFormula n) :
    evalBF isM2 env σ (φ.bind ρ) = evalBF isM2 env (fun i ↦ evalBT isM2 env σ (ρ i)) φ := by
  have hbt : ∀ {k l : ℕ} (τ : Fin l → Bool) (f : Fin k → BaseTerm l) (t : BaseTerm k),
      evalBT isM2 env τ (t.bind f) = evalBT isM2 env (fun i ↦ evalBT isM2 env τ (f i)) t := by
    intro k l τ f t; cases t with
    | param _ => rfl
    | bvar i =>
        simp only [BaseTerm.bind_bvar, evalBT]
        cases f i <;> cases isM2 <;> rfl
  have hlift : ∀ {k l : ℕ} (d : Bool) (τ : Fin l → Bool) (f : Fin k → BaseTerm l),
      (fun i ↦ evalBT isM2 env (Fin.cons d τ) (BaseTerm.liftEnv f i)) =
        Fin.cons (domVal isM2 d) (fun i ↦ evalBT isM2 env τ (f i)) := by
    intro k l d τ f; funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    simp only [BaseTerm.liftEnv_succ, Fin.cons_succ]
    cases hf : f j with
    | param _ => rfl
    | bvar _ => simp [evalBT]
  have hdom : ∀ {k : ℕ} (τ₁ τ₂ : Fin k → Bool),
      (∀ i, domVal isM2 (τ₁ i) = domVal isM2 (τ₂ i)) →
      ∀ (χ : BaseFormula k), evalBF isM2 env τ₁ χ = evalBF isM2 env τ₂ χ := by
    intro k τ₁ τ₂ hτ χ
    induction χ with
    | pred _ _ _ => rfl
    | existsE _ => rfl
    | eq t₁ t₂ =>
        have h1 : evalBT isM2 env τ₁ t₁ = evalBT isM2 env τ₂ t₁ := by
          cases t₁ with | param _ => rfl | bvar i => exact hτ i
        have h2 : evalBT isM2 env τ₁ t₂ = evalBT isM2 env τ₂ t₂ := by
          cases t₂ with | param _ => rfl | bvar i => exact hτ i
        simp [evalBF, h1, h2]
    | neg _ ih => simp [evalBF, ih τ₁ τ₂ hτ]
    | and _ _ ih₁ ih₂ => simp [evalBF, ih₁ τ₁ τ₂ hτ, ih₂ τ₁ τ₂ hτ]
    | imp _ _ ih₁ ih₂ => simp [evalBF, ih₁ τ₁ τ₂ hτ, ih₂ τ₁ τ₂ hτ]
    | all _ ih =>
        have hcons : ∀ d : Bool, ∀ i,
            domVal isM2 (Fin.cons (α := fun _ ↦ Bool) d τ₁ i) =
              domVal isM2 (Fin.cons (α := fun _ ↦ Bool) d τ₂ i) := by
          intro d i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact hτ j
        simp only [evalBF]; split
        · rw [ih _ _ (hcons false), ih _ _ (hcons true)]
        · rw [ih _ _ (hcons false)]
  induction φ generalizing m with
  | pred _ _ _ => rfl
  | existsE _ => rfl
  | eq t₁ t₂ => simp [evalBF, hbt]
  | neg _ ih => simp [evalBF, ih]
  | and _ _ ih₁ ih₂ => simp [evalBF, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [evalBF, ih₁, ih₂]
  | all _ ih =>
      simp only [BaseFormula.bind_all, evalBF]; split
      · rw [ih, ih, hlift, hlift]
        congr 1
        · exact hdom _ _ (fun i ↦ Fin.cases (by simp [domVal]) (fun _ ↦ rfl) i) _
        · exact hdom _ _ (fun i ↦ Fin.cases (by simp [domVal]) (fun _ ↦ rfl) i) _
      · rw [ih, hlift]
        exact hdom _ _ (fun i ↦ Fin.cases (by simp [domVal]) (fun _ ↦ rfl) i) _

/-- Countermodel invariant helper `evalV_open₀_eq`. -/
theorem evalV_open₀_eq {isM2 : Bool} (env : ℕ → Bool) {t s : ClosedTerm}
    (hts : evalT isM2 env Fin.elim0 t = evalT isM2 env Fin.elim0 s) (A : Formula 1) :
    evalV isM2 env Fin.elim0 (A.open₀ t) = evalV isM2 env Fin.elim0 (A.open₀ s) := by
  have hgen : ∀ {n m : ℕ} (σ : Fin m → Bool) (ρ₁ ρ₂ : Fin n → Term m),
      (∀ i, evalT isM2 env σ (ρ₁ i) = evalT isM2 env σ (ρ₂ i)) →
      ∀ (χ : Formula n), evalV isM2 env σ (χ.bind ρ₁) = evalV isM2 env σ (χ.bind ρ₂) := by
    have ht : ∀ {k l : ℕ} (τ : Fin l → Bool) (f₁ f₂ : Fin k → Term l),
        (∀ i, evalT isM2 env τ (f₁ i) = evalT isM2 env τ (f₂ i)) →
        ∀ (u : Term k), evalT isM2 env τ (u.bind f₁) = evalT isM2 env τ (u.bind f₂) := by
      intro k l τ f₁ f₂ hf u; cases u with
      | param _ => rfl | bvar i => exact hf i | iota _ => rfl
    have hlift : ∀ {k l : ℕ} (d : Bool) (τ : Fin l → Bool) (f₁ f₂ : Fin k → Term l),
        (∀ i, evalT isM2 env τ (f₁ i) = evalT isM2 env τ (f₂ i)) →
        ∀ i, evalT isM2 env (Fin.cons d τ) (Term.liftEnv f₁ i) =
          evalT isM2 env (Fin.cons d τ) (Term.liftEnv f₂ i) := by
      have htl : ∀ {l : ℕ} (d : Bool) (τ : Fin l → Bool) (u : Term l),
          evalT isM2 env (Fin.cons d τ) u.lift = evalT isM2 env τ u := by
        intro l d τ u; cases u <;> rfl
      intro k l d τ f₁ f₂ hf i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Term.liftEnv_succ, htl]; exact hf j
    intro n m σ ρ₁ ρ₂ hρ χ
    induction χ generalizing m with
    | pred _ _ ts =>
        simp only [Formula.bind_pred, evalV]
        have hts' : ∀ i, evalT isM2 env σ ((ts i).bind ρ₁) = evalT isM2 env σ ((ts i).bind ρ₂) :=
          fun i ↦ ht σ ρ₁ ρ₂ hρ (ts i)
        simp [hts']
    | existsE u => simp [ht σ ρ₁ ρ₂ hρ]
    | eq u₁ u₂ => simp [ht σ ρ₁ ρ₂ hρ]
    | neg _ ih => simp [ih σ ρ₁ ρ₂ hρ]
    | and _ _ ih₁ ih₂ => simp [ih₁ σ ρ₁ ρ₂ hρ, ih₂ σ ρ₁ ρ₂ hρ]
    | imp _ _ ih₁ ih₂ => simp [ih₁ σ ρ₁ ρ₂ hρ, ih₂ σ ρ₁ ρ₂ hρ]
    | all _ ih =>
        simp only [Formula.bind_all, evalV]; split
        · rw [ih _ _ _ (hlift false σ ρ₁ ρ₂ hρ), ih _ _ _ (hlift true σ ρ₁ ρ₂ hρ)]
        · rw [ih _ _ _ (hlift false σ ρ₁ ρ₂ hρ)]
  exact hgen Fin.elim0 _ _ (fun _ ↦ hts) A

/-- Countermodel invariant helper `evalV_openParam`. -/
theorem evalV_openParam {isM2 : Bool} (env : ℕ → Bool) (b : ℕ) (φ : Formula 1) :
    evalV isM2 env Fin.elim0 (φ.openParam b) = evalV isM2 env (fun _ ↦ env b) φ := by
  have hgen : ∀ {n m : ℕ} (σ : Fin m → Bool) (ρ : Fin n → Term m) (d : Fin n → Bool),
      (∀ i, evalT isM2 env σ (ρ i) = some (domVal isM2 (d i))) →
      ∀ (χ : Formula n), evalV isM2 env σ (χ.bind ρ) = evalV isM2 env d χ := by
    have ht : ∀ {k l : ℕ} (τ : Fin l → Bool) (f : Fin k → Term l) (g : Fin k → Bool),
        (∀ i, evalT isM2 env τ (f i) = some (domVal isM2 (g i))) →
        ∀ (u : Term k), evalT isM2 env τ (u.bind f) = evalT isM2 env g u := by
      intro k l τ f g hf u; cases u with
      | param _ => rfl | bvar i => exact hf i | iota _ => rfl
    have hlift : ∀ {k l : ℕ} (x : Bool) (τ : Fin l → Bool) (f : Fin k → Term l) (g : Fin k → Bool),
        (∀ i, evalT isM2 env τ (f i) = some (domVal isM2 (g i))) →
        ∀ i, evalT isM2 env (Fin.cons x τ) (Term.liftEnv f i) =
          some (domVal isM2 (Fin.cons (α := fun _ ↦ Bool) x g i)) := by
      have htl : ∀ {l : ℕ} (x : Bool) (τ : Fin l → Bool) (u : Term l),
          evalT isM2 env (Fin.cons x τ) u.lift = evalT isM2 env τ u := by
        intro l x τ u; cases u <;> rfl
      intro k l x τ f g hf i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Term.liftEnv_succ, htl]; exact hf j
    intro n m σ ρ d hρ χ
    induction χ generalizing m with
    | pred _ _ ts =>
        simp only [Formula.bind_pred, evalV]
        have hts' : ∀ i, evalT isM2 env σ ((ts i).bind ρ) = evalT isM2 env d (ts i) :=
          fun i ↦ ht σ ρ d hρ (ts i)
        simp [hts']
    | existsE u => simp [evalV, ht σ ρ d hρ]
    | eq u₁ u₂ => simp [evalV, ht σ ρ d hρ]
    | neg _ ih => simp [evalV, ih σ ρ d hρ]
    | and _ _ ih₁ ih₂ => simp [evalV, ih₁ σ ρ d hρ, ih₂ σ ρ d hρ]
    | imp _ _ ih₁ ih₂ => simp [evalV, ih₁ σ ρ d hρ, ih₂ σ ρ d hρ]
    | all _ ih =>
        simp only [Formula.bind_all, evalV]; split
        · rw [ih _ _ _ (hlift false σ ρ d hρ), ih _ _ _ (hlift true σ ρ d hρ)]
        · rw [ih _ _ _ (hlift false σ ρ d hρ)]
  exact hgen Fin.elim0 _ (fun _ ↦ env b) (fun _ ↦ rfl) φ

/-! ### Polarity guard `NoIotaExists` and unified 4-level invariant `Bad` (`k ≤ 3`) -/

/-- Countermodel semantic auxiliary `NoIotaExists`. -/
@[expose]
def NoIotaExists : Bool → ∀ {n : ℕ}, Formula n → Prop
  | _, _, .pred _ _ _ => True
  | true, _, .existsE _ => True
  | false, _, .existsE (.iota _) => False
  | false, _, .existsE _ => True
  | _, _, .eq _ _ => True
  | side, _, .neg φ => NoIotaExists (!side) φ
  | side, _, .and φ ψ => NoIotaExists side φ ∧ NoIotaExists side ψ
  | side, _, .imp φ ψ => NoIotaExists (!side) φ ∧ NoIotaExists side ψ
  | side, _, .all φ => NoIotaExists side φ

/-- Countermodel invariant helper `noIotaExists_toFormula`. -/
theorem noIotaExists_toFormula {side : Bool} {n : ℕ} (φ : BaseFormula n) :
    NoIotaExists side φ.toFormula := by
  induction φ generalizing side with
  | pred _ _ _ => trivial
  | existsE t => cases side <;> cases t <;> trivial
  | eq _ _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | all _ ih => exact ih

/-- Countermodel invariant helper `noIotaExists_openParam`. -/
theorem noIotaExists_openParam {side : Bool} (b : ℕ) (φ : Formula 1)
    (h : NoIotaExists side φ) : NoIotaExists side (φ.openParam b) := by
  have hgen : ∀ {n m : ℕ} (ρ : Fin n → Term m), (∀ i ψ, ρ i ≠ .iota ψ) →
      ∀ (s : Bool) (χ : Formula n), NoIotaExists s χ → NoIotaExists s (χ.bind ρ) := by
    intro n m ρ hρ s χ
    induction χ generalizing m s with
    | pred _ _ _ => intro _; trivial
    | existsE t =>
        cases s
        · cases t with
          | param _ => intro _; trivial
          | bvar i =>
              intro _
              cases hri : ρ i with
              | param _ => simp [hri, NoIotaExists]
              | bvar _ => simp [hri, NoIotaExists]
              | iota ψ => exact False.elim (hρ i ψ hri)
          | iota _ => intro h; exact False.elim h
        · intro _; trivial
    | eq _ _ => intro _; trivial
    | neg _ ih => exact ih ρ hρ (!s)
    | and _ _ ih₁ ih₂ => intro ⟨h1, h2⟩; exact ⟨ih₁ ρ hρ s h1, ih₂ ρ hρ s h2⟩
    | imp _ _ ih₁ ih₂ => intro ⟨h1, h2⟩; exact ⟨ih₁ ρ hρ (!s) h1, ih₂ ρ hρ s h2⟩
    | all _ ih =>
        refine ih (Term.liftEnv ρ) (fun i ψ ↦ ?_) s
        refine Fin.cases (by simp) (fun j ↦ ?_) i
        simp only [Term.liftEnv_succ]
        cases hri : ρ j with
        | param _ => simp | bvar _ => simp
        | iota χ => exact False.elim (hρ j χ hri)
  exact hgen _ (fun _ _ h' ↦ by cases h') side φ h

/-- Countermodel semantic auxiliary `selfEq`. -/
abbrev selfEq (c : ℕ) : Sentence := .eq (.param c) (.param c)
/-- Formula characterization of `selfEq`. -/
theorem selfEq_eq (c : ℕ) : selfEq c = .eq (.param c) (.param c) := rfl
/-- Countermodel semantic auxiliary `nSelfEq`. -/
abbrev nSelfEq (c : ℕ) : Sentence := .neg (.eq (.param c) (.param c))
/-- Countermodel semantic auxiliary `nnSelfEq`. -/
abbrev nnSelfEq (c : ℕ) : Sentence := .neg (.neg (.eq (.param c) (.param c)))

/-- Countermodel semantic auxiliary `FreshEq`. -/
@[expose]
def FreshEq (a : ℕ) (φ : Sentence) (B : Bisequent) : Prop :=
  (∀ χ ∈ B.gamma, a ∈ χ.params → χ = φ) ∧ (∀ χ ∈ B.delta, a ∉ χ.params) ∧
  (∀ χ ∈ B.pi, a ∉ χ.params) ∧ (∀ χ ∈ B.sigma, a ∉ χ.params)

/-- Countermodel semantic auxiliary `Bad`. -/
@[expose]
def Bad (isM2 : Bool) (k : ℕ) (env : ℕ → Bool) (B : Bisequent) : Prop :=
  (k = 3 → ∀ c : ℕ, selfEq c ∉ B.gamma ∧ selfEq c ∉ B.pi) ∧
  (∀ φ ∈ B.gamma, NoIotaExists true φ ∧
    (evalV isM2 env Fin.elim0 φ = .t ∨
     (k ≤ 2 ∧ ∃ ψ, φ = .existsE (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) ∨
     (k ≤ 2 ∧ ∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) ∨
     (k ≤ 1 ∧ ∃ a ψ, φ = .eq (.param a) (.iota ψ) ∧
       evalT isM2 env Fin.elim0 (.iota ψ) = none ∧ φ ∉ B.delta ∧ φ ∉ B.sigma ∧
       (k = 1 → FreshEq a φ B)) ∨
     (∃ c, φ = nSelfEq c ∧ (k = 0 ∨ (k = 1 ∧ selfEq c ∉ B.gamma ∧ selfEq c ∉ B.pi))))) ∧
  (∀ φ ∈ B.pi, NoIotaExists true φ ∧
    (evalV isM2 env Fin.elim0 φ = .t ∨
     (∃ c, φ = nSelfEq c ∧ (k = 0 ∨ (k = 1 ∧ selfEq c ∉ B.gamma ∧ selfEq c ∉ B.pi))))) ∧
  (∀ φ ∈ B.delta, NoIotaExists false φ ∧
    ¬ (∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) ∧
    (evalV isM2 env Fin.elim0 φ = .f ∨
     (φ.IsAtomic ∧ evalV isM2 env Fin.elim0 φ = .u) ∨
     (∃ c, φ = nnSelfEq c ∧ (k ≤ 1 ∨ (k = 2 ∧ selfEq c ∉ B.gamma ∧ selfEq c ∉ B.pi))) ∨
     (k = 0 ∧ ∃ c, φ = selfEq c ∧ selfEq c ∉ B.gamma ∧ selfEq c ∉ B.pi))) ∧
  (∀ φ ∈ B.sigma, NoIotaExists false φ ∧
    ¬ (∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) ∧
    (evalV isM2 env Fin.elim0 φ = .f ∨
     (φ.IsAtomic ∧ evalV isM2 env Fin.elim0 φ = .u ∧ φ ∉ B.gamma ∧ φ ∉ B.pi) ∨
     (∃ c, φ = nnSelfEq c ∧ (k ≤ 1 ∨ (k = 2 ∧ selfEq c ∉ B.gamma ∧ selfEq c ∉ B.pi))) ∨
     (k = 0 ∧ ∃ c, φ = selfEq c ∧ selfEq c ∉ B.gamma ∧ selfEq c ∉ B.pi)))

/-- Guard indicating no `k = 1` fresh-equation, `k = 3` self-eq, or `selfEq c ∉ Γ ∪ Π` obligation
remains active on `B` (automatically produced by stepping down from `k + 1` to `k`). -/
@[expose]
def StepClean (isM2 : Bool) (k : ℕ) (env : ℕ → Bool) (B : Bisequent) : Prop :=
  k ≠ 3 ∧
  (k = 1 → ∀ χ ∈ B.gamma, ∀ a ψ, χ = .eq (.param a) (.iota ψ) →
    evalT isM2 env Fin.elim0 (.iota ψ) = none → False) ∧
  (k = 1 → ∀ c, nSelfEq c ∉ B.gamma ∧ nSelfEq c ∉ B.pi) ∧
  (k = 2 → ∀ c, nnSelfEq c ∉ B.delta ∧ nnSelfEq c ∉ B.sigma) ∧
  (k = 0 → ∀ c, selfEq c ∉ B.delta ∧ selfEq c ∉ B.sigma)

/-- Countermodel invariant helper `bad_not_axiom`. -/
theorem bad_not_axiom {isM2 : Bool} {k : ℕ} {env : ℕ → Bool} {B : Bisequent}
    (hB : Bad isM2 k env B) : ¬ IsAxiom B := by
  intro hax
  rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hpe, _, h1, h2⟩
  · have hg := (hB.2.1 ψ h1).2; have hs := hB.2.2.2.2 ψ h2
    rcases hg with ht | ⟨_, _, rfl, _⟩ | ⟨_, χ, rfl, htn⟩ | ⟨_, _, _, rfl, _, _, hns, _⟩ |
        ⟨_, rfl, _⟩
    · rcases hs.2.2 with hf | ⟨_, hu, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, hng, _⟩
      · rw [ht] at hf; cases hf
      · rw [ht] at hu; cases hu
      · exact hat
      · exact hng h1
    · exact hs.1
    · exact hs.2.1 ⟨χ, rfl, htn⟩
    · exact hns h2
    · exact hat
  · have hg := (hB.2.1 ψ h1).2; have hd := hB.2.2.2.1 ψ h2
    rcases hg with ht | ⟨_, _, rfl, _⟩ | ⟨_, χ, rfl, htn⟩ | ⟨_, _, _, rfl, _, hnd, _, _⟩ |
        ⟨_, rfl, _⟩
    · rcases hd.2.2 with hf | ⟨_, hu⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, hng, _⟩
      · rw [ht] at hf; cases hf
      · rw [ht] at hu; cases hu
      · exact hat
      · exact hng h1
    · exact hd.1
    · exact hd.2.1 ⟨χ, rfl, htn⟩
    · exact hnd h2
    · exact hat
  · have hp := (hB.2.2.1 ψ h1).2; have hs := (hB.2.2.2.2 ψ h2).2.2
    rcases hp with ht | ⟨_, rfl, _⟩
    · rcases hs with hf | ⟨_, hu, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _, hnp⟩
      · rw [ht] at hf; cases hf
      · rw [ht] at hu; cases hu
      · exact hat
      · exact hnp h1
    · exact hat
  · have hd := (hB.2.2.2.1 ψ h1).2.2; have hp := (hB.2.2.1 ψ h2).2
    have hat : ψ.IsAtomic := isAtomic_of_isPredOrEq hpe
    rcases hp with ht | ⟨_, rfl, _⟩
    · rcases hd with hf | ⟨_, hu⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _, hnp⟩
      · rw [ht] at hf; cases hf
      · rw [ht] at hu; cases hu
      · exact hat
      · exact hnp h2
    · exact hat

/-- Countermodel invariant helper `bad_step`. -/
theorem bad_step {isM2 : Bool} {k : ℕ} {env : ℕ → Bool} {B : Bisequent}
    (hk3 : k + 1 ≤ 3) (hB : Bad isM2 (k + 1) env B) :
    Bad isM2 k env B ∧ StepClean isM2 k env B := by
  refine ⟨⟨fun h ↦ by omega, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩,
    by omega, ?_, ?_, ?_, ?_⟩
  · have ⟨hn, hc⟩ := hB.2.1 φ hφ; refine ⟨hn, ?_⟩
    rcases hc with h1 | ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, a, ψ, h1, h2, h3, h4, _⟩ | ⟨c, rfl, h5⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨by omega, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, a, ψ, h1, h2, h3, h4, fun h ↦ by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, Or.inl (by omega)⟩)))
  · have ⟨hn, hc⟩ := hB.2.2.1 φ hφ; refine ⟨hn, ?_⟩
    rcases hc with h1 | ⟨c, rfl, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨c, rfl, Or.inl (by omega)⟩
  · have ⟨hn, hne, hc⟩ := hB.2.2.2.1 φ hφ; refine ⟨hn, hne, ?_⟩
    rcases hc with h1 | h2 | ⟨c, rfl, h3⟩ | ⟨h4, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (by omega)⟩))
    · omega
  · have ⟨hn, hne, hc⟩ := hB.2.2.2.2 φ hφ; refine ⟨hn, hne, ?_⟩
    rcases hc with h1 | h2 | ⟨c, rfl, h3⟩ | ⟨h4, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (by omega)⟩))
    · omega
  · intro hk1 χ hχ a ψ rfl htn
    have ⟨_, hc⟩ := hB.2.1 _ hχ
    rcases hc with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨hk, _⟩ | ⟨_, h, _⟩
    · simp [evalV, htn] at ht
    · cases h
    · cases h
    · omega
    · cases h
  · intro hk1 c; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have ⟨_, hc⟩ := hB.2.1 _ hm
      rcases hc with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩
      · simp [evalV, evalT, Val3.neg] at ht
      · cases h
      · cases h
      · cases h
      · omega
    · have ⟨_, hc⟩ := hB.2.2.1 _ hm
      rcases hc with ht | ⟨_, _, h⟩
      · simp [evalV, evalT, Val3.neg] at ht
      · omega
  · intro hk2 c; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have ⟨_, _, hc⟩ := hB.2.2.2.1 _ hm
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
      · simp [evalV, evalT, Val3.neg] at hf
      · exact hat
      · omega
      · omega
    · have ⟨_, _, hc⟩ := hB.2.2.2.2 _ hm
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
      · simp [evalV, evalT, Val3.neg] at hf
      · exact hat
      · omega
      · omega
  · intro hk0 c; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have ⟨_, _, hc⟩ := hB.2.2.2.1 _ hm
      rcases hc with hf | ⟨_, hu⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
      · simp [evalV, evalT] at hf
      · simp [evalV, evalT] at hu
      · cases h
      · omega
    · have ⟨_, _, hc⟩ := hB.2.2.2.2 _ hm
      rcases hc with hf | ⟨_, hu, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
      · simp [evalV, evalT] at hf
      · simp [evalV, evalT] at hu
      · cases h
      · omega

/-- Countermodel invariant helper `bad_congr`. -/
theorem bad_congr {isM2 : Bool} {k : ℕ} {env₁ env₂ : ℕ → Bool} {a : ℕ} {B : Bisequent}
    (hfr : Bisequent.Fresh a B) (henv : ∀ x, x ≠ a → env₁ x = env₂ x)
    (hB : Bad isM2 k env₁ B) : Bad isM2 k env₂ B := by
  have hv : ∀ {φ}, a ∉ φ.params → evalV isM2 env₁ Fin.elim0 φ = evalV isM2 env₂ Fin.elim0 φ :=
    fun ha ↦ evalV_congr _ (fun x hx ↦ henv x (fun h ↦ ha (h ▸ hx)))
  have ht : ∀ {ψ : BaseFormula 1}, a ∉ ψ.params →
      evalT isM2 env₁ Fin.elim0 (.iota ψ) = evalT isM2 env₂ Fin.elim0 (.iota ψ) :=
    fun ha ↦ evalT_congr _ (fun x hx ↦ henv x (fun h ↦ ha (by simpa [h] using hx)))
  refine ⟨hB.1, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have ha := hfr.1 φ hφ; have ⟨hn, hc⟩ := hB.2.1 φ hφ; refine ⟨hn, ?_⟩
    rcases hc with h1 | ⟨hk, ψ, rfl, h1⟩ | ⟨hk, ψ, rfl, h1⟩ |
        ⟨hk, c, ψ, rfl, h1, h2, h3, h4⟩ | h5
    · exact Or.inl (by rw [← hv ha]; exact h1)
    · exact Or.inr (Or.inl ⟨hk, ψ, rfl, by rw [← ht (by simpa using ha)]; exact h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hk, ψ, rfl, by rw [← ht (by simpa using ha)]; exact h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, c, ψ, rfl,
        by rw [← ht (fun h ↦ ha (by simp [h]))]; exact h1, h2, h3, h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · have ha := hfr.2.2.1 φ hφ; have ⟨hn, hc⟩ := hB.2.2.1 φ hφ
    exact ⟨hn, hc.elim (fun h1 ↦ Or.inl (by rw [← hv ha]; exact h1)) Or.inr⟩
  · have ha := hfr.2.1 φ hφ; have ⟨hn, hne, hc⟩ := hB.2.2.2.1 φ hφ
    refine ⟨hn, fun ⟨ψ, heq, htn⟩ ↦ hne ⟨ψ, heq, by
        subst heq; rw [ht (by simpa using ha)]; exact htn⟩, ?_⟩
    rcases hc with h1 | ⟨hat, h1⟩ | h3 | h4
    · exact Or.inl (by rw [← hv ha]; exact h1)
    · exact Or.inr (Or.inl ⟨hat, by rw [← hv ha]; exact h1⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · have ha := hfr.2.2.2 φ hφ; have ⟨hn, hne, hc⟩ := hB.2.2.2.2 φ hφ
    refine ⟨hn, fun ⟨ψ, heq, htn⟩ ↦ hne ⟨ψ, heq, by
        subst heq; rw [ht (by simpa using ha)]; exact htn⟩, ?_⟩
    rcases hc with h1 | ⟨hat, h1, h2, h3⟩ | h3 | h4
    · exact Or.inl (by rw [← hv ha]; exact h1)
    · exact Or.inr (Or.inl ⟨hat, by rw [← hv ha]; exact h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-! ### Composable `Bad` drop & addition helpers -/

/-- Countermodel invariant helper `bad_dropGamma`. -/
theorem bad_dropGamma {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩) : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩ :=
  ⟨fun h c ↦ ⟨fun hm ↦ (hB.1 h c).1 (Multiset.mem_cons_of_mem hm), (hB.1 h c).2⟩,
   fun χ hχ ↦ by
     have ⟨hn, hc⟩ := hB.2.1 χ (Multiset.mem_cons_of_mem hχ); refine ⟨hn, ?_⟩
     rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, h1, h2, h3, h4, hf⟩ | ⟨c, rfl, h5⟩
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr (Or.inl h3))
     · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, h1, h2, h3, h4, fun hk1 ↦
         ⟨fun χ' hχ' ↦ (hf hk1).1 χ' (Multiset.mem_cons_of_mem hχ'), (hf hk1).2⟩⟩)))
     · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, h5.elim Or.inl
         (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, fun hm ↦ h2 (Multiset.mem_cons_of_mem hm), h3⟩)⟩))),
   fun χ hχ ↦ by
     have ⟨hn, hc⟩ := hB.2.2.1 χ hχ; refine ⟨hn, hc.elim Or.inl fun ⟨c, heq, h5⟩ ↦ Or.inr ⟨c, heq,
       h5.elim Or.inl (fun ⟨h1, h2, h3⟩ ↦
         Or.inr ⟨h1, fun hm ↦ h2 (Multiset.mem_cons_of_mem hm), h3⟩)⟩⟩,
   fun χ hχ ↦ by
     have ⟨hn, hne, hc⟩ := hB.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
     rcases hc with h1 | h2 | ⟨c, rfl, h3⟩ | ⟨h4, c, rfl, h5, h6⟩
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, h3.elim Or.inl
         (fun ⟨a, b, d⟩ ↦ Or.inr ⟨a, fun hm ↦ b (Multiset.mem_cons_of_mem hm), d⟩)⟩))
     · exact Or.inr (Or.inr (Or.inr ⟨h4, c, rfl, fun hm ↦ h5 (Multiset.mem_cons_of_mem hm), h6⟩)),
   fun χ hχ ↦ by
     have ⟨hn, hne, hc⟩ := hB.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
     rcases hc with h1 | ⟨hat, hu, hng, hnp⟩ | ⟨c, rfl, h3⟩ | ⟨h4, c, rfl, h5, h6⟩
     · exact Or.inl h1
     · exact Or.inr (Or.inl ⟨hat, hu, fun hm ↦ hng (Multiset.mem_cons_of_mem hm), hnp⟩)
     · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, h3.elim Or.inl
         (fun ⟨a, b, d⟩ ↦ Or.inr ⟨a, fun hm ↦ b (Multiset.mem_cons_of_mem hm), d⟩)⟩))
     · exact Or.inr (Or.inr (Or.inr ⟨h4, c, rfl, fun hm ↦ h5 (Multiset.mem_cons_of_mem hm), h6⟩))⟩

/-- Countermodel invariant helper `bad_dropPi`. -/
theorem bad_dropPi {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩) : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩ :=
  ⟨fun h c ↦ ⟨(hB.1 h c).1, fun hm ↦ (hB.1 h c).2 (Multiset.mem_cons_of_mem hm)⟩,
   fun χ hχ ↦ by
     have ⟨hn, hc⟩ := hB.2.1 χ hχ; refine ⟨hn, ?_⟩
     rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, h1, h2, h3, h4, hf⟩ | ⟨c, rfl, h5⟩
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr (Or.inl h3))
     · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, h1, h2, h3, h4, fun hk1 ↦
         ⟨(hf hk1).1, (hf hk1).2.1, fun χ' hχ' ↦ (hf hk1).2.2.1 χ' (Multiset.mem_cons_of_mem hχ'),
           (hf hk1).2.2.2⟩⟩)))
     · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, h5.elim Or.inl
         (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, h2, fun hm ↦ h3 (Multiset.mem_cons_of_mem hm)⟩)⟩))),
   fun χ hχ ↦ by
     have ⟨hn, hc⟩ := hB.2.2.1 χ (Multiset.mem_cons_of_mem hχ)
     exact ⟨hn, hc.elim Or.inl fun ⟨c, heq, h5⟩ ↦ Or.inr ⟨c, heq,
       h5.elim Or.inl (fun ⟨h1, h2, h3⟩ ↦
         Or.inr ⟨h1, h2, fun hm ↦ h3 (Multiset.mem_cons_of_mem hm)⟩)⟩⟩,
   fun χ hχ ↦ by
     have ⟨hn, hne, hc⟩ := hB.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
     rcases hc with h1 | h2 | ⟨c, rfl, h3⟩ | ⟨h4, c, rfl, h5, h6⟩
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, h3.elim Or.inl
         (fun ⟨a, b, d⟩ ↦ Or.inr ⟨a, b, fun hm ↦ d (Multiset.mem_cons_of_mem hm)⟩)⟩))
     · exact Or.inr (Or.inr (Or.inr ⟨h4, c, rfl, h5, fun hm ↦ h6 (Multiset.mem_cons_of_mem hm)⟩)),
   fun χ hχ ↦ by
     have ⟨hn, hne, hc⟩ := hB.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
     rcases hc with h1 | ⟨hat, hu, hng, hnp⟩ | ⟨c, rfl, h3⟩ | ⟨h4, c, rfl, h5, h6⟩
     · exact Or.inl h1
     · exact Or.inr (Or.inl ⟨hat, hu, hng, fun hm ↦ hnp (Multiset.mem_cons_of_mem hm)⟩)
     · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, h3.elim Or.inl
         (fun ⟨a, b, d⟩ ↦ Or.inr ⟨a, b, fun hm ↦ d (Multiset.mem_cons_of_mem hm)⟩)⟩))
     · exact Or.inr (Or.inr (Or.inr ⟨h4, c, rfl, h5, fun hm ↦ h6 (Multiset.mem_cons_of_mem hm)⟩))⟩

/-- Countermodel invariant helper `bad_dropDelta`. -/
theorem bad_dropDelta {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩ :=
  ⟨hB.1, fun χ hχ ↦ by
     have ⟨hn, hc⟩ := hB.2.1 χ hχ; refine ⟨hn, ?_⟩
     rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, h1, h2, h3, h4, hf⟩ | h5
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr (Or.inl h3))
     · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, h1, h2,
         fun hm ↦ h3 (Multiset.mem_cons_of_mem hm), h4, fun hk1 ↦
         ⟨(hf hk1).1, fun χ' hχ' ↦ (hf hk1).2.1 χ' (Multiset.mem_cons_of_mem hχ'),
           (hf hk1).2.2⟩⟩)))
     · exact Or.inr (Or.inr (Or.inr (Or.inr h5))),
   hB.2.2.1, fun χ hχ ↦ hB.2.2.2.1 χ (Multiset.mem_cons_of_mem hχ), hB.2.2.2.2⟩

/-- Countermodel invariant helper `bad_dropSigma`. -/
theorem bad_dropSigma {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩ :=
  ⟨hB.1, fun χ hχ ↦ by
     have ⟨hn, hc⟩ := hB.2.1 χ hχ; refine ⟨hn, ?_⟩
     rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, h1, h2, h3, h4, hf⟩ | h5
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr (Or.inl h3))
     · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, h1, h2, h3,
         fun hm ↦ h4 (Multiset.mem_cons_of_mem hm), fun hk1 ↦
         ⟨(hf hk1).1, (hf hk1).2.1, (hf hk1).2.2.1,
           fun χ' hχ' ↦ (hf hk1).2.2.2 χ' (Multiset.mem_cons_of_mem hχ')⟩⟩)))
     · exact Or.inr (Or.inr (Or.inr (Or.inr h5))),
   hB.2.2.1, hB.2.2.2.1, fun χ hχ ↦ hB.2.2.2.2 χ (Multiset.mem_cons_of_mem hχ)⟩

/-- Shared helper preserving `Bad` when prepending a formula `φ` to `Γ` under `StepClean`. -/
private theorem bad_addGamma_core {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hφ : NoIotaExists true φ ∧
      (evalV isM2 env Fin.elim0 φ = .t ∨
       (k ≤ 2 ∧ ∃ ψ, φ = .existsE (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) ∨
       (k ≤ 2 ∧ ∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) ∨
       (k ≤ 1 ∧ ∃ a ψ, φ = .eq (.param a) (.iota ψ) ∧
         evalT isM2 env Fin.elim0 (.iota ψ) = none ∧ φ ∉ Δ ∧ φ ∉ Θ ∧
         (k = 1 → FreshEq a φ ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩)) ∨
       (∃ c, φ = nSelfEq c ∧ (k = 0 ∨ (k = 1 ∧ selfEq c ∉ φ ::ₘ Γ ∧ selfEq c ∉ Λ)))))
    (hΘ : ∀ χ ∈ Θ, NoIotaExists false χ →
      ¬ (∃ ψ, χ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) →
      χ.IsAtomic → evalV isM2 env Fin.elim0 χ = .u → χ ≠ φ) :
    Bad isM2 k env ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ := by
  refine ⟨fun h ↦ False.elim (hC.1 h), fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun h ↦ h.symm ▸ hφ) (fun hχ' ↦ ?_), fun χ hχ ↦ ?_, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · have ⟨hn, hc⟩ := hB.2.1 χ hχ'; refine ⟨hn, ?_⟩
    rcases hc with h1 | h2 | h3 | ⟨hk', a, ψ', heq, htn', hnd, hns, _⟩ | ⟨c, rfl, h5⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a, ψ', heq, htn', hnd, hns,
        fun hk1 ↦ False.elim (hC.2.1 hk1 χ hχ' a ψ' heq htn')⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, Or.inl (h5.elim id
        (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).1 hχ')))⟩)))
  · have ⟨hn, hc⟩ := hB.2.2.1 χ hχ
    exact ⟨hn, hc.elim Or.inl fun ⟨c, heq, h5⟩ ↦ Or.inr ⟨c, heq, Or.inl
      (h5.elim id (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).2 (heq ▸ hχ))))⟩⟩
  · have ⟨hn, hne, hc⟩ := hB.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
    rcases hc with h1 | h2 | ⟨c, rfl, h3⟩ | ⟨hk0, c, rfl, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3.elim id
        (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).1 hχ)))⟩))
    · exact False.elim ((hC.2.2.2.2 hk0 c).1 hχ)
  · have ⟨hn, hne, hc⟩ := hB.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
    rcases hc with h1 | ⟨hat, hu, hng, hnp⟩ | ⟨c, rfl, h3⟩ | ⟨hk0, c, rfl, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hat, hu, fun hm ↦ (Multiset.mem_cons.mp hm).elim
        (fun h ↦ hΘ χ hχ hn hne hat hu h) hng, hnp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3.elim id
        (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).2 hχ)))⟩))
    · exact False.elim ((hC.2.2.2.2 hk0 c).2 hχ)

/-- Countermodel invariant helper `bad_addGamma_t`. -/
theorem bad_addGamma_t {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hno : NoIotaExists true φ) (ht : evalV isM2 env Fin.elim0 φ = .t) :
    Bad isM2 k env ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ ∧ StepClean isM2 k env ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  ⟨bad_addGamma_core hB hC ⟨hno, Or.inl ht⟩ (fun _ _ _ _ _ hu h ↦ by rw [h, ht] at hu; cases hu),
   hC.1, fun hk1 χ hχ a ψ heq htn ↦ (Multiset.mem_cons.mp hχ).elim
     (fun h ↦ by rw [← h, heq] at ht; simp [htn] at ht)
     (fun hχ' ↦ hC.2.1 hk1 χ hχ' a ψ heq htn),
   fun hk1 c ↦ ⟨fun hm ↦ (Multiset.mem_cons.mp hm).elim
       (fun h ↦ by rw [← h] at ht; simp at ht) (hC.2.2.1 hk1 c).1,
     (hC.2.2.1 hk1 c).2⟩,
   hC.2.2.2.1, hC.2.2.2.2⟩

/-- Countermodel invariant helper `bad_addPi_t`. -/
theorem bad_addPi_t {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hno : NoIotaExists true φ) (ht : evalV isM2 env Fin.elim0 φ = .t) :
    Bad isM2 k env ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ ∧ StepClean isM2 k env ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ := by
  refine ⟨⟨fun h ↦ False.elim (hC.1 h), fun χ hχ ↦ ?_,
    fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (fun h ↦ h.symm ▸ ⟨hno, Or.inl ht⟩) (fun hχ' ↦ ?_),
    fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩,
    hC.1, hC.2.1, fun hk1 c ↦ ⟨(hC.2.2.1 hk1 c).1, fun hm ↦ (Multiset.mem_cons.mp hm).elim
      (fun h ↦ by rw [← h] at ht; simp [evalV, evalT, Val3.neg] at ht) (hC.2.2.1 hk1 c).2⟩,
    hC.2.2.2.1, hC.2.2.2.2⟩
  · have ⟨hn, hc⟩ := hB.2.1 χ hχ; refine ⟨hn, ?_⟩
    rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, heq, htn, hnd, hns, _⟩ | ⟨c, rfl, h5⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, heq, htn, hnd, hns,
        fun hk1 ↦ False.elim (hC.2.1 hk1 χ hχ a ψ heq htn)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, Or.inl (h5.elim id
        (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).1 hχ)))⟩)))
  · have ⟨hn, hc⟩ := hB.2.2.1 χ hχ'
    exact ⟨hn, hc.elim Or.inl fun ⟨c, heq, h5⟩ ↦ Or.inr ⟨c, heq, Or.inl
      (h5.elim id (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).2 (heq ▸ hχ'))))⟩⟩
  · have ⟨hn, hne, hc⟩ := hB.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
    rcases hc with h1 | h2 | ⟨c, rfl, h3⟩ | ⟨hk0, c, rfl, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3.elim id
        (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).1 hχ)))⟩))
    · exact False.elim ((hC.2.2.2.2 hk0 c).1 hχ)
  · have ⟨hn, hne, hc⟩ := hB.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
    rcases hc with h1 | ⟨hat, hu, hng, hnp⟩ | ⟨c, rfl, h3⟩ | ⟨hk0, c, rfl, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hat, hu, hng, fun hm ↦ (Multiset.mem_cons.mp hm).elim
        (fun h ↦ by rw [h, ht] at hu; cases hu) hnp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3.elim id
        (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).2 hχ)))⟩))
    · exact False.elim ((hC.2.2.2.2 hk0 c).2 hχ)

/-- Countermodel invariant helper `bad_addDelta_f`. -/
theorem bad_addDelta_f {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hno : NoIotaExists false φ) (hf : evalV isM2 env Fin.elim0 φ = .f) :
    Bad isM2 k env ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ ∧ StepClean isM2 k env ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ := by
  have hne : ¬ (∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) := by
    rintro ⟨ψ, rfl, htn⟩; simp [evalV, htn] at hf
  refine ⟨⟨fun h ↦ False.elim (hC.1 h), fun χ hχ ↦ ?_, hB.2.2.1,
    fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun h ↦ h.symm ▸ ⟨hno, hne, Or.inl hf⟩) (hB.2.2.2.1 χ),
    hB.2.2.2.2⟩,
    hC.1, hC.2.1, hC.2.2.1, fun hk2 c ↦ ⟨fun hm ↦ (Multiset.mem_cons.mp hm).elim
      (fun h ↦ by rw [← h] at hf; simp [evalV, evalT, Val3.neg] at hf) (hC.2.2.2.1 hk2 c).1,
      (hC.2.2.2.1 hk2 c).2⟩,
    fun hk0 c ↦ ⟨fun hm ↦ (Multiset.mem_cons.mp hm).elim
      (fun h ↦ by rw [← h] at hf; simp [evalV, evalT] at hf) (hC.2.2.2.2 hk0 c).1,
      (hC.2.2.2.2 hk0 c).2⟩⟩
  have ⟨hn, hc⟩ := hB.2.1 χ hχ; refine ⟨hn, ?_⟩
  rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, rfl, htn, hnd, hns, _⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, rfl, htn,
      fun hm ↦ (Multiset.mem_cons.mp hm).elim
        (fun h ↦ by rw [← h] at hf; simp [evalV, htn] at hf) hnd, hns,
      fun hk1 ↦ False.elim (hC.2.1 hk1 _ hχ a ψ rfl htn)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Countermodel invariant helper `bad_addSigma_f`. -/
theorem bad_addSigma_f {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hno : NoIotaExists false φ) (hf : evalV isM2 env Fin.elim0 φ = .f) :
    Bad isM2 k env ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ ∧ StepClean isM2 k env ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ := by
  have hne : ¬ (∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) := by
    rintro ⟨ψ, rfl, htn⟩; simp [evalV, htn] at hf
  refine ⟨⟨fun h ↦ False.elim (hC.1 h), fun χ hχ ↦ ?_, hB.2.2.1, hB.2.2.2.1,
    fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun h ↦ h.symm ▸ ⟨hno, hne, Or.inl hf⟩) (hB.2.2.2.2 χ)⟩,
    hC.1, hC.2.1, hC.2.2.1,
    fun hk2 c ↦ ⟨(hC.2.2.2.1 hk2 c).1, fun hm ↦ (Multiset.mem_cons.mp hm).elim
      (fun h ↦ by rw [← h] at hf; simp [evalV, evalT, Val3.neg] at hf) (hC.2.2.2.1 hk2 c).2⟩,
    fun hk0 c ↦ ⟨(hC.2.2.2.2 hk0 c).1, fun hm ↦ (Multiset.mem_cons.mp hm).elim
      (fun h ↦ by rw [← h] at hf; simp [evalV, evalT] at hf) (hC.2.2.2.2 hk0 c).2⟩⟩
  have ⟨hn, hc⟩ := hB.2.1 χ hχ; refine ⟨hn, ?_⟩
  rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, rfl, htn, hnd, hns, _⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, rfl, htn, hnd,
      fun hm ↦ (Multiset.mem_cons.mp hm).elim
        (fun h ↦ by rw [← h] at hf; simp [evalV, htn] at hf) hns,
      fun hk1 ↦ False.elim (hC.2.1 hk1 _ hχ a ψ rfl htn)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Countermodel invariant helper `bad_addSigma_u`. -/
theorem bad_addSigma_u {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hat : φ.IsAtomic) (hno : NoIotaExists false φ)
    (hne : ¬ (∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none))
    (hu : evalV isM2 env Fin.elim0 φ = .u) (hng : φ ∉ Γ) (hnp : φ ∉ Λ) :
    Bad isM2 k env ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ := by
  refine ⟨fun h ↦ False.elim (hC.1 h), fun χ hχ ↦ ?_, hB.2.2.1, hB.2.2.2.1,
    fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun h ↦ h.symm ▸ ⟨hno, hne, Or.inr (Or.inl ⟨hat, hu, hng, hnp⟩)⟩) (hB.2.2.2.2 χ)⟩
  have ⟨hn, hc⟩ := hB.2.1 χ hχ; refine ⟨hn, ?_⟩
  rcases hc with h1 | h2 | h3 | ⟨hk, a, ψ, rfl, htn, hnd, hns, _⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a, ψ, rfl, htn, hnd,
      fun hm ↦ (Multiset.mem_cons.mp hm).elim (fun h ↦ hng (h ▸ hχ)) hns,
      fun hk1 ↦ False.elim (hC.2.1 hk1 _ hχ a ψ rfl htn)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Countermodel invariant helper `bad_addGamma_existsIota`. -/
theorem bad_addGamma_existsIota {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {ψ : BaseFormula 1} (hk : k ≤ 2)
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (htn : evalT isM2 env Fin.elim0 (.iota ψ) = none) :
    Bad isM2 k env ⟨.existsE (.iota ψ) ::ₘ Γ, Δ, Λ, Θ⟩ :=
  bad_addGamma_core hB hC ⟨trivial, Or.inr (Or.inl ⟨hk, ψ, rfl, htn⟩)⟩
    (fun _ _ hn _ _ _ h ↦ by subst h; exact hn)

/-- Countermodel invariant helper `bad_addGamma_eqIotaIota`. -/
theorem bad_addGamma_eqIotaIota {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {ψ : BaseFormula 1} (hk : k ≤ 2)
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩) (hC : StepClean isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (htn : evalT isM2 env Fin.elim0 (.iota ψ) = none) :
    Bad isM2 k env ⟨.eq (.iota ψ) (.iota ψ) ::ₘ Γ, Δ, Λ, Θ⟩ :=
  bad_addGamma_core hB hC ⟨trivial, Or.inr (Or.inr (Or.inl ⟨hk, ψ, rfl, htn⟩))⟩
    (fun _ _ _ hne _ _ h ↦ hne ⟨ψ, h, htn⟩)

/-- Countermodel invariant helper `bad_addDelta_nnSelfEq`. -/
theorem bad_addDelta_nnSelfEq {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {c : ℕ} (hk : k + 1 ≤ 3)
    (hB : Bad isM2 (k + 1) env ⟨Γ, Δ, Λ, Θ⟩) :
    Bad isM2 k env ⟨Γ, (ddCtrBody.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩ := by
  have ⟨hS, hC⟩ := bad_step hk hB
  have hfm : (ddCtrBody.openParam c).toFormula = nnSelfEq c := by
    simp [ddCtrBody]
  have hcond : k ≤ 1 ∨ (k = 2 ∧ selfEq c ∉ Γ ∧ selfEq c ∉ Λ) := by
    by_cases hk2 : k = 2
    · exact Or.inr ⟨hk2, hB.1 (by omega) c⟩
    · exact Or.inl (by omega)
  refine ⟨fun h ↦ False.elim (hC.1 h), fun χ hχ ↦ ?_, hS.2.2.1,
    fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun h ↦ h.symm ▸ ⟨noIotaExists_toFormula _,
        (by rintro ⟨_, hc', _⟩; rw [hfm] at hc'; cases hc'),
        Or.inr (Or.inr (Or.inl ⟨c, hfm, hcond⟩))⟩) (hS.2.2.2.1 χ), hS.2.2.2.2⟩
  have ⟨hn, hc⟩ := hS.2.1 χ hχ; refine ⟨hn, ?_⟩
  rcases hc with h1 | h2 | h3 | ⟨hk', a, ψ, rfl, htn, hnd, hns, _⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a, ψ, rfl, htn,
      fun hm ↦ (Multiset.mem_cons.mp hm).elim (fun h ↦ by rw [hfm] at h; cases h) hnd, hns,
      fun hk1 ↦ False.elim (hC.2.1 hk1 _ hχ a ψ rfl htn)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Countermodel invariant helper `bad_addSigma_nnSelfEq`. -/
theorem bad_addSigma_nnSelfEq {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {c : ℕ} (hk : k + 1 ≤ 3)
    (hB : Bad isM2 (k + 1) env ⟨Γ, Δ, Λ, Θ⟩) :
    Bad isM2 k env ⟨Γ, Δ, Λ, (ddCtrBody.openParam c).toFormula ::ₘ Θ⟩ := by
  have ⟨hS, hC⟩ := bad_step hk hB
  have hfm : (ddCtrBody.openParam c).toFormula = nnSelfEq c := by
    simp [ddCtrBody]
  have hcond : k ≤ 1 ∨ (k = 2 ∧ selfEq c ∉ Γ ∧ selfEq c ∉ Λ) := by
    by_cases hk2 : k = 2
    · exact Or.inr ⟨hk2, hB.1 (by omega) c⟩
    · exact Or.inl (by omega)
  refine ⟨fun h ↦ False.elim (hC.1 h), fun χ hχ ↦ ?_, hS.2.2.1, hS.2.2.2.1,
    fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun h ↦ h.symm ▸ ⟨noIotaExists_toFormula _,
        (by rintro ⟨_, hc', _⟩; rw [hfm] at hc'; cases hc'),
        Or.inr (Or.inr (Or.inl ⟨c, hfm, hcond⟩))⟩) (hS.2.2.2.2 χ)⟩
  have ⟨hn, hc⟩ := hS.2.1 χ hχ; refine ⟨hn, ?_⟩
  rcases hc with h1 | h2 | h3 | ⟨hk', a, ψ, rfl, htn, hnd, hns, _⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a, ψ, rfl, htn, hnd,
      fun hm ↦ (Multiset.mem_cons.mp hm).elim (fun h ↦ by rw [hfm] at h; cases h) hns,
      fun hk1 ↦ False.elim (hC.2.1 hk1 _ hχ a ψ rfl htn)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-! ### Shared semantic extraction lemmas for quantifier, DD, and height-0 axiom cases -/

/-- Countermodel invariant helper `evalV_all_eq_f`. -/
theorem evalV_all_eq_f {isM2 : Bool} {env : ℕ → Bool} {φ : Formula 1} {a : ℕ}
    (haφ : a ∉ φ.params) (hf : evalV isM2 env Fin.elim0 (.all φ) = .f) :
    ∃ d : Bool, evalV isM2 (Function.update env a d) Fin.elim0 (φ.openParam a) = .f := by
  have hup : ∀ d x, x ∈ φ.params → Function.update env a d x = env x := fun d x hx ↦
    Function.update_of_ne (fun (h : x = a) ↦ haφ (h ▸ hx)) d env
  cases isM2 with
  | false =>
      simp only [evalV, Bool.false_eq_true, ↓reduceIte] at hf
      refine ⟨false, ?_⟩
      rw [evalV_openParam, Function.update_self]
      rw [evalV_congr (env₁ := Function.update env a false) (env₂ := env)
        (ρ := fun _ ↦ false) φ (hup false)]
      convert hf using 2; funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  | true =>
      simp only [evalV, ↓reduceIte] at hf
      have hsplit : evalV true env (Fin.cons false Fin.elim0) φ = .f ∨
          evalV true env (Fin.cons true Fin.elim0) φ = .f := by
        cases h1 : evalV true env (Fin.cons false Fin.elim0) φ <;>
          cases h2 : evalV true env (Fin.cons true Fin.elim0) φ <;>
          simp [Val3.and, h1, h2] at hf <;> tauto
      rcases hsplit with h0 | h1
      · refine ⟨false, ?_⟩
        rw [evalV_openParam, Function.update_self]
        rw [evalV_congr (isM2 := true) (env₁ := Function.update env a false) (env₂ := env)
          (ρ := fun _ ↦ false) φ (hup false)]
        convert h0 using 2; funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      · refine ⟨true, ?_⟩
        rw [evalV_openParam, Function.update_self]
        rw [evalV_congr (isM2 := true) (env₁ := Function.update env a true) (env₂ := env)
          (ρ := fun _ ↦ true) φ (hup true)]
        convert h1 using 2; funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

/-- Countermodel invariant helper `evalV_all_eq_t`. -/
theorem evalV_all_eq_t {isM2 : Bool} {env : ℕ → Bool} {φ : Formula 1} (b : ℕ)
    (ht : evalV isM2 env Fin.elim0 (.all φ) = .t) :
    evalV isM2 env Fin.elim0 (φ.openParam b) = .t := by
  rw [evalV_openParam]
  cases isM2 with
  | false =>
      have hdom : ∀ {n : ℕ} (ρ₁ ρ₂ : Fin n → Bool) (χ : Formula n),
          evalV false env ρ₁ χ = evalV false env ρ₂ χ := by
        have ht' : ∀ {k : ℕ} (σ₁ σ₂ : Fin k → Bool) (u : Term k),
            evalT false env σ₁ u = evalT false env σ₂ u := by
          intro k σ₁ σ₂ u; cases u <;> rfl
        intro n ρ₁ ρ₂ χ
        induction χ with
        | pred _ _ ts => simp [evalV, ht' ρ₁ ρ₂]
        | existsE u => simp [evalV, ht' ρ₁ ρ₂]
        | eq u₁ u₂ => simp [evalV, ht' ρ₁ ρ₂]
        | neg _ ih => simp [evalV, ih ρ₁ ρ₂]
        | and _ _ ih₁ ih₂ => simp [evalV, ih₁ ρ₁ ρ₂, ih₂ ρ₁ ρ₂]
        | imp _ _ ih₁ ih₂ => simp [evalV, ih₁ ρ₁ ρ₂, ih₂ ρ₁ ρ₂]
        | all _ ih => simp [evalV, ih (Fin.cons false ρ₁) (Fin.cons false ρ₂)]
      rw [hdom (fun _ ↦ env b) (Fin.cons false Fin.elim0) φ]; exact ht
  | true =>
      simp only [evalV, ↓reduceIte] at ht
      have ⟨h0, h1⟩ : evalV true env (Fin.cons false Fin.elim0) φ = .t ∧
          evalV true env (Fin.cons true Fin.elim0) φ = .t := by
        cases h0' : evalV true env (Fin.cons false Fin.elim0) φ <;>
          cases h1' : evalV true env (Fin.cons true Fin.elim0) φ <;>
          simp [Val3.and, h0', h1'] at ht; exact ⟨rfl, rfl⟩
      cases hb : env b with
      | false =>
          convert h0 using 2; funext i
          exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      | true =>
          convert h1 using 2; funext i
          exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

/-- Countermodel invariant helper `evalV_dd_pos`. -/
theorem evalV_dd_pos {isM2 : Bool} {env : ℕ → Bool} {ψ : BaseFormula 1} {c : ℕ}
    (ht : evalV isM2 env Fin.elim0 (.eq (.param c) (.iota ψ)) = .t) :
    evalV isM2 env Fin.elim0 (ψ.openParam c).toFormula = .t := by
  have hψ : evalBF isM2 env (fun _ ↦ domVal isM2 (env c)) ψ = true := by
    simp only [evalV] at ht
    have hpc : evalT isM2 env Fin.elim0 (.param c) = some (domVal isM2 (env c)) := rfl
    rw [hpc] at ht
    cases htv : evalT isM2 env Fin.elim0 (.iota ψ) with
    | none => simp [htv] at ht
    | some d =>
        rw [htv] at ht
        have hd : domVal isM2 (env c) = d := by
          by_cases he : (domVal isM2 (env c) == d) = true
          · exact beq_iff_eq.mp he
          · simp [he] at ht
        rw [hd]; simp only [evalT] at htv
        split at htv
        · next hdd =>
          subst hdd; cases isM2 with
          | false => cases htv
          | true => cases htv; simp [ddCtrBody, evalBF, evalBT, domVal]
        · cases isM2 with
          | true =>
              simp only [↓reduceIte] at htv
              cases h0 : evalBF true env (fun _ ↦ false) ψ <;>
                cases h1 : evalBF true env (fun _ ↦ true) ψ <;>
                simp only [h0, h1] at htv
              · cases htv
              · cases htv; exact h1
              · cases htv; exact h0
              · cases htv
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at htv
              split at htv
              · cases htv; assumption
              · cases htv
  rw [evalV_toFormula, BaseFormula.openParam_eq_bind, evalBF_bind]
  have hfn : (fun _ : Fin 1 ↦ evalBT isM2 env Fin.elim0 (.param c)) =
      (fun _ ↦ domVal isM2 (env c)) := rfl
  rw [hfn, hψ]; rfl

/-- Countermodel invariant helper `evalV_dd_neg`. -/
theorem evalV_dd_neg {isM2 : Bool} {env : ℕ → Bool} {ψ : BaseFormula 1} {b c : ℕ}
    (ht : evalV isM2 env Fin.elim0 (.eq (.param c) (.iota ψ)) = .t)
    (hbc : domVal isM2 (env b) ≠ domVal isM2 (env c)) (hne : ψ ≠ ddCtrBody) :
    evalV isM2 env Fin.elim0 (ψ.openParam b).toFormula = .f := by
  have hψf : evalBF isM2 env (fun _ ↦ domVal isM2 (env b)) ψ = false := by
    simp only [evalV] at ht
    have hpc : evalT isM2 env Fin.elim0 (.param c) = some (domVal isM2 (env c)) := rfl
    rw [hpc] at ht
    cases htv : evalT isM2 env Fin.elim0 (.iota ψ) with
    | none => simp [htv] at ht
    | some d =>
        rw [htv] at ht
        have hd : domVal isM2 (env c) = d := by
          by_cases he : (domVal isM2 (env c) == d) = true
          · exact beq_iff_eq.mp he
          · simp [he] at ht
        cases isM2 with
        | false => exact False.elim (hbc rfl)
        | true =>
            simp only [evalT, hne, ↓reduceIte] at htv
            cases h0 : evalBF true env (fun _ ↦ false) ψ <;>
              cases h1 : evalBF true env (fun _ ↦ true) ψ <;> simp only [h0, h1] at htv
            · cases htv
            · cases htv
              have : env b = false := by
                cases hb : env b <;> cases hc' : env c <;> simp [domVal, hb, hc'] at hbc hd ⊢
              simp [domVal, this, h0]
            · cases htv
              have : env b = true := by
                cases hb : env b <;> cases hc' : env c <;> simp [domVal, hb, hc'] at hbc hd ⊢
              simp [domVal, this, h1]
            · cases htv
  rw [evalV_toFormula, BaseFormula.openParam_eq_bind, evalBF_bind]
  have hfn : (fun _ : Fin 1 ↦ evalBT isM2 env Fin.elim0 (.param b)) =
      (fun _ ↦ domVal isM2 (env b)) := rfl
  rw [hfn, hψf]; rfl

/-- Countermodel invariant helper `evalV_dd_other_true`. -/
theorem evalV_dd_other_true {env : ℕ → Bool} {ψ : BaseFormula 1} {c : ℕ}
    (hnt : evalV true env Fin.elim0 (.eq (.param c) (.iota ψ)) ≠ .t)
    (hψc : evalBF true env (fun _ ↦ domVal true (env c)) ψ = true) :
    evalBF true env (fun _ ↦ !(env c)) ψ = true := by
  by_cases hdd : ψ = ddCtrBody
  · subst hdd; simp [ddCtrBody, evalBF, evalBT, domVal]
  · simp only [evalV, evalT, domVal, hdd, ↓reduceIte] at hnt
    cases h0 : evalBF true env (fun _ ↦ false) ψ <;>
      cases h1 : evalBF true env (fun _ ↦ true) ψ <;>
      cases hc' : env c <;> simp [h0, h1, hc', domVal] at hψc hnt ⊢

/-- Countermodel invariant helper `isAxiom_addSigma_inv`. -/
theorem isAxiom_addSigma_inv {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hax : IsAxiom ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) : φ ∈ Γ ∨ φ ∈ Λ := by
  have hnot := bad_not_axiom hB
  rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hpe, he, h1, h2⟩
  · rcases Multiset.mem_cons.mp h2 with rfl | h2'
    · exact Or.inl h1
    · exact False.elim (hnot (Or.inl ⟨ψ, hat, h1, h2'⟩))
  · exact False.elim (hnot (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩)))
  · rcases Multiset.mem_cons.mp h2 with rfl | h2'
    · exact Or.inr h1
    · exact False.elim (hnot (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h1, h2'⟩))))
  · exact False.elim (hnot (Or.inr (Or.inr (Or.inr ⟨ψ, hpe, he, h1, h2⟩))))

/-- Countermodel invariant helper `isAxiom_addGamma_inv`. -/
theorem isAxiom_addGamma_inv {isM2 : Bool} {k : ℕ} {env : ℕ → Bool}
    {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (hB : Bad isM2 k env ⟨Γ, Δ, Λ, Θ⟩)
    (hax : IsAxiom ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩) : φ ∈ Δ ∨ φ ∈ Θ := by
  have hnot := bad_not_axiom hB
  rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hpe, _, h1, h2⟩
  · rcases Multiset.mem_cons.mp h1 with rfl | h1'
    · exact Or.inr h2
    · exact False.elim (hnot (Or.inl ⟨ψ, hat, h1', h2⟩))
  · rcases Multiset.mem_cons.mp h1 with rfl | h1'
    · exact Or.inl h2
    · exact False.elim (hnot (Or.inr (Or.inl ⟨ψ, hat, h1', h2⟩)))
  · exact False.elim (hnot (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩))))
  · exfalso
    have hd := (hB.2.2.2.1 ψ h1).2.2; have hp := (hB.2.2.1 ψ h2).2
    have hat := isAtomic_of_isPredOrEq hpe
    rcases hp with ht | ⟨_, rfl, _⟩
    · rcases hd with hf | ⟨_, hu⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _, hnp⟩
      · rw [ht] at hf; cases hf
      · rw [ht] at hu; cases hu
      · exact hat
      · exact hnp h2
    · exact hat

/-- Countermodel invariant helper `param_mem_open₀_of_ne`. -/
theorem param_mem_open₀_of_ne {A : Formula 1} {t s : ClosedTerm} {a : ℕ}
    (hA : A.IsAtomicTemplate) (hne : A.open₀ t ≠ A.open₀ s) :
    (t = .param a → a ∈ (A.open₀ t).params) ∧ (s = .param a → a ∈ (A.open₀ s).params) := by
  have hterm : ∀ {u v : ClosedTerm} (w : Term 1),
      w.bind (fun _ ↦ u) ≠ w.bind (fun _ ↦ v) → u = .param a → a ∈ (w.bind (fun _ ↦ u)).params := by
    intro u v w hne' hu; subst hu
    cases w with
    | param _ => exact False.elim (hne' rfl)
    | bvar _ => simp
    | iota _ => exact False.elim (hne' rfl)
  have hone : ∀ (u v : ClosedTerm), A.open₀ u ≠ A.open₀ v → u = .param a →
      a ∈ (A.open₀ u).params := by
    intro u v hne' hu
    cases A with
    | pred ar p ts =>
        simp only [Formula.open₀_pred] at hne' ⊢
        have hex : ∃ i, (ts i).bind (fun _ ↦ u) ≠ (ts i).bind (fun _ ↦ v) := by
          by_contra hall; push Not at hall
          exact hne' (congrArg (Formula.pred ar p) (funext hall))
        rcases hex with ⟨i, hi⟩
        simp only [Formula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hterm (ts i) hi hu⟩
    | existsE w =>
        simp only [Formula.open₀_existsE, Formula.params_existsE] at hne' ⊢
        exact hterm w (fun h ↦ hne' (congrArg Formula.existsE h)) hu
    | eq w₁ w₂ =>
        simp only [Formula.open₀_eq] at hne' ⊢
        by_cases h1 : w₁.bind (fun _ ↦ u) = w₁.bind (fun _ ↦ v)
        · have h2 : w₂.bind (fun _ ↦ u) ≠ w₂.bind (fun _ ↦ v) := fun h2 ↦
            hne' (by rw [h1, h2])
          simp [hterm w₂ h2 hu]
        · simp [hterm w₁ h1 hu]
    | _ => exact False.elim hA
  exact ⟨hone t s hne, hone s t hne.symm⟩

end ContractionAux

end Papers.arxiv_2412_01712

end
