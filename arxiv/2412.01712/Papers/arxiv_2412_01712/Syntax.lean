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

public import Papers.arxiv_2412_01712.SyntaxCore
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Syntactic Metatheory for Neutral Free Logic with Definite Descriptions

This module proves commutation, substitution, freshness, and complexity lemmas for the
two-tier syntax `L^=` / `L_ι^=` defined in `SyntaxCore`.

## Main results

- Commutation of `mapParam`, `bind`, `toFormula`, and `openParam`.
- Complexity invariance under parameter maps and zero-complexity substitutions, plus
  the cut-rank inequalities `formulaComplexity_openParam_lt_paramEqDD` and
  `formulaComplexity_paramEq_lt_paramEqDD`.
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Commutation of `mapParam`, `bind`, and `toFormula` -/

/-- `BaseTerm.lift` commutes with `mapParam`. -/
theorem BaseTerm.mapParam_lift {n : ℕ} (f : ℕ → ℕ) (t : BaseTerm n) :
    t.lift.mapParam f = (t.mapParam f).lift := by
  cases t <;> rfl

/-- `BaseTerm.mapParam` commutes with `BaseTerm.bind`. -/
theorem BaseTerm.mapParam_bind {n m : ℕ} (f : ℕ → ℕ) (ρ : Fin n → BaseTerm m) (t : BaseTerm n) :
    (t.bind ρ).mapParam f = (t.mapParam f).bind (fun i ↦ (ρ i).mapParam f) := by
  cases t <;> rfl

/-- `BaseTerm.liftEnv` commutes with `mapParam`. -/
theorem BaseTerm.mapParam_liftEnv {n m : ℕ} (f : ℕ → ℕ) (ρ : Fin n → BaseTerm m) :
    (fun i ↦ (BaseTerm.liftEnv ρ i).mapParam f) =
      BaseTerm.liftEnv (fun i ↦ (ρ i).mapParam f) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    simp only [BaseTerm.liftEnv_succ, BaseTerm.mapParam_lift]

/-- `BaseFormula.mapParam` commutes with `BaseFormula.bind`. -/
theorem BaseFormula.mapParam_bind {n m : ℕ} (f : ℕ → ℕ) (ρ : Fin n → BaseTerm m)
    (φ : BaseFormula n) :
    (φ.bind ρ).mapParam f = (φ.mapParam f).bind (fun i ↦ (ρ i).mapParam f) := by
  induction φ generalizing m with
  | pred k p ts =>
      simp only [BaseFormula.bind_pred, BaseFormula.mapParam_pred]
      congr 1; funext i; exact BaseTerm.mapParam_bind f ρ (ts i)
  | existsE t =>
      simp only [BaseFormula.bind_existsE, BaseFormula.mapParam_existsE, BaseTerm.mapParam_bind]
  | eq t₁ t₂ =>
      simp only [BaseFormula.bind_eq, BaseFormula.mapParam_eq, BaseTerm.mapParam_bind]
  | neg φ ih =>
      simp only [BaseFormula.bind_neg, BaseFormula.mapParam_neg, ih]
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.bind_and, BaseFormula.mapParam_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.bind_imp, BaseFormula.mapParam_imp, ih₁, ih₂]
  | all φ ih =>
      simp only [BaseFormula.bind_all, BaseFormula.mapParam_all, ih, BaseTerm.mapParam_liftEnv]

/-- `BaseFormula.openParam` commutes with `mapParam`. -/
theorem BaseFormula.mapParam_openParam (f : ℕ → ℕ) (φ : BaseFormula 1) (a : ℕ) :
    (φ.openParam a).mapParam f = (φ.mapParam f).openParam (f a) :=
  BaseFormula.mapParam_bind f (fun _ ↦ .param a) φ

/-- `BaseTerm.toTerm` commutes with `mapParam`. -/
theorem BaseTerm.mapParam_toTerm {n : ℕ} (f : ℕ → ℕ) (t : BaseTerm n) :
    t.toTerm.mapParam f = (t.mapParam f).toTerm := by
  cases t <;> rfl

/-- `BaseFormula.toFormula` commutes with `mapParam`. -/
theorem BaseFormula.mapParam_toFormula {n : ℕ} (f : ℕ → ℕ) (φ : BaseFormula n) :
    φ.toFormula.mapParam f = (φ.mapParam f).toFormula := by
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.toFormula_pred, Formula.mapParam_pred, BaseFormula.mapParam_pred]
      congr 1; funext i; exact BaseTerm.mapParam_toTerm f (ts i)
  | existsE t =>
      simp only [BaseFormula.toFormula_existsE, Formula.mapParam_existsE,
        BaseFormula.mapParam_existsE, BaseTerm.mapParam_toTerm]
  | eq t₁ t₂ =>
      simp only [BaseFormula.toFormula_eq, Formula.mapParam_eq, BaseFormula.mapParam_eq,
        BaseTerm.mapParam_toTerm]
  | neg φ ih =>
      simp only [BaseFormula.toFormula_neg, Formula.mapParam_neg, BaseFormula.mapParam_neg, ih]
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_and, Formula.mapParam_and, BaseFormula.mapParam_and,
        ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_imp, Formula.mapParam_imp, BaseFormula.mapParam_imp,
        ih₁, ih₂]
  | all φ ih =>
      simp only [BaseFormula.toFormula_all, Formula.mapParam_all, BaseFormula.mapParam_all, ih]

/-- `Term.lift` commutes with `mapParam`. -/
theorem Term.mapParam_lift {n : ℕ} (f : ℕ → ℕ) (t : Term n) :
    t.lift.mapParam f = (t.mapParam f).lift := by
  cases t <;> rfl

/-- `Term.bind` commutes with `mapParam`. -/
theorem Term.mapParam_bind {n m : ℕ} (f : ℕ → ℕ) (ρ : Fin n → Term m) (t : Term n) :
    (t.bind ρ).mapParam f = (t.mapParam f).bind (fun i ↦ (ρ i).mapParam f) := by
  cases t <;> rfl

/-- `Term.liftEnv` commutes with `mapParam`. -/
theorem Term.mapParam_liftEnv {n m : ℕ} (f : ℕ → ℕ) (ρ : Fin n → Term m) :
    (fun i ↦ (Term.liftEnv ρ i).mapParam f) = Term.liftEnv (fun i ↦ (ρ i).mapParam f) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    simp only [Term.liftEnv_succ, Term.mapParam_lift]

/-- `Formula.mapParam` commutes with `Formula.bind`. -/
theorem Formula.mapParam_bind {n m : ℕ} (f : ℕ → ℕ) (ρ : Fin n → Term m) (φ : Formula n) :
    (φ.bind ρ).mapParam f = (φ.mapParam f).bind (fun i ↦ (ρ i).mapParam f) := by
  induction φ generalizing m with
  | pred k p ts =>
      simp only [Formula.bind_pred, Formula.mapParam_pred]
      congr 1; funext i; exact Term.mapParam_bind f ρ (ts i)
  | existsE t =>
      simp only [Formula.bind_existsE, Formula.mapParam_existsE, Term.mapParam_bind]
  | eq t₁ t₂ =>
      simp only [Formula.bind_eq, Formula.mapParam_eq, Term.mapParam_bind]
  | neg φ ih => simp only [Formula.bind_neg, Formula.mapParam_neg, ih]
  | and φ ψ ih₁ ih₂ => simp only [Formula.bind_and, Formula.mapParam_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [Formula.bind_imp, Formula.mapParam_imp, ih₁, ih₂]
  | all φ ih => simp only [Formula.bind_all, Formula.mapParam_all, ih, Term.mapParam_liftEnv]

/-- `Formula.open₀` commutes with `mapParam`. -/
theorem Formula.mapParam_open₀ (f : ℕ → ℕ) (φ : Formula 1) (t : ClosedTerm) :
    (φ.open₀ t).mapParam f = (φ.mapParam f).open₀ (t.mapParam f) :=
  Formula.mapParam_bind f (fun _ ↦ t) φ

/-- `Formula.openParam` commutes with `mapParam`. -/
theorem Formula.mapParam_openParam (f : ℕ → ℕ) (φ : Formula 1) (a : ℕ) :
    (φ.openParam a).mapParam f = (φ.mapParam f).openParam (f a) :=
  Formula.mapParam_open₀ f φ (.param a)

/-- `BaseTerm.toTerm` commutes with `lift`. -/
theorem BaseTerm.toTerm_lift {n : ℕ} (t : BaseTerm n) : t.lift.toTerm = t.toTerm.lift := by
  cases t <;> rfl

/-- `BaseTerm.toTerm` commutes with `bind`. -/
theorem BaseTerm.toTerm_bind {n m : ℕ} (ρ : Fin n → BaseTerm m) (t : BaseTerm n) :
    (t.bind ρ).toTerm = t.toTerm.bind (fun i ↦ (ρ i).toTerm) := by
  cases t <;> rfl

/-- `BaseFormula.toFormula` commutes with `bind`. -/
theorem BaseFormula.toFormula_bind {n m : ℕ} (ρ : Fin n → BaseTerm m) (φ : BaseFormula n) :
    (φ.bind ρ).toFormula = φ.toFormula.bind (fun i ↦ (ρ i).toTerm) := by
  induction φ generalizing m with
  | pred k p ts =>
      simp only [BaseFormula.bind_pred, BaseFormula.toFormula_pred, Formula.bind_pred]
      congr 1; funext i; exact BaseTerm.toTerm_bind ρ (ts i)
  | existsE t =>
      simp only [BaseFormula.bind_existsE, BaseFormula.toFormula_existsE, Formula.bind_existsE,
        BaseTerm.toTerm_bind]
  | eq t₁ t₂ =>
      simp only [BaseFormula.bind_eq, BaseFormula.toFormula_eq, Formula.bind_eq,
        BaseTerm.toTerm_bind]
  | neg φ ih =>
      simp only [BaseFormula.bind_neg, BaseFormula.toFormula_neg, Formula.bind_neg, ih]
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.bind_and, BaseFormula.toFormula_and, Formula.bind_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.bind_imp, BaseFormula.toFormula_imp, Formula.bind_imp, ih₁, ih₂]
  | all φ ih =>
      simp only [BaseFormula.bind_all, BaseFormula.toFormula_all, Formula.bind_all, ih]
      have hfun : (fun i ↦ (BaseTerm.liftEnv ρ i).toTerm) =
          Term.liftEnv (fun i ↦ (ρ i).toTerm) := by
        funext i
        refine Fin.cases rfl (fun j ↦ ?_) i
        simp only [BaseTerm.liftEnv_succ, Term.liftEnv_succ, BaseTerm.toTerm_lift]
      rw [hfun]

/-- Opening a description-free formula with a parameter commutes with `toFormula`. -/
theorem BaseFormula.toFormula_openParam (φ : BaseFormula 1) (a : ℕ) :
    (φ.openParam a).toFormula = φ.toFormula.openParam a :=
  BaseFormula.toFormula_bind (fun _ ↦ .param a) φ

/-- Composition of `BaseTerm.mapParam`. -/
theorem BaseTerm.mapParam_comp {n : ℕ} (g f : ℕ → ℕ) (t : BaseTerm n) :
    (t.mapParam f).mapParam g = t.mapParam (g ∘ f) := by
  cases t <;> rfl

/-- Composition of `BaseFormula.mapParam`. -/
theorem BaseFormula.mapParam_comp {n : ℕ} (g f : ℕ → ℕ) (φ : BaseFormula n) :
    (φ.mapParam f).mapParam g = φ.mapParam (g ∘ f) := by
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.mapParam_pred]
      congr 1; funext i; exact BaseTerm.mapParam_comp g f (ts i)
  | existsE t => simp only [BaseFormula.mapParam_existsE, BaseTerm.mapParam_comp]
  | eq t₁ t₂ => simp only [BaseFormula.mapParam_eq, BaseTerm.mapParam_comp]
  | neg φ ih => simp only [BaseFormula.mapParam_neg, ih]
  | and φ ψ ih₁ ih₂ => simp only [BaseFormula.mapParam_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [BaseFormula.mapParam_imp, ih₁, ih₂]
  | all φ ih => simp only [BaseFormula.mapParam_all, ih]

/-- Composition of `Term.mapParam`. -/
theorem Term.mapParam_comp {n : ℕ} (g f : ℕ → ℕ) (t : Term n) :
    (t.mapParam f).mapParam g = t.mapParam (g ∘ f) := by
  cases t with
  | param a => rfl
  | bvar i => rfl
  | iota φ => simp only [Term.mapParam_iota, BaseFormula.mapParam_comp]

/-- Composition of `Formula.mapParam`. -/
theorem Formula.mapParam_comp {n : ℕ} (g f : ℕ → ℕ) (φ : Formula n) :
    (φ.mapParam f).mapParam g = φ.mapParam (g ∘ f) := by
  induction φ with
  | pred k p ts =>
      simp only [Formula.mapParam_pred]
      congr 1; funext i; exact Term.mapParam_comp g f (ts i)
  | existsE t => simp only [Formula.mapParam_existsE, Term.mapParam_comp]
  | eq t₁ t₂ => simp only [Formula.mapParam_eq, Term.mapParam_comp]
  | neg φ ih => simp only [Formula.mapParam_neg, ih]
  | and φ ψ ih₁ ih₂ => simp only [Formula.mapParam_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [Formula.mapParam_imp, ih₁, ih₂]
  | all φ ih => simp only [Formula.mapParam_all, ih]

/-- Congruence of `BaseTerm.mapParam` on occurring parameters. -/
theorem BaseTerm.mapParam_congr {n : ℕ} {f g : ℕ → ℕ} {t : BaseTerm n}
    (h : ∀ a ∈ t.params, f a = g a) : t.mapParam f = t.mapParam g := by
  cases t with
  | param a =>
      simp only [BaseTerm.mapParam_param]
      congr 1
      exact h a (by simp)
  | bvar _ => rfl

/-- Congruence of `BaseFormula.mapParam` on occurring parameters. -/
theorem BaseFormula.mapParam_congr {n : ℕ} {f g : ℕ → ℕ} {φ : BaseFormula n}
    (h : ∀ a ∈ φ.params, f a = g a) : φ.mapParam f = φ.mapParam g := by
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.mapParam_pred]
      congr 1; funext i
      exact BaseTerm.mapParam_congr (fun a ha ↦
        h a (by simp only [BaseFormula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨i, ha⟩))
  | existsE t =>
      simp only [BaseFormula.mapParam_existsE]
      congr 1; exact BaseTerm.mapParam_congr (by simpa using h)
  | eq t₁ t₂ =>
      simp only [BaseFormula.mapParam_eq]
      congr 1
      · exact BaseTerm.mapParam_congr (fun a ha ↦ h a (by simp [ha]))
      · exact BaseTerm.mapParam_congr (fun a ha ↦ h a (by simp [ha]))
  | neg φ ih => simp only [BaseFormula.mapParam_neg, ih (by simpa using h)]
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.mapParam_and]
      congr 1
      · exact ih₁ (fun a ha ↦ h a (by simp [ha]))
      · exact ih₂ (fun a ha ↦ h a (by simp [ha]))
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.mapParam_imp]
      congr 1
      · exact ih₁ (fun a ha ↦ h a (by simp [ha]))
      · exact ih₂ (fun a ha ↦ h a (by simp [ha]))
  | all φ ih => simp only [BaseFormula.mapParam_all, ih (by simpa using h)]

/-- Congruence of `Term.mapParam` on occurring parameters. -/
theorem Term.mapParam_congr {n : ℕ} {f g : ℕ → ℕ} {t : Term n}
    (h : ∀ a ∈ t.params, f a = g a) : t.mapParam f = t.mapParam g := by
  cases t with
  | param a =>
      simp only [Term.mapParam_param]
      congr 1; exact h a (by simp)
  | bvar _ => rfl
  | iota φ =>
      simp only [Term.mapParam_iota]
      congr 1; exact BaseFormula.mapParam_congr (by simpa using h)

/-- Congruence of `Formula.mapParam` on occurring parameters. -/
theorem Formula.mapParam_congr {n : ℕ} {f g : ℕ → ℕ} {φ : Formula n}
    (h : ∀ a ∈ φ.params, f a = g a) : φ.mapParam f = φ.mapParam g := by
  induction φ with
  | pred k p ts =>
      simp only [Formula.mapParam_pred]
      congr 1; funext i
      exact Term.mapParam_congr (fun a ha ↦
        h a (by simp only [Formula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨i, ha⟩))
  | existsE t =>
      simp only [Formula.mapParam_existsE]
      congr 1; exact Term.mapParam_congr (by simpa using h)
  | eq t₁ t₂ =>
      simp only [Formula.mapParam_eq]
      congr 1
      · exact Term.mapParam_congr (fun a ha ↦ h a (by simp [ha]))
      · exact Term.mapParam_congr (fun a ha ↦ h a (by simp [ha]))
  | neg φ ih => simp only [Formula.mapParam_neg, ih (by simpa using h)]
  | and φ ψ ih₁ ih₂ =>
      simp only [Formula.mapParam_and]
      congr 1
      · exact ih₁ (fun a ha ↦ h a (by simp [ha]))
      · exact ih₂ (fun a ha ↦ h a (by simp [ha]))
  | imp φ ψ ih₁ ih₂ =>
      simp only [Formula.mapParam_imp]
      congr 1
      · exact ih₁ (fun a ha ↦ h a (by simp [ha]))
      · exact ih₂ (fun a ha ↦ h a (by simp [ha]))
  | all φ ih => simp only [Formula.mapParam_all, ih (by simpa using h)]

/-- `Formula.mapParam id` is the identity. -/
theorem Formula.mapParam_id {n : ℕ} (φ : Formula n) : φ.mapParam id = φ := by
  have hbase : ∀ {m : ℕ} (ψ : BaseFormula m), ψ.mapParam id = ψ := by
    intro m ψ
    induction ψ with
    | pred k p ts =>
        simp only [BaseFormula.mapParam_pred]
        congr 1; funext i; cases ts i <;> rfl
    | existsE t => cases t <;> rfl
    | eq t₁ t₂ => cases t₁ <;> cases t₂ <;> rfl
    | neg ψ ih => simp only [BaseFormula.mapParam_neg, ih]
    | and ψ₁ ψ₂ ih₁ ih₂ => simp only [BaseFormula.mapParam_and, ih₁, ih₂]
    | imp ψ₁ ψ₂ ih₁ ih₂ => simp only [BaseFormula.mapParam_imp, ih₁, ih₂]
    | all ψ ih => simp only [BaseFormula.mapParam_all, ih]
  have hterm : ∀ {m : ℕ} (t : Term m), t.mapParam id = t := by
    intro m t
    cases t with
    | param _ => rfl
    | bvar _ => rfl
    | iota ψ => simp only [Term.mapParam_iota, hbase]
  induction φ with
  | pred k p ts =>
      simp only [Formula.mapParam_pred]
      congr 1; funext i; exact hterm (ts i)
  | existsE t => simp only [Formula.mapParam_existsE, hterm]
  | eq t₁ t₂ => simp only [Formula.mapParam_eq, hterm]
  | neg φ ih => simp only [Formula.mapParam_neg, ih]
  | and φ ψ ih₁ ih₂ => simp only [Formula.mapParam_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [Formula.mapParam_imp, ih₁, ih₂]
  | all φ ih => simp only [Formula.mapParam_all, ih]

/-- Replacing a parameter that does not occur in `φ` is a no-op. -/
theorem Formula.substParam_of_not_mem {n : ℕ} {b c : ℕ} {φ : Formula n} (hb : b ∉ φ.params) :
    φ.substParam b c = φ := by
  calc φ.substParam b c = φ.mapParam id :=
        Formula.mapParam_congr (fun a ha ↦ by
          rw [replaceParam_apply, id_eq]
          split_ifs with heq
          · exact False.elim (hb (heq ▸ ha))
          · rfl)
    _ = φ := Formula.mapParam_id φ

/-- Replacing a parameter that does not occur in `B` leaves `B` unchanged. -/
theorem Bisequent.substParam_of_fresh {b c : ℕ} {B : Bisequent} (hb : B.Fresh b) :
    B.substParam b c = B := by
  rcases B with ⟨Γ, Δ, Λ, Θ⟩
  rcases hb with ⟨hΓ, hΔ, hΛ, hΘ⟩
  have hmap : ∀ {S : Multiset Sentence}, (∀ φ ∈ S, b ∉ φ.params) →
      S.map (Formula.mapParam (replaceParam b c)) = S := by
    intro S hS
    have h1 : S.map (Formula.mapParam (replaceParam b c)) = S.map id :=
      Multiset.map_congr rfl (fun φ hφ ↦ Formula.substParam_of_not_mem (b := b) (c := c) (hS φ hφ))
    simpa only [Multiset.map_id] using h1
  exact Bisequent.ext (hmap hΓ) (hmap hΔ) (hmap hΛ) (hmap hΘ)

/-- Parameters of `BaseTerm.mapParam f t` are images under `f`. -/
theorem BaseTerm.params_mapParam {n : ℕ} (f : ℕ → ℕ) (t : BaseTerm n) :
    (t.mapParam f).params = t.params.image f := by
  cases t <;> simp

/-- Parameters of `BaseFormula.mapParam f φ` are images under `f`. -/
theorem BaseFormula.params_mapParam {n : ℕ} (f : ℕ → ℕ) (φ : BaseFormula n) :
    (φ.mapParam f).params = φ.params.image f := by
  induction φ with
  | pred k p ts =>
      ext x
      simp only [BaseFormula.mapParam_pred, BaseFormula.params_pred, Finset.mem_biUnion,
        Finset.mem_univ, true_and, BaseTerm.params_mapParam, Finset.mem_image]
      tauto
  | existsE t => simpa using BaseTerm.params_mapParam f t
  | eq t₁ t₂ =>
      simp only [BaseFormula.mapParam_eq, BaseFormula.params_eq, Finset.image_union,
        BaseTerm.params_mapParam]
  | neg φ ih => simpa using ih
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.mapParam_and, BaseFormula.params_and, Finset.image_union, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.mapParam_imp, BaseFormula.params_imp, Finset.image_union, ih₁, ih₂]
  | all φ ih => simpa using ih

/-- Parameters of `Term.mapParam f t` are images under `f`. -/
theorem Term.params_mapParam {n : ℕ} (f : ℕ → ℕ) (t : Term n) :
    (t.mapParam f).params = t.params.image f := by
  cases t with
  | param a => simp
  | bvar _ => simp
  | iota φ => simpa using BaseFormula.params_mapParam f φ

/-- Parameters of `Formula.mapParam f φ` are images under `f`. -/
theorem Formula.params_mapParam {n : ℕ} (f : ℕ → ℕ) (φ : Formula n) :
    (φ.mapParam f).params = φ.params.image f := by
  induction φ with
  | pred k p ts =>
      ext x
      simp only [Formula.mapParam_pred, Formula.params_pred, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Term.params_mapParam, Finset.mem_image]
      tauto
  | existsE t => simpa using Term.params_mapParam f t
  | eq t₁ t₂ =>
      simp only [Formula.mapParam_eq, Formula.params_eq, Finset.image_union, Term.params_mapParam]
  | neg φ ih => simpa using ih
  | and φ ψ ih₁ ih₂ =>
      simp only [Formula.mapParam_and, Formula.params_and, Finset.image_union, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [Formula.mapParam_imp, Formula.params_imp, Finset.image_union, ih₁, ih₂]
  | all φ ih => simpa using ih

/-- Freshness is preserved under replacing `b` by `c` when `a ≠ c` and `a` was fresh. -/
theorem Bisequent.fresh_substParam {a b c : ℕ} {B : Bisequent}
    (ha : B.Fresh a) (hac : a ≠ c) : (B.substParam b c).Fresh a := by
  rcases ha with ⟨hΓ, hΔ, hΛ, hΘ⟩
  have hmem : ∀ {S : Multiset Sentence}, (∀ φ ∈ S, a ∉ φ.params) →
      ∀ ψ ∈ S.map (Formula.mapParam (replaceParam b c)), a ∉ ψ.params := by
    intro S hS ψ hψ
    rcases Multiset.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
    rw [Formula.params_mapParam, Finset.mem_image]
    rintro ⟨x, hx, hfx⟩
    rw [replaceParam_apply] at hfx
    split_ifs at hfx with hxb
    · exact hac hfx.symm
    · exact hS φ hφ (hfx ▸ hx)
  exact ⟨hmem hΓ, hmem hΔ, hmem hΛ, hmem hΘ⟩

/-! ### Complexity lemmas -/

/-- Every description-free formula has strictly positive complexity. -/
theorem BaseFormula.complexity_pos {n : ℕ} (φ : BaseFormula n) : 0 < φ.complexity := by
  cases φ <;> simp

/-- Every formula in `L_ι^=` has strictly positive complexity. -/
theorem Formula.complexity_pos {n : ℕ} (φ : Formula n) : 0 < φ.complexity := by
  cases φ <;> simp

/-- `BaseFormula.bind` preserves complexity. -/
theorem BaseFormula.complexity_bind {n m : ℕ} (ρ : Fin n → BaseTerm m) (φ : BaseFormula n) :
    (φ.bind ρ).complexity = φ.complexity := by
  induction φ generalizing m with
  | pred _ _ _ => simp
  | existsE _ => simp
  | eq _ _ => simp
  | neg φ ih => simp only [BaseFormula.bind_neg, BaseFormula.complexity_neg, ih]
  | and φ ψ ih₁ ih₂ => simp only [BaseFormula.bind_and, BaseFormula.complexity_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [BaseFormula.bind_imp, BaseFormula.complexity_imp, ih₁, ih₂]
  | all φ ih => simp only [BaseFormula.bind_all, BaseFormula.complexity_all, ih]

/-- `BaseFormula.mapParam` preserves complexity. -/
theorem BaseFormula.complexity_mapParam {n : ℕ} (f : ℕ → ℕ) (φ : BaseFormula n) :
    (φ.mapParam f).complexity = φ.complexity := by
  induction φ with
  | pred _ _ _ => simp
  | existsE _ => simp
  | eq _ _ => simp
  | neg φ ih => simp only [BaseFormula.mapParam_neg, BaseFormula.complexity_neg, ih]
  | and φ ψ ih₁ ih₂ => simp only [BaseFormula.mapParam_and, BaseFormula.complexity_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [BaseFormula.mapParam_imp, BaseFormula.complexity_imp, ih₁, ih₂]
  | all φ ih => simp only [BaseFormula.mapParam_all, BaseFormula.complexity_all, ih]

/-- `Term.mapParam` preserves complexity. -/
theorem Term.complexity_mapParam {n : ℕ} (f : ℕ → ℕ) (t : Term n) :
    (t.mapParam f).complexity = t.complexity := by
  cases t with
  | param _ => simp
  | bvar _ => simp
  | iota φ => simp only [Term.mapParam_iota, Term.complexity_iota, BaseFormula.complexity_mapParam]

/-- `Formula.mapParam` preserves complexity. -/
theorem Formula.complexity_mapParam {n : ℕ} (f : ℕ → ℕ) (φ : Formula n) :
    (φ.mapParam f).complexity = φ.complexity := by
  induction φ with
  | pred k p ts =>
      simp only [Formula.mapParam_pred, Formula.complexity_pred, Term.complexity_mapParam]
  | existsE t =>
      simp only [Formula.mapParam_existsE, Formula.complexity_existsE, Term.complexity_mapParam]
  | eq t₁ t₂ =>
      simp only [Formula.mapParam_eq, Formula.complexity_eq, Term.complexity_mapParam]
  | neg φ ih => simp only [Formula.mapParam_neg, Formula.complexity_neg, ih]
  | and φ ψ ih₁ ih₂ => simp only [Formula.mapParam_and, Formula.complexity_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [Formula.mapParam_imp, Formula.complexity_imp, ih₁, ih₂]
  | all φ ih => simp only [Formula.mapParam_all, Formula.complexity_all, ih]

/-- `Term.lift` preserves complexity. -/
theorem Term.complexity_lift {n : ℕ} (t : Term n) : t.lift.complexity = t.complexity := by
  cases t <;> simp

/-- Binding bound variables to zero-complexity terms (parameters or bound variables)
preserves formula complexity. -/
theorem Formula.complexity_bind_zero {n m : ℕ} {ρ : Fin n → Term m}
    (hρ : ∀ i, (ρ i).complexity = 0) (φ : Formula n) :
    (φ.bind ρ).complexity = φ.complexity := by
  have hterm : ∀ {k l : ℕ} {σ : Fin k → Term l}, (∀ i, (σ i).complexity = 0) →
      ∀ t : Term k, (t.bind σ).complexity = t.complexity := by
    intro k l σ hσ t
    cases t with
    | param _ => simp
    | bvar i => simp [hσ i]
    | iota _ => simp
  induction φ generalizing m with
  | pred k p ts =>
      simp only [Formula.bind_pred, Formula.complexity_pred]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact hterm hρ (ts i)
  | existsE t =>
      simp only [Formula.bind_existsE, Formula.complexity_existsE, hterm hρ]
  | eq t₁ t₂ =>
      simp only [Formula.bind_eq, Formula.complexity_eq, hterm hρ]
  | neg φ ih => simp only [Formula.bind_neg, Formula.complexity_neg, ih hρ]
  | and φ ψ ih₁ ih₂ => simp only [Formula.bind_and, Formula.complexity_and, ih₁ hρ, ih₂ hρ]
  | imp φ ψ ih₁ ih₂ => simp only [Formula.bind_imp, Formula.complexity_imp, ih₁ hρ, ih₂ hρ]
  | all φ ih =>
      simp only [Formula.bind_all, Formula.complexity_all]
      have hlift : ∀ i, (Term.liftEnv ρ i).complexity = 0 := fun i ↦
        Fin.cases (by simp) (fun j ↦ by
          simp only [Term.liftEnv_succ, Term.complexity_lift, hρ j]) i
      rw [ih hlift]

/-- Opening `φ : Formula 1` with a parameter preserves complexity. -/
theorem Formula.complexity_openParam (φ : Formula 1) (a : ℕ) :
    (φ.openParam a).complexity = φ.complexity :=
  Formula.complexity_bind_zero (fun _ ↦ by simp) φ

/-- Embedding a `BaseFormula n` into `Formula n` preserves complexity. -/
theorem BaseFormula.complexity_toFormula {n : ℕ} (φ : BaseFormula n) :
    φ.toFormula.complexity = φ.complexity := by
  have hterm : ∀ {m : ℕ} (t : BaseTerm m), t.toTerm.complexity = 0 := by
    intro m t; cases t <;> simp
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.toFormula_pred, Formula.complexity_pred, BaseFormula.complexity_pred,
        hterm, Finset.sum_const_zero, add_zero]
  | existsE t =>
      simp only [BaseFormula.toFormula_existsE, Formula.complexity_existsE,
        BaseFormula.complexity_existsE, hterm, add_zero]
  | eq t₁ t₂ =>
      simp only [BaseFormula.toFormula_eq, Formula.complexity_eq, BaseFormula.complexity_eq,
        hterm, add_zero]
  | neg φ ih =>
      simp only [BaseFormula.toFormula_neg, Formula.complexity_neg, BaseFormula.complexity_neg, ih]
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_and, Formula.complexity_and, BaseFormula.complexity_and,
        ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_imp, Formula.complexity_imp, BaseFormula.complexity_imp,
        ih₁, ih₂]
  | all φ ih =>
      simp only [BaseFormula.toFormula_all, Formula.complexity_all, BaseFormula.complexity_all, ih]

/-- Crucial cut-rank inequality for DD rules: `φ[x/b]` has strictly smaller complexity
than `c = ιx φ` (`main.tex:905, 945`). -/
theorem formulaComplexity_openParam_lt_paramEqDD (φ : BaseFormula 1) (b c : ℕ) :
    (φ.openParam b).toFormula.complexity <
      ((Formula.eq (.param c) (.iota φ)) : Sentence).complexity := by
  rw [BaseFormula.complexity_toFormula, BaseFormula.openParam_eq_bind, BaseFormula.complexity_bind]
  simp only [Formula.complexity_eq, Term.complexity_param, Term.complexity_iota]
  omega

/-- Crucial cut-rank inequality for DD rules: `b = d` has strictly smaller complexity
than `c = ιx φ` (`main.tex:945`). -/
theorem formulaComplexity_paramEq_lt_paramEqDD (φ : BaseFormula 1) (b c d : ℕ) :
    ((Formula.eq (.param b) (.param d)) : Sentence).complexity <
      ((Formula.eq (.param c) (.iota φ)) : Sentence).complexity := by
  have hpos := φ.complexity_pos
  simp only [Formula.complexity_eq, Term.complexity_param, Term.complexity_iota]
  omega

/-! ### Closed terms, parameter sets, and nested binder composition -/

/-- Every `BaseTerm 0` is a parameter. -/
theorem BaseTerm.eq_param (t : BaseTerm 0) : ∃ a : ℕ, t = .param a := by
  cases t with
  | param a => exact ⟨a, rfl⟩
  | bvar i => exact Fin.elim0 i

/-- Every closed term (`Term 0`) is either a parameter or a definite description. -/
theorem Term.eq_param_or_iota (t : ClosedTerm) :
    (∃ a : ℕ, t = .param a) ∨ (∃ φ : BaseFormula 1, t = .iota φ) := by
  cases t with
  | param a => exact Or.inl ⟨a, rfl⟩
  | bvar i => exact Fin.elim0 i
  | iota φ => exact Or.inr ⟨φ, rfl⟩

/-- `BaseFormula.params` matches `Formula.params` after `toFormula`. -/
theorem BaseFormula.params_toFormula {n : ℕ} (φ : BaseFormula n) :
    φ.toFormula.params = φ.params := by
  have hterm : ∀ {m : ℕ} (t : BaseTerm m), t.toTerm.params = t.params := by
    intro m t; cases t <;> simp
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.toFormula_pred, Formula.params_pred, BaseFormula.params_pred, hterm]
  | existsE t => simpa using hterm t
  | eq t₁ t₂ =>
      simp only [BaseFormula.toFormula_eq, Formula.params_eq, BaseFormula.params_eq, hterm]
  | neg φ ih => simpa using ih
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_and, Formula.params_and, BaseFormula.params_and, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.toFormula_imp, Formula.params_imp, BaseFormula.params_imp, ih₁, ih₂]
  | all φ ih => simpa using ih

/-- Parameters of `φ.openParam a` are contained in `{a} ∪ φ.params`. -/
theorem Formula.params_openParam_subset (φ : Formula 1) (a : ℕ) :
    (φ.openParam a).params ⊆ insert a φ.params := by
  have hbind : ∀ {n m : ℕ} (ρ : Fin n → Term m) (ψ : Formula n),
      (ψ.bind ρ).params ⊆ ψ.params ∪ Finset.univ.biUnion (fun i ↦ (ρ i).params) := by
    intro n m ρ ψ
    induction ψ generalizing m with
    | pred k p ts =>
        intro x hx
        simp only [Formula.bind_pred, Formula.params_pred, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hx
        rcases hx with ⟨j, hj⟩
        cases hts : ts j with
        | param b =>
            rw [hts] at hj
            simp only [Term.bind_param, Term.params_param, Finset.mem_singleton] at hj
            rw [Finset.mem_union]
            left
            simp only [Formula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨j, by simp [hts, hj]⟩
        | bvar i =>
            rw [hts] at hj
            rw [Finset.mem_union]
            right
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, hj⟩
        | iota χ =>
            rw [hts] at hj
            rw [Finset.mem_union]
            left
            simp only [Formula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨j, ?_⟩
            simpa [hts] using hj
    | existsE t =>
        intro x hx
        cases t with
        | param b => exact Finset.mem_union_left _ (by simpa using hx)
        | bvar i =>
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using hx⟩)
        | iota χ => exact Finset.mem_union_left _ (by simpa using hx)
    | eq t₁ t₂ =>
        have ht : ∀ t : Term _, (t.bind ρ).params ⊆
            t.params ∪ Finset.univ.biUnion (fun i ↦ (ρ i).params) := by
          intro t x hx
          cases t with
          | param b => exact Finset.mem_union_left _ (by simpa using hx)
          | bvar i =>
              exact Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using hx⟩)
          | iota χ => exact Finset.mem_union_left _ (by simpa using hx)
        intro x hx
        simp only [Formula.bind_eq, Formula.params_eq, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · rcases Finset.mem_union.mp (ht t₁ hx) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · rcases Finset.mem_union.mp (ht t₂ hx) with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
    | neg ψ ih => simpa using ih ρ
    | and ψ₁ ψ₂ ih₁ ih₂ =>
        intro x hx
        simp only [Formula.bind_and, Formula.params_and, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · rcases Finset.mem_union.mp (ih₁ ρ hx) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · rcases Finset.mem_union.mp (ih₂ ρ hx) with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
        intro x hx
        simp only [Formula.bind_imp, Formula.params_imp, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · rcases Finset.mem_union.mp (ih₁ ρ hx) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · rcases Finset.mem_union.mp (ih₂ ρ hx) with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
    | all ψ ih =>
        intro x hx
        have hsub := ih (Term.liftEnv ρ) (by simpa using hx)
        rcases Finset.mem_union.mp hsub with h | h
        · exact Finset.mem_union_left _ (by simpa using h)
        · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h
          rcases h with ⟨i, hi⟩
          refine Fin.cases ?_ ?_ i hi
          · intro h0; simp at h0
          · intro j hj
            have hlift : ∀ t : Term m, t.lift.params = t.params := fun t ↦ by
              cases t <;> simp
            simp only [Term.liftEnv_succ, hlift] at hj
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
  intro x hx
  rcases Finset.mem_union.mp (hbind (fun _ ↦ .param a) φ hx) with h | h
  · exact Finset.mem_insert_of_mem h
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Term.params_param,
      Finset.mem_singleton] at h
    rcases h with ⟨_, rfl⟩
    exact Finset.mem_insert_self _ _

/-- `Formula.openParam` with `a` followed by substituting `a ↦ b` equals `openParam b`
whenever `a ∉ φ.params`. -/
theorem Formula.substParam_openParam_of_not_mem {φ : Formula 1} {a b : ℕ}
    (ha : a ∉ φ.params) :
    (φ.openParam a).substParam a b = φ.openParam b := by
  rw [Formula.substParam_eq_mapParam, Formula.mapParam_openParam, replaceParam_self]
  change (φ.substParam a b).openParam b = φ.openParam b
  rw [Formula.substParam_of_not_mem ha]

/-- `BaseFormula.openParam` followed by `substParam a b` equals `openParam b`
whenever `a ∉ φ.params`. -/
theorem BaseFormula.substParam_openParam_of_not_mem {φ : BaseFormula 1} {a b : ℕ}
    (ha : a ∉ φ.params) :
    (φ.openParam a).toFormula.substParam a b = (φ.openParam b).toFormula := by
  rw [BaseFormula.toFormula_openParam, BaseFormula.toFormula_openParam]
  exact Formula.substParam_openParam_of_not_mem (by rwa [BaseFormula.params_toFormula])

/-- Composition of bound-variable substitutions on `Formula`. -/
theorem Formula.bind_bind {n m k : ℕ} (τ₁ : Fin n → Term m) (τ₂ : Fin m → Term k)
    (χ : Formula n) :
    (χ.bind τ₁).bind τ₂ = χ.bind (fun i ↦ (τ₁ i).bind τ₂) := by
  have hterm : ∀ {a b c : ℕ} (f : Fin a → Term b) (g : Fin b → Term c) (t : Term a),
      (t.bind f).bind g = t.bind (fun i ↦ (f i).bind g) := by
    intro a b c f g t; cases t <;> rfl
  have hlift : ∀ {b c : ℕ} (g : Fin b → Term c) (t : Term b),
      t.lift.bind (Term.liftEnv g) = (t.bind g).lift := by
    intro b c g t; cases t <;> rfl
  induction χ generalizing m k with
  | pred ar p ts =>
      simp only [Formula.bind_pred]; congr 1; funext i; exact hterm τ₁ τ₂ (ts i)
  | existsE t => simp only [Formula.bind_existsE, hterm]
  | eq t₁ t₂ => simp only [Formula.bind_eq, hterm]
  | neg χ ih => simp only [Formula.bind_neg, ih]
  | and χ₁ χ₂ ih₁ ih₂ => simp only [Formula.bind_and, ih₁, ih₂]
  | imp χ₁ χ₂ ih₁ ih₂ => simp only [Formula.bind_imp, ih₁, ih₂]
  | all χ ih =>
      simp only [Formula.bind_all, ih]
      have hfun : (fun i ↦ (Term.liftEnv τ₁ i).bind (Term.liftEnv τ₂)) =
          Term.liftEnv (fun i ↦ (τ₁ i).bind τ₂) := by
        funext i
        refine Fin.cases rfl (fun j ↦ ?_) i
        simp only [Term.liftEnv_succ, hlift]
      rw [hfun]

/-- Opening `liftUnderOuter φ` at the outer variable `y ↦ a` and inner variable `x ↦ b`
gives `(φ.openParam b).toFormula`. -/
theorem openParam_liftUnderOuter (φ : BaseFormula 1) (a b : ℕ) :
    ((liftUnderOuter φ).bind (Term.liftEnv (fun _ : Fin 1 ↦ Term.param a))).openParam b =
      (φ.openParam b).toFormula := by
  rw [liftUnderOuter_eq, Formula.openParam_eq_open₀, Formula.open₀_eq_bind,
    BaseFormula.toFormula_bind, Formula.bind_bind, Formula.bind_bind,
    BaseFormula.toFormula_openParam, Formula.openParam_eq_open₀, Formula.open₀_eq_bind]
  rfl

end Papers.arxiv_2412_01712

end
