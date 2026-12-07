module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01414.STheory

/-!
# Definite Description Theories and Weak Russellian Principles (`Section 3`)

This module formalizes the definite-description examples and Russellian weak principles in
Section 3 of Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation of the General Theory of
Term-Forming Operators"* (`arXiv:2412.01414`, `main.tex`,
lines 315–352), under standard Lean axioms:

## Main declarations

- `wEXTFormula`, `wAVFormula`, `rosserAxiom`, `wEXT_of_ext`, `wAV_of_av`: Russellian weak
  principles (`wEXT`, `wAV`) and Rosser's description axiom (`main.tex`, lines 319, 342–347).
- `daCostaAxiom1`, `daCostaAxiom2`, `daCostaCalc`, `daCosta_proves_ext`,
  `daCosta_proves_av_same_var`, `not_daCostaCalc_proves_av`: Da Costa's literal schematic axioms
  (`main.tex`, lines 328–335), derivability of `EXT` and same-variable `AV`, and formal
  counterexample for distinct bound variables `x ≠ y`.
- `daCostaAxiom2Fixed`, `daCostaFixedCalc`, `daCostaFixed_proves_ext`, `daCostaFixed_proves_av`:
  chosen-object formulation with canonical fallback `τ x₀ (x₀ ≠ x₀)` deriving both `EXT` and full
  `AV` for arbitrary `x, y`.

## Source correspondence

- `main.tex` (`\section{The General Theory}`, lines 315–352,
  `arXiv:2412.01414`).

## Formalization Notes

- In `main.tex` lines 331–335, reusing the schematic bound variable `x` inside the improper
  description `ι x (x ≠ x)` of `¬∃₁ x φ(x) → ι x φ(x) = ι x (x ≠ x)` fails to equate `ι x (x ≠ x)`
  and `ι y (y ≠ y)` when `x ≠ y` (`not_daCostaCalc_proves_av`); fixing a canonical bound variable
  `x₀` in `ι x₀ (x₀ ≠ x₀)` (`daCostaFixedCalc`) recovers full `AV` (`daCostaFixed_proves_av`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section DescriptionTheories

variable {P : Type u} {ar : P → ℕ}

/-! ### 1. Russellian Weak Principles and Rosser / Da Costa Axioms -/

/-- Weak free-logic extensionality schema `wEXT` of Russellian description theory:
`E(τ x φ(x)) → (∀ x (φ(x) ↔ ψ(x)) → τ x φ(x) = τ x ψ(x))` (`main.tex`, line 342). -/
def wEXTFormula (x : ℕ) (φ ψ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (existsTerm (.tfo x φ)) (.imp (.all x (.iff φ ψ)) (.eq (.tfo x φ) (.tfo x ψ)))

/-- Weak free-logic alphabetic variance schema `wAV` of Russellian description theory:
`E(τ x φ₁(x)) → τ x φ₁(x) = τ y φ₂(y)` (`main.tex`, line 347). -/
def wAVFormula (x y : ℕ) (φ₁ φ₂ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (existsTerm (.tfo x φ₁)) (.eq (.tfo x φ₁) (.tfo y φ₂))

/-- Rosser's description axiom in classical logic (`main.tex`, line 319):
`∃₁ x φ(x) → ∀ x (x = τ x φ(x) ↔ φ(x))`. -/
def rosserAxiom (x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (existsUnique x φ) (.all x (.iff (.eq (.bvar x) (.tfo x φ)) φ))

/-- Da Costa's first description axiom (`main.tex`, line 328):
`∃₁ x φ(x) → ∀ x (x = τ x φ(x) → φ(x))`. -/
def daCostaAxiom1 (x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (existsUnique x φ) (.all x (.imp (.eq (.bvar x) (.tfo x φ)) φ))

/-- Da Costa's second description axiom as written in `main.tex` (line 331):
`¬ ∃₁ x φ(x) → τ x φ(x) = τ x (x ≠ x)`. -/
def daCostaAxiom2 (x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (.neg (existsUnique x φ))
    (.eq (.tfo x φ) (.tfo x (.neg (.eq (.bvar x) (.bvar x)))))

/-- Axiomatic extension of `GCI` with `daCostaAxiom1` and `daCostaAxiom2`. -/
def daCostaCalc : CalcSpec P ar :=
  GCI.withAxioms
    ({s | ∃ (x : ℕ) (φ : TFOFormula P ar), s = ⟨0, {daCostaAxiom1 x φ}⟩} ∪
     {s | ∃ (x : ℕ) (φ : TFOFormula P ar), s = ⟨0, {daCostaAxiom2 x φ}⟩})

/-- Chosen-object formulation of Da Costa's second description axiom with a fixed canonical bound
variable `x₀` in the improper description `τ x₀ (x₀ ≠ x₀)`:
`¬ ∃₁ x φ(x) → τ x φ(x) = τ x₀ (x₀ ≠ x₀)`. -/
def daCostaAxiom2Fixed (x₀ x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar :=
  .imp (.neg (existsUnique x φ))
    (.eq (.tfo x φ) (.tfo x₀ (.neg (.eq (.bvar x₀) (.bvar x₀)))))

/-- Axiomatic extension of `GCI` with `daCostaAxiom1` and `daCostaAxiom2Fixed x₀`. -/
def daCostaFixedCalc (x₀ : ℕ) : CalcSpec P ar :=
  GCI.withAxioms
    ({s | ∃ (x : ℕ) (φ : TFOFormula P ar), s = ⟨0, {daCostaAxiom1 x φ}⟩} ∪
     {s | ∃ (x : ℕ) (φ : TFOFormula P ar), s = ⟨0, {daCostaAxiom2Fixed x₀ x φ}⟩})

private def castAntAC {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ₁, Δ⟩)
    (h : Γ₁ = Γ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) :
    TFODeriv spec ⟨Γ₂, Δ⟩ := TFODeriv.castAnt h d

private noncomputable def ax_of_mem {spec : CalcSpec P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {ψ : TFOFormula P ar} (hΓ : ψ ∈ Γ) (hΔ : ψ ∈ Δ) : TFODeriv spec ⟨Γ, Δ⟩ := by
  classical
  exact TFODeriv.castAnt (Multiset.cons_erase hΓ)
    (TFODeriv.castSuc (Multiset.cons_erase hΔ) (.ax ψ (Γ.erase ψ) (Δ.erase ψ)))

private theorem mem_mset_1 {α : Type*} (a : α) (s : Multiset α) : a ∈ a ::ₘ s :=
  Multiset.mem_cons_self a s

private theorem mem_mset_single {α : Type*} (a : α) : a ∈ ({a} : Multiset α) :=
  Multiset.mem_singleton_self a

private theorem not_mem_params_singleton {a : ℕ} {φ : TFOFormula P ar} (h : a ∉ paramsFormula φ) :
    a ∉ paramsMultiset ({φ} : Multiset (TFOFormula P ar)) := by
  change a ∉ paramsMultiset (φ ::ₘ 0)
  rw [paramsMultiset_cons, paramsMultiset_zero, Finset.union_empty]; exact h

private theorem not_mem_params_pair {a : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (h₁ : a ∉ paramsFormula φ₁) (h₂ : a ∉ paramsFormula φ₂) :
    a ∉ paramsMultiset ({φ₁, φ₂} : Multiset (TFOFormula P ar)) := by
  rw [Multiset.insert_eq_cons, paramsMultiset_cons, Finset.mem_union, not_or]
  exact ⟨h₁, not_mem_params_singleton h₂⟩

private theorem not_mem_params_triple {a : ℕ} {φ₁ φ₂ φ₃ : TFOFormula P ar}
    (h₁ : a ∉ paramsFormula φ₁) (h₂ : a ∉ paramsFormula φ₂) (h₃ : a ∉ paramsFormula φ₃) :
    a ∉ paramsMultiset ({φ₁, φ₂, φ₃} : Multiset (TFOFormula P ar)) := by
  rw [Multiset.insert_eq_cons, paramsMultiset_cons, Finset.mem_union, not_or]
  exact ⟨h₁, not_mem_params_pair h₂ h₃⟩

private theorem not_mem_params_instBVar {x : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar} {a : ℕ}
    (hφ : a ∉ paramsFormula φ) (ht : a ∉ paramsTerm t) :
    a ∉ paramsFormula (instBVarFormula x t φ) := by
  intro h; rcases Finset.mem_union.mp (paramsFormula_instBVarFormula_subset x t φ h) with h1 | h2
  · exact hφ h1
  · exact ht h2

private theorem not_mem_freeBVars_instBVar_bvar {x y : ℕ} {φ : TFOFormula P ar} (hyx : y ≠ x) :
    x ∉ freeBVarsFormula (instBVarFormula x (.bvar y) φ) := by
  intro h; have := freeBVarsFormula_instBVarFormula_subset x (.bvar y) φ h
  change x ∈ (freeBVarsFormula φ).erase x ∪ {y} at this; simp [hyx.symm] at this

private theorem lc_tfo_of_subset {x : ℕ} {χ : TFOFormula P ar} (h : freeBVarsFormula χ ⊆ {x}) :
    LocallyClosedTerm (.tfo x χ) := by
  rw [locallyClosedTerm_def, Finset.eq_empty_iff_forall_notMem]
  intro z hz; simp only [freeBVarsTerm, Finset.mem_erase] at hz
  exact hz.1 (Finset.mem_singleton.mp (h hz.2))

/-- Weak extensionality `wEXT` follows from `EXT` by weakening. -/
theorem wEXT_of_ext {spec : CalcSpec P ar} (hcut : spec.allowCut = true)
    (x : ℕ) (φ ψ : TFOFormula P ar) (h : Proves spec ⟨0, {extFormula x φ ψ}⟩) :
    Proves spec ⟨0, {wEXTFormula x φ ψ}⟩ := by
  rcases h with ⟨d⟩
  have d' : TFODeriv spec
      ⟨extFormula x φ ψ ::ₘ .all x (.iff φ ψ) ::ₘ existsTerm (.tfo x φ) ::ₘ 0,
        {.eq (.tfo x φ) (.tfo x ψ)}⟩ :=
    .impL (ax_of_mem (ψ := .all x (.iff φ ψ)) (by simp) (by simp))
      (ax_of_mem (ψ := .eq (.tfo x φ) (.tfo x ψ)) (by simp) (by simp))
  have dcut := TFODeriv.cut hcut d d'; simp only [zero_add] at dcut
  exact ⟨.impR (.impR dcut)⟩

/-- Weak alphabetic variance `wAV` follows from `AV` by weakening. -/
theorem wAV_of_av {spec : CalcSpec P ar} (x y : ℕ) (φ₁ φ₂ : TFOFormula P ar)
    (h : Proves spec ⟨0, {avFormula x y φ₁ φ₂}⟩) :
    Proves spec ⟨0, {wAVFormula x y φ₁ φ₂}⟩ := by
  rcases h with ⟨d⟩; exact ⟨.impR (.weakL (existsTerm (.tfo x φ₁)) d)⟩

/-! ### 2. Derivability of `EXT` and `AV` from Da Costa's Description Axioms -/

private noncomputable def iff_subst_allL {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hpure : spec.pureQuant = false)
    (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (φ ψ : TFOFormula P ar) :
    TFODeriv spec ⟨{.all x (.iff φ ψ), instBVarFormula x t ψ}, {instBVarFormula x t φ}⟩ :=
  .allL hfree x t ht (fun h ↦ by simp [hpure] at h)
    (.iffL (ax_of_mem (ψ := instBVarFormula x t ψ) (by simp) (by simp))
      (ax_of_mem (ψ := instBVarFormula x t φ) (by simp) (by simp)))

private theorem existsUnique_imp_of_iff {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hpure : spec.pureQuant = false)
    (x : ℕ) (φ ψ : TFOFormula P ar) :
    Proves spec ⟨{.all x (.iff φ ψ), existsUnique x φ}, {existsUnique x ψ}⟩ := by
  let y₁ := freshParam (allBVarsFormula φ ∪ {x})
  let y₂ := freshParam (allBVarsFormula ψ ∪ {x})
  have hy₁ := freshParam_not_mem (allBVarsFormula φ ∪ {x})
  have hy₂ := freshParam_not_mem (allBVarsFormula ψ ∪ {x})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy₁ hy₂
  let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
  have ha := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
  simp only [Finset.mem_union, not_or] at ha
  have hfresh_a : a ∉ paramsMultiset ({.all x (.iff φ ψ)} : Multiset (TFOFormula P ar)) ∪
      paramsMultiset ({existsUnique x ψ} : Multiset (TFOFormula P ar)) ∪
      paramsFormula (.and φ (.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ)
        (.eq (.bvar y₁) (.bvar x))))) := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨not_mem_params_singleton (by
        change a ∉ paramsFormula φ ∪ paramsFormula ψ
        rw [Finset.mem_union, not_or]; exact ha),
      not_mem_params_singleton (by
        change a ∉ paramsFormula ψ ∪ (paramsFormula (instBVarFormula x (.bvar y₂) ψ) ∪ (∅ ∪ ∅))
        simp only [Finset.mem_union, Finset.notMem_empty, not_or]
        exact ⟨ha.2, ⟨not_mem_params_instBVar ha.2 (by simp [paramsTerm]), ⟨id, id⟩⟩⟩)⟩, ?_⟩
    change a ∉ paramsFormula φ ∪ (paramsFormula (instBVarFormula x (.bvar y₁) φ) ∪ (∅ ∪ ∅))
    simp only [Finset.mem_union, Finset.notMem_empty, not_or]
    exact ⟨ha.1, ⟨not_mem_params_instBVar ha.1 (by simp [paramsTerm]), ⟨id, id⟩⟩⟩
  refine ⟨TFODeriv.castAnt (Multiset.pair_comm _ _) (.exL hfree x a hfresh_a ?_)⟩
  dsimp only [instBVarFormula, instBVarTerm]
  simp only [hy₁.2, ↓reduceIte, instBVarFormula_not_mem (not_mem_freeBVars_instBVar_bvar hy₁.2)]
  refine .andL (.exR hfree x (.param a) (locallyClosedTerm_param a) (by simp [hpure]) ?_)
  change TFODeriv spec ⟨_, instBVarFormula x (.param a) (.and ψ
    (.all y₂ (.imp (instBVarFormula x (.bvar y₂) ψ) (.eq (.bvar y₂) (.bvar x))))) ::ₘ _⟩
  dsimp only [y₂, instBVarFormula, instBVarTerm]
  simp only [hy₂.2, ↓reduceIte, instBVarFormula_not_mem (not_mem_freeBVars_instBVar_bvar hy₂.2)]
  have h_perm_ab :
      .all x (.iff φ ψ) ::ₘ
        {.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a))),
         instBVarFormula x (.param a) φ} =
      instBVarFormula x (.param a) φ ::ₘ
        .all y₁ (.imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a))) ::ₘ
        {.all x (.iff φ ψ)} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  have d_iff_ab : TFODeriv spec
      ⟨instBVarFormula x (.param a) φ ::ₘ
        .all y₁ (.imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a))) ::ₘ
        {.all x (.iff φ ψ)}, {instBVarFormula x (.param a) ψ}⟩ :=
    TFODeriv.castAnt h_perm_ab
      (.allL hfree x (.param a) (locallyClosedTerm_param a) (by simp [hpure]) (φ := .iff φ ψ)
        (.iffL (ax_of_mem (ψ := instBVarFormula x (.param a) φ)
            (Multiset.mem_cons_of_mem (by simp)) (by simp))
          (ax_of_mem (ψ := instBVarFormula x (.param a) ψ) (by simp) (by simp))))
  refine .andR (by dsimp only [y₁] at d_iff_ab; exact d_iff_ab) ?_
  let b := freshParam (paramsFormula φ ∪ paramsFormula ψ ∪ {a})
  have hb := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ ∪ {a})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb
  have hfresh_b : b ∉ paramsMultiset ({instBVarFormula x (.param a) φ,
      .all y₁ (.imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a))),
      .all x (.iff φ ψ)} : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsFormula (.imp (instBVarFormula x (.bvar y₂) ψ) (.eq (.bvar y₂) (.param a))) := by
    dsimp only [b]; simp only [Finset.mem_union, not_or]
    refine ⟨⟨not_mem_params_triple
      (not_mem_params_instBVar hb.1.1 (by simp only [paramsTerm, Finset.mem_singleton]; exact hb.2))
      (by
        change _ ∉ paramsFormula (instBVarFormula x (.bvar y₁) φ) ∪ (∅ ∪ {a})
        simp only [Finset.mem_union, Finset.notMem_empty, Finset.mem_singleton, not_or]
        exact ⟨not_mem_params_instBVar hb.1.1 (by simp [paramsTerm]), ⟨id, hb.2⟩⟩)
      (by change _ ∉ paramsFormula φ ∪ paramsFormula ψ
          rw [Finset.mem_union, not_or]; exact hb.1), by simp⟩, ?_⟩
    dsimp only [paramsFormula, paramsTerm]
    simp only [Finset.mem_union, Finset.notMem_empty, Finset.mem_singleton, not_or]
    exact ⟨not_mem_params_instBVar hb.1.2 (by simp [paramsTerm]), ⟨id, hb.2⟩⟩
  refine .allR hfree y₂ b hfresh_b ?_
  dsimp only [y₂, instBVarFormula, instBVarTerm]
  simp only [↓reduceIte, instBVarFormula_bvar_subst hy₂.1]
  have d_y₁ : TFODeriv spec
      ⟨{.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a))),
        instBVarFormula x (.param b) ψ, .all x (.iff φ ψ)},
       {.eq (.param b) (.param a)}⟩ :=
    .allL hfree y₁ (.param b) (locallyClosedTerm_param b) (by simp [hpure])
      (φ := .imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a)))
      (by
        dsimp only [y₁, instBVarFormula, instBVarTerm]
        simp only [↓reduceIte, instBVarFormula_bvar_subst hy₁.1]
        exact .impL (TFODeriv.castAnt (Multiset.pair_comm _ _)
          (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR (.eq (.param b) (.param a))
            (iff_subst_allL hfree hpure x (.param b) (locallyClosedTerm_param b) φ ψ))))
          (ax_of_mem (ψ := .eq (.param b) (.param a)) (mem_mset_1 _ _) (mem_mset_single _)))
  dsimp only [y₁] at d_y₁
  exact .impR (castAntAC (.weakL (instBVarFormula x (.param a) φ) d_y₁))

private theorem existsUnique_eq_of_sat {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hpure : spec.pureQuant = false)
    (href : spec.hasRef = true) (h2ll : spec.has2LL = true) (hcut : spec.allowCut = true)
    (x : ℕ) (φ : TFOFormula P ar) (t₁ t₂ : TFOTerm P ar)
    (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂) :
    Proves spec ⟨{existsUnique x φ, instBVarFormula x t₁ φ, instBVarFormula x t₂ φ},
      {.eq t₁ t₂}⟩ := by
  let y₁ := freshParam (allBVarsFormula φ ∪ {x})
  have hy₁ := freshParam_not_mem (allBVarsFormula φ ∪ {x})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy₁
  let a := freshParam (paramsFormula φ ∪ paramsTerm t₁ ∪ paramsTerm t₂)
  have ha := freshParam_not_mem (paramsFormula φ ∪ paramsTerm t₁ ∪ paramsTerm t₂)
  simp only [Finset.mem_union, not_or] at ha
  have hfresh_a : a ∉ paramsMultiset
      ({instBVarFormula x t₁ φ, instBVarFormula x t₂ φ} : Multiset (TFOFormula P ar)) ∪
      paramsMultiset ({.eq t₁ t₂} : Multiset (TFOFormula P ar)) ∪
      paramsFormula (.and φ (.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ)
        (.eq (.bvar y₁) (.bvar x))))) := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨not_mem_params_pair
        (not_mem_params_instBVar ha.1.1 ha.1.2) (not_mem_params_instBVar ha.1.1 ha.2),
      not_mem_params_singleton (by
        change a ∉ paramsTerm t₁ ∪ paramsTerm t₂
        rw [Finset.mem_union, not_or]; exact ⟨ha.1.2, ha.2⟩)⟩, ?_⟩
    change a ∉ paramsFormula φ ∪ (paramsFormula (instBVarFormula x (.bvar y₁) φ) ∪ (∅ ∪ ∅))
    simp only [Finset.mem_union, Finset.notMem_empty, not_or]
    exact ⟨ha.1.1, ⟨not_mem_params_instBVar ha.1.1 (by simp [paramsTerm]), ⟨id, id⟩⟩⟩
  rcases proves_symm_eq (spec := spec) href h2ll t₂ (.param a)
    ht₂ (locallyClosedTerm_param a) with ⟨dsym⟩
  rcases proves_trans_eq (spec := spec) h2ll t₁ (.param a) t₂
    (locallyClosedTerm_param a) ht₂ with ⟨dtr⟩
  refine ⟨.exL hfree x a hfresh_a ?_⟩
  dsimp only [instBVarFormula, instBVarTerm]
  simp only [eq_self, hy₁.2, ↓reduceIte,
    instBVarFormula_not_mem (not_mem_freeBVars_instBVar_bvar hy₁.2)]
  refine .andL (.weakL _ ?_)
  have d_ta (s : TFOTerm P ar) (hs : LocallyClosedTerm s) :
      TFODeriv spec
        ⟨{.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a))),
          instBVarFormula x s φ}, {.eq s (.param a)}⟩ := by
    refine .allL hfree y₁ s hs (by simp [hpure])
      (φ := .imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a))) ?_
    change TFODeriv spec
      ⟨.imp (instBVarFormula y₁ s (instBVarFormula x (.bvar y₁) φ))
          (instBVarFormula y₁ s (.eq (.bvar y₁) (.param a))) ::ₘ {instBVarFormula x s φ},
       {.eq s (.param a)}⟩
    rw [instBVarFormula_bvar_subst hy₁.1]
    dsimp only [instBVarFormula, instBVarTerm]; simp only [eq_self, ↓reduceIte]
    exact .impL (ax_of_mem (ψ := instBVarFormula x s φ) (by simp) (by simp))
      (ax_of_mem (ψ := .eq s (.param a)) (by simp) (by simp))
  let A_y₁ :=
    TFOFormula.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ) (.eq (.bvar y₁) (.param a)))
  have c1 := TFODeriv.cut hcut (d_ta t₂ ht₂) dsym; simp only [add_zero] at c1
  have c2 := TFODeriv.cut hcut (TFODeriv.castSuc (zero_add _) c1)
    (TFODeriv.castAnt (Multiset.pair_comm _ _) dtr)
  simp only [zero_add] at c2
  have h_c2_perm : {A_y₁, instBVarFormula x t₂ φ} + {.eq t₁ (.param a)} =
      .eq t₁ (.param a) ::ₘ {A_y₁, instBVarFormula x t₂ φ} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  have c3 := TFODeriv.cut hcut (d_ta t₁ ht₁) (TFODeriv.castAnt h_c2_perm c2)
  simp only [zero_add] at c3
  have h_c3_perm : {A_y₁, instBVarFormula x t₁ φ} + {A_y₁, instBVarFormula x t₂ φ} =
      A_y₁ ::ₘ A_y₁ ::ₘ {instBVarFormula x t₁ φ, instBVarFormula x t₂ φ} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  exact .contrL A_y₁ (TFODeriv.castAnt h_c3_perm c3)

private theorem deriv_daCosta_ax1 {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hpure : spec.pureQuant = false)
    (href : spec.hasRef = true) (hcut : spec.allowCut = true)
    (x : ℕ) (χ : TFOFormula P ar) (ht : LocallyClosedTerm (.tfo x χ))
    (hmem : ⟨0, {daCostaAxiom1 x χ}⟩ ∈ spec.extraAxioms) :
    Proves spec ⟨{existsUnique x χ}, {instBVarFormula x (.tfo x χ) χ}⟩ := by
  rcases proves_refl_eq (spec := spec) href (.tfo x χ) ht with ⟨dr⟩
  have d1 : TFODeriv spec ⟨{daCostaAxiom1 x χ, existsUnique x χ},
      {instBVarFormula x (.tfo x χ) χ}⟩ := by
    refine .impL (ax_of_mem (ψ := existsUnique x χ) (by simp) (mem_mset_1 _ _))
      (.allL hfree x (.tfo x χ) ht (by simp [hpure]) ?_)
    dsimp only [instBVarFormula, instBVarTerm]; simp only [eq_self, ↓reduceIte]
    exact .impL (TFODeriv.castSuc (Multiset.pair_comm _ _) (.weakR _ (.weakL _ dr)))
      (ax_of_mem (ψ := instBVarFormula x (.tfo x χ) χ) (by simp) (by simp))
  have c0 := TFODeriv.cut hcut (.extraAx hmem) d1
  simp only [zero_add] at c0; exact ⟨c0⟩

private theorem ext_of_daCosta_axioms {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hpure : spec.pureQuant = false)
    (href : spec.hasRef = true) (h2ll : spec.has2LL = true) (hcut : spec.allowCut = true)
    (t₀ : TFOTerm P ar) (ht₀ : LocallyClosedTerm t₀)
    (x : ℕ) {φ ψ : TFOFormula P ar}
    (hφ : freeBVarsFormula φ ⊆ {x}) (hψ : freeBVarsFormula ψ ⊆ {x})
    (hax1φ : ⟨0, {daCostaAxiom1 x φ}⟩ ∈ spec.extraAxioms)
    (hax1ψ : ⟨0, {daCostaAxiom1 x ψ}⟩ ∈ spec.extraAxioms)
    (hax2φ : ⟨0, {.imp (.neg (existsUnique x φ)) (.eq (.tfo x φ) t₀)}⟩ ∈ spec.extraAxioms)
    (hax2ψ : ⟨0, {.imp (.neg (existsUnique x ψ)) (.eq (.tfo x ψ) t₀)}⟩ ∈ spec.extraAxioms) :
    Proves spec ⟨0, {extFormula x φ ψ}⟩ := by
  have ht₁ := lc_tfo_of_subset hφ; have ht₂ := lc_tfo_of_subset hψ
  let t₁ : TFOTerm P ar := .tfo x φ; let t₂ : TFOTerm P ar := .tfo x ψ
  let H := TFOFormula.all x (.iff φ ψ); let U₁ := existsUnique x φ; let U₂ := existsUnique x ψ
  have hcase_pos : Proves spec ⟨{H, U₁}, {.eq t₁ t₂}⟩ := by
    rcases existsUnique_imp_of_iff (spec := spec) hfree hpure x φ ψ with ⟨dU₂⟩
    rcases deriv_daCosta_ax1 hfree hpure href hcut x φ ht₁ hax1φ with ⟨dφ₁⟩
    rcases deriv_daCosta_ax1 hfree hpure href hcut x ψ ht₂ hax1ψ with ⟨dψ₂⟩
    have c1 := TFODeriv.cut hcut dψ₂
      (TFODeriv.castAnt (Multiset.pair_comm _ _) (iff_subst_allL hfree hpure x t₂ ht₂ φ ψ))
    simp only [zero_add] at c1
    have c1' := TFODeriv.cut hcut dU₂ (TFODeriv.castAnt (Multiset.singleton_add _ _) c1)
    simp only [zero_add] at c1'
    have dφ₂_HU₁ : TFODeriv spec ⟨{H, U₁}, {instBVarFormula x t₂ φ}⟩ :=
      .contrL H (TFODeriv.castAnt
        (by simp only [H, U₁, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) c1')
    rcases existsUnique_eq_of_sat (spec := spec) hfree hpure href h2ll hcut
      x φ t₁ t₂ ht₁ ht₂ with ⟨d_core⟩
    have d_core' : TFODeriv spec
        ⟨instBVarFormula x t₁ φ ::ₘ {U₁, H, instBVarFormula x t₂ φ}, {.eq t₁ t₂}⟩ :=
      castAntAC (.weakL H d_core)
    have c2 := TFODeriv.cut hcut dφ₁ d_core'; simp only [zero_add] at c2
    have h_c2 : {existsUnique x φ} + {U₁, H, instBVarFormula x t₂ φ} =
        U₁ ::ₘ U₁ ::ₘ instBVarFormula x t₂ φ ::ₘ {H} := by
      simp only [U₁, H, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    have c2' : TFODeriv spec ⟨instBVarFormula x t₂ φ ::ₘ {U₁, H}, {.eq t₁ t₂}⟩ :=
      castAntAC (.contrL U₁ (TFODeriv.castAnt h_c2 c2))
    have c3 := TFODeriv.cut hcut dφ₂_HU₁ c2'; simp only [zero_add] at c3
    have h_c3 : {H, U₁} + {U₁, H} = H ::ₘ H ::ₘ U₁ ::ₘ {U₁} := by
      simp only [H, U₁, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    have h_c3' : H ::ₘ U₁ ::ₘ {U₁} = U₁ ::ₘ U₁ ::ₘ {H} := by
      simp only [← Multiset.singleton_add]; ac_rfl
    exact ⟨TFODeriv.castAnt (Multiset.pair_comm _ _)
      (.contrL U₁ (TFODeriv.castAnt h_c3' (.contrL H (TFODeriv.castAnt h_c3 c3))))⟩
  have hcase_neg : Proves spec ⟨{H, .neg U₁}, {.eq t₁ t₂}⟩ := by
    rcases existsUnique_imp_of_iff (spec := spec) hfree hpure x ψ φ with ⟨dU₁⟩
    let a := freshParam (paramsFormula φ ∪ paramsFormula ψ)
    have ha' := freshParam_not_mem (paramsFormula φ ∪ paramsFormula ψ)
    simp only [Finset.mem_union, not_or] at ha'
    have hfa : a ∉ paramsMultiset ({.all x (.iff φ ψ)} : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula (.iff ψ φ) := by
      simp only [Finset.mem_union, not_or]
      refine ⟨⟨not_mem_params_singleton (by
          simp only [paramsFormula, Finset.mem_union, not_or]; exact ha'), by simp⟩,
        by
          change a ∉ paramsFormula ψ ∪ paramsFormula φ
          rw [Finset.mem_union, not_or]; exact ⟨ha'.2, ha'.1⟩⟩
    have d_symm_iff : TFODeriv spec ⟨{.all x (.iff φ ψ)}, {.all x (.iff ψ φ)}⟩ := by
      refine .allR hfree x a hfa ?_
      dsimp only [instBVarFormula]
      refine .iffR
        (TFODeriv.castAnt (Multiset.pair_comm _ _)
          (iff_subst_allL hfree hpure x (.param a) (locallyClosedTerm_param a) φ ψ)) ?_
      exact TFODeriv.castAnt (Multiset.pair_comm _ _)
        (.allL (spec := spec) hfree x (.param a)
          (locallyClosedTerm_param a) (by simp [hpure]) (φ := .iff φ ψ)
          (.iffL (ax_of_mem (ψ := instBVarFormula x (.param a) φ)
              (mem_mset_1 _ _) (mem_mset_1 _ _))
            (ax_of_mem (ψ := instBVarFormula x (.param a) ψ)
              (Multiset.mem_cons_of_mem (mem_mset_1 _ _)) (mem_mset_single _))))
    have dU₁' := TFODeriv.cut hcut d_symm_iff dU₁; simp only [zero_add] at dU₁'
    have d_notU₂ : TFODeriv spec ⟨{H, .neg U₁}, {.neg U₂}⟩ :=
      .negR (TFODeriv.castAnt
        (by simp only [H, U₁, U₂, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (.negL dU₁'))
    have d_ax2 {χ : TFOFormula P ar}
        (hm : ⟨0, {.imp (.neg (existsUnique x χ)) (.eq (.tfo x χ) t₀)}⟩ ∈ spec.extraAxioms) :
        TFODeriv spec ⟨{.neg (existsUnique x χ)}, {.eq (.tfo x χ) t₀}⟩ := by
      have c0 : TFODeriv spec
          ⟨0 + {.neg (existsUnique x χ)}, 0 + {.eq (.tfo x χ) t₀}⟩ :=
        TFODeriv.cut hcut (.extraAx hm)
          (.impL (ax_of_mem (ψ := .neg (existsUnique x χ)) (mem_mset_single _) (mem_mset_1 _ _))
            (ax_of_mem (ψ := .eq (.tfo x χ) t₀) (mem_mset_1 _ _) (mem_mset_single _)))
      simp only [zero_add] at c0; exact c0
    rcases proves_symm_eq (spec := spec) href h2ll t₂ t₀ ht₂ ht₀ with ⟨dsym⟩
    rcases proves_trans_eq (spec := spec) h2ll t₁ t₀ t₂ ht₀ ht₂ with ⟨dtr⟩
    have c1 := TFODeriv.cut hcut (d_ax2 hax2φ) dtr; simp only [zero_add] at c1
    have c2 := TFODeriv.cut hcut (d_ax2 hax2ψ) dsym; simp only [add_zero] at c2
    have c3 := TFODeriv.cut hcut d_notU₂ c2; simp only [add_zero, zero_add] at c3
    have c4 := TFODeriv.cut hcut c3 (TFODeriv.castAnt (Multiset.pair_comm _ _) c1)
    simp only [zero_add] at c4
    exact ⟨TFODeriv.castAnt (Multiset.pair_comm _ _) (.contrL U₁.neg (castAntAC c4))⟩
  rcases hcase_pos with ⟨dpos⟩; rcases hcase_neg with ⟨dneg⟩
  have dposR : TFODeriv spec ⟨{H}, {.neg U₁, .eq t₁ t₂}⟩ := .negR (castAntAC dpos)
  exact ⟨.impR (.contrL H (.contrR (.eq t₁ t₂)
    (TFODeriv.cut hcut dposR (TFODeriv.castAnt (Multiset.pair_comm _ _) dneg))))⟩

/-- **Redundancy of `EXT` under Da Costa's description axioms** (`main.tex`, line 335):
`EXT` is provable in `GCI` extended with Da Costa's two axioms for all locally closed
description terms `τ x φ` and `τ x ψ`. -/
theorem daCosta_proves_ext (x : ℕ) {φ ψ : TFOFormula P ar}
    (hφ : freeBVarsFormula φ ⊆ {x}) (hψ : freeBVarsFormula ψ ⊆ {x}) :
    Proves (daCostaCalc (P := P) (ar := ar)) ⟨0, {extFormula x φ ψ}⟩ :=
  ext_of_daCosta_axioms rfl rfl rfl rfl rfl
    (.tfo x (.neg (.eq (.bvar x) (.bvar x))))
    (by rw [locallyClosedTerm_def]; simp [freeBVarsTerm, freeBVarsFormula])
    x hφ hψ (Or.inr (Or.inl ⟨x, φ, rfl⟩)) (Or.inr (Or.inl ⟨x, ψ, rfl⟩))
    (Or.inr (Or.inr ⟨x, φ, rfl⟩)) (Or.inr (Or.inr ⟨x, ψ, rfl⟩))

/-- Derivability of `AV` for identical bound variable `x` in `daCostaCalc` via `EXT`. -/
theorem daCosta_proves_av_same_var (x : ℕ) {φ₁ φ₂ : TFOFormula P ar}
    (hφ₁ : freeBVarsFormula φ₁ ⊆ {x}) (hφ₂ : freeBVarsFormula φ₂ ⊆ {x})
    (halpha : IsAlphaVariant x φ₁ x φ₂) :
    Proves (daCostaCalc (P := P) (ar := ar)) ⟨0, {avFormula x x φ₁ φ₂}⟩ := by
  rcases daCosta_proves_ext (P := P) (ar := ar) x hφ₁ hφ₂ with ⟨dext⟩
  let a := freshParam (paramsFormula φ₁ ∪ paramsFormula φ₂)
  have ha := freshParam_not_mem (paramsFormula φ₁ ∪ paramsFormula φ₂)
  simp only [Finset.mem_union, not_or] at ha
  have hfa : a ∉ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪ paramsFormula (.iff φ₁ φ₂) := by
    simp only [paramsMultiset_zero, Finset.empty_union, paramsFormula, Finset.mem_union, not_or]
    exact ha
  have hall : TFODeriv (daCostaCalc (P := P) (ar := ar)) ⟨0, {.all x (.iff φ₁ φ₂)}⟩ := by
    refine .allR rfl x a hfa (.iffR ?_ ?_)
    · rw [halpha a ha.1 ha.2]; exact .ax _ 0 0
    · rw [halpha a ha.1 ha.2]; exact .ax _ 0 0
  have dstep : TFODeriv (daCostaCalc (P := P) (ar := ar))
      ⟨{extFormula x φ₁ φ₂, .all x (.iff φ₁ φ₂)}, {.eq (.tfo x φ₁) (.tfo x φ₂)}⟩ :=
    .impL (ax_of_mem (ψ := .all x (.iff φ₁ φ₂)) (by simp) (by simp))
      (ax_of_mem (ψ := .eq (.tfo x φ₁) (.tfo x φ₂)) (by simp) (by simp))
  have d1 := TFODeriv.cut rfl dext dstep; simp only [zero_add] at d1
  have d2 := TFODeriv.cut rfl hall d1; simp only [zero_add] at d2
  rw [avFormula_def]; exact ⟨d2⟩

/-- **Redundancy of `EXT` under Da Costa's chosen-object axioms** (`daCostaFixedCalc x₀`). -/
theorem daCostaFixed_proves_ext (x₀ x : ℕ) {φ ψ : TFOFormula P ar}
    (hφ : freeBVarsFormula φ ⊆ {x}) (hψ : freeBVarsFormula ψ ⊆ {x}) :
    Proves (daCostaFixedCalc (P := P) (ar := ar) x₀) ⟨0, {extFormula x φ ψ}⟩ :=
  ext_of_daCosta_axioms rfl rfl rfl rfl rfl
    (.tfo x₀ (.neg (.eq (.bvar x₀) (.bvar x₀))))
    (by rw [locallyClosedTerm_def]; simp [freeBVarsTerm, freeBVarsFormula])
    x hφ hψ (Or.inr (Or.inl ⟨x, φ, rfl⟩)) (Or.inr (Or.inl ⟨x, ψ, rfl⟩))
    (Or.inr (Or.inr ⟨x, φ, rfl⟩)) (Or.inr (Or.inr ⟨x, ψ, rfl⟩))

private theorem existsUnique_of_isAlphaVariant {spec : CalcSpec P ar}
    (hfree : spec.freeLogic = false) (hpure : spec.pureQuant = false)
    {x y : ℕ} {φ₁ φ₂ : TFOFormula P ar} (halpha : IsAlphaVariant x φ₁ y φ₂) :
    Proves spec ⟨{existsUnique x φ₁}, {existsUnique y φ₂}⟩ := by
  let y₁ := freshParam (allBVarsFormula φ₁ ∪ {x})
  let y₂ := freshParam (allBVarsFormula φ₂ ∪ {y})
  have hy₁ := freshParam_not_mem (allBVarsFormula φ₁ ∪ {x})
  have hy₂ := freshParam_not_mem (allBVarsFormula φ₂ ∪ {y})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy₁ hy₂
  let a := freshParam (paramsFormula φ₁ ∪ paramsFormula φ₂)
  have ha := freshParam_not_mem (paramsFormula φ₁ ∪ paramsFormula φ₂)
  simp only [Finset.mem_union, not_or] at ha
  have hfresh_a : a ∉ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
      paramsMultiset ({existsUnique y φ₂} : Multiset (TFOFormula P ar)) ∪
      paramsFormula (.and φ₁ (.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ₁)
        (.eq (.bvar y₁) (.bvar x))))) := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨by simp, not_mem_params_singleton (by
      change a ∉ paramsFormula φ₂ ∪ (paramsFormula (instBVarFormula y (.bvar y₂) φ₂) ∪ (∅ ∪ ∅))
      simp only [Finset.mem_union, Finset.notMem_empty, not_or]
      exact ⟨ha.2, ⟨not_mem_params_instBVar ha.2 (by simp [paramsTerm]), ⟨id, id⟩⟩⟩)⟩, ?_⟩
    change a ∉ paramsFormula φ₁ ∪ (paramsFormula (instBVarFormula x (.bvar y₁) φ₁) ∪ (∅ ∪ ∅))
    simp only [Finset.mem_union, Finset.notMem_empty, not_or]
    exact ⟨ha.1, ⟨not_mem_params_instBVar ha.1 (by simp [paramsTerm]), ⟨id, id⟩⟩⟩
  refine ⟨.exL hfree x a hfresh_a ?_⟩
  dsimp only [instBVarFormula, instBVarTerm]
  simp only [hy₁.2, ↓reduceIte, instBVarFormula_not_mem (not_mem_freeBVars_instBVar_bvar hy₁.2)]
  refine .andL (.exR hfree y (.param a) (locallyClosedTerm_param a) (by simp [hpure]) ?_)
  change TFODeriv spec ⟨_, instBVarFormula y (.param a) (.and φ₂
    (.all y₂ (.imp (instBVarFormula y (.bvar y₂) φ₂) (.eq (.bvar y₂) (.bvar y))))) ::ₘ _⟩
  dsimp only [y₂, instBVarFormula, instBVarTerm]
  simp only [hy₂.2, ↓reduceIte, instBVarFormula_not_mem (not_mem_freeBVars_instBVar_bvar hy₂.2)]
  refine .andR ?_ ?_
  · rw [← instBVarFormula_eq_of_isAlphaVariant halpha (.param a)]
    exact ax_of_mem (ψ := instBVarFormula x (.param a) φ₁) (by simp) (by simp)
  · let b := freshParam (paramsFormula φ₁ ∪ paramsFormula φ₂ ∪ {a})
    have hb := freshParam_not_mem (paramsFormula φ₁ ∪ paramsFormula φ₂ ∪ {a})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb
    have hfresh_b : b ∉ paramsMultiset ({instBVarFormula x (.param a) φ₁,
        .all y₁ (.imp (instBVarFormula x (.bvar y₁) φ₁) (.eq (.bvar y₁) (.param a)))} :
        Multiset (TFOFormula P ar)) ∪ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsFormula (.imp (instBVarFormula y (.bvar y₂) φ₂) (.eq (.bvar y₂) (.param a))) := by
      dsimp only [b]; simp only [Finset.mem_union, not_or]
      refine ⟨⟨not_mem_params_pair
        (not_mem_params_instBVar hb.1.1
          (by simp only [paramsTerm, Finset.mem_singleton]; exact hb.2))
        (by
          change _ ∉ paramsFormula (instBVarFormula x (.bvar y₁) φ₁) ∪ (∅ ∪ {a})
          simp only [Finset.mem_union, Finset.notMem_empty, Finset.mem_singleton, not_or]
          exact ⟨not_mem_params_instBVar hb.1.1 (by simp [paramsTerm]), ⟨id, hb.2⟩⟩),
        by simp⟩, ?_⟩
      dsimp only [paramsFormula, paramsTerm]
      simp only [Finset.mem_union, Finset.notMem_empty, Finset.mem_singleton, not_or]
      exact ⟨not_mem_params_instBVar hb.1.2 (by simp [paramsTerm]), ⟨id, hb.2⟩⟩
    refine .allR hfree y₂ b hfresh_b ?_
    dsimp only [y₂, instBVarFormula, instBVarTerm]
    simp only [↓reduceIte, instBVarFormula_bvar_subst hy₂.1,
      ← instBVarFormula_eq_of_isAlphaVariant halpha (.param b)]
    have d_y₁ : TFODeriv spec
        ⟨{.all y₁ (.imp (instBVarFormula x (.bvar y₁) φ₁) (.eq (.bvar y₁) (.param a))),
          instBVarFormula x (.param b) φ₁}, {.eq (.param b) (.param a)}⟩ := by
      refine .allL hfree y₁ (.param b) (locallyClosedTerm_param b) (by simp [hpure])
        (φ := .imp (instBVarFormula x (.bvar y₁) φ₁) (.eq (.bvar y₁) (.param a))) ?_
      dsimp only [y₁, instBVarFormula, instBVarTerm]
      simp only [↓reduceIte, instBVarFormula_bvar_subst hy₁.1]
      exact .impL (ax_of_mem (ψ := instBVarFormula x (.param b) φ₁) (by simp) (by simp))
        (ax_of_mem (ψ := .eq (.param b) (.param a)) (by simp) (by simp))
    dsimp only [y₁] at d_y₁
    exact .impR (castAntAC (.weakL (instBVarFormula x (.param a) φ₁) d_y₁))

/-- **Full `AV` under Da Costa's chosen-object axioms** (`main.tex`, line 335):
fixing a canonical bound variable `x₀` in the improper description `τ x₀ (x₀ ≠ x₀)` derives
`AV` (`τ x φ₁ = τ y φ₂`) for arbitrary bound variables `x, y` and locally closed alpha-variants
`φ₁, φ₂`. -/
theorem daCostaFixed_proves_av (x₀ x y : ℕ) {φ₁ φ₂ : TFOFormula P ar}
    (hφ₁ : freeBVarsFormula φ₁ ⊆ {x}) (hφ₂ : freeBVarsFormula φ₂ ⊆ {y})
    (halpha : IsAlphaVariant x φ₁ y φ₂) :
    Proves (daCostaFixedCalc (P := P) (ar := ar) x₀) ⟨0, {avFormula x y φ₁ φ₂}⟩ := by
  let S := daCostaFixedCalc (P := P) (ar := ar) x₀
  have ht₁ := lc_tfo_of_subset hφ₁; have ht₂ := lc_tfo_of_subset hφ₂
  let t₁ : TFOTerm P ar := .tfo x φ₁; let t₂ : TFOTerm P ar := .tfo y φ₂
  let t₀ : TFOTerm P ar := .tfo x₀ (.neg (.eq (.bvar x₀) (.bvar x₀)))
  have ht₀ : LocallyClosedTerm t₀ := by
    rw [locallyClosedTerm_def]; simp [t₀, freeBVarsTerm, freeBVarsFormula]
  let U₁ := existsUnique x φ₁; let U₂ := existsUnique y φ₂
  have hpos : Proves S ⟨{U₁}, {.eq t₁ t₂}⟩ := by
    rcases existsUnique_of_isAlphaVariant (spec := S) rfl rfl halpha with ⟨dU₁₂⟩
    rcases deriv_daCosta_ax1 (spec := S) rfl rfl rfl rfl x φ₁ ht₁
      (Or.inr (Or.inl ⟨x, φ₁, rfl⟩)) with ⟨dφ₁⟩
    rcases deriv_daCosta_ax1 (spec := S) rfl rfl rfl rfl y φ₂ ht₂
      (Or.inr (Or.inl ⟨y, φ₂, rfl⟩)) with ⟨dφ₂⟩
    rw [← instBVarFormula_eq_of_isAlphaVariant halpha t₂] at dφ₂
    have dφ₂' := TFODeriv.cut rfl dU₁₂ dφ₂; simp only [add_zero, zero_add] at dφ₂'
    rcases existsUnique_eq_of_sat (spec := S) rfl rfl rfl rfl rfl x φ₁ t₁ t₂ ht₁ ht₂ with ⟨dcore⟩
    have dcore' : TFODeriv S
        ⟨instBVarFormula x t₁ φ₁ ::ₘ {U₁, instBVarFormula x t₂ φ₁}, {.eq t₁ t₂}⟩ :=
      castAntAC dcore
    have c1 := TFODeriv.cut rfl dφ₁ dcore'; simp only [zero_add] at c1
    have h1 : {existsUnique x φ₁} + {U₁, instBVarFormula x t₂ φ₁} =
        U₁ ::ₘ U₁ ::ₘ {instBVarFormula x t₂ φ₁} := by
      simp only [U₁, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    have c1' : TFODeriv S ⟨instBVarFormula x t₂ φ₁ ::ₘ {U₁}, {.eq t₁ t₂}⟩ :=
      castAntAC (.contrL U₁ (TFODeriv.castAnt h1 c1))
    have c2 := TFODeriv.cut rfl dφ₂' c1'; simp only [zero_add] at c2
    exact ⟨.contrL U₁ (TFODeriv.castAnt (Multiset.singleton_add _ _) c2)⟩
  have hneg : Proves S ⟨{.neg U₁}, {.eq t₁ t₂}⟩ := by
    rcases existsUnique_of_isAlphaVariant (spec := S) rfl rfl (isAlphaVariant_symm halpha)
      with ⟨dU₂₁⟩
    have d_notU₂ : TFODeriv S ⟨{.neg U₁}, {.neg U₂}⟩ :=
      .negR (TFODeriv.castAnt (Multiset.pair_comm _ _) (.negL dU₂₁))
    have d_ax2 (z : ℕ) (χ : TFOFormula P ar) :
        TFODeriv S ⟨{.neg (existsUnique z χ)}, {.eq (.tfo z χ) t₀}⟩ := by
      have hm : ⟨0, {daCostaAxiom2Fixed x₀ z χ}⟩ ∈ S.extraAxioms :=
        Or.inr (Or.inr ⟨z, χ, rfl⟩)
      have c0 : TFODeriv S ⟨0 + {.neg (existsUnique z χ)}, 0 + {.eq (.tfo z χ) t₀}⟩ :=
        TFODeriv.cut rfl (.extraAx hm)
          (.impL (ax_of_mem (ψ := .neg (existsUnique z χ)) (mem_mset_single _) (mem_mset_1 _ _))
            (ax_of_mem (ψ := .eq (.tfo z χ) t₀) (mem_mset_1 _ _) (mem_mset_single _)))
      simp only [zero_add] at c0; exact c0
    rcases proves_symm_eq (spec := S) rfl rfl t₂ t₀ ht₂ ht₀ with ⟨dsym⟩
    rcases proves_trans_eq (spec := S) rfl t₁ t₀ t₂ ht₀ ht₂ with ⟨dtr⟩
    have c1 := TFODeriv.cut rfl (d_ax2 x φ₁) dtr; simp only [zero_add] at c1
    have c2 := TFODeriv.cut rfl (d_ax2 y φ₂) dsym; simp only [add_zero] at c2
    have c3 := TFODeriv.cut rfl d_notU₂ c2; simp only [add_zero, zero_add] at c3
    have c4 := TFODeriv.cut rfl c3 (TFODeriv.castAnt (Multiset.pair_comm _ _) c1)
    simp only [zero_add] at c4
    exact ⟨.contrL U₁.neg (castAntAC c4)⟩
  rcases hpos with ⟨dp⟩; rcases hneg with ⟨dn⟩
  rw [avFormula_def]
  have c := TFODeriv.cut rfl (.negR dp) dn; simp only [zero_add] at c
  exact ⟨.contrR (.eq t₁ t₂) (TFODeriv.castSuc (Multiset.singleton_add _ _) c)⟩

/-! ### 3. Source Erratum Counterexample for `daCostaAxiom2` with Distinct Bound Variables -/

mutual
  private def dcEvalTerm (env benv : ℕ → Bool) : TFOTerm P ar → Bool
    | .bvar x => benv x
    | .param a => env a
    | .tfo x φ =>
      let ft := dcEvalFormula env (Function.update benv x true) φ
      let ff := dcEvalFormula env (Function.update benv x false) φ
      if ft && !ff then true
      else if !ft && ff then false
      else decide (x = 0)

  private def dcEvalFormula (env benv : ℕ → Bool) : TFOFormula P ar → Bool
    | .pred _ _ => false
    | .eq t₁ t₂ => dcEvalTerm env benv t₁ == dcEvalTerm env benv t₂
    | .neg φ => !dcEvalFormula env benv φ
    | .and φ ψ => dcEvalFormula env benv φ && dcEvalFormula env benv ψ
    | .or φ ψ => dcEvalFormula env benv φ || dcEvalFormula env benv ψ
    | .imp φ ψ => !dcEvalFormula env benv φ || dcEvalFormula env benv ψ
    | .iff φ ψ => dcEvalFormula env benv φ == dcEvalFormula env benv ψ
    | .all x φ =>
      dcEvalFormula env (Function.update benv x true) φ &&
        dcEvalFormula env (Function.update benv x false) φ
    | .ex x φ =>
      dcEvalFormula env (Function.update benv x true) φ ||
        dcEvalFormula env (Function.update benv x false) φ
end

private abbrev dcValidSequent (env benv : ℕ → Bool) (s : Sequent P ar) : Prop :=
  (∀ φ ∈ s.ant, dcEvalFormula env benv φ = true) →
    ∃ ψ ∈ s.suc, dcEvalFormula env benv ψ = true

mutual
  private theorem dcEvalTerm_congr {env₁ env₂ benv₁ benv₂ : ℕ → Bool} {s : TFOTerm P ar}
      (he : ∀ a ∈ paramsTerm s, env₁ a = env₂ a)
      (hb : ∀ z ∈ freeBVarsTerm s, benv₁ z = benv₂ z) :
      dcEvalTerm env₁ benv₁ s = dcEvalTerm env₂ benv₂ s := by
    cases s with
    | bvar x => exact hb x (by simp [freeBVarsTerm])
    | param a => exact he a (by simp [paramsTerm])
    | tfo x φ =>
      have hupd (v : Bool) :
          dcEvalFormula env₁ (Function.update benv₁ x v) φ =
            dcEvalFormula env₂ (Function.update benv₂ x v) φ :=
        dcEvalFormula_congr (fun a ha ↦ he a ha) fun z hz ↦ by
          by_cases hzx : z = x
          · subst hzx; simp
          · simp only [Function.update_of_ne hzx]
            exact hb z (by simp [freeBVarsTerm, hzx, hz])
      simp only [dcEvalTerm, hupd true, hupd false]

  private theorem dcEvalFormula_congr {env₁ env₂ benv₁ benv₂ : ℕ → Bool} {φ : TFOFormula P ar}
      (he : ∀ a ∈ paramsFormula φ, env₁ a = env₂ a)
      (hb : ∀ z ∈ freeBVarsFormula φ, benv₁ z = benv₂ z) :
      dcEvalFormula env₁ benv₁ φ = dcEvalFormula env₂ benv₂ φ := by
    cases φ with
    | pred _ _ => rfl
    | eq s₁ s₂ =>
      simp only [dcEvalFormula]
      rw [dcEvalTerm_congr (fun a ha ↦ he a (Finset.mem_union_left _ ha))
          (fun z hz ↦ hb z (Finset.mem_union_left _ hz)),
        dcEvalTerm_congr (fun a ha ↦ he a (Finset.mem_union_right _ ha))
          (fun z hz ↦ hb z (Finset.mem_union_right _ hz))]
    | neg ψ =>
      simp only [dcEvalFormula]
      rw [dcEvalFormula_congr (φ := ψ) he hb]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [dcEvalFormula]
      rw [dcEvalFormula_congr (fun a ha ↦ he a (Finset.mem_union_left _ ha))
          (fun z hz ↦ hb z (Finset.mem_union_left _ hz)),
        dcEvalFormula_congr (fun a ha ↦ he a (Finset.mem_union_right _ ha))
          (fun z hz ↦ hb z (Finset.mem_union_right _ hz))]
    | all x ψ | ex x ψ =>
      have hupd (v : Bool) :
          dcEvalFormula env₁ (Function.update benv₁ x v) ψ =
            dcEvalFormula env₂ (Function.update benv₂ x v) ψ :=
        dcEvalFormula_congr he fun z hz ↦ by
          by_cases hzx : z = x
          · subst hzx; simp
          · simp only [Function.update_of_ne hzx]
            exact hb z (by simp [freeBVarsFormula, hzx, hz])
      simp only [dcEvalFormula, hupd true, hupd false]
end

private theorem dcEvalTerm_lc_benv (env benv₁ benv₂ : ℕ → Bool) {t : TFOTerm P ar}
    (ht : LocallyClosedTerm t) :
    dcEvalTerm env benv₁ t = dcEvalTerm env benv₂ t :=
  dcEvalTerm_congr (fun _ _ ↦ rfl) fun z hz ↦ by rw [locallyClosedTerm_def] at ht; simp [ht] at hz

mutual
  private theorem dcEvalTerm_instBVar_lc (env benv : ℕ → Bool) (x : ℕ) {t : TFOTerm P ar}
      (ht : LocallyClosedTerm t) (s : TFOTerm P ar) :
      dcEvalTerm env benv (instBVarTerm x t s) =
        dcEvalTerm env (Function.update benv x (dcEvalTerm env benv t)) s := by
    cases s with
    | bvar z =>
      simp only [instBVarTerm]
      by_cases hzx : z = x
      · subst hzx; simp [dcEvalTerm]
      · simp [dcEvalTerm, hzx]
    | param _ => rfl
    | tfo z ψ =>
      simp only [instBVarTerm]
      by_cases hzx : z = x
      · subst hzx
        have hupd (v : Bool) :
            Function.update (Function.update benv z (dcEvalTerm env benv t)) z v =
              Function.update benv z v := Function.update_idem _ _ _
        simp only [↓reduceIte, dcEvalTerm, hupd true, hupd false]
      · simp only [hzx, ↓reduceIte, dcEvalTerm]
        have hupd (v : Bool) :
            dcEvalFormula env (Function.update benv z v) (instBVarFormula x t ψ) =
              dcEvalFormula env
                (Function.update (Function.update benv x (dcEvalTerm env benv t)) z v) ψ := by
          rw [dcEvalFormula_instBVar_lc _ _ x ht ψ,
            dcEvalTerm_lc_benv env (Function.update benv z v) benv ht,
            Function.update_comm (Ne.symm hzx)]
        rw [hupd true, hupd false]

  private theorem dcEvalFormula_instBVar_lc (env benv : ℕ → Bool) (x : ℕ) {t : TFOTerm P ar}
      (ht : LocallyClosedTerm t) (φ : TFOFormula P ar) :
      dcEvalFormula env benv (instBVarFormula x t φ) =
        dcEvalFormula env (Function.update benv x (dcEvalTerm env benv t)) φ := by
    cases φ with
    | pred _ _ => rfl
    | eq s₁ s₂ => simp [instBVarFormula, dcEvalFormula, dcEvalTerm_instBVar_lc env benv x ht]
    | neg ψ => simp [instBVarFormula, dcEvalFormula, dcEvalFormula_instBVar_lc env benv x ht]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [instBVarFormula, dcEvalFormula, dcEvalFormula_instBVar_lc env benv x ht]
    | all z ψ | ex z ψ =>
      simp only [instBVarFormula]
      by_cases hzx : z = x
      · subst hzx
        have hupd (v : Bool) :
            Function.update (Function.update benv z (dcEvalTerm env benv t)) z v =
              Function.update benv z v := Function.update_idem _ _ _
        simp only [↓reduceIte, dcEvalFormula, hupd true, hupd false]
      · simp only [hzx, ↓reduceIte, dcEvalFormula]
        have hupd (v : Bool) :
            dcEvalFormula env (Function.update benv z v) (instBVarFormula x t ψ) =
              dcEvalFormula env
                (Function.update (Function.update benv x (dcEvalTerm env benv t)) z v) ψ := by
          rw [dcEvalFormula_instBVar_lc _ _ x ht ψ,
            dcEvalTerm_lc_benv env (Function.update benv z v) benv ht,
            Function.update_comm (Ne.symm hzx)]
        rw [hupd true, hupd false]
end

mutual
  private theorem dcEvalTerm_instBVar_fresh_bvar (env benv : ℕ → Bool) (x y : ℕ)
      {s : TFOTerm P ar} (hy : y ∉ allBVarsTerm s) :
      dcEvalTerm env benv (instBVarTerm x (.bvar y) s) =
        dcEvalTerm env (Function.update benv x (benv y)) s := by
    cases s with
    | bvar z =>
      simp only [instBVarTerm]
      by_cases hzx : z = x
      · subst hzx; simp [dcEvalTerm]
      · simp [dcEvalTerm, hzx]
    | param _ => rfl
    | tfo z ψ =>
      simp only [allBVarsTerm, Finset.mem_insert, not_or] at hy
      simp only [instBVarTerm]
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte, dcEvalTerm, Function.update_idem]
      · simp only [hzx, ↓reduceIte, dcEvalTerm]
        have hupd (v : Bool) :
            dcEvalFormula env (Function.update benv z v) (instBVarFormula x (.bvar y) ψ) =
              dcEvalFormula env (Function.update (Function.update benv x (benv y)) z v) ψ := by
          rw [dcEvalFormula_instBVar_fresh_bvar _ _ x y hy.2,
            Function.update_of_ne hy.1, Function.update_comm (Ne.symm hzx)]
        rw [hupd true, hupd false]

  private theorem dcEvalFormula_instBVar_fresh_bvar (env benv : ℕ → Bool) (x y : ℕ)
      {φ : TFOFormula P ar} (hy : y ∉ allBVarsFormula φ) :
      dcEvalFormula env benv (instBVarFormula x (.bvar y) φ) =
        dcEvalFormula env (Function.update benv x (benv y)) φ := by
    cases φ with
    | pred _ _ => rfl
    | eq s₁ s₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp [instBVarFormula, dcEvalFormula, dcEvalTerm_instBVar_fresh_bvar env benv x y hy.1,
        dcEvalTerm_instBVar_fresh_bvar env benv x y hy.2]
    | neg ψ =>
      simp only [instBVarFormula, dcEvalFormula]
      rw [dcEvalFormula_instBVar_fresh_bvar env benv x y (φ := ψ) hy]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp [instBVarFormula, dcEvalFormula, dcEvalFormula_instBVar_fresh_bvar env benv x y hy.1,
        dcEvalFormula_instBVar_fresh_bvar env benv x y hy.2]
    | all z ψ | ex z ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hy
      simp only [instBVarFormula]
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte, dcEvalFormula, Function.update_idem]
      · simp only [hzx, ↓reduceIte, dcEvalFormula]
        have hupd (v : Bool) :
            dcEvalFormula env (Function.update benv z v) (instBVarFormula x (.bvar y) ψ) =
              dcEvalFormula env (Function.update (Function.update benv x (benv y)) z v) ψ := by
          rw [dcEvalFormula_instBVar_fresh_bvar _ _ x y hy.2,
            Function.update_of_ne hy.1, Function.update_comm (Ne.symm hzx)]
        rw [hupd true, hupd false]
end

private theorem dcEvalFormula_existsUnique (env benv : ℕ → Bool) (x : ℕ) (φ : TFOFormula P ar) :
    dcEvalFormula env benv (existsUnique x φ) =
      let ft := dcEvalFormula env (Function.update benv x true) φ
      let ff := dcEvalFormula env (Function.update benv x false) φ
      ((ft && !ff) || (!ft && ff)) := by
  let y := freshParam (allBVarsFormula φ ∪ {x})
  have hy := freshParam_not_mem (allBVarsFormula φ ∪ {x})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
  change dcEvalFormula env benv (.ex x (.and φ (.all y (.imp (instBVarFormula x (.bvar y) φ)
    (.eq (.bvar y) (.bvar x)))))) = _
  simp only [dcEvalFormula, dcEvalTerm]
  have h1 (vx vy : Bool) :
      dcEvalFormula env (Function.update (Function.update benv x vx) y vy)
        (instBVarFormula x (.bvar y) φ) =
      dcEvalFormula env (Function.update benv x vy) φ := by
    rw [dcEvalFormula_instBVar_fresh_bvar _ _ x y hy.1, Function.update_self]
    refine dcEvalFormula_congr (fun _ _ ↦ rfl) fun z hz ↦ ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · have hzy : z ≠ y := by rintro rfl; exact hy.1 (freeBVarsFormula_subset_allBVarsFormula φ hz)
      simp [hzx, hzy]
  simp only [y, h1, Function.update_self, Function.update_of_ne (Ne.symm hy.2)]
  cases dcEvalFormula env (Function.update benv x true) φ <;>
    cases dcEvalFormula env (Function.update benv x false) φ <;> rfl

private theorem dcEvalFormula_daCostaAxiom1 (env benv : ℕ → Bool) (x : ℕ) (φ : TFOFormula P ar) :
    dcEvalFormula env benv (daCostaAxiom1 x φ) = true := by
  simp only [daCostaAxiom1, dcEvalFormula, dcEvalFormula_existsUnique, dcEvalTerm,
    Function.update_idem, Function.update_self]
  cases dcEvalFormula env (Function.update benv x true) φ <;>
    cases dcEvalFormula env (Function.update benv x false) φ <;> simp

private theorem dcEvalFormula_daCostaAxiom2 (env benv : ℕ → Bool) (x : ℕ) (φ : TFOFormula P ar) :
    dcEvalFormula env benv (daCostaAxiom2 x φ) = true := by
  simp only [daCostaAxiom2, dcEvalFormula, dcEvalFormula_existsUnique, dcEvalTerm,
    Function.update_self]
  cases dcEvalFormula env (Function.update benv x true) φ <;>
    cases dcEvalFormula env (Function.update benv x false) φ <;> simp

private theorem dcEvalFormula_instBVar_fresh_param (env benv : ℕ → Bool)
    {x a : ℕ} {φ : TFOFormula P ar} (ha : a ∉ paramsFormula φ) (v : Bool) :
    dcEvalFormula (Function.update env a v) benv (instBVarFormula x (.param a) φ) =
      dcEvalFormula env (Function.update benv x v) φ := by
  rw [dcEvalFormula_instBVar_lc _ _ x (locallyClosedTerm_param a) φ]
  simp only [dcEvalTerm, Function.update_self]
  exact dcEvalFormula_congr
    (fun c hc ↦ Function.update_of_ne (by rintro rfl; exact ha hc) _ _) (fun _ _ ↦ rfl)

private theorem dcSound {s : Sequent P ar}
    (d : TFODeriv (daCostaCalc (P := P) (ar := ar)) s) :
    ∀ env benv, dcValidSequent env benv s := by
  induction d with
  | ax φ Γ Δ =>
    intro env benv hΓ
    exact ⟨φ, Multiset.mem_cons_self _ _, hΓ φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs =>
    intro env benv _
    rcases hs with h | ⟨x, φ, rfl⟩ | ⟨x, φ, rfl⟩
    · exact False.elim h
    · exact ⟨daCostaAxiom1 x φ, Multiset.mem_singleton_self _,
        dcEvalFormula_daCostaAxiom1 env benv x φ⟩
    · exact ⟨daCostaAxiom2 x φ, Multiset.mem_singleton_self _,
        dcEvalFormula_daCostaAxiom2 env benv x φ⟩
  | cut _ _ _ ih₁ ih₂ =>
    intro env benv hΓ
    have hΓ₁ : ∀ ψ ∈ _, dcEvalFormula env benv ψ = true :=
      fun ψ hψ ↦ hΓ ψ (Multiset.mem_add.mpr (Or.inl hψ))
    have hΓ₂ : ∀ ψ ∈ _, dcEvalFormula env benv ψ = true :=
      fun ψ hψ ↦ hΓ ψ (Multiset.mem_add.mpr (Or.inr hψ))
    rcases ih₁ env benv hΓ₁ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · rcases ih₂ env benv (fun χ hχ ↦ by
          rcases Multiset.mem_cons.mp hχ with rfl | h'
          · exact hv
          · exact hΓ₂ χ h') with ⟨θ, hθ, hθv⟩
      exact ⟨θ, Multiset.mem_add.mpr (Or.inr hθ), hθv⟩
    · exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hΔ), hv⟩
  | weakL _ _ ih =>
    intro env benv hΓ; exact ih env benv fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)
  | weakR _ _ ih =>
    intro env benv hΓ
    rcases ih env benv hΓ with ⟨ψ, hψ, hv⟩; exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | contrL _ _ ih =>
    intro env benv hΓ
    exact ih env benv fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact hΓ _ (Multiset.mem_cons_self _ _)
      · exact hΓ ψ h'
  | contrR _ _ ih =>
    intro env benv hΓ
    rcases ih env benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ⟨ψ, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, h', hv⟩
  | negL _ ih =>
    intro env benv hΓ
    have hn := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [dcEvalFormula, Bool.not_eq_true'] at hn
    rcases ih env benv (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · simp [hn] at hv
    · exact ⟨ψ, h', hv⟩
  | @negR φ Γ Δ _ ih =>
    intro env benv hΓ
    by_cases hv : dcEvalFormula env benv φ = true
    · rcases ih env benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact hv
          · exact hΓ ψ h') with ⟨ψ, hψ, hψv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hψv⟩
    · simp only [Bool.not_eq_true] at hv
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, hv]⟩
  | andL _ ih =>
    intro env benv hΓ
    have ha := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [dcEvalFormula, Bool.and_eq_true] at ha
    exact ih env benv fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h₁
      · exact ha.1
      · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
        · exact ha.2
        · exact hΓ ψ (Multiset.mem_cons_of_mem h₂)
  | andR _ _ ih₁ ih₂ =>
    intro env benv hΓ
    rcases ih₁ env benv hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | h₁
    · rcases ih₂ env benv hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, hv₁, hv₂]⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | orL _ _ ih₁ ih₂ =>
    intro env benv hΓ
    have ho := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [dcEvalFormula, Bool.or_eq_true] at ho
    rcases ho with h₁ | h₂
    · exact ih₁ env benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · exact ih₂ env benv fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | orR _ ih =>
    intro env benv hΓ
    rcases ih env benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h₁
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, hv]⟩
    · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h₂, hv⟩
  | impL _ _ ih₁ ih₂ =>
    intro env benv hΓ
    have hi := hΓ _ (Multiset.mem_cons_self _ _)
    have hΓ' : ∀ ψ ∈ _, dcEvalFormula env benv ψ = true :=
      fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)
    rcases ih₁ env benv hΓ' with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h₁
    · simp only [dcEvalFormula, hv, Bool.not_true, Bool.false_or] at hi
      exact ih₂ env benv fun χ hχ ↦ by
        rcases Multiset.mem_cons.mp hχ with rfl | h₂
        · exact hi
        · exact hΓ' χ h₂
    · exact ⟨ψ, h₁, hv⟩
  | @impR φ _ _ _ _ ih =>
    intro env benv hΓ
    by_cases hv : dcEvalFormula env benv φ = true
    · rcases ih env benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact hv
          · exact hΓ ψ h') with ⟨ψ, hψ, hψv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, hψv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hψv⟩
    · simp only [Bool.not_eq_true] at hv
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, hv]⟩
  | @iffL φ _ _ _ _ _ ih₁ ih₂ =>
    intro env benv hΓ
    have hi := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [dcEvalFormula, beq_iff_eq] at hi
    have hΓ' : ∀ ψ ∈ _, dcEvalFormula env benv ψ = true :=
      fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)
    by_cases hφ : dcEvalFormula env benv φ = true
    · exact ih₂ env benv fun χ hχ ↦ by
        rcases Multiset.mem_cons.mp hχ with rfl | h₁
        · exact hφ
        · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
          · exact hi ▸ hφ
          · exact hΓ' χ h₂
    · simp only [Bool.not_eq_true] at hφ
      rcases ih₁ env benv hΓ' with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h₁
      · simp [hφ] at hv
      · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
        · simp [← hi, hφ] at hv
        · exact ⟨ψ, h₂, hv⟩
  | @iffR φ₁ φ₂ _ _ _ _ ih₁ ih₂ =>
    intro env benv hΓ
    by_cases h₁ : dcEvalFormula env benv φ₁ = true <;>
      by_cases h₂ : dcEvalFormula env benv φ₂ = true
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, h₁, h₂]⟩
    · rcases ih₁ env benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact h₁
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv h₂
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · rcases ih₂ env benv (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact h₂
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv h₁
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · simp only [Bool.not_eq_true] at h₁ h₂
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, h₁, h₂]⟩
  | allL _ x t ht _ _ ih =>
    intro env benv hΓ
    have ha := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [dcEvalFormula, Bool.and_eq_true] at ha
    refine ih env benv fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [dcEvalFormula_instBVar_lc env benv x ht]
      cases dcEvalTerm env benv t
      · exact ha.2
      · exact ha.1
    · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | allR _ x a hf _ ih =>
    intro env benv hΓ
    simp only [Finset.mem_union, not_or] at hf
    rcases hf with ⟨⟨haΓ, haΔ⟩, haφ⟩
    have branch (v : Bool) := ih (Function.update env a v) benv fun ψ hψ ↦ by
      rw [dcEvalFormula_congr
        (fun c hc ↦ Function.update_of_ne
          (by rintro rfl; exact haΓ (mem_paramsMultiset_iff.mpr ⟨ψ, hψ, hc⟩)) _ _)
        (fun _ _ ↦ rfl)]
      exact hΓ ψ hψ
    rcases branch true with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | h₁
    · rcases branch false with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | h₂
      · rw [dcEvalFormula_instBVar_fresh_param env benv haφ true] at hv₁
        rw [dcEvalFormula_instBVar_fresh_param env benv haφ false] at hv₂
        exact ⟨_, Multiset.mem_cons_self _ _, by simp [dcEvalFormula, hv₁, hv₂]⟩
      · rw [dcEvalFormula_congr
          (fun c hc ↦ Function.update_of_ne
            (by rintro rfl; exact haΔ (mem_paramsMultiset_iff.mpr ⟨ψ₂, h₂, hc⟩)) _ _)
          (fun _ _ ↦ rfl)] at hv₂
        exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · rw [dcEvalFormula_congr
        (fun c hc ↦ Function.update_of_ne
          (by rintro rfl; exact haΔ (mem_paramsMultiset_iff.mpr ⟨ψ₁, h₁, hc⟩)) _ _)
        (fun _ _ ↦ rfl)] at hv₁
      exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | @exL _ x a φ _ Δ hf _ ih =>
    intro env benv hΓ
    simp only [Finset.mem_union, not_or] at hf
    rcases hf with ⟨⟨haΓ, haΔ⟩, haφ⟩
    have hex := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [dcEvalFormula, Bool.or_eq_true] at hex
    have run (v : Bool) (hv : dcEvalFormula env (Function.update benv x v) φ = true) :
        ∃ ψ ∈ Δ, dcEvalFormula env benv ψ = true := by
      rcases ih (Function.update env a v) benv (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · rw [dcEvalFormula_instBVar_fresh_param env benv haφ v]; exact hv
        · rw [dcEvalFormula_congr
            (fun c hc ↦ Function.update_of_ne
              (by rintro rfl; exact haΓ (mem_paramsMultiset_iff.mpr ⟨ψ, h', hc⟩)) _ _)
            (fun _ _ ↦ rfl)]
          exact hΓ ψ (Multiset.mem_cons_of_mem h')) with ⟨ψ, hψ, hψv⟩
      rw [dcEvalFormula_congr
        (fun c hc ↦ Function.update_of_ne
          (by rintro rfl; exact haΔ (mem_paramsMultiset_iff.mpr ⟨ψ, hψ, hc⟩)) _ _)
        (fun _ _ ↦ rfl)] at hψv
      exact ⟨ψ, hψ, hψv⟩
    exact hex.elim (run true) (run false)
  | exR _ x t ht _ _ ih =>
    intro env benv hΓ
    rcases ih env benv hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · rw [dcEvalFormula_instBVar_lc env benv x ht] at hv
      refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
      cases htv : dcEvalTerm env benv t <;> simp [htv] at hv <;> simp [dcEvalFormula, hv]
    · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | ref _ t _ _ ih =>
    intro env benv hΓ
    exact ih env benv fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · simp [dcEvalFormula]
      · exact hΓ ψ h'
  | twoLL _ x t₁ t₂ ht₁ ht₂ _ _ _ ih₁ ih₂ =>
    intro env benv hΓ
    rcases ih₁ env benv hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | h₁
    · simp only [dcEvalFormula, beq_iff_eq] at hv₁
      rcases ih₂ env benv hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | h₂
      · rw [dcEvalFormula_instBVar_lc env benv x ht₁, hv₁,
          ← dcEvalFormula_instBVar_lc env benv x ht₂] at hv₂
        exact ⟨_, Multiset.mem_cons_self _ _, hv₂⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | twoLLRestricted h
  | oneLL h | ext h | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | quineEqR h | quineEqL h | nfAbsL h
  | nfAbsR h | threeLL h | nfTennantR h | nfTennantL1 h | nfTennantL2 h | twoLLPrime h
  | threeLLPrime h | twoLLDoublePrime h | trRule h | eRule h
  | threeLLPrimeRestricted h => cases h

/-- **Source erratum witness** (`main.tex`, lines 331–335): under the literal schematic reuse of
`x` in `daCostaAxiom2` (`¬∃₁ x φ(x) → τ x φ(x) = τ x (x ≠ x)`), the closed alpha-variant instance
`τ 0 (0 ≠ 0) = τ 1 (1 ≠ 1)` of `AV` is unprovable in `daCostaCalc`. -/
theorem not_daCostaCalc_proves_av :
    IsAlphaVariant (P := P) (ar := ar) 0 (.neg (.eq (.bvar 0) (.bvar 0)))
      1 (.neg (.eq (.bvar 1) (.bvar 1))) ∧
    ¬ Proves (daCostaCalc (P := P) (ar := ar))
      ⟨0, {avFormula 0 1 (.neg (.eq (.bvar 0) (.bvar 0))) (.neg (.eq (.bvar 1) (.bvar 1)))}⟩ := by
  refine ⟨fun a _ _ ↦ rfl, fun ⟨d⟩ ↦ ?_⟩
  rcases dcSound d (fun _ ↦ false) (fun _ ↦ false) (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
    with ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton.mp hψ, avFormula_def] at hv
  simp [dcEvalFormula, dcEvalTerm] at hv

end DescriptionTheories

end Papers.arxiv_2412_01414
