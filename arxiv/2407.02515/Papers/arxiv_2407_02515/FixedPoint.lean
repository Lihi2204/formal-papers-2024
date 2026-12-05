module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Nechesov, "Functional variant of
   Polynomial Analogue of Gandy's Fixed Point Theorem", arXiv:2407.02515 (v1),
   https://arxiv.org/abs/2407.02515v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02515.Defs

/-!
# Fixed-Point Operator `Γ`, Iterative Approximations, and ω-Step Stabilization

Formalizes the monotone fixed-point operator `gammaStep` associated with a GNF-system
`S : GNFSystem e falseAtom L₀ n`, its finite approximations `iterFn S k`, and its least fixed
point `fStar S`, together with rank-based finite stabilization at `w.rank + 1` steps.

## Main declarations

- **Fixed-point operator**: `gammaStep`, `gammaStep_def`, branch evaluation lemmas
  (`gammaStep_of_f₀_ne`, `gammaStep_of_f₀_eq`, `gammaStep_of_γ_none`, `gammaStep_of_γ_some`,
  `gammaStep_of_arity_ne`), `gammaStep_monotone`, and `f₀_extends_gammaStep`.
- **Finite iterations & ω-limit**: `iterFn`, `iterFn_zero`, `iterFn_succ`, `iterFn_step_extends`,
  `iterFn_monotone`, `iterFn_eq_of_ne`, `fStar`, `fStar_def`, `iterFn_extends_fStar`,
  `f₀_extends_fStar`, `fStar_eq_iterFn_of_ne`, and `fStar_eq_atom_iff`.
- **Rank stabilization & least fixed point**: `rank_children_getD_lt`,
  `gammaStep_congr_of_rank_lt`, `iterFn_stabilizes_at_rank`, `fStar_eq_iterFn_rank`,
  `fStar_fixedPoint_apply`, `gammaStep_fStar`, `fStar_least_preFixedPoint`, and
  `fStar_least_fixedPoint`, plus fixed-point branch characterizations for `fStar`.

## Source correspondence

- `main.tex` lines 45--78:
  recursive extension step `f_i^{(n+1)}`, extension ordering `f ⊆ g`, monotonicity of the
  operator `Γ`, fixed point `(f_1^*, ..., f_n^*)` reached in `ω` steps, and least fixed-point
  property.

## Formalization Notes

- `main.tex` lines 50--58 omits strictness on the distinguished `false` atom during term
  evaluation; `gammaStep` uses `strictEvalTerm` from `Papers/arxiv_2407_02515/Defs.lean` to
  preserve monotonicity under `tupleExtends`.
-/

public section

namespace Papers.arxiv_2407_02515

open Computability FirstOrder FirstOrder.Language

universe u v

/-! ### Section 1: The Monotone Fixed-Point Operator `gammaStep` -/

/-- One step of the operator `Γ` associated with a GNF-system `S` applied to a function tuple
`g : Fin n → HWList M → HWList M`: if `S.f₀ i w ≠ .atom falseAtom`, it preserves `S.f₀ i w`;
otherwise it selects a term via `S.γ i w`, checks `w.arity = k`, and evaluates strictly via
`strictEvalTerm`. -/
noncomputable def gammaStep {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    (i : Fin n) (w : HWList M) : HWList M :=
  @ite _ (S.f₀ i w ≠ .atom falseAtom) (Classical.propDecidable _) (S.f₀ i w)
    (match S.γ i w with
    | none => .atom falseAtom
    | some ⟨k, t⟩ =>
      if w.arity = k then
        strictEvalTerm falseAtom L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom))
      else .atom falseAtom)

/-- Definitional unfolding of `gammaStep`. -/
lemma gammaStep_def {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    (i : Fin n) (w : HWList M) :
    gammaStep S g i w =
      @ite _ (S.f₀ i w ≠ .atom falseAtom) (Classical.propDecidable _) (S.f₀ i w)
        (match S.γ i w with
        | none => .atom falseAtom
        | some ⟨k, t⟩ =>
          if w.arity = k then
            strictEvalTerm falseAtom L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom))
          else .atom falseAtom) := by
  rfl

/-- When `S.f₀ i w ≠ .atom falseAtom`, `gammaStep S g i w` preserves `S.f₀ i w`. -/
theorem gammaStep_of_f₀_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w ≠ .atom falseAtom) :
    gammaStep S g i w = S.f₀ i w := by
  rw [gammaStep_def]
  simp only [ne_eq, hf, not_false_eq_true, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom`, `gammaStep S g i w` dispatches on `S.γ i w`. -/
theorem gammaStep_of_f₀_eq {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w = .atom falseAtom) :
    gammaStep S g i w =
      match S.γ i w with
      | none => .atom falseAtom
      | some ⟨k, t⟩ =>
        if w.arity = k then
          strictEvalTerm falseAtom L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom))
        else .atom falseAtom := by
  have hnot : ¬ (S.f₀ i w ≠ .atom falseAtom) := fun h ↦ h hf
  rw [gammaStep_def]
  simp only [hnot, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom` and `S.γ i w = none`, `gammaStep S g i w` returns
`.atom falseAtom`. -/
theorem gammaStep_of_γ_none {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = none) :
    gammaStep S g i w = .atom falseAtom := by
  rw [gammaStep_of_f₀_eq S g hf, hγ]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity = k`,
`gammaStep S g i w` evaluates `t` strictly on the children of `w`. -/
theorem gammaStep_of_γ_some {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} {k : ℕ} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity = k) :
    gammaStep S g i w =
      strictEvalTerm falseAtom L₀ g t (fun r ↦ w.children.getD r.1 (.atom falseAtom)) := by
  rw [gammaStep_of_f₀_eq S g hf, hγ]
  simp only [har, ↓reduceIte]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity ≠ k`,
`gammaStep S g i w` returns `.atom falseAtom`. -/
theorem gammaStep_of_arity_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M)
    {i : Fin n} {w : HWList M} {k : ℕ} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity ≠ k) :
    gammaStep S g i w = .atom falseAtom := by
  rw [gammaStep_of_f₀_eq S g hf, hγ]
  simp only [har, ↓reduceIte]

/-- Pointwise elimination of `tupleExtends falseAtom g h`. -/
theorem tupleExtends_apply {M : Type*} {falseAtom : M} {n : ℕ}
    {g h : Fin n → HWList M → HWList M} (hgh : tupleExtends falseAtom g h)
    (i : Fin n) {w : HWList M} (hw : g i w ≠ .atom falseAtom) :
    h i w = g i w :=
  (partialExtends_iff falseAtom (g i) (h i)).mp
    ((tupleExtends_iff falseAtom g h).mp hgh i) w hw

/-- Every recursive call `recCallTarget t r = some j` in a non-false strict evaluation
`strictEvalTerm falseAtom L₀ g t ws ≠ .atom falseAtom` evaluates to a non-false value. -/
theorem strictEvalTerm_ne_atom_recCall {M : Type*} {falseAtom : M}
    {L₀ : FirstOrder.Language.{u, v}} [L₀.Structure (HWList M)] {n k : ℕ}
    {g : Fin n → HWList M → HWList M} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    {ws : Fin k → HWList M}
    (hne : strictEvalTerm falseAtom L₀ g t ws ≠ .atom falseAtom)
    {r : Fin k} {j : Fin n} (hrc : recCallTarget t r = some j) :
    g j (ws r) ≠ .atom falseAtom := by
  intro hg
  have hex : ∃ r' : Fin k, ∃ j' : Fin n,
      recCallTarget t r' = some j' ∧ g j' (ws r') = .atom falseAtom :=
    ⟨r, j, hrc, hg⟩
  apply hne
  rw [strictEvalTerm_def]
  simp only [hex, ↓reduceIte]

/-- If `tupleExtends falseAtom g h` and `strictEvalTerm falseAtom L₀ g t ws ≠ .atom falseAtom`,
then `strictEvalTerm` agrees under `h` and `g`. -/
theorem strictEvalTerm_eq_of_tupleExtends {M : Type*} {falseAtom : M}
    {L₀ : FirstOrder.Language.{u, v}} [L₀.Structure (HWList M)] {n k : ℕ}
    {g h : Fin n → HWList M → HWList M} {t : (withUnaryFuns L₀ n).Term (Fin k)}
    {ws : Fin k → HWList M} (hgh : tupleExtends falseAtom g h)
    (hne : strictEvalTerm falseAtom L₀ g t ws ≠ .atom falseAtom) :
    strictEvalTerm falseAtom L₀ h t ws = strictEvalTerm falseAtom L₀ g t ws := by
  symm
  refine strictEvalTerm_congr falseAtom L₀ fun r j hrc ↦ ?_
  exact (tupleExtends_apply hgh j (strictEvalTerm_ne_atom_recCall hne hrc)).symm

/-- Monotonicity of `gammaStep` under the partial-function tuple extension ordering `⊆`. -/
theorem gammaStep_monotone {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {g h : Fin n → HWList M → HWList M}
    (hgh : tupleExtends falseAtom g h) :
    tupleExtends falseAtom (gammaStep S g) (gammaStep S h) := by
  simp only [tupleExtends_iff, partialExtends_iff]
  intro i w hne
  by_cases hf : S.f₀ i w = .atom falseAtom
  · cases hγ : S.γ i w with
    | none =>
      exfalso
      exact hne (gammaStep_of_γ_none S g hf hγ)
    | some kt =>
      rcases kt with ⟨k, t⟩
      by_cases har : w.arity = k
      · rw [gammaStep_of_γ_some S g hf hγ har] at hne ⊢
        rw [gammaStep_of_γ_some S h hf hγ har]
        exact strictEvalTerm_eq_of_tupleExtends hgh hne
      · exfalso
        exact hne (gammaStep_of_arity_ne S g hf hγ har)
  · rw [gammaStep_of_f₀_ne S g hf, gammaStep_of_f₀_ne S h hf]

/-- The initial tuple `S.f₀` is extended by `gammaStep S g` for every tuple `g`. -/
theorem f₀_extends_gammaStep {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (g : Fin n → HWList M → HWList M) :
    tupleExtends falseAtom S.f₀ (gammaStep S g) := by
  simp only [tupleExtends_iff, partialExtends_iff]
  intro i w hf
  exact gammaStep_of_f₀_ne S g hf

/-! ### Section 2: Finite Iterations `iterFn` and the ω-Limit `fStar` -/

/-- The `k`-th finite iteration `f^{(k)}` of `gammaStep S` starting from `S.f₀`. -/
noncomputable def iterFn {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) : ℕ → Fin n → HWList M → HWList M
  | 0 => S.f₀
  | k + 1 => gammaStep S (iterFn S k)

/-- The `0`-th iterate `iterFn S 0` is `S.f₀`. -/
@[simp] theorem iterFn_zero {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) :
    iterFn S 0 = S.f₀ := by
  rfl

/-- The `(k + 1)`-th iterate `iterFn S (k + 1)` is `gammaStep S (iterFn S k)`. -/
@[simp] theorem iterFn_succ {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (k : ℕ) :
    iterFn S (k + 1) = gammaStep S (iterFn S k) := by
  rfl

/-- Successive iterates form an increasing chain under `tupleExtends`: `f^{(k)} ⊆ f^{(k+1)}`. -/
theorem iterFn_step_extends {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (k : ℕ) :
    tupleExtends falseAtom (iterFn S k) (iterFn S (k + 1)) := by
  induction k with
  | zero => exact f₀_extends_gammaStep S (iterFn S 0)
  | succ k ih => exact gammaStep_monotone S ih

/-- Iterates are monotone in the step index under `tupleExtends`: `k ≤ m → f^{(k)} ⊆ f^{(m)}`. -/
theorem iterFn_monotone {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {k m : ℕ} (hkm : k ≤ m) :
    tupleExtends falseAtom (iterFn S k) (iterFn S m) := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    exact tupleExtends_refl falseAtom (iterFn S 0)
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact tupleExtends_refl falseAtom (iterFn S (m + 1))
    · exact tupleExtends_trans falseAtom (ih (Nat.lt_succ_iff.mp hlt)) (iterFn_step_extends S m)

/-- Once `iterFn S k i w ≠ .atom falseAtom`, all later iterates `m ≥ k` agree with it. -/
theorem iterFn_eq_of_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {k m : ℕ} {i : Fin n} {w : HWList M}
    (hk : iterFn S k i w ≠ .atom falseAtom) (hkm : k ≤ m) :
    iterFn S m i w = iterFn S k i w :=
  tupleExtends_apply (iterFn_monotone S hkm) i hk

/-- Any two iterates that are both non-false at `(i, w)` have the same value. -/
theorem iterFn_eq_of_ne_both {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {k₁ k₂ : ℕ} {i : Fin n} {w : HWList M}
    (h₁ : iterFn S k₁ i w ≠ .atom falseAtom) (h₂ : iterFn S k₂ i w ≠ .atom falseAtom) :
    iterFn S k₁ i w = iterFn S k₂ i w := by
  rcases Nat.le_total k₁ k₂ with hle | hle
  · exact (iterFn_eq_of_ne S h₁ hle).symm
  · exact iterFn_eq_of_ne S h₂ hle

/-- The ω-limit tuple `f^* = f^{(ω)}` of the GNF-system `S`. -/
noncomputable def fStar {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (i : Fin n) (w : HWList M) : HWList M :=
  @dite _ (∃ k : ℕ, iterFn S k i w ≠ .atom falseAtom) (Classical.propDecidable _)
    (fun h ↦ iterFn S (Classical.choose h) i w)
    (fun _ ↦ .atom falseAtom)

/-- Definitional unfolding of `fStar`. -/
lemma fStar_def {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (i : Fin n) (w : HWList M) :
    fStar S i w =
      @dite _ (∃ k : ℕ, iterFn S k i w ≠ .atom falseAtom) (Classical.propDecidable _)
        (fun h ↦ iterFn S (Classical.choose h) i w)
        (fun _ ↦ .atom falseAtom) := by
  rfl

/-- If `iterFn S k i w ≠ .atom falseAtom`, then `fStar S i w = iterFn S k i w`. -/
theorem fStar_eq_iterFn_of_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {k : ℕ} {i : Fin n} {w : HWList M}
    (hk : iterFn S k i w ≠ .atom falseAtom) :
    fStar S i w = iterFn S k i w := by
  have hex : ∃ m : ℕ, iterFn S m i w ≠ .atom falseAtom := ⟨k, hk⟩
  rw [fStar_def]
  simp only [hex, ↓reduceDIte]
  exact iterFn_eq_of_ne_both S (Classical.choose_spec hex) hk

/-- Every finite iterate `iterFn S k` is extended by `fStar S`. -/
theorem iterFn_extends_fStar {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (k : ℕ) :
    tupleExtends falseAtom (iterFn S k) (fStar S) := by
  simp only [tupleExtends_iff, partialExtends_iff]
  intro i w hk
  exact fStar_eq_iterFn_of_ne S hk

/-- The initial tuple `S.f₀` is extended by `fStar S`. -/
theorem f₀_extends_fStar {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) :
    tupleExtends falseAtom S.f₀ (fStar S) := by
  simpa only [iterFn_zero] using iterFn_extends_fStar S 0

/-- Characterization of when `fStar S i w` evaluates to `.atom falseAtom`. -/
theorem fStar_eq_atom_iff {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (i : Fin n) (w : HWList M) :
    fStar S i w = .atom falseAtom ↔ ∀ k : ℕ, iterFn S k i w = .atom falseAtom := by
  constructor
  · intro hf k
    by_contra hk
    exact hk (by rw [← fStar_eq_iterFn_of_ne S hk, hf])
  · intro hall
    have hnot : ¬ ∃ k : ℕ, iterFn S k i w ≠ .atom falseAtom := by
      rintro ⟨k, hk⟩
      exact hk (hall k)
    rw [fStar_def]
    simp only [hnot, ↓reduceDIte]

/-- Characterization of when `fStar S i w` is non-false. -/
theorem fStar_ne_atom_iff {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (i : Fin n) (w : HWList M) :
    fStar S i w ≠ .atom falseAtom ↔ ∃ k : ℕ, iterFn S k i w ≠ .atom falseAtom := by
  rw [ne_eq, fStar_eq_atom_iff]
  push Not
  rfl

/-! ### Section 3: Rank-Based Stabilization and Fixed-Point Properties -/

/-- Every child accessed by index `r : Fin k` when `w.arity = k` has strictly smaller `rank`
than `w`. -/
theorem rank_children_getD_lt {M : Type*} (falseAtom : M) {w : HWList M} {k : ℕ}
    (har : w.arity = k) (r : Fin k) :
    (w.children.getD r.1 (.atom falseAtom)).rank < w.rank := by
  cases w with
  | atom a =>
    simp only [HWList.arity_atom] at har
    exact Fin.elim0 (har ▸ r)
  | list ws =>
    simp only [HWList.arity_list] at har
    have hr : r.1 < ws.length := har ▸ r.2
    simp only [HWList.children_list, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hr, Option.getD_some]
    exact HWList.rank_lt_of_mem_children (List.getElem_mem hr)

/-- Evaluating `gammaStep S g i w` depends on `g` only at nodes of rank strictly smaller than
`w.rank`. -/
theorem gammaStep_congr_of_rank_lt {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {g h : Fin n → HWList M → HWList M}
    {i : Fin n} {w : HWList M}
    (hgh : ∀ j : Fin n, ∀ u : HWList M, u.rank < w.rank → g j u = h j u) :
    gammaStep S g i w = gammaStep S h i w := by
  by_cases hf : S.f₀ i w = .atom falseAtom
  · cases hγ : S.γ i w with
    | none =>
      rw [gammaStep_of_γ_none S g hf hγ, gammaStep_of_γ_none S h hf hγ]
    | some kt =>
      rcases kt with ⟨k, t⟩
      by_cases har : w.arity = k
      · rw [gammaStep_of_γ_some S g hf hγ har, gammaStep_of_γ_some S h hf hγ har]
        refine strictEvalTerm_congr falseAtom L₀ fun r j _ ↦ ?_
        exact hgh j _ (rank_children_getD_lt falseAtom har r)
      · rw [gammaStep_of_arity_ne S g hf hγ har, gammaStep_of_arity_ne S h hf hγ har]
  · rw [gammaStep_of_f₀_ne S g hf, gammaStep_of_f₀_ne S h hf]

/-- At any node `w`, the iterative sequence `iterFn S · i w` stabilizes by step `w.rank + 1`. -/
theorem iterFn_stabilizes_at_rank {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (i : Fin n) (w : HWList M) :
    ∀ k : ℕ, w.rank + 1 ≤ k → iterFn S k i w = iterFn S (w.rank + 1) i w := by
  refine HWList.rank_induction (P := fun v ↦
    ∀ j : Fin n, ∀ k : ℕ, v.rank + 1 ≤ k → iterFn S k j v = iterFn S (v.rank + 1) j v)
    (fun v ih j k hk ↦ ?_) w i
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hvm : v.rank ≤ m := Nat.succ_le_succ_iff.mp hk
  rw [iterFn_succ, iterFn_succ]
  refine gammaStep_congr_of_rank_lt S fun j' u hu ↦ ?_
  have hum : u.rank + 1 ≤ m := Nat.le_trans hu hvm
  have huv : u.rank + 1 ≤ v.rank := hu
  rw [ih u hu j' m hum, ih u hu j' v.rank huv]

/-- The ω-limit `fStar S i w` is already achieved at finite iterate `w.rank + 1`. -/
theorem fStar_eq_iterFn_rank {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (i : Fin n) (w : HWList M) :
    fStar S i w = iterFn S (w.rank + 1) i w := by
  by_cases h : iterFn S (w.rank + 1) i w = .atom falseAtom
  · rw [h, fStar_eq_atom_iff]
    intro k
    rcases Nat.le_total k (w.rank + 1) with hk | hk
    · by_contra hne
      exact hne (by rw [← iterFn_eq_of_ne S hne hk, h])
    · rw [iterFn_stabilizes_at_rank S i w k hk, h]
  · exact fStar_eq_iterFn_of_ne S h

/-- Pointwise fixed-point equation for `fStar S`: `gammaStep S (fStar S) i w = fStar S i w`. -/
@[simp] theorem fStar_fixedPoint_apply {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) (i : Fin n) (w : HWList M) :
    gammaStep S (fStar S) i w = fStar S i w := by
  rw [fStar_eq_iterFn_rank S i w, iterFn_succ]
  refine gammaStep_congr_of_rank_lt S fun j u hu ↦ ?_
  rw [fStar_eq_iterFn_rank S j u]
  exact (iterFn_stabilizes_at_rank S j u w.rank hu).symm

/-- Fixed-point theorem: `fStar S` is a fixed point of `gammaStep S` reached in `ω` steps. -/
theorem gammaStep_fStar {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) :
    gammaStep S (fStar S) = fStar S := by
  funext i w
  exact fStar_fixedPoint_apply S i w

/-- Every finite iterate `iterFn S k` is below any pre-fixed point `h` satisfying
`gammaStep S h ⊆ h`. -/
theorem iterFn_extends_of_preFixedPoint {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {h : Fin n → HWList M → HWList M}
    (hh : tupleExtends falseAtom (gammaStep S h) h) (k : ℕ) :
    tupleExtends falseAtom (iterFn S k) h := by
  induction k with
  | zero =>
    rw [iterFn_zero]
    exact tupleExtends_trans falseAtom (f₀_extends_gammaStep S h) hh
  | succ k ih =>
    rw [iterFn_succ]
    exact tupleExtends_trans falseAtom (gammaStep_monotone S ih) hh

/-- Least pre-fixed point property: `fStar S` is below every tuple `h` with
`gammaStep S h ⊆ h`. -/
theorem fStar_least_preFixedPoint {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {h : Fin n → HWList M → HWList M}
    (hh : tupleExtends falseAtom (gammaStep S h) h) :
    tupleExtends falseAtom (fStar S) h := by
  simp only [tupleExtends_iff, partialExtends_iff]
  intro i w hw
  rw [fStar_eq_iterFn_rank S i w] at hw ⊢
  exact tupleExtends_apply (iterFn_extends_of_preFixedPoint S hh (w.rank + 1)) i hw

/-- Least fixed-point theorem: `fStar S` is below every fixed point `h` of `gammaStep S`. -/
theorem fStar_least_fixedPoint {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {h : Fin n → HWList M → HWList M}
    (hh : gammaStep S h = h) :
    tupleExtends falseAtom (fStar S) h := by
  refine fStar_least_preFixedPoint S ?_
  rw [hh]
  exact tupleExtends_refl falseAtom h

/-- When `S.f₀ i w ≠ .atom falseAtom`, `fStar S i w = S.f₀ i w`. -/
theorem fStar_of_f₀_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {i : Fin n} {w : HWList M}
    (hf : S.f₀ i w ≠ .atom falseAtom) :
    fStar S i w = S.f₀ i w :=
  tupleExtends_apply (f₀_extends_fStar S) i hf

/-- When `S.f₀ i w = .atom falseAtom` and `S.γ i w = none`, `fStar S i w = .atom falseAtom`. -/
theorem fStar_of_γ_none {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {i : Fin n} {w : HWList M}
    (hf : S.f₀ i w = .atom falseAtom) (hγ : S.γ i w = none) :
    fStar S i w = .atom falseAtom := by
  rw [← fStar_fixedPoint_apply, gammaStep_of_γ_none S (fStar S) hf hγ]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity = k`,
`fStar S i w` satisfies the recursive strict evaluation equation. -/
theorem fStar_of_γ_some {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {i : Fin n} {w : HWList M} {k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (hf : S.f₀ i w = .atom falseAtom)
    (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity = k) :
    fStar S i w =
      strictEvalTerm falseAtom L₀ (fStar S) t
        (fun r ↦ w.children.getD r.1 (.atom falseAtom)) := by
  rw [← fStar_fixedPoint_apply, gammaStep_of_γ_some S (fStar S) hf hγ har]

/-- When `S.f₀ i w = .atom falseAtom`, `S.γ i w = some ⟨k, t⟩`, and `w.arity ≠ k`,
`fStar S i w = .atom falseAtom`. -/
theorem fStar_of_arity_ne {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) {i : Fin n} {w : HWList M} {k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (hf : S.f₀ i w = .atom falseAtom)
    (hγ : S.γ i w = some ⟨k, t⟩) (har : w.arity ≠ k) :
    fStar S i w = .atom falseAtom := by
  rw [← fStar_fixedPoint_apply, gammaStep_of_arity_ne S (fStar S) hf hγ har]

end Papers.arxiv_2407_02515
