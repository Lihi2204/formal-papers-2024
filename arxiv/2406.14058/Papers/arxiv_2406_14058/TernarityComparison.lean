module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14058.DeltaReduction
public import Papers.arxiv_2406_14058.GeneralIrreducibility
public import Papers.arxiv_2406_14058.PositiveReduction
public import Papers.arxiv_2406_14058.TeridentityGenuineness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# General Reducibility, General vs. Positive Ternarity, and Monadic Cartesian Sums

This module formalizes unconditional general reducibility to triads, the comparison between
positive ternarity `ter⁺` and general ternarity `ter`, the coincidence of `ter` and `ter⁺` on
connected polyads, unconditional pluridentity ternarity bounds, and the strict separation
`ter(R) < ter⁺(R)` on monadic Cartesian sums from Sections 8 and 9 of Sergiy Koshkin's
*"Is Peirce's reduction thesis gerrymandered?"* (`arXiv:2406.14058v1`):

1. **Translation from positive existential graphs to explicated first-order logic and
   unconditional general reducibility (`PositiveExplicatedEG.toExplicatedFOL`,
   `PositiveExplicatedEG.toExplicatedFOL_isExistentialAndOr`,
   `PositiveExplicatedEG.toExplicatedFOL_spec`, `general_reducibility_to_triads`,
   `isGenerallyReducibleTo_three`)**: every `G : PositiveExplicatedEG D n` translates into an
   `ExplicatedFOL D n` formula in the negation-free `∃, ∧, ∨` fragment preserving syntactic
   explication, subtrivalence, exact triad count (`triadCount = G.ternarity`), and semantic
   evaluation (`eval = G.eval`); combining this on infinite domains with finite-domain
   `Δ`-reduction establishes unconditional general reducibility to triads for every `n`-ad (`n ≥ 3`)
   on every domain.
2. **Comparison inequality and low-arity vanishing (`generalTernarity_le_positiveTernarity`,
   `generalTernarity_le_two_eq_zero`)**: `ter(R) ≤ ter⁺(R)` whenever `R` admits a subtrivalent
   positive explicated representation, and `ter(R) = 0` for all `n ≤ 2`.
3. **Triad genuineness characterization and semantic bounds
   (`generalTernarity_triad_eq_zero_iff`, `generalTernarity_triad_eq_one_iff`,
   `genuineness_semantic_bounds`)**: for any triad `R`, `ter(R) ≤ 1`, `ter(R) = 0` iff `R` is
   generally reducible to monads and dyads, `ter(R) = 1` iff `R` is genuine, and connectedness and
   multiplicative non-degeneracy bound genuineness from below and above.
4. **Connected-relation lower bound and equality
   (`le_generalTernarity_of_not_isDisconnectedRelation`,
   `generalTernarity_eq_positiveTernarity_of_not_isDisconnectedRelation`)**: for every connected
   `n`-ad (`n ≥ 3`), every subtrivalent explicated representation requires at least `n - 2`
   triads and the domain is necessarily infinite, so `ter(R) = n - 2 = ter⁺(R)` unconditionally.
5. **Pluridentity ternarity bounds (`generalTernarity_teridentity`,
   `one_le_generalTernarity_pluridentity`, `generalTernarity_pluridentity_le`,
   `generalTernarity_teridentity_le_pluridentity`, `generalTernarity_pluridentity_of_infinite`)**:
   `ter(I_3) = 1` and `1 ≤ ter(I_n) ≤ n - 2` on every nontrivial domain for `n ≥ 3`, and
   `ter(I_n) = n - 2` on every infinite domain.
6. **Strict separation on monadic Cartesian sums
   (`generalTernarity_lt_positiveTernarity_cartesian_sum`)**: for `R(x, y, z) ↔ P(x) ∨ Q(y) ∨ S(z)`
   with satisfiable and falsifiable monads `P, Q, S`, cuts shatter the triad into monads so that
   `ter(R) = 0 < 1 = ter⁺(R)`.

## Main declarations

- `Papers.arxiv_2406_14058.PositiveExplicatedEG.toExplicatedFOL`: translation of a positive
  explicated existential graph into an explicated first-order formula.
- `Papers.arxiv_2406_14058.PositiveExplicatedEG.toExplicatedFOL_isExistentialAndOr`: membership
  of `G.toExplicatedFOL` in the negation-free `∃, ∧, ∨` fragment.
- `Papers.arxiv_2406_14058.PositiveExplicatedEG.toExplicatedFOL_spec`: preservation of
  explication, subtrivalence, triad count, and semantics.
- `Papers.arxiv_2406_14058.general_reducibility_to_triads`: every `n`-ad (`n ≥ 3`) on any domain
  is represented by a subtrivalent explicated formula in the `∃, ∧, ∨` fragment.
- `Papers.arxiv_2406_14058.isGenerallyReducibleTo_three`: unconditional general reducibility
  `IsGenerallyReducibleTo R 3` for `n ≥ 3`.
- `Papers.arxiv_2406_14058.generalTernarity_le_positiveTernarity`: `ter(R) ≤ ter⁺(R)`.
- `Papers.arxiv_2406_14058.generalTernarity_le_two_eq_zero`: `ter(R) = 0` for `n ≤ 2`.
- `Papers.arxiv_2406_14058.le_generalTernarity_of_not_isDisconnectedRelation`: `n - 2 ≤ ter(R)`
  for connected `n`-ads (`n ≥ 3`).
- `Papers.arxiv_2406_14058.generalTernarity_eq_positiveTernarity_of_not_isDisconnectedRelation`:
  `ter(R) = n - 2 ∧ ter(R) = ter⁺(R)` for connected `n`-ads (`n ≥ 3`).
- `Papers.arxiv_2406_14058.generalTernarity_teridentity`: `ter(I_3) = 1` on nontrivial domains.
- `Papers.arxiv_2406_14058.one_le_generalTernarity_pluridentity`: `1 ≤ ter(I_n)` on nontrivial
  domains (`n ≥ 3`).
- `Papers.arxiv_2406_14058.generalTernarity_pluridentity_le`: `ter(I_n) ≤ n - 2` on nontrivial
  domains (`n ≥ 3`).
- `Papers.arxiv_2406_14058.generalTernarity_pluridentity_of_infinite`: `ter(I_n) = n - 2` on
  infinite domains (`n ≥ 3`).
- `Papers.arxiv_2406_14058.generalTernarity_lt_positiveTernarity_cartesian_sum`:
  `ter(R) = 0 ∧ 1 ≤ ter⁺(R) ∧ ter(R) < ter⁺(R)` for non-trivial monadic Cartesian sums.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Unconditional general reducibility to triads (Section 8, line 366):
    `PositiveExplicatedEG.toExplicatedFOL_isExistentialAndOr`, `general_reducibility_to_triads`,
    `isGenerallyReducibleTo_three`.
  - Positive-to-general inclusion (`ter ≤ ter⁺`, Section 9, lines 375–377):
    `PositiveExplicatedEG.toExplicatedFOL`, `PositiveExplicatedEG.toExplicatedFOL_spec`,
    `IsPositivelyReducibleTo.isGenerallyReducibleTo`, `generalTernarity_le_positiveTernarity`,
    `generalTernarity_le_two_eq_zero`.
  - Connected polyad minimality and pluridentity ternarity (Section 9, lines 378–379, 390–392):
    `le_generalTernarity_of_not_isDisconnectedRelation`,
    `generalTernarity_eq_positiveTernarity_of_not_isDisconnectedRelation`,
    `generalTernarity_pluridentity_le`, `generalTernarity_teridentity_le_pluridentity`,
    `generalTernarity_teridentity`, `one_le_generalTernarity_pluridentity`,
    `generalTernarity_pluridentity_of_infinite`,
    `generalTernarity_pluridentity_eq_positiveTernarity_of_infinite`.
  - Monadic Cartesian sum separation (`ter = 0 < 1 = ter⁺`, Section 9, lines 373, 378–379):
    `positiveTernarity_triad_le_one`, `positiveTernarity_triad_eq_one_of_not_isDegenerate`,
    `positiveTernarity_cartesian_sum_eq_one`,
    `generalTernarity_lt_positiveTernarity_cartesian_sum`.
  - Semantic bounds on genuineness (Section 9, lines 380–382, 388):
    `generalTernarity_triad_le_one`, `generalTernarity_triad_eq_zero_iff`,
    `generalTernarity_triad_eq_one_iff`, `genuineness_semantic_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14058

universe u

/-! ### Private combinators for finite conjunctions and iterated existential quantifiers -/

private theorem empty_inj_tc (m : ℕ) : Function.Injective (Fin.elim0 : Fin 0 → Fin m) :=
  fun a ↦ Fin.elim0 a

private theorem singleton_inj_tc {m : ℕ} (u : Fin m) :
    Function.Injective (![u] : Fin 1 → Fin m) :=
  fun a b _ ↦ Subsingleton.elim a b

private theorem pair_inj_tc {m : ℕ} {u₁ u₂ : Fin m} (hne : u₁ ≠ u₂) :
    Function.Injective (![u₁, u₂] : Fin 2 → Fin m) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    (first | rfl | exact False.elim (hne h) | exact False.elim (hne h.symm))

private def trueAtomTC (D : Type u) (m : ℕ) : ExplicatedFOL D m :=
  ExplicatedFOL.atom (fun _ : Fin 0 → D ↦ True) Fin.elim0 (empty_inj_tc m)

private theorem eval_trueAtomTC (D : Type u) (m : ℕ) (env : Fin m → D) :
    (trueAtomTC D m).eval env ↔ True :=
  Iff.rfl

private theorem varOcc_trueAtomTC (D : Type u) (m : ℕ) (v : Fin m) :
    (trueAtomTC D m).varOcc v = 0 := by
  dsimp only [trueAtomTC]
  rw [ExplicatedFOL.varOcc_atom]
  simp

private theorem isBoundExplicated_trueAtomTC (D : Type u) (m : ℕ) :
    (trueAtomTC D m).IsBoundExplicated :=
  trivial

private theorem triadCount_trueAtomTC (D : Type u) (m : ℕ) :
    (trueAtomTC D m).triadCount = 0 :=
  rfl

private def conjMany {D : Type u} {m : ℕ} :
    ∀ (K : ℕ), (Fin K → ExplicatedFOL D m) → ExplicatedFOL D m
  | 0, _ => trueAtomTC D m
  | K + 1, fs => ExplicatedFOL.and (fs 0) (conjMany K (fun i ↦ fs i.succ))

private theorem eval_conjMany {D : Type u} {m : ℕ} :
    ∀ (K : ℕ) (fs : Fin K → ExplicatedFOL D m) (env : Fin m → D),
      (conjMany K fs).eval env ↔ ∀ i : Fin K, (fs i).eval env
  | 0, _, env => by
    dsimp only [conjMany]
    rw [eval_trueAtomTC]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩
  | K + 1, fs, env => by
    dsimp only [conjMany]
    rw [ExplicatedFOL.eval_and, eval_conjMany K (fun i ↦ fs i.succ) env]
    exact ⟨fun ⟨h0, hs⟩ ↦ Fin.cases h0 hs, fun hall ↦ ⟨hall 0, fun i ↦ hall i.succ⟩⟩

private theorem varOcc_conjMany {D : Type u} {m : ℕ} :
    ∀ (K : ℕ) (fs : Fin K → ExplicatedFOL D m) (v : Fin m),
      (conjMany K fs).varOcc v = ∑ i : Fin K, (fs i).varOcc v
  | 0, _, v => by
    dsimp only [conjMany]
    rw [varOcc_trueAtomTC]
    simp
  | K + 1, fs, v => by
    dsimp only [conjMany]
    rw [ExplicatedFOL.varOcc_and, varOcc_conjMany K (fun i ↦ fs i.succ) v]
    exact (Fin.sum_univ_succ (fun i : Fin (K + 1) ↦ (fs i).varOcc v)).symm

private theorem isBoundExplicated_conjMany {D : Type u} {m : ℕ} :
    ∀ (K : ℕ) (fs : Fin K → ExplicatedFOL D m),
      (∀ i : Fin K, (fs i).IsBoundExplicated) → (conjMany K fs).IsBoundExplicated
  | 0, _, _ => isBoundExplicated_trueAtomTC D m
  | K + 1, fs, hall =>
    ⟨hall 0, isBoundExplicated_conjMany K (fun i ↦ fs i.succ) (fun i ↦ hall i.succ)⟩

private theorem maxArity_conjMany_le {D : Type u} {m B : ℕ} :
    ∀ (K : ℕ) (fs : Fin K → ExplicatedFOL D m),
      (∀ i : Fin K, (fs i).maxArity ≤ B) → (conjMany K fs).maxArity ≤ B
  | 0, _, _ => Nat.zero_le B
  | K + 1, fs, hall => by
    dsimp only [conjMany]
    rw [ExplicatedFOL.maxArity_and]
    exact max_le (hall 0) (maxArity_conjMany_le K (fun i ↦ fs i.succ) (fun i ↦ hall i.succ))

private theorem triadCount_conjMany {D : Type u} {m : ℕ} :
    ∀ (K : ℕ) (fs : Fin K → ExplicatedFOL D m),
      (conjMany K fs).triadCount = ∑ i : Fin K, (fs i).triadCount
  | 0, _ => by
    dsimp only [conjMany]
    rw [triadCount_trueAtomTC]
    simp
  | K + 1, fs => by
    dsimp only [conjMany]
    rw [ExplicatedFOL.triadCount_and, triadCount_conjMany K (fun i ↦ fs i.succ)]
    exact (Fin.sum_univ_succ (fun i : Fin (K + 1) ↦ (fs i).triadCount)).symm

private def shiftVar {m : ℕ} : ∀ (M : ℕ), Fin m → Fin (m + M)
  | 0, v => v
  | M + 1, v => (shiftVar M v).succ

private def boundVar {m : ℕ} : ∀ {M : ℕ}, Fin M → Fin (m + M)
  | 0, i => Fin.elim0 i
  | M + 1, i => Fin.cases (0 : Fin ((m + M) + 1)) (fun j : Fin M ↦ (boundVar j).succ) i

private theorem shiftVar_injective {m : ℕ} :
    ∀ (M : ℕ), Function.Injective (shiftVar M : Fin m → Fin (m + M))
  | 0 => Function.injective_id
  | M + 1 => (Fin.succ_injective _).comp (shiftVar_injective M)

private theorem boundVar_injective {m : ℕ} :
    ∀ {M : ℕ}, Function.Injective (boundVar (m := m) (M := M))
  | 0, i, _ => Fin.elim0 i
  | M + 1, i₁, i₂ => by
    refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
    · intro _; rfl
    · intro h
      dsimp only [boundVar] at h
      simp only [Fin.cases_zero, Fin.cases_succ] at h
      exact False.elim ((Fin.succ_ne_zero _) h.symm)
    · intro h
      dsimp only [boundVar] at h
      simp only [Fin.cases_zero, Fin.cases_succ] at h
      exact False.elim ((Fin.succ_ne_zero _) h)
    · intro h
      dsimp only [boundVar] at h
      simp only [Fin.cases_succ, Fin.succ_inj] at h
      exact congrArg Fin.succ (boundVar_injective h)

private theorem shiftVar_ne_boundVar {m : ℕ} :
    ∀ {M : ℕ} (p : Fin m) (i : Fin M), shiftVar M p ≠ boundVar i
  | 0, _, i => Fin.elim0 i
  | M + 1, p, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [shiftVar, boundVar]
      simp only [Fin.cases_zero]
      exact Fin.succ_ne_zero _
    · dsimp only [shiftVar, boundVar]
      simp only [Fin.cases_succ, ne_eq, Fin.succ_inj]
      exact shiftVar_ne_boundVar p j

private def extendEnv {D : Type u} {m : ℕ} :
    ∀ (M : ℕ), (Fin m → D) → (Fin M → D) → (Fin (m + M) → D)
  | 0, env, _ => env
  | M + 1, env, y => Fin.cons (y 0) (extendEnv M env (fun j : Fin M ↦ y j.succ))

private theorem extendEnv_shiftVar {D : Type u} {m : ℕ} :
    ∀ (M : ℕ) (env : Fin m → D) (y : Fin M → D) (p : Fin m),
      extendEnv M env y (shiftVar M p) = env p
  | 0, _, _, _ => rfl
  | M + 1, env, y, p => by
    dsimp only [extendEnv, shiftVar]
    rw [Fin.cons_succ]
    exact extendEnv_shiftVar M env (fun j ↦ y j.succ) p

private theorem extendEnv_boundVar {D : Type u} {m : ℕ} :
    ∀ {M : ℕ} (env : Fin m → D) (y : Fin M → D) (i : Fin M),
      extendEnv M env y (boundVar i) = y i
  | 0, _, _, i => Fin.elim0 i
  | M + 1, env, y, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · dsimp only [extendEnv, boundVar]
      simp only [Fin.cases_succ, Fin.cons_succ]
      exact extendEnv_boundVar env (fun k ↦ y k.succ) j

private def existsMany {D : Type u} {m : ℕ} :
    ∀ (M : ℕ), ExplicatedFOL D (m + M) → ExplicatedFOL D m
  | 0, φ => φ
  | M + 1, φ => existsMany M (ExplicatedFOL.exists_ φ)

private theorem eval_existsMany {D : Type u} {m : ℕ} :
    ∀ (M : ℕ) (φ : ExplicatedFOL D (m + M)) (env : Fin m → D),
      (existsMany M φ).eval env ↔ ∃ y : Fin M → D, φ.eval (extendEnv M env y)
  | 0, φ, env =>
    ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | M + 1, φ, env => by
    dsimp only [existsMany]
    rw [eval_existsMany M (ExplicatedFOL.exists_ φ) env]
    simp only [ExplicatedFOL.eval_exists]
    constructor
    · rintro ⟨y', t, h⟩
      refine ⟨Fin.cons t y', ?_⟩
      dsimp only [extendEnv]
      have htail : (fun j : Fin M ↦ (Fin.cons t y' : Fin (M + 1) → D) j.succ) = y' := by
        ext j; rfl
      rw [Fin.cons_zero, htail]
      exact h
    · rintro ⟨y, h⟩
      exact ⟨fun j ↦ y j.succ, y 0, h⟩

private theorem varOcc_existsMany {D : Type u} {m : ℕ} :
    ∀ (M : ℕ) (φ : ExplicatedFOL D (m + M)) (p : Fin m),
      (existsMany M φ).varOcc p = φ.varOcc (shiftVar M p)
  | 0, _, _ => rfl
  | M + 1, φ, p => by
    dsimp only [existsMany, shiftVar]
    rw [varOcc_existsMany M (ExplicatedFOL.exists_ φ) p, ExplicatedFOL.varOcc_exists]

private theorem isBoundExplicated_existsMany {D : Type u} {m : ℕ} :
    ∀ (M : ℕ) (φ : ExplicatedFOL D (m + M)),
      φ.IsBoundExplicated →
      (∀ i : Fin M, φ.varOcc (boundVar i) ≤ 2) →
      (existsMany M φ).IsBoundExplicated
  | 0, _, hb, _ => hb
  | M + 1, φ, hb, hocc => by
    dsimp only [existsMany]
    refine isBoundExplicated_existsMany M (ExplicatedFOL.exists_ φ) ?_ ?_
    · rw [ExplicatedFOL.isBoundExplicated_exists]
      exact ⟨hocc 0, hb⟩
    · intro j
      rw [ExplicatedFOL.varOcc_exists]
      exact hocc j.succ

private theorem maxArity_existsMany {D : Type u} {m : ℕ} :
    ∀ (M : ℕ) (φ : ExplicatedFOL D (m + M)),
      (existsMany M φ).maxArity = φ.maxArity
  | 0, _ => rfl
  | M + 1, φ => by
    dsimp only [existsMany]
    rw [maxArity_existsMany M (ExplicatedFOL.exists_ φ), ExplicatedFOL.maxArity_exists]

private theorem triadCount_existsMany {D : Type u} {m : ℕ} :
    ∀ (M : ℕ) (φ : ExplicatedFOL D (m + M)),
      (existsMany M φ).triadCount = φ.triadCount
  | 0, _ => rfl
  | M + 1, φ => by
    dsimp only [existsMany]
    rw [triadCount_existsMany M (ExplicatedFOL.exists_ φ), ExplicatedFOL.triadCount_exists]

private theorem isExistentialAndOr_trueAtomTC (D : Type u) (m : ℕ) :
    (trueAtomTC D m).IsExistentialAndOr :=
  ExplicatedFOL.IsExistentialAndOr.atom _ _ _

private theorem isExistentialAndOr_conjMany {D : Type u} {m : ℕ} :
    ∀ (K : ℕ) (fs : Fin K → ExplicatedFOL D m),
      (∀ i : Fin K, (fs i).IsExistentialAndOr) → (conjMany K fs).IsExistentialAndOr
  | 0, _, _ => isExistentialAndOr_trueAtomTC D m
  | K + 1, fs, hall =>
    ExplicatedFOL.IsExistentialAndOr.and (hall 0)
      (isExistentialAndOr_conjMany K (fun i ↦ fs i.succ) (fun i ↦ hall i.succ))

private theorem isExistentialAndOr_existsMany {D : Type u} {m : ℕ} :
    ∀ (M : ℕ) (φ : ExplicatedFOL D (m + M)),
      φ.IsExistentialAndOr → (existsMany M φ).IsExistentialAndOr
  | 0, _, hφ => hφ
  | M + 1, φ, hφ =>
    isExistentialAndOr_existsMany M (ExplicatedFOL.exists_ φ)
      (ExplicatedFOL.IsExistentialAndOr.exists_ hφ)

private theorem sum_le_one_of_subsingleton_support {α : Type*} [Fintype α] (f : α → ℕ)
    (hle : ∀ a, f a ≤ 1) (huniq : ∀ a₁ a₂, f a₁ ≠ 0 → f a₂ ≠ 0 → a₁ = a₂) :
    ∑ a, f a ≤ 1 := by
  classical
  by_cases hex : ∃ a₀, f a₀ ≠ 0
  · obtain ⟨a₀, ha₀⟩ := hex
    have hsum : ∑ a, f a = f a₀ := by
      refine Finset.sum_eq_single a₀ (fun b _ hba ↦ ?_)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ a₀)))
      by_contra hfb
      exact hba (huniq b a₀ hfb ha₀)
    rw [hsum]
    exact hle a₀
  · push Not at hex
    simp [hex]

private theorem card_filter_injective_le_one {α β : Type*} [Fintype α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (y : β) :
    (Finset.univ.filter (fun x : α ↦ g x = y)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have h₁ := (Finset.mem_filter.mp hx₁).2
  have h₂ := (Finset.mem_filter.mp hx₂).2
  exact hg (h₁.trans h₂.symm)

/-! ### Translation from `PositiveExplicatedEG` to `ExplicatedFOL` -/

namespace PositiveExplicatedEG

attribute [local instance] PositiveExplicatedEG.instFintypeV PositiveExplicatedEG.instDecidableEqV
  PositiveExplicatedEG.instFintypeE PositiveExplicatedEG.instDecidableEqE

variable {D : Type u} {n : ℕ}

private noncomputable def edgeFirstPlace (G : PositiveExplicatedEG D n) (e : G.E) :
    Σ v : G.V, Fin (G.arity v) :=
  Classical.choose (G.edge_endpoints e)

private noncomputable def placeVar (G : PositiveExplicatedEG D n)
    (u : Σ v : G.V, Fin (G.arity v)) :
    Fin (n + Fintype.card (G.E × Bool)) :=
  match G.port u with
  | Sum.inl p => shiftVar (Fintype.card (G.E × Bool)) p
  | Sum.inr e =>
    boundVar ((Fintype.equivFin (G.E × Bool)) (e, decide (u ≠ G.edgeFirstPlace e)))

private theorem placeVar_injective (G : PositiveExplicatedEG D n) :
    Function.Injective G.placeVar := by
  intro u₁ u₂ heq
  dsimp only [placeVar] at heq
  cases hp₁ : G.port u₁ with
  | inl p₁ =>
    rw [hp₁] at heq
    cases hp₂ : G.port u₂ with
    | inl p₂ =>
      rw [hp₂] at heq
      dsimp only at heq
      have hp : p₁ = p₂ := shiftVar_injective _ heq
      exact G.port_inj_inl u₁ u₂ p₁ hp₁ (hp ▸ hp₂)
    | inr e₂ =>
      rw [hp₂] at heq
      dsimp only at heq
      exact False.elim (shiftVar_ne_boundVar p₁ _ heq)
  | inr e₁ =>
    rw [hp₁] at heq
    cases hp₂ : G.port u₂ with
    | inl p₂ =>
      rw [hp₂] at heq
      dsimp only at heq
      exact False.elim (shiftVar_ne_boundVar p₂ _ heq.symm)
    | inr e₂ =>
      rw [hp₂] at heq
      dsimp only at heq
      have hpair := (Fintype.equivFin (G.E × Bool)).injective (boundVar_injective heq)
      have he : e₁ = e₂ := congrArg Prod.fst hpair
      subst he
      have hb : decide (u₁ ≠ G.edgeFirstPlace e₁) = decide (u₂ ≠ G.edgeFirstPlace e₁) :=
        congrArg Prod.snd hpair
      set w₁ := G.edgeFirstPlace e₁
      let w₂ := Classical.choose (Classical.choose_spec (G.edge_endpoints e₁))
      have hspec : w₁ ≠ w₂ ∧ ∀ u, G.port u = Sum.inr e₁ ↔ u = w₁ ∨ u = w₂ :=
        Classical.choose_spec (Classical.choose_spec (G.edge_endpoints e₁))
      have hu₁ : u₁ = w₁ ∨ u₁ = w₂ := (hspec.2 u₁).mp hp₁
      have hu₂ : u₂ = w₁ ∨ u₂ = w₂ := (hspec.2 u₂).mp hp₂
      by_cases h1 : u₁ = w₁
      · have h2 : u₂ = w₁ := by
          by_contra hne2
          simp [h1, hne2] at hb
        exact h1.trans h2.symm
      · have h2 : u₂ ≠ w₁ := by
          intro heq2
          simp [h1, heq2] at hb
        exact (hu₁.resolve_left h1).trans (hu₂.resolve_left h2).symm

private theorem vertexArgs_inj (G : PositiveExplicatedEG D n) (v : G.V) :
    Function.Injective (fun j : Fin (G.arity v) ↦ G.placeVar ⟨v, j⟩) := by
  intro j₁ j₂ h
  have hsig : (⟨v, j₁⟩ : Σ w : G.V, Fin (G.arity w)) = ⟨v, j₂⟩ := G.placeVar_injective h
  exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2

private theorem edgeArgs_ne (G : PositiveExplicatedEG D n) (e : G.E) :
    boundVar (m := n) ((Fintype.equivFin (G.E × Bool)) (e, false)) ≠
      boundVar (m := n) ((Fintype.equivFin (G.E × Bool)) (e, true)) := by
  intro h
  have hpair := (Fintype.equivFin (G.E × Bool)).injective (boundVar_injective h)
  cases congrArg Prod.snd hpair

private noncomputable def vertexAtom (G : PositiveExplicatedEG D n) (v : G.V) :
    ExplicatedFOL D (n + Fintype.card (G.E × Bool)) :=
  ExplicatedFOL.atom (G.pred v) (fun j ↦ G.placeVar ⟨v, j⟩) (G.vertexArgs_inj v)

private noncomputable def edgeAtom (G : PositiveExplicatedEG D n) (e : G.E) :
    ExplicatedFOL D (n + Fintype.card (G.E × Bool)) :=
  ExplicatedFOL.atom (pluridentity D 2)
    ![boundVar ((Fintype.equivFin (G.E × Bool)) (e, false)),
      boundVar ((Fintype.equivFin (G.E × Bool)) (e, true))]
    (pair_inj_tc (G.edgeArgs_ne e))

private noncomputable def bodyFOL (G : PositiveExplicatedEG D n) :
    ExplicatedFOL D (n + Fintype.card (G.E × Bool)) :=
  ExplicatedFOL.and
    (conjMany (Fintype.card G.V)
      (fun i ↦ G.vertexAtom ((Fintype.equivFin G.V).symm i)))
    (conjMany (Fintype.card G.E)
      (fun k ↦ G.edgeAtom ((Fintype.equivFin G.E).symm k)))

/-- Translate a positive explicated existential graph `G : PositiveExplicatedEG D n` into an
explicated first-order formula `ExplicatedFOL D n` by splitting each internal bond `e : G.E` into
two distinct half-bond variables linked by binidentity `I_2` and existentially quantifying all
half-bond variables. -/
noncomputable def toExplicatedFOL (G : PositiveExplicatedEG D n) : ExplicatedFOL D n :=
  existsMany (Fintype.card (G.E × Bool)) G.bodyFOL

private theorem varOcc_vertexConj_le_one (G : PositiveExplicatedEG D n)
    (w : Fin (n + Fintype.card (G.E × Bool))) :
    (conjMany (Fintype.card G.V)
      (fun i ↦ G.vertexAtom ((Fintype.equivFin G.V).symm i))).varOcc w ≤ 1 := by
  rw [varOcc_conjMany]
  refine sum_le_one_of_subsingleton_support _ (fun i ↦ ?_) (fun i₁ i₂ h₁ h₂ ↦ ?_)
  · dsimp only [vertexAtom]
    rw [ExplicatedFOL.varOcc_atom]
    exact card_filter_injective_le_one (G.vertexArgs_inj _) w
  · dsimp only [vertexAtom] at h₁ h₂
    rw [ExplicatedFOL.varOcc_atom] at h₁ h₂
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h₁)
    obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h₂)
    have hw₁ := (Finset.mem_filter.mp hj₁).2
    have hw₂ := (Finset.mem_filter.mp hj₂).2
    have hsig := G.placeVar_injective (hw₁.trans hw₂.symm)
    exact (Fintype.equivFin G.V).symm.injective (congrArg Sigma.fst hsig)

private theorem varOcc_edgeConj_shiftVar (G : PositiveExplicatedEG D n) (p : Fin n) :
    (conjMany (Fintype.card G.E)
      (fun k ↦ G.edgeAtom ((Fintype.equivFin G.E).symm k))).varOcc
        (shiftVar (Fintype.card (G.E × Bool)) p) = 0 := by
  rw [varOcc_conjMany]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  dsimp only [edgeAtom]
  rw [ExplicatedFOL.varOcc_atom, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  fin_cases j
  · exact (shiftVar_ne_boundVar p _).symm
  · exact (shiftVar_ne_boundVar p _).symm

private theorem varOcc_edgeConj_boundVar_le_one (G : PositiveExplicatedEG D n)
    (idx : Fin (Fintype.card (G.E × Bool))) :
    (conjMany (Fintype.card G.E)
      (fun k ↦ G.edgeAtom ((Fintype.equivFin G.E).symm k))).varOcc (boundVar idx) ≤ 1 := by
  rw [varOcc_conjMany]
  refine sum_le_one_of_subsingleton_support _ (fun k ↦ ?_) (fun k₁ k₂ h₁ h₂ ↦ ?_)
  · dsimp only [edgeAtom]
    rw [ExplicatedFOL.varOcc_atom]
    exact card_filter_injective_le_one (pair_inj_tc (G.edgeArgs_ne _)) (boundVar idx)
  · dsimp only [edgeAtom] at h₁ h₂
    rw [ExplicatedFOL.varOcc_atom] at h₁ h₂
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h₁)
    obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h₂)
    have hw₁ := (Finset.mem_filter.mp hj₁).2
    have hw₂ := (Finset.mem_filter.mp hj₂).2
    have he₁ : (Fintype.equivFin G.E).symm k₁ = ((Fintype.equivFin (G.E × Bool)).symm idx).1 := by
      fin_cases j₁ <;>
        (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw₁
         have hidx := boundVar_injective hw₁
         have hp := congrArg (Fintype.equivFin (G.E × Bool)).symm hidx
         rw [Equiv.symm_apply_apply] at hp
         exact congrArg Prod.fst hp)
    have he₂ : (Fintype.equivFin G.E).symm k₂ = ((Fintype.equivFin (G.E × Bool)).symm idx).1 := by
      fin_cases j₂ <;>
        (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw₂
         have hidx := boundVar_injective hw₂
         have hp := congrArg (Fintype.equivFin (G.E × Bool)).symm hidx
         rw [Equiv.symm_apply_apply] at hp
         exact congrArg Prod.fst hp)
    exact (Fintype.equivFin G.E).symm.injective (he₁.trans he₂.symm)

/-- The translated formula `G.toExplicatedFOL` satisfies syntactic explication. -/
theorem toExplicatedFOL_isExplicated (G : PositiveExplicatedEG D n) :
    G.toExplicatedFOL.IsExplicated := by
  refine ⟨?_, ?_⟩
  · dsimp only [toExplicatedFOL]
    refine isBoundExplicated_existsMany _ G.bodyFOL ?_ (fun idx ↦ ?_)
    · dsimp only [bodyFOL]
      rw [ExplicatedFOL.isBoundExplicated_and]
      exact ⟨isBoundExplicated_conjMany _ _ (fun _ ↦ ExplicatedFOL.isBoundExplicated_atom _ _ _),
        isBoundExplicated_conjMany _ _ (fun _ ↦ ExplicatedFOL.isBoundExplicated_atom _ _ _)⟩
    · dsimp only [bodyFOL]
      rw [ExplicatedFOL.varOcc_and]
      have hV := G.varOcc_vertexConj_le_one (boundVar idx)
      have hE := G.varOcc_edgeConj_boundVar_le_one idx
      omega
  · intro p
    dsimp only [toExplicatedFOL]
    rw [varOcc_existsMany]
    dsimp only [bodyFOL]
    rw [ExplicatedFOL.varOcc_and, G.varOcc_edgeConj_shiftVar p]
    have hV := G.varOcc_vertexConj_le_one (shiftVar (Fintype.card (G.E × Bool)) p)
    omega

/-- If every vertex of `G` has arity at most `k` (`2 ≤ k`), then `G.toExplicatedFOL` has maximum
atomic arity at most `k`. -/
theorem toExplicatedFOL_maxArity_le (G : PositiveExplicatedEG D n) {k : ℕ} (hk : 2 ≤ k)
    (harity : ∀ v : G.V, G.arity v ≤ k) :
    G.toExplicatedFOL.maxArity ≤ k := by
  dsimp only [toExplicatedFOL]
  rw [maxArity_existsMany]
  dsimp only [bodyFOL]
  rw [ExplicatedFOL.maxArity_and]
  refine max_le (maxArity_conjMany_le _ _ fun i ↦ ?_) (maxArity_conjMany_le _ _ fun j ↦ ?_)
  · dsimp only [vertexAtom]
    rw [ExplicatedFOL.maxArity_atom]
    exact harity _
  · dsimp only [edgeAtom]
    rw [ExplicatedFOL.maxArity_atom]
    exact hk

/-- Subtrivalence of `G` implies subtrivalence of `G.toExplicatedFOL`. -/
theorem toExplicatedFOL_isSubtrivalent (G : PositiveExplicatedEG D n)
    (hsub : G.IsSubtrivalent) :
    G.toExplicatedFOL.IsSubtrivalent := by
  rw [PositiveExplicatedEG.isSubtrivalent_def] at hsub
  rw [ExplicatedFOL.isSubtrivalent_def]
  exact G.toExplicatedFOL_maxArity_le (by decide : 2 ≤ 3) hsub

/-- The triad count of `G.toExplicatedFOL` equals `G.ternarity`. -/
theorem toExplicatedFOL_triadCount (G : PositiveExplicatedEG D n) :
    G.toExplicatedFOL.triadCount = G.ternarity := by
  dsimp only [toExplicatedFOL]
  rw [triadCount_existsMany]
  dsimp only [bodyFOL]
  rw [ExplicatedFOL.triadCount_and, triadCount_conjMany, triadCount_conjMany]
  have hE0 : ∑ k : Fin (Fintype.card G.E),
      (G.edgeAtom ((Fintype.equivFin G.E).symm k)).triadCount = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [edgeAtom]
    rw [ExplicatedFOL.triadCount_atom]
    decide
  rw [hE0, Nat.add_zero]
  have hV : ∑ i : Fin (Fintype.card G.V),
      (G.vertexAtom ((Fintype.equivFin G.V).symm i)).triadCount =
      ∑ v : G.V, (if G.arity v = 3 then 1 else 0) := by
    refine Fintype.sum_equiv (Fintype.equivFin G.V).symm
      (fun i ↦ (G.vertexAtom ((Fintype.equivFin G.V).symm i)).triadCount)
      (fun v ↦ if G.arity v = 3 then 1 else 0)
      (fun i ↦ ?_)
    dsimp only [vertexAtom]
    rw [ExplicatedFOL.triadCount_atom]
  rw [hV, ← Finset.card_filter, PositiveExplicatedEG.ternarity_def]

/-- Semantic evaluation of `G.toExplicatedFOL` agrees with `G.eval`. -/
theorem toExplicatedFOL_eval (G : PositiveExplicatedEG D n) :
    G.toExplicatedFOL.eval = G.eval := by
  ext x
  rw [PositiveExplicatedEG.eval_def]
  dsimp only [toExplicatedFOL]
  rw [eval_existsMany]
  dsimp only [bodyFOL]
  simp only [ExplicatedFOL.eval_and, eval_conjMany]
  let eEB := Fintype.equivFin (G.E × Bool)
  let eV := Fintype.equivFin G.V
  let eE := Fintype.equivFin G.E
  constructor
  · rintro ⟨yFin, hV, hE⟩
    let y : G.E → D := fun e ↦ yFin (eEB (e, false))
    have hEeq : ∀ e : G.E, yFin (eEB (e, false)) = yFin (eEB (e, true)) := by
      intro e
      have hk := hE (eE e)
      dsimp only [edgeAtom] at hk
      rw [ExplicatedFOL.eval_atom, Equiv.symm_apply_apply] at hk
      have hvec : (fun i : Fin 2 ↦
          extendEnv (Fintype.card (G.E × Bool)) x yFin
            (![boundVar (eEB (e, false)), boundVar (eEB (e, true))] i)) =
          ![yFin (eEB (e, false)), yFin (eEB (e, true))] := by
        ext i
        fin_cases i <;> simp [extendEnv_boundVar]
      rw [hvec, pluridentity_two_iff] at hk
      exact hk
    refine ⟨y, fun v ↦ ?_⟩
    have hv := hV (eV v)
    dsimp only [vertexAtom] at hv
    rw [ExplicatedFOL.eval_atom, Equiv.symm_apply_apply] at hv
    convert hv using 1
    ext j
    dsimp only [placeVar]
    cases hp : G.port ⟨v, j⟩ with
    | inl p =>
      simp [extendEnv_shiftVar]
    | inr e =>
      dsimp only [Sum.elim_inr]
      rw [extendEnv_boundVar]
      cases decide ((⟨v, j⟩ : Σ w : G.V, Fin (G.arity w)) ≠ G.edgeFirstPlace e) with
      | false => rfl
      | true => exact hEeq e
  · rintro ⟨y, hy⟩
    let yFin : Fin (Fintype.card (G.E × Bool)) → D := fun idx ↦ y (eEB.symm idx).1
    refine ⟨yFin, fun i ↦ ?_, fun k ↦ ?_⟩
    · let v := eV.symm i
      dsimp only [vertexAtom]
      rw [ExplicatedFOL.eval_atom]
      convert hy v using 1
      ext j
      dsimp only [placeVar]
      cases hp : G.port ⟨v, j⟩ with
      | inl p =>
        simp [extendEnv_shiftVar]
      | inr e =>
        dsimp only [Sum.elim_inr]
        rw [extendEnv_boundVar]
        simp [yFin, eEB]
    · let e := eE.symm k
      dsimp only [edgeAtom]
      rw [ExplicatedFOL.eval_atom]
      have hvec : (fun i : Fin 2 ↦
          extendEnv (Fintype.card (G.E × Bool)) x yFin
            (![boundVar (eEB (e, false)), boundVar (eEB (e, true))] i)) =
          ![y e, y e] := by
        ext i
        fin_cases i <;> simp [extendEnv_boundVar, yFin, eEB]
      rw [hvec, pluridentity_two_iff]

/-- The translated formula `G.toExplicatedFOL` belongs to the negation-free `∃, ∧, ∨` fragment
(`ExplicatedFOL.IsExistentialAndOr`). -/
theorem toExplicatedFOL_isExistentialAndOr (G : PositiveExplicatedEG D n) :
    G.toExplicatedFOL.IsExistentialAndOr :=
  isExistentialAndOr_existsMany _ G.bodyFOL
    (ExplicatedFOL.IsExistentialAndOr.and
      (isExistentialAndOr_conjMany _ _ (fun _ ↦ ExplicatedFOL.IsExistentialAndOr.atom _ _ _))
      (isExistentialAndOr_conjMany _ _ (fun _ ↦ ExplicatedFOL.IsExistentialAndOr.atom _ _ _)))

/-- Complete specification of `PositiveExplicatedEG.toExplicatedFOL`: the translated formula is
explicated, preserves subtrivalence, has `triadCount = G.ternarity`, and evaluates to `G.eval`. -/
theorem toExplicatedFOL_spec (G : PositiveExplicatedEG D n) :
    G.toExplicatedFOL.IsExplicated ∧
    (G.IsSubtrivalent → G.toExplicatedFOL.IsSubtrivalent) ∧
    G.toExplicatedFOL.triadCount = G.ternarity ∧
    G.toExplicatedFOL.eval = G.eval :=
  ⟨G.toExplicatedFOL_isExplicated, G.toExplicatedFOL_isSubtrivalent,
    G.toExplicatedFOL_triadCount, G.toExplicatedFOL_eval⟩

end PositiveExplicatedEG

/-- Positive reducibility to predicates of arity at most `k` (`2 ≤ k`) implies general
reducibility to predicates of arity at most `k`. -/
theorem IsPositivelyReducibleTo.isGenerallyReducibleTo {D : Type u} {k n : ℕ} {R : Relation D n}
    (hk : 2 ≤ k) (hpos : IsPositivelyReducibleTo k R) :
    IsGenerallyReducibleTo R k := by
  obtain ⟨G, harity, rfl⟩ := hpos
  exact ⟨G.toExplicatedFOL, G.toExplicatedFOL_isExplicated,
    G.toExplicatedFOL_maxArity_le hk harity, G.toExplicatedFOL_eval⟩

/-! ### Unconditional general reducibility to triads -/

/-- **Unconditional general reducibility to triads**: every `n`-ary relation (`3 ≤ n`) on any
domain `D` (finite or infinite) is represented by a subtrivalent explicated first-order formula in
the negation-free `∃, ∧, ∨` fragment (`ExplicatedFOL.IsExistentialAndOr`). -/
theorem general_reducibility_to_triads {D : Type u} {n : ℕ} (hn : 3 ≤ n) (R : Relation D n) :
    ∃ φ : ExplicatedFOL D n,
      φ.IsExplicated ∧ φ.IsExistentialAndOr ∧ φ.IsSubtrivalent ∧ φ.eval = R := by
  classical
  rcases finite_or_infinite D with _ | _
  · cases nonempty_fintype D
    obtain ⟨φ, hexp, heao, hmax, heval⟩ :=
      exists_existentialAndOr_of_finset (R := R) hn (Finset.univ.filter R) (fun x ↦ by simp)
    exact ⟨φ, hexp, heao, φ.isSubtrivalent_iff.mpr hmax, heval⟩
  · obtain ⟨G, hsub, heval⟩ :=
      exists_subtrivalent_eg_of_isSmallRelation hn (IsSmallRelation.of_infinite R)
    obtain ⟨hexpF, hsubF, _, hevalF⟩ := G.toExplicatedFOL_spec
    exact ⟨G.toExplicatedFOL, hexpF, G.toExplicatedFOL_isExistentialAndOr,
      hsubF hsub, hevalF.trans heval⟩

/-- Every `n`-ary relation (`3 ≤ n`) on any domain `D` (finite or infinite) is generally reducible
to predicates of arity at most `3`. -/
theorem isGenerallyReducibleTo_three {D : Type u} {n : ℕ} (hn : 3 ≤ n) (R : Relation D n) :
    IsGenerallyReducibleTo R 3 := by
  obtain ⟨φ, hexp, _, hsub, heval⟩ := general_reducibility_to_triads hn R
  exact ⟨φ, hexp, φ.isSubtrivalent_iff.mp hsub, heval⟩

private theorem exists_subtrivalent_explicatedFOL {D : Type u} {n : ℕ} (R : Relation D n) :
    ∃ φ : ExplicatedFOL D n, φ.IsExplicated ∧ φ.IsSubtrivalent ∧ φ.eval = R := by
  by_cases hn : 3 ≤ n
  · obtain ⟨φ, hexp, _, hsub, heval⟩ := general_reducibility_to_triads hn R
    exact ⟨φ, hexp, hsub, heval⟩
  · refine ⟨ExplicatedFOL.atom R id Function.injective_id,
      ⟨ExplicatedFOL.isBoundExplicated_atom R id Function.injective_id, fun v ↦ ?_⟩, ?_, rfl⟩
    · rw [ExplicatedFOL.varOcc_atom]
      exact card_filter_injective_le_one Function.injective_id v
    · rw [ExplicatedFOL.isSubtrivalent_iff, ExplicatedFOL.maxArity_atom]
      omega

/-! ### General vs. positive ternarity comparison and low-arity vanishing -/

/-- Whenever `R` admits at least one subtrivalent positive explicated existential graph, its
general ternarity is bounded above by its positive ternarity (`ter(R) ≤ ter⁺(R)`). -/
theorem generalTernarity_le_positiveTernarity {D : Type u} {n : ℕ} {R : Relation D n}
    (hred : ∃ G : PositiveExplicatedEG D n, G.IsSubtrivalent ∧ G.eval = R) :
    generalTernarity R ≤ positiveTernarity R := by
  rw [generalTernarity_def, positiveTernarity_def]
  obtain ⟨G₀, hsub₀, heval₀⟩ := hred
  refine le_csInf ⟨G₀.ternarity, G₀, hsub₀, heval₀, rfl⟩ ?_
  rintro t ⟨G, hsub, rfl, rfl⟩
  obtain ⟨hexp, hsubF, htriad, heval⟩ := G.toExplicatedFOL_spec
  exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    ⟨G.toExplicatedFOL, hexp, hsubF hsub, heval, htriad⟩

/-- Every relation of adicity `n ≤ 2` (nullary, monad, or dyad) has general ternarity `0`. -/
theorem generalTernarity_le_two_eq_zero {D : Type u} {n : ℕ} (hn : n ≤ 2) (R : Relation D n) :
    generalTernarity R = 0 := by
  rw [generalTernarity_def]
  refine le_antisymm ?_ (Nat.zero_le _)
  refine csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ?_
  refine ⟨ExplicatedFOL.atom R id Function.injective_id, ⟨?_, ?_⟩, ?_, rfl, ?_⟩
  · exact ExplicatedFOL.isBoundExplicated_atom R id Function.injective_id
  · intro v
    rw [ExplicatedFOL.varOcc_atom]
    exact card_filter_injective_le_one Function.injective_id v
  · rw [ExplicatedFOL.isSubtrivalent_def, ExplicatedFOL.maxArity_atom]
    omega
  · rw [ExplicatedFOL.triadCount_atom]
    split_ifs with h3 <;> omega

/-! ### Triad ternarity bounds and semantic hierarchy of genuineness -/

private def singleTriadEG {D : Type u} (R : Relation D 3) : PositiveExplicatedEG D 3 where
  V := Unit
  arity := fun _ ↦ 3
  pred := fun _ ↦ R
  E := Empty
  port := fun u ↦ Sum.inl u.2
  port_inj_inl := by
    rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ p h₁ h₂
    simp only [Sum.inl.injEq] at h₁ h₂
    rw [h₁, h₂]
  edge_endpoints := fun e ↦ Empty.elim e

private theorem singleTriadEG_spec {D : Type u} (R : Relation D 3) :
    (singleTriadEG R).IsSubtrivalent ∧
    (singleTriadEG R).ternarity = 1 ∧
    (singleTriadEG R).eval = R := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PositiveExplicatedEG.isSubtrivalent_def]
    intro _
    exact le_refl 3
  · rw [PositiveExplicatedEG.ternarity_def]
    rfl
  · ext x
    rw [PositiveExplicatedEG.eval_def]
    exact ⟨fun ⟨_, h⟩ ↦ h (), fun h ↦ ⟨Empty.elim, fun _ ↦ h⟩⟩

/-- Every triad `R : Relation D 3` (even on a finite domain where `R` is large) is represented by
its single predicate letter and therefore satisfies `ter⁺(R) ≤ 1`. -/
theorem positiveTernarity_triad_le_one {D : Type u} (R : Relation D 3) :
    positiveTernarity R ≤ 1 := by
  obtain ⟨hsub, htern, heval⟩ := singleTriadEG_spec R
  rw [positiveTernarity_def, ← htern]
  exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨singleTriadEG R, hsub, heval, rfl⟩

/-- Every multiplicatively non-degenerate triad `R : Relation D 3` (without any smallness
restriction) has positive ternarity `ter⁺(R) = 1`. -/
theorem positiveTernarity_triad_eq_one_of_not_isDegenerate {D : Type u} {R : Relation D 3}
    (hnd : ¬ IsDegenerate R) :
    positiveTernarity R = 1 := by
  obtain ⟨hsub, _, heval⟩ := singleTriadEG_spec R
  exact le_antisymm (positiveTernarity_triad_le_one R)
    (le_positiveTernarity_of_not_isDegenerate (le_refl 3) hnd ⟨singleTriadEG R, hsub, heval⟩)

/-- Every triad `R : Relation D 3` satisfies `ter(R) ≤ 1`. -/
theorem generalTernarity_triad_le_one {D : Type u} (R : Relation D 3) :
    generalTernarity R ≤ 1 := by
  obtain ⟨hsub, _, heval⟩ := singleTriadEG_spec R
  exact (generalTernarity_le_positiveTernarity ⟨singleTriadEG R, hsub, heval⟩).trans
    (positiveTernarity_triad_le_one R)

private theorem isSubtrivalent_and_triadCount_eq_zero_iff {D : Type u} {m : ℕ}
    (φ : ExplicatedFOL D m) :
    φ.IsSubtrivalent ∧ φ.triadCount = 0 ↔ φ.maxArity ≤ 2 := by
  rw [ExplicatedFOL.isSubtrivalent_def]
  induction φ with
  | @atom _ k P args hinj =>
    rw [ExplicatedFOL.maxArity_atom, ExplicatedFOL.triadCount_atom]
    by_cases hk : k = 3
    · simp [hk]
    · simp [hk]; omega
  | not ψ ih =>
    rw [ExplicatedFOL.maxArity_not, ExplicatedFOL.triadCount_not]
    exact ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [ExplicatedFOL.maxArity_and, ExplicatedFOL.triadCount_and, max_le_iff, max_le_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsum⟩
      exact ⟨ih₁.mp ⟨h1, by omega⟩, ih₂.mp ⟨h2, by omega⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨hs1, ht1⟩ := ih₁.mpr h1
      obtain ⟨hs2, ht2⟩ := ih₂.mpr h2
      exact ⟨⟨hs1, hs2⟩, by omega⟩
  | exists_ ψ ih =>
    rw [ExplicatedFOL.maxArity_exists, ExplicatedFOL.triadCount_exists]
    exact ih

/-- A triad `R : Relation D 3` has general ternarity `0` if and only if it is generally reducible
to monads and dyads. -/
theorem generalTernarity_triad_eq_zero_iff {D : Type u} {R : Relation D 3} :
    generalTernarity R = 0 ↔ IsGenerallyReducibleTo R 2 := by
  constructor
  · intro h0
    obtain ⟨hsubG, _, hevalG⟩ := singleTriadEG_spec R
    obtain ⟨hexp₀, hsub₀, _, heval₀⟩ := (singleTriadEG R).toExplicatedFOL_spec
    let S : Set ℕ := {t : ℕ | ∃ φ : ExplicatedFOL D 3,
      φ.IsExplicated ∧ φ.IsSubtrivalent ∧ φ.eval = R ∧ φ.triadCount = t}
    have hne : S.Nonempty :=
      ⟨(singleTriadEG R).toExplicatedFOL.triadCount, (singleTriadEG R).toExplicatedFOL,
        hexp₀, hsub₀ hsubG, heval₀.trans hevalG, rfl⟩
    have hmem : sInf S ∈ S := Nat.sInf_mem hne
    rw [← generalTernarity_def, h0] at hmem
    obtain ⟨φ, hexp, hsub, heval, htriad⟩ := hmem
    exact ⟨φ, hexp, (isSubtrivalent_and_triadCount_eq_zero_iff φ).mp ⟨hsub, htriad⟩, heval⟩
  · rintro ⟨φ, hexp, hmax, heval⟩
    obtain ⟨hsub, htriad⟩ := (isSubtrivalent_and_triadCount_eq_zero_iff φ).mpr hmax
    rw [generalTernarity_def]
    refine le_antisymm ?_ (Nat.zero_le _)
    exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨φ, hexp, hsub, heval, htriad⟩

/-- A triad `R : Relation D 3` has general ternarity `1` if and only if it is genuine (not
generally reducible to monads and dyads). -/
theorem generalTernarity_triad_eq_one_iff {D : Type u} {R : Relation D 3} :
    generalTernarity R = 1 ↔ ¬ IsGenerallyReducibleTo R 2 := by
  have hle : generalTernarity R ≤ 1 := generalTernarity_triad_le_one R
  rw [← generalTernarity_triad_eq_zero_iff]
  omega

/-- Connectedness and multiplicative non-degeneracy bound triad genuineness from below and above:
every connected triad is genuine, and every genuine triad is multiplicatively non-degenerate. -/
theorem genuineness_semantic_bounds {D : Type u} (R : Relation D 3) :
    (¬ IsDisconnectedRelation R → ¬ IsGenerallyReducibleTo R 2) ∧
    (¬ IsGenerallyReducibleTo R 2 → ¬ IsDegenerate R) := by
  refine ⟨fun hconn hred ↦ hconn (general_irreducibility_triad (le_refl 3) hred),
    fun hgen hdeg ↦ hgen ?_⟩
  have hpos : IsPositivelyReducibleTo 2 R :=
    (triad_positively_reducible_iff_isDegenerate R).mpr hdeg
  exact hpos.isGenerallyReducibleTo (le_refl 2)

/-! ### Connected-relation lower bound and equality `ter(R) = ter⁺(R) = n - 2` -/

/-- For any connected `n`-ary relation (`3 ≤ n`, `¬ IsDisconnectedRelation R`), every subtrivalent
explicated first-order representation requires at least `n - 2` triads, so its general ternarity is
at least `n - 2`. -/
theorem le_generalTernarity_of_not_isDisconnectedRelation {D : Type u} {n : ℕ} {R : Relation D n}
    (hn : 3 ≤ n) (hconn : ¬ IsDisconnectedRelation R) :
    n - 2 ≤ generalTernarity R := by
  rw [generalTernarity_def]
  obtain ⟨φ₀, hexp₀, hsub₀, heval₀⟩ := exists_subtrivalent_explicatedFOL R
  refine le_csInf ⟨φ₀.triadCount, φ₀, hexp₀, hsub₀, heval₀, rfl⟩ ?_
  rintro t ⟨φ, hexp, hsub, rfl, rfl⟩
  exact φ.le_triadCount_of_not_isDisconnectedRelation hn hexp hsub hconn

/-- For any connected `n`-ary relation (`3 ≤ n`, `¬ IsDisconnectedRelation R`), the underlying
domain `D` is necessarily infinite (hence `R` is small) and hypostatic abstraction is generally
minimal: both `ter(R)` and `ter⁺(R)` equal `n - 2`. -/
theorem generalTernarity_eq_positiveTernarity_of_not_isDisconnectedRelation
    {D : Type u} {n : ℕ} {R : Relation D n}
    (hn : 3 ≤ n) (hconn : ¬ IsDisconnectedRelation R) :
    generalTernarity R = n - 2 ∧ generalTernarity R = positiveTernarity R := by
  have : Infinite D := infinite_of_not_isDisconnectedRelation (by omega) hconn
  have hsmall : IsSmallRelation R := IsSmallRelation.of_infinite R
  have hnd : ¬ IsDegenerate R := fun hdeg ↦ hconn hdeg.isDisconnectedRelation
  have hpos_eq : positiveTernarity R = n - 2 := positiveTernarity_eq_sub_two hn hsmall hnd
  have heg : ∃ G : PositiveExplicatedEG D n, G.IsSubtrivalent ∧ G.eval = R :=
    exists_subtrivalent_eg_of_isSmallRelation hn hsmall
  have hle : generalTernarity R ≤ n - 2 :=
    (generalTernarity_le_positiveTernarity heg).trans_eq hpos_eq
  have hge : n - 2 ≤ generalTernarity R :=
    le_generalTernarity_of_not_isDisconnectedRelation hn hconn
  have hgen_eq : generalTernarity R = n - 2 := le_antisymm hle hge
  exact ⟨hgen_eq, hgen_eq.trans hpos_eq.symm⟩

/-! ### Pluridentity ternarity bounds on general and infinite domains -/

/-- On any domain `D` with at least two distinct elements, the `n`-adic pluridentity (`3 ≤ n`) is
small and satisfies `ter(I_n) ≤ n - 2`. -/
theorem generalTernarity_pluridentity_le {D : Type u} [Nontrivial D] {n : ℕ} (hn : 3 ≤ n) :
    generalTernarity (pluridentity D n) ≤ n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have heg : ∃ G : PositiveExplicatedEG D (m + 1),
      G.IsSubtrivalent ∧ G.eval = pluridentity D (m + 1) :=
    exists_subtrivalent_eg_of_isSmallRelation hn (isSmallRelation_pluridentity D m)
  exact (generalTernarity_le_positiveTernarity heg).trans_eq (positiveTernarity_pluridentity hn)

private theorem exists_subtrivalent_fol_pluridentity {D : Type u} {n : ℕ} (hn : 3 ≤ n) :
    ∃ φ : ExplicatedFOL D n, φ.IsExplicated ∧ φ.IsSubtrivalent ∧ φ.eval = pluridentity D n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨G, hsub, heval⟩ :=
    exists_subtrivalent_eg_of_isSmallRelation hn (isSmallRelation_pluridentity D m)
  obtain ⟨hexpF, hsubF, _, hevalF⟩ := G.toExplicatedFOL_spec
  exact ⟨G.toExplicatedFOL, hexpF, hsubF hsub, hevalF.trans heval⟩

private theorem generalTernarity_pluridentity_step {D : Type u} (m : ℕ) (hm : 2 ≤ m) :
    generalTernarity (pluridentity D (m + 1)) ≤ generalTernarity (pluridentity D (m + 2)) := by
  rw [generalTernarity_def, generalTernarity_def]
  obtain ⟨φ₀, hexp₀, hsub₀, heval₀⟩ :=
    exists_subtrivalent_fol_pluridentity (D := D) (n := m + 2) (by omega)
  refine le_csInf ⟨φ₀.triadCount, φ₀, hexp₀, hsub₀, heval₀, rfl⟩ ?_
  rintro t ⟨φ, ⟨hb, hfree⟩, hsub, heval, rfl⟩
  refine csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨ExplicatedFOL.exists_ φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [ExplicatedFOL.isBoundExplicated_exists]
    exact ⟨(hfree 0).trans (by decide : 1 ≤ 2), hb⟩
  · intro v
    rw [ExplicatedFOL.varOcc_exists]
    exact hfree v.succ
  · rw [ExplicatedFOL.isSubtrivalent_def] at hsub ⊢
    rw [ExplicatedFOL.maxArity_exists]
    exact hsub
  · ext x
    rw [ExplicatedFOL.eval_exists, heval]
    exact exists_pluridentity_succ m x
  · exact ExplicatedFOL.triadCount_exists φ

/-- Bonding `n - 3` loose ends of `I_n` (`3 ≤ n`) yields `I_3` without adding triads, so
`ter(I_3) ≤ ter(I_n)` on every domain `D`. -/
theorem generalTernarity_teridentity_le_pluridentity (D : Type u) {n : ℕ} (hn : 3 ≤ n) :
    generalTernarity (pluridentity D 3) ≤ generalTernarity (pluridentity D n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have hstep := generalTernarity_pluridentity_step (D := D) (k + 2) (by omega)
    exact (ih (by omega)).trans hstep

/-- On any domain `D` with at least two distinct elements, teridentity `I_3` is genuine and
therefore has general ternarity `ter(I_3) = 1`. -/
theorem generalTernarity_teridentity (D : Type u) [Nontrivial D] :
    generalTernarity (pluridentity D 3) = 1 :=
  generalTernarity_triad_eq_one_iff.mpr (not_isGenerallyReducibleTo_two_teridentity D)

/-- On any domain `D` with at least two distinct elements, every pluridentity `I_n` (`3 ≤ n`) has
general ternarity at least `1`. -/
theorem one_le_generalTernarity_pluridentity {D : Type u} [Nontrivial D]
    {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ generalTernarity (pluridentity D n) := by
  rw [← generalTernarity_teridentity D]
  exact generalTernarity_teridentity_le_pluridentity D hn

/-- On any infinite domain `D`, every pluridentity `I_n` (`3 ≤ n`) is connected, so its general
ternarity is `n - 2` (matching its positive ternarity). -/
theorem generalTernarity_pluridentity_of_infinite {D : Type u} [Infinite D] {n : ℕ}
    (hn : 3 ≤ n) :
    generalTernarity (pluridentity D n) = n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (generalTernarity_eq_positiveTernarity_of_not_isDisconnectedRelation hn
    (not_isDisconnectedRelation_pluridentity_of_infinite (m + 1))).1

/-- On any infinite domain `D`, general and positive ternarity coincide on every pluridentity
`I_n` (`3 ≤ n`). -/
theorem generalTernarity_pluridentity_eq_positiveTernarity_of_infinite {D : Type u} [Infinite D]
    {n : ℕ} (hn : 3 ≤ n) :
    generalTernarity (pluridentity D n) = positiveTernarity (pluridentity D n) := by
  rw [generalTernarity_pluridentity_of_infinite hn, positiveTernarity_pluridentity hn]

/-! ### Strict separation `ter(R) < ter⁺(R)` on monadic Cartesian sums -/

private theorem varOcc_singleton_atom {D : Type u} {m : ℕ} (M : Relation D 1) (p v : Fin m) :
    (ExplicatedFOL.atom M ![p] (singleton_inj_tc p)).varOcc v = if p = v then 1 else 0 := by
  rw [ExplicatedFOL.varOcc_atom]
  split_ifs with hpv
  · subst hpv
    have hf : (Finset.univ.filter (fun i : Fin 1 ↦ (![p] : Fin 1 → Fin m) i = p)) = {0} := by
      ext i
      fin_cases i
      simp
    rw [hf, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i
    simpa using hpv

/-- Any Cartesian sum `R(x, y, z) ↔ P(x) ∨ Q(y) ∨ S(z)` of three satisfiable and falsifiable
monads `P, Q, S : Relation D 1` is multiplicatively non-degenerate and therefore has positive
ternarity `ter⁺(R) = 1`. -/
theorem positiveTernarity_cartesian_sum_eq_one {D : Type u} {P Q S : Relation D 1}
    (hPsat : ∃ a : D, P ![a]) (hPfals : ∃ a : D, ¬ P ![a])
    (hQsat : ∃ b : D, Q ![b]) (hQfals : ∃ b : D, ¬ Q ![b])
    (hSsat : ∃ c : D, S ![c]) (hSfals : ∃ c : D, ¬ S ![c]) :
    positiveTernarity (fun x : Fin 3 → D ↦ P ![x 0] ∨ Q ![x 1] ∨ S ![x 2]) = 1 := by
  obtain ⟨a, ha⟩ := hPsat
  obtain ⟨b, hb⟩ := hQsat
  obtain ⟨c, hc⟩ := hSsat
  have hnd_neg : ¬ IsDegenerate
      (fun x : Fin 3 → D ↦ ¬ ((¬ P ![x 0]) ∧ (¬ Q ![x 1]) ∧ (¬ S ![x 2]))) :=
    not_isDegenerate_not_and_monads
      (P := fun d ↦ ¬ P ![d]) (Q := fun d ↦ ¬ Q ![d]) (R := fun d ↦ ¬ S ![d])
      hPfals ⟨a, not_not.mpr ha⟩
      hQfals ⟨b, not_not.mpr hb⟩
      hSfals ⟨c, not_not.mpr hc⟩
  have hrel_eq : (fun x : Fin 3 → D ↦ ¬ ((¬ P ![x 0]) ∧ (¬ Q ![x 1]) ∧ (¬ S ![x 2]))) =
      (fun x : Fin 3 → D ↦ P ![x 0] ∨ Q ![x 1] ∨ S ![x 2]) := by
    ext x
    tauto
  rw [hrel_eq] at hnd_neg
  exact positiveTernarity_triad_eq_one_of_not_isDegenerate hnd_neg

/-- **Strict separation of general and positive ternarity on monadic Cartesian sums**: for any
three satisfiable and falsifiable monads `P, Q, S : Relation D 1`, the Cartesian sum
`R(x, y, z) ↔ P(x) ∨ Q(y) ∨ S(z)` is shattered by cuts into monads (`ter(R) = 0`), whereas in the
positive fragment it requires a triad (`1 ≤ ter⁺(R)`), yielding `ter(R) < ter⁺(R)`. -/
theorem generalTernarity_lt_positiveTernarity_cartesian_sum {D : Type u} {P Q S : Relation D 1}
    (hPsat : ∃ a : D, P ![a]) (hPfals : ∃ a : D, ¬ P ![a])
    (hQsat : ∃ b : D, Q ![b]) (hQfals : ∃ b : D, ¬ Q ![b])
    (hSsat : ∃ c : D, S ![c]) (hSfals : ∃ c : D, ¬ S ![c]) :
    generalTernarity (fun x : Fin 3 → D ↦ P ![x 0] ∨ Q ![x 1] ∨ S ![x 2]) = 0 ∧
    1 ≤ positiveTernarity (fun x : Fin 3 → D ↦ P ![x 0] ∨ Q ![x 1] ∨ S ![x 2]) ∧
    generalTernarity (fun x : Fin 3 → D ↦ P ![x 0] ∨ Q ![x 1] ∨ S ![x 2]) <
      positiveTernarity (fun x : Fin 3 → D ↦ P ![x 0] ∨ Q ![x 1] ∨ S ![x 2]) := by
  let R : Relation D 3 := fun x ↦ P ![x 0] ∨ Q ![x 1] ∨ S ![x 2]
  have hpos : positiveTernarity R = 1 :=
    positiveTernarity_cartesian_sum_eq_one hPsat hPfals hQsat hQfals hSsat hSfals
  have hgen : generalTernarity R = 0 := by
    let atomP : ExplicatedFOL D 3 := ExplicatedFOL.atom P ![0] (singleton_inj_tc 0)
    let atomQ : ExplicatedFOL D 3 := ExplicatedFOL.atom Q ![1] (singleton_inj_tc 1)
    let atomS : ExplicatedFOL D 3 := ExplicatedFOL.atom S ![2] (singleton_inj_tc 2)
    let φ : ExplicatedFOL D 3 := ExplicatedFOL.or atomP (ExplicatedFOL.or atomQ atomS)
    rw [generalTernarity_def]
    refine le_antisymm ?_ (Nat.zero_le _)
    refine csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [φ, atomP, atomQ, atomS]
      simp only [ExplicatedFOL.isBoundExplicated_or, ExplicatedFOL.isBoundExplicated_atom,
        and_self]
    · intro v
      dsimp only [φ, atomP, atomQ, atomS]
      rw [ExplicatedFOL.varOcc_or, ExplicatedFOL.varOcc_or,
        varOcc_singleton_atom, varOcc_singleton_atom, varOcc_singleton_atom]
      fin_cases v <;> decide
    · rw [ExplicatedFOL.isSubtrivalent_def]
      dsimp only [φ, atomP, atomQ, atomS]
      simp only [ExplicatedFOL.maxArity_or, ExplicatedFOL.maxArity_atom]
      decide
    · ext x
      dsimp only [φ, atomP, atomQ, atomS, R]
      simp only [ExplicatedFOL.eval_or, ExplicatedFOL.eval_atom]
      have h0 : (fun i : Fin 1 ↦ x (![0] i)) = ![x 0] := by ext i; fin_cases i; rfl
      have h1 : (fun i : Fin 1 ↦ x (![1] i)) = ![x 1] := by ext i; fin_cases i; rfl
      have h2 : (fun i : Fin 1 ↦ x (![2] i)) = ![x 2] := by ext i; fin_cases i; rfl
      rw [h0, h1, h2]
    · dsimp only [φ, atomP, atomQ, atomS]
      simp only [ExplicatedFOL.triadCount_or, ExplicatedFOL.triadCount_atom]
      decide
  change generalTernarity R = 0 ∧ 1 ≤ positiveTernarity R ∧
    generalTernarity R < positiveTernarity R
  rw [hgen, hpos]
  decide

end Papers.arxiv_2406_14058
