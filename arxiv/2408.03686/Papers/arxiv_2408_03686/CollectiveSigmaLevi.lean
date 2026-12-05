module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively
   sigma-Levi sets of operators", arXiv:2408.03686 (v1, 2024-08-07),
   https://arxiv.org/abs/2408.03686v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03686.BanachLatticeSeries
public import Papers.arxiv_2408_03686.SigmaLeviOperators

/-!
# Collectively $\sigma$-Levi Sets of Operators and Collective Domination

This module formalizes the core operator-family definitions and theorems of Section 3 of
Emelyanov's paper *On collectively $\sigma$-Levi sets of operators* (`arXiv:2408.03686`,
`main.tex`, lines 435–519, 534–591, and 618–661):

1. **Collectively $\sigma$-Levi, quasi-$\mathrm{c}$-$\sigma$-Levi, and quasi-$\sigma$-Levi sets
   (`\label{collective Levi}`, lines 447–476)**:
   - Both algebraic linear-map family predicates (`IsCollSigmaLeviLM`, `IsCollQuasiCSigmaLeviLM`,
     `IsCollQuasiSigmaLeviLM` on `Set (E →ₗ[ℝ] F)`) and continuous-linear-map family predicates
     (`IsCollSigmaLevi`, `IsCollQuasiCSigmaLevi`, `IsCollQuasiSigmaLevi` on `Set (E →L[ℝ] F)`),
     together with norm-bounded `E_+` equivalences, inclusion hierarchy, and singleton equivalences
     with `IsSigmaLevi{LM,}`, `IsQuasiCSigmaLevi{LM,}`, and `IsQuasiSigmaLevi{LM,}`.
2. **Balanced linear combinations (`\label{prop2-CLS}`, lines 485–519)**:
   - `IsCollQuasiCSigmaLeviLM.smul_add_smul_le_one`,
     `IsCollQuasiSigmaLeviLM.smul_add_smul_le_one`,
     `IsCollQuasiCSigmaLevi.smul_add_smul_le_one`, and
     `IsCollQuasiSigmaLevi.smul_add_smul_le_one`: if `A` and `B` are collectively
     quasi-$\mathrm{c}$-$\sigma$-Levi (resp. collectively quasi-$\sigma$-Levi), then so is
     `{α • T + β • S | |α| + |β| ≤ 1, T ∈ A, S ∈ B}`.
3. **Operator-norm $\ell^1$-series closure (`\label{prop2iii-CLS}` and `\label{cor2iii-CLS}`,
   lines 538–590)**:
   - `summable_smul_of_isBounded`: operator-norm summability of `∑' i, α i • T i` in `E →L[ℝ] F`
     when `F` is complete, `Bornology.IsBounded A`, `T i ∈ A`, and `Summable (fun i ↦ |α i|)`.
   - `IsCollQuasiCSigmaLevi.tsum_smul_le_one` (Theorem 2 `\label{prop2iii-CLS}`): for a normed
     lattice `E`, Banach lattice `F`, and norm-bounded `IsCollQuasiCSigmaLevi A`, the set
     `{∑' i, α i • T i | (∀ i, T i ∈ A) ∧ Summable |α| ∧ ∑' i, |α i| ≤ 1}` is
     `IsCollQuasiCSigmaLevi`.
   - `IsCollQuasiSigmaLevi.tsum_smul_le_one_of_isDedekindSigmaComplete`
     (Corollary 1 `\label{cor2iii-CLS}`): when `[Order.IsDedekindSigmaComplete F]`, every
     `IsCollQuasiSigmaLevi` family is `IsCollQuasiCSigmaLevi`, so the $\ell^1$-series closure
     holds for every norm-bounded `IsCollQuasiSigmaLevi` family.
4. **Collective domination (`\label{collective domination}` and `\label{col-do-qLevi}`,
   lines 621–661)**:
   - `IsPositiveLM`, `IsPositiveCLM`, `OperatorLeLM`, `OperatorLe`, `IsCollectivelyDominatedLM`,
     `IsCollectivelyDominated`.
   - `IsCollQuasiSigmaLeviLM.of_isCollectivelyDominatedLM` and
     `IsCollQuasiSigmaLevi.of_isCollectivelyDominated` (Theorem 3 `\label{col-do-qLevi}`): if
     `A, C ⊆ L_+(E, F)`, `A` is collectively dominated by `C`, and `C` is collectively
     quasi-$\sigma$-Levi, then `A` is collectively quasi-$\sigma$-Levi.

## Main declarations

- `Papers.arxiv_2408_03686.IsCollSigmaLeviLM`,
  `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLeviLM`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLeviLM`, `Papers.arxiv_2408_03686.IsCollSigmaLevi`,
  `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLevi`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi`
- `Papers.arxiv_2408_03686.isSigmaLeviLM_iff_isCollSigmaLeviLM_singleton`,
  `Papers.arxiv_2408_03686.isQuasiCSigmaLeviLM_iff_isCollQuasiCSigmaLeviLM_singleton`,
  `Papers.arxiv_2408_03686.isQuasiSigmaLeviLM_iff_isCollQuasiSigmaLeviLM_singleton`,
  `Papers.arxiv_2408_03686.isSigmaLevi_iff_isCollSigmaLevi_singleton`,
  `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_iff_isCollQuasiCSigmaLevi_singleton`,
  `Papers.arxiv_2408_03686.isQuasiSigmaLevi_iff_isCollQuasiSigmaLevi_singleton`
- `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLeviLM.smul_add_smul_le_one`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLeviLM.smul_add_smul_le_one`,
  `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLevi.smul_add_smul_le_one`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi.smul_add_smul_le_one`
- `Papers.arxiv_2408_03686.summable_smul_of_isBounded`,
  `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLevi.tsum_smul_le_one`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi.isCollQuasiCSigmaLevi_of_isDedekindSigmaComplete`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi.tsum_smul_le_one_of_isDedekindSigmaComplete`
- `Papers.arxiv_2408_03686.IsPositiveLM`, `Papers.arxiv_2408_03686.IsPositiveCLM`,
  `Papers.arxiv_2408_03686.OperatorLeLM`, `Papers.arxiv_2408_03686.OperatorLe`,
  `Papers.arxiv_2408_03686.IsCollectivelyDominatedLM`,
  `Papers.arxiv_2408_03686.IsCollectivelyDominated`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLeviLM.of_isCollectivelyDominatedLM`,
  `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi.of_isCollectivelyDominated`

## Source correspondence

- `main.tex`:
  - Section 3, Definition `\label{collective Levi}` (`lines 447--468`):
    `Papers.arxiv_2408_03686.IsCollSigmaLeviLM`,
    `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLeviLM`,
    `Papers.arxiv_2408_03686.IsCollQuasiSigmaLeviLM`, `Papers.arxiv_2408_03686.IsCollSigmaLevi`,
    `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLevi`,
    `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi`.
  - Section 3, singleton remark (`lines 470--476`):
    `Papers.arxiv_2408_03686.isSigmaLeviLM_iff_isCollSigmaLeviLM_singleton`,
    `Papers.arxiv_2408_03686.isQuasiCSigmaLeviLM_iff_isCollQuasiCSigmaLeviLM_singleton`,
    `Papers.arxiv_2408_03686.isQuasiSigmaLeviLM_iff_isCollQuasiSigmaLeviLM_singleton`,
    `Papers.arxiv_2408_03686.isSigmaLevi_iff_isCollSigmaLevi_singleton`,
    `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_iff_isCollQuasiCSigmaLevi_singleton`,
    `Papers.arxiv_2408_03686.isQuasiSigmaLevi_iff_isCollQuasiSigmaLevi_singleton`.
  - Section 3, Proposition `\label{prop2-CLS}` (`lines 485--519`):
    `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLeviLM.smul_add_smul_le_one`,
    `Papers.arxiv_2408_03686.IsCollQuasiSigmaLeviLM.smul_add_smul_le_one`,
    `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLevi.smul_add_smul_le_one`,
    `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi.smul_add_smul_le_one`.
  - Section 3, Theorem `\label{prop2iii-CLS}` (`lines 538--575`):
    `Papers.arxiv_2408_03686.summable_smul_of_isBounded`,
    `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLevi.tsum_smul_le_one`.
  - Section 3, Corollary `\label{cor2iii-CLS}` (`lines 581--590`):
    `IsCollQuasiSigmaLevi.isCollQuasiCSigmaLevi_of_isDedekindSigmaComplete` and
    `IsCollQuasiSigmaLevi.tsum_smul_le_one_of_isDedekindSigmaComplete`
    (inside `Papers.arxiv_2408_03686`).
  - Section 3, Definition `\label{collective domination}` (`lines 621--626`):
    `Papers.arxiv_2408_03686.IsCollectivelyDominatedLM`,
    `Papers.arxiv_2408_03686.IsCollectivelyDominated`.
  - Section 3, Theorem `\label{col-do-qLevi}` (`lines 632--661`):
    `Papers.arxiv_2408_03686.IsCollQuasiSigmaLeviLM.of_isCollectivelyDominatedLM`,
    `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi.of_isCollectivelyDominated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03686

open Filter Topology VectorLattice
open scoped Papers.arxiv_2408_03686

/-! ### Collectively $\sigma$-Levi Sets of Operators -/

section DefsAndSingletons

/-- A subset `A : Set (E →ₗ[ℝ] F)` of linear operators from a seminormed ordered space `E` to a
vector lattice `F` is a *collectively $\sigma$-Levi set* if for every increasing sequence `(x_n)`
in `(B_E)_+` there exist an indexed family `a : (E →ₗ[ℝ] F) → E` and a single regulator `p ↓ 0` in
`F` such that `|T (x_n) - T (a T)| ≤ p n` for all `T ∈ A` and `n ∈ ℕ` (equivalently,
`{(T x_n)_n : T ∈ A}` collectively order-converges to `{T (a T)}_{T ∈ A}`; note that when two
operators `T₁, T₂ ∈ A` produce the same sequence `T₁ x_n = T₂ x_n` for all `n`, uniqueness of
order limits guarantees `T₁ (a T₁) = T₂ (a T₂)` whenever `F` is an ordered group). -/
def IsCollSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →ₗ[ℝ] F)) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    ∃ (a : (E →ₗ[ℝ] F) → E) (p : ℕ → F), TendstoDown p 0 ∧
      ∀ T ∈ A, ∀ n : ℕ, |T (x n) - T (a T)| ≤ p n

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollSigmaLeviLM`. -/
theorem isCollSigmaLeviLM_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →ₗ[ℝ] F)) :
    IsCollSigmaLeviLM A =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (a : (E →ₗ[ℝ] F) → E) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - T (a T)| ≤ p n) :=
  rfl

@[simp, grind =]
theorem isCollSigmaLeviLM_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] {A : Set (E →ₗ[ℝ] F)} :
    IsCollSigmaLeviLM A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (a : (E →ₗ[ℝ] F) → E) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - T (a T)| ≤ p n :=
  Iff.rfl

/-- Equivalence of `IsCollSigmaLeviLM A` with the `CollOrderConverges` image formulation
`{(T (x_n))_n : T ∈ A} \xrightarrow{\mathrm{c\text{-}o}} \{T (a_T)\}_{T \in A}` in any vector
lattice `F`. -/
theorem isCollSigmaLeviLM_iff_collOrderConverges {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {A : Set (E →ₗ[ℝ] F)} :
    IsCollSigmaLeviLM A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (a : (E →ₗ[ℝ] F) → E) (c : (ℕ → F) → F),
          (∀ T ∈ A, c (fun n ↦ T (x n)) = T (a T)) ∧
            CollOrderConverges ((fun T : E →ₗ[ℝ] F ↦ fun n ↦ T (x n)) '' A) c := by
  constructor
  · intro hA x hx hx_ball
    obtain ⟨a, p, hp, hbound⟩ := hA x hx hx_ball
    classical
    let c : (ℕ → F) → F := fun s ↦
      if hs : ∃ T ∈ A, (fun n ↦ T (x n)) = s then hs.choose (a hs.choose) else 0
    have hc_eq : ∀ T ∈ A, c (fun n ↦ T (x n)) = T (a T) := fun T hT ↦ by
      have hs : ∃ S ∈ A, (fun n ↦ S (x n)) = fun n ↦ T (x n) := ⟨T, hT, rfl⟩
      have hdef : c (fun n ↦ T (x n)) = hs.choose (a hs.choose) := by simp [c, hs]
      rw [hdef]
      obtain ⟨hS_mem, hS_eq⟩ := hs.choose_spec
      have hconv₁ : SeqOrderConverges (fun n ↦ hs.choose (x n)) (hs.choose (a hs.choose)) :=
        ⟨p, hp, hbound hs.choose hS_mem⟩
      have hconv₂ : SeqOrderConverges (fun n ↦ hs.choose (x n)) (T (a T)) := by
        rw [hS_eq]
        exact ⟨p, hp, hbound T hT⟩
      exact hconv₁.unique hconv₂
    refine ⟨a, c, hc_eq, collOrderConverges_iff.mpr ⟨p, hp, ?_⟩⟩
    rintro _ ⟨T, hT, rfl⟩ n
    rw [hc_eq T hT]
    exact hbound T hT n
  · intro h x hx hx_ball
    obtain ⟨a, c, hc_eq, hcoll⟩ := h x hx hx_ball
    obtain ⟨p, hp, hbound⟩ := collOrderConverges_iff.mp hcoll
    refine ⟨a, p, hp, fun T hT n ↦ ?_⟩
    simpa only [hc_eq T hT] using hbound (fun m ↦ T (x m)) ⟨T, hT, rfl⟩ n

/-- A subset `A : Set (E →ₗ[ℝ] F)` is *collectively quasi-$\mathrm{c}$-$\sigma$-Levi* if for every
increasing sequence `(x_n)` in `(B_E)_+` there exist `y : (E →ₗ[ℝ] F) → F` and `p ↓ 0` in `F` such
that `|T (x_n) - y T| ≤ p n` for all `T ∈ A` and `n ∈ ℕ` (equivalently,
`CollOrderConvergent {(T (x_n))_n : T ∈ A}`). -/
def IsCollQuasiCSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →ₗ[ℝ] F)) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    ∃ (y : (E →ₗ[ℝ] F) → F) (p : ℕ → F), TendstoDown p 0 ∧
      ∀ T ∈ A, ∀ n : ℕ, |T (x n) - y T| ≤ p n

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLeviLM`. -/
theorem isCollQuasiCSigmaLeviLM_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →ₗ[ℝ] F)) :
    IsCollQuasiCSigmaLeviLM A =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (y : (E →ₗ[ℝ] F) → F) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - y T| ≤ p n) :=
  rfl

@[simp, grind =]
theorem isCollQuasiCSigmaLeviLM_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] {A : Set (E →ₗ[ℝ] F)} :
    IsCollQuasiCSigmaLeviLM A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (y : (E →ₗ[ℝ] F) → F) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - y T| ≤ p n :=
  Iff.rfl

/-- Equivalence of `IsCollQuasiCSigmaLeviLM A` with `CollOrderConvergent` of the image family
`{(T (x_n))_n : T ∈ A}`. -/
theorem isCollQuasiCSigmaLeviLM_iff_collOrderConvergent {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {A : Set (E →ₗ[ℝ] F)} :
    IsCollQuasiCSigmaLeviLM A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        CollOrderConvergent ((fun T : E →ₗ[ℝ] F ↦ fun n ↦ T (x n)) '' A) := by
  constructor
  · intro hA x hx hx_ball
    obtain ⟨y, p, hp, hbound⟩ := hA x hx hx_ball
    classical
    let c : (ℕ → F) → F := fun s ↦
      if hs : ∃ T ∈ A, (fun n ↦ T (x n)) = s then y hs.choose else 0
    have hc_eq : ∀ T ∈ A, c (fun n ↦ T (x n)) = y T := fun T hT ↦ by
      have hs : ∃ S ∈ A, (fun n ↦ S (x n)) = fun n ↦ T (x n) := ⟨T, hT, rfl⟩
      have hdef : c (fun n ↦ T (x n)) = y hs.choose := by simp [c, hs]
      rw [hdef]
      obtain ⟨hS_mem, hS_eq⟩ := hs.choose_spec
      have hconv₁ : SeqOrderConverges (fun n ↦ hs.choose (x n)) (y hs.choose) :=
        ⟨p, hp, hbound hs.choose hS_mem⟩
      have hconv₂ : SeqOrderConverges (fun n ↦ hs.choose (x n)) (y T) := by
        rw [hS_eq]
        exact ⟨p, hp, hbound T hT⟩
      exact hconv₁.unique hconv₂
    refine collOrderConvergent_iff.mpr ⟨c, collOrderConverges_iff.mpr ⟨p, hp, ?_⟩⟩
    rintro _ ⟨T, hT, rfl⟩ n
    rw [hc_eq T hT]
    exact hbound T hT n
  · intro h x hx hx_ball
    obtain ⟨c, hcoll⟩ := collOrderConvergent_iff.mp (h x hx hx_ball)
    obtain ⟨p, hp, hbound⟩ := collOrderConverges_iff.mp hcoll
    exact ⟨fun T ↦ c (fun n ↦ T (x n)), p, hp,
      fun T hT n ↦ hbound (fun m ↦ T (x m)) ⟨T, hT, rfl⟩ n⟩

/-- A subset `A : Set (E →ₗ[ℝ] F)` is *collectively quasi-$\sigma$-Levi* if for every increasing
sequence `(x_n)` in `(B_E)_+` the family `{(T (x_n))_n : T ∈ A}` is collectively order-Cauchy in
`F`. -/
def IsCollQuasiSigmaLeviLM {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →ₗ[ℝ] F)) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    IsCollOrderCauchy ((fun T : E →ₗ[ℝ] F ↦ fun n ↦ T (x n)) '' A)

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollQuasiSigmaLeviLM`. -/
theorem isCollQuasiSigmaLeviLM_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →ₗ[ℝ] F)) :
    IsCollQuasiSigmaLeviLM A =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        IsCollOrderCauchy ((fun T : E →ₗ[ℝ] F ↦ fun n ↦ T (x n)) '' A)) :=
  rfl

@[simp, grind =]
theorem isCollQuasiSigmaLeviLM_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F] {A : Set (E →ₗ[ℝ] F)} :
    IsCollQuasiSigmaLeviLM A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ p : ℕ → F, TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |T (x m₁) - T (x m₂)| ≤ p n := by
  simp [IsCollQuasiSigmaLeviLM, isCollOrderCauchy_iff]

/-- Collectively $\sigma$-Levi predicate on `Set (E →L[ℝ] F)`. -/
def IsCollSigmaLevi {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →L[ℝ] F)) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    ∃ (a : (E →L[ℝ] F) → E) (p : ℕ → F), TendstoDown p 0 ∧
      ∀ T ∈ A, ∀ n : ℕ, |T (x n) - T (a T)| ≤ p n

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollSigmaLevi`. -/
theorem isCollSigmaLevi_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →L[ℝ] F)) :
    IsCollSigmaLevi A =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (a : (E →L[ℝ] F) → E) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - T (a T)| ≤ p n) :=
  rfl

@[simp, grind =]
theorem isCollSigmaLevi_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] {A : Set (E →L[ℝ] F)} :
    IsCollSigmaLevi A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (a : (E →L[ℝ] F) → E) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - T (a T)| ≤ p n :=
  Iff.rfl

/-- Collectively quasi-$\mathrm{c}$-$\sigma$-Levi predicate on `Set (E →L[ℝ] F)`. -/
def IsCollQuasiCSigmaLevi {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →L[ℝ] F)) : Prop :=
  ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
    ∃ (y : (E →L[ℝ] F) → F) (p : ℕ → F), TendstoDown p 0 ∧
      ∀ T ∈ A, ∀ n : ℕ, |T (x n) - y T| ≤ p n

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollQuasiCSigmaLevi`. -/
theorem isCollQuasiCSigmaLevi_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F]
    (A : Set (E →L[ℝ] F)) :
    IsCollQuasiCSigmaLevi A =
      (∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (y : (E →L[ℝ] F) → F) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - y T| ≤ p n) :=
  rfl

@[simp, grind =]
theorem isCollQuasiCSigmaLevi_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {A : Set (E →L[ℝ] F)} :
    IsCollQuasiCSigmaLevi A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ (y : (E →L[ℝ] F) → F) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - y T| ≤ p n :=
  Iff.rfl

/-- Collectively quasi-$\sigma$-Levi predicate on `Set (E →L[ℝ] F)`. -/
def IsCollQuasiSigmaLevi {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] (A : Set (E →L[ℝ] F)) : Prop :=
  IsCollQuasiSigmaLeviLM ((fun T : E →L[ℝ] F ↦ (T : E →ₗ[ℝ] F)) '' A)

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollQuasiSigmaLevi`. -/
theorem isCollQuasiSigmaLevi_def {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F]
    (A : Set (E →L[ℝ] F)) :
    IsCollQuasiSigmaLevi A =
      IsCollQuasiSigmaLeviLM ((fun T : E →L[ℝ] F ↦ (T : E →ₗ[ℝ] F)) '' A) :=
  rfl

@[simp, grind =]
theorem isCollQuasiSigmaLevi_iff {E F : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {A : Set (E →L[ℝ] F)} :
    IsCollQuasiSigmaLevi A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, x n ∈ posUnitBall E) →
        ∃ p : ℕ → F, TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |T (x m₁) - T (x m₂)| ≤ p n := by
  simp [IsCollQuasiSigmaLevi, isCollQuasiSigmaLeviLM_iff]

/-- Equivalence between `IsCollSigmaLeviLM` on `(B_E)_+` and on arbitrary norm-bounded increasing
sequences in `E_+`. -/
theorem isCollSigmaLeviLM_iff_norm_bdd {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [PosSMulMono ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F]
    {A : Set (E →ₗ[ℝ] F)} :
    IsCollSigmaLeviLM A ↔
      ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (Set.range x) →
        ∃ (a : (E →ₗ[ℝ] F) → E) (p : ℕ → F), TendstoDown p 0 ∧
          ∀ T ∈ A, ∀ n : ℕ, |T (x n) - T (a T)| ≤ p n := by
  constructor
  · intro hA x hx_mono hx0 hbdd
    obtain ⟨M, hM_pos, hy_mono, hy_ball⟩ := exists_posUnitBall_rescale hx_mono hx0 hbdd
    obtain ⟨a, p, hp, hbound⟩ := hA _ hy_mono hy_ball
    refine ⟨fun T ↦ M • a T, fun n ↦ M • p n, hp.smul_zero_of_nonneg hM_pos.le, fun T hT n ↦ ?_⟩
    have h1 := smul_le_smul_of_nonneg_left (hbound T hT n) hM_pos.le
    rw [← abs_of_nonneg hM_pos.le, ← VectorLattice.abs_smul, abs_of_nonneg hM_pos.le,
      smul_sub, ← map_smul, ← map_smul, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul] at h1
    exact h1
  · intro h x hx_mono hx_ball
    exact h x hx_mono (fun n ↦ nonneg_of_mem_posUnitBall (hx_ball n))
      (isBounded_range_of_mem_posUnitBall hx_ball)

/-- First collective inclusion: every collectively $\sigma$-Levi set of linear operators is
collectively quasi-$\mathrm{c}$-$\sigma$-Levi. -/
theorem IsCollSigmaLeviLM.isCollQuasiCSigmaLeviLM {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F]
    {A : Set (E →ₗ[ℝ] F)} (hA : IsCollSigmaLeviLM A) :
    IsCollQuasiCSigmaLeviLM A :=
  fun x hx hx_ball ↦
    let ⟨a, p, hp, hbound⟩ := hA x hx hx_ball
    ⟨fun T ↦ T (a T), p, hp, hbound⟩

/-- Second collective inclusion: every collectively quasi-$\mathrm{c}$-$\sigma$-Levi set of linear
operators into an ordered vector lattice is collectively quasi-$\sigma$-Levi. -/
theorem IsCollQuasiCSigmaLeviLM.isCollQuasiSigmaLeviLM {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {A : Set (E →ₗ[ℝ] F)} (hA : IsCollQuasiCSigmaLeviLM A) :
    IsCollQuasiSigmaLeviLM A := by
  rw [isCollQuasiSigmaLeviLM_iff]
  intro x hx hx_ball
  obtain ⟨y, p, hp, hbound⟩ := hA x hx hx_ball
  refine ⟨fun n ↦ p n + p n, tendstoDown_add_zero_nat hp hp, fun T hT n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  calc |T (x m₁) - T (x m₂)|
      = |(T (x m₁) - y T) + (y T - T (x m₂))| := by abel_nf
    _ ≤ |T (x m₁) - y T| + |y T - T (x m₂)| := abs_add_le _ _
    _ = |T (x m₁) - y T| + |T (x m₂) - y T| := by rw [abs_sub_comm (y T) (T (x m₂))]
    _ ≤ p m₁ + p m₂ := add_le_add (hbound T hT m₁) (hbound T hT m₂)
    _ ≤ p n + p n := add_le_add (hp.antitone hm₁) (hp.antitone hm₂)

/-- First collective inclusion for continuous linear operators. -/
theorem IsCollSigmaLevi.isCollQuasiCSigmaLevi {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {A : Set (E →L[ℝ] F)} (hA : IsCollSigmaLevi A) :
    IsCollQuasiCSigmaLevi A :=
  fun x hx hx_ball ↦
    let ⟨a, p, hp, hbound⟩ := hA x hx hx_ball
    ⟨fun T ↦ T (a T), p, hp, hbound⟩

/-- Second collective inclusion for continuous linear operators. -/
theorem IsCollQuasiCSigmaLevi.isCollQuasiSigmaLevi {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {A : Set (E →L[ℝ] F)} (hA : IsCollQuasiCSigmaLevi A) :
    IsCollQuasiSigmaLevi A := by
  rw [isCollQuasiSigmaLevi_iff]
  intro x hx hx_ball
  obtain ⟨y, p, hp, hbound⟩ := hA x hx hx_ball
  refine ⟨fun n ↦ p n + p n, tendstoDown_add_zero_nat hp hp, fun T hT n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  calc |T (x m₁) - T (x m₂)|
      = |(T (x m₁) - y T) + (y T - T (x m₂))| := by abel_nf
    _ ≤ |T (x m₁) - y T| + |y T - T (x m₂)| := abs_add_le _ _
    _ = |T (x m₁) - y T| + |T (x m₂) - y T| := by rw [abs_sub_comm (y T) (T (x m₂))]
    _ ≤ p m₁ + p m₂ := add_le_add (hbound T hT m₁) (hbound T hT m₂)
    _ ≤ p n + p n := add_le_add (hp.antitone hm₁) (hp.antitone hm₂)

/-- Singleton equivalence: `IsSigmaLeviLM T ↔ IsCollSigmaLeviLM {T}`. -/
theorem isSigmaLeviLM_iff_isCollSigmaLeviLM_singleton {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →ₗ[ℝ] F} :
    IsSigmaLeviLM T ↔ IsCollSigmaLeviLM {T} := by
  constructor
  · intro hT x hx hx_ball
    obtain ⟨a, ha⟩ := isSigmaLeviLM_iff.mp hT x hx hx_ball
    obtain ⟨p, hp, hbound⟩ := seqOrderConverges_iff.mp ha
    exact ⟨fun _ ↦ a, p, hp, fun S hS n ↦ (Set.mem_singleton_iff.mp hS) ▸ hbound n⟩
  · intro hT
    rw [isSigmaLeviLM_iff]
    intro x hx hx_ball
    obtain ⟨a, p, hp, hbound⟩ := hT x hx hx_ball
    exact ⟨a T, seqOrderConverges_iff.mpr ⟨p, hp, hbound T rfl⟩⟩

/-- Singleton equivalence: `IsQuasiCSigmaLeviLM T ↔ IsCollQuasiCSigmaLeviLM {T}`. -/
theorem isQuasiCSigmaLeviLM_iff_isCollQuasiCSigmaLeviLM_singleton {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →ₗ[ℝ] F} :
    IsQuasiCSigmaLeviLM T ↔ IsCollQuasiCSigmaLeviLM {T} := by
  constructor
  · intro hT x hx hx_ball
    obtain ⟨y, hy⟩ := isQuasiCSigmaLeviLM_iff.mp hT x hx hx_ball
    obtain ⟨p, hp, hbound⟩ := seqOrderConverges_iff.mp hy
    exact ⟨fun _ ↦ y, p, hp, fun S hS n ↦ (Set.mem_singleton_iff.mp hS) ▸ hbound n⟩
  · intro hT
    rw [isQuasiCSigmaLeviLM_iff]
    intro x hx hx_ball
    obtain ⟨y, p, hp, hbound⟩ := hT x hx hx_ball
    exact ⟨y T, seqOrderConverges_iff.mpr ⟨p, hp, hbound T rfl⟩⟩

/-- Singleton equivalence: `IsQuasiSigmaLeviLM T ↔ IsCollQuasiSigmaLeviLM {T}`. -/
theorem isQuasiSigmaLeviLM_iff_isCollQuasiSigmaLeviLM_singleton {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →ₗ[ℝ] F} :
    IsQuasiSigmaLeviLM T ↔ IsCollQuasiSigmaLeviLM {T} := by
  simp [isQuasiSigmaLeviLM_iff, isCollQuasiSigmaLeviLM_iff, isSeqOrderCauchy_iff]

/-- Singleton equivalence: `IsSigmaLevi T ↔ IsCollSigmaLevi {T}`. -/
theorem isSigmaLevi_iff_isCollSigmaLevi_singleton {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →L[ℝ] F} :
    IsSigmaLevi T ↔ IsCollSigmaLevi {T} := by
  constructor
  · intro hT x hx hx_ball
    obtain ⟨a, ha⟩ := isSigmaLevi_iff.mp hT x hx hx_ball
    obtain ⟨p, hp, hbound⟩ := seqOrderConverges_iff.mp ha
    exact ⟨fun _ ↦ a, p, hp, fun S hS n ↦ (Set.mem_singleton_iff.mp hS) ▸ hbound n⟩
  · intro hT
    rw [isSigmaLevi_iff]
    intro x hx hx_ball
    obtain ⟨a, p, hp, hbound⟩ := hT x hx hx_ball
    exact ⟨a T, seqOrderConverges_iff.mpr ⟨p, hp, hbound T rfl⟩⟩

/-- Singleton equivalence: `IsQuasiCSigmaLevi T ↔ IsCollQuasiCSigmaLevi {T}`. -/
theorem isQuasiCSigmaLevi_iff_isCollQuasiCSigmaLevi_singleton {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →L[ℝ] F} :
    IsQuasiCSigmaLevi T ↔ IsCollQuasiCSigmaLevi {T} := by
  constructor
  · intro hT x hx hx_ball
    obtain ⟨y, hy⟩ := isQuasiCSigmaLevi_iff.mp hT x hx hx_ball
    obtain ⟨p, hp, hbound⟩ := seqOrderConverges_iff.mp hy
    exact ⟨fun _ ↦ y, p, hp, fun S hS n ↦ (Set.mem_singleton_iff.mp hS) ▸ hbound n⟩
  · intro hT
    rw [isQuasiCSigmaLevi_iff]
    intro x hx hx_ball
    obtain ⟨y, p, hp, hbound⟩ := hT x hx hx_ball
    exact ⟨y T, seqOrderConverges_iff.mpr ⟨p, hp, hbound T rfl⟩⟩

/-- Singleton equivalence: `IsQuasiSigmaLevi T ↔ IsCollQuasiSigmaLevi {T}`. -/
theorem isQuasiSigmaLevi_iff_isCollQuasiSigmaLevi_singleton {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F] {T : E →L[ℝ] F} :
    IsQuasiSigmaLevi T ↔ IsCollQuasiSigmaLevi {T} := by
  simp [isQuasiSigmaLevi_iff, isCollQuasiSigmaLevi_iff, isSeqOrderCauchy_iff]

end DefsAndSingletons

/-! ### Balanced Linear Combinations -/

section BalancedCombinations

private lemma abs_smul_add_smul_le_of_add_abs_le_one {F : Type*}
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {α β : ℝ} (hαβ : |α| + |β| ≤ 1) {u v p q : F}
    (hu : |u| ≤ p) (hv : |v| ≤ q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |α • u + β • v| ≤ p + q := by
  have hα1 : |α| ≤ 1 := by linarith [abs_nonneg β]
  have hβ1 : |β| ≤ 1 := by linarith [abs_nonneg α]
  calc |α • u + β • v|
      ≤ |α • u| + |β • v| := abs_add_le _ _
    _ = |α| • |u| + |β| • |v| := by rw [VectorLattice.abs_smul, VectorLattice.abs_smul]
    _ ≤ |α| • p + |β| • q :=
        add_le_add (smul_le_smul_of_nonneg_left hu (abs_nonneg α))
          (smul_le_smul_of_nonneg_left hv (abs_nonneg β))
    _ ≤ (1 : ℝ) • p + (1 : ℝ) • q :=
        add_le_add (smul_le_smul_of_nonneg_right hα1 hp) (smul_le_smul_of_nonneg_right hβ1 hq)
    _ = p + q := by simp

/-- If `A` and `B` are collectively quasi-$\mathrm{c}$-$\sigma$-Levi sets of linear operators from a
seminormed ordered space `E` to a real vector lattice `F`, then
`{α • T + β • S | |α| + |β| ≤ 1, T ∈ A, S ∈ B}` is also collectively
quasi-$\mathrm{c}$-$\sigma$-Levi. -/
theorem IsCollQuasiCSigmaLeviLM.smul_add_smul_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {A B : Set (E →ₗ[ℝ] F)}
    (hA : IsCollQuasiCSigmaLeviLM A) (hB : IsCollQuasiCSigmaLeviLM B) :
    IsCollQuasiCSigmaLeviLM
      {R : E →ₗ[ℝ] F | ∃ (α β : ℝ) (T S : E →ₗ[ℝ] F),
        |α| + |β| ≤ 1 ∧ T ∈ A ∧ S ∈ B ∧ R = α • T + β • S} := by
  intro x hx hx_ball
  obtain ⟨y, p, hp, hAp⟩ := hA x hx hx_ball
  obtain ⟨z, q, hq, hBq⟩ := hB x hx hx_ball
  classical
  let P : (E →ₗ[ℝ] F) → Prop := fun R ↦
    ∃ u : ℝ × ℝ × (E →ₗ[ℝ] F) × (E →ₗ[ℝ] F),
      |u.1| + |u.2.1| ≤ 1 ∧ u.2.2.1 ∈ A ∧ u.2.2.2 ∈ B ∧
        R = u.1 • u.2.2.1 + u.2.1 • u.2.2.2
  let w : (E →ₗ[ℝ] F) → F := fun R ↦
    if hR : P R then hR.choose.1 • y hR.choose.2.2.1 + hR.choose.2.1 • z hR.choose.2.2.2 else 0
  refine ⟨w, fun n ↦ p n + q n, tendstoDown_add_zero_nat hp hq, fun R hR_mem n ↦ ?_⟩
  have hP : P R := by
    rcases hR_mem with ⟨α, β, T, S, hαβ, hT, hS, hR_def⟩
    exact ⟨⟨α, β, T, S⟩, hαβ, hT, hS, hR_def⟩
  have hw_eq : w R = hP.choose.1 • y hP.choose.2.2.1 + hP.choose.2.1 • z hP.choose.2.2.2 := by
    simp [w, hP]
  obtain ⟨hαβ, hT, hS, hR_def⟩ := hP.choose_spec
  have hR_app : R (x n) = hP.choose.1 • hP.choose.2.2.1 (x n) +
      hP.choose.2.1 • hP.choose.2.2.2 (x n) := by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply] using
      DFunLike.congr_fun hR_def (x n)
  have hsub : R (x n) - w R =
      hP.choose.1 • (hP.choose.2.2.1 (x n) - y hP.choose.2.2.1) +
        hP.choose.2.1 • (hP.choose.2.2.2 (x n) - z hP.choose.2.2.2) := by
    rw [hR_app, hw_eq, smul_sub, smul_sub]
    abel
  rw [hsub]
  exact abs_smul_add_smul_le_of_add_abs_le_one hαβ (hAp _ hT n) (hBq _ hS n)
    (hp.nonneg n) (hq.nonneg n)

/-- If `A` and `B` are collectively quasi-$\sigma$-Levi sets of linear operators from a seminormed
ordered space `E` to a real vector lattice `F`, then
`{α • T + β • S | |α| + |β| ≤ 1, T ∈ A, S ∈ B}` is also collectively quasi-$\sigma$-Levi. -/
theorem IsCollQuasiSigmaLeviLM.smul_add_smul_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {A B : Set (E →ₗ[ℝ] F)}
    (hA : IsCollQuasiSigmaLeviLM A) (hB : IsCollQuasiSigmaLeviLM B) :
    IsCollQuasiSigmaLeviLM
      {R : E →ₗ[ℝ] F | ∃ (α β : ℝ) (T S : E →ₗ[ℝ] F),
        |α| + |β| ≤ 1 ∧ T ∈ A ∧ S ∈ B ∧ R = α • T + β • S} := by
  rw [isCollQuasiSigmaLeviLM_iff] at hA hB ⊢
  intro x hx hx_ball
  obtain ⟨p, hp, hAp⟩ := hA x hx hx_ball
  obtain ⟨q, hq, hBq⟩ := hB x hx hx_ball
  refine ⟨fun n ↦ p n + q n, tendstoDown_add_zero_nat hp hq, ?_⟩
  rintro _ ⟨α, β, T, S, hαβ, hT, hS, rfl⟩ n m₁ m₂ hm₁ hm₂
  have hsub :
      (α • T + β • S) (x m₁) - (α • T + β • S) (x m₂) =
        α • (T (x m₁) - T (x m₂)) + β • (S (x m₁) - S (x m₂)) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_sub]
    abel
  rw [hsub]
  exact abs_smul_add_smul_le_of_add_abs_le_one hαβ (hAp T hT n m₁ m₂ hm₁ hm₂)
    (hBq S hS n m₁ m₂ hm₁ hm₂) (hp.nonneg n) (hq.nonneg n)

/-- Balanced linear-combination closure of `IsCollQuasiCSigmaLevi` on `Set (E →L[ℝ] F)`. -/
theorem IsCollQuasiCSigmaLevi.smul_add_smul_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsTopologicalAddGroup F]
    [IsOrderedAddMonoid F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    {A B : Set (E →L[ℝ] F)}
    (hA : IsCollQuasiCSigmaLevi A) (hB : IsCollQuasiCSigmaLevi B) :
    IsCollQuasiCSigmaLevi
      {R : E →L[ℝ] F | ∃ (α β : ℝ) (T S : E →L[ℝ] F),
        |α| + |β| ≤ 1 ∧ T ∈ A ∧ S ∈ B ∧ R = α • T + β • S} := by
  intro x hx hx_ball
  obtain ⟨y, p, hp, hAp⟩ := hA x hx hx_ball
  obtain ⟨z, q, hq, hBq⟩ := hB x hx hx_ball
  classical
  let P : (E →L[ℝ] F) → Prop := fun R ↦
    ∃ u : ℝ × ℝ × (E →L[ℝ] F) × (E →L[ℝ] F),
      |u.1| + |u.2.1| ≤ 1 ∧ u.2.2.1 ∈ A ∧ u.2.2.2 ∈ B ∧
        R = u.1 • u.2.2.1 + u.2.1 • u.2.2.2
  let w : (E →L[ℝ] F) → F := fun R ↦
    if hR : P R then hR.choose.1 • y hR.choose.2.2.1 + hR.choose.2.1 • z hR.choose.2.2.2 else 0
  refine ⟨w, fun n ↦ p n + q n, tendstoDown_add_zero_nat hp hq, fun R hR_mem n ↦ ?_⟩
  have hP : P R := by
    rcases hR_mem with ⟨α, β, T, S, hαβ, hT, hS, hR_def⟩
    exact ⟨⟨α, β, T, S⟩, hαβ, hT, hS, hR_def⟩
  have hw_eq : w R = hP.choose.1 • y hP.choose.2.2.1 + hP.choose.2.1 • z hP.choose.2.2.2 := by
    simp [w, hP]
  obtain ⟨hαβ, hT, hS, hR_def⟩ := hP.choose_spec
  have hR_app : R (x n) = hP.choose.1 • hP.choose.2.2.1 (x n) +
      hP.choose.2.1 • hP.choose.2.2.2 (x n) := by
    simpa only [add_apply, smul_apply] using DFunLike.congr_fun hR_def (x n)
  have hsub : R (x n) - w R =
      hP.choose.1 • (hP.choose.2.2.1 (x n) - y hP.choose.2.2.1) +
        hP.choose.2.1 • (hP.choose.2.2.2 (x n) - z hP.choose.2.2.2) := by
    rw [hR_app, hw_eq, smul_sub, smul_sub]
    abel
  rw [hsub]
  exact abs_smul_add_smul_le_of_add_abs_le_one hαβ (hAp _ hT n) (hBq _ hS n)
    (hp.nonneg n) (hq.nonneg n)

/-- Balanced linear-combination closure of `IsCollQuasiSigmaLevi` on `Set (E →L[ℝ] F)`. -/
theorem IsCollQuasiSigmaLevi.smul_add_smul_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsTopologicalAddGroup F]
    [IsOrderedAddMonoid F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    {A B : Set (E →L[ℝ] F)}
    (hA : IsCollQuasiSigmaLevi A) (hB : IsCollQuasiSigmaLevi B) :
    IsCollQuasiSigmaLevi
      {R : E →L[ℝ] F | ∃ (α β : ℝ) (T S : E →L[ℝ] F),
        |α| + |β| ≤ 1 ∧ T ∈ A ∧ S ∈ B ∧ R = α • T + β • S} := by
  rw [isCollQuasiSigmaLevi_iff] at hA hB ⊢
  intro x hx hx_ball
  obtain ⟨p, hp, hAp⟩ := hA x hx hx_ball
  obtain ⟨q, hq, hBq⟩ := hB x hx hx_ball
  refine ⟨fun n ↦ p n + q n, tendstoDown_add_zero_nat hp hq, ?_⟩
  rintro _ ⟨α, β, T, S, hαβ, hT, hS, rfl⟩ n m₁ m₂ hm₁ hm₂
  have hsub :
      (α • T + β • S) (x m₁) - (α • T + β • S) (x m₂) =
        α • (T (x m₁) - T (x m₂)) + β • (S (x m₁) - S (x m₂)) := by
    simp only [add_apply, smul_apply, smul_sub]
    abel
  rw [hsub]
  exact abs_smul_add_smul_le_of_add_abs_le_one hαβ (hAp T hT n m₁ m₂ hm₁ hm₂)
    (hBq S hS n m₁ m₂ hm₁ hm₂) (hp.nonneg n) (hq.nonneg n)

end BalancedCombinations

/-! ### Operator-Norm $\ell^1$-Series Closure (`\label{prop2iii-CLS}` and `\label{cor2iii-CLS}`) -/

section OperatorSeries

/-- If `A ⊆ E →L[ℝ] F` is norm-bounded (`Bornology.IsBounded A`), `F` is complete, `T i ∈ A` for
all `i : ℕ`, and `Summable (fun i ↦ |α i|)`, then `∑' i, α i • T i` converges unconditionally in the
operator norm on `E →L[ℝ] F`. -/
theorem summable_smul_of_isBounded {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set (E →L[ℝ] F)} (hA_bdd : Bornology.IsBounded A)
    {T : ℕ → E →L[ℝ] F} (hT : ∀ i, T i ∈ A)
    {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) :
    Summable fun i ↦ α i • T i := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA_bdd
  refine Summable.of_norm_bounded (hα.mul_right (max C 0)) fun i ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC (T i) (hT i)).trans (le_max_left C 0))
    (abs_nonneg (α i))

/-- Let `E` be a seminormed ordered real vector space, `F` be a Banach lattice, and
`A ⊆ E →L[ℝ] F` be a norm-bounded collectively quasi-$\mathrm{c}$-$\sigma$-Levi set of operators.
Then the operator-norm $\ell^1$-series set
`{∑' i, α i • T i | (∀ i, T i ∈ A) ∧ Summable |α| ∧ ∑' i, |α i| ≤ 1}` is also collectively
quasi-$\mathrm{c}$-$\sigma$-Levi. -/
theorem IsCollQuasiCSigmaLevi.tsum_smul_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {A : Set (E →L[ℝ] F)} (hA_bdd : Bornology.IsBounded A) (hA : IsCollQuasiCSigmaLevi A) :
    IsCollQuasiCSigmaLevi
      {R : E →L[ℝ] F | ∃ (T : ℕ → E →L[ℝ] F) (α : ℕ → ℝ),
        (∀ i, T i ∈ A) ∧ Summable (fun i ↦ |α i|) ∧ (∑' i, |α i|) ≤ 1 ∧
          R = ∑' i, α i • T i} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA_bdd
  intro x hx hx_ball
  obtain ⟨y, p, hp, hAp⟩ := hA x hx hx_ball
  have hy_norm : ∀ T ∈ A, ‖y T‖ ≤ max C 0 + ‖p 0‖ := fun T hT ↦ by
    have hTx0 : ‖T (x 0)‖ ≤ max C 0 := by
      have hT_norm : ‖T‖ ≤ max C 0 := (hC T hT).trans (le_max_left C 0)
      calc ‖T (x 0)‖ ≤ ‖T‖ * ‖x 0‖ := T.le_opNorm (x 0)
        _ ≤ max C 0 * 1 :=
            mul_le_mul hT_norm (norm_le_one_of_mem_posUnitBall (hx_ball 0))
              (norm_nonneg _) (le_max_right C 0)
        _ = max C 0 := mul_one _
    have hdiff0 : ‖y T - T (x 0)‖ ≤ ‖p 0‖ := by
      have habs : |y T - T (x 0)| ≤ |p 0| := by
        rw [abs_sub_comm, abs_of_nonneg (hp.nonneg 0)]
        exact hAp T hT 0
      exact HasSolidNorm.solid habs
    calc ‖y T‖ = ‖T (x 0) + (y T - T (x 0))‖ := by abel_nf
      _ ≤ ‖T (x 0)‖ + ‖y T - T (x 0)‖ := norm_add_le _ _
      _ ≤ max C 0 + ‖p 0‖ := add_le_add hTx0 hdiff0
  let D : Set (ℕ → F) := {d : ℕ → F | ∃ T ∈ A, d = fun n ↦ T (x n) - y T}
  have hD_null : CollOrderNull D := by
    refine collOrderNull_iff.mpr ⟨p, hp, ?_⟩
    rintro _ ⟨T, hT, rfl⟩ n
    exact hAp T hT n
  have hseries_null := collOrderNull_tsum_of_collOrderNull hD_null 1
  obtain ⟨q, hq, hq_bound⟩ := collOrderNull_iff.mp hseries_null
  classical
  let P : (E →L[ℝ] F) → Prop := fun R ↦
    ∃ u : (ℕ → E →L[ℝ] F) × (ℕ → ℝ),
      (∀ i, u.1 i ∈ A) ∧ Summable (fun i ↦ |u.2 i|) ∧ (∑' i, |u.2 i|) ≤ 1 ∧
        R = ∑' i, u.2 i • u.1 i
  let w : (E →L[ℝ] F) → F := fun R ↦
    if hR : P R then ∑' i, hR.choose.2 i • y (hR.choose.1 i) else 0
  refine ⟨w, q, hq, fun R hR_mem n ↦ ?_⟩
  have hP : P R := by
    rcases hR_mem with ⟨T, α, hTA, hα_sum, hα_le, hR_def⟩
    exact ⟨⟨T, α⟩, hTA, hα_sum, hα_le, hR_def⟩
  have hw_eq : w R = ∑' i, hP.choose.2 i • y (hP.choose.1 i) := by simp [w, hP]
  obtain ⟨hTA, hα_sum, hα_le, hR_def⟩ := hP.choose_spec
  let Tseq : ℕ → E →L[ℝ] F := hP.choose.1
  let αseq : ℕ → ℝ := hP.choose.2
  have hsum_op : Summable fun i ↦ αseq i • Tseq i :=
    summable_smul_of_isBounded hA_bdd hTA hα_sum
  have hsum_Tx : Summable fun i ↦ αseq i • Tseq i (x n) := by
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (x n)
    simpa [ev] using hsum_op.mapL ev
  have hR_apply : R (x n) = ∑' i, αseq i • Tseq i (x n) := by
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (x n)
    have hhas : HasSum (fun i ↦ αseq i • Tseq i (x n)) (R (x n)) := by
      have hmap := hsum_op.hasSum.mapL ev
      have hev : ev (∑' i, αseq i • Tseq i) = R (x n) := by
        simpa [ev] using (DFunLike.congr_fun hR_def (x n)).symm
      simpa [ev, hev] using hmap
    exact hhas.tsum_eq.symm
  have hsum_y : Summable fun i ↦ αseq i • y (Tseq i) :=
    summable_smul_of_summable_abs_of_norm_le hα_sum fun i ↦ hy_norm (Tseq i) (hTA i)
  have hdiff_eq : R (x n) - w R = ∑' i, αseq i • (Tseq i (x n) - y (Tseq i)) := by
    rw [hR_apply, hw_eq]
    change (∑' i, αseq i • Tseq i (x n)) - (∑' i, αseq i • y (Tseq i)) = _
    rw [← hsum_Tx.tsum_sub hsum_y]
    exact tsum_congr fun i ↦ (smul_sub (αseq i) (Tseq i (x n)) (y (Tseq i))).symm
  rw [hdiff_eq]
  refine hq_bound (fun m ↦ ∑' i, αseq i • (Tseq i (x m) - y (Tseq i))) ?_ n
  exact ⟨fun i m ↦ Tseq i (x m) - y (Tseq i), αseq,
    fun i ↦ ⟨Tseq i, hTA i, rfl⟩, hα_sum, hα_le, rfl⟩

/-- When the codomain vector lattice `F` is Dedekind $\sigma$-complete, every collectively
quasi-$\sigma$-Levi set of operators `A ⊆ E →L[ℝ] F` is collectively
quasi-$\mathrm{c}$-$\sigma$-Levi. -/
theorem IsCollQuasiSigmaLevi.isCollQuasiCSigmaLevi_of_isDedekindSigmaComplete {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    [Order.IsDedekindSigmaComplete F]
    {A : Set (E →L[ℝ] F)} (hA : IsCollQuasiSigmaLevi A) :
    IsCollQuasiCSigmaLevi A := by
  intro x hx hx_ball
  obtain ⟨p, hp, hAp⟩ := isCollQuasiSigmaLevi_iff.mp hA x hx hx_ball
  have hcoll_cauchy : IsCollOrderCauchy ((fun T : E →L[ℝ] F ↦ fun n ↦ T (x n)) '' A) := by
    refine isCollOrderCauchy_iff.mpr ⟨p, hp, ?_⟩
    rintro _ ⟨T, hT, rfl⟩ n m₁ m₂ hm₁ hm₂
    exact hAp T hT n m₁ m₂ hm₁ hm₂
  have hcomp : IsSeqCollOrderComplete F := isSeqCollOrderComplete_of_isDedekindSigmaComplete F
  obtain ⟨c, hc⟩ := collOrderConvergent_iff.mp
    (hcomp.collOrderConvergent_of_isCollOrderCauchy hcoll_cauchy)
  obtain ⟨q, hq, hqc⟩ := collOrderConverges_iff.mp hc
  exact ⟨fun T ↦ c (fun n ↦ T (x n)), q, hq,
    fun T hT n ↦ hqc (fun m ↦ T (x m)) ⟨T, hT, rfl⟩ n⟩

/-- Let `E` be a seminormed ordered real vector space, `F` be a Dedekind $\sigma$-complete Banach
lattice, and `A ⊆ E →L[ℝ] F` be a norm-bounded collectively quasi-$\sigma$-Levi set of operators.
Then the operator-norm $\ell^1$-series set
`{∑' i, α i • T i | (∀ i, T i ∈ A) ∧ Summable |α| ∧ ∑' i, |α i| ≤ 1}` is collectively
quasi-$\mathrm{c}$-$\sigma$-Levi. -/
theorem IsCollQuasiSigmaLevi.tsum_smul_le_one_of_isDedekindSigmaComplete {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [Order.IsDedekindSigmaComplete F]
    {A : Set (E →L[ℝ] F)} (hA_bdd : Bornology.IsBounded A) (hA : IsCollQuasiSigmaLevi A) :
    IsCollQuasiCSigmaLevi
      {R : E →L[ℝ] F | ∃ (T : ℕ → E →L[ℝ] F) (α : ℕ → ℝ),
        (∀ i, T i ∈ A) ∧ Summable (fun i ↦ |α i|) ∧ (∑' i, |α i|) ≤ 1 ∧
          R = ∑' i, α i • T i} :=
  (hA.isCollQuasiCSigmaLevi_of_isDedekindSigmaComplete).tsum_smul_le_one hA_bdd

end OperatorSeries

/-! ### Collective Domination (`\label{collective domination}` and `\label{col-do-qLevi}`) -/

section CollectiveDomination

/-- Positivity predicate `T ∈ L_+(E, F)` on linear maps `E →ₗ[ℝ] F` (`∀ x ≥ 0, T x ≥ 0`). -/
def IsPositiveLM {E F : Type*} [AddCommMonoid E] [PartialOrder E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F] (T : E →ₗ[ℝ] F) : Prop :=
  ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x

@[simp, grind =]
theorem isPositiveLM_iff {E F : Type*} [AddCommMonoid E] [PartialOrder E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F] {T : E →ₗ[ℝ] F} :
    IsPositiveLM T ↔ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x :=
  Iff.rfl

/-- Positivity predicate `T ∈ L_+(E, F)` on continuous linear maps `E →L[ℝ] F`. -/
def IsPositiveCLM {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [PartialOrder E]
    [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    (T : E →L[ℝ] F) : Prop :=
  IsPositiveLM (T : E →ₗ[ℝ] F)

@[simp, grind =]
theorem isPositiveCLM_iff {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [PartialOrder E]
    [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    {T : E →L[ℝ] F} :
    IsPositiveCLM T ↔ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x :=
  Iff.rfl

/-- Canonical positive-cone operator order `S ≤ T` on `E →ₗ[ℝ] F`: `∀ x ≥ 0, S x ≤ T x`. -/
def OperatorLeLM {E F : Type*} [AddCommMonoid E] [PartialOrder E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    (S T : E →ₗ[ℝ] F) : Prop :=
  ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x

@[simp, grind =]
theorem operatorLeLM_iff {E F : Type*} [AddCommMonoid E] [PartialOrder E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    {S T : E →ₗ[ℝ] F} :
    OperatorLeLM S T ↔ ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x :=
  Iff.rfl

/-- Canonical positive-cone operator order `S ≤ T` on `E →L[ℝ] F`: `∀ x ≥ 0, S x ≤ T x`. -/
def OperatorLe {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [PartialOrder E]
    [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    (S T : E →L[ℝ] F) : Prop :=
  OperatorLeLM (S : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] F)

@[simp, grind =]
theorem operatorLe_iff {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [PartialOrder E]
    [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    {S T : E →L[ℝ] F} :
    OperatorLe S T ↔ ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x :=
  Iff.rfl

/-- A set `A ⊆ E →ₗ[ℝ] F` is *dominated by* `B ⊆ E →ₗ[ℝ] F` if for each `S ∈ A` there exists
`T ∈ B` with `OperatorLeLM S T` (`S ≤ T` on `E_+`). -/
def IsCollectivelyDominatedLM {E F : Type*} [AddCommMonoid E] [PartialOrder E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    (A B : Set (E →ₗ[ℝ] F)) : Prop :=
  ∀ S ∈ A, ∃ T ∈ B, OperatorLeLM S T

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollectivelyDominatedLM`. -/
theorem isCollectivelyDominatedLM_def {E F : Type*} [AddCommMonoid E] [PartialOrder E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    (A B : Set (E →ₗ[ℝ] F)) :
    IsCollectivelyDominatedLM A B = (∀ S ∈ A, ∃ T ∈ B, OperatorLeLM S T) :=
  rfl

@[simp, grind =]
theorem isCollectivelyDominatedLM_iff {E F : Type*} [AddCommMonoid E] [PartialOrder E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    {A B : Set (E →ₗ[ℝ] F)} :
    IsCollectivelyDominatedLM A B ↔ ∀ S ∈ A, ∃ T ∈ B, OperatorLeLM S T :=
  Iff.rfl

/-- Collective domination predicate on `Set (E →L[ℝ] F)`: for each `S ∈ A` there exists `T ∈ B`
with `OperatorLe S T`. -/
def IsCollectivelyDominated {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [PartialOrder E]
    [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F] [Module ℝ E] [Module ℝ F]
    (A B : Set (E →L[ℝ] F)) : Prop :=
  ∀ S ∈ A, ∃ T ∈ B, OperatorLe S T

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollectivelyDominated`. -/
theorem isCollectivelyDominated_def {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [PartialOrder E] [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F]
    [Module ℝ E] [Module ℝ F] (A B : Set (E →L[ℝ] F)) :
    IsCollectivelyDominated A B = (∀ S ∈ A, ∃ T ∈ B, OperatorLe S T) :=
  rfl

@[simp, grind =]
theorem isCollectivelyDominated_iff {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [PartialOrder E] [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F]
    [Module ℝ E] [Module ℝ F] {A B : Set (E →L[ℝ] F)} :
    IsCollectivelyDominated A B ↔ ∀ S ∈ A, ∃ T ∈ B, OperatorLe S T :=
  Iff.rfl

/-- Let `E` be a seminormed ordered space, `F` be a vector lattice, and `A, C ⊆ L_+(E, F)` be sets
of positive linear operators (`∀ S ∈ A, IsPositiveLM S`) such that `A` is dominated by `C`
(`IsCollectivelyDominatedLM A C`). If `C` is collectively quasi-$\sigma$-Levi, then `A` is also
collectively quasi-$\sigma$-Levi. -/
theorem IsCollQuasiSigmaLeviLM.of_isCollectivelyDominatedLM {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {A C : Set (E →ₗ[ℝ] F)}
    (hA_pos : ∀ S ∈ A, IsPositiveLM S)
    (hdom : IsCollectivelyDominatedLM A C)
    (hC : IsCollQuasiSigmaLeviLM C) :
    IsCollQuasiSigmaLeviLM A := by
  rw [isCollQuasiSigmaLeviLM_iff] at hC ⊢
  intro x hx hx_ball
  obtain ⟨p, hp, hCp⟩ := hC x hx hx_ball
  refine ⟨fun n ↦ p n + p n, tendstoDown_add_zero_nat hp hp, fun S hS n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  obtain ⟨T, hTC, hST⟩ := hdom S hS
  have hS_pos := hA_pos S hS
  have hd₁ : 0 ≤ x m₁ - x n := sub_nonneg.mpr (hx hm₁)
  have hd₂ : 0 ≤ x m₂ - x n := sub_nonneg.mpr (hx hm₂)
  have hS₁ : 0 ≤ S (x m₁) - S (x n) := by simpa only [map_sub] using hS_pos hd₁
  have hS₂ : 0 ≤ S (x m₂) - S (x n) := by simpa only [map_sub] using hS_pos hd₂
  have hT₁ : S (x m₁) - S (x n) ≤ T (x m₁) - T (x n) := by simpa only [map_sub] using hST hd₁
  have hT₂ : S (x m₂) - S (x n) ≤ T (x m₂) - T (x n) := by simpa only [map_sub] using hST hd₂
  calc |S (x m₁) - S (x m₂)|
      = |(S (x m₁) - S (x n)) + (S (x n) - S (x m₂))| := by abel_nf
    _ ≤ |S (x m₁) - S (x n)| + |S (x n) - S (x m₂)| := abs_add_le _ _
    _ = |S (x m₁) - S (x n)| + |S (x m₂) - S (x n)| := by rw [abs_sub_comm (S (x n)) (S (x m₂))]
    _ = (S (x m₁) - S (x n)) + (S (x m₂) - S (x n)) := by
        rw [abs_of_nonneg hS₁, abs_of_nonneg hS₂]
    _ ≤ (T (x m₁) - T (x n)) + (T (x m₂) - T (x n)) := add_le_add hT₁ hT₂
    _ ≤ |T (x m₁) - T (x n)| + |T (x m₂) - T (x n)| :=
        add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ p n + p n :=
        add_le_add (hCp T hTC n m₁ n hm₁ le_rfl) (hCp T hTC n m₂ n hm₂ le_rfl)

/-- Continuous-operator form of collective domination for collectively quasi-$\sigma$-Levi sets: if
`A` consists of positive continuous linear operators, `A` is collectively dominated by `C`, and `C`
is collectively quasi-$\sigma$-Levi, then `A` is collectively quasi-$\sigma$-Levi. -/
theorem IsCollQuasiSigmaLevi.of_isCollectivelyDominated {E F : Type*}
    [SeminormedAddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {A C : Set (E →L[ℝ] F)}
    (hA_pos : ∀ S ∈ A, IsPositiveCLM S)
    (hdom : IsCollectivelyDominated A C)
    (hC : IsCollQuasiSigmaLevi C) :
    IsCollQuasiSigmaLevi A := by
  refine IsCollQuasiSigmaLeviLM.of_isCollectivelyDominatedLM ?_ ?_ hC
  · rintro _ ⟨S, hS, rfl⟩
    exact hA_pos S hS
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨T, hTC, hST⟩ := hdom S hS
    exact ⟨(T : E →ₗ[ℝ] F), ⟨T, hTC, rfl⟩, hST⟩

end CollectiveDomination

end Papers.arxiv_2408_03686
