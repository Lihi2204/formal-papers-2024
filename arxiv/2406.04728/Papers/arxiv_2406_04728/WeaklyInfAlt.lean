module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04728.AlternatingTheory
public import Papers.arxiv_2406_04728.GeneralSubmodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Weakly Infinite-Alternating Set Functions and Bounded Decompositions

This module formalizes Section 6 (`\label{sec:strongly}`) of *Monotonic Decompositions of
Submodular Set Functions* (`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»`, under
standard Lean axioms:

1. **Finite quasi-decomposition (`\label{lem:quasi_decomposition}`)**: on a finite domain `J`,
   `ψ : Set J → ℝ` is weakly $\infty$-alternating on `Set.univ` if and only if `ψ = φ - μ` for
   an $\infty$-alternating function `φ` and a nonnegative charge `μ` on `Set.univ`
   (`isWeaklyInfAlternatingOn_univ_iff_exists_infAlternating_sub_nonnegCharge`).
2. **`7`-bounded finite decomposition (`\label{thm:weakly}`, `\label{cl:bound1}`,
   `\label{cl:bound2}`)**: normalizing the Choquet-supported difference `ψ = φ - μ` so that
   `μ {a} * choquetCoeff φ {a} = 0` for all `a : J`, proving Claims 1 and 2 via uniform subset
   averaging over `Finset.powerset`, and deducing `supNormOn Set.univ φ ≤ 6 * supNormOn Set.univ ψ`
   and `supNormOn Set.univ μ ≤ 7 * supNormOn Set.univ ψ`, hence `7`-bounded monotonic sum- and
   diff-decompositions over finite domains (`exists_cBounded_decomps_of_isWeaklyInfAlternatingOn`).
3. **General set-algebra decomposition (`\label{cor:strong2weak}`)**: via Tychonoff compactness
   transfer across finite measurable partition quotients (`GeneralSubmodular`), every bounded weakly
   $\infty$-alternating set function on an arbitrary set algebra `(J, ℬ)` decomposes as
   `ψ = φ - μ` on `ℬ` with `φ` $\infty$-alternating, `μ` a nonnegative charge, sharp norm bounds
   `supNormOn ℬ φ ≤ 6 * supNormOn ℬ ψ` and `supNormOn ℬ μ ≤ 7 * supNormOn ℬ ψ`, and `7`-bounded
   monotonic sum- and diff-decompositions (`exists_infAlternating_sub_nonnegCharge_of_weaklyInfAlt`,
   `exists_cBounded_decomps_of_isWeaklyInfAlternatingOn_algebra`).
4. **Non-weakly-`3`-alternating counterexamples (Section 6 final remark)**: for `n ≥ 3`, neither
   `sumCounterexample n` nor `diffCounterexample n` is weakly `3`-alternating (hence neither is
   weakly $\infty$-alternating).

## Main declarations

- `isWeaklyInfAlternatingOn_univ_iff_exists_infAlternating_sub_nonnegCharge`
  (`\label{lem:quasi_decomposition}`),
  `exists_normalized_infAlternating_sub_nonnegCharge`,
  `weaklyInfAlt_bound_claim1` (`\label{cl:bound1}`),
  `weaklyInfAlt_bound_claim2` (`\label{cl:bound2}`),
  `exists_sharp_infAlternating_sub_nonnegCharge_of_finite`,
  `exists_cBounded_decomps_of_isWeaklyInfAlternatingOn` (`\label{thm:weakly}`),
  `exists_infAlternating_sub_nonnegCharge_of_weaklyInfAlt` (`\label{cor:strong2weak}`),
  `exists_cBounded_decomps_of_isWeaklyInfAlternatingOn_algebra`,
  `not_isWeaklyKAlternatingOn_three_sumCounterexample`,
  `not_isWeaklyInfAlternatingOn_sumCounterexample`,
  `not_isWeaklyKAlternatingOn_three_diffCounterexample`,
  `not_isWeaklyInfAlternatingOn_diffCounterexample` (all in `namespace Papers.«arxiv-2406.04728»`).

## Source correspondence

Corresponds to Section 6 (`\label{sec:strongly}`, Lemma 6.1 `\label{lem:quasi_decomposition}`,
Theorem 6.2 `\label{thm:weakly}`, Claim `\label{cl:bound1}`, Claim `\label{cl:bound2}`,
Corollary 6.5 `\label{cor:strong2weak}`, and the final Remark) of
`decomposition.tex` (`arXiv:2406.04728`).

## Formalization notes

In the proof of Theorem 6.2 (`\label{thm:weakly}`, line 879 of `decomposition.tex`), the text says
"by decreasing $\alpha_{\{a\}}$ and increasing $\mu$ for all sets containing $a$ by the same
constant, we may assume that $\mu(a) \cdot \alpha_{\{a\}} = 0$". Since $\psi = \varphi - \mu$,
preserving the difference requires decreasing $\mu$ (not increasing it) by the same constant
$c_a = \min(\mu(\{a\}), \alpha_{\{a\}})$ on all sets containing $a$. With this sign correction,
$\mu(\{a\}) - c_a \ge 0$, $\alpha_{\{a\}} - c_a \ge 0$, their product vanishes, and $\varphi - \mu$
is preserved.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset
open scoped Function

universe u

section WeaklyInfAlternating

/-! ### 1. Finite Quasi-Decomposition (Lemma 6.1) -/

private lemma card_charge_isNonnegChargeOn {J : Type u} [Finite J] (c : ℝ) (hc : 0 ≤ c) :
    IsNonnegChargeOn Set.univ (fun X : Set J ↦ c * ((Set.toFinite X).toFinset.card : ℝ)) := by
  classical
  refine ⟨⟨by simp, fun A _ B _ hdj ↦ ?_⟩, fun X _ ↦ mul_nonneg hc (Nat.cast_nonneg _)⟩
  have hdisj : Disjoint (Set.toFinite A).toFinset (Set.toFinite B).toFinset :=
    Finset.disjoint_left.mpr fun _ hxA hxB ↦
      hdj.le_bot ⟨(Set.Finite.mem_toFinset _).mp hxA, (Set.Finite.mem_toFinset _).mp hxB⟩
  have hun : (Set.toFinite (A ∪ B)).toFinset =
      (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset := by ext x; simp
  dsimp only
  rw [hun, Finset.card_union_of_disjoint hdisj, Nat.cast_add, mul_add]

private lemma isWeaklyInfAlternatingOn_of_infAlternating_sub_charge {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ μ : Set J → ℝ} (hφ : IsInfAlternatingOn ℬ φ)
    (hμ : IsChargeOn ℬ μ) :
    IsWeaklyInfAlternatingOn ℬ (φ - μ) := by
  rw [isWeaklyInfAlternatingOn_iff]
  refine ⟨by simp [hφ.empty_eq_zero, hμ.empty_eq_zero], fun k hk ↦ ?_⟩
  rw [isWeaklyKAlternatingOn_iff]
  refine ⟨by simp [hφ.empty_eq_zero, hμ.empty_eq_zero], fun A₀ hA₀ A hA hdj ↦ ?_⟩
  rw [alternatingSum_sub]
  have h1 : alternatingSum φ A₀ A ≤ 0 :=
    (hφ.isKAlternatingOn (by omega)).alternatingSum_nonpos hA₀ hA
  have h2 : alternatingSum μ A₀ A = 0 := hμ.alternatingSum_eq_zero hℬ hk hA₀ hA hdj
  linarith

/-- **Lemma 6.1 (`\label{lem:quasi_decomposition}`)**: on a finite ground set `J`, a set function
`ψ : Set J → ℝ` is weakly $\infty$-alternating on `Set.univ` if and only if `ψ = φ - μ` for
some $\infty$-alternating function `φ` and nonnegative charge `μ` on `Set.univ`. -/
theorem isWeaklyInfAlternatingOn_univ_iff_exists_infAlternating_sub_nonnegCharge
    {J : Type u} [Finite J] (ψ : Set J → ℝ) :
    IsWeaklyInfAlternatingOn Set.univ ψ ↔
      ∃ φ μ : Set J → ℝ,
        IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧ ψ = φ - μ := by
  constructor
  · intro hψ
    let c : ℝ := 2 * supNormOn Set.univ ψ
    have hc : 0 ≤ c := mul_nonneg (by norm_num) (supNormOn_nonneg Set.univ ψ)
    let μ : Set J → ℝ := fun X ↦ c * ((Set.toFinite X).toFinset.card : ℝ)
    let φ : Set J → ℝ := ψ + μ
    have hμ : IsNonnegChargeOn Set.univ μ := card_charge_isNonnegChargeOn c hc
    have hmono : MonotoneOn φ Set.univ := by
      intro X _ Y _ hXY
      by_cases heq : X = Y
      · subst heq; exact le_rfl
      · have hsub_fin : (Set.toFinite X).toFinset ⊂ (Set.toFinite Y).toFinset :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ (Set.Finite.mem_toFinset _).mpr
            (hXY ((Set.Finite.mem_toFinset _).mp hx)),
            fun hfeq ↦ heq (by simpa using congrArg (fun S : Finset J ↦ (S : Set J)) hfeq)⟩
        have hcard_r : ((Set.toFinite X).toFinset.card : ℝ) + 1 ≤
            ((Set.toFinite Y).toFinset.card : ℝ) := by exact_mod_cast Finset.card_lt_card hsub_fin
        have hμ_diff : c ≤ μ Y - μ X := by dsimp only [μ]; nlinarith
        have hbdd := isBoundedOn_univ_of_finite ψ
        have hX_ge : ψ X ≤ supNormOn Set.univ ψ :=
          (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ X))).2
        have hY_ge : -supNormOn Set.univ ψ ≤ ψ Y :=
          (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ Y))).1
        dsimp only [φ, Pi.add_apply, c] at hμ_diff ⊢
        linarith
    have hφ : IsInfAlternatingOn Set.univ φ :=
      (isInfAlternatingOn_iff_monotoneOn_and_isWeaklyInfAlternatingOn isSetAlgebra_univ φ).mpr
        ⟨hmono, hψ.add (hμ.isChargeOn.isWeaklyInfAlternatingOn isSetAlgebra_univ)⟩
    exact ⟨φ, μ, hφ, hμ, by ext X; simp [φ]⟩
  · rintro ⟨φ, μ, hφ, hμ, rfl⟩
    exact isWeaklyInfAlternatingOn_of_infAlternating_sub_charge isSetAlgebra_univ hφ hμ.isChargeOn

/-! ### 2. Normalization and Bounded Decomposition over Finite Domains (Theorem 6.2) -/

private lemma charge_eq_sum_singletons {J : Type*} {μ : Set J → ℝ}
    (hμ : IsChargeOn Set.univ μ) (S : Finset J) :
    μ (S : Set J) = ∑ a ∈ S, μ {a} := by
  classical
  induction S using Finset.induction with
  | empty => simp [hμ.empty_eq_zero]
  | insert a S haS ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, Finset.sum_insert haS, ← ih]
    exact hμ.disjoint_union (Set.mem_univ _) (Set.mem_univ _)
      (Set.disjoint_singleton_left.mpr (by simpa using haS))

private lemma sum_hitIndicator_singleton_eq {J : Type*} [Fintype J] (c : J → ℝ) (X : Set J) :
    (∑ a : J, c a * hitIndicator {a} X) = ∑ a ∈ (Set.toFinite X).toFinset, c a := by
  classical
  have hterm : ∀ a : J, c a * hitIndicator {a} X = if a ∈ X then c a else 0 := fun a ↦ by
    by_cases ha : a ∈ X
    · rw [hitIndicator_of_nonempty ⟨a, ha, rfl⟩, mul_one, ite_eq_left_iff.mpr (fun h ↦ (h ha).elim)]
    · rw [hitIndicator_of_disjoint (Set.disjoint_singleton_right.mpr ha), mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ (ha h).elim)]
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

private lemma singleton_hitIndicator_isNonnegChargeOn {J : Type*} [Fintype J] (c : J → ℝ)
    (hc : ∀ a : J, 0 ≤ c a) :
    IsNonnegChargeOn Set.univ (fun X : Set J ↦ ∑ a : J, c a * hitIndicator {a} X) := by
  classical
  refine ⟨⟨by simp, fun A _ B _ hdj ↦ ?_⟩, fun X _ ↦ ?_⟩
  · dsimp only
    simp_rw [sum_hitIndicator_singleton_eq]
    have hdisj : Disjoint (Set.toFinite A).toFinset (Set.toFinite B).toFinset :=
      Finset.disjoint_left.mpr fun _ hxA hxB ↦
        hdj.le_bot ⟨(Set.Finite.mem_toFinset _).mp hxA, (Set.Finite.mem_toFinset _).mp hxB⟩
    have hun : (Set.toFinite (A ∪ B)).toFinset =
        (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset := by ext x; simp
    rw [hun, Finset.sum_union hdisj]
  · exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hc a) (hitIndicator_nonneg _ _)

/-- **Complementarity normalization for Theorem 6.2**: any weakly $\infty$-alternating set
function `ψ` on a finite ground type `[Fintype J]` can be decomposed as `ψ = φ - μ` with
`IsInfAlternatingOn Set.univ φ`, `IsNonnegChargeOn Set.univ μ`, and
`μ {a} * choquetCoeff φ {a} = 0` for every `a : J` (subtracting `min (μ₀ {a}) (choquetCoeff φ₀ {a})`
from both `φ₀` and `μ₀` along singleton hit indicators). -/
theorem exists_normalized_infAlternating_sub_nonnegCharge {J : Type u} [Fintype J]
    {ψ : Set J → ℝ} (hψ : IsWeaklyInfAlternatingOn Set.univ ψ) :
    ∃ φ μ : Set J → ℝ,
      IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧ ψ = φ - μ ∧
        ∀ a : J, μ {a} * choquetCoeff φ {a} = 0 := by
  classical
  obtain ⟨φ₀, μ₀, hφ₀, hμ₀, hdec₀⟩ :=
    (isWeaklyInfAlternatingOn_univ_iff_exists_infAlternating_sub_nonnegCharge ψ).mp hψ
  let c : J → ℝ := fun a ↦ min (μ₀ {a}) (choquetCoeff φ₀ {a})
  have hc_nn : ∀ a : J, 0 ≤ c a := fun a ↦
    le_min (hμ₀.nonneg (Set.mem_univ ({a} : Set J))) (hφ₀.choquetCoeff_nonneg {a})
  have hc_le_μ : ∀ a : J, c a ≤ μ₀ {a} := fun a ↦ min_le_left _ _
  have hc_le_α : ∀ a : J, c a ≤ choquetCoeff φ₀ {a} := fun a ↦ min_le_right _ _
  let δ : Set J → ℝ := fun X ↦ ∑ a : J, c a * hitIndicator {a} X
  let α : Finset J → ℝ := fun A ↦
    choquetCoeff φ₀ A - ∑ a : J, if ({a} : Finset J) = A then c a else 0
  let φ : Set J → ℝ := φ₀ - δ
  let μ : Set J → ℝ := μ₀ - δ
  have hδ_chg : IsNonnegChargeOn Set.univ δ := singleton_hitIndicator_isNonnegChargeOn c hc_nn
  have hα_nn : ∀ A : Finset J, 0 ≤ α A := fun A ↦ by
    dsimp only [α]
    by_cases hsing : ∃ a : J, ({a} : Finset J) = A
    · obtain ⟨a, ha⟩ := hsing
      have hfilt : (Finset.univ.filter fun b : J ↦ ({b} : Finset J) = A) = {a} := by
        ext b; simp [← ha]
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton, ← ha]
      exact sub_nonneg.mpr (hc_le_α a)
    · push Not at hsing
      have hsum : (∑ b : J, if ({b} : Finset J) = A then c b else 0) = 0 := by simp [hsing]
      rw [hsum, sub_zero]
      exact hφ₀.choquetCoeff_nonneg A
  have hδ_expand : ∀ X : Set J, δ X =
      ∑ A ∈ (Finset.univ : Finset (Finset J)).erase ∅,
        (∑ a : J, if ({a} : Finset J) = A then c a else 0) * hitIndicator (A : Set J) X := by
    intro X
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmem : ({a} : Finset J) ∈ (Finset.univ : Finset (Finset J)).erase ∅ :=
      Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty a, Finset.mem_univ _⟩
    have hite : ∀ A : Finset J,
        (if ({a} : Finset J) = A then c a else 0) * hitIndicator (A : Set J) X =
        if A = {a} then c a * hitIndicator ({a} : Set J) X else 0 := fun A ↦ by
      by_cases hAa : A = {a}
      · subst hAa; simp
      · simp [hAa, Ne.symm hAa]
    simp_rw [hite, Finset.sum_ite_eq' _ ({a} : Finset J), hmem]
    simp only [↓reduceIte]
  have hφ_rep : ∀ X : Set J, φ X =
      ∑ A ∈ (Finset.univ : Finset (Finset J)).erase ∅, α A * hitIndicator (A : Set J) X := by
    intro X
    change φ₀ X - δ X = _
    rw [← sum_choquetCoeff_hitIndicator hφ₀.empty_eq_zero X, hδ_expand X, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun A _ ↦ by dsimp only [α]; ring
  have hφ : IsInfAlternatingOn Set.univ φ := by
    rw [funext hφ_rep]
    exact isInfAlternatingOn_sum _ α (fun A _ ↦ hα_nn A) _
      fun A _ ↦ isInfAlternatingOn_hitIndicator Set.univ (A : Set J)
  have hμ : IsNonnegChargeOn Set.univ μ := by
    refine ⟨hμ₀.isChargeOn.sub hδ_chg.isChargeOn, fun X _ ↦ ?_⟩
    change 0 ≤ μ₀ X - δ X
    dsimp only [δ]
    rw [sum_hitIndicator_singleton_eq]
    have hcoe : (↑(Set.toFinite X).toFinset : Set J) = X := by simp
    have hμ₀_X : μ₀ X = ∑ a ∈ (Set.toFinite X).toFinset, μ₀ {a} := by
      rw [← charge_eq_sum_singletons hμ₀.isChargeOn, hcoe]
    rw [hμ₀_X, sub_nonneg]
    exact Finset.sum_le_sum fun a _ ↦ hc_le_μ a
  have hdec : ψ = φ - μ := by
    ext X; have hX := congrFun hdec₀ X; simp only [Pi.sub_apply, φ, μ, δ] at hX ⊢; linarith
  refine ⟨φ, μ, hφ, hμ, hdec, fun a ↦ ?_⟩
  have hα_eq : choquetCoeff φ {a} = α {a} :=
    (eq_choquetCoeff_of_sum_hitIndicator hφ_rep ⟨a, Finset.mem_singleton_self a⟩).symm
  have hα_val : α {a} = choquetCoeff φ₀ {a} - c a := by
    have hfilt : (Finset.univ.filter fun b : J ↦ ({b} : Finset J) = {a}) = {a} := by ext b; simp
    dsimp only [α]; rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
  have hδ_a : δ {a} = c a := by
    have hfin : (Set.toFinite ({a} : Set J)).toFinset = {a} := by ext x; simp
    dsimp only [δ]; rw [sum_hitIndicator_singleton_eq, hfin, Finset.sum_singleton]
  have hμ_a : μ {a} = μ₀ {a} - c a := by change μ₀ {a} - δ {a} = _; rw [hδ_a]
  rw [hα_eq, hα_val, hμ_a]
  dsimp only [c]
  rcases le_total (μ₀ {a}) (choquetCoeff φ₀ {a}) with hle | hle
  · simp [min_eq_left hle]
  · simp [min_eq_right hle]

/-- **Claim 1 (`\label{cl:bound1}`)** of Theorem 6.2: if `ψ = φ - μ` on a finite ground set `J`,
then `|φ Set.univ - μ Set.univ| ≤ supNormOn Set.univ ψ`. -/
theorem weaklyInfAlt_bound_claim1 {J : Type u} [Finite J] {ψ φ μ : Set J → ℝ} (hdec : ψ = φ - μ) :
    |φ Set.univ - μ Set.univ| ≤ supNormOn Set.univ ψ := by
  have hU : ψ Set.univ = φ Set.univ - μ Set.univ := congrFun hdec Set.univ
  rw [← hU]
  exact abs_le_supNormOn (isBoundedOn_univ_of_finite ψ) (Set.mem_univ Set.univ)

private lemma two_mul_card_powerset_mem {J : Type*} [DecidableEq J]
    (J' : Finset J) {a : J} (ha : a ∈ J') :
    2 * (J'.powerset.filter fun X : Finset J ↦ a ∈ X).card = 2 ^ J'.card := by
  let S₁ := J'.powerset.filter fun X : Finset J ↦ a ∈ X
  let S₂ := J'.powerset.filter fun X : Finset J ↦ a ∉ X
  have hsum : S₁.card + S₂.card = 2 ^ J'.card := by
    rw [← Finset.card_powerset J']
    exact J'.powerset.card_filter_add_card_filter_not (fun X ↦ a ∈ X)
  have heq : S₂.card = S₁.card := by
    refine Finset.card_bij (fun X _ ↦ insert a X) (fun X hX ↦ ?_) (fun X₁ hX₁ X₂ hX₂ h ↦ ?_)
      (fun Y hY ↦ ?_)
    · simp only [S₂, Finset.mem_filter, Finset.mem_powerset] at hX
      simp only [S₁, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset_iff.mpr ⟨ha, hX.1⟩, Finset.mem_insert_self a X⟩
    · simp only [S₂, Finset.mem_filter] at hX₁ hX₂
      have he := congrArg (fun S : Finset J ↦ S.erase a) h
      rwa [Finset.erase_insert hX₁.2, Finset.erase_insert hX₂.2] at he
    · simp only [S₁, Finset.mem_filter, Finset.mem_powerset] at hY
      exact ⟨Y.erase a, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a Y).trans hY.1),
          Finset.notMem_erase a Y⟩, Finset.insert_erase hY.2⟩
  change S₂.card = S₁.card at heq; change 2 * S₁.card = 2 ^ J'.card; omega

private lemma three_pow_card_le_four_card_powerset_hit {J : Type*} [DecidableEq J]
    (J' A : Finset J) (hAJ' : A ⊆ J') (hAcard : 2 ≤ A.card) :
    3 * 2 ^ J'.card ≤ 4 * (J'.powerset.filter fun X : Finset J ↦ (A ∩ X).Nonempty).card := by
  let T₁ := J'.powerset.filter fun X : Finset J ↦ (A ∩ X).Nonempty
  let T₂ := J'.powerset.filter fun X : Finset J ↦ ¬ (A ∩ X).Nonempty
  have hsum : T₁.card + T₂.card = 2 ^ J'.card := by
    rw [← Finset.card_powerset J']
    exact J'.powerset.card_filter_add_card_filter_not (fun X ↦ (A ∩ X).Nonempty)
  have hT₂_eq : T₂ = (J' \ A).powerset := by
    ext X
    simp only [T₂, Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.subset_sdiff, Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm A X]
  have hsplit : J'.card = (J' \ A).card + A.card := by
    have := Finset.card_sdiff_add_card_eq_card hAJ'; omega
  have h4 : 4 * T₂.card ≤ 2 ^ J'.card := by
    rw [hT₂_eq, Finset.card_powerset, hsplit, pow_add, mul_comm (2 ^ (J' \ A).card)]
    exact Nat.mul_le_mul_right _
      (calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ A.card := Nat.pow_le_pow_right (by decide) hAcard)
  change 3 * 2 ^ J'.card ≤ 4 * T₁.card; omega

/-- **Claim 2 (`\label{cl:bound2}`)** of Theorem 6.2: under the complementarity condition
`∀ a : J, μ {a} * choquetCoeff φ {a} = 0`, uniform subset averaging over the support of `μ` gives
`(3 / 4 : ℝ) * φ Set.univ - (1 / 2 : ℝ) * μ Set.univ ≤ supNormOn Set.univ ψ`. -/
theorem weaklyInfAlt_bound_claim2 {J : Type u} [Fintype J] {ψ φ μ : Set J → ℝ}
    (hφ : IsInfAlternatingOn Set.univ φ) (hμ : IsNonnegChargeOn Set.univ μ) (hdec : ψ = φ - μ)
    (hnorm : ∀ a : J, μ {a} * choquetCoeff φ {a} = 0) :
    (3 / 4 : ℝ) * φ Set.univ - (1 / 2 : ℝ) * μ Set.univ ≤ supNormOn Set.univ ψ := by
  classical
  let J' : Finset J := Finset.univ.filter fun a : J ↦ μ {a} ≠ 0
  let J'' : Finset J := J'ᶜ
  let 𝒜' : Finset (Finset J) := (Finset.univ.erase ∅).filter fun A : Finset J ↦ A ⊆ J'
  let 𝒜'' : Finset (Finset J) := (Finset.univ.erase ∅).filter fun A : Finset J ↦ ¬ A ⊆ J'
  let φ' : Set J → ℝ := fun X ↦ ∑ A ∈ 𝒜', choquetCoeff φ A * hitIndicator (A : Set J) X
  have hμ_J'' : μ (J'' : Set J) = 0 := by
    rw [charge_eq_sum_singletons hμ.isChargeOn]
    exact Finset.sum_eq_zero fun a ha ↦ by
      by_contra hne; exact Finset.mem_compl.mp ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
  have hμ_univ : μ Set.univ = μ (J' : Set J) := by
    have hun : (J' : Set J) ∪ (J'' : Set J) = Set.univ := by ext a; simp [J'']
    have hdj : Disjoint (J' : Set J) (J'' : Set J) := by
      rw [Finset.disjoint_coe]; exact disjoint_compl_right
    have heq := hμ.isChargeOn.disjoint_union (Set.mem_univ (J' : Set J))
      (Set.mem_univ (J'' : Set J)) hdj
    rw [hun, hμ_J'', add_zero] at heq; exact heq
  have hφ'_univ : φ' Set.univ = ∑ A ∈ 𝒜', choquetCoeff φ A := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAne : (A : Set J).Nonempty := Finset.coe_nonempty.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).1)
    rw [hitIndicator_univ_of_nonempty hAne, mul_one]
  have hφ_split : φ Set.univ - φ' Set.univ = ∑ A ∈ 𝒜'', choquetCoeff φ A := by
    have hsum := sum_choquetCoeff_hitIndicator hφ.empty_eq_zero (Set.univ : Set J)
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (∅ : Finset J))
      (fun A : Finset J ↦ A ⊆ J') (fun A ↦ choquetCoeff φ A * hitIndicator (A : Set J) Set.univ)
    have hsum2 : ∑ A ∈ 𝒜'', choquetCoeff φ A * hitIndicator (A : Set J) Set.univ =
        ∑ A ∈ 𝒜'', choquetCoeff φ A := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAne : (A : Set J).Nonempty := Finset.coe_nonempty.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).1)
      rw [hitIndicator_univ_of_nonempty hAne, mul_one]
    change (∑ A ∈ 𝒜', choquetCoeff φ A * hitIndicator (A : Set J) Set.univ) +
      ∑ A ∈ 𝒜'', choquetCoeff φ A * hitIndicator (A : Set J) Set.univ = _ at hpart
    rw [hsum, hsum2] at hpart
    change φ' Set.univ + ∑ A ∈ 𝒜'', choquetCoeff φ A = φ Set.univ at hpart; linarith
  have hφ'_le_φ : φ' Set.univ ≤ φ Set.univ := by
    have hnn : 0 ≤ ∑ A ∈ 𝒜'', choquetCoeff φ A :=
      Finset.sum_nonneg fun A _ ↦ hφ.choquetCoeff_nonneg A
    linarith
  have hpow_φ' : (2 : ℝ) ^ J'.card * ((3 / 4 : ℝ) * φ' Set.univ) ≤
      ∑ X ∈ J'.powerset, φ' (X : Set J) := by
    rw [hφ'_univ, Finset.mul_sum, Finset.mul_sum]
    have hswap : (∑ X ∈ J'.powerset, φ' (X : Set J)) =
        ∑ A ∈ 𝒜', ∑ X ∈ J'.powerset, choquetCoeff φ A * hitIndicator (A : Set J) (X : Set J) := by
      simp_rw [φ']; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun A hA ↦ ?_
    have hA_mem := Finset.mem_filter.mp hA
    have hAne : A.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA_mem.1).1
    have hAJ' : A ⊆ J' := hA_mem.2
    have hhit_sum : ∑ X ∈ J'.powerset, choquetCoeff φ A * hitIndicator (A : Set J) (X : Set J) =
        choquetCoeff φ A *
          ((J'.powerset.filter fun X : Finset J ↦ (A ∩ X).Nonempty).card : ℝ) := by
      have hterm : ∀ X : Finset J,
          choquetCoeff φ A * hitIndicator (A : Set J) (X : Set J) =
            if (A ∩ X).Nonempty then choquetCoeff φ A else 0 := fun X ↦ by
        have hiff : ((X : Set J) ∩ (A : Set J)).Nonempty ↔ (A ∩ X).Nonempty := by
          rw [← Finset.coe_inter, Finset.coe_nonempty, Finset.inter_comm]
        by_cases hAX : (A ∩ X).Nonempty
        · rw [hitIndicator_of_nonempty (hiff.mpr hAX), mul_one,
            ite_eq_left_iff.mpr fun h ↦ (h hAX).elim]
        · rw [hitIndicator_of_disjoint (Set.disjoint_iff_inter_eq_empty.mpr
            (Set.not_nonempty_iff_eq_empty.mp (mt hiff.mp hAX))), mul_zero,
            ite_eq_right_iff.mpr fun h ↦ (hAX h).elim]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hhit_sum]
    rcases Nat.lt_or_ge A.card 2 with hcard_lt | hcard_ge
    · have hcard1 : A.card = 1 := by have hpos : 0 < A.card := Finset.card_pos.mpr hAne; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hμa : μ {a} ≠ 0 := (Finset.mem_filter.mp (hAJ' (Finset.mem_singleton_self a))).2
      have hα0 : choquetCoeff φ {a} = 0 := (mul_eq_zero.mp (hnorm a)).resolve_left hμa
      simp [hα0]
    · have hreal : (3 : ℝ) * (2 : ℝ) ^ J'.card ≤
          4 * ((J'.powerset.filter fun X : Finset J ↦ (A ∩ X).Nonempty).card : ℝ) := by
        exact_mod_cast three_pow_card_le_four_card_powerset_hit J' A hAJ' hcard_ge
      have hineq : (3 / 4 : ℝ) * (2 : ℝ) ^ J'.card ≤
          ((J'.powerset.filter fun X : Finset J ↦ (A ∩ X).Nonempty).card : ℝ) := by linarith
      calc (2 : ℝ) ^ J'.card * ((3 / 4 : ℝ) * choquetCoeff φ A)
          = choquetCoeff φ A * ((3 / 4 : ℝ) * (2 : ℝ) ^ J'.card) := by ring
        _ ≤ choquetCoeff φ A *
            ((J'.powerset.filter fun X : Finset J ↦ (A ∩ X).Nonempty).card : ℝ) :=
          mul_le_mul_of_nonneg_left hineq (hφ.choquetCoeff_nonneg A)
  have hpow_μ : ∑ X ∈ J'.powerset, μ (X : Set J) =
      (2 : ℝ) ^ J'.card * ((1 / 2 : ℝ) * μ Set.univ) := by
    rw [hμ_univ, charge_eq_sum_singletons hμ.isChargeOn J', Finset.mul_sum, Finset.mul_sum]
    have hexp : ∀ X ∈ J'.powerset, μ (X : Set J) =
        ∑ a ∈ J', if a ∈ X then μ {a} else 0 := fun X hX ↦ by
      have hfilt : J'.filter (fun a ↦ a ∈ X) = X := by
        ext a; rw [Finset.mem_filter, and_iff_right_of_imp fun ha ↦ Finset.mem_powerset.mp hX ha]
      rw [charge_eq_sum_singletons hμ.isChargeOn X, ← Finset.sum_filter, hfilt]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2r : 2 * ((J'.powerset.filter fun X : Finset J ↦ a ∈ X).card : ℝ) =
        (2 : ℝ) ^ J'.card := by exact_mod_cast two_mul_card_powerset_mem J' ha
    have h12 : ((J'.powerset.filter fun X : Finset J ↦ a ∈ X).card : ℝ) =
        (2 : ℝ) ^ J'.card * (1 / 2 : ℝ) := by linarith
    rw [h12]; ring
  have hsum_ineq : (2 : ℝ) ^ J'.card * ((3 / 4 : ℝ) * φ' Set.univ - (1 / 2 : ℝ) * μ Set.univ) ≤
      ∑ X ∈ J'.powerset, (φ' (X : Set J) - μ (X : Set J)) := by
    rw [Finset.sum_sub_distrib, hpow_μ]; linarith
  have hex_T : ∃ T ∈ J'.powerset,
      (3 / 4 : ℝ) * φ' Set.univ - (1 / 2 : ℝ) * μ Set.univ ≤ φ' (T : Set J) - μ (T : Set J) := by
    by_contra hnone; push Not at hnone
    have hlt := Finset.sum_lt_sum (fun X hX ↦ (hnone X hX).le)
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _),
        hnone ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))⟩
    have hconst : ∑ _X ∈ J'.powerset, ((3 / 4 : ℝ) * φ' Set.univ - (1 / 2 : ℝ) * μ Set.univ) =
        (2 : ℝ) ^ J'.card * ((3 / 4 : ℝ) * φ' Set.univ - (1 / 2 : ℝ) * μ Set.univ) := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; rfl
    linarith
  obtain ⟨T, hTJ', hT⟩ := hex_T
  have hTJ'_set : T ⊆ J' := Finset.mem_powerset.mp hTJ'
  have hφ_TJ'' : φ ((T : Set J) ∪ (J'' : Set J)) =
      φ' (T : Set J) + (φ Set.univ - φ' Set.univ) := by
    rw [← sum_choquetCoeff_hitIndicator hφ.empty_eq_zero ((T : Set J) ∪ (J'' : Set J))]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (∅ : Finset J))
      (fun A : Finset J ↦ A ⊆ J')
      (fun A ↦ choquetCoeff φ A * hitIndicator (A : Set J) ((T : Set J) ∪ (J'' : Set J)))
    rw [← hpart]
    have h1 : ∑ A ∈ 𝒜', choquetCoeff φ A * hitIndicator (A : Set J) ((T : Set J) ∪ (J'' : Set J)) =
        φ' (T : Set J) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAJ' : A ⊆ J' := (Finset.mem_filter.mp hA).2
      have hdj_A_J'' : Disjoint (J'' : Set J) (A : Set J) := Set.disjoint_left.mpr fun x hx'' hxA ↦
        (by simpa [J''] using Finset.mem_coe.mp hx'' : x ∉ J') (hAJ' (Finset.mem_coe.mp hxA))
      have hinter : (((T : Set J) ∪ (J'' : Set J)) ∩ (A : Set J)) = (T : Set J) ∩ (A : Set J) := by
        rw [Set.union_inter_distrib_right, hdj_A_J''.inter_eq, Set.union_empty]
      simp only [hitIndicator_def, hinter]
    have h2 : ∑ A ∈ 𝒜'', choquetCoeff φ A * hitIndicator (A : Set J) ((T : Set J) ∪ (J'' : Set J)) =
        ∑ A ∈ 𝒜'', choquetCoeff φ A := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      obtain ⟨x, hxA, hxnotJ'⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hA).2
      have hxJ'' : x ∈ (J'' : Set J) := Finset.mem_coe.mpr (by simpa [J''] using hxnotJ')
      rw [hitIndicator_of_nonempty ⟨x, Or.inr hxJ'', Finset.mem_coe.mpr hxA⟩, mul_one]
    rw [h1, h2, hφ_split]
  have hμ_TJ'' : μ ((T : Set J) ∪ (J'' : Set J)) = μ (T : Set J) := by
    have hdj : Disjoint (T : Set J) (J'' : Set J) := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      exact fun x hxT hx'' ↦ (by simpa [J''] using hx'' : x ∉ J') (hTJ'_set hxT)
    rw [hμ.isChargeOn.disjoint_union (Set.mem_univ _) (Set.mem_univ _) hdj, hμ_J'', add_zero]
  have hψ_TJ'' : ψ ((T : Set J) ∪ (J'' : Set J)) ≤ supNormOn Set.univ ψ :=
    (le_abs_self _).trans (abs_le_supNormOn (isBoundedOn_univ_of_finite ψ) (Set.mem_univ _))
  have hdec_TJ'' := congrFun hdec ((T : Set J) ∪ (J'' : Set J))
  rw [hdec_TJ'', Pi.sub_apply, hφ_TJ'', hμ_TJ''] at hψ_TJ''
  linarith

/-- **Sharp `6, 7` finite decomposition (Theorem 6.2)**: every weakly $\infty$-alternating
function `ψ` on a finite ground type `J : Type u` decomposes as `ψ = φ - μ` with `φ`
$\infty$-alternating, `μ` a nonnegative charge, `supNormOn Set.univ φ ≤ 6 * supNormOn Set.univ ψ`,
and `supNormOn Set.univ μ ≤ 7 * supNormOn Set.univ ψ`. -/
theorem exists_sharp_infAlternating_sub_nonnegCharge_of_finite {J : Type u} [Finite J]
    {ψ : Set J → ℝ} (hψ : IsWeaklyInfAlternatingOn Set.univ ψ) :
    ∃ φ μ : Set J → ℝ,
      IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧ ψ = φ - μ ∧
        supNormOn Set.univ φ ≤ 6 * supNormOn Set.univ ψ ∧
        supNormOn Set.univ μ ≤ 7 * supNormOn Set.univ ψ := by
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨φ, μ, hφ, hμ, hdec, hnorm⟩ := exists_normalized_infAlternating_sub_nonnegCharge hψ
  have hc1 := weaklyInfAlt_bound_claim1 hdec
  have hc2 := weaklyInfAlt_bound_claim2 hφ hμ hdec hnorm
  have hφ_univ : φ Set.univ ≤ 6 * supNormOn Set.univ ψ := by
    rcases le_total ((7 / 6 : ℝ) * φ Set.univ) (μ Set.univ) with hle | hle
    · have h1 : μ Set.univ - φ Set.univ ≤ supNormOn Set.univ ψ := by
        have := (abs_le.mp hc1).1; linarith
      linarith
    · linarith
  have hmono_φ : MonotoneOn φ Set.univ := hφ.monotoneOn isSetAlgebra_univ
  have hφ_norm : supNormOn Set.univ φ ≤ 6 * supNormOn Set.univ ψ := by
    refine supNormOn_le_of_nonneg (mul_nonneg (by norm_num) (supNormOn_nonneg Set.univ ψ))
      fun X _ ↦ ?_
    have h0 : 0 ≤ φ X := hφ.empty_eq_zero ▸
      hmono_φ (Set.mem_univ ∅) (Set.mem_univ X) (Set.empty_subset X)
    rw [abs_of_nonneg h0]
    exact (hmono_φ (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X)).trans hφ_univ
  have hμ_norm : supNormOn Set.univ μ ≤ 7 * supNormOn Set.univ ψ := by
    have hμeq : μ = φ - ψ := by
      ext X; have hX := congrFun hdec X; simp only [Pi.sub_apply] at hX ⊢; linarith
    have hsub := hμeq ▸ supNormOn_sub_le (isBoundedOn_univ_of_finite φ)
      (isBoundedOn_univ_of_finite ψ)
    linarith
  exact ⟨φ, μ, hφ, hμ, hdec, hφ_norm, hμ_norm⟩

/-- **Theorem 6.2 (`\label{thm:weakly}`)**: every weakly $\infty$-alternating set function `ψ`
over a finite domain `J` has `7`-bounded monotonic sum- and diff-decompositions (given by
`ψ = φ + (-μ)` and `ψ = φ - μ` with `φ` $\infty$-alternating and `μ` a nonnegative charge). -/
theorem exists_cBounded_decomps_of_isWeaklyInfAlternatingOn {J : Type u} [Finite J]
    {ψ : Set J → ℝ} (hψ : IsWeaklyInfAlternatingOn Set.univ ψ) :
    ∃ φ μ : Set J → ℝ,
      IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧
        IsCBoundedSumDecompOn Set.univ 7 ψ φ (-μ) ∧
        IsCBoundedDiffDecompOn Set.univ 7 ψ φ μ := by
  obtain ⟨φ, μ, hφ, hμ, hdec, hφ_norm, hμ_norm⟩ :=
    exists_sharp_infAlternating_sub_nonnegCharge_of_finite hψ
  have hbφ : IsBoundedOn Set.univ φ := isBoundedOn_univ_of_finite φ
  have hbμ : IsBoundedOn Set.univ μ := isBoundedOn_univ_of_finite μ
  have hφ_7 : supNormOn Set.univ φ ≤ 7 * supNormOn Set.univ ψ := by
    have := supNormOn_nonneg Set.univ ψ; linarith
  have hsum : IsSumDecompOn Set.univ ψ φ (-μ) :=
    (isSumDecompOn_iff Set.univ ψ φ (-μ)).mpr
      ⟨hφ.isSubmodularOn isSetAlgebra_univ,
        (hμ.isChargeOn.isModularOn isSetAlgebra_univ).neg.isSubmodularOn,
        hφ.monotoneOn isSetAlgebra_univ,
        (antitoneOn_neg_iff μ Set.univ).mpr (hμ.monotoneOn isSetAlgebra_univ),
        hφ.empty_eq_zero, by simp [hμ.isChargeOn.empty_eq_zero],
        fun X _ ↦ by simp [hdec, sub_eq_add_neg]⟩
  have hdiff : IsDiffDecompOn Set.univ ψ φ μ :=
    (isDiffDecompOn_iff Set.univ ψ φ μ).mpr
      ⟨hφ.isSubmodularOn isSetAlgebra_univ, hμ.isSubmodularOn isSetAlgebra_univ,
        hφ.monotoneOn isSetAlgebra_univ, hμ.monotoneOn isSetAlgebra_univ,
        hφ.empty_eq_zero, hμ.isChargeOn.empty_eq_zero, fun X _ ↦ congrFun hdec X⟩
  exact ⟨φ, μ, hφ, hμ,
    ⟨hsum, hbφ, hbμ.neg, hφ_7, by simpa [supNormOn_neg] using hμ_norm⟩,
    ⟨hdiff, hbφ, hbμ, hφ_7, hμ_norm⟩⟩

/-! ### 3. General Set-Algebra Decomposition via Compactness (Corollary 6.5) -/

/-- **Corollary 6.5 (`\label{cor:strong2weak}`)**: on any set algebra `(J, ℬ)`, every bounded
weakly $\infty$-alternating set function `ψ` decomposes on `ℬ` as `ψ X = φ X - μ X` for an
$\infty$-alternating function `φ` and a nonnegative charge `μ` on `ℬ`, with
`supNormOn ℬ φ ≤ 6 * supNormOn ℬ ψ` and `supNormOn ℬ μ ≤ 7 * supNormOn ℬ ψ`. -/
theorem exists_infAlternating_sub_nonnegCharge_of_weaklyInfAlt
    {J : Type u} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {ψ : Set J → ℝ}
    (hbdd : IsBoundedOn ℬ ψ) (hψ : IsWeaklyInfAlternatingOn ℬ ψ) :
    ∃ φ μ : Set J → ℝ,
      IsInfAlternatingOn ℬ φ ∧ IsNonnegChargeOn ℬ μ ∧
        (∀ X ∈ ℬ, ψ X = φ X - μ X) ∧ IsBoundedOn ℬ φ ∧ IsBoundedOn ℬ μ ∧
        supNormOn ℬ φ ≤ 6 * supNormOn ℬ ψ ∧ supNormOn ℬ μ ≤ 7 * supNormOn ℬ ψ := by
  refine exists_infAlternating_sub_nonnegCharge_of_partitionQuotient_two_bounds hℬ hbdd
    (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 7) fun Q hQ ↦ ?_
  obtain ⟨φq, μq, hφq, hμq, hdecq, hn₁, hn₂⟩ :=
    exists_sharp_infAlternating_sub_nonnegCharge_of_finite (hψ.partitionQuotient hℬ hQ)
  exact ⟨φq, μq, hφq, hμq, fun A ↦ congrFun hdecq A, hn₁, hn₂⟩

/-- Every bounded weakly $\infty$-alternating set function on an arbitrary set algebra `(J, ℬ)`
admits `7`-bounded monotonic sum- and diff-decompositions `ψ = φ + (-μ)` and `ψ = φ - μ` on `ℬ`
with `φ` $\infty$-alternating and `μ` a nonnegative charge. -/
theorem exists_cBounded_decomps_of_isWeaklyInfAlternatingOn_algebra
    {J : Type u} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {ψ : Set J → ℝ}
    (hbdd : IsBoundedOn ℬ ψ) (hψ : IsWeaklyInfAlternatingOn ℬ ψ) :
    ∃ φ μ : Set J → ℝ,
      IsInfAlternatingOn ℬ φ ∧ IsNonnegChargeOn ℬ μ ∧
        IsCBoundedSumDecompOn ℬ 7 ψ φ (-μ) ∧
        IsCBoundedDiffDecompOn ℬ 7 ψ φ μ := by
  obtain ⟨φ, μ, hφ, hμ, hdec, hbφ, hbμ, hφ_norm, hμ_norm⟩ :=
    exists_infAlternating_sub_nonnegCharge_of_weaklyInfAlt hℬ hbdd hψ
  have hφ_7 : supNormOn ℬ φ ≤ 7 * supNormOn ℬ ψ := by
    have := supNormOn_nonneg ℬ ψ; linarith
  have hsum : IsSumDecompOn ℬ ψ φ (-μ) :=
    (isSumDecompOn_iff ℬ ψ φ (-μ)).mpr
      ⟨hφ.isSubmodularOn hℬ, (hμ.isChargeOn.isModularOn hℬ).neg.isSubmodularOn,
        hφ.monotoneOn hℬ, (antitoneOn_neg_iff μ ℬ).mpr (hμ.monotoneOn hℬ),
        hφ.empty_eq_zero, by simp [hμ.isChargeOn.empty_eq_zero],
        fun X hX ↦ by simp [hdec X hX, sub_eq_add_neg]⟩
  have hdiff : IsDiffDecompOn ℬ ψ φ μ :=
    (isDiffDecompOn_iff ℬ ψ φ μ).mpr
      ⟨hφ.isSubmodularOn hℬ, hμ.isSubmodularOn hℬ,
        hφ.monotoneOn hℬ, hμ.monotoneOn hℬ,
        hφ.empty_eq_zero, hμ.isChargeOn.empty_eq_zero, hdec⟩
  exact ⟨φ, μ, hφ, hμ,
    ⟨hsum, hbφ, hbμ.neg, hφ_7, by simpa [supNormOn_neg] using hμ_norm⟩,
    ⟨hdiff, hbφ, hbμ, hφ_7, hμ_norm⟩⟩

/-! ### 4. Section 6 Final Remark: Non-Weakly-3-Alternating Counterexamples -/

private lemma alternatingSum_three {α : Type*} (φ : Set α → ℝ) (A₀ : Set α)
    (A : Fin 3 → Set α) :
    alternatingSum φ A₀ A =
      φ A₀ - φ (A₀ ∪ A 0) - φ (A₀ ∪ A 1) + φ (A₀ ∪ A 0 ∪ A 1) -
        (φ (A₀ ∪ A 2) - φ (A₀ ∪ A 2 ∪ A 0) - φ (A₀ ∪ A 2 ∪ A 1) +
          φ (A₀ ∪ A 2 ∪ A 0 ∪ A 1)) := by
  rw [alternatingSum_succ, alternatingSum_two, alternatingSum_two]
  rfl

private lemma pairwise_disjoint_cons_three {α : Type*} (A₁ A₂ A₃ : Set α)
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃) :
    Pairwise (Disjoint on Fin.cons (∅ : Set α) ![A₁, A₂, A₃]) := by
  rw [pairwise_disjoint_cons_iff]
  refine ⟨fun _ ↦ disjoint_bot_left, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact h12 | exact h13 | exact h23 |
      exact h12.symm | exact h13.symm | exact h23.symm

/-- **Section 6 Final Remark (first part)**: for every `3 ≤ n`, `sumCounterexample n` is not
weakly `3`-alternating on `Set.univ` (witnessed by `A₀ = ∅`, `A₁ = {0, n}`, `A₂ = {1, n + 1}`,
and `A₃ = {i | 2 ≤ i < n}`, which give `alternatingSum = 1 > 0`). -/
theorem not_isWeaklyKAlternatingOn_three_sumCounterexample {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsWeaklyKAlternatingOn Set.univ 3 (sumCounterexample n) := by
  intro hw
  let e0 : Fin (2 * n) := ⟨0, by omega⟩
  let e1 : Fin (2 * n) := ⟨1, by omega⟩
  let e2 : Fin (2 * n) := ⟨2, by omega⟩
  let en : Fin (2 * n) := ⟨n, by omega⟩
  let en1 : Fin (2 * n) := ⟨n + 1, by omega⟩
  let A₁ : Set (Fin (2 * n)) := {e0, en}
  let A₂ : Set (Fin (2 * n)) := {e1, en1}
  let A₃ : Set (Fin (2 * n)) := {i : Fin (2 * n) | 2 ≤ i.1 ∧ i.1 < n}
  have h12d : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun x hx hy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with h | h <;>
      (have hv := congrArg Fin.val h; dsimp [e0, e1, en, en1] at hv; omega)
  have h13d : Disjoint A₁ A₃ := Set.disjoint_left.mpr fun x hx hx3 ↦ by
    simp only [A₃, Set.mem_ofPred_eq] at hx3
    rcases hx with rfl | rfl <;> (dsimp [e0, en] at hx3; omega)
  have h23d : Disjoint A₂ A₃ := Set.disjoint_left.mpr fun x hx hx3 ↦ by
    simp only [A₃, Set.mem_ofPred_eq] at hx3
    rcases hx with rfl | rfl <;> (dsimp [e1, en1] at hx3; omega)
  have hle := ((isWeaklyKAlternatingOn_iff ..).mp hw).2
    (Set.mem_univ (∅ : Set (Fin (2 * n)))) ![A₁, A₂, A₃] (fun _ ↦ Set.mem_univ _)
    (pairwise_disjoint_cons_three A₁ A₂ A₃ h12d h13d h23d)
  rw [alternatingSum_three] at hle
  have h1 : sumCounterexample n A₁ = 1 := by
    rw [sumCounterexample_eq_one_iff]
    refine ⟨fun h ↦ by have := h (Or.inr rfl); dsimp [en] at this; omega, fun h ↦ ?_⟩
    rcases h (show e1.1 < n by dsimp [e1]; omega) with h0 | h0 <;>
      (have hv := congrArg Fin.val h0; dsimp [e0, e1, en] at hv; omega)
  have h2 : sumCounterexample n A₂ = 1 := by
    rw [sumCounterexample_eq_one_iff]
    refine ⟨fun h ↦ by have := h (Or.inr rfl); dsimp [en1] at this; omega, fun h ↦ ?_⟩
    rcases h (show e0.1 < n by dsimp [e0]; omega) with h0 | h0 <;>
      (have hv := congrArg Fin.val h0; dsimp [e0, e1, en1] at hv; omega)
  have h3 : sumCounterexample n A₃ = 0 :=
    (sumCounterexample_eq_zero_iff n _).mpr (Or.inl fun _ hx ↦ hx.2)
  have h12 : sumCounterexample n (A₁ ∪ A₂) = 1 := by
    rw [sumCounterexample_eq_one_iff]
    refine ⟨fun h ↦ by have := h (Or.inl (Or.inr rfl)); dsimp [en] at this; omega, fun h ↦ ?_⟩
    rcases h (show e2.1 < n by dsimp [e2]; omega) with (h0 | h0) | (h0 | h0) <;>
      (have hv := congrArg Fin.val h0; dsimp [e0, e1, e2, en, en1] at hv; omega)
  have h31 : sumCounterexample n (A₃ ∪ A₁) = 1 := by
    rw [sumCounterexample_eq_one_iff]
    refine ⟨fun h ↦ by have := h (Or.inr (Or.inr rfl)); dsimp [en] at this; omega, fun h ↦ ?_⟩
    rcases h (show e1.1 < n by dsimp [e1]; omega) with h3m | (h0 | h0)
    · simp only [A₃, Set.mem_ofPred_eq] at h3m; dsimp [e1] at h3m; omega
    · have hv := congrArg Fin.val h0; dsimp [e0, e1] at hv; omega
    · have hv := congrArg Fin.val h0; dsimp [e1, en] at hv; omega
  have h32 : sumCounterexample n (A₃ ∪ A₂) = 1 := by
    rw [sumCounterexample_eq_one_iff]
    refine ⟨fun h ↦ by have := h (Or.inr (Or.inr rfl)); dsimp [en1] at this; omega, fun h ↦ ?_⟩
    rcases h (show e0.1 < n by dsimp [e0]; omega) with h3m | (h0 | h0)
    · simp only [A₃, Set.mem_ofPred_eq] at h3m; dsimp [e0] at h3m; omega
    · have hv := congrArg Fin.val h0; dsimp [e0, e1] at hv; omega
    · have hv := congrArg Fin.val h0; dsimp [e0, en1] at hv; omega
  have h312 : sumCounterexample n (A₃ ∪ A₁ ∪ A₂) = 0 := by
    rw [sumCounterexample_eq_zero_iff]
    refine Or.inr fun x hx ↦ ?_
    have hxn : x.1 < n := hx
    rcases Nat.lt_trichotomy x.1 1 with hx0 | hx1 | hx2
    · exact Or.inl (Or.inr (Or.inl (Fin.ext (by dsimp [e0]; omega))))
    · exact Or.inr (Or.inl (Fin.ext (by dsimp [e1]; omega)))
    · exact Or.inl (Or.inl ⟨hx2, hxn⟩)
  change sumCounterexample n ∅ - sumCounterexample n (∅ ∪ A₁) -
      sumCounterexample n (∅ ∪ A₂) + sumCounterexample n ((∅ ∪ A₁) ∪ A₂) -
      (sumCounterexample n (∅ ∪ A₃) - sumCounterexample n ((∅ ∪ A₃) ∪ A₁) -
        sumCounterexample n ((∅ ∪ A₃) ∪ A₂) +
        sumCounterexample n (((∅ ∪ A₃) ∪ A₁) ∪ A₂)) ≤ 0 at hle
  simp only [Set.empty_union, sumCounterexample_empty, h1, h2, h3, h12, h31, h32, h312] at hle
  norm_num at hle

/-- For every `3 ≤ n`, `sumCounterexample n` is not weakly $\infty$-alternating on `Set.univ`. -/
theorem not_isWeaklyInfAlternatingOn_sumCounterexample {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsWeaklyInfAlternatingOn Set.univ (sumCounterexample n) := fun h ↦
  not_isWeaklyKAlternatingOn_three_sumCounterexample hn
    (((isWeaklyInfAlternatingOn_iff ..).mp h).2 3 (by omega))

/-- **Section 6 Final Remark (second part)**: for every `3 ≤ n`, `diffCounterexample n` is not
weakly `3`-alternating on `Set.univ` (witnessed by partitioning `Fin n` into `{0}`, `{1}`, and
`{i | 2 ≤ i}`, which gives `alternatingSum = 1 > 0`). -/
theorem not_isWeaklyKAlternatingOn_three_diffCounterexample {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsWeaklyKAlternatingOn Set.univ 3 (diffCounterexample n) := by
  intro hw
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let A₁ : Set (Fin n) := {e0}
  let A₂ : Set (Fin n) := {e1}
  let A₃ : Set (Fin n) := {i : Fin n | 2 ≤ i.1}
  have h12d : Disjoint A₁ A₂ := Set.disjoint_singleton.mpr fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [e0, e1] at hv; omega
  have h13d : Disjoint A₁ A₃ := Set.disjoint_singleton_left.mpr fun h ↦ by
    simp only [A₃, Set.mem_ofPred_eq] at h; dsimp [e0] at h; omega
  have h23d : Disjoint A₂ A₃ := Set.disjoint_singleton_left.mpr fun h ↦ by
    simp only [A₃, Set.mem_ofPred_eq] at h; dsimp [e1] at h; omega
  have hle := ((isWeaklyKAlternatingOn_iff ..).mp hw).2
    (Set.mem_univ (∅ : Set (Fin n))) ![A₁, A₂, A₃] (fun _ ↦ Set.mem_univ _)
    (pairwise_disjoint_cons_three A₁ A₂ A₃ h12d h13d h23d)
  rw [alternatingSum_three] at hle
  have h0 : diffCounterexample n ∅ = 0 := diffCounterexample_empty (by omega)
  have h1 : diffCounterexample n A₁ = 0 :=
    (diffCounterexample_eq_zero_iff n _).mpr fun h ↦ by
      have hv := congrArg Fin.val (h.symm ▸ Set.mem_univ e1 : e1 ∈ A₁)
      dsimp [e0, e1] at hv; omega
  have h2 : diffCounterexample n A₂ = 0 :=
    (diffCounterexample_eq_zero_iff n _).mpr fun h ↦ by
      have hv := congrArg Fin.val (h.symm ▸ Set.mem_univ e0 : e0 ∈ A₂)
      dsimp [e0, e1] at hv; omega
  have h3 : diffCounterexample n A₃ = 0 :=
    (diffCounterexample_eq_zero_iff n _).mpr fun h ↦ by
      have he0 : e0 ∈ A₃ := h.symm ▸ Set.mem_univ e0
      simp only [A₃, Set.mem_ofPred_eq] at he0; dsimp [e0] at he0; omega
  have h12 : diffCounterexample n (A₁ ∪ A₂) = 0 :=
    (diffCounterexample_eq_zero_iff n _).mpr fun h ↦ by
      rcases (h.symm ▸ Set.mem_univ e2 : e2 ∈ A₁ ∪ A₂) with h' | h' <;>
        (have hv := congrArg Fin.val h'; dsimp [e0, e1, e2] at hv; omega)
  have h31 : diffCounterexample n (A₃ ∪ A₁) = 0 :=
    (diffCounterexample_eq_zero_iff n _).mpr fun h ↦ by
      rcases (h.symm ▸ Set.mem_univ e1 : e1 ∈ A₃ ∪ A₁) with h' | h'
      · simp only [A₃, Set.mem_ofPred_eq] at h'; dsimp [e1] at h'; omega
      · have hv := congrArg Fin.val h'; dsimp [e0, e1] at hv; omega
  have h32 : diffCounterexample n (A₃ ∪ A₂) = 0 :=
    (diffCounterexample_eq_zero_iff n _).mpr fun h ↦ by
      rcases (h.symm ▸ Set.mem_univ e0 : e0 ∈ A₃ ∪ A₂) with h' | h'
      · simp only [A₃, Set.mem_ofPred_eq] at h'; dsimp [e0] at h'; omega
      · have hv := congrArg Fin.val h'; dsimp [e0, e1] at hv; omega
  have h312 : diffCounterexample n (A₃ ∪ A₁ ∪ A₂) = -1 := by
    rw [diffCounterexample_eq_neg_one_iff]
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases Nat.lt_trichotomy x.1 1 with hx0 | hx1 | hx2
    · exact Or.inl (Or.inr (Fin.ext (by dsimp [e0]; omega)))
    · exact Or.inr (Fin.ext (by dsimp [e1]; omega))
    · exact Or.inl (Or.inl hx2)
  change diffCounterexample n ∅ - diffCounterexample n (∅ ∪ A₁) -
      diffCounterexample n (∅ ∪ A₂) + diffCounterexample n ((∅ ∪ A₁) ∪ A₂) -
      (diffCounterexample n (∅ ∪ A₃) - diffCounterexample n ((∅ ∪ A₃) ∪ A₁) -
        diffCounterexample n ((∅ ∪ A₃) ∪ A₂) +
        diffCounterexample n (((∅ ∪ A₃) ∪ A₁) ∪ A₂)) ≤ 0 at hle
  simp only [Set.empty_union, h0, h1, h2, h3, h12, h31, h32, h312] at hle
  norm_num at hle

/-- For every `3 ≤ n`, `diffCounterexample n` is not weakly $\infty$-alternating on `Set.univ`. -/
theorem not_isWeaklyInfAlternatingOn_diffCounterexample {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsWeaklyInfAlternatingOn Set.univ (diffCounterexample n) := fun h ↦
  not_isWeaklyKAlternatingOn_three_diffCounterexample hn
    (((isWeaklyInfAlternatingOn_iff ..).mp h).2 3 (by omega))

end WeaklyInfAlternating

end Papers.arxiv_2406_04728
