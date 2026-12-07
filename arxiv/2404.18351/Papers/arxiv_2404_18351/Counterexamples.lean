/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Entin, "Maximal Ideals in Commutative
   Rings and the Axiom of Choice", arXiv:2404.18351v3, https://arxiv.org/abs/2404.18351v3.
   Original paper copyright (c) 2025 Alexei Entin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2404_18351.MainTheorem

/-!
# Edge-Case Counterexamples on Shared Definitions

This module proves formal counterexamples on the exact shared definitions of
`WeakZorn.lean`, `PolynomialOrder.lean`, and `MainTheorem.lean` documenting two boundary omissions
in the literal text of `arXiv:2404.18351v3` (paired with the sharp repaired theorems proved in those
modules and documented under `## Formalization Notes` in `README.md`):

1. **Empty poset / empty variable set (`X = PEmpty`)**:
   - `counterexample_chain_not_upwardCompatible_empty`: on `X = PEmpty`, `∅` is a chain
     (`IsPosetChain ∅`) yet not upward compatible (`¬ IsUpwardCompatible ∅`) under Definition 4
     (`main.tex:94–95`), because `F = ∅` has no upper bound in `PEmpty`.
   - `counterexample_unrepaired_weakZorn_empty` &
     `counterexample_zorn_not_implies_unrepaired_weakZorn`: without `[Nonempty X]`, `PEmpty`
     vacuously satisfies the `WZL` premise while having no maximal element (`main.tex:102, 104`).
   - `counterexample_lem_max_small_and_prop_central_empty`: over the domain `R = ℚ` and
     `X = PEmpty`, every multiplicative subset `S ⊆ ℚ[∅]` with `0 ∉ S` has a localization
     `Localization S` that is a field (with explicit maximal ideal `⊥`, proved without invoking
     Krull's theorem), yet `ℚ[∅]` has *no* small ideal (refuting Lemma 14 ,
     `main.tex:155`, when `X = ∅`) and `PEmpty` satisfies the `WZL` premise while having *no*
     maximal element (refuting Proposition 7 , `main.tex:124`, when `X = ∅`).
2. **Multiplicative subsets containing `0` (`0 ∉ S` omitted in Proposition 7, `main.tex:124`)**:
   - `counterexample_localization_top_no_maximalIdeal` &
     `counterexample_unrestricted_submonoid_hypothesis_false`: while Theorem 1 (`main.tex:86`) and
     Lemma 14 (`main.tex:155`) explicitly require `0 ∉ S`, Proposition 7 (`main.tex:124`) still
     quantifies over arbitrary multiplicative subsets `S` of `R[X]`; taking `S = ⊤` (`0 ∈ S`) makes
     `Localization S` trivial (`0 = 1`) with no maximal ideal for every domain `R` and variable set
     `X` (illustrated concretely on `R = ℤ, X = Unit`).
-/

public section

namespace Papers.arxiv_2404_18351

universe u

/-! ### 1. Empty Poset / Empty Variable Set (`X = PEmpty`) Counterexamples -/

/-- **Counterexample to Line 95 (`main.tex:95`) without `[Nonempty X]`** (`0` `Classical.choice`):
On the empty poset `PEmpty`, `Y = ∅` is a chain (`Definition 2`), yet `¬ IsUpwardCompatible Y`
under `Definition 4` because the finite subset `F = ∅` has no upper bound in `PEmpty`. -/
theorem counterexample_chain_not_upwardCompatible_empty :
    IsPosetChain (∅ : Set PEmpty.{u + 1}) ∧ ¬ IsUpwardCompatible (∅ : Set PEmpty.{u + 1}) := by
  refine ⟨isPosetChain_empty PEmpty.{u + 1}, fun hcompat => ?_⟩
  rcases hcompat.nonempty with ⟨x⟩
  exact PEmpty.elim x

/-- Unrepaired literal statement of Weak Zorn's Lemma (`main.tex:102`) omitting `[Nonempty X]`. -/
@[expose] def UnrepairedWeakZornPrinciple : Prop :=
  ∀ (X : Type u) [PartialOrder X],
    (∀ Y : Set X, IsUpwardCompatible Y → ∃ x : X, IsPosetUpperBound Y x) →
      ∃ m : X, IsMaximalElem m

theorem unrepairedWeakZornPrinciple_def :
    UnrepairedWeakZornPrinciple.{u} ↔
      ∀ (X : Type u) [PartialOrder X],
        (∀ Y : Set X, IsUpwardCompatible Y → ∃ x : X, IsPosetUpperBound Y x) →
          ∃ m : X, IsMaximalElem m :=
  Iff.rfl

/-- **Counterexample to Literal `WZL` (`main.tex:102`) without `[Nonempty X]`**
(`0` `Classical.choice`): Instantiating `X = PEmpty` refutes `UnrepairedWeakZornPrinciple` because
no subset of `PEmpty` is upward compatible, making the premise vacuously true while `PEmpty` has
no maximal element. -/
theorem counterexample_unrepaired_weakZorn_empty : ¬ UnrepairedWeakZornPrinciple.{u} := by
  intro hUWZL
  have hvacuous :
      ∀ Y : Set PEmpty.{u + 1},
        IsUpwardCompatible Y → ∃ x : PEmpty.{u + 1}, IsPosetUpperBound Y x := by
    intro Y hY
    rcases hY.nonempty with ⟨x⟩
    exact PEmpty.elim x
  rcases hUWZL PEmpty.{u + 1} hvacuous with ⟨m, _⟩
  exact PEmpty.elim m

/-- **Counterexample to Literal `ZL ⇒ WZL` (`main.tex:104`) without `[Nonempty X]`**:
`ZornPrinciple` holds (under standard Lean axioms), whereas `UnrepairedWeakZornPrinciple` is false
on `X = PEmpty`. -/
theorem counterexample_zorn_not_implies_unrepaired_weakZorn :
    ¬ (ZornPrinciple.{u} → UnrepairedWeakZornPrinciple.{u}) := by
  intro himp
  have hDC : DependentChoicePrinciple.{u} := fun A hne => ⟨fun i => Classical.choice (hne i)⟩
  exact counterexample_unrepaired_weakZorn_empty (himp (dependentChoice_implies_zorn hDC))

/-- Every nonzero polynomial in `MvPolynomial PEmpty ℚ` is a constant `C r` (`r ≠ 0`) and hence a
unit (`MvPolynomial.C r⁻¹` is its inverse). -/
private theorem eq_C_coeff_zero_pempty {K : Type*} [CommSemiring K]
    (f : MvPolynomial PEmpty K) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext m
  have hm0 : m = 0 := by
    ext x
    exact PEmpty.elim x
  subst hm0
  classical
  simp

/-- Over `R = ℚ` and `X = PEmpty`, every multiplicative subset `S` of `MvPolynomial PEmpty ℚ` with
`0 ∉ S` has `(⊥ : Ideal (Localization S)).IsMaximal` explicitly (since every nonzero fraction in
`Localization S` is invertible, without needing Zorn's lemma or Krull's theorem). -/
theorem localization_bot_isMaximal_rat_pempty
    {S : Submonoid (MvPolynomial PEmpty ℚ)} (h0 : (0 : MvPolynomial PEmpty ℚ) ∉ S) :
    (⊥ : Ideal (Localization S)).IsMaximal := by
  have : Nontrivial (Localization S) := nontrivial_localization_of_zero_notMem h0
  refine ⟨⟨bot_ne_top, fun J hbot_lt => ?_⟩⟩
  rw [Ideal.eq_top_iff_one]
  have hex : ∃ z ∈ J, z ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hJbot : J ≤ ⊥ := fun z hz => Ideal.mem_bot.mpr (hall0 z hz)
    exact not_le_of_gt hbot_lt hJbot
  rcases hex with ⟨z, hzJ, hzne⟩
  refine Localization.induction_on z (fun p hpJ hpne => ?_) hzJ hzne
  rcases p with ⟨f, s⟩
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hpne
    rw [hf0, Localization.mk_zero]
  have hc_ne : f.coeff 0 ≠ 0 := by
    intro hc0
    apply hf_ne
    rw [eq_C_coeff_zero_pempty f, hc0, map_zero]
  let finv : MvPolynomial PEmpty ℚ := MvPolynomial.C (f.coeff 0)⁻¹
  have hfinv : finv * f = 1 := by
    calc
      finv * f = MvPolynomial.C (f.coeff 0)⁻¹ * MvPolynomial.C (f.coeff 0) :=
        congrArg (finv * ·) (eq_C_coeff_zero_pempty f)
      _ = MvPolynomial.C ((f.coeff 0)⁻¹ * f.coeff 0) := (map_mul _ _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hc_ne, map_one]
  let zinv : Localization S := Localization.mk ((s : MvPolynomial PEmpty ℚ) * finv) 1
  have hprod : zinv * Localization.mk f s = 1 := by
    dsimp only [zinv]
    rw [Localization.mk_mul, one_mul, mul_assoc, hfinv, mul_one, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  exact hprod ▸ J.mul_mem_left zinv hpJ

/-- **Counterexample to Lemma 14 (`main.tex:155`) and Proposition 7
(`main.tex:124`) when `X = PEmpty`**:
For the integral domain `R = ℚ` and empty variable set `X = PEmpty`:
1. Every multiplicative subset `S : Submonoid (MvPolynomial PEmpty ℚ)` with `0 ∉ S` admits a
   maximal ideal in `Localization S` (`localization_bot_isMaximal_rat_pempty`);
2. `PEmpty` satisfies the `WZL` compatibility condition;
3. Yet `MvPolynomial PEmpty ℚ` has **no** small ideal (hence **no** maximal small ideal, refuting
   Lemma 14 without `[Nonempty X]`), and `PEmpty` has **no** maximal element (refuting
   Proposition 7 without `[Nonempty X]`). -/
theorem counterexample_lem_max_small_and_prop_central_empty :
    (∀ S : Submonoid (MvPolynomial PEmpty.{u + 1} ℚ),
      (0 : MvPolynomial PEmpty.{u + 1} ℚ) ∉ S →
        ∃ M : Ideal (Localization S), M.IsMaximal) ∧
    (∀ Y : Set PEmpty.{u + 1},
      IsUpwardCompatible Y → ∃ x : PEmpty.{u + 1}, IsPosetUpperBound Y x) ∧
    (¬ ∃ P : Ideal (MvPolynomial PEmpty.{u + 1} ℚ), IsMaximalSmallIdeal P) ∧
    (¬ ∃ m : PEmpty.{u + 1}, IsMaximalElem m) := by
  refine ⟨fun S h0 => ⟨⊥, localization_bot_isMaximal_rat_pempty h0⟩, ?_, ?_, ?_⟩
  · intro Y hY
    rcases hY.nonempty with ⟨x⟩
    exact PEmpty.elim x
  · rintro ⟨P, hP⟩
    rcases hP.1.nonempty_vars with ⟨x⟩
    exact PEmpty.elim x
  · rintro ⟨m, _⟩
    exact PEmpty.elim m

/-! ### 2. Multiplicative Subsets Containing `0` (`0 ∉ S` Guard in Prop. 7, `main.tex:124`) -/

/-- **Counterexample to Unrestricted `S` in Proposition 7 (`main.tex:124`)**:
While Theorem 1 (`main.tex:86`) and Lemma 14 (`main.tex:155`) explicitly require `0 ∉ S` in
`arXiv:2404.18351v3`, Proposition 7 (`main.tex:124`) quantifies over arbitrary multiplicative
subsets `S` of `R[X]`. For *every* commutative ring `R` and *every* variable set `X`, the full
multiplicative submonoid `S = ⊤ : Submonoid (MvPolynomial X R)` contains `0`, so `Localization S`
is trivial and has **no** maximal ideal (`¬ ∃ M : Ideal (Localization S), M.IsMaximal`). -/
theorem counterexample_localization_top_no_maximalIdeal (R : Type*) [CommRing R] (X : Type*) :
    ¬ ∃ M : Ideal (Localization (⊤ : Submonoid (MvPolynomial X R))), M.IsMaximal := by
  intro hM
  exact zero_notMem_of_localization_hasMaximalIdeal hM (Submonoid.mem_top 0)

/-- Concrete instantiation on the integral domain `R = ℤ` and non-empty variable set `X = Unit`:
`ℤ` is a domain and `Unit` is non-empty, yet the unrestricted statement
`∀ S : Submonoid (MvPolynomial Unit ℤ), ∃ M : Ideal (Localization S), M.IsMaximal` is false (while
the repaired `0 ∉ S` statement `PolynomialLocalizationMaximalFor.{0} ℤ` is jointly inhabited by
`thm_main_joint_nonvacuity`). -/
theorem counterexample_unrestricted_submonoid_hypothesis_false :
    IsDomain ℤ ∧ Nonempty Unit ∧
      ¬ (∀ S : Submonoid (MvPolynomial Unit ℤ), ∃ M : Ideal (Localization S), M.IsMaximal) :=
  ⟨inferInstance, ⟨()⟩, fun hall =>
    counterexample_localization_top_no_maximalIdeal ℤ Unit (hall ⊤)⟩

end Papers.arxiv_2404_18351
