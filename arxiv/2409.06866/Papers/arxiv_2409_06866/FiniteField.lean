module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, "The number of solutions of a
   random system of polynomials over a finite field", arXiv:2409.06866v2 (2026-01-24),
   https://arxiv.org/abs/2409.06866v2. Original paper copyright (c) 2024-2026 Ritik Jain, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2409_06866.Defs

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Random Polynomial Systems over Finite Fields

This module formalizes the linear-algebraic and probabilistic theory of the number of distinct
common solutions of uniformly random systems of `m` polynomials in `n` variables over a finite
field `F`, sampled from subspaces `V ⊆ F[X₁, …, Xₙ]` containing all functions `(Fin n → F) → F`,
for both finite-dimensional (`uniformCounting`) and general (`HasTupleDensity`, `tupleDensity`) `V`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2409_06866`.

* `finrank_restrictDegree_card_sub_one`, `restrictDegreeEvalLinearEquiv`,
  `existsUnique_mem_restrictDegree_eval_eq`, `natCard_restrictDegree_card_sub_one`:
  bounded-degree evaluation isomorphism, unique representation, dimension `|F| ^ n`, and
  cardinality `|F| ^ (|F| ^ n)`.
* `fieldVanishingIdeal`, `mem_fieldVanishingIdeal_iff`,
  `containsFunctions_iff_forall_restrictDegree_exists_sub_mem`: vanishing ideal
  `I = (X₁^{|F|} - X₁, …, Xₙ^{|F|} - Xₙ)` and congruence criterion for `ContainsFunctions V`.
* `multiEvalLinearMap`, `surjective_multiEvalLinearMap_of_containsFunctions`,
  `forall_surjective_multiEvalLinearMap_iff_containsFunctions`: multi-point evaluation map
  `V →ₗ[R] (Fin r → R)` and surjectivity characterization of `ContainsFunctions V`.
* `uniformCounting_vanishingAt_field_real`, `card_pow_le_finrank_of_containsFunctions`,
  `natCard_multiVanishing_eq_pow_of_containsFunctions`,
  `forall_cast_natCard_multiVanishing_eq_zpow_iff_containsFunctions`: point-vanishing probability
  `1 / |F|`, dimension bound `|F| ^ n ≤ finrank F V`, and multi-point fiber counts.
* `iIndepSet_vanishingAt_of_containsFunctions`, `iIndepSet_vanishingAt_comp_of_containsFunctions`,
  `iIndepSet_vanishingAt_and_marginal_iff_containsFunctions`,
  `iIndepSet_vanishingAt_iff_containsFunctions_of_forall_exists_eval_ne_zero`,
  `iIndepSet_vanishingAt_iff_containsFunctions_of_one_mem`, `basepointCounterexampleSubspace`,
  `counterexampleCor36Basepoint`, `counterexampleCor36ProperSubset`: point-vanishing independence,
  sharp `↔` characterizations, and `ZMod 3` counterexamples.
* `iIndepSet_allVanishingAt_of_containsFunctions`, `hasLaw_solutionCount_binomial`,
  `uniformCounting_solutionLevelSet_eq_binomial`, `uniformCounting_solutionLevelSet_eq_choose`,
  `hasTupleDensity_solutionLevelSet_binomial`, `tupleDensity_solutionLevelSet_eq_binomial`,
  `tupleDensity_solutionLevelSet_eq_choose`: binomial law `Bin(|F| ^ n, (|F| ^ m)⁻¹)` and
  asymptotic binomial tuple densities of `solutionLevelSet V m r`.
* `integral_solutionCount_field_eq_zpow`, `integral_solutionCount_field_eq_one_iff`,
  `variance_solutionCount_field_eq`, `sum_mul_tupleDensity_solutionLevelSet_field_eq_zpow`,
  `sum_mul_tupleDensity_solutionLevelSet_field_eq_one_iff`,
  `sum_sq_sub_mul_tupleDensity_solutionLevelSet_field_eq`,
  `tendsto_variance_degreeTrunc_solutionCount_field_eq`, `zmod_three_two_two_witness`: moments
  `|F|^{n - m}`, `|F|^{n - m} (1 - |F|^{-m})`, and concrete `ZMod 3` (`n = 2, m = 2`) witnesses.

## Source correspondence

* **Section 1**, **Theorem 1**, & **Corollary 3.8**:
  `iIndepSet_allVanishingAt_of_containsFunctions`, `hasLaw_solutionCount_binomial`,
  `uniformCounting_solutionLevelSet_eq_binomial`, `uniformCounting_solutionLevelSet_eq_choose`,
  `hasTupleDensity_solutionLevelSet_binomial`, `tupleDensity_solutionLevelSet_eq_binomial`,
  `tupleDensity_solutionLevelSet_eq_choose`, `integral_solutionCount_field_eq_zpow`,
  `integral_solutionCount_field_eq_one_iff`, `variance_solutionCount_field_eq`,
  `sum_mul_tupleDensity_solutionLevelSet_field_eq_zpow`,
  `sum_mul_tupleDensity_solutionLevelSet_field_eq_one_iff`,
  `sum_sq_sub_mul_tupleDensity_solutionLevelSet_field_eq`,
  `tendsto_variance_degreeTrunc_solutionCount_field_eq`, `zmod_three_two_two_witness`.
* **Section 3, Lemma 3.1**, **Eq. (3)**, & **Proposition 3.2**:
  `finrank_restrictDegree_card_sub_one`, `restrictDegreeEvalLinearEquiv`,
  `existsUnique_mem_restrictDegree_eval_eq`, `natCard_restrictDegree_card_sub_one`,
  `fieldVanishingIdeal`, `mem_fieldVanishingIdeal_iff`,
  `containsFunctions_iff_forall_restrictDegree_exists_sub_mem`.
* **Section 3, Lemmas 3.3–3.5**: `multiEvalLinearMap`,
  `surjective_multiEvalLinearMap_of_containsFunctions`,
  `forall_surjective_multiEvalLinearMap_iff_containsFunctions`,
  `uniformCounting_vanishingAt_field_real`, `card_pow_le_finrank_of_containsFunctions`,
  `natCard_multiVanishing_eq_pow_of_containsFunctions`,
  `forall_cast_natCard_multiVanishing_eq_zpow_iff_containsFunctions`.
* **Section 3, Corollary 3.6**: `iIndepSet_vanishingAt_of_containsFunctions`,
  `iIndepSet_vanishingAt_comp_of_containsFunctions`,
  `iIndepSet_vanishingAt_and_marginal_iff_containsFunctions`,
  `iIndepSet_vanishingAt_iff_containsFunctions_of_forall_exists_eval_ne_zero`,
  `iIndepSet_vanishingAt_iff_containsFunctions_of_one_mem`, `basepointCounterexampleSubspace`,
  `counterexampleCor36Basepoint`, `counterexampleCor36ProperSubset`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped ENNReal Papers.arxiv_2409_06866

namespace Papers.arxiv_2409_06866

/-! ### Unique bounded-degree polynomial representation of functions on `F^n` -/

section RestrictDegreeEquiv

/-- Over a finite field `F`, `restrictDegree (Fin n) F (Fintype.card F - 1)` has `F`-dimension
`Fintype.card F ^ n`. -/
theorem finrank_restrictDegree_card_sub_one (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Module.finrank F (restrictDegree (Fin n) F (Fintype.card F - 1)) = Fintype.card F ^ n := by
  classical
  let S : Set (Fin n →₀ ℕ) := {s | ∀ i, s i ≤ Fintype.card F - 1}
  let e₁ : S ≃ {s : Fin n → ℕ // ∀ i, s i < Fintype.card F} :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun _ ↦
      forall_congr' fun _ ↦ Nat.le_sub_one_iff_lt Fintype.card_pos
  let e₂ : {s : Fin n → ℕ // ∀ i, s i < Fintype.card F} ≃ (Fin n → Fin (Fintype.card F)) :=
    Equiv.subtypePiEquivPi.trans (Equiv.arrowCongr (Equiv.refl _) Fin.equivSubtype.symm)
  rw [restrictDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport F S),
    Nat.card_congr (e₁.trans e₂), Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- Over a finite field `F`, polynomial evaluation induces an `F`-linear equivalence between
`restrictDegree (Fin n) F (Fintype.card F - 1)` and `((Fin n → F) → F)`. -/
@[expose] noncomputable def restrictDegreeEvalLinearEquiv (F : Type*) [Field F] [Fintype F]
    (n : ℕ) : restrictDegree (Fin n) F (Fintype.card F - 1) ≃ₗ[F] ((Fin n → F) → F) := by
  let ψ := (evalₗ F (Fin n)).comp (restrictDegree (Fin n) F (Fintype.card F - 1)).subtype
  have hrng : LinearMap.range ψ = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; exact map_restrict_dom_evalₗ F (Fin n)
  have hdim : Module.finrank F (restrictDegree (Fin n) F (Fintype.card F - 1)) =
      Module.finrank F ((Fin n → F) → F) := by
    classical
    rw [finrank_restrictDegree_card_sub_one, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_fin]
  have hker : LinearMap.ker ψ = ⊥ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mpr hrng
  exact LinearEquiv.ofBijective ψ ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrng⟩

/-- Underlying linear map characterization of `restrictDegreeEvalLinearEquiv`. -/
theorem restrictDegreeEvalLinearEquiv_def (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (restrictDegreeEvalLinearEquiv F n).toLinearMap =
      (evalₗ F (Fin n)).comp (restrictDegree (Fin n) F (Fintype.card F - 1)).subtype := rfl

/-- Pointwise evaluation formula for `restrictDegreeEvalLinearEquiv`. -/
@[simp, grind =] theorem restrictDegreeEvalLinearEquiv_apply {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (f : restrictDegree (Fin n) F (Fintype.card F - 1)) (x : Fin n → F) :
    restrictDegreeEvalLinearEquiv F n f x = eval x f.1 := rfl

/-- Evaluating `(restrictDegreeEvalLinearEquiv F n).symm φ` at `x` recovers `φ x`. -/
@[simp, grind =] theorem eval_coe_restrictDegreeEvalLinearEquiv_symm {F : Type*} [Field F]
    [Fintype F] {n : ℕ} (φ : (Fin n → F) → F) (x : Fin n → F) :
    eval x ((restrictDegreeEvalLinearEquiv F n).symm φ).1 = φ x := by
  simpa using congr_fun ((restrictDegreeEvalLinearEquiv F n).apply_symm_apply φ) x

private lemma eq_zero_of_mem_restrictDegree_of_eval_eq_zero {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {f : MvPolynomial (Fin n) F}
    (hf : f ∈ restrictDegree (Fin n) F (Fintype.card F - 1))
    (hev : ∀ x : Fin n → F, eval x f = 0) : f = 0 := by
  have h0 : restrictDegreeEvalLinearEquiv F n ⟨f, hf⟩ = restrictDegreeEvalLinearEquiv F n 0 :=
    _root_.funext fun x ↦ by simp [hev x]
  exact congr_arg Subtype.val ((restrictDegreeEvalLinearEquiv F n).injective h0)

/-- Over a finite field `F`, every function `φ : (Fin n → F) → F` is uniquely represented via
polynomial evaluation by an element of `restrictDegree (Fin n) F (Fintype.card F - 1)`. -/
theorem existsUnique_mem_restrictDegree_eval_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (φ : (Fin n → F) → F) :
    ∃! f : MvPolynomial (Fin n) F, f ∈ restrictDegree (Fin n) F (Fintype.card F - 1) ∧
      ∀ x : Fin n → F, eval x f = φ x := by
  let g := (restrictDegreeEvalLinearEquiv F n).symm φ
  refine ⟨g.1, ⟨g.2, fun x ↦ by simp [g]⟩, fun h ⟨hh_mem, hh_eval⟩ ↦ ?_⟩
  have heq : restrictDegreeEvalLinearEquiv F n ⟨h, hh_mem⟩ = restrictDegreeEvalLinearEquiv F n g :=
    _root_.funext fun x ↦ by simp [hh_eval, g]
  exact congr_arg Subtype.val ((restrictDegreeEvalLinearEquiv F n).injective heq)

/-- Over a finite field `F`, `restrictDegree (Fin n) F (Fintype.card F - 1)` has cardinality
`Fintype.card F ^ (Fintype.card F ^ n)`. -/
theorem natCard_restrictDegree_card_sub_one (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (restrictDegree (Fin n) F (Fintype.card F - 1)) =
      Fintype.card F ^ (Fintype.card F ^ n) := by
  rw [Nat.card_congr (restrictDegreeEvalLinearEquiv F n).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end RestrictDegreeEquiv

/-! ### Field vanishing ideal and quotient characterization of `ContainsFunctions` -/

section FieldVanishingIdeal

/-- The ideal `(X 0 ^ |F| - X 0, …, X (n - 1) ^ |F| - X (n - 1))` over a finite field `F`. -/
@[expose] noncomputable def fieldVanishingIdeal (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range fun i : Fin n ↦ X i ^ Fintype.card F - X i)

/-- Unfolding equation for `fieldVanishingIdeal`. -/
theorem fieldVanishingIdeal_def (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    fieldVanishingIdeal F n =
      Ideal.span (Set.range fun i : Fin n ↦ X i ^ Fintype.card F - X i) := rfl

private lemma exists_pow_X_sub_mem_fieldVanishingIdeal {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i : Fin n) (d : ℕ) :
    ∃ e ≤ Fintype.card F - 1, Ideal.Quotient.mk (fieldVanishingIdeal F n) (X i ^ d) =
      Ideal.Quotient.mk (fieldVanishingIdeal F n) (X i ^ e) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d ≤ Fintype.card F - 1
    · exact ⟨d, hd, rfl⟩
    · have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hqd : Fintype.card F ≤ d := by omega
      have hgen : X i ^ Fintype.card F - X i ∈ fieldVanishingIdeal F n := by
        rw [fieldVanishingIdeal_def]; exact Ideal.subset_span ⟨i, rfl⟩
      have hmul : (X i : MvPolynomial (Fin n) F) ^ d - X i ^ (d - Fintype.card F + 1) =
          X i ^ (d - Fintype.card F) * (X i ^ Fintype.card F - X i) := by
        rw [mul_sub, ← pow_add, ← pow_succ, Nat.sub_add_cancel hqd]
      have hstep : Ideal.Quotient.mk (fieldVanishingIdeal F n) (X i ^ d) =
          Ideal.Quotient.mk (fieldVanishingIdeal F n) (X i ^ (d - Fintype.card F + 1)) :=
        Ideal.Quotient.eq.mpr (hmul ▸ (fieldVanishingIdeal F n).mul_mem_left _ hgen)
      obtain ⟨e, he, hqe⟩ := ih (d - Fintype.card F + 1) (by omega)
      exact ⟨e, he, hstep.trans hqe⟩

private lemma exists_mem_restrictDegree_sub_mem_fieldVanishingIdeal {F : Type*} [Field F]
    [Fintype F] {n : ℕ} (f : MvPolynomial (Fin n) F) :
    ∃ g ∈ restrictDegree (Fin n) F (Fintype.card F - 1), f - g ∈ fieldVanishingIdeal F n := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    choose e he hqe using fun i : Fin n ↦ exists_pow_X_sub_mem_fieldVanishingIdeal (F := F) i (s i)
    let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm e
    have ht_mem : monomial t a ∈ restrictDegree (Fin n) F (Fintype.card F - 1) := by
      rw [mem_restrictDegree]; intro u hu i
      have hut : u = t := by simpa using support_monomial_subset hu
      simpa [hut, t] using he i
    refine ⟨monomial t a, ht_mem, Ideal.Quotient.eq.mp ?_⟩
    rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), map_mul, map_mul, map_prod, map_prod]
    exact congr_arg _ (Finset.prod_congr rfl fun i _ ↦ by simpa [t] using hqe i)
  | add p q hp hq =>
    rcases hp with ⟨g₁, hg₁_mem, hg₁_sub⟩; rcases hq with ⟨g₂, hg₂_mem, hg₂_sub⟩
    refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁_mem hg₂_mem, ?_⟩
    rw [show p + q - (g₁ + g₂) = (p - g₁) + (q - g₂) by ring]
    exact (fieldVanishingIdeal F n).add_mem hg₁_sub hg₂_sub

/-- Membership in `fieldVanishingIdeal F n` holds iff `f` vanishes at every `x : Fin n → F`. -/
@[simp, grind =] theorem mem_fieldVanishingIdeal_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} : f ∈ fieldVanishingIdeal F n ↔ ∀ x : Fin n → F, eval x f = 0 := by
  have hforward : ∀ h ∈ fieldVanishingIdeal F n, ∀ x : Fin n → F, eval x h = 0 := by
    intro h hh x; rw [fieldVanishingIdeal_def] at hh
    refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hh)
    rintro _ ⟨i, rfl⟩; simp [RingHom.mem_ker, FiniteField.pow_card]
  refine ⟨hforward f, fun hf ↦ ?_⟩
  obtain ⟨g, hg_mem, hfg⟩ := exists_mem_restrictDegree_sub_mem_fieldVanishingIdeal f
  have hg0 : g = 0 := eq_zero_of_mem_restrictDegree_of_eval_eq_zero hg_mem fun x ↦ by
    have hsub := hforward (f - g) hfg x; rwa [map_sub, hf x, zero_sub, neg_eq_zero] at hsub
  simpa [hg0] using hfg

/-- Over a finite field `F`, `V` contains all functions `(Fin n → F) → F` iff every polynomial in
`restrictDegree (Fin n) F (Fintype.card F - 1)` is congruent modulo `fieldVanishingIdeal F n` to an
element of `V`. -/
theorem containsFunctions_iff_forall_restrictDegree_exists_sub_mem {F : Type*} [Field F]
    [Fintype F] {n : ℕ} (V : Submodule F (MvPolynomial (Fin n) F)) :
    ContainsFunctions V ↔ ∀ f ∈ restrictDegree (Fin n) F (Fintype.card F - 1),
      ∃ g ∈ V, f - g ∈ fieldVanishingIdeal F n := by
  rw [containsFunctions_def]; refine ⟨fun hV f _ ↦ ?_, fun h φ ↦ ?_⟩
  · obtain ⟨g, hgV, hgf⟩ := hV (fun x ↦ eval x f)
    exact ⟨g, hgV, mem_fieldVanishingIdeal_iff.mpr fun x ↦ by simp [hgf x]⟩
  · let f := (restrictDegreeEvalLinearEquiv F n).symm φ
    obtain ⟨g, hgV, hfg⟩ := h f.1 f.2
    refine ⟨g, hgV, fun x ↦ ?_⟩
    have hx := mem_fieldVanishingIdeal_iff.mp hfg x
    rw [map_sub, sub_eq_zero] at hx; simpa [f] using hx.symm

end FieldVanishingIdeal

/-! ### Multi-point evaluation linear map and surjectivity characterization -/

section MultiEval

/-- Multi-point evaluation `R`-linear map `V →ₗ[R] (Fin r → R)` sending `f` to `eval (p ·) f.1`. -/
@[expose] noncomputable def multiEvalLinearMap {R : Type*} [CommSemiring R] {n : ℕ}
    (V : Submodule R (MvPolynomial (Fin n) R)) {r : ℕ} (p : Fin r → (Fin n → R)) :
    V →ₗ[R] (Fin r → R) where
  toFun f i := eval (p i) f.1
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

/-- Unfolding equation for `multiEvalLinearMap`. -/
theorem multiEvalLinearMap_def {R : Type*} [CommSemiring R] {n : ℕ}
    (V : Submodule R (MvPolynomial (Fin n) R)) {r : ℕ} (p : Fin r → (Fin n → R)) :
    multiEvalLinearMap V p =
      { toFun := fun f i ↦ eval (p i) f.1
        map_add' := fun f g ↦ by ext i; simp
        map_smul' := fun c f ↦ by ext i; simp } := rfl

/-- Coordinate evaluation formula for `multiEvalLinearMap`. -/
@[simp, grind =] theorem multiEvalLinearMap_apply {R : Type*} [CommSemiring R] {n : ℕ}
    {V : Submodule R (MvPolynomial (Fin n) R)} {r : ℕ} {p : Fin r → (Fin n → R)}
    (f : V) (i : Fin r) : multiEvalLinearMap V p f i = eval (p i) f.1 := rfl

/-- Over any commutative semiring `R`, if `V` contains all functions `(Fin n → R) → R`, then for
every injective tuple `p : Fin r → (Fin n → R)`, `multiEvalLinearMap V p` is surjective. -/
theorem surjective_multiEvalLinearMap_of_containsFunctions {R : Type*} [CommSemiring R]
    {n r : ℕ} {V : Submodule R (MvPolynomial (Fin n) R)} (hV : ContainsFunctions V)
    {p : Fin r → (Fin n → R)} (hp : Function.Injective p) :
    Function.Surjective (multiEvalLinearMap V p) := by
  intro a; rw [containsFunctions_def] at hV
  obtain ⟨f, hfV, hf_eval⟩ := hV (Function.extend p a 0)
  exact ⟨⟨f, hfV⟩,
    _root_.funext fun i ↦ by rw [multiEvalLinearMap_apply, hf_eval (p i), hp.extend_apply]⟩

/-- Over a finite field `F`, `multiEvalLinearMap V p` is surjective for every `1 ≤ r ≤ |F| ^ n`
and every injective `r`-tuple `p : Fin r → (Fin n → F)` if and only if `V` contains all functions.
-/
theorem forall_surjective_multiEvalLinearMap_iff_containsFunctions {F : Type*} [Field F]
    [Fintype F] {n : ℕ} (V : Submodule F (MvPolynomial (Fin n) F)) :
    (∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card F ^ n → ∀ p : Fin r → (Fin n → F),
      Function.Injective p → Function.Surjective (multiEvalLinearMap V p)) ↔
      ContainsFunctions V := by
  refine ⟨fun h ↦ ?_, fun hV _ _ _ _ hp ↦ surjective_multiEvalLinearMap_of_containsFunctions hV hp⟩
  rw [containsFunctions_def]; intro φ
  let e : Fin (Fintype.card F ^ n) ≃ (Fin n → F) := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨f, hf⟩ :=
    h (Fintype.card F ^ n) (Nat.one_le_pow n _ Fintype.card_pos) le_rfl e e.injective (φ ∘ e)
  exact ⟨f.1, f.2, fun x ↦ by simpa [e.apply_symm_apply] using congr_fun hf (e.symm x)⟩

end MultiEval

/-! ### Vanishing fiber cardinalities and single-point vanishing probability -/

section VanishingCardinalities

private lemma natCard_module_eq_pow_finrank {F W : Type*} [Field F] [Fintype F] [AddCommGroup W]
    [Module F W] [Module.Finite F W] : Nat.card W = Fintype.card F ^ Module.finrank F W := by
  let e := (Module.Free.chooseBasis F W).repr.toEquiv.trans Finsupp.equivFunOnFinite
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.finrank_eq_card_chooseBasisIndex]

private def multiVanishingEquivKer {R : Type*} [CommSemiring R] {n r : ℕ}
    (V : Submodule R (MvPolynomial (Fin n) R)) (p : Fin r → (Fin n → R)) :
    {f : V // ∀ i : Fin r, eval (p i) f.1 = 0} ≃ LinearMap.ker (multiEvalLinearMap V p) :=
  Equiv.subtypeEquivRight fun _ ↦
    ⟨fun h ↦ LinearMap.mem_ker.mpr (_root_.funext h),
      fun h i ↦ congr_fun (LinearMap.mem_ker.mp h) i⟩

private lemma le_finrank_and_finrank_ker_of_surjective_multiEvalLinearMap {F : Type*} [Field F]
    {n r : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    {p : Fin r → (Fin n → F)} (hsurj : Function.Surjective (multiEvalLinearMap V p)) :
    r ≤ Module.finrank F V ∧
      Module.finrank F (LinearMap.ker (multiEvalLinearMap V p)) = Module.finrank F V - r := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (multiEvalLinearMap V p)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hrk; omega

private lemma uniformCounting_multiVanishing_of_surjective {F : Type*} [Field F] [Fintype F]
    {n r : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    {p : Fin r → (Fin n → F)} (hsurj : Function.Surjective (multiEvalLinearMap V p)) :
    uniformCounting V {f : V | ∀ i : Fin r, eval (p i) f.1 = 0} =
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ r := by
  have : Finite V := Module.finite_of_finite F
  obtain ⟨hr, hker⟩ := le_finrank_and_finrank_ker_of_surjective_multiEvalLinearMap hsurj
  have hnum : Nat.card ↥{f : V | ∀ i : Fin r, eval (p i) f.1 = 0} =
      Fintype.card F ^ (Module.finrank F V - r) := by
    rw [show Nat.card ↥{f : V | ∀ i : Fin r, eval (p i) f.1 = 0} =
          Nat.card {f : V // ∀ i : Fin r, eval (p i) f.1 = 0} from rfl,
      Nat.card_congr (multiVanishingEquivKer V p), natCard_module_eq_pow_finrank (F := F), hker]
  have hden : Nat.card V = Fintype.card F ^ (Module.finrank F V - r) * Fintype.card F ^ r := by
    rw [natCard_module_eq_pow_finrank (F := F), ← pow_add, Nat.sub_add_cancel hr]
  have h0 : ((Fintype.card F : ℝ≥0∞) ^ (Module.finrank F V - r)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have htop : ((Fintype.card F : ℝ≥0∞) ^ (Module.finrank F V - r)) ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [uniformCounting_apply, hnum, hden, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl htop), ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul, ENNReal.inv_pow]

private lemma uniformCounting_vanishingAt_field {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V)
    (p : Fin n → F) :
    uniformCounting V {f : V | eval p f.1 = 0} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hset : ({f : V | eval p f.1 = 0} : Set V) =
      {f : V | ∀ i : Fin 1, eval ((fun _ : Fin 1 ↦ p) i) f.1 = 0} := by ext f; simp
  have hinj : Function.Injective (fun _ : Fin 1 ↦ p) := fun i j _ ↦ Subsingleton.elim i j
  simpa [hset] using uniformCounting_multiVanishing_of_surjective
    (surjective_multiEvalLinearMap_of_containsFunctions hV hinj)

/-- Point-vanishing probability `1 / |F|` under `uniformCounting V` when `ContainsFunctions V`. -/
theorem uniformCounting_vanishingAt_field_real {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V)
    (p : Fin n → F) :
    (uniformCounting V).real {f : V | eval p f.1 = 0} = 1 / (Fintype.card F : ℝ) := by
  let _ : MeasurableSpace V := ⊤
  rw [measureReal_def, uniformCounting_vanishingAt_field hV p, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- Dimension lower bound `|F| ^ n ≤ finrank F V` for any finite-dimensional `V` with functions. -/
theorem card_pow_le_finrank_of_containsFunctions {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V) :
    Fintype.card F ^ n ≤ Module.finrank F V := by
  let e : Fin (Fintype.card F ^ n) ≃ (Fin n → F) := (Fintype.equivFinOfCardEq (by simp)).symm
  exact (le_finrank_and_finrank_ker_of_surjective_multiEvalLinearMap
    (surjective_multiEvalLinearMap_of_containsFunctions hV e.injective)).1

/-- Multi-point vanishing fiber cardinality `|F| ^ (finrank F V - r)` for injective `p`. -/
theorem natCard_multiVanishing_eq_pow_of_containsFunctions {F : Type*} [Field F] [Fintype F]
    {n r : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    (hV : ContainsFunctions V) {p : Fin r → (Fin n → F)} (hp : Function.Injective p) :
    Nat.card {f : V // ∀ i : Fin r, eval (p i) f.1 = 0} =
      Fintype.card F ^ (Module.finrank F V - r) := by
  obtain ⟨_, hker⟩ := le_finrank_and_finrank_ker_of_surjective_multiEvalLinearMap
    (surjective_multiEvalLinearMap_of_containsFunctions hV hp)
  rw [Nat.card_congr (multiVanishingEquivKer V p), natCard_module_eq_pow_finrank (F := F), hker]

/-- Over a finite field `F`, `(Nat.card {f : V // ∀ i, eval (p i) f.1 = 0} : ℝ) = |F|^{dim V - r}`
holds for all `1 ≤ r ≤ |F| ^ n` and injective `p` if and only if `ContainsFunctions V`. -/
theorem forall_cast_natCard_multiVanishing_eq_zpow_iff_containsFunctions {F : Type*} [Field F]
    [Fintype F] {n : ℕ} (V : Submodule F (MvPolynomial (Fin n) F)) [Module.Finite F V] :
    (∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card F ^ n → ∀ p : Fin r → (Fin n → F), Function.Injective p →
      (Nat.card {f : V // ∀ i : Fin r, eval (p i) f.1 = 0} : ℝ) =
        (Fintype.card F : ℝ) ^ ((Module.finrank F V : ℤ) - (r : ℤ))) ↔ ContainsFunctions V := by
  have hcard_gt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  refine ⟨fun h ↦ ?_, fun hV r _ hr2 p hp ↦ ?_⟩
  · rw [← forall_surjective_multiEvalLinearMap_iff_containsFunctions]; intro r hr1 hr2 p hp
    have hcard := h r hr1 hr2 p hp
    rw [Nat.card_congr (multiVanishingEquivKer V p), natCard_module_eq_pow_finrank (F := F),
      Nat.cast_pow, ← zpow_natCast] at hcard
    have hexp := (zpow_right_inj₀ (by linarith) hcard_gt.ne').mp hcard
    have hrk : (Module.finrank F (LinearMap.range (multiEvalLinearMap V p)) : ℤ) +
        (Module.finrank F (LinearMap.ker (multiEvalLinearMap V p)) : ℤ) =
          (Module.finrank F V : ℤ) := by
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker (multiEvalLinearMap V p)
    have hrng_dim : Module.finrank F (LinearMap.range (multiEvalLinearMap V p)) =
        Module.finrank F (Fin r → F) := by rw [Module.finrank_fin_fun]; omega
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrng_dim)
  · have hr_dim : r ≤ Module.finrank F V :=
      hr2.trans (card_pow_le_finrank_of_containsFunctions hV)
    rw [natCard_multiVanishing_eq_pow_of_containsFunctions hV hp, Nat.cast_pow, ← zpow_natCast,
      Nat.cast_sub hr_dim]

end VanishingCardinalities

/-! ### Mutual independence of point-vanishing events and sharp converses -/

section PointVanishingIndependence

private lemma iIndepSet_vanishingAt_of_surjective_multiEvalLinearMap {F : Type*} [Field F]
    [Finite F] {n r : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    {p : Fin r → (Fin n → F)} (hsurj : Function.Surjective (multiEvalLinearMap V p)) :
    iIndepSet (fun i : Fin r ↦ ({f : V | eval (p i) f.1 = 0} : Set V))
      (uniformCounting V) := by
  cases nonempty_fintype F; let _ : MeasurableSpace V := ⊤
  rw [iIndepSet_iff_meas_biInter (fun _ ↦ MeasurableSpace.measurableSet_top)]
  have hsub : ∀ t : Finset (Fin r), uniformCounting V
      (⋂ i ∈ t, ({f : V | eval (p i) f.1 = 0} : Set V)) =
        ((Fintype.card F : ℝ≥0∞)⁻¹) ^ t.card := fun t ↦ by
    let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    have ht_surj : Function.Surjective (multiEvalLinearMap V (fun j : Fin t.card ↦ p (e j).1)) := by
      intro a; classical
      obtain ⟨f, hf⟩ := hsurj (fun i : Fin r ↦ if hi : i ∈ t then a (e.symm ⟨i, hi⟩) else 0)
      exact ⟨f, _root_.funext fun j ↦ by simpa using congr_fun hf (e j).1⟩
    have hset : (⋂ i ∈ t, ({f : V | eval (p i) f.1 = 0} : Set V)) =
        {f : V | ∀ j : Fin t.card, eval (p (e j).1) f.1 = 0} := by
      ext f; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h j ↦ h (e j).1 (e j).2, fun h i hi ↦ by simpa using h (e.symm ⟨i, hi⟩)⟩
    rw [hset, uniformCounting_multiVanishing_of_surjective ht_surj]
  intro s
  have hsingle : ∀ i : Fin r, uniformCounting V {f : V | eval (p i) f.1 = 0} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := fun i ↦ by simpa using hsub {i}
  rw [hsub s, Finset.prod_congr rfl fun i _ ↦ hsingle i, Finset.prod_const]

/-- Mutual independence of `{f : V | eval p f.1 = 0}` across `p : Fin n → F` under
`ContainsFunctions V`. -/
theorem iIndepSet_vanishingAt_of_containsFunctions {F : Type*} [Field F] [Finite F] {n : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V) :
    iIndepSet (fun p : Fin n → F ↦ ({f : V | eval p f.1 = 0} : Set V))
      (uniformCounting V) := by
  cases nonempty_fintype F
  let e : Fin (Fintype.card F ^ n) ≃ (Fin n → F) := (Fintype.equivFinOfCardEq (by simp)).symm
  exact iIndepSet.of_precomp e.surjective (iIndepSet_vanishingAt_of_surjective_multiEvalLinearMap
    (surjective_multiEvalLinearMap_of_containsFunctions hV e.injective))

/-- Mutual independence of `{f : V | eval (p i) f.1 = 0}` along any injective `p : ι → (Fin n → F)`.
-/
theorem iIndepSet_vanishingAt_comp_of_containsFunctions {F ι : Type*} [Field F] [Finite F]
    {n : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    (hV : ContainsFunctions V) {p : ι → (Fin n → F)} (hp : Function.Injective p) :
    iIndepSet (fun i : ι ↦ ({f : V | eval (p i) f.1 = 0} : Set V)) (uniformCounting V) :=
  iIndepSet.precomp (s := fun x : Fin n → F ↦ ({f : V | eval x f.1 = 0} : Set V)) hp
    (iIndepSet_vanishingAt_of_containsFunctions hV)

/-- Full-domain mutual independence together with marginals `1 / |F|` holds iff
`ContainsFunctions V`. -/
theorem iIndepSet_vanishingAt_and_marginal_iff_containsFunctions {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (V : Submodule F (MvPolynomial (Fin n) F)) [Module.Finite F V] :
    (iIndepSet (fun p : Fin n → F ↦ ({f : V | eval p f.1 = 0} : Set V))
        (uniformCounting V) ∧
      ∀ p : Fin n → F, (uniformCounting V).real {f : V | eval p f.1 = 0} =
        1 / (Fintype.card F : ℝ)) ↔ ContainsFunctions V := by
  refine ⟨fun ⟨hindep, hmarg⟩ ↦ ?_,
    fun hV ↦ ⟨iIndepSet_vanishingAt_of_containsFunctions hV,
      uniformCounting_vanishingAt_field_real hV⟩⟩
  let _ : MeasurableSpace V := ⊤; have : Finite V := Module.finite_of_finite F
  let E : (Fin n → F) → Set V := fun p ↦ {f : V | eval p f.1 = 0}
  have hpt : ∀ p : Fin n → F, uniformCounting V (E p) = (Fintype.card F : ℝ≥0∞)⁻¹ :=
    fun p ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hmarg p, one_div,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
  have hprod_real : (uniformCounting V).real
      (⋂ p ∈ (Finset.univ : Finset (Fin n → F)), E p) =
        ((Fintype.card F : ℝ) ^ (Fintype.card F ^ n))⁻¹ := by
    rw [measureReal_def, hindep.meas_biInter Finset.univ, Finset.prod_congr rfl fun p _ ↦ hpt p,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
  let ψ : V →ₗ[F] ((Fin n → F) → F) := (evalₗ F (Fin n)).comp V.subtype
  have hker_eq :
      Nat.card ↥(⋂ p ∈ (Finset.univ : Finset (Fin n → F)), E p) = Nat.card (LinearMap.ker ψ) :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ by
      simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, E, ψ, LinearMap.mem_ker,
        LinearMap.comp_apply, Submodule.coe_subtype, Set.mem_ofPred_eq]
      exact ⟨_root_.funext, fun h x ↦ congr_fun h x⟩
  have hcard_F_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_gt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [uniformCounting_real_apply, hker_eq,
    natCard_module_eq_pow_finrank (F := F) (W := LinearMap.ker ψ),
    natCard_module_eq_pow_finrank (F := F) (W := V), Nat.cast_pow, Nat.cast_pow, ← zpow_natCast,
    ← zpow_natCast, ← zpow_sub₀ hcard_F_ne, ← zpow_natCast, ← zpow_neg] at hprod_real
  have hexp := (zpow_right_inj₀ (by linarith) hcard_gt.ne').mp hprod_real
  have hrk : (Module.finrank F (LinearMap.range ψ) : ℤ) +
      (Module.finrank F (LinearMap.ker ψ) : ℤ) = (Module.finrank F V : ℤ) := by
    exact_mod_cast LinearMap.finrank_range_add_finrank_ker ψ
  have hrng_dim : Module.finrank F (LinearMap.range ψ) = Module.finrank F ((Fin n → F) → F) := by
    classical rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]; omega
  rw [containsFunctions_iff_surjective_evalₗ, ← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq hrng_dim

/-- Assuming no common basepoint (`∀ p, ∃ f ∈ V, eval p f ≠ 0`), full-domain mutual independence
holds if and only if `ContainsFunctions V`. -/
theorem iIndepSet_vanishingAt_iff_containsFunctions_of_forall_exists_eval_ne_zero {F : Type*}
    [Field F] [Finite F] {n : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    (hbase : ∀ p : Fin n → F, ∃ f ∈ V, eval p f ≠ 0) :
    iIndepSet (fun p : Fin n → F ↦ ({f : V | eval p f.1 = 0} : Set V))
      (uniformCounting V) ↔ ContainsFunctions V := by
  cases nonempty_fintype F
  have hmarg : ∀ p : Fin n → F, (uniformCounting V).real
      {f : V | eval p f.1 = 0} = 1 / (Fintype.card F : ℝ) := fun p ↦ by
    let _ : MeasurableSpace V := ⊤; obtain ⟨f, hfV, hfp⟩ := hbase p
    have hsurj : Function.Surjective (multiEvalLinearMap V (fun _ : Fin 1 ↦ p)) := fun a ↦
      ⟨(a 0 * (eval p f)⁻¹) • ⟨f, hfV⟩, _root_.funext fun i ↦ by
        rw [Subsingleton.elim i 0]; simp [mul_assoc, inv_mul_cancel₀ hfp]⟩
    have hset : ({f : V | eval p f.1 = 0} : Set V) =
        {f : V | ∀ i : Fin 1, eval ((fun _ : Fin 1 ↦ p) i) f.1 = 0} := by ext g; simp
    rw [measureReal_def, hset, uniformCounting_multiVanishing_of_surjective hsurj, pow_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  exact ⟨fun hindep ↦ (iIndepSet_vanishingAt_and_marginal_iff_containsFunctions V).mp
      ⟨hindep, hmarg⟩, iIndepSet_vanishingAt_of_containsFunctions⟩

/-- If `1 ∈ V`, full-domain mutual independence holds if and only if `ContainsFunctions V`. -/
theorem iIndepSet_vanishingAt_iff_containsFunctions_of_one_mem {F : Type*} [Field F] [Finite F]
    {n : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    (h1 : (1 : MvPolynomial (Fin n) F) ∈ V) :
    iIndepSet (fun p : Fin n → F ↦ ({f : V | eval p f.1 = 0} : Set V))
      (uniformCounting V) ↔ ContainsFunctions V :=
  iIndepSet_vanishingAt_iff_containsFunctions_of_forall_exists_eval_ne_zero
    fun _ ↦ ⟨1, h1, by simp⟩

end PointVanishingIndependence

/-! ### Counterexamples over `ZMod 3` -/

section CounterexamplesZMod3

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The `2`-dimensional subspace `{f ∈ (ZMod 3)[X₀]_{≤ 2} | f(0) = 0}` over `ZMod 3`. -/
@[expose] noncomputable def basepointCounterexampleSubspace :
    Submodule (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3)) :=
  restrictDegree (Fin 1) (ZMod 3) 2 ⊓ LinearMap.ker (aeval (0 : Fin 1 → ZMod 3)).toLinearMap

/-- Unfolding equation for `basepointCounterexampleSubspace`. -/
theorem basepointCounterexampleSubspace_def :
    basepointCounterexampleSubspace = restrictDegree (Fin 1) (ZMod 3) 2 ⊓
      LinearMap.ker (aeval (0 : Fin 1 → ZMod 3)).toLinearMap := rfl

/-- Basepoint counterexample over `ZMod 3` (`n = 1`): `basepointCounterexampleSubspace` has
dimension `2` and mutually independent point-vanishing events across `Fin 1 → ZMod 3` yet
`¬ ContainsFunctions`. -/
theorem counterexampleCor36Basepoint :
    Module.Finite (ZMod 3) basepointCounterexampleSubspace ∧
      Module.finrank (ZMod 3) basepointCounterexampleSubspace = 2 ∧
      iIndepSet (fun p : Fin 1 → ZMod 3 ↦ ({f : basepointCounterexampleSubspace | eval p f.1 = 0} :
        Set basepointCounterexampleSubspace))
        (uniformCounting basepointCounterexampleSubspace) ∧
      ¬ ContainsFunctions basepointCounterexampleSubspace := by
  let D := restrictDegree (Fin 1) (ZMod 3) (Fintype.card (ZMod 3) - 1)
  have hD_eq : restrictDegree (Fin 1) (ZMod 3) 2 = D := by dsimp only [D]; rw [ZMod.card 3]
  have hfin : Module.Finite (ZMod 3) basepointCounterexampleSubspace := by
    have : Module.Finite (ZMod 3) D :=
      Module.Finite.equiv (restrictDegreeEvalLinearEquiv (ZMod 3) 1).symm
    have hle : basepointCounterexampleSubspace ≤ D := by
      rw [basepointCounterexampleSubspace_def, hD_eq]; exact inf_le_left
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  let p₀ : Fin 1 → ZMod 3 := 0; let p₁ : Fin 1 → ZMod 3 := fun _ ↦ 1
  let p₂ : Fin 1 → ZMod 3 := fun _ ↦ 2
  have htri_val : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  have hp_tri : ∀ p : Fin 1 → ZMod 3, p = p₀ ∨ p = p₁ ∨ p = p₂ := fun p ↦ by
    have hp_eq : p = fun _ ↦ p 0 := _root_.funext fun i ↦ by rw [Subsingleton.elim i 0]
    rcases htri_val (p 0) with h0 | h1 | h2
    · exact Or.inl (by rw [hp_eq, h0]; rfl)
    · exact Or.inr (Or.inl (by rw [hp_eq, h1]))
    · exact Or.inr (Or.inr (by rw [hp_eq, h2]))
  let j : Fin 2 → (Fin 1 → ZMod 3) := ![p₁, p₂]
  have hj_inj : Function.Injective j := by
    intro i₁ i₂ hji; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl |
      exact False.elim (by have := congr_fun hji 0; revert this; decide)
  have hp₀_notMem : p₀ ∉ Set.range j := by
    rintro ⟨i, hi⟩; fin_cases i <;> exact (by have := congr_fun hi 0; revert this; decide)
  have hf_zero : ∀ f : basepointCounterexampleSubspace, eval p₀ f.1 = 0 := fun f ↦ by
    have hker : aeval (0 : Fin 1 → ZMod 3) f.1 = 0 := f.2.2
    simpa [aeval_def, eval₂_eq_eval_map, p₀] using hker
  have hj_bij : Function.Bijective (multiEvalLinearMap basepointCounterexampleSubspace j) := by
    refine ⟨?_, fun a ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]; intro f hf
      refine Subtype.ext (eq_zero_of_mem_restrictDegree_of_eval_eq_zero (hD_eq ▸ f.2.1) fun x ↦ ?_)
      rcases hp_tri x with rfl | rfl | rfl
      · exact hf_zero f
      · exact congr_fun hf 0
      · exact congr_fun hf 1
    · let φ : (Fin 1 → ZMod 3) → ZMod 3 := Function.extend j a 0
      let g := (restrictDegreeEvalLinearEquiv (ZMod 3) 1).symm φ
      have hg_mem : g.1 ∈ basepointCounterexampleSubspace := by
        rw [basepointCounterexampleSubspace_def, hD_eq, Submodule.mem_inf, LinearMap.mem_ker]
        have h0 : eval p₀ g.1 = 0 := by simp [g, φ, Function.extend_apply' _ _ _ hp₀_notMem]
        exact ⟨g.2, by simpa [aeval_def, eval₂_eq_eval_map, p₀] using h0⟩
      exact ⟨⟨g.1, hg_mem⟩, _root_.funext fun i ↦ by simp [g, φ, hj_inj.extend_apply]⟩
  have hdim : Module.finrank (ZMod 3) basepointCounterexampleSubspace = 2 := by
    rw [(LinearEquiv.ofBijective _ hj_bij).finrank_eq, Module.finrank_fin_fun]
  have hnot : ¬ ContainsFunctions basepointCounterexampleSubspace := fun hV ↦ by
    have hle := card_pow_le_finrank_of_containsFunctions hV; rw [hdim, ZMod.card 3] at hle; omega
  refine ⟨hfin, hdim, ?_, hnot⟩
  let _ : MeasurableSpace basepointCounterexampleSubspace := ⊤
  have : Finite basepointCounterexampleSubspace := Module.finite_of_finite (ZMod 3)
  let E : (Fin 1 → ZMod 3) → Set basepointCounterexampleSubspace :=
    fun p ↦ {f : basepointCounterexampleSubspace | eval p f.1 = 0}
  have hEp₀ : E p₀ = Set.univ := Set.eq_univ_iff_forall.mpr hf_zero
  have hj_indep := iIndepSet_vanishingAt_of_surjective_multiEvalLinearMap hj_bij.2
  rw [iIndepSet_iff_meas_biInter (fun _ ↦ MeasurableSpace.measurableSet_top)]
  intro s; classical
  let s' : Finset (Fin 2) := Finset.univ.filter fun i : Fin 2 ↦ j i ∈ s
  have hinter : (⋂ p ∈ s, E p) = ⋂ i ∈ s', E (j i) := by
    ext f; simp only [Set.mem_iInter, s', Finset.mem_filter, Finset.mem_univ, true_and, E,
      Set.mem_ofPred_eq]
    refine ⟨fun h i hi ↦ h (j i) hi, fun h p hp ↦ ?_⟩
    rcases hp_tri p with rfl | rfl | rfl
    · exact hf_zero f
    · exact h 0 hp
    · exact h 1 hp
  have hs_map : s.erase p₀ = s'.map ⟨j, hj_inj⟩ := by
    ext p; simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk, s',
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hp0, hps⟩ ↦ ?_, fun ⟨i, his, hij⟩ ↦
      ⟨fun h ↦ hp₀_notMem ⟨i, hij.trans h⟩, hij ▸ his⟩⟩
    rcases hp_tri p with rfl | rfl | rfl
    · exact False.elim (hp0 rfl)
    · exact ⟨0, hps, rfl⟩
    · exact ⟨1, hps, rfl⟩
  let μ := uniformCounting basepointCounterexampleSubspace
  have hprod : (∏ p ∈ s, μ (E p)) = ∏ i ∈ s', μ (E (j i)) := by
    have he : (∏ p ∈ s, μ (E p)) = ∏ p ∈ s.erase p₀, μ (E p) := by
      by_cases hp₀ : p₀ ∈ s
      · rw [← Finset.mul_prod_erase _ _ hp₀, hEp₀, IsProbabilityMeasure.measure_univ, one_mul]
      · rw [Finset.erase_eq_of_notMem hp₀]
    rw [he, hs_map, Finset.prod_map]; rfl
  rw [hinter, hprod]; exact hj_indep.meas_biInter s'

/-- Proper-subset counterexample over `ZMod 3` (`n = 1`):
`W = restrictTotalDegree (Fin 1) (ZMod 3) 1` contains `1` and has mutually independent
point-vanishing events on every subset of `r ≤ 2` distinct points in `Fin 1 → ZMod 3`, yet does
not contain all functions. -/
theorem counterexampleCor36ProperSubset :
    let W : Submodule (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3)) :=
      restrictTotalDegree (Fin 1) (ZMod 3) 1
    (1 : MvPolynomial (Fin 1) (ZMod 3)) ∈ W ∧ Module.Finite (ZMod 3) W ∧
      (∀ r ≤ 2, ∀ p : Fin r → (Fin 1 → ZMod 3), Function.Injective p →
        iIndepSet (fun i : Fin r ↦ ({f : W | eval (p i) f.1 = 0} : Set W))
          (uniformCounting W)) ∧ ¬ ContainsFunctions W := by
  let W : Submodule (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3)) :=
    restrictTotalDegree (Fin 1) (ZMod 3) 1
  have hlin_mem : ∀ a b : ZMod 3, C a + C b * X (0 : Fin 1) ∈ W := fun a b ↦
    (mem_restrictTotalDegree (Fin 1) 1 _).mpr <| (totalDegree_add _ _).trans <|
      max_le (by simp) ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))
  refine ⟨extendsRing_restrictTotalDegree.one_mem, inferInstance, ?_, ?_⟩
  · intro r hr p hp; apply iIndepSet_vanishingAt_of_surjective_multiEvalLinearMap; intro a
    match r with
    | 0 => exact ⟨0, Subsingleton.elim _ _⟩
    | 1 =>
      refine ⟨⟨C (a 0), extendsRing_restrictTotalDegree.C_mem (a 0)⟩, _root_.funext fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0]; simp
    | 2 =>
      have hp01 : p 1 0 - p 0 0 ≠ 0 := fun hsub ↦ (by decide : (0 : Fin 2) ≠ 1) <|
        hp (_root_.funext fun j ↦ by rw [Subsingleton.elim j 0]; exact (sub_eq_zero.mp hsub).symm)
      let slope : ZMod 3 := (a 1 - a 0) * (p 1 0 - p 0 0)⁻¹
      refine ⟨⟨C (a 0 - slope * p 0 0) + C slope * X 0, hlin_mem _ _⟩, _root_.funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, multiEvalLinearMap_apply, map_add, map_mul, eval_C, eval_X]; ring
      · simp only [Fin.mk_one, multiEvalLinearMap_apply, map_add, map_mul, eval_C, eval_X]
        calc
          a 0 - slope * p 0 0 + slope * p 1 0 = a 0 + slope * (p 1 0 - p 0 0) := by ring
          _ = a 0 + (a 1 - a 0) := by rw [mul_assoc, inv_mul_cancel₀ hp01, mul_one]
          _ = a 1 := by ring
    | r + 3 => omega
  · intro hW
    have hle := card_pow_le_finrank_of_containsFunctions hW
    rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, ZMod.card 3] at hle; norm_num at hle

end CounterexamplesZMod3

/-! ### Binomial law and asymptotic density of common solutions -/

section BinomialDistribution

/-- Over a finite field `F`, for a finite-dimensional subspace `V ⊆ F[X₁, …, Xₙ]` containing all
functions `(Fin n → F) → F`, the simultaneous-vanishing events
`{f : Fin m → V | ∀ i : Fin m, eval p (f i).1 = 0}` indexed by `p : Fin n → F` are mutually
independent under `uniformCounting (Fin m → V)`. -/
theorem iIndepSet_allVanishingAt_of_containsFunctions {F : Type*} [Field F] [Finite F]
    {n m : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    (hV : ContainsFunctions V) :
    iIndepSet (fun p : Fin n → F ↦
      ({f : Fin m → V | ∀ i : Fin m, eval p (f i).1 = 0} : Set (Fin m → V)))
      (uniformCounting (Fin m → V)) := by
  cases nonempty_fintype F
  let _ : MeasurableSpace V := ⊤; let _ : MeasurableSpace (Fin m → V) := ⊤
  have : Finite V := Module.finite_of_finite F
  let E : (Fin n → F) → Set V := fun p ↦ {g : V | eval p g.1 = 0}
  let A : (Fin n → F) → Set (Fin m → V) := fun p ↦ {f : Fin m → V | ∀ i : Fin m, eval p (f i).1 = 0}
  have hE_indep := iIndepSet_vanishingAt_of_containsFunctions hV
  have hsub : ∀ s : Finset (Fin n → F), uniformCounting (Fin m → V) (⋂ p ∈ s, A p) =
      (((Fintype.card F : ℝ≥0∞)⁻¹) ^ m) ^ s.card := fun s ↦ by
    have hset : (⋂ p ∈ s, A p) = {f : Fin m → V | ∀ i : Fin m, f i ∈ ⋂ p ∈ s, E p} := by
      ext f; simp only [A, E, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h i p hp ↦ h p hp i, fun h p hp i ↦ h i p hp⟩
    have hE_inter : (uniformCounting V).real (⋂ p ∈ s, E p) =
        ((Fintype.card F : ℝ)⁻¹) ^ s.card := by
      rw [measureReal_def, hE_indep.meas_biInter s,
        Finset.prod_congr rfl fun p _ ↦ uniformCounting_vanishingAt_field hV p,
        Finset.prod_const, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hset,
      uniformCounting_real_pi_forall, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hE_inter, ← pow_mul, mul_comm, pow_mul, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
  rw [iIndepSet_iff_meas_biInter (fun _ ↦ MeasurableSpace.measurableSet_top)]; intro s
  have hsingle : ∀ p : Fin n → F, uniformCounting (Fin m → V) (A p) =
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ m := fun p ↦ by simpa using hsub {p}
  rw [hsub s, Finset.prod_congr rfl fun p _ ↦ hsingle p, Finset.prod_const]

/-- Over a finite field `F`, for a finite-dimensional subspace `V ⊆ F[X₁, …, Xₙ]` containing all
functions, `solutionCount V m` has law `binomial (Fintype.card F ^ n) (invCardPowUnit F m)`. -/
theorem hasLaw_solutionCount_binomial {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V) :
    HasLaw (solutionCount V m) (binomial (Fintype.card F ^ n) (invCardPowUnit F m))
      (uniformCounting (Fin m → V)) := by
  let _ : MeasurableSpace (Fin m → V) := ⊤; have : Finite V := Module.finite_of_finite F
  let P := uniformCounting (Fin m → V)
  let A : (Fin n → F) → Set (Fin m → V) := fun p ↦ {f : Fin m → V | ∀ i : Fin m, eval p (f i).1 = 0}
  let X : (Fin n → F) → (Fin m → V) → ℕ := fun p ↦ (A p).indicator (fun _ ↦ (1 : ℕ))
  have hindep : iIndepFun X P :=
    (iIndepSet_allVanishingAt_of_containsFunctions hV).iIndepFun_indicator
  have hber : ∀ p : Fin n → F,
      HasLaw (X p) (bernoulliMeasure (1 : ℕ) 0 (invCardPowUnit F m)) P := fun p ↦ by
    have hp_prob : P.real (A p) = (invCardPowUnit F m : ℝ) := by
      simpa [P, A, uniformCounting_vanishingAt_field_real hV p, inv_pow, coe_invCardPowUnit] using
        uniformCounting_real_pi_forall (fun _ : Fin m ↦ ({g : V | eval p g.1 = 0} : Set V))
    have hunit : (⟨P.real (A p), by simp⟩ : unitInterval) = invCardPowUnit F m :=
      Subtype.ext hp_prob
    simpa only [X, hunit] using hasLaw_indicator_bernoulliMeasure (P := P) (1 : ℕ) (s := A p)
      MeasurableSpace.measurableSet_top.nullMeasurableSet
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hber
  have hcard : Fintype.card (Fin n → F) = Fintype.card F ^ n := by simp
  have hfun : (fun f : Fin m → V ↦ ∑ p : Fin n → F, X p f) = solutionCount V m := by
    ext f; apply Nat.cast_injective (R := ℝ)
    rw [cast_solutionCount_eq_sum_indicator V m f, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : f ∈ A p <;> simp [X, A, hp]
  rwa [hcard, hfun] at hsum

/-- Level-set probability of `solutionLevelSet V m r` as a binomial singleton probability. -/
theorem uniformCounting_solutionLevelSet_eq_binomial {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V)
    (r : ℕ) : (uniformCounting (Fin m → V)).real (solutionLevelSet V m r) =
      (binomial (Fintype.card F ^ n) (invCardPowUnit F m)).real {r} := by
  let _ : MeasurableSpace (Fin m → V) := ⊤; rw [solutionLevelSet_def]
  simpa using (hasLaw_solutionCount_binomial hV).measureReal_eq (p := (· = r))
    (measurableSet_singleton r)

/-- Explicit binomial-coefficient formula for `(uniformCounting (Fin m → V)).real` on level sets. -/
theorem uniformCounting_solutionLevelSet_eq_choose {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V)
    (r : ℕ) : (uniformCounting (Fin m → V)).real (solutionLevelSet V m r) =
      ((Fintype.card F ^ n).choose r : ℝ) * (((Fintype.card F : ℝ) ^ m)⁻¹) ^ r *
        (1 - ((Fintype.card F : ℝ) ^ m)⁻¹) ^ (Fintype.card F ^ n - r) := by
  rw [uniformCounting_solutionLevelSet_eq_binomial hV r, binomial_real_singleton,
    coe_invCardPowUnit]

/-- Over a finite field `F`, for any subspace `V ⊆ F[X₁, …, Xₙ]` containing all functions,
`solutionLevelSet V m r` has asymptotic tuple density `Bin(|F| ^ n, (|F| ^ m)⁻¹) {r}`. -/
theorem hasTupleDensity_solutionLevelSet_binomial {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) (r : ℕ) :
    HasTupleDensity V m (solutionLevelSet V m r)
      ((binomial (Fintype.card F ^ n) (invCardPowUnit F m)).real {r}) := by
  obtain ⟨ℓ, hℓ⟩ := eventually_containsFunctions_degreeTrunc hV; rw [hasTupleDensity_def]
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨ℓ, fun t ht ↦ ?_⟩)
  rw [degreeTruncDensityAt_solutionLevelSet, uniformCounting_solutionLevelSet_eq_binomial (hℓ t ht)]

/-- Evaluation of `tupleDensity V m (solutionLevelSet V m r)` as a binomial singleton probability.
-/
theorem tupleDensity_solutionLevelSet_eq_binomial {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) (r : ℕ) :
    tupleDensity V m (solutionLevelSet V m r) =
      (binomial (Fintype.card F ^ n) (invCardPowUnit F m)).real {r} :=
  (hasTupleDensity_solutionLevelSet_binomial hV r).tupleDensity_eq

/-- Explicit binomial-coefficient formula for `tupleDensity V m (solutionLevelSet V m r)`. -/
theorem tupleDensity_solutionLevelSet_eq_choose {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) (r : ℕ) :
    tupleDensity V m (solutionLevelSet V m r) =
      ((Fintype.card F ^ n).choose r : ℝ) * (((Fintype.card F : ℝ) ^ m)⁻¹) ^ r *
        (1 - ((Fintype.card F : ℝ) ^ m)⁻¹) ^ (Fintype.card F ^ n - r) := by
  rw [tupleDensity_solutionLevelSet_eq_binomial hV r, binomial_real_singleton, coe_invCardPowUnit]

end BinomialDistribution

/-! ### Expectation and variance of the number of common solutions over a finite field -/

section Moments

private lemma hasLaw_cast_solutionCount_map_cast_binomial {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V]
    (hV : ContainsFunctions V) : HasLaw (fun f : Fin m → V ↦ (solutionCount V m f : ℝ))
      ((binomial (Fintype.card F ^ n) (invCardPowUnit F m)).map (Nat.cast : ℕ → ℝ))
      (uniformCounting (Fin m → V)) := by
  let _ : MeasurableSpace (Fin m → V) := ⊤
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((binomial (Fintype.card F ^ n) (invCardPowUnit F m)).map (Nat.cast : ℕ → ℝ))
      (binomial (Fintype.card F ^ n) (invCardPowUnit F m)) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  simpa [Function.comp_def] using hcast.comp (hasLaw_solutionCount_binomial hV)

private lemma sum_mul_tupleDensity_eq_integral_map_cast_binomial {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) (g : ℝ → ℝ) :
    ∑ r ∈ Finset.Iic (Fintype.card F ^ n), g (r : ℝ) * tupleDensity V m (solutionLevelSet V m r) =
      ∫ x : ℝ, g x ∂((binomial (Fintype.card F ^ n) (invCardPowUnit F m)).map (Nat.cast : ℕ → ℝ)) :=
  by
    rw [integral_map_cast_binomial]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tupleDensity_solutionLevelSet_eq_binomial hV r, binomial_real_singleton, smul_eq_mul,
      mul_comm]

/-- Expected solution count `|F| ^ ((n : ℤ) - (m : ℤ))` on a finite-dimensional subspace `V`. -/
theorem integral_solutionCount_field_eq_zpow {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V) :
    ∫ f, (solutionCount V m f : ℝ) ∂(uniformCounting (Fin m → V)) =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
  let _ : MeasurableSpace (Fin m → V) := ⊤
  have hF0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_of_hasLaw_binomial (hasLaw_cast_solutionCount_map_cast_binomial hV),
    coe_invCardPowUnit, Nat.cast_pow, zpow_sub₀ hF0, zpow_natCast, zpow_natCast, div_eq_inv_mul]

/-- The expected solution count on a finite-dimensional subspace `V` equals `1` iff `n = m`. -/
theorem integral_solutionCount_field_eq_one_iff {F : Type*} [Field F] [Finite F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V) :
    ∫ f, (solutionCount V m f : ℝ) ∂(uniformCounting (Fin m → V)) = 1 ↔ n = m := by
  cases nonempty_fintype F
  rw [integral_solutionCount_field_eq_zpow hV,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (Nat.cast_ne_one.mpr Fintype.one_lt_card.ne'),
    sub_eq_zero, Nat.cast_inj]

/-- Variance `|F| ^ ((n : ℤ) - (m : ℤ)) * (1 - |F| ^ (-(m : ℤ)))` of `solutionCount V m`. -/
theorem variance_solutionCount_field_eq {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {V : Submodule F (MvPolynomial (Fin n) F)} [Module.Finite F V] (hV : ContainsFunctions V) :
    variance (fun f : Fin m → V ↦ (solutionCount V m f : ℝ))
        (uniformCounting (Fin m → V)) =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ)) * (1 - (Fintype.card F : ℝ) ^ (-(m : ℤ))) := by
  let _ : MeasurableSpace (Fin m → V) := ⊤
  have hF0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [TauCeti.Probability.variance_of_hasLaw_binomial
      (hasLaw_cast_solutionCount_map_cast_binomial hV),
    coe_invCardPowUnit, Nat.cast_pow, zpow_sub₀ hF0, zpow_neg, zpow_natCast, zpow_natCast,
    div_eq_mul_inv]
  ring

/-- Asymptotic-density expectation `|F| ^ ((n : ℤ) - (m : ℤ))` for arbitrary `V`. -/
theorem sum_mul_tupleDensity_solutionLevelSet_field_eq_zpow {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) :
    ∑ r ∈ Finset.Iic (Fintype.card F ^ n), (r : ℝ) * tupleDensity V m (solutionLevelSet V m r) =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
  have hF0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let μ := (binomial (Fintype.card F ^ n) (invCardPowUnit F m)).map (Nat.cast : ℕ → ℝ)
  rw [sum_mul_tupleDensity_eq_integral_map_cast_binomial hV (fun x : ℝ ↦ x),
    integral_of_hasLaw_binomial (P := μ) HasLaw.fun_id,
    coe_invCardPowUnit, Nat.cast_pow, zpow_sub₀ hF0, zpow_natCast, zpow_natCast, div_eq_inv_mul]

/-- The asymptotic-density expectation equals `1` if and only if `n = m`. -/
theorem sum_mul_tupleDensity_solutionLevelSet_field_eq_one_iff {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) :
    ∑ r ∈ Finset.Iic (Fintype.card F ^ n),
        (r : ℝ) * tupleDensity V m (solutionLevelSet V m r) = 1 ↔ n = m := by
  rw [sum_mul_tupleDensity_solutionLevelSet_field_eq_zpow hV,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (Nat.cast_ne_one.mpr Fintype.one_lt_card.ne'),
    sub_eq_zero, Nat.cast_inj]

/-- Asymptotic-density variance `|F| ^ ((n : ℤ) - (m : ℤ)) * (1 - |F| ^ (-(m : ℤ)))` for any `V`. -/
theorem sum_sq_sub_mul_tupleDensity_solutionLevelSet_field_eq {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) :
    ∑ r ∈ Finset.Iic (Fintype.card F ^ n),
        ((r : ℝ) - (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ))) ^ 2 *
          tupleDensity V m (solutionLevelSet V m r) =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ)) * (1 - (Fintype.card F : ℝ) ^ (-(m : ℤ))) := by
  have hF0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let μ := (binomial (Fintype.card F ^ n) (invCardPowUnit F m)).map (Nat.cast : ℕ → ℝ)
  have hmean : ∫ x : ℝ, x ∂μ = (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
    rw [integral_of_hasLaw_binomial (P := μ) HasLaw.fun_id, coe_invCardPowUnit, Nat.cast_pow,
      zpow_sub₀ hF0, zpow_natCast, zpow_natCast, div_eq_inv_mul]
  have hlhs : ∑ r ∈ Finset.Iic (Fintype.card F ^ n),
      ((r : ℝ) - (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ))) ^ 2 *
        tupleDensity V m (solutionLevelSet V m r) = variance id μ := by
    rw [sum_mul_tupleDensity_eq_integral_map_cast_binomial hV
        (fun x : ℝ ↦ (x - (Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ))) ^ 2),
      ← hmean, ← variance_eq_integral (X := fun x : ℝ ↦ x) aemeasurable_id]
    rfl
  rw [hlhs, TauCeti.Probability.variance_id_map_cast_binomial, coe_invCardPowUnit, Nat.cast_pow,
    zpow_sub₀ hF0, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

/-- Convergence of truncation variances `Var(solutionCount (degreeTrunc V t) m)` as `t → ∞`. -/
theorem tendsto_variance_degreeTrunc_solutionCount_field_eq {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)} (hV : ContainsFunctions V) :
    Filter.Tendsto
      (fun t : ℕ ↦ variance
        (fun f : Fin m → degreeTrunc V t ↦ (solutionCount (degreeTrunc V t) m f : ℝ))
        (uniformCounting (Fin m → degreeTrunc V t)))
      Filter.atTop (nhds ((Fintype.card F : ℝ) ^ ((n : ℤ) - (m : ℤ)) *
        (1 - (Fintype.card F : ℝ) ^ (-(m : ℤ))))) := by
  obtain ⟨ℓ, hℓ⟩ := eventually_containsFunctions_degreeTrunc hV
  exact tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨ℓ, fun t ht ↦ (variance_solutionCount_field_eq (hℓ t ht)).symm⟩)

end Moments

/-! ### Concrete intended-domain witness over `ZMod 3` -/

section ConcreteWitness

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Concrete intended-domain witness over `ZMod 3` (`n = 2, m = 2`) in both finite-dimensional
(`V = restrictTotalDegree (Fin 2) (ZMod 3) 4`) and infinite-dimensional (`⊤`) regimes. -/
theorem zmod_three_two_two_witness :
    let V := restrictTotalDegree (Fin 2) (ZMod 3) 4
    let T : Submodule (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) := ⊤
    ContainsFunctions V ∧ Module.Finite (ZMod 3) V ∧
      HasLaw (solutionCount V 2) (binomial 9 (invCardPowUnit (ZMod 3) 2))
        (uniformCounting (Fin 2 → V)) ∧
      ∫ f, (solutionCount V 2 f : ℝ) ∂(uniformCounting (Fin 2 → V)) = 1 ∧
      variance (fun f : Fin 2 → V ↦ (solutionCount V 2 f : ℝ))
        (uniformCounting (Fin 2 → V)) = 8 / 9 ∧
      ContainsFunctions T ∧ ¬ Module.Finite (ZMod 3) T ∧
      ∀ r : ℕ, HasTupleDensity T 2 (solutionLevelSet T 2 r)
        ((binomial 9 (invCardPowUnit (ZMod 3) 2)).real {r}) := by
  let V := restrictTotalDegree (Fin 2) (ZMod 3) 4
  let T : Submodule (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) := ⊤
  have hV : ContainsFunctions V := containsFunctions_restrictTotalDegree (by rw [ZMod.card 3])
  have h9 : Fintype.card (ZMod 3) ^ 2 = 9 := by rw [ZMod.card 3]; norm_num
  have hnot_fin : ¬ Module.Finite (ZMod 3) T := fun _ ↦ by
    have : Finite T := Module.finite_of_finite (ZMod 3)
    have : Finite (MvPolynomial (Fin 2) (ZMod 3)) :=
      Finite.of_equiv _ (Submodule.topEquiv (R := ZMod 3)).toEquiv
    exact Infinite.not_finite <| Finite.of_injective
      (fun d : ℕ ↦ basisMonomials (Fin 2) (ZMod 3) (Finsupp.single 0 d))
      ((basisMonomials (Fin 2) (ZMod 3)).injective.comp
        fun _ _ h ↦ by simpa using DFunLike.congr_fun h 0)
  refine ⟨hV, inferInstance, h9 ▸ hasLaw_solutionCount_binomial (m := 2) hV,
    (integral_solutionCount_field_eq_one_iff hV).mpr rfl, ?_, containsFunctions_top, hnot_fin,
    fun r ↦ h9 ▸ hasTupleDensity_solutionLevelSet_binomial (m := 2) containsFunctions_top r⟩
  rw [variance_solutionCount_field_eq hV, ZMod.card 3]; norm_num

end ConcreteWitness

end Papers.arxiv_2409_06866
