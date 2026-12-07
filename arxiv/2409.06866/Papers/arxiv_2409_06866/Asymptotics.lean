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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2409_06866.FiniteField

import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Non-Field Impossibility, Poisson Limit, and Benchmarks for Random Polynomial Systems

This module establishes three complements to the finite-field binomial distribution theory for the
number of common solutions of uniformly random multivariate polynomial systems:

1. **Impossibility over non-field finite commutative rings**: Over any nontrivial commutative ring
   `R`, representing the nonzero indicator `nonzeroIndicator R` by a polynomial forces `IsField R`;
   consequently, for `n ≥ 1`, a submodule `M ⊆ R[X₁, …, Xₙ]` can satisfy `ContainsFunctions M`—or,
   over a finite nontrivial commutative ring `R` with `m ≥ 1`, realize the binomial law or binomial
   asymptotic tuple densities with parameters `|R| ^ n` and `(|R| ^ m)⁻¹`—only when `IsField R`.
2. **Asymptotic `Poisson(1)` law for square systems (`m = n ≥ 1`) as `|F| → ∞`**: Along any filter
   where `Fintype.card (F i) → ∞`—and concretely along all prime powers `q → ∞` via
   `PrimePowField` as well as along primes `p → ∞` via `ZMod p`—the probability or
   asymptotic tuple density of having `k` common solutions converges to
   `(ProbabilityTheory.poissonMeasure 1).real {k} = Real.exp (-1) / k!`.
3. **Cryptographic benchmark over `ZMod 19` and non-prime finite field witness over `𝔽₄`**: Exact
   and `4`-decimal-place verified probability `≈ 0.9987` that `3` random polynomials in
   `(ZMod 19)[X₁, X₂]` have at most `1` common solution, together with an instantiation of the
   finite-dimensional and infinite-dimensional binomial theory over `GaloisField 2 2`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2409_06866`.

* `nonzeroIndicator`, `isField_of_exists_eval_eq_nonzeroIndicator`, `isField_of_containsFunctions`,
  `containsFunctions_top_iff_isField`, `exists_containsFunctions_iff_isField`,
  `containsFunctions_top_fin_zero`: nonzero indicator and algebraic field characterizations of
  `ContainsFunctions` (plus sharpness at `n = 0`).
* `containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq`,
  `isField_of_hasLaw_solutionCount_binomial`, `not_hasLaw_solutionCount_binomial_of_not_isField`,
  `isField_of_tupleDensity_solutionLevelSet_eq_binomial`,
  `exists_tupleDensity_solutionLevelSet_ne_binomial_of_not_isField`: impossibility of the
  `Bin(|R| ^ n, (|R| ^ m)⁻¹)` solution-count law or asymptotic tuple density over any finite
  commutative ring `R` that is not a field (`n ≥ 1, m ≥ 1`).
* `PrimePowField`, `card_primePowField`, `natCard_primePowField`,
  `neBot_comap_val_isPrimePow_atTop`, `neBot_comap_val_prime_atTop`: canonical Galois field family
  indexed by `{q : ℕ // IsPrimePow q}` and non-triviality of the prime-power and prime `atTop`
  filters.
* `tendsto_binomial_card_pow_poissonMeasure_one`,
  `tendsto_uniformCounting_solutionLevelSet_poissonMeasure_one`,
  `tendsto_tupleDensity_solutionLevelSet_poissonMeasure_one`,
  `tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one`,
  `tendsto_tupleDensity_top_solutionLevelSet_exp_div_factorial`,
  `tendsto_primePowField_tupleDensity_top_solutionLevelSet_poissonMeasure_one`,
  `tendsto_primePowField_tupleDensity_top_solutionLevelSet_exp_div_factorial`,
  `tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_poissonMeasure_one`,
  `tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_exp_div_factorial`: convergence to
  `Poisson(1)` (`e⁻¹ / k!`) for square systems (`m = n ≥ 1`) as the field size tends to `∞`.
* `zmod19_atMostOneSolution_prob_eq`, `zmod19_hasTupleDensity_atMostOneSolution`,
  `zmod19_atMostOneSolution_tupleDensity_eq`, `zmod19_atMostOneSolution_bounds`,
  `zmod19_atMostOneSolution_approx_09987`, `galoisField_two_two_witness`: concrete `ZMod 19`
  (`n = 2, m = 3`) at-most-one-solution probability `≈ 0.9987` and `𝔽₄` (`GaloisField 2 2`,
  `n = 2, m = 2`) finite- and infinite-dimensional witnesses.

## Source correspondence

* **Section 3, Remark 3.7**: `nonzeroIndicator`, `isField_of_exists_eval_eq_nonzeroIndicator`,
  `isField_of_containsFunctions`, `containsFunctions_top_iff_isField`,
  `exists_containsFunctions_iff_isField`,
  `containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq`,
  `isField_of_hasLaw_solutionCount_binomial`, `not_hasLaw_solutionCount_binomial_of_not_isField`,
  `isField_of_tupleDensity_solutionLevelSet_eq_binomial`,
  `exists_tupleDensity_solutionLevelSet_ne_binomial_of_not_isField`.
* **Section 1, Introduction** & **Section 3, Corollary 3.9**: `PrimePowField`,
  `card_primePowField`, `tendsto_binomial_card_pow_poissonMeasure_one`,
  `tendsto_uniformCounting_solutionLevelSet_poissonMeasure_one`,
  `tendsto_tupleDensity_solutionLevelSet_poissonMeasure_one`,
  `tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one`,
  `tendsto_tupleDensity_top_solutionLevelSet_exp_div_factorial`,
  `tendsto_primePowField_tupleDensity_top_solutionLevelSet_poissonMeasure_one`,
  `tendsto_primePowField_tupleDensity_top_solutionLevelSet_exp_div_factorial`,
  `tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_poissonMeasure_one`,
  `tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_exp_div_factorial`.
* **Section 1** (prime-power finite fields `𝔽_q` with `q = p^r`) & **Section 5, Future Work**:
  `galoisField_two_two_witness`, `zmod19_atMostOneSolution_prob_eq`,
  `zmod19_hasTupleDensity_atMostOneSolution`, `zmod19_atMostOneSolution_tupleDensity_eq`,
  `zmod19_atMostOneSolution_bounds`, `zmod19_atMostOneSolution_approx_09987`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Papers.arxiv_2409_06866

namespace Papers.arxiv_2409_06866

/-! ### Non-field impossibility of `ContainsFunctions` and of the binomial law -/

section NonFieldImpossibility

/-- The `{0, 1}`-valued nonzero indicator on `R`, sending `0` to `0` and every nonzero element of
`R` to `1`. -/
@[expose] noncomputable def nonzeroIndicator (R : Type*) [Zero R] [One R] (r : R) : R :=
  @ite R (r = 0) (Classical.propDecidable (r = 0)) 0 1

/-- Unfolding equation for `nonzeroIndicator`. -/
theorem nonzeroIndicator_def (R : Type*) [Zero R] [One R] (r : R) :
    nonzeroIndicator R r = @ite R (r = 0) (Classical.propDecidable (r = 0)) 0 1 := rfl

@[simp, grind =] theorem nonzeroIndicator_zero (R : Type*) [Zero R] [One R] :
    nonzeroIndicator R 0 = 0 := by
  rw [nonzeroIndicator_def, ite_eq_left rfl]

@[simp, grind =] theorem nonzeroIndicator_of_ne_zero {R : Type*} [Zero R] [One R] {r : R}
    (hr : r ≠ 0) : nonzeroIndicator R r = 1 := by
  rw [nonzeroIndicator_def, ite_eq_right hr]

/-- Over a nontrivial commutative ring `R`, if some univariate polynomial `f : Polynomial R`
represents `nonzeroIndicator R` via `Polynomial.eval`, then `R` is a field. -/
theorem isField_of_exists_eval_eq_nonzeroIndicator {R : Type*} [CommRing R] [Nontrivial R]
    (h : ∃ f : Polynomial R, ∀ r : R, Polynomial.eval r f = nonzeroIndicator R r) : IsField R := by
  obtain ⟨f, hf⟩ := h
  have h0 : f.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hf 0, nonzeroIndicator_zero]
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
  refine ⟨exists_pair_ne R, mul_comm, fun {r} hr ↦ ⟨Polynomial.eval r g, ?_⟩⟩
  have hr_eval := hf r
  rwa [Polynomial.eval_mul, Polynomial.eval_X, nonzeroIndicator_of_ne_zero hr] at hr_eval

/-- Over a nontrivial commutative ring `R`, if `n ≥ 1` and a submodule `M ⊆ R[X₁, …, Xₙ]` contains
all functions `(Fin n → R) → R`, then `R` is a field. -/
theorem isField_of_containsFunctions {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n)
    {M : Submodule R (MvPolynomial (Fin n) R)} (hM : ContainsFunctions M) : IsField R := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [containsFunctions_def] at hM
  obtain ⟨F, _, hF_eval⟩ := hM (fun x : Fin n → R ↦ nonzeroIndicator R (x i₀))
  let ψ : MvPolynomial (Fin n) R →ₐ[R] Polynomial R :=
    aeval (fun i : Fin n ↦ if i = i₀ then Polynomial.X else 0)
  refine isField_of_exists_eval_eq_nonzeroIndicator ⟨ψ F, fun r ↦ ?_⟩
  let pt : Fin n → R := fun i ↦ if i = i₀ then r else 0
  have hcomp : (Polynomial.aeval r).comp ψ = aeval pt := by
    ext i
    by_cases hi : i = i₀ <;> simp [ψ, pt, hi]
  calc
    Polynomial.eval r (ψ F) = ((Polynomial.aeval r).comp ψ) F := rfl
    _ = eval pt F := by rw [hcomp]; rfl
    _ = nonzeroIndicator R r := by simpa [pt] using hF_eval pt

/-- Over a finite nontrivial commutative ring `R` and `n ≥ 1`, the full polynomial ring
`(⊤ : Submodule R (MvPolynomial (Fin n) R))` contains all functions `(Fin n → R) → R` if and only
if `R` is a field. -/
theorem containsFunctions_top_iff_isField {R : Type*} [CommRing R] [Finite R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) :
    ContainsFunctions (⊤ : Submodule R (MvPolynomial (Fin n) R)) ↔ IsField R := by
  refine ⟨isField_of_containsFunctions hn, fun hF ↦ ?_⟩
  let _ : Field R := hF.toField
  exact containsFunctions_top

/-- Over a finite nontrivial commutative ring `R` and `n ≥ 1`, there exists an `R`-submodule
`M ⊆ R[X₁, …, Xₙ]` satisfying `ContainsFunctions M` if and only if `R` is a field. -/
theorem exists_containsFunctions_iff_isField {R : Type*} [CommRing R] [Finite R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) :
    (∃ M : Submodule R (MvPolynomial (Fin n) R), ContainsFunctions M) ↔ IsField R :=
  ⟨fun ⟨_, hM⟩ ↦ isField_of_containsFunctions hn hM,
    fun hF ↦ ⟨⊤, (containsFunctions_top_iff_isField hn).mpr hF⟩⟩

/-- In `0` variables (`Fin 0`), `(⊤ : Submodule R (MvPolynomial (Fin 0) R))` contains all functions
over every commutative semiring `R`, showing that `1 ≤ n` in `isField_of_containsFunctions` cannot
be omitted. -/
theorem containsFunctions_top_fin_zero (R : Type*) [CommSemiring R] :
    ContainsFunctions (⊤ : Submodule R (MvPolynomial (Fin 0) R)) := by
  rw [containsFunctions_def]
  intro φ
  exact ⟨C (φ Fin.elim0), trivial, fun x ↦ by rw [eval_C, Subsingleton.elim x Fin.elim0]⟩

private lemma containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq_of_finite
    {R : Type*} [CommRing R] [Fintype R] {n m : ℕ} (hm : 1 ≤ m)
    {M : Submodule R (MvPolynomial (Fin n) R)} [Finite M]
    (hprob : (uniformCounting (Fin m → M)).real
        (solutionLevelSet M m (Fintype.card R ^ n)) =
      (binomial (Fintype.card R ^ n) (invCardPowUnit R m)).real {Fintype.card R ^ n}) :
    ContainsFunctions M := by
  classical
  let φ : M →+ ((Fin n → R) → R) :=
    { toFun := fun g p ↦ eval p g.1
      map_zero' := by ext p; simp
      map_add' := fun g₁ g₂ ↦ by ext p; simp }
  let Z : Set M := {g : M | ∀ p : Fin n → R, eval p g.1 = 0}
  have hlevel : solutionLevelSet M m (Fintype.card R ^ n) =
      {f : Fin m → M | ∀ i : Fin m, f i ∈ Z} := by
    ext f
    rw [mem_solutionLevelSet_iff, solutionCount_eq_natCard]
    let s : Finset (Fin n → R) :=
      Finset.univ.filter fun p : Fin n → R ↦ ∀ i : Fin m, eval p (f i).1 = 0
    have hs_set : {p : Fin n → R | ∀ i : Fin m, eval p (f i).1 = 0} = (s : Set (Fin n → R)) := by
      ext p; simp [s]
    have hcard_dom : Fintype.card (Fin n → R) = Fintype.card R ^ n := by simp
    rw [hs_set, Nat.card_coe_set_eq, Set.ncard_coe_finset, ← hcard_dom, Finset.card_eq_iff_eq_univ,
      Finset.eq_univ_iff_forall]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Z, Set.mem_ofPred_eq]
    exact ⟨fun h i p ↦ h p i, fun h p i ↦ h i p⟩
  have hker_card : ∀ z : Set.range φ, Nat.card {g : M // φ g = z.1} = Nat.card φ.ker := fun z ↦ by
    obtain ⟨g₀, hg₀⟩ := z.2
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨g.1 - g₀, by simp [map_sub, g.2, hg₀]⟩
        invFun := fun k ↦ ⟨k.1 + g₀, by simp [map_add, show φ k.1 = 0 from k.2, hg₀]⟩
        left_inv := fun g ↦ Subtype.ext (sub_add_cancel g.1 g₀)
        right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 g₀) }
  have hM_card : Nat.card M = Nat.card ↥(Set.range φ) * Nat.card φ.ker := by
    let e : M ≃ Σ z : Set.range φ, {g : M // φ g = z.1} :=
      { toFun := fun g ↦ ⟨⟨φ g, ⟨g, rfl⟩⟩, ⟨g, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          rcases p with ⟨⟨z, hz⟩, ⟨g, hgz⟩⟩
          change φ g = z at hgz; subst hgz; rfl }
    cases nonempty_fintype ↥(Set.range φ)
    rw [Nat.card_congr e, Nat.card_sigma,
      Finset.sum_congr rfl (fun z _ ↦ hker_card z), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hZ_card : Nat.card ↥Z = Nat.card φ.ker :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun g ↦ by
      simp only [Z, φ, AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Set.mem_ofPred_eq]
      exact ⟨_root_.funext, fun h p ↦ congr_fun h p⟩
  have hker_ne : (Nat.card φ.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hZ_prob : (uniformCounting M).real Z = (Nat.card ↥(Set.range φ) : ℝ)⁻¹ := by
    rw [uniformCounting_real_apply, hZ_card, hM_card, Nat.cast_mul, mul_comm]
    exact div_mul_cancel_left₀ hker_ne (Nat.card ↥(Set.range φ) : ℝ)
  have hlhs : (uniformCounting (Fin m → M)).real
      (solutionLevelSet M m (Fintype.card R ^ n)) = ((Nat.card ↥(Set.range φ) : ℝ)⁻¹) ^ m := by
    rw [hlevel, uniformCounting_real_pi_forall, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hZ_prob]
  have hrhs : (binomial (Fintype.card R ^ n) (invCardPowUnit R m)).real {Fintype.card R ^ n} =
      (((Fintype.card R : ℝ) ^ (Fintype.card R ^ n))⁻¹) ^ m := by
    rw [binomial_real_self, coe_invCardPowUnit, inv_pow, ← pow_mul, mul_comm, pow_mul, ← inv_pow]
  rw [hlhs, hrhs] at hprob
  have hrng_pos : (0 : ℝ) < (Nat.card ↥(Set.range φ) : ℝ) := by
    have : Nonempty ↥(Set.range φ) := ⟨⟨0, 0, map_zero φ⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card R : ℝ) ^ (Fintype.card R ^ n) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hinv_eq : (Nat.card ↥(Set.range φ) : ℝ)⁻¹ =
      ((Fintype.card R : ℝ) ^ (Fintype.card R ^ n))⁻¹ :=
    (pow_left_inj₀ (by positivity) (by positivity) (by omega : m ≠ 0)).mp hprob
  have hcast_eq : (Nat.card ↥(Set.range φ) : ℝ) =
      ((Fintype.card R ^ (Fintype.card R ^ n) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact inv_inj.mp hinv_eq
  have hncard : (Set.range φ).ncard = (Set.univ : Set ((Fin n → R) → R)).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.cast_injective hcast_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  have huniv : Set.range φ = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hncard.ge
  rw [containsFunctions_def]
  intro ψ
  obtain ⟨g, hg⟩ := Set.eq_univ_iff_forall.mp huniv ψ
  exact ⟨g.1, g.2, fun p ↦ congr_fun hg p⟩

/-- Over a finite commutative ring `R`, if `m ≥ 1` and a finitely generated submodule
`M ⊆ R[X₁, …, Xₙ]` assigns to the maximum level set `solutionLevelSet M m (|R| ^ n)` the binomial
probability `Bin(|R| ^ n, (|R| ^ m)⁻¹) {|R| ^ n}`, then `M` contains all functions
`(Fin n → R) → R`. -/
theorem containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq {R : Type*}
    [CommRing R] [Fintype R] {n m : ℕ} (hm : 1 ≤ m)
    {M : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R M]
    (hprob : (uniformCounting (Fin m → M)).real
        (solutionLevelSet M m (Fintype.card R ^ n)) =
      (binomial (Fintype.card R ^ n) (invCardPowUnit R m)).real {Fintype.card R ^ n}) :
    ContainsFunctions M := by
  have : Finite M := Module.finite_of_finite R
  exact containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq_of_finite hm hprob

/-- Over a finite nontrivial commutative ring `R` with `n ≥ 1` and `m ≥ 1`, if `solutionCount M m`
for a finitely generated submodule `M ⊆ R[X₁, …, Xₙ]` follows the binomial law
`Bin(|R| ^ n, (|R| ^ m)⁻¹)` under `uniformCounting (Fin m → M)`, then `R` is a field. -/
theorem isField_of_hasLaw_solutionCount_binomial {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {M : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R M]
    (hLaw : HasLaw (solutionCount M m) (binomial (Fintype.card R ^ n) (invCardPowUnit R m))
      (uniformCounting (Fin m → M))) :
    IsField R := by
  let _ : MeasurableSpace (Fin m → M) := ⊤
  have hprob : (uniformCounting (Fin m → M)).real
      (solutionLevelSet M m (Fintype.card R ^ n)) =
        (binomial (Fintype.card R ^ n) (invCardPowUnit R m)).real {Fintype.card R ^ n} := by
    rw [solutionLevelSet_def]
    simpa using hLaw.measureReal_eq (p := (· = Fintype.card R ^ n)) (measurableSet_singleton _)
  exact isField_of_containsFunctions hn
    (containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq hm hprob)

/-- Over any finite nontrivial commutative ring `R` that is not a field, for `n ≥ 1`, `m ≥ 1`, and
every finitely generated submodule `M ⊆ R[X₁, …, Xₙ]`, `solutionCount M m` does not have law
`Bin(|R| ^ n, (|R| ^ m)⁻¹)` under `uniformCounting (Fin m → M)`. -/
theorem not_hasLaw_solutionCount_binomial_of_not_isField {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] (hR : ¬ IsField R) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (M : Submodule R (MvPolynomial (Fin n) R)) [Module.Finite R M] :
    ¬ HasLaw (solutionCount M m) (binomial (Fintype.card R ^ n) (invCardPowUnit R m))
      (uniformCounting (Fin m → M)) :=
  fun hLaw ↦ hR (isField_of_hasLaw_solutionCount_binomial hn hm hLaw)

/-- Over a finite nontrivial commutative ring `R` with `n ≥ 1` and `m ≥ 1`, if every level set
`solutionLevelSet M m k` of an arbitrary submodule `M ⊆ R[X₁, …, Xₙ]` has asymptotic tuple density
`Bin(|R| ^ n, (|R| ^ m)⁻¹) {k}`, then `R` is a field. -/
theorem isField_of_tupleDensity_solutionLevelSet_eq_binomial {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {M : Submodule R (MvPolynomial (Fin n) R)}
    (hdens : ∀ k : ℕ, tupleDensity M m (solutionLevelSet M m k) =
      (binomial (Fintype.card R ^ n) (invCardPowUnit R m)).real {k}) :
    IsField R := by
  obtain ⟨T₀, hT₀⟩ := eventually_degreeTruncDensityAt_solutionLevelSet_eq_tupleDensity M m
  have hprob : (uniformCounting (Fin m → degreeTrunc M T₀)).real
      (solutionLevelSet (degreeTrunc M T₀) m (Fintype.card R ^ n)) =
        (binomial (Fintype.card R ^ n) (invCardPowUnit R m)).real {Fintype.card R ^ n} := by
    rw [← degreeTruncDensityAt_solutionLevelSet, hT₀ T₀ le_rfl (Fintype.card R ^ n),
      hdens (Fintype.card R ^ n)]
  have htrunc : ContainsFunctions (degreeTrunc M T₀) :=
    containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq_of_finite hm hprob
  exact isField_of_containsFunctions hn (htrunc.mono (degreeTrunc_le M T₀))

/-- Over any finite nontrivial commutative ring `R` that is not a field, for `n ≥ 1`, `m ≥ 1`, and
every submodule `M ⊆ R[X₁, …, Xₙ]`, at least one level set `solutionLevelSet M m k` has asymptotic
tuple density distinct from `Bin(|R| ^ n, (|R| ^ m)⁻¹) {k}`. -/
theorem exists_tupleDensity_solutionLevelSet_ne_binomial_of_not_isField {R : Type*} [CommRing R]
    [Fintype R] [Nontrivial R] (hR : ¬ IsField R) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (M : Submodule R (MvPolynomial (Fin n) R)) :
    ∃ k : ℕ, tupleDensity M m (solutionLevelSet M m k) ≠
      (binomial (Fintype.card R ^ n) (invCardPowUnit R m)).real {k} := by
  by_contra! h
  exact hR (isField_of_tupleDensity_solutionLevelSet_eq_binomial hn hm h)

end NonFieldImpossibility

/-! ### Canonical prime-power finite field family `PrimePowField` -/

section PrimePowField

/-- Canonical finite field of prime-power order `q`, constructed as the Galois field of
characteristic `q.1.minFac` and degree `Nat.log q.1.minFac q.1`. -/
@[expose] def PrimePowField (q : {q : ℕ // IsPrimePow q}) : Type :=
  @GaloisField q.1.minFac ⟨Nat.minFac_prime q.2.ne_one⟩ (Nat.log q.1.minFac q.1)

/-- Unfolding equation for `PrimePowField`. -/
theorem PrimePowField_def (q : {q : ℕ // IsPrimePow q}) :
    PrimePowField q =
      @GaloisField q.1.minFac ⟨Nat.minFac_prime q.2.ne_one⟩ (Nat.log q.1.minFac q.1) := rfl

/-- Field structure on `PrimePowField q`. -/
noncomputable instance instFieldPrimePowField (q : {q : ℕ // IsPrimePow q}) :
    Field (PrimePowField q) :=
  let _ : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.ne_one⟩
  inferInstanceAs (Field (GaloisField q.1.minFac (Nat.log q.1.minFac q.1)))

/-- Canonical `Fintype` structure on `PrimePowField q`. -/
noncomputable instance instFintypePrimePowField (q : {q : ℕ // IsPrimePow q}) :
    Fintype (PrimePowField q) :=
  let _ : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.ne_one⟩
  Fintype.ofFinite (GaloisField q.1.minFac (Nat.log q.1.minFac q.1))

/-- `Nat.card` of `PrimePowField q` equals `q.1`. -/
@[grind =] theorem natCard_primePowField (q : {q : ℕ // IsPrimePow q}) :
    Nat.card (PrimePowField q) = q.1 := by
  obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff q.1).mp q.2
  have hp_min : q.1.minFac = p := by rw [← hpk, hp.pow_minFac hk_pos.ne']
  have hlog : Nat.log q.1.minFac q.1 = k := by
    rw [hp_min, ← hpk, Nat.log_pow hp.one_lt]
  let _ : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.ne_one⟩
  change Nat.card (GaloisField q.1.minFac (Nat.log q.1.minFac q.1)) = q.1
  rw [GaloisField.card _ _ (hlog ▸ hk_pos.ne'), hlog, hp_min, hpk]

/-- `Fintype.card` of `PrimePowField q` equals `q.1`. -/
@[simp] theorem card_primePowField (q : {q : ℕ // IsPrimePow q}) :
    Fintype.card (PrimePowField q) = q.1 := by
  rw [← Nat.card_eq_fintype_card, natCard_primePowField]

/-- The filter `Filter.comap Subtype.val Filter.atTop` on `{p : ℕ // p.Prime}` is non-trivial. -/
scoped instance neBot_comap_val_prime_atTop :
    (Filter.comap (Subtype.val : {p : ℕ // p.Prime} → ℕ) Filter.atTop).NeBot := by
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨⟨p, hp⟩, hN p hpN⟩

/-- The filter `Filter.comap Subtype.val Filter.atTop` on `{q : ℕ // IsPrimePow q}` is
non-trivial. -/
scoped instance neBot_comap_val_isPrimePow_atTop :
    (Filter.comap (Subtype.val : {q : ℕ // IsPrimePow q} → ℕ) Filter.atTop).NeBot := by
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨⟨p, hp.isPrimePow⟩, hN p hpN⟩

end PrimePowField

/-! ### Poisson(1) limit for square polynomial systems (`m = n ≥ 1`) as `|F| → ∞` -/

section PoissonLimit

private lemma tendsto_choose_inv_pow_atTop_poissonMeasure_one (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N.choose k : ℝ) * ((N : ℝ)⁻¹) ^ k * (1 - (N : ℝ)⁻¹) ^ (N - k))
      Filter.atTop (nhds ((poissonMeasure 1).real {k})) := by
  have hr : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (N : ℝ)⁻¹) Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_inv_cancel₀ hN0).symm
  have hlim := tendsto_choose_mul_pow_of_tendsto_mul_atTop k hr
  have hpoiss : (poissonMeasure 1).real {k} = Real.exp (-1) * (1 : ℝ) ^ k / (k.factorial : ℝ) := by
    simp [poissonMeasure_real_singleton]
  rwa [← hpoiss] at hlim

/-- Along any family of finite fields `F i` whose cardinalities tend to `∞` along `l`, for `n ≥ 1`
and any `k : ℕ`, the binomial singleton probability `Bin(|F i| ^ n, (|F i| ^ n)⁻¹) {k}` converges
to `(poissonMeasure 1).real {k}`. -/
theorem tendsto_binomial_card_pow_poissonMeasure_one {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hq : Filter.Tendsto (fun i ↦ Fintype.card (F i)) l Filter.atTop) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    Filter.Tendsto
      (fun i ↦ (binomial (Fintype.card (F i) ^ n) (invCardPowUnit (F i) n)).real {k})
      l (nhds ((poissonMeasure 1).real {k})) := by
  have hN : Filter.Tendsto (fun i ↦ Fintype.card (F i) ^ n) l Filter.atTop :=
    Filter.tendsto_atTop_mono (fun i ↦ Nat.le_self_pow (by omega : n ≠ 0) (Fintype.card (F i))) hq
  have hcomp := (tendsto_choose_inv_pow_atTop_poissonMeasure_one k).comp hN
  refine hcomp.congr fun i ↦ ?_
  simp only [Function.comp_apply, binomial_real_singleton, coe_invCardPowUnit, Nat.cast_pow]

/-- Along any family of finite fields `F i` with `Fintype.card (F i) → ∞` and finite-dimensional
function-representing subspaces `V i ⊆ (F i)[X₁, …, Xₙ]` (`n ≥ 1`), the `uniformCounting`
probability of having `k` common solutions converges to `(poissonMeasure 1).real {k}`. -/
theorem tendsto_uniformCounting_solutionLevelSet_poissonMeasure_one {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hq : Filter.Tendsto (fun i ↦ Fintype.card (F i)) l Filter.atTop) {n : ℕ} (hn : 1 ≤ n)
    {V : ∀ i, Submodule (F i) (MvPolynomial (Fin n) (F i))} [∀ i, Module.Finite (F i) (V i)]
    (hV : ∀ i, ContainsFunctions (V i)) (k : ℕ) :
    Filter.Tendsto
      (fun i ↦ (uniformCounting (Fin n → V i)).real (solutionLevelSet (V i) n k))
      l (nhds ((poissonMeasure 1).real {k})) :=
  (tendsto_binomial_card_pow_poissonMeasure_one hq hn k).congr fun i ↦
    (uniformCounting_solutionLevelSet_eq_binomial (hV i) k).symm

/-- Along any family of finite fields `F i` with `Fintype.card (F i) → ∞` and function-representing
subspaces `V i ⊆ (F i)[X₁, …, Xₙ]` (`n ≥ 1`), the asymptotic tuple density of `n`-tuples having `k`
common solutions converges to `(poissonMeasure 1).real {k}`. -/
theorem tendsto_tupleDensity_solutionLevelSet_poissonMeasure_one {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hq : Filter.Tendsto (fun i ↦ Fintype.card (F i)) l Filter.atTop) {n : ℕ} (hn : 1 ≤ n)
    {V : ∀ i, Submodule (F i) (MvPolynomial (Fin n) (F i))}
    (hV : ∀ i, ContainsFunctions (V i)) (k : ℕ) :
    Filter.Tendsto
      (fun i ↦ tupleDensity (V i) n (solutionLevelSet (V i) n k))
      l (nhds ((poissonMeasure 1).real {k})) :=
  (tendsto_binomial_card_pow_poissonMeasure_one hq hn k).congr fun i ↦
    (tupleDensity_solutionLevelSet_eq_binomial (hV i) k).symm

/-- Along any family of finite fields `F i` with `Fintype.card (F i) → ∞`, for `n ≥ 1`, the
asymptotic tuple density of systems of `n` polynomials in `(F i)[X₁, …, Xₙ]` having `k` common
solutions converges to `(poissonMeasure 1).real {k}`. -/
theorem tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hq : Filter.Tendsto (fun i ↦ Fintype.card (F i)) l Filter.atTop) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    Filter.Tendsto
      (fun i ↦ tupleDensity (⊤ : Submodule (F i) (MvPolynomial (Fin n) (F i))) n
        (solutionLevelSet (⊤ : Submodule (F i) (MvPolynomial (Fin n) (F i))) n k))
      l (nhds ((poissonMeasure 1).real {k})) :=
  tendsto_tupleDensity_solutionLevelSet_poissonMeasure_one hq hn (fun _ ↦ containsFunctions_top) k

/-- Explicit `Real.exp (-1) / k!` form of the `Poisson(1)` limit for the asymptotic tuple density
of square polynomial systems (`m = n ≥ 1`) over `(F i)[X₁, …, Xₙ]` as `Fintype.card (F i) → ∞`. -/
theorem tendsto_tupleDensity_top_solutionLevelSet_exp_div_factorial {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hq : Filter.Tendsto (fun i ↦ Fintype.card (F i)) l Filter.atTop) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    Filter.Tendsto
      (fun i ↦ tupleDensity (⊤ : Submodule (F i) (MvPolynomial (Fin n) (F i))) n
        (solutionLevelSet (⊤ : Submodule (F i) (MvPolynomial (Fin n) (F i))) n k))
      l (nhds (Real.exp (-1) / (k.factorial : ℝ))) := by
  have hpoiss : (poissonMeasure 1).real {k} = Real.exp (-1) / (k.factorial : ℝ) := by
    simp [poissonMeasure_real_singleton]
  simpa [hpoiss] using tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one hq hn k

/-- As the prime power `q` tends to `∞` along `{q : ℕ // IsPrimePow q}`, for `n ≥ 1`, the asymptotic
tuple density of systems of `n` polynomials in `(PrimePowField q)[X₁, …, Xₙ]` with `k`
common solutions converges to `(poissonMeasure 1).real {k}`. -/
theorem tendsto_primePowField_tupleDensity_top_solutionLevelSet_poissonMeasure_one {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        tupleDensity
          (⊤ : Submodule (PrimePowField q)
            (MvPolynomial (Fin n) (PrimePowField q))) n
          (solutionLevelSet
            (⊤ : Submodule (PrimePowField q)
              (MvPolynomial (Fin n) (PrimePowField q))) n k))
      (Filter.comap Subtype.val Filter.atTop)
      (nhds ((poissonMeasure 1).real {k})) := by
  have hq : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦ Fintype.card (PrimePowField q))
      (Filter.comap Subtype.val Filter.atTop) Filter.atTop := by
    simpa [card_primePowField] using
      (Filter.tendsto_comap : Filter.Tendsto (Subtype.val : {q : ℕ // IsPrimePow q} → ℕ) _ _)
  exact tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one hq hn k

/-- As the prime power `q` tends to `∞` along `{q : ℕ // IsPrimePow q}`, for `n ≥ 1`, the asymptotic
tuple density of systems of `n` polynomials in `(PrimePowField q)[X₁, …, Xₙ]` with `k`
common solutions converges to `Real.exp (-1) / k!`. -/
theorem tendsto_primePowField_tupleDensity_top_solutionLevelSet_exp_div_factorial {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        tupleDensity
          (⊤ : Submodule (PrimePowField q)
            (MvPolynomial (Fin n) (PrimePowField q))) n
          (solutionLevelSet
            (⊤ : Submodule (PrimePowField q)
              (MvPolynomial (Fin n) (PrimePowField q))) n k))
      (Filter.comap Subtype.val Filter.atTop)
      (nhds (Real.exp (-1) / (k.factorial : ℝ))) := by
  have hpoiss : (poissonMeasure 1).real {k} = Real.exp (-1) / (k.factorial : ℝ) := by
    simp [poissonMeasure_real_singleton]
  simpa [hpoiss] using
    tendsto_primePowField_tupleDensity_top_solutionLevelSet_poissonMeasure_one hn k

/-- As the prime `p` tends to `∞` along `{p : ℕ // p.Prime}`, for `n ≥ 1`, the asymptotic tuple
density of systems of `n` polynomials in `(ZMod p.1)[X₁, …, Xₙ]` with `k` common solutions converges
to `(poissonMeasure 1).real {k}`. -/
theorem tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_poissonMeasure_one {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    Filter.Tendsto
      (fun p : {p : ℕ // p.Prime} ↦
        tupleDensity (⊤ : Submodule (ZMod p.1) (MvPolynomial (Fin n) (ZMod p.1))) n
          (solutionLevelSet (⊤ : Submodule (ZMod p.1) (MvPolynomial (Fin n) (ZMod p.1))) n k))
      (Filter.comap Subtype.val Filter.atTop)
      (nhds ((poissonMeasure 1).real {k})) := by
  let _ : ∀ p : {p : ℕ // p.Prime}, Fact p.1.Prime := fun p ↦ ⟨p.2⟩
  have hq : Filter.Tendsto (fun p : {p : ℕ // p.Prime} ↦ Fintype.card (ZMod p.1))
      (Filter.comap Subtype.val Filter.atTop) Filter.atTop := by
    simpa [ZMod.card] using
      (Filter.tendsto_comap : Filter.Tendsto (Subtype.val : {p : ℕ // p.Prime} → ℕ) _ _)
  exact tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one hq hn k

/-- As the prime `p` tends to `∞` along `{p : ℕ // p.Prime}`, for `n ≥ 1`, the asymptotic tuple
density of systems of `n` polynomials in `(ZMod p.1)[X₁, …, Xₙ]` with `k` common solutions converges
to `Real.exp (-1) / k!`. -/
theorem tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_exp_div_factorial {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    Filter.Tendsto
      (fun p : {p : ℕ // p.Prime} ↦
        tupleDensity (⊤ : Submodule (ZMod p.1) (MvPolynomial (Fin n) (ZMod p.1))) n
          (solutionLevelSet (⊤ : Submodule (ZMod p.1) (MvPolynomial (Fin n) (ZMod p.1))) n k))
      (Filter.comap Subtype.val Filter.atTop)
      (nhds (Real.exp (-1) / (k.factorial : ℝ))) := by
  have hpoiss : (poissonMeasure 1).real {k} = Real.exp (-1) / (k.factorial : ℝ) := by
    simp [poissonMeasure_real_singleton]
  simpa [hpoiss] using tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_poissonMeasure_one hn k

end PoissonLimit

/-! ### Cryptographic benchmark over `ZMod 19` and non-prime finite field witness over `𝔽₄` -/

section Benchmarks

private instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_le : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : (1 - x) ^ (m + 1) = (1 - x) ^ m - x * (1 - x) ^ m := by rw [pow_succ]; ring
    rw [hstep, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma one_sub_pow_le_quadratic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ 1 - (m : ℝ) * x + (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlow := one_sub_mul_le_one_sub_pow hx0 hx1 m
    have hstep : (1 - x) ^ (m + 1) = (1 - x) ^ m - x * (1 - x) ^ m := by rw [pow_succ]; ring
    rw [hstep, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma cubic_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x + (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 -
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3 ≤
      (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hup := one_sub_pow_le_quadratic hx0 hx1 m
    have hstep : (1 - x) ^ (m + 1) = (1 - x) ^ m - x * (1 - x) ^ m := by rw [pow_succ]; ring
    rw [hstep, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma atMostOne_eq_union_solutionLevelSet {R : Type*} [CommSemiring R] {n m : ℕ}
    (M : Submodule R (MvPolynomial (Fin n) R)) :
    ({f : Fin m → M | solutionCount M m f ≤ 1} : Set (Fin m → M)) =
      solutionLevelSet M m 0 ∪ solutionLevelSet M m 1 := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_solutionLevelSet_iff]
  omega

private lemma zmod19_level0_add_level1_eq (d : ℕ → ℝ)
    (hd : ∀ r : ℕ, d r = ((Fintype.card (ZMod 19) ^ 2).choose r : ℝ) *
      (((Fintype.card (ZMod 19) : ℝ) ^ 3)⁻¹) ^ r *
      (1 - ((Fintype.card (ZMod 19) : ℝ) ^ 3)⁻¹) ^ (Fintype.card (ZMod 19) ^ 2 - r)) :
    d 0 + d 1 = (6858 / 6859 : ℝ) ^ 361 + 361 * (1 / 6859 : ℝ) * (6858 / 6859 : ℝ) ^ 360 := by
  have hcard : Fintype.card (ZMod 19) = 19 := ZMod.card 19
  have hcard_sq : (19 : ℕ) ^ 2 = 361 := by norm_num
  have hinv : ((19 : ℝ) ^ 3)⁻¹ = (1 / 6859 : ℝ) := by norm_num
  have hsub : 1 - (1 / 6859 : ℝ) = (6858 / 6859 : ℝ) := by norm_num
  rw [hd 0, hd 1, hcard, Nat.cast_ofNat, hcard_sq, hinv, hsub, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.sub_zero, show 361 - 1 = 360 from rfl, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_ofNat, one_mul, one_mul]

/-- Over `ZMod 19`, for `V = restrictTotalDegree (Fin 2) (ZMod 19) 36`, the `uniformCounting`
probability that `3` uniformly random polynomials in `V` have at most `1` common solution in
`(ZMod 19)²` equals `(6858 / 6859) ^ 361 + 361 * (1 / 6859) * (6858 / 6859) ^ 360`. -/
theorem zmod19_atMostOneSolution_prob_eq :
    let V := restrictTotalDegree (Fin 2) (ZMod 19) 36
    (uniformCounting (Fin 3 → V)).real {f : Fin 3 → V | solutionCount V 3 f ≤ 1} =
      (6858 / 6859 : ℝ) ^ 361 + 361 * (1 / 6859 : ℝ) * (6858 / 6859 : ℝ) ^ 360 := by
  intro V
  let _ : MeasurableSpace (Fin 3 → V) := ⊤
  have : Finite V := Module.finite_of_finite (ZMod 19)
  have hV : ContainsFunctions V :=
    containsFunctions_restrictTotalDegree (by rw [ZMod.card 19])
  rw [atMostOne_eq_union_solutionLevelSet V,
    measureReal_union (disjoint_solutionLevelSet V 3 (by decide)) MeasurableSpace.measurableSet_top]
  exact zmod19_level0_add_level1_eq
    (fun r ↦ (uniformCounting (Fin 3 → V)).real (solutionLevelSet V 3 r))
    (uniformCounting_solutionLevelSet_eq_choose hV)

/-- Over `ZMod 19`, in the full polynomial ring `T = ⊤` in `2` variables, the set of `3`-tuples of
polynomials having at most `1` common solution in `(ZMod 19)²` has asymptotic tuple density
`(6858 / 6859) ^ 361 + 361 * (1 / 6859) * (6858 / 6859) ^ 360`. -/
theorem zmod19_hasTupleDensity_atMostOneSolution :
    let T : Submodule (ZMod 19) (MvPolynomial (Fin 2) (ZMod 19)) := ⊤
    HasTupleDensity T 3 {f : Fin 3 → T | solutionCount T 3 f ≤ 1}
      ((6858 / 6859 : ℝ) ^ 361 + 361 * (1 / 6859 : ℝ) * (6858 / 6859 : ℝ) ^ 360) := by
  intro T
  have h0 := hasTupleDensity_solutionLevelSet_binomial (V := T) (m := 3) containsFunctions_top 0
  have h1 := hasTupleDensity_solutionLevelSet_binomial (V := T) (m := 3) containsFunctions_top 1
  have hu := h0.union_disjoint h1 (disjoint_solutionLevelSet T 3 (by decide))
  rw [← atMostOne_eq_union_solutionLevelSet T] at hu
  have heq : (binomial (Fintype.card (ZMod 19) ^ 2) (invCardPowUnit (ZMod 19) 3)).real {0} +
      (binomial (Fintype.card (ZMod 19) ^ 2) (invCardPowUnit (ZMod 19) 3)).real {1} =
      (6858 / 6859 : ℝ) ^ 361 + 361 * (1 / 6859 : ℝ) * (6858 / 6859 : ℝ) ^ 360 := by
    rw [← tupleDensity_solutionLevelSet_eq_binomial (V := T) containsFunctions_top 0,
      ← tupleDensity_solutionLevelSet_eq_binomial (V := T) containsFunctions_top 1]
    exact zmod19_level0_add_level1_eq
      (fun r ↦ tupleDensity T 3 (solutionLevelSet T 3 r))
      (tupleDensity_solutionLevelSet_eq_choose containsFunctions_top)
  rwa [heq] at hu

/-- Exact evaluation of `tupleDensity` for at-most-one common solution of `3` polynomials in
`(ZMod 19)[X₁, X₂]`. -/
theorem zmod19_atMostOneSolution_tupleDensity_eq :
    let T : Submodule (ZMod 19) (MvPolynomial (Fin 2) (ZMod 19)) := ⊤
    tupleDensity T 3 {f : Fin 3 → T | solutionCount T 3 f ≤ 1} =
      (6858 / 6859 : ℝ) ^ 361 + 361 * (1 / 6859 : ℝ) * (6858 / 6859 : ℝ) ^ 360 :=
  zmod19_hasTupleDensity_atMostOneSolution.tupleDensity_eq

private lemma zmod19_exact_formula_bounds :
    let p := (6858 / 6859 : ℝ) ^ 361 + 361 * (1 / 6859 : ℝ) * (6858 / 6859 : ℝ) ^ 360
    0.99865 < p ∧ p < 0.99870 := by
  intro p
  let x : ℝ := 1 / 6859
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by dsimp only [x]; norm_num
  have hsub : (6858 / 6859 : ℝ) = 1 - x := by dsimp only [x]; norm_num
  have halg : ∀ u v : ℝ, v * (1 - u) + 361 * u * v = (1 + 360 * u) * v := fun _ _ ↦ by ring
  have hp_eq : p = (1 + 360 * x) * (1 - x) ^ 360 := by
    dsimp only [p]
    rw [show (361 : ℕ) = 360 + 1 from rfl, pow_succ, hsub]
    exact halg x ((1 - x) ^ 360)
  let y : ℝ := (1 - x) ^ 360
  have hy_up : y ≤ 1 - (360 : ℕ) * x + (360 : ℕ) * ((360 : ℕ) - 1) / 2 * x ^ 2 :=
    one_sub_pow_le_quadratic hx0 hx1 360
  have hy_low :
      1 - (360 : ℕ) * x + (360 : ℕ) * ((360 : ℕ) - 1) / 2 * x ^ 2 -
          (360 : ℕ) * ((360 : ℕ) - 1) * ((360 : ℕ) - 2) / 6 * x ^ 3 ≤ y :=
    cubic_le_one_sub_pow hx0 hx1 360
  have hfactor_pos : 0 < 1 + 360 * x := by positivity
  have hp_low : (1 + 360 * x) *
      (1 - (360 : ℕ) * x + (360 : ℕ) * ((360 : ℕ) - 1) / 2 * x ^ 2 -
        (360 : ℕ) * ((360 : ℕ) - 1) * ((360 : ℕ) - 2) / 6 * x ^ 3) ≤ p := by
    rw [hp_eq]; exact mul_le_mul_of_nonneg_left hy_low hfactor_pos.le
  have hp_up : p ≤ (1 + 360 * x) *
      (1 - (360 : ℕ) * x + (360 : ℕ) * ((360 : ℕ) - 1) / 2 * x ^ 2) := by
    rw [hp_eq]; exact mul_le_mul_of_nonneg_left hy_up hfactor_pos.le
  refine ⟨lt_of_lt_of_le ?_ hp_low, lt_of_le_of_lt hp_up ?_⟩
  · dsimp only [x]; norm_num
  · dsimp only [x]; norm_num

/-- Both the finite-dimensional probability on `restrictTotalDegree (Fin 2) (ZMod 19) 36` and the
asymptotic tuple density on `⊤` for `3` random polynomials in `2` variables over `ZMod 19` having at
most `1` solution lie strictly in `(0.99865, 0.99870)`, uniquely rounding to `0.9987` at `4` decimal
places. -/
theorem zmod19_atMostOneSolution_bounds :
    let V := restrictTotalDegree (Fin 2) (ZMod 19) 36
    let T : Submodule (ZMod 19) (MvPolynomial (Fin 2) (ZMod 19)) := ⊤
    (0.99865 < (uniformCounting (Fin 3 → V)).real {f | solutionCount V 3 f ≤ 1} ∧
        (uniformCounting (Fin 3 → V)).real {f | solutionCount V 3 f ≤ 1} < 0.99870) ∧
      (0.99865 < tupleDensity T 3 {f | solutionCount T 3 f ≤ 1} ∧
        tupleDensity T 3 {f | solutionCount T 3 f ≤ 1} < 0.99870) := by
  intro V T
  rw [zmod19_atMostOneSolution_prob_eq, zmod19_atMostOneSolution_tupleDensity_eq]
  exact ⟨zmod19_exact_formula_bounds, zmod19_exact_formula_bounds⟩

/-- Four-decimal-place rounding verification (`|· - 0.9987| < 0.00005`) for the probability and
asymptotic tuple density that `3` random polynomials in `(ZMod 19)[X₁, X₂]` have at most `1` common
solution. -/
theorem zmod19_atMostOneSolution_approx_09987 :
    let V := restrictTotalDegree (Fin 2) (ZMod 19) 36
    let T : Submodule (ZMod 19) (MvPolynomial (Fin 2) (ZMod 19)) := ⊤
    |(uniformCounting (Fin 3 → V)).real {f | solutionCount V 3 f ≤ 1} - 0.9987| <
        0.00005 ∧
      |tupleDensity T 3 {f | solutionCount T 3 f ≤ 1} - 0.9987| < 0.00005 := by
  intro V T
  obtain ⟨⟨hV1, hV2⟩, ⟨hT1, hT2⟩⟩ := zmod19_atMostOneSolution_bounds
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Concrete non-prime finite field witness over `𝔽₄ = GaloisField 2 2` (`n = 2, m = 2`) in both the
finite-dimensional (`V = restrictTotalDegree (Fin 2) (GaloisField 2 2) 6`) and infinite-dimensional
(`T = ⊤`) regimes. -/
theorem galoisField_two_two_witness :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let V := restrictTotalDegree (Fin 2) (GaloisField 2 2) 6
    let T : Submodule (GaloisField 2 2) (MvPolynomial (Fin 2) (GaloisField 2 2)) := ⊤
    Fintype.card (GaloisField 2 2) = 4 ∧
      ContainsFunctions V ∧ Module.Finite (GaloisField 2 2) V ∧
      HasLaw (solutionCount V 2) (binomial 16 (invCardPowUnit (GaloisField 2 2) 2))
        (uniformCounting (Fin 2 → V)) ∧
      ∫ f, (solutionCount V 2 f : ℝ) ∂(uniformCounting (Fin 2 → V)) = 1 ∧
      variance (fun f : Fin 2 → V ↦ (solutionCount V 2 f : ℝ))
        (uniformCounting (Fin 2 → V)) = 15 / 16 ∧
      ContainsFunctions T ∧ ¬ Module.Finite (GaloisField 2 2) T ∧
      ∀ r : ℕ, HasTupleDensity T 2 (solutionLevelSet T 2 r)
        ((binomial 16 (invCardPowUnit (GaloisField 2 2) 2)).real {r}) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let V := restrictTotalDegree (Fin 2) (GaloisField 2 2) 6
  let T : Submodule (GaloisField 2 2) (MvPolynomial (Fin 2) (GaloisField 2 2)) := ⊤
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have h16 : Fintype.card (GaloisField 2 2) ^ 2 = 16 := by rw [hcard]; norm_num
  have hV : ContainsFunctions V := containsFunctions_restrictTotalDegree (by rw [hcard])
  have hnot_fin : ¬ Module.Finite (GaloisField 2 2) T := fun _ ↦ by
    have : Finite T := Module.finite_of_finite (GaloisField 2 2)
    have : Finite (MvPolynomial (Fin 2) (GaloisField 2 2)) :=
      Finite.of_equiv _ (Submodule.topEquiv (R := GaloisField 2 2)).toEquiv
    exact Infinite.not_finite <| Finite.of_injective
      (fun d : ℕ ↦ basisMonomials (Fin 2) (GaloisField 2 2) (Finsupp.single 0 d))
      ((basisMonomials (Fin 2) (GaloisField 2 2)).injective.comp
        fun _ _ h ↦ by simpa using DFunLike.congr_fun h 0)
  refine ⟨hcard, hV, inferInstance, h16 ▸ hasLaw_solutionCount_binomial (m := 2) hV,
    (integral_solutionCount_field_eq_one_iff hV).mpr rfl, ?_, containsFunctions_top, hnot_fin,
    fun r ↦ h16 ▸ hasTupleDensity_solutionLevelSet_binomial (m := 2) containsFunctions_top r⟩
  rw [variance_solutionCount_field_eq hV, hcard]
  norm_num

end Benchmarks

end Papers.arxiv_2409_06866
