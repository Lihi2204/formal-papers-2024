module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Papers.arxiv_2401_17955.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Int.Interval

/-!
# Locally Integer Polynomial Functions: Newton Series, Growth, and Non-Noetherianity

This module formalizes the remaining results of Section 2 of Alexander Borisov,
*Locally Integer Polynomial Functions* (`arXiv:2401.17955`, lines 127–221): Newton series
expansions for `LIP U`, polynomial growth characterization of `ℤ[X]` inside `LIP U`,
irreducibility of prime integer polynomials in `LIP U` alongside a counterexample showing
literal primality fails in `LIP ℤ`, algebraic closedness of `ℤ[X]` in `LIP U`, and
non-Noetherianity via strictly increasing chains of principal ideals.

## Main declarations

* `Papers.arxiv_2401_17955.newtonBasis`, `Papers.arxiv_2401_17955.newtonSeriesFun`,
  `Papers.arxiv_2401_17955.newtonSeries`, `Papers.arxiv_2401_17955.existsUnique_newtonSeries`,
  `Papers.arxiv_2401_17955.newtonSeriesEquiv`: Newton basis polynomials `∏_{i < k} (X - σ i)`
  and the unique additive isomorphism `(ℕ → ℤ) ≃+ LIP U` representing every LIP function as a
  Newton series.
* `Papers.arxiv_2401_17955.mem_range_toLIPRingHom_of_infinite_abs_le_mul_pow`: any `f : LIP U`
  bounded by `C * |x| ^ d` on infinitely many points of `U` lies in the image of `Polynomial ℤ`.
* `Papers.arxiv_2401_17955.irreducible_toLIPRingHom_of_irreducible`,
  `Papers.arxiv_2401_17955.irreducible_toLIPRingHom_of_prime`: every prime (equivalently
  irreducible) element of `Polynomial ℤ` maps to an irreducible element of `LIP U` when `U` is
  infinite.
* `Papers.arxiv_2401_17955.not_prime_toLIPRingHom_X_univ`,
  `Papers.arxiv_2401_17955.not_forall_prime_toLIPRingHom`,
  `Papers.arxiv_2401_17955.exists_infinite_and_prime_polynomial`: counterexample showing
  `Polynomial.X` is not a prime element of `LIP Set.univ`, refuting the literal universal
  primality statement of Corollary 2 while witnessing non-vacuity of its standing hypotheses.
* `Papers.arxiv_2401_17955.mem_range_toLIPRingHom_of_eval₂_eq_zero`,
  `Papers.arxiv_2401_17955.mem_range_toLIPRingHom_of_isIntegral`: `Polynomial ℤ` is algebraically
  closed in `LIP U` when `U` is infinite.
* `Papers.arxiv_2401_17955.prodSeq`, `Papers.arxiv_2401_17955.prodSeq_eq_mul`,
  `Papers.arxiv_2401_17955.span_prodSeq_strictMono`,
  `Papers.arxiv_2401_17955.exists_strictMono_span_singleton_LIP`,
  `Papers.arxiv_2401_17955.not_isNoetherianRing_LIP`: infinite product sequences generating a
  strictly ascending chain of principal ideals in `LIP U`, proving `LIP U` is not Noetherian for
  infinite `U`.

## Source correspondence

All references are to Section 2 of `main.tex` (lines 127–221):

* Theorem 1 (lines 129–139) -> `newtonBasis`, `newtonSeriesFun`, `newtonSeries`,
  `existsUnique_newtonSeries`, `newtonSeriesEquiv`.
* Theorem 3 (lines 185–191) -> `mem_range_toLIPRingHom_of_infinite_abs_le_mul_pow`.
* Corollary 2 (lines 193–197) -> `irreducible_toLIPRingHom_of_irreducible`,
  `irreducible_toLIPRingHom_of_prime`, `not_prime_toLIPRingHom_X_univ`,
  `not_forall_prime_toLIPRingHom`, and `exists_infinite_and_prime_polynomial` (see
  `README.md#formalization-notes`).
* Corollary 3 (lines 199–204) -> `mem_range_toLIPRingHom_of_eval₂_eq_zero`,
  `mem_range_toLIPRingHom_of_isIntegral`.
* Theorem 4 (lines 209–217) -> `prodSeq`, `prodSeq_eq_mul`, `span_prodSeq_strictMono`,
  `exists_strictMono_span_singleton_LIP`, `not_isNoetherianRing_LIP` (note: line 212 prints
  `σ : ℤ → U` in place of `σ : ℕ → U` in the index range `i = 1, ..., k`; formalized with
  `σ : ℕ ≃ U` matching Theorem 1).

## Formalization Notes

* Corollary 2 (lines 193–197) states that a prime element of `ℤ[X]` is a prime element of `LIP(U)`,
  while its proof establishes irreducibility (`f = g h` implies `g, h ∈ ℤ[X]`); literal primality in
  `LIP(ℤ)` fails for `p(X) = X`, as witnessed by `not_prime_toLIPRingHom_X_univ` and
  `not_forall_prime_toLIPRingHom`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17955

open Polynomial

/-! ### Newton basis polynomials and Newton series representation -/

/-- The `k`-th Newton basis polynomial `∏_{i < k} (X - σ(i))` associated to a bijection
`σ : ℕ ≃ U`. -/
noncomputable def newtonBasis {U : Set ℤ} (σ : ℕ ≃ U) (k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C ((σ i : ℤ)))

/-- Definitional unfolding of `newtonBasis`. -/
theorem newtonBasis_def {U : Set ℤ} (σ : ℕ ≃ U) (k : ℕ) :
    newtonBasis σ k = ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C ((σ i : ℤ))) :=
  rfl

@[simp]
theorem newtonBasis_zero {U : Set ℤ} (σ : ℕ ≃ U) : newtonBasis σ 0 = 1 := by
  simp [newtonBasis]

@[simp]
theorem newtonBasis_succ {U : Set ℤ} (σ : ℕ ≃ U) (k : ℕ) :
    newtonBasis σ (k + 1) = newtonBasis σ k * (Polynomial.X - Polynomial.C ((σ k : ℤ))) := by
  simp [newtonBasis, Finset.prod_range_succ]

/-- Every Newton basis polynomial `newtonBasis σ k` is monic. -/
theorem monic_newtonBasis {U : Set ℤ} (σ : ℕ ≃ U) (k : ℕ) : (newtonBasis σ k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C ((σ i : ℤ))

/-- The natural degree of `newtonBasis σ k` is `k`. -/
theorem natDegree_newtonBasis {U : Set ℤ} (σ : ℕ ≃ U) (k : ℕ) :
    (newtonBasis σ k).natDegree = k := by
  rw [newtonBasis,
    Polynomial.natDegree_prod_of_monic (h := fun i _ ↦ Polynomial.monic_X_sub_C ((σ i : ℤ))),
    Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C ((σ i : ℤ))]
  simp

/-- The degree of `newtonBasis σ k` is `k`. -/
theorem degree_newtonBasis {U : Set ℤ} (σ : ℕ ≃ U) (k : ℕ) : (newtonBasis σ k).degree = k := by
  rw [Polynomial.degree_eq_natDegree (monic_newtonBasis σ k).ne_zero, natDegree_newtonBasis]

/-- For `n < k`, `(newtonBasis σ k).eval (σ n : ℤ) = 0`. -/
theorem eval_newtonBasis_of_lt {U : Set ℤ} (σ : ℕ ≃ U) {k n : ℕ} (hnk : n < k) :
    (newtonBasis σ k).eval (σ n : ℤ) = 0 := by
  rw [newtonBasis, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp)

/-- At `n`, `(newtonBasis σ n).eval (σ n : ℤ)` is nonzero. -/
theorem eval_newtonBasis_self {U : Set ℤ} (σ : ℕ ≃ U) (n : ℕ) :
    (newtonBasis σ n).eval (σ n : ℤ) ≠ 0 := by
  rw [newtonBasis, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i hi
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  intro heq
  have h1 : σ n = σ i := Subtype.ext heq
  exact (Finset.mem_range.mp hi).ne (σ.injective h1).symm

/-- Pointwise evaluation of the Newton series `∑_{k=0}^∞ a_k ∏_{i < k} (x - σ(i))` at `x : U`,
truncated at `k ≤ σ.symm x` since all terms with `k > σ.symm x` vanish. -/
noncomputable def newtonSeriesFun {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) (x : U) : ℤ :=
  ∑ k ∈ Finset.range (σ.symm x + 1), a k * (newtonBasis σ k).eval (x : ℤ)

/-- Definitional unfolding of `newtonSeriesFun`. -/
theorem newtonSeriesFun_def {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) (x : U) :
    newtonSeriesFun σ a x =
      ∑ k ∈ Finset.range (σ.symm x + 1), a k * (newtonBasis σ k).eval (x : ℤ) :=
  rfl

/-- Truncating the Newton series at any `N ≥ σ.symm x + 1` gives the same value at `x`. -/
theorem newtonSeriesFun_eq_sum_range {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) {x : U} {N : ℕ}
    (hN : σ.symm x + 1 ≤ N) :
    newtonSeriesFun σ a x = ∑ k ∈ Finset.range N, a k * (newtonBasis σ k).eval (x : ℤ) := by
  rw [newtonSeriesFun, ← Finset.sum_subset (Finset.range_mono hN)]
  intro k hk hknot
  have hlt : σ.symm x < k := by
    simp only [Finset.mem_range, not_lt] at hk hknot
    omega
  have heval : (newtonBasis σ k).eval (x : ℤ) = 0 := by
    simpa using eval_newtonBasis_of_lt σ hlt
  simp [heval]

private lemma eval_sum_poly_C_mul (N : ℕ) (a : ℕ → ℤ) (p : ℕ → Polynomial ℤ) (z : ℤ) :
    (∑ k ∈ Finset.range N, Polynomial.C (a k) * p k).eval z =
      ∑ k ∈ Finset.range N, a k * (p k).eval z := by
  change Polynomial.evalRingHom z (∑ k ∈ Finset.range N, Polynomial.C (a k) * p k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Every Newton series `newtonSeriesFun σ a` defines a locally integer polynomial
function on `U`. -/
theorem newtonSeriesFun_isLIP {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) :
    IsLIP (newtonSeriesFun σ a) := by
  rw [isLIP_iff]
  intro X
  let N : ℕ := X.sup fun x ↦ σ.symm x + 1
  refine ⟨∑ k ∈ Finset.range N, Polynomial.C (a k) * newtonBasis σ k, fun x hx ↦ ?_⟩
  have hle : σ.symm x + 1 ≤ N := Finset.le_sup (f := fun x ↦ σ.symm x + 1) hx
  rw [newtonSeriesFun_eq_sum_range σ a hle, eval_sum_poly_C_mul]

/-- The element of `LIP U` represented by the Newton series `∑_{k=0}^∞ a_k ∏_{i < k} (x - σ(i))`. -/
noncomputable def newtonSeries {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) : LIP U :=
  ⟨newtonSeriesFun σ a, newtonSeriesFun_isLIP σ a⟩

/-- Definitional unfolding of `newtonSeries`. -/
theorem newtonSeries_def {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) :
    newtonSeries σ a = ⟨newtonSeriesFun σ a, newtonSeriesFun_isLIP σ a⟩ :=
  rfl

@[simp, grind =]
theorem coe_newtonSeries_apply {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) (x : U) :
    (newtonSeries σ a : U → ℤ) x = newtonSeriesFun σ a x :=
  rfl

/-- Evaluating `newtonSeries σ a` at `x : U` equals any partial sum up to `N ≥ σ.symm x + 1`. -/
theorem newtonSeries_eq_sum_range {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) {x : U} {N : ℕ}
    (hN : σ.symm x + 1 ≤ N) :
    (newtonSeries σ a : U → ℤ) x = ∑ k ∈ Finset.range N, a k * (newtonBasis σ k).eval (x : ℤ) :=
  newtonSeriesFun_eq_sum_range σ a hN

@[simp]
theorem newtonSeries_zero {U : Set ℤ} (σ : ℕ ≃ U) : newtonSeries σ 0 = 0 := by
  refine LIP.ext fun x ↦ ?_
  simp [newtonSeriesFun]

@[simp]
theorem newtonSeries_add {U : Set ℤ} (σ : ℕ ≃ U) (a b : ℕ → ℤ) :
    newtonSeries σ (a + b) = newtonSeries σ a + newtonSeries σ b := by
  refine LIP.ext fun x ↦ ?_
  simp [newtonSeriesFun, add_mul, Finset.sum_add_distrib]

@[simp]
theorem newtonSeries_neg {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) :
    newtonSeries σ (-a) = -newtonSeries σ a := by
  refine LIP.ext fun x ↦ ?_
  simp [newtonSeriesFun]

@[simp]
theorem newtonSeries_sub {U : Set ℤ} (σ : ℕ ≃ U) (a b : ℕ → ℤ) :
    newtonSeries σ (a - b) = newtonSeries σ a - newtonSeries σ b := by
  rw [sub_eq_add_neg, newtonSeries_add, newtonSeries_neg, sub_eq_add_neg]

private lemma eq_zero_of_newtonSeries_eq_zero {U : Set ℤ} (σ : ℕ ≃ U) {a : ℕ → ℤ}
    (ha : newtonSeries σ a = 0) : a = 0 := by
  ext n
  by_contra hn
  let P : ℕ → Prop := fun k ↦ a k ≠ 0
  have hex : ∃ k, P k := ⟨n, hn⟩
  classical
  let m : ℕ := Nat.find hex
  have hm : a m ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < m, a k = 0 := fun k hkm ↦ not_not.mp (Nat.find_min hex hkm)
  have hval := congrArg (fun g : LIP U ↦ (g : U → ℤ) (σ m)) ha
  simp only [coe_newtonSeries_apply, newtonSeriesFun, σ.symm_apply_apply, LIP.coe_zero] at hval
  rw [Finset.sum_range_succ] at hval
  have hsum0 : ∑ k ∈ Finset.range m, a k * (newtonBasis σ k).eval (σ m : ℤ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [hlt k (Finset.mem_range.mp hk)]
  rw [hsum0, zero_add] at hval
  rcases mul_eq_zero.mp hval with ham | hbas
  · exact hm ham
  · exact eval_newtonBasis_self σ m hbas

/-- The Newton series map `(ℕ → ℤ) → LIP U` is injective. -/
theorem newtonSeries_injective {U : Set ℤ} (σ : ℕ ≃ U) : Function.Injective (newtonSeries σ) := by
  intro a b hab
  have hsub : newtonSeries σ (a - b) = 0 := by
    rw [newtonSeries_sub, hab, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_newtonSeries_eq_zero σ hsub)

private lemma prod_image_range_sub {U : Set ℤ} (σ : ℕ ≃ U) (N : ℕ) :
    ∏ z ∈ (Finset.range N).image σ, (Polynomial.X - Polynomial.C (z : ℤ)) = newtonBasis σ N := by
  rw [Finset.prod_image (fun i _ j _ hij ↦ σ.injective hij), newtonBasis]

private lemma interpIntPoly_image_range_eq_sum {U : Set ℤ} (σ : ℕ ≃ U) (f : LIP U) (N : ℕ) :
    interpIntPoly f ((Finset.range N).image σ) =
      ∑ k ∈ Finset.range N,
        Polynomial.C ((interpIntPoly f ((Finset.range (k + 1)).image σ)).coeff k) *
          newtonBasis σ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hnot : σ N ∉ (Finset.range N).image σ := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro i hi hEq
      exact hi.ne (σ.injective hEq)
    have hcard : ((Finset.range N).image σ).card = N := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range]
    have hins : (Finset.range (N + 1)).image σ = insert (σ N) ((Finset.range N).image σ) := by
      rw [Finset.range_add_one, Finset.image_insert]
    rw [hins, interpIntPoly_insert_eq_coeff f hnot, hcard, prod_image_range_sub, ih,
      Finset.sum_range_succ, ← hins]

private lemma newtonSeries_interpCoeff_eq {U : Set ℤ} (σ : ℕ ≃ U) (f : LIP U) :
    newtonSeries σ (fun k ↦ (interpIntPoly f ((Finset.range (k + 1)).image σ)).coeff k) = f := by
  refine LIP.ext fun x ↦ ?_
  rw [coe_newtonSeries_apply, newtonSeriesFun]
  have hmem : x ∈ (Finset.range (σ.symm x + 1)).image σ :=
    Finset.mem_image.mpr ⟨σ.symm x, Finset.mem_range.mpr (Nat.lt_succ_self _), σ.apply_symm_apply x⟩
  rw [← eval_interpIntPoly_of_mem f hmem, interpIntPoly_image_range_eq_sum σ f (σ.symm x + 1),
    eval_sum_poly_C_mul]

/-- Every `f : LIP U` has a unique Newton series expansion `newtonSeries σ a = f` with
`a : ℕ → ℤ`. -/
theorem existsUnique_newtonSeries {U : Set ℤ} (σ : ℕ ≃ U) (f : LIP U) :
    ∃! a : ℕ → ℤ, newtonSeries σ a = f :=
  ⟨fun k ↦ (interpIntPoly f ((Finset.range (k + 1)).image σ)).coeff k,
    newtonSeries_interpCoeff_eq σ f,
    fun _ hb ↦ newtonSeries_injective σ (hb.trans (newtonSeries_interpCoeff_eq σ f).symm)⟩

/-- The additive group isomorphism `(ℕ → ℤ) ≃+ LIP U` sending a sequence `a : ℕ → ℤ` to its Newton
series `newtonSeries σ a`. -/
noncomputable def newtonSeriesEquiv {U : Set ℤ} (σ : ℕ ≃ U) : (ℕ → ℤ) ≃+ LIP U where
  toFun := newtonSeries σ
  invFun := (Equiv.ofBijective (newtonSeries σ)
    ⟨newtonSeries_injective σ, fun f ↦ (existsUnique_newtonSeries σ f).exists⟩).symm
  left_inv := (Equiv.ofBijective (newtonSeries σ)
    ⟨newtonSeries_injective σ, fun f ↦ (existsUnique_newtonSeries σ f).exists⟩).left_inv
  right_inv := (Equiv.ofBijective (newtonSeries σ)
    ⟨newtonSeries_injective σ, fun f ↦ (existsUnique_newtonSeries σ f).exists⟩).right_inv
  map_add' := newtonSeries_add σ

@[simp]
theorem newtonSeriesEquiv_apply {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) :
    newtonSeriesEquiv σ a = newtonSeries σ a :=
  rfl

@[simp]
theorem newtonSeries_newtonSeriesEquiv_symm {U : Set ℤ} (σ : ℕ ≃ U) (f : LIP U) :
    newtonSeries σ ((newtonSeriesEquiv σ).symm f) = f :=
  (newtonSeriesEquiv σ).apply_symm_apply f

@[simp]
theorem newtonSeriesEquiv_symm_newtonSeries {U : Set ℤ} (σ : ℕ ≃ U) (a : ℕ → ℤ) :
    (newtonSeriesEquiv σ).symm (newtonSeries σ a) = a :=
  (newtonSeriesEquiv σ).symm_apply_apply a

/-! ### Polynomial growth bound implies `f ∈ ℤ[X]` -/

private lemma abs_eval_intPoly_le_mul_pow (p : Polynomial ℤ) {d : ℕ} (hd : p.natDegree ≤ d)
    {z : ℤ} (hz : 1 ≤ |(z : ℝ)|) :
    |((p.eval z : ℤ) : ℝ)| ≤ (∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ)|) * |(z : ℝ)| ^ d := by
  have heval : ((p.eval z : ℤ) : ℝ) =
      ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * (z : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    push_cast
    rfl
  rw [heval]
  calc
    |∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * (z : ℝ) ^ i|
        ≤ ∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ) * (z : ℝ) ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ)| * |(z : ℝ)| ^ i := by
      simp [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ)| * |(z : ℝ)| ^ d := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hid) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ)|) * |(z : ℝ)| ^ d := by
      rw [Finset.sum_mul]

private lemma finite_subtype_abs_le (U : Set ℤ) (B : ℝ) :
    {x : U | |((x : ℤ) : ℝ)| ≤ B}.Finite := by
  obtain ⟨c, hc⟩ := exists_nat_ge |B|
  have hsub : {x : U | |((x : ℤ) : ℝ)| ≤ B} ⊆
      Subtype.val ⁻¹' (Set.Icc (-(c : ℤ)) (c : ℤ) : Set ℤ) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hxB : |((x : ℤ) : ℝ)| ≤ (c : ℝ) := hx.trans ((le_abs_self B).trans hc)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hxB
    simp only [Set.mem_preimage, Set.mem_Icc]
    have hlo' : ((-(c : ℤ) : ℤ) : ℝ) ≤ ((x : ℤ) : ℝ) := by
      push_cast
      exact hlo
    exact ⟨Int.cast_le.mp hlo', Int.cast_le.mp hhi⟩
  exact ((Set.finite_Icc (-(c : ℤ)) (c : ℤ)).preimage Subtype.coe_injective.injOn).subset hsub

/-- If `f : LIP U` satisfies `|f(x)| ≤ C * |x|^d` for infinitely many `x : U`, then `f` is the
restriction of an integer polynomial `p : Polynomial ℤ`. -/
theorem mem_range_toLIPRingHom_of_infinite_abs_le_mul_pow {U : Set ℤ} (C : ℝ) (d : ℕ)
    (f : LIP U)
    (hgrowth : {x : U | |((f : U → ℤ) x : ℝ)| ≤ C * |((x : ℤ) : ℝ)| ^ d}.Infinite) :
    f ∈ (toLIPRingHom U).range := by
  obtain ⟨S, hSX, hScard⟩ := hgrowth.exists_subset_card_eq (d + 1)
  let g : Polynomial ℤ := interpIntPoly f S
  have hg_deg : g.natDegree ≤ d := by
    have hlt := degree_interpIntPoly_lt f S
    rw [hScard, Nat.cast_add, Nat.cast_one] at hlt
    by_cases hg0 : g = 0
    · simp [hg0]
    · rw [Polynomial.degree_eq_natDegree hg0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  let h : LIP U := f - toLIPRingHom U g
  have hinf_zero : {x : U | (h : U → ℤ) x = 0}.Infinite := by
    by_contra hnot
    rw [Set.not_infinite] at hnot
    let M : ℕ := S.sup fun z ↦ (z : ℤ).natAbs
    let Cg : ℝ := ∑ i ∈ Finset.range (d + 1), |(g.coeff i : ℝ)|
    let B : ℝ := max 1 (max (2 * (M : ℝ) + 2) (2 ^ (d + 1) * (max C 0 + Cg) + 1))
    have hfin_bad : ((S : Set U) ∪ {x : U | (h : U → ℤ) x = 0} ∪
        {x : U | |((x : ℤ) : ℝ)| ≤ B}).Finite :=
      (S.finite_toSet.union hnot).union (finite_subtype_abs_le U B)
    obtain ⟨y, hyX, hybad⟩ := (hgrowth.sdiff hfin_bad).nonempty
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_le] at hybad
    rcases hybad with ⟨⟨hyS, hyh⟩, hyB⟩
    have hy1 : 1 ≤ |((y : ℤ) : ℝ)| := (le_max_left _ _).trans hyB.le
    have hyM : 2 * (M : ℝ) + 2 ≤ |((y : ℤ) : ℝ)| :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hyB.le
    have hyC : 2 ^ (d + 1) * (max C 0 + Cg) + 1 ≤ |((y : ℤ) : ℝ)| :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hyB.le
    obtain ⟨a, ha⟩ := interpIntPoly_insert_eq f hyS
    have hheval : (h : U → ℤ) y = a * ∏ z ∈ S, ((y : ℤ) - (z : ℤ)) := by
      have hins := congrArg (Polynomial.eval (y : ℤ)) ha
      rw [eval_interpIntPoly_of_mem f (Finset.mem_insert_self y S)] at hins
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at hins
      simp only [h, g, LIP.coe_sub, coe_toLIPRingHom_apply]
      omega
    have ha0 : a ≠ 0 := by
      intro ha_eq
      rw [ha_eq, zero_mul] at hheval
      exact hyh hheval
    have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
      have hpos : (1 : ℤ) ≤ |a| := Int.one_le_abs ha0
      exact_mod_cast hpos
    have hprod_lb : ((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) ^ (d + 1) ≤
        ∏ z ∈ S, |((y : ℤ) : ℝ) - ((z : ℤ) : ℝ)| := by
      have hterm : ∀ z ∈ S, (1 / 2 : ℝ) * |((y : ℤ) : ℝ)| ≤ |((y : ℤ) : ℝ) - ((z : ℤ) : ℝ)| := by
        intro z hz
        have hzM : (z : ℤ).natAbs ≤ M := Finset.le_sup (f := fun z : U ↦ (z : ℤ).natAbs) hz
        have hzM' : |((z : ℤ) : ℝ)| ≤ (M : ℝ) := by
          have hzM_int : |(z : ℤ)| ≤ (M : ℤ) := by
            rw [← Int.natCast_natAbs]
            exact_mod_cast hzM
          exact_mod_cast hzM_int
        have hrev : |((y : ℤ) : ℝ)| - |((z : ℤ) : ℝ)| ≤ |((y : ℤ) : ℝ) - ((z : ℤ) : ℝ)| :=
          abs_sub_abs_le_abs_sub _ _
        linarith
      calc
        ((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) ^ (d + 1)
            = ∏ _z ∈ S, ((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) := by
              rw [Finset.prod_const, hScard]
        _ ≤ ∏ z ∈ S, |((y : ℤ) : ℝ) - ((z : ℤ) : ℝ)| := by
              gcongr with z hz
              exact hterm z hz
    have hh_lb : ((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) ^ (d + 1) ≤ |((h : U → ℤ) y : ℝ)| := by
      have hcast : |((h : U → ℤ) y : ℝ)| =
          |(a : ℝ)| * ∏ z ∈ S, |((y : ℤ) : ℝ) - ((z : ℤ) : ℝ)| := by
        rw [hheval]
        push_cast
        rw [abs_mul, Finset.abs_prod]
      rw [hcast]
      calc
        ((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) ^ (d + 1)
            = 1 * ((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) ^ (d + 1) := (one_mul _).symm
        _ ≤ |(a : ℝ)| * ∏ z ∈ S, |((y : ℤ) : ℝ) - ((z : ℤ) : ℝ)| :=
            mul_le_mul ha1 hprod_lb (by positivity) (abs_nonneg _)
    have hh_ub : |((h : U → ℤ) y : ℝ)| ≤ (max C 0 + Cg) * |((y : ℤ) : ℝ)| ^ d := by
      have hsub : ((h : U → ℤ) y : ℝ) = ((f : U → ℤ) y : ℝ) - ((g.eval (y : ℤ) : ℤ) : ℝ) := by
        simp [h]
      rw [hsub]
      calc
        |((f : U → ℤ) y : ℝ) - ((g.eval (y : ℤ) : ℤ) : ℝ)|
            ≤ |((f : U → ℤ) y : ℝ)| + |((g.eval (y : ℤ) : ℤ) : ℝ)| := abs_sub _ _
        _ ≤ C * |((y : ℤ) : ℝ)| ^ d + Cg * |((y : ℤ) : ℝ)| ^ d :=
            add_le_add hyX (abs_eval_intPoly_le_mul_pow g hg_deg hy1)
        _ ≤ max C 0 * |((y : ℤ) : ℝ)| ^ d + Cg * |((y : ℤ) : ℝ)| ^ d := by
            gcongr
            exact le_max_left C 0
        _ = (max C 0 + Cg) * |((y : ℤ) : ℝ)| ^ d := (add_mul _ _ _).symm
    have hpow_le : |((y : ℤ) : ℝ)| ^ (d + 1) ≤
        (2 ^ (d + 1) * (max C 0 + Cg)) * |((y : ℤ) : ℝ)| ^ d := by
      have hmul2 : (2 : ℝ) ^ (d + 1) * (((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) ^ (d + 1)) ≤
          (2 : ℝ) ^ (d + 1) * ((max C 0 + Cg) * |((y : ℤ) : ℝ)| ^ d) :=
        mul_le_mul_of_nonneg_left (hh_lb.trans hh_ub) (by positivity)
      have hcancel : (2 : ℝ) ^ (d + 1) * (((1 / 2 : ℝ) * |((y : ℤ) : ℝ)|) ^ (d + 1)) =
          |((y : ℤ) : ℝ)| ^ (d + 1) := by
        rw [← mul_pow]
        ring
      rw [hcancel] at hmul2
      linarith
    have hy_pos : 0 < |((y : ℤ) : ℝ)| ^ d := pow_pos (by linarith) d
    have hy_le : |((y : ℤ) : ℝ)| ≤ 2 ^ (d + 1) * (max C 0 + Cg) := by
      rw [pow_succ'] at hpow_le
      exact le_of_mul_le_mul_right hpow_le hy_pos
    linarith
  have hh0 : h = 0 := eq_zero_of_infinite_zeros h hinf_zero
  exact ⟨g, (sub_eq_zero.mp hh0).symm⟩

/-! ### Irreducibility of prime polynomials in `LIP U` and primality counterexample -/

private lemma finite_roots_or_abs_lt_one (U : Set ℤ) (p : Polynomial ℤ) :
    {x : U | (x : ℤ) ∈ p.roots.toFinset ∨ |((x : ℤ) : ℝ)| < 1}.Finite := by
  have h1 : {x : U | (x : ℤ) ∈ p.roots.toFinset}.Finite :=
    p.roots.toFinset.finite_toSet.preimage Subtype.coe_injective.injOn
  have h2 : {x : U | |((x : ℤ) : ℝ)| < 1}.Finite :=
    (finite_subtype_abs_le U 1).subset fun _ (hx : |((_ : ℤ) : ℝ)| < 1) ↦ hx.le
  exact h1.union h2

private lemma mem_range_toLIPRingHom_of_dvd {U : Set ℤ} (hU : U.Infinite) {p : Polynomial ℤ}
    (hp : p ≠ 0) {g : LIP U} (hdvd : g ∣ toLIPRingHom U p) :
    g ∈ (toLIPRingHom U).range := by
  obtain ⟨h, hgh⟩ := hdvd
  let C : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
  refine mem_range_toLIPRingHom_of_infinite_abs_le_mul_pow C p.natDegree g ?_
  have hinfU : (Set.univ : Set U).Infinite := Set.infinite_univ_iff.mpr hU.to_subtype
  refine (hinfU.sdiff (finite_roots_or_abs_lt_one U p)).mono ?_
  intro x hx
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_or, not_lt] at hx
  rcases hx with ⟨hxroot, hx1⟩
  have hpeval : p.eval (x : ℤ) ≠ 0 := by
    intro hev
    exact hxroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hev))
  have hmul : (g : U → ℤ) x * (h : U → ℤ) x = p.eval (x : ℤ) := by
    have hval := congrArg (fun k : LIP U ↦ (k : U → ℤ) x) hgh
    simpa using hval.symm
  have hh0 : (h : U → ℤ) x ≠ 0 := by
    intro hh_eq
    rw [hh_eq, mul_zero] at hmul
    exact hpeval hmul.symm
  have hh1 : (1 : ℝ) ≤ |((h : U → ℤ) x : ℝ)| := by
    have hpos : (1 : ℤ) ≤ |(h : U → ℤ) x| := Int.one_le_abs hh0
    exact_mod_cast hpos
  have hg_le_p : |((g : U → ℤ) x : ℝ)| ≤ |((p.eval (x : ℤ) : ℤ) : ℝ)| := by
    calc
      |((g : U → ℤ) x : ℝ)| = |((g : U → ℤ) x : ℝ)| * 1 := (mul_one _).symm
      _ ≤ |((g : U → ℤ) x : ℝ)| * |((h : U → ℤ) x : ℝ)| :=
          mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
      _ = |(((g : U → ℤ) x * (h : U → ℤ) x : ℤ) : ℝ)| := by
          push_cast
          rw [abs_mul]
      _ = |((p.eval (x : ℤ) : ℤ) : ℝ)| := by rw [hmul]
  exact hg_le_p.trans (abs_eval_intPoly_le_mul_pow p le_rfl hx1)

/-- If `U ⊆ ℤ` is infinite and `p : Polynomial ℤ` is irreducible in `ℤ[X]`, then
`toLIPRingHom U p` is irreducible in `LIP U`. -/
theorem irreducible_toLIPRingHom_of_irreducible {U : Set ℤ} (hU : U.Infinite)
    {p : Polynomial ℤ} (hp : Irreducible p) :
    Irreducible (toLIPRingHom U p) := by
  refine ⟨fun hunit ↦ ?_, fun g h hgh ↦ ?_⟩
  · rcases (isUnit_iff_eq_one_or_neg_one hU).mp hunit with h1 | hm1
    · have hp1 : p = 1 := toLIPRingHom_injective hU (by rw [map_one]; exact h1)
      exact hp.not_isUnit (hp1 ▸ isUnit_one)
    · have hpm1 : p = -1 := toLIPRingHom_injective hU (by rw [map_neg, map_one]; exact hm1)
      exact hp.not_isUnit (hpm1 ▸ isUnit_one.neg)
  · obtain ⟨g₀, hg₀⟩ := mem_range_toLIPRingHom_of_dvd hU hp.ne_zero ⟨h, hgh⟩
    obtain ⟨h₀, hh₀⟩ := mem_range_toLIPRingHom_of_dvd hU hp.ne_zero ⟨g, hgh.trans (mul_comm g h)⟩
    have hp_eq : p = g₀ * h₀ := by
      apply toLIPRingHom_injective hU
      rw [map_mul, hg₀, hh₀, hgh]
    rcases hp.isUnit_or_isUnit hp_eq with ug | uh
    · exact Or.inl (hg₀ ▸ ug.map (toLIPRingHom U))
    · exact Or.inr (hh₀ ▸ uh.map (toLIPRingHom U))

/-- If `U ⊆ ℤ` is infinite and `p : Polynomial ℤ` is prime in `ℤ[X]`, then `toLIPRingHom U p`
is irreducible in `LIP U`. -/
theorem irreducible_toLIPRingHom_of_prime {U : Set ℤ} (hU : U.Infinite)
    {p : Polynomial ℤ} (hp : Prime p) :
    Irreducible (toLIPRingHom U p) :=
  irreducible_toLIPRingHom_of_irreducible hU hp.irreducible

private abbrev UnivZ := (Set.univ : Set ℤ)

private def natToInt : ℕ → ℤ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then ((n / 2 + 1 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ)

private def intToNat : ℤ → ℕ
  | (0 : ℕ) => 0
  | (m + 1 : ℕ) => 2 * m + 1
  | Int.negSucc m => 2 * m + 2

private def natEquivInt : ℕ ≃ ℤ where
  toFun := natToInt
  invFun := intToNat
  left_inv n := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [natToInt]
      split_ifs with h
      · simp only [intToNat]
        omega
      · have hcast : -((n / 2 + 1 : ℕ) : ℤ) = Int.negSucc (n / 2) := by omega
        rw [hcast]
        simp only [intToNat]
        omega
  right_inv z := by
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ m =>
        simp only [intToNat, natToInt]
        have hmod : (2 * m) % 2 = 0 := by omega
        have hdiv : (2 * m) / 2 = m := by omega
        simp [hmod, hdiv]
    | negSucc m =>
      simp only [intToNat, natToInt]
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      change -((m + 1 : ℕ) : ℤ) = Int.negSucc m
      omega

private def univEnum : ℕ ≃ UnivZ :=
  natEquivInt.trans (Equiv.Set.univ ℤ).symm

private lemma univEnum_zero : (univEnum 0 : ℤ) = 0 :=
  rfl

private lemma univEnum_two_mul_add_one (m : ℕ) : (univEnum (2 * m + 1) : ℤ) = (m + 1 : ℤ) := by
  change natToInt (2 * m + 1) = (m + 1 : ℤ)
  simp only [natToInt]
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hmod, hdiv]

private lemma univEnum_two_mul_add_two (m : ℕ) : (univEnum (2 * m + 2) : ℤ) = -((m + 1 : ℤ)) := by
  change natToInt (2 * m + 2) = -((m + 1 : ℤ))
  simp only [natToInt]
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hdiv]

private def ceCoeff (k : ℕ) : ℤ :=
  if 3 ≤ k ∧ k % 2 = 1 then 1 else 0

private noncomputable def ceBasisRest (k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Ico 1 k, (Polynomial.X - Polynomial.C ((univEnum i : ℤ)))

private lemma newtonBasis_univEnum_eq_X_mul {k : ℕ} (hk : 1 ≤ k) :
    newtonBasis univEnum k = Polynomial.X * ceBasisRest k := by
  rw [newtonBasis, ceBasisRest]
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  rw [← Finset.mul_prod_erase (Finset.range k) _ h0]
  have herase : (Finset.range k).erase 0 = Finset.Ico 1 k := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [herase, univEnum_zero, Polynomial.C_0, sub_zero]

private noncomputable def ceQuotAux (x : UnivZ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 (univEnum.symm x + 1), ceCoeff k * (ceBasisRest k).eval (x : ℤ)

private lemma ceG_apply_eq_mul (x : UnivZ) :
    (newtonSeries univEnum ceCoeff : UnivZ → ℤ) x = (x : ℤ) * ceQuotAux x := by
  rw [coe_newtonSeries_apply, newtonSeriesFun]
  have h0 : 0 ∈ Finset.range (univEnum.symm x + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  rw [← Finset.add_sum_erase (Finset.range (univEnum.symm x + 1)) _ h0]
  have herase : (Finset.range (univEnum.symm x + 1)).erase 0 =
      Finset.Ico 1 (univEnum.symm x + 1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  have hc0 : ceCoeff 0 = 0 := rfl
  rw [hc0, zero_mul, zero_add, herase, ceQuotAux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [newtonBasis_univEnum_eq_X_mul hk1, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private lemma ceQuotAux_eq_sum_Ico {x : UnivZ} (hx0 : x ≠ univEnum 0) {N : ℕ}
    (hN : univEnum.symm x + 1 ≤ N) :
    ceQuotAux x = ∑ k ∈ Finset.Ico 1 N, ceCoeff k * (ceBasisRest k).eval (x : ℤ) := by
  have hx1 : 1 ≤ univEnum.symm x := by
    by_contra hlt
    have h0 : univEnum.symm x = 0 := by omega
    exact hx0 (univEnum.symm.injective (h0.trans (univEnum.symm_apply_apply 0).symm))
  rw [ceQuotAux, ← Finset.sum_subset (Finset.Ico_subset_Ico_right hN)]
  intro k hk hknot
  simp only [Finset.mem_Ico, not_and, not_lt] at hk hknot
  have hmem : univEnum.symm x ∈ Finset.Ico 1 k :=
    Finset.mem_Ico.mpr ⟨hx1, hknot hk.1⟩
  have hev : (ceBasisRest k).eval (x : ℤ) = 0 := by
    rw [ceBasisRest, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem (by simp)
  simp [hev]

private lemma eval_sum_Ico_C_mul (a b : ℕ) (c : ℕ → ℤ) (p : ℕ → Polynomial ℤ) (z : ℤ) :
    (∑ k ∈ Finset.Ico a b, Polynomial.C (c k) * p k).eval z =
      ∑ k ∈ Finset.Ico a b, c k * (p k).eval z :=
  (map_sum (Polynomial.evalRingHom z) _ _).trans (by simp)

private lemma ceQ_isLIP :
    IsLIP (fun x : UnivZ ↦ ceQuotAux x * (newtonSeries univEnum ceCoeff : UnivZ → ℤ) x) := by
  rw [isLIP_iff]
  intro X
  let N : ℕ := X.sup fun x ↦ univEnum.symm x + 1
  obtain ⟨Pg, hPg⟩ := (newtonSeries univEnum ceCoeff).2 X
  let H : Polynomial ℤ := ∑ k ∈ Finset.Ico 1 N, Polynomial.C (ceCoeff k) * ceBasisRest k
  refine ⟨H * Pg, fun x hx ↦ ?_⟩
  rw [Polynomial.eval_mul, ← hPg x hx]
  by_cases hx0 : x = univEnum 0
  · have hg0 : (newtonSeries univEnum ceCoeff : UnivZ → ℤ) x = 0 := by
      rw [ceG_apply_eq_mul, hx0, univEnum_zero, zero_mul]
    simp only [hg0, mul_zero]
  · have hle : univEnum.symm x + 1 ≤ N := Finset.le_sup (f := fun x ↦ univEnum.symm x + 1) hx
    rw [ceQuotAux_eq_sum_Ico hx0 hle, ← eval_sum_Ico_C_mul]

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {S : Finset ℤ} {q : Polynomial ℤ}
    (hq : ∀ a ∈ S, q.eval a = 0) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ∣ q := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty => simp
  | insert a S ha ih =>
    have hqa : (Polynomial.X - Polynomial.C a) ∣ q :=
      Polynomial.dvd_iff_isRoot.mpr (hq a (Finset.mem_insert_self a S))
    obtain ⟨r, rfl⟩ := hqa
    rw [Finset.prod_insert ha]
    refine mul_dvd_mul_left _ (ih fun b hb ↦ ?_)
    have hmem : b ∈ insert a S := Finset.mem_insert_of_mem hb
    have hev := hq b hmem
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    have hba : b - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (h ▸ hb)
    exact (mul_eq_zero.mp hev).resolve_left hba

private def ceProdEven (m : ℕ) : ℤ :=
  ∏ i ∈ Finset.Ico 1 (2 * m + 1), (-(univEnum i : ℤ))

private lemma ceProdEven_eq (m : ℕ) :
    ceProdEven m = (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2) := by
  induction m with
  | zero => simp [ceProdEven]
  | succ m ih =>
    have hstep1 : Finset.Ico 1 (2 * (m + 1) + 1) =
        insert (2 * m + 2) (Finset.Ico 1 (2 * m + 2)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot1 : 2 * m + 2 ∉ Finset.Ico 1 (2 * m + 2) := by simp
    have hstep2 : Finset.Ico 1 (2 * m + 2) =
        insert (2 * m + 1) (Finset.Ico 1 (2 * m + 1)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot2 : 2 * m + 1 ∉ Finset.Ico 1 (2 * m + 1) := by simp
    rw [ceProdEven, hstep1, Finset.prod_insert hnot1, hstep2, Finset.prod_insert hnot2]
    change (-(univEnum (2 * m + 2) : ℤ)) * ((-(univEnum (2 * m + 1) : ℤ)) * ceProdEven m) = _
    rw [univEnum_two_mul_add_two, univEnum_two_mul_add_one, ih, Nat.factorial_succ]
    push_cast
    rw [pow_succ']
    ring

private lemma ceBasisRest_eval_zero_odd (m : ℕ) :
    (ceBasisRest (2 * m + 1)).eval 0 = (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2) := by
  rw [ceBasisRest, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  exact ceProdEven_eq m

private lemma cePartialSum_eval_zero (M : ℕ) :
    (∑ k ∈ Finset.Ico 1 (2 * M + 2), Polynomial.C (ceCoeff k) * ceBasisRest k).eval 0 =
      ∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2) := by
  induction M with
  | zero =>
    have hIco : Finset.Ico 1 2 = {1} := by ext i; simp
    simp [hIco, ceCoeff]
  | succ M ih =>
    have hsplit : Finset.Ico 1 (2 * (M + 1) + 2) =
        insert (2 * M + 3) (insert (2 * M + 2) (Finset.Ico 1 (2 * M + 2))) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot3 : 2 * M + 3 ∉ insert (2 * M + 2) (Finset.Ico 1 (2 * M + 2)) := by simp
    have hnot2 : 2 * M + 2 ∉ Finset.Ico 1 (2 * M + 2) := by simp
    have hsplitR : Finset.Ico 1 (M + 2) = insert (M + 1) (Finset.Ico 1 (M + 1)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotR : M + 1 ∉ Finset.Ico 1 (M + 1) := by simp
    have hc3 : ceCoeff (2 * M + 3) = 1 := by
      simp only [ceCoeff]
      have hcond : 3 ≤ 2 * M + 3 ∧ (2 * M + 3) % 2 = 1 := by omega
      simp [hcond]
    have hc2 : ceCoeff (2 * M + 2) = 0 := by
      simp only [ceCoeff]
      omega
    rw [hsplit, Finset.sum_insert hnot3, Finset.sum_insert hnot2, hsplitR,
      Finset.sum_insert hnotR, Polynomial.eval_add, Polynomial.eval_add, ih]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hc3, hc2, one_mul, zero_mul, zero_add]
    rw [show 2 * M + 3 = 2 * (M + 1) + 1 by omega, ceBasisRest_eval_zero_odd (M + 1)]

private lemma ceAltSum_bounds {M : ℕ} (hM : 2 ≤ M) :
    M ≤ (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs ∧
    (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs ≤
      M * (M.factorial) ^ 2 := by
  have hub : (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs ≤
      M * (M.factorial) ^ 2 := by
    calc
      (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs
          ≤ ∑ m ∈ Finset.Ico 1 (M + 1), ((-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs :=
        Int.natAbs_sum_le _ _
      _ = ∑ m ∈ Finset.Ico 1 (M + 1), (m.factorial) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
        norm_cast
      _ ≤ ∑ _m ∈ Finset.Ico 1 (M + 1), (M.factorial) ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
        exact Nat.pow_le_pow_left (Nat.factorial_le hmM) 2
      _ = M * (M.factorial) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, smul_eq_mul]
  have hsplit : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotM : M ∉ Finset.Ico 1 M := by simp
  have htail : (∑ m ∈ Finset.Ico 1 M, (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs ≤
      (M - 1) * ((M - 1).factorial) ^ 2 := by
    calc
      (∑ m ∈ Finset.Ico 1 M, (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs
          ≤ ∑ m ∈ Finset.Ico 1 M, ((-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs :=
        Int.natAbs_sum_le _ _
      _ = ∑ m ∈ Finset.Ico 1 M, (m.factorial) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
        norm_cast
      _ ≤ ∑ _m ∈ Finset.Ico 1 M, ((M - 1).factorial) ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmM : m ≤ M - 1 := by
          have := (Finset.mem_Ico.mp hm).2
          omega
        exact Nat.pow_le_pow_left (Nat.factorial_le hmM) 2
      _ = (M - 1) * ((M - 1).factorial) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hhead : ((-1 : ℤ) ^ M * ((M.factorial : ℤ) ^ 2)).natAbs =
      M ^ 2 * ((M - 1).factorial) ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    have hfac : M.factorial = M * (M - 1).factorial := by
      cases M with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    have hnat : (((M.factorial : ℤ) ^ 2)).natAbs = (M.factorial) ^ 2 := by norm_cast
    rw [hnat, hfac, mul_pow]
  have heq_sub : ((-1 : ℤ) ^ M * ((M.factorial : ℤ) ^ 2)) =
      (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)) -
      (∑ m ∈ Finset.Ico 1 M, (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)) := by
    rw [hsplit, Finset.sum_insert hnotM]
    ring
  have htri : ((-1 : ℤ) ^ M * ((M.factorial : ℤ) ^ 2)).natAbs ≤
      (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs +
      (∑ m ∈ Finset.Ico 1 M, (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs := by
    rw [heq_sub]
    exact Int.natAbs_sub_le _ _
  have hfac_pos : 1 ≤ ((M - 1).factorial) ^ 2 :=
    Nat.one_le_pow 2 _ (Nat.factorial_pos _)
  have hquad : M ≤ M ^ 2 - (M - 1) := by
    have hsq : M + (M - 1) ≤ M ^ 2 := by
      cases M with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    omega
  have hlb : M ≤ (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs := by
    calc
      M ≤ M ^ 2 - (M - 1) := hquad
      _ ≤ (M ^ 2 - (M - 1)) * ((M - 1).factorial) ^ 2 :=
        Nat.le_mul_of_pos_right _ (by omega)
      _ = M ^ 2 * ((M - 1).factorial) ^ 2 - (M - 1) * ((M - 1).factorial) ^ 2 :=
        Nat.sub_mul _ _ _
      _ ≤ (∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2)).natAbs := by
        omega
  exact ⟨hlb, hub⟩

/-- In `LIP Set.univ`, the image of `Polynomial.X` is irreducible
(`irreducible_toLIPRingHom_of_prime`) but **not** a prime element, showing that Corollary 2 of
`arXiv:2401.17955` does not hold for literal primality in `LIP(ℤ)`. -/
theorem not_prime_toLIPRingHom_X_univ : ¬ Prime (toLIPRingHom Set.univ Polynomial.X) := by
  intro hprime
  let g : LIP UnivZ := newtonSeries univEnum ceCoeff
  let q : LIP UnivZ :=
    ⟨fun x ↦ ceQuotAux x * (g : UnivZ → ℤ) x, ceQ_isLIP⟩
  have hdvd_sq : toLIPRingHom Set.univ Polynomial.X ∣ g * g := by
    refine ⟨q, LIP.ext fun x ↦ ?_⟩
    simp only [LIP.coe_mul, coe_toLIPRingHom_apply, Polynomial.eval_X, q]
    rw [ceG_apply_eq_mul x]
    ring
  have hdvd : toLIPRingHom Set.univ Polynomial.X ∣ g := by
    rcases hprime.2.2 g g hdvd_sq with h | h <;> exact h
  obtain ⟨r, hr⟩ := hdvd
  have hr_eq : ∀ x : UnivZ, x ≠ univEnum 0 → (r : UnivZ → ℤ) x = ceQuotAux x := by
    intro x hx0
    have hx_ne : (x : ℤ) ≠ 0 := by
      intro hxz
      exact hx0 (Subtype.ext (hxz.trans univEnum_zero.symm))
    have hval := congrArg (fun k : LIP UnivZ ↦ (k : UnivZ → ℤ) x) hr
    simp only [LIP.coe_mul, coe_toLIPRingHom_apply, Polynomial.eval_X] at hval
    rw [ceG_apply_eq_mul x] at hval
    exact mul_left_cancel₀ hx_ne hval.symm
  let r0 : ℕ := ((r : UnivZ → ℤ) (univEnum 0)).natAbs
  let M : ℕ := max 2 (r0 + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hr0M : r0 + 1 ≤ M := le_max_right _ _
  let N : ℕ := 2 * M + 2
  let PM : Polynomial ℤ :=
    ∑ k ∈ Finset.Ico 1 N, Polynomial.C (ceCoeff k) * ceBasisRest k
  let S_idx : Finset ℤ := (Finset.Ico 1 N).image fun i ↦ (univEnum i : ℤ)
  let X_fin : Finset UnivZ :=
    insert (univEnum 0) ((Finset.Ico 1 N).image univEnum)
  obtain ⟨p, hp⟩ := r.2 X_fin
  have hp0 : p.eval 0 = (r : UnivZ → ℤ) (univEnum 0) := by
    have h := hp (univEnum 0) (Finset.mem_insert_self _ _)
    rw [univEnum_zero] at h
    exact h.symm
  have hpPM_zero : ∀ z ∈ S_idx, (p - PM).eval z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hiN : i < N := (Finset.mem_Ico.mp hi).2
    have hxi0 : univEnum i ≠ univEnum 0 := fun h ↦ by
      have := univEnum.injective h
      omega
    have hx_mem : univEnum i ∈ X_fin :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hri : (r : UnivZ → ℤ) (univEnum i) = PM.eval (univEnum i : ℤ) := by
      have hle : univEnum.symm (univEnum i) + 1 ≤ N := by
        simp only [univEnum.symm_apply_apply]
        omega
      rw [hr_eq (univEnum i) hxi0, ceQuotAux_eq_sum_Ico hxi0 hle, ← eval_sum_Ico_C_mul]
    rw [Polynomial.eval_sub, ← hp (univEnum i) hx_mem, hri, sub_self]
  have hdvd_poly : (∏ z ∈ S_idx, (Polynomial.X - Polynomial.C z)) ∣ p - PM :=
    prod_X_sub_C_dvd_of_eval_eq_zero hpPM_zero
  have hdvd_zero :
      (∏ i ∈ Finset.Ico 1 N, (-(univEnum i : ℤ))) ∣
        ((r : UnivZ → ℤ) (univEnum 0) - PM.eval 0) := by
    have hev := map_dvd (Polynomial.evalRingHom 0) hdvd_poly
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub, hp0] at hev
    rw [Finset.prod_image] at hev
    · exact hev
    · intro i _ j _ hij
      exact univEnum.injective (Subtype.ext hij)
  have hD_eq : ∏ i ∈ Finset.Ico 1 N, (-(univEnum i : ℤ)) =
      (-1 : ℤ) ^ M * ((M.factorial : ℤ) ^ 2) * (-((M + 1 : ℕ) : ℤ)) := by
    have hsplit : Finset.Ico 1 N = insert (2 * M + 1) (Finset.Ico 1 (2 * M + 1)) := by
      ext i
      simp only [N, Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : 2 * M + 1 ∉ Finset.Ico 1 (2 * M + 1) := by simp
    rw [hsplit, Finset.prod_insert hnot]
    change (-(univEnum (2 * M + 1) : ℤ)) * ceProdEven M = _
    rw [univEnum_two_mul_add_one, ceProdEven_eq]
    push_cast
    ring
  have hD_abs : (∏ i ∈ Finset.Ico 1 N, (-(univEnum i : ℤ))).natAbs =
      (M.factorial) ^ 2 * (M + 1) := by
    rw [hD_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul, Int.natAbs_neg]
    norm_cast
  have hPM_eq : PM.eval 0 =
      ∑ m ∈ Finset.Ico 1 (M + 1), (-1 : ℤ) ^ m * ((m.factorial : ℤ) ^ 2) :=
    cePartialSum_eval_zero M
  obtain ⟨hlb, hub⟩ := ceAltSum_bounds hM2
  rw [← hPM_eq] at hlb hub
  have hdiff_pos : 0 < ((r : UnivZ → ℤ) (univEnum 0) - PM.eval 0).natAbs := by
    have htri : (PM.eval 0).natAbs ≤
        ((r : UnivZ → ℤ) (univEnum 0) - PM.eval 0).natAbs + r0 := by
      have hsub : PM.eval 0 =
          ((r : UnivZ → ℤ) (univEnum 0)) - (((r : UnivZ → ℤ) (univEnum 0)) - PM.eval 0) := by
        ring
      have h1 := Int.natAbs_sub_le ((r : UnivZ → ℤ) (univEnum 0))
        (((r : UnivZ → ℤ) (univEnum 0)) - PM.eval 0)
      rw [← hsub] at h1
      omega
    omega
  have hdiff_lt : ((r : UnivZ → ℤ) (univEnum 0) - PM.eval 0).natAbs <
      (M.factorial) ^ 2 * (M + 1) := by
    have htri : ((r : UnivZ → ℤ) (univEnum 0) - PM.eval 0).natAbs ≤
        r0 + (PM.eval 0).natAbs := by
      simpa [r0] using Int.natAbs_sub_le ((r : UnivZ → ℤ) (univEnum 0)) (PM.eval 0)
    have hM_fac2 : M ≤ (M.factorial) ^ 2 :=
      (Nat.self_le_factorial M).trans (Nat.le_self_pow (by decide) _)
    have hmul_le : M + M * (M.factorial) ^ 2 ≤ (M.factorial) ^ 2 * (M + 1) := by
      rw [mul_add, mul_one, mul_comm (M.factorial ^ 2) M]
      linarith
    linarith
  have hle_dvd : (M.factorial) ^ 2 * (M + 1) ≤
      ((r : UnivZ → ℤ) (univEnum 0) - PM.eval 0).natAbs := by
    have hle := Nat.le_of_dvd hdiff_pos (Int.natAbs_dvd_natAbs.mpr hdvd_zero)
    rwa [hD_abs] at hle
  linarith

/-- Refutation of the literal universal statement of Corollary 2 in `arXiv:2401.17955v1`: it is
false that every prime element of `Polynomial ℤ` maps to a prime element of `LIP U` for all
infinite `U : Set ℤ`. -/
theorem not_forall_prime_toLIPRingHom :
    ¬ (∀ (U : Set ℤ) (_ : U.Infinite) (p : Polynomial ℤ),
      Prime p → Prime (toLIPRingHom U p)) :=
  fun h ↦ not_prime_toLIPRingHom_X_univ
    (h Set.univ Set.infinite_univ Polynomial.X Polynomial.prime_X)

/-- Non-vacuity of the standing hypotheses of Corollary 2: there exist an infinite subset
`U : Set ℤ` and a prime element `p : Polynomial ℤ`. -/
theorem exists_infinite_and_prime_polynomial :
    ∃ (U : Set ℤ) (p : Polynomial ℤ), U.Infinite ∧ Prime p :=
  ⟨Set.univ, Polynomial.X, Set.infinite_univ, Polynomial.prime_X⟩

/-! ### Algebraic closedness of `ℤ[X]` in `LIP U` -/

private lemma coe_finset_sum_LIP {U : Set ℤ} {ι : Type*} (s : Finset ι) (g : ι → LIP U) (x : U) :
    ((∑ i ∈ s, g i : LIP U) : U → ℤ) x = ∑ i ∈ s, (g i : U → ℤ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, LIP.coe_add, ih, Finset.sum_insert ha]

/-- If `U ⊆ ℤ` is infinite and `f : LIP U` is a root of a nonzero polynomial
`P : Polynomial (Polynomial ℤ)`, then `f` lies in the image of `Polynomial ℤ`. -/
theorem mem_range_toLIPRingHom_of_eval₂_eq_zero {U : Set ℤ} (hU : U.Infinite) {f : LIP U}
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (heval : P.eval₂ (toLIPRingHom U) f = 0) :
    f ∈ (toLIPRingHom U).range := by
  let n : ℕ := P.natDegree
  let cn : Polynomial ℤ := P.coeff n
  have hcn : cn ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hcn0 : cn = P.coeff 0 := by
      dsimp [cn]
      rw [h0]
    rw [hP0, Polynomial.eval₂_C, ← hcn0] at heval
    exact hcn (toLIPRingHom_injective hU (heval.trans (map_zero _).symm))
  let d : ℕ := (Finset.range n).sup fun i ↦ (P.coeff i).natDegree
  let C : ℝ := 1 + ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (d + 1), |((P.coeff i).coeff j : ℝ)|
  refine mem_range_toLIPRingHom_of_infinite_abs_le_mul_pow C d f ?_
  have hinfU : (Set.univ : Set U).Infinite := Set.infinite_univ_iff.mpr hU.to_subtype
  refine (hinfU.sdiff (finite_roots_or_abs_lt_one U cn)).mono ?_
  intro x hx
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_or, not_lt] at hx
  rcases hx with ⟨hxroot, hx1⟩
  have hcneval : cn.eval (x : ℤ) ≠ 0 := by
    intro hev
    exact hxroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hcn).mpr hev))
  have hcn1 : (1 : ℝ) ≤ |((cn.eval (x : ℤ) : ℤ) : ℝ)| := by
    have hpos : (1 : ℤ) ≤ |cn.eval (x : ℤ)| := Int.one_le_abs hcneval
    exact_mod_cast hpos
  let y : ℝ := ((f : U → ℤ) x : ℝ)
  have hsum_zero : ((cn.eval (x : ℤ) : ℤ) : ℝ) * y ^ n +
      ∑ i ∈ Finset.range n, (((P.coeff i).eval (x : ℤ) : ℤ) : ℝ) * y ^ i = 0 := by
    have hval := congrArg (fun k : LIP U ↦ (k : U → ℤ) x) heval
    rw [Polynomial.eval₂_eq_sum_range, coe_finset_sum_LIP] at hval
    simp only [LIP.coe_zero, LIP.coe_mul, coe_toLIPRingHom_apply] at hval
    have hpow : ∀ i : ℕ, ((f ^ i : LIP U) : U → ℤ) x = ((f : U → ℤ) x) ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => simp [pow_succ, ih]
    simp only [hpow] at hval
    have hcast : ((∑ i ∈ Finset.range (n + 1),
        (P.coeff i).eval (x : ℤ) * ((f : U → ℤ) x) ^ i : ℤ) : ℝ) = 0 := by
      exact_mod_cast hval
    rw [Finset.sum_range_succ, add_comm] at hcast
    push_cast at hcast
    simpa [y, cn, n] using hcast
  by_cases hy1 : |y| ≤ 1
  · have hxd : 1 ≤ |((x : ℤ) : ℝ)| ^ d := one_le_pow₀ hx1
    have hC1 : 1 ≤ C := by
      dsimp [C]
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range n,
          ∑ j ∈ Finset.range (d + 1), |((P.coeff i).coeff j : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    calc
      |y| ≤ 1 := hy1
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ C * |((x : ℤ) : ℝ)| ^ d := mul_le_mul hC1 hxd zero_le_one (by linarith)
  · push Not at hy1
    have hy_pow_bound : |y| ^ n ≤
        (∑ i ∈ Finset.range n, |(((P.coeff i).eval (x : ℤ) : ℤ) : ℝ)|) * |y| ^ (n - 1) := by
      have hlead : ((cn.eval (x : ℤ) : ℤ) : ℝ) * y ^ n =
          -(∑ i ∈ Finset.range n, (((P.coeff i).eval (x : ℤ) : ℤ) : ℝ) * y ^ i) :=
        eq_neg_of_add_eq_zero_left hsum_zero
      calc
        |y| ^ n = 1 * |y| ^ n := (one_mul _).symm
        _ ≤ |((cn.eval (x : ℤ) : ℤ) : ℝ)| * |y| ^ n :=
            mul_le_mul_of_nonneg_right hcn1 (by positivity)
        _ = |((cn.eval (x : ℤ) : ℤ) : ℝ) * y ^ n| := by rw [abs_mul, abs_pow]
        _ = |∑ i ∈ Finset.range n, (((P.coeff i).eval (x : ℤ) : ℤ) : ℝ) * y ^ i| := by
            rw [hlead, abs_neg]
        _ ≤ ∑ i ∈ Finset.range n, |(((P.coeff i).eval (x : ℤ) : ℤ) : ℝ) * y ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range n, |(((P.coeff i).eval (x : ℤ) : ℤ) : ℝ)| * |y| ^ i := by
            simp [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range n, |(((P.coeff i).eval (x : ℤ) : ℤ) : ℝ)| * |y| ^ (n - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hin : i ≤ n - 1 := by
              have := Finset.mem_range.mp hi
              omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1.le hin) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range n, |(((P.coeff i).eval (x : ℤ) : ℤ) : ℝ)|) * |y| ^ (n - 1) := by
            rw [Finset.sum_mul]
    have hy_le_sum : |y| ≤ ∑ i ∈ Finset.range n, |(((P.coeff i).eval (x : ℤ) : ℤ) : ℝ)| := by
      have hn_eq : n = (n - 1) + 1 := by omega
      have hy_pow_pos : 0 < |y| ^ (n - 1) := pow_pos (by linarith) _
      conv_lhs at hy_pow_bound => rw [hn_eq, pow_succ']
      exact le_of_mul_le_mul_right hy_pow_bound hy_pow_pos
    calc
      |y| ≤ ∑ i ∈ Finset.range n, |(((P.coeff i).eval (x : ℤ) : ℤ) : ℝ)| := hy_le_sum
      _ ≤ ∑ i ∈ Finset.range n,
          (∑ j ∈ Finset.range (d + 1), |((P.coeff i).coeff j : ℝ)|) * |((x : ℤ) : ℝ)| ^ d := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hdeg_i : (P.coeff i).natDegree ≤ d :=
          Finset.le_sup (f := fun i ↦ (P.coeff i).natDegree) hi
        exact abs_eval_intPoly_le_mul_pow (P.coeff i) hdeg_i hx1
      _ = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (d + 1), |((P.coeff i).coeff j : ℝ)|) *
          |((x : ℤ) : ℝ)| ^ d := by
        rw [Finset.sum_mul]
      _ ≤ C * |((x : ℤ) : ℝ)| ^ d := by
        have hleC : (∑ i ∈ Finset.range n,
            ∑ j ∈ Finset.range (d + 1), |((P.coeff i).coeff j : ℝ)|) ≤ C := by
          dsimp [C]
          linarith
        exact mul_le_mul_of_nonneg_right hleC (by positivity)

/-- If `U ⊆ ℤ` is infinite and `f : LIP U` is integral over `(toLIPRingHom U).range`, then
`f ∈ (toLIPRingHom U).range`. -/
theorem mem_range_toLIPRingHom_of_isIntegral {U : Set ℤ} (hU : U.Infinite) {f : LIP U}
    (hint : IsIntegral (toLIPRingHom U).range f) :
    f ∈ (toLIPRingHom U).range := by
  obtain ⟨Q, hQmonic, hQeval⟩ := hint
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ (toLIPRingHom U).rangeRestrict_surjective Q
  have hP : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, Polynomial.Monic, Polynomial.leadingCoeff_zero] at hQmonic
    obtain ⟨u, hu⟩ := hU.nonempty
    have hval := congrArg (fun g : (toLIPRingHom U).range ↦ ((g : LIP U) : U → ℤ) ⟨u, hu⟩) hQmonic
    simp at hval
  have heval : P.eval₂ (toLIPRingHom U) f = 0 := by
    rw [Polynomial.eval₂_map] at hQeval
    exact hQeval
  exact mem_range_toLIPRingHom_of_eval₂_eq_zero hU hP heval

/-! ### Non-Noetherianity and strictly increasing chains of principal ideals -/

/-- Pointwise evaluation of the formal infinite product
`∏_{k ≥ m} (1 + (newtonBasis σ k).eval x)`, truncated at `k ≤ σ.symm x`. -/
noncomputable def prodSeqFun {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) (x : U) : ℤ :=
  ∏ k ∈ Finset.Ico m (max m (σ.symm x + 1)), (1 + (newtonBasis σ k).eval (x : ℤ))

/-- Definitional unfolding of `prodSeqFun`. -/
theorem prodSeqFun_def {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) (x : U) :
    prodSeqFun σ m x =
      ∏ k ∈ Finset.Ico m (max m (σ.symm x + 1)), (1 + (newtonBasis σ k).eval (x : ℤ)) :=
  rfl

/-- Truncating `prodSeqFun σ m x` at any `N ≥ max m (σ.symm x + 1)` gives the same value. -/
theorem prodSeqFun_eq_prod_Ico {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) {x : U} {N : ℕ}
    (hN : max m (σ.symm x + 1) ≤ N) :
    prodSeqFun σ m x = ∏ k ∈ Finset.Ico m N, (1 + (newtonBasis σ k).eval (x : ℤ)) := by
  rw [prodSeqFun, ← Finset.prod_subset (Finset.Ico_subset_Ico_right hN)]
  intro k hk hknot
  simp only [Finset.mem_Ico, not_and, not_lt] at hk hknot
  have hlt : σ.symm x < k := by
    have := hknot hk.1
    omega
  have hev : (newtonBasis σ k).eval (x : ℤ) = 0 := by
    simpa using eval_newtonBasis_of_lt σ hlt
  simp [hev]

/-- Every infinite-product sequence `prodSeqFun σ m` is locally integer polynomial on `U`. -/
theorem prodSeqFun_isLIP {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) : IsLIP (prodSeqFun σ m) := by
  rw [isLIP_iff]
  intro X
  let N : ℕ := max m (X.sup fun x ↦ σ.symm x + 1)
  refine ⟨∏ k ∈ Finset.Ico m N, (1 + newtonBasis σ k), fun x hx ↦ ?_⟩
  have hle : max m (σ.symm x + 1) ≤ N :=
    max_le_max_left m (Finset.le_sup (f := fun x ↦ σ.symm x + 1) hx)
  rw [prodSeqFun_eq_prod_Ico σ m hle]
  simp [Polynomial.eval_prod]

/-- The element `∏_{k ≥ m} (1 + newtonBasis σ k)` of `LIP U`. -/
noncomputable def prodSeq {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) : LIP U :=
  ⟨prodSeqFun σ m, prodSeqFun_isLIP σ m⟩

/-- Definitional unfolding of `prodSeq`. -/
theorem prodSeq_def {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) :
    prodSeq σ m = ⟨prodSeqFun σ m, prodSeqFun_isLIP σ m⟩ :=
  rfl

@[simp, grind =]
theorem coe_prodSeq_apply {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) (x : U) :
    (prodSeq σ m : U → ℤ) x = prodSeqFun σ m x :=
  rfl

/-- Recurrence relation
`prodSeq σ m = prodSeq σ (m + 1) * (1 + toLIPRingHom U (newtonBasis σ m))`. -/
theorem prodSeq_eq_mul {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) :
    prodSeq σ m = prodSeq σ (m + 1) * (1 + toLIPRingHom U (newtonBasis σ m)) := by
  refine LIP.ext fun x ↦ ?_
  let N : ℕ := max (m + 1) (σ.symm x + 1)
  have hN1 : max m (σ.symm x + 1) ≤ N := max_le_max_right _ (Nat.le_succ m)
  have hN2 : max (m + 1) (σ.symm x + 1) ≤ N := le_rfl
  have hmN : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  simp only [coe_prodSeq_apply, LIP.coe_mul, LIP.coe_add, LIP.coe_one, coe_toLIPRingHom_apply]
  rw [prodSeqFun_eq_prod_Ico σ m hN1, prodSeqFun_eq_prod_Ico σ (m + 1) hN2,
    Finset.prod_eq_prod_Ico_succ_bot hmN, mul_comm]

private lemma exists_nat_ge_abs_sub_ge_two {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) :
    ∃ n ≥ m + 1, 2 ≤ |(σ n : ℤ) - (σ 0 : ℤ)| := by
  by_contra h
  push Not at h
  have h1 := abs_lt.mp (h (m + 1) (by omega))
  have h2 := abs_lt.mp (h (m + 2) (by omega))
  have h3 := abs_lt.mp (h (m + 3) (by omega))
  have hne1 : (σ (m + 1) : ℤ) ≠ (σ 0 : ℤ) :=
    fun heq ↦ by have := σ.injective (Subtype.ext heq); omega
  have hne2 : (σ (m + 2) : ℤ) ≠ (σ 0 : ℤ) :=
    fun heq ↦ by have := σ.injective (Subtype.ext heq); omega
  have hne3 : (σ (m + 3) : ℤ) ≠ (σ 0 : ℤ) :=
    fun heq ↦ by have := σ.injective (Subtype.ext heq); omega
  have hne12 : (σ (m + 1) : ℤ) ≠ (σ (m + 2) : ℤ) :=
    fun heq ↦ by have := σ.injective (Subtype.ext heq); omega
  have hne13 : (σ (m + 1) : ℤ) ≠ (σ (m + 3) : ℤ) :=
    fun heq ↦ by have := σ.injective (Subtype.ext heq); omega
  have hne23 : (σ (m + 2) : ℤ) ≠ (σ (m + 3) : ℤ) :=
    fun heq ↦ by have := σ.injective (Subtype.ext heq); omega
  omega

private lemma prodSeq_ne_zero {U : Set ℤ} (σ : ℕ ≃ U) (m : ℕ) : prodSeq σ m ≠ 0 := by
  obtain ⟨n, _, hdist⟩ := exists_nat_ge_abs_sub_ge_two σ m
  intro h0
  have hval := congrArg (fun g : LIP U ↦ (g : U → ℤ) (σ n)) h0
  simp only [coe_prodSeq_apply, prodSeqFun, σ.symm_apply_apply, LIP.coe_zero,
    Finset.prod_eq_zero_iff] at hval
  obtain ⟨k, _, hfactor⟩ := hval
  have hkne : (newtonBasis σ k).eval (σ n : ℤ) ≠ -1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · intro heq
      have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk_pos
      rw [newtonBasis, Polynomial.eval_prod] at heq
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heq
      have hdvd : ((σ n : ℤ) - (σ 0 : ℤ)) ∣ (-1 : ℤ) := by
        rw [← heq]
        exact Finset.dvd_prod_of_mem (fun i ↦ (σ n : ℤ) - (σ i : ℤ)) h0mem
      have habs : ((σ n : ℤ) - (σ 0 : ℤ)).natAbs ≤ (-1 : ℤ).natAbs :=
        Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hdvd)
      have habs_int : |(σ n : ℤ) - (σ 0 : ℤ)| ≤ (1 : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast habs
      omega
  omega

/-- The principal ideals generated by `prodSeq σ m` form a strictly increasing chain in `LIP U`. -/
theorem span_prodSeq_strictMono {U : Set ℤ} (σ : ℕ ≃ U) :
    StrictMono (fun m : ℕ ↦ Ideal.span ({prodSeq σ m} : Set (LIP U))) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  refine lt_of_le_of_ne ?_ ?_
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨1 + toLIPRingHom U (newtonBasis σ m), prodSeq_eq_mul σ m⟩
  · intro heq
    have hmem : prodSeq σ (m + 1) ∈ Ideal.span ({prodSeq σ m} : Set (LIP U)) := by
      rw [heq]
      exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    have hU : U.Infinite := Set.infinite_coe_iff.mp (Infinite.of_injective σ σ.injective)
    have _ : IsDomain (LIP U) := isDomain_LIP hU
    have hmul : prodSeq σ (m + 1) * 1 =
        prodSeq σ (m + 1) * ((1 + toLIPRingHom U (newtonBasis σ m)) * r) := by
      calc
        prodSeq σ (m + 1) * 1 = prodSeq σ (m + 1) := mul_one _
        _ = prodSeq σ m * r := hr
        _ = prodSeq σ (m + 1) * ((1 + toLIPRingHom U (newtonBasis σ m)) * r) := by
          rw [prodSeq_eq_mul σ m, mul_assoc]
    have hunit : IsUnit (1 + toLIPRingHom U (newtonBasis σ m)) :=
      IsUnit.of_mul_eq_one _ (mul_left_cancel₀ (prodSeq_ne_zero σ (m + 1)) hmul).symm
    rcases (isUnit_iff_eq_one_or_neg_one hU).mp hunit with h1 | hm1
    · have hb0 : newtonBasis σ m = 0 := by
        apply toLIPRingHom_injective hU
        have h1' : 1 + toLIPRingHom U (newtonBasis σ m) = 1 + 0 := by simpa using h1
        exact (add_left_cancel h1').trans (map_zero _).symm
      exact (monic_newtonBasis σ m).ne_zero hb0
    · have hbm2 : newtonBasis σ m = -2 := by
        apply toLIPRingHom_injective hU
        have hm1' : 1 + toLIPRingHom U (newtonBasis σ m) = 1 + toLIPRingHom U (-2) := by
          simp only [map_neg, map_ofNat]
          rw [hm1]
          ring
        exact add_left_cancel hm1'
      have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := by simp
      have hlc := congrArg Polynomial.leadingCoeff hbm2
      rw [(monic_newtonBasis σ m).leadingCoeff, Polynomial.leadingCoeff_neg, h2,
        Polynomial.leadingCoeff_C] at hlc
      omega

/-- For every infinite subset `U ⊆ ℤ`, `LIP U` contains an infinite strictly increasing chain of
principal ideals. -/
theorem exists_strictMono_span_singleton_LIP {U : Set ℤ} (hU : U.Infinite) :
    ∃ f : ℕ → LIP U, StrictMono (fun m : ℕ ↦ Ideal.span ({f m} : Set (LIP U))) := by
  have _ : Infinite U := hU.to_subtype
  obtain ⟨σ⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ U))
  exact ⟨prodSeq σ, span_prodSeq_strictMono σ⟩

/-- For every infinite subset `U ⊆ ℤ`, the ring `LIP U` is not Noetherian. -/
theorem not_isNoetherianRing_LIP {U : Set ℤ} (hU : U.Infinite) : ¬ IsNoetherianRing (LIP U) := by
  intro hnoeth
  obtain ⟨f, hf⟩ := exists_strictMono_span_singleton_LIP hU
  let I : ℕ →o Ideal (LIP U) := ⟨fun m ↦ Ideal.span ({f m} : Set (LIP U)), hf.monotone⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth I
  have heq : I n = I (n + 1) := hn (n + 1) (Nat.le_succ n)
  exact (hf (Nat.lt_succ_self n)).ne heq

end Papers.arxiv_2401_17955
