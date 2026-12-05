module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Data.Int.Interval

/-!
# Locally Integer Polynomial Functions: Basic Definitions and Ring Structure

This module formalizes the foundational definitions and basic ring-theoretic results for locally
integer polynomial (LIP) functions on subsets `U ⊆ ℤ`, following Section 2 of Alexander Borisov,
*Locally Integer Polynomial Functions* (`arXiv:2401.17955v1`).

## Main declarations

* `Papers.arxiv_2401_17955.IsLIP`: predicate characterizing functions `f : U → ℤ` whose
  restriction to every finite subset `X : Finset U` agrees with an integer polynomial.
* `Papers.arxiv_2401_17955.LIP`: the subring `Subring (U → ℤ)` of locally integer polynomial
  functions on `U`.
* `Papers.arxiv_2401_17955.sub_dvd_sub_of_isLIP`, `Papers.arxiv_2401_17955.LIP.sub_dvd_sub`:
  pairwise divisibility `(x : ℤ) - (y : ℤ) ∣ f x - f y` for LIP functions.
* `Papers.arxiv_2401_17955.poly_isLIP`, `Papers.arxiv_2401_17955.toLIPRingHom`,
  `Papers.arxiv_2401_17955.toLIPRingHom_injective`: canonical embedding `Polynomial ℤ →+* LIP U`,
  which is injective whenever `U.Infinite`.
* `Papers.arxiv_2401_17955.mem_range_map_intCast_of_degree_lt_of_eval_eq`,
  `Papers.arxiv_2401_17955.mem_range_map_intCast_of_degree_le_of_eval_eq`: uniqueness of
  low-degree integer interpolants in `ℚ[X]`.
* `Papers.arxiv_2401_17955.interpPoly`, `Papers.arxiv_2401_17955.interpPolyOn`,
  `Papers.arxiv_2401_17955.interpIntPoly`: Lagrange interpolation polynomials on finite subsets of
  `ℤ` and `U`, together with degree, evaluation, uniqueness, congruence, single-point insertion,
  and integrality APIs.
* `Papers.arxiv_2401_17955.eq_zero_of_infinite_zeros`: vanishing theorem for LIP functions with
  infinitely many zeros.
* `Papers.arxiv_2401_17955.restrict`, `Papers.arxiv_2401_17955.restrict_injective`,
  `Papers.arxiv_2401_17955.restrictUniv`, `Papers.arxiv_2401_17955.restrictUniv_injective`:
  restriction homomorphisms `LIP V →+* LIP U` and their injectivity when `U.Infinite`.
* `Papers.arxiv_2401_17955.isDomain_LIP`,
  `Papers.arxiv_2401_17955.isUnit_iff_eq_one_or_neg_one`: integral domain property and
  classification of units `{1, -1}` in `LIP U` for infinite `U`.
* `Papers.arxiv_2401_17955.irreducible_of_infinite_prime_natAbs`: irreducibility criterion for
  `f : LIP U` when `|f x|` is prime for infinitely many `x : U`.

## Source correspondence

All references are to Section 2 of `main.tex` (lines 95–181):

* Definition 1 (lines 99–100) -> `IsLIP`, `isLIP_def`, `isLIP_iff` (generalized to any
  `U : Set ℤ`).
* Definition 2 (lines 102–103) -> `LIP`, `mem_LIP_iff`, `LIP.ext`, `LIP.coe_*`.
* Lemma 1 (lines 107–112) -> `LIP`, `poly_isLIP`, `toLIPRingHom`, `toLIPRingHom_injective`.
* Lemma 2 (lines 116–120) -> `mem_range_map_intCast_of_degree_lt_of_eval_eq`,
  `mem_range_map_intCast_of_degree_le_of_eval_eq`.
* Definition 3 (lines 124–125) -> `interpPoly`, `interpPolyOn`,
  `isLIP_iff_forall_interpPolyOn_mem_range_intCast`, `interpIntPoly`, `interpPoly_insert_eq`,
  `interpPolyOn_insert_eq`, `interpIntPoly_insert_eq`.
* Lemma 3 (lines 157–161) -> `eq_zero_of_infinite_zeros`.
* Corollary 1 (lines 163–164) -> `restrict`, `restrict_injective`, `restrictUniv`,
  `restrictUniv_injective`.
* Lemma 4 (lines 167–172) -> `isDomain_LIP`, `isUnit_iff_eq_one_or_neg_one`.
* Theorem 2 (lines 176–180) -> `irreducible_of_infinite_prime_natAbs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17955

open Polynomial

/-! ### Locally integer polynomial functions and the subring `LIP U` -/

/-- A function `f : U → ℤ` is **locally integer polynomial** (LIP) if its restriction to every
finite subset `X : Finset U` agrees with the evaluation of some integer polynomial. -/
def IsLIP {U : Set ℤ} (f : U → ℤ) : Prop :=
  ∀ X : Finset U, ∃ p : Polynomial ℤ, ∀ x ∈ X, f x = p.eval (x : ℤ)

/-- Definitional equality unfolding `IsLIP`. -/
theorem isLIP_def {U : Set ℤ} (f : U → ℤ) :
    IsLIP f = ∀ X : Finset U, ∃ p : Polynomial ℤ, ∀ x ∈ X, f x = p.eval (x : ℤ) :=
  rfl

/-- Characterization of `IsLIP f`. -/
@[simp, grind =]
theorem isLIP_iff {U : Set ℤ} {f : U → ℤ} :
    IsLIP f ↔ ∀ X : Finset U, ∃ p : Polynomial ℤ, ∀ x ∈ X, f x = p.eval (x : ℤ) :=
  Iff.rfl

/-- Restricting a locally integer polynomial function along a subset inclusion preserves `IsLIP`. -/
theorem IsLIP.comp_inclusion {U V : Set ℤ} {f : V → ℤ} (hf : IsLIP f) (hUV : U ⊆ V) :
    IsLIP (fun x : U ↦ f (Set.inclusion hUV x)) := by
  intro X
  obtain ⟨p, hp⟩ := hf (X.image (Set.inclusion hUV))
  refine ⟨p, fun x hx ↦ ?_⟩
  simpa using hp (Set.inclusion hUV x) (Finset.mem_image_of_mem _ hx)

/-- The subring of locally integer polynomial functions on `U : Set ℤ` inside `U → ℤ`. -/
def LIP (U : Set ℤ) : Subring (U → ℤ) where
  carrier := {f : U → ℤ | IsLIP f}
  zero_mem' _ := ⟨0, fun _ _ ↦ by simp⟩
  one_mem' _ := ⟨1, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg X := by
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p + q, fun x hx ↦ by simp [hp x hx, hq x hx]⟩
  neg_mem' {f} hf X := by
    obtain ⟨p, hp⟩ := hf X
    exact ⟨-p, fun x hx ↦ by simp [hp x hx]⟩
  mul_mem' {f g} hf hg X := by
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p * q, fun x hx ↦ by simp [hp x hx, hq x hx]⟩

/-- Membership in `LIP U` is equivalent to `IsLIP`. -/
theorem mem_LIP_iff {U : Set ℤ} {f : U → ℤ} : f ∈ LIP U ↔ IsLIP f :=
  Iff.rfl

namespace LIP

@[ext]
theorem ext {U : Set ℤ} {f g : LIP U} (h : ∀ x : U, (f : U → ℤ) x = (g : U → ℤ) x) :
    f = g :=
  Subtype.ext (funext h)

@[simp]
theorem coe_zero {U : Set ℤ} (x : U) : ((0 : LIP U) : U → ℤ) x = 0 :=
  rfl

@[simp]
theorem coe_one {U : Set ℤ} (x : U) : ((1 : LIP U) : U → ℤ) x = 1 :=
  rfl

@[simp]
theorem coe_add {U : Set ℤ} (f g : LIP U) (x : U) :
    ((f + g : LIP U) : U → ℤ) x = (f : U → ℤ) x + (g : U → ℤ) x :=
  rfl

@[simp]
theorem coe_sub {U : Set ℤ} (f g : LIP U) (x : U) :
    ((f - g : LIP U) : U → ℤ) x = (f : U → ℤ) x - (g : U → ℤ) x :=
  rfl

@[simp]
theorem coe_neg {U : Set ℤ} (f : LIP U) (x : U) :
    ((-f : LIP U) : U → ℤ) x = -((f : U → ℤ) x) :=
  rfl

@[simp]
theorem coe_mul {U : Set ℤ} (f g : LIP U) (x : U) :
    ((f * g : LIP U) : U → ℤ) x = (f : U → ℤ) x * (g : U → ℤ) x :=
  rfl

end LIP

/-- If `f : U → ℤ` is locally integer polynomial, then `(x : ℤ) - (y : ℤ)` divides `f x - f y`
for all `x, y : U`. -/
theorem sub_dvd_sub_of_isLIP {U : Set ℤ} {f : U → ℤ} (hf : IsLIP f) (x y : U) :
    (x : ℤ) - (y : ℤ) ∣ f x - f y := by
  classical
  obtain ⟨p, hp⟩ := hf {x, y}
  rw [hp x (Finset.mem_insert_self x {y}),
    hp y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))]
  exact Polynomial.sub_dvd_eval_sub (x : ℤ) (y : ℤ) p

/-- For every `f : LIP U` and `x, y : U`, `(x : ℤ) - (y : ℤ)` divides
`(f : U → ℤ) x - (f : U → ℤ) y`. -/
theorem LIP.sub_dvd_sub {U : Set ℤ} (f : LIP U) (x y : U) :
    (x : ℤ) - (y : ℤ) ∣ (f : U → ℤ) x - (f : U → ℤ) y :=
  sub_dvd_sub_of_isLIP f.2 x y

/-! ### Polynomial embedding into `LIP U` -/

/-- Every integer polynomial induces a locally integer polynomial function on any `U : Set ℤ`. -/
theorem poly_isLIP (U : Set ℤ) (p : Polynomial ℤ) : IsLIP (fun x : U ↦ p.eval (x : ℤ)) :=
  fun _ ↦ ⟨p, fun _ _ ↦ rfl⟩

/-- The canonical evaluation ring homomorphism `Polynomial ℤ →+* LIP U`. -/
def toLIPRingHom (U : Set ℤ) : Polynomial ℤ →+* LIP U where
  toFun p := ⟨fun x : U ↦ p.eval (x : ℤ), poly_isLIP U p⟩
  map_one' := LIP.ext fun x ↦ by simp
  map_mul' p q := LIP.ext fun x ↦ by simp
  map_zero' := LIP.ext fun x ↦ by simp
  map_add' p q := LIP.ext fun x ↦ by simp

/-- Definitional unfolding of `toLIPRingHom`. -/
theorem toLIPRingHom_def (U : Set ℤ) (p : Polynomial ℤ) :
    toLIPRingHom U p = ⟨fun x : U ↦ p.eval (x : ℤ), poly_isLIP U p⟩ :=
  rfl

@[simp, grind =]
theorem coe_toLIPRingHom_apply (U : Set ℤ) (p : Polynomial ℤ) (x : U) :
    (toLIPRingHom U p : U → ℤ) x = p.eval (x : ℤ) :=
  rfl

/-- When `U : Set ℤ` is infinite, the polynomial evaluation homomorphism
`toLIPRingHom U : Polynomial ℤ →+* LIP U` is injective. -/
theorem toLIPRingHom_injective {U : Set ℤ} (hU : U.Infinite) :
    Function.Injective (toLIPRingHom U) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hsub : U ⊆ (p.roots.toFinset : Set ℤ) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]
    have hval := congrArg (fun g : LIP U ↦ (g : U → ℤ) ⟨z, hz⟩) hp
    simpa using hval
  exact hU (p.roots.toFinset.finite_toSet.subset hsub)

/-! ### Integer interpolation uniqueness and Lagrange interpolants -/

/-- If a rational polynomial `fX` of degree `< X.card` agrees with some integer polynomial `p` on
all points of `X : Finset ℤ`, then `fX` has integer coefficients. -/
theorem mem_range_map_intCast_of_degree_lt_of_eval_eq (X : Finset ℤ) (fX : Polynomial ℚ)
    (hdeg : fX.degree < X.card) (p : Polynomial ℤ)
    (heval : ∀ x ∈ X, fX.eval (x : ℚ) = ((p.eval x : ℤ) : ℚ)) :
    fX ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  let m : Polynomial ℤ := ∏ x ∈ X, (Polynomial.X - Polynomial.C x)
  have hm : m.Monic :=
    Polynomial.monic_prod_of_monic X (fun x ↦ Polynomial.X - Polynomial.C x)
      fun x _ ↦ Polynomial.monic_X_sub_C x
  let q : Polynomial ℤ := p %ₘ m
  have hmdeg : m.degree = X.card := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero]
    have hnat : m.natDegree = X.card := by
      rw [show m = ∏ x ∈ X, (Polynomial.X - Polynomial.C x) from rfl,
        Polynomial.natDegree_prod_of_monic (h := fun x _ ↦ Polynomial.monic_X_sub_C x),
        Finset.sum_congr rfl fun x _ ↦ Polynomial.natDegree_X_sub_C x]
      simp
    rw [hnat]
  have hqdeg : (q.map (Int.castRingHom ℚ)).degree < X.card := by
    rw [Polynomial.degree_map_eq_of_injective Int.cast_injective, ← hmdeg]
    exact Polynomial.degree_modByMonic_lt p hm
  have hqeval : ∀ x ∈ X, (q.map (Int.castRingHom ℚ)).eval (x : ℚ) = fX.eval (x : ℚ) := by
    intro x hx
    have hmeval : m.eval x = 0 := by
      change (∏ y ∈ X, (Polynomial.X - Polynomial.C y)).eval x = 0
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hx (by simp)
    have hdiv := congrArg (Polynomial.eval x) (Polynomial.modByMonic_add_div p m)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hmeval, zero_mul, add_zero] at hdiv
    rw [show (x : ℚ) = Int.castRingHom ℚ x from rfl, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Int.coe_castRingHom]
    change ((q.eval x : ℤ) : ℚ) = fX.eval (x : ℚ)
    rw [show q.eval x = p.eval x from hdiv, heval x hx]
  refine ⟨q, ?_⟩
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq X Int.cast_injective.injOn hqdeg hdeg
    fun x hx ↦ hqeval x hx

/-- Degree-`d` variant: if `X.card = d + 1`, `fX.degree ≤ d`, and `fX` agrees with an integer
polynomial `p` on `X`, then `fX` has integer coefficients. -/
theorem mem_range_map_intCast_of_degree_le_of_eval_eq (X : Finset ℤ) {d : ℕ}
    (hcard : X.card = d + 1) (fX : Polynomial ℚ) (hdeg : fX.degree ≤ d) (p : Polynomial ℤ)
    (heval : ∀ x ∈ X, fX.eval (x : ℚ) = ((p.eval x : ℤ) : ℚ)) :
    fX ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  have hlt : fX.degree < X.card := by
    rw [hcard, Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  exact mem_range_map_intCast_of_degree_lt_of_eval_eq X fX hlt p heval

private lemma degree_lt_of_degree_le_of_coeff_eq_zero {F : Type*} [Semiring F] {p : Polynomial F}
    {n : ℕ} (hdeg : p.degree ≤ n) (hcoeff : p.coeff n = 0) : p.degree < n := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.degree_eq_natDegree hp] at hdeg ⊢
    have hle : p.natDegree ≤ n := WithBot.coe_le_coe.mp hdeg
    refine WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle fun heq ↦ ?_)
    have hlc : p.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, Nat.cast_inj.mp heq, hcoeff]
    exact hp (Polynomial.leadingCoeff_eq_zero.mp hlc)

private lemma interpolate_insert_eq {ι : Type*} [DecidableEq ι] (v : ι → ℚ) (r : ι → ℚ)
    {X : Finset ι} {a : ι} (ha : a ∉ X) (hv : Set.InjOn v ↑(insert a X)) :
    Lagrange.interpolate (insert a X) v r =
      Lagrange.interpolate X v r +
        Polynomial.C ((Lagrange.interpolate (insert a X) v r).coeff X.card) *
          ∏ z ∈ X, (Polynomial.X - Polynomial.C (v z)) := by
  let P : Polynomial ℚ := Lagrange.interpolate (insert a X) v r
  let M : Polynomial ℚ := ∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))
  let c : ℚ := P.coeff X.card
  have hMmonic : M.Monic :=
    Polynomial.monic_prod_of_monic X (fun z ↦ Polynomial.X - Polynomial.C (v z))
      fun z _ ↦ Polynomial.monic_X_sub_C (v z)
  have hMnat : M.natDegree = X.card := by
    simp [M, Polynomial.natDegree_prod_of_monic (h := fun z _ ↦ Polynomial.monic_X_sub_C (v z))]
  have hMdeg : M.degree ≤ X.card := by
    rw [Polynomial.degree_eq_natDegree hMmonic.ne_zero, hMnat]
  have hPdeg : P.degree ≤ X.card := by
    have hlt := Lagrange.degree_interpolate_lt r hv
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at hlt
    rcases eq_or_ne P 0 with h0 | hne
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree hne] at hlt ⊢
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt))
  have hsubdeg : (P - Polynomial.C c * M).degree ≤ X.card := by
    refine (Polynomial.degree_sub_le P (Polynomial.C c * M)).trans (max_le hPdeg ?_)
    have hcm : (Polynomial.C c * M).degree ≤ (Polynomial.C c).degree + M.degree :=
      Polynomial.degree_mul_le (Polynomial.C c) M
    have hcm' : (Polynomial.C c).degree + M.degree ≤ 0 + M.degree := by
      gcongr
      exact Polynomial.degree_C_le
    rw [zero_add] at hcm'
    exact hcm.trans (hcm'.trans hMdeg)
  have hsubcoeff : (P - Polynomial.C c * M).coeff X.card = 0 := by
    have hMcoeff : M.coeff X.card = 1 := by
      rw [← hMnat, ← Polynomial.leadingCoeff, hMmonic.leadingCoeff]
    simp [c, hMcoeff]
  have hlt : (P - Polynomial.C c * M).degree < X.card :=
    degree_lt_of_degree_le_of_coeff_eq_zero hsubdeg hsubcoeff
  have heval : ∀ z ∈ X, (P - Polynomial.C c * M).eval (v z) = r z := by
    intro z hz
    have hMeval : M.eval (v z) = 0 := by
      change (∏ w ∈ X, (Polynomial.X - Polynomial.C (v w))).eval (v z) = 0
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hz (by simp)
    rw [Polynomial.eval_sub, Polynomial.eval_mul, hMeval, mul_zero, sub_zero]
    exact Lagrange.eval_interpolate_at_node r hv (Finset.mem_insert_of_mem hz)
  have hQ := Lagrange.eq_interpolate_of_eval_eq r
    (hv.mono (Finset.coe_subset.mpr (Finset.subset_insert a X))) hlt heval
  exact eq_add_of_sub_eq hQ

/-- The unique rational polynomial of degree `< X.card` interpolating `f : ℤ → ℤ` on
`X : Finset ℤ`. -/
noncomputable def interpPoly (f : ℤ → ℤ) (X : Finset ℤ) : Polynomial ℚ :=
  Lagrange.interpolate X (Int.cast : ℤ → ℚ) (fun x ↦ (f x : ℚ))

/-- Definitional unfolding of `interpPoly`. -/
theorem interpPoly_def (f : ℤ → ℤ) (X : Finset ℤ) :
    interpPoly f X = Lagrange.interpolate X (Int.cast : ℤ → ℚ) (fun x ↦ (f x : ℚ)) :=
  rfl

/-- The Lagrange interpolant `interpPoly f X` has degree strictly less than `X.card`. -/
theorem degree_interpPoly_lt (f : ℤ → ℤ) (X : Finset ℤ) : (interpPoly f X).degree < X.card :=
  Lagrange.degree_interpolate_lt _ Int.cast_injective.injOn

/-- Evaluating `interpPoly f X` at `x ∈ X` returns `(f x : ℚ)`. -/
@[simp]
theorem eval_interpPoly_of_mem (f : ℤ → ℤ) {X : Finset ℤ} {x : ℤ} (hx : x ∈ X) :
    (interpPoly f X).eval (x : ℚ) = (f x : ℚ) :=
  Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn hx

/-- Uniqueness of `interpPoly f X`: any `p : Polynomial ℚ` of degree `< X.card` agreeing with `f`
on `X` equals `interpPoly f X`. -/
theorem eq_interpPoly_of_degree_lt_of_eval_eq {f : ℤ → ℤ} {X : Finset ℤ} {p : Polynomial ℚ}
    (hdeg : p.degree < X.card) (heval : ∀ x ∈ X, p.eval (x : ℚ) = (f x : ℚ)) :
    p = interpPoly f X :=
  Lagrange.eq_interpolate_of_eval_eq _ Int.cast_injective.injOn hdeg heval

/-- Congruence for `interpPoly` when two functions agree on `X`. -/
theorem interpPoly_congr {f g : ℤ → ℤ} {X : Finset ℤ} (h : ∀ x ∈ X, f x = g x) :
    interpPoly f X = interpPoly g X :=
  Lagrange.interpolate_eq_of_values_eq_on _ _ fun x hx ↦ congrArg Int.cast (h x hx)

@[simp]
theorem interpPoly_empty (f : ℤ → ℤ) : interpPoly f ∅ = 0 :=
  Lagrange.interpolate_empty _

@[simp]
theorem interpPoly_singleton (f : ℤ → ℤ) (a : ℤ) : interpPoly f {a} = Polynomial.C (f a : ℚ) :=
  Lagrange.interpolate_singleton _

/-- Newton single-point insertion formula for `interpPoly`. -/
theorem interpPoly_insert_eq (f : ℤ → ℤ) {X : Finset ℤ} {a : ℤ} (ha : a ∉ X) :
    interpPoly f (insert a X) =
      interpPoly f X + Polynomial.C ((interpPoly f (insert a X)).coeff X.card) *
        ∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℚ)) :=
  interpolate_insert_eq (Int.cast : ℤ → ℚ) (fun x ↦ (f x : ℚ)) ha Int.cast_injective.injOn

private lemma subtype_ratCast_injective {U : Set ℤ} :
    Function.Injective (fun x : U ↦ ((x : ℤ) : ℚ)) :=
  Int.cast_injective.comp Subtype.coe_injective

/-- The unique rational polynomial of degree `< X.card` interpolating `f : U → ℤ` on
`X : Finset U`. -/
noncomputable def interpPolyOn {U : Set ℤ} (f : U → ℤ) (X : Finset U) : Polynomial ℚ :=
  Lagrange.interpolate X (fun x : U ↦ ((x : ℤ) : ℚ)) (fun x ↦ (f x : ℚ))

/-- Definitional unfolding of `interpPolyOn`. -/
theorem interpPolyOn_def {U : Set ℤ} (f : U → ℤ) (X : Finset U) :
    interpPolyOn f X =
      Lagrange.interpolate X (fun x : U ↦ ((x : ℤ) : ℚ)) (fun x ↦ (f x : ℚ)) :=
  rfl

/-- The Lagrange interpolant `interpPolyOn f X` has degree strictly less than `X.card`. -/
theorem degree_interpPolyOn_lt {U : Set ℤ} (f : U → ℤ) (X : Finset U) :
    (interpPolyOn f X).degree < X.card :=
  Lagrange.degree_interpolate_lt _ subtype_ratCast_injective.injOn

/-- Evaluating `interpPolyOn f X` at `(x : ℚ)` for `x ∈ X` returns `(f x : ℚ)`. -/
@[simp]
theorem eval_interpPolyOn_of_mem {U : Set ℤ} (f : U → ℤ) {X : Finset U} {x : U} (hx : x ∈ X) :
    (interpPolyOn f X).eval ((x : ℤ) : ℚ) = (f x : ℚ) :=
  Lagrange.eval_interpolate_at_node _ subtype_ratCast_injective.injOn hx

/-- Uniqueness of `interpPolyOn f X`: any `p : Polynomial ℚ` of degree `< X.card` agreeing with
`f` on `X` equals `interpPolyOn f X`. -/
theorem eq_interpPolyOn_of_degree_lt_of_eval_eq {U : Set ℤ} {f : U → ℤ} {X : Finset U}
    {p : Polynomial ℚ} (hdeg : p.degree < X.card)
    (heval : ∀ x ∈ X, p.eval ((x : ℤ) : ℚ) = (f x : ℚ)) :
    p = interpPolyOn f X :=
  Lagrange.eq_interpolate_of_eval_eq _ subtype_ratCast_injective.injOn hdeg heval

/-- Congruence for `interpPolyOn` when two functions agree on `X`. -/
theorem interpPolyOn_congr {U : Set ℤ} {f g : U → ℤ} {X : Finset U} (h : ∀ x ∈ X, f x = g x) :
    interpPolyOn f X = interpPolyOn g X :=
  Lagrange.interpolate_eq_of_values_eq_on _ _ fun x hx ↦ congrArg Int.cast (h x hx)

@[simp]
theorem interpPolyOn_empty {U : Set ℤ} (f : U → ℤ) : interpPolyOn f ∅ = 0 :=
  Lagrange.interpolate_empty _

@[simp]
theorem interpPolyOn_singleton {U : Set ℤ} (f : U → ℤ) (a : U) :
    interpPolyOn f {a} = Polynomial.C (f a : ℚ) :=
  Lagrange.interpolate_singleton _

/-- Newton single-point insertion formula for `interpPolyOn`. -/
theorem interpPolyOn_insert_eq {U : Set ℤ} (f : U → ℤ) {X : Finset U} {a : U} (ha : a ∉ X) :
    interpPolyOn f (insert a X) =
      interpPolyOn f X + Polynomial.C ((interpPolyOn f (insert a X)).coeff X.card) *
        ∏ z ∈ X, (Polynomial.X - Polynomial.C ((z : ℤ) : ℚ)) :=
  interpolate_insert_eq (fun x : U ↦ ((x : ℤ) : ℚ)) (fun x ↦ (f x : ℚ)) ha
    subtype_ratCast_injective.injOn

/-- Restriction of a rational interpolant along a subset inclusion agrees with the interpolant on
the image finset. -/
theorem interpPolyOn_comp_inclusion {U V : Set ℤ} (hUV : U ⊆ V) (f : V → ℤ) (X : Finset U) :
    interpPolyOn (fun x : U ↦ f (Set.inclusion hUV x)) X =
      interpPolyOn f (X.image (Set.inclusion hUV)) := by
  refine eq_interpPolyOn_of_degree_lt_of_eval_eq ?_ ?_
  · rw [Finset.card_image_of_injective X (Set.inclusion_injective hUV)]
    exact degree_interpPolyOn_lt _ X
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa using eval_interpPolyOn_of_mem (fun x : U ↦ f (Set.inclusion hUV x)) hx

/-- A function `f : U → ℤ` is locally integer polynomial if and only if every Lagrange
interpolant `interpPolyOn f X` has integer coefficients. -/
theorem isLIP_iff_forall_interpPolyOn_mem_range_intCast {U : Set ℤ} {f : U → ℤ} :
    IsLIP f ↔ ∀ X : Finset U, interpPolyOn f X ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) :=
  ⟨fun hf X ↦ by
    obtain ⟨p, hp⟩ := hf X
    have hdeg : (interpPolyOn f X).degree < (X.image Subtype.val).card := by
      rw [Finset.card_image_of_injective X Subtype.coe_injective]
      exact degree_interpPolyOn_lt f X
    refine mem_range_map_intCast_of_degree_lt_of_eval_eq (X.image Subtype.val)
      (interpPolyOn f X) hdeg p fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [eval_interpPolyOn_of_mem f hx, hp x hx],
  fun h X ↦ by
    obtain ⟨p, hp⟩ := h X
    refine ⟨p, fun x hx ↦ Int.cast_injective (α := ℚ) ?_⟩
    rw [← eval_interpPolyOn_of_mem f hx, ← hp, show ((x : ℤ) : ℚ) = Int.castRingHom ℚ (x : ℤ)
      from rfl, Polynomial.eval_map, Polynomial.eval₂_at_apply, Int.coe_castRingHom]⟩

/-- The unique integer polynomial of degree `< X.card` interpolating `f : LIP U` on
`X : Finset U`. -/
noncomputable def interpIntPoly {U : Set ℤ} (f : LIP U) (X : Finset U) : Polynomial ℤ :=
  Classical.choose ((isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp f.2) X)

/-- Definitional unfolding of `interpIntPoly`. -/
theorem interpIntPoly_def {U : Set ℤ} (f : LIP U) (X : Finset U) :
    interpIntPoly f X =
      Classical.choose ((isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp f.2) X) :=
  rfl

/-- Mapping `interpIntPoly f X` to `ℚ[X]` recovers `interpPolyOn (f : U → ℤ) X`. -/
@[simp]
theorem map_interpIntPoly {U : Set ℤ} (f : LIP U) (X : Finset U) :
    (interpIntPoly f X).map (Int.castRingHom ℚ) = interpPolyOn (f : U → ℤ) X :=
  Classical.choose_spec ((isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp f.2) X)

/-- The integer interpolant `interpIntPoly f X` has degree strictly less than `X.card`. -/
theorem degree_interpIntPoly_lt {U : Set ℤ} (f : LIP U) (X : Finset U) :
    (interpIntPoly f X).degree < X.card := by
  rw [← Polynomial.degree_map_eq_of_injective Int.cast_injective (R := ℤ) (S := ℚ)
    (f := Int.castRingHom ℚ) (p := interpIntPoly f X), map_interpIntPoly]
  exact degree_interpPolyOn_lt (f : U → ℤ) X

/-- Evaluating `interpIntPoly f X` at `(x : ℤ)` for `x ∈ X` returns `(f : U → ℤ) x`. -/
@[simp]
theorem eval_interpIntPoly_of_mem {U : Set ℤ} (f : LIP U) {X : Finset U} {x : U} (hx : x ∈ X) :
    (interpIntPoly f X).eval (x : ℤ) = (f : U → ℤ) x := by
  apply Int.cast_injective (α := ℚ)
  rw [show (((interpIntPoly f X).eval (x : ℤ) : ℤ) : ℚ) =
      Int.castRingHom ℚ ((interpIntPoly f X).eval (x : ℤ)) from rfl,
    ← Polynomial.eval₂_at_apply (Int.castRingHom ℚ), ← Polynomial.eval_map, map_interpIntPoly]
  exact eval_interpPolyOn_of_mem (f : U → ℤ) hx

/-- Uniqueness of `interpIntPoly f X`: any integer polynomial of degree `< X.card` agreeing with
`f` on `X` equals `interpIntPoly f X`. -/
theorem interpIntPoly_unique {U : Set ℤ} (f : LIP U) {X : Finset U} {p : Polynomial ℤ}
    (hdeg : p.degree < X.card) (heval : ∀ x ∈ X, p.eval (x : ℤ) = (f : U → ℤ) x) :
    p = interpIntPoly f X := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_interpIntPoly]
  refine eq_interpPolyOn_of_degree_lt_of_eval_eq ?_ ?_
  · rwa [Polynomial.degree_map_eq_of_injective Int.cast_injective]
  · intro x hx
    rw [show ((x : ℤ) : ℚ) = Int.castRingHom ℚ (x : ℤ) from rfl, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Int.coe_castRingHom, heval x hx]

@[simp]
theorem interpIntPoly_empty {U : Set ℤ} (f : LIP U) : interpIntPoly f ∅ = 0 :=
  (interpIntPoly_unique f (by simp) (by simp)).symm

@[simp]
theorem interpIntPoly_singleton {U : Set ℤ} (f : LIP U) (a : U) :
    interpIntPoly f {a} = Polynomial.C ((f : U → ℤ) a) := by
  symm
  refine interpIntPoly_unique f ?_ ?_
  · simp only [Finset.card_singleton, Nat.cast_one]
    exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr zero_lt_one)
  · intro x hx
    rw [Finset.mem_singleton.mp hx, Polynomial.eval_C]

/-- Exact Newton single-point insertion formula for `interpIntPoly`. -/
theorem interpIntPoly_insert_eq_coeff {U : Set ℤ} (f : LIP U) {X : Finset U} {a : U}
    (ha : a ∉ X) :
    interpIntPoly f (insert a X) =
      interpIntPoly f X + Polynomial.C ((interpIntPoly f (insert a X)).coeff X.card) *
        ∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℤ)) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, map_interpIntPoly]
  have hcoeff : ((Int.castRingHom ℚ) ((interpIntPoly f (insert a X)).coeff X.card)) =
      (interpPolyOn (f : U → ℤ) (insert a X)).coeff X.card := by
    rw [← map_interpIntPoly f (insert a X), Polynomial.coeff_map]
  rw [hcoeff]
  exact interpPolyOn_insert_eq (f : U → ℤ) ha

/-- Newton single-point insertion formula for `interpIntPoly`. -/
theorem interpIntPoly_insert_eq {U : Set ℤ} (f : LIP U) {X : Finset U} {a : U} (ha : a ∉ X) :
    ∃ c : ℤ, interpIntPoly f (insert a X) =
      interpIntPoly f X + Polynomial.C c * ∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℤ)) :=
  ⟨_, interpIntPoly_insert_eq_coeff f ha⟩

/-! ### Vanishing on infinite sets, restriction homomorphisms, units, and irreducibility -/

/-- A locally integer polynomial function vanishing on infinitely many points of `U` is identically
zero. -/
theorem eq_zero_of_infinite_zeros {U : Set ℤ} (f : LIP U)
    (hinf : {x : U | (f : U → ℤ) x = 0}.Infinite) : f = 0 := by
  refine LIP.ext fun m ↦ ?_
  by_contra hm
  have hm0 : (f : U → ℤ) m ≠ 0 := by simpa using hm
  let B : ℤ := |(f : U → ℤ) m|
  have hfin : (Subtype.val ⁻¹' (Set.Icc ((m : ℤ) - B) ((m : ℤ) + B)) : Set U).Finite :=
    (Set.finite_Icc _ _).preimage Subtype.coe_injective.injOn
  obtain ⟨x, hx0, hxnot⟩ := hinf.exists_notMem_finite hfin
  have hlt : B < |(x : ℤ) - (m : ℤ)| := by
    simp only [Set.mem_preimage, Set.mem_Icc, not_and, not_le] at hxnot
    by_contra hle
    push Not at hle
    have hle' := abs_le.mp hle
    have h1 : (m : ℤ) - B ≤ (x : ℤ) := by omega
    have h2 : (m : ℤ) + B < (x : ℤ) := hxnot h1
    omega
  have hdvd : (x : ℤ) - (m : ℤ) ∣ (f : U → ℤ) m := by
    have h := LIP.sub_dvd_sub f x m
    rw [show (f : U → ℤ) x = 0 from hx0, zero_sub] at h
    exact dvd_neg.mp h
  have hle : ((x : ℤ) - (m : ℤ)).natAbs ≤ ((f : U → ℤ) m).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hlt' : (((f : U → ℤ) m).natAbs : ℤ) < (((x : ℤ) - (m : ℤ)).natAbs : ℤ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs]
    exact hlt
  omega

/-- Restriction ring homomorphism `LIP V →+* LIP U` induced by `hUV : U ⊆ V`. -/
def restrict {U V : Set ℤ} (hUV : U ⊆ V) : LIP V →+* LIP U where
  toFun f := ⟨fun x : U ↦ (f : V → ℤ) (Set.inclusion hUV x), f.2.comp_inclusion hUV⟩
  map_one' := LIP.ext fun _ ↦ rfl
  map_mul' _ _ := LIP.ext fun _ ↦ rfl
  map_zero' := LIP.ext fun _ ↦ rfl
  map_add' _ _ := LIP.ext fun _ ↦ rfl

/-- Definitional unfolding of `restrict`. -/
theorem restrict_def {U V : Set ℤ} (hUV : U ⊆ V) (f : LIP V) :
    restrict hUV f = ⟨fun x : U ↦ (f : V → ℤ) (Set.inclusion hUV x), f.2.comp_inclusion hUV⟩ :=
  rfl

@[simp, grind =]
theorem coe_restrict_apply {U V : Set ℤ} (hUV : U ⊆ V) (f : LIP V) (x : U) :
    (restrict hUV f : U → ℤ) x = (f : V → ℤ) (Set.inclusion hUV x) :=
  rfl

@[simp]
theorem restrict_id (U : Set ℤ) : restrict (Set.Subset.rfl : U ⊆ U) = RingHom.id (LIP U) := by
  ext f x
  rfl

@[simp]
theorem restrict_comp {U V W : Set ℤ} (hUV : U ⊆ V) (hVW : V ⊆ W) :
    (restrict hUV).comp (restrict hVW) = restrict (hUV.trans hVW) := by
  ext f x
  rfl

/-- When `U` is infinite and `U ⊆ V`, the restriction map `restrict hUV : LIP V →+* LIP U` is
injective. -/
theorem restrict_injective {U V : Set ℤ} (hU : U.Infinite) (hUV : U ⊆ V) :
    Function.Injective (restrict hUV) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have _ : Infinite U := hU.to_subtype
  have hrange : (Set.range (Set.inclusion hUV)).Infinite :=
    Set.infinite_range_of_injective (Set.inclusion_injective hUV)
  refine eq_zero_of_infinite_zeros f (hrange.mono ?_)
  rintro _ ⟨x, rfl⟩
  have hx := congrArg (fun g : LIP U ↦ (g : U → ℤ) x) hf
  simpa using hx

/-- Restriction homomorphism `LIP Set.univ →+* LIP U` from all of `ℤ` to `U`. -/
def restrictUniv {U : Set ℤ} : LIP Set.univ →+* LIP U :=
  restrict (Set.subset_univ U)

/-- Definitional unfolding of `restrictUniv`. -/
theorem restrictUniv_def {U : Set ℤ} :
    (restrictUniv : LIP Set.univ →+* LIP U) = restrict (Set.subset_univ U) :=
  rfl

@[simp, grind =]
theorem coe_restrictUniv_apply {U : Set ℤ} (f : LIP Set.univ) (x : U) :
    (restrictUniv (U := U) f : U → ℤ) x =
      (f : Set.univ → ℤ) (Set.inclusion (Set.subset_univ U) x) :=
  rfl

/-- When `U` is infinite, `restrictUniv : LIP Set.univ →+* LIP U` is injective. -/
theorem restrictUniv_injective {U : Set ℤ} (hU : U.Infinite) :
    Function.Injective (restrictUniv (U := U)) :=
  restrict_injective hU (Set.subset_univ U)

/-- For every infinite subset `U ⊆ ℤ`, `LIP U` is an integral domain. -/
theorem isDomain_LIP {U : Set ℤ} (hU : U.Infinite) : IsDomain (LIP U) := by
  have _ : Nontrivial (LIP U) := by
    obtain ⟨x, hx⟩ := hU.nonempty
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have hval := congrArg (fun g : LIP U ↦ (g : U → ℤ) ⟨x, hx⟩) h01
    simp at hval
  have _ : NoZeroDivisors (LIP U) := by
    refine ⟨fun {f g} hfg ↦ ?_⟩
    have huniv : (Set.univ : Set U) =
        {x : U | (f : U → ℤ) x = 0} ∪ {x : U | (g : U → ℤ) x = 0} := by
      ext x
      have hmul := congrArg (fun h : LIP U ↦ (h : U → ℤ) x) hfg
      simpa [mul_eq_zero] using hmul
    have hinfU : (Set.univ : Set U).Infinite := Set.infinite_univ_iff.mpr hU.to_subtype
    rw [huniv, Set.infinite_union] at hinfU
    rcases hinfU with hf0 | hg0
    · exact Or.inl (eq_zero_of_infinite_zeros f hf0)
    · exact Or.inr (eq_zero_of_infinite_zeros g hg0)
  exact NoZeroDivisors.to_isDomain (LIP U)

/-- For an infinite subset `U ⊆ ℤ`, the only units of `LIP U` are `1` and `-1`. -/
theorem isUnit_iff_eq_one_or_neg_one {U : Set ℤ} (hU : U.Infinite) {f : LIP U} :
    IsUnit f ↔ f = 1 ∨ f = -1 := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hf.exists_right_inv
    have hsq : (f - 1) * (f + 1) = 0 := by
      refine LIP.ext fun x ↦ ?_
      have hfg : (f : U → ℤ) x * (g : U → ℤ) x = 1 := by
        simpa using congrArg (fun h : LIP U ↦ (h : U → ℤ) x) hg
      have hpm : (f : U → ℤ) x = 1 ∨ (f : U → ℤ) x = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hfg
      rcases hpm with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have _ : IsDomain (LIP U) := isDomain_LIP hU
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
  · rcases h with rfl | rfl
    · exact isUnit_one
    · exact isUnit_one.neg

/-- If `U ⊆ ℤ` is infinite and `|(f : U → ℤ) x|` is prime for infinitely many `x : U`, then
`f : LIP U` is irreducible. -/
theorem irreducible_of_infinite_prime_natAbs {U : Set ℤ} (hU : U.Infinite) {f : LIP U}
    (hprime : {x : U | ((f : U → ℤ) x).natAbs.Prime}.Infinite) : Irreducible f := by
  refine ⟨fun hf ↦ ?_, fun g h hgh ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hprime.nonempty
    rcases (isUnit_iff_eq_one_or_neg_one hU).mp hf with rfl | rfl
    · simp only [Set.mem_ofPred_eq, LIP.coe_one, Int.natAbs_one] at hx
      exact Nat.not_prime_one hx
    · simp only [Set.mem_ofPred_eq, LIP.coe_neg, LIP.coe_one] at hx
      exact Nat.not_prime_one hx
  · have hsub : {x : U | ((f : U → ℤ) x).natAbs.Prime} ⊆
        ({x : U | (g : U → ℤ) x = 1} ∪ {x : U | (g : U → ℤ) x = -1}) ∪
          ({x : U | (h : U → ℤ) x = 1} ∪ {x : U | (h : U → ℤ) x = -1}) := by
      intro x hx
      have hmul : (g : U → ℤ) x * (h : U → ℤ) x = (f : U → ℤ) x := by
        simpa using (congrArg (fun k : LIP U ↦ (k : U → ℤ) x) hgh).symm
      have hnat : ((g : U → ℤ) x).natAbs * ((h : U → ℤ) x).natAbs = ((f : U → ℤ) x).natAbs := by
        rw [← Int.natAbs_mul, hmul]
      have hxp : ((f : U → ℤ) x).natAbs.Prime := hx
      rcases (Nat.prime_mul_iff.mp (hnat ▸ hxp)) with ⟨_, hhn⟩ | ⟨_, hgn⟩
      · rcases Int.natAbs_eq_iff.mp hhn with h1 | hm1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hm1)
      · rcases Int.natAbs_eq_iff.mp hgn with g1 | gm1
        · exact Or.inl (Or.inl g1)
        · exact Or.inl (Or.inr gm1)
    have hunion := hprime.mono hsub
    simp only [Set.infinite_union] at hunion
    rcases hunion with (hg1 | hgm1) | (hh1 | hhm1)
    · have hg_eq : g = 1 :=
        sub_eq_zero.mp (eq_zero_of_infinite_zeros (g - 1) (by simpa [sub_eq_zero] using hg1))
      exact Or.inl (hg_eq ▸ isUnit_one)
    · have hg_eq : g = -1 :=
        add_eq_zero_iff_eq_neg.mp
          (eq_zero_of_infinite_zeros (g + 1) (by simpa [add_eq_zero_iff_eq_neg] using hgm1))
      exact Or.inl (hg_eq ▸ isUnit_one.neg)
    · have hh_eq : h = 1 :=
        sub_eq_zero.mp (eq_zero_of_infinite_zeros (h - 1) (by simpa [sub_eq_zero] using hh1))
      exact Or.inr (hh_eq ▸ isUnit_one)
    · have hh_eq : h = -1 :=
        add_eq_zero_iff_eq_neg.mp
          (eq_zero_of_infinite_zeros (h + 1) (by simpa [add_eq_zero_iff_eq_neg] using hhm1))
      exact Or.inr (hh_eq ▸ isUnit_one.neg)

end Papers.arxiv_2401_17955
