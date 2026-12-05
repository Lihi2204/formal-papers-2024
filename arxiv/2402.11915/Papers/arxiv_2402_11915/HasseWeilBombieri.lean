module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.Divisor.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-!
# Bombieri–Stepanov Upper Bound and Constant-Extension Splitting (`arXiv:2402.11915`)

This module proves Bombieri's Frobenius-based upper bound on the number of degree-one places
$N_1(F)$ of an algebraic function field $F / \mathbb{F}_q$ over a square-order finite field
$q = r^2$ (Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., §5.2), together with the
constant-extension splitting formula $N_1(F \cdot \mathbb{F}_{q^m}) = \sum_{\deg P \mid m} \deg P$.

## Main definitions

* `numPlacesDegOne`: number of degree-one places $N_1(F / k)$.
* `placeTraceSum`: trace sum $N_m(F / k) = \sum_{\deg P \mid m} \deg P$.

## Main results

* `card_places_deg_one_le_bombieri`: for $|k| = r^2$ with $r > g^2 + 3g + 1$,
  $N_1(F / k) \le r^2 + (2g + 1) r$.
* `exists_constExt_card_eq_pow`: existence of the degree-$m$ constant field extension
  $F_m = F \cdot \mathbb{F}_{q^m}$ preserving exactness of constants and genus, with
  $N_1(F_m / \mathbb{F}_{q^m}) = N_m(F / \mathbb{F}_q)$.
* `placeTraceSum_two_mul_le_bombieri`: Bombieri upper bound on $N_{2m}(F / \mathbb{F}_q)$.
-/

public section

namespace Papers.arxiv_2402_11915

open TauCeti AlgebraicGeometry

/-! ### 1. Degree-One Places and Trace Sums -/

/-- The number of places of degree `1` of a function field `F / k`. -/
@[expose] noncomputable def numPlacesDegOne (k F : Type*) [Field k] [Field F] [Algebra k F] : ℕ :=
  {P : Place k F | P.degree = 1}.ncard

/-- `numPlacesDegOne k F` equals the cardinality of the set of degree-one places. -/
theorem numPlacesDegOne_eq_ncard (k F : Type*) [Field k] [Field F] [Algebra k F] :
    numPlacesDegOne k F = {P : Place k F | P.degree = 1}.ncard := rfl

/-- The degree-`m` place trace sum $N_m(F / k) = \sum_{\deg P \mid m} \deg P$. -/
@[expose] noncomputable def placeTraceSum (k F : Type*) [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] (m : ℕ) : ℕ :=
  ∑ P ∈ ((Place.finite_setOf_degree_le hF m).toFinset.filter fun P : Place k F ↦ P.degree ∣ m),
    P.degree

/-- Sum formula expressing `placeTraceSum k F hF m` over places of degree dividing `m`. -/
theorem placeTraceSum_eq_sum (k F : Type*) [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] (m : ℕ) :
    placeTraceSum k F hF m =
      ∑ P ∈ ((Place.finite_setOf_degree_le hF m).toFinset.filter fun P : Place k F ↦ P.degree ∣ m),
        P.degree := rfl

/-- The set of degree-one places of a function field over a finite field is finite. -/
theorem finite_places_deg_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] :
    {P : Place k F | P.degree = 1}.Finite :=
  (Place.finite_setOf_degree_le hF 1).subset fun _ hP ↦ le_of_eq hP

/-- `placeTraceSum` at `m = 1` equals `numPlacesDegOne`. -/
theorem placeTraceSum_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] :
    placeTraceSum k F hF 1 = numPlacesDegOne k F := by
  classical
  unfold placeTraceSum numPlacesDegOne
  have hfin := finite_places_deg_one hF
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
  have hEq : (Place.finite_setOf_degree_le hF 1).toFinset.filter
      (fun P : Place k F ↦ P.degree ∣ 1) = hfin.toFinset := by
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.dvd_one]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩
  rw [hEq]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  exact hfin.mem_toFinset.mp hP

/-! ### 2. Pole-Order Basis of `L(m P∞)` and Bombieri's Upper Bound -/

/-- Frobenius power distributes over finite sums in prime characteristic `p`. -/
private lemma finset_sum_pow_char_pow {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime]
    [CharP R p] {ι : Type*} (s : Finset ι) (f : ι → R) (j : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ j) = ∑ i ∈ s, f i ^ (p ^ j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (pow_ne_zero j (Fact.out : p.Prime).ne_zero)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

/-- Existence of a basis of `L(m P∞)` with pairwise distinct pole orders in `{0, ..., m}` at a
degree-one place `P∞`. -/
private lemma exists_pole_order_basis {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (hP : P.degree = 1) (m : ℕ) :
    ∃ (u : Fin (Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P)) → F),
      (∀ i, u i ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P)) ∧
      (∀ i, u i ≠ 0) ∧
      (∀ i, -(m : ℤ) ≤ P.ord (u i) ∧ P.ord (u i) ≤ 0) ∧
      Function.Injective (fun i ↦ P.ord (u i)) := by
  classical
  induction m with
  | zero =>
    have hdim : Divisor.dim (((0 : ℕ) : ℤ) • WeilDivisor.ofPoint P) = 1 := by
      rw [Nat.cast_zero, zero_smul]
      exact Divisor.dim_zero_of_isIntegrallyClosedIn hF hex
    refine ⟨fun _ ↦ 1, fun _ ↦ ?_, fun _ ↦ one_ne_zero, fun _ ↦ by simp, fun i j _ ↦ ?_⟩
    · change (1 : F) ∈ riemannRochSpace (((0 : ℕ) : ℤ) • WeilDivisor.ofPoint P)
      rw [Nat.cast_zero, zero_smul, one_mem_riemannRochSpace_iff]
    · have := i.isLt; have := j.isLt; ext; omega
  | succ m ih =>
    obtain ⟨u, hu_mem, hu_ne, hu_ord, hu_inj⟩ := ih
    let dm := Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P)
    let dm1 := Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P)
    have hle_div : (m : ℤ) • WeilDivisor.ofPoint P ≤
        ((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P := by
      intro Q
      change WeilDivisor.coeff ((m : ℤ) • WeilDivisor.ofPoint P) Q ≤
        WeilDivisor.coeff (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) Q
      simp only [WeilDivisor.coeff_zsmul]
      rcases eq_or_ne Q P with rfl | hne
      · rw [WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hne]; omega
    have hdim_le : dm ≤ dm1 := by
      have : Module.Finite k (riemannRochSpace (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P)) :=
        finiteDimensional_riemannRochSpace hF (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P)
      dsimp only [dm, dm1]
      rw [Divisor.dim_def, Divisor.dim_def]
      exact Submodule.finrank_mono (riemannRochSpace_mono hle_div)
    have hdim_step : dm1 ≤ dm + 1 := by
      have h1 := Divisor.dim_le_dim_add_degree_sub hF hle_div
      rw [Divisor.degree_zsmul, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP] at h1
      dsimp [dm, dm1]
      push_cast at h1 ⊢
      omega
    rcases eq_or_lt_of_le hdim_le with heq | hlt
    · have hi_lt : ∀ i : Fin dm1, i.1 < dm := fun i ↦ by have := i.isLt; omega
      refine ⟨fun i ↦ u ⟨i.1, hi_lt i⟩,
        fun i ↦ riemannRochSpace_mono hle_div (hu_mem ⟨i.1, hi_lt i⟩),
        fun i ↦ hu_ne ⟨i.1, hi_lt i⟩,
        fun i ↦ ⟨by dsimp only; have := (hu_ord ⟨i.1, hi_lt i⟩).1; omega,
          (hu_ord ⟨i.1, hi_lt i⟩).2⟩,
        fun i j hij ↦ by
          have hEq : (⟨i.1, hi_lt i⟩ : Fin dm) = ⟨j.1, hi_lt j⟩ := hu_inj hij
          exact Fin.ext (congr_arg (Fin.val : Fin dm → ℕ) hEq)⟩
    · have hdm1_eq : dm1 = dm + 1 := by omega
      have hlt' : Divisor.dim ((((m + 1) - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
          Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) := hlt
      obtain ⟨x, hx_ne, hx_ord, hx_reg⟩ :=
        Place.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt P hlt'
      have hx_mem : x ∈ riemannRochSpace (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) :=
        (mem_riemannRochSpace_zsmul_ofPoint_iff hx_ne).mpr ⟨le_of_eq hx_ord.symm, hx_reg⟩
      let u' : Fin dm1 → F := fun i ↦
        if h : i.1 < dm then u ⟨i.1, h⟩ else x
      refine ⟨u', fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only [u']; split_ifs with h
        · exact riemannRochSpace_mono hle_div (hu_mem ⟨i.1, h⟩)
        · exact hx_mem
      · dsimp only [u']; split_ifs with h
        · exact hu_ne ⟨i.1, h⟩
        · exact hx_ne
      · dsimp only [u']; split_ifs with h
        · exact ⟨by have := (hu_ord ⟨i.1, h⟩).1; omega, (hu_ord ⟨i.1, h⟩).2⟩
        · rw [hx_ord]; exact ⟨le_rfl, by omega⟩
      · dsimp only [u'] at hij
        by_cases hi : i.1 < dm <;> by_cases hj : j.1 < dm
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hEq : (⟨i.1, hi⟩ : Fin dm) = ⟨j.1, hj⟩ := hu_inj hij
          exact Fin.ext (congr_arg (Fin.val : Fin dm → ℕ) hEq)
        · simp only [hi, hj, ↓reduceDIte] at hij
          have := (hu_ord ⟨i.1, hi⟩).1; rw [hx_ord] at hij; omega
        · simp only [hi, hj, ↓reduceDIte] at hij
          have := (hu_ord ⟨j.1, hj⟩).1; rw [hx_ord] at hij; omega
        · have := i.isLt; have := j.isLt; ext; omega

/-- **Bombieri–Stepanov Upper Bound** (Stichtenoth §5.2, Theorem 5.2.3): for an algebraic
function field `F / k` over a finite field `k` with exact constant field `k` and square order
`|k| = r ^ 2` satisfying `g ^ 2 + 3 * g + 1 < r` (where `g = genus k F`), the number of
degree-one places satisfies `numPlacesDegOne k F ≤ r ^ 2 + (2 * g + 1) * r`. -/
theorem card_places_deg_one_le_bombieri {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {r : ℕ} (hcard : Fintype.card k = r ^ 2)
    (hr : genus k F ^ 2 + 3 * genus k F + 1 < r) :
    numPlacesDegOne k F ≤ r ^ 2 + (2 * genus k F + 1) * r := by
  classical
  let g := genus k F
  have hr_pos : 0 < r := by omega
  by_cases hempty : {P : Place k F | P.degree = 1} = ∅
  · unfold numPlacesDegOne; rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨P₀, hP₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  have hP₀_deg : P₀.degree = 1 := hP₀
  -- Step 1: Basis `u : Fin a → F` of `L((r - 1) P₀)` with distinct pole orders in `[-(r-1), 0]`.
  let m := r - 1
  let n := r + 2 * g
  obtain ⟨u, hu_mem, hu_ne, hu_ord, hu_inj⟩ := exists_pole_order_basis hF hex P₀ hP₀_deg m
  let a := Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P₀)
  -- Step 2: Bounds `r - g ≤ a`, `r + g + 1 ≤ dim (n P₀)`, `dim ((m*r+n) P₀) ≤ r^2 + 2g + 1`.
  have ha_ge : r - g ≤ a := by
    have h1 := Divisor.degree_add_one_sub_genus_le_dim hF ((m : ℤ) • WeilDivisor.ofPoint P₀)
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀_deg] at h1
    dsimp [a, m, g] at h1 ⊢
    omega
  have hn_ge : r + g + 1 ≤ Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P₀) := by
    have h1 := Divisor.degree_add_one_sub_genus_le_dim hF ((n : ℤ) • WeilDivisor.ofPoint P₀)
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀_deg] at h1
    dsimp [n, g] at h1 ⊢
    omega
  have hcod_le : Divisor.dim (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) ≤
      r ^ 2 + 2 * g + 1 := by
    have h1 := Divisor.dim_le_degree_posPart_add_one hF hex
      (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀)
    have hnn : (0 : Divisor k F) ≤ ((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀ := by
      intro Q
      change WeilDivisor.coeff (0 : Divisor k F) Q ≤
        WeilDivisor.coeff (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) Q
      simp only [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
      rcases eq_or_ne Q P₀ with rfl | hne
      · rw [WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hne]; omega
    rw [posPart_eq_self.mpr hnn, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀_deg] at h1
    have hmrn : m * r + n = r ^ 2 + 2 * g := by
      have hm1 : m + 1 = r := by dsimp [m]; omega
      have hn_eq : n = r + 2 * g := rfl
      nlinarith
    have h1_nat : Divisor.dim (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) ≤
        m * r + n + 1 := by
      have : (Divisor.dim (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) : ℤ) ≤
          ((m * r + n + 1 : ℕ) : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one, mul_one] using h1
      exact_mod_cast this
    omega
  -- Step 3: Build `T : (Fin a → L(n P₀)) →ₗ[k] L((m*r+n) P₀)` sending `v ↦ ∑ i, (u i)^r * v i`.
  have hterm_mem : ∀ (i : Fin a) (v : riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P₀)),
      (u i) ^ r * v.1 ∈ riemannRochSpace (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
    intro i v
    have hu_pow : (u i) ^ r ∈
        riemannRochSpace ((r : ℤ) • ((m : ℤ) • WeilDivisor.ofPoint P₀)) :=
      pow_mem_riemannRochSpace_zsmul (hu_mem i) r
    have hmul := mul_mem_riemannRochSpace_add hu_pow v.2
    have hdiv_eq : (r : ℤ) • ((m : ℤ) • WeilDivisor.ofPoint P₀) +
        (n : ℤ) • WeilDivisor.ofPoint P₀ =
        ((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀ := by
      ext Q
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
      push_cast; ring
    rwa [hdiv_eq] at hmul
  let T : (Fin a → riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P₀)) →ₗ[k]
      riemannRochSpace (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) :=
    { toFun := fun v ↦ ⟨∑ i : Fin a, (u i) ^ r * (v i).1,
        sum_mem fun i _ ↦ hterm_mem i (v i)⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by
        simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun c v ↦ Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply,
          Algebra.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring) }
  have hfin_lt : Module.finrank k
      (riemannRochSpace (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀)) <
      Module.finrank k (Fin a → riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P₀)) := by
    have := finiteDimensional_riemannRochSpace hF ((n : ℤ) • WeilDivisor.ofPoint P₀)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Divisor.dim_def, ← Divisor.dim_def]
    have hprod_ge : (r - g) * (r + g + 1) ≤ a * Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P₀) :=
      Nat.mul_le_mul ha_ge hn_ge
    have hdiff : r ^ 2 + 2 * g + 1 < (r - g) * (r + g + 1) := by
      zify [show g ≤ r by omega]
      nlinarith
    omega
  obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v, v ≠ 0 ∧ T v = 0 := by
    have hne_bot : LinearMap.ker T ≠ ⊥ := by
      intro hbot
      have := finiteDimensional_riemannRochSpace hF ((n : ℤ) • WeilDivisor.ofPoint P₀)
      have := finiteDimensional_riemannRochSpace hF (((m * r + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀)
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩
  -- Step 4: Set `w := ∑ i, u i * (v i)^r`. Show `w ≠ 0` by distinct valuations mod `r` at `P₀`.
  let w : F := ∑ i : Fin a, u i * (v i).1 ^ r
  have hw_ne : w ≠ 0 := by
    let S : Finset (Fin a) := Finset.univ.filter fun i ↦ (v i).1 ≠ 0
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hi (Subtype.ext h0)⟩⟩
    obtain ⟨i₀, hi₀_S, hi₀_min⟩ := S.exists_min_image (fun i ↦ P₀.ord (u i * (v i).1 ^ r)) hS_ne
    have hi₀_ne : (v i₀).1 ≠ 0 := (Finset.mem_filter.mp hi₀_S).2
    have hterm_ne : ∀ i ∈ S, u i * (v i).1 ^ r ≠ 0 := fun i hi ↦
      mul_ne_zero (hu_ne i) (pow_ne_zero r (Finset.mem_filter.mp hi).2)
    have hstrict : ∀ i ∈ S, i ≠ i₀ →
        P₀.ord (u i₀ * (v i₀).1 ^ r) < P₀.ord (u i * (v i).1 ^ r) := by
      intro i hi hne
      refine lt_of_le_of_ne (hi₀_min i hi) fun heq ↦ hne ?_
      rw [P₀.ord_mul (hu_ne i₀) (pow_ne_zero r hi₀_ne),
        P₀.ord_mul (hu_ne i) (pow_ne_zero r (Finset.mem_filter.mp hi).2),
        P₀.ord_pow, P₀.ord_pow] at heq
      have hdiff_dvd : (r : ℤ) ∣ (P₀.ord (u i₀) - P₀.ord (u i)) :=
        ⟨P₀.ord (v i).1 - P₀.ord (v i₀).1, by linarith⟩
      have hbd0 := hu_ord i₀
      have hbdi := hu_ord i
      have hord_eq : P₀.ord (u i₀) = P₀.ord (u i) := by
        obtain ⟨q_int, hq⟩ := hdiff_dvd
        have h1 : -((r : ℤ) - 1) ≤ P₀.ord (u i₀) - P₀.ord (u i) := by
          dsimp [m] at hbd0 hbdi; omega
        have h2 : P₀.ord (u i₀) - P₀.ord (u i) ≤ (r : ℤ) - 1 := by
          dsimp [m] at hbd0 hbdi; omega
        have hq0 : q_int = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        omega
      exact (hu_inj hord_eq).symm
    have hwS : w = ∑ i ∈ S, u i * (v i).1 ^ r := by
      dsimp only [w]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro i _ hi
      have h0 : (v i).1 = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, zero_pow hr_pos.ne', mul_zero]
    rw [hwS]
    exact P₀.sum_ne_zero_of_forall_ord_lt hi₀_S (hterm_ne i₀ hi₀_S) hstrict
  -- Step 5: `w ∈ L((m + r * n) P₀)` and `P.ord w ≥ 1` for every degree-1 place `P ≠ P₀`.
  have hw_mem : w ∈ riemannRochSpace (((m + r * n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
    refine sum_mem fun i _ ↦ ?_
    have hv_pow : (v i).1 ^ r ∈
        riemannRochSpace ((r : ℤ) • ((n : ℤ) • WeilDivisor.ofPoint P₀)) :=
      pow_mem_riemannRochSpace_zsmul (v i).2 r
    have hmul := mul_mem_riemannRochSpace_add (hu_mem i) hv_pow
    have hdiv_eq : (m : ℤ) • WeilDivisor.ofPoint P₀ +
        (r : ℤ) • ((n : ℤ) • WeilDivisor.ofPoint P₀) =
        ((m + r * n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀ := by
      ext Q
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
      push_cast; ring
    rwa [hdiv_eq] at hmul
  -- Obtain `p` prime with `CharP k p` and `r = p ^ j`, so Frobenius `x ↦ x ^ r` is additive!
  obtain ⟨p, hp_prime, j, hchar_p, hr_pow⟩ :
      ∃ (p : ℕ), Nat.Prime p ∧ ∃ j : ℕ, CharP k p ∧ r = p ^ j := by
    let p := ringChar k
    have hch : CharP k p := ringChar.charP k
    obtain ⟨s, hp, hcard_ps⟩ := FiniteField.card k p
    have hr_sq : r ^ 2 = p ^ (s : ℕ) := hcard.symm.trans hcard_ps
    have hs_even : 2 ∣ (s : ℕ) := by
      have hfac := congr_arg (fun t : ℕ ↦ t.factorization p) hr_sq
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hp.factorization_self, mul_one] at hfac
      exact ⟨r.factorization p, by linarith⟩
    obtain ⟨j, hj⟩ := hs_even
    have hr_eq : r = p ^ j := by
      have : r ^ 2 = (p ^ j) ^ 2 := by rw [hr_sq, hj, ← pow_mul, mul_comm]
      exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp this
    exact ⟨p, hp, j, hch, hr_eq⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP k p := hchar_p
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hw_ord_pos : ∀ P : Place k F, P.degree = 1 → P ≠ P₀ → 1 ≤ P.ord w := by
    intro P hP_deg hP_ne
    have hu_int : ∀ i : Fin a, u i ∈ P.integers := fun i ↦ by
      rw [P.mem_integers_iff_ord_nonneg]
      have h1 := (mem_riemannRochSpace_iff_neg_le_ord (hu_ne i)).mp (hu_mem i) P
      simpa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP_ne] using h1
    have hv_int : ∀ i : Fin a, (v i).1 ∈ P.integers := fun i ↦ by
      rcases eq_or_ne (v i).1 0 with h0 | hne
      · rw [h0]; exact zero_mem _
      · rw [P.mem_integers_iff_ord_nonneg]
        have h1 := (mem_riemannRochSpace_iff_neg_le_ord hne).mp (v i).2 P
        simpa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP_ne] using h1
    have hw_int : w ∈ P.integers := sum_mem fun i _ ↦ mul_mem (hu_int i) (pow_mem (hv_int i) r)
    let π : P.integers →+* P.ResidueField := IsLocalRing.residue P.integers
    have : CharP P.ResidueField p :=
      charP_of_injective_algebraMap (algebraMap k P.ResidueField).injective p
    have hres_q : ∀ y : P.ResidueField, y ^ (r ^ 2) = y := by
      intro y
      let e := Place.residueFieldEquivOfDegreeEqOne P hP_deg
      have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
      rw [hy, ← map_pow, ← hcard, FiniteField.pow_card]
    have hπw_pow : π ⟨w, hw_int⟩ ^ r = 0 := by
      have hw_sub : (⟨w, hw_int⟩ : P.integers) =
          ∑ i : Fin a, ⟨u i, hu_int i⟩ * ⟨(v i).1, hv_int i⟩ ^ r := Subtype.ext (by simp [w])
      rw [hw_sub, map_sum, hr_pow, finset_sum_pow_char_pow p]
      have hsum_eq : ∑ i : Fin a, (π (⟨u i, hu_int i⟩ * ⟨(v i).1, hv_int i⟩ ^ p ^ j)) ^ p ^ j =
          π ⟨∑ i : Fin a, (u i) ^ r * (v i).1,
            sum_mem fun i _ ↦ mul_mem (pow_mem (hu_int i) r) (hv_int i)⟩ := by
        rw [show (⟨∑ i : Fin a, (u i) ^ r * (v i).1, _⟩ : P.integers) =
            ∑ i : Fin a, ⟨u i, hu_int i⟩ ^ r * ⟨(v i).1, hv_int i⟩ from Subtype.ext (by simp),
          map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, mul_pow, ← pow_mul, ← hr_pow, ← pow_two, hres_q, map_mul, map_pow]
      rw [hsum_eq]
      have hker0 : ∑ i : Fin a, (u i) ^ r * (v i).1 = 0 := congr_arg Subtype.val hv_ker
      rw [show (⟨∑ i : Fin a, (u i) ^ r * (v i).1, _⟩ : P.integers) = 0 from Subtype.ext hker0,
        map_zero]
    have hπw0 : π ⟨w, hw_int⟩ = 0 := by
      by_contra hne; exact pow_ne_zero r hne hπw_pow
    have hord_pos : 0 < P.ord w := (P.residue_eq_zero_iff_ord_pos hw_ne).mp hπw0
    omega
  -- Step 6: Product formula `N₁ - 1 ≤ deg(zeros w) = deg(poles w) ≤ m + r * n = r^2 + (2g+1)r - 1`.
  let hfin := finite_places_deg_one hF
  let wU : Fˣ := Units.mk0 w hw_ne
  have hzeros_ge : ((hfin.toFinset.erase P₀).card : ℤ) ≤ Divisor.degree (Divisor.zeros hF wU) := by
    have hsum_le : (hfin.toFinset.erase P₀).sum (fun _ ↦ (1 : ℤ)) ≤
        (Divisor.zeros hF wU).support.sum (fun P ↦ (Divisor.zeros hF wU) P * (P.degree : ℤ)) := by
      have hsub : hfin.toFinset.erase P₀ ⊆ (Divisor.zeros hF wU).support := by
        intro P hP
        have hP1 : P.degree = 1 := hfin.mem_toFinset.mp (Finset.mem_erase.mp hP).2
        have hne : P ≠ P₀ := (Finset.mem_erase.mp hP).1
        have hord := hw_ord_pos P hP1 hne
        rw [Finsupp.mem_support_iff]
        change WeilDivisor.coeff (Divisor.zeros hF wU) P ≠ 0
        rw [Divisor.coeff_zeros, Units.val_mk0]
        omega
      refine le_trans (Finset.sum_le_sum fun P hP ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ ↦ ?_)
      · have hP1 : P.degree = 1 := hfin.mem_toFinset.mp (Finset.mem_erase.mp hP).2
        have hne : P ≠ P₀ := (Finset.mem_erase.mp hP).1
        have hord := hw_ord_pos P hP1 hne
        change (1 : ℤ) ≤ WeilDivisor.coeff (Divisor.zeros hF wU) P * (P.degree : ℤ)
        rw [Divisor.coeff_zeros, Units.val_mk0, hP1, Nat.cast_one, mul_one]
        omega
      · have h0 : 0 ≤ (Divisor.zeros hF wU) P := Divisor.zeros_nonneg hF wU P
        exact mul_nonneg h0 (Nat.cast_nonneg _)
    rw [Divisor.degree_eq_sum_support]
    simpa using hsum_le
  have hpoles_le : Divisor.degree (Divisor.poles hF wU) ≤ (m + r * n : ℕ) := by
    have hle : Divisor.poles hF wU ≤ ((m + r * n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀ := by
      intro P
      change WeilDivisor.coeff (Divisor.poles hF wU) P ≤
        WeilDivisor.coeff (((m + r * n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) P
      rw [Divisor.coeff_poles, Units.val_mk0, WeilDivisor.coeff_zsmul]
      have h1 := (mem_riemannRochSpace_zsmul_ofPoint_iff hw_ne).mp hw_mem
      rcases eq_or_ne P P₀ with rfl | hne
      · rw [WeilDivisor.coeff_ofPoint_self]; have := h1.1; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hne]; have := h1.2 P hne; omega
    have hdeg := Divisor.degree_le_of_le hle
    rwa [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀_deg, Nat.cast_one, mul_one] at hdeg
  have hcard_eq : numPlacesDegOne k F = (hfin.toFinset.erase P₀).card + 1 := by
    unfold numPlacesDegOne
    rw [Set.ncard_eq_toFinset_card _ hfin,
      Finset.card_erase_add_one (hfin.mem_toFinset.mpr hP₀)]
  have hdeg_eq := Divisor.degree_zeros_eq_degree_poles hF wU
  have hmn : m + r * n = r ^ 2 + (2 * g + 1) * r - 1 := by
    have hm1 : m + 1 = r := by dsimp [m]; omega
    have hn_eq : n = r + 2 * g := rfl
    zify [show 1 ≤ r ^ 2 + (2 * g + 1) * r by nlinarith]
    nlinarith
  dsimp only [g] at hmn
  omega

/-! ### 3. Constant-Field Extensions of Finite Fields and Place-Splitting Formula -/

/-- If a field `L₁` embeds over `k` into a finite-dimensional field `L₂ / k`, then
`[L₁ : k] ∣ [L₂ : k]`. -/
private lemma finrank_dvd_of_algHom {k L₁ L₂ : Type*} [Field k] [Field L₁] [Field L₂]
    [Algebra k L₁] [Algebra k L₂] [FiniteDimensional k L₂] (φ : L₁ →ₐ[k] L₂) :
    Module.finrank k L₁ ∣ Module.finrank k L₂ := by
  have hmul := Module.finrank_mul_finrank k φ.fieldRange L₂
  have heq : Module.finrank k φ.fieldRange = Module.finrank k L₁ :=
    φ.equivFieldRange.toLinearEquiv.finrank_eq.symm
  rw [heq] at hmul
  exact ⟨Module.finrank φ.fieldRange L₂, hmul.symm⟩

/-- Degree of `(X ^ (q ^ m) - X).map (algebraMap k k')` for `2 ≤ q` and `1 ≤ m`. -/
private lemma natDegree_map_X_pow_sub_X {k k' : Type*} [Field k] [Field k'] [Algebra k k']
    {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ((Polynomial.X ^ (q ^ m) - Polynomial.X : Polynomial k).map (algebraMap k k')).natDegree =
      q ^ m := by
  have hgt : 1 < q ^ m := one_lt_pow₀ (by omega) (by omega)
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
  rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact hgt),
    Polynomial.natDegree_X_pow]

/-- Embedding of any finite field extension of degree dividing `m` into a finite field of order
`q ^ m`. -/
theorem exists_algHom_of_finrank_dvd {k L k' : Type*} [Field k] [Fintype k]
    [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field k'] [Fintype k'] [Algebra k k'] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card k' = Fintype.card k ^ m) (hdvd : Module.finrank k L ∣ m) :
    Nonempty (L →ₐ[k] k') := by
  classical
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have : Finite L := Module.finite_of_finite k
  let : Fintype L := Fintype.ofFinite L
  have hcard_L : Fintype.card L = q ^ Module.finrank k L :=
    Module.card_eq_pow_finrank (K := k) (V := L)
  let f : Polynomial k := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hdeg_f : (f.map (algebraMap k k')).natDegree = q ^ m :=
    natDegree_map_X_pow_sub_X hq2 hm
  have hf_map_ne : f.map (algebraMap k k') ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_f
    have : 0 < q ^ m := pow_pos (by omega) m; omega
  have hspl : (f.map (algebraMap k k')).Splits := by
    rw [Polynomial.splits_iff_card_roots, hdeg_f]
    apply le_antisymm (hdeg_f ▸ Polynomial.card_roots' _)
    have hsub : (Finset.univ : Finset k') ⊆ (f.map (algebraMap k k')).roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_map_ne]
      simp only [f, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rw [show q ^ m = Fintype.card k' from hcard.symm, FiniteField.pow_card]
    calc q ^ m = Fintype.card k' := hcard.symm
      _ = (Finset.univ : Finset k').card := (Finset.card_univ).symm
      _ ≤ (f.map (algebraMap k k')).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (f.map (algebraMap k k')).roots.card := Multiset.toFinset_card_le _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k L
  let μ := minpoly k α
  have hμ_dvd : μ ∣ f := by
    refine minpoly.dvd k α ?_
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_mul]
    clear * - hcard_L
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, ih, ← hcard_L, FiniteField.pow_card]
  have hμ_spl : (μ.map (algebraMap k k')).Splits :=
    hspl.of_dvd hf_map_ne (Polynomial.map_dvd (algebraMap k k') hμ_dvd)
  have hμ_deg : 0 < (μ.map (algebraMap k k')).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k k').injective]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  obtain ⟨β, hβ⟩ := hμ_spl.exists_eval_eq_zero (ne_of_gt (by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hμ_deg; omega)]
    exact_mod_cast hμ_deg))
  have hβ_aeval : Polynomial.aeval β μ = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := k) α)
  have hpb_min : minpoly k pb.gen = μ := by
    have h1 := minpoly.algHom_eq (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {α}) L)
      (algebraMap (IntermediateField.adjoin k {α}) L).injective pb.gen
    have h2 : (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {α}) L) pb.gen = α :=
      congr_arg Subtype.val
        (IntermediateField.adjoin.powerBasis_gen (Algebra.IsIntegral.isIntegral (R := k) α))
    rw [h2] at h1
    exact h1.symm
  let φ_adjoin : IntermediateField.adjoin k {α} →ₐ[k] k' :=
    pb.lift β (by rw [hpb_min]; exact hβ_aeval)
  let e_top : L ≃ₐ[k] IntermediateField.adjoin k {α} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)
  exact ⟨φ_adjoin.comp e_top.toAlgHom⟩

/-- General constant-extension place-splitting formula: for ANY finite extension `k' / k` of finite
fields with `Fintype.card k' = (Fintype.card k) ^ m` (`1 ≤ m`) and `constantCompositum F k' F' = ⊤`
with `hex : IsIntegrallyClosedIn k F`, we have `numPlacesDegOne k' F' = placeTraceSum k F hF m`. -/
theorem numPlacesDegOne_eq_placeTraceSum_of_constantCompositum {k k' F F' : Type*}
    [Field k] [Fintype k] [Field k'] [Fintype k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card k' = Fintype.card k ^ m) :
    numPlacesDegOne k' F' = placeTraceSum k F hF m := by
  classical
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have : FiniteDimensional k k' := Module.Finite.of_finite
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  have : Algebra.IsSeparable k k' := inferInstance
  have hfinrank_k' : Module.finrank k k' = m := by
    have h1 := Module.card_eq_pow_finrank (K := k) (V := k')
    rw [hcard] at h1
    exact Nat.pow_right_injective hq2 h1.symm
  let f : Polynomial k := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hdeg_f : (f.map (algebraMap k k')).natDegree = q ^ m :=
    natDegree_map_X_pow_sub_X hq2 hm
  have hf_map_ne : f.map (algebraMap k k') ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_f
    have : 0 < q ^ m := pow_pos (by omega) m; omega
  have hspl : (f.map (algebraMap k k')).Splits := by
    rw [Polynomial.splits_iff_card_roots, hdeg_f]
    apply le_antisymm (hdeg_f ▸ Polynomial.card_roots' _)
    have hsub : (Finset.univ : Finset k') ⊆ (f.map (algebraMap k k')).roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_map_ne]
      simp only [f, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rw [show q ^ m = Fintype.card k' from hcard.symm, FiniteField.pow_card]
    calc q ^ m = Fintype.card k' := hcard.symm
      _ = (Finset.univ : Finset k').card := (Finset.card_univ).symm
      _ ≤ (f.map (algebraMap k k')).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (f.map (algebraMap k k')).roots.card := Multiset.toFinset_card_le _
  have hsf : Polynomial.IsSplittingField k k' f :=
    { splits' := hspl
      adjoin_rootSet' := by
        rw [eq_top_iff]
        intro x _
        apply Algebra.subset_adjoin
        rw [Polynomial.mem_rootSet_of_ne (by
          intro h0; exact hf_map_ne (by rw [h0, Polynomial.map_zero]))]
        simp only [f, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
        rw [show q ^ m = Fintype.card k' from hcard.symm, FiniteField.pow_card] }
  have : Normal k k' := Normal.of_isSplittingField f
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  unfold numPlacesDegOne placeTraceSum
  have hfin1 := finite_places_deg_one hF'
  rw [Set.ncard_eq_toFinset_card _ hfin1]
  let S := (Place.finite_setOf_degree_le hF m).toFinset.filter fun P : Place k F ↦ P.degree ∣ m
  have hmap_in : ∀ P' ∈ hfin1.toFinset, P'.restrict k F ∈ S := by
    intro P' hP'
    have hP'1 : P'.degree = 1 := hfin1.mem_toFinset.mp hP'
    let P := P'.restrict k F
    let e := Place.residueFieldEquivOfDegreeEqOne P' hP'1
    let φ : P.ResidueField →ₐ[k] k' :=
      { toRingHom := e.symm.toRingHom.comp (algebraMap P.ResidueField P'.ResidueField)
        commutes' := fun c ↦ by
          change e.symm (algebraMap P.ResidueField P'.ResidueField
            (algebraMap k P.ResidueField c)) = algebraMap k k' c
          rw [Place.algebraMap_residueField_algebraMap,
            ← Place.residueFieldEquivOfDegreeEqOne_apply P' hP'1]
          exact e.symm_apply_apply _ }
    have hdvd : P.degree ∣ m := by
      rw [Place.degree_eq_finrank, ← hfinrank_k']
      exact finrank_dvd_of_algHom φ
    exact Finset.mem_filter.mpr
      ⟨(Place.finite_setOf_degree_le hF m).mem_toFinset.mpr (Nat.le_of_dvd (by omega) hdvd), hdvd⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap_in]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hdvd : P.degree ∣ m := (Finset.mem_filter.mp hP).2
  have : FiniteDimensional k P.ResidueField := Place.finiteDimensional_residueField P hF
  obtain ⟨φ⟩ := exists_algHom_of_finrank_dvd (k := k) (L := P.ResidueField) (k' := k') hm hcard
    (by rwa [← Place.degree_eq_finrank])
  have hfib_eq : hfin1.toFinset.filter (fun P' ↦ P'.restrict k F = P) =
      (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P).toFinset := by
    ext P'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨Place.degree_eq_one_of_constantCompositum_eq_top hF hex hcomp P' (by rw [h]; exact φ), h⟩⟩
  rw [hfib_eq, ← Set.ncard_eq_toFinset_card _
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P)]
  exact Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top hF hex hcomp P φ

/-- Existence of a degree-`m` constant field extension `F' = F · k'` inside `AlgebraicClosure F`
over a finite field `k` with `IsIntegrallyClosedIn k F`, preserving exactness of constants and
genus, with `Nat.card k' = (Fintype.card k) ^ m` and `N₁(F' / k') = placeTraceSum k F hF m`. -/
theorem exists_constExt_card_eq_pow {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      FiniteDimensional k k' ∧ Normal k k' ∧
      constantCompositum F k' F' = ⊤ ∧
      IsIntegrallyClosedIn k' F' ∧
      genus k' F' = genus k F ∧
      Nat.card k' = (Fintype.card k) ^ m ∧
      numPlacesDegOne k' F' = placeTraceSum k F hF m := by
  classical
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let f : Polynomial k := Polynomial.X ^ (q ^ m) - Polynomial.X
  obtain ⟨F', k', hfd, hnorm, hspl, hsf, hcomp⟩ :=
    exists_finiteDimensional_normal_splits_constantCompositum_eq_top (F := F) f
  have : FiniteDimensional k k' := hfd
  have : Normal k k' := hnorm
  have : Algebra.IsSeparable k k' := inferInstance
  have : Finite k' := Module.finite_of_finite k
  let : Fintype k' := Fintype.ofFinite k'
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hex' : IsIntegrallyClosedIn k' F' := hex.of_constantCompositum_eq_top hcomp
  have hgen : genus k' F' = genus k F :=
    genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp
  -- `k'` is a splitting field of `X ^ (q ^ m) - X` over `k`, so `|k'| = q ^ m`.
  let p := ringChar k
  have hch_k : CharP k p := ringChar.charP k
  obtain ⟨s, hp, hps⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hch_k
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  have hpow_k : ∀ (t : ℕ) (c : k), c ^ (q ^ t) = c := by
    intro t c
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have hcard_k' : Fintype.card k' = q ^ m := by
    have hq_pos : 0 < q ^ m := pow_pos (by omega) m
    have hsep_f' : (f.map (algebraMap k k')).Separable := by
      change IsCoprime (f.map (algebraMap k k')) (f.map (algebraMap k k')).derivative
      have hder : (f.map (algebraMap k k')).derivative = -1 := by
        simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
        have hq_k : ((q : ℕ) : k) = 0 := by
          rw [show q = p ^ (s : ℕ) from hps, Nat.cast_pow, ringChar.Nat.cast_ringChar,
            zero_pow s.pos.ne']
        have hq0 : ((q ^ m : ℕ) : k') = 0 := by
          rw [Nat.cast_pow, ← map_natCast (algebraMap k k') q, hq_k, map_zero,
            zero_pow (by omega)]
        rw [hq0, map_zero, zero_mul, zero_sub]
      rw [hder]
      exact ⟨0, -1, by ring⟩
    have hdeg_f : (f.map (algebraMap k k')).natDegree = q ^ m :=
      natDegree_map_X_pow_sub_X hq2 hm
    have hroots_card : (f.map (algebraMap k k')).roots.toFinset.card = q ^ m := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_f'),
        Polynomial.splits_iff_card_roots.mp hspl, hdeg_f]
    -- The set `{x : k' | x ^ (q ^ m) = x}` is a `k`-subfield containing `rootSet f k'`, hence `⊤`.
    let Rsub : Subfield k' :=
      { carrier := {x : k' | x ^ (q ^ m) = x}
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) ^ (q ^ m) = a * b
          rw [mul_pow, ha, hb]
        one_mem' := one_pow _
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) ^ (q ^ m) = a + b
          have hqm : q ^ m = p ^ ((s : ℕ) * m) := by rw [show q = p ^ (s : ℕ) from hps, ← pow_mul]
          rw [hqm, add_pow_char_pow, ← hqm, ha, hb]
        zero_mem' := zero_pow hq_pos.ne'
        neg_mem' := fun {a} ha ↦ by
          change (-a) ^ (q ^ m) = -a
          have hqm : q ^ m = p ^ ((s : ℕ) * m) := by rw [show q = p ^ (s : ℕ) from hps, ← pow_mul]
          have h1 : (a + -a) ^ (q ^ m) = 0 := by rw [add_neg_cancel, zero_pow hq_pos.ne']
          rw [hqm, add_pow_char_pow, ← hqm, ha] at h1
          exact eq_neg_of_add_eq_zero_right h1
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ ^ (q ^ m) = a⁻¹
          rw [inv_pow, ha] }
    have htop_eq : Algebra.adjoin k (f.rootSet k') = ⊤ := hsf.adjoin_rootSet
    have hadj_le : (Algebra.adjoin k (f.rootSet k') : Set k') ⊆ (Rsub : Set k') := by
      intro x hx
      have hR_alg : ∀ c : k, algebraMap k k' c ∈ Rsub := fun c ↦ by
        change (algebraMap k k' c) ^ (q ^ m) = algebraMap k k' c
        rw [← map_pow, hpow_k m c]
      let Ralg : Subalgebra k k' := { Rsub.toSubring with algebraMap_mem' := hR_alg }
      have hsub_le : Algebra.adjoin k (f.rootSet k') ≤ Ralg := by
        refine Algebra.adjoin_le fun y hy ↦ ?_
        rw [Polynomial.mem_rootSet_of_ne (by
          intro h0; have := congr_arg (Polynomial.map (algebraMap k k')) h0
          rw [Polynomial.map_zero] at this
          rw [this, Polynomial.natDegree_zero] at hdeg_f; omega)] at hy
        simpa [Ralg, Rsub, f, sub_eq_zero] using hy
      exact hsub_le hx
    have hroots_univ : (f.map (algebraMap k k')).roots.toFinset = Finset.univ := by
      ext x
      simp only [Multiset.mem_toFinset, Finset.mem_univ, iff_true]
      rw [Polynomial.mem_roots (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_f; omega)]
      have hx_top : x ∈ (Algebra.adjoin k (f.rootSet k') : Set k') := by rw [htop_eq]; trivial
      have hx_R : x ^ (q ^ m) = x := hadj_le hx_top
      simpa [f, sub_eq_zero] using hx_R
    rw [← Finset.card_univ, ← hroots_univ, hroots_card]
  -- Step 4: Splitting formula `numPlacesDegOne k' F' = placeTraceSum k F hF m`.
  have hsplit_eq : numPlacesDegOne k' F' = placeTraceSum k F hF m :=
    numPlacesDegOne_eq_placeTraceSum_of_constantCompositum hF hex hcomp hm hcard_k'
  exact ⟨F', k', hfd, hnorm, hcomp, hex', hgen, by simpa [Nat.card_eq_fintype_card] using hcard_k',
    hsplit_eq⟩

/-- **Bombieri Upper Bound on Trace Sums**: for any finite field `k` of cardinality `q`, any
function field `F / k` with exact constant field `k`, and any `m ≥ 1` with
`genus k F ^ 2 + 3 * genus k F + 1 < q ^ m`, we have
`placeTraceSum k F hF (2 * m) ≤ q ^ (2 * m) + (2 * genus k F + 1) * q ^ m`. -/
theorem placeTraceSum_two_mul_le_bombieri {k F : Type*} [Field k] [Fintype k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {m : ℕ} (hm : 1 ≤ m) (hrm : genus k F ^ 2 + 3 * genus k F + 1 < Fintype.card k ^ m) :
    placeTraceSum k F hF (2 * m) ≤
      Fintype.card k ^ (2 * m) + (2 * genus k F + 1) * Fintype.card k ^ m := by
  obtain ⟨F', k', hfd, _, hcomp, hex', hgen, hcard, htrace⟩ :=
    exists_constExt_card_eq_pow hF hex (m := 2 * m) (by omega)
  have : FiniteDimensional k k' := hfd
  have : Finite k' := Module.finite_of_finite k
  let : Fintype k' := Fintype.ofFinite k'
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hcard' : Fintype.card k' = (Fintype.card k ^ m) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hcard, ← pow_mul, mul_comm]
  have hbomb := card_places_deg_one_le_bombieri hF' hex' hcard' (hgen.symm ▸ hrm)
  rw [htrace, hgen, ← pow_mul, mul_comm m 2] at hbomb
  exact hbomb

end Papers.arxiv_2402_11915
