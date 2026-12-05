module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.CubicGauss

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Bombieri–Weil Prime Bound and $p$-adic Reduction Steps for Hua's Cubic Sum

This module proves the Bombieri–Weil prime bound $\|U(p, c, b)\| \le 2\sqrt{p}$ for $p \nmid c$ via
Artin–Schreier rational-function-field exponential sum estimates, together with the quadratic Gauss
sum bound over $\mathbb{F}_p$, Hensel root-count bounds for quadratic congruences modulo $p^k$,
$p$-adic stationary-phase and $p^3$-shift reductions for $U(p^r, c, b)$, and the prime-power
multiplicative induction combinator used in Sections 4 and 5 of Jörg Brüdern and Simon L. Rydin
Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_huaCubicSum_prime_le`: Bombieri–Weil prime bound
  $\|U(p, c, b)\| \le 2\sqrt{p}$ for $p$ prime and $p \nmid c$.
- `Papers.«arxiv-2409.16795».norm_sum_range_stdExp_quad_le`: quadratic Gauss sum bound over
  $\mathbb{Z}/p\mathbb{Z}$ for odd primes $p$.
- `Papers.«arxiv-2409.16795».card_roots_quad_mod_prime_pow`,
  `Papers.«arxiv-2409.16795».card_roots_quad_mod_two_pow`: Hensel root-count bounds for
  $A y^2 + B \equiv 0 \pmod{p^k}$.
- `Papers.«arxiv-2409.16795».huaCubicSum_step_linear`,
  `Papers.«arxiv-2409.16795».huaCubicSum_step_quad`,
  `Papers.«arxiv-2409.16795».huaCubicSum_three_pow_shift_three`,
  `Papers.«arxiv-2409.16795».huaCubicSum_prime_pow_step_one_dvd`,
  `Papers.«arxiv-2409.16795».huaCubicSum_prime_pow_shift_three`: $p$-adic reduction and $p^3$-shift
  identities for $U(p^r, c, b)$.
- `Papers.«arxiv-2409.16795».prod_prime_pow_le_of_mul`: prime-power induction principle for
  quasi-multiplicative arithmetic bounds.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{Huasum}`, `\eqref{H1}`,
  `\eqref{332}`, `\eqref{338}`, lines 552–589, 740–784): `norm_huaCubicSum_prime_le` (Vaughan
  `\cite[Lemma 4.3]{hlm}`), $p$-adic Hensel / stationary-phase reductions (Hooley
  `\cite[eqn. (43)]{Hacta}`, Vaughan `\cite[Lemmata 4.4–4.5]{hlm}`), and prime-power induction.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset

/-! ### Bombieri–Weil prime bound and quadratic Gauss sum over $\mathbb{F}_p$ -/

/-- For a prime $p$ and integers $c, b$ with $p \nmid c$,
$\|U(p, c, b)\| \le 2\sqrt{p}$. -/
theorem norm_huaCubicSum_prime_le {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) (b : ℤ) :
    ‖huaCubicSum p c b‖ ≤ 2 * Real.sqrt p := by
  by_cases hp3 : p = 3
  · subst hp3
    calc ‖huaCubicSum 3 c b‖ ≤ (3 : ℝ) := norm_huaCubicSum_le 3 c b
      _ ≤ 2 * Real.sqrt 3 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  · classical
    have : Fact p.Prime := ⟨hp⟩
    have hp_ndvd3 : ¬ p ∣ 3 := fun hdvd ↦
      hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
    rw [huaCubicSum_eq_sum_zmod]; let k := ZMod p; let K := RatFunc k
    have hc_mod : (c : k) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let x : K := algebraMap k K (c : k) * RatFunc.X ^ 3 + algebraMap k K (b : k) * RatFunc.X
    let Pinf : TauCeti.Place.{0, 0} k K := TauCeti.Place.infty k
    let S : Finset (TauCeti.Place.{0, 0} k K) := {Pinf}
    let m : TauCeti.Place.{0, 0} k K → ℕ := fun _ ↦ 3
    have hK : TauCeti.IsFunctionField k K := TauCeti.IsFunctionField.ratFunc k
    have hX_ne : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
    have hord : ∀ P ∈ S, P.ord x = -(m P : ℤ) := by
      intro P hP; rw [Finset.mem_singleton.mp hP]; dsimp only [m, x]
      let u : K := algebraMap k K (c : k) + algebraMap k K (b : k) * (RatFunc.X : K)⁻¹ ^ 2
      have hx_fac : algebraMap k K (c : k) * RatFunc.X ^ 3 + algebraMap k K (b : k) * RatFunc.X =
          RatFunc.X ^ 3 * u := by dsimp only [u]; field_simp
      have hXinv_mem : (RatFunc.X : K)⁻¹ ∈ Pinf.integers := by
        rw [Pinf.mem_integers_iff_ord_nonneg, Pinf.ord_inv, TauCeti.Place.ord_infty,
          RatFunc.intDegree_X]; norm_num
      have hu_mem : u ∈ Pinf.integers := add_mem (Pinf.algebraMap_mem_integers _)
        (mul_mem (Pinf.algebraMap_mem_integers _) (pow_mem hXinv_mem 2))
      have hXinv_ne : ((⟨(RatFunc.X : K)⁻¹, hXinv_mem⟩ : Pinf.integers) : K) ≠ 0 :=
        inv_ne_zero hX_ne
      have hresXinv : IsLocalRing.residue Pinf.integers ⟨(RatFunc.X : K)⁻¹, hXinv_mem⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, Pinf.mem_maximalIdeal_iff_ord_pos hXinv_ne,
          Pinf.ord_inv, TauCeti.Place.ord_infty, RatFunc.intDegree_X]; norm_num
      have hu_unit : IsUnit (⟨u, hu_mem⟩ : Pinf.integers) := by
        rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
        have heq : (⟨u, hu_mem⟩ : Pinf.integers) =
            ⟨algebraMap k K (c : k), Pinf.algebraMap_mem_integers _⟩ +
            ⟨algebraMap k K (b : k), Pinf.algebraMap_mem_integers _⟩ *
            ⟨(RatFunc.X : K)⁻¹, hXinv_mem⟩ ^ 2 := Subtype.ext rfl
        rw [heq, map_add, map_mul, map_pow, hresXinv, zero_pow two_ne_zero, mul_zero, add_zero]
        exact (map_ne_zero (algebraMap k Pinf.ResidueField)).mpr hc_mod
      have hu_ne : u ≠ 0 := fun h0 ↦ (IsUnit.ne_zero hu_unit) (Subtype.ext h0)
      have hu_ord : Pinf.ord u = 0 := by
        rcases hu_unit with ⟨v, hv⟩
        have h1 : 0 ≤ Pinf.ord (v.1 : K) := Pinf.mem_integers_iff_ord_nonneg.mp v.1.2
        have h2 : 0 ≤ Pinf.ord (v.2 : K) := Pinf.mem_integers_iff_ord_nonneg.mp v.2.2
        have hv1_ne : (v.1 : K) ≠ 0 := fun h ↦ v.ne_zero (Subtype.ext h)
        have hv2_ne : (v.2 : K) ≠ 0 := fun h ↦ (Units.ne_zero v⁻¹) (Subtype.ext h)
        have hmul : Pinf.ord ((v.1 : K) * (v.2 : K)) = 0 := by
          rw [show (v.1 : K) * (v.2 : K) = 1 from congrArg Subtype.val v.val_inv, Pinf.ord_one]
        rw [Pinf.ord_mul hv1_ne hv2_ne] at hmul
        have hv1 : (v.1 : K) = u := congrArg Subtype.val hv
        rw [hv1] at h1 hmul
        exact le_antisymm (by rw [← hmul]; exact le_add_of_nonneg_right h2) h1
      rw [hx_fac, Pinf.ord_mul (pow_ne_zero 3 hX_ne) hu_ne, Pinf.ord_pow,
        TauCeti.Place.ord_infty, RatFunc.intDegree_X, hu_ord]; ring
    have hreg : ∀ P : TauCeti.Place.{0, 0} k K, P ∉ S → x ∈ P.integers := fun P hPS ↦ by
      have hX : (RatFunc.X : K) ∈ P.integers := by_contra fun hnot ↦
        hPS (Finset.mem_singleton.mpr
          ((TauCeti.Place.X_notMem_integers_iff_eq_infty (k := k)).mp hnot))
      exact add_mem (mul_mem (P.algebraMap_mem_integers _) (pow_mem hX 3))
        (mul_mem (P.algebraMap_mem_integers _) hX)
    have hψ : (ZMod.stdAddChar : AddChar k ℂ) ≠ 1 := fun h1 ↦
      (ZMod.isPrimitive_stdAddChar p) (one_ne_zero (α := k)) (by ext a; simp [h1])
    have hbw := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hK
      TauCeti.isIntegrallyClosedIn_ratFunc S m ⟨Pinf, Finset.mem_singleton_self _⟩
      hord (fun _ _ ↦ hp_ndvd3) hreg hψ
    rw [TauCeti.genus_ratFunc, Finset.sum_singleton, TauCeti.Place.degree_infty] at hbw
    have htrX : ∀ z : k, ExponentialSum.placeFieldTraceEval
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C z)) RatFunc.X = z :=
      fun z ↦ ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one (by simp)
        (TauCeti.Place.X_mem_integers_adicOfIrreducible _) z
        (TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C z)
    have hsum_eq :
        (∑ P ∈ (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
          (ZMod.stdAddChar (ExponentialSum.placeFieldTraceEval P x) : ℂ)) =
        ∑ z : k, ZMod.stdAddChar ((c : k) * z ^ 3 + (b : k) * z) := by
      refine Finset.sum_nbij' (fun P ↦ ExponentialSum.placeFieldTraceEval P RatFunc.X)
        (fun z ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C z))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun z _ ↦ Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
          (by change (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C z)).degree = 1
              simp),
          fun hmem ↦ TauCeti.Place.adicOfIrreducible_ne_infty _ (Finset.mem_singleton.mp hmem)⟩)
        (fun P hP ↦ by
          have hP' := Finset.mem_filter.mp hP
          rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
            ((Set.Finite.mem_toFinset _).mp hP'.1) with rfl | ⟨z, rfl⟩
          · exact (hP'.2 (Finset.mem_singleton_self _)).elim
          · rw [htrX z])
        (fun z _ ↦ htrX z)
        (fun P hP ↦ by
          have hP' := Finset.mem_filter.mp hP
          rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
            ((Set.Finite.mem_toFinset _).mp hP'.1) with rfl | ⟨z, rfl⟩
          · exact (hP'.2 (Finset.mem_singleton_self _)).elim
          · set Pz := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C z)
            have hX := TauCeti.Place.X_mem_integers_adicOfIrreducible
              (Polynomial.irreducible_X_sub_C z)
            have hx_mem := hreg Pz hP'.2
            have htrx : ExponentialSum.placeFieldTraceEval Pz x =
                (c : k) * z ^ 3 + (b : k) * z := by
              refine ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one
                (by change (TauCeti.Place.adicOfIrreducible
                  (Polynomial.irreducible_X_sub_C z)).degree = 1; simp) hx_mem _ ?_
              have heq : (⟨x, hx_mem⟩ : Pz.integers) =
                  ⟨algebraMap k K (c : k), Pz.algebraMap_mem_integers _⟩ * ⟨RatFunc.X, hX⟩ ^ 3 +
                  ⟨algebraMap k K (b : k), Pz.algebraMap_mem_integers _⟩ * ⟨RatFunc.X, hX⟩ :=
                Subtype.ext rfl
              rw [heq, map_add, map_mul, map_mul, map_pow]
              change algebraMap k Pz.ResidueField (c : k) *
                IsLocalRing.residue Pz.integers ⟨RatFunc.X, hX⟩ ^ 3 +
                algebraMap k Pz.ResidueField (b : k) *
                IsLocalRing.residue Pz.integers ⟨RatFunc.X, hX⟩ = _
              rw [TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C z,
                ← map_pow, ← map_mul, ← map_mul, ← map_add]
            rw [htrx, htrX z])
    have hzmod_char : ∀ z : k,
        stdExp (((c : ℝ) * (z.val : ℝ) ^ 3 + (b : ℝ) * (z.val : ℝ)) / p) =
          (ZMod.stdAddChar ((c : k) * z ^ 3 + (b : k) * z) : ℂ) := fun z ↦ by
      rw [show (((c : ℝ) * (z.val : ℝ) ^ 3 + (b : ℝ) * (z.val : ℝ)) / p) =
            (((c * (z.val : ℤ) ^ 3 + b * (z.val : ℤ) : ℤ) : ℝ) / p) by push_cast; ring,
          stdExp_div_eq_stdAddChar]
      congr 1; push_cast; simp
    simp_rw [hzmod_char]; rw [← hsum_eq]
    calc ‖∑ P ∈ (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
            (ZMod.stdAddChar (ExponentialSum.placeFieldTraceEval P x) : ℂ)‖
        ≤ ((2 * (0 : ℤ) - 2 + ((3 : ℤ) + 1) * 1 : ℤ) : ℝ) * Real.sqrt (Nat.card k) := hbw
      _ = 2 * Real.sqrt p := by simp [k]

private lemma star_stdAddChar {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    star (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  have h1 : (ZMod.stdAddChar x : ℂ) * (ZMod.stdAddChar (-x) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : (ZMod.stdAddChar x : ℂ) * star (ZMod.stdAddChar x : ℂ) = 1 := by
    change (ZMod.stdAddChar x : ℂ) * starRingEnd ℂ (ZMod.stdAddChar x : ℂ) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]; norm_num
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma norm_quad_gauss_sum_le {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : p ≠ 2)
    (A B : ZMod p) (hA : A ≠ 0) :
    ‖∑ u : ZMod p, (ZMod.stdAddChar (A * u ^ 2 + B * u) : ℂ)‖ ≤ Real.sqrt p := by
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (by rw [← ZMod.natCast_eq_zero_iff]; simpa using h2))
  have hsq : (‖∑ u : ZMod p, (ZMod.stdAddChar (A * u ^ 2 + B * u) : ℂ)‖ ^ 2 : ℂ) = (p : ℂ) := by
    rw [norm_sq_eq_mul_star, star_sum, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.univ_product_univ, Fintype.sum_prod_type, Finset.sum_comm]
    have hshift_v : ∀ v : ZMod p,
        (∑ u : ZMod p, (ZMod.stdAddChar (A * u ^ 2 + B * u) : ℂ) *
            star (ZMod.stdAddChar (A * v ^ 2 + B * v) : ℂ)) =
        ∑ k : ZMod p, (ZMod.stdAddChar (A * (k + v) ^ 2 + B * (k + v)) : ℂ) *
            star (ZMod.stdAddChar (A * v ^ 2 + B * v) : ℂ) := fun v ↦
      (Equiv.sum_comp (Equiv.addRight v) _).symm
    simp_rw [hshift_v]; rw [Finset.sum_comm]
    have hsplit : ∀ k : ZMod p,
        (∑ v : ZMod p, (ZMod.stdAddChar (A * (k + v) ^ 2 + B * (k + v)) : ℂ) *
            star (ZMod.stdAddChar (A * v ^ 2 + B * v) : ℂ)) =
        (ZMod.stdAddChar (A * k ^ 2 + B * k) : ℂ) *
          ∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * v) : ℂ) := fun k ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [hsplit]
    have horth : ∀ k : ZMod p, (ZMod.stdAddChar (A * k ^ 2 + B * k) : ℂ) *
        (∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * v) : ℂ)) =
        if k = 0 then (p : ℂ) else 0 := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp [ZMod.card]
      · have hne : 2 * A * k ≠ 0 := mul_ne_zero (mul_ne_zero h2_ne hA) hk0
        have hsum0 : ∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * v) : ℂ) = 0 := by
          have hshift : (∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * v) : ℂ)) =
              ∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * (v + 1)) : ℂ) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
              (fun v : ZMod p ↦ (ZMod.stdAddChar ((2 * A * k) * v) : ℂ))).symm
          have hfac : ∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * (v + 1)) : ℂ) =
              (ZMod.stdAddChar (2 * A * k) : ℂ) *
                ∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * v) : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [mul_add, mul_one, AddChar.map_add_eq_mul, mul_comm]
          rw [hfac] at hshift
          have h1 : (ZMod.stdAddChar (2 * A * k) : ℂ) ≠ 1 := fun h1 ↦
            (ZMod.isPrimitive_stdAddChar p hne) (by
              ext a; rw [AddChar.mulShift_apply, ← ZMod.natCast_zmod_val a, mul_comm,
                ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]; simp [h1])
          exact (mul_eq_zero.mp (by linear_combination hshift :
            (1 - (ZMod.stdAddChar (2 * A * k) : ℂ)) *
              ∑ v : ZMod p, (ZMod.stdAddChar ((2 * A * k) * v) : ℂ) = 0)).resolve_left
            (sub_ne_zero.mpr h1.symm)
        simp [hk0, hsum0]
    simp [horth]
  have hsqR : ‖∑ u : ZMod p, (ZMod.stdAddChar (A * u ^ 2 + B * u) : ℂ)‖ ^ 2 = (p : ℝ) :=
    Complex.ofReal_injective (by simpa using hsq)
  rw [← Real.sqrt_sq (norm_nonneg _), hsqR]

/-- Complete quadratic Gauss sum bound over `Finset.range p`: for an odd prime $p$ and integers
$A, B$ with $p \nmid A$, $\left\|\sum_{u=0}^{p-1} e((A u^2 + B u)/p)\right\| \le \sqrt{p}$. -/
theorem norm_sum_range_stdExp_quad_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A : ℤ} (hA : ¬ ((p : ℤ) ∣ A)) (B : ℤ) :
    ‖∑ u ∈ Finset.range p, stdExp (((A * (u : ℤ) ^ 2 + B * (u : ℤ) : ℤ) : ℝ) / p)‖ ≤
      Real.sqrt p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hA_ne : (A : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzmod_eq : ∑ u ∈ Finset.range p,
      stdExp (((A * (u : ℤ) ^ 2 + B * (u : ℤ) : ℤ) : ℝ) / p) =
      ∑ u : ZMod p, (ZMod.stdAddChar ((A : ZMod p) * u ^ 2 + (B : ZMod p) * u) : ℂ) := by
    refine Finset.sum_nbij' (fun u : ℕ ↦ (u : ZMod p)) ZMod.val
      (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ Finset.mem_range.mpr u.val_lt)
      (fun u hu ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hu))
      (fun u _ ↦ ZMod.natCast_zmod_val u) fun u _ ↦ ?_
    rw [stdExp_div_eq_stdAddChar]; congr 2; push_cast; ring
  rw [hzmod_eq]
  exact norm_quad_gauss_sum_le hp hp2 (A : ZMod p) (B : ZMod p) hA_ne

/-! ### Hensel quadratic congruence root counts and $p$-adic reduction steps -/

/-- For an odd prime $p$, $k \ge 1$, and $p \nmid A$, $p \nmid B$, the congruence
$A y^2 + B \equiv 0 \pmod{p^k}$ has at most $2$ solutions in $[1, p^k]$. -/
theorem card_roots_quad_mod_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A B : ℤ} (hA : ¬ ((p : ℤ) ∣ A)) (hB : ¬ ((p : ℤ) ∣ B)) :
    ∀ k : ℕ, 1 ≤ k →
      ((Finset.Icc (1 : ℕ) (p ^ k)).filter
        (fun y : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ A * (y : ℤ) ^ 2 + B)).card ≤ 2
  | 0, hk => by omega
  | 1, _ => by
    have : Fact p.Prime := ⟨hp⟩; rw [pow_one]
    let f : Polynomial (ZMod p) :=
      Polynomial.C (A : ZMod p) * Polynomial.X ^ 2 + Polynomial.C (B : ZMod p)
    have hA_ne : (A : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 2) h0
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
        Polynomial.coeff_C, OfNat.ofNat_ne_zero, add_zero] at this
      exact hA_ne this
    calc ((Finset.Icc (1 : ℕ) p).filter (fun y : ℕ ↦ (p : ℤ) ∣ A * (y : ℤ) ^ 2 + B)).card
        ≤ f.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun y ↦ (y : ZMod p)) ?_ ?_
          · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
            simp only [f, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_add,
              ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hy.2
          · intro y₁ hy₁ y₂ hy₂ heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂
            have hmod : (y₁ : ZMod p).val = (y₂ : ZMod p).val := congrArg ZMod.val heq
            by_cases h1 : y₁ = p <;> by_cases h2 : y₂ = p
            · omega
            · rw [h1] at hmod; simp [ZMod.val_natCast_of_lt (by omega : y₂ < p)] at hmod; omega
            · rw [h2] at hmod; simp [ZMod.val_natCast_of_lt (by omega : y₁ < p)] at hmod; omega
            · rwa [ZMod.val_natCast_of_lt (by omega : y₁ < p),
                ZMod.val_natCast_of_lt (by omega : y₂ < p)] at hmod
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_C_mul_X_pow 2 (A : ZMod p) hA_ne).le (by simp))
  | k + 2, _ => by
    have ih := card_roots_quad_mod_prime_pow hp hp2 hA hB (k + 1) (by omega)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine (Finset.card_le_card_of_injOn
      (fun y ↦ if y % p ^ (k + 1) = 0 then p ^ (k + 1) else y % p ^ (k + 1)) ?_ ?_).trans ih
    · intro y hy; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp.pos _
      set y₀ := if y % p ^ (k + 1) = 0 then p ^ (k + 1) else y % p ^ (k + 1)
      refine ⟨?_, ?_⟩
      · dsimp only [y₀]; split_ifs with h0
        · exact ⟨hpk1_pos, le_rfl⟩
        · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt y hpk1_pos).le⟩
      · have hy_mod : (y₀ : ℤ) ≡ (y : ℤ) [ZMOD p ^ (k + 1)] := by
          dsimp only [y₀]; split_ifs with h0
          · refine Int.modEq_iff_dvd.mpr ⟨((y / p ^ (k + 1) : ℕ) : ℤ) - 1, ?_⟩
            have hdivZ : ((p ^ (k + 1) : ℕ) : ℤ) * ((y / p ^ (k + 1) : ℕ) : ℤ) +
                ((y % p ^ (k + 1) : ℕ) : ℤ) = (y : ℤ) := by
              exact_mod_cast Nat.div_add_mod y (p ^ (k + 1))
            rw [h0, Nat.cast_zero, add_zero] at hdivZ; push_cast at hdivZ ⊢; linarith
          · exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq y _)
        exact (Int.ModEq.dvd_iff
          (Int.ModEq.add (Int.ModEq.mul_left A (hy_mod.pow 2)) Int.ModEq.rfl)).mpr
          (dvd_trans (by exact_mod_cast pow_dvd_pow p (by omega : k + 1 ≤ k + 2)) hy.2)
    · intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂
      have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp.pos _
      have hmod_eq : y₁ % p ^ (k + 1) = y₂ % p ^ (k + 1) := by
        split_ifs at heq <;>
          have := Nat.mod_lt y₁ hpk1_pos <;> have := Nat.mod_lt y₂ hpk1_pos <;> omega
      obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_eq.symm)
      have hpow_split : ((p ^ (k + 2) : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) * (p : ℤ) := by
        rw [pow_succ]; push_cast; ring
      have hdiff_quad : ((p ^ (k + 2) : ℕ) : ℤ) ∣
          ((p ^ (k + 1) : ℕ) : ℤ) * (u * (A * ((y₁ : ℤ) + (y₂ : ℤ)))) := by
        have h1 := dvd_sub hy₁.2 hy₂.2
        have h2 : (A * (y₁ : ℤ) ^ 2 + B) - (A * (y₂ : ℤ) ^ 2 + B) =
            ((p ^ (k + 1) : ℕ) : ℤ) * (u * (A * ((y₁ : ℤ) + (y₂ : ℤ)))) := by
          linear_combination A * ((y₁ : ℤ) + (y₂ : ℤ)) * hu
        rwa [h2] at h1
      rw [hpow_split] at hdiff_quad
      have hpk1_posZ : (0 : ℤ) < ((p ^ (k + 1) : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
      have hp_dvd : (p : ℤ) ∣ u * (A * ((y₁ : ℤ) + (y₂ : ℤ))) :=
        (mul_dvd_mul_iff_left hpk1_posZ.ne').mp hdiff_quad
      have hp_ndvd_y₂ : ¬ ((p : ℤ) ∣ (y₂ : ℤ)) := fun hpy ↦ by
        have hp_dvd_prev : (p : ℤ) ∣ A * (y₂ : ℤ) ^ 2 + B :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : k + 2 ≠ 0)) hy₂.2
        exact hB ((dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) A)).mp hp_dvd_prev)
      have hp_ndvd_sum : ¬ ((p : ℤ) ∣ (y₁ : ℤ) + (y₂ : ℤ)) := fun hpsum ↦ by
        have h2y₂ : (y₁ : ℤ) + (y₂ : ℤ) = 2 * (y₂ : ℤ) + ((p ^ (k + 1) : ℕ) : ℤ) * u := by
          linear_combination hu
        have hp_pk : (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) * u :=
          dvd_mul_of_dvd_left (by exact_mod_cast dvd_pow_self p (by omega : k + 1 ≠ 0)) u
        rcases hpZ.dvd_mul.mp ((dvd_add_left hp_pk).mp (h2y₂ ▸ hpsum)) with hp_two | hpy
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp hp_two))
        · exact hp_ndvd_y₂ hpy
      obtain ⟨v, rfl⟩ := (hpZ.dvd_mul.mp hp_dvd).resolve_right
        (fun hprod ↦ (hpZ.dvd_mul.mp hprod).elim hA hp_ndvd_sum)
      obtain ⟨w, hw⟩ := show ((p ^ (k + 2) : ℕ) : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) from
        ⟨v, by rw [hpow_split]; linear_combination hu⟩
      have hy₁' : (1 : ℤ) ≤ y₁ ∧ (y₁ : ℤ) ≤ ((p ^ (k + 2) : ℕ) : ℤ) := by exact_mod_cast hy₁.1
      have hy₂' : (1 : ℤ) ≤ y₂ ∧ (y₂ : ℤ) ≤ ((p ^ (k + 2) : ℕ) : ℤ) := by exact_mod_cast hy₂.1
      have hpk2_pos : (0 : ℤ) < ((p ^ (k + 2) : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
      have hw0 : w = 0 := by nlinarith
      subst hw0; omega

/-- For odd integers $A, B$ and $k \ge 2$, the congruence $A y^2 + B \equiv 0 \pmod{2^k}$ has at
most $4$ solutions in $[1, 2^k]$. -/
theorem card_roots_quad_mod_two_pow {A B : ℤ} (hA : ¬ ((2 : ℤ) ∣ A)) (hB : ¬ ((2 : ℤ) ∣ B))
    {k : ℕ} (hk : 2 ≤ k) :
    ((Finset.Icc (1 : ℕ) (2 ^ k)).filter
      (fun y : ℕ ↦ ((2 ^ k : ℕ) : ℤ) ∣ A * (y : ℤ) ^ 2 + B)).card ≤ 4 := by
  have h2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  set S := (Finset.Icc (1 : ℕ) (2 ^ k)).filter
    (fun y : ℕ ↦ ((2 ^ k : ℕ) : ℤ) ∣ A * (y : ℤ) ^ 2 + B)
  rcases S.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩; · simp [hemp]
  have hy₀' := Finset.mem_filter.mp hy₀
  have hodd : ∀ y ∈ S, ¬ ((2 : ℤ) ∣ (y : ℤ)) := fun y hy h2y ↦ by
    have hdvd2 : (2 : ℤ) ∣ A * (y : ℤ) ^ 2 + B :=
      dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : k ≠ 0)) (Finset.mem_filter.mp hy).2
    exact hB ((dvd_add_right (dvd_mul_of_dvd_right (dvd_pow h2y two_ne_zero) A)).mp hdvd2)
  let T : Finset (ℕ × ℕ) :=
    ({0, 1} : Finset ℕ) ×ˢ ({y₀ % 2 ^ (k - 1), (2 ^ k - y₀) % 2 ^ (k - 1)} : Finset ℕ)
  calc S.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun y ↦ (y / 2 ^ (k - 1), y % 2 ^ (k - 1))) ?_ ?_
        · intro y hy; have hy_odd := hodd y hy
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
          have hylt : y < 2 ^ k := by
            by_contra hge; have hy_eq : y = 2 ^ k := by omega
            apply hy_odd; rw [hy_eq]; exact_mod_cast dvd_pow_self 2 (by omega : k ≠ 0)
          dsimp only [T]; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · have hpow2' : 2 ^ k = 2 ^ (k - 1) * 2 := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            have hdiv2 : y / 2 ^ (k - 1) < 2 := Nat.div_lt_of_lt_mul (hpow2' ▸ hylt)
            rcases (Nat.lt_succ_iff_lt_or_eq.mp hdiv2).imp Nat.lt_one_iff.mp id with h0 | h1
            · simp [h0]
            · simp [h1]
          · have h2k_dvd : ((2 ^ k : ℕ) : ℤ) ∣ ((y : ℤ) - (y₀ : ℤ)) * ((y : ℤ) + (y₀ : ℤ)) :=
              (by exact_mod_cast (h2Z.coprime_iff_not_dvd.mpr hA).pow_left :
                IsCoprime ((2 ^ k : ℕ) : ℤ) A).dvd_of_dvd_mul_left
                (by convert dvd_sub hy.2 hy₀'.2 using 1; ring)
            have hcases : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (y : ℤ) - (y₀ : ℤ) ∨
                ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (y : ℤ) + (y₀ : ℤ) := by
              by_cases h4 : (4 : ℤ) ∣ (y : ℤ) - (y₀ : ℤ)
              · left; obtain ⟨q, hq⟩ := h4
                have h2y₀ : (y : ℤ) + (y₀ : ℤ) = 2 * ((y₀ : ℤ) + 2 * q) := by linear_combination hq
                have hodd2 : ¬ ((2 : ℤ) ∣ (y₀ : ℤ) + 2 * q) := by have := hodd y₀ hy₀; omega
                have h2k_dvd' : ((2 ^ k : ℕ) : ℤ) ∣ ((y : ℤ) - (y₀ : ℤ)) * 2 :=
                  (by exact_mod_cast (h2Z.coprime_iff_not_dvd.mpr hodd2).pow_left :
                    IsCoprime ((2 ^ k : ℕ) : ℤ) ((y₀ : ℤ) + 2 * q)).dvd_of_dvd_mul_right
                    (by convert h2k_dvd using 1; rw [h2y₀]; ring)
                conv_lhs at h2k_dvd' => rw [show k = (k - 1) + 1 by omega, pow_succ]
                push_cast at h2k_dvd'
                exact (mul_dvd_mul_iff_right (by norm_num : (2 : ℤ) ≠ 0)).mp h2k_dvd'
              · right; have := hodd y₀ hy₀
                obtain ⟨q, hq⟩ := show (2 : ℤ) ∣ (y : ℤ) - (y₀ : ℤ) by omega
                have hq_odd : ¬ ((2 : ℤ) ∣ q) := fun h2q ↦ h4 ⟨q / 2, by omega⟩
                have h2k_dvd' : ((2 ^ k : ℕ) : ℤ) ∣ 2 * ((y : ℤ) + (y₀ : ℤ)) :=
                  (by exact_mod_cast (h2Z.coprime_iff_not_dvd.mpr hq_odd).pow_left :
                    IsCoprime ((2 ^ k : ℕ) : ℤ) q).dvd_of_dvd_mul_right
                    (by convert h2k_dvd using 1; rw [hq]; ring)
                conv_lhs at h2k_dvd' => rw [show k = (k - 1) + 1 by omega, pow_succ']
                push_cast at h2k_dvd'
                exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2k_dvd'
            rcases hcases with hsub | hadd
            · left; exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hsub).symm
            · right; have hy₀_le : y₀ ≤ 2 ^ k := (Finset.mem_Icc.mp hy₀'.1).2
              refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ?_)
              obtain ⟨q, hq⟩ := hadd; refine ⟨2 - q, ?_⟩
              have hcast : ((2 ^ k - y₀ : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) - (y₀ : ℤ) :=
                Nat.cast_sub hy₀_le
              have hpow2 : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
                push_cast; ring
              have hy_eq : (y : ℤ) = ((2 ^ (k - 1) : ℕ) : ℤ) * q - (y₀ : ℤ) := by
                linear_combination hq
              rw [hcast, hpow2, hy_eq]; ring
        · intro y₁ _ y₂ _ heq
          have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
          rw [← Nat.div_add_mod y₁ (2 ^ (k - 1)), ← Nat.div_add_mod y₂ (2 ^ (k - 1)), h1, h2]
    _ ≤ 4 := by
        rw [Finset.card_product]
        have h1 : ({0, 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        have h2 : ({y₀ % 2 ^ (k - 1), (2 ^ k - y₀) % 2 ^ (k - 1)} : Finset ℕ).card ≤ 2 :=
          Finset.card_le_two
        nlinarith

/-- One-step $p$-adic linear stationary-phase reduction of $U(p^{m+1}, c, b)$ for $m \ge 1$. -/
theorem huaCubicSum_step_linear {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (c b : ℤ) :
    huaCubicSum (p ^ (m + 1)) c b =
      ∑ y ∈ Finset.Icc (1 : ℕ) (p ^ m),
        stdExp (((c : ℝ) * (y : ℝ) ^ 3 + (b : ℝ) * (y : ℝ)) / ↑(p ^ (m + 1))) *
          (if (p : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + b then (p : ℂ) else 0) := by
  have hp_pos : 0 < p := hp.pos; have hpm_pos : 0 < p ^ m := pow_pos hp_pos m
  rw [huaCubicSum_def, pow_succ, sum_Icc_mul_split hpm_pos]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ z ∈ Finset.range p,
      stdExp (((c : ℝ) * ((y + p ^ m * z : ℕ) : ℝ) ^ 3 + (b : ℝ) * ((y + p ^ m * z : ℕ) : ℝ)) /
        ↑(p ^ m * p)) =
      stdExp (((c : ℝ) * (y : ℝ) ^ 3 + (b : ℝ) * (y : ℝ)) / ↑(p ^ m * p)) *
        stdExp (((3 * c * (y : ℤ) ^ 2 + b : ℤ) : ℝ) * (z : ℝ) / p) := fun z _ ↦ by
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hpm0 : (p ^ m : ℝ) ≠ 0 := by positivity
    rw [huaCubicSum_mod_shift (by positivity) c b y z]
    · congr 1; push_cast; field_simp
    · obtain ⟨t, ht⟩ : p ^ m * p ∣ (p ^ m) ^ 2 := by
        rw [← pow_succ, ← pow_mul]; exact pow_dvd_pow p (by omega : m + 1 ≤ m * 2)
      have htZ : ((p ^ m * p : ℕ) : ℤ) * (t : ℤ) = ((p ^ m : ℕ) : ℤ) ^ 2 := by
        exact_mod_cast ht.symm
      refine ⟨c * (t : ℤ) * (3 * (y : ℤ) * (z : ℤ) ^ 2 + ((p ^ m : ℕ) : ℤ) * (z : ℤ) ^ 3), ?_⟩
      linear_combination -c * (3 * (y : ℤ) * (z : ℤ) ^ 2 + ((p ^ m : ℕ) : ℤ) * (z : ℤ) ^ 3) * htZ
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_stdExp_int_div hp_pos, pow_succ]

/-- Odd prime-power stationary-phase reduction of $U(p^{2k+1}, c, b)$ for $k \ge 1$ into quadratic
Gauss sums modulo $p$ along solutions of $3 c y_0^2 + b \equiv 0 \pmod{p^k}$. -/
theorem huaCubicSum_step_quad {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (c b : ℤ) :
    huaCubicSum (p ^ (2 * k + 1)) c b =
      ∑ y₀ ∈ Finset.Icc (1 : ℕ) (p ^ k),
        if ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b then
          (p : ℂ) ^ k *
            stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) / ↑(p ^ (2 * k + 1))) *
            ∑ u ∈ Finset.range p,
              stdExp (((3 * c * (y₀ : ℤ) * (u : ℤ) ^ 2 +
                ((3 * c * (y₀ : ℤ) ^ 2 + b) / ((p ^ k : ℕ) : ℤ)) * (u : ℤ) : ℤ) : ℝ) / p)
        else 0 := by
  have hp_pos : 0 < p := hp.pos; have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  rw [huaCubicSum_step_linear hp (by omega : 1 ≤ 2 * k) c b,
    show 2 * k = k + k by omega, pow_add, sum_Icc_mul_split hpk_pos]
  refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  have hdiv_p_iff : ∀ u : ℕ, (p : ℤ) ∣ 3 * c * ((y₀ + p ^ k * u : ℕ) : ℤ) ^ 2 + b ↔
      (p : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b := fun u ↦ by
    have hdiff : (3 * c * ((y₀ + p ^ k * u : ℕ) : ℤ) ^ 2 + b) - (3 * c * (y₀ : ℤ) ^ 2 + b) =
        ((p ^ k : ℕ) : ℤ) * (3 * c * (u : ℤ) * (2 * (y₀ : ℤ) + ((p ^ k : ℕ) : ℤ) * (u : ℤ))) := by
      push_cast; ring
    have hp_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
    exact dvd_iff_dvd_of_dvd_sub (hdiff ▸ dvd_mul_of_dvd_left hp_pk _)
  obtain ⟨t, htZ⟩ : ∃ t : ℤ, ((p ^ (k + k + 1) : ℕ) : ℤ) * t = ((p ^ k : ℕ) : ℤ) ^ 3 := by
    obtain ⟨t, ht⟩ : p ^ (k + k + 1) ∣ (p ^ k) ^ 3 := by
      rw [← pow_mul]; exact pow_dvd_pow p (by omega : k + k + 1 ≤ k * 3)
    exact ⟨t, by exact_mod_cast ht.symm⟩
  have hshift_u : ∀ u : ℕ,
      stdExp (((c : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ) ^ 3 +
        (b : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ)) / ↑(p ^ (k + k + 1))) =
      stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) / ↑(p ^ (k + k + 1))) *
        stdExp (((3 * c * (y₀ : ℤ) * ((p ^ k : ℕ) : ℤ) * (u : ℤ) ^ 2 +
          (3 * c * (y₀ : ℤ) ^ 2 + b) * (u : ℤ) : ℤ) : ℝ) / ↑(p ^ (k + 1))) := fun u ↦ by
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hpk0 : (p : ℝ) ^ k ≠ 0 := by positivity
    have hden : ((p ^ (k + k + 1) : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) * ((p ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← pow_add, show k + (k + 1) = k + k + 1 by omega] :
        p ^ (k + k + 1) = p ^ k * p ^ (k + 1))
    rw [show (((c : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ) ^ 3 +
          (b : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ)) / ↑(p ^ (k + k + 1))) =
        ((c * ((y₀ + p ^ k * u : ℕ) : ℤ) ^ 3 + b * ((y₀ + p ^ k * u : ℕ) : ℤ) : ℤ) : ℝ) /
          ↑(p ^ (k + k + 1)) by push_cast; ring,
      stdExp_int_div_eq_of_modeq (by positivity)
        (x := c * ((y₀ + p ^ k * u : ℕ) : ℤ) ^ 3 + b * ((y₀ + p ^ k * u : ℕ) : ℤ))
        (y := c * (y₀ : ℤ) ^ 3 + b * (y₀ : ℤ) +
          (3 * c * (y₀ : ℤ) * ((p ^ k : ℕ) : ℤ) * (u : ℤ) ^ 2 +
            (3 * c * (y₀ : ℤ) ^ 2 + b) * (u : ℤ)) * ((p ^ k : ℕ) : ℤ))
        (Int.modEq_iff_dvd.mpr ⟨-c * t * (u : ℤ) ^ 3, by
          have hdiff : (c * (y₀ : ℤ) ^ 3 + b * (y₀ : ℤ) +
                (3 * c * (y₀ : ℤ) * ((p ^ k : ℕ) : ℤ) * (u : ℤ) ^ 2 +
                  (3 * c * (y₀ : ℤ) ^ 2 + b) * (u : ℤ)) * ((p ^ k : ℕ) : ℤ)) -
              (c * ((y₀ + p ^ k * u : ℕ) : ℤ) ^ 3 + b * ((y₀ + p ^ k * u : ℕ) : ℤ)) =
              -c * (u : ℤ) ^ 3 * ((p ^ k : ℕ) : ℤ) ^ 3 := by push_cast; ring
          rw [hdiff, ← htZ]; ring⟩),
      ← stdExp_add]
    congr 1; rw [hden]; push_cast; field_simp [hp0, hpk0]
  by_cases hpk_dvd : ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b
  · simp only [hpk_dvd, ↓reduceIte]
    have hp_dvd_y₀ : (p : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b :=
      dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)) hpk_dvd
    simp only [hdiv_p_iff, hp_dvd_y₀, ↓reduceIte]
    set d₀ : ℤ := (3 * c * (y₀ : ℤ) ^ 2 + b) / ((p ^ k : ℕ) : ℤ)
    have hd₀ : 3 * c * (y₀ : ℤ) ^ 2 + b = ((p ^ k : ℕ) : ℤ) * d₀ :=
      (Int.mul_ediv_cancel' hpk_dvd).symm
    have hterm : ∀ u ∈ Finset.range (p ^ k),
        stdExp (((c : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ) ^ 3 +
          (b : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ)) / ↑(p ^ (k + k + 1))) * (p : ℂ) =
        (p : ℂ) * stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) / ↑(p ^ (k + k + 1))) *
          stdExp (((3 * c * (y₀ : ℤ) * (u : ℤ) ^ 2 + d₀ * (u : ℤ) : ℤ) : ℝ) / p) := fun u _ ↦ by
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hpk0 : (p : ℝ) ^ k ≠ 0 := by positivity
      calc stdExp (((c : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ) ^ 3 +
            (b : ℝ) * ((y₀ + p ^ k * u : ℕ) : ℝ)) / ↑(p ^ (k + k + 1))) * (p : ℂ)
          = (p : ℂ) * stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) / ↑(p ^ (k + k + 1))) *
              stdExp (((3 * c * (y₀ : ℤ) * ((p ^ k : ℕ) : ℤ) * (u : ℤ) ^ 2 +
                (3 * c * (y₀ : ℤ) ^ 2 + b) * (u : ℤ) : ℤ) : ℝ) / ↑(p ^ (k + 1))) := by
              rw [hshift_u u]; ring
        _ = (p : ℂ) * stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) / ↑(p ^ (k + k + 1))) *
              stdExp (((3 * c * (y₀ : ℤ) * (u : ℤ) ^ 2 + d₀ * (u : ℤ) : ℤ) : ℝ) / p) := by
              congr 2; rw [hd₀, pow_succ']; push_cast; field_simp [hp0, hpk0]; ring
    have hpk_split : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hpk_split, sum_range_mul_split hp_pos]
    have hq_const : ∀ q ∈ Finset.range (p ^ (k - 1)),
        (∑ v ∈ Finset.range p,
          stdExp (((3 * c * (y₀ : ℤ) * ((p * q + v : ℕ) : ℤ) ^ 2 +
            d₀ * ((p * q + v : ℕ) : ℤ) : ℤ) : ℝ) / p)) =
        ∑ v ∈ Finset.range p,
          stdExp (((3 * c * (y₀ : ℤ) * (v : ℤ) ^ 2 + d₀ * (v : ℤ) : ℤ) : ℝ) / p) := fun q _ ↦
      Finset.sum_congr rfl fun v _ ↦ stdExp_int_div_eq_of_modeq hp_pos
        (Int.modEq_iff_dvd.mpr
          ⟨-(3 * c * (y₀ : ℤ) * (q : ℤ) * ((p : ℤ) * (q : ℤ) + 2 * (v : ℤ)) + d₀ * (q : ℤ)),
            by push_cast; ring⟩)
    rw [Finset.sum_congr rfl hq_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (p : ℂ) * stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) / ↑(p ^ (k + k + 1))) *
          (((p ^ (k - 1) : ℕ) : ℂ) * ∑ v ∈ Finset.range p,
            stdExp (((3 * c * (y₀ : ℤ) * (v : ℤ) ^ 2 + d₀ * (v : ℤ) : ℤ) : ℝ) / p)) =
        ((p * p ^ (k - 1) : ℕ) : ℂ) *
          stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) / ↑(p ^ (k + k + 1))) *
          ∑ v ∈ Finset.range p,
            stdExp (((3 * c * (y₀ : ℤ) * (v : ℤ) ^ 2 + d₀ * (v : ℤ) : ℤ) : ℝ) / p) by
        push_cast; ring, ← hpk_split, Nat.cast_pow]
  · simp only [hpk_dvd, ↓reduceIte]
    by_cases hp_dvd_y₀ : (p : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b
    · simp only [hdiv_p_iff, hp_dvd_y₀, ↓reduceIte]
      by_cases hk1 : k = 1
      · subst hk1; simp only [pow_one] at hpk_dvd; exact (hpk_dvd hp_dvd_y₀).elim
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨d₀, hd₀⟩ := hp_dvd_y₀
        have hndvd_pk1 : ¬ (((p ^ (k - 1) : ℕ) : ℤ) ∣ d₀) := fun hdvd ↦ by
          apply hpk_dvd; obtain ⟨q, rfl⟩ := hdvd; refine ⟨q, ?_⟩
          rw [hd₀, ← mul_assoc, ← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel hk]
        have hpk_split : p ^ k = p * p ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [← Finset.sum_mul, hpk_split, sum_range_mul_split hp_pos, Finset.sum_comm]
        simp_rw [← hpk_split]
        have hv_zero : ∀ v ∈ Finset.range p,
            (∑ q ∈ Finset.range (p ^ (k - 1)),
              stdExp (((c : ℝ) * ((y₀ + p ^ k * (p * q + v) : ℕ) : ℝ) ^ 3 +
                (b : ℝ) * ((y₀ + p ^ k * (p * q + v) : ℕ) : ℝ)) / ↑(p ^ (k + k + 1)))) = 0 :=
          fun v _ ↦ by
            set y' : ℕ := y₀ + p ^ k * v
            have hq_term : ∀ q ∈ Finset.range (p ^ (k - 1)),
                stdExp (((c : ℝ) * ((y₀ + p ^ k * (p * q + v) : ℕ) : ℝ) ^ 3 +
                  (b : ℝ) * ((y₀ + p ^ k * (p * q + v) : ℕ) : ℝ)) / ↑(p ^ (k + k + 1))) =
                stdExp (((c : ℝ) * (y' : ℝ) ^ 3 + (b : ℝ) * (y' : ℝ)) / ↑(p ^ (k + k + 1))) *
                  stdExp ((d₀ : ℝ) * (q : ℝ) / ↑(p ^ (k - 1))) := fun q _ ↦ by
              have hy'_eq2 : y₀ + p ^ k * (p * q + v) = y' + p ^ (k + 1) * q := by
                dsimp only [y']; rw [pow_succ]; ring
              rw [hy'_eq2, huaCubicSum_mod_shift (by positivity) c b y' q]
              · congr 1
                set R : ℤ := 3 * c * (v : ℤ) * (2 * (y₀ : ℤ) + ((p ^ k : ℕ) : ℤ) * (v : ℤ))
                have h3c_y' : 3 * c * (y' : ℤ) ^ 2 + b =
                    (p : ℤ) * d₀ + ((p ^ k : ℕ) : ℤ) * R := by
                  dsimp only [y', R]; push_cast; linear_combination hd₀
                have hmod_q : ((3 * c * (y' : ℤ) ^ 2 + b) * ((p ^ (k + 1) : ℕ) : ℤ) * (q : ℤ)) ≡
                    d₀ * (q : ℤ) * ((p : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ))
                      [ZMOD ↑(p ^ (k + k + 1))] := by
                  refine Int.modEq_iff_dvd.mpr ⟨-R * (q : ℤ), ?_⟩
                  have hp_eq : ((p ^ (k + k + 1) : ℕ) : ℤ) =
                      ((p ^ k : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) := by
                    rw [← Nat.cast_mul, ← pow_add, show k + (k + 1) = k + k + 1 by omega]
                  rw [h3c_y', hp_eq]; linear_combination
                have hpk1_pos : 0 < p ^ (k + k + 1) := pow_pos hp_pos _
                rw [show (3 * (c : ℝ) * ((y' : ℤ) : ℝ) ^ 2 + (b : ℝ)) *
                      (((p ^ (k + 1) : ℕ) : ℤ) : ℝ) * ((q : ℤ) : ℝ) =
                      (((3 * c * (y' : ℤ) ^ 2 + b) * ((p ^ (k + 1) : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) by
                        push_cast; ring, stdExp_int_div_eq_of_modeq hpk1_pos hmod_q]
                have hp0 : (p : ℝ) ≠ 0 := by positivity
                have hpk_1 : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
                have hpk_p1 : (p : ℝ) ^ (k + 1) ≠ 0 := by positivity
                have hp_eqR : ((p ^ (k + k + 1) : ℕ) : ℝ) =
                    (p : ℝ) * (p : ℝ) ^ (k + 1) * (p : ℝ) ^ (k - 1) := by
                  rw [Nat.cast_pow, ← pow_succ', ← pow_add,
                    show k + 1 + 1 + (k - 1) = k + k + 1 by omega]
                rw [hp_eqR]; push_cast; congr 1; field_simp [hp0, hpk_1, hpk_p1]
              · obtain ⟨s₁, hs₁⟩ : p ^ (k + k + 1) ∣ (p ^ (k + 1)) ^ 2 := by
                  rw [← pow_mul]; exact pow_dvd_pow p (by omega : k + k + 1 ≤ (k + 1) * 2)
                obtain ⟨s₂, hs₂⟩ : p ^ (k + k + 1) ∣ (p ^ (k + 1)) ^ 3 := by
                  rw [← pow_mul]; exact pow_dvd_pow p (by omega : k + k + 1 ≤ (k + 1) * 3)
                have hs₁Z : ((p ^ (k + k + 1) : ℕ) : ℤ) * (s₁ : ℤ) =
                    ((p ^ (k + 1) : ℕ) : ℤ) ^ 2 := by exact_mod_cast hs₁.symm
                have hs₂Z : ((p ^ (k + k + 1) : ℕ) : ℤ) * (s₂ : ℤ) =
                    ((p ^ (k + 1) : ℕ) : ℤ) ^ 3 := by exact_mod_cast hs₂.symm
                refine ⟨3 * c * (s₁ : ℤ) * (y' : ℤ) * (q : ℤ) ^ 2 +
                  c * (s₂ : ℤ) * (q : ℤ) ^ 3, ?_⟩
                linear_combination
                  -3 * c * (y' : ℤ) * (q : ℤ) ^ 2 * hs₁Z - c * (q : ℤ) ^ 3 * hs₂Z
            rw [Finset.sum_congr rfl hq_term, ← Finset.mul_sum,
              sum_range_stdExp_int_div (pow_pos hp_pos _), ite_eq_right_iff.mpr (fun h ↦ by
                exact (hndvd_pk1 h).elim), mul_zero]
        rw [Finset.sum_congr rfl hv_zero, Finset.sum_const_zero, zero_mul]
    · simp only [hdiv_p_iff, hp_dvd_y₀, ↓reduceIte]; simp

/-- Three-step $3$-adic reduction $U(3^r, c, 9 b_2) = 9 U(3^{r-3}, c, b_2)$ for $r \ge 4$ and
$3 \nmid c$. -/
theorem huaCubicSum_three_pow_shift_three {r : ℕ} (hr : 4 ≤ r)
    {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b₂ : ℤ) :
    huaCubicSum (3 ^ r) c (9 * b₂) = 9 * huaCubicSum (3 ^ (r - 3)) c b₂ := by
  have h3Z : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  conv_lhs => rw [show r = (r - 1) + 1 by omega,
    huaCubicSum_step_linear Nat.prime_three (by omega : 1 ≤ r - 1) c (9 * b₂)]
  have hcond : ∀ y : ℕ, ((3 : ℕ) : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + 9 * b₂ := fun y ↦
    ⟨c * (y : ℤ) ^ 2 + 3 * b₂, by push_cast; ring⟩
  simp only [hcond, ↓reduceIte]
  rw [← Finset.sum_mul, show r - 1 = (r - 2) + 1 by omega, pow_succ,
    sum_Icc_mul_split (pow_pos (by norm_num) (r - 2))]
  have hinner : ∀ u ∈ Finset.Icc (1 : ℕ) (3 ^ (r - 2)),
      (∑ v ∈ Finset.range 3,
        stdExp (((c : ℝ) * ((u + 3 ^ (r - 2) * v : ℕ) : ℝ) ^ 3 +
          ((9 * b₂ : ℤ) : ℝ) * ((u + 3 ^ (r - 2) * v : ℕ) : ℝ)) /
            ↑(3 ^ (r - 2 + 1 + 1)))) =
      stdExp (((c : ℝ) * (u : ℝ) ^ 3 + ((9 * b₂ : ℤ) : ℝ) * (u : ℝ)) /
        ↑(3 ^ (r - 2 + 1 + 1))) * (if (3 : ℤ) ∣ (u : ℤ) then (3 : ℂ) else 0) := fun u _ ↦ by
    have hterm : ∀ v ∈ Finset.range 3,
        stdExp (((c : ℝ) * ((u + 3 ^ (r - 2) * v : ℕ) : ℝ) ^ 3 +
          ((9 * b₂ : ℤ) : ℝ) * ((u + 3 ^ (r - 2) * v : ℕ) : ℝ)) /
            ↑(3 ^ (r - 2 + 1 + 1))) =
        stdExp (((c : ℝ) * (u : ℝ) ^ 3 + ((9 * b₂ : ℤ) : ℝ) * (u : ℝ)) /
          ↑(3 ^ (r - 2 + 1 + 1))) *
          stdExp (((c * (u : ℤ) ^ 2 + 3 * b₂ : ℤ) : ℝ) * (v : ℝ) / 3) := fun v _ ↦ by
      have hM_split : 3 ^ (r - 2) = 9 * 3 ^ (r - 4) := by
        rw [show r - 2 = 2 + (r - 4) by omega, pow_add]; norm_num
      have hQ_split : (3 : ℝ) ^ (r - 2 + 1 + 1) = (3 : ℝ) ^ (r - 2) * 9 := by
        rw [show r - 2 + 1 + 1 = (r - 2) + 2 by omega, pow_add]; norm_num
      rw [← stdExp_add]
      refine stdExp_eq_of_sub_int (((3 ^ (r - 4) : ℕ) : ℤ) *
        (3 * c * (u : ℤ) * (v : ℤ) ^ 2 + ((3 ^ (r - 2) : ℕ) : ℤ) * c * (v : ℤ) ^ 3)) ?_
      have h3r2 : (3 : ℝ) ^ (r - 2) ≠ 0 := by positivity
      have hM_R : (3 : ℝ) ^ (r - 2) = 9 * (3 : ℝ) ^ (r - 4) := by exact_mod_cast hM_split
      push_cast; rw [hQ_split]; field_simp; rw [hM_R]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      sum_range_stdExp_int_div (q := 3) (a := c * (u : ℤ) ^ 2 + 3 * b₂) (by norm_num)]
    have hdvd_iff : (3 : ℤ) ∣ c * (u : ℤ) ^ 2 + 3 * b₂ ↔ (3 : ℤ) ∣ (u : ℤ) :=
      ⟨fun h ↦ h3Z.dvd_of_dvd_pow
        ((h3Z.dvd_mul.mp ((dvd_add_left ⟨b₂, by ring⟩).mp h)).resolve_left hc),
       fun h ↦ dvd_add (dvd_mul_of_dvd_right (dvd_pow h two_ne_zero) c) ⟨b₂, by ring⟩⟩
    congr 1; by_cases hu3 : (3 : ℤ) ∣ (u : ℤ)
    · have h1 := hdvd_iff.mpr hu3; simp only [Nat.cast_ofNat, hu3, h1, ↓reduceIte]
    · have h1 : ¬ ((3 : ℤ) ∣ c * (u : ℤ) ^ 2 + 3 * b₂) := fun h ↦ hu3 (hdvd_iff.mp h)
      simp only [Nat.cast_ofNat, hu3, h1, ↓reduceIte]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hinner]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul, mul_assoc]
  have hbij : ∑ u ∈ (Finset.Icc (1 : ℕ) (3 ^ (r - 2))).filter (fun u : ℕ ↦ (3 : ℤ) ∣ (u : ℤ)),
      stdExp (((c : ℝ) * (u : ℝ) ^ 3 + ((9 * b₂ : ℤ) : ℝ) * (u : ℝ)) /
        ↑(3 ^ (r - 2 + 1 + 1))) = huaCubicSum (3 ^ (r - 3)) c b₂ := by
    rw [huaCubicSum_def]
    refine Finset.sum_nbij' (fun u ↦ u / 3) (fun w ↦ 3 * w)
      (fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huIcc, hu3⟩
        rw [Finset.mem_Icc, show r - 2 = (r - 3) + 1 by omega, pow_succ'] at huIcc
        obtain ⟨w, rfl⟩ := Int.ofNat_dvd.mp hu3
        rw [Nat.mul_div_cancel_left w (by norm_num), Finset.mem_Icc]
        exact ⟨Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at huIcc),
          Nat.le_of_mul_le_mul_left huIcc.2 (by norm_num)⟩)
      (fun w hw ↦ by
        rw [Finset.mem_Icc] at hw; rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, ⟨(w : ℤ), by push_cast; ring⟩⟩
        rw [show r - 2 = (r - 3) + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_left 3 hw.2)
      (fun u hu ↦ Nat.mul_div_cancel' (Int.ofNat_dvd.mp (Finset.mem_filter.mp hu).2))
      (fun w _ ↦ Nat.mul_div_cancel_left w (by norm_num))
      (fun u hu ↦ by
        obtain ⟨w, rfl⟩ := Int.ofNat_dvd.mp (Finset.mem_filter.mp hu).2
        have h3r3 : (3 : ℝ) ^ (r - 3) ≠ 0 := by positivity
        rw [Nat.mul_div_cancel_left w (by norm_num)]; congr 1
        rw [show r - 2 + 1 + 1 = (r - 3) + 3 by omega, pow_add]; push_cast; field_simp; ring)
  rw [hbij]; ring

/-- Reduction $U(p^r, c, p b_1) = p U(p^{r-2}, c p, b_1)$ for prime $p \ne 3$, $r \ge 2$, and
$p \nmid c$. -/
theorem huaCubicSum_prime_pow_step_one_dvd {p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : 2 ≤ r) {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) (b₁ : ℤ) :
    huaCubicSum (p ^ r) c ((p : ℤ) * b₁) =
      (p : ℂ) * huaCubicSum (p ^ (r - 2)) (c * (p : ℤ)) b₁ := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h3c : ¬ ((p : ℤ) ∣ 3 * c) := fun hdvd ↦ (hpZ.dvd_mul.mp hdvd).elim
    (fun h3 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (Int.ofNat_dvd.mp h3))) hc
  conv_lhs => rw [show r = (r - 1) + 1 by omega,
    huaCubicSum_step_linear hp (by omega : 1 ≤ r - 1) c ((p : ℤ) * b₁)]
  rw [huaCubicSum_def]
  have hdvd_y : ∀ y : ℕ, (p : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + (p : ℤ) * b₁ ↔ p ∣ y :=
    fun y ↦ ⟨fun h ↦ Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow ((hpZ.dvd_mul.mp
      ((dvd_add_left (dvd_mul_right _ _)).mp h)).resolve_left h3c)),
     fun h ↦ dvd_add (dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr h) two_ne_zero) _)
       (dvd_mul_right _ _)⟩
  simp_rw [hdvd_y, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm _ (p : ℂ)]
  congr 1
  refine Finset.sum_nbij' (fun y ↦ y / p) (fun w ↦ p * w)
    (fun y hy ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hy; obtain ⟨w, rfl⟩ := hy.2
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ'] at hy
      rw [Finset.mem_Icc, Nat.mul_div_cancel_left w hp.pos]
      exact ⟨by nlinarith, Nat.le_of_mul_le_mul_left hy.1.2 hp.pos⟩)
    (fun w hw ↦ by
      rw [Finset.mem_Icc] at hw; rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hp.pos hw.1, ?_⟩, dvd_mul_right p w⟩
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']; exact Nat.mul_le_mul_left p hw.2)
    (fun y hy ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2)
    (fun w _ ↦ Nat.mul_div_cancel_left w hp.pos)
    (fun y hy ↦ by
      obtain ⟨w, rfl⟩ := (Finset.mem_filter.mp hy).2
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpr2 : (p : ℝ) ^ (r - 2) ≠ 0 := pow_ne_zero _ hp0
      rw [Nat.mul_div_cancel_left w hp.pos]; congr 1
      rw [show r = (r - 2) + 2 by omega, pow_add]; push_cast; field_simp [hp0, hpr2]; ring)

/-- Three-step $p$-adic reduction $U(p^r, c, p^2 b_2) = p^2 U(p^{r-3}, c, b_2)$ for prime
$p \ne 3$, $r \ge 4$, and $p \nmid c$. -/
theorem huaCubicSum_prime_pow_shift_three {p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : 4 ≤ r) {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) (b₂ : ℤ) :
    huaCubicSum (p ^ r) c ((p : ℤ) ^ 2 * b₂) =
      (p : ℂ) ^ 2 * huaCubicSum (p ^ (r - 3)) c b₂ := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpr3 : ((p ^ (r - 3) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  rw [show (p : ℤ) ^ 2 * b₂ = (p : ℤ) * ((p : ℤ) * b₂) by ring,
    huaCubicSum_prime_pow_step_one_dvd hp hp3 (by omega) hc, huaCubicSum_def, huaCubicSum_def,
    show r - 2 = (r - 3) + 1 by omega, pow_succ, sum_Icc_mul_split (pow_pos hp.pos (r - 3))]
  have hconst : ∀ u ∈ Finset.Icc (1 : ℕ) (p ^ (r - 3)),
      (∑ v ∈ Finset.range p,
        stdExp ((((c * (p : ℤ) : ℤ) : ℝ) * ((u + p ^ (r - 3) * v : ℕ) : ℝ) ^ 3 +
          (((p : ℤ) * b₂ : ℤ) : ℝ) * ((u + p ^ (r - 3) * v : ℕ) : ℝ)) /
            ↑(p ^ (r - 3) * p))) =
      stdExp (((c : ℝ) * (u : ℝ) ^ 3 + (b₂ : ℝ) * (u : ℝ)) / ↑(p ^ (r - 3))) * (p : ℂ) :=
    fun u _ ↦ by
      have hterm : ∀ v ∈ Finset.range p,
          stdExp ((((c * (p : ℤ) : ℤ) : ℝ) * ((u + p ^ (r - 3) * v : ℕ) : ℝ) ^ 3 +
            (((p : ℤ) * b₂ : ℤ) : ℝ) * ((u + p ^ (r - 3) * v : ℕ) : ℝ)) /
              ↑(p ^ (r - 3) * p)) =
          stdExp (((c : ℝ) * (u : ℝ) ^ 3 + (b₂ : ℝ) * (u : ℝ)) / ↑(p ^ (r - 3))) := fun v _ ↦ by
        refine stdExp_eq_of_sub_int (c * (3 * (u : ℤ) ^ 2 * (v : ℤ) +
          3 * (u : ℤ) * ((p ^ (r - 3) : ℕ) : ℤ) * (v : ℤ) ^ 2 +
          ((p ^ (r - 3) : ℕ) : ℤ) ^ 2 * (v : ℤ) ^ 3) + b₂ * (v : ℤ)) ?_
        push_cast; field_simp; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]; ring

/-- Prime-power induction principle for upper bounds on nonnegative functions of a positive integer
modulus $q$ with twisted coprime splitting. -/
theorem prod_prime_pow_le_of_mul {α : Type*} {f g : ℕ → α → ℝ}
    (hf0 : ∀ n x, 0 ≤ f n x) (hf1 : ∀ x, f 1 x ≤ g 1 x)
    (hprimePow : ∀ (p r : ℕ) (x : α), p.Prime → 1 ≤ r → f (p ^ r) x ≤ g (p ^ r) x)
    (hsplit : ∀ (p r q₂ : ℕ) (x : α), p.Prime → 1 ≤ r → 1 ≤ q₂ → Nat.Coprime (p ^ r) q₂ →
      ∃ x₁ x₂ : α, f (p ^ r * q₂) x ≤ g (p ^ r) x₁ * f q₂ x₂ ∧
        g (p ^ r) x₁ * g q₂ x₂ ≤ g (p ^ r * q₂) x)
    (n q : ℕ) (x : α) (hq : 1 ≤ q) (hcard : q.primeFactors.card ≤ n) : f q x ≤ g q x := by
  induction n generalizing q x with
  | zero =>
    have hq1 : q = 1 := by_contra fun hne ↦ by
      have := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < q)); omega
    subst hq1; exact hf1 x
  | succ n ih =>
    rcases eq_or_ne q 1 with rfl | hq1; · exact hf1 x
    set p : ℕ := q.minFac; have hp : p.Prime := Nat.minFac_prime hq1
    set r : ℕ := q.factorization p
    have hr : 1 ≤ r := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd q)
    obtain ⟨q₂, hq_eq⟩ := Nat.ordProj_dvd q p
    have hq₂_pos : 1 ≤ q₂ := Nat.pos_of_mul_pos_left (hq_eq ▸ hq)
    rcases eq_or_ne q₂ 1 with rfl | hq₂1
    · rw [mul_one] at hq_eq; rw [hq_eq]; exact hprimePow p (q.factorization p) x hp hr
    have hq₂_eq : q₂ = q / p ^ q.factorization p := by
      conv_lhs => rw [← Nat.mul_div_cancel_left q₂ (pow_pos hp.pos (q.factorization p))]
      rw [← hq_eq]
    have hcop : Nat.Coprime (p ^ r) q₂ := by
      rw [hq₂_eq]; exact (Nat.coprime_ordCompl hp (by omega)).pow_left r
    have hcard_q₂ : q₂.primeFactors.card ≤ n := by
      rw [hq_eq, Nat.primeFactors_mul (pow_ne_zero r hp.ne_zero) (by omega),
        Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
        Nat.primeFactors_prime_pow (by omega : r ≠ 0) hp, Finset.card_singleton] at hcard; omega
    obtain ⟨x₁, x₂, h1, h2⟩ := hsplit p r q₂ x hp hr hq₂_pos hcop; rw [hq_eq]
    exact h1.trans ((mul_le_mul_of_nonneg_left (ih q₂ x₂ hq₂_pos hcard_q₂)
      ((hf0 (p ^ r) x₁).trans (hprimePow p r x₁ hp hr))).trans h2)

end Papers.arxiv_2409_16795
