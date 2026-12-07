module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Du, "$2$-superirreducibility of
   univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$", arXiv:2409.16206 (v2),
   https://arxiv.org/abs/2409.16206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Defs

import PaperLib.NumberTheory.Zsqrtd.GaussDivision
import PaperLib.NumberTheory.Zsqrtd.SignedPell
import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Non-Existence of Rational Points on the Elliptic Curve $y^2 = x^3 + 6$

This module proves unconditionally under standard Lean axioms that the Mordell elliptic curve
$E : y^2 = x^3 + 6$ (Cremona label `15552bp1`, cited in Remark 5.10 of Lara Du's paper
*$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*,
`arXiv:2409.16206v2`) has no affine rational points, i.e. $E(\mathbb{Q}) = \{\mathcal{O}\}$.

The proof is a self-contained $3$-descent using norm-Euclidean unique factorization in
$\mathbb{Z}[\sqrt{6}]$ (with fundamental unit $5 + 2\sqrt{6}$) and $\mathbb{Z}[\sqrt{-2}]$
(with units $\pm 1$), eliminating the non-trivial unit classes and the $3 \nmid b$ branch modulo
$9$ and descending strictly on the denominator parameter $w > 0$ of $v^2 = u^3 + 6 w^6$ in the
$3 \mid b$ branch.

## Main declarations

* `no_rat_sol_y2_eq_x3_add_6`: for all $x, y \in \mathbb{Q}$, $y^2 \neq x^3 + 6$.
* `weierstrassCurve_six_point_eq_zero`: every point on
  `(⟨0, 0, 0, 0, 6⟩ : WeierstrassCurve ℚ).toAffine.Point` is the point at infinity `0`.

## Source correspondence

* Section 5, Remark 5.10 (`y^2 = x^3 + 6` has no affine rational points):
  `no_rat_sol_y2_eq_x3_add_6`, `weierstrassCurve_six_point_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_16206

section ZsqrtdSixAndNegTwo

private lemma not_isSquare_six : ¬ IsSquare (6 : ℤ) := by
  rintro ⟨r, hr⟩
  have h1 : -3 ≤ r := by nlinarith
  have h2 : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

private lemma norm_zsqrtd_six_eq_zero_iff (z : ℤ√6) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hEq : z.re ^ 2 = 6 * z.im ^ 2 := by
      have hn : z.re * z.re - 6 * z.im * z.im = 0 := h
      linear_combination hn
    by_cases him : z.im = 0
    · have hre : z.re = 0 := by nlinarith
      exact Zsqrtd.ext hre him
    · exfalso
      set q : ℚ := (z.re : ℚ) / z.im
      have hq2 : q ^ 2 = 6 := by
        dsimp only [q]
        have himQ : (z.im : ℚ) ≠ 0 := Int.cast_ne_zero.mpr him
        have hEqQ : (z.re : ℚ) ^ 2 = 6 * (z.im : ℚ) ^ 2 := by exact_mod_cast hEq
        field_simp
        linear_combination hEqQ
      have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have hnum : (q.num : ℚ) ^ 2 = 6 * (q.den : ℚ) ^ 2 := by
        rw [← q.num_div_den] at hq2
        field_simp at hq2
        linear_combination hq2
      have hint : q.num ^ 2 = 6 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
      have h3num : (3 : ℤ) ∣ q.num := by
        have h3sq : (3 : ℤ) ∣ q.num ^ 2 := ⟨2 * (q.den : ℤ) ^ 2, by linear_combination hint⟩
        exact Int.prime_three.dvd_of_dvd_pow h3sq
      obtain ⟨k, hk⟩ := h3num
      have h3den : (3 : ℤ) ∣ (q.den : ℤ) := by
        have h3sq : (3 : ℤ) ∣ (q.den : ℤ) ^ 2 := by
          have h2 : 3 * k ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
            rw [hk] at hint
            ring_nf at hint ⊢
            omega
          have h2d : (3 : ℤ) ∣ 2 * (q.den : ℤ) ^ 2 := ⟨k ^ 2, h2.symm⟩
          exact (Int.prime_three.dvd_mul.mp h2d).resolve_left (by decide)
        exact Int.prime_three.dvd_of_dvd_pow h3sq
      have h3n : 3 ∣ q.num.natAbs := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
      have h3d : 3 ∣ q.den := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr h3den
      have h31 : 3 ∣ 1 := q.reduced ▸ Nat.dvd_gcd h3n h3d
      omega
  · rintro rfl
    simp [Zsqrtd.norm]

private theorem instIsDomainZsqrtdSix : IsDomain (ℤ√6) :=
  let h : NoZeroDivisors (ℤ√6) := ⟨fun {a b} hab => by
    have hn : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((norm_zsqrtd_six_eq_zero_iff a).mp ha)
    · exact Or.inr ((norm_zsqrtd_six_eq_zero_iff b).mp hb)⟩
  @NoZeroDivisors.to_isDomain (ℤ√6) _ _ h

attribute [local instance] instIsDomainZsqrtdSix

private lemma not_twentyFour_mul_sq_eq_five (s : ℚ) : 24 * s ^ 2 ≠ 5 := by
  intro h
  have hden : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_ne_zero
  have hq : 24 * (s.num : ℚ) ^ 2 = 5 * (s.den : ℚ) ^ 2 := by
    rw [← s.num_div_den] at h
    field_simp at h
    linear_combination h
  have hint : 24 * s.num ^ 2 = 5 * (s.den : ℤ) ^ 2 := by exact_mod_cast hq
  have h3den : (3 : ℤ) ∣ (s.den : ℤ) := by
    have h3sq : (3 : ℤ) ∣ 5 * (s.den : ℤ) ^ 2 := ⟨8 * s.num ^ 2, by linarith⟩
    exact Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_mul.mp h3sq).resolve_left (by decide))
  obtain ⟨k, hk⟩ := h3den
  have h3num : (3 : ℤ) ∣ s.num := by
    have h24 : 3 * (8 * s.num ^ 2) = 3 * (15 * k ^ 2) := by
      calc 3 * (8 * s.num ^ 2) = 24 * s.num ^ 2 := by ring
        _ = 5 * (s.den : ℤ) ^ 2 := hint
        _ = 5 * (3 * k) ^ 2 := by rw [hk]
        _ = 3 * (15 * k ^ 2) := by ring
    have h8 : 8 * s.num ^ 2 = 3 * (5 * k ^ 2) := by
      have := mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h24
      linarith
    have h3sq : (3 : ℤ) ∣ 8 * s.num ^ 2 := ⟨5 * k ^ 2, h8⟩
    exact Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_mul.mp h3sq).resolve_left (by decide))
  have h3n : 3 ∣ s.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h3num
  have h3d : 3 ∣ s.den := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
  have h31 : 3 ∣ 1 := s.reduced ▸ Nat.dvd_gcd h3n h3d
  omega

private lemma exists_norm_sub_lt_one_six (x y : ℚ) :
    ∃ m n : ℤ, |(x - m) ^ 2 - 6 * (y - n) ^ 2| < 1 := by
  let m : ℤ := ⌊x + 1 / 2⌋
  let n : ℤ := ⌊y + 1 / 2⌋
  let r : ℚ := x - m
  let s : ℚ := y - n
  have hr_ge : -(1 / 2 : ℚ) ≤ r := by
    have h := Int.floor_le (x + 1 / 2)
    dsimp only [r, m]
    linarith
  have hr_lt : r < 1 / 2 := by
    have h := Int.lt_floor_add_one (x + 1 / 2)
    dsimp only [r, m]
    linarith
  have hs_ge : -(1 / 2 : ℚ) ≤ s := by
    have h := Int.floor_le (y + 1 / 2)
    dsimp only [s, n]
    linarith
  have hs_lt : s < 1 / 2 := by
    have h := Int.lt_floor_add_one (y + 1 / 2)
    dsimp only [s, n]
    linarith
  have hr_sq : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hs_sq : s ^ 2 ≤ 1 / 4 := by nlinarith
  by_cases hsmall : 6 * s ^ 2 < r ^ 2 + 1
  · refine ⟨m, n, abs_lt.mpr ⟨?_, ?_⟩⟩
    · linarith
    · nlinarith
  · push Not at hsmall
    by_cases hr_nonneg : 0 ≤ r
    · refine ⟨m - 1, n, abs_lt.mpr ⟨?_, ?_⟩⟩
      · have hrew : x - ((m - 1 : ℤ) : ℚ) = r + 1 := by push_cast; dsimp only [r]; ring
        rw [hrew]
        nlinarith
      · have hrew : x - ((m - 1 : ℤ) : ℚ) = r + 1 := by push_cast; dsimp only [r]; ring
        rw [hrew]
        nlinarith
    · refine ⟨m + 1, n, abs_lt.mpr ⟨?_, ?_⟩⟩
      · have hrew : x - ((m + 1 : ℤ) : ℚ) = r - 1 := by push_cast; dsimp only [r]; ring
        rw [hrew]
        nlinarith
      · have hrew : x - ((m + 1 : ℤ) : ℚ) = r - 1 := by push_cast; dsimp only [r]; ring
        rw [hrew]
        have hle : (r - 1) ^ 2 - 6 * s ^ 2 ≤ 1 := by nlinarith
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hr_eq : r = -(1 / 2 : ℚ) := by nlinarith
          have hs_eq : 24 * s ^ 2 = 5 := by rw [hr_eq] at heq; linarith
          exact not_twentyFour_mul_sq_eq_five s hs_eq

private lemma isEuclideanFunction_zsqrtd_six :
    EuclideanDomain.IsEuclideanFunction (fun z : ℤ√6 ↦ z.norm.natAbs) := by
  rw [EuclideanDomain.isEuclideanFunction_iff]
  intro a b _ hb
  have hbn : b.norm ≠ 0 := fun h => hb ((norm_zsqrtd_six_eq_zero_iff b).mp h)
  have hbnQ : (b.norm : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbn
  let x : ℚ := ((a * star b).re : ℚ) / b.norm
  let y : ℚ := ((a * star b).im : ℚ) / b.norm
  obtain ⟨m, n, hlt⟩ := exists_norm_sub_lt_one_six x y
  let q : ℤ√6 := ⟨m, n⟩
  let r : ℤ√6 := a - q * b
  refine ⟨q, r, by simp [r], Or.inr ?_⟩
  have hmul_star : r * star b = ⟨(a * star b).re - m * b.norm, (a * star b).im - n * b.norm⟩ := by
    have hbs : b * star b = (b.norm : ℤ√6) := by
      ext <;> simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    have hr_eq : r * star b = a * star b - q * (b * star b) := by dsimp only [r]; ring
    rw [hr_eq, hbs]
    ext <;> simp [q, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  have hnorm_Z : (r * star b).norm =
      ((a * star b).re - m * b.norm) ^ 2 - 6 * ((a * star b).im - n * b.norm) ^ 2 := by
    rw [hmul_star]
    simp only [Zsqrtd.norm]
    ring
  have hnorm_Q : ((r * star b).norm : ℚ) =
      (b.norm : ℚ) ^ 2 * ((x - m) ^ 2 - 6 * (y - n) ^ 2) := by
    rw [hnorm_Z]
    push_cast
    dsimp only [x, y]
    field_simp
  have hnorm_prod : ((r * star b).norm : ℚ) = (r.norm : ℚ) * (b.norm : ℚ) := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
    push_cast
    rfl
  have hr_abs : |(r.norm : ℚ)| < |(b.norm : ℚ)| := by
    have habs_eq : |(r.norm : ℚ)| * |(b.norm : ℚ)| =
        |(b.norm : ℚ)| * (|(b.norm : ℚ)| * |(x - m) ^ 2 - 6 * (y - n) ^ 2|) := by
      rw [← abs_mul, ← hnorm_prod, hnorm_Q, abs_mul, abs_pow, sq, mul_assoc]
    have hpos : (0 : ℚ) < |(b.norm : ℚ)| := abs_pos.mpr hbnQ
    have hmul_lt : |(b.norm : ℚ)| * |(x - m) ^ 2 - 6 * (y - n) ^ 2| < |(b.norm : ℚ)| * 1 :=
      mul_lt_mul_of_pos_left hlt hpos
    rw [mul_one] at hmul_lt
    have hprod_lt : |(r.norm : ℚ)| * |(b.norm : ℚ)| < |(b.norm : ℚ)| * |(b.norm : ℚ)| := by
      rw [habs_eq]
      exact mul_lt_mul_of_pos_left hmul_lt hpos
    exact lt_of_mul_lt_mul_right hprod_lt hpos.le
  have hr_absZ : |r.norm| < |b.norm| := by exact_mod_cast hr_abs
  zify
  simpa [Int.natCast_natAbs] using hr_absZ

@[instance_reducible]
private noncomputable def instEuclideanDomainZsqrtdSix : EuclideanDomain (ℤ√6) :=
  isEuclideanFunction_zsqrtd_six.toEuclideanDomain

attribute [local instance] instEuclideanDomainZsqrtdSix

private lemma fundX_and_fundY_six : Pell.fundX 6 = 5 ∧ Pell.fundY 6 = 2 := by
  refine Pell.fundX_and_fundY_eq_of_forall_lt (d := 6) (x := 5) (y := 2) (by decide)
    (by rw [Pell.isSignedPellSolution_iff]; decide) (by decide) (by decide) ?_
  intro x' hx1 hx5 y' hy1 hy2
  rw [Pell.isSignedPellSolution_iff]
  interval_cases y'
  interval_cases x' <;> omega

private lemma fundZsqrtd_six : Pell.fundZsqrtd 6 = ⟨5, 2⟩ := by
  rw [Pell.fundZsqrtd_def, fundX_and_fundY_six.1, fundX_and_fundY_six.2]

private lemma zsqrtd_six_unit_eq_cube_or_fund_mul_cube {u : ℤ√6} (hu : IsUnit u) :
    ∃ v : ℤ√6, u = v ^ 3 ∨ u = ⟨5, 2⟩ * v ^ 3 ∨ u = ⟨5, -2⟩ * v ^ 3 := by
  have hsol : Pell.IsSignedPellSolution 6 u.re u.im :=
    Zsqrtd.isUnit_iff_isSignedPellSolution.mp hu
  have hnorm1 : u.re ^ 2 - 6 * u.im ^ 2 = 1 := by
    rcases Pell.isSignedPellSolution_iff.mp hsol with h1 | hm1
    · exact h1
    · exfalso
      set r := u.re % 3
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
      have hr3 : r < 3 := Int.emod_lt_of_pos _ (by decide)
      have hre_eq : u.re = 3 * (u.re / 3) + r := by omega
      have hsq : u.re ^ 2 + 1 = 3 * (3 * (u.re / 3) ^ 2 + 2 * (u.re / 3) * r) + (r ^ 2 + 1) := by
        conv_lhs => rw [hre_eq]
        ring
      have h6 : u.re ^ 2 + 1 = 6 * u.im ^ 2 := by linarith
      interval_cases r <;> omega
  have hpow_reduce : ∀ (ε : ℤ√6) (hε : ε = ⟨5, 2⟩ ∨ ε = ⟨5, -2⟩) (k : ℕ),
      ∃ v : ℤ√6, ε ^ k = v ^ 3 ∨ ε ^ k = ⟨5, 2⟩ * v ^ 3 ∨ ε ^ k = ⟨5, -2⟩ * v ^ 3 := by
    intro ε hε k
    have hmul1 : (⟨5, 2⟩ : ℤ√6) * ⟨5, -2⟩ = 1 := by ext <;> decide
    have hmul2 : (⟨5, -2⟩ : ℤ√6) * ⟨5, 2⟩ = 1 := by ext <;> decide
    set q := k / 3
    set r := k % 3
    have hk : k = q * 3 + r := by omega
    have hr : r < 3 := Nat.mod_lt k (by decide)
    rw [hk, pow_add, pow_mul]
    interval_cases r
    · exact ⟨ε ^ q, Or.inl (by simp)⟩
    · rcases hε with rfl | rfl
      · exact ⟨⟨5, 2⟩ ^ q, Or.inr (Or.inl (by ring))⟩
      · exact ⟨⟨5, -2⟩ ^ q, Or.inr (Or.inr (by ring))⟩
    · rcases hε with rfl | rfl
      · refine ⟨⟨5, 2⟩ ^ (q + 1), Or.inr (Or.inr ?_)⟩
        calc ((⟨5, 2⟩ : ℤ√6) ^ q) ^ 3 * ⟨5, 2⟩ ^ 2
            = ((⟨5, 2⟩ : ℤ√6) ^ q) ^ 3 * (⟨5, -2⟩ * ⟨5, 2⟩) * ⟨5, 2⟩ ^ 2 := by rw [hmul2, mul_one]
          _ = ⟨5, -2⟩ * (⟨5, 2⟩ ^ (q + 1)) ^ 3 := by ring
      · refine ⟨⟨5, -2⟩ ^ (q + 1), Or.inr (Or.inl ?_)⟩
        calc ((⟨5, -2⟩ : ℤ√6) ^ q) ^ 3 * ⟨5, -2⟩ ^ 2
            = ((⟨5, -2⟩ : ℤ√6) ^ q) ^ 3 * (⟨5, 2⟩ * ⟨5, -2⟩) * ⟨5, -2⟩ ^ 2 := by rw [hmul1, mul_one]
          _ = ⟨5, 2⟩ * (⟨5, -2⟩ ^ (q + 1)) ^ 3 := by ring
  have hneg_wrap : ∀ {w : ℤ√6},
      (∃ v : ℤ√6, w = v ^ 3 ∨ w = ⟨5, 2⟩ * v ^ 3 ∨ w = ⟨5, -2⟩ * v ^ 3) →
      ∃ v : ℤ√6, -w = v ^ 3 ∨ -w = ⟨5, 2⟩ * v ^ 3 ∨ -w = ⟨5, -2⟩ * v ^ 3 := by
    rintro w ⟨v, hw | hw | hw⟩
    · exact ⟨-v, Or.inl (by rw [hw]; ring)⟩
    · exact ⟨-v, Or.inr (Or.inl (by rw [hw]; ring))⟩
    · exact ⟨-v, Or.inr (Or.inr (by rw [hw]; ring))⟩
  have hpos_re : ∀ {w : ℤ√6}, 1 ≤ w.re → Pell.IsSignedPellSolution 6 w.re w.im →
      ∃ v : ℤ√6, w = v ^ 3 ∨ w = ⟨5, 2⟩ * v ^ 3 ∨ w = ⟨5, -2⟩ * v ^ 3 := by
    intro w hre hwsol
    rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
    · have hw' : 1 ≤ w.re ∧ 1 ≤ -w.im ∧ Pell.IsSignedPellSolution 6 w.re (-w.im) :=
        ⟨hre, by omega, hwsol.neg_right⟩
      obtain ⟨k, _, hkx, hky⟩ :=
        (Pell.isSignedPellSolution_pos_iff_exists_pell (by decide) not_isSquare_six).mp hw'
      have hstar : star w = (⟨5, 2⟩ : ℤ√6) ^ k := by
        apply Zsqrtd.ext
        · simpa [Zsqrtd.re_star, Pell.pellX_def, fundZsqrtd_six] using hkx
        · simpa [Zsqrtd.im_star, Pell.pellY_def, fundZsqrtd_six] using hky
      have hw_eq : w = (⟨5, -2⟩ : ℤ√6) ^ k := by
        have := congrArg star hstar
        simpa [star_pow, Zsqrtd.star_mk] using this
      rw [hw_eq]
      exact hpow_reduce ⟨5, -2⟩ (Or.inr rfl) k
    · have hre1 : w.re = 1 := by
        rcases Pell.isSignedPellSolution_iff.mp hwsol with h1 | hm1
        · rw [hzero] at h1; nlinarith
        · rw [hzero] at hm1; nlinarith
      exact ⟨1, Or.inl (by ext <;> simp [hre1, hzero])⟩
    · have hw' : 1 ≤ w.re ∧ 1 ≤ w.im ∧ Pell.IsSignedPellSolution 6 w.re w.im :=
        ⟨hre, by omega, hwsol⟩
      obtain ⟨k, _, hkx, hky⟩ :=
        (Pell.isSignedPellSolution_pos_iff_exists_pell (by decide) not_isSquare_six).mp hw'
      have hw_eq : w = (⟨5, 2⟩ : ℤ√6) ^ k := by
        apply Zsqrtd.ext
        · simpa [Pell.pellX_def, fundZsqrtd_six] using hkx
        · simpa [Pell.pellY_def, fundZsqrtd_six] using hky
      rw [hw_eq]
      exact hpow_reduce ⟨5, 2⟩ (Or.inl rfl) k
  rcases lt_trichotomy u.re 0 with hneg | hzero | hpos
  · have := hpos_re (w := -u) (by simp; omega) (by simpa using hsol.neg_left.neg_right)
    simpa using hneg_wrap this
  · exfalso; rw [hzero] at hnorm1; nlinarith
  · exact hpos_re (by omega) hsol

private lemma isUnit_zsqrtd_neg_two_iff (u : ℤ√(-2)) : IsUnit u ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hn : u.norm * v.norm = 1 := by rw [← Zsqrtd.norm_mul, hv, Zsqrtd.norm_one]
    have hnorm_def : u.norm = u.re ^ 2 + 2 * u.im ^ 2 := by
      simp only [Zsqrtd.norm]; ring
    have hu1 : u.norm = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hn with ⟨h1, _⟩ | ⟨hm1, _⟩
      · exact h1
      · nlinarith
    have him0 : u.im = 0 := by nlinarith
    have hre : u.re = 1 ∨ u.re = -1 := by
      have hsq : u.re ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    rcases hre with h1 | hm1
    · exact Or.inl (Zsqrtd.ext h1 him0)
    · exact Or.inr (Zsqrtd.ext hm1 him0)
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

private lemma isUnit_zsqrtd_neg_two_of_norm_eq_one {u : ℤ√(-2)} (hu : u.norm = 1) : IsUnit u := by
  have hnorm_def : u.norm = u.re ^ 2 + 2 * u.im ^ 2 := by simp only [Zsqrtd.norm]; ring
  have him0 : u.im = 0 := by nlinarith
  have hsq : u.re ^ 2 = 1 := by nlinarith
  rw [isUnit_zsqrtd_neg_two_iff]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact Or.inl (Zsqrtd.ext h him0)
  · exact Or.inr (Zsqrtd.ext h him0)

end ZsqrtdSixAndNegTwo

section DescentHelpers

attribute [local instance] instIsDomainZsqrtdSix instEuclideanDomainZsqrtdSix

@[instance_reducible]
private noncomputable def instEuclideanDomainZsqrtdNegTwo : EuclideanDomain (ℤ√(-2)) :=
  Zsqrtd.euclideanDomainOfGeNegTwo (by decide) (by decide)

attribute [local instance] instEuclideanDomainZsqrtdNegTwo

private lemma exists_cube_of_coprime_mul_eq_cube_int {a b c : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs)
    (h : a * b = c ^ 3) : ∃ x y : ℤ, a = x ^ 3 ∧ b = y ^ 3 := by
  have hcop' : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr hcop
  obtain ⟨x, hx⟩ := exists_associated_pow_of_mul_eq_pow' hcop' h
  obtain ⟨y, hy⟩ := exists_associated_pow_of_mul_eq_pow' hcop'.symm (mul_comm a b ▸ h)
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  rcases Int.isUnit_iff.mp u.isUnit with hu1 | hum1
  · rcases Int.isUnit_iff.mp v.isUnit with hv1 | hvm1
    · exact ⟨x, y, by rw [← hu, hu1, mul_one], by rw [← hv, hv1, mul_one]⟩
    · exact ⟨x, -y, by rw [← hu, hu1, mul_one], by rw [← hv, hvm1]; ring⟩
  · rcases Int.isUnit_iff.mp v.isUnit with hv1 | hvm1
    · exact ⟨-x, y, by rw [← hu, hum1]; ring, by rw [← hv, hv1, mul_one]⟩
    · exact ⟨-x, -y, by rw [← hu, hum1]; ring, by rw [← hv, hvm1]; ring⟩

private lemma exists_cube_of_zsqrtd_neg_two_eq_cube {z : ℤ√(-2)} {d : ℤ}
    (hodd : z.norm % 2 ≠ 0)
    (hcop_ab : Nat.Coprime z.re.natAbs z.im.natAbs)
    (hnorm : z * star z = (d : ℤ√(-2)) ^ 3) :
    ∃ s t : ℤ, z = (⟨s, t⟩ : ℤ√(-2)) ^ 3 := by
  have hgcd_unit : IsUnit (EuclideanDomain.gcd z (star z)) := by
    set g := EuclideanDomain.gcd z (star z)
    have hgz : g ∣ z := EuclideanDomain.gcd_dvd_left z (star z)
    have hgzs : g ∣ star z := EuclideanDomain.gcd_dvd_right z (star z)
    have hg_add : g ∣ z + star z := dvd_add hgz hgzs
    have hg_sub : g ∣ z - star z := dvd_sub hgz hgzs
    have hgn_z : g.norm ∣ z.norm := by
      obtain ⟨q, hq⟩ := hgz; exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
    have hgn_add : g.norm ∣ 4 * z.re ^ 2 := by
      obtain ⟨q, hq⟩ := hg_add
      refine ⟨q.norm, ?_⟩
      have h1 : (z + star z).norm = 4 * z.re ^ 2 := by
        simp only [Zsqrtd.norm, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star, Zsqrtd.im_star]; ring
      rw [← h1, hq, Zsqrtd.norm_mul]
    have hgn_sub : g.norm ∣ 8 * z.im ^ 2 := by
      obtain ⟨q, hq⟩ := hg_sub
      refine ⟨q.norm, ?_⟩
      have h1 : (z - star z).norm = 8 * z.im ^ 2 := by
        simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star]; ring
      rw [← h1, hq, Zsqrtd.norm_mul]
    have hgn_nonneg : 0 ≤ g.norm := by
      simp only [Zsqrtd.norm]
      nlinarith [mul_self_nonneg g.re, mul_self_nonneg g.im]
    have hgn_pos : 0 < g.norm := by
      by_contra hle
      have h0 : g.norm = 0 := by omega
      have hzn0 : z.norm = 0 := by obtain ⟨k, hk⟩ := hgn_z; rw [h0, zero_mul] at hk; exact hk
      omega
    by_contra hnu
    have hgn_ne1 : g.norm ≠ 1 := fun h1 => hnu (isUnit_zsqrtd_neg_two_of_norm_eq_one h1)
    have hgn_ge2 : 2 ≤ g.norm.natAbs := by omega
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : g.norm.natAbs ≠ 1)
    have hp_gn : (p : ℤ) ∣ g.norm := by
      have := Int.natCast_dvd_natCast.mpr hpg
      rwa [Int.natAbs_of_nonneg hgn_nonneg] at this
    have hp_z : (p : ℤ) ∣ z.norm := hp_gn.trans hgn_z
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hp_z
      omega
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_re : (p : ℤ) ∣ z.re := by
      have h1 : (p : ℤ) ∣ 4 * z.re ^ 2 := hp_gn.trans hgn_add
      have h2 : (p : ℤ) ∣ z.re ^ 2 := (hpZ.dvd_mul.mp h1).resolve_left fun hd => by
        have hdN : p ∣ 4 := Int.natCast_dvd_natCast.mp hd
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (n := 2) hdN)
        exact hp2 this
      exact hpZ.dvd_of_dvd_pow h2
    have hp_im : (p : ℤ) ∣ z.im := by
      have h1 : (p : ℤ) ∣ 8 * z.im ^ 2 := hp_gn.trans hgn_sub
      have h2 : (p : ℤ) ∣ z.im ^ 2 := (hpZ.dvd_mul.mp h1).resolve_left fun hd => by
        have hdN : p ∣ 8 := Int.natCast_dvd_natCast.mp hd
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (n := 3) hdN)
        exact hp2 this
      exact hpZ.dvd_of_dvd_pow h2
    have hp_reN : p ∣ z.re.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hp_re
    have hp_imN : p ∣ z.im.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hp_im
    exact hp.not_dvd_one (hcop_ab ▸ Nat.dvd_gcd hp_reN hp_imN)
  have hcop : IsCoprime z (star z) := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab z (star z)
    obtain ⟨u, hu⟩ := hgcd_unit.exists_left_inv
    refine ⟨u * EuclideanDomain.gcdA z (star z), u * EuclideanDomain.gcdB z (star z), ?_⟩
    calc
      u * EuclideanDomain.gcdA z (star z) * z + u * EuclideanDomain.gcdB z (star z) * star z
          = u * (z * EuclideanDomain.gcdA z (star z) + star z * EuclideanDomain.gcdB z (star z)) :=
        by ring
      _ = u * EuclideanDomain.gcd z (star z) := by congr 1; exact hbez.symm
      _ = 1 := hu
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop hnorm
  obtain ⟨u, hu⟩ := hw
  rcases (isUnit_zsqrtd_neg_two_iff u).mp u.isUnit with hu1 | hum1
  · refine ⟨w.re, w.im, ?_⟩
    rw [← hu, hu1, mul_one]
  · refine ⟨-w.re, -w.im, ?_⟩
    have hw_neg : (⟨-w.re, -w.im⟩ : ℤ√(-2)) = -w := by ext <;> simp
    rw [hw_neg, ← hu, hum1]
    ring

private lemma no_sol_case_three_not_dvd {a b c d₁ : ℤ}
    (hodd_a : a % 2 ≠ 0) (h3a : ¬ (3 : ℤ) ∣ a) (h3b : ¬ (3 : ℤ) ∣ b)
    (hcop : Nat.Coprime a.natAbs b.natAbs)
    (hb : b = c ^ 3) (hnorm : a ^ 2 + 2 * b ^ 2 = 9 * d₁ ^ 3) : False := by
  have hmain : ∀ a' : ℤ, a' % 2 ≠ 0 → ¬ (3 : ℤ) ∣ a' →
      Nat.Coprime a'.natAbs b.natAbs → a' ^ 2 + 2 * b ^ 2 = 9 * d₁ ^ 3 →
      (3 : ℤ) ∣ a' - b → False := by
    intro a' hodd' h3a' hcop' hnorm' hsub3
    have hadd3 : (3 : ℤ) ∣ a' + 2 * b := by
      obtain ⟨k, hk⟩ := hsub3
      exact ⟨k + b, by linarith⟩
    have hba3 : (3 : ℤ) ∣ b - a' := by
      obtain ⟨k, hk⟩ := hsub3
      exact ⟨-k, by linarith⟩
    obtain ⟨u₁, hu₁⟩ := hadd3
    obtain ⟨v₁, hv₁⟩ := hba3
    have hz1_norm : u₁ ^ 2 + 2 * v₁ ^ 2 = 3 * d₁ ^ 3 := by
      have h9 : 9 * (u₁ ^ 2 + 2 * v₁ ^ 2) = 3 * (a' ^ 2 + 2 * b ^ 2) := by
        linear_combination (a' + 2 * b + 3 * u₁) * hu₁.symm + 2 * (b - a' + 3 * v₁) * hv₁.symm
      linarith
    have hnot_add : ¬ (3 : ℤ) ∣ u₁ + v₁ := by
      intro ⟨t, ht⟩
      have h3b' : (3 : ℤ) ∣ b := ⟨t, by linarith⟩
      exact h3b h3b'
    have hsub3_1 : (3 : ℤ) ∣ u₁ - v₁ := by
      have hprod : (3 : ℤ) ∣ (u₁ - v₁) * (u₁ + v₁) :=
        ⟨d₁ ^ 3 - v₁ ^ 2, by linear_combination hz1_norm⟩
      exact (Int.prime_three.dvd_mul.mp hprod).resolve_right hnot_add
    have hadd3_1 : (3 : ℤ) ∣ u₁ + 2 * v₁ := by
      obtain ⟨k, hk⟩ := hsub3_1
      exact ⟨k + v₁, by linarith⟩
    have hba3_1 : (3 : ℤ) ∣ v₁ - u₁ := by
      obtain ⟨k, hk⟩ := hsub3_1
      exact ⟨-k, by linarith⟩
    obtain ⟨u₂, hu₂⟩ := hadd3_1
    obtain ⟨v₂, hv₂⟩ := hba3_1
    let z₂ : ℤ√(-2) := ⟨u₂, v₂⟩
    have hz2_norm : u₂ ^ 2 + 2 * v₂ ^ 2 = d₁ ^ 3 := by
      have h9 : 9 * (u₂ ^ 2 + 2 * v₂ ^ 2) = 3 * (u₁ ^ 2 + 2 * v₁ ^ 2) := by
        linear_combination (u₁ + 2 * v₁ + 3 * u₂) * hu₂.symm + 2 * (v₁ - u₁ + 3 * v₂) * hv₂.symm
      linarith
    have hz_eq : (⟨a', b⟩ : ℤ√(-2)) = ⟨-1, 2⟩ * z₂ := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, z₂]
        linarith
      · simp only [Zsqrtd.im_mul, z₂]
        linarith
    have hz2_mul_star : z₂ * star z₂ = (d₁ : ℤ√(-2)) ^ 3 := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, z₂]
        rw [← Int.cast_pow, Zsqrtd.re_intCast]
        linear_combination hz2_norm
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, z₂]
        rw [← Int.cast_pow, Zsqrtd.im_intCast]
        ring
    have hz2_odd : z₂.norm % 2 ≠ 0 := by
      have h1 : z₂.norm = u₂ ^ 2 + 2 * v₂ ^ 2 := by simp [z₂, Zsqrtd.norm]; ring
      have h2 : (a' ^ 2 + 2 * b ^ 2) % 2 = 1 := by
        have ha1 : a' % 2 = 1 := by omega
        have hdiv : a' = 2 * (a' / 2) + 1 := by omega
        have hsq : a' ^ 2 = 4 * (a' / 2) ^ 2 + 4 * (a' / 2) + 1 := by
          conv_lhs => rw [hdiv]
          ring
        omega
      omega
    have hz2_cop : Nat.Coprime z₂.re.natAbs z₂.im.natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpu : (p : ℤ) ∣ u₂ := by
        have := Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_left _ _))
        exact Int.dvd_natAbs.mp this
      have hpv : (p : ℤ) ∣ v₂ := by
        have := Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_right _ _))
        exact Int.dvd_natAbs.mp this
      have hpa : (p : ℤ) ∣ a' := by
        obtain ⟨k₁, hk₁⟩ := hpu
        obtain ⟨k₂, hk₂⟩ := hpv
        refine ⟨-k₁ - 4 * k₂, ?_⟩
        have hre := congrArg Zsqrtd.re hz_eq
        simp only [Zsqrtd.re_mul, z₂] at hre
        linarith
      have hpb : (p : ℤ) ∣ b := by
        obtain ⟨k₁, hk₁⟩ := hpu
        obtain ⟨k₂, hk₂⟩ := hpv
        refine ⟨2 * k₁ - k₂, ?_⟩
        have him := congrArg Zsqrtd.im hz_eq
        simp only [Zsqrtd.im_mul, z₂] at him
        linarith
      have hpaN : p ∣ a'.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpa
      have hpbN : p ∣ b.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpb
      exact hp.not_dvd_one (hcop' ▸ Nat.dvd_gcd hpaN hpbN)
    obtain ⟨s, t, hst⟩ := exists_cube_of_zsqrtd_neg_two_eq_cube hz2_odd hz2_cop hz2_mul_star
    have hb_eq : c ^ 3 = 2 * s ^ 3 - 3 * s ^ 2 * t - 12 * s * t ^ 2 + 2 * t ^ 3 := by
      have him := congrArg Zsqrtd.im hz_eq
      rw [hst] at him
      have hcube_re : ((⟨s, t⟩ : ℤ√(-2)) ^ 3).re = s ^ 3 - 6 * s * t ^ 2 := by
        simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      have hcube_im : ((⟨s, t⟩ : ℤ√(-2)) ^ 3).im = 3 * s ^ 2 * t - 2 * t ^ 3 := by
        simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      simp only [Zsqrtd.im_mul] at him
      rw [hcube_re, hcube_im, hb] at him
      linarith
    have hc3_not : ¬ (3 : ℤ) ∣ c := fun hc => h3b (hb ▸ dvd_pow hc (by decide : 3 ≠ 0))
    have hc_mod : (c ^ 3) % 9 = 1 ∨ (c ^ 3) % 9 = 8 := by
      set r := c % 3
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
      have hr3 : r < 3 := Int.emod_lt_of_pos _ (by decide)
      have hc_eq : c = 3 * (c / 3) + r := by omega
      have hcube : c ^ 3 =
          9 * (3 * (c / 3) ^ 3 + 3 * (c / 3) ^ 2 * r + (c / 3) * r ^ 2) + r ^ 3 := by
        conv_lhs => rw [hc_eq]
        ring
      interval_cases r
      · exfalso; exact hc3_not ⟨c / 3, by omega⟩
      · left; omega
      · right; omega
    set rs := s % 3
    set rt := t % 3
    have hrs0 : 0 ≤ rs := Int.emod_nonneg _ (by decide)
    have hrs3 : rs < 3 := Int.emod_lt_of_pos _ (by decide)
    have hrt0 : 0 ≤ rt := Int.emod_nonneg _ (by decide)
    have hrt3 : rt < 3 := Int.emod_lt_of_pos _ (by decide)
    have hs_eq : s = 3 * (s / 3) + rs := by omega
    have ht_eq : t = 3 * (t / 3) + rt := by omega
    have hmod9 : (c ^ 3) % 9 =
        (2 * rs ^ 3 - 3 * rs ^ 2 * rt - 3 * rs * rt ^ 2 + 2 * rt ^ 3) % 9 := by
      have hdiff : 9 ∣
          (c ^ 3 - (2 * rs ^ 3 - 3 * rs ^ 2 * rt - 3 * rs * rt ^ 2 + 2 * rt ^ 3)) := by
        set qs := s / 3
        set qt := t / 3
        have hs_q : s = 3 * qs + rs := hs_eq
        have ht_q : t = 3 * qt + rt := ht_eq
        rw [hb_eq, hs_q, ht_q]
        refine ⟨6 * qs ^ 3 + 6 * qs ^ 2 * rs + 2 * qs * rs ^ 2
          - 3 * qs ^ 2 * (3 * qt + rt) - 2 * qs * rs * (3 * qt + rt)
          - rs ^ 2 * qt
          - 4 * qs * (3 * qt + rt) ^ 2 - 4 * rs * (3 * qt ^ 2 + 2 * qt * rt)
          - rs * rt ^ 2
          + 6 * qt ^ 3 + 6 * qt ^ 2 * rt + 2 * qt * rt ^ 2, ?_⟩
        ring
      obtain ⟨k, hk⟩ := hdiff
      omega
    rw [hmod9] at hc_mod
    interval_cases rs <;> interval_cases rt <;> omega
  have hprod : (3 : ℤ) ∣ (a - b) * (a + b) := ⟨3 * d₁ ^ 3 - b ^ 2, by linear_combination hnorm⟩
  rcases Int.prime_three.dvd_mul.mp hprod with hsub | hadd
  · exact hmain a hodd_a h3a hcop hnorm hsub
  · exact hmain (-a) (by omega) (fun ⟨k, hk⟩ => h3a ⟨-k, by linarith⟩)
      (by simpa using hcop) (by linear_combination hnorm) (by
        obtain ⟨k, hk⟩ := hadd; exact ⟨-k, by linarith⟩)

private lemma descent_step_case_three_dvd {w : ℕ} (hw : 0 < w) {a b : ℤ}
    (hodd_a : a % 2 ≠ 0) (h3a : ¬ (3 : ℤ) ∣ a) (h3b : (3 : ℤ) ∣ b) (hb_pos : 0 < b)
    (hcop_ab : Nat.Coprime a.natAbs b.natAbs)
    (hw_eq : (w : ℤ) ^ 3 = 3 * b * (a ^ 2 + 2 * b ^ 2)) :
    ∃ (m : ℕ) (u' v' : ℤ), m < w ∧ 0 < m ∧ Nat.Coprime u'.natAbs m ∧
      v' ^ 2 = u' ^ 3 + 6 * (m : ℤ) ^ 6 := by
  have hcop_3b : Nat.Coprime (3 * b).natAbs (a ^ 2 + 2 * b ^ 2).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp3b : (p : ℤ) ∣ 3 * b := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_left _ _)))
    have hpq : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_right _ _)))
    rcases hpZ.dvd_mul.mp hp3b with hp3 | hpb
    · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (Int.natCast_dvd_natCast.mp hp3)
      subst hp_eq
      have h3a2 : (3 : ℤ) ∣ a ^ 2 := by
        have h3b2 : (3 : ℤ) ∣ 2 * b ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow h3b (by decide : 2 ≠ 0)) 2
        simpa using dvd_sub hpq h3b2
      exact h3a (Int.prime_three.dvd_of_dvd_pow h3a2)
    · have hpa2 : (p : ℤ) ∣ a ^ 2 := by
        have hpb2 : (p : ℤ) ∣ 2 * b ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hpb (by decide : 2 ≠ 0)) 2
        simpa using dvd_sub hpq hpb2
      have hpa : (p : ℤ) ∣ a := hpZ.dvd_of_dvd_pow hpa2
      exact hp.not_dvd_one (hcop_ab ▸ Nat.dvd_gcd
        (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpa)
        (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpb))
  obtain ⟨c, d, hc, hd⟩ := exists_cube_of_coprime_mul_eq_cube_int hcop_3b hw_eq.symm
  have h3c : (3 : ℤ) ∣ c := Int.prime_three.dvd_of_dvd_pow ⟨b, hc.symm⟩
  obtain ⟨e, rfl⟩ := h3c
  have hb_e : b = 9 * e ^ 3 :=
    mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) (by linear_combination hc)
  have he_pos : 0 < e := by
    rcases lt_trichotomy e 0 with he0 | rfl | he0
    · exfalso
      have he3 : e ^ 3 < 0 := by nlinarith [sq_nonneg e]
      linarith
    · exfalso; simp at hb_e; omega
    · exact he0
  have hd_pos : 0 < d := by
    have ha2 : 0 < a ^ 2 + 2 * b ^ 2 := by
      have ha0 : a ≠ 0 := fun h => h3a (h ▸ dvd_zero 3)
      positivity
    rcases lt_trichotomy d 0 with hd0 | rfl | hd0
    · exfalso
      have hd3 : d ^ 3 < 0 := by nlinarith [sq_nonneg d]
      linarith
    · exfalso; simp at hd; omega
    · exact hd0
  have hw_ed : (w : ℤ) = 3 * e * d := by
    have hcube : (w : ℤ) ^ 3 = (3 * e * d) ^ 3 := by
      rw [hw_eq, hc, hd]; ring
    have hsub : ((w : ℤ) - 3 * e * d) *
        ((w : ℤ) ^ 2 + (w : ℤ) * (3 * e * d) + (3 * e * d) ^ 2) = 0 := by
      linear_combination hcube
    rcases mul_eq_zero.mp hsub with h1 | h2
    · linarith
    · exfalso
      have hw_posZ : (0 : ℤ) < (w : ℤ) := Int.natCast_pos.mpr hw
      have hed_pos : 0 < 3 * e * d := by positivity
      have hpos_sum : 0 < (w : ℤ) ^ 2 + (w : ℤ) * (3 * e * d) + (3 * e * d) ^ 2 := by positivity
      linarith
  let z : ℤ√(-2) := ⟨a, b⟩
  have hz_odd : z.norm % 2 ≠ 0 := by
    have h1 : z.norm = a ^ 2 + 2 * b ^ 2 := by simp [z, Zsqrtd.norm]; ring
    have ha1 : a % 2 = 1 := by omega
    have hdiv : a = 2 * (a / 2) + 1 := by omega
    have hsq : a ^ 2 = 4 * (a / 2) ^ 2 + 4 * (a / 2) + 1 := by
      conv_lhs => rw [hdiv]
      ring
    omega
  have hz_mul : z * star z = (d : ℤ√(-2)) ^ 3 := by
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, z]
      rw [← Int.cast_pow, Zsqrtd.re_intCast]
      linear_combination hd
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, z]
      rw [← Int.cast_pow, Zsqrtd.im_intCast]
      ring
  obtain ⟨s, t, hst⟩ := exists_cube_of_zsqrtd_neg_two_eq_cube hz_odd hcop_ab hz_mul
  have ha_st : a = s * (s ^ 2 - 6 * t ^ 2) := by
    have hre := congrArg Zsqrtd.re hst
    simp only [z, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre
    linear_combination hre
  have hb_st : b = t * (3 * s ^ 2 - 2 * t ^ 2) := by
    have him := congrArg Zsqrtd.im hst
    simp only [z, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at him
    linear_combination him
  have hcop_st : Nat.Coprime s.natAbs t.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hps : (p : ℤ) ∣ s := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_left _ _)))
    have hpt : (p : ℤ) ∣ t := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_right _ _)))
    have hpaN : p ∣ a.natAbs := by
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr (ha_st ▸ dvd_mul_of_dvd_left hps _)
    have hpbN : p ∣ b.natAbs := by
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr (hb_st ▸ dvd_mul_of_dvd_left hpt _)
    exact hp.not_dvd_one (hcop_ab ▸ Nat.dvd_gcd hpaN hpbN)
  have h3t : (3 : ℤ) ∣ t := by
    have h3prod : (3 : ℤ) ∣ t * (3 * s ^ 2 - 2 * t ^ 2) := hb_st ▸ h3b
    rcases Int.prime_three.dvd_mul.mp h3prod with ht | hq
    · exact ht
    · have h3t2 : (3 : ℤ) ∣ 2 * t ^ 2 := by
        obtain ⟨k, hk⟩ := hq; exact ⟨s ^ 2 - k, by linarith⟩
      exact Int.prime_three.dvd_of_dvd_pow
        ((Int.prime_three.dvd_mul.mp h3t2).resolve_left (by decide))
  obtain ⟨t₁, rfl⟩ := h3t
  have he_eq : t₁ * (s ^ 2 - 6 * t₁ ^ 2) = e ^ 3 :=
    mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0) (by linear_combination hb_st.symm.trans hb_e)
  have hcop_t1 : Nat.Coprime t₁.natAbs (s ^ 2 - 6 * t₁ ^ 2).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpt1 : (p : ℤ) ∣ t₁ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_left _ _)))
    have hpq : (p : ℤ) ∣ s ^ 2 - 6 * t₁ ^ 2 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_right _ _)))
    have hps2 : (p : ℤ) ∣ s ^ 2 := by
      have := dvd_add hpq (dvd_mul_of_dvd_right (dvd_pow hpt1 (by decide : 2 ≠ 0)) 6)
      simpa using this
    have hps : (p : ℤ) ∣ s := hpZ.dvd_of_dvd_pow hps2
    have hpt : (p : ℤ) ∣ 3 * t₁ := dvd_mul_of_dvd_right hpt1 3
    exact hp.not_dvd_one (hcop_st ▸ Nat.dvd_gcd
      (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hps)
      (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpt))
  obtain ⟨f, g, hf, hg⟩ := exists_cube_of_coprime_mul_eq_cube_int hcop_t1 he_eq
  have hfg_e : f * g = e := by
    have hcube : (f * g) ^ 3 = e ^ 3 := by rw [mul_pow, ← hf, ← hg, he_eq]
    have hsub : (f * g - e) * ((f * g) ^ 2 + (f * g) * e + e ^ 2) = 0 := by
      linear_combination hcube
    rcases mul_eq_zero.mp hsub with h1 | h2
    · linarith
    · exfalso
      have hpos_e : 0 < 3 * e ^ 2 := by positivity
      have hnn : 0 ≤ (2 * (f * g) + e) ^ 2 := sq_nonneg _
      have h4 : 4 * ((f * g) ^ 2 + (f * g) * e + e ^ 2) =
          (2 * (f * g) + e) ^ 2 + 3 * e ^ 2 := by ring
      linarith
  have hf_ne0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg_e; omega
  have hg_ne0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg_e; omega
  have hf_pos : 0 < f.natAbs := Int.natAbs_pos.mpr hf_ne0
  have hg_pos : 0 < g.natAbs := Int.natAbs_pos.mpr hg_ne0
  have hf_lt : f.natAbs < w := by
    have hw_abs : w = 3 * ((f.natAbs * g.natAbs) * d.natAbs) := by
      have := congrArg Int.natAbs hw_ed
      rw [← hfg_e] at this
      have h1 : w = 3 * (f.natAbs * g.natAbs) * d.natAbs := by
        simpa [Int.natAbs_mul] using this
      rw [h1, Nat.mul_assoc]
    have hd_abs : 1 ≤ d.natAbs := by omega
    have hle1 : f.natAbs ≤ f.natAbs * g.natAbs := Nat.le_mul_of_pos_right _ hg_pos
    have hle2 : f.natAbs * g.natAbs ≤ (f.natAbs * g.natAbs) * d.natAbs :=
      Nat.le_mul_of_pos_right _ hd_abs
    omega
  have hcop_gf : Nat.Coprime g.natAbs f.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpg' : (p : ℤ) ∣ g := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_left _ _)))
    have hpf' : (p : ℤ) ∣ f := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (hpg.trans (Nat.gcd_dvd_right _ _)))
    have hpt1 : (p : ℤ) ∣ t₁ := hf ▸ dvd_pow hpf' (by decide : 3 ≠ 0)
    have hps2 : (p : ℤ) ∣ s ^ 2 := by
      have h1 : (p : ℤ) ∣ g ^ 3 := dvd_pow hpg' (by decide : 3 ≠ 0)
      have h2 : (p : ℤ) ∣ 6 * t₁ ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow hpt1 (by decide : 2 ≠ 0)) 6
      have h3 := dvd_add (hg ▸ h1) h2
      simpa using h3
    have hps : (p : ℤ) ∣ s := hpZ.dvd_of_dvd_pow hps2
    exact hp.not_dvd_one (hcop_st ▸ Nat.dvd_gcd
      (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hps)
      (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_right hpt1 3)))
  have hnew_eq : s ^ 2 = g ^ 3 + 6 * (f.natAbs : ℤ) ^ 6 := by
    have hf6 : (f.natAbs : ℤ) ^ 6 = f ^ 6 := by
      calc (f.natAbs : ℤ) ^ 6 = ((f.natAbs : ℤ) ^ 2) ^ 3 := by ring
        _ = (f ^ 2) ^ 3 := by rw [Int.natAbs_sq]
        _ = f ^ 6 := by ring
    rw [hf6]
    linear_combination hg + 6 * (t₁ + f ^ 3) * hf
  exact ⟨f.natAbs, g, s, hf_lt, hf_pos, hcop_gf, hnew_eq⟩

private lemma no_int_sol_mordell_six :
    ∀ w : ℕ, 0 < w → ∀ u v : ℤ, Nat.Coprime u.natAbs w → v ^ 2 ≠ u ^ 3 + 6 * (w : ℤ) ^ 6 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw u v hcop heq
    have hcop_vw : Nat.Coprime v.natAbs w := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpv : (p : ℤ) ∣ v := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
        (hpg.trans (Nat.gcd_dvd_left _ _)))
      have hpw : (p : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr
        (hpg.trans (Nat.gcd_dvd_right _ _))
      have hpu3 : (p : ℤ) ∣ u ^ 3 := by
        have h1 : (p : ℤ) ∣ v ^ 2 := dvd_pow hpv (by decide : 2 ≠ 0)
        have h2 : (p : ℤ) ∣ 6 * (w : ℤ) ^ 6 :=
          dvd_mul_of_dvd_right (dvd_pow hpw (by decide : 6 ≠ 0)) 6
        have h3 : (p : ℤ) ∣ v ^ 2 - 6 * (w : ℤ) ^ 6 := dvd_sub h1 h2
        rwa [show v ^ 2 - 6 * (w : ℤ) ^ 6 = u ^ 3 by linarith] at h3
      have hpu : (p : ℤ) ∣ u := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpu3
      have hpuN : p ∣ u.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpu
      have hpwN : p ∣ w := hpg.trans (Nat.gcd_dvd_right _ _)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpuN hpwN)
    have h2v : ¬ (2 : ℤ) ∣ v := by
      intro ⟨k, hk⟩
      have h2u : (2 : ℤ) ∣ u := by
        have h2u3 : (2 : ℤ) ∣ u ^ 3 :=
          ⟨2 * k ^ 2 - 3 * (w : ℤ) ^ 6, by rw [hk] at heq; linear_combination -heq⟩
        exact Int.prime_two.dvd_of_dvd_pow h2u3
      obtain ⟨j, hj⟩ := h2u
      have h2w6 : (2 : ℤ) ∣ (w : ℤ) ^ 6 := by
        have heq' : 3 * (w : ℤ) ^ 6 = 2 * (k ^ 2 - 2 * j ^ 3) :=
          mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
            (by rw [hk, hj] at heq; linear_combination -heq)
        have h3w : (2 : ℤ) ∣ 3 * (w : ℤ) ^ 6 := ⟨k ^ 2 - 2 * j ^ 3, heq'⟩
        exact (Int.prime_two.dvd_mul.mp h3w).resolve_left (by decide)
      have h2w : 2 ∣ w := Int.natCast_dvd_natCast.mp (Int.prime_two.dvd_of_dvd_pow h2w6)
      have h2vN : 2 ∣ v.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
      have : 2 ∣ 1 := hcop_vw ▸ Nat.dvd_gcd h2vN h2w
      omega
    have h3v : ¬ (3 : ℤ) ∣ v := by
      intro ⟨k, hk⟩
      have h3u : (3 : ℤ) ∣ u := by
        have h3u3 : (3 : ℤ) ∣ u ^ 3 :=
          ⟨3 * k ^ 2 - 2 * (w : ℤ) ^ 6, by rw [hk] at heq; linear_combination -heq⟩
        exact Int.prime_three.dvd_of_dvd_pow h3u3
      obtain ⟨j, hj⟩ := h3u
      have h3w6 : (3 : ℤ) ∣ (w : ℤ) ^ 6 := by
        have h2eq : 2 * (w : ℤ) ^ 6 = 3 * (k ^ 2 - 3 * j ^ 3) :=
          mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
            (by rw [hk, hj] at heq; linear_combination -heq)
        have h2w : (3 : ℤ) ∣ 2 * (w : ℤ) ^ 6 := ⟨k ^ 2 - 3 * j ^ 3, h2eq⟩
        exact (Int.prime_three.dvd_mul.mp h2w).resolve_left (by decide)
      have h3w : 3 ∣ w := Int.natCast_dvd_natCast.mp (Int.prime_three.dvd_of_dvd_pow h3w6)
      have h3vN : 3 ∣ v.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
      have : 3 ∣ 1 := hcop_vw ▸ Nat.dvd_gcd h3vN h3w
      omega
    let α : ℤ√6 := ⟨v, (w : ℤ) ^ 3⟩
    have hα_mul : α * star α = (u : ℤ√6) ^ 3 := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, α]
        rw [← Int.cast_pow, Zsqrtd.re_intCast]
        linear_combination heq
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, α]
        rw [← Int.cast_pow, Zsqrtd.im_intCast]
        ring
    have hgcd_unit : IsUnit (EuclideanDomain.gcd α (star α)) := by
      set g := EuclideanDomain.gcd α (star α)
      have hgα : g ∣ α := EuclideanDomain.gcd_dvd_left α (star α)
      have hgαs : g ∣ star α := EuclideanDomain.gcd_dvd_right α (star α)
      have hgn_α : g.norm ∣ v ^ 2 - 6 * (w : ℤ) ^ 6 := by
        obtain ⟨q, hq⟩ := hgα
        refine ⟨q.norm, ?_⟩
        have h1 : α.norm = v ^ 2 - 6 * (w : ℤ) ^ 6 := by simp [α, Zsqrtd.norm]; ring
        rw [← h1, hq, Zsqrtd.norm_mul]
      have hgn_add : g.norm ∣ 4 * v ^ 2 := by
        obtain ⟨q, hq⟩ := dvd_add hgα hgαs
        refine ⟨q.norm, ?_⟩
        have h1 : (α + star α).norm = 4 * v ^ 2 := by
          simp [α, Zsqrtd.norm]; ring
        rw [← h1, hq, Zsqrtd.norm_mul]
      have hgn_sub : g.norm ∣ -24 * (w : ℤ) ^ 6 := by
        obtain ⟨q, hq⟩ := dvd_sub hgα hgαs
        refine ⟨q.norm, ?_⟩
        have h1 : (α - star α).norm = -24 * (w : ℤ) ^ 6 := by
          simp [α, Zsqrtd.norm]; ring
        rw [← h1, hq, Zsqrtd.norm_mul]
      have hgn_ne0 : g.norm ≠ 0 := by
        intro h0
        have hu0 : u = 0 := by
          obtain ⟨k, hk⟩ := hgn_α
          rw [h0, zero_mul] at hk
          have : u ^ 3 = 0 := by linarith
          exact eq_zero_of_pow_eq_zero this
        rw [hu0, zero_pow (by decide : 3 ≠ 0), zero_add] at heq
        have h2v_sq : (2 : ℤ) ∣ v ^ 2 := ⟨3 * (w : ℤ) ^ 6, by linarith⟩
        exact h2v (Int.prime_two.dvd_of_dvd_pow h2v_sq)
      by_contra hnu
      have hgn_ne1 : g.norm.natAbs ≠ 1 := by
        intro h1
        have hpm : g.norm = 1 ∨ g.norm = -1 := Int.natAbs_eq_iff.mp h1
        refine hnu (Zsqrtd.isUnit_iff_isSignedPellSolution.mpr
          (Pell.isSignedPellSolution_iff.mpr ?_))
        rcases hpm with hp1 | hm1
        · left; simp only [Zsqrtd.norm] at hp1; linear_combination hp1
        · right; simp only [Zsqrtd.norm] at hm1; linear_combination hm1
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgn_ne1
      have hp_gn : (p : ℤ) ∣ g.norm := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpg)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_α : (p : ℤ) ∣ v ^ 2 - 6 * (w : ℤ) ^ 6 := hp_gn.trans hgn_α
      have hp2 : p ≠ 2 := by
        rintro rfl
        have : (2 : ℤ) ∣ v ^ 2 := by
          obtain ⟨k, hk⟩ := hp_α
          exact ⟨k + 3 * (w : ℤ) ^ 6, by push_cast at hk; linarith⟩
        exact h2v (Int.prime_two.dvd_of_dvd_pow this)
      have hp3 : p ≠ 3 := by
        rintro rfl
        have : (3 : ℤ) ∣ v ^ 2 := by
          obtain ⟨k, hk⟩ := hp_α
          exact ⟨k + 2 * (w : ℤ) ^ 6, by push_cast at hk; linarith⟩
        exact h3v (Int.prime_three.dvd_of_dvd_pow this)
      have hp_v : (p : ℤ) ∣ v := by
        have h1 : (p : ℤ) ∣ 4 * v ^ 2 := hp_gn.trans hgn_add
        have h2 : (p : ℤ) ∣ v ^ 2 := (hpZ.dvd_mul.mp h1).resolve_left fun hd => by
          have hdN : p ∣ 4 := Int.natCast_dvd_natCast.mp hd
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (n := 2) hdN))
        exact hpZ.dvd_of_dvd_pow h2
      have hp_w : (p : ℤ) ∣ (w : ℤ) := by
        have h1 : (p : ℤ) ∣ (-24) * (w : ℤ) ^ 6 := hp_gn.trans hgn_sub
        have h2 : (p : ℤ) ∣ (w : ℤ) ^ 6 := (hpZ.dvd_mul.mp h1).resolve_left fun hd => by
          have hdN : p ∣ 24 := by
            have := Int.natAbs_dvd_natAbs.mpr hd
            exact_mod_cast this
          have h24 : 24 = 2 ^ 3 * 3 := by decide
          rw [h24] at hdN
          rcases hp.dvd_mul.mp hdN with h2 | h3
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              (hp.dvd_of_dvd_pow h2))
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
        exact hpZ.dvd_of_dvd_pow h2
      have hp_vN : p ∣ v.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hp_v
      have hp_wN : p ∣ w := Int.natCast_dvd_natCast.mp hp_w
      exact hp.not_dvd_one (hcop_vw ▸ Nat.dvd_gcd hp_vN hp_wN)
    have hcop_α : IsCoprime α (star α) := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab α (star α)
      obtain ⟨u₀, hu₀⟩ := hgcd_unit.exists_left_inv
      refine ⟨u₀ * EuclideanDomain.gcdA α (star α), u₀ * EuclideanDomain.gcdB α (star α), ?_⟩
      calc
        u₀ * EuclideanDomain.gcdA α (star α) * α +
            u₀ * EuclideanDomain.gcdB α (star α) * star α
            = u₀ * (α * EuclideanDomain.gcdA α (star α) +
              star α * EuclideanDomain.gcdB α (star α)) := by ring
        _ = u₀ * EuclideanDomain.gcd α (star α) := by congr 1; exact hbez.symm
        _ = 1 := hu₀
    obtain ⟨γ, hγ⟩ := exists_associated_pow_of_mul_eq_pow' hcop_α hα_mul
    obtain ⟨η, hη⟩ := hγ
    obtain ⟨δ, hδ⟩ := zsqrtd_six_unit_eq_cube_or_fund_mul_cube η.isUnit
    let γ' : ℤ√6 := γ * δ
    set a : ℤ := γ'.re
    set b : ℤ := γ'.im
    have hcube_re : (γ' ^ 3).re = a ^ 3 + 18 * a * b ^ 2 := by
      simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, a, b]; ring
    have hcube_im : (γ' ^ 3).im = 3 * a ^ 2 * b + 6 * b ^ 3 := by
      simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, a, b]; ring
    have hkill_pm : ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
        α = (⟨5, 2 * sgn⟩ : ℤ√6) * γ' ^ 3 → False := by
      intro sgn hsgn hα_eq
      have hv_eq : v = 5 * (a ^ 3 + 18 * a * b ^ 2) + 12 * sgn * (3 * a ^ 2 * b + 6 * b ^ 3) := by
        have hre := congrArg Zsqrtd.re hα_eq
        simp only [α, Zsqrtd.re_mul, hcube_re, hcube_im] at hre
        linear_combination hre
      have hw_eq : (w : ℤ) ^ 3 =
          5 * (3 * a ^ 2 * b + 6 * b ^ 3) + 2 * sgn * (a ^ 3 + 18 * a * b ^ 2) := by
        have him := congrArg Zsqrtd.im hα_eq
        simp only [α, Zsqrtd.im_mul, hcube_re, hcube_im] at him
        linear_combination him
      have h3a : ¬ (3 : ℤ) ∣ a := by
        intro ⟨k, hk⟩
        exact h3v ⟨5 * (9 * k ^ 3 + 18 * k * b ^ 2) + 4 * sgn * (3 * a ^ 2 * b + 6 * b ^ 3), by
          rw [hv_eq, hk]; ring⟩
      have ha3_mod9 : (a ^ 3) % 9 = 1 ∨ (a ^ 3) % 9 = 8 := by
        set r := a % 3
        have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
        have hr3 : r < 3 := Int.emod_lt_of_pos _ (by decide)
        have ha_eq : a = 3 * (a / 3) + r := by omega
        have h1 : a ^ 3 =
            9 * (3 * (a / 3) ^ 3 + 3 * (a / 3) ^ 2 * r + (a / 3) * r ^ 2) + r ^ 3 := by
          conv_lhs => rw [ha_eq]
          ring
        interval_cases r
        · exfalso; exact h3a ⟨a / 3, by omega⟩
        · left; omega
        · right; omega
      have h3_ab : (3 : ℤ) ∣ 2 * a ^ 2 * b + b ^ 3 := by
        set ra := a % 3
        set rb := b % 3
        have hra0 : 0 ≤ ra := Int.emod_nonneg _ (by decide)
        have hra3 : ra < 3 := Int.emod_lt_of_pos _ (by decide)
        have hrb0 : 0 ≤ rb := Int.emod_nonneg _ (by decide)
        have hrb3 : rb < 3 := Int.emod_lt_of_pos _ (by decide)
        have ha_eq : a = 3 * (a / 3) + ra := by omega
        have hb_eq : b = 3 * (b / 3) + rb := by omega
        have hmod3 : (2 * a ^ 2 * b + b ^ 3) % 3 = (2 * ra ^ 2 * rb + rb ^ 3) % 3 := by
          set qa := a / 3
          set qb := b / 3
          have ha_q : a = 3 * qa + ra := ha_eq
          have hb_q : b = 3 * qb + rb := hb_eq
          have : 3 ∣ (2 * a ^ 2 * b + b ^ 3) - (2 * ra ^ 2 * rb + rb ^ 3) := by
            rw [ha_q, hb_q]
            refine ⟨(2 * (3 * qa ^ 2 + 2 * qa * ra)) * (3 * qb + rb) +
              2 * ra ^ 2 * qb + 9 * qb ^ 3 + 9 * qb ^ 2 * rb + 3 * qb * rb ^ 2,
              by ring⟩
          obtain ⟨k, hk⟩ := this; omega
        refine Int.dvd_of_emod_eq_zero ?_
        rw [hmod3]
        interval_cases ra
        · exfalso; exact h3a ⟨a / 3, by omega⟩
        · interval_cases rb <;> decide
        · interval_cases rb <;> decide
      have hw3_mod9 : ((w : ℤ) ^ 3) % 9 = 2 ∨ ((w : ℤ) ^ 3) % 9 = 7 := by
        obtain ⟨k, hk⟩ := h3_ab
        have hrew : (w : ℤ) ^ 3 =
            2 * sgn * a ^ 3 + 9 * (k + a ^ 2 * b + 3 * b ^ 3 + 4 * sgn * a * b ^ 2) := by
          linear_combination hw_eq + 3 * hk
        rcases hsgn with rfl | rfl <;> rcases ha3_mod9 with h1 | h8 <;> omega
      have hw_cube_mod9 :
          ((w : ℤ) ^ 3) % 9 = 0 ∨ ((w : ℤ) ^ 3) % 9 = 1 ∨ ((w : ℤ) ^ 3) % 9 = 8 := by
        set rw' := (w : ℤ) % 3
        have hrw0 : 0 ≤ rw' := Int.emod_nonneg _ (by decide)
        have hrw3 : rw' < 3 := Int.emod_lt_of_pos _ (by decide)
        have hw_de : (w : ℤ) = 3 * ((w : ℤ) / 3) + rw' := by omega
        have h1 : (w : ℤ) ^ 3 =
            9 * (3 * ((w : ℤ) / 3) ^ 3 + 3 * ((w : ℤ) / 3) ^ 2 * rw' +
              ((w : ℤ) / 3) * rw' ^ 2) + rw' ^ 3 := by
          conv_lhs => rw [hw_de]
          ring
        interval_cases rw' <;> omega
      omega
    rcases hδ with hδ0 | hδ1 | hδ2
    · have hα_eq : α = γ' ^ 3 := by
        calc α = γ ^ 3 * (η : ℤ√6) := hη.symm
          _ = γ ^ 3 * δ ^ 3 := by rw [hδ0]
          _ = γ' ^ 3 := by dsimp only [γ']; ring
      have hv_eq : v = a * (a ^ 2 + 18 * b ^ 2) := by
        have hre := congrArg Zsqrtd.re hα_eq
        simp only [α, hcube_re] at hre
        linear_combination hre
      have hw_eq : (w : ℤ) ^ 3 = 3 * b * (a ^ 2 + 2 * b ^ 2) := by
        have him := congrArg Zsqrtd.im hα_eq
        simp only [α, hcube_im] at him
        linear_combination him
      have h2a : ¬ (2 : ℤ) ∣ a := fun ha => h2v (hv_eq ▸ dvd_mul_of_dvd_left ha _)
      have h3a : ¬ (3 : ℤ) ∣ a := fun ha => h3v (hv_eq ▸ dvd_mul_of_dvd_left ha _)
      have hodd_a : a % 2 ≠ 0 := fun h => h2a (Int.dvd_of_emod_eq_zero h)
      have hcop_ab : Nat.Coprime a.natAbs b.natAbs := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpa : (p : ℤ) ∣ a := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
          (hpg.trans (Nat.gcd_dvd_left _ _)))
        have hpb : (p : ℤ) ∣ b := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
          (hpg.trans (Nat.gcd_dvd_right _ _)))
        have hpv : (p : ℤ) ∣ v := hv_eq ▸ dvd_mul_of_dvd_left hpa _
        have hpw3 : (p : ℤ) ∣ (w : ℤ) ^ 3 :=
          hw_eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb 3) _
        have hpw : p ∣ w := Int.natCast_dvd_natCast.mp
          ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpw3)
        have hpvN : p ∣ v.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpv
        exact hp.not_dvd_one (hcop_vw ▸ Nat.dvd_gcd hpvN hpw)
      have hb_pos : 0 < b := by
        have ha2 : 0 < a ^ 2 + 2 * b ^ 2 := by
          have ha0 : a ≠ 0 := fun h => h3a (h ▸ dvd_zero 3)
          positivity
        have hw3_pos : (0 : ℤ) < (w : ℤ) ^ 3 := by positivity
        nlinarith
      by_cases h3b : (3 : ℤ) ∣ b
      · obtain ⟨m, u', v', hm_lt, hm_pos, hcop_m, heq_m⟩ :=
          descent_step_case_three_dvd hw hodd_a h3a h3b hb_pos hcop_ab hw_eq
        exact ih m hm_lt hm_pos u' v' hcop_m heq_m
      · have hcop_b : Nat.Coprime b.natAbs (3 * (a ^ 2 + 2 * b ^ 2)).natAbs := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hpb : (p : ℤ) ∣ b := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
            (hpg.trans (Nat.gcd_dvd_left _ _)))
          have hpq : (p : ℤ) ∣ 3 * (a ^ 2 + 2 * b ^ 2) := Int.dvd_natAbs.mp
            (Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_right _ _)))
          rcases hpZ.dvd_mul.mp hpq with hp3 | hpa2b2
          · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
              (Int.natCast_dvd_natCast.mp hp3)
            subst hp_eq
            exact h3b hpb
          · have hpa2 : (p : ℤ) ∣ a ^ 2 := by
              have hpb2 : (p : ℤ) ∣ 2 * b ^ 2 :=
                dvd_mul_of_dvd_right (dvd_pow hpb (by decide : 2 ≠ 0)) 2
              simpa using dvd_sub hpa2b2 hpb2
            have hpa : (p : ℤ) ∣ a := hpZ.dvd_of_dvd_pow hpa2
            exact hp.not_dvd_one (hcop_ab ▸ Nat.dvd_gcd
              (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpa)
              (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpb))
        have hw_eq' : b * (3 * (a ^ 2 + 2 * b ^ 2)) = (w : ℤ) ^ 3 := by linarith
        obtain ⟨c, d, hc, hd⟩ := exists_cube_of_coprime_mul_eq_cube_int hcop_b hw_eq'
        have h3d : (3 : ℤ) ∣ d := Int.prime_three.dvd_of_dvd_pow ⟨a ^ 2 + 2 * b ^ 2, hd.symm⟩
        obtain ⟨d₁, rfl⟩ := h3d
        have hnorm9 : a ^ 2 + 2 * b ^ 2 = 9 * d₁ ^ 3 :=
          mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) (by linear_combination hd)
        exact no_sol_case_three_not_dvd hodd_a h3a h3b hcop_ab hc hnorm9
    · exact hkill_pm 1 (Or.inl rfl) (by
        calc α = γ ^ 3 * (η : ℤ√6) := hη.symm
          _ = γ ^ 3 * (⟨5, 2⟩ * δ ^ 3) := by rw [hδ1]
          _ = ⟨5, 2 * 1⟩ * γ' ^ 3 := by dsimp only [γ']; simp only [mul_one]; ring)
    · exact hkill_pm (-1) (Or.inr rfl) (by
        calc α = γ ^ 3 * (η : ℤ√6) := hη.symm
          _ = γ ^ 3 * (⟨5, -2⟩ * δ ^ 3) := by rw [hδ2]
          _ = ⟨5, 2 * (-1)⟩ * γ' ^ 3 := by dsimp only [γ']; norm_num; ring)

end DescentHelpers

section MainTheorems

/-- The Mordell elliptic curve `y ^ 2 = x ^ 3 + 6` has no rational solutions. -/
theorem no_rat_sol_y2_eq_x3_add_6 (x y : ℚ) : y ^ 2 ≠ x ^ 3 + 6 := by
  intro h
  have hq1_pos : 0 < x.den := x.den_pos
  have hq2_pos : 0 < y.den := y.den_pos
  have hq1_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hq2_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  have hrat : ((y.num : ℚ) / y.den) ^ 2 = ((x.num : ℚ) / x.den) ^ 3 + 6 := by
    simpa only [Rat.num_div_den] using h
  field_simp at hrat
  have hrat' : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 =
      ((x.num : ℚ) ^ 3 + 6 * (x.den : ℚ) ^ 3) * (y.den : ℚ) ^ 2 := by
    linear_combination hrat
  have hint : y.num ^ 2 * (x.den : ℤ) ^ 3 =
      (x.num ^ 3 + 6 * (x.den : ℤ) ^ 3) * (y.den : ℤ) ^ 2 := by
    exact_mod_cast hrat'
  have hcop_lhs : Nat.Coprime (y.num.natAbs ^ 2) (y.den ^ 2) := (y.reduced.pow_left 2).pow_right 2
  have hcop_rhs : Nat.Coprime (x.num ^ 3 + 6 * (x.den : ℤ) ^ 3).natAbs (x.den ^ 3) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpxd : p ∣ x.den := hp.dvd_of_dvd_pow (hpg.trans (Nat.gcd_dvd_right _ _))
    have hpxdZ : (p : ℤ) ∣ (x.den : ℤ) := Int.natCast_dvd_natCast.mpr hpxd
    have hp_sum : (p : ℤ) ∣ x.num ^ 3 + 6 * (x.den : ℤ) ^ 3 :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_left _ _)))
    have hp_x3 : (p : ℤ) ∣ x.num ^ 3 := by
      have h6 : (p : ℤ) ∣ 6 * (x.den : ℤ) ^ 3 :=
        dvd_mul_of_dvd_right (dvd_pow hpxdZ (by decide : 3 ≠ 0)) 6
      simpa using dvd_sub hp_sum h6
    have hp_x : (p : ℤ) ∣ x.num := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_x3
    have hp_xN : p ∣ x.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hp_x
    exact hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hp_xN hpxd)
  have hnat_eq : y.num.natAbs ^ 2 * x.den ^ 3 =
      (x.num ^ 3 + 6 * (x.den : ℤ) ^ 3).natAbs * y.den ^ 2 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hdvd1 : y.den ^ 2 ∣ x.den ^ 3 :=
    hcop_lhs.symm.dvd_of_dvd_mul_left
      ⟨(x.num ^ 3 + 6 * (x.den : ℤ) ^ 3).natAbs, hnat_eq.trans (mul_comm _ _)⟩
  have hdvd2 : x.den ^ 3 ∣ y.den ^ 2 :=
    hcop_rhs.symm.dvd_of_dvd_mul_left ⟨y.num.natAbs ^ 2, hnat_eq.symm.trans (mul_comm _ _)⟩
  have hden_eq : y.den ^ 2 = x.den ^ 3 := Nat.dvd_antisymm hdvd1 hdvd2
  have hx_dvd_y : x.den ∣ y.den := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0), hden_eq]
    exact ⟨x.den, by ring⟩
  let w : ℕ := y.den / x.den
  have hy_eq : y.den = x.den * w := (Nat.mul_div_cancel' hx_dvd_y).symm
  have hx_eq : x.den = w ^ 2 := by
    have h1 : x.den ^ 2 * w ^ 2 = x.den ^ 2 * x.den := by
      calc x.den ^ 2 * w ^ 2 = (x.den * w) ^ 2 := by ring
        _ = y.den ^ 2 := by rw [← hy_eq]
        _ = x.den ^ 3 := hden_eq
        _ = x.den ^ 2 * x.den := by ring
    exact (Nat.mul_left_cancel (pow_pos hq1_pos 2) h1).symm
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun hw0 => by
    rw [hw0, zero_pow (by decide : 2 ≠ 0)] at hx_eq
    omega
  have hcop_uw : Nat.Coprime x.num.natAbs w := by
    have := x.reduced
    rw [hx_eq] at this
    exact this.of_dvd_right ⟨w, by ring⟩
  have heq : y.num ^ 2 = x.num ^ 3 + 6 * (w : ℤ) ^ 6 := by
    have hden_eqZ : (y.den : ℤ) ^ 2 = (x.den : ℤ) ^ 3 := by exact_mod_cast hden_eq
    rw [hden_eqZ] at hint
    have hxd3 : (x.den : ℤ) ^ 3 ≠ 0 := pow_ne_zero 3 (Int.natCast_ne_zero.mpr x.den_ne_zero)
    have h1 : y.num ^ 2 = x.num ^ 3 + 6 * (x.den : ℤ) ^ 3 := mul_right_cancel₀ hxd3 hint
    have hx_eqZ : (x.den : ℤ) = (w : ℤ) ^ 2 := by exact_mod_cast hx_eq
    rw [hx_eqZ] at h1
    linear_combination h1
  exact no_int_sol_mordell_six w hw_pos x.num y.num hcop_uw heq

/-- Every rational point on the elliptic curve `y ^ 2 = x ^ 3 + 6` is the point at infinity `0`. -/
theorem weierstrassCurve_six_point_eq_zero
    (P : (⟨0, 0, 0, 0, 6⟩ : WeierstrassCurve ℚ).toAffine.Point) : P = 0 := by
  cases P with
  | zero => rfl
  | @some x y hns =>
    exfalso
    have hEq := hns.left
    rw [WeierstrassCurve.Affine.equation_iff] at hEq
    simp only [zero_mul, add_zero] at hEq
    exact no_rat_sol_y2_eq_x3_add_6 x y hEq

end MainTheorems

end Papers.arxiv_2409_16206
