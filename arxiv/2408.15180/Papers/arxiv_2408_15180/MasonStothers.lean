module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, Seewoo Lee, "Formalizing
   Mason-Stothers Theorem and its Corollaries in Lean 4", arXiv:2408.15180 (v2),
   https://arxiv.org/abs/2408.15180v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.NumberTheory.FLT.Basic
public import Papers.arxiv_2408_15180.Preliminaries

import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# The Mason--Stothers Theorem, Fermat--Catalan for Polynomials, and Polynomial FLT

This module formalizes the Mason--Stothers theorem, its characteristic-zero and
positive-characteristic derivative characterizations, the Fermat--Catalan theorem for polynomials,
Fermat's Last Theorem for polynomials, and the comparison results with Eberl's formalization from
Sections 1, 2, 5, 6.1, 7.1, and the Appendix of Jineon Baek and Seewoo Lee, *Formalizing
Mason--Stothers Theorem and its Corollaries in Lean 4* (`arXiv:2408.15180v2`):

1. **Three-way maximum and zero-sum coprimality equivalences** (Section 5, Section 7.1):
   `max₃ a b c = max (max a b) c`, pairwise coprimality from `IsCoprime a b` and `a + b + c = 0`,
   and equivalence with three-way unit greatest common divisor `IsUnit (gcd (gcd a b) c)`.
2. **The Mason--Stothers Theorem**: direct proof of the auxiliary step `abc_subcall`, the
   formal theorem `abc` (via `divRadical_mul_dvd_wronskian`, `isCoprime_wronskian_eq_zero_iff`,
   and three cyclic applications of `abc_subcall`), and the informal statements `mason_stothers`
   (`natDegree`) and `mason_stothers_degree` (`WithBot ℕ` `degree`).
3. **Characteristic Zero vs. Positive Characteristic**:
   in characteristic zero, $f' = 0 \iff \deg(f) = 0$; in prime characteristic $p > 0$,
   $f' = 0 \iff \exists f_0 \in k[X],\, f(t) = f_0(t^p)$, and the triple
   $(a, b, c) = (-1, -t^p, 1 + t^p) = (-1, -t^p, (1 + t)^p)$ satisfies $a + b + c = 0$ and
   $a' = b' = c' = 0$ while
   $\max(\deg a, \deg b, \deg c) + 1 = p + 1 > 2 = \deg(\mathrm{rad}(a b c))$.
4. **Fermat--Catalan Theorem and Fermat's Last Theorem for Polynomials**
   (`\label{cor:fermat-catalan}`,
   Section 7.1, Appendix Table 3): direct proofs following the paper's exact two-stage chain
   `flt_catalan_deriv` (from `abc`) → `flt_catalan_aux` (by strong induction / infinite descent
   using `expand`/`contract` in positive characteristic) → `flt_catalan` (three cyclic
   applications of `flt_catalan_aux`) → `flt_catalan_of_inv_add_le_one`, `flt`, and
   `fermatLastTheoremWith'_polynomial`, together with Eberl's derivative formulation
   `eberl_fermat_poly` and the unconditional characteristic-divisibility disjunction
   `flt_char_dvd_or_natDegree_eq_zero`.

## Main declarations

* `Papers.arxiv_2408_15180.max₃`, `Papers.arxiv_2408_15180.max₃_def`,
  `Papers.arxiv_2408_15180.max₃_add_one_le_iff`,
  `Papers.arxiv_2408_15180.isCoprime_pair_iff_of_add_add_eq_zero`,
  `Papers.arxiv_2408_15180.isUnit_gcd_gcd_iff_pairwise_isCoprime_of_add_add_eq_zero`:
  Section 5 and Section 7.1 coprimality equivalences.
* `Papers.arxiv_2408_15180.abc_subcall`, `Papers.arxiv_2408_15180.abc`,
  `Papers.arxiv_2408_15180.mason_stothers`,
  `Papers.arxiv_2408_15180.mason_stothers_degree`:
  Theorem 1 and Section 5.
* `Papers.arxiv_2408_15180.derivative_eq_zero_iff_natDegree_eq_zero`,
  `Papers.arxiv_2408_15180.derivative_eq_zero_iff_exists_expand`,
  `Papers.arxiv_2408_15180.mason_stothers_char_p_counterexample`: Section 2 remarks and example.
* `Papers.arxiv_2408_15180.flt_catalan_deriv`, `Papers.arxiv_2408_15180.flt_catalan_aux`,
  `Papers.arxiv_2408_15180.flt_catalan`,
  `Papers.arxiv_2408_15180.flt_catalan_of_inv_add_le_one`:
  Theorem 2 and Section 6.1.
* `Papers.arxiv_2408_15180.flt`,
  `Papers.arxiv_2408_15180.fermatLastTheoremWith'_polynomial`,
  `Papers.arxiv_2408_15180.eberl_fermat_poly`,
  `Papers.arxiv_2408_15180.flt_char_dvd_or_natDegree_eq_zero`:
  Corollary 1, Section 6.1, Section 7.1, and Appendix Table 3.

## Source correspondence

* `1introduction.tex`:
  * `\label{thm:Mason--Stothers}` (lines 36--43) — `Papers.arxiv_2408_15180.mason_stothers`,
    `Papers.arxiv_2408_15180.mason_stothers_degree`, `Papers.arxiv_2408_15180.abc`.
* `2statement-informal.tex`:
  * Lines 7--15 — `Papers.arxiv_2408_15180.derivative_eq_zero_iff_natDegree_eq_zero`,
    `Papers.arxiv_2408_15180.derivative_eq_zero_iff_exists_expand`,
    `Papers.arxiv_2408_15180.mason_stothers_char_p_counterexample`.
  * `\label{cor:fermat-catalan}` (lines 23--30) — `Papers.arxiv_2408_15180.flt_catalan`,
    `Papers.arxiv_2408_15180.flt_catalan_of_inv_add_le_one`.
  * `\label{cor:fermat}` (lines 34--39) — `Papers.arxiv_2408_15180.flt`.
* `5mason-stothers-formal.tex`:
  * Lines 12--36 — `Papers.arxiv_2408_15180.abc`, `Papers.arxiv_2408_15180.abc_subcall`.
* `61fermat-catalan.tex`:
  * Lines 8--68 — `Papers.arxiv_2408_15180.flt_catalan_deriv`,
    `Papers.arxiv_2408_15180.flt_catalan_aux`, `Papers.arxiv_2408_15180.flt_catalan`,
    `Papers.arxiv_2408_15180.flt`.
* `7comparison.tex`:
  * `\label{subsec:comp-eberl}` (lines 48--57) —
    `Papers.arxiv_2408_15180.isCoprime_pair_iff_of_add_add_eq_zero`,
    `Papers.arxiv_2408_15180.isUnit_gcd_gcd_iff_pairwise_isCoprime_of_add_add_eq_zero`,
    `Papers.arxiv_2408_15180.eberl_fermat_poly`,
    `Papers.arxiv_2408_15180.flt_char_dvd_or_natDegree_eq_zero`.
* `appendix.tex`:
  * Table 3, PR 16060 / 18882 (lines 42--44) —
    `Papers.arxiv_2408_15180.fermatLastTheoremWith'_polynomial`.

## Formalization Notes

None in the sections formalized by this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid EuclideanDomain
open scoped Polynomial

namespace Papers.arxiv_2408_15180

/-! ### Three-way Maximum and Zero-Sum Coprimality -/

/-- Three-way maximum $\max\{a, b, c\}$ of natural numbers. -/
def max₃ (a b c : ℕ) : ℕ :=
  max (max a b) c

/-- Definitional formula for `max₃`. -/
@[simp, grind =]
theorem max₃_def (a b c : ℕ) :
    max₃ a b c = max (max a b) c :=
  rfl

/-- Characterization of `max₃ a b c + 1 ≤ d`. -/
theorem max₃_add_one_le_iff {a b c d : ℕ} :
    max₃ a b c + 1 ≤ d ↔ a + 1 ≤ d ∧ b + 1 ≤ d ∧ c + 1 ≤ d := by
  rw [max₃_def]
  omega

/-- For elements $a, b, c$ of a commutative ring satisfying $a + b + c = 0$, coprimality of $a$
and $b$ is equivalent to pairwise coprimality of $(a, b)$, $(b, c)$, and $(c, a)$. -/
theorem isCoprime_pair_iff_of_add_add_eq_zero {R : Type*} [CommRing R] {a b c : R}
    (hsum : a + b + c = 0) :
    IsCoprime a b ↔ IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime c a := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.1⟩
  have hbc : IsCoprime b c := by
    have hc_eq : -c = a + b := by linear_combination -hsum
    rw [← IsCoprime.neg_right_iff, hc_eq]
    simpa only [mul_one] using IsCoprime.add_mul_left_right hab.symm 1
  have hca : IsCoprime c a := by
    have ha_eq : -a = b + c := by linear_combination -hsum
    rw [← IsCoprime.neg_right_iff, ha_eq]
    simpa only [mul_one] using IsCoprime.add_mul_left_right hbc.symm 1
  exact ⟨hab, hbc, hca⟩

/-- Equivalence between three-way unit greatest common divisor $\gcd(a, b, c) = 1$ and pairwise
coprimality for polynomials $a, b, c \in k[X]$ satisfying $a + b + c = 0$. -/
theorem isUnit_gcd_gcd_iff_pairwise_isCoprime_of_add_add_eq_zero {k : Type*} [Field k]
    [DecidableEq k] {a b c : k[X]} (hsum : a + b + c = 0) :
    IsUnit (EuclideanDomain.gcd (EuclideanDomain.gcd a b) c) ↔
      IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime c a := by
  rw [← isCoprime_pair_iff_of_add_add_eq_zero hsum]
  constructor
  · intro hunit
    have hd_c : EuclideanDomain.gcd a b ∣ c := by
      have hc_eq : c = -(a + b) := by linear_combination hsum
      rw [hc_eq, dvd_neg]
      exact dvd_add (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
    have hd_unit : IsUnit (EuclideanDomain.gcd a b) :=
      isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd dvd_rfl hd_c) hunit
    rcases hd_unit with ⟨u, hu⟩
    refine ⟨EuclideanDomain.gcdA a b * (u⁻¹ : k[X]ˣ), EuclideanDomain.gcdB a b * (u⁻¹ : k[X]ˣ), ?_⟩
    have hbez : EuclideanDomain.gcd a b =
        a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
      EuclideanDomain.gcd_eq_gcd_ab a b
    have h1 : (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) *
        (u⁻¹ : k[X]ˣ) = 1 := by
      rw [← hbez, ← hu, Units.mul_inv]
    linear_combination h1
  · intro hab
    have hd_unit : IsUnit (EuclideanDomain.gcd a b) :=
      hab.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
    exact isUnit_of_dvd_unit (EuclideanDomain.gcd_dvd_left _ c) hd_unit

/-! ### Formalization of the Mason--Stothers Theorem -/

section MasonStothers

variable {k : Type*} [Field k]

/-- Auxiliary step in the proof of the Mason--Stothers theorem: if $w = W(a, b) \neq 0$ and
$(a b c) / \mathrm{rad}(a b c) \mid w$ for nonzero polynomials $a, b, c \in k[X]$, then
$\deg(c) + 1 \le \deg(\mathrm{rad}(a b c))$. -/
theorem abc_subcall [DecidableEq k] {a b c w : k[X]} {hw : w ≠ 0}
    (wab : w = Polynomial.wronskian a b) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (abc_dr_dvd_w : EuclideanDomain.divRadical (a * b * c) ∣ w) :
    c.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by
  have hab_nz : a * b ≠ 0 := mul_ne_zero ha hb
  have habc_nz : a * b * c ≠ 0 := mul_ne_zero hab_nz hc
  have hdr_lt : (EuclideanDomain.divRadical (a * b * c)).natDegree < a.natDegree + b.natDegree := by
    calc (EuclideanDomain.divRadical (a * b * c)).natDegree
        ≤ w.natDegree := Polynomial.natDegree_le_of_dvd abc_dr_dvd_w hw
      _ < a.natDegree + b.natDegree := by
          rw [wab] at hw ⊢
          exact wronskian_natDegree_lt_add hw
  have hdeg_abc : a.natDegree + b.natDegree + c.natDegree =
      (EuclideanDomain.divRadical (a * b * c)).natDegree +
        (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by
    calc a.natDegree + b.natDegree + c.natDegree
        = (a * b * c).natDegree := by
            rw [Polynomial.natDegree_mul hab_nz hc, Polynomial.natDegree_mul ha hb]
      _ = (UniqueFactorizationMonoid.radical (a * b * c) *
            EuclideanDomain.divRadical (a * b * c)).natDegree := by
            rw [mul_radical_divRadical]
      _ = (EuclideanDomain.divRadical (a * b * c)).natDegree +
            (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by
            rw [Polynomial.natDegree_mul UniqueFactorizationMonoid.radical_ne_zero
              (EuclideanDomain.divRadical_ne_zero habc_nz), add_comm]
  omega

/-- **Mason--Stothers Theorem**: for nonzero polynomials $a, b, c \in k[X]$ over any field $k$
satisfying `IsCoprime a b` and $a + b + c = 0$, either $a' = b' = c' = 0$ or
$\max\{\deg(a), \deg(b), \deg(c)\} + 1 \le \deg(\mathrm{rad}(a b c))$. -/
theorem abc [DecidableEq k] {a b c : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0) :
    (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0) ∨
      max₃ a.natDegree b.natDegree c.natDegree + 1 ≤
        (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by
  have ⟨_, hbc, _⟩ := (isCoprime_pair_iff_of_add_add_eq_zero hsum).mp hab
  set w := Polynomial.wronskian a b with wab
  have ⟨wbc, wca⟩ := wronskian_eq_of_add_add_eq_zero hsum
  have wca' : w = Polynomial.wronskian c a := wab.trans (wbc.trans wca)
  have wbc' : w = Polynomial.wronskian b c := wab.trans wbc
  have abc_dr_dvd_w : EuclideanDomain.divRadical (a * b * c) ∣ w :=
    divRadical_mul_dvd_wronskian hab hsum
  by_cases hw : w = 0
  · left
    have ⟨hda, hdb⟩ := (isCoprime_wronskian_eq_zero_iff hab).mp (wab.symm.trans hw)
    have ⟨_, hdc⟩ := (isCoprime_wronskian_eq_zero_iff hbc).mp (wbc'.symm.trans hw)
    exact ⟨hda, hdb, hdc⟩
  · right
    rw [max₃_add_one_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hrot : a * b * c = b * c * a := mul_rotate a b c
      rw [hrot] at abc_dr_dvd_w ⊢
      exact abc_subcall (hw := hw) wbc' hb hc ha abc_dr_dvd_w
    · have hrot : a * b * c = c * a * b := (mul_rotate c a b).symm
      rw [hrot] at abc_dr_dvd_w ⊢
      exact abc_subcall (hw := hw) wca' hc ha hb abc_dr_dvd_w
    · exact abc_subcall (hw := hw) wab ha hb hc abc_dr_dvd_w

/-- **Mason--Stothers Theorem (strict inequality form)**: for nonzero coprime polynomials
$a, b, c \in k[X]$ over any field $k$ satisfying $a + b + c = 0$, either $a' = b' = c' = 0$ or
$\max\{\deg(a), \deg(b), \deg(c)\} < \deg(\mathrm{rad}(a b c))$. -/
theorem mason_stothers [DecidableEq k] {a b c : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0) :
    (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0) ∨
      max (max a.natDegree b.natDegree) c.natDegree <
        (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by
  rcases abc ha hb hc hab hsum with hderiv | hdeg
  · exact Or.inl hderiv
  · rw [max₃_def] at hdeg
    exact Or.inr (by omega)

/-- `WithBot ℕ`-valued `Polynomial.degree` form of the Mason--Stothers theorem. -/
theorem mason_stothers_degree [DecidableEq k] {a b c : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0) :
    (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0) ∨
      max (max a.degree b.degree) c.degree <
        (UniqueFactorizationMonoid.radical (a * b * c)).degree := by
  rcases mason_stothers ha hb hc hab hsum with hderiv | hlt
  · exact Or.inl hderiv
  · right
    rw [Polynomial.degree_eq_natDegree ha, Polynomial.degree_eq_natDegree hb,
      Polynomial.degree_eq_natDegree hc,
      Polynomial.degree_eq_natDegree UniqueFactorizationMonoid.radical_ne_zero]
    rw [max_lt_iff, max_lt_iff] at hlt ⊢
    exact ⟨⟨Nat.cast_lt.mpr hlt.1.1, Nat.cast_lt.mpr hlt.1.2⟩, Nat.cast_lt.mpr hlt.2⟩

/-! ### Characteristic Zero vs. Positive Characteristic -/

/-- Over a field $k$ of characteristic zero, the formal derivative $f'$ vanishes if and only if
$f$ is a constant polynomial ($\deg(f) = 0$). -/
theorem derivative_eq_zero_iff_natDegree_eq_zero [CharZero k] {f : k[X]} :
    derivative f = 0 ↔ f.natDegree = 0 :=
  Polynomial.derivative_eq_zero

/-- Over a field $k$ of prime characteristic $p$, the formal derivative $f'$ of $f \in k[X]$
vanishes if and only if $f(t) = f_0(t^p)$ (`f = expand k p f₀`) for some $f_0 \in k[X]$. -/
theorem derivative_eq_zero_iff_exists_expand {p : ℕ} [hp : Fact p.Prime] [CharP k p] {f : k[X]} :
    derivative f = 0 ↔ ∃ f₀ : k[X], f = expand k p f₀ := by
  refine ⟨fun hdf ↦ ⟨contract p f, (Polynomial.expand_contract p hdf hp.out.ne_zero).symm⟩, ?_⟩
  rintro ⟨f₀, rfl⟩
  rw [Polynomial.derivative_expand, CharP.cast_eq_zero k[X] p, zero_mul, mul_zero]

/-- Positive-characteristic counterexample showing the necessity of the derivative-vanishing
alternative in Mason--Stothers: over any field $k$ of prime characteristic $p$, the triple
$(a, b, c) = (-1, -X^p, 1 + X^p) = (-1, -X^p, (1 + X)^p)$ consists of nonzero pairwise coprime
polynomials satisfying $a + b + c = 0$ and $a' = b' = c' = 0$, while
$\max\{\deg(a), \deg(b), \deg(c)\} + 1 = p + 1 > 2 = \deg(\mathrm{rad}(a b c))$. -/
theorem mason_stothers_char_p_counterexample [DecidableEq k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] :
    let a : k[X] := -1
    let b : k[X] := -X ^ p
    let c : k[X] := 1 + X ^ p
    c = (1 + X) ^ p ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime c a ∧
      a + b + c = 0 ∧
      derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 ∧
      max₃ a.natDegree b.natDegree c.natDegree + 1 = p + 1 ∧
      (UniqueFactorizationMonoid.radical (a * b * c)).natDegree = 2 ∧
      (UniqueFactorizationMonoid.radical (a * b * c)).natDegree <
        max₃ a.natDegree b.natDegree c.natDegree + 1 := by
  dsimp only
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hc_pow : (1 + X ^ p : k[X]) = (1 + X) ^ p := by
    rw [add_pow_char, one_pow]
  have ha_ne : (-1 : k[X]) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hb_ne : (-X ^ p : k[X]) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero p X_ne_zero)
  have h1X_monic : (X + 1 : k[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : k)
  have h1X_ne : (1 + X : k[X]) ≠ 0 := by
    rw [add_comm]
    exact h1X_monic.ne_zero
  have hc_ne : (1 + X ^ p : k[X]) ≠ 0 := by
    rw [hc_pow]
    exact pow_ne_zero p h1X_ne
  have hsum : (-1 : k[X]) + -X ^ p + (1 + X ^ p) = 0 := by ring
  have hab : IsCoprime (-1 : k[X]) (-X ^ p) := ⟨-1, 0, by ring⟩
  have hpair := (isCoprime_pair_iff_of_add_add_eq_zero hsum).mp hab
  have hda : derivative (-1 : k[X]) = 0 := by simp
  have hdb : derivative (-X ^ p : k[X]) = 0 := by
    rw [derivative_neg, derivative_X_pow, CharP.cast_eq_zero k p, map_zero, zero_mul, neg_zero]
  have hdc : derivative (1 + X ^ p : k[X]) = 0 := by
    rw [derivative_add, derivative_one, zero_add, derivative_X_pow,
      CharP.cast_eq_zero k p, map_zero, zero_mul]
  have hdeg_a : (-1 : k[X]).natDegree = 0 := by simp
  have hdeg_b : (-X ^ p : k[X]).natDegree = p := by
    rw [natDegree_neg, natDegree_X_pow]
  have hdeg_c : (1 + X ^ p : k[X]).natDegree = p := by
    rw [add_comm, ← C_1, natDegree_X_pow_add_C]
  have hmax : max₃ (-1 : k[X]).natDegree (-X ^ p : k[X]).natDegree
      (1 + X ^ p : k[X]).natDegree + 1 = p + 1 := by
    rw [max₃_def, hdeg_a, hdeg_b, hdeg_c]
    omega
  have hcop_X : IsCoprime (X : k[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hrad_X : UniqueFactorizationMonoid.radical (X : k[X]) = X :=
    (UniqueFactorizationMonoid.radical_of_prime prime_X).trans monic_X.normalize_eq_self
  have hprime_X1 : Prime (X + 1 : k[X]) := by
    simpa only [sub_neg_eq_add, map_neg, map_one] using prime_X_sub_C (-1 : k)
  have hrad_X1 : UniqueFactorizationMonoid.radical (X + 1 : k[X]) = X + 1 :=
    (UniqueFactorizationMonoid.radical_of_prime hprime_X1).trans h1X_monic.normalize_eq_self
  have hprod_eq : (-1 : k[X]) * -X ^ p * (1 + X ^ p) = X ^ p * (X + 1) ^ p := by
    rw [hc_pow, add_comm (1 : k[X]) X]
    ring
  have hrad_abc : UniqueFactorizationMonoid.radical ((-1 : k[X]) * -X ^ p * (1 + X ^ p)) =
      X * (X + 1) := by
    rw [hprod_eq, radical_mul hcop_X.pow, radical_pow X hp_pos,
      radical_pow (X + 1) hp_pos, hrad_X, hrad_X1]
  have hdeg_rad :
      (UniqueFactorizationMonoid.radical ((-1 : k[X]) * -X ^ p * (1 + X ^ p))).natDegree = 2 := by
    rw [hrad_abc, Polynomial.natDegree_mul X_ne_zero h1X_monic.ne_zero, natDegree_X,
      show (X + 1 : k[X]) = X + C 1 by simp, natDegree_X_add_C]
  refine ⟨hc_pow, ha_ne, hb_ne, hc_ne, hpair.1, hpair.2.1, hpair.2.2, hsum,
    hda, hdb, hdc, hmax, hdeg_rad, ?_⟩
  omega

end MasonStothers

/-! ### Section 6.1 & Section 7.1: Fermat--Catalan and Polynomial FLT -/

section FermatCatalan

variable {k : Type*} [Field k]

private lemma rot_coprime
    {p q r : ℕ} {a b c : k[X]} {u v w : k}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (heq : C u * a ^ p + C v * b ^ q + C w * c ^ r = 0) (hab : IsCoprime a b) :
    IsCoprime b c := by
  have hCu : IsUnit (C u) := Polynomial.isUnit_C.mpr (Ne.isUnit hu)
  have hCv : IsUnit (C v) := Polynomial.isUnit_C.mpr (Ne.isUnit hv)
  have hCw : IsUnit (C w) := Polynomial.isUnit_C.mpr (Ne.isUnit hw)
  have hab' : IsCoprime (C u * a ^ p) (C v * b ^ q) :=
    (isCoprime_mul_units_left hCu hCv _ _).mpr ((IsCoprime.pow_iff hp hq).mpr hab)
  have hbc' : IsCoprime (C v * b ^ q) (C w * c ^ r) :=
    ((isCoprime_pair_iff_of_add_add_eq_zero heq).mp hab').2.1
  exact (IsCoprime.pow_iff hq hr).mp ((isCoprime_mul_units_left hCv hCw _ _).mp hbc')

private lemma ineq_pqr_contradiction {p q r da db dc : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hineq : q * r + r * p + p * q ≤ p * q * r)
    (hpa : p * da < da + db + dc)
    (hqb : q * db < da + db + dc)
    (hrc : r * dc < da + db + dc) : False := by
  have h1 : p * da * (q * r) < (da + db + dc) * (q * r) :=
    Nat.mul_lt_mul_of_pos_right hpa (Nat.mul_pos hq hr)
  have h2 : q * db * (r * p) < (da + db + dc) * (r * p) :=
    Nat.mul_lt_mul_of_pos_right hqb (Nat.mul_pos hr hp)
  have h3 : r * dc * (p * q) < (da + db + dc) * (p * q) :=
    Nat.mul_lt_mul_of_pos_right hrc (Nat.mul_pos hp hq)
  have hsum :
      p * q * r * (da + db + dc) < (q * r + r * p + p * q) * (da + db + dc) := by
    calc p * q * r * (da + db + dc)
        = p * da * (q * r) + q * db * (r * p) + r * dc * (p * q) := by ring
      _ < (da + db + dc) * (q * r) + (da + db + dc) * (r * p) +
            (da + db + dc) * (p * q) := by omega
      _ = (q * r + r * p + p * q) * (da + db + dc) := by ring
  have hle : (q * r + r * p + p * q) * (da + db + dc) ≤ p * q * r * (da + db + dc) :=
    Nat.mul_le_mul_right _ hineq
  omega

/-- First stage of the Fermat--Catalan proof: applying `abc` to $(u a^p, v b^q, w c^r)$ rules out
the degree-inequality branch via $q r + r p + p q \le p q r$, yielding $a' = b' = c' = 0$. -/
theorem flt_catalan_deriv
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hineq : q * r + r * p + p * q ≤ p * q * r)
    (chp : ¬ ringChar k ∣ p) (chq : ¬ ringChar k ∣ q) (chr : ¬ ringChar k ∣ r)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    {u v w : k} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (heq : C u * a ^ p + C v * b ^ q + C w * c ^ r = 0) :
    derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 := by
  classical
  have hpk : (p : k) ≠ 0 := fun h ↦ chp ((ringChar.spec k p).mp h)
  have hqk : (q : k) ≠ 0 := fun h ↦ chq ((ringChar.spec k q).mp h)
  have hrk : (r : k) ≠ 0 := fun h ↦ chr ((ringChar.spec k r).mp h)
  have hbc : IsCoprime b c := rot_coprime hp hq hr hu hv hw heq hab
  have hca : IsCoprime c a := by
    have heq' : C v * b ^ q + C w * c ^ r + C u * a ^ p = 0 := by rwa [add_rotate] at heq
    exact rot_coprime hq hr hp hv hw hu heq' hbc
  have hCu : C u ≠ 0 := C_ne_zero.mpr hu
  have hCv : C v ≠ 0 := C_ne_zero.mpr hv
  have hCw : C w ≠ 0 := C_ne_zero.mpr hw
  have hCu_u : IsUnit (C u) := Polynomial.isUnit_C.mpr (Ne.isUnit hu)
  have hCv_u : IsUnit (C v) := Polynomial.isUnit_C.mpr (Ne.isUnit hv)
  have hCw_u : IsUnit (C w) := Polynomial.isUnit_C.mpr (Ne.isUnit hw)
  have hap : a ^ p ≠ 0 := pow_ne_zero p ha
  have hbq : b ^ q ≠ 0 := pow_ne_zero q hb
  have hcr : c ^ r ≠ 0 := pow_ne_zero r hc
  have habp : IsCoprime (C u * a ^ p) (C v * b ^ q) :=
    (isCoprime_mul_units_left hCu_u hCv_u _ _).mpr hab.pow
  have hbcp : IsCoprime (C v * b ^ q) (C w * c ^ r) :=
    (isCoprime_mul_units_left hCv_u hCw_u _ _).mpr hbc.pow
  have hcap : IsCoprime (C w * c ^ r) (C u * a ^ p) :=
    (isCoprime_mul_units_left hCw_u hCu_u _ _).mpr hca.pow
  have habcp : IsCoprime (C u * a ^ p * (C v * b ^ q)) (C w * c ^ r) :=
    hcap.symm.mul_left hbcp
  rcases abc (mul_ne_zero hCu hap) (mul_ne_zero hCv hbq) (mul_ne_zero hCw hcr)
      habp heq with ⟨hda, hdb, hdc⟩ | hdeg
  · rw [derivative_C_mul, mul_eq_zero_iff_left hCu,
      Polynomial.derivative_pow_eq_zero hpk] at hda
    rw [derivative_C_mul, mul_eq_zero_iff_left hCv,
      Polynomial.derivative_pow_eq_zero hqk] at hdb
    rw [derivative_C_mul, mul_eq_zero_iff_left hCw,
      Polynomial.derivative_pow_eq_zero hrk] at hdc
    exact ⟨hda, hdb, hdc⟩
  · exfalso
    rw [max₃_add_one_le_iff,
      Polynomial.natDegree_mul hCu hap, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_mul hCv hbq, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_mul hCw hcr, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      radical_mul habcp, radical_mul habp,
      UniqueFactorizationMonoid.radical_mul_of_isUnit_left hCu_u,
      UniqueFactorizationMonoid.radical_mul_of_isUnit_left hCv_u,
      UniqueFactorizationMonoid.radical_mul_of_isUnit_left hCw_u,
      radical_pow a hp, radical_pow b hq, radical_pow c hr,
      ← radical_mul hab, ← radical_mul (hca.symm.mul_left hbc)] at hdeg
    have hrad_le : (UniqueFactorizationMonoid.radical (a * b * c)).natDegree ≤
        a.natDegree + b.natDegree + c.natDegree := by
      refine (Polynomial.natDegree_le_of_dvd (radical_dvd_self (a * b * c))
        (mul_ne_zero (mul_ne_zero ha hb) hc)).trans_eq ?_
      rw [Polynomial.natDegree_mul (mul_ne_zero ha hb) hc, Polynomial.natDegree_mul ha hb]
    exact ineq_pqr_contradiction (da := a.natDegree) (db := b.natDegree) (dc := c.natDegree)
      hp hq hr hineq (by omega) (by omega) (by omega)

private lemma find_contract {a : k[X]} (ha : a ≠ 0) (hda : derivative a = 0)
    (chn0 : ringChar k ≠ 0) :
    ∃ ca : k[X], ca ≠ 0 ∧ a = expand k (ringChar k) ca ∧
      a.natDegree = ca.natDegree * ringChar k := by
  have heq : a = expand k (ringChar k) (contract (ringChar k) a) :=
    (Polynomial.expand_contract (ringChar k) hda chn0).symm
  refine ⟨contract (ringChar k) a, ?_, heq, ?_⟩
  · intro h
    rw [h, map_zero] at heq
    exact ha heq
  · rw [← Polynomial.natDegree_expand, ← heq]

/-- Second stage of the Fermat--Catalan proof: under the hypotheses of `flt_catalan`,
$\deg(a) = 0$, proved via `flt_catalan_deriv` and infinite descent (`Nat.case_strong_induction_on`)
on `a.natDegree` in positive characteristic. -/
theorem flt_catalan_aux
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hineq : q * r + r * p + p * q ≤ p * q * r)
    (chp : ¬ ringChar k ∣ p) (chq : ¬ ringChar k ∣ q) (chr : ¬ ringChar k ∣ r)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    {u v w : k} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (heq : C u * a ^ p + C v * b ^ q + C w * c ^ r = 0) :
    a.natDegree = 0 := by
  rcases eq_or_ne (ringChar k) 0 with ch0 | chn0
  · obtain ⟨da, -, -⟩ := flt_catalan_deriv hp hq hr hineq chp chq chr ha hb hc hab hu hv hw heq
    have : CharZero k := charZero_of_inj_zero fun n h ↦
      zero_dvd_iff.mp (ch0 ▸ (ringChar.spec k n).mp h)
    exact derivative_eq_zero_iff_natDegree_eq_zero.mp da
  · generalize eq_d : a.natDegree = d
    induction d using Nat.case_strong_induction_on generalizing a b c ha hb hc hab heq with
    | zero => rfl
    | succ d ih_d =>
      obtain ⟨ad, bd, cd⟩ :=
        flt_catalan_deriv hp hq hr hineq chp chq chr ha hb hc hab hu hv hw heq
      obtain ⟨ca, ca_nz, eq_a, eq_deg_a⟩ := find_contract ha ad chn0
      obtain ⟨cb, cb_nz, eq_b, _⟩ := find_contract hb bd chn0
      obtain ⟨cc, cc_nz, eq_c, _⟩ := find_contract hc cd chn0
      set ch := ringChar k
      have hch_ne_one : ch ≠ 1 := CharP.ringChar_ne_one
      have hch2 : 2 ≤ ch := by omega
      have hca_le : ca.natDegree ≤ d := by
        have h1 : ca.natDegree * 2 ≤ ca.natDegree * ch := Nat.mul_le_mul_left _ hch2
        omega
      have hcop_ca : IsCoprime ca cb :=
        (Polynomial.isCoprime_expand chn0).mp (eq_a ▸ eq_b ▸ hab)
      have heq_ca : C u * ca ^ p + C v * cb ^ q + C w * cc ^ r = 0 := by
        rw [eq_a, eq_b, eq_c, ← expand_C ch u, ← expand_C ch v, ← expand_C ch w] at heq
        simp_rw [← map_pow, ← map_mul, ← map_add] at heq
        exact (Polynomial.expand_eq_zero (Nat.pos_of_ne_zero chn0)).mp heq
      have hca0 : ca.natDegree = 0 :=
        ih_d ca.natDegree hca_le ca_nz cb_nz cc_nz hcop_ca heq_ca rfl
      rw [← eq_d, eq_deg_a, hca0, zero_mul]

/-- **Fermat--Catalan Theorem for Polynomials**: let $p, q, r \ge 1$ be integers not divisible by
the characteristic of $k$ such that $q r + r p + p q \le p q r$, and let $u, v, w \in k$ be
nonzero constants. Then any nonzero polynomials $a, b, c \in k[X]$ with `IsCoprime a b` and
$u a^p + v b^q + w c^r = 0$ are constants ($\deg a = \deg b = \deg c = 0$). -/
theorem flt_catalan
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hineq : q * r + r * p + p * q ≤ p * q * r)
    (chp : ¬ ringChar k ∣ p) (chq : ¬ ringChar k ∣ q) (chr : ¬ ringChar k ∣ r)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    {u v w : k} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (heq : C u * a ^ p + C v * b ^ q + C w * c ^ r = 0) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have hbc : IsCoprime b c := rot_coprime hp hq hr hu hv hw heq hab
  have heq' : C v * b ^ q + C w * c ^ r + C u * a ^ p = 0 := by rwa [add_rotate] at heq
  have hca : IsCoprime c a := rot_coprime hq hr hp hv hw hu heq' hbc
  have heq'' : C w * c ^ r + C u * a ^ p + C v * b ^ q = 0 := by rwa [add_rotate] at heq'
  refine ⟨?_, ?_, ?_⟩
  · exact flt_catalan_aux hp hq hr hineq chp chq chr ha hb hc hab hu hv hw heq
  · exact flt_catalan_aux hq hr hp (by linarith) chq chr chp hb hc ha hbc hv hw hu heq'
  · exact flt_catalan_aux hr hp hq (by linarith) chr chp chq hc ha hb hca hw hu hv heq''

/-- Rational-reciprocal formulation of the Fermat--Catalan theorem for polynomials: if
$p, q, r \ge 1$ are not divisible by the characteristic of $k$ and satisfy
$1 / p + 1 / q + 1 / r \le 1$ in $\mathbb{Q}$, then any nonzero coprime polynomials
$a, b, c \in k[X]$ satisfying $u a^p + v b^q + w c^r = 0$ with $u, v, w \in k^\times$ are
constants. -/
theorem flt_catalan_of_inv_add_le_one
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hineq : (1 : ℚ) / p + 1 / q + 1 / r ≤ 1)
    (chp : ¬ ringChar k ∣ p) (chq : ¬ ringChar k ∣ q) (chr : ¬ ringChar k ∣ r)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    {u v w : k} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (heq : C u * a ^ p + C v * b ^ q + C w * c ^ r = 0) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have hpq : (0 : ℚ) < p := by positivity
  have hqq : (0 : ℚ) < q := by positivity
  have hrq : (0 : ℚ) < r := by positivity
  have hrat : ((q * r + r * p + p * q : ℕ) : ℚ) ≤ ((p * q * r : ℕ) : ℚ) := by
    push_cast
    rw [div_add_div _ _ hpq.ne' hqq.ne', div_add_div _ _ (mul_ne_zero hpq.ne' hqq.ne') hrq.ne',
      div_le_iff₀ (by positivity)] at hineq
    linarith
  exact flt_catalan hp hq hr (by exact_mod_cast hrat) chp chq chr ha hb hc hab hu hv hw heq

/-- **Fermat's Last Theorem for Polynomials**: let $n \ge 3$ be an integer not divisible by the
characteristic of $k$. Then any nonzero coprime polynomials $a, b, c \in k[X]$ satisfying
$a^n + b^n = c^n$ are constants ($\deg a = \deg b = \deg c = 0$). -/
theorem flt {n : ℕ} (hn : 3 ≤ n) (chn : ¬ ringChar k ∣ n)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (heq : a ^ n + b ^ n = c ^ n) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have hn_pos : 0 < n := by omega
  have hineq : n * n + n * n + n * n ≤ n * n * n := by
    have h : 3 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hn
    linarith
  have heq' : C (1 : k) * a ^ n + C (1 : k) * b ^ n + C (-1 : k) * c ^ n = 0 := by
    simp only [map_one, map_neg, one_mul, neg_one_mul]
    linear_combination heq
  exact flt_catalan hn_pos hn_pos hn_pos hineq chn chn chn ha hb hc hab
    one_ne_zero one_ne_zero (neg_ne_zero.mpr one_ne_zero) heq'

/-- Semiring formulation `FermatLastTheoremWith' k[X] n` of Fermat's Last Theorem for polynomials:
for $n \ge 3$ not divisible by $\mathrm{char}(k)$, every nonzero solution $(a, b, c)$ of
$a^n + b^n = c^n$ in $k[X]$ is a common polynomial multiple of units. -/
theorem fermatLastTheoremWith'_polynomial {n : ℕ} (hn : 3 ≤ n) (chn : ¬ ringChar k ∣ n) :
    FermatLastTheoremWith' k[X] n := by
  classical
  intro a b c ha hb hc heq
  set d := EuclideanDomain.gcd a b
  obtain ⟨a', eq_a⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', eq_b⟩ := EuclideanDomain.gcd_dvd_right a b
  have hd : d ≠ 0 := fun h ↦ ha (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left a b))
  have heq_d : d ^ n * (a' ^ n + b' ^ n) = c ^ n := by
    rw [mul_add, ← mul_pow, ← mul_pow, ← eq_a, ← eq_b, heq]
  obtain ⟨c', eq_c⟩ : d ∣ c :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (by omega)).mp ⟨a' ^ n + b' ^ n, heq_d.symm⟩
  have ha' : a' ≠ 0 := right_ne_zero_of_mul (eq_a ▸ ha)
  have hb' : b' ≠ 0 := right_ne_zero_of_mul (eq_b ▸ hb)
  have hc' : c' ≠ 0 := right_ne_zero_of_mul (eq_c ▸ hc)
  have heq' : a' ^ n + b' ^ n = c' ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero n hd)
    rw [heq_d, eq_c, mul_pow]
  have hab' : IsCoprime a' b' := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    have hbez : d = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
      EuclideanDomain.gcd_eq_gcd_ab a b
    apply mul_left_cancel₀ hd
    calc d * (EuclideanDomain.gcdA a b * a' + EuclideanDomain.gcdB a b * b')
        = d * a' * EuclideanDomain.gcdA a b + d * b' * EuclideanDomain.gcdB a b := by ring
      _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← eq_a, ← eq_b]
      _ = d * 1 := by rw [← hbez, mul_one]
  obtain ⟨hda', hdb', hdc'⟩ := flt hn chn ha' hb' hc' hab' heq'
  obtain ⟨ca', hca'⟩ := Polynomial.natDegree_eq_zero.mp hda'
  obtain ⟨cb', hcb'⟩ := Polynomial.natDegree_eq_zero.mp hdb'
  obtain ⟨cc', hcc'⟩ := Polynomial.natDegree_eq_zero.mp hdc'
  refine ⟨d, a', b', c', ⟨by rw [eq_a, mul_comm], by rw [eq_b, mul_comm], by rw [eq_c, mul_comm]⟩,
    ?_⟩
  rw [← hca'] at ha' ⊢
  rw [← hcb'] at hb' ⊢
  rw [← hcc'] at hc' ⊢
  exact ⟨Polynomial.isUnit_C.mpr (Ne.isUnit (C_ne_zero.mp ha')),
    Polynomial.isUnit_C.mpr (Ne.isUnit (C_ne_zero.mp hb')),
    Polynomial.isUnit_C.mpr (Ne.isUnit (C_ne_zero.mp hc'))⟩

/-- Eberl's derivative formulation of polynomial Fermat's Last Theorem: if nonzero coprime
polynomials $a, b, c \in k[X]$ satisfy $a^n + b^n + c^n = 0$ and at least one of $(a^n)'$,
$(b^n)'$, or $(c^n)'$ is nonzero, then $n \le 2$. -/
theorem eberl_fermat_poly {n : ℕ} {a b c : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (heq : a ^ n + b ^ n + c ^ n = 0)
    (hderiv : derivative (a ^ n) ≠ 0 ∨ derivative (b ^ n) ≠ 0 ∨ derivative (c ^ n) ≠ 0) :
    n ≤ 2 := by
  classical
  by_contra! hn3
  have hn_pos : 0 < n := by omega
  rcases abc (pow_ne_zero n ha) (pow_ne_zero n hb) (pow_ne_zero n hc) hab.pow heq with
    ⟨hda, hdb, hdc⟩ | hineq
  · rcases hderiv with h | h | h
    · exact h hda
    · exact h hdb
    · exact h hdc
  · have hrad_dvd :
        UniqueFactorizationMonoid.radical (a ^ n * b ^ n * c ^ n) ∣
          UniqueFactorizationMonoid.radical (a ^ n) * UniqueFactorizationMonoid.radical (b ^ n) *
            UniqueFactorizationMonoid.radical (c ^ n) :=
      UniqueFactorizationMonoid.radical_mul_dvd.trans
        (mul_dvd_mul_right UniqueFactorizationMonoid.radical_mul_dvd _)
    have hrad_ne :
        UniqueFactorizationMonoid.radical (a ^ n) * UniqueFactorizationMonoid.radical (b ^ n) *
          UniqueFactorizationMonoid.radical (c ^ n) ≠ 0 :=
      mul_ne_zero (mul_ne_zero UniqueFactorizationMonoid.radical_ne_zero
        UniqueFactorizationMonoid.radical_ne_zero) UniqueFactorizationMonoid.radical_ne_zero
    have hrad_le : (UniqueFactorizationMonoid.radical (a ^ n * b ^ n * c ^ n)).natDegree ≤
        a.natDegree + b.natDegree + c.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hrad_dvd hrad_ne
      rw [Polynomial.natDegree_mul (mul_ne_zero UniqueFactorizationMonoid.radical_ne_zero
        UniqueFactorizationMonoid.radical_ne_zero) UniqueFactorizationMonoid.radical_ne_zero,
        Polynomial.natDegree_mul UniqueFactorizationMonoid.radical_ne_zero
          UniqueFactorizationMonoid.radical_ne_zero,
        radical_pow a hn_pos, radical_pow b hn_pos, radical_pow c hn_pos] at h1
      have hra : (UniqueFactorizationMonoid.radical a).natDegree ≤ a.natDegree :=
        Polynomial.natDegree_le_of_dvd (radical_dvd_self a) ha
      have hrb : (UniqueFactorizationMonoid.radical b).natDegree ≤ b.natDegree :=
        Polynomial.natDegree_le_of_dvd (radical_dvd_self b) hb
      have hrc : (UniqueFactorizationMonoid.radical c).natDegree ≤ c.natDegree :=
        Polynomial.natDegree_le_of_dvd (radical_dvd_self c) hc
      omega
    rw [max₃_add_one_le_iff, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_pow] at hineq
    have hsum_ineq :
        n * (a.natDegree + b.natDegree + c.natDegree) + 3 ≤
          3 * (a.natDegree + b.natDegree + c.natDegree) := by
      linarith [hineq.1, hineq.2.1, hineq.2.2, hrad_le]
    nlinarith

/-- Unconditional characteristic-divisibility disjunction for polynomial FLT: for any $n \ge 3$
and nonzero coprime polynomials $a, b, c \in k[X]$ satisfying $a^n + b^n = c^n$, either the
characteristic of $k$ divides $n$ or $a, b, c \in k$ are constants. -/
theorem flt_char_dvd_or_natDegree_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (heq : a ^ n + b ^ n = c ^ n) :
    ringChar k ∣ n ∨ (a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0) := by
  by_cases hch : ringChar k ∣ n
  · exact Or.inl hch
  · exact Or.inr (flt hn hch ha hb hc hab heq)

end FermatCatalan

end Papers.arxiv_2408_15180
