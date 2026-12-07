module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pang Ern, "Finding Squares in a
   Product of Squares", arXiv:2411.00012, https://arxiv.org/abs/2411.00012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_2411_00012.GaussianProduct

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Legendre Symbols, Hensel Solution Counts, and $p$-adic Valuation Bounds

Formalization in Lean 4 under standard Lean axioms of the second half of Section 2 (`lines 171–259`)
and the crucial valuation estimates of Section 3 (`lines 289–349`) of Thang Pang Ern,
*Finding Squares in a Product involving Squares*, `arXiv:2411.00012v2`
(`main.tex`).

This module develops:
1. **Legendre symbol, quadratic reciprocity, and residue congruences (`lines 171–194`)**:
   the three-branch characterization of `legendreSym`
   (`Papers.«arxiv-2411.00012».legendreSym_eq_ite`,
   `Papers.«arxiv-2411.00012».legendreSym_three_cases`), quadratic reciprocity in $(p - 1)/2 \cdot
   (q - 1)/2$
   form (`Papers.«arxiv-2411.00012».legendreSym_mul_symm_of_odd_primes`), the $p \equiv 1 \pmod 4$
   criterion
   for odd prime divisors of $k^2 + 1$ and $P_n$
   (`Papers.«arxiv-2411.00012».mod_four_eq_one_of_odd_prime_dvd_sq_add_one`,
   `Papers.«arxiv-2411.00012».mod_four_eq_one_of_odd_prime_dvd_sqPlusOneProd`,
   `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_zero_of_mod_four_ne_one`), and the unique
   zero
   solution to $x^2 \equiv 0 \pmod p$ (`Papers.«arxiv-2411.00012».sq_modEq_zero_iff`,
   `Papers.«arxiv-2411.00012».int_sq_modEq_zero_iff`).
2. **Hensel lifting and solution counts in intervals of length $p^j$ (`lines 195–217`)**:
   counterexamples at $p = 2$ to the unrestricted congruence count in
   `\label{important theorem pj}` (`Papers.«arxiv-2411.00012».card_Ico_sq_modEq_one_two_pow_one`,
   `Papers.«arxiv-2411.00012».card_Ico_sq_modEq_one_two_pow_three`,
   `Papers.«arxiv-2411.00012».not_forall_prime_card_Ico_sq_modEq_one_eq_two`), the repaired exact
   count of
   $2$ solutions to $x^2 \equiv 1 \pmod{p^j}$ for every odd prime $p$ and $j \ge 1$
   (`Papers.«arxiv-2411.00012».card_Ico_sq_modEq_one_eq_two`,
   `Papers.«arxiv-2411.00012».card_Ioc_sq_modEq_one_eq_two`,
   `Papers.«arxiv-2411.00012».int_card_Ico_sq_modEq_one_eq_two`), and the companion Hensel lift and
   exact
   count of $2$ solutions to $p^j \mid x^2 + 1$ for every prime $p \equiv 1 \pmod 4$ and
   $j \ge 1$ (`Papers.«arxiv-2411.00012».card_Ico_dvd_sq_add_one_eq_two`,
   `Papers.«arxiv-2411.00012».card_Ioc_dvd_sq_add_one_eq_two`,
   `Papers.«arxiv-2411.00012».card_Icc_dvd_sq_add_one_le_two_mul_ceil`).
3. **Exact valuation sum identities and first $(\alpha_p, \beta_p)$ bounds (`lines 218–259`)**:
   layer-cake valuation sums for $v_p(P_n)$ and $v_p(n!)$
   (`Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_sum`,
   `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_le_sum_two_mul_ceil`,
   `Papers.«arxiv-2411.00012».padicValNat_factorial_eq_sum`), counterexamples on primes $p \equiv 1
   \pmod 4$
   to the denominator typo `/ p` in `\label{alpha beta first bounds lemma}`
   (`Papers.«arxiv-2411.00012».erratum_alpha_beta_first_bounds_two_five`,
   `Papers.«arxiv-2411.00012».erratum_alpha_beta_first_bounds_four_seventeen`), the repaired
   $\frac{1}{2}\alpha_p - \beta_p$ sum bound
   (`Papers.«arxiv-2411.00012».half_padicValNat_sqPlusOneProd_sub_factorial_le_sum`), the
   ceiling-minus-floor
   lemma (`Papers.«arxiv-2411.00012».ceil_sub_floor_eq_ite`,
   `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_zero_of_mem_range_intCast`,
   `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_one_of_not_mem_range_intCast`), and the bound
   $\frac{1}{2}\alpha_p - \beta_p \le \log(n^2 + 1)/\log p$
   (`Papers.«arxiv-2411.00012».half_padicValNat_sqPlusOneProd_sub_factorial_le_log_div`).
4. **Crucial valuation estimates (`lines 289–349`)**:
   $\alpha_p \le 2$ for $p > n$ (`Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_le_two_of_gt`)
   and
   both lower bounds on $\beta_p$ for $p \le n$
   (`Papers.«arxiv-2411.00012».sub_div_sub_one_sub_log_div_le_padicValNat_factorial`,
   `Papers.«arxiv-2411.00012».sub_one_div_sub_one_sub_log_sq_add_one_le`,
   `Papers.«arxiv-2411.00012».sub_one_div_sub_one_sub_log_sq_add_one_le_padicValNat_factorial`).

## Main declarations

- **Legendre symbol and residue congruences**:
  - `Papers.«arxiv-2411.00012».legendreSym_eq_ite`,
  `Papers.«arxiv-2411.00012».legendreSym_three_cases`,
    `Papers.«arxiv-2411.00012».legendreSym_mul_symm_of_odd_primes`.
  - `Papers.«arxiv-2411.00012».mod_four_eq_one_of_odd_prime_dvd_sq_add_one`,
    `Papers.«arxiv-2411.00012».mod_four_eq_one_of_odd_prime_dvd_sqPlusOneProd`,
    `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_zero_of_mod_four_ne_one`.
  - `Papers.«arxiv-2411.00012».sq_modEq_zero_iff`,
  `Papers.«arxiv-2411.00012».int_sq_modEq_zero_iff`.
- **Hensel lifting and solution counts**:
  - `Papers.«arxiv-2411.00012».card_Ico_sq_modEq_one_two_pow_one`,
    `Papers.«arxiv-2411.00012».card_Ico_sq_modEq_one_two_pow_three`,
    `Papers.«arxiv-2411.00012».not_forall_prime_card_Ico_sq_modEq_one_eq_two`.
  - `Papers.«arxiv-2411.00012».card_Ico_sq_modEq_one_eq_two`,
    `Papers.«arxiv-2411.00012».card_Ioc_sq_modEq_one_eq_two`,
    `Papers.«arxiv-2411.00012».int_card_Ico_sq_modEq_one_eq_two`.
  - `Papers.«arxiv-2411.00012».card_Ico_dvd_sq_add_one_eq_two`,
    `Papers.«arxiv-2411.00012».card_Ioc_dvd_sq_add_one_eq_two`,
    `Papers.«arxiv-2411.00012».card_Icc_dvd_sq_add_one_le_two_mul_ceil`.
- **Valuation sums and $(\alpha_p, \beta_p)$ bounds**:
  - `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_sum`,
    `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_le_sum_two_mul_ceil`,
    `Papers.«arxiv-2411.00012».padicValNat_factorial_eq_sum`.
  - `Papers.«arxiv-2411.00012».erratum_alpha_beta_first_bounds_two_five`,
    `Papers.«arxiv-2411.00012».erratum_alpha_beta_first_bounds_four_seventeen`,
    `Papers.«arxiv-2411.00012».half_padicValNat_sqPlusOneProd_sub_factorial_le_sum`.
  - `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_ite`,
    `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_zero_of_mem_range_intCast`,
    `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_one_of_not_mem_range_intCast`,
    `Papers.«arxiv-2411.00012».half_padicValNat_sqPlusOneProd_sub_factorial_le_log_div`.
- **Section 3 valuation estimates**:
  - `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_le_two_of_gt`,
    `Papers.«arxiv-2411.00012».sub_div_sub_one_sub_log_div_le_padicValNat_factorial`,
    `Papers.«arxiv-2411.00012».sub_one_div_sub_one_sub_log_sq_add_one_le`,
    `Papers.«arxiv-2411.00012».sub_one_div_sub_one_sub_log_sq_add_one_le_padicValNat_factorial`.

## Source correspondence

Corresponds to `main.tex` (`lines 171–259` and `289–349`):
- Legendre symbol definition and quadratic reciprocity Eq. (16) (`lines 172–182`,
  `\label{law of quadratic reciprocity}`): `Papers.«arxiv-2411.00012».legendreSym_eq_ite`,
  `Papers.«arxiv-2411.00012».legendreSym_three_cases`,
  `Papers.«arxiv-2411.00012».legendreSym_mul_symm_of_odd_primes`.
- Odd prime divisors of $k^2 + 1$ (`lines 183–188`, `\label{important lemma}`):
  `Papers.«arxiv-2411.00012».mod_four_eq_one_of_odd_prime_dvd_sq_add_one`,
  `Papers.«arxiv-2411.00012».mod_four_eq_one_of_odd_prime_dvd_sqPlusOneProd`,
  `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_zero_of_mod_four_ne_one`.
- Unique solution to $x^2 \equiv 0 \pmod p$ (`lines 189–194`):
  `Papers.«arxiv-2411.00012».sq_modEq_zero_iff`, `Papers.«arxiv-2411.00012».int_sq_modEq_zero_iff`.
- Solutions to $x^2 \equiv \pm 1 \pmod{p^j}$ in intervals of length $p^j$ (`lines 195–217`,
  `\label{important theorem pj}`, Eqs. (17)–(23)):
  `Papers.«arxiv-2411.00012».card_Ico_sq_modEq_one_eq_two`,
  `Papers.«arxiv-2411.00012».card_Ioc_sq_modEq_one_eq_two`,
  `Papers.«arxiv-2411.00012».int_card_Ico_sq_modEq_one_eq_two`,
  `Papers.«arxiv-2411.00012».card_Ico_dvd_sq_add_one_eq_two`,
  `Papers.«arxiv-2411.00012».card_Ioc_dvd_sq_add_one_eq_two`,
  `Papers.«arxiv-2411.00012».card_Icc_dvd_sq_add_one_le_two_mul_ceil`.
- Layer-cake valuation sums and first $(\alpha_p, \beta_p)$ bound (`lines 218–237`,
  `\label{alpha beta first bounds lemma}`, Eqs. (24)–(32)):
  `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_sum`,
  `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_le_sum_two_mul_ceil`,
  `Papers.«arxiv-2411.00012».padicValNat_factorial_eq_sum`,
  `Papers.«arxiv-2411.00012».half_padicValNat_sqPlusOneProd_sub_factorial_le_sum`.
- Ceiling minus floor (`lines 239–244`, `\label{floor and ceiling function lemma}`):
  `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_ite`,
  `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_zero_of_mem_range_intCast`,
  `Papers.«arxiv-2411.00012».ceil_sub_floor_eq_one_of_not_mem_range_intCast`.
- Upper bound on $\frac{1}{2}\alpha_p - \beta_p$ (`lines 245–258`,
  `\label{second important theorem}`, Eqs. (33)–(36)):
  `Papers.«arxiv-2411.00012».half_padicValNat_sqPlusOneProd_sub_factorial_le_log_div`.
- Crucial valuation estimates (`lines 289–349`, `\label{estimate 1 crucial}`,
  `\label{estimate 2 crucial}`): `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_le_two_of_gt`,
  `Papers.«arxiv-2411.00012».sub_div_sub_one_sub_log_div_le_padicValNat_factorial`,
  `Papers.arxiv_2411_00012.sub_one_div_sub_one_sub_log_sq_add_one_le`,
  `Papers.arxiv_2411_00012.sub_one_div_sub_one_sub_log_sq_add_one_le_padicValNat_factorial`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2411_00012

/-! ### Legendre symbol, quadratic reciprocity, and residue congruences -/

/-- Three-branch characterization of `legendreSym p a` matching the piecewise definition for any
prime `p` (in particular any odd prime). -/
theorem legendreSym_eq_ite {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a =
      if (p : ℤ) ∣ a then 0
      else if IsSquare (a : ZMod p) then 1
      else -1 := by
  have hz : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm
  split_ifs with hdiv hsq
  · exact (legendreSym.eq_zero_iff p a).mpr (hz.mp hdiv)
  · exact (legendreSym.eq_one_iff p (hz.not.mp hdiv)).mpr hsq
  · exact (legendreSym.eq_neg_one_iff p).mpr hsq

/-- Explicit three-case equivalence characterizing `legendreSym p a = 1`, `-1`, and `0`. -/
theorem legendreSym_three_cases {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (legendreSym p a = 1 ↔ IsSquare (a : ZMod p) ∧ ¬ (p : ℤ) ∣ a) ∧
      (legendreSym p a = -1 ↔ ¬ IsSquare (a : ZMod p)) ∧
      (legendreSym p a = 0 ↔ (p : ℤ) ∣ a) := by
  have hz : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm
  refine ⟨?_, legendreSym.eq_neg_one_iff p, (legendreSym.eq_zero_iff p a).trans hz.symm⟩
  constructor
  · intro h
    have hne : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [(legendreSym.eq_zero_iff p a).mpr h0] at h
      omega
    exact ⟨(legendreSym.eq_one_iff p hne).mp h, hz.not.mpr hne⟩
  · rintro ⟨hsq, hndiv⟩
    exact (legendreSym.eq_one_iff p (hz.not.mp hndiv)).mpr hsq

/-- Law of quadratic reciprocity for distinct odd primes $p \ne q$:
$(q / p)(p / q) = (-1)^{((p - 1)/2) \cdot ((q - 1)/2)}$. -/
theorem legendreSym_mul_symm_of_odd_primes {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  have hq_odd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq
  have hp_div : (p - 1) / 2 = p / 2 := by omega
  have hq_div : (q - 1) / 2 = q / 2 := by omega
  rw [hp_div, hq_div]
  exact legendreSym.quadratic_reciprocity hp hq hpq

/-- Every odd prime $p$ dividing $k^2 + 1$ satisfies $p \equiv 1 \pmod 4$. -/
theorem mod_four_eq_one_of_odd_prime_dvd_sq_add_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ k ^ 2 + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (k ^ 2 + 1) p).mpr hdvd
  have hsq : (k : ZMod p) ^ 2 = -1 := by
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).mpr hp2
  omega

/-- Every odd prime $p$ dividing $P_n = \prod_{k=1}^n (k^2 + 1)$ satisfies $p \equiv 1 \pmod 4$. -/
theorem mod_four_eq_one_of_odd_prime_dvd_sqPlusOneProd {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ sqPlusOneProd n) : p % 4 = 1 := by
  rw [sqPlusOneProd_def] at hdvd
  obtain ⟨k, _, hkdvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp hdvd
  exact mod_four_eq_one_of_odd_prime_dvd_sq_add_one hp hp2 hkdvd

/-- Every odd prime $p \not\equiv 1 \pmod 4$ has $p$-adic valuation $v_p(P_n) = 0$. -/
theorem padicValNat_sqPlusOneProd_eq_zero_of_mod_four_ne_one {p n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hmod : p % 4 ≠ 1) : padicValNat p (sqPlusOneProd n) = 0 := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  refine Or.inr (Or.inr fun hdvd ↦ ?_)
  exact hmod (mod_four_eq_one_of_odd_prime_dvd_sqPlusOneProd hp hp2 hdvd)

/-- For any prime $p$ and $x \in \mathbb{N}$, $x^2 \equiv 0 \pmod p$ if and only if
$x \equiv 0 \pmod p$. -/
theorem sq_modEq_zero_iff {p x : ℕ} (hp : p.Prime) : x ^ 2 ≡ 0 [MOD p] ↔ x ≡ 0 [MOD p] := by
  simp only [Nat.modEq_zero_iff_dvd, sq]
  exact ⟨fun h ↦ (hp.dvd_mul.mp h).elim id id, fun h ↦ dvd_mul_of_dvd_left h x⟩

/-- For any prime $p$ and $x \in \mathbb{Z}$, $x^2 \equiv 0 \pmod p$ if and only if
$x \equiv 0 \pmod p$. -/
theorem int_sq_modEq_zero_iff {p : ℕ} {x : ℤ} (hp : p.Prime) :
    x ^ 2 ≡ 0 [ZMOD (p : ℤ)] ↔ x ≡ 0 [ZMOD (p : ℤ)] := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [Int.modEq_zero_iff_dvd, sq]
  exact ⟨fun h ↦ (hpZ.dvd_or_dvd h).elim id id, fun h ↦ dvd_mul_of_dvd_left h x⟩

/-! ### Hensel lifting and solutions to $x^2 \equiv \pm 1 \pmod{p^j}$ in intervals -/

private lemma card_filter_zmod_of_injOn {ι : Type*} {m : ℕ} [NeZero m] (s : Finset ι)
    (castFn : ι → ZMod m) (hinj : Set.InjOn castFn (s : Set ι)) (hcard : #s = m)
    (P : ZMod m → Prop) [DecidablePred P] :
    #(s.filter (fun x ↦ P (castFn x))) = #(Finset.univ.filter P) := by
  have himg : s.image castFn = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard, ZMod.card]
  refine Finset.card_bij (fun x _ ↦ castFn x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  · intro x hx y hy hxy
    exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hmem : z ∈ s.image castFn := by
      rw [himg]
      exact Finset.mem_univ z
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩

private lemma nat_eq_of_zmod_eq_of_lt {m x y : ℕ} (hxy : (x : ZMod m) = (y : ZMod m))
    (h1 : x - y < m) (h2 : y - x < m) : x = y := by
  have hmod : x ≡ y [MOD m] := (ZMod.natCast_eq_natCast_iff x y m).mp hxy
  rcases le_total x y with hle | hle
  · have hdvd : m ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hmod
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd h2
    omega
  · have hdvd : m ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd h1
    omega

private lemma card_filter_Ico_zmod {m : ℕ} [NeZero m] (a : ℕ)
    (P : ZMod m → Prop) [DecidablePred P] :
    #((Finset.Ico a (a + m)).filter (fun x : ℕ ↦ P (x : ZMod m))) = #(Finset.univ.filter P) := by
  refine card_filter_zmod_of_injOn (Finset.Ico a (a + m)) (fun x : ℕ ↦ (x : ZMod m)) ?_
    (by rw [Nat.card_Ico, Nat.add_sub_cancel_left]) P
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
  exact nat_eq_of_zmod_eq_of_lt hxy (by omega) (by omega)

private lemma card_filter_Ioc_zmod {m : ℕ} [NeZero m] (a : ℕ)
    (P : ZMod m → Prop) [DecidablePred P] :
    #((Finset.Ioc a (a + m)).filter (fun x : ℕ ↦ P (x : ZMod m))) = #(Finset.univ.filter P) := by
  refine card_filter_zmod_of_injOn (Finset.Ioc a (a + m)) (fun x : ℕ ↦ (x : ZMod m)) ?_
    (by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]) P
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Ioc] at hx hy
  exact nat_eq_of_zmod_eq_of_lt hxy (by omega) (by omega)

private lemma int_card_filter_Ico_zmod {m : ℕ} (hm : 0 < m) [NeZero m] (a : ℤ)
    (P : ZMod m → Prop) [DecidablePred P] :
    #((Finset.Ico a (a + (m : ℤ))).filter (fun x : ℤ ↦ P (x : ZMod m))) =
      #(Finset.univ.filter P) := by
  refine card_filter_zmod_of_injOn (Finset.Ico a (a + (m : ℤ))) (fun x : ℤ ↦ (x : ZMod m)) ?_
    (by rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]) P
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
  have hdvd : (m : ℤ) ∣ y - x := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp hxy
  obtain ⟨k, hk⟩ := hdvd
  have hlt_sub : -(m : ℤ) < y - x ∧ y - x < (m : ℤ) := by
    constructor <;> omega
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hbound1 : -(m : ℤ) < (m : ℤ) * k := hk ▸ hlt_sub.1
  have hbound2 : (m : ℤ) * k < (m : ℤ) := hk ▸ hlt_sub.2
  have hk_zero : k = 0 := by nlinarith
  rw [hk_zero, mul_zero] at hk
  omega

/-- Counterexample at $p = 2, j = 1$ to the unrestricted $2$-solution count: every interval of
length $2^1$ contains exactly $1$ solution to $x^2 \equiv 1 \pmod{2^1}$. -/
theorem card_Ico_sq_modEq_one_two_pow_one (a : ℕ) :
    #{x ∈ Finset.Ico a (a + 2 ^ 1) | x ^ 2 ≡ 1 [MOD 2 ^ 1]} = 1 := by
  have hcongr :
      #{x ∈ Finset.Ico a (a + 2 ^ 1) | x ^ 2 ≡ 1 [MOD 2 ^ 1]} =
        #((Finset.Ico a (a + 2 ^ 1)).filter (fun x : ℕ ↦ (x : ZMod (2 ^ 1)) ^ 2 = 1)) := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  rw [hcongr, card_filter_Ico_zmod a (fun z : ZMod (2 ^ 1) ↦ z ^ 2 = 1)]
  decide

/-- Counterexample at $p = 2, j = 3$ to the unrestricted $2$-solution count: every interval of
length $2^3$ contains $4$ solutions to $x^2 \equiv 1 \pmod{2^3}$. -/
theorem card_Ico_sq_modEq_one_two_pow_three (a : ℕ) :
    #{x ∈ Finset.Ico a (a + 2 ^ 3) | x ^ 2 ≡ 1 [MOD 2 ^ 3]} = 4 := by
  have hcongr :
      #{x ∈ Finset.Ico a (a + 2 ^ 3) | x ^ 2 ≡ 1 [MOD 2 ^ 3]} =
        #((Finset.Ico a (a + 2 ^ 3)).filter (fun x : ℕ ↦ (x : ZMod (2 ^ 3)) ^ 2 = 1)) := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  rw [hcongr, card_filter_Ico_zmod a (fun z : ZMod (2 ^ 3) ↦ z ^ 2 = 1)]
  decide

/-- Refutation of the unrestricted prime quantification for intervals of length $p^j$ having
exactly $2$ solutions to $x^2 \equiv 1 \pmod{p^j}$. -/
theorem not_forall_prime_card_Ico_sq_modEq_one_eq_two :
    ¬ ∀ p : ℕ, p.Prime → ∀ j ≥ 1, ∀ a : ℕ,
      #{x ∈ Finset.Ico a (a + p ^ j) | x ^ 2 ≡ 1 [MOD p ^ j]} = 2 := by
  intro h
  have h2 := h 2 Nat.prime_two 1 le_rfl 0
  rw [card_Ico_sq_modEq_one_two_pow_one] at h2
  omega

private lemma zmod_sq_eq_iff_of_odd_prime_pow {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (r : ZMod (p ^ j)) (hr_ndvd : ¬ (p : ℤ) ∣ (r.val : ℤ)) :
    (∀ z : ZMod (p ^ j), z ^ 2 = r ^ 2 ↔ z = r ∨ z = -r) ∧ r ≠ -r := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
  have hnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hnat : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hnat |>.resolve_left hp.ne_one)
  have hr_ne : r ≠ -r := by
    intro h
    have h2r : ((2 * (r.val : ℤ) : ℤ) : ZMod (p ^ j)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination h
    have hdvd2r : ((p ^ j : ℕ) : ℤ) ∣ 2 * (r.val : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2r
    have hp2r : (p : ℤ) ∣ 2 * (r.val : ℤ) := by
      have hp_div : (p : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self p (by omega : j ≠ 0)
      exact hp_div.trans hdvd2r
    exact (hpZ.dvd_or_dvd hp2r).elim hnot2 hr_ndvd
  refine ⟨fun z ↦ ⟨fun hz ↦ ?_, ?_⟩, hr_ne⟩
  · have hmul : (z - r) * (z + r) = 0 := by linear_combination hz
    set a : ℤ := (z.val : ℤ)
    set b : ℤ := (r.val : ℤ)
    have hz_cast : (a : ZMod (p ^ j)) = z := by simp [a]
    have hr_cast : (b : ZMod (p ^ j)) = r := by simp [b]
    have hdvd : ((p ^ j : ℕ) : ℤ) ∣ (a - b) * (a + b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hz_cast, hr_cast]
      exact hmul
    rw [Nat.cast_pow] at hdvd
    have hnot_both : ¬ ((p : ℤ) ∣ a - b ∧ (p : ℤ) ∣ a + b) := by
      rintro ⟨h1, h2⟩
      have h2b : (p : ℤ) ∣ 2 * b := by
        have hsub : 2 * b = (a + b) - (a - b) := by ring
        rw [hsub]
        exact dvd_sub h2 h1
      exact (hpZ.dvd_or_dvd h2b).elim hnot2 hr_ndvd
    by_cases hsub_dvd : (p : ℤ) ∣ a - b
    · have hadd_ndvd : ¬ (p : ℤ) ∣ a + b := fun h ↦ hnot_both ⟨hsub_dvd, h⟩
      have hcop : IsCoprime ((p : ℤ) ^ j) (a + b) :=
        ((hpZ.coprime_iff_not_dvd).mpr hadd_ndvd).pow_left
      have hdvd_sub : ((p ^ j : ℕ) : ℤ) ∣ a - b := by
        rw [Nat.cast_pow]
        exact hcop.dvd_of_dvd_mul_right hdvd
      have hzero : ((a - b : ℤ) : ZMod (p ^ j)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_sub
      push_cast at hzero
      rw [hz_cast, hr_cast] at hzero
      exact Or.inl (sub_eq_zero.mp hzero)
    · have hcop : IsCoprime ((p : ℤ) ^ j) (a - b) :=
        ((hpZ.coprime_iff_not_dvd).mpr hsub_dvd).pow_left
      have hdvd_add : ((p ^ j : ℕ) : ℤ) ∣ a + b := by
        rw [Nat.cast_pow]
        exact hcop.dvd_of_dvd_mul_left hdvd
      have hzero : ((a + b : ℤ) : ZMod (p ^ j)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_add
      push_cast at hzero
      rw [hz_cast, hr_cast] at hzero
      exact Or.inr (eq_neg_of_add_eq_zero_left hzero)
  · rintro (rfl | rfl) <;> ring

private lemma card_zmod_sq_eq_one_eq_two {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    [NeZero (p ^ j)] :
    #(Finset.univ.filter (fun z : ZMod (p ^ j) ↦ z ^ 2 = 1)) = 2 := by
  have h1_lt : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
  have hval1 : (1 : ZMod (p ^ j)).val = 1 := by
    have : Fact (1 < p ^ j) := ⟨h1_lt⟩
    exact ZMod.val_one (p ^ j)
  have hndvd : ¬ (p : ℤ) ∣ ((1 : ZMod (p ^ j)).val : ℤ) := by
    rw [hval1]
    exact_mod_cast hp.not_dvd_one
  obtain ⟨hsol, hne⟩ := zmod_sq_eq_iff_of_odd_prime_pow hp hp2 hj (1 : ZMod (p ^ j)) hndvd
  have hfilter : Finset.univ.filter (fun z : ZMod (p ^ j) ↦ z ^ 2 = 1) = {1, -1} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    simpa only [one_pow] using hsol z
  rw [hfilter, Finset.card_pair hne]

/-- For every odd prime $p$, $j \ge 1$, and $a \in \mathbb{N}$, the interval $[a, a + p^j)$
contains exactly $2$ solutions to $x^2 \equiv 1 \pmod{p^j}$. -/
theorem card_Ico_sq_modEq_one_eq_two {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (a : ℕ) :
    #{x ∈ Finset.Ico a (a + p ^ j) | x ^ 2 ≡ 1 [MOD p ^ j]} = 2 := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
  have hcongr :
      #{x ∈ Finset.Ico a (a + p ^ j) | x ^ 2 ≡ 1 [MOD p ^ j]} =
        #((Finset.Ico a (a + p ^ j)).filter (fun x : ℕ ↦ (x : ZMod (p ^ j)) ^ 2 = 1)) := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  rw [hcongr, card_filter_Ico_zmod a (fun z : ZMod (p ^ j) ↦ z ^ 2 = 1)]
  exact card_zmod_sq_eq_one_eq_two hp hp2 hj

/-- For every odd prime $p$, $j \ge 1$, and $a \in \mathbb{N}$, the interval $(a, a + p^j]$
contains exactly $2$ solutions to $x^2 \equiv 1 \pmod{p^j}$. -/
theorem card_Ioc_sq_modEq_one_eq_two {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (a : ℕ) :
    #{x ∈ Finset.Ioc a (a + p ^ j) | x ^ 2 ≡ 1 [MOD p ^ j]} = 2 := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
  have hcongr :
      #{x ∈ Finset.Ioc a (a + p ^ j) | x ^ 2 ≡ 1 [MOD p ^ j]} =
        #((Finset.Ioc a (a + p ^ j)).filter (fun x : ℕ ↦ (x : ZMod (p ^ j)) ^ 2 = 1)) := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  rw [hcongr, card_filter_Ioc_zmod a (fun z : ZMod (p ^ j) ↦ z ^ 2 = 1)]
  exact card_zmod_sq_eq_one_eq_two hp hp2 hj

/-- For every odd prime $p$, $j \ge 1$, and $a \in \mathbb{Z}$, the integer interval
$[a, a + p^j)$ contains exactly $2$ solutions to $x^2 \equiv 1 \pmod{p^j}$. -/
theorem int_card_Ico_sq_modEq_one_eq_two {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (a : ℤ) :
    #{x ∈ Finset.Ico a (a + (p : ℤ) ^ j) | x ^ 2 ≡ 1 [ZMOD ((p : ℤ) ^ j)]} = 2 := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
  have hcongr :
      #{x ∈ Finset.Ico a (a + (p : ℤ) ^ j) | x ^ 2 ≡ 1 [ZMOD ((p : ℤ) ^ j)]} =
        #((Finset.Ico a (a + (p : ℤ) ^ j)).filter (fun x : ℤ ↦ (x : ZMod (p ^ j)) ^ 2 = 1)) := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    have hpow : ((p : ℤ) ^ j) = ((p ^ j : ℕ) : ℤ) := by push_cast; rfl
    rw [hpow, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    rfl
  have hpow : a + (p : ℤ) ^ j = a + ((p ^ j : ℕ) : ℤ) := by push_cast; rfl
  rw [hcongr, hpow, int_card_filter_Ico_zmod (pow_pos hp.pos j) a
    (fun z : ZMod (p ^ j) ↦ z ^ 2 = 1)]
  exact card_zmod_sq_eq_one_eq_two hp hp2 hj

private lemma exists_sq_eq_neg_one_zmod_pow {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∀ j : ℕ, 1 ≤ j → ∃ r : ZMod (p ^ j), r ^ 2 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : p ≠ 2 := by omega
  have hnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hnat : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hnat |>.resolve_left hp.ne_one)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [pow_one]
    have hne3 : p % 4 ≠ 3 := by omega
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hne3
    exact ⟨r, by rw [sq, hr]⟩
  | succ j hj ih =>
    obtain ⟨r, hr⟩ := ih
    have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
    set x₀ : ℤ := (r.val : ℤ)
    have hx₀_mod : (x₀ : ZMod (p ^ j)) = r := by simp [x₀]
    have hdvd_j : (p : ℤ) ^ j ∣ x₀ ^ 2 + 1 := by
      have hdvd_nat : ((p ^ j : ℕ) : ℤ) ∣ x₀ ^ 2 + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hx₀_mod, hr]
        ring
      simpa only [Nat.cast_pow] using hdvd_nat
    obtain ⟨lam, hlam⟩ := hdvd_j
    have hx₀_ndvd : ¬ (p : ℤ) ∣ x₀ := by
      intro hpx
      have hp_dvd_j : (p : ℤ) ∣ (p : ℤ) ^ j := dvd_pow_self _ (by omega)
      have hp_dvd_sq1 : (p : ℤ) ∣ x₀ ^ 2 + 1 := hp_dvd_j.trans ⟨lam, hlam⟩
      have hp_dvd_1 : (p : ℤ) ∣ 1 := (dvd_add_right (dvd_pow hpx (by norm_num))).mp hp_dvd_sq1
      exact hpZ.not_dvd_one hp_dvd_1
    have h2x₀_ne : ((2 * x₀ : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd2x : (p : ℤ) ∣ 2 * x₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      exact (hpZ.dvd_or_dvd hdvd2x).elim hnot2 hx₀_ndvd
    set y₀Z : ZMod p := (-lam : ZMod p) * ((2 * x₀ : ℤ) : ZMod p)⁻¹
    set y₀ : ℤ := (y₀Z.val : ℤ)
    have hy₀_cast : (y₀ : ZMod p) = y₀Z := by simp [y₀]
    have hlin : (p : ℤ) ∣ lam + 2 * x₀ * y₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hy₀_cast]
      have hmul_inv : ((2 * x₀ : ℤ) : ZMod p) * ((2 * x₀ : ℤ) : ZMod p)⁻¹ = 1 :=
        mul_inv_cancel₀ h2x₀_ne
      calc
        (lam : ZMod p) + 2 * (x₀ : ZMod p) * ((-lam : ZMod p) * ((2 * x₀ : ℤ) : ZMod p)⁻¹)
            = (lam : ZMod p) + (-lam : ZMod p) *
                (((2 * x₀ : ℤ) : ZMod p) * ((2 * x₀ : ℤ) : ZMod p)⁻¹) := by
              push_cast; ring
        _ = 0 := by rw [hmul_inv, mul_one]; ring
    obtain ⟨m, hm⟩ := hlin
    set x₁ : ℤ := x₀ + (p : ℤ) ^ j * y₀
    have hdvd_succ : ((p ^ (j + 1) : ℕ) : ℤ) ∣ x₁ ^ 2 + 1 := by
      have hpow_ge : j + 1 ≤ 2 * j := by omega
      obtain ⟨t, ht⟩ := pow_dvd_pow (p : ℤ) hpow_ge
      have hcalc : x₁ ^ 2 + 1 = (p : ℤ) ^ (j + 1) * (m + t * y₀ ^ 2) := by
        calc
          x₁ ^ 2 + 1 = (x₀ ^ 2 + 1) + 2 * x₀ * (p : ℤ) ^ j * y₀ +
              (p : ℤ) ^ (2 * j) * y₀ ^ 2 := by
            dsimp [x₁]
            ring
          _ = (p : ℤ) ^ j * (lam + 2 * x₀ * y₀) + (p : ℤ) ^ (j + 1) * t * y₀ ^ 2 := by
            rw [hlam, ht]
            ring
          _ = (p : ℤ) ^ j * ((p : ℤ) * m) + (p : ℤ) ^ (j + 1) * t * y₀ ^ 2 := by
            rw [hm]
          _ = (p : ℤ) ^ (j + 1) * (m + t * y₀ ^ 2) := by
            rw [pow_succ]
            ring
      rw [Nat.cast_pow]
      exact ⟨m + t * y₀ ^ 2, hcalc⟩
    refine ⟨(x₁ : ZMod (p ^ (j + 1))), ?_⟩
    have hzero : ((x₁ ^ 2 + 1 : ℤ) : ZMod (p ^ (j + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_succ
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero

private lemma card_zmod_sq_eq_neg_one_eq_two {p j : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hj : 1 ≤ j) [NeZero (p ^ j)] :
    #(Finset.univ.filter (fun z : ZMod (p ^ j) ↦ z ^ 2 = -1)) = 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : p ≠ 2 := by omega
  obtain ⟨r, hr⟩ := exists_sq_eq_neg_one_zmod_pow hp hp1 j hj
  have hndvd : ¬ (p : ℤ) ∣ (r.val : ℤ) := by
    intro hpr
    have hdvd_nat : ((p ^ j : ℕ) : ℤ) ∣ (r.val : ℤ) ^ 2 + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hr]
      ring
    have hdvd_j : (p : ℤ) ^ j ∣ (r.val : ℤ) ^ 2 + 1 := by
      simpa only [Nat.cast_pow] using hdvd_nat
    have hp_dvd : (p : ℤ) ∣ (r.val : ℤ) ^ 2 + 1 :=
      (dvd_pow_self (p : ℤ) (by omega)).trans hdvd_j
    exact hpZ.not_dvd_one ((dvd_add_right (dvd_pow hpr (by norm_num))).mp hp_dvd)
  obtain ⟨hsol, hne⟩ := zmod_sq_eq_iff_of_odd_prime_pow hp hp2 hj r hndvd
  have hfilter : Finset.univ.filter (fun z : ZMod (p ^ j) ↦ z ^ 2 = -1) = {r, -r} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    simpa only [hr] using hsol z
  rw [hfilter, Finset.card_pair hne]

/-- For every prime $p \equiv 1 \pmod 4$, $j \ge 1$, and $a \in \mathbb{N}$, the interval
$[a, a + p^j)$ contains exactly $2$ solutions to $p^j \mid x^2 + 1$. -/
theorem card_Ico_dvd_sq_add_one_eq_two {p j : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hj : 1 ≤ j)
    (a : ℕ) :
    #{x ∈ Finset.Ico a (a + p ^ j) | p ^ j ∣ x ^ 2 + 1} = 2 := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
  have hcongr :
      #{x ∈ Finset.Ico a (a + p ^ j) | p ^ j ∣ x ^ 2 + 1} =
        #((Finset.Ico a (a + p ^ j)).filter (fun x : ℕ ↦ (x : ZMod (p ^ j)) ^ 2 = -1)) := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  rw [hcongr, card_filter_Ico_zmod a (fun z : ZMod (p ^ j) ↦ z ^ 2 = -1)]
  exact card_zmod_sq_eq_neg_one_eq_two hp hp1 hj

/-- For every prime $p \equiv 1 \pmod 4$, $j \ge 1$, and $a \in \mathbb{N}$, the interval
$(a, a + p^j]$ contains exactly $2$ solutions to $p^j \mid x^2 + 1$. -/
theorem card_Ioc_dvd_sq_add_one_eq_two {p j : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hj : 1 ≤ j)
    (a : ℕ) :
    #{x ∈ Finset.Ioc a (a + p ^ j) | p ^ j ∣ x ^ 2 + 1} = 2 := by
  have : NeZero (p ^ j) := ⟨(pow_pos hp.pos j).ne'⟩
  have hcongr :
      #{x ∈ Finset.Ioc a (a + p ^ j) | p ^ j ∣ x ^ 2 + 1} =
        #((Finset.Ioc a (a + p ^ j)).filter (fun x : ℕ ↦ (x : ZMod (p ^ j)) ^ 2 = -1)) := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  rw [hcongr, card_filter_Ioc_zmod a (fun z : ZMod (p ^ j) ↦ z ^ 2 = -1)]
  exact card_zmod_sq_eq_neg_one_eq_two hp hp1 hj

/-- For every prime $p \equiv 1 \pmod 4$, $j \ge 1$, and $n \in \mathbb{N}$, the number of
$k \in [1, n]$ with $p^j \mid k^2 + 1$ is at most $2 \lceil n / p^j \rceil$. -/
theorem card_Icc_dvd_sq_add_one_le_two_mul_ceil {p j : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hj : 1 ≤ j) (n : ℕ) :
    #{k ∈ Finset.Icc 1 n | p ^ j ∣ k ^ 2 + 1} ≤ 2 * ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ := by
  set c : ℕ := ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr hp.pos) j
  have hle_real : (n : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ j :=
    (div_le_iff₀ hp_pos).mp (Nat.le_ceil _)
  have hle_nat : n ≤ c * p ^ j := by exact_mod_cast hle_real
  have hsub :
      {k ∈ Finset.Icc 1 n | p ^ j ∣ k ^ 2 + 1} ⊆
        (Finset.range c).biUnion
          (fun t ↦ {k ∈ Finset.Ioc (t * p ^ j) (t * p ^ j + p ^ j) | p ^ j ∣ k ^ 2 + 1}) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn⟩, hkdvd⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
    have hm_pos : 0 < p ^ j := pow_pos hp.pos j
    have hlt_mul : k - 1 < p ^ j * c := by
      rw [Nat.mul_comm]
      omega
    refine ⟨(k - 1) / p ^ j, Nat.div_lt_of_lt_mul hlt_mul, ?_, hkdvd⟩
    have hdiv_le : ((k - 1) / p ^ j) * p ^ j ≤ k - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (k - 1) (p ^ j)
    have hlt_div : k - 1 < ((k - 1) / p ^ j) * p ^ j + p ^ j := by
      have hlt := Nat.lt_div_mul_add (a := k - 1) hm_pos
      linarith [Nat.mul_comm ((k - 1) / p ^ j) (p ^ j)]
    omega
  calc
    #{k ∈ Finset.Icc 1 n | p ^ j ∣ k ^ 2 + 1}
        ≤ #((Finset.range c).biUnion
            (fun t ↦ {k ∈ Finset.Ioc (t * p ^ j) (t * p ^ j + p ^ j) | p ^ j ∣ k ^ 2 + 1})) :=
          Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.range c,
          #{k ∈ Finset.Ioc (t * p ^ j) (t * p ^ j + p ^ j) | p ^ j ∣ k ^ 2 + 1} :=
          Finset.card_biUnion_le
    _ = ∑ _ ∈ Finset.range c, 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          exact card_Ioc_dvd_sq_add_one_eq_two hp hp1 hj (t * p ^ j)
    _ = 2 * c := by simp [mul_comm]

/-! ### Exact valuation sum identities and first $(\alpha_p, \beta_p)$ bounds -/

private lemma nat_log_eq_floor_real_log_div {p x : ℕ} (hp : 1 < p) (hx : 1 ≤ x) :
    Nat.log p x = ⌊Real.log (x : ℝ) / Real.log (p : ℝ)⌋₊ := by
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_real
  have hlogx_nonneg : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hdiv_nonneg : 0 ≤ Real.log (x : ℝ) / Real.log (p : ℝ) :=
    div_nonneg hlogx_nonneg hlogp_pos.le
  symm
  refine (Nat.floor_eq_iff hdiv_nonneg).mpr ⟨?_, ?_⟩
  · rw [le_div_iff₀ hlogp_pos, ← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (mod_cast Nat.pow_log_le_self p (Nat.pos_iff_ne_zero.mp hx))
  · rw [div_lt_iff₀ hlogp_pos]
    have hpow_lt : (x : ℝ) < (p : ℝ) ^ (Nat.log p x + 1) :=
      mod_cast Nat.lt_pow_succ_log_self hp x
    have hlog_lt : Real.log (x : ℝ) < Real.log ((p : ℝ) ^ (Nat.log p x + 1)) :=
      Real.log_lt_log (by positivity) hpow_lt
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog_lt

private lemma padicValNat_sqPlusOneProd_eq_sum_Icc {p n : ℕ} (hp : p.Prime) :
    padicValNat p (sqPlusOneProd n) = ∑ k ∈ Finset.Icc 1 n, padicValNat p (k ^ 2 + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp [Nat.padicValNat_def]
  | succ n ih =>
    rw [sqPlusOneProd_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ← ih]
    simp only [Nat.padicValNat_def]
    exact Nat.multiplicity_mul (sqPlusOneProd_ne_zero n) (by positivity)

/-- Layer-cake $p$-adic valuation identity for $P_n$:
$v_p(P_n) =
  \sum_{j = 1}^{\lfloor \log(n^2 + 1) / \log p \rfloor} \#\{1 \le k \le n : p^j \mid k^2 + 1\}$. -/
theorem padicValNat_sqPlusOneProd_eq_sum {p n : ℕ} (hp : p.Prime) :
    padicValNat p (sqPlusOneProd n) =
      ∑ j ∈ Finset.Icc 1 ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊,
        #{k ∈ Finset.Icc 1 n | p ^ j ∣ k ^ 2 + 1} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.padicValNat_def]
  set B : ℕ := ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊
  have hB_eq : B = Nat.log p (n ^ 2 + 1) := by
    have h := nat_log_eq_floor_real_log_div hp.one_lt (by omega : 1 ≤ n ^ 2 + 1)
    dsimp [B]
    exact_mod_cast h.symm
  rw [padicValNat_sqPlusOneProd_eq_sum_Icc hp]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      padicValNat p (k ^ 2 + 1) = ∑ j ∈ Finset.Icc 1 B, if p ^ j ∣ k ^ 2 + 1 then 1 else 0 := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hlog_lt : Nat.log p (k ^ 2 + 1) < B + 1 := by
      rw [hB_eq, Nat.lt_succ_iff]
      exact Nat.log_mono_right (by nlinarith)
    have he :=
      Nat.emultiplicity_eq_card_pow_dvd hp.ne_one (by positivity : 0 < k ^ 2 + 1) hlog_lt
    have hfin : FiniteMultiplicity p (k ^ 2 + 1) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, by positivity⟩
    have hmul :
        padicValNat p (k ^ 2 + 1) = #{j ∈ Finset.Ico 1 (B + 1) | p ^ j ∣ k ^ 2 + 1} := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [Nat.padicValNat_def, ← hfin.emultiplicity_eq_multiplicity, he]
    rw [hmul, Finset.Ico_add_one_right_eq_Icc, Finset.card_filter]
  calc
    ∑ k ∈ Finset.Icc 1 n, padicValNat p (k ^ 2 + 1)
        = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 B, if p ^ j ∣ k ^ 2 + 1 then 1 else 0 :=
          Finset.sum_congr rfl hterm
    _ = ∑ j ∈ Finset.Icc 1 B, ∑ k ∈ Finset.Icc 1 n, if p ^ j ∣ k ^ 2 + 1 then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 B, #{k ∈ Finset.Icc 1 n | p ^ j ∣ k ^ 2 + 1} := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.card_filter]

/-- Upper bound on $v_p(P_n)$ for $p \equiv 1 \pmod 4$:
$v_p(P_n) \le \sum_{j = 1}^{\lfloor \log(n^2 + 1) / \log p \rfloor} 2 \lceil n / p^j \rceil$. -/
theorem padicValNat_sqPlusOneProd_le_sum_two_mul_ceil {p n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) :
    padicValNat p (sqPlusOneProd n) ≤
      ∑ j ∈ Finset.Icc 1 ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊,
        2 * ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ := by
  rw [padicValNat_sqPlusOneProd_eq_sum hp]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  exact card_Icc_dvd_sq_add_one_le_two_mul_ceil hp hp1 (Finset.mem_Icc.mp hj).1 n

/-- Legendre's formula in logarithmic summation form for $n \ge 1$:
$v_p(n!) = \sum_{j = 1}^{\lfloor \log n / \log p \rfloor} \lfloor n / p^j \rfloor$. -/
theorem padicValNat_factorial_eq_sum {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    padicValNat p n.factorial =
      ∑ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊,
        ⌊(n : ℝ) / ((p : ℝ) ^ j)⌋₊ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, multiplicity_factorial (Nat.lt_succ_self (Nat.log p n)),
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc,
    nat_log_eq_floor_real_log_div hp.one_lt hn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : ((p : ℝ) ^ j) = ((p ^ j : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, Nat.floor_div_natCast, Nat.floor_natCast]

/-- Counterexample at $(n, p) = (2, 5)$ ($5 \equiv 1 \pmod 4$) to the printed `/ p` upper limit
in the second sum of `\label{alpha beta first bounds lemma}` (`line 220`): LHS equals $1/2$
while the printed RHS equals $0$. -/
theorem erratum_alpha_beta_first_bounds_two_five :
    (∑ j ∈ Finset.Icc 1 ⌊Real.log (2 : ℝ) / Real.log (5 : ℝ)⌋₊,
        ((⌈(2 : ℝ) / ((5 : ℝ) ^ j)⌉ : ℤ) - (⌊(2 : ℝ) / ((5 : ℝ) ^ j)⌋ : ℤ) : ℝ)) +
      (∑ j ∈ Finset.Ioc ⌊Real.log (2 : ℝ) / Real.log (5 : ℝ)⌋₊
          ⌊Real.log ((2 : ℝ) ^ 2 + 1) / (5 : ℝ)⌋₊,
        (⌈(2 : ℝ) / ((5 : ℝ) ^ j)⌉ : ℝ)) <
      (1 / 2 : ℝ) * (padicValNat 5 (sqPlusOneProd 2) : ℝ) -
        (padicValNat 5 (Nat.factorial 2) : ℝ) := by
  have h5_lt : Real.log ((2 : ℝ) ^ 2 + 1) / (5 : ℝ) < 1 := by
    have hlog5 : Real.log (5 : ℝ) ≤ 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h21 : (2 : ℝ) ^ 2 + 1 = 5 := by norm_num
    rw [h21, div_lt_one (by norm_num)]
    linarith
  have hfloor1 : ⌊Real.log (2 : ℝ) / Real.log (5 : ℝ)⌋₊ = 0 := by
    refine Nat.floor_eq_zero.mpr ?_
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hfloor2 : ⌊Real.log ((2 : ℝ) ^ 2 + 1) / (5 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr h5_lt
  have hv_prod : padicValNat 5 (sqPlusOneProd 2) = 1 := by
    rw [sqPlusOneProd_two, Nat.padicValNat_def]
    have h10 : (10 : ℕ) = 5 * 2 := rfl
    rw [h10, multiplicity_base_mul (by norm_num) (by norm_num),
      Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by decide)))]
  have hv_fac : padicValNat 5 (Nat.factorial 2) = 0 := by
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by decide)))
  rw [hfloor1, hfloor2, hv_prod, hv_fac]
  norm_num

/-- Counterexample at $(n, p) = (4, 17)$ ($n > 3$, $17 \equiv 1 \pmod 4$) to the printed `/ p`
upper limit in `\label{alpha beta first bounds lemma}` (`line 220`): LHS equals $1/2$ while the
printed RHS equals $0$. -/
theorem erratum_alpha_beta_first_bounds_four_seventeen :
    (∑ j ∈ Finset.Icc 1 ⌊Real.log (4 : ℝ) / Real.log (17 : ℝ)⌋₊,
        ((⌈(4 : ℝ) / ((17 : ℝ) ^ j)⌉ : ℤ) - (⌊(4 : ℝ) / ((17 : ℝ) ^ j)⌋ : ℤ) : ℝ)) +
      (∑ j ∈ Finset.Ioc ⌊Real.log (4 : ℝ) / Real.log (17 : ℝ)⌋₊
          ⌊Real.log ((4 : ℝ) ^ 2 + 1) / (17 : ℝ)⌋₊,
        (⌈(4 : ℝ) / ((17 : ℝ) ^ j)⌉ : ℝ)) <
      (1 / 2 : ℝ) * (padicValNat 17 (sqPlusOneProd 4) : ℝ) -
        (padicValNat 17 (Nat.factorial 4) : ℝ) := by
  have h17_lt : Real.log ((4 : ℝ) ^ 2 + 1) / (17 : ℝ) < 1 := by
    have hlog17 : Real.log (17 : ℝ) ≤ 17 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h41 : (4 : ℝ) ^ 2 + 1 = 17 := by norm_num
    rw [h41, div_lt_one (by norm_num)]
    linarith
  have hfloor1 : ⌊Real.log (4 : ℝ) / Real.log (17 : ℝ)⌋₊ = 0 := by
    refine Nat.floor_eq_zero.mpr ?_
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hfloor2 : ⌊Real.log ((4 : ℝ) ^ 2 + 1) / (17 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr h17_lt
  have hprod4 : sqPlusOneProd 4 = 17 * 100 := by
    rw [sqPlusOneProd_succ, sqPlusOneProd_three]
    norm_num
  have hv_prod : padicValNat 17 (sqPlusOneProd 4) = 1 := by
    rw [hprod4, Nat.padicValNat_def, multiplicity_base_mul (by norm_num) (by norm_num),
      Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by decide)))]
  have hv_fac : padicValNat 17 (Nat.factorial 4) = 0 := by
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by decide)))
  rw [hfloor1, hfloor2, hv_prod, hv_fac]
  norm_num

/-- Repaired first $(\alpha_p, \beta_p)$ bound for $p \equiv 1 \pmod 4$ and $n \ge 1$ (with
$\log p$ in the upper summation bound):
$\frac{1}{2} v_p(P_n) - v_p(n!) \le
  \sum_{1 \le j \le \lfloor \log n / \log p \rfloor}
    (\lceil n / p^j \rceil - \lfloor n / p^j \rfloor) +
  \sum_{\lfloor \log n / \log p \rfloor < j \le \lfloor \log(n^2 + 1) / \log p \rfloor}
    \lceil n / p^j \rceil$. -/
theorem half_padicValNat_sqPlusOneProd_sub_factorial_le_sum {p n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) - (padicValNat p n.factorial : ℝ) ≤
      (∑ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊,
        ((⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℤ) - (⌊(n : ℝ) / ((p : ℝ) ^ j)⌋ : ℤ) : ℝ)) +
        (∑ j ∈ Finset.Ioc ⌊Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊
            ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊,
          (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ)) := by
  set A : ℕ := ⌊Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊
  set B : ℕ := ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hAB : A ≤ B := by
    refine Nat.floor_mono ?_
    refine div_le_div_of_nonneg_right ?_ hlogp_pos.le
    refine Real.log_le_log (by positivity) ?_
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have halpha :
      (1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ) := by
    have hnat :
        (padicValNat p (sqPlusOneProd n) : ℝ) ≤
          ((∑ j ∈ Finset.Icc 1 B, 2 * ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (padicValNat_sqPlusOneProd_le_sum_two_mul_ceil hp hp1)
    rw [Nat.cast_sum] at hnat
    have hhalf :
        (1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ : ℝ) := by
      calc
        (1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ)
            ≤ (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 B, ((2 * ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ : ℕ) : ℝ) := by
              linarith
        _ = ∑ j ∈ Finset.Icc 1 B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              push_cast
              ring
    refine hhalf.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact natCast_ceil_eq_intCast_ceil (by positivity)
  have hbeta :
      (padicValNat p n.factorial : ℝ) =
        ∑ j ∈ Finset.Icc 1 A, ((⌊(n : ℝ) / ((p : ℝ) ^ j)⌋ : ℤ) : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (padicValNat_factorial_eq_sum hp hn)
    rw [Nat.cast_sum] at h
    refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact natCast_floor_eq_intCast_floor (by positivity)
  have hsplit :
      ∑ j ∈ Finset.Icc 1 B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ) =
        (∑ j ∈ Finset.Icc 1 A, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ)) +
          (∑ j ∈ Finset.Ioc A B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ)) := by
    have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_Icc.mp hj1).2.not_gt (Finset.mem_Ioc.mp hj2).1
    have hunion : Finset.Icc 1 A ∪ Finset.Ioc A B = Finset.Icc 1 B := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  calc
    (1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) - (padicValNat p n.factorial : ℝ)
        ≤ (∑ j ∈ Finset.Icc 1 B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ)) -
            ∑ j ∈ Finset.Icc 1 A, ((⌊(n : ℝ) / ((p : ℝ) ^ j)⌋ : ℤ) : ℝ) := by
          linarith
    _ = (∑ j ∈ Finset.Icc 1 A,
            ((⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℤ) - (⌊(n : ℝ) / ((p : ℝ) ^ j)⌋ : ℤ) : ℝ)) +
          ∑ j ∈ Finset.Ioc A B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ) := by
          rw [hsplit, add_sub_right_comm, ← Finset.sum_sub_distrib]

/-- For any real number $x$, $\lceil x \rceil - \lfloor x \rfloor = 0$ if $x \in \mathbb{Z}$,
and $1$ otherwise. -/
theorem ceil_sub_floor_eq_ite (x : ℝ) :
    ⌈x⌉ - ⌊x⌋ = by classical exact if ∃ m : ℤ, x = (m : ℝ) then 0 else 1 := by
  classical
  have hmem : (∃ m : ℤ, x = (m : ℝ)) ↔ x ∈ Set.range (Int.cast : ℤ → ℝ) := by
    simp [Set.mem_range, eq_comm]
  split_ifs with hx
  · have hx' := hmem.mp hx
    have hf : (⌊x⌋ : ℝ) = x := (Int.floor_eq_self_iff_mem x).mpr hx'
    have hc : (⌈x⌉ : ℝ) = x := (Int.ceil_eq_self_iff_mem x).mpr hx'
    have hfc : ⌈x⌉ = ⌊x⌋ := Int.cast_injective (hc.trans hf.symm)
    omega
  · have hx' : x ∉ Set.range (Int.cast : ℤ → ℝ) := mt hmem.mpr hx
    rw [(Int.ceil_eq_floor_add_one_iff_notMem x).mpr hx']
    omega

/-- If $x \in \mathbb{R}$ is an integer cast, then $\lceil x \rceil - \lfloor x \rfloor = 0$. -/
theorem ceil_sub_floor_eq_zero_of_mem_range_intCast {x : ℝ} (hx : ∃ m : ℤ, x = (m : ℝ)) :
    ⌈x⌉ - ⌊x⌋ = 0 := by
  classical
  rw [ceil_sub_floor_eq_ite]
  exact ite_eq_left hx

/-- If $x \in \mathbb{R}$ is not an integer cast, then $\lceil x \rceil - \lfloor x \rfloor = 1$. -/
theorem ceil_sub_floor_eq_one_of_not_mem_range_intCast {x : ℝ} (hx : ¬ ∃ m : ℤ, x = (m : ℝ)) :
    ⌈x⌉ - ⌊x⌋ = 1 := by
  classical
  rw [ceil_sub_floor_eq_ite]
  exact ite_eq_right hx

/-- For every prime $p \equiv 1 \pmod 4$ and $n \in \mathbb{N}$,
$\frac{1}{2} v_p(P_n) - v_p(n!) \le \log(n^2 + 1) / \log p$. -/
theorem half_padicValNat_sqPlusOneProd_sub_factorial_le_log_div {p n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) :
    (1 / 2 : ℝ) * (padicValNat p (sqPlusOneProd n) : ℝ) - (padicValNat p n.factorial : ℝ) ≤
      Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.padicValNat_def]
  set A : ℕ := ⌊Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊
  set B : ℕ := ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hAB : A ≤ B := by
    refine Nat.floor_mono ?_
    refine div_le_div_of_nonneg_right ?_ hlogp_pos.le
    refine Real.log_le_log (by positivity) ?_
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h1 :
      ∑ j ∈ Finset.Icc 1 A,
        ((⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℤ) - (⌊(n : ℝ) / ((p : ℝ) ^ j)⌋ : ℤ) : ℝ) ≤
        ∑ _ ∈ Finset.Icc 1 A, (1 : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Int.cast_sub, ceil_sub_floor_eq_ite]
    split_ifs <;> norm_num
  have h2 :
      ∑ j ∈ Finset.Ioc A B, (⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ : ℝ) ≤
        ∑ _ ∈ Finset.Ioc A B, (1 : ℝ) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hAj : A < j := (Finset.mem_Ioc.mp hj).1
    have hdiv_lt : Real.log (n : ℝ) / Real.log (p : ℝ) < (j : ℝ) :=
      Nat.lt_of_floor_lt hAj
    have hlog_lt : Real.log (n : ℝ) < Real.log ((p : ℝ) ^ j) := by
      rw [Real.log_pow]
      exact (div_lt_iff₀ hlogp_pos).mp hdiv_lt
    have hn_lt_pow : (n : ℝ) < (p : ℝ) ^ j := by
      by_contra! hle
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr hp.pos) j
      have hle_log := Real.log_le_log hpow_pos hle
      linarith
    have hquot_le : (n : ℝ) / ((p : ℝ) ^ j) ≤ 1 := by
      rw [div_le_one (pow_pos (by exact_mod_cast hp.pos) j)]
      exact hn_lt_pow.le
    have hceil_le : ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using hquot_le)
    exact_mod_cast hceil_le
  have hsum1 : ∑ _ ∈ Finset.Icc 1 A, (1 : ℝ) = (A : ℝ) := by
    simp [Nat.card_Icc]
  have hsum2 : ∑ _ ∈ Finset.Ioc A B, (1 : ℝ) = (B - A : ℝ) := by
    simp [Nat.card_Ioc, Nat.cast_sub hAB]
  have hB_le : (B : ℝ) ≤ Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ) := by
    refine Nat.floor_le ?_
    refine div_nonneg (Real.log_nonneg ?_) hlogp_pos.le
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hmain := half_padicValNat_sqPlusOneProd_sub_factorial_le_sum hp hp1 hn
  linarith

/-! ### Crucial valuation estimates in Section 3 -/

/-- For every prime $p$ and $n < p$, $v_p(P_n) \le 2$. -/
theorem padicValNat_sqPlusOneProd_le_two_of_gt {p n : ℕ} (hp : p.Prime) (hpn : n < p) :
    padicValNat p (sqPlusOneProd n) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.padicValNat_def]
  rcases eq_or_ne p 2 with rfl | hp2
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [padicValNat_two_sqPlusOneProd]
    norm_num
  by_cases hp1 : p % 4 = 1
  · have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_real
    have hsq_lt : (n : ℝ) ^ 2 + 1 < (p : ℝ) ^ 2 := by
      have hnp : n + 1 ≤ p := hpn
      have hnat : n ^ 2 + 1 < p ^ 2 := by nlinarith
      exact_mod_cast hnat
    have hlog_lt : Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ) < 2 := by
      rw [div_lt_iff₀ hlogp_pos]
      have hlog := Real.log_lt_log (by positivity) hsq_lt
      rw [Real.log_pow] at hlog
      simpa using hlog
    have hfloor_le : ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊ ≤ 1 := by
      rw [← Nat.lt_succ_iff]
      exact (Nat.floor_lt (div_nonneg (Real.log_nonneg (by nlinarith)) hlogp_pos.le)).mpr hlog_lt
    have hle_sum := padicValNat_sqPlusOneProd_le_sum_two_mul_ceil (n := n) hp hp1
    have hsub :
        Finset.Icc 1 ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊ ⊆ Finset.Icc 1 1 :=
      Finset.Icc_subset_Icc_right hfloor_le
    calc
      padicValNat p (sqPlusOneProd n)
          ≤ ∑ j ∈ Finset.Icc 1 ⌊Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ)⌋₊,
              2 * ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ := hle_sum
      _ ≤ ∑ j ∈ Finset.Icc 1 1, 2 * ⌈(n : ℝ) / ((p : ℝ) ^ j)⌉₊ :=
            Finset.sum_le_sum_of_subset hsub
      _ = 2 * ⌈(n : ℝ) / ((p : ℝ) ^ 1)⌉₊ := by simp
      _ ≤ 2 * 1 := by
            gcongr
            rw [Nat.ceil_le, Nat.cast_one, pow_one,
              div_le_one (Nat.cast_pos.mpr hp.pos)]
            exact_mod_cast hpn.le
      _ = 2 := by norm_num
  · rw [padicValNat_sqPlusOneProd_eq_zero_of_mod_four_ne_one hp hp2 hp1]
    omega

/-- First lower bound on $v_p(n!)$ for a prime $p \le n$:
$(n - p) / (p - 1) - \log n / \log p \le v_p(n!)$. -/
theorem sub_div_sub_one_sub_log_div_le_padicValNat_factorial {p n : ℕ} (hp : p.Prime)
    (hpn : p ≤ n) :
    ((n : ℝ) - (p : ℝ)) / ((p : ℝ) - 1) - Real.log (n : ℝ) / Real.log (p : ℝ) ≤
      (padicValNat p n.factorial : ℝ) := by
  have hn1 : 1 ≤ n := le_trans hp.one_le hpn
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_real
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_real
  set A : ℕ := ⌊Real.log (n : ℝ) / Real.log (p : ℝ)⌋₊
  have hA_eq : A = Nat.log p n := (nat_log_eq_floor_real_log_div hp.one_lt hn1).symm
  have hval :
      (padicValNat p n.factorial : ℝ) = ∑ j ∈ Finset.Icc 1 A, (⌊(n : ℝ) / ((p : ℝ) ^ j)⌋₊ : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (padicValNat_factorial_eq_sum hp hn1)
    rwa [Nat.cast_sum] at h
  have hterm :
      ∑ j ∈ Finset.Icc 1 A, ((n : ℝ) / ((p : ℝ) ^ j) - 1) ≤
        ∑ j ∈ Finset.Icc 1 A, (⌊(n : ℝ) / ((p : ℝ) ^ j)⌋₊ : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (Nat.sub_one_lt_floor _).le
  have hA_le : (A : ℝ) ≤ Real.log (n : ℝ) / Real.log (p : ℝ) :=
    Nat.floor_le (div_nonneg (Real.log_natCast_nonneg n) hlogp_pos.le)
  have hpinv_ne1 : (p : ℝ)⁻¹ ≠ 1 := by
    rw [ne_eq, inv_eq_one_div, div_eq_iff hp_pos.ne', one_mul]
    exact hp_real.ne'.symm
  have hgeom :
      ∑ j ∈ Finset.Icc 1 A, (n : ℝ) / ((p : ℝ) ^ j) =
        (n : ℝ) / ((p : ℝ) - 1) - (n : ℝ) / ((p : ℝ) ^ A * ((p : ℝ) - 1)) := by
    have hrew :
        ∑ j ∈ Finset.Icc 1 A, (n : ℝ) / ((p : ℝ) ^ j) =
          (n : ℝ) * ∑ j ∈ Finset.Ico 1 (A + 1), ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inv_pow, div_eq_mul_inv]
    rw [hrew, geom_sum_Ico' hpinv_ne1 (by omega : 1 ≤ A + 1)]
    have hp_ne0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hsub_ne0 : (p : ℝ) - 1 ≠ 0 := hp_sub_pos.ne'
    have hpow_ne0 : (p : ℝ) ^ A ≠ 0 := pow_ne_zero A hp_ne0
    have hinv_pow : ((p : ℝ)⁻¹) ^ (A + 1) = ((p : ℝ) ^ A * (p : ℝ))⁻¹ := by
      rw [pow_succ, mul_inv, ← inv_pow]
    rw [pow_one, hinv_pow]
    field_simp
  have hrem_le : (n : ℝ) / ((p : ℝ) ^ A * ((p : ℝ) - 1)) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    have hn_lt : (n : ℝ) < (p : ℝ) ^ (A + 1) := by
      rw [hA_eq]
      exact_mod_cast Nat.lt_pow_succ_log_self hp.one_lt n
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ A := pow_pos hp_pos A
    rw [div_le_div_iff₀ (mul_pos hpow_pos hp_sub_pos) hp_sub_pos]
    have hmul_le : (n : ℝ) ≤ (p : ℝ) ^ A * (p : ℝ) := by
      simpa [pow_succ] using hn_lt.le
    nlinarith
  have hsum_sub :
      ∑ j ∈ Finset.Icc 1 A, ((n : ℝ) / ((p : ℝ) ^ j) - 1) =
        (∑ j ∈ Finset.Icc 1 A, (n : ℝ) / ((p : ℝ) ^ j)) - (A : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
  calc
    ((n : ℝ) - (p : ℝ)) / ((p : ℝ) - 1) - Real.log (n : ℝ) / Real.log (p : ℝ)
        = (n : ℝ) / ((p : ℝ) - 1) - (p : ℝ) / ((p : ℝ) - 1) -
            Real.log (n : ℝ) / Real.log (p : ℝ) := by rw [sub_div]
    _ ≤ (n : ℝ) / ((p : ℝ) - 1) - (n : ℝ) / ((p : ℝ) ^ A * ((p : ℝ) - 1)) - (A : ℝ) := by
          linarith
    _ = ∑ j ∈ Finset.Icc 1 A, ((n : ℝ) / ((p : ℝ) ^ j) - 1) := by
          rw [hsum_sub, hgeom]
    _ ≤ (padicValNat p n.factorial : ℝ) := by
          rw [hval]
          exact hterm

/-- Second comparison inequality for a prime $p \le n$:
$(n - 1) / (p - 1) - \log(n^2 + 1) / \log p \le (n - p) / (p - 1) - \log n / \log p$. -/
theorem sub_one_div_sub_one_sub_log_sq_add_one_le {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    ((n : ℝ) - 1) / ((p : ℝ) - 1) - Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ) ≤
      ((n : ℝ) - (p : ℝ)) / ((p : ℝ) - 1) - Real.log (n : ℝ) / Real.log (p : ℝ) := by
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_real
  have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_real.ne'
  have hdiff_frac :
      ((n : ℝ) - 1) / ((p : ℝ) - 1) - ((n : ℝ) - (p : ℝ)) / ((p : ℝ) - 1) = 1 := by
    field_simp
    ring
  have hpn_real : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hmul_le : (p : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith
  have hlog_le : Real.log ((p : ℝ) * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 2 + 1) :=
    Real.log_le_log (mul_pos hp_pos hn_pos) hmul_le
  rw [Real.log_mul hp_pos.ne' hn_pos.ne'] at hlog_le
  have hdiv_le :
      1 + Real.log (n : ℝ) / Real.log (p : ℝ) ≤
        Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ) := by
    have hsum_le :
        Real.log (p : ℝ) / Real.log (p : ℝ) + Real.log (n : ℝ) / Real.log (p : ℝ) ≤
          Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le hlogp_pos.le
    rwa [div_self hlogp_pos.ne'] at hsum_le
  linarith

/-- Combined lower bound on $v_p(n!)$ for a prime $p \le n$:
$(n - 1) / (p - 1) - \log(n^2 + 1) / \log p \le v_p(n!)$. -/
theorem sub_one_div_sub_one_sub_log_sq_add_one_le_padicValNat_factorial {p n : ℕ} (hp : p.Prime)
    (hpn : p ≤ n) :
    ((n : ℝ) - 1) / ((p : ℝ) - 1) - Real.log ((n : ℝ) ^ 2 + 1) / Real.log (p : ℝ) ≤
      (padicValNat p n.factorial : ℝ) :=
  (sub_one_div_sub_one_sub_log_sq_add_one_le hp hpn).trans
    (sub_div_sub_one_sub_log_div_le_padicValNat_factorial hp hpn)

end Papers.arxiv_2411_00012

end
