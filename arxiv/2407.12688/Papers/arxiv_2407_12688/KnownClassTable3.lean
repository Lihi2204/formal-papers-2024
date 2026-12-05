module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.PermutationPolynomial.Equivalence
public import Papers.arxiv_2407_12688.OddAndArbitraryClasses
public import TauCeti.Data.Nat.Digits

/-!
# Additive Radical Engine, Base-$p$ Digit Sums, and Table 3 Polynomials

This module builds the shared inequivalence engines and Table 3 polynomial definitions needed to
compare the six cubic permutation polynomial classes $f_1, \dots, f_6$ against known families of
the form $L_i(X) + L_i'(X)^s$ over $\mathbb{F}_{q^3}$ (`main.tex`,
Section 4.2.3 and Table 3, lines 668–735):

1. **Non-surjective additive radical engine (`additiveRadical_add_pow_eq_ker`,
   `additiveRadical_add_pow_eq_ker_of_isQLinearized`)**: for a field extension $E / F$, additive
   $L \in E[X]$, $F$-linear $L' \in E[X]$ (not necessarily mapping into or onto $F$), $s > 0$, and
   non-additive $x \mapsto x^s$ on $F$, the additive radical of $L + L'^s$ equals
   $\{x \in E \mid L'(x) = 0\}$.
2. **Base-$p$ digit sum invariance and QM-inequivalence against $p$-linearized polynomials
   (`sum_digits_pow_mul_mod_eq`, `sum_digits_eq_one_iff_exists_pow`,
   `coeff_eval_eq_sum_digits_ge_two_of_isQLinearized`,
   `not_isQMEquivalent_cubicTrace_of_isQLinearized_prime`)**: multiplication by $p^i$ modulo
   $p^N - 1$ preserves the base-$p$ digit sum, preventing any nonzero $q$-linearized cubic trace
   perturbation $L_t + \mathrm{Tr}_m^{3m}(X)^s$ (for non-additive $s$ on $\mathbb{F}_q$) from
   being QM-equivalent to a $p$-linearized polynomial.
3. **Table-2 QM decomposition helpers (`isQMEquivalent_cubicTrace_decompose`,
   `isQMEquivalent_cubicTrace_eq_of_modEq`)**: two-character subfield-homogeneity dichotomy and
   componentwise splitting for QM-equivalences between $L_t + \mathrm{Tr}_m^{3m}(X)^{s_t}$ and
   $g_1 + g_2^{s_r}$ with $g_1, g_2$ $(p^m)$-linearized.
4. **Table 3 polynomials (`table3Row1Poly`–`table3Row18Poly`)**: all eighteen known classes from
   Table 3 evaluated at $\delta = 0$, together with `_def` and `eval_*` APIs.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 1. Non-Surjective Additive Radical Engine -/

section AdditiveRadicalEngine

/-- Over a field extension $E / F$, if $L \in E[X]$ has additive evaluation, $L' \in E[X]$ has
$F$-linear evaluation on $E$, $s > 0$, and $u \mapsto u^s$ is not additive on $F$, then
`FiniteField.additiveRadical (L + L' ^ s) = {x : E | L'.eval x = 0}`. -/
theorem additiveRadical_add_pow_eq_ker {F E : Type*} [Field F] [Field E] [Algebra F E]
    {L L' : E[X]}
    (hL : ∀ x y : E, L.eval (x + y) = L.eval x + L.eval y)
    (hL'_add : ∀ x y : E, L'.eval (x + y) = L'.eval x + L'.eval y)
    (hL'_smul : ∀ (c : F) (x : E), L'.eval (algebraMap F E c * x) = algebraMap F E c * L'.eval x)
    {s : ℕ} (hs : 0 < s) (hpow : ∃ u v : F, (u + v) ^ s ≠ u ^ s + v ^ s) :
    FiniteField.additiveRadical (L + L' ^ s) = {x : E | L'.eval x = 0} := by
  apply Set.Subset.antisymm
  · intro z hz
    change L'.eval z = 0
    by_contra hz0
    obtain ⟨u, v, huv⟩ := hpow
    have hu : u ≠ 0 := by
      rintro rfl
      exact huv (by rw [zero_add, zero_pow hs.ne', zero_add])
    let c : F := v / u
    have hc : (1 + c) ^ s ≠ 1 + c ^ s := by
      intro heq
      apply huv
      have hmul : u ^ s * (1 + c) ^ s = u ^ s * (1 + c ^ s) := congrArg (u ^ s * ·) heq
      have h1 : u * (1 + c) = u + v := by dsimp only [c]; field_simp [hu]
      have h2 : u ^ s * (1 + c ^ s) = u ^ s + v ^ s := by
        dsimp only [c]; rw [div_pow]; field_simp [hu]
      rwa [← mul_pow, h1, h2] at hmul
    let y : E := algebraMap F E c * z
    have hzy := FiniteField.mem_additiveRadical.mp hz y
    simp only [eval_add, eval_pow] at hzy
    rw [hL z y] at hzy
    have hpow_eq : (L'.eval (z + y)) ^ s = (L'.eval z) ^ s + (L'.eval y) ^ s := by
      linear_combination hzy
    have hy_eval : L'.eval y = algebraMap F E c * L'.eval z := hL'_smul c z
    have hzy_eval : L'.eval (z + y) = algebraMap F E (1 + c) * L'.eval z := by
      rw [hL'_add, hy_eval, map_add, map_one, add_mul, one_mul]
    rw [hzy_eval, hy_eval, mul_pow, mul_pow] at hpow_eq
    have hdiff : algebraMap F E ((1 + c) ^ s - (1 + c ^ s)) * (L'.eval z) ^ s = 0 := by
      rw [map_sub, map_add, map_one, map_pow, map_pow]
      linear_combination hpow_eq
    have hzero : algebraMap F E ((1 + c) ^ s - (1 + c ^ s)) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero s hz0)
    exact hc (sub_eq_zero.mp ((algebraMap F E).injective (hzero.trans (map_zero _).symm)))
  · let Φ : E →+ E :=
      { toFun := fun x ↦ L'.eval x
        map_zero' := by
          have h0 := hL'_add 0 0
          rw [add_zero] at h0
          exact left_eq_add.mp h0
        map_add' := hL'_add }
    exact FiniteField.ker_subset_additiveRadical_of_add hL Φ (AddMonoidHom.id E) hs
      (fun x ↦ by simp [Φ])

/-- Specialization of `additiveRadical_add_pow_eq_ker` when $F$ is finite and $L'$ is
$|F|$-linearized. -/
theorem additiveRadical_add_pow_eq_ker_of_isQLinearized {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {L L' : E[X]}
    (hL : ∀ x y : E, L.eval (x + y) = L.eval x + L.eval y)
    (hL' : L'.IsQLinearized (Nat.card F))
    {s : ℕ} (hs : 0 < s) (hpow : ∃ u v : F, (u + v) ^ s ≠ u ^ s + v ^ s) :
    FiniteField.additiveRadical (L + L' ^ s) = {x : E | L'.eval x = 0} :=
  additiveRadical_add_pow_eq_ker hL hL'.eval_add
    (fun c x ↦ by simpa [Algebra.smul_def] using hL'.eval_smul c x) hs hpow

end AdditiveRadicalEngine

/-! ### 2. Base-$p$ Digit Sums and QM-Inequivalence Against $p$-Linearized Polynomials -/

section DigitSumAndLinearized

private lemma sum_digits_add_pow_mul {p : ℕ} (hp : 1 < p) :
    ∀ k a b : ℕ, a < p ^ k →
      (Nat.digits p (a + p ^ k * b)).sum = (Nat.digits p a).sum + (Nat.digits p b).sum
  | 0, a, b, ha => by simp [Nat.lt_one_iff.mp ha]
  | k + 1, a, b, ha => by
    have hmod : a % p < p := Nat.mod_lt a (by omega)
    have hdiv : a / p < p ^ k := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have h1 : a + p ^ (k + 1) * b = a % p + p * (a / p + p ^ k * b) := by
      have := Nat.mod_add_div a p
      rw [pow_succ']
      linear_combination -this
    have h2 : a = a % p + p * (a / p) := (Nat.mod_add_div a p).symm
    rw [h1, Nat.sum_digits_add_mul hmod]
    conv_rhs => rw [h2, Nat.sum_digits_add_mul hmod]
    rw [sum_digits_add_pow_mul hp k (a / p) b hdiv, add_assoc]

/-- For $1 < p$, $0 < N$, and $d < p^N - 1$, multiplying $d$ by $p^i$ modulo $p^N - 1$ preserves
the base-$p$ digit sum. -/
theorem sum_digits_pow_mul_mod_eq {p N d : ℕ} (hp : 1 < p) (hN : 0 < N)
    (hd : d < p ^ N - 1) (i : ℕ) :
    (Nat.digits p ((p ^ i * d) % (p ^ N - 1))).sum = (Nat.digits p d).sum := by
  have hM : 0 < p ^ N - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp hN.ne')
  have hstep : ∀ a : ℕ, a < p ^ N - 1 →
      (Nat.digits p ((p * a) % (p ^ N - 1))).sum = (Nat.digits p a).sum := by
    intro a ha
    have ha' : a < p ^ (1 + (N - 1)) - 1 := by rwa [show 1 + (N - 1) = N by omega]
    have hshift := Nat.pow_mul_mod_pow_add_sub_one (b := p) (i := 1) (k := N - 1) ha'
    rw [pow_one, show 1 + (N - 1) = N by omega] at hshift
    have hdiv_lt : a / p ^ (N - 1) < p :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ, show N - 1 + 1 = N by omega]; omega)
    rw [hshift, Nat.sum_digits_add_mul hdiv_lt]
    have hsingle : (Nat.digits p (a / p ^ (N - 1))).sum = a / p ^ (N - 1) := by
      simpa using Nat.sum_digits_add_mul hdiv_lt 0
    have hmod_lt : a % p ^ (N - 1) < p ^ (N - 1) := Nat.mod_lt a (pow_pos (by omega) _)
    conv_rhs => rw [← Nat.mod_add_div a (p ^ (N - 1))]
    rw [sum_digits_add_pow_mul hp (N - 1) _ _ hmod_lt, hsingle, add_comm]
  induction i with
  | zero => simp [Nat.mod_eq_of_lt hd]
  | succ i ih =>
    have hmod_mul : (p ^ (i + 1) * d) % (p ^ N - 1) =
        (p * ((p ^ i * d) % (p ^ N - 1))) % (p ^ N - 1) := by
      rw [pow_succ', mul_assoc]
      exact (Nat.ModEq.refl p).mul (Nat.mod_modEq _ _).symm
    rw [hmod_mul, hstep _ (Nat.mod_lt _ hM), ih]

private lemma sum_digits_pos_of_pos {p : ℕ} (hp : 1 < p) :
    ∀ x : ℕ, 0 < x → 0 < (Nat.digits p x).sum := by
  intro x hx
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [Nat.digits_def' hp hx, List.sum_cons]
    rcases eq_or_ne (x % p) 0 with hmod | hmod
    · have hdiv : 0 < x / p :=
        Nat.div_pos (Nat.le_of_dvd hx (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
      have := ih (x / p) (Nat.div_lt_self hx hp) hdiv
      omega
    · omega

/-- For a prime $p$ and $0 < d$, `(Nat.digits p d).sum = 1` if and only if $d = p^j$ for some
$j \in \mathbb{N}$. -/
theorem sum_digits_eq_one_iff_exists_pow {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    (Nat.digits p d).sum = 1 ↔ ∃ j : ℕ, d = p ^ j := by
  constructor
  · intro hsum
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rw [Nat.digits_def' hp.one_lt hd, List.sum_cons] at hsum
      rcases eq_or_ne (d % p) 0 with hmod0 | hmod_ne0
      · have hdiv_pos : 0 < d / p :=
          Nat.div_pos (Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero hmod0)) hp.pos
        obtain ⟨j, hj⟩ := ih (d / p) (Nat.div_lt_self hd hp.one_lt) hdiv_pos (by omega)
        have h1 := Nat.mod_add_div d p
        rw [hmod0, zero_add, hj, ← pow_succ'] at h1
        exact ⟨j + 1, h1.symm⟩
      · have hdiv0 : d / p = 0 := by
          by_contra hdiv_ne0
          have := sum_digits_pos_of_pos hp.one_lt (d / p) (Nat.pos_of_ne_zero hdiv_ne0)
          omega
        have h1 := Nat.mod_add_div d p
        rw [show d % p = 1 by omega, hdiv0, mul_zero, add_zero] at h1
        exact ⟨0, by rw [pow_zero, h1]⟩
  · rintro ⟨j, rfl⟩
    clear hd
    induction j with
    | zero => simpa using Nat.sum_digits_add_mul hp.one_lt 0
    | succ j ih =>
      rw [pow_succ', ← zero_add (p * p ^ j), Nat.sum_digits_add_mul hp.pos, zero_add, ih]

/-- If $L \in \mathbb{F}_{p^{3m}}[X]$ is $p$-linearized, $1 \le d \le p^{3m} - 2$ is not a
power of $p$, and $f \in \mathbb{F}_{p^{3m}}[X]$ has degree $< p^{3m}$ and satisfies
$f(x) = \alpha \cdot L(\beta x^d)$ for all $x \in \mathbb{F}_{p^{3m}}$, then the coefficients
of $f$ in degrees $1$, $p^m$, and $(p^m)^2$ all vanish. -/
theorem coeff_eval_eq_sum_digits_ge_two_of_isQLinearized {p m d : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ (3 * m) - 2) (hnd : ¬ ∃ j : ℕ, d = p ^ j)
    {L f : (GaloisField p (3 * m))[X]} (hL : L.IsQLinearized p)
    (hf_deg : f.natDegree < p ^ (3 * m)) {α β : GaloisField p (3 * m)}
    (heval : ∀ x : GaloisField p (3 * m), f.eval x = α * L.eval (β * x ^ d)) :
    f.coeff 1 = 0 ∧ f.coeff (p ^ m) = 0 ∧ f.coeff ((p ^ m) ^ 2) = 0 := by
  let E := GaloisField p (3 * m)
  let _ : Fintype E := Fintype.ofFinite E
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hp3m_pos : 0 < p ^ (3 * m) := pow_pos hp.pos _
  have hcardE : Fintype.card E = p ^ (3 * m) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (3 * m) h3m_pos.ne'
  have hM_pos : 0 < p ^ (3 * m) - 1 := by
    have hp2 : 2 ≤ p ^ (3 * m) := le_trans hp.two_le (Nat.le_self_pow h3m_pos.ne' p)
    omega
  have hcop_p : p.Coprime (p ^ (3 * m) - 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : p ^ (3 * m) - 1 + 1 = p ^ (3 * m) := by omega
    exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp (h1 ▸ dvd_pow_self p h3m_pos.ne'))
  have hmod_ne0 : ∀ i : ℕ, (p ^ i * d) % (p ^ (3 * m) - 1) ≠ 0 := by
    intro i h0
    have hdvd_d := (hcop_p.pow_left i).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    have hle : p ^ (3 * m) - 1 ≤ d := Nat.le_of_dvd hd1 hdvd_d
    omega
  let R : E[X] := ∑ e ∈ L.support,
    C (α * L.coeff e * β ^ e) * X ^ ((e * d) % (p ^ (3 * m) - 1))
  have hR_deg : R.natDegree < p ^ (3 * m) := by
    refine (natDegree_sum_le L.support _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hp3m_pos, fun e _ ↦ (natDegree_C_mul_X_pow_le _ _).trans_lt
      ((Nat.mod_lt _ hM_pos).trans_le (Nat.sub_le _ 1))⟩
  have hR_eval : ∀ x : E, R.eval x = α * L.eval (β * x ^ d) := fun x ↦ by
    dsimp only [R]
    rw [← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]
    rw [L.eval_eq_sum, L.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨i, rfl⟩ := (Polynomial.isQLinearized_iff.mp hL) e (mem_support_iff.mp he)
    rw [mul_pow, ← pow_mul, mul_comm d (p ^ i)]
    have hexp : x ^ (p ^ i * d) = x ^ ((p ^ i * d) % (p ^ (3 * m) - 1)) := by
      by_cases hx : x = 0
      · subst hx
        rw [zero_pow (Nat.mul_pos (pow_pos hp.pos i) hd1).ne', zero_pow (hmod_ne0 i)]
      · have hx1 : x ^ (p ^ (3 * m) - 1) = 1 := by
          rw [← hcardE]; exact FiniteField.pow_card_sub_one_eq_one x hx
        conv_lhs => rw [← Nat.div_add_mod (p ^ i * d) (p ^ (3 * m) - 1)]
        rw [pow_add, pow_mul, hx1, one_pow, one_mul]
    rw [hexp]; ring
  have hfR : f = R := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f - R) Function.injective_id
    · intro x; simp only [id_eq, eval_sub, heval x, hR_eval x, sub_self]
    · rw [hcardE]; exact (natDegree_sub_le f R).trans_lt (max_lt hf_deg hR_deg)
  have hpow_coeff : ∀ j : ℕ, R.coeff (p ^ j) = 0 := fun j ↦ by
    dsimp only [R]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [coeff_C_mul_X_pow]
    split_ifs with hmatch
    · exfalso
      obtain ⟨i, rfl⟩ := (Polynomial.isQLinearized_iff.mp hL) e (mem_support_iff.mp he)
      have hdig := sum_digits_pow_mul_mod_eq hp.one_lt h3m_pos (by omega : d < p ^ (3 * m) - 1) i
      rw [← hmatch] at hdig
      rw [(sum_digits_eq_one_iff_exists_pow hp (pow_pos hp.pos j)).mpr ⟨j, rfl⟩] at hdig
      exact hnd ((sum_digits_eq_one_iff_exists_pow hp hd1).mp hdig.symm)
    · rfl
  rw [hfR]
  refine ⟨by simpa only [pow_zero] using hpow_coeff 0, hpow_coeff m, ?_⟩
  simpa only [← pow_mul, mul_comm m 2] using hpow_coeff (2 * m)

private lemma pow_add_three_monomial_support {R : Type*} [Semiring R] (q : ℕ) :
    ∀ n k : ℕ, ((X + X ^ q + X ^ (q ^ 2) : R[X]) ^ n).coeff k ≠ 0 →
      ∃ a b c : ℕ, a + b + c = n ∧ k = a + b * q + c * q ^ 2
  | 0, k, hk => by
    rw [pow_zero, coeff_one] at hk
    split_ifs at hk with hk0
    · exact ⟨0, 0, 0, rfl, by simp [hk0]⟩
    · exact False.elim (hk rfl)
  | n + 1, k, hk => by
    rw [pow_succ, mul_add, mul_add, coeff_add, coeff_add] at hk
    by_cases h1 : ((X + X ^ q + X ^ (q ^ 2) : R[X]) ^ n * X ^ 1).coeff k ≠ 0
    · rw [coeff_mul_X_pow'] at h1
      split_ifs at h1 with hk1
      · obtain ⟨a, b, c, _, _⟩ := pow_add_three_monomial_support q n (k - 1) h1
        exact ⟨a + 1, b, c, by omega, by omega⟩
      · exact False.elim (h1 rfl)
    · by_cases h2 : ((X + X ^ q + X ^ (q ^ 2) : R[X]) ^ n * X ^ q).coeff k ≠ 0
      · rw [coeff_mul_X_pow'] at h2
        split_ifs at h2 with hkq
        · obtain ⟨a, b, c, _, hk_eq⟩ := pow_add_three_monomial_support q n (k - q) h2
          exact ⟨a, b + 1, c, by omega, by rw [← Nat.sub_add_cancel hkq, hk_eq]; ring⟩
        · exact False.elim (h2 rfl)
      · have h3 : ((X + X ^ q + X ^ (q ^ 2) : R[X]) ^ n * X ^ (q ^ 2)).coeff k ≠ 0 := by
          rw [pow_one] at h1
          intro h30; exact hk (by rw [not_not.mp h1, not_not.mp h2, h30, add_zero, add_zero])
        rw [coeff_mul_X_pow'] at h3
        split_ifs at h3 with hkq2
        · obtain ⟨a, b, c, _, hk_eq⟩ := pow_add_three_monomial_support q n (k - q ^ 2) h3
          exact ⟨a, b, c + 1, by omega, by rw [← Nat.sub_add_cancel hkq2, hk_eq]; ring⟩
        · exact False.elim (h3 rfl)

private lemma coeff_relTracePoly_pow_eq_zero {p m r : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hr2 : 2 ≤ r) (hrq : r < p ^ m) :
    ((relTracePoly (GaloisField p (3 * m)) p m (3 * m) ^ r).coeff 1 = 0 ∧
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m) ^ r).coeff (p ^ m) = 0 ∧
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m) ^ r).coeff ((p ^ m) ^ 2) = 0) := by
  set q := p ^ m
  have hq3 : 3 ≤ q := Nat.lt_of_le_of_lt hr2 hrq
  rw [relTracePoly_three_mul (GaloisField p (3 * m)) p hm]
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    obtain ⟨a, b, c, _, _⟩ := pow_add_three_monomial_support q r 1 hne
    have : b = 0 := by nlinarith
    have : c = 0 := by nlinarith
    omega
  · by_contra hne
    obtain ⟨a, b, c, _, _⟩ := pow_add_three_monomial_support q r q hne
    have hc0 : c = 0 := by nlinarith
    subst hc0
    have : b = 0 ∨ 1 ≤ b := by omega
    rcases this with rfl | hb1
    · simp only [zero_mul, add_zero] at *; omega
    · have : a = 0 := by nlinarith
      have : b = 1 := by nlinarith
      omega
  · by_contra hne
    obtain ⟨a, b, c, _, _⟩ := pow_add_three_monomial_support q r (q ^ 2) hne
    have hc_pos : 1 ≤ c := by
      by_contra hc0
      have hc0' : c = 0 := by omega
      subst hc0'
      nlinarith
    have hc1 : c = 1 := by nlinarith
    subst hc1
    have : a = 0 := by nlinarith
    have : b = 0 := by nlinarith
    omega

/-- For $0 < m$, $0 < s$, any nonzero $(p^m)$-linearized polynomial $L_t$ of degree $\le (p^m)^2$,
and any $p$-linearized polynomial $R$ over `GaloisField p (3 * m)`, if $u \mapsto u^s$ is not
additive on `baseField p m (3 * m)`, then $L_t + \mathrm{Tr}_m^{3m}(X)^s$ is not QM-equivalent to
$R$. -/
theorem not_isQMEquivalent_cubicTrace_of_isQLinearized_prime {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {L_t R : (GaloisField p (3 * m))[X]}
    (hLt_lin : L_t.IsQLinearized (p ^ m)) (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2)
    (hLt_ne : L_t ≠ 0)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hR_lin : R.IsQLinearized p) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s) R := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  let q := p ^ m
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hcardE : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) h3m_pos.ne'
  have hringChar : ringChar (GaloisField p (3 * m)) = p := by
    rw [← Algebra.ringChar_eq (ZMod p) (GaloisField p (3 * m)), ZMod.ringChar_zmod_n]
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [hcardE] at hd2 hcop
  by_cases hd_pow : ∃ j : ℕ, d = p ^ j
  · obtain ⟨j, rfl⟩ := hd_pow
    have hlin_eq : FiniteField.IsLinearlyEquivalent (L_t + Tr ^ s) R :=
      FiniteField.isLinearlyEquivalent_of_eval_eq_mul_pow_ringChar hα hβ j
        (fun x ↦ by simpa only [hringChar] using heval x)
    have hcard_rad := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin_eq
    have hR' : R.IsQLinearized (ringChar E) := by rwa [hringChar]
    have hrad_R : FiniteField.additiveRadical R = Set.univ :=
      FiniteField.additiveRadical_of_isQLinearized_ringChar hR'
    have hLt' : L_t.IsQLinearized (ringChar E) := by
      rw [hringChar]; exact isQLinearized_of_isQLinearized_pow hLt_lin
    have hLt_add : ∀ x y : E, L_t.eval (x + y) = L_t.eval x + L_t.eval y :=
      FiniteField.eval_add_of_isQLinearized_ringChar hLt'
    have hrad_LHS : FiniteField.additiveRadical (L_t + Tr ^ s) = {x : E | Tr.eval x = 0} :=
      additiveRadical_add_pow_eq_ker_of_isQLinearized hLt_add
        (hcardF.symm ▸ isQLinearized_relTracePoly E p m (3 * m)) hs hpow
    have heqv : {x : E | Tr.eval x = 0} ≃ LinearMap.ker (Algebra.trace F E) :=
      Equiv.subtypeEquivRight fun x ↦ by
        rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
          eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x,
          ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
    rw [hrad_LHS, hrad_R, Nat.card_congr heqv, FiniteField.natCard_ker_trace,
      finrank_baseField_three_mul hm, Nat.card_congr (Equiv.Set.univ E), hcardE,
      hcardF] at hcard_rad
    have hlt_pow : p ^ (2 * m) < p ^ (3 * m) :=
      (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
    dsimp only [q] at hcard_rad
    rw [← pow_mul, show m * (3 - 1) = 2 * m by omega] at hcard_rad
    omega
  · have hq3 : 3 ≤ q := by
      by_contra hq_lt
      have hq2 : q = 2 := by
        have hq_ge2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
        omega
      let _ : Fintype F := Fintype.ofFinite F
      have hcardF2 : Fintype.card F = 2 := by rw [← Nat.card_eq_fintype_card, hcardF, hq2]
      have hpow_two : ∀ k : ℕ, 1 ≤ k → ∀ z : F, z ^ k = z := by
        intro k hk z
        have hz2 : z ^ 2 = z := by rw [← hcardF2]; exact FiniteField.pow_card z
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k _ ih => rw [pow_succ, ih, ← sq, hz2]
      obtain ⟨u, v, huv⟩ := hpow
      exact huv (by rw [hpow_two s hs (u + v), hpow_two s hs u, hpow_two s hs v])
    let r : ℕ := if s % (q - 1) = 0 then q - 1 else s % (q - 1)
    have hr2 : 2 ≤ r := by
      dsimp only [r]
      split_ifs with h0
      · omega
      · by_contra hr_lt
        have hmod1 : s % (q - 1) = 1 := by omega
        let _ : Fintype F := Fintype.ofFinite F
        have hpow_id : ∀ z : F, z ^ s = z := fun z ↦ by
          by_cases hz : z = 0
          · subst hz; rw [zero_pow hs.ne']
          · have hz1 : z ^ (q - 1) = 1 := by
              rw [← hcardF, Nat.card_eq_fintype_card]
              exact FiniteField.pow_card_sub_one_eq_one z hz
            conv_lhs => rw [← Nat.div_add_mod s (q - 1)]
            rw [pow_add, pow_mul, hz1, one_pow, one_mul, hmod1, pow_one]
        obtain ⟨u, v, huv⟩ := hpow
        exact huv (by rw [hpow_id (u + v), hpow_id u, hpow_id v])
    have hr_lt : r < q := by
      dsimp only [r]
      split_ifs with h0
      · omega
      · exact (Nat.mod_lt s (by omega)).trans_le (Nat.sub_le q 1)
    have hTr_pow : ∀ x : E, (Tr.eval x) ^ s = (Tr.eval x) ^ r := fun x ↦ by
      rw [eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x,
        ← map_pow (algebraMap F E), ← map_pow (algebraMap F E)]
      congr 1
      set t := Algebra.trace F E x
      by_cases ht : t = 0
      · rw [ht, zero_pow hs.ne', zero_pow (by omega)]
      · let _ : Fintype F := Fintype.ofFinite F
        have ht1 : t ^ (q - 1) = 1 := by
          rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one t ht
        have hs_mod : t ^ s = t ^ (s % (q - 1)) := by
          conv_lhs => rw [← Nat.div_add_mod s (q - 1)]
          rw [pow_add, pow_mul, ht1, one_pow, one_mul]
        dsimp only [r]
        split_ifs with h0
        · rw [hs_mod, h0, pow_zero, ht1]
        · exact hs_mod
    let f : E[X] := L_t + Tr ^ r
    have hf_eval : ∀ x : E, f.eval x = α * R.eval (β * x ^ d) := fun x ↦ by
      dsimp only [f]; rw [eval_add, eval_pow, ← hTr_pow x, ← eval_pow, ← eval_add]; exact heval x
    have hf_deg : f.natDegree < p ^ (3 * m) := by
      have hq3_eq : q ^ 3 = p ^ (3 * m) := by dsimp only [q]; rw [← pow_mul, mul_comm m 3]
      have hTr_deg : Tr.natDegree ≤ q ^ 2 := by
        dsimp only [Tr]
        rw [relTracePoly_three_mul E p hm]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_) ?_)
        · exact max_le (natDegree_X_le.trans (Nat.one_le_pow 2 q (by omega)))
            ((natDegree_X_pow_le q).trans (Nat.le_self_pow two_ne_zero q))
        · exact natDegree_X_pow_le (q ^ 2)
      have hTr_r_deg : (Tr ^ r).natDegree < q ^ 3 := by
        calc (Tr ^ r).natDegree ≤ r * Tr.natDegree := natDegree_pow_le
          _ ≤ (q - 1) * q ^ 2 := Nat.mul_le_mul (by omega) hTr_deg
          _ < q * q ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          _ = q ^ 3 := by ring
      have hLt_deg' : L_t.natDegree ≤ q ^ 2 := hLt_deg
      have hLt_lt : L_t.natDegree < q ^ 3 := hLt_deg'.trans_lt (by nlinarith [hq3])
      exact (natDegree_add_le L_t (Tr ^ r)).trans_lt (hq3_eq ▸ max_lt hLt_lt hTr_r_deg)
    have hf_coeff := coeff_eval_eq_sum_digits_ge_two_of_isQLinearized hm hd1 hd2 hd_pow
      hR_lin hf_deg hf_eval
    have hTr_coeff := coeff_relTracePoly_pow_eq_zero hm hr2 hr_lt
    have hc1 : L_t.coeff 1 = 0 := by
      have h := hf_coeff.1; rw [coeff_add, hTr_coeff.1, add_zero] at h; exact h
    have hcq : L_t.coeff q = 0 := by
      have h := hf_coeff.2.1; rw [coeff_add, hTr_coeff.2.1, add_zero] at h; exact h
    have hcq2 : L_t.coeff (q ^ 2) = 0 := by
      have h := hf_coeff.2.2; rw [coeff_add, hTr_coeff.2.2, add_zero] at h; exact h
    apply hLt_ne
    ext k
    rw [coeff_zero]
    by_contra hk0
    obtain ⟨i, rfl⟩ := (Polynomial.isQLinearized_iff.mp hLt_lin) k hk0
    have hle_q2 : q ^ i ≤ q ^ 2 := (le_natDegree_of_ne_zero hk0).trans hLt_deg
    have hi_le : i ≤ 2 := (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hle_q2
    interval_cases i
    · exact hk0 (by simpa only [pow_zero] using hc1)
    · exact hk0 (by simpa only [pow_one] using hcq)
    · exact hk0 hcq2

end DigitSumAndLinearized

/-! ### 3. Table-2 QM Decomposition Helpers -/

section CubicTraceDecompose

private lemma eval_qLinearized_algebraMap_mul {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {P : (GaloisField p (3 * m))[X]} (hP : P.IsQLinearized (p ^ m))
    (c : baseField p m (3 * m)) (x : GaloisField p (3 * m)) :
    P.eval (algebraMap (baseField p m (3 * m)) (GaloisField p (3 * m)) c * x) =
      algebraMap (baseField p m (3 * m)) (GaloisField p (3 * m)) c * P.eval x := by
  have hcard : Nat.card (baseField p m (3 * m)) = p ^ m := natCard_baseField_three_mul hm
  rw [← hcard] at hP
  simpa [Algebra.smul_def] using hP.eval_smul c x

private lemma not_modEq_one_and_mul_modEq_one {M s d : ℕ} (hs : 1 ≤ s) (hndvd : ¬ M ∣ (s - 1)) :
    ¬ (d ≡ 1 [MOD M] ∧ d * s ≡ 1 [MOD M]) := by
  rintro ⟨hd, hds⟩
  have hmul : d * s ≡ 1 * s [MOD M] := hd.mul_right s
  rw [one_mul] at hmul
  exact hndvd ((Nat.modEq_iff_dvd' hs).mp (hmul.symm.trans hds).symm)

/-- First QM decomposition dichotomy for a cubic trace-plus-linearized polynomial
$L_t + \mathrm{Tr}_m^{3m}(X)^{s_t}$ against $g_1 + g_2^{s_r}$ when $(p^m - 1) \nmid (s_r - 1)$
and $L_t$ is injective on $\ker(\mathrm{Tr}_m^{3m})$. -/
theorem isQMEquivalent_cubicTrace_decompose {p m s_t s_r d : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs_t : 0 < s_t) (hs_r : 0 < s_r) (hndvd : ¬ (p ^ m - 1) ∣ (s_r - 1))
    {L_t g₁ g₂ : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) (hg₁ : g₁.IsQLinearized (p ^ m))
    (hg₂ : g₂.IsQLinearized (p ^ m))
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
      L_t.eval x = 0 → x = 0)
    (hd1 : 1 ≤ d) (hcop : d.Coprime (p ^ (3 * m) - 1))
    {α β : GaloisField p (3 * m)} (hα : α ≠ 0)
    (heval : ∀ x : GaloisField p (3 * m),
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s_t).eval x =
        α * (g₁ + g₂ ^ s_r).eval (β * x ^ d)) :
    (d ≡ 1 [MOD p ^ m - 1] ∧
      ∀ x : GaloisField p (3 * m),
        (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
        g₂.eval (β * x ^ d) = 0) ∨
    (d * s_r ≡ 1 [MOD p ^ m - 1] ∧
      ∀ x : GaloisField p (3 * m),
        (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
        g₁.eval (β * x ^ d) = 0) := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  have hp : p.Prime := Fact.out
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  have hq : 1 < p ^ m := one_lt_pow₀ hp.one_lt hm.ne'
  have hdvd_pow : (p ^ m - 1) ∣ (p ^ (3 * m) - 1) := by
    rw [show 3 * m = m * 3 by ring, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ m) 1 3
  have hcopF : d.Coprime (Nat.card F - 1) := hcardF.symm ▸ hcop.coprime_dvd_right hdvd_pow
  have hpoint : ∀ x : E, Tr.eval x = 0 → L_t.eval x ≠ 0 →
      (d ≡ 1 [MOD p ^ m - 1] ∧ g₂.eval (β * x ^ d) = 0) ∨
        (d * s_r ≡ 1 [MOD p ^ m - 1] ∧ g₁.eval (β * x ^ d) = 0) := by
    intro x hTrx hLtx
    have heq_c : ∀ c : F, c ≠ 0 →
        algebraMap F E c * L_t.eval x =
          algebraMap F E (c ^ d) * (α * g₁.eval (β * x ^ d)) +
            algebraMap F E (c ^ (d * s_r)) * (α * (g₂.eval (β * x ^ d)) ^ s_r) := by
      intro c _
      have h := heval (algebraMap F E c * x)
      simp only [eval_add, eval_pow] at h
      have hTr_c : Tr.eval (algebraMap F E c * x) = 0 := by
        rw [eval_qLinearized_algebraMap_mul hm (isQLinearized_relTracePoly E p m (3 * m)),
          hTrx, mul_zero]
      rw [hTr_c, zero_pow hs_t.ne', add_zero, eval_qLinearized_algebraMap_mul hm hLt] at h
      have harg : β * (algebraMap F E c * x) ^ d = algebraMap F E (c ^ d) * (β * x ^ d) := by
        rw [mul_pow, ← map_pow]; ring
      rw [harg, eval_qLinearized_algebraMap_mul hm hg₁,
        eval_qLinearized_algebraMap_mul hm hg₂, mul_pow, ← map_pow, ← pow_mul] at h
      rw [h]; ring
    rcases FiniteField.subfield_homogeneity_dichotomy hs_r (hcardF.symm ▸ hndvd) hd1 hcopF hLtx
        heq_c with ⟨hmod, hv⟩ | ⟨hmod, hu⟩
    · exact Or.inl ⟨hcardF ▸ hmod,
        (pow_eq_zero_iff hs_r.ne').mp ((mul_eq_zero.mp hv).resolve_left hα)⟩
    · exact Or.inr ⟨hcardF ▸ hmod, (mul_eq_zero.mp hu).resolve_left hα⟩
  have hker_card : Nat.card (LinearMap.ker (Algebra.trace F E)) = (p ^ m) ^ 2 := by
    rw [FiniteField.natCard_ker_trace, finrank_baseField_three_mul hm, hcardF]
  have _ : Finite (LinearMap.ker (Algebra.trace F E)) := Subtype.finite
  have _ : Nontrivial (LinearMap.ker (Algebra.trace F E)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hker_card]; nlinarith)
  obtain ⟨⟨x₀, hx₀_mem⟩, hx₀_ne⟩ := exists_ne (0 : LinearMap.ker (Algebra.trace F E))
  have hx₀_tr : Tr.eval x₀ = 0 := by
    rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x₀,
      LinearMap.mem_ker.mp hx₀_mem, map_zero]
  have hx₀_Lt : L_t.eval x₀ ≠ 0 :=
    fun h ↦ hx₀_ne (Subtype.ext (hLt_inj x₀ hx₀_tr h))
  have hboth := not_modEq_one_and_mul_modEq_one hs_r hndvd (d := d)
  rcases hpoint x₀ hx₀_tr hx₀_Lt with ⟨hmod1, _⟩ | ⟨hmod2, _⟩
  · refine Or.inl ⟨hmod1, fun x hTrx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_pow (by omega), mul_zero, hg₂.eval_zero hq]
    · rcases hpoint x hTrx (fun h ↦ hx0 (hLt_inj x hTrx h)) with ⟨_, h0⟩ | ⟨hbad, _⟩
      · exact h0
      · exact absurd ⟨hmod1, hbad⟩ hboth
  · refine Or.inr ⟨hmod2, fun x hTrx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_pow (by omega), mul_zero, hg₁.eval_zero hq]
    · rcases hpoint x hTrx (fun h ↦ hx0 (hLt_inj x hTrx h)) with ⟨hbad, _⟩ | ⟨_, h0⟩
      · exact absurd ⟨hbad, hmod2⟩ hboth
      · exact h0

/-- Second QM decomposition lemma: when $d \equiv 1 \pmod{p^m - 1}$ and
$(p^m - 1) \nmid (s_t - 1)$, comparing `baseField`-homogeneity forces
$s_t \equiv s_r \pmod{p^m - 1}$ and splits the QM-equivalence into
$L_t(x) = \alpha g_1(\beta x^d)$ and $\mathrm{Tr}_m^{3m}(x)^{s_t} = \alpha g_2(\beta x^d)^{s_r}$
for all $x \in \mathbb{F}_{p^{3m}}$. -/
theorem isQMEquivalent_cubicTrace_eq_of_modEq {p m s_t s_r d : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs_t : 0 < s_t) (hndvd : ¬ (p ^ m - 1) ∣ (s_t - 1))
    {L_t g₁ g₂ : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) (hg₁ : g₁.IsQLinearized (p ^ m))
    (hg₂ : g₂.IsQLinearized (p ^ m))
    (hd1 : 1 ≤ d) (hmod : d ≡ 1 [MOD p ^ m - 1]) {α β : GaloisField p (3 * m)}
    (heval : ∀ x : GaloisField p (3 * m),
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s_t).eval x =
        α * (g₁ + g₂ ^ s_r).eval (β * x ^ d)) :
    s_t ≡ s_r [MOD p ^ m - 1] ∧
      (∀ x : GaloisField p (3 * m), L_t.eval x = α * g₁.eval (β * x ^ d)) ∧
      (∀ x : GaloisField p (3 * m),
        ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s_t =
          α * (g₂.eval (β * x ^ d)) ^ s_r) := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  let _ : Fintype F := Fintype.ofFinite F
  have hpow_d : ∀ c : F, c ≠ 0 → c ^ d = c := fun c hc ↦ by
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hd1).mp hmod.symm
    have hd_eq : d = (p ^ m - 1) * k + 1 := by omega
    have hc1 : c ^ (p ^ m - 1) = 1 := by
      rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one c hc
    rw [hd_eq, pow_add, pow_mul, hc1, one_pow, one_mul, pow_one]
  have heq_all : ∀ (x : E) (c : F), c ≠ 0 →
      algebraMap F E c * L_t.eval x + algebraMap F E (c ^ s_t) * (Tr.eval x) ^ s_t =
        algebraMap F E (c ^ d) * (α * g₁.eval (β * x ^ d)) +
          algebraMap F E (c ^ (d * s_r)) * (α * (g₂.eval (β * x ^ d)) ^ s_r) := by
    intro x c _
    have h := heval (algebraMap F E c * x)
    simp only [eval_add, eval_pow] at h
    have harg : β * (algebraMap F E c * x) ^ d = algebraMap F E (c ^ d) * (β * x ^ d) := by
      rw [mul_pow, ← map_pow]; ring
    rw [eval_qLinearized_algebraMap_mul hm hLt,
      eval_qLinearized_algebraMap_mul hm (isQLinearized_relTracePoly E p m (3 * m)),
      mul_pow, ← map_pow, harg, eval_qLinearized_algebraMap_mul hm hg₁,
      eval_qLinearized_algebraMap_mul hm hg₂, mul_pow, ← map_pow, ← pow_mul] at h
    rw [h]; ring
  have hs_mod : s_t ≡ s_r [MOD p ^ m - 1] := by
    obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    have hTr0 : Tr.eval x₀ = 1 := by
      rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x₀,
        hx₀, map_one]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = p ^ m - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcardF]
    set u : E := L_t.eval x₀ - α * g₁.eval (β * x₀ ^ d)
    set v₂ : E := α * (g₂.eval (β * x₀ ^ d)) ^ s_r
    have hrel : ∀ c : F, c ≠ 0 →
        algebraMap F E c * u + algebraMap F E (c ^ s_t) = algebraMap F E (c ^ s_r) * v₂ := by
      intro c hc
      have hc_eq := heq_all x₀ c hc
      have hcd : c ^ d = c := hpow_d c hc
      have hcds : c ^ (d * s_r) = c ^ s_r := by rw [pow_mul, hcd]
      rw [hTr0, one_pow, mul_one, hcd, hcds] at hc_eq
      dsimp only [u, v₂]; linear_combination hc_eq
    have hst_ne : (g : F) ^ s_t ≠ (g : F) := by
      intro heq
      apply hndvd
      have hmul : (g : F) ^ (s_t - 1) * (g : F) = 1 * (g : F) := by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hs_t, heq]
      have hg1 : g ^ (s_t - 1) = 1 :=
        Units.ext (by simpa using mul_right_cancel₀ g.ne_zero hmul)
      rwa [← hord, orderOf_dvd_iff_pow_eq_one]
    have hst_sr : (g : F) ^ s_t = (g : F) ^ s_r := by
      by_contra hne
      let a₁ : E := algebraMap F E (g : F)
      let a₂ : E := algebraMap F E ((g : F) ^ s_t)
      let a₃ : E := algebraMap F E ((g : F) ^ s_r)
      have e0 : u + 1 - v₂ = 0 := by
        have h0 := hrel 1 one_ne_zero
        simp only [one_pow, map_one, one_mul] at h0
        linear_combination h0
      have e1 : a₁ * u + a₂ * 1 - a₃ * v₂ = 0 := by
        have h1 := hrel (g : F) g.ne_zero
        linear_combination h1
      have e2 : a₁ ^ 2 * u + a₂ ^ 2 * 1 - a₃ ^ 2 * v₂ = 0 := by
        have h2 := hrel ((g : F) ^ 2) (pow_ne_zero 2 g.ne_zero)
        have hp2 : ∀ n : ℕ,
            algebraMap F E (((g : F) ^ 2) ^ n) = (algebraMap F E ((g : F) ^ n)) ^ 2 :=
          fun n ↦ by rw [← pow_mul, mul_comm 2 n, pow_mul, map_pow]
        rw [map_pow, hp2 s_t, hp2 s_r] at h2
        linear_combination h2
      have hvand : (a₂ - a₁) * (a₂ - a₃) * (1 : E) = 0 := by
        linear_combination e2 - (a₁ + a₃) * e1 + a₁ * a₃ * e0
      rw [mul_one, mul_eq_zero] at hvand
      rcases hvand with h21 | h23
      · exact hst_ne ((algebraMap F E).injective (sub_eq_zero.mp h21))
      · exact hne ((algebraMap F E).injective (sub_eq_zero.mp h23))
    have hu_eq : g ^ s_t = g ^ s_r := Units.ext (by simpa using hst_sr)
    rw [← hord]
    rcases le_total s_t s_r with hle | hle
    · have hmul : g ^ (s_r - s_t) * g ^ s_t = 1 * g ^ s_t := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hle, hu_eq]
      exact (Nat.modEq_iff_dvd' hle).mpr
        (orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel hmul))
    · have hmul : g ^ (s_t - s_r) * g ^ s_r = 1 * g ^ s_r := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hle, ← hu_eq]
      exact ((Nat.modEq_iff_dvd' hle).mpr
        (orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel hmul))).symm
  have hc_sr : ∀ c : F, c ≠ 0 → c ^ (d * s_r) = c ^ (d * s_t) := fun c hc ↦ by
    rw [pow_mul, hpow_d c hc, pow_mul, hpow_d c hc]
    have hc1 : c ^ (p ^ m - 1) = 1 := by
      rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one c hc
    conv_lhs => rw [← Nat.div_add_mod s_r (p ^ m - 1)]
    conv_rhs => rw [← Nat.div_add_mod s_t (p ^ m - 1)]
    rw [pow_add, pow_mul, hc1, one_pow, one_mul, pow_add, pow_mul, hc1, one_pow, one_mul,
      hs_mod.symm]
  have hsplit : ∀ x : E, L_t.eval x = α * g₁.eval (β * x ^ d) ∧
      (Tr.eval x) ^ s_t = α * (g₂.eval (β * x ^ d)) ^ s_r := fun x ↦
    FiniteField.subfield_homogeneity_eq hs_t (hcardF.symm ▸ hndvd) hd1
      (hcardF.symm ▸ hmod) fun c hc ↦ by simpa only [hc_sr c hc] using heq_all x c hc
  exact ⟨hs_mod, fun x ↦ (hsplit x).1, fun x ↦ (hsplit x).2⟩

end CubicTraceDecompose

/-! ### 4. Table 3 Polynomial Definitions (Rows 1–18 at $\delta = 0$) -/

section Table3Definitions

/-- Table 3, Row 1 (`[LHT]`, Thm 2) at $\delta = 0$: $(X^{p^k} + X) + (X^{p^k} - X)^s$. -/
noncomputable def table3Row1Poly (p m k s : ℕ) [Fact p.Prime] : (GaloisField p (3 * m))[X] :=
  (X ^ (p ^ k) + X) + (X ^ (p ^ k) - X) ^ s

/-- Definitional unfolding of `table3Row1Poly`. -/
theorem table3Row1Poly_def (p m k s : ℕ) [Fact p.Prime] :
    table3Row1Poly p m k s = (X ^ (p ^ k) + X) + (X ^ (p ^ k) - X) ^ s := by rfl

/-- Evaluating `table3Row1Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row1Poly (p m k s : ℕ) [Fact p.Prime] (x : GaloisField p (3 * m)) :
    (table3Row1Poly p m k s).eval x = (x ^ (p ^ k) + x) + (x ^ (p ^ k) - x) ^ s := by
  simp [table3Row1Poly_def]

/-- Table 3, Row 2 (`[LHT]`, Thm 4) at $\delta = 0$: $X + (X^{p^k} - X)^s$. -/
noncomputable def table3Row2Poly (p m k s : ℕ) [Fact p.Prime] : (GaloisField p (3 * m))[X] :=
  X + (X ^ (p ^ k) - X) ^ s

/-- Definitional unfolding of `table3Row2Poly`. -/
theorem table3Row2Poly_def (p m k s : ℕ) [Fact p.Prime] :
    table3Row2Poly p m k s = X + (X ^ (p ^ k) - X) ^ s := by rfl

/-- Evaluating `table3Row2Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row2Poly (p m k s : ℕ) [Fact p.Prime] (x : GaloisField p (3 * m)) :
    (table3Row2Poly p m k s).eval x = x + (x ^ (p ^ k) - x) ^ s := by
  simp [table3Row2Poly_def]

/-- Table 3, Row 3 (`[LHT]`, Thm 5) at $\delta = 0$: $(X^{3^k} + X) + (X^{3^k} - X)^s$. -/
noncomputable def table3Row3Poly (m k s : ℕ) : (GaloisField 3 (3 * m))[X] :=
  (X ^ (3 ^ k) + X) + (X ^ (3 ^ k) - X) ^ s

/-- Definitional unfolding of `table3Row3Poly`. -/
theorem table3Row3Poly_def (m k s : ℕ) :
    table3Row3Poly m k s = (X ^ (3 ^ k) + X) + (X ^ (3 ^ k) - X) ^ s := by rfl

/-- Evaluating `table3Row3Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row3Poly (m k s : ℕ) (x : GaloisField 3 (3 * m)) :
    (table3Row3Poly m k s).eval x = (x ^ (3 ^ k) + x) + (x ^ (3 ^ k) - x) ^ s := by
  simp [table3Row3Poly_def]

/-- Table 3, Row 4 (`[LHT]`, Thm 6) at $\delta = 0$: $(X^{p^k} + X) + (X^{p^k} - X)^s$. -/
noncomputable def table3Row4Poly (p m k s : ℕ) [Fact p.Prime] : (GaloisField p (3 * m))[X] :=
  (X ^ (p ^ k) + X) + (X ^ (p ^ k) - X) ^ s

/-- Definitional unfolding of `table3Row4Poly`. -/
theorem table3Row4Poly_def (p m k s : ℕ) [Fact p.Prime] :
    table3Row4Poly p m k s = (X ^ (p ^ k) + X) + (X ^ (p ^ k) - X) ^ s := by rfl

/-- Evaluating `table3Row4Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row4Poly (p m k s : ℕ) [Fact p.Prime] (x : GaloisField p (3 * m)) :
    (table3Row4Poly p m k s).eval x = (x ^ (p ^ k) + x) + (x ^ (p ^ k) - x) ^ s := by
  simp [table3Row4Poly_def]

/-- Table 3, Row 5 (`[LHT]`, Thm 7) at $\delta = 0$: $-(X^{p^k} + X) + (X^{p^k} - X)^s$. -/
noncomputable def table3Row5Poly (p m k s : ℕ) [Fact p.Prime] : (GaloisField p (3 * m))[X] :=
  -(X ^ (p ^ k) + X) + (X ^ (p ^ k) - X) ^ s

/-- Definitional unfolding of `table3Row5Poly`. -/
theorem table3Row5Poly_def (p m k s : ℕ) [Fact p.Prime] :
    table3Row5Poly p m k s = -(X ^ (p ^ k) + X) + (X ^ (p ^ k) - X) ^ s := by rfl

/-- Evaluating `table3Row5Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row5Poly (p m k s : ℕ) [Fact p.Prime] (x : GaloisField p (3 * m)) :
    (table3Row5Poly p m k s).eval x = -(x ^ (p ^ k) + x) + (x ^ (p ^ k) - x) ^ s := by
  simp [table3Row5Poly_def]

/-- Table 3, Row 6 (`[TW]`, Cor 1.6): $\phi(X) + \mathrm{Tr}_m^{3m}(X)^s$. -/
noncomputable def table3Row6Poly (p m s : ℕ) [Fact p.Prime]
    (φ : (GaloisField p (3 * m))[X]) : (GaloisField p (3 * m))[X] :=
  φ + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s

/-- Definitional unfolding of `table3Row6Poly`. -/
theorem table3Row6Poly_def (p m s : ℕ) [Fact p.Prime] (φ : (GaloisField p (3 * m))[X]) :
    table3Row6Poly p m s φ = φ + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s := by
  rfl

/-- Evaluating `table3Row6Poly` at $x$. -/
@[grind =]
theorem eval_table3Row6Poly (p m s : ℕ) [Fact p.Prime] (φ : (GaloisField p (3 * m))[X])
    (x : GaloisField p (3 * m)) :
    (table3Row6Poly p m s φ).eval x =
      φ.eval x + ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s := by
  rw [table3Row6Poly_def, eval_add, eval_pow]

/-- Table 3, Row 7 (`[VS]`, Thm 3.1) over $\mathbb{F}_{2^{3m}}$. -/
noncomputable def table3Row7Poly (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  (C (γ ^ 2) * X + C (γ ^ 2 + γ) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) +
    (C (1 + γ) * X + C γ * X ^ (2 ^ m) + C (1 + γ) * X ^ ((2 ^ m) ^ 2)) ^ s

/-- Definitional unfolding of `table3Row7Poly`. -/
theorem table3Row7Poly_def (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    table3Row7Poly m s γ =
      (C (γ ^ 2) * X + C (γ ^ 2 + γ) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) +
        (C (1 + γ) * X + C γ * X ^ (2 ^ m) + C (1 + γ) * X ^ ((2 ^ m) ^ 2)) ^ s := by rfl

/-- Evaluating `table3Row7Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row7Poly (m s : ℕ) (γ x : GaloisField 2 (3 * m)) :
    (table3Row7Poly m s γ).eval x =
      (γ ^ 2 * x + (γ ^ 2 + γ) * x ^ (2 ^ m) + γ * x ^ ((2 ^ m) ^ 2)) +
        ((1 + γ) * x + γ * x ^ (2 ^ m) + (1 + γ) * x ^ ((2 ^ m) ^ 2)) ^ s := by
  simp [table3Row7Poly_def]

/-- Table 3, Row 8 (`[VS]`, Thm 3.1) over $\mathbb{F}_{2^{3m}}$. -/
noncomputable def table3Row8Poly (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  (C (γ ^ 2) * X + C (γ ^ 2 + γ) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) +
    (C (γ + γ ^ 2) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) ^ s

/-- Definitional unfolding of `table3Row8Poly`. -/
theorem table3Row8Poly_def (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    table3Row8Poly m s γ =
      (C (γ ^ 2) * X + C (γ ^ 2 + γ) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) +
        (C (γ + γ ^ 2) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) ^ s := by rfl

/-- Evaluating `table3Row8Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row8Poly (m s : ℕ) (γ x : GaloisField 2 (3 * m)) :
    (table3Row8Poly m s γ).eval x =
      (γ ^ 2 * x + (γ ^ 2 + γ) * x ^ (2 ^ m) + γ * x ^ ((2 ^ m) ^ 2)) +
        ((γ + γ ^ 2) * x ^ (2 ^ m) + γ * x ^ ((2 ^ m) ^ 2)) ^ s := by
  simp [table3Row8Poly_def]

/-- Table 3, Row 9 (`[VS]`, Thm 3.2) over $\mathbb{F}_{2^{3m}}$. -/
noncomputable def table3Row9Poly (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  (C (γ ^ 2) * X + C γ * X ^ (2 ^ m) + C (γ + γ ^ 2) * X ^ ((2 ^ m) ^ 2)) +
    (C (1 + γ) * X + C (1 + γ) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) ^ s

/-- Definitional unfolding of `table3Row9Poly`. -/
theorem table3Row9Poly_def (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    table3Row9Poly m s γ =
      (C (γ ^ 2) * X + C γ * X ^ (2 ^ m) + C (γ + γ ^ 2) * X ^ ((2 ^ m) ^ 2)) +
        (C (1 + γ) * X + C (1 + γ) * X ^ (2 ^ m) + C γ * X ^ ((2 ^ m) ^ 2)) ^ s := by rfl

/-- Evaluating `table3Row9Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row9Poly (m s : ℕ) (γ x : GaloisField 2 (3 * m)) :
    (table3Row9Poly m s γ).eval x =
      (γ ^ 2 * x + γ * x ^ (2 ^ m) + (γ + γ ^ 2) * x ^ ((2 ^ m) ^ 2)) +
        ((1 + γ) * x + (1 + γ) * x ^ (2 ^ m) + γ * x ^ ((2 ^ m) ^ 2)) ^ s := by
  simp [table3Row9Poly_def]

/-- Table 3, Row 10 (`[VS]`, Thm 3.2) over $\mathbb{F}_{2^{3m}}$. -/
noncomputable def table3Row10Poly (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  (C (γ ^ 2) * X + C γ * X ^ (2 ^ m) + C (γ + γ ^ 2) * X ^ ((2 ^ m) ^ 2)) +
    (C γ * X ^ (2 ^ m) + C (γ + γ ^ 2) * X ^ ((2 ^ m) ^ 2)) ^ s

/-- Definitional unfolding of `table3Row10Poly`. -/
theorem table3Row10Poly_def (m s : ℕ) (γ : GaloisField 2 (3 * m)) :
    table3Row10Poly m s γ =
      (C (γ ^ 2) * X + C γ * X ^ (2 ^ m) + C (γ + γ ^ 2) * X ^ ((2 ^ m) ^ 2)) +
        (C γ * X ^ (2 ^ m) + C (γ + γ ^ 2) * X ^ ((2 ^ m) ^ 2)) ^ s := by rfl

/-- Evaluating `table3Row10Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row10Poly (m s : ℕ) (γ x : GaloisField 2 (3 * m)) :
    (table3Row10Poly m s γ).eval x =
      (γ ^ 2 * x + γ * x ^ (2 ^ m) + (γ + γ ^ 2) * x ^ ((2 ^ m) ^ 2)) +
        (γ * x ^ (2 ^ m) + (γ + γ ^ 2) * x ^ ((2 ^ m) ^ 2)) ^ s := by
  simp [table3Row10Poly_def]

/-- Table 3, Row 11 (`[WY1]`, Thm 2) over $\mathbb{F}_{p^{3m}}$. -/
noncomputable def table3Row11Poly (p m s : ℕ) [Fact p.Prime]
    (a₀ c₀ γ : GaloisField p (3 * m)) : (GaloisField p (3 * m))[X] :=
  (C a₀ * X ^ ((p ^ m) ^ 2) + C (a₀ * γ) * X ^ (p ^ m) + C c₀ * X) +
    (X ^ ((p ^ m) ^ 2) + C γ * X ^ (p ^ m) + C (γ ^ (1 + (p ^ m) ^ 2)) * X) ^ s

/-- Definitional unfolding of `table3Row11Poly`. -/
theorem table3Row11Poly_def (p m s : ℕ) [Fact p.Prime] (a₀ c₀ γ : GaloisField p (3 * m)) :
    table3Row11Poly p m s a₀ c₀ γ =
      (C a₀ * X ^ ((p ^ m) ^ 2) + C (a₀ * γ) * X ^ (p ^ m) + C c₀ * X) +
        (X ^ ((p ^ m) ^ 2) + C γ * X ^ (p ^ m) + C (γ ^ (1 + (p ^ m) ^ 2)) * X) ^ s := by rfl

/-- Evaluating `table3Row11Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row11Poly (p m s : ℕ) [Fact p.Prime]
    (a₀ c₀ γ x : GaloisField p (3 * m)) :
    (table3Row11Poly p m s a₀ c₀ γ).eval x =
      (a₀ * x ^ ((p ^ m) ^ 2) + (a₀ * γ) * x ^ (p ^ m) + c₀ * x) +
        (x ^ ((p ^ m) ^ 2) + γ * x ^ (p ^ m) + γ ^ (1 + (p ^ m) ^ 2) * x) ^ s := by
  simp [table3Row11Poly_def]

/-- Table 3, Row 12 (`[XFZ]`, Prop 1) at $\delta = 0$: $b X + (X^{2^m} + X)^s$. -/
noncomputable def table3Row12Poly (m s : ℕ) (b : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  C b * X + (X ^ (2 ^ m) + X) ^ s

/-- Definitional unfolding of `table3Row12Poly`. -/
theorem table3Row12Poly_def (m s : ℕ) (b : GaloisField 2 (3 * m)) :
    table3Row12Poly m s b = C b * X + (X ^ (2 ^ m) + X) ^ s := by rfl

/-- Evaluating `table3Row12Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row12Poly (m s : ℕ) (b x : GaloisField 2 (3 * m)) :
    (table3Row12Poly m s b).eval x = b * x + (x ^ (2 ^ m) + x) ^ s := by
  simp [table3Row12Poly_def]

/-- Table 3, Row 13 (`[XFZ]`, Prop 2) at $\delta = 0$: $b X + (X^{2^m} + X)^s$. -/
noncomputable def table3Row13Poly (m s : ℕ) (b : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  C b * X + (X ^ (2 ^ m) + X) ^ s

/-- Definitional unfolding of `table3Row13Poly`. -/
theorem table3Row13Poly_def (m s : ℕ) (b : GaloisField 2 (3 * m)) :
    table3Row13Poly m s b = C b * X + (X ^ (2 ^ m) + X) ^ s := by rfl

/-- Evaluating `table3Row13Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row13Poly (m s : ℕ) (b x : GaloisField 2 (3 * m)) :
    (table3Row13Poly m s b).eval x = b * x + (x ^ (2 ^ m) + x) ^ s := by
  simp [table3Row13Poly_def]

/-- Table 3, Row 14 (`[XFZ]`, Prop 5) at $\delta = 0$: $b X + (X^{p^m} - X)^s$. -/
noncomputable def table3Row14Poly (p m s : ℕ) [Fact p.Prime] (b : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  C b * X + (X ^ (p ^ m) - X) ^ s

/-- Definitional unfolding of `table3Row14Poly`. -/
theorem table3Row14Poly_def (p m s : ℕ) [Fact p.Prime] (b : GaloisField p (3 * m)) :
    table3Row14Poly p m s b = C b * X + (X ^ (p ^ m) - X) ^ s := by rfl

/-- Evaluating `table3Row14Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row14Poly (p m s : ℕ) [Fact p.Prime] (b x : GaloisField p (3 * m)) :
    (table3Row14Poly p m s b).eval x = b * x + (x ^ (p ^ m) - x) ^ s := by
  simp [table3Row14Poly_def]

/-- Table 3, Row 15 (`[YD2]`, Thm 3.1): $L(X) + B(X)^s$. -/
noncomputable def table3Row15Poly {E : Type*} [CommSemiring E] (L B : E[X]) (s : ℕ) : E[X] :=
  L + B ^ s

/-- Definitional unfolding of `table3Row15Poly`. -/
theorem table3Row15Poly_def {E : Type*} [CommSemiring E] (L B : E[X]) (s : ℕ) :
    table3Row15Poly L B s = L + B ^ s := by rfl

/-- Evaluating `table3Row15Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row15Poly {E : Type*} [CommSemiring E] (L B : E[X]) (s : ℕ) (x : E) :
    (table3Row15Poly L B s).eval x = L.eval x + (B.eval x) ^ s := by
  simp [table3Row15Poly_def]

/-- Table 3, Row 16 (`[YD2]`, Cor 6.2): $L(X) + L'(X)^s$. -/
noncomputable def table3Row16Poly {E : Type*} [CommSemiring E] (L L' : E[X]) (s : ℕ) : E[X] :=
  L + L' ^ s

/-- Definitional unfolding of `table3Row16Poly`. -/
theorem table3Row16Poly_def {E : Type*} [CommSemiring E] (L L' : E[X]) (s : ℕ) :
    table3Row16Poly L L' s = L + L' ^ s := by rfl

/-- Evaluating `table3Row16Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row16Poly {E : Type*} [CommSemiring E] (L L' : E[X]) (s : ℕ) (x : E) :
    (table3Row16Poly L L' s).eval x = L.eval x + (L'.eval x) ^ s := by
  simp [table3Row16Poly_def]

/-- Table 3, Row 17 (`[YD2]`, Cor 6.3) at $\delta = 0$: $X + (X^{q_0^k} - X)^s$. -/
noncomputable def table3Row17Poly (E : Type*) [CommRing E] (q₀ k s : ℕ) : E[X] :=
  X + (X ^ (q₀ ^ k) - X) ^ s

/-- Definitional unfolding of `table3Row17Poly`. -/
theorem table3Row17Poly_def (E : Type*) [CommRing E] (q₀ k s : ℕ) :
    table3Row17Poly E q₀ k s = X + (X ^ (q₀ ^ k) - X) ^ s := by rfl

/-- Evaluating `table3Row17Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row17Poly (E : Type*) [CommRing E] (q₀ k s : ℕ) (x : E) :
    (table3Row17Poly E q₀ k s).eval x = x + (x ^ (q₀ ^ k) - x) ^ s := by
  simp [table3Row17Poly_def]

/-- Table 3, Row 18 (`[ZZH]`, Prop 2) at $\delta = 0$: $X + (X^{2^k} + X)^s$. -/
noncomputable def table3Row18Poly (E : Type*) [CommSemiring E] (k s : ℕ) : E[X] :=
  X + (X ^ (2 ^ k) + X) ^ s

/-- Definitional unfolding of `table3Row18Poly`. -/
theorem table3Row18Poly_def (E : Type*) [CommSemiring E] (k s : ℕ) :
    table3Row18Poly E k s = X + (X ^ (2 ^ k) + X) ^ s := by rfl

/-- Evaluating `table3Row18Poly` at $x$. -/
@[simp, grind =]
theorem eval_table3Row18Poly (E : Type*) [CommSemiring E] (k s : ℕ) (x : E) :
    (table3Row18Poly E k s).eval x = x + (x ^ (2 ^ k) + x) ^ s := by
  simp [table3Row18Poly_def]

end Table3Definitions

/-! ### 5. Shared Additive-Radical and Kernel-Monomial QM Helpers -/

section SharedQMHelpers

/-- If $f$ is an additive permutation polynomial on a finite field $E$, $f \sim_{\mathrm{QM}} g$,
and $g$ has a nonzero element in its additive radical, then $g$ is additive on all of $E$. -/
theorem additiveRadical_eq_univ_of_isQMEquivalent_of_additive {E : Type*} [Field E]
    {f g : E[X]} (hf_add : ∀ x y : E, f.eval (x + y) = f.eval x + f.eval y)
    (hf_perm : f.IsPermutation) (hqm : FiniteField.IsQMEquivalent f g)
    {u : E} (hu0 : u ≠ 0) (hu : u ∈ FiniteField.additiveRadical g) :
    FiniteField.additiveRadical g = Set.univ := by
  obtain ⟨e, he1, _, _, α, hα, β, hβ, hgeval⟩ := hqm.symm
  have hpow_u : ∀ y : E, (y + u) ^ e = y ^ e + u ^ e := fun y ↦ by
    have h1 : g.eval (y + u) = g.eval y + g.eval u := by
      simpa only [add_comm u y, add_comm (g.eval u) (g.eval y)] using
        FiniteField.mem_additiveRadical.mp hu y
    rw [hgeval (y + u), hgeval y, hgeval u, ← mul_add, ← hf_add] at h1
    have h2 := hf_perm.1 (mul_left_cancel₀ hα h1)
    rw [← mul_add] at h2
    exact mul_left_cancel₀ hβ h2
  have hpow_add : ∀ a b : E, (a + b) ^ e = a ^ e + b ^ e := fun a b ↦ by
    by_cases hb : b = 0
    · subst hb; rw [add_zero, zero_pow (by omega), add_zero]
    · have h1 := hpow_u ((u / b) * a)
      have hscale : a + b = (b / u) * ((u / b) * a + u) := by
        field_simp [hb, hu0]
      calc (a + b) ^ e = (b / u) ^ e * ((u / b) * a + u) ^ e := by rw [hscale, mul_pow]
        _ = (b / u) ^ e * (((u / b) * a) ^ e + u ^ e) := by rw [h1]
        _ = ((b / u) * ((u / b) * a)) ^ e + ((b / u) * u) ^ e := by
            rw [mul_add, ← mul_pow, ← mul_pow]
        _ = a ^ e + b ^ e := by
            congr 1 <;> [congr 1; congr 1] <;> field_simp [hb, hu0]
  ext v
  simp only [Set.mem_univ, iff_true, FiniteField.mem_additiveRadical]
  intro y
  rw [hgeval (v + y), hgeval v, hgeval y, hpow_add v y, mul_add, hf_add, mul_add]

/-- When $(p^m - 1) \mid (s - 1)$ with $0 < s$ and $L_t$ is $(p^m)$-linearized,
$L_t + \mathrm{Tr}_m^{3m}(X)^s$ is additive on `GaloisField p (3 * m)`. -/
theorem eval_cubicTrace_add_of_dvd {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    (hdvd : (p ^ m - 1) ∣ (s - 1)) {L_t : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) (x y : GaloisField p (3 * m)) :
    (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s).eval (x + y) =
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s).eval x +
        (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s).eval y := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  have hrc : ringChar E = p := by rw [← Algebra.ringChar_eq (ZMod p) E, ZMod.ringChar_zmod_n]
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  let _ : Fintype F := Fintype.ofFinite F
  have hpowF : ∀ z : F, z ^ s = z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [zero_pow hs.ne']
    · obtain ⟨k, hk⟩ := hdvd
      have hs_eq : s = (p ^ m - 1) * k + 1 := by omega
      have hz1 : z ^ (p ^ m - 1) = 1 := by
        rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one z hz
      rw [hs_eq, pow_add, pow_mul, hz1, one_pow, one_mul, pow_one]
  have hTr_pow : ∀ z : E, (Tr.eval z) ^ s = Tr.eval z := fun z ↦ by
    rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) z,
      ← map_pow (algebraMap F E), hpowF]
  have hLt_add : L_t.eval (x + y) = L_t.eval x + L_t.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (hrc.symm ▸ isQLinearized_of_isQLinearized_pow hLt) x y
  have hTr_add : Tr.eval (x + y) = Tr.eval x + Tr.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (hrc.symm ▸ isQLinearized_prime_relTracePoly E p m (3 * m)) x y
  change (L_t + Tr ^ s).eval (x + y) = (L_t + Tr ^ s).eval x + (L_t + Tr ^ s).eval y
  rw [eval_add, eval_add, eval_add, eval_pow, eval_pow, eval_pow, hTr_pow, hTr_pow, hTr_pow,
    hLt_add, hTr_add]
  ring

end SharedQMHelpers

end Papers.arxiv_2407_12688
