module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "Markoff $m$-triples with $k$-Fibonacci components",
   arXiv:2409.13885 (v1), https://arxiv.org/abs/2409.13885v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13885.MinimalBounds
public import Papers.arxiv_2409_13885.NonMinimal

/-!
# Uniqueness and Exceptional Pairs of Minimal Markoff $m$-Triples

This file formalizes Lemmas `\ref{lemma:c=c'}`, `\ref{lemma:aa'b'b}`, `\ref{lemma:a+b=a'+b'}`,
`\ref{lemma:identityF3}`, and Theorem `\ref{th2}` of `arXiv:2409.13885v1`, together with
intended-domain non-vacuity witnesses and executable Lean counterexamples for the three source
errata documented in `README.md#formalization-notes`.

## Main declarations

* `third_index_eq_of_same_markoffIndex`: Lemma `\ref{lemma:c=c'}` ($c = c'$ for two ordered
  minimal Markoff $m$-triples with $k$-Fibonacci components).
* `index_order_of_distinct_same_third`: Lemma `\ref{lemma:aa'b'b}` ($a < a' \le b' < b$).
* `sum_indices_eq_of_same_third`: Lemma `\ref{lemma:a+b=a'+b'}` ($a + b = a' + b'$).
* `markoffIndex_three_parity_symmetry`: Lemma `\ref{lemma:identityF3}`
  ($m_3(a, b, a+b) = m_3(a+1, b-1, a+b)$ for $a$ odd, $b$ even, $b \ge a + 3$).
* `minimal_kFib_markoffTriple_uniqueness`: Theorem `\ref{th2}` (uniqueness of minimal Markoff
  $m$-triples with $k$-Fibonacci components outside the infinite $k = 3$ parity family).
* `nonMinimal_pell_branch_witness`, `minimal_kThree_exceptional_pair_witness`: non-vacuity
  witnesses on genuine minimal and non-minimal Markoff $m$-triples.
* `erratum_constLThreePrinted_lt_inv_alpha_sq`, `erratum_minimal_bound_counterexample`,
  `erratum_kThree_b_four_counterexample`: counterexamples for the three errata.

## Source correspondence

* `main.tex`:
  * `\label{lemma:c=c'}` (`third_index_eq_of_same_markoffIndex`)
  * `\label{lemma:aa'b'b}` (`index_order_of_distinct_same_third`)
  * `\label{lemma:a+b=a'+b'}` (`sum_indices_eq_of_same_third`)
  * `\label{lemma:identityF3}` (`markoffIndex_three_parity_symmetry`)
  * `\label{th2}` (`minimal_kFib_markoffTriple_uniqueness`)

## Formalization Notes

* See `README.md#formalization-notes` and the three counterexample theorems at the end of
  this file.
-/

@[expose] public section

namespace Papers.arxiv_2409_13885

/-! ### Lemma 4.4 -/

/-- Upper bound `\eqref{eq:minimal2}`: for $k \ge 2$ and $c \ge 2$,
$m_k(1, 1, c) < \alpha_k^{2c} / D_k^2$. -/
private lemma markoffIndex_one_one_lt {k c : ℕ} (hk : 2 ≤ k) (hc : 2 ≤ c) :
    (markoffIndex k 1 1 c : ℝ) < binetAlpha k ^ (2 * c) / binetDisc k ^ 2 := by
  set A := binetAlpha k
  set D := binetDisc k
  have hDpos : 0 < D := binetDisc_pos k
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hDpos
  rw [lt_div_iff₀ hD2, markoffIndex_eq, kFib_one]
  push_cast
  have hsq : (kFib k c : ℝ) ^ 2 * D ^ 2 = (D * (kFib k c : ℝ)) ^ 2 := by ring
  have hbinet : (D * (kFib k c : ℝ)) ^ 2 =
      A ^ (2 * c) + A ^ (-2 * (c : ℤ)) - 2 * (-1 : ℝ) ^ c := by
    rw [binetDisc_mul_kFib, binetBeta_eq_neg_inv]
    have hb : (-(A⁻¹)) ^ c = (-1 : ℝ) ^ c * A ^ (- (c : ℤ)) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← zpow_neg_one]
      congr 1
      rw [← zpow_natCast, ← zpow_mul]
      congr 1; ring
    rw [hb]
    have h1 : (A ^ c - (-1 : ℝ) ^ c * A ^ (- (c : ℤ))) ^ 2 =
        (A ^ c) ^ 2 + ((-1 : ℝ) ^ c) ^ 2 * (A ^ (- (c : ℤ))) ^ 2 -
          2 * (-1 : ℝ) ^ c * (A ^ c * A ^ (- (c : ℤ))) := by ring
    have h2 : (A ^ c) ^ 2 = A ^ (2 * c) := by rw [← pow_mul]; congr 1; omega
    have h3 : ((-1 : ℝ) ^ c) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : (A ^ (- (c : ℤ))) ^ 2 = A ^ (-2 * (c : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    have h5 : A ^ c * A ^ (- (c : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (binetAlpha_pos k).ne']; simp
    rw [h1, h2, h3, h4, h5]
    ring
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hAinv_lt : A ^ (-2 * (c : ℤ)) < 1 := zpow_lt_one_of_neg₀ hA1 (by omega)
  have hneg1 : -2 * (-1 : ℝ) ^ c ≤ 2 := by
    rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [Even.neg_one_pow ⟨m, rfl⟩]; norm_num
    · rw [Odd.neg_one_pow ⟨m, rfl⟩]; norm_num
  have hFc_ge2 : (2 : ℝ) ≤ (kFib k c : ℝ) := by
    have h2 : kFib k 2 ≤ kFib k c := kFib_mono (by omega) hc
    rw [kFib_two] at h2
    exact_mod_cast le_trans hk h2
  have hD2_ge8 : (8 : ℝ) ≤ D ^ 2 := by
    rw [show D ^ 2 = binetDisc k ^ 2 from rfl, binetDisc_sq]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    nlinarith
  have hlin : (2 + (kFib k c : ℝ) ^ 2 - 3 * (kFib k c : ℝ)) * D ^ 2 =
      (kFib k c : ℝ) ^ 2 * D ^ 2 + (2 - 3 * (kFib k c : ℝ)) * D ^ 2 := by ring
  rw [hlin, hsq, hbinet]
  nlinarith

/-- Lower bound `\eqref{eq:minimal1}`: for $k \ge 2$, $c \ge 3$, $1 \le a \le b \le c$,
$3 F_k(a) F_k(b) \le F_k(c)$, and $(k, a, b, c) \ne (2, 2, 2, 4)$, we have
$\alpha_k^{2(c - 1)} / D_k^2 < m_k(a, b, c)$. -/
private lemma markoffIndex_gt_alpha_pow_sub_one {k a b c : ℕ} (hk : 2 ≤ k) (hc : 3 ≤ c)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hmin : 3 * kFib k a * kFib k b ≤ kFib k c)
    (hne : ¬ (k = 2 ∧ a = 2 ∧ b = 2 ∧ c = 4)) :
    binetAlpha k ^ (2 * (c - 1)) / binetDisc k ^ 2 < (markoffIndex k a b c : ℝ) := by
  set A := binetAlpha k
  set D := binetDisc k
  have hApos : 0 < A := binetAlpha_pos k
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos (binetDisc_pos k)
  have hL := constL_gt_inv_alpha_sq hk
  have hAc_pos : 0 < A ^ (2 * c) := pow_pos hApos _
  have hpow_eq : A ^ (-2 : ℤ) * A ^ (2 * c) = A ^ (2 * (c - 1)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hApos.ne']
    congr 1; omega
  have h1 : A ^ (2 * (c - 1)) / D ^ 2 < constL k * A ^ (2 * c) / D ^ 2 := by
    rw [← hpow_eq]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hL hAc_pos) hD2
  have hbound := (markoffIndex_minimal_bounds hk hc ha1 hab hbc hmin).2 hne
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp only [↓reduceIte] at hbound
    have hiff := (pell_ge_three_mul_iff (a := a) (b := b) (c := c)
      ha1 (by omega) (by omega)).mp hmin
    have hc_ge : a + b + 1 ≤ c := by
      rcases hiff with h | ⟨rfl, rfl, rfl⟩
      · exact h
      · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
    have hkar := karamata_bound_two (a := a) (b := c - a - 1) ha1 (by omega)
    have hceq : a + (c - a - 1) + 1 = c := by omega
    rw [hceq] at hkar
    have hboundR : (markoffIndex 2 a (c - a - 1) c : ℝ) ≤ (markoffIndex 2 a b c : ℝ) :=
      Int.cast_le.mpr hbound
    linarith
  · have hne2 : k ≠ 2 := by omega
    simp only [hne2, ↓reduceIte, Nat.sub_zero] at hbound
    have hc_ge : a + b ≤ c :=
      (kFib_ge_three_mul_iff (k := k) (a := a) (b := b) (c := c)
        hk3 ha1 (by omega)).mp hmin
    have hkar := karamata_bound_ge_three (k := k) (a := a) (b := c - a) hk3 ha1 (by omega)
    have hceq : a + (c - a) = c := by omega
    rw [hceq] at hkar
    have hboundR : (markoffIndex k a (c - a) c : ℝ) ≤ (markoffIndex k a b c : ℝ) :=
      Int.cast_le.mpr hbound
    linarith

/-- **Lemma `\ref{lemma:c=c'}`**: if $(F_k(a), F_k(b), F_k(c))$ and
$(F_k(a'), F_k(b'), F_k(c'))$ are two ordered minimal Markoff $m$-triples with $c' \le c$,
then $c = c'$. -/
theorem third_index_eq_of_same_markoffIndex {k m a b c a' b' c' : ℕ} (hk : 2 ≤ k)
    (hmin1 : IsMinimalMarkoffTriple m ![kFib k a, kFib k b, kFib k c])
    (hmin2 : IsMinimalMarkoffTriple m ![kFib k a', kFib k b', kFib k c'])
    (hcc' : c' ≤ c) :
    c = c' := by
  obtain ⟨hord1, hle1⟩ := hmin1
  obtain ⟨hord2, hle2⟩ := hmin2
  obtain ⟨hm, ha, hab, hbc, hform1⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord1
  obtain ⟨_, ha', ha'b', hb'c', hform2⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord2
  change 3 * kFib k a * kFib k b ≤ kFib k c at hle1
  change 3 * kFib k a' * kFib k b' ≤ kFib k c' at hle2
  have hc'2 : 2 ≤ c' := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hiff := (pell_ge_three_mul_iff (a := a') (b := b') (c := c')
        ha' (by omega) (by omega)).mp hle2
      rcases hiff with h | ⟨_, _, rfl⟩ <;> omega
    · have hiff := (kFib_ge_three_mul_iff (k := k) (a := a') (b := b') (c := c')
        hk3 ha' (by omega)).mp hle2
      omega
  by_contra hne_cc'
  have hlt_cc' : c' < c := lt_of_le_of_ne hcc' (Ne.symm hne_cc')
  have hc3 : 3 ≤ c := by omega
  by_cases hspor : k = 2 ∧ a = 2 ∧ b = 2 ∧ c = 4
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hspor
    have hm8 : m = 8 := by
      have hev : markoffIndex 2 2 2 4 = 8 := by rw [markoffIndex_eq]; decide
      omega
    have hc'3 : 3 ≤ c' := by
      have hiff := (pell_ge_three_mul_iff (a := a') (b := b') (c := c')
        ha' (by omega) (by omega)).mp hle2
      rcases hiff with h | ⟨_, _, rfl⟩ <;> omega
    have hc'eq : c' = 3 := by omega
    subst hc'eq
    have hiff := (pell_ge_three_mul_iff (a := a') (b := b') (c := 3)
      ha' (by omega) (by omega)).mp hle2
    have ha'1 : a' = 1 := by rcases hiff with h | ⟨_, _, h⟩ <;> omega
    have hb'1 : b' = 1 := by rcases hiff with h | ⟨_, _, h⟩ <;> omega
    subst ha'1 hb'1
    have hev : markoffIndex 2 1 1 3 = 12 := by rw [markoffIndex_eq]; decide
    omega
  · have hlo := markoffIndex_gt_alpha_pow_sub_one hk hc3 ha hab hbc hle1 hspor
    have hhi_le : markoffIndex k a' b' c' ≤ markoffIndex k 1 1 c' := by
      rcases eq_or_lt_of_le hc'2 with rfl | hc'3
      · rcases eq_or_lt_of_le hk with rfl | hk3
        · exfalso
          have ha'1 : 1 ≤ kFib 2 a' := one_le_kFib (k := 2) (by omega) ha'
          have hb'1 : 1 ≤ kFib 2 b' := one_le_kFib (k := 2) (by omega) (by omega)
          have h1 : 3 ≤ 3 * kFib 2 a' * kFib 2 b' := by nlinarith
          rw [kFib_two] at hle2
          omega
        · have hsum2 : a' + b' ≤ 2 :=
            (kFib_ge_three_mul_iff (k := k) (a := a') (b := b') (c := 2)
              (by omega) ha' (by omega)).mp hle2
          have ha'1 : a' = 1 := by linarith
          have hb'1 : b' = 1 := by linarith
          subst ha'1 hb'1
          exact le_rfl
      · exact (markoffIndex_minimal_bounds hk hc'3 ha' ha'b' hb'c' hle2).1
    have hhi := markoffIndex_one_one_lt hk hc'2
    have hm_eq : (markoffIndex k a b c : ℝ) = (markoffIndex k a' b' c' : ℝ) := by
      exact_mod_cast hform1.trans hform2.symm
    have hhi_leR : (markoffIndex k a' b' c' : ℝ) ≤ (markoffIndex k 1 1 c' : ℝ) :=
      Int.cast_le.mpr hhi_le
    have hD2 : 0 < binetDisc k ^ 2 := sq_pos_of_pos (binetDisc_pos k)
    have hpow_lt : binetAlpha k ^ (2 * (c - 1)) < binetAlpha k ^ (2 * c') := by
      have hdiv : binetAlpha k ^ (2 * (c - 1)) / binetDisc k ^ 2 <
          binetAlpha k ^ (2 * c') / binetDisc k ^ 2 := by linarith
      exact (div_lt_div_iff_of_pos_right hD2).mp hdiv
    have hA1 : 1 < binetAlpha k := one_lt_binetAlpha (by omega)
    have hexp_lt : 2 * (c - 1) < 2 * c' := (pow_lt_pow_iff_right₀ hA1).mp hpow_lt
    omega

/-! ### Lemmas 4.5 and 4.6 (`\label{lemma:aa'b'b}` and `\label{lemma:a+b=a'+b'}`) -/

/-- **Lemma `\ref{lemma:aa'b'b}`**: let $(F_k(a), F_k(b), F_k(c))$ and
$(F_k(a'), F_k(b'), F_k(c))$ be two distinct ordered minimal Markoff $m$-triples with the
same third element. If $a \le a'$, then $a < a' \le b' < b$. -/
theorem index_order_of_distinct_same_third {k m a b a' b' c : ℕ} (hk : 2 ≤ k)
    (hmin1 : IsMinimalMarkoffTriple m ![kFib k a, kFib k b, kFib k c])
    (hmin2 : IsMinimalMarkoffTriple m ![kFib k a', kFib k b', kFib k c])
    (hne : (a, b) ≠ (a', b')) (haa' : a ≤ a') :
    a < a' ∧ a' ≤ b' ∧ b' < b := by
  obtain ⟨hord1, hle1⟩ := hmin1
  obtain ⟨hord2, hle2⟩ := hmin2
  obtain ⟨_, ha, hab, hbc, hform1⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord1
  obtain ⟨_, ha', ha'b', hb'c, hform2⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord2
  change 3 * kFib k a * kFib k b ≤ kFib k c at hle1
  change 3 * kFib k a' * kFib k b' ≤ kFib k c at hle2
  have hc3 : 3 ≤ c := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hiff := (pell_ge_three_mul_iff (a := a) (b := b) (c := c)
        ha (by omega) (by omega)).mp hle1
      rcases hiff with h | ⟨_, _, rfl⟩ <;> omega
    · by_contra hlt
      have hc2 : c = 2 := by
        have h2 := (kFib_ge_three_mul_iff (k := k) (a := a) (b := b) (c := c)
          hk3 ha (by omega)).mp hle1
        omega
      subst hc2
      have hsum2 : a + b ≤ 2 :=
        (kFib_ge_three_mul_iff (k := k) (a := a) (b := b) (c := 2)
          hk3 ha (by omega)).mp hle1
      have hsum2' : a' + b' ≤ 2 :=
        (kFib_ge_three_mul_iff (k := k) (a := a') (b := b') (c := 2)
          hk3 ha' (by omega)).mp hle2
      have ha1 : a = 1 := by linarith
      have hb1 : b = 1 := by linarith
      have ha'1 : a' = 1 := by linarith
      have hb'1 : b' = 1 := by linarith
      exact hne (by subst ha1 hb1 ha'1 hb'1; rfl)
  have hm_eq : markoffIndex k a b c = markoffIndex k a' b' c := hform1.trans hform2.symm
  have ha_lt : a < a' := by
    by_contra hge
    have ha_eq : a = a' := by omega
    subst ha_eq
    rcases le_total b b' with hbb' | hb'b
    · obtain ⟨_, hb_eq⟩ := (markoffIndex_eq_iff_of_le hk hc3 ha (le_refl a)
        (le_trans hab hbc) (by omega) hbb' hb'c).mp hm_eq
      exact hne (by subst hb_eq; rfl)
    · obtain ⟨_, hb_eq⟩ := (markoffIndex_eq_iff_of_le hk hc3 ha (le_refl a)
        (le_trans hab hbc) (by omega) hb'b hbc).mp hm_eq.symm
      exact hne (by subst hb_eq; rfl)
  have hb'_lt : b' < b := by
    by_contra hle
    have hbb' : b ≤ b' := by omega
    obtain ⟨ha_eq, _⟩ := (markoffIndex_eq_iff_of_le hk hc3 ha haa' (le_trans ha'b' hb'c)
      (by omega) hbb' hb'c).mp hm_eq
    omega
  exact ⟨ha_lt, ha'b', hb'_lt⟩

/-- Binet product lower bound $(A^x - A^{-x})(A^y - A^{-y}) \le D_k^2 F_k(x) F_k(y)$ for
$x, y \ge 1$. -/
private lemma binet_prod_lower {k x y : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ((binetAlpha k) ^ (x : ℤ) - (binetAlpha k) ^ (- (x : ℤ))) *
      ((binetAlpha k) ^ (y : ℤ) - (binetAlpha k) ^ (- (y : ℤ))) ≤
      binetDisc k ^ 2 * (kFib k x : ℝ) * (kFib k y : ℝ) := by
  set A := binetAlpha k
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hmul : binetDisc k ^ 2 * (kFib k x : ℝ) * (kFib k y : ℝ) =
      (binetDisc k * (kFib k x : ℝ)) * (binetDisc k * (kFib k y : ℝ)) := by ring
  rw [hmul, binetDisc_mul_kFib, binetDisc_mul_kFib]
  have hle1 : A ^ (x : ℤ) - A ^ (- (x : ℤ)) ≤ binetAlpha k ^ x - binetBeta k ^ x := by
    have hb : binetBeta k ^ x = (-1 : ℝ) ^ x * A ^ (- (x : ℤ)) := by
      rw [binetBeta_eq_neg_inv, neg_eq_neg_one_mul, mul_pow, ← zpow_neg_one]
      congr 1; rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [hb, zpow_natCast]
    have hpow : (-1 : ℝ) ^ x ≤ 1 := by
      rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [Even.neg_one_pow ⟨m, rfl⟩]
      · rw [Odd.neg_one_pow ⟨m, rfl⟩]; norm_num
    have hinv : 0 < A ^ (- (x : ℤ)) := zpow_pos (binetAlpha_pos k) _
    nlinarith
  have hle2 : A ^ (y : ℤ) - A ^ (- (y : ℤ)) ≤ binetAlpha k ^ y - binetBeta k ^ y := by
    have hb : binetBeta k ^ y = (-1 : ℝ) ^ y * A ^ (- (y : ℤ)) := by
      rw [binetBeta_eq_neg_inv, neg_eq_neg_one_mul, mul_pow, ← zpow_neg_one]
      congr 1; rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [hb, zpow_natCast]
    have hpow : (-1 : ℝ) ^ y ≤ 1 := by
      rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [Even.neg_one_pow ⟨m, rfl⟩]
      · rw [Odd.neg_one_pow ⟨m, rfl⟩]; norm_num
    have hinv : 0 < A ^ (- (y : ℤ)) := zpow_pos (binetAlpha_pos k) _
    nlinarith
  have hpos1 : 0 ≤ A ^ (x : ℤ) - A ^ (- (x : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_right₀ hA1.le (by omega))
  have hpos2 : 0 ≤ A ^ (y : ℤ) - A ^ (- (y : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_right₀ hA1.le (by omega))
  exact mul_le_mul hle1 hle2 hpos2 (le_trans hpos1 hle1)

/-- Binet product upper bound $D_k^2 F_k(x) F_k(y) \le (A^x + A^{-x})(A^y + A^{-y})$. -/
private lemma binet_prod_upper {k : ℕ} (hk : 1 ≤ k) (x y : ℕ) :
    binetDisc k ^ 2 * (kFib k x : ℝ) * (kFib k y : ℝ) ≤
      ((binetAlpha k) ^ (x : ℤ) + (binetAlpha k) ^ (- (x : ℤ))) *
        ((binetAlpha k) ^ (y : ℤ) + (binetAlpha k) ^ (- (y : ℤ))) := by
  have hmul : binetDisc k ^ 2 * (kFib k x : ℝ) * (kFib k y : ℝ) =
      (binetDisc k * (kFib k x : ℝ)) * (binetDisc k * (kFib k y : ℝ)) := by ring
  rw [hmul, binetDisc_mul_kFib, binetDisc_mul_kFib]
  obtain ⟨hx0, hx⟩ := binet_sub_nonneg_and_le hk x
  obtain ⟨hy0, hy⟩ := binet_sub_nonneg_and_le hk y
  exact mul_le_mul hx hy hy0 (le_trans hx0 hx)

/-- Monotonicity of $\alpha_k$ in $k$: for $2 \le k$, $\alpha_2 \le \alpha_k$. -/
private lemma binetAlpha_two_le {k : ℕ} (hk : 2 ≤ k) : binetAlpha 2 ≤ binetAlpha k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hd : binetDisc 2 ≤ binetDisc k := by
    rw [binetDisc_def, binetDisc_def]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    nlinarith
  rw [binetAlpha_def, binetAlpha_def]
  linarith

/-- Uniform bounds on negative powers of $\alpha_k$ for $k \ge 2$:
$\alpha_k > 2.41$ and $\alpha_k^{-1} < 0.415$. -/
private lemma binetAlpha_ge_two_enclosure {k : ℕ} (hk : 2 ≤ k) :
    (2.41 : ℝ) < binetAlpha k ∧ (binetAlpha k)⁻¹ < 0.415 := by
  obtain ⟨_, _, ha2_lo, _, _, hinv2_hi⟩ := binet_two_bounds
  have hle := binetAlpha_two_le hk
  have ha_lo : (2.41 : ℝ) < binetAlpha k := lt_of_lt_of_le ha2_lo hle
  have hinv_le : (binetAlpha k)⁻¹ ≤ (binetAlpha 2)⁻¹ :=
    inv_anti₀ (binetAlpha_pos 2) hle
  exact ⟨ha_lo, lt_of_le_of_lt hinv_le hinv2_hi⟩

/-- Helper for Lemma `\ref{lemma:a+b=a'+b'}`: if $1 \le a < a' \le b' < b$, $k \ge 2$, and
$a + b < a' + b'$, then $F_k(a) F_k(b) < F_k(a') F_k(b')$. -/
private lemma prod_lt_of_sum_gt {k a b a' b' : ℕ} (hk : 2 ≤ k)
    (ha1 : 1 ≤ a) (ha_lt : a < a') (ha'b' : a' ≤ b') (hb'_lt : b' < b)
    (hlt_sum : a + b < a' + b') :
    (kFib k a : ℤ) * (kFib k b : ℤ) < (kFib k a' : ℤ) * (kFib k b' : ℤ) := by
  set A := binetAlpha k
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hA0 : A ≠ 0 := (binetAlpha_pos k).ne'
  have hD2 : 0 < binetDisc k ^ 2 := sq_pos_of_pos (binetDisc_pos k)
  obtain ⟨hA_lo, hAinv_hi⟩ := binetAlpha_ge_two_enclosure hk
  have hAinv_pos : 0 < A⁻¹ := inv_pos.mpr (binetAlpha_pos k)
  have hi2 : A⁻¹ ^ 2 < 0.173 := by nlinarith
  have hi4 : A⁻¹ ^ 4 < 0.03 := by nlinarith
  have hi6 : A⁻¹ ^ 6 < 0.0055 := by nlinarith
  have hi8 : A⁻¹ ^ 8 < 0.001 := by nlinarith
  set s := a + b
  set r := a' + b' - s
  have hs_pos : 0 < A ^ (s : ℤ) := zpow_pos (binetAlpha_pos k) _
  have hlow := binet_prod_lower hk (x := a') (y := b') (by omega) (by omega)
  have hupp := binet_prod_upper (by omega : 1 ≤ k) a b
  have hnum_exp :
      (A ^ (a' : ℤ) - A ^ (- (a' : ℤ))) * (A ^ (b' : ℤ) - A ^ (- (b' : ℤ))) =
      A ^ (s : ℤ) * (A ^ (r : ℤ) *
        (1 - A ^ (-2 * (a' : ℤ)) - A ^ (-2 * (b' : ℤ)) +
          A ^ (-2 * (s : ℤ) - 2 * (r : ℤ)))) := by
    have e1 : (s : ℤ) + (r : ℤ) = (a' : ℤ) + (b' : ℤ) := by simp [s, r]; omega
    have e2 : (s : ℤ) + (r : ℤ) + -2 * (a' : ℤ) = (b' : ℤ) + - (a' : ℤ) := by omega
    have e3 : (s : ℤ) + (r : ℤ) + -2 * (b' : ℤ) = (a' : ℤ) + - (b' : ℤ) := by omega
    have e4 : (s : ℤ) + (r : ℤ) + (-2 * (s : ℤ) - 2 * (r : ℤ)) =
        - (a' : ℤ) + - (b' : ℤ) := by omega
    calc
      (A ^ (a' : ℤ) - A ^ (- (a' : ℤ))) * (A ^ (b' : ℤ) - A ^ (- (b' : ℤ)))
        = A ^ ((a' : ℤ) + (b' : ℤ)) - A ^ ((b' : ℤ) + - (a' : ℤ)) -
            A ^ ((a' : ℤ) + - (b' : ℤ)) + A ^ (- (a' : ℤ) + - (b' : ℤ)) := by
          simp only [zpow_add₀ hA0]; ring
      _ = A ^ ((s : ℤ) + (r : ℤ)) - A ^ ((s : ℤ) + (r : ℤ) + -2 * (a' : ℤ)) -
            A ^ ((s : ℤ) + (r : ℤ) + -2 * (b' : ℤ)) +
            A ^ ((s : ℤ) + (r : ℤ) + (-2 * (s : ℤ) - 2 * (r : ℤ))) := by
          rw [e4, e3, e2, e1]
      _ = _ := by
          simp only [zpow_add₀ hA0]; ring
  have hden_exp :
      (A ^ (a : ℤ) + A ^ (- (a : ℤ))) * (A ^ (b : ℤ) + A ^ (- (b : ℤ))) =
      A ^ (s : ℤ) * (1 + A ^ (-2 * (a : ℤ)) + A ^ (-2 * (b : ℤ)) + A ^ (-2 * (s : ℤ))) := by
    have e1 : (s : ℤ) = (a : ℤ) + (b : ℤ) := by simp [s]
    have e2 : (s : ℤ) + -2 * (a : ℤ) = (b : ℤ) + - (a : ℤ) := by omega
    have e3 : (s : ℤ) + -2 * (b : ℤ) = (a : ℤ) + - (b : ℤ) := by omega
    have e4 : (s : ℤ) + -2 * (s : ℤ) = - (a : ℤ) + - (b : ℤ) := by omega
    calc
      (A ^ (a : ℤ) + A ^ (- (a : ℤ))) * (A ^ (b : ℤ) + A ^ (- (b : ℤ)))
        = A ^ ((a : ℤ) + (b : ℤ)) + A ^ ((b : ℤ) + - (a : ℤ)) +
            A ^ ((a : ℤ) + - (b : ℤ)) + A ^ (- (a : ℤ) + - (b : ℤ)) := by
          simp only [zpow_add₀ hA0]; ring
      _ = A ^ (s : ℤ) + A ^ ((s : ℤ) + -2 * (a : ℤ)) +
            A ^ ((s : ℤ) + -2 * (b : ℤ)) + A ^ ((s : ℤ) + -2 * (s : ℤ)) := by
          rw [e4, e3, e2, e1]
      _ = _ := by
          simp only [zpow_add₀ hA0]; ring
  have ha'4 : A ^ (-2 * (a' : ℤ)) ≤ A⁻¹ ^ 4 := by
    have : A⁻¹ ^ 4 = A ^ (-4 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hb'4 : A ^ (-2 * (b' : ℤ)) ≤ A⁻¹ ^ 4 := by
    have : A⁻¹ ^ 4 = A ^ (-4 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hr_ge : A ≤ A ^ (r : ℤ) := by
    have hr1 : 1 ≤ r := by simp only [r, s]; omega
    have hr1Z : (1 : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr hr1
    conv_lhs => rw [← zpow_one A]
    exact zpow_le_zpow_right₀ hA1.le hr1Z
  have hsr_pos : 0 < A ^ (-2 * (s : ℤ) - 2 * (r : ℤ)) := zpow_pos (binetAlpha_pos k) _
  have ha2 : A ^ (-2 * (a : ℤ)) ≤ A⁻¹ ^ 2 := by
    have : A⁻¹ ^ 2 = A ^ (-2 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hb6 : A ^ (-2 * (b : ℤ)) ≤ A⁻¹ ^ 6 := by
    have : A⁻¹ ^ 6 = A ^ (-6 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hs8 : A ^ (-2 * (s : ℤ)) ≤ A⁻¹ ^ 8 := by
    have : A⁻¹ ^ 8 = A ^ (-8 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by simp only [s]; omega)
  have hnum_gt : (2.26 : ℝ) < A ^ (r : ℤ) *
      (1 - A ^ (-2 * (a' : ℤ)) - A ^ (-2 * (b' : ℤ)) +
        A ^ (-2 * (s : ℤ) - 2 * (r : ℤ))) := by
    have hbr : (0.94 : ℝ) < 1 - A ^ (-2 * (a' : ℤ)) - A ^ (-2 * (b' : ℤ)) +
        A ^ (-2 * (s : ℤ) - 2 * (r : ℤ)) := by linarith
    nlinarith
  have hden_lt : 1 + A ^ (-2 * (a : ℤ)) + A ^ (-2 * (b : ℤ)) + A ^ (-2 * (s : ℤ)) < 1.18 := by
    linarith
  have hprod_gt : binetDisc k ^ 2 * (kFib k a : ℝ) * (kFib k b : ℝ) <
      binetDisc k ^ 2 * (kFib k a' : ℝ) * (kFib k b' : ℝ) := by
    rw [hnum_exp] at hlow
    rw [hden_exp] at hupp
    nlinarith
  have hR : (kFib k a : ℝ) * (kFib k b : ℝ) < (kFib k a' : ℝ) * (kFib k b' : ℝ) := by
    nlinarith
  exact_mod_cast hR

/-- Helper for Lemma `\ref{lemma:a+b=a'+b'}`: if $1 \le a < a' \le b'$, $k \ge 2$, and
$a' + b' < a + b$, then $9 F_k(a') F_k(b') < 8 F_k(a) F_k(b)$. -/
private lemma nine_mul_prod_lt_eight_mul_of_sum_lt {k a b a' b' : ℕ} (hk : 2 ≤ k)
    (ha1 : 1 ≤ a) (ha_lt : a < a') (ha'b' : a' ≤ b')
    (hgt_sum : a' + b' < a + b) :
    9 * ((kFib k a' : ℤ) * (kFib k b' : ℤ)) < 8 * ((kFib k a : ℤ) * (kFib k b : ℤ)) := by
  set A := binetAlpha k
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hA0 : A ≠ 0 := (binetAlpha_pos k).ne'
  have hD2 : 0 < binetDisc k ^ 2 := sq_pos_of_pos (binetDisc_pos k)
  obtain ⟨hA_lo, hAinv_hi⟩ := binetAlpha_ge_two_enclosure hk
  have hAinv_pos : 0 < A⁻¹ := inv_pos.mpr (binetAlpha_pos k)
  have hi2 : A⁻¹ ^ 2 < 0.173 := by nlinarith
  have hi4 : A⁻¹ ^ 4 < 0.03 := by nlinarith
  have hi6 : A⁻¹ ^ 6 < 0.0055 := by nlinarith
  have hi8 : A⁻¹ ^ 8 < 0.001 := by nlinarith
  set s := a + b
  set r := s - (a' + b')
  have hs_pos : 0 < A ^ (s : ℤ) := zpow_pos (binetAlpha_pos k) _
  have hupp := binet_prod_upper (by omega : 1 ≤ k) a' b'
  have hlow := binet_prod_lower hk (x := a) (y := b) (by omega) (by omega)
  have hnum_exp :
      (A ^ (a' : ℤ) + A ^ (- (a' : ℤ))) * (A ^ (b' : ℤ) + A ^ (- (b' : ℤ))) =
      A ^ (s : ℤ) * (A ^ (- (r : ℤ)) *
        (1 + A ^ (-2 * (a' : ℤ)) + A ^ (-2 * (b' : ℤ)) +
          A ^ (-2 * (s : ℤ) + 2 * (r : ℤ)))) := by
    have e1 : (s : ℤ) + - (r : ℤ) = (a' : ℤ) + (b' : ℤ) := by simp [s, r]; omega
    have e2 : (s : ℤ) + - (r : ℤ) + -2 * (a' : ℤ) = (b' : ℤ) + - (a' : ℤ) := by omega
    have e3 : (s : ℤ) + - (r : ℤ) + -2 * (b' : ℤ) = (a' : ℤ) + - (b' : ℤ) := by omega
    have e4 : (s : ℤ) + - (r : ℤ) + (-2 * (s : ℤ) + 2 * (r : ℤ)) =
        - (a' : ℤ) + - (b' : ℤ) := by omega
    calc
      (A ^ (a' : ℤ) + A ^ (- (a' : ℤ))) * (A ^ (b' : ℤ) + A ^ (- (b' : ℤ)))
        = A ^ ((a' : ℤ) + (b' : ℤ)) + A ^ ((b' : ℤ) + - (a' : ℤ)) +
            A ^ ((a' : ℤ) + - (b' : ℤ)) + A ^ (- (a' : ℤ) + - (b' : ℤ)) := by
          simp only [zpow_add₀ hA0]; ring
      _ = A ^ ((s : ℤ) + - (r : ℤ)) + A ^ ((s : ℤ) + - (r : ℤ) + -2 * (a' : ℤ)) +
            A ^ ((s : ℤ) + - (r : ℤ) + -2 * (b' : ℤ)) +
            A ^ ((s : ℤ) + - (r : ℤ) + (-2 * (s : ℤ) + 2 * (r : ℤ))) := by
          rw [e4, e3, e2, e1]
      _ = _ := by
          simp only [zpow_add₀ hA0]; ring
  have hden_exp :
      (A ^ (a : ℤ) - A ^ (- (a : ℤ))) * (A ^ (b : ℤ) - A ^ (- (b : ℤ))) =
      A ^ (s : ℤ) * (1 - A ^ (-2 * (a : ℤ)) - A ^ (-2 * (b : ℤ)) + A ^ (-2 * (s : ℤ))) := by
    have e1 : (s : ℤ) = (a : ℤ) + (b : ℤ) := by simp [s]
    have e2 : (s : ℤ) + -2 * (a : ℤ) = (b : ℤ) + - (a : ℤ) := by omega
    have e3 : (s : ℤ) + -2 * (b : ℤ) = (a : ℤ) + - (b : ℤ) := by omega
    have e4 : (s : ℤ) + -2 * (s : ℤ) = - (a : ℤ) + - (b : ℤ) := by omega
    calc
      (A ^ (a : ℤ) - A ^ (- (a : ℤ))) * (A ^ (b : ℤ) - A ^ (- (b : ℤ)))
        = A ^ ((a : ℤ) + (b : ℤ)) - A ^ ((b : ℤ) + - (a : ℤ)) -
            A ^ ((a : ℤ) + - (b : ℤ)) + A ^ (- (a : ℤ) + - (b : ℤ)) := by
          simp only [zpow_add₀ hA0]; ring
      _ = A ^ (s : ℤ) - A ^ ((s : ℤ) + -2 * (a : ℤ)) -
            A ^ ((s : ℤ) + -2 * (b : ℤ)) + A ^ ((s : ℤ) + -2 * (s : ℤ)) := by
          rw [e4, e3, e2, e1]
      _ = _ := by
          simp only [zpow_add₀ hA0]; ring
  have ha'4 : A ^ (-2 * (a' : ℤ)) ≤ A⁻¹ ^ 4 := by
    have : A⁻¹ ^ 4 = A ^ (-4 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hb'4 : A ^ (-2 * (b' : ℤ)) ≤ A⁻¹ ^ 4 := by
    have : A⁻¹ ^ 4 = A ^ (-4 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hsr8 : A ^ (-2 * (s : ℤ) + 2 * (r : ℤ)) ≤ A⁻¹ ^ 8 := by
    have hsr4 : r + 4 ≤ s := by simp only [r, s]; omega
    have hsr4Z : (r : ℤ) + 4 ≤ (s : ℤ) := by exact_mod_cast hsr4
    have : A⁻¹ ^ 8 = A ^ (-8 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by linarith)
  have hr_le : A ^ (- (r : ℤ)) ≤ A⁻¹ := by
    have hr1 : 1 ≤ r := by simp only [r, s]; omega
    have hr1Z : (1 : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr hr1
    rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ hA1.le (by linarith)
  have ha2 : A ^ (-2 * (a : ℤ)) ≤ A⁻¹ ^ 2 := by
    have : A⁻¹ ^ 2 = A ^ (-2 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hb6 : A ^ (-2 * (b : ℤ)) ≤ A⁻¹ ^ 6 := by
    have : A⁻¹ ^ 6 = A ^ (-6 : ℤ) := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    rw [this]; exact zpow_le_zpow_right₀ hA1.le (by omega)
  have hs_nonneg : 0 ≤ A ^ (-2 * (s : ℤ)) := zpow_nonneg (binetAlpha_pos k).le _
  have hnum_lt : A ^ (- (r : ℤ)) *
      (1 + A ^ (-2 * (a' : ℤ)) + A ^ (-2 * (b' : ℤ)) +
        A ^ (-2 * (s : ℤ) + 2 * (r : ℤ))) < 0.45 := by
    have hbr : 1 + A ^ (-2 * (a' : ℤ)) + A ^ (-2 * (b' : ℤ)) +
        A ^ (-2 * (s : ℤ) + 2 * (r : ℤ)) < 1.07 := by linarith
    have hbr_pos : 0 ≤ 1 + A ^ (-2 * (a' : ℤ)) + A ^ (-2 * (b' : ℤ)) +
        A ^ (-2 * (s : ℤ) + 2 * (r : ℤ)) := by
      have := zpow_pos (binetAlpha_pos k) (-2 * (a' : ℤ))
      have := zpow_pos (binetAlpha_pos k) (-2 * (b' : ℤ))
      have := zpow_pos (binetAlpha_pos k) (-2 * (s : ℤ) + 2 * (r : ℤ))
      linarith
    nlinarith
  have hden_gt : (0.82 : ℝ) < 1 - A ^ (-2 * (a : ℤ)) - A ^ (-2 * (b : ℤ)) + A ^ (-2 * (s : ℤ)) := by
    linarith
  have hratio : 9 * (binetDisc k ^ 2 * (kFib k a' : ℝ) * (kFib k b' : ℝ)) <
      8 * (binetDisc k ^ 2 * (kFib k a : ℝ) * (kFib k b : ℝ)) := by
    rw [hnum_exp] at hupp
    rw [hden_exp] at hlow
    nlinarith
  have hR : 9 * ((kFib k a' : ℝ) * (kFib k b' : ℝ)) <
      8 * ((kFib k a : ℝ) * (kFib k b : ℝ)) := by nlinarith
  exact_mod_cast hR

/-- Isolated integer inequality for Lemma `\ref{lemma:a+b=a'+b'}` when $a' + b' < a + b$. -/
private lemma sum_lt_contradiction_core {Fa Fb Fc Fa' Fb' : ℤ}
    (hFa : 1 ≤ Fa) (hFb : 1 ≤ Fb) (hFc : 1 ≤ Fc) (hFa_lt : Fa < Fa')
    (hmin : 3 * Fa * Fb ≤ Fc) (hratio : 9 * (Fa' * Fb') < 8 * (Fa * Fb))
    (heq : Fa ^ 2 + Fb ^ 2 - Fa' ^ 2 - Fb' ^ 2 = 3 * Fc * (Fa * Fb - Fa' * Fb')) :
    False := by
  have h1 : Fa * Fb < 9 * (Fa * Fb - Fa' * Fb') := by omega
  have h2 : 3 * Fc * (Fa * Fb) < 9 * (3 * Fc * (Fa * Fb - Fa' * Fb')) := by
    have hm := mul_lt_mul_of_pos_left h1 (show (0 : ℤ) < 3 * Fc by linarith [hFc])
    linarith [show 3 * Fc * (9 * (Fa * Fb - Fa' * Fb')) =
      9 * (3 * Fc * (Fa * Fb - Fa' * Fb')) by ring]
  have h3 : 9 * (Fa ^ 2 * Fb ^ 2) ≤ 3 * Fc * (Fa * Fb) := by
    have hmin' : 3 * (Fa * Fb) ≤ Fc := by linarith
    have hmul : 3 * (Fa * Fb) * (3 * (Fa * Fb)) ≤ Fc * (3 * (Fa * Fb)) :=
      mul_le_mul_of_nonneg_right hmin' (by nlinarith)
    linarith [show 3 * (Fa * Fb) * (3 * (Fa * Fb)) = 9 * (Fa ^ 2 * Fb ^ 2) by ring,
      show Fc * (3 * (Fa * Fb)) = 3 * Fc * (Fa * Fb) by ring]
  have h4 : Fb ^ 2 ≤ Fa ^ 2 * Fb ^ 2 := by
    have : 1 ≤ Fa ^ 2 := by nlinarith
    nlinarith [sq_nonneg Fb]
  have h5 : Fa ^ 2 < Fa' ^ 2 + Fb' ^ 2 := by
    have : Fa ^ 2 < Fa' ^ 2 := by nlinarith
    have : 1 ≤ Fb' ^ 2 := by nlinarith
    linarith
  linarith

/-- **Lemma `\ref{lemma:a+b=a'+b'}`**: let $(F_k(a), F_k(b), F_k(c))$ and
$(F_k(a'), F_k(b'), F_k(c))$ be two ordered minimal Markoff $m$-triples. Then $a + b = a' + b'$. -/
theorem sum_indices_eq_of_same_third {k m a b a' b' c : ℕ} (hk : 2 ≤ k)
    (hmin1 : IsMinimalMarkoffTriple m ![kFib k a, kFib k b, kFib k c])
    (hmin2 : IsMinimalMarkoffTriple m ![kFib k a', kFib k b', kFib k c]) :
    a + b = a' + b' := by
  by_cases heq_pair : (a, b) = (a', b')
  · cases heq_pair; rfl
  · wlog haa' : a ≤ a' generalizing a b a' b'
    · exact (this hmin2 hmin1 (Ne.symm heq_pair) (by omega)).symm
    obtain ⟨ha_lt, ha'b', hb'_lt⟩ :=
      index_order_of_distinct_same_third hk hmin1 hmin2 heq_pair haa'
    obtain ⟨hord1, hmin_c⟩ := hmin1
    obtain ⟨hord2, _⟩ := hmin2
    obtain ⟨_, ha1, _, hbc, hform1⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord1
    obtain ⟨_, _, _, _, hform2⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord2
    change 3 * kFib k a * kFib k b ≤ kFib k c at hmin_c
    have hm_eq : markoffIndex k a b c = markoffIndex k a' b' c := hform1.trans hform2.symm
    rw [markoffIndex_eq, markoffIndex_eq] at hm_eq
    have heq1 : (kFib k a : ℤ) ^ 2 + (kFib k b : ℤ) ^ 2 -
        (kFib k a' : ℤ) ^ 2 - (kFib k b' : ℤ) ^ 2 =
        3 * (kFib k c : ℤ) * ((kFib k a : ℤ) * (kFib k b : ℤ) -
          (kFib k a' : ℤ) * (kFib k b' : ℤ)) := by linarith
    have hb3 : 3 ≤ b := by omega
    have hFb_ge : 2 * kFib k (b - 1) ≤ kFib k b := by
      have h1 := k_mul_kFib_le_succ k (b - 1) (by omega)
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1] at h1
      have h2 := Nat.mul_le_mul_right (kFib k (b - 1)) hk
      omega
    have hFa'_le : kFib k a' ≤ kFib k (b - 1) := kFib_mono (by omega) (by omega)
    have hFb'_le : kFib k b' ≤ kFib k (b - 1) := kFib_mono (by omega) (by omega)
    have hlhs_pos : (0 : ℤ) < (kFib k a : ℤ) ^ 2 + (kFib k b : ℤ) ^ 2 -
        (kFib k a' : ℤ) ^ 2 - (kFib k b' : ℤ) ^ 2 := by
      have hnat : kFib k a' ^ 2 + kFib k b' ^ 2 < kFib k a ^ 2 + kFib k b ^ 2 := by
        have h1a : kFib k a' ^ 2 ≤ kFib k (b - 1) ^ 2 := Nat.pow_le_pow_left hFa'_le 2
        have h1b : kFib k b' ^ 2 ≤ kFib k (b - 1) ^ 2 := Nat.pow_le_pow_left hFb'_le 2
        have h2 : 4 * kFib k (b - 1) ^ 2 ≤ kFib k b ^ 2 := by
          have h := Nat.pow_le_pow_left hFb_ge 2
          linarith [show (2 * kFib k (b - 1)) ^ 2 = 4 * kFib k (b - 1) ^ 2 by ring]
        have h3 : 1 ≤ kFib k a ^ 2 := Nat.pow_le_pow_left (one_le_kFib (by omega) ha1) 2
        have h4 : 1 ≤ kFib k (b - 1) ^ 2 :=
          Nat.pow_le_pow_left (one_le_kFib (by omega) (by omega)) 2
        omega
      have hz : ((kFib k a' ^ 2 + kFib k b' ^ 2 : ℕ) : ℤ) <
          ((kFib k a ^ 2 + kFib k b ^ 2 : ℕ) : ℤ) := Nat.cast_lt.mpr hnat
      push_cast at hz
      linarith
    have hFc_pos : (0 : ℤ) < (kFib k c : ℤ) := by
      exact_mod_cast kFib_pos (by omega) (by omega)
    have hprod_diff_pos : (0 : ℤ) < (kFib k a : ℤ) * (kFib k b : ℤ) -
        (kFib k a' : ℤ) * (kFib k b' : ℤ) := by
      by_contra hle
      have hnonpos : 3 * (kFib k c : ℤ) * ((kFib k a : ℤ) * (kFib k b : ℤ) -
          (kFib k a' : ℤ) * (kFib k b' : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    by_contra hne_sum
    rcases lt_or_gt_of_ne hne_sum with hlt_sum | hgt_sum
    · have hgt := prod_lt_of_sum_gt hk ha1 ha_lt ha'b' hb'_lt hlt_sum
      linarith
    · have hratioZ := nine_mul_prod_lt_eight_mul_of_sum_lt (b := b) hk ha1 ha_lt ha'b' hgt_sum
      exact sum_lt_contradiction_core
        (by exact_mod_cast one_le_kFib (by omega) ha1)
        (by exact_mod_cast one_le_kFib (by omega) (by omega))
        (by exact_mod_cast one_le_kFib (by omega) (by omega))
        (by exact_mod_cast kFib_strictMono hk ha_lt)
        (by exact_mod_cast hmin_c) hratioZ heq1

/-! ### Lemma 4.7 and Theorem 4.8 -/

/-- Exact difference $m_3(a, b, a+b) - m_3(a+1, b-1, a+b)$ for $1 \le a$, $a + 1 \le b$, and
$a$ odd: equals $0$ when $b$ is even, and $2 - 6 F_3(a) F_3(a+1)$ when $b$ is odd. -/
private lemma markoffIndex_three_step_diff {a b : ℕ} (ha : 1 ≤ a) (hba : a + 1 ≤ b)
    (ha_odd : Odd a) :
    markoffIndex 3 a b (a + b) - markoffIndex 3 (a + 1) (b - 1) (a + b) =
      if Even b then 0 else 2 - 6 * (kFib 3 a : ℤ) * (kFib 3 (a + 1) : ℤ) := by
  rw [markoffIndex_eq, markoffIndex_eq]
  have hsim_a := simson_identity 3 (a + 1) (by omega)
  have ha1 : a + 1 + 1 = a + 2 := by omega
  have ha2 : a + 1 - 1 = a := by omega
  rw [ha1, ha2] at hsim_a
  have hrec_a : (kFib 3 (a + 2) : ℤ) = 3 * (kFib 3 (a + 1) : ℤ) + (kFib 3 a : ℤ) := by
    exact_mod_cast kFib_add_two 3 a
  have hpow_a1 : (-1 : ℤ) ^ (a + 1) = 1 := Even.neg_one_pow (ha_odd.add_one)
  have hsq_a : (kFib 3 a : ℤ) ^ 2 - (kFib 3 (a + 1) : ℤ) ^ 2 =
      -3 * (kFib 3 a : ℤ) * (kFib 3 (a + 1) : ℤ) + 1 := by
    rw [hpow_a1, hrec_a] at hsim_a
    linarith
  have hsim_b := simson_identity 3 b (by omega)
  have hb1 : b + 1 = b - 1 + 2 := by omega
  have hb2 : b - 1 + 1 = b := by omega
  have hrec_b : (kFib 3 (b + 1) : ℤ) = 3 * (kFib 3 b : ℤ) + (kFib 3 (b - 1) : ℤ) := by
    have hr := kFib_add_two 3 (b - 1)
    rw [← hb1, hb2] at hr
    exact_mod_cast hr
  have hv1 := vajda_identity 3 (b - 1 - a) a (a + 1)
  have hi1 : b - 1 - a + a = b - 1 := by omega
  have hi2 : b - 1 - a + (a + 1) = b := by omega
  have hi3 : b - 1 - a + a + (a + 1) = a + b := by omega
  rw [hi3, hi1, hi2] at hv1
  have hv2 := vajda_identity 3 a 1 (b - 1 - a)
  have hpow_a : (-1 : ℤ) ^ a = -1 := Odd.neg_one_pow ha_odd
  rw [kFib_one, hpow_a] at hv2
  simp only [Nat.cast_one] at hv2
  have hj1 : a + (b - 1 - a) = b - 1 := by omega
  have hj2 : a + 1 + (b - 1 - a) = b := by omega
  rw [hj2, hj1] at hv2
  split_ifs with hb_even
  · have hpow_b : (-1 : ℤ) ^ b = 1 := Even.neg_one_pow hb_even
    have hpow_ba : (-1 : ℤ) ^ (b - 1 - a) = 1 := by
      obtain ⟨u, rfl⟩ := ha_odd
      obtain ⟨v, rfl⟩ := hb_even
      refine Even.neg_one_pow ⟨v - u - 1, by omega⟩
    have hsq_b : (kFib 3 b : ℤ) ^ 2 - (kFib 3 (b - 1) : ℤ) ^ 2 =
        3 * (kFib 3 b : ℤ) * (kFib 3 (b - 1) : ℤ) - 1 := by
      rw [hpow_b, hrec_b] at hsim_b
      linarith
    rw [hpow_ba, one_mul] at hv1
    linear_combination hsq_a + hsq_b + 3 * hv1 + 3 * (kFib 3 (a + b) : ℤ) * hv2
  · have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb_even
    have hpow_b : (-1 : ℤ) ^ b = -1 := Odd.neg_one_pow hb_odd
    have hpow_ba : (-1 : ℤ) ^ (b - 1 - a) = -1 := by
      obtain ⟨u, rfl⟩ := ha_odd
      obtain ⟨v, rfl⟩ := hb_odd
      refine Odd.neg_one_pow ⟨v - u - 1, by omega⟩
    have hsq_b : (kFib 3 b : ℤ) ^ 2 - (kFib 3 (b - 1) : ℤ) ^ 2 =
        3 * (kFib 3 b : ℤ) * (kFib 3 (b - 1) : ℤ) + 1 := by
      rw [hpow_b, hrec_b] at hsim_b
      linarith
    rw [hpow_ba] at hv1
    linear_combination hsq_a + hsq_b + 3 * hv1 + 3 * (kFib 3 (a + b) : ℤ) * hv2

/-- **Lemma `\ref{lemma:identityF3}`**: if $a$ is odd, $b$ is even, and $b \ge a + 3$, then
$m_3(a, b, a+b) = m_3(a + 1, b - 1, a + b)$. -/
theorem markoffIndex_three_parity_symmetry {a b : ℕ} (ha_odd : Odd a) (hb_even : Even b)
    (hba : a + 3 ≤ b) :
    markoffIndex 3 a b (a + b) = markoffIndex 3 (a + 1) (b - 1) (a + b) := by
  have ha1 : 1 ≤ a := by obtain ⟨u, rfl⟩ := ha_odd; omega
  have h := markoffIndex_three_step_diff ha1 (by omega : a + 1 ≤ b) ha_odd
  simp only [hb_even, ↓reduceIte] at h
  omega

/-- Auxiliary upper bound for $k = 3$ when $x, y \ge 2$:
$17 F_3(x) F_3(y) \le 16 F_3(x + y - 1)$. -/
private lemma seventeen_mul_kFib_three_prod_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    17 * (kFib 3 x * kFib 3 y) ≤ 16 * kFib 3 (x + y - 1) := by
  have hsum := kFib_add 3 (x - 1) y (by omega)
  have h1 : x - 1 + y = x + y - 1 := by omega
  have h2 : x - 1 + 1 = x := by omega
  rw [h1, h2] at hsum
  have hx_rec : kFib 3 x ≤ 4 * kFib 3 (x - 1) := by
    have hr := kFib_add_two 3 (x - 2)
    have ha1 : x - 2 + 2 = x := by omega
    have ha2 : x - 2 + 1 = x - 1 := by omega
    rw [ha1, ha2] at hr
    have hmono : kFib 3 (x - 2) ≤ kFib 3 (x - 1) := kFib_mono (by omega) (by omega)
    omega
  have hy_rec : kFib 3 y ≤ 4 * kFib 3 (y - 1) := by
    have hr := kFib_add_two 3 (y - 2)
    have hb1 : y - 2 + 2 = y := by omega
    have hb2 : y - 2 + 1 = y - 1 := by omega
    rw [hb1, hb2] at hr
    have hmono : kFib 3 (y - 2) ≤ kFib 3 (y - 1) := kFib_mono (by omega) (by omega)
    omega
  have hmul : kFib 3 x * kFib 3 y ≤ 16 * (kFib 3 (x - 1) * kFib 3 (y - 1)) := by
    have h := Nat.mul_le_mul hx_rec hy_rec
    linarith
  rw [hsum]
  omega

/-- Auxiliary upper bound for $k = 3$ and $b \ge 2$:
$3 F_3(2b - 2) \le F_3(b)^2$. -/
private lemma three_mul_kFib_three_two_mul_sub_two_le_sq {b : ℕ} (hb : 2 ≤ b) :
    3 * kFib 3 (2 * b - 2) ≤ kFib 3 b ^ 2 := by
  have hsum := kFib_add 3 (b - 1) (b - 1) (by omega)
  have h1 : b - 1 + (b - 1) = 2 * b - 2 := by omega
  have h2 : b - 1 + 1 = b := by omega
  have h3 : b - 1 - 1 = b - 2 := by omega
  rw [h1, h2, h3] at hsum
  have hrec : kFib 3 b = 3 * kFib 3 (b - 1) + kFib 3 (b - 2) := by
    have hr := kFib_add_two 3 (b - 2)
    have ha1 : b - 2 + 2 = b := by omega
    have ha2 : b - 2 + 1 = b - 1 := by omega
    rwa [ha1, ha2] at hr
  rw [hsum, hrec]
  have hid : (3 * kFib 3 (b - 1) + kFib 3 (b - 2)) ^ 2 =
      3 * ((3 * kFib 3 (b - 1) + kFib 3 (b - 2)) * kFib 3 (b - 1) +
        kFib 3 (b - 1) * kFib 3 (b - 2)) + kFib 3 (b - 2) ^ 2 := by ring
  omega

/-- Core contradiction step for Theorem `\ref{th2}`: if $1 \le a < a' \le b' < b \le c$ with
$a + b = a' + b'$, $m_k(a, b, c) = m_k(a', b', c) = m$, and $(F_k(a), F_k(b), F_k(c))$ minimal,
then $k = 3$, $c = a + b$, $a$ is odd, $b$ is even, $b \ge a + 3$, $a' = a + 1$, and
$b' = b - 1$. -/
private theorem minimal_distinct_ordered_pair_classification {k m a b a' b' c : ℕ}
    (hk : 2 ≤ k)
    (hmin1 : IsMinimalMarkoffTriple m ![kFib k a, kFib k b, kFib k c])
    (hmin2 : IsMinimalMarkoffTriple m ![kFib k a', kFib k b', kFib k c])
    (ha_lt : a < a') (ha'b' : a' ≤ b') (hb'_lt : b' < b) (hsum_eq : a + b = a' + b') :
    k = 3 ∧ c = a + b ∧ Odd a ∧ Even b ∧ a + 3 ≤ b ∧ a' = a + 1 ∧ b' = b - 1 := by
  obtain ⟨hord1, hmin_c⟩ := hmin1
  obtain ⟨hord2, _⟩ := hmin2
  obtain ⟨_, ha1, _, hbc, hform1⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord1
  obtain ⟨_, _, _, _, hform2⟩ := (isOrderedMarkoffTriple_kFib_iff hk).mp hord2
  change 3 * kFib k a * kFib k b ≤ kFib k c at hmin_c
  have hm_eq : markoffIndex k a b c = markoffIndex k a' b' c := hform1.trans hform2.symm
  rw [markoffIndex_eq, markoffIndex_eq] at hm_eq
  have hv := vajda_identity k a (b' - a) (b - b')
  have hv1 : a + (b' - a) = b' := by omega
  have hv2 : a + (b - b') = a' := by omega
  have hv3 : a + (b' - a) + (b - b') = b := by omega
  rw [hv3, hv1, hv2] at hv
  have heq_vajda :
      (kFib k a : ℤ) ^ 2 + (kFib k b : ℤ) ^ 2 -
        (kFib k a' : ℤ) ^ 2 - (kFib k b' : ℤ) ^ 2 =
      (-1 : ℤ) ^ (a + 1) * 3 * (kFib k c : ℤ) *
        (kFib k (b' - a) : ℤ) * (kFib k (b - b') : ℤ) := by
    have hpow : (-1 : ℤ) ^ (a + 1) = -((-1 : ℤ) ^ a) := by simp [pow_succ]
    rw [hpow]
    linear_combination hm_eq - 3 * (kFib k c : ℤ) * hv
  have hb3 : 3 ≤ b := by omega
  have hFb_ge : 2 * kFib k (b - 1) ≤ kFib k b := by
    have h1 := k_mul_kFib_le_succ k (b - 1) (by omega)
    have hb1 : b - 1 + 1 = b := by omega
    rw [hb1] at h1
    have h2 := Nat.mul_le_mul_right (kFib k (b - 1)) hk
    omega
  have hFa'_le : kFib k a' ≤ kFib k (b - 1) := kFib_mono (by omega) (by omega)
  have hFb'_le : kFib k b' ≤ kFib k (b - 1) := kFib_mono (by omega) (by omega)
  have hFa_pos : 1 ≤ kFib k a := one_le_kFib (by omega) ha1
  have hFb1_pos : 1 ≤ kFib k (b - 1) := one_le_kFib (by omega) (by omega)
  have hlhs_pos : (0 : ℤ) < (kFib k a : ℤ) ^ 2 + (kFib k b : ℤ) ^ 2 -
      (kFib k a' : ℤ) ^ 2 - (kFib k b' : ℤ) ^ 2 := by
    have hnat : kFib k a' ^ 2 + kFib k b' ^ 2 < kFib k a ^ 2 + kFib k b ^ 2 := by
      have h1a : kFib k a' ^ 2 ≤ kFib k (b - 1) ^ 2 := Nat.pow_le_pow_left hFa'_le 2
      have h1b : kFib k b' ^ 2 ≤ kFib k (b - 1) ^ 2 := Nat.pow_le_pow_left hFb'_le 2
      have h2 : 4 * kFib k (b - 1) ^ 2 ≤ kFib k b ^ 2 := by
        have h := Nat.pow_le_pow_left hFb_ge 2
        linarith [show (2 * kFib k (b - 1)) ^ 2 = 4 * kFib k (b - 1) ^ 2 by ring]
      have h3 : 1 ≤ kFib k a ^ 2 := Nat.pow_le_pow_left hFa_pos 2
      have h4 : 1 ≤ kFib k (b - 1) ^ 2 := Nat.pow_le_pow_left hFb1_pos 2
      omega
    have hz : ((kFib k a' ^ 2 + kFib k b' ^ 2 : ℕ) : ℤ) <
        ((kFib k a ^ 2 + kFib k b ^ 2 : ℕ) : ℤ) := Nat.cast_lt.mpr hnat
    push_cast at hz
    linarith
  have ha_odd : Odd a := by
    by_contra hnot_odd
    have ha_even : Even a := Nat.not_odd_iff_even.mp hnot_odd
    have hpow : (-1 : ℤ) ^ (a + 1) = -1 := Odd.neg_one_pow (ha_even.add_odd odd_one)
    rw [hpow] at heq_vajda
    have hprod_nonneg : (0 : ℤ) ≤ 3 * (kFib k c : ℤ) *
        (kFib k (b' - a) : ℤ) * (kFib k (b - b') : ℤ) := by positivity
    linarith
  have hpow_a1 : (-1 : ℤ) ^ (a + 1) = 1 := Even.neg_one_pow (ha_odd.add_one)
  rw [hpow_a1, one_mul] at heq_vajda
  have hnat_eq : kFib k a ^ 2 + kFib k b ^ 2 =
      kFib k a' ^ 2 + kFib k b' ^ 2 + 3 * kFib k c * kFib k (b' - a) * kFib k (b - b') := by
    have hz : (kFib k a : ℤ) ^ 2 + (kFib k b : ℤ) ^ 2 =
        (kFib k a' : ℤ) ^ 2 + (kFib k b' : ℤ) ^ 2 +
          3 * (kFib k c : ℤ) * (kFib k (b' - a) : ℤ) * (kFib k (b - b') : ℤ) := by linarith
    exact_mod_cast hz
  have hFa_lt : kFib k a < kFib k a' := kFib_strictMono hk ha_lt
  have hFb'_pos : 1 ≤ kFib k b' := one_le_kFib (by omega) (by omega)
  have hFb_sq_gt : 3 * kFib k c * kFib k (b' - a) * kFib k (b - b') < kFib k b ^ 2 := by
    have h1 : kFib k a ^ 2 < kFib k a' ^ 2 := Nat.pow_lt_pow_left hFa_lt (by omega)
    have h2 : 1 ≤ kFib k b' ^ 2 := Nat.pow_le_pow_left hFb'_pos 2
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk3_lt
  · exfalso
    have hb1 : kFib 2 b ≤ 3 * kFib 2 b' * kFib 2 (b - b') := by
      by_contra hlt
      push Not at hlt
      have hiff := (pell_ge_three_mul_iff (a := b') (b := b - b') (c := b)
        (by omega) (by omega) (by omega)).mp hlt.le
      omega
    have hb2 : kFib 2 b' ≤ 3 * kFib 2 a * kFib 2 (b' - a) := by
      by_contra hlt
      push Not at hlt
      have hiff := (pell_ge_three_mul_iff (a := a) (b := b' - a) (c := b')
        ha1 (by omega) (by omega)).mp hlt.le
      rcases hiff with h | ⟨rfl, _, rfl⟩ <;> omega
    have hmul1 : kFib 2 b ≤ 9 * kFib 2 a * kFib 2 (b' - a) * kFib 2 (b - b') := by
      have h1 := Nat.mul_le_mul_left 3 hb2
      have h2 := Nat.mul_le_mul_right (kFib 2 (b - b')) h1
      linarith [show 3 * (3 * kFib 2 a * kFib 2 (b' - a)) * kFib 2 (b - b') =
        9 * kFib 2 a * kFib 2 (b' - a) * kFib 2 (b - b') by ring]
    have hmul2 : kFib 2 b ^ 2 ≤ 9 * kFib 2 a * kFib 2 b * kFib 2 (b' - a) * kFib 2 (b - b') := by
      have h := Nat.mul_le_mul_right (kFib 2 b) hmul1
      linarith [show kFib 2 b ^ 2 = kFib 2 b * kFib 2 b by ring,
        show 9 * kFib 2 a * kFib 2 (b' - a) * kFib 2 (b - b') * kFib 2 b =
          9 * kFib 2 a * kFib 2 b * kFib 2 (b' - a) * kFib 2 (b - b') by ring]
    have hmul3 : 9 * kFib 2 a * kFib 2 b * kFib 2 (b' - a) * kFib 2 (b - b') ≤
        3 * kFib 2 c * kFib 2 (b' - a) * kFib 2 (b - b') := by
      have h := Nat.mul_le_mul_right (3 * kFib 2 (b' - a) * kFib 2 (b - b')) hmin_c
      linarith [show 9 * kFib 2 a * kFib 2 b * kFib 2 (b' - a) * kFib 2 (b - b') =
          (3 * kFib 2 a * kFib 2 b) * (3 * kFib 2 (b' - a) * kFib 2 (b - b')) by ring,
        show kFib 2 c * (3 * kFib 2 (b' - a) * kFib 2 (b - b')) =
          3 * kFib 2 c * kFib 2 (b' - a) * kFib 2 (b - b') by ring]
    omega
  · have hk3 : 3 ≤ k := by omega
    have hc_ge : a + b ≤ c :=
      (kFib_ge_three_mul_iff (k := k) (a := a) (b := b) (c := c)
        hk3 ha1 (by omega)).mp hmin_c
    by_cases hc_gt : a + b + 1 ≤ c
    · exfalso
      have h9_10 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
          9 * kFib k (x + y - 1) ≤ 10 * (kFib k x * kFib k y) := by
        intro x y hx hy
        have h := k_sq_mul_kFib_add_sub_one_le k x y hx hy
        have hk9 : 9 ≤ k ^ 2 := Nat.pow_le_pow_left hk3 2
        have h9k : 9 * (k ^ 2 + 1) ≤ 10 * k ^ 2 := by omega
        have hm1 : 9 * (k ^ 2 * kFib k (x + y - 1)) ≤ 10 * (k ^ 2 * (kFib k x * kFib k y)) := by
          have ha := Nat.mul_le_mul_left 9 h
          have hb := Nat.mul_le_mul_right (kFib k x * kFib k y) h9k
          linarith [show 9 * ((k ^ 2 + 1) * (kFib k x * kFib k y)) =
              9 * (k ^ 2 + 1) * (kFib k x * kFib k y) by ring,
            show 10 * (k ^ 2 * (kFib k x * kFib k y)) =
              10 * k ^ 2 * (kFib k x * kFib k y) by ring]
        by_contra hlt
        push Not at hlt
        have hm2 := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < k ^ 2)
        linarith [show k ^ 2 * (10 * (kFib k x * kFib k y)) =
            10 * (k ^ 2 * (kFib k x * kFib k y)) by ring,
          show k ^ 2 * (9 * kFib k (x + y - 1)) =
            9 * (k ^ 2 * kFib k (x + y - 1)) by ring]
      have hp1 := h9_10 (b' - a) (b - b') (by omega) (by omega)
      have hp1_idx : b' - a + (b - b') - 1 = b - a - 1 := by omega
      rw [hp1_idx] at hp1
      have hp2 := h9_10 (a + b + 1) (b - a - 1) (by omega) (by omega)
      have hp2_idx : a + b + 1 + (b - a - 1) - 1 = 2 * b - 1 := by omega
      rw [hp2_idx] at hp2
      have hmono_c : kFib k (a + b + 1) ≤ kFib k c := kFib_mono (by omega) hc_gt
      have h81 : 81 * kFib k (2 * b - 1) ≤
          100 * (kFib k c * kFib k (b' - a) * kFib k (b - b')) := by
        calc
          81 * kFib k (2 * b - 1)
              = 9 * (9 * kFib k (2 * b - 1)) := by ring
          _ ≤ 9 * (10 * (kFib k (a + b + 1) * kFib k (b - a - 1))) :=
              Nat.mul_le_mul_left 9 hp2
          _ = 10 * kFib k (a + b + 1) * (9 * kFib k (b - a - 1)) := by ring
          _ ≤ 10 * kFib k (a + b + 1) * (10 * (kFib k (b' - a) * kFib k (b - b'))) :=
              Nat.mul_le_mul_left (10 * kFib k (a + b + 1)) hp1
          _ = kFib k (a + b + 1) * (100 * kFib k (b' - a) * kFib k (b - b')) := by ring
          _ ≤ kFib k c * (100 * kFib k (b' - a) * kFib k (b - b')) :=
              Nat.mul_le_mul_right (100 * kFib k (b' - a) * kFib k (b - b')) hmono_c
          _ = 100 * (kFib k c * kFib k (b' - a) * kFib k (b - b')) := by ring
      have h2b1 : kFib k (2 * b - 1) = kFib k b ^ 2 + kFib k (b - 1) ^ 2 := by
        have hs := kFib_add k (b - 1) b (by omega)
        have hi1 : b - 1 + b = 2 * b - 1 := by omega
        have hi2 : b - 1 + 1 = b := by omega
        rw [hi1, hi2] at hs
        rw [hs]; ring
      rw [h2b1] at h81
      have hFb1_sq : 1 ≤ kFib k (b - 1) ^ 2 := Nat.pow_le_pow_left hFb1_pos 2
      have h3_81 : 243 * (kFib k b ^ 2 + kFib k (b - 1) ^ 2) ≤
          300 * (kFib k c * kFib k (b' - a) * kFib k (b - b')) := by
        have := Nat.mul_le_mul_left 3 h81
        linarith
      have h3_gt : 300 * (kFib k c * kFib k (b' - a) * kFib k (b - b')) <
          100 * kFib k b ^ 2 := by
        have := Nat.mul_lt_mul_of_pos_left hFb_sq_gt (by omega : 0 < 100)
        linarith
      linarith
    · have hc_eq : c = a + b := by omega
      subst hc_eq
      rcases eq_or_lt_of_le hk3 with rfl | hk4_lt
      · by_cases hb'_le2 : b' ≤ b - 2
        · exfalso
          have h17 := seventeen_mul_kFib_three_prod_le (x := b' - a) (y := b - b')
            (by omega) (by omega)
          have h17_idx : b' - a + (b - b') - 1 = b - a - 1 := by omega
          rw [h17_idx] at h17
          have hprod := kFib_mul_le_add_sub_one 3 (a + b) (b - a - 1) (by omega) (by omega)
          have hprod_idx : a + b + (b - a - 1) - 1 = 2 * b - 2 := by omega
          rw [hprod_idx] at hprod
          have h3 := three_mul_kFib_three_two_mul_sub_two_le_sq (b := b) (by omega)
          have h51 : 51 * (3 * kFib 3 (a + b) * kFib 3 (b' - a) * kFib 3 (b - b')) ≤
              48 * kFib 3 b ^ 2 := by
            calc
              51 * (3 * kFib 3 (a + b) * kFib 3 (b' - a) * kFib 3 (b - b'))
                  = 9 * kFib 3 (a + b) * (17 * (kFib 3 (b' - a) * kFib 3 (b - b'))) := by ring
              _ ≤ 9 * kFib 3 (a + b) * (16 * kFib 3 (b - a - 1)) :=
                  Nat.mul_le_mul_left (9 * kFib 3 (a + b)) h17
              _ = 144 * (kFib 3 (a + b) * kFib 3 (b - a - 1)) := by ring
              _ ≤ 144 * kFib 3 (2 * b - 2) :=
                  Nat.mul_le_mul_left 144 hprod
              _ = 48 * (3 * kFib 3 (2 * b - 2)) := by ring
              _ ≤ 48 * kFib 3 b ^ 2 :=
                  Nat.mul_le_mul_left 48 h3
          have hFb_9 : 9 * kFib 3 b' ≤ kFib 3 b := by
            have s1 := k_mul_kFib_le_succ 3 (b - 1) (by omega)
            have s2 := k_mul_kFib_le_succ 3 (b - 2) (by omega)
            have hi1 : b - 1 + 1 = b := by omega
            have hi2 : b - 2 + 1 = b - 1 := by omega
            rw [hi1] at s1; rw [hi2] at s2
            have hm := kFib_mono (k := 3) (by omega) hb'_le2
            omega
          have hFa'b'_sq : kFib 3 a' ^ 2 + kFib 3 b' ^ 2 ≤ 2 * kFib 3 b' ^ 2 := by
            have hm := kFib_mono (k := 3) (by omega) ha'b'
            have := Nat.pow_le_pow_left hm 2
            omega
          have h81 : 81 * (kFib 3 a' ^ 2 + kFib 3 b' ^ 2) ≤ 2 * kFib 3 b ^ 2 := by
            have hsq := Nat.pow_le_pow_left hFb_9 2
            linarith [show (9 * kFib 3 b') ^ 2 = 81 * kFib 3 b' ^ 2 by ring]
          have hFa_sq : 1 ≤ kFib 3 a ^ 2 := Nat.pow_le_pow_left hFa_pos 2
          have hFb_sq_pos : 1 ≤ kFib 3 b ^ 2 :=
            Nat.pow_le_pow_left (one_le_kFib (by omega) (by omega)) 2
          have hA := Nat.mul_le_mul_left 51 h81
          have hB := Nat.mul_le_mul_left 81 h51
          linarith
        · have hb'_eq : b' = b - 1 := by omega
          have ha'_eq : a' = a + 1 := by omega
          have hb_even : Even b := by
            by_contra hb_not_even
            have hdiff := markoffIndex_three_step_diff ha1 (by omega : a + 1 ≤ b) ha_odd
            simp only [hb_not_even, ↓reduceIte] at hdiff
            have hm_eq' : markoffIndex 3 a b (a + b) = markoffIndex 3 (a + 1) (b - 1) (a + b) := by
              rw [markoffIndex_eq, markoffIndex_eq, ← ha'_eq, ← hb'_eq]
              exact hm_eq
            have hF3a : 1 ≤ (kFib 3 a : ℤ) := by
              exact_mod_cast one_le_kFib (by omega) ha1
            have hF3a1 : 3 ≤ (kFib 3 (a + 1) : ℤ) := by
              have hmono : kFib 3 2 ≤ kFib 3 (a + 1) := kFib_mono (by omega) (by omega)
              rw [kFib_two] at hmono
              exact_mod_cast hmono
            have hprod : 3 ≤ (kFib 3 a : ℤ) * (kFib 3 (a + 1) : ℤ) := by
              have h := mul_le_mul hF3a hF3a1 (by positivity) (by positivity)
              linarith
            linarith
          have hba3 : a + 3 ≤ b := by
            obtain ⟨u, rfl⟩ := ha_odd
            obtain ⟨v, rfl⟩ := hb_even
            omega
          exact ⟨rfl, rfl, ha_odd, hb_even, hba3, ha'_eq, hb'_eq⟩
      · exfalso
        have hk4 : 4 ≤ k := by omega
        have hFb4 : 4 * kFib k b' ≤ kFib k b := by
          have s1 := k_mul_kFib_le_succ k (b - 1) (by omega)
          have hb1 : b - 1 + 1 = b := by omega
          rw [hb1] at s1
          have hm := kFib_mono (k := k) (by omega) (show b' ≤ b - 1 by omega)
          have h4k : 4 * kFib k (b - 1) ≤ k * kFib k (b - 1) := Nat.mul_le_mul_right _ hk4
          omega
        have hFa'b'_sq : 4 * (kFib k a' ^ 2 + kFib k b' ^ 2) ≤ kFib k b ^ 2 := by
          have hm := kFib_mono (k := k) (by omega) ha'b'
          have hsq1 := Nat.pow_le_pow_left hm 2
          have hsq2 := Nat.pow_le_pow_left hFb4 2
          linarith [show (4 * kFib k b') ^ 2 = 16 * kFib k b' ^ 2 by ring]
        have hp1 := kFib_mul_le_add_sub_one k (b' - a) (b - b') (by omega) (by omega)
        have hp1_idx : b' - a + (b - b') - 1 = b - a - 1 := by omega
        rw [hp1_idx] at hp1
        have hp2 := kFib_mul_le_add_sub_one k (a + b) (b - a - 1) (by omega) (by omega)
        have hp2_idx : a + b + (b - a - 1) - 1 = 2 * b - 2 := by omega
        rw [hp2_idx] at hp2
        have h4 := four_mul_kFib_two_mul_sub_two_le_sq hk4 (by omega : 1 ≤ b)
        have hprod_le : 4 * (3 * kFib k (a + b) * kFib k (b' - a) * kFib k (b - b')) ≤
            3 * kFib k b ^ 2 := by
          have h1a := Nat.mul_le_mul_left (12 * kFib k (a + b)) hp1
          have h2a := Nat.mul_le_mul_left 12 hp2
          have h3a := Nat.mul_le_mul_left 3 h4
          linarith [
            show 12 * kFib k (a + b) * (kFib k (b' - a) * kFib k (b - b')) =
              4 * (3 * kFib k (a + b) * kFib k (b' - a) * kFib k (b - b')) by ring,
            show 12 * kFib k (a + b) * kFib k (b - a - 1) =
              12 * (kFib k (a + b) * kFib k (b - a - 1)) by ring,
            show 12 * kFib k (2 * b - 2) = 3 * (4 * kFib k (2 * b - 2)) by ring]
        have hFa_sq : 1 ≤ kFib k a ^ 2 := Nat.pow_le_pow_left hFa_pos 2
        linarith

/-- **Theorem `\ref{th2}` (Uniqueness of minimal Markoff $m$-triples with $k$-Fibonacci
components)**: for $k \ge 2$ and $m > 0$, if $m$ admits two distinct ordered minimal Markoff
$m$-triples $x \ne y$ with $k$-Fibonacci components, then $k = 3$ and $\{x, y\}$ is an
exceptional pair $\{(F_3(a), F_3(b), F_3(a+b)), (F_3(a+1), F_3(b-1), F_3(a+b))\}$ with $a$ odd,
$b$ even, and $b \ge a + 3$. -/
theorem minimal_kFib_markoffTriple_uniqueness {k m : ℕ} (hk : 2 ≤ k)
    {x y : Fin 3 → ℕ}
    (hx_min : IsMinimalMarkoffTriple m x) (hy_min : IsMinimalMarkoffTriple m y)
    (hx_kfib : HasKFibComponents k x) (hy_kfib : HasKFibComponents k y)
    (hxy : x ≠ y) :
    k = 3 ∧ ∃ a b : ℕ, Odd a ∧ Even b ∧ a + 3 ≤ b ∧
      markoffIndex 3 a b (a + b) = (m : ℤ) ∧
      ((x = ![kFib 3 a, kFib 3 b, kFib 3 (a + b)] ∧
          y = ![kFib 3 (a + 1), kFib 3 (b - 1), kFib 3 (a + b)]) ∨
        (x = ![kFib 3 (a + 1), kFib 3 (b - 1), kFib 3 (a + b)] ∧
          y = ![kFib 3 a, kFib 3 b, kFib 3 (a + b)])) := by
  obtain ⟨a₁, b₁, c₁, rfl⟩ := hx_kfib
  obtain ⟨a₂, b₂, c₂, rfl⟩ := hy_kfib
  have hc_eq : c₁ = c₂ := by
    rcases le_total c₂ c₁ with h | h
    · exact third_index_eq_of_same_markoffIndex hk hx_min hy_min h
    · exact (third_index_eq_of_same_markoffIndex hk hy_min hx_min h).symm
  subst hc_eq
  have hne_pair : (a₁, b₁) ≠ (a₂, b₂) := by
    intro heq
    cases heq
    exact hxy rfl
  rcases le_total a₁ a₂ with ha12 | ha21
  · obtain ⟨ha_lt, ha'b', hb'_lt⟩ :=
      index_order_of_distinct_same_third hk hx_min hy_min hne_pair ha12
    have hsum_eq := sum_indices_eq_of_same_third hk hx_min hy_min
    obtain ⟨rfl, rfl, ha_odd, hb_even, hba3, rfl, rfl⟩ :=
      minimal_distinct_ordered_pair_classification hk hx_min hy_min ha_lt ha'b' hb'_lt hsum_eq
    obtain ⟨_, _, _, _, hform⟩ := (isOrderedMarkoffTriple_kFib_iff (by omega : 2 ≤ 3)).mp hx_min.1
    exact ⟨rfl, a₁, b₁, ha_odd, hb_even, hba3, hform, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨ha_lt, ha'b', hb'_lt⟩ :=
      index_order_of_distinct_same_third hk hy_min hx_min (Ne.symm hne_pair) ha21
    have hsum_eq := sum_indices_eq_of_same_third hk hy_min hx_min
    obtain ⟨rfl, rfl, ha_odd, hb_even, hba3, rfl, rfl⟩ :=
      minimal_distinct_ordered_pair_classification hk hy_min hx_min ha_lt ha'b' hb'_lt hsum_eq
    obtain ⟨_, _, _, _, hform⟩ := (isOrderedMarkoffTriple_kFib_iff (by omega : 2 ≤ 3)).mp hy_min.1
    exact ⟨rfl, a₂, b₂, ha_odd, hb_even, hba3, hform, Or.inr ⟨rfl, rfl⟩⟩

/-! ### Non-vacuity witnesses and source discrepancy counterexamples -/

/-- Intended-domain witness for Theorem `\ref{th1}`: $(F_2(2), F_2(4), F_2(6)) = (2, 12, 70)$ is a
genuine ordered non-minimal Markoff $8$-triple with $2$-Fibonacci components. -/
theorem nonMinimal_pell_branch_witness :
    IsNonMinimalMarkoffTriple 8 ![kFib 2 2, kFib 2 4, kFib 2 6] ∧
      HasKFibComponents 2 ![kFib 2 2, kFib 2 4, kFib 2 6] :=
  ⟨pell_branch_isNonMinimalMarkoffTriple (n := 2) (by omega), ⟨2, 4, 6, rfl⟩⟩

/-- Intended-domain witness for Theorem `\ref{th2}`: for $k = 3$, $a = 1$, $b = 4$, the two distinct
ordered minimal Markoff $m$-triples $(F_3(1), F_3(4), F_3(5)) = (1, 33, 109)$ and
$(F_3(2), F_3(3), F_3(5)) = (3, 10, 109)$ share the same Markoff index $m = 2180$. -/
theorem minimal_kThree_exceptional_pair_witness :
    IsMinimalMarkoffTriple 2180 ![kFib 3 1, kFib 3 4, kFib 3 5] ∧
      IsMinimalMarkoffTriple 2180 ![kFib 3 2, kFib 3 3, kFib 3 5] ∧
      ![kFib 3 1, kFib 3 4, kFib 3 5] ≠ ![kFib 3 2, kFib 3 3, kFib 3 5] := by
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩, ?_⟩
  · rw [isOrderedMarkoffTriple_kFib_iff (by omega)]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [markoffIndex_eq]; decide
  · rw [isOrderedMarkoffTriple_kFib_iff (by omega)]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [markoffIndex_eq]; decide
  · intro h
    have h0 := congr_fun h 0
    simp at h0

/-- Counterexample for Erratum 1 (`main.tex` line 510 of `arXiv:2409.13885v1`): the literally
printed expression `constLThreePrinted` (with $\alpha_2^{-4}$ instead of $\alpha_3^{-4}$) is
strictly smaller than $\alpha_3^{-2}$, violating Lemma `\ref{lemma:Lkinequality}`. -/
theorem erratum_constLThreePrinted_lt_inv_alpha_sq :
    constLThreePrinted < (binetAlpha 3) ^ (-2 : ℤ) := by
  rw [constLThreePrinted_def]
  obtain ⟨hd3_lo, hd3_hi, ha3_lo, ha3_hi⟩ := binet_three_bounds
  obtain ⟨_, _, ha2_lo, ha2_hi, hinv2_lo, hinv2_hi⟩ := binet_two_bounds
  have hA3_0 : binetAlpha 3 ≠ 0 := (binetAlpha_pos 3).ne'
  have hA3_inv2 : (binetAlpha 3) ^ (-2 : ℤ) * (binetAlpha 3) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hA3_0]; simp
  have hA3_inv_lo : (0.0914 : ℝ) < (binetAlpha 3) ^ (-2 : ℤ) := by
    have hA2 : (binetAlpha 3) ^ 2 < 10.9231 := by nlinarith
    have hinv_pos : 0 < (binetAlpha 3) ^ (-2 : ℤ) := zpow_pos (binetAlpha_pos 3) _
    nlinarith
  have hA2_inv4 : (binetAlpha 2) ^ (-4 : ℤ) = (binetAlpha 2)⁻¹ ^ 4 := by
    rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
  have hi2 : (0.168 : ℝ) < (binetAlpha 2)⁻¹ ^ 2 := by nlinarith
  have hi4 : (0.028 : ℝ) < (binetAlpha 2)⁻¹ ^ 4 := by nlinarith
  have hd_pos : 0 < binetDisc 3 := binetDisc_pos 3
  have hd_inv : (3 / 3.61 : ℝ) < 3 / binetDisc 3 := by
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]; nlinarith
  have h12d : (9.32 : ℝ) < 6 + 12 / binetDisc 3 := by
    have : (12 / 3.61 : ℝ) < 12 / binetDisc 3 := by
      rw [div_lt_div_iff₀ (by norm_num) hd_pos]; nlinarith
    linarith
  rw [hA2_inv4]
  nlinarith

/-- Counterexample for Erratum 2 (`main.tex` line 599 of `arXiv:2409.13885v1`): at the ordered
minimal triple $(F_2(2), F_2(2), F_2(4)) = (2, 2, 12)$, $m_2(2, 2, 4) = 8 < 77 = m_2(2, 1, 4)$. -/
theorem erratum_minimal_bound_counterexample :
    IsMinimalMarkoffTriple 8 ![kFib 2 2, kFib 2 2, kFib 2 4] ∧
      markoffIndex 2 2 2 4 < markoffIndex 2 2 (4 - 2 - 1) 4 := by
  refine ⟨⟨?_, by decide⟩, ?_⟩
  · rw [isOrderedMarkoffTriple_kFib_iff (by omega)]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [markoffIndex_eq]; decide
  · rw [markoffIndex_eq, markoffIndex_eq]; decide

/-- Counterexample for Erratum 3 (`main.tex` line 766 of `arXiv:2409.13885v1`): at $b = 4$,
$3 F_3(2b - 2) = 1080 > 816.75 = \frac{3}{4} F_3(4)^2$
($4 \cdot 3 F_3(6) = 4320 > 3267 = 3 F_3(4)^2$). -/
theorem erratum_kThree_b_four_counterexample :
    3 * kFib 3 4 ^ 2 < 4 * (3 * kFib 3 (2 * 4 - 2)) := by
  decide

end Papers.arxiv_2409_13885
