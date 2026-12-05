module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2410_04857.Defs

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Counting Carries in Base-`p` Additions of `p ^ j - 1` and Block Decompositions

This module formalizes Section 2 of Joaquim Cera Da Conceição,
*"Multinomial Catalan Numbers and Lucas Analogues"* (`arXiv:2410.04857v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2410_04857.mFoldCarries_prime_pow_sub_one_of_le_prime`,
  `Papers.arxiv_2410_04857.ofDigits_mul_prime_pow_sub_one_of_le_prime`, and
  `Papers.arxiv_2410_04857.digits_mul_prime_pow_sub_one_of_le_prime`: carry count $(m - 1) j$ and
  base-$p$ digit expansion of $m (p^j - 1)$ for $1 \le m \le p$.
- `Papers.arxiv_2410_04857.baseCarries_mul_prime_pow`,
  `Papers.arxiv_2410_04857.multinomialCarries_mul_prime_pow`, and
  `Papers.arxiv_2410_04857.mFoldCarries_mul_prime_pow`: invariance of base-$p$ carries under
  multiplying summands by $p^s$.
- `Papers.arxiv_2410_04857.mFoldCarries_prime_pow_fold`,
  `Papers.arxiv_2410_04857.mFoldCarries_prime_pow_sub_one`,
  `Papers.arxiv_2410_04857.mFoldCarries_prime_pow_sub_one_of_le_pow`,
  `Papers.arxiv_2410_04857.ofDigits_mul_prime_pow_sub_one`, and
  `Papers.arxiv_2410_04857.mFoldCarries_prime_pow_add_one`: exact carry counts $(m - 1) j$ and
  explicit base-$p$ expansions for $1 \le m \le p^j$, plus the pattern breakdown at $m = p^j + 1$.
- `Papers.arxiv_2410_04857.multinomialCarries_add_le`,
  `Papers.arxiv_2410_04857.mFoldCarries_add_le`, and
  `Papers.arxiv_2410_04857.baseCarries_add_le`: superadditivity of base-$p$ carries across
  $p^j$-aligned digit decompositions $a_i = A_i p^j + B_i$ ($B_i < p^j$).

## Source correspondence

- Lemma 3 (`main.tex` lines 217–234): `mFoldCarries_prime_pow_sub_one_of_le_prime`,
  `ofDigits_mul_prime_pow_sub_one_of_le_prime`, `digits_mul_prime_pow_sub_one_of_le_prime`.
- Remark 4 (`main.tex` lines 239–241): `baseCarries_mul_prime_pow`,
  `multinomialCarries_mul_prime_pow`, `mFoldCarries_mul_prime_pow`,
  `mFoldCarries_mul_prime_pow_right`.
- Lemma 5 (`main.tex` lines 243–258): `mFoldCarries_prime_pow_fold`.
- Theorem 6 (`main.tex` lines 263–318): `mFoldCarries_prime_pow_sub_one`,
  `mFoldCarries_prime_pow_sub_one_of_le_pow`, `ofDigits_mul_prime_pow_sub_one`,
  `digits_mul_prime_pow_sub_one`, `mFoldCarries_prime_pow_add_one`.
- Lemma 7 (`main.tex` lines 322–372): `multinomialCarries_add_le`,
  `mFoldCarries_add_le`, `baseCarries_add_le`, `multinomialCarries_sum_blocks_le`,
  `mFoldCarries_finset_sum_le`.
-/

public section

namespace Papers.arxiv_2410_04857

private lemma ofDigits_replicate_pred (b k : ℕ) (hb : 1 ≤ b) :
    Nat.ofDigits b (List.replicate k (b - 1)) = b ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Nat.mul_sub_one, pow_succ']
    have hle : b ≤ b * b ^ k := Nat.le_mul_of_pos_right b (Nat.one_le_pow k b hb)
    omega

private lemma digits_ofDigits_sum_eq {p : ℕ} (hp : 1 < p) :
    ∀ {L : List ℕ}, (∀ x ∈ L, x < p) → (Nat.digits p (Nat.ofDigits p L)).sum = L.sum
  | [], _ => by simp
  | x :: tl, hL => by
    have hx : x < p := hL x List.mem_cons_self
    have htl : ∀ y ∈ tl, y < p := fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
    rw [Nat.ofDigits_cons]
    by_cases h0 : x = 0 ∧ Nat.ofDigits p tl = 0
    · rcases h0 with ⟨rfl, htl0⟩
      simp [htl0, List.sum_eq_zero (Nat.digits_zero_of_eq_zero (by omega) htl0)]
    · have hor : x ≠ 0 ∨ Nat.ofDigits p tl ≠ 0 := by omega
      rw [Nat.digits_add p hp x (Nat.ofDigits p tl) hx hor]
      simp [digits_ofDigits_sum_eq hp htl]

private lemma multiplicity_prod_ne_zero {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hx : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert hxs, Nat.multiplicity_mul hx hprod, Finset.sum_insert hxs, ih hs]

/-- Digit-sum identity for multi-summand base-`p` carries: `(p - 1)` times `multinomialCarries p a`
plus the base-`p` digit sum of `∑ i, a i` equals the sum of the base-`p` digit sums of the `a i`. -/
theorem sub_one_mul_multinomialCarries_add_sum_digits {p k : ℕ} (hp : p.Prime)
    (a : Fin k → ℕ) :
    (p - 1) * multinomialCarries p a + (Nat.digits p (∑ i : Fin k, a i)).sum =
      ∑ i : Fin k, (Nat.digits p (a i)).sum := by
  have : Fact p.Prime := ⟨hp⟩
  rw [multinomialCarries_eq_multiplicity_multinomial hp]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) a
  have hprod_ne : (∏ i : Fin k, (a i).factorial) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (a i)).ne'
  have hv_sum :
      multiplicity p (∑ i : Fin k, a i).factorial =
        (∑ i : Fin k, multiplicity p (a i).factorial) +
          multiplicity p (Nat.multinomial Finset.univ a) := by
    rw [← hspec, Nat.multiplicity_mul hprod_ne (Nat.multinomial_pos _ _).ne',
      multiplicity_prod_ne_zero hp Finset.univ _ (fun i _ ↦ Nat.factorial_ne_zero (a i))]
  have hleg : ∀ n : ℕ, (p - 1) * multiplicity p n.factorial + (Nat.digits p n).sum = n := fun n ↦ by
    rw [hp.sub_one_mul_multiplicity_factorial]; exact Nat.sub_add_cancel (Nat.digit_sum_le p n)
  have h1 := hleg (∑ i : Fin k, a i)
  rw [hv_sum, mul_add, Finset.mul_sum] at h1
  have h2 :
      ∑ i : Fin k, ((p - 1) * multiplicity p (a i).factorial + (Nat.digits p (a i)).sum) =
        ∑ i : Fin k, a i := Finset.sum_congr rfl fun i _ ↦ hleg (a i)
  rw [Finset.sum_add_distrib] at h2
  omega

/-- For prime `p`, `1 ≤ j`, and `1 ≤ m ≤ p`, the little-endian digit list
`[p - m] ++ List.replicate (j - 1) (p - 1) ++ [m - 1]` has every entry `< p` and evaluates in base
`p` via `Nat.ofDigits` to `m * (p ^ j - 1)`. -/
theorem ofDigits_mul_prime_pow_sub_one_of_le_prime {p j m : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    let ds := [p - m] ++ List.replicate (j - 1) (p - 1) ++ [m - 1]
    (∀ d ∈ ds, d < p) ∧ Nat.ofDigits p ds = m * (p ^ j - 1) := by
  intro ds
  refine ⟨?_, ?_⟩
  · intro d hd
    simp only [ds, List.mem_append, List.mem_singleton, List.mem_replicate] at hd
    rcases hd with ((rfl | ⟨_, rfl⟩) | rfl) <;> omega
  · simp only [ds, List.append_assoc, Nat.ofDigits_append, List.length_singleton,
      List.length_replicate, Nat.ofDigits_singleton, ofDigits_replicate_pred p (j - 1) hp.pos,
      pow_one]
    have hpj : p * p ^ (j - 1) = p ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj]
    have hp_le_pj : p ≤ p ^ j := le_self_pow₀ hp.one_lt.le (by omega)
    have hpj_le_mpj : p ^ j ≤ m * p ^ j := Nat.le_mul_of_pos_left _ hm1
    rw [mul_add, Nat.mul_sub_one, ← mul_assoc, hpj, Nat.mul_sub_one (p ^ j) m,
      Nat.mul_sub_one m (p ^ j), mul_comm (p ^ j) m]
    omega

/-- Canonical `Nat.digits` expansion of `m * (p ^ j - 1)` when `p` is prime, `1 ≤ j`, and
`2 ≤ m ≤ p` (so the leading base-`p` digit `m - 1` is nonzero). -/
theorem digits_mul_prime_pow_sub_one_of_le_prime {p j m : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hm2 : 2 ≤ m) (hmp : m ≤ p) :
    Nat.digits p (m * (p ^ j - 1)) =
      [p - m] ++ List.replicate (j - 1) (p - 1) ++ [m - 1] := by
  have ⟨hlt, hval⟩ := ofDigits_mul_prime_pow_sub_one_of_le_prime hp hj (by omega) hmp
  rw [← hval]
  refine Nat.digits_ofDigits p hp.one_lt _ hlt fun _ ↦ ?_
  rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]
  simp only [List.getLast_singleton]
  omega

private lemma sum_digits_prime_pow_sub_one {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (Nat.digits p (p ^ j - 1)).sum = j * (p - 1) := by
  have hrep := ofDigits_replicate_pred p j hp.pos
  have hp_pos := hp.pos
  have hlt : ∀ x ∈ List.replicate j (p - 1), x < p := fun _ hx ↦ by
    rw [List.mem_replicate] at hx; omega
  rw [← hrep, digits_ofDigits_sum_eq hp.one_lt hlt, List.sum_replicate, smul_eq_mul]

/-- For prime `p`, `1 ≤ j`, and `1 ≤ m ≤ p`, the `m`-fold base-`p` addition of `p ^ j - 1`
generates `(m - 1) * j` carries. -/
theorem mFoldCarries_prime_pow_sub_one_of_le_prime {p j m : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    mFoldCarries p m (p ^ j - 1) = (m - 1) * j := by
  have ⟨hlt, hval⟩ := ofDigits_mul_prime_pow_sub_one_of_le_prime hp hj hm1 hmp
  have hsum_mN : (Nat.digits p (m * (p ^ j - 1))).sum = j * (p - 1) := by
    rw [← hval, digits_ofDigits_sum_eq hp.one_lt hlt]
    simp only [List.sum_append, List.sum_singleton, List.sum_replicate, smul_eq_mul]
    have h1 : (p - m) + (m - 1) = p - 1 := by omega
    calc
      p - m + (j - 1) * (p - 1) + (m - 1) = ((p - m) + (m - 1)) + (j - 1) * (p - 1) := by ring
      _ = 1 * (p - 1) + (j - 1) * (p - 1) := by rw [h1, one_mul]
      _ = (1 + (j - 1)) * (p - 1) := by ring
      _ = j * (p - 1) := by rw [Nat.add_sub_of_le hj]
  have hk := sub_one_mul_multinomialCarries_add_sum_digits hp (fun _ : Fin m ↦ p ^ j - 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hk
  rw [← mFoldCarries_def, hsum_mN, sum_digits_prime_pow_sub_one hp j] at hk
  have hmul : (p - 1) * mFoldCarries p m (p ^ j - 1) = (p - 1) * ((m - 1) * j) := by
    have hsub : m * (j * (p - 1)) - j * (p - 1) = (p - 1) * ((m - 1) * j) := by
      rw [← Nat.sub_one_mul m (j * (p - 1))]; ring
    omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hmul

/-- Multiplying both summands on the left by `p ^ s` (`2 ≤ p`) shifts their base-`p` digits by `s`
positions without changing `baseCarries`. -/
theorem baseCarries_mul_prime_pow {p : ℕ} (hp : 2 ≤ p) (s a b : ℕ) :
    baseCarries p (p ^ s * a) (p ^ s * b) = baseCarries p a b := by
  rcases eq_or_ne (a + b) 0 with hab0 | hab
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp
  · let B := Nat.log p (a + b) + 1
    have hltB : a + b < p ^ B :=
      (Nat.log_lt_iff_lt_pow (by omega) hab).mp (Nat.lt_succ_self _)
    have hlt_sB : p ^ s * a + p ^ s * b < p ^ (s + B) := by
      rw [← mul_add, pow_add]
      exact (Nat.mul_lt_mul_left (pow_pos (by omega) s)).mpr hltB
    have hs_ne : p ^ s * a + p ^ s * b ≠ 0 := by
      rw [← mul_add]; exact mul_ne_zero (pow_ne_zero s (by omega)) hab
    have hlog_s : Nat.log p (p ^ s * a + p ^ s * b) < s + B :=
      (Nat.log_lt_iff_lt_pow (by omega) hs_ne).mpr hlt_sB
    have hs_lt_of_mem : ∀ {i : ℕ}, p ^ i ≤ (p ^ s * a) % p ^ i + (p ^ s * b) % p ^ i → s < i := by
      intro i hmod
      by_contra! hle
      have hdvd : p ^ i ∣ p ^ s := pow_dvd_pow p hle
      have h0 : p ^ i ≤ 0 := by
        simpa [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd a),
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd b)] using hmod
      exact (not_le_of_gt (pow_pos (by omega) i)) h0
    rw [baseCarries_eq_card_Ico hp hlog_s, baseCarries_of_two_le hp]
    refine Finset.card_bij (fun i _ ↦ i - s) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      have hsi : s < i := hs_lt_of_mem hi.2
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpow : p ^ i = p ^ s * p ^ (i - s) := by rw [← pow_add, Nat.add_sub_of_le hsi.le]
      have hmod := hi.2
      rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ← mul_add] at hmod
      exact le_of_mul_le_mul_left hmod (pow_pos (by omega) s)
    · intro i₁ hi₁ i₂ hi₂ _
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
      have := hs_lt_of_mem hi₁.2; have := hs_lt_of_mem hi₂.2; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      refine ⟨s + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ← mul_add]
      exact Nat.mul_le_mul_left (p ^ s) hk.2

private lemma parenExpr_carries_mapLeaves_mul_pow {p : ℕ} (hp : 2 ≤ p) (s : ℕ) (e : ParenExpr) :
    (e.mapLeaves (p ^ s * ·)).carries p = e.carries p := by
  induction e with
  | leaf _ => simp
  | add _ _ ih₁ ih₂ =>
    simp only [ParenExpr.mapLeaves_add, ParenExpr.carries_add, ih₁, ih₂,
      ParenExpr.eval_mapLeaves_mul, baseCarries_mul_prime_pow hp]

/-- Multiplying every summand by `p ^ s` for prime `p` preserves `multinomialCarries`. -/
theorem multinomialCarries_mul_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (s : ℕ) (a : Fin k → ℕ) :
    multinomialCarries p (fun i ↦ p ^ s * a i) = multinomialCarries p a := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [multinomialCarries_succ, ParenExpr.ofFinSucc_comp_mul]
    exact parenExpr_carries_mapLeaves_mul_pow hp.two_le s (ParenExpr.ofFinSucc a)

/-- Replacing `N` by `p ^ s * N` for prime `p` leaves `mFoldCarries` unchanged. -/
theorem mFoldCarries_mul_prime_pow {p : ℕ} (hp : p.Prime) (s m N : ℕ) :
    mFoldCarries p m (p ^ s * N) = mFoldCarries p m N := by
  rw [mFoldCarries_def, mFoldCarries_def]
  exact multinomialCarries_mul_prime_pow hp s (fun _ : Fin m ↦ N)

/-- Right-multiplied variant of `mFoldCarries_mul_prime_pow` (`N * p ^ s`). -/
theorem mFoldCarries_mul_prime_pow_right {p : ℕ} (hp : p.Prime) (s m N : ℕ) :
    mFoldCarries p m (N * p ^ s) = mFoldCarries p m N := by
  rw [mul_comm N (p ^ s), mFoldCarries_mul_prime_pow hp]

/-- For prime `p`, `1 ≤ j`, and any `i : ℕ`, a `p ^ i`-fold base-`p` addition of `p ^ j - 1`
produces `(p ^ i - 1) * j` carries. -/
theorem mFoldCarries_prime_pow_fold {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (i : ℕ) :
    mFoldCarries p (p ^ i) (p ^ j - 1) = (p ^ i - 1) * j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mFoldCarries_mul hp (p ^ i) p (p ^ j - 1)]
    have hshift :
        mFoldCarries p (p ^ i) (p * (p ^ j - 1)) = mFoldCarries p (p ^ i) (p ^ j - 1) := by
      simpa using mFoldCarries_mul_prime_pow hp 1 (p ^ i) (p ^ j - 1)
    rw [hshift, ih, mFoldCarries_prime_pow_sub_one_of_le_prime hp hj hp.one_lt.le le_rfl]
    have hpi : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
    have hcombine : p ^ i - 1 + p ^ i * (p - 1) = p ^ i * p - 1 := by
      rw [Nat.mul_sub_one]
      have : p ^ i ≤ p ^ i * p := Nat.le_mul_of_pos_right _ hp.pos
      omega
    calc
      (p ^ i - 1) * j + p ^ i * ((p - 1) * j) = (p ^ i - 1 + p ^ i * (p - 1)) * j := by ring
      _ = (p ^ i * p - 1) * j := by rw [hcombine]

private lemma digits_decompose_head_tail (L : List ℕ) (hL : L ≠ []) :
    L = L.getD 0 0 :: (List.range (L.length - 1)).map (fun r ↦ L.getD (r + 1) 0) := by
  rcases List.exists_cons_of_ne_nil hL with ⟨x, xs, rfl⟩
  simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_zero, List.getD_cons_succ,
    List.cons.injEq, true_and]
  symm
  apply List.ext_getElem
  · simp
  · intro i _ hi2; simp [List.getD_eq_getElem?_getD, hi2]

private lemma ofDigits_comp_sum {p : ℕ} (hp : 1 ≤ p) (tl : List ℕ) (htl : ∀ x ∈ tl, x < p) :
    Nat.ofDigits p (tl.map fun x ↦ p - 1 - x) + Nat.ofDigits p tl = p ^ tl.length - 1 := by
  induction tl with
  | nil => simp
  | cons x xs ih =>
    have hx : x < p := htl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < p := fun y hy ↦ htl y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hstep := ih hxs
    have hmul :
        p * Nat.ofDigits p (xs.map fun y ↦ p - 1 - y) + p * Nat.ofDigits p xs =
          p * p ^ xs.length - p := by rw [← mul_add, hstep, Nat.mul_sub_one]
    have hp_le : p ≤ p * p ^ xs.length :=
      Nat.le_mul_of_pos_right p (Nat.one_le_pow xs.length p hp)
    omega

private lemma coprime_part_digits_core {p j M : ℕ} (hp : p.Prime)
    (hM_pos : 0 < M) (hM_lt_pj : M < p ^ j) (hM_ndvd : ¬p ∣ M) :
    let d := Nat.digits p M
    let θ := d.length - 1
    let ds :=
      [p - d.getD 0 0] ++ ((List.range θ).map fun r ↦ p - 1 - d.getD (r + 1) 0) ++
        List.replicate (j - θ - 1) (p - 1) ++ [d.getD 0 0 - 1] ++
        ((List.range θ).map fun r ↦ d.getD (r + 1) 0)
    ∃ hd : d ≠ [],
      θ < j ∧ 1 ≤ d.getLast hd ∧ (∀ x ∈ ds, x < p) ∧ Nat.ofDigits p ds = M * (p ^ j - 1) := by
  intro d θ ds
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hd : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hM_ne
  have hlen_le : d.length ≤ j := (Nat.digits_length_le_iff hp.one_lt M).mpr hM_lt_pj
  have hlen_pos : 1 ≤ d.length := List.length_pos_iff.mpr hd
  have hθ_lt : θ < j := by omega
  let tl := (List.range θ).map fun r ↦ d.getD (r + 1) 0
  have hd_split : d = d.getD 0 0 :: tl := digits_decompose_head_tail d hd
  have hd0_eq : d.getD 0 0 = M % p := by simp [d, Nat.digits_of_two_le_of_pos hp.two_le hM_pos]
  have hd0_pos : 1 ≤ d.getD 0 0 := by
    rw [hd0_eq]; exact Nat.pos_of_ne_zero fun hmod ↦ hM_ndvd (Nat.dvd_of_mod_eq_zero hmod)
  have hd0_lt : d.getD 0 0 < p := by rw [hd0_eq]; exact Nat.mod_lt M hp.pos
  have htl_lt : ∀ x ∈ tl, x < p := by
    intro x hx
    simp only [tl, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hr_lt : r + 1 < d.length := by omega
    simpa [List.getD_eq_getElem?_getD, hr_lt] using
      Nat.digits_lt_base hp.one_lt (List.getElem_mem hr_lt)
  have hlt_all : ∀ x ∈ ds, x < p := by
    intro x hx
    simp only [ds, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range,
      List.mem_replicate] at hx
    rcases hx with ((((rfl | ⟨r, hr, rfl⟩) | ⟨_, rfl⟩) | rfl) | ⟨r, hr, rfl⟩)
    · omega
    · omega
    · omega
    · omega
    · exact htl_lt _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  refine ⟨hd, hθ_lt, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hM_ne), hlt_all, ?_⟩
  have hM_val : d.getD 0 0 + p * Nat.ofDigits p tl = M := by
    have h1 := Nat.ofDigits_digits p M
    change Nat.ofDigits p d = M at h1
    rwa [hd_split, Nat.ofDigits_cons] at h1
  have htl_len : tl.length = θ := by simp [tl]
  have hcomp := ofDigits_comp_sum hp.pos tl htl_lt
  rw [htl_len] at hcomp
  have hds_eq :
      ds = ((p - d.getD 0 0) :: tl.map (fun x ↦ p - 1 - x)) ++
        (List.replicate (j - θ - 1) (p - 1) ++ ((d.getD 0 0 - 1) :: tl)) := by
    simp only [ds, tl, List.map_map, Function.comp_def, List.singleton_append, List.append_assoc]
  rw [hds_eq, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_cons,
    ofDigits_replicate_pred p (j - θ - 1) hp.pos]
  simp only [List.length_cons, List.length_map, htl_len, List.length_replicate]
  have hpow1 : p ^ (θ + 1) = p * p ^ θ := pow_succ' p θ
  have hpow2 : p ^ (θ + 1) * p ^ (j - θ - 1) = p ^ j := by
    rw [← pow_add, show θ + 1 + (j - θ - 1) = j by omega]
  have hM_lt_pθ : M < p ^ (θ + 1) := by
    have hlen_eq : (Nat.digits p M).length ≤ θ + 1 := by change d.length ≤ d.length - 1 + 1; omega
    exact (Nat.digits_length_le_iff hp.one_lt M).mp hlen_eq
  have hpartA :
      (p - d.getD 0 0 + p * Nat.ofDigits p (tl.map fun x ↦ p - 1 - x)) + M = p ^ (θ + 1) := by
    have hmul_comp :
        p * Nat.ofDigits p (tl.map fun x ↦ p - 1 - x) + p * Nat.ofDigits p tl =
          p ^ (θ + 1) - p := by rw [← mul_add, hcomp, Nat.mul_sub_one, hpow1]
    have hp_le_pθ : p ≤ p ^ (θ + 1) := le_self_pow₀ hp.one_lt.le (by omega)
    omega
  have hpartBC :
      p ^ (θ + 1) * (p ^ (j - θ - 1) - 1 +
          p ^ (j - θ - 1) * (d.getD 0 0 - 1 + p * Nat.ofDigits p tl)) =
        M * p ^ j - p ^ (θ + 1) := by
    have hhigh : d.getD 0 0 - 1 + p * Nat.ofDigits p tl = M - 1 := by omega
    rw [hhigh, mul_add, Nat.mul_sub_one, ← mul_assoc, hpow2, Nat.mul_sub_one, mul_comm (p ^ j) M]
    have hpθ_le_pj : p ^ (θ + 1) ≤ p ^ j := pow_le_pow_right₀ hp.pos (by omega)
    have hpj_le_Mpj : p ^ j ≤ M * p ^ j := Nat.le_mul_of_pos_left _ hM_pos
    omega
  rw [hpartBC, Nat.mul_sub_one]
  have hpθ_le_Mpj : p ^ (θ + 1) ≤ M * p ^ j :=
    le_trans (pow_le_pow_right₀ hp.pos (by omega)) (Nat.le_mul_of_pos_left _ hM_pos)
  omega

/-- If `1 ≤ m ≤ p ^ j - 1` (`1 ≤ j`) and `m = p ^ ν * M` with `¬p ∣ M` for prime `p`, then
`d := Nat.digits p M` is non-empty of length `(θ + 1)` with `θ < j` and nonzero leading digit, and
the explicit little-endian digit list of $M(p^j - 1)$ has all entries `< p`, evaluates via
`Nat.ofDigits p` to `M * (p ^ j - 1)`, and equals `Nat.digits p (M * (p ^ j - 1))` when `2 ≤ M`. -/
theorem ofDigits_mul_prime_pow_sub_one {p j m ν M : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hm1 : 1 ≤ m) (hm_ub : m ≤ p ^ j - 1) (hm_eq : m = p ^ ν * M) (hM_ndvd : ¬p ∣ M) :
    let d := Nat.digits p M
    let θ := d.length - 1
    let ds :=
      [p - d.getD 0 0] ++ ((List.range θ).map fun r ↦ p - 1 - d.getD (r + 1) 0) ++
        List.replicate (j - θ - 1) (p - 1) ++ [d.getD 0 0 - 1] ++
        ((List.range θ).map fun r ↦ d.getD (r + 1) 0)
    ∃ hd : d ≠ [],
      θ < j ∧
        1 ≤ d.getLast hd ∧
        (∀ x ∈ ds, x < p) ∧
        Nat.ofDigits p ds = M * (p ^ j - 1) ∧
        (2 ≤ M → Nat.digits p (M * (p ^ j - 1)) = ds) := by
  intro d θ ds
  have hM_pos : 0 < M := by
    by_contra! hM0
    have hM_eq0 : M = 0 := by omega
    have hm0 : m = 0 := by simp [hm_eq, hM_eq0]
    omega
  have hM_le_m : M ≤ m := hm_eq ▸ Nat.le_mul_of_pos_left M (pow_pos hp.pos ν)
  have hp_le_pj : p ≤ p ^ j := le_self_pow₀ hp.one_lt.le (Nat.ne_of_gt hj)
  have hM_lt_pj : M < p ^ j :=
    lt_of_le_of_lt (hM_le_m.trans hm_ub) (Nat.sub_lt (lt_of_lt_of_le hp.pos hp_le_pj) zero_lt_one)
  obtain ⟨hd, hθ_lt, hlast, hlt_all, hval⟩ :=
    coprime_part_digits_core hp hM_pos hM_lt_pj hM_ndvd
  refine ⟨hd, hθ_lt, hlast, hlt_all, hval, fun hM2 ↦ ?_⟩
  rw [← hval]
  refine Nat.digits_ofDigits p hp.one_lt ds hlt_all fun hne ↦ ?_
  let tl := (List.range θ).map fun r ↦ d.getD (r + 1) 0
  rcases eq_or_ne θ 0 with hθ0 | hθ_pos
  · have hM_lt_p : M < p := by
      have : d.length ≤ 1 := by omega
      simpa [d] using (Nat.digits_length_le_iff hp.one_lt M).mp this
    have hd_one : d = [M] := Nat.digits_of_lt p M hM_pos.ne' hM_lt_p
    have hds_θ0 : ds = [p - M] ++ List.replicate (j - 1) (p - 1) ++ [M - 1] := by
      simp [ds, hθ0, hd_one]
    have hne' : ([p - M] ++ List.replicate (j - 1) (p - 1) ++ [M - 1]) ≠ [] := hds_θ0 ▸ hne
    rw [List.getLast_congr hne hne' hds_θ0,
      List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]
    simp only [List.getLast_singleton]; omega
  · have htl_ne : tl ≠ [] := by simp [tl, hθ_pos]
    have hd_split : d = d.getD 0 0 :: tl := digits_decompose_head_tail d hd
    have hlast_tl : tl.getLast htl_ne = d.getLast hd := by
      have hcons_ne : d.getD 0 0 :: tl ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_congr hd hcons_ne hd_split, List.getLast_cons htl_ne]
    rw [List.getLast_append_of_right_ne_nil _ _ htl_ne, hlast_tl]
    exact Nat.getLast_digit_ne_zero p hM_pos.ne'

/-- Direct `Nat.digits` specialization of `ofDigits_mul_prime_pow_sub_one` when `2 ≤ M`. -/
theorem digits_mul_prime_pow_sub_one {p j m ν M : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hm1 : 1 ≤ m) (hm_ub : m ≤ p ^ j - 1) (hm_eq : m = p ^ ν * M) (hM_ndvd : ¬p ∣ M)
    (hM2 : 2 ≤ M) :
    let d := Nat.digits p M
    let θ := d.length - 1
    Nat.digits p (M * (p ^ j - 1)) =
      [p - d.getD 0 0] ++ ((List.range θ).map fun r ↦ p - 1 - d.getD (r + 1) 0) ++
        List.replicate (j - θ - 1) (p - 1) ++ [d.getD 0 0 - 1] ++
        ((List.range θ).map fun r ↦ d.getD (r + 1) 0) := by
  obtain ⟨_, _, _, _, _, hdig⟩ :=
    ofDigits_mul_prime_pow_sub_one hp hj hm1 hm_ub hm_eq hM_ndvd
  exact hdig hM2

private lemma sum_comp_pair_digits {p : ℕ} :
    ∀ L : List ℕ, (∀ x ∈ L, x < p) →
      (L.map fun x ↦ p - 1 - x).sum + L.sum = L.length * (p - 1)
  | [], _ => by simp
  | x :: xs, hL => by
    have hx : x < p := hL x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < p := fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hstep := sum_comp_pair_digits xs hxs
    rw [add_mul, one_mul]; omega

/-- For prime `p`, `1 ≤ j`, and `1 ≤ m ≤ p ^ j - 1`, the `m`-fold base-`p` addition of `p ^ j - 1`
generates `(m - 1) * j` carries. -/
theorem mFoldCarries_prime_pow_sub_one {p j m : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hm1 : 1 ≤ m) (hm_ub : m ≤ p ^ j - 1) :
    mFoldCarries p m (p ^ j - 1) = (m - 1) * j := by
  let ν := multiplicity p m
  let M := m.divMaxPow p
  have hm_eq : m = p ^ ν * M := (Nat.pow_multiplicity_mul_divMaxPow p m).symm
  have hM_ndvd : ¬p ∣ M := Nat.not_dvd_divMaxPow hp.one_lt (by omega)
  have hM_pos : 1 ≤ M := by
    by_contra! hM0
    have hM_eq0 : M = 0 := by omega
    have : m = 0 := by simp [hm_eq, hM_eq0]
    omega
  have hM_le : M ≤ p ^ j - 1 := by
    have : M ≤ m := hm_eq ▸ Nat.le_mul_of_pos_left M (pow_pos hp.pos ν)
    omega
  have hM_lt_pj : M < p ^ j :=
    lt_of_le_of_lt hM_le (Nat.sub_lt (pow_pos hp.pos j) zero_lt_one)
  have hM_carries : mFoldCarries p M (p ^ j - 1) = (M - 1) * j := by
    obtain ⟨hd, hθ_lt, _, hlt_ds, hval_ds⟩ :=
      coprime_part_digits_core hp hM_pos hM_lt_pj hM_ndvd
    let d := Nat.digits p M
    let θ := d.length - 1
    let tl := (List.range θ).map fun r ↦ d.getD (r + 1) 0
    have htl_lt : ∀ x ∈ tl, x < p := by
      intro x hx
      simp only [tl, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨r, hr, rfl⟩
      have hr_lt : r + 1 < d.length := by
        have : 1 ≤ d.length := List.length_pos_iff.mpr hd
        omega
      simpa [List.getD_eq_getElem?_getD, hr_lt] using
        Nat.digits_lt_base hp.one_lt (List.getElem_mem hr_lt)
    have hd0_eq : d.getD 0 0 = M % p := by simp [d, Nat.digits_of_two_le_of_pos hp.two_le hM_pos]
    have hd0_pos : 1 ≤ d.getD 0 0 := by
      rw [hd0_eq]; exact Nat.pos_of_ne_zero fun hmod ↦ hM_ndvd (Nat.dvd_of_mod_eq_zero hmod)
    have hd0_lt : d.getD 0 0 < p := by rw [hd0_eq]; exact Nat.mod_lt M hp.pos
    have h2 :
        ((List.range θ).map fun r ↦ p - 1 - d.getD (r + 1) 0).sum +
          ((List.range θ).map fun r ↦ d.getD (r + 1) 0).sum = θ * (p - 1) := by
      simpa [tl, List.map_map, Function.comp_def] using sum_comp_pair_digits tl htl_lt
    have hsum_MN : (Nat.digits p (M * (p ^ j - 1))).sum = j * (p - 1) := by
      rw [← hval_ds, digits_ofDigits_sum_eq hp.one_lt hlt_ds]
      simp only [List.sum_append, List.sum_singleton, List.sum_replicate, smul_eq_mul]
      change p - d.getD 0 0 + ((List.range θ).map fun r ↦ p - 1 - d.getD (r + 1) 0).sum +
          (j - θ - 1) * (p - 1) + (d.getD 0 0 - 1) +
          ((List.range θ).map fun r ↦ d.getD (r + 1) 0).sum = j * (p - 1)
      have h1 : (p - d.getD 0 0) + (d.getD 0 0 - 1) = p - 1 := by omega
      have hj_split : 1 + θ + (j - θ - 1) = j := by
        change 1 + ((Nat.digits p M).length - 1) + (j - ((Nat.digits p M).length - 1) - 1) = j
        omega
      calc
        p - d.getD 0 0 + ((List.range θ).map fun r ↦ p - 1 - d.getD (r + 1) 0).sum +
            (j - θ - 1) * (p - 1) + (d.getD 0 0 - 1) +
            ((List.range θ).map fun r ↦ d.getD (r + 1) 0).sum
          = ((p - d.getD 0 0) + (d.getD 0 0 - 1)) +
              (((List.range θ).map fun r ↦ p - 1 - d.getD (r + 1) 0).sum +
                ((List.range θ).map fun r ↦ d.getD (r + 1) 0).sum) +
              (j - θ - 1) * (p - 1) := by ring
        _ = 1 * (p - 1) + θ * (p - 1) + (j - θ - 1) * (p - 1) := by rw [h1, h2, one_mul]
        _ = (1 + θ + (j - θ - 1)) * (p - 1) := by ring
        _ = j * (p - 1) := by rw [hj_split]
    have hkummer := sub_one_mul_multinomialCarries_add_sum_digits hp (fun _ : Fin M ↦ p ^ j - 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hkummer
    rw [← mFoldCarries_def, hsum_MN, sum_digits_prime_pow_sub_one hp j] at hkummer
    have hmul : (p - 1) * mFoldCarries p M (p ^ j - 1) = (p - 1) * ((M - 1) * j) := by
      have hsub : M * (j * (p - 1)) - j * (p - 1) = (p - 1) * ((M - 1) * j) := by
        rw [← Nat.sub_one_mul M (j * (p - 1))]; ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hmul
  rw [hm_eq, mul_comm (p ^ ν) M, mFoldCarries_mul hp M (p ^ ν) (p ^ j - 1),
    mFoldCarries_mul_prime_pow hp ν M (p ^ j - 1), hM_carries, mFoldCarries_prime_pow_fold hp hj ν]
  have hpν : 1 ≤ p ^ ν := Nat.one_le_pow ν p hp.pos
  have hcomb : M - 1 + M * (p ^ ν - 1) = M * p ^ ν - 1 := by
    rw [Nat.mul_sub_one]
    have : M ≤ M * p ^ ν := Nat.le_mul_of_pos_right M hpν
    omega
  calc
    (M - 1) * j + M * ((p ^ ν - 1) * j) = (M - 1 + M * (p ^ ν - 1)) * j := by ring
    _ = (M * p ^ ν - 1) * j := by rw [hcomb]

/-- Combined carry count for all `1 ≤ m ≤ p ^ j` (`1 ≤ j`): the `m`-fold base-`p` addition of
`p ^ j - 1` produces `(m - 1) * j` carries. -/
theorem mFoldCarries_prime_pow_sub_one_of_le_pow {p j m : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hm1 : 1 ≤ m) (hm_ub : m ≤ p ^ j) :
    mFoldCarries p m (p ^ j - 1) = (m - 1) * j := by
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  rcases eq_or_lt_of_le hm_ub with rfl | hlt
  · exact mFoldCarries_prime_pow_fold hp hj j
  · exact mFoldCarries_prime_pow_sub_one hp hj hm1 (by omega)

/-- Adding `A * p ^ j` and `B` in base `p` (`2 ≤ p`) produces zero carries whenever `B < p ^ j`. -/
theorem baseCarries_mul_pow_add_lt {p : ℕ} (hp : 2 ≤ p) (j A B : ℕ) (hB : B < p ^ j) :
    baseCarries p (A * p ^ j) B = 0 := by
  rw [baseCarries_of_two_le hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  simp only [not_le]
  rcases le_or_gt i j with hij | hij
  · have hdvd : p ^ i ∣ p ^ j := pow_dvd_pow p hij
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd A), zero_add]
    exact Nat.mod_lt B (pow_pos (by omega) i)
  · have hpow : p ^ i = p ^ j * p ^ (i - j) := by rw [← pow_add, Nat.add_sub_of_le hij.le]
    have hmodB : B % p ^ i = B :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hB (pow_le_pow_right₀ (by omega) hij.le))
    have hmodA : (A * p ^ j) % p ^ i ≤ p ^ i - p ^ j := by
      rw [mul_comm A (p ^ j), hpow, Nat.mul_mod_mul_left]
      have hpij_pos : 0 < p ^ (i - j) := pow_pos (by omega) (i - j)
      have hmod_lt : A % p ^ (i - j) < p ^ (i - j) := Nat.mod_lt A hpij_pos
      have hlt_rem : A % p ^ (i - j) ≤ p ^ (i - j) - 1 := by omega
      calc
        p ^ j * (A % p ^ (i - j)) ≤ p ^ j * (p ^ (i - j) - 1) := Nat.mul_le_mul_left _ hlt_rem
        _ = p ^ j * p ^ (i - j) - p ^ j := Nat.mul_sub_one (p ^ j) (p ^ (i - j))
    rw [hmodB]
    have hpj_le_pi : p ^ j ≤ p ^ i := pow_le_pow_right₀ (by omega) hij.le
    omega

/-- Pattern-breaking carry count at `m = p ^ j + 1` (`1 ≤ j`): adding a `(p ^ j + 1)`-st copy of
`p ^ j - 1` produces zero additional carries, so
`mFoldCarries p (p ^ j + 1) (p ^ j - 1) = (p ^ j - 1) * j`. -/
theorem mFoldCarries_prime_pow_add_one {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    mFoldCarries p (p ^ j + 1) (p ^ j - 1) = (p ^ j - 1) * j := by
  rw [mFoldCarries_succ, mFoldCarries_prime_pow_fold hp hj j]
  have hlt : p ^ j - 1 < p ^ j := Nat.sub_lt (pow_pos hp.pos j) zero_lt_one
  have hzero : baseCarries p (p ^ j * (p ^ j - 1)) (p ^ j - 1) = 0 := by
    rw [mul_comm (p ^ j) (p ^ j - 1)]
    exact baseCarries_mul_pow_add_lt hp.two_le j (p ^ j - 1) (p ^ j - 1) hlt
  rw [hzero, add_zero]

private lemma sum_digits_mul_pow {p : ℕ} (hp : 1 < p) (A j : ℕ) :
    (Nat.digits p (A * p ^ j)).sum = (Nat.digits p A).sum := by
  have hval : Nat.ofDigits p (List.replicate j 0 ++ Nat.digits p A) = A * p ^ j := by
    rw [Nat.ofDigits_append, Nat.ofDigits_replicate_zero, zero_add, List.length_replicate,
      Nat.ofDigits_digits, mul_comm]
  have hlt : ∀ x ∈ List.replicate j 0 ++ Nat.digits p A, x < p := by
    intro x hx
    rw [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · omega
    · exact Nat.digits_lt_base hp hx
  rw [← hval, digits_ofDigits_sum_eq hp hlt, List.sum_append, List.sum_replicate, smul_eq_mul,
    mul_zero, zero_add]

private lemma sum_digits_add_le_prime {p : ℕ} (hp : p.Prime) (x y : ℕ) :
    (Nat.digits p (x + y)).sum ≤ (Nat.digits p x).sum + (Nat.digits p y).sum := by
  have hk := sub_one_mul_multinomialCarries_add_sum_digits hp ![x, y]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
  omega

private lemma sum_digits_mul_pow_add_eq {p : ℕ} (hp : p.Prime) (j A B : ℕ) (hB : B < p ^ j) :
    (Nat.digits p (A * p ^ j + B)).sum = (Nat.digits p A).sum + (Nat.digits p B).sum := by
  have hk := sub_one_mul_multinomialCarries_add_sum_digits hp ![A * p ^ j, B]
  rw [multinomialCarries_two, baseCarries_mul_pow_add_lt hp.two_le j A B hB, mul_zero,
    zero_add] at hk
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
  rw [hk, sum_digits_mul_pow hp.one_lt A j]

/-- Superadditivity of multi-summand base-`p` carries across $p^j$-aligned digit blocks: for prime
`p`, any `j : ℕ`, and tuples `A, B : Fin k → ℕ` satisfying `B i < p ^ j` for all `i`, the number of
carries in adding `A i * p ^ j + B i` is at least `multinomialCarries p A + multinomialCarries p B`.
-/
theorem multinomialCarries_add_le {p k : ℕ} (hp : p.Prime) (j : ℕ) (A B : Fin k → ℕ)
    (hB : ∀ i, B i < p ^ j) :
    multinomialCarries p A + multinomialCarries p B ≤
      multinomialCarries p (fun i ↦ A i * p ^ j + B i) := by
  let C : Fin k → ℕ := fun i ↦ A i * p ^ j + B i
  have hC_id := sub_one_mul_multinomialCarries_add_sum_digits hp C
  have hA_id := sub_one_mul_multinomialCarries_add_sum_digits hp A
  have hB_id := sub_one_mul_multinomialCarries_add_sum_digits hp B
  have hC_rhs :
      (∑ i : Fin k, (Nat.digits p (C i)).sum) =
        (∑ i : Fin k, (Nat.digits p (A i)).sum) + ∑ i : Fin k, (Nat.digits p (B i)).sum := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ sum_digits_mul_pow_add_eq hp j (A i) (B i) (hB i)
  have hC_sum_eq : (∑ i : Fin k, C i) = (∑ i : Fin k, A i) * p ^ j + ∑ i : Fin k, B i := by
    simp [C, Finset.sum_add_distrib, Finset.sum_mul]
  have hC_sum_le :
      (Nat.digits p (∑ i : Fin k, C i)).sum ≤
        (Nat.digits p (∑ i : Fin k, A i)).sum + (Nat.digits p (∑ i : Fin k, B i)).sum := by
    rw [hC_sum_eq]
    calc
      (Nat.digits p ((∑ i : Fin k, A i) * p ^ j + ∑ i : Fin k, B i)).sum
        ≤ (Nat.digits p ((∑ i : Fin k, A i) * p ^ j)).sum +
            (Nat.digits p (∑ i : Fin k, B i)).sum := sum_digits_add_le_prime hp _ _
      _ = (Nat.digits p (∑ i : Fin k, A i)).sum + (Nat.digits p (∑ i : Fin k, B i)).sum := by
          rw [sum_digits_mul_pow hp.one_lt]
  have hmul_le :
      (p - 1) * (multinomialCarries p A + multinomialCarries p B) ≤
        (p - 1) * multinomialCarries p C := by rw [mul_add]; omega
  exact le_of_mul_le_mul_left hmul_le (Nat.sub_pos_of_lt hp.one_lt)

/-- Specialization of `multinomialCarries_add_le` to `m`-fold base-`p` additions of
`A * p ^ j + B` with `B < p ^ j`. -/
theorem mFoldCarries_add_le {p : ℕ} (hp : p.Prime) (m j A B : ℕ) (hB : B < p ^ j) :
    mFoldCarries p m A + mFoldCarries p m B ≤ mFoldCarries p m (A * p ^ j + B) := by
  rw [mFoldCarries_def, mFoldCarries_def, mFoldCarries_def]
  exact multinomialCarries_add_le hp j (fun _ : Fin m ↦ A) (fun _ : Fin m ↦ B) (fun _ ↦ hB)

/-- Binary specialization of `multinomialCarries_add_le` for two summands
`A₁ * p ^ j + B₁` and `A₂ * p ^ j + B₂` with `B₁, B₂ < p ^ j`. -/
theorem baseCarries_add_le {p : ℕ} (hp : p.Prime) (j A₁ A₂ B₁ B₂ : ℕ)
    (hB₁ : B₁ < p ^ j) (hB₂ : B₂ < p ^ j) :
    baseCarries p A₁ A₂ + baseCarries p B₁ B₂ ≤
      baseCarries p (A₁ * p ^ j + B₁) (A₂ * p ^ j + B₂) := by
  have h := multinomialCarries_add_le hp j ![A₁, A₂] ![B₁, B₂] (Fin.forall_fin_two.mpr ⟨hB₁, hB₂⟩)
  have hfun :
      (fun i : Fin 2 ↦ ![A₁, A₂] i * p ^ j + ![B₁, B₂] i) =
        ![A₁ * p ^ j + B₁, A₂ * p ^ j + B₂] := by
    ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
  simpa [hfun, multinomialCarries_two] using h

/-- Block-partition lower bound for `mFoldCarries`: when `m = ∑ r, c r`, the `m`-fold base-`p`
carries of `N` are at least the sum of the `c r`-fold base-`p` carries across all blocks. -/
theorem multinomialCarries_sum_blocks_le {p k m : ℕ} (hp : p.Prime) (c : Fin k → ℕ)
    (hm : m = ∑ r : Fin k, c r) (N : ℕ) :
    ∑ r : Fin k, mFoldCarries p (c r) N ≤ mFoldCarries p m N := by
  subst hm
  rw [mFoldCarries_sum_eq hp c N]
  exact Nat.le_add_left _ _

/-- Finset-indexed block-partition lower bound for `mFoldCarries`: when `m = ∑ r ∈ s, c r`, the
`m`-fold base-`p` carries of `N` are at least `∑ r ∈ s, mFoldCarries p (c r) N`. -/
theorem mFoldCarries_finset_sum_le {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (c : ι → ℕ)
    {m : ℕ} (hm : m = ∑ r ∈ s, c r) (N : ℕ) :
    ∑ r ∈ s, mFoldCarries p (c r) N ≤ mFoldCarries p m N := by
  subst hm
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, mFoldCarries_add hp]
    omega

end Papers.arxiv_2410_04857
