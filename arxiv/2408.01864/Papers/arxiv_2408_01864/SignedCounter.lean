module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Binomial

/-!
# Signed Counter Function and Alternating Telescoping Sums

Formalization under standard Lean axioms of the signed counter function $z : \mathbb{Z} \to
\mathbb{Z}$, its iteration formulas, and the alternating telescoping sum and interval-shift
identities from Cristian Cobeli, Aaditya Raghavan, and Alexandru Zaharescu, *On the central ball
in a translation invariant involutive field* (`arXiv:2408.01864`, Sections 5.1 and 5.3):

1. **Signed counter function** (`counterSign`, `signedCounter`): the sign map $\epsilon(x)$ sending
   positive integers to $-1$ and nonpositive integers to $1$, together with the signed counter
   $z(x) = \epsilon(x)(|x| + 1)$, its piecewise linear evaluations, absolute value increment
   $|z(x)| = |x| + 1$, and parity shift $z(x) \equiv x + 1 \pmod{2}$.
2. **Sign alternation and iteration formulas** (`signedCounter_ne_zero`, `signedCounter_pos_iff`,
   `signedCounter_neg_iff`, `iterate_signedCounter`, `abs_iterate_signedCounter`): nonvanishing and
   sign-flipping properties of $z$, together with the closed-form $k$-fold composition formula
   $z^{(k)}(x)$ for all $k \ge 0$ (expressed uniformly at $k = 0$ via `Int.negOnePow ((k : ℤ) - 1)`
   on nonpositive inputs).
3. **Alternating telescoping sums and interval-shift identities**
   (`sum_Icc_neg_one_pow_add_one_iterate_of_pos`, `sum_Icc_neg_one_pow_iterate_of_nonpos`,
   `image_add_right_Icc`, `neg_slice_interval_nonpos_eq`, `neg_slice_interval_pos_eq`): closed-form
   evaluation of the finite alternating sums of iterates $\sum_{j=1}^{m} (-1)^{j+1} z^{(j)}(c) - c$
   and $\sum_{j=1}^{m} (-1)^{j} z^{(j)}(c)$ in terms of generalized binomial coefficients
   `Ring.choose`, together with translation identities relating the odd- and even-step interval
   presentations of negative diagonal slices.

## Main declarations

* `Papers.«arxiv-2408.01864».counterSign`,
  `Papers.«arxiv-2408.01864».counterSign_def`,
  `Papers.«arxiv-2408.01864».counterSign_of_pos`,
  `Papers.«arxiv-2408.01864».counterSign_of_nonpos`,
  `Papers.«arxiv-2408.01864».abs_counterSign`
* `Papers.«arxiv-2408.01864».signedCounter`,
  `Papers.«arxiv-2408.01864».signedCounter_def`,
  `Papers.«arxiv-2408.01864».signedCounter_of_pos`,
  `Papers.«arxiv-2408.01864».signedCounter_of_nonpos`,
  `Papers.«arxiv-2408.01864».signedCounter_zero`,
  `Papers.«arxiv-2408.01864».abs_signedCounter`,
  `Papers.«arxiv-2408.01864».signedCounter_modEq`
* `Papers.«arxiv-2408.01864».signedCounter_ne_zero`,
  `Papers.«arxiv-2408.01864».signedCounter_pos_iff`,
  `Papers.«arxiv-2408.01864».signedCounter_neg_iff`
* `Papers.«arxiv-2408.01864».iterate_signedCounter`,
  `Papers.«arxiv-2408.01864».iterate_signedCounter_of_pos`,
  `Papers.«arxiv-2408.01864».iterate_signedCounter_of_nonpos`,
  `Papers.«arxiv-2408.01864».iterate_signedCounter_of_nonpos_of_pos`,
  `Papers.«arxiv-2408.01864».abs_iterate_signedCounter`
* `Papers.«arxiv-2408.01864».sum_Icc_neg_one_pow_add_one_iterate_of_pos`,
  `Papers.«arxiv-2408.01864».sum_Icc_neg_one_pow_iterate_of_nonpos`
* `Papers.«arxiv-2408.01864».image_add_right_Icc`,
  `Papers.«arxiv-2408.01864».neg_slice_interval_nonpos_eq`,
  `Papers.«arxiv-2408.01864».neg_slice_interval_pos_eq`

## Source correspondence

* Section 5.1, definition of $\epsilon$ and $z$ (`\label{epsilonandz}`, lines 1336–1346):
  `counterSign`, `signedCounter`, `abs_signedCounter`, `signedCounter_modEq`.
* Section 5.1, basic properties and $k$-fold iteration of $z$ (`\label{Remarkz}`, `\label{eqzk}`,
  lines 1348–1394): `signedCounter_ne_zero`, `signedCounter_pos_iff`, `signedCounter_neg_iff`,
  `iterate_signedCounter`, `iterate_signedCounter_of_pos`, `iterate_signedCounter_of_nonpos`,
  `iterate_signedCounter_of_nonpos_of_pos`, `abs_iterate_signedCounter`.
* Section 5.3, finite alternating recursion sums and translated integer intervals
  (`\label{characterization}`, `\label{eqChar1}`, `\label{eqChar2}`, lines 588–609 and 1447–1499):
  `sum_Icc_neg_one_pow_add_one_iterate_of_pos`, `sum_Icc_neg_one_pow_iterate_of_nonpos`,
  `image_add_right_Icc`, `neg_slice_interval_nonpos_eq`, `neg_slice_interval_pos_eq`.
-/

public section

namespace Papers.arxiv_2408_01864

/-! ### 1. Signed counter function -/

/-- The sign factor $\epsilon(x)$ equal to $-1$ for $x > 0$ and $1$ for $x \le 0$. -/
def counterSign (x : ℤ) : ℤ :=
  if 0 < x then -1 else 1

/-- Definitional expansion of `counterSign`. -/
theorem counterSign_def (x : ℤ) :
    counterSign x = if 0 < x then -1 else 1 := by
  rfl

@[simp, grind =]
theorem counterSign_of_pos {x : ℤ} (hx : 0 < x) : counterSign x = -1 := by
  rw [counterSign_def, ite_eq_left hx]

@[simp, grind =]
theorem counterSign_of_nonpos {x : ℤ} (hx : x ≤ 0) : counterSign x = 1 := by
  rw [counterSign_def, ite_eq_right (not_lt.mpr hx)]

/-- The sign factor `counterSign x` always has unit absolute value. -/
@[simp, grind =]
theorem abs_counterSign (x : ℤ) : |counterSign x| = 1 := by
  by_cases hx : 0 < x
  · simp [hx]
  · simp [not_lt.mp hx]

/-- The signed counter function $z(x) = \epsilon(x)(|x| + 1)$ on $\mathbb{Z}$. -/
def signedCounter (x : ℤ) : ℤ :=
  counterSign x * (|x| + 1)

/-- Definitional expansion of `signedCounter`. -/
theorem signedCounter_def (x : ℤ) :
    signedCounter x = counterSign x * (|x| + 1) := by
  rfl

@[simp, grind =]
theorem signedCounter_of_pos {x : ℤ} (hx : 0 < x) : signedCounter x = -(x + 1) := by
  rw [signedCounter_def, counterSign_of_pos hx, abs_of_pos hx]
  ring

@[simp, grind =]
theorem signedCounter_of_nonpos {x : ℤ} (hx : x ≤ 0) : signedCounter x = 1 - x := by
  rw [signedCounter_def, counterSign_of_nonpos hx, abs_of_nonpos hx]
  ring

/-- Evaluating `signedCounter` at $0$ yields $1$. -/
theorem signedCounter_zero : signedCounter 0 = 1 := by
  simp

/-- Applying `signedCounter` increases the absolute value by $1$. -/
@[simp, grind =]
theorem abs_signedCounter (x : ℤ) : |signedCounter x| = |x| + 1 := by
  have hpos : 0 ≤ |x| + 1 := by positivity
  rw [signedCounter_def, abs_mul, abs_counterSign, one_mul, abs_of_nonneg hpos]

/-- Applying `signedCounter` flips parity: $z(x) \equiv x + 1 \pmod{2}$. -/
theorem signedCounter_modEq (x : ℤ) : signedCounter x ≡ x + 1 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  by_cases hx : 0 < x
  · rw [signedCounter_of_pos hx]
    exact ⟨x + 1, by ring⟩
  · rw [signedCounter_of_nonpos (not_lt.mp hx)]
    exact ⟨x, by ring⟩

/-! ### 2. Sign alternation and iteration formulas -/

/-- The signed counter function `signedCounter` never vanishes on $\mathbb{Z}$. -/
theorem signedCounter_ne_zero (x : ℤ) : signedCounter x ≠ 0 := by
  intro h
  have habs := abs_signedCounter x
  rw [h, abs_zero] at habs
  have hnn : 0 ≤ |x| := abs_nonneg x
  linarith

/-- `signedCounter x` is positive if and only if $x \le 0$. -/
@[simp, grind =]
theorem signedCounter_pos_iff {x : ℤ} : 0 < signedCounter x ↔ x ≤ 0 := by
  by_cases hx : 0 < x
  · rw [signedCounter_of_pos hx]
    omega
  · have hle : x ≤ 0 := not_lt.mp hx
    rw [signedCounter_of_nonpos hle]
    omega

/-- `signedCounter x` is negative if and only if $0 < x$. -/
@[simp, grind =]
theorem signedCounter_neg_iff {x : ℤ} : signedCounter x < 0 ↔ 0 < x := by
  by_cases hx : 0 < x
  · rw [signedCounter_of_pos hx]
    omega
  · have hle : x ≤ 0 := not_lt.mp hx
    rw [signedCounter_of_nonpos hle]
    omega

/-- Closed-form $k$-fold iteration of `signedCounter` on positive integer inputs. -/
theorem iterate_signedCounter_of_pos (k : ℕ) {x : ℤ} (hx : 0 < x) :
    signedCounter^[k] x = (-1 : ℤ) ^ k * (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hxk : 0 < x + (k : ℤ) := by omega
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hp : (-1 : ℤ) ^ (2 * m) = 1 := by simp
      have hpos : 0 < (-1 : ℤ) ^ (2 * m) * (x + ↑(2 * m)) := by rw [hp, one_mul]; exact hxk
      rw [signedCounter_of_pos hpos, hp, pow_succ, hp]
      push_cast
      ring
    · have hp : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
      have hle : (-1 : ℤ) ^ (2 * m + 1) * (x + ↑(2 * m + 1)) ≤ 0 := by
        rw [hp]
        linarith
      rw [signedCounter_of_nonpos hle, hp, pow_succ, hp]
      push_cast
      ring

/-- Closed-form $k$-fold iteration of `signedCounter` on nonpositive integer inputs for all
$k \ge 0$, using `Int.negOnePow ((k : ℤ) - 1)` so that $k = 0$ evaluates cleanly to $x$. -/
theorem iterate_signedCounter_of_nonpos (k : ℕ) {x : ℤ} (hx : x ≤ 0) :
    signedCounter^[k] x = (Int.negOnePow ((k : ℤ) - 1) : ℤ) * (-x + k) := by
  cases k with
  | zero =>
    simp
  | succ k =>
    rw [Function.iterate_succ_apply, signedCounter_of_nonpos hx]
    have h1x : 0 < 1 - x := by omega
    rw [iterate_signedCounter_of_pos k h1x]
    have hpow : (Int.negOnePow ((↑(k + 1) : ℤ) - 1) : ℤ) = (-1 : ℤ) ^ k := by
      have hsub : ((↑(k + 1) : ℤ) - 1) = (k : ℤ) := by omega
      rw [hsub, Int.coe_negOnePow_natCast]
    rw [hpow]
    push_cast
    ring

/-- Closed-form $k$-fold iteration of `signedCounter` for every $k \in \mathbb{N}$ and
$x \in \mathbb{Z}$. -/
theorem iterate_signedCounter (k : ℕ) (x : ℤ) :
    signedCounter^[k] x =
      if 0 < x then (-1 : ℤ) ^ k * (x + k)
      else (Int.negOnePow ((k : ℤ) - 1) : ℤ) * (-x + k) := by
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, iterate_signedCounter_of_pos k hx]
  · rw [ite_eq_right hx, iterate_signedCounter_of_nonpos k (not_lt.mp hx)]

/-- Closed-form $k$-fold iteration of `signedCounter` on nonpositive integer inputs for $k \ge 1$
with natural-number exponent $k - 1$. -/
theorem iterate_signedCounter_of_nonpos_of_pos {k : ℕ} (hk : 1 ≤ k) {x : ℤ} (hx : x ≤ 0) :
    signedCounter^[k] x = (-1 : ℤ) ^ (k - 1) * (-x + k) := by
  rw [iterate_signedCounter_of_nonpos k hx]
  have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hsub, Int.coe_negOnePow_natCast]

/-- Iterating `signedCounter` $k$ times increases the absolute value by $k$. -/
@[simp, grind =]
theorem abs_iterate_signedCounter (k : ℕ) (x : ℤ) :
    |signedCounter^[k] x| = |x| + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', abs_signedCounter, ih]
    push_cast
    ring

/-! ### 3. Alternating telescoping sums and interval-shift identities -/

private lemma int_ring_choose_two (z : ℤ) : 2 * Ring.choose z 2 = z * (z - 1) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose z 2
  rw [Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [← h, descPochhammer_succ_right, descPochhammer_one]
  simp [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X]

private lemma ring_choose_add_one_two (z : ℤ) :
    Ring.choose (z + 1) 2 = Ring.choose z 2 + z := by
  have h := Ring.choose_succ_succ z 1
  rw [Ring.choose_one_right] at h
  linarith

/-- Closed-form evaluation of the alternating sum
$\big(\sum_{j=1}^{m} (-1)^{j+1} z^{(j)}(c)\big) - c$ for positive $c$. -/
theorem sum_Icc_neg_one_pow_add_one_iterate_of_pos {c : ℤ} (hc : 0 < c) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (j + 1) * signedCounter^[j] c) - c =
      -c * (m + 1) - Ring.choose ((m : ℤ) + 1) 2 := by
  induction m with
  | zero =>
    have hc1 : Ring.choose (1 : ℤ) 2 = 0 := by
      have h := int_ring_choose_two 1
      omega
    simp [hc1]
  | succ m ih =>
    have hinsert : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hinsert, Finset.sum_insert hnotmem]
    have hterm :
        (-1 : ℤ) ^ (m + 1 + 1) * signedCounter^[m + 1] c = -(c + (m : ℤ) + 1) := by
      rw [iterate_signedCounter_of_pos (m + 1) hc]
      have hpow : (-1 : ℤ) ^ (m + 1 + 1) * (-1 : ℤ) ^ (m + 1) = -1 := by
        rw [← pow_add]
        have hodd : Odd ((m + 1 + 1) + (m + 1)) := ⟨m + 1, by ring⟩
        exact hodd.neg_one_pow
      calc
        (-1 : ℤ) ^ (m + 1 + 1) * ((-1 : ℤ) ^ (m + 1) * (c + ↑(m + 1)))
            = ((-1 : ℤ) ^ (m + 1 + 1) * (-1 : ℤ) ^ (m + 1)) * (c + ↑(m + 1)) := by ring
        _ = -1 * (c + ↑(m + 1)) := by rw [hpow]
        _ = -(c + (m : ℤ) + 1) := by push_cast; ring
    have hchoose : Ring.choose ((↑(m + 1) : ℤ) + 1) 2 =
        Ring.choose ((m : ℤ) + 1) 2 + ((m : ℤ) + 1) := by
      push_cast
      exact ring_choose_add_one_two ((m : ℤ) + 1)
    rw [hterm, hchoose]
    push_cast at ih ⊢
    linarith

/-- Closed-form evaluation of the alternating sum $\sum_{j=1}^{m} (-1)^{j} z^{(j)}(c)$ for
nonpositive $c$. -/
theorem sum_Icc_neg_one_pow_iterate_of_nonpos {c : ℤ} (hc : c ≤ 0) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ j * signedCounter^[j] c =
      c * m - Ring.choose ((m : ℤ) + 1) 2 := by
  induction m with
  | zero =>
    have hc1 : Ring.choose (1 : ℤ) 2 = 0 := by
      have h := int_ring_choose_two 1
      omega
    simp [hc1]
  | succ m ih =>
    have hinsert : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hinsert, Finset.sum_insert hnotmem, ih]
    have hterm :
        (-1 : ℤ) ^ (m + 1) * signedCounter^[m + 1] c = c - (m : ℤ) - 1 := by
      rw [iterate_signedCounter_of_nonpos_of_pos (Nat.le_add_left 1 m) hc, Nat.add_sub_cancel]
      have hpow : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ m = -1 := by
        rw [← pow_add]
        have hodd : Odd ((m + 1) + m) := ⟨m, by ring⟩
        exact hodd.neg_one_pow
      calc
        (-1 : ℤ) ^ (m + 1) * ((-1 : ℤ) ^ m * (-c + ↑(m + 1)))
            = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ m) * (-c + ↑(m + 1)) := by ring
        _ = -1 * (-c + ↑(m + 1)) := by rw [hpow]
        _ = c - (m : ℤ) - 1 := by push_cast; ring
    have hchoose : Ring.choose ((↑(m + 1) : ℤ) + 1) 2 =
        Ring.choose ((m : ℤ) + 1) 2 + ((m : ℤ) + 1) := by
      push_cast
      exact ring_choose_add_one_two ((m : ℤ) + 1)
    rw [hterm, hchoose]
    push_cast
    ring

/-- Right-translating a closed integer interval `Set.Icc a b` by `t` shifts both endpoints by
`t`. -/
@[grind =]
theorem image_add_right_Icc (a b t : ℤ) :
    (· + t) '' Set.Icc a b = Set.Icc (a + t) (b + t) :=
  Set.image_add_const_Icc t a b

/-- Equivalence between the odd- and even-$k$ translated interval presentations of negative
diagonal slices when $-c = r - 2k$. -/
theorem neg_slice_interval_nonpos_eq {r c k : ℤ} (hck : -c = r - 2 * k) :
    (· + (c * (k - 1) - Ring.choose k 2)) '' Set.Icc (k - r) (-1) =
      (· + (c * k - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1) := by
  rw [image_add_right_Icc, image_add_right_Icc, ring_choose_add_one_two]
  congr 1 <;> linarith

/-- Equivalence between the even- and odd-$k$ translated interval presentations of negative
diagonal slices when $c = r - 2k$. -/
theorem neg_slice_interval_pos_eq {r c k : ℤ} (hck : c = r - 2 * k) :
    (· + (-c * k - Ring.choose k 2)) '' Set.Icc (k - r) (-1) =
      (· + (-c * (k + 1) - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1) := by
  rw [image_add_right_Icc, image_add_right_Icc, ring_choose_add_one_two]
  congr 1 <;> linarith

end Papers.arxiv_2408_01864
