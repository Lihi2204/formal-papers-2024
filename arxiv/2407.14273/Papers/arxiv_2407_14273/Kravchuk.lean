module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Balasubramanian, Krishna Kaipa,
   Himanshi Khurana, "On the cardinality of matrices with prescribed rank and partial trace over
   a finite field", arXiv:2407.14273v2, https://arxiv.org/abs/2407.14273v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2407_14273.Basic

/-!
# $q$-Kravchuk Polynomials, Delsarte Formula, and Beelen–Ghorpade Formula (`arXiv:2407.14273`)

Algebraic equivalence of the two $q$-Kravchuk representations $F_c(k, r, m)$ and their
specialization to the Delsarte and Beelen–Ghorpade formulas for signed partial-trace differences
(`arXiv:2407.14273`, Section 4.1 of `cardinality.tex`).

## Main declarations

- `qBinom_mul_qBinom`: Gaussian $q$-binomial absorption identity over any semiring.
- `Matrix.qKravchukDelsarte`, `Matrix.qKravchuk`, `Matrix.qKravchuk_eq_qKravchukDelsarte`,
  `Matrix.qKravchukPoly`, `Matrix.qKravchukPoly_eval`, `Matrix.qKravchukPoly_eq_delsarte`,
  `Matrix.qKravchukPoly_eval_delsarte`: both $q$-Kravchuk forms and $\mathbb{R}[X]$ realization.
- `Matrix.delsarteTraceDiff`, `Matrix.delsarteTraceDiff_eq_sum_range`,
  `Matrix.delsarteTraceDiff_eq_qKravchukDelsarte`,
  `Matrix.delsarteTraceDiff_rat_eq_qKravchukDelsarte`, `Matrix.traceDiffFormula_eq_qKravchuk`,
  `Matrix.traceDiffFormula_rat_eq_qKravchuk`, `Matrix.traceDiffFormula_eq_delsarte`,
  `Matrix.traceDiff_eq_delsarte`, `Matrix.traceDiff_eq_delsarte_of_le`,
  `Matrix.traceDiff_rat_eq_qKravchuk`, `Matrix.traceDiff_rat_eq_qKravchukDelsarte`: Delsarte's
  signed trace-difference formula.
- `Matrix.beelenGhorpadeTraceDiff`, `Matrix.beelenGhorpadeTraceDiff_eq_sum_ite`,
  `Matrix.beelenGhorpadeTraceDiff_eq_sum_range_rank`, `Matrix.delsarteTraceDiff_eq_beelenGhorpade`,
  `Matrix.traceDiffFormula_eq_beelenGhorpade`, `Matrix.traceDiff_eq_beelenGhorpade`,
  `Matrix.traceDiff_eq_beelenGhorpade_of_le`: Beelen–Ghorpade trace-difference formula.
- `Matrix.traceDiff_two_three_two_one_zmod_two`, `Matrix.traceDiff_three_two_two_one_zmod_two`,
  `Matrix.qKravchukPoly_one_two_three`: concrete finite-field and polynomial witnesses.

## Source correspondence (`cardinality.tex`, Section 4.1)

- `\eqref{eq:gmnrk_Delsarte}`: `Matrix.delsarteTraceDiff`, `Matrix.traceDiffFormula_eq_delsarte`,
  `Matrix.traceDiff_eq_delsarte`, `Matrix.traceDiff_eq_delsarte_of_le`.
- `\eqref{eq:gmnrk_Beelen_Ghorpade}`: `Matrix.beelenGhorpadeTraceDiff`,
  `Matrix.delsarteTraceDiff_eq_beelenGhorpade`, `Matrix.traceDiffFormula_eq_beelenGhorpade`,
  `Matrix.traceDiff_eq_beelenGhorpade`, `Matrix.traceDiff_eq_beelenGhorpade_of_le`.
- $q$-Kravchuk $F_c(k, r, m)$: `Matrix.qKravchukDelsarte`, `Matrix.qKravchuk`,
  `Matrix.qKravchuk_eq_qKravchukDelsarte`, `Matrix.qKravchukPoly`,
  `Matrix.qKravchukPoly_eq_delsarte`, `Matrix.traceDiff_rat_eq_qKravchuk`,
  `Matrix.traceDiff_rat_eq_qKravchukDelsarte`.

-/

@[expose] public section

namespace Papers.arxiv_2407_14273

open Matrix

section QBinomialIdentity

/-- Gaussian $q$-binomial absorption identity over any semiring $R$:
for $c \le b$, $\binom{a}{b}_q \binom{b}{c}_q = \binom{a}{c}_q \binom{a - c}{b - c}_q$. -/
theorem qBinom_mul_qBinom {R : Type*} [Semiring R] (q : R) {a b c : ℕ} (hcb : c ≤ b) :
    qBinom q a b * qBinom q b c = qBinom q a c * qBinom q (a - c) (b - c) := by
  induction a generalizing b c with
  | zero =>
    rcases eq_or_ne b 0 with rfl | hb
    · obtain rfl : c = 0 := Nat.eq_zero_of_le_zero hcb; simp
    · rcases eq_or_ne c 0 with rfl | hc
      · simp [qBinom_eq_zero_of_lt q (Nat.pos_of_ne_zero hb)]
      · simp [qBinom_eq_zero_of_lt q (Nat.pos_of_ne_zero hb),
          qBinom_eq_zero_of_lt q (Nat.pos_of_ne_zero hc)]
  | succ a ih =>
    cases c with
    | zero => simp
    | succ c =>
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hcb' : c ≤ b := Nat.le_of_succ_le_succ hcb
      rcases eq_or_lt_of_le hcb' with rfl | hcb_lt
      · simp
      · rcases le_or_gt (c + 1) a with hca | hac
        · have hhead : qBinom q a (b + 1) * qBinom q (b + 1) (c + 1) =
              qBinom q a (c + 1) * qBinom q (a - (c + 1)) (b - c) := by
            rcases le_or_gt (b + 1) a with hba | hab
            · simpa only [show b + 1 - (c + 1) = b - c by omega] using
                ih (b := b + 1) (c := c + 1) hcb
            · rw [qBinom_eq_zero_of_lt q hab, zero_mul,
                qBinom_eq_zero_of_lt q (by omega : a - (c + 1) < b - c), mul_zero]
          have hstep : q ^ (b + 1) * (qBinom q a (c + 1) * qBinom q (a - (c + 1)) (b - c)) +
              q ^ (c + 1) * (qBinom q a (c + 1) * qBinom q (a - (c + 1)) (b - (c + 1))) =
              (q ^ (c + 1) * qBinom q a (c + 1)) * qBinom q (a - c) (b - c) := by
            rw [show b + 1 = (c + 1) + (b - c) by omega, pow_add, mul_assoc (q ^ (c + 1)),
              ← mul_assoc (q ^ (b - c)), commute_pow_qBinom q (b - c) a (c + 1),
              mul_assoc (qBinom q a (c + 1)), ← mul_add (q ^ (c + 1)),
              ← mul_add (qBinom q a (c + 1)), ← mul_assoc (q ^ (c + 1)),
              show a - c = (a - (c + 1)) + 1 by omega,
              show b - c = (b - (c + 1)) + 1 by omega, qBinom_succ_succ]
          rw [qBinom_succ_succ, add_mul, mul_assoc (q ^ (b + 1)), hhead, qBinom_succ_succ q b c,
            mul_add, ← mul_assoc (qBinom q a b), (commute_pow_qBinom q (c + 1) a b).symm,
            mul_assoc (q ^ (c + 1)), ih (b := b) (c := c + 1) hcb_lt, ih (b := b) (c := c) hcb',
            ← add_assoc, hstep, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub,
            qBinom_succ_succ, add_mul]
        · rw [qBinom_eq_zero_of_lt q (by omega : a + 1 < b + 1), zero_mul,
            qBinom_eq_zero_of_lt q (by omega : a + 1 - (c + 1) < b + 1 - (c + 1)), mul_zero]

end QBinomialIdentity

section QKravchuk

/-- Delsarte representation of the $q$-Kravchuk polynomial $F_c(k, r, m)$ over a commutative
ring $R$:
$\sum_{i=0}^r (-1)^{r-i} (c q^m)^i q^{\binom{r-i}{2}} \binom{m-i}{m-r}_q \binom{m-k}{i}_q$. -/
def qKravchukDelsarte {R : Type*} [CommRing R] (q c : R) (k r m : ℕ) : R :=
  ∑ i ∈ Finset.range (r + 1),
    (-1 : R) ^ (r - i) * (c * q ^ m) ^ i * q ^ ((r - i).choose 2) *
      qBinom q (m - i) (m - r) * qBinom q (m - k) i

/-- Definitional unfolding of `Matrix.qKravchukDelsarte`. -/
theorem qKravchukDelsarte_def {R : Type*} [CommRing R] (q c : R) (k r m : ℕ) :
    qKravchukDelsarte q c k r m =
      ∑ i ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - i) * (c * q ^ m) ^ i * q ^ ((r - i).choose 2) *
          qBinom q (m - i) (m - r) * qBinom q (m - k) i := rfl

/-- At rank $r = 0$, `Matrix.qKravchukDelsarte q c k 0 m = 1`. -/
@[simp, grind =]
theorem qKravchukDelsarte_zero_rank {R : Type*} [CommRing R] (q c : R) (k m : ℕ) :
    qKravchukDelsarte q c k 0 m = 1 := by simp [qKravchukDelsarte_def]

/-- Ring homomorphisms commute with `Matrix.qKravchukDelsarte`. -/
theorem map_qKravchukDelsarte {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q c : R) (k r m : ℕ) :
    f (qKravchukDelsarte q c k r m) = qKravchukDelsarte (f q) (f c) k r m := by
  rw [qKravchukDelsarte_def, qKravchukDelsarte_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RingHom.map_qBinom]

/-- Balasubramanian–Kaipa–Khurana representation of the $q$-Kravchuk polynomial $F_c(k, r, m)$
over a commutative ring $R$:
$\sum_{i=0}^r (-1)^i q^{\binom{i}{2}} \binom{k}{i}_q \binom{m-k}{r-i}_q
\prod_{t=0}^{r-i-1} (c q^m - q^{k+t})$. -/
def qKravchuk {R : Type*} [CommRing R] (q c : R) (k r m : ℕ) : R :=
  ∑ i ∈ Finset.range (r + 1),
    (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q k i * qBinom q (m - k) (r - i) *
      ∏ t ∈ Finset.range (r - i), (c * q ^ m - q ^ (k + t))

/-- Definitional unfolding of `Matrix.qKravchuk`. -/
theorem qKravchuk_def {R : Type*} [CommRing R] (q c : R) (k r m : ℕ) :
    qKravchuk q c k r m =
      ∑ i ∈ Finset.range (r + 1),
        (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q k i * qBinom q (m - k) (r - i) *
          ∏ t ∈ Finset.range (r - i), (c * q ^ m - q ^ (k + t)) := rfl

/-- At rank $r = 0$, `Matrix.qKravchuk q c k 0 m = 1`. -/
@[simp, grind =]
theorem qKravchuk_zero_rank {R : Type*} [CommRing R] (q c : R) (k m : ℕ) :
    qKravchuk q c k 0 m = 1 := by simp [qKravchuk_def]

/-- Ring homomorphisms commute with `Matrix.qKravchuk`. -/
theorem map_qKravchuk {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q c : R) (k r m : ℕ) :
    f (qKravchuk q c k r m) = qKravchuk (f q) (f c) k r m := by
  rw [qKravchuk_def, qKravchuk_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RingHom.map_qBinom]

private lemma choose_two_add_sub {i a : ℕ} (hi : i ≤ a) :
    i.choose 2 + (a - i).choose 2 + i * (a - i) = a.choose 2 := by
  have h2 : ∀ n : ℕ, 2 * n.choose 2 + n = n * n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have := h2 i; have := h2 d; have := h2 (i + d)
  rw [Nat.add_sub_cancel_left]; nlinarith

private lemma sum_range_swap_sub {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (r + 1), ∑ u ∈ Finset.range (r - i + 1), f i u =
      ∑ u ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - u + 1), f i u := by
  have hfilt : ∀ {a : ℕ}, a ≤ r → ∀ g : ℕ → M, ∑ b ∈ Finset.range (r - a + 1), g b =
      ∑ b ∈ Finset.range (r + 1), if a + b ≤ r then g b else 0 := fun ha g ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl fun i hi ↦ hfilt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun u hu ↦ by
    rw [hfilt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) _]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [add_comm]

private lemma prod_sub_mul_pow_reflect {R : Type*} [CommRing R] (X Y q : R) (d : ℕ) :
    (∏ t ∈ Finset.range d, (X - Y * q ^ t)) =
      ∑ u ∈ Finset.range (d + 1),
        (-1 : R) ^ (d - u) * q ^ ((d - u).choose 2) * qBinom q d u * X ^ u * Y ^ (d - u) := by
  rw [prod_sub_mul_pow_eq_sum_qBinom X Y q d, ← Finset.sum_range_reflect (fun j ↦
    (-1 : R) ^ j * q ^ (j.choose 2) * qBinom q d j * X ^ (d - j) * Y ^ j) (d + 1)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hud : u ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  rw [Nat.add_sub_cancel, show d - (d - u) = u by omega, qBinom_symm q hud]

private lemma qKravchuk_general_eq {R : Type*} [CommRing R] (q X : R) {k r m : ℕ}
    (hk : k ≤ m) (hr : r ≤ m) :
    (∑ i ∈ Finset.range (r + 1),
      (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q k i * qBinom q (m - k) (r - i) *
        ∏ t ∈ Finset.range (r - i), (X - q ^ (k + t))) =
      ∑ u ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - u) * X ^ u * q ^ ((r - u).choose 2) *
          qBinom q (m - u) (m - r) * qBinom q (m - k) u := by
  have hexp : ∀ i ∈ Finset.range (r + 1),
      (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q k i * qBinom q (m - k) (r - i) *
          ∏ t ∈ Finset.range (r - i), (X - q ^ (k + t)) =
        ∑ u ∈ Finset.range (r - i + 1),
          (-1 : R) ^ (r - u) * X ^ u * qBinom q (m - k) u *
            (q ^ (i.choose 2 + (r - u - i).choose 2 + k * (r - u - i)) *
              qBinom q k i * qBinom q (m - k - u) (r - u - i)) := fun i hi ↦ by
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show ∏ t ∈ Finset.range (r - i), (X - q ^ (k + t)) =
        ∏ t ∈ Finset.range (r - i), (X - q ^ k * q ^ t) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [pow_add], prod_sub_mul_pow_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' : u ≤ r - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hmul : qBinom q (m - k) (r - i) * qBinom q (r - i) u =
        qBinom q (m - k) u * qBinom q (m - k - u) (r - u - i) := by
      rw [qBinom_mul_qBinom q hu', show r - i - u = r - u - i by omega]
    have hsign : (-1 : R) ^ i * (-1 : R) ^ (r - i - u) = (-1 : R) ^ (r - u) := by
      rw [← pow_add, show i + (r - i - u) = r - u by omega]
    rw [show (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q k i * qBinom q (m - k) (r - i) *
          ((-1 : R) ^ (r - i - u) * q ^ ((r - i - u).choose 2) * qBinom q (r - i) u *
            X ^ u * (q ^ k) ^ (r - i - u)) =
          ((-1 : R) ^ i * (-1 : R) ^ (r - i - u)) * X ^ u *
            (qBinom q (m - k) (r - i) * qBinom q (r - i) u) *
            ((q ^ (i.choose 2) * q ^ ((r - i - u).choose 2) * q ^ (k * (r - i - u))) *
              qBinom q k i) by rw [← pow_mul]; ring,
      hsign, hmul, ← pow_add, ← pow_add, show r - i - u = r - u - i by omega]; ring
  rw [Finset.sum_congr rfl hexp, sum_range_swap_sub]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  rw [← Finset.mul_sum]
  rcases le_or_gt u (m - k) with humk | hgt
  · have hterm :
        (∑ i ∈ Finset.range (r - u + 1),
          q ^ (i.choose 2 + (r - u - i).choose 2 + k * (r - u - i)) *
            qBinom q k i * qBinom q (m - k - u) (r - u - i)) =
          ∑ i ∈ Finset.range (r - u + 1), q ^ ((r - u).choose 2) *
            (q ^ ((k - i) * (r - u - i)) * qBinom q k i * qBinom q (m - k - u) (r - u - i)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hiu : i ≤ r - u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases le_or_gt i k with hik | hki
        · have hch := choose_two_add_sub hiu
          rw [show i.choose 2 + (r - u - i).choose 2 + k * (r - u - i) =
              (r - u).choose 2 + (k - i) * (r - u - i) by
            rw [show k * (r - u - i) = (k - i) * (r - u - i) + i * (r - u - i) by
              rw [← Nat.add_mul, Nat.sub_add_cancel hik]]; omega, pow_add]; ring
        · simp [qBinom_eq_zero_of_lt q hki]
    rw [hterm, ← Finset.mul_sum, ← qBinom_add_eq_sum q k (m - k - u) (r - u),
      show k + (m - k - u) = m - u by omega,
      ← qBinom_symm q (by omega : m - r ≤ m - u), show m - u - (m - r) = r - u by omega]; ring
  · simp [qBinom_eq_zero_of_lt q hgt]

/-- Equivalence of the two $q$-Kravchuk representations over any commutative ring $R$
when $k \le m$ and $r \le m$. -/
theorem qKravchuk_eq_qKravchukDelsarte {R : Type*} [CommRing R] (q c : R) {k r m : ℕ}
    (hk : k ≤ m) (hr : r ≤ m) :
    qKravchuk q c k r m = qKravchukDelsarte q c k r m := by
  rw [qKravchuk_def, qKravchukDelsarte_def]
  exact qKravchuk_general_eq q (c * q ^ m) hk hr

/-- Polynomial realization $F_c(k, r, m) \in \mathbb{R}[X]$ of the $q$-Kravchuk polynomial. -/
noncomputable def qKravchukPoly (c : ℝ) (k r m : ℕ) : Polynomial ℝ :=
  qKravchuk Polynomial.X (Polynomial.C c) k r m

/-- Definitional unfolding of `Matrix.qKravchukPoly`. -/
theorem qKravchukPoly_def (c : ℝ) (k r m : ℕ) :
    qKravchukPoly c k r m = qKravchuk Polynomial.X (Polynomial.C c) k r m := rfl

/-- At rank $r = 0$, `Matrix.qKravchukPoly c k 0 m = 1`. -/
@[simp, grind =]
theorem qKravchukPoly_zero_rank (c : ℝ) (k m : ℕ) : qKravchukPoly c k 0 m = 1 := by
  rw [qKravchukPoly_def, qKravchuk_zero_rank]

/-- Evaluating `Matrix.qKravchukPoly c k r m` at $q$ gives `Matrix.qKravchuk q c k r m`. -/
@[simp, grind =]
theorem qKravchukPoly_eval (c q : ℝ) (k r m : ℕ) :
    (qKravchukPoly c k r m).eval q = qKravchuk q c k r m := by
  rw [qKravchukPoly_def, ← Polynomial.coe_evalRingHom, map_qKravchuk]; simp

/-- Delsarte form of `Matrix.qKravchukPoly c k r m` when $k \le m$ and $r \le m$. -/
theorem qKravchukPoly_eq_delsarte (c : ℝ) {k r m : ℕ} (hk : k ≤ m) (hr : r ≤ m) :
    qKravchukPoly c k r m = qKravchukDelsarte Polynomial.X (Polynomial.C c) k r m :=
  qKravchuk_eq_qKravchukDelsarte Polynomial.X (Polynomial.C c) hk hr

/-- Evaluating `Matrix.qKravchukPoly c k r m` at $q$ gives `qKravchukDelsarte` ($k, r \le m$). -/
theorem qKravchukPoly_eval_delsarte (c q : ℝ) {k r m : ℕ} (hk : k ≤ m) (hr : r ≤ m) :
    (qKravchukPoly c k r m).eval q = qKravchukDelsarte q c k r m := by
  rw [qKravchukPoly_eval, qKravchuk_eq_qKravchukDelsarte q c hk hr]

end QKravchuk

section DelsarteFormula

/-- Delsarte's signed-sum formula for $g_{m \times n, r, k}$:
$\sum_{i=0}^m (-1)^{r-i} q^{i n + \binom{r-i}{2}} \binom{m-i}{m-r}_q \binom{m-k}{i}_q$. -/
def delsarteTraceDiff (q m n r k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1),
    (-1 : ℤ) ^ (r - i) * (q : ℤ) ^ (i * n + (r - i).choose 2) *
      qBinom (q : ℤ) (m - i) (m - r) * qBinom (q : ℤ) (m - k) i

/-- Definitional unfolding of `Matrix.delsarteTraceDiff`. -/
theorem delsarteTraceDiff_def (q m n r k : ℕ) :
    delsarteTraceDiff q m n r k =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (r - i) * (q : ℤ) ^ (i * n + (r - i).choose 2) *
          qBinom (q : ℤ) (m - i) (m - r) * qBinom (q : ℤ) (m - k) i := rfl

/-- Truncation of `Matrix.delsarteTraceDiff` to $0 \le i \le r$ when $r \le m$. -/
theorem delsarteTraceDiff_eq_sum_range {q m n r k : ℕ} (hr : r ≤ m) :
    delsarteTraceDiff q m n r k =
      ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - i) * (q : ℤ) ^ (i * n + (r - i).choose 2) *
          qBinom (q : ℤ) (m - i) (m - r) * qBinom (q : ℤ) (m - k) i := by
  rw [delsarteTraceDiff_def]
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun i hi hni ↦ by
    rw [Finset.mem_range] at hi hni
    rw [qBinom_eq_zero_of_lt (q : ℤ) (by omega : m - i < m - r), mul_zero, zero_mul]).symm

/-- At rank $r = 0$, `Matrix.delsarteTraceDiff q m n 0 k = 1`. -/
@[simp, grind =]
theorem delsarteTraceDiff_zero_rank (q m n k : ℕ) : delsarteTraceDiff q m n 0 k = 1 := by
  rw [delsarteTraceDiff_eq_sum_range (Nat.zero_le m)]; simp

/-- Integer $q$-Kravchuk form of `Matrix.delsarteTraceDiff` when $r \le m$ and $m \le n$. -/
theorem delsarteTraceDiff_eq_qKravchukDelsarte {q m n r k : ℕ} (hr : r ≤ m) (hmn : m ≤ n) :
    delsarteTraceDiff q m n r k = qKravchukDelsarte (q : ℤ) ((q : ℤ) ^ (n - m)) k r m := by
  rw [delsarteTraceDiff_eq_sum_range hr, qKravchukDelsarte_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← pow_add, Nat.sub_add_cancel hmn, ← pow_mul, mul_comm i n, pow_add]; ring

private lemma zpow_sub_mul_pow_cast {q m n : ℕ} (hq : q ≠ 0) :
    (q : ℚ) ^ ((n : ℤ) - m) * (q : ℚ) ^ m = (q : ℚ) ^ n := by
  rw [← zpow_natCast (q : ℚ) m, ← zpow_add₀ (Nat.cast_ne_zero.mpr hq), sub_add_cancel, zpow_natCast]

private lemma cast_int_qBinom_rat (q a b : ℕ) :
    ((qBinom (q : ℤ) a b : ℤ) : ℚ) = qBinom (q : ℚ) a b := by
  simpa using RingHom.map_qBinom (Int.castRingHom ℚ) (q : ℤ) a b

/-- Rational $q$-Kravchuk form of `Matrix.delsarteTraceDiff` when $r \le m$ and $q \ne 0$. -/
theorem delsarteTraceDiff_rat_eq_qKravchukDelsarte {q m n r k : ℕ} (hr : r ≤ m) (hq : q ≠ 0) :
    (delsarteTraceDiff q m n r k : ℚ) =
      qKravchukDelsarte (q : ℚ) ((q : ℚ) ^ ((n : ℤ) - m)) k r m := by
  rw [delsarteTraceDiff_eq_sum_range hr, qKravchukDelsarte_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      cast_int_qBinom_rat, zpow_sub_mul_pow_cast hq, ← pow_mul, mul_comm n i, pow_add]; ring

private lemma rankCount_cast_int_eq {q a b s : ℕ} (hq : 1 ≤ q) :
    (rankCount q a b s : ℤ) =
      qBinom (q : ℤ) a s * ∏ t ∈ Finset.range s, ((q : ℤ) ^ b - (q : ℤ) ^ t) := by
  have hqb : ((qBinom q a s : ℕ) : ℤ) = qBinom (q : ℤ) a s := by
    simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℤ) q a s
  rw [rankCount_eq_qBinom_mul_prod, Nat.cast_mul, hqb]; congr 1
  rcases le_or_gt s b with hsb | hbs
  · rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun t ht ↦ by
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq ((Finset.mem_range.mp ht).le.trans hsb)),
        Nat.cast_pow, Nat.cast_pow]
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hbs) (Nat.sub_self (q ^ b)), Nat.cast_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hbs) (sub_self ((q : ℤ) ^ b))).symm

private lemma pow_mul_prod_sub_pow {R : Type*} [CommRing R] (q : R) {k n d : ℕ} (hkn : k ≤ n) :
    q ^ (k * d) * ∏ t ∈ Finset.range d, (q ^ (n - k) - q ^ t) =
      ∏ t ∈ Finset.range d, (q ^ n - q ^ (k + t)) := by
  rw [show q ^ (k * d) = ∏ _t ∈ Finset.range d, q ^ k by
      rw [pow_mul, Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_cancel' hkn]

private lemma traceDiffFormula_eq_q_prod {q m n r k : ℕ} (hq : 1 ≤ q) (hkn : k ≤ n) :
    traceDiffFormula q m n r k =
      ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2) * qBinom (q : ℤ) k i *
          qBinom (q : ℤ) (m - k) (r - i) *
          ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ n - (q : ℤ) ^ (k + t)) := by
  rw [traceDiffFormula_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [rankCount_cast_int_eq hq, ← pow_mul_prod_sub_pow (q : ℤ) hkn, pow_add]; ring

/-- Integer $q$-Kravchuk form of `Matrix.traceDiffFormula` when $1 \le q$, $k \le n$,
and $m \le n$. -/
theorem traceDiffFormula_eq_qKravchuk {q m n r k : ℕ} (hq : 1 ≤ q) (hkn : k ≤ n) (hmn : m ≤ n) :
    traceDiffFormula q m n r k = qKravchuk (q : ℤ) ((q : ℤ) ^ (n - m)) k r m := by
  rw [traceDiffFormula_eq_q_prod hq hkn, qKravchuk_def]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ <|
    Finset.prod_congr rfl fun _ _ ↦ by rw [← pow_add, Nat.sub_add_cancel hmn]

/-- Rational $q$-Kravchuk form of `Matrix.traceDiffFormula` when $1 \le q$ and $k \le n$. -/
theorem traceDiffFormula_rat_eq_qKravchuk {q m n r k : ℕ} (hq : 1 ≤ q) (hkn : k ≤ n) :
    (traceDiffFormula q m n r k : ℚ) = qKravchuk (q : ℚ) ((q : ℚ) ^ ((n : ℤ) - m)) k r m := by
  rw [traceDiffFormula_eq_q_prod hq hkn, qKravchuk_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      Int.cast_prod, Int.cast_sub, cast_int_qBinom_rat, zpow_sub_mul_pow_cast (by omega : q ≠ 0)]

/-- Equivalence of `Matrix.traceDiffFormula` and `Matrix.delsarteTraceDiff` for $1 \le q$,
$r \le m$, $k \le m$, and $k \le n$. -/
theorem traceDiffFormula_eq_delsarte {q m n r k : ℕ} (hq : 1 ≤ q) (hr : r ≤ m)
    (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiffFormula q m n r k = delsarteTraceDiff q m n r k := by
  rw [traceDiffFormula_eq_q_prod hq hkn, qKravchuk_general_eq (q : ℤ) ((q : ℤ) ^ n) hkm hr,
    delsarteTraceDiff_eq_sum_range hr]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm n i, pow_add]; ring

/-- Delsarte's formula for `Matrix.traceDiff` over a finite field $F$ ($r, k \le m$, $k \le n$). -/
theorem traceDiff_eq_delsarte {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ m) (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiff F m n r k = delsarteTraceDiff (Fintype.card F) m n r k :=
  (traceDiff_eq_traceDiffFormula hkm hkn).trans
    (traceDiffFormula_eq_delsarte Fintype.card_pos hr hkm hkn)

/-- Delsarte's formula for `Matrix.traceDiff` ($r \le m$, $k \le m \le n$). -/
theorem traceDiff_eq_delsarte_of_le {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ m) (hkm : k ≤ m) (hmn : m ≤ n) :
    traceDiff F m n r k = delsarteTraceDiff (Fintype.card F) m n r k :=
  traceDiff_eq_delsarte hr hkm (hkm.trans hmn)

/-- Rational $q$-Kravchuk formula for `Matrix.traceDiff` over a finite field $F$ ($k \le m, n$). -/
theorem traceDiff_rat_eq_qKravchuk {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hkm : k ≤ m) (hkn : k ≤ n) :
    (traceDiff F m n r k : ℚ) =
      qKravchuk (Fintype.card F : ℚ) ((Fintype.card F : ℚ) ^ ((n : ℤ) - m)) k r m :=
  (congrArg Int.cast (traceDiff_eq_traceDiffFormula hkm hkn)).trans
    (traceDiffFormula_rat_eq_qKravchuk Fintype.card_pos hkn)

/-- Rational Delsarte $q$-Kravchuk formula for `Matrix.traceDiff` ($r, k \le m$, $k \le n$). -/
theorem traceDiff_rat_eq_qKravchukDelsarte {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ m) (hkm : k ≤ m) (hkn : k ≤ n) :
    (traceDiff F m n r k : ℚ) =
      qKravchukDelsarte (Fintype.card F : ℚ) ((Fintype.card F : ℚ) ^ ((n : ℤ) - m)) k r m :=
  (traceDiff_rat_eq_qKravchuk hkm hkn).trans
    (qKravchuk_eq_qKravchukDelsarte (Fintype.card F : ℚ) _ hkm hr)

end DelsarteFormula

section BeelenGhorpadeFormula

/-- Beelen–Ghorpade formula for $g_{m \times n, r, k}$ with upper bound $\min(r, k)$ guarding
truncated subtraction $r - i$ (mathematically $\binom{m-k}{r-i}_q = 0$ for $i > r$). -/
def beelenGhorpadeTraceDiff (q m n r k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (min r k + 1),
    (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + i * (m - k)) *
      qBinom (q : ℤ) k i * qBinom (q : ℤ) (m - k) (r - i) *
      ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ (n - i) - (q : ℤ) ^ t)

/-- Definitional unfolding of `Matrix.beelenGhorpadeTraceDiff`. -/
theorem beelenGhorpadeTraceDiff_def (q m n r k : ℕ) :
    beelenGhorpadeTraceDiff q m n r k =
      ∑ i ∈ Finset.range (min r k + 1),
        (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + i * (m - k)) *
          qBinom (q : ℤ) k i * qBinom (q : ℤ) (m - k) (r - i) *
          ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ (n - i) - (q : ℤ) ^ t) := rfl

/-- Guarded sum over $0 \le i \le k$ for `Matrix.beelenGhorpadeTraceDiff`. -/
theorem beelenGhorpadeTraceDiff_eq_sum_ite (q m n r k : ℕ) :
    beelenGhorpadeTraceDiff q m n r k =
      ∑ i ∈ Finset.range (k + 1), if i ≤ r then
        (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + i * (m - k)) *
          qBinom (q : ℤ) k i * qBinom (q : ℤ) (m - k) (r - i) *
          ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ (n - i) - (q : ℤ) ^ t)
      else 0 := by
  rw [beelenGhorpadeTraceDiff_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega)
    fun _ _ ↦ rfl

/-- Unconditional sum over $0 \le i \le r$ for `Matrix.beelenGhorpadeTraceDiff`. -/
theorem beelenGhorpadeTraceDiff_eq_sum_range_rank (q m n r k : ℕ) :
    beelenGhorpadeTraceDiff q m n r k =
      ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + i * (m - k)) *
          qBinom (q : ℤ) k i * qBinom (q : ℤ) (m - k) (r - i) *
          ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ (n - i) - (q : ℤ) ^ t) := by
  rw [beelenGhorpadeTraceDiff_def]
  exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left r k)))
    fun i hi hni ↦ by
      rw [Finset.mem_range] at hi hni
      rw [qBinom_eq_zero_of_lt (q : ℤ) (by omega : k < i), mul_zero, zero_mul, zero_mul]

/-- At rank $r = 0$, `Matrix.beelenGhorpadeTraceDiff q m n 0 k = 1`. -/
@[simp, grind =]
theorem beelenGhorpadeTraceDiff_zero_rank (q m n k : ℕ) :
    beelenGhorpadeTraceDiff q m n 0 k = 1 := by simp [beelenGhorpadeTraceDiff_def]

/-- Equivalence of `Matrix.delsarteTraceDiff` and `Matrix.beelenGhorpadeTraceDiff` when
$r \le m$, $k \le m$, and $k \le n$. -/
theorem delsarteTraceDiff_eq_beelenGhorpade {q m n r k : ℕ} (hr : r ≤ m) (hkm : k ≤ m)
    (hkn : k ≤ n) :
    delsarteTraceDiff q m n r k = beelenGhorpadeTraceDiff q m n r k := by
  rw [beelenGhorpadeTraceDiff_eq_sum_range_rank, delsarteTraceDiff_eq_sum_range hr]
  have hexp : ∀ i ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + i * (m - k)) * qBinom (q : ℤ) k i *
          qBinom (q : ℤ) (m - k) (r - i) *
          ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ (n - i) - (q : ℤ) ^ t) =
        ∑ u ∈ Finset.range (r - i + 1),
          (-1 : ℤ) ^ (r - u) * (q : ℤ) ^ (u * n) * qBinom (q : ℤ) (m - k) u *
            (if i ≤ k then
              (q : ℤ) ^ (i.choose 2 + (r - u - i).choose 2 + i * (m - k - u)) *
                qBinom (q : ℤ) k i * qBinom (q : ℤ) (m - k - u) (r - u - i)
            else 0) := fun i hi ↦ by
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ (n - i) - (q : ℤ) ^ t) =
        ∏ t ∈ Finset.range (r - i), ((q : ℤ) ^ (n - i) - 1 * (q : ℤ) ^ t) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [one_mul], prod_sub_mul_pow_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' : u ≤ r - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    by_cases hik : i ≤ k
    · rw [ite_eq_left hik, one_pow, mul_one]
      have hmul : qBinom (q : ℤ) (m - k) (r - i) * qBinom (q : ℤ) (r - i) u =
          qBinom (q : ℤ) (m - k) u * qBinom (q : ℤ) (m - k - u) (r - u - i) := by
        rw [qBinom_mul_qBinom (q : ℤ) hu', show r - i - u = r - u - i by omega]
      rw [show (-1 : ℤ) ^ i * (q : ℤ) ^ (i.choose 2 + i * (m - k)) * qBinom (q : ℤ) k i *
            qBinom (q : ℤ) (m - k) (r - i) * ((-1 : ℤ) ^ (r - i - u) *
              (q : ℤ) ^ ((r - i - u).choose 2) * qBinom (q : ℤ) (r - i) u *
              ((q : ℤ) ^ (n - i)) ^ u) =
          ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (r - i - u)) * ((q : ℤ) ^ (i.choose 2 + i * (m - k)) *
              (q : ℤ) ^ ((r - i - u).choose 2) * ((q : ℤ) ^ (n - i)) ^ u) *
            (qBinom (q : ℤ) (m - k) (r - i) * qBinom (q : ℤ) (r - i) u) *
            qBinom (q : ℤ) k i by ring, hmul]
      rcases le_or_gt u (m - k) with humk | hgt
      · have hqexp : i.choose 2 + i * (m - k) + (r - i - u).choose 2 + (n - i) * u =
            u * n + (i.choose 2 + (r - u - i).choose 2 + i * (m - k - u)) := by
          rw [show i * (m - k) = i * (m - k - u) + i * u by
              rw [← Nat.mul_add, Nat.sub_add_cancel humk],
            show r - i - u = r - u - i by omega]
          have : (n - i) * u + i * u = u * n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (hik.trans hkn), mul_comm]
          omega
        rw [show (-1 : ℤ) ^ i * (-1 : ℤ) ^ (r - i - u) = (-1 : ℤ) ^ (r - u) by
            rw [← pow_add, show i + (r - i - u) = r - u by omega],
          ← pow_mul, ← pow_add, ← pow_add, hqexp, pow_add]; ring
      · rw [qBinom_eq_zero_of_lt (q : ℤ) hgt]; ring
    · simp [hik, qBinom_eq_zero_of_lt (q : ℤ) (not_le.mp hik)]
  symm
  rw [Finset.sum_congr rfl hexp, sum_range_swap_sub]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  rw [← Finset.mul_sum]
  rcases le_or_gt u (m - k) with humk | hgt
  · have hterm :
        (∑ i ∈ Finset.range (r - u + 1), if i ≤ k then
          (q : ℤ) ^ (i.choose 2 + (r - u - i).choose 2 + i * (m - k - u)) *
            qBinom (q : ℤ) k i * qBinom (q : ℤ) (m - k - u) (r - u - i) else 0) =
          ∑ i ∈ Finset.range (r - u + 1), (q : ℤ) ^ ((r - u).choose 2) *
            ((q : ℤ) ^ (((m - k - u) - (r - u - i)) * i) *
              qBinom (q : ℤ) (m - k - u) (r - u - i) * qBinom (q : ℤ) k i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hiu : i ≤ r - u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hik : i ≤ k
        · rw [ite_eq_left hik]
          rcases le_or_gt (r - u - i) (m - k - u) with hle | hgt'
          · have hch := choose_two_add_sub hiu
            rw [show i.choose 2 + (r - u - i).choose 2 + i * (m - k - u) =
                (r - u).choose 2 + ((m - k - u) - (r - u - i)) * i by
              rw [show i * (m - k - u) = ((m - k - u) - (r - u - i)) * i + i * (r - u - i) by
                rw [mul_comm _ i, ← Nat.mul_add, Nat.sub_add_cancel hle]]; omega, pow_add]; ring
          · simp [qBinom_eq_zero_of_lt (q : ℤ) hgt']
        · simp [hik, qBinom_eq_zero_of_lt (q : ℤ) (not_le.mp hik)]
    have href : qBinom (q : ℤ) (m - u) (m - r) = ∑ i ∈ Finset.range (r - u + 1),
        (q : ℤ) ^ (((m - k - u) - (r - u - i)) * i) *
          qBinom (q : ℤ) (m - k - u) (r - u - i) * qBinom (q : ℤ) k i := by
      rw [← qBinom_symm (q : ℤ) (by omega : m - r ≤ m - u), show m - u - (m - r) = r - u by omega,
        show m - u = m - k - u + k by omega, qBinom_add_eq_sum (q : ℤ) (m - k - u) k (r - u),
        ← Finset.sum_range_reflect (fun s ↦ (q : ℤ) ^ (((m - k - u) - s) * (r - u - s)) *
          qBinom (q : ℤ) (m - k - u) s * qBinom (q : ℤ) k (r - u - s)) (r - u + 1)]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Nat.add_sub_cancel, show r - u - (r - u - i) = i by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega]
    rw [hterm, ← Finset.mul_sum, ← href, pow_add]; ring
  · simp [qBinom_eq_zero_of_lt (q : ℤ) hgt]

/-- Equivalence of `Matrix.traceDiffFormula` and `Matrix.beelenGhorpadeTraceDiff`
($1 \le q$, $k \le m$, $k \le n$). -/
theorem traceDiffFormula_eq_beelenGhorpade {q m n r k : ℕ} (hq : 1 ≤ q)
    (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiffFormula q m n r k = beelenGhorpadeTraceDiff q m n r k := by
  rcases le_or_gt r m with hrm | hmr
  · exact (traceDiffFormula_eq_delsarte hq hrm hkm hkn).trans
      (delsarteTraceDiff_eq_beelenGhorpade hrm hkm hkn)
  · rw [traceDiffFormula_eq_zero_of_lt_left (le_min hkm hkn) hmr, beelenGhorpadeTraceDiff_def]
    exact (Finset.sum_eq_zero fun i hi ↦ by
      have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (min_le_right r k)
      rw [qBinom_eq_zero_of_lt (q : ℤ) (by omega : m - k < r - i), mul_zero, zero_mul]).symm

/-- Beelen–Ghorpade formula for `Matrix.traceDiff` over a finite field $F$ ($k \le m, n$). -/
theorem traceDiff_eq_beelenGhorpade {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hkm : k ≤ m) (hkn : k ≤ n) :
    traceDiff F m n r k = beelenGhorpadeTraceDiff (Fintype.card F) m n r k :=
  (traceDiff_eq_traceDiffFormula hkm hkn).trans
    (traceDiffFormula_eq_beelenGhorpade Fintype.card_pos hkm hkn)

/-- Beelen–Ghorpade formula for `Matrix.traceDiff` over a finite field $F$ ($k \le m \le n$). -/
theorem traceDiff_eq_beelenGhorpade_of_le {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    traceDiff F m n r k = beelenGhorpadeTraceDiff (Fintype.card F) m n r k :=
  traceDiff_eq_beelenGhorpade hkm (hkm.trans hmn)

end BeelenGhorpadeFormula

section KravchukWitnesses

/-- Concrete witness over $\mathbb{F}_2$ ($m < n$):
$g_{2 \times 3, 2, 1} = -6 = F_2(1, 2, 2)|_{q=2}$. -/
theorem traceDiff_two_three_two_one_zmod_two :
    traceDiff (ZMod 2) 2 3 2 1 = -6 ∧ delsarteTraceDiff 2 2 3 2 1 = -6 ∧
      beelenGhorpadeTraceDiff 2 2 3 2 1 = -6 ∧ (qKravchukPoly 2 1 2 2).eval 2 = -6 := by
  have hd : traceDiff (ZMod 2) 2 3 2 1 = -6 := by
    rw [traceDiff_eq_delsarte (by omega) (by omega) (by omega), ZMod.card]; decide
  refine ⟨hd, by decide, by decide, ?_⟩
  have hr := congrArg (Rat.castHom ℝ) <| by
    simpa [hd, ZMod.card] using traceDiff_rat_eq_qKravchuk (F := ZMod 2)
      (m := 2) (n := 3) (r := 2) (k := 1) (by omega) (by omega)
  rw [map_qKravchuk] at hr; simpa [qKravchukPoly_eval] using hr.symm

/-- Concrete witness over $\mathbb{F}_2$ ($m > n$):
$g_{3 \times 2, 2, 1} = -6 = F_{1/2}(1, 2, 3)|_{q=2}$. -/
theorem traceDiff_three_two_two_one_zmod_two :
    traceDiff (ZMod 2) 3 2 2 1 = -6 ∧ delsarteTraceDiff 2 3 2 2 1 = -6 ∧
      beelenGhorpadeTraceDiff 2 3 2 2 1 = -6 ∧ (qKravchukPoly (2⁻¹) 1 2 3).eval 2 = -6 := by
  have hd : traceDiff (ZMod 2) 3 2 2 1 = -6 := by
    rw [traceDiff_eq_delsarte (by omega) (by omega) (by omega), ZMod.card]; decide
  refine ⟨hd, by decide, by decide, ?_⟩
  have hr := congrArg (Rat.castHom ℝ) <| by
    simpa [hd, ZMod.card] using traceDiff_rat_eq_qKravchukDelsarte (F := ZMod 2)
      (m := 3) (n := 2) (r := 2) (k := 1) (by omega) (by omega) (by omega)
  rw [map_qKravchukDelsarte] at hr
  rw [qKravchukPoly_eval_delsarte _ _ (by omega) (by omega)]; simpa using hr.symm

/-- Concrete polynomial witness for $F_c(1, 2, 3) \in \mathbb{R}[X]$. -/
theorem qKravchukPoly_one_two_three (c : ℝ) :
    qKravchukPoly c 1 2 3 = (Polynomial.C c * Polynomial.X ^ 3 - Polynomial.X) *
        (Polynomial.C c * Polynomial.X ^ 3 - Polynomial.X ^ 2) -
      (1 + Polynomial.X) * (Polynomial.C c * Polynomial.X ^ 3 - Polynomial.X) := by
  rw [qKravchukPoly_def, qKravchuk_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, show Nat.choose 0 2 = 0 from rfl,
    show Nat.choose 1 2 = 0 from rfl, pow_zero, pow_one, one_mul, mul_one, qBinom_zero_right,
    qBinom_self, qBinom_one_right, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Finset.prod_range_succ, Finset.prod_empty, add_zero,
    qBinom_eq_zero_of_lt Polynomial.X (by omega : 1 < 2)]
  ring

end KravchukWitnesses

end Papers.arxiv_2407_14273
