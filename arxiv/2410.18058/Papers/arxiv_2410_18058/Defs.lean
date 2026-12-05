module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Orozco López, "On the Heine Binomial Operators", arXiv:2410.18058v1,
https://arxiv.org/abs/2410.18058v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_18058/README.md. -/

public import PaperLib.Analysis.QCalculus.Hahn

/-!
# Section 1 Notation, Preliminary Identities, and Heine Binomial Operators (Def. 1)

Formalizes under standard Lean axioms the Section 1 preliminary functions and identities and the
Section 2 Heine binomial and Chen--Liu $q$-exponential operators of Ronald Orozco López,
*On the Heine Binomial Operators*, `arXiv:2410.18058v1`:

1. **Section 1 $q$-exponentials and $q$-Pochhammer shift identities**: `qExpLittle` ($\mathrm{e}_q$)
   and `qExpBig` ($\mathrm{E}_q$), their series/hypergeometric/infinite-product representations
   (`L106–117`, with the sign repair ${}_1\phi_0(0; -; q, z)$ for $\mathrm{e}_q(z)$), the shift
   identities `eqn_iden1` (`L120`), `eqn_iden2` (`L121`), and the repaired `eqn_iden3` (`L122`,
   replacing $a^q$ by $a^{-1}$), plus the repaired $q$-Leibniz rules for $D_q$ (`L130`).
2. **Section 2 Heine binomial formula and operators (Def. 1)**: the Heine binomial formula (`L146`)
   and its $n \to \infty$ limit to $\mathrm{e}_q(x)$ (`L150`); the Heine binomial weight
   `heineWeight q n k` unifying $\binom{n+k-1}{k}_q$ for $n \ge 1$ (`L156`) with
   $(q^n; q)_k / (q; q)_k$ (`L161`, including $n = 0$); the polynomial operators
   `heineBinomialPolyOp` ($\mathrm{H}_n(b D_q)$ on $R[X]$) and `chenExpPolyOp` ($\mathrm{T}(b D_q)$
   on $R[X]$); the coefficientwise formal power series operators `heineBinomialCoeffSeriesOp`
   and `chenExpCoeffSeriesOp` on $(R[X])\llbracket X \rrbracket$; and the scalar function-space
   operators `heineBinomialOp` and `chenExpOp` on $\mathbb{k} \to \mathbb{k}$.

## Main declarations

* `Papers.arxiv_2410_18058.qExpLittle`,
  `Papers.arxiv_2410_18058.qExpLittle_eq_inv_qPochhammerInf`,
  `Papers.arxiv_2410_18058.qExpLittle_eq_basicHypergeom`,
  `Papers.arxiv_2410_18058.qExpBig`,
  `Papers.arxiv_2410_18058.qExpBig_eq_phi11`,
  `Papers.arxiv_2410_18058.qExpBig_eq_qPochhammerInf`.
* `Papers.arxiv_2410_18058.qPochhammer_eq_qPochhammerInf_div` (`eqn_iden1`),
  `Papers.arxiv_2410_18058.qPochhammer_add_eq` (`eqn_iden2`),
  `Papers.arxiv_2410_18058.qPochhammer_sub_eq_repaired` (`eqn_iden3`, repaired),
  `Papers.arxiv_2410_18058.chenLiuDeriv_leibniz_repaired` (`eqn_leibniz`, repaired).
* `Papers.arxiv_2410_18058.heineBinomial_formula`,
  `Papers.arxiv_2410_18058.tendsto_heineBinomial_qExpLittle`.
* `Papers.arxiv_2410_18058.heineWeight`,
  `Papers.arxiv_2410_18058.heineWeight_eq_qPochhammer_div`,
  `Papers.arxiv_2410_18058.heineBinomialPolyOp`,
  `Papers.arxiv_2410_18058.chenExpPolyOp`,
  `Papers.arxiv_2410_18058.heineBinomialCoeffSeriesOp`,
  `Papers.arxiv_2410_18058.chenExpCoeffSeriesOp`,
  `Papers.arxiv_2410_18058.heineBinomialOp`,
  `Papers.arxiv_2410_18058.chenExpOp`.

## Source correspondence

* `main.tex` (`arXiv:2410.18058v1`):
  - Lines 101–117: Cauchy--Heine $q$-binomial theorem (`tsum_qBinomial`), $\mathrm{e}_q(z)$, and
    $\mathrm{E}_q(z)$.
  - Lines 120–131: $q$-Pochhammer shift identities and iterated $D_q$ Leibniz rule.
  - Lines 144–167 (`Definition 1`): Heine binomial formula, limit to
    $\mathrm{e}_q(x)$, $\mathrm{H}_n(b D_q)$, and $\mathrm{T}(b D_q)$.

## Formalization Notes

* Line 109 displays $\mathrm{e}_q(z) = {}_1\phi_0(0; -; q, -z)$; the middle basic hypergeometric
  expression evaluates to $(-z; q)_\infty^{-1}$ rather than $(z; q)_\infty^{-1}$ for $z \ne 0$,
  and is repaired to ${}_1\phi_0(0; -; q, z)$ (`qExpLittle_eq_basicHypergeom`).
* Line 122 displays $(a^q q^{1-n}; q)_k$ in the denominator; repaired to
  $(a^{-1} q^{1-n}; q)_k$ (`qPochhammer_sub_eq_repaired`).
* Line 130 displays the factor $q^{k(n-k)}$ with $D_q^{n-k}\{g(q^k x)\}$;
  the factor is absent when $D_q^{n-k} g$ is evaluated at $q^k x$, and equals $q^{-k(n-k)}$ when
  differentiating $t \mapsto g(q^k t)$ at $x$ (`chenLiuDeriv_leibniz_repaired`,
  `chenLiuDeriv_leibniz_comp_repaired`).
-/

public section

namespace Papers.arxiv_2410_18058

open QCalculus
open scoped Polynomial PowerSeries

/-! ### Section 1: $q$-Exponentials $\mathrm{e}_q$, $\mathrm{E}_q$ and $q$-Pochhammer Shifts -/

section Section1

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Euler's first $q$-exponential $\mathrm{e}_q(z) = \sum_{n=0}^\infty \frac{z^n}{(q; q)_n}$. -/
noncomputable def qExpLittle (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, z ^ n / TauCeti.qPochhammer q q n

theorem qExpLittle_def (q z : 𝕜) :
    qExpLittle q z = ∑' n : ℕ, z ^ n / TauCeti.qPochhammer q q n := by
  rfl

@[simp, grind =]
theorem qExpLittle_zero (q : 𝕜) : qExpLittle q 0 = 1 := by
  rw [qExpLittle_def, tsum_eq_single 0]
  · simp
  · intro n hn; rw [zero_pow hn, zero_div]

/-- Euler's second $q$-exponential
$\mathrm{E}_q(z) = \sum_{n=0}^\infty q^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$. -/
noncomputable def qExpBig (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ n.choose 2 * z ^ n / TauCeti.qPochhammer q q n

theorem qExpBig_def (q z : 𝕜) :
    qExpBig q z = ∑' n : ℕ, q ^ n.choose 2 * z ^ n / TauCeti.qPochhammer q q n := by
  rfl

@[simp, grind =]
theorem qExpBig_zero (q : 𝕜) : qExpBig q 0 = 1 := by
  rw [qExpBig_def, tsum_eq_single 0]
  · simp
  · intro n hn; rw [zero_pow hn, mul_zero, zero_div]

/-- Repaired basic hypergeometric representation $\mathrm{e}_q(z) = {}_1\phi_0(0; -; q, z)$. -/
theorem qExpLittle_eq_basicHypergeom (q z : 𝕜) :
    qExpLittle q z = basicHypergeom ![0] ![] q z := by
  rw [qExpLittle_def, basicHypergeom_one_zero_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]

/-- Infinite-product evaluation $\mathrm{e}_q(z) = (z; q)_\infty^{-1}$ for $\lVert q \rVert < 1$
and $\lVert z \rVert < 1$. -/
theorem qExpLittle_eq_inv_qPochhammerInf [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) :
    qExpLittle q z = 1 / TauCeti.qPochhammerInf z q := by
  rw [qExpLittle_def, tsum_inv_qPochhammer_mul_pow hq hz]

/-- Confluent hypergeometric representation $\mathrm{E}_q(z) = {}_1\phi_1(0; 0; q, -z)$. -/
theorem qExpBig_eq_phi11 (q z : 𝕜) :
    qExpBig q z = phi11 0 0 q (-z) := by
  rw [qExpBig_def, phi11_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, mul_one, show (-z) ^ n = (-1 : 𝕜) ^ n * z ^ n by
    rw [← neg_one_mul, mul_pow]]
  have h1 : (-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    q ^ n.choose 2 * z ^ n / TauCeti.qPochhammer q q n
        = (1 / TauCeti.qPochhammer q q n) * ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) *
            q ^ n.choose 2 * z ^ n := by rw [h1]; ring
    _ = 1 / TauCeti.qPochhammer q q n * ((-1 : 𝕜) ^ n * q ^ n.choose 2) *
          ((-1 : 𝕜) ^ n * z ^ n) := by ring

/-- Infinite-product evaluation $\mathrm{E}_q(z) = (-z; q)_\infty$ for $\lVert q \rVert < 1$ and
every $z \in \mathbb{k}$. -/
theorem qExpBig_eq_qPochhammerInf [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qExpBig q z = TauCeti.qPochhammerInf (-z) q := by
  rw [qExpBig_def, ← tsum_euler_qPochhammerInf hq (-z)]
  refine tsum_congr fun n ↦ ?_
  rw [show (-z) ^ n = (-1 : 𝕜) ^ n * z ^ n by rw [← neg_one_mul, mul_pow]]
  have h1 : (-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    q ^ n.choose 2 * z ^ n / TauCeti.qPochhammer q q n
        = ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) * q ^ n.choose 2 * z ^ n /
            TauCeti.qPochhammer q q n := by rw [h1, one_mul]
    _ = (-1 : 𝕜) ^ n * q ^ n.choose 2 * ((-1 : 𝕜) ^ n * z ^ n) /
          TauCeti.qPochhammer q q n := by ring

/-- Infinite-product quotient representation $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$
whenever $\lVert q \rVert < 1$ and $(a q^n; q)_\infty \ne 0$. -/
theorem qPochhammer_eq_qPochhammerInf_div [CompleteSpace 𝕜] {a q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ}
    (han : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n, mul_div_cancel_right₀ _ han]

/-- Additive shift law $(a; q)_{n + k} = (a; q)_n (a q^n; q)_k$ in any commutative ring. -/
theorem qPochhammer_add_eq {R : Type*} [CommRing R] (a q : R) (n k : ℕ) :
    TauCeti.qPochhammer a q (n + k) =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (a * q ^ n) q k :=
  TauCeti.qPochhammer_add a q n k

/-- Subtractive shift law for $(a; q)_{n - k}$ over a field `K` (repaired form with $a^{-1}$ in
place of $a^q$): for $k \le n$, $a \ne 0$, $q \ne 0$, and $(a^{-1} q^{1-n}; q)_k \ne 0$,
$(a; q)_{n - k} = \frac{(a; q)_n}{(a^{-1} q^{1 - n}; q)_k} (-q a^{-1})^k q^{\binom{k}{2} - n k}$. -/
theorem qPochhammer_sub_eq_repaired {K : Type*} [Field K] {a q : K} (ha : a ≠ 0) (hq : q ≠ 0)
    {n k : ℕ} (hkn : k ≤ n)
    (hden : TauCeti.qPochhammer (a⁻¹ * q ^ (1 - (n : ℤ))) q k ≠ 0) :
    TauCeti.qPochhammer a q (n - k) =
      TauCeti.qPochhammer a q n / TauCeti.qPochhammer (a⁻¹ * q ^ (1 - (n : ℤ))) q k *
        (-q * a⁻¹) ^ k * q ^ ((k.choose 2 : ℤ) - (n : ℤ) * (k : ℤ)) := by
  have hsplit : TauCeti.qPochhammer a q n =
      TauCeti.qPochhammer a q (n - k) * TauCeti.qPochhammer (a * q ^ (n - k)) q k := by
    have hn : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
    conv_lhs => rw [hn]
    exact TauCeti.qPochhammer_add a q (n - k) k
  have hrev : TauCeti.qPochhammer (a * q ^ (n - k)) q k =
      (-1 : K) ^ k * a ^ k * q ^ (n * k) * (q ^ (k + 1).choose 2)⁻¹ *
        TauCeti.qPochhammer (a⁻¹ * q ^ (1 - (n : ℤ))) q k := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have harg : a * q ^ (n - k) = (a * q ^ n) * (q ^ k)⁻¹ := by
        have hexp : q ^ n = q ^ (n - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [hexp]; field_simp [pow_ne_zero k hq]
      have hquot : q / (a * q ^ n) = a⁻¹ * q ^ (1 - (n : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hq, zpow_one, zpow_neg, zpow_natCast]
        field_simp [ha, pow_ne_zero n hq]
      rw [harg, qPochhammer_mul_inv_pow_eq hq (mul_ne_zero ha (pow_ne_zero n hq)) k, hquot,
        mul_pow, ← pow_mul]
      ring
  have hcho : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hzpow : q ^ ((k.choose 2 : ℤ) - (n : ℤ) * (k : ℤ)) =
      q ^ k.choose 2 * (q ^ (n * k))⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, zpow_neg, ← Nat.cast_mul, zpow_natCast]
  rw [hsplit, hrev, hzpow, hcho, pow_add q (k.choose 2) k]
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero (n * k) hq
  have hqch : q ^ (k.choose 2) ≠ 0 := pow_ne_zero (k.choose 2) hq
  have hqk : q ^ k ≠ 0 := pow_ne_zero k hq
  have hneg : (-q * a⁻¹) ^ k * (-1 : K) ^ k * a ^ k = q ^ k := by
    calc
      (-q * a⁻¹) ^ k * (-1 : K) ^ k * a ^ k
          = (-q * a⁻¹ * (-1 : K) * a) ^ k := by rw [← mul_pow, ← mul_pow]
      _ = q ^ k := by congr 1; field_simp [ha]
  set D := TauCeti.qPochhammer (a⁻¹ * q ^ (1 - (n : ℤ))) q k
  have hD : D ≠ 0 := hden
  calc
    TauCeti.qPochhammer a q (n - k)
        = TauCeti.qPochhammer a q (n - k) *
            (((-q * a⁻¹) ^ k * (-1 : K) ^ k * a ^ k) * (q ^ k)⁻¹) := by
          rw [hneg, mul_inv_cancel₀ hqk, mul_one]
    _ = TauCeti.qPochhammer a q (n - k) *
          ((-1 : K) ^ k * a ^ k * q ^ (n * k) * (q ^ k.choose 2 * q ^ k)⁻¹ * D) / D *
          (-q * a⁻¹) ^ k * (q ^ k.choose 2 * (q ^ (n * k))⁻¹) := by
          field_simp [hD, hqnk, hqch, hqk]

/-- Iterated Chen--Liu $q$-Leibniz rule (repaired evaluated-at-$q^k x$ form without $q^{k(n-k)}$):
for $q \ne 0$ and $x \ne 0$ in a nontrivially normed field `K`,
$D_q^n\{f(x) g(x)\} = \sum_{k=0}^n \binom{n}{k}_q D_q^k\{f\}(x) \cdot D_q^{n-k}\{g\}(q^k x)$. -/
theorem chenLiuDeriv_leibniz_repaired {K : Type*} [NontriviallyNormedField K] {q : K} (hq : q ≠ 0)
    (n : ℕ) (f g : K → K) {x : K} (hx : x ≠ 0) :
    (chenLiuDeriv q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k *
          (chenLiuDeriv q)^[k] f x * (chenLiuDeriv q)^[n - k] g (q ^ k * x) :=
  iterate_chenLiuDeriv_mul_of_ne_zero hq n f g hx

/-- Iterated Chen--Liu $q$-Leibniz rule (repaired shifted-argument form with $q^{-k(n-k)}$):
for $q \ne 0$ and $x \ne 0$,
$D_q^n\{f(x) g(x)\} = \sum_{k=0}^n (q^{k(n-k)})^{-1} \binom{n}{k}_q D_q^k\{f\}(x) \cdot
D_q^{n-k}\{t \mapsto g(q^k t)\}(x)$. -/
theorem chenLiuDeriv_leibniz_comp_repaired {K : Type*} [NontriviallyNormedField K] {q : K}
    (hq : q ≠ 0) (n : ℕ) (f g : K → K) {x : K} (hx : x ≠ 0) :
    (chenLiuDeriv q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k *
          (chenLiuDeriv q)^[k] f x *
          (chenLiuDeriv q)^[n - k] (fun t ↦ g (q ^ k * t)) x :=
  iterate_chenLiuDeriv_mul_comp_of_ne_zero hq n f g hx

end Section1

/-! ### Section 2: Heine Binomial Formula and Heine Binomial Operators (Definition 1) -/

section HeineFormula

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- The $k$-th scalar weight of the $n$-th Heine binomial series:
`1` at $k = 0$ for $n = 0$ (and `0` for $k \ge 1$ when $n = 0$), and $\binom{n + k - 1}{k}_q$ for
$n \ge 1$. Over any field with $(q; q)_k \ne 0$, this coincides for every $n, k \in \mathbb{N}$
with $(q^n; q)_k / (q; q)_k$. -/
def heineWeight {R : Type*} [CommRing R] (q : R) (n k : ℕ) : R :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | m + 1 => QAnalogue.qBinom q (m + k) k

@[simp, grind =]
theorem heineWeight_zero_left {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    heineWeight q 0 k = if k = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem heineWeight_succ_left {R : Type*} [CommRing R] (q : R) (m k : ℕ) :
    heineWeight q (m + 1) k = QAnalogue.qBinom q (m + k) k := by
  rfl

@[simp, grind =]
theorem heineWeight_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    heineWeight q n 0 = 1 := by
  cases n <;> simp

/-- Quotient representation `heineWeight q n k = (q^n; q)_k / (q; q)_k` for all $n, k \in
\mathbb{N}$ (including $n = 0$) over a field `K` whenever $(q; q)_k \ne 0$. -/
theorem heineWeight_eq_qPochhammer_div {K : Type*} [Field K] {q : K} (n k : ℕ)
    (hqk : TauCeti.qPochhammer q q k ≠ 0) :
    heineWeight q n k = TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k := by
  cases n with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [TauCeti.qPochhammer_one_left_succ]
  | succ m =>
    rw [heineWeight_succ_left]
    have hmul : QAnalogue.qBinom q (m + k) k * TauCeti.qPochhammer q q k =
        TauCeti.qPochhammer (q ^ (m + 1)) q k := by
      clear hqk
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep :
            QAnalogue.qBinom q (m + k + 1) (k + 1) * (1 - q ^ (k + 1)) =
              (1 - q ^ (m + k + 1)) * QAnalogue.qBinom q (m + k) k := by
          rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
          linear_combination (1 - q) * QAnalogue.qBinom_succ_mul_qInt q (m + k) k
        rw [show m + (k + 1) = m + k + 1 by omega, TauCeti.qPochhammer_succ q q k,
          ← pow_succ' q k,
          show QAnalogue.qBinom q (m + k + 1) (k + 1) *
              (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))) =
            (QAnalogue.qBinom q (m + k + 1) (k + 1) * (1 - q ^ (k + 1))) *
              TauCeti.qPochhammer q q k by ring,
          hstep, mul_assoc, ih, TauCeti.qPochhammer_succ (q ^ (m + 1)) q k, ← pow_add,
          show m + 1 + k = m + k + 1 by omega]
        ring
    exact eq_div_of_mul_eq hqk hmul

/-- Quotient representation `heineWeight q n k = (q^n; q)_k / (q; q)_k` in any normed field with
$\lVert q \rVert < 1$. -/
theorem heineWeight_eq_qPochhammer_div_of_norm_lt_one {F : Type*} [NormedField F] {q : F}
    (hq : ‖q‖ < 1) (n k : ℕ) :
    heineWeight q n k = TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k :=
  heineWeight_eq_qPochhammer_div n k (qPochhammer_self_ne_zero_of_norm_lt_one hq k)

/-- The Heine binomial formula: for $\lVert q \rVert < 1$ and $\lVert x \rVert < 1$,
$\frac{1}{(x; q)_n} = \sum_{k=0}^\infty \mathrm{heineWeight}(q, n, k) x^k$. -/
theorem heineBinomial_formula (n : ℕ) {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    1 / TauCeti.qPochhammer x q n = ∑' k : ℕ, heineWeight q n k * x ^ k := by
  rw [← tsum_qBinomial_pow n hq hx]
  exact tsum_congr fun k ↦ by rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k]

/-- Positive-index form of the Heine binomial formula ($n = m + 1 \ge 1$):
$\frac{1}{(x; q)_{m+1}} = \sum_{k=0}^\infty \binom{m + k}{k}_q x^k$ for $\lVert q \rVert < 1$ and
$\lVert x \rVert < 1$. -/
theorem heineBinomial_formula_succ (m : ℕ) {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    1 / TauCeti.qPochhammer x q (m + 1) =
      ∑' k : ℕ, QAnalogue.qBinom q (m + k) k * x ^ k :=
  heineBinomial_formula (m + 1) hq hx

/-- Limit of the Heine binomial formula to Euler's $q$-exponential $\mathrm{e}_q(x)$ as
$n \to \infty$: for $\lVert q \rVert < 1$ and $\lVert x \rVert < 1$,
$\lim_{n \to \infty} \sum_{k=0}^\infty \mathrm{heineWeight}(q, n, k) x^k = \mathrm{e}_q(x)$. -/
theorem tendsto_heineBinomial_qExpLittle {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℕ, heineWeight q n k * x ^ k) Filter.atTop
      (nhds (qExpLittle q x)) := by
  rw [qExpLittle_eq_inv_qPochhammerInf hq hx]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 / TauCeti.qPochhammer x q n) Filter.atTop
      (nhds (1 / TauCeti.qPochhammerInf x q)) :=
    tendsto_const_nhds.div (TauCeti.tendsto_qPochhammer hq x)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hx)
  exact hlim.congr fun n ↦ heineBinomial_formula n hq hx

end HeineFormula

section Operators

/-! #### Polynomial, formal power series, and scalar Heine binomial / Chen--Liu operators -/

private lemma iterate_chenLiuPolyDeriv_eq_zero_of_natDegree_lt {R : Type*} [CommRing R] (q : R)
    (r : R[X]) {k : ℕ} (hrk : r.natDegree < k) :
    (chenLiuPolyDeriv q)^[k] r = 0 := by
  ext j
  rw [coeff_iterate_chenLiuPolyDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    mul_zero, Polynomial.coeff_zero]

/-- Polynomial $n$-th Heine binomial operator $\mathrm{H}_n(b D_q)$ on $R[X]$ over any commutative
ring `R`, given by the finite operator sum
$\sum_{k=0}^{\deg p} \mathrm{heineWeight}(q, n, k) b^k (D_q^k p)$ (since $D_q^k p = 0$ for all
$k > \deg p$). -/
noncomputable def heineBinomialPolyOp {R : Type*} [CommRing R] (q b : R) (n : ℕ) :
    R[X] →ₗ[R] R[X] where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1),
    (heineWeight q n k * b ^ k) • (chenLiuPolyDeriv q)^[k] p
  map_add' p₁ p₂ := by
    set N := max p₁.natDegree p₂.natDegree + 1
    have hext : ∀ r : R[X], r.natDegree + 1 ≤ N →
        (∑ k ∈ Finset.range (r.natDegree + 1),
            (heineWeight q n k * b ^ k) • (chenLiuPolyDeriv q)^[k] r) =
          ∑ k ∈ Finset.range N,
            (heineWeight q n k * b ^ k) • (chenLiuPolyDeriv q)^[k] r := by
      intro r hrN
      refine Finset.sum_subset (Finset.range_mono hrN) fun k _ hk ↦ ?_
      have hlt : r.natDegree < k := by
        rw [Finset.mem_range, not_lt] at hk; omega
      rw [iterate_chenLiuPolyDeriv_eq_zero_of_natDegree_lt q r hlt, smul_zero]
    have h12 : (p₁ + p₂).natDegree + 1 ≤ N := by
      have hle := Polynomial.natDegree_add_le p₁ p₂; omega
    have h1 : p₁.natDegree + 1 ≤ N := by omega
    have h2 : p₂.natDegree + 1 ≤ N := by omega
    have hit_add : ∀ k : ℕ,
        (chenLiuPolyDeriv q)^[k] (p₁ + p₂) =
          (chenLiuPolyDeriv q)^[k] p₁ + (chenLiuPolyDeriv q)^[k] p₂ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_add,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hext (p₁ + p₂) h12, hext p₁ h1, hext p₂ h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hit_add, smul_add]
  map_smul' c p := by
    dsimp
    have hdeg : (c • p).natDegree + 1 ≤ p.natDegree + 1 :=
      Nat.succ_le_succ (Polynomial.natDegree_smul_le c p)
    have hext :
        (∑ k ∈ Finset.range ((c • p).natDegree + 1),
            (heineWeight q n k * b ^ k) • (chenLiuPolyDeriv q)^[k] (c • p)) =
          ∑ k ∈ Finset.range (p.natDegree + 1),
            (heineWeight q n k * b ^ k) • (chenLiuPolyDeriv q)^[k] (c • p) := by
      refine Finset.sum_subset (Finset.range_mono hdeg) fun k _ hk ↦ ?_
      have hlt : (c • p).natDegree < k := by
        rw [Finset.mem_range, not_lt] at hk; omega
      rw [iterate_chenLiuPolyDeriv_eq_zero_of_natDegree_lt q (c • p) hlt, smul_zero]
    have hit_smul : ∀ k : ℕ,
        (chenLiuPolyDeriv q)^[k] (c • p) = c • (chenLiuPolyDeriv q)^[k] p := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
    rw [hext, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hit_smul, smul_comm]

theorem heineBinomialPolyOp_apply {R : Type*} [CommRing R] (q b : R) (n : ℕ) (p : R[X]) :
    heineBinomialPolyOp q b n p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        (heineWeight q n k * b ^ k) • (chenLiuPolyDeriv q)^[k] p := by
  rfl

/-- Polynomial Chen--Liu $q$-exponential operator
$\mathrm{T}(b D_q) = \sum_{k=0}^\infty \frac{(b D_q)^k}{(q; q)_k}$ on $K[X]$ over a field `K`,
truncated finitely at $\deg p$. -/
noncomputable def chenExpPolyOp {K : Type*} [Field K] (q b : K) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1),
    (b ^ k / TauCeti.qPochhammer q q k) • (chenLiuPolyDeriv q)^[k] p
  map_add' p₁ p₂ := by
    set N := max p₁.natDegree p₂.natDegree + 1
    have hext : ∀ r : K[X], r.natDegree + 1 ≤ N →
        (∑ k ∈ Finset.range (r.natDegree + 1),
            (b ^ k / TauCeti.qPochhammer q q k) • (chenLiuPolyDeriv q)^[k] r) =
          ∑ k ∈ Finset.range N,
            (b ^ k / TauCeti.qPochhammer q q k) • (chenLiuPolyDeriv q)^[k] r := by
      intro r hrN
      refine Finset.sum_subset (Finset.range_mono hrN) fun k _ hk ↦ ?_
      have hlt : r.natDegree < k := by
        rw [Finset.mem_range, not_lt] at hk; omega
      rw [iterate_chenLiuPolyDeriv_eq_zero_of_natDegree_lt q r hlt, smul_zero]
    have h12 : (p₁ + p₂).natDegree + 1 ≤ N := by
      have hle := Polynomial.natDegree_add_le p₁ p₂; omega
    have h1 : p₁.natDegree + 1 ≤ N := by omega
    have h2 : p₂.natDegree + 1 ≤ N := by omega
    have hit_add : ∀ k : ℕ,
        (chenLiuPolyDeriv q)^[k] (p₁ + p₂) =
          (chenLiuPolyDeriv q)^[k] p₁ + (chenLiuPolyDeriv q)^[k] p₂ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_add,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hext (p₁ + p₂) h12, hext p₁ h1, hext p₂ h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hit_add, smul_add]
  map_smul' c p := by
    dsimp
    have hdeg : (c • p).natDegree + 1 ≤ p.natDegree + 1 :=
      Nat.succ_le_succ (Polynomial.natDegree_smul_le c p)
    have hext :
        (∑ k ∈ Finset.range ((c • p).natDegree + 1),
            (b ^ k / TauCeti.qPochhammer q q k) • (chenLiuPolyDeriv q)^[k] (c • p)) =
          ∑ k ∈ Finset.range (p.natDegree + 1),
            (b ^ k / TauCeti.qPochhammer q q k) • (chenLiuPolyDeriv q)^[k] (c • p) := by
      refine Finset.sum_subset (Finset.range_mono hdeg) fun k _ hk ↦ ?_
      have hlt : (c • p).natDegree < k := by
        rw [Finset.mem_range, not_lt] at hk; omega
      rw [iterate_chenLiuPolyDeriv_eq_zero_of_natDegree_lt q (c • p) hlt, smul_zero]
    have hit_smul : ∀ k : ℕ,
        (chenLiuPolyDeriv q)^[k] (c • p) = c • (chenLiuPolyDeriv q)^[k] p := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
    rw [hext, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hit_smul, smul_comm]

theorem chenExpPolyOp_apply {K : Type*} [Field K] (q b : K) (p : K[X]) :
    chenExpPolyOp q b p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        (b ^ k / TauCeti.qPochhammer q q k) • (chenLiuPolyDeriv q)^[k] p := by
  rfl

/-- Scalar $n$-th Heine binomial operator
$\mathrm{H}_n(b D_q)\{f\}(x) = \sum_{k=0}^\infty \mathrm{heineWeight}(q, n, k) b^k (D_q^k f)(x)$ on
functions $f : \mathbb{k} \to \mathbb{k}$. -/
noncomputable def heineBinomialOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q b : 𝕜) (n : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  ∑' k : ℕ, heineWeight q n k * b ^ k * (chenLiuDeriv q)^[k] f x

theorem heineBinomialOp_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q b : 𝕜) (n : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    heineBinomialOp q b n f x =
      ∑' k : ℕ, heineWeight q n k * b ^ k * (chenLiuDeriv q)^[k] f x := by
  rfl

/-- Quotient-weight series representation
$\mathrm{H}_n(b D_q)\{f\}(x) = \sum_{k=0}^\infty \frac{(q^n; q)_k}{(q; q)_k} b^k (D_q^k f)(x)$ for
$\lVert q \rVert < 1$. -/
theorem heineBinomialOp_eq_tsum_qPochhammer {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (b : 𝕜) (n : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    heineBinomialOp q b n f x =
      ∑' k : ℕ,
        (TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k) * b ^ k *
          (chenLiuDeriv q)^[k] f x := by
  rw [heineBinomialOp_def]
  exact tsum_congr fun k ↦ by rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k]

/-- At $n = 0$, $\mathrm{H}_0(b D_q)$ is the identity operator on all scalar functions. -/
@[simp, grind =]
theorem heineBinomialOp_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    heineBinomialOp q b 0 f x = f x := by
  rw [heineBinomialOp_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

/-- At $b = 0$, $\mathrm{H}_n(0 \cdot D_q)$ is the identity operator on all scalar functions. -/
@[simp, grind =]
theorem heineBinomialOp_zero_param {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (n : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    heineBinomialOp q 0 n f x = f x := by
  rw [heineBinomialOp_def, tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, mul_zero, zero_mul]

/-- Scalar Chen--Liu $q$-exponential operator
$\mathrm{T}(b D_q)\{f\}(x) = \sum_{k=0}^\infty \frac{b^k}{(q; q)_k} (D_q^k f)(x)$. -/
noncomputable def chenExpOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  ∑' k : ℕ, (b ^ k / TauCeti.qPochhammer q q k) * (chenLiuDeriv q)^[k] f x

theorem chenExpOp_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenExpOp q b f x =
      ∑' k : ℕ, (b ^ k / TauCeti.qPochhammer q q k) * (chenLiuDeriv q)^[k] f x := by
  rfl

@[simp, grind =]
theorem chenExpOp_zero_param {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenExpOp q 0 f x = f x := by
  rw [chenExpOp_def, tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, zero_div, zero_mul]

/-- Coefficientwise action of $\mathrm{H}_n(b D_q)$ (with $D_q$ differentiating the polynomial
variable in $R[X]$) on formal power series in `(R[X])⟦Y⟧`. -/
noncomputable def heineBinomialCoeffSeriesOp {R : Type*} [CommRing R] (q b : R) (n : ℕ) :
    (R[X])⟦X⟧ →ₗ[R] (R[X])⟦X⟧ where
  toFun F := PowerSeries.mk fun m ↦ heineBinomialPolyOp q b n (PowerSeries.coeff m F)
  map_add' F G := by ext m; simp
  map_smul' r F := by ext m; simp

theorem heineBinomialCoeffSeriesOp_apply {R : Type*} [CommRing R] (q b : R) (n : ℕ)
    (F : (R[X])⟦X⟧) :
    heineBinomialCoeffSeriesOp q b n F =
      PowerSeries.mk fun m ↦ heineBinomialPolyOp q b n (PowerSeries.coeff m F) := by
  rfl

@[simp, grind =]
theorem coeff_heineBinomialCoeffSeriesOp {R : Type*} [CommRing R] (q b : R) (n : ℕ)
    (F : (R[X])⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (heineBinomialCoeffSeriesOp q b n F) =
      heineBinomialPolyOp q b n (PowerSeries.coeff m F) := by
  rw [heineBinomialCoeffSeriesOp_apply, PowerSeries.coeff_mk]

/-- Coefficientwise action of $\mathrm{T}(b D_q)$ (with $D_q$ differentiating the polynomial
variable in $K[X]$) on formal power series in `(K[X])⟦Y⟧`. -/
noncomputable def chenExpCoeffSeriesOp {K : Type*} [Field K] (q b : K) :
    (K[X])⟦X⟧ →ₗ[K] (K[X])⟦X⟧ where
  toFun F := PowerSeries.mk fun m ↦ chenExpPolyOp q b (PowerSeries.coeff m F)
  map_add' F G := by ext m; simp
  map_smul' r F := by ext m; simp

theorem chenExpCoeffSeriesOp_apply {K : Type*} [Field K] (q b : K) (F : (K[X])⟦X⟧) :
    chenExpCoeffSeriesOp q b F =
      PowerSeries.mk fun m ↦ chenExpPolyOp q b (PowerSeries.coeff m F) := by
  rfl

@[simp, grind =]
theorem coeff_chenExpCoeffSeriesOp {K : Type*} [Field K] (q b : K)
    (F : (K[X])⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (chenExpCoeffSeriesOp q b F) =
      chenExpPolyOp q b (PowerSeries.coeff m F) := by
  rw [chenExpCoeffSeriesOp_apply, PowerSeries.coeff_mk]

end Operators

end Papers.arxiv_2410_18058
