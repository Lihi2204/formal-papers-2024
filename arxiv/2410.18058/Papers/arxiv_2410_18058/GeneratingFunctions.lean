module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Orozco López, "On the Heine Binomial Operators", arXiv:2410.18058v1,
https://arxiv.org/abs/2410.18058v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_18058/README.md. -/

public import Papers.arxiv_2410_18058.KernelActions

/-!
# Generating Functions for Hahn Polynomials (Theorems 6–9)

Formalizes under standard Lean axioms Theorems 6–9 of Ronald Orozco López, *On the Heine Binomial
Operators*, `arXiv:2410.18058v1` (`L339–429`).

## Main declarations

* `Papers.arxiv_2410_18058.negDeformedBinomCoeff`,
  `Papers.arxiv_2410_18058.negDeformedBinomSeries`,
  `Papers.arxiv_2410_18058.partialThetaSeries`,
  `Papers.arxiv_2410_18058.iterate_chenLiuSeriesDeriv_partialThetaSeries`.
* `Papers.arxiv_2410_18058.coeff_partialThetaSeries_hahnPoly`,
  `Papers.arxiv_2410_18058.hasSum_partialThetaSeries_hahnPoly`,
  `Papers.arxiv_2410_18058.tsum_partialThetaSeries_hahnPoly`,
  `Papers.arxiv_2410_18058.coeff_partialThetaSeries_rogersSzego`,
  `Papers.arxiv_2410_18058.tendsto_partialThetaSeries_hahnPoly`,
  `Papers.arxiv_2410_18058.tsum_inv_qPow_choose_two_hahnPoly_mul_pow`.
* `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_pow`.
* `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_pow_div_qPochhammer`.
* `Papers.arxiv_2410_18058.tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_eq_tsum`,
  `Papers.arxiv_2410_18058.tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_repaired`.

## Source correspondence

* `main.tex` (`arXiv:2410.18058v1`):
  - Lines 339–362 (`Theorem 6`, repaired formal $K\llbracket Y \rrbracket$ and $1 < \lVert q \rVert$
    analytic forms, plus $n \to \infty$ Rogers--Szegő limit):
    `coeff_partialThetaSeries_hahnPoly`, `tsum_partialThetaSeries_hahnPoly`,
    `tendsto_partialThetaSeries_hahnPoly`, `tsum_inv_qPow_choose_two_hahnPoly_mul_pow`.
  - Lines 364–391 (`Theorem 7`): `tsum_hahnPoly_mul_pow`.
  - Lines 393–404 (`Theorem 8`): `tsum_hahnPoly_mul_pow_div_qPochhammer`.
  - Lines 406–429 (`Theorem 9`, repaired):
    `tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_eq_tsum`,
    `tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_repaired`.

## Formalization Notes

* Theorem 6 (`L340–361`): for $0 < \lVert q \rVert < 1$, the partial theta series
  $\sum_{k=0}^\infty q^{-\binom{k}{2}} \Phi_k^{(q^n)}(b, x \mid q) y^k$ has zero radius of
  convergence for generic $(b, x, y)$ (for instance, at $x = 1, b = 0, y \ne 0$ the $k$-th term
  grows like $\lvert q \rvert^{-\binom{k}{2}} \lvert y \rvert^k$); Theorem 6 holds unconditionally
  as a formal power series identity in $K\llbracket Y \rrbracket$ (for all $q \in K$ with
  `negDeformedBinomCoeff`, matching the $q^{-1}$-binomial form whenever $q \ne 0$), and
  analytically for $1 < \lVert q \rVert$ ($\lVert q^{-1} \rVert < 1$) under $n = 0 \lor
  \lVert q^n b y \rVert < 1$. In addition, `L361` terminates at a bare `=`; the limit series equals
  $\sum_{m=0}^\infty q^{-\binom{m}{2}} \mathrm{r}_m(b, x \mid q) Y^m$.
* Theorem 9 (`L408–427`): `L408–414` displays $(x y; q)_\infty {}_2\phi_1(q^n, 0; -x y; q, b y)$
  and `L421–427` displays $(x y; q)_\infty {}_2\phi_1(q^n, 0; x y; q, b y)$, omitting the sign on
  $-x y$ and the factor $(-1)^k q^{\binom{k}{2}}$ from Theorem 3; the repaired evaluation is
  $(-x y; q)_\infty {}_1\phi_1(q^n; -x y; q, -b y)$.
-/

public section

namespace Papers.arxiv_2410_18058

open QCalculus
open scoped Polynomial PowerSeries

/-! ### Theorem 6 Definitions and Algebraic Helpers -/

section Theorem6Defs

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ' (a + b) 1, Nat.choose_one_right, ih,
      Nat.choose_succ_succ' b 1, Nat.choose_one_right]
    ring

/-- Deformed negative-binomial coefficient
$c_q(k, j) = \binom{k + j}{j}_q q^{-j k - \binom{j}{2}}$ entering the formal power series
$(1 \ominus_{1,1} q x Y)_q^{(-k-1)} = \sum_{j=0}^\infty c_q(k, j) (x Y)^j$. -/
def negDeformedBinomCoeff {K : Type*} [Field K] (q : K) (k j : ℕ) : K :=
  QAnalogue.qBinom q (k + j) j * (q ^ (j * k))⁻¹ * (q ^ j.choose 2)⁻¹

theorem negDeformedBinomCoeff_def {K : Type*} [Field K] (q : K) (k j : ℕ) :
    negDeformedBinomCoeff q k j =
      QAnalogue.qBinom q (k + j) j * (q ^ (j * k))⁻¹ * (q ^ j.choose 2)⁻¹ := by
  rfl

@[simp, grind =]
theorem negDeformedBinomCoeff_zero_right {K : Type*} [Field K] (q : K) (k : ℕ) :
    negDeformedBinomCoeff q k 0 = 1 := by
  rw [negDeformedBinomCoeff_def]
  simp

private lemma qBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n j : ℕ) (hjn : j ≤ n) :
    QAnalogue.qBinom q⁻¹ n j = QAnalogue.qBinom q n j * (q ^ (j * (n - j)))⁻¹ := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjn
    simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hjn' : j ≤ n := Nat.le_of_succ_le_succ hjn
      rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ', ih j hjn']
      rcases eq_or_lt_of_le hjn' with rfl | hlt
      · simp
      · have hj1 : j + 1 ≤ n := hlt
        rw [ih (j + 1) hj1]
        have hsub : n + 1 - (j + 1) = n - j := by omega
        have hsub1 : n - (j + 1) + 1 = n - j := by omega
        have hexp1 : (j + 1) * (n - j) = (j + 1) + (j + 1) * (n - (j + 1)) := by
          rw [← hsub1, mul_add, mul_one, add_comm]
        have hexp2 : (j + 1) * (n - j) = (n - j) + j * (n - j) := by
          rw [Nat.succ_mul, add_comm]
        have hq1 : q ^ ((j + 1) * (n - j)) =
            q ^ (j + 1) * q ^ ((j + 1) * (n - (j + 1))) := by
          rw [hexp1, pow_add]
        have hq2 : q ^ ((j + 1) * (n - j)) = q ^ (n - j) * q ^ (j * (n - j)) := by
          rw [hexp2, pow_add]
        have hne1 : q ^ (j + 1) ≠ 0 := pow_ne_zero _ hq
        have hne2 : q ^ ((j + 1) * (n - (j + 1))) ≠ 0 := pow_ne_zero _ hq
        have hne3 : q ^ (n - j) ≠ 0 := pow_ne_zero _ hq
        have hne4 : q ^ (j * (n - j)) ≠ 0 := pow_ne_zero _ hq
        rw [hsub, inv_pow]
        calc
          (q ^ (j + 1))⁻¹ *
                (QAnalogue.qBinom q n (j + 1) * (q ^ ((j + 1) * (n - (j + 1))))⁻¹) +
              QAnalogue.qBinom q n j * (q ^ (j * (n - j)))⁻¹
              = QAnalogue.qBinom q n (j + 1) *
                  (q ^ (j + 1) * q ^ ((j + 1) * (n - (j + 1))))⁻¹ +
                  (q ^ (n - j) * QAnalogue.qBinom q n j) *
                    (q ^ (n - j) * q ^ (j * (n - j)))⁻¹ := by
                rw [mul_inv, mul_inv]; field_simp [hne1, hne2, hne3, hne4]
          _ = (QAnalogue.qBinom q n (j + 1) + q ^ (n - j) * QAnalogue.qBinom q n j) *
                (q ^ ((j + 1) * (n - j)))⁻¹ := by
                rw [← hq1, ← hq2]; ring

/-- Inversion identity for `negDeformedBinomCoeff`: for $q \ne 0$,
$c_q(k, j) = \binom{k + j}{j}_{q^{-1}} (q^{-1})^{\binom{j}{2}}$. -/
theorem negDeformedBinomCoeff_eq_qBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (k j : ℕ) :
    negDeformedBinomCoeff q k j = QAnalogue.qBinom q⁻¹ (k + j) j * (q⁻¹) ^ j.choose 2 := by
  rw [negDeformedBinomCoeff_def, qBinom_inv hq (k + j) j (Nat.le_add_left j k),
    Nat.add_sub_cancel, inv_pow]

/-- Signed $q$-binomial normalization of `negDeformedBinomCoeff` for $q \ne 0$. -/
theorem negDeformedBinomCoeff_eq_signed {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (k j : ℕ) :
    (-1 : K) ^ j * (q ^ (j * (k + 1) + j.choose 2))⁻¹ * QAnalogue.qBinom q (k + j) j *
        (-q) ^ j =
      negDeformedBinomCoeff q k j := by
  rw [negDeformedBinomCoeff_def, show (-q : K) ^ j = (-1 : K) ^ j * q ^ j by
      rw [← neg_one_mul, mul_pow],
    show j * (k + 1) + j.choose 2 = j + (j * k + j.choose 2) by ring,
    pow_add q j, pow_add q (j * k), mul_inv, mul_inv]
  have h1 : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hqj : q ^ j ≠ 0 := pow_ne_zero j hq
  calc
    (-1 : K) ^ j * ((q ^ j)⁻¹ * ((q ^ (j * k))⁻¹ * (q ^ j.choose 2)⁻¹)) *
        QAnalogue.qBinom q (k + j) j * ((-1 : K) ^ j * q ^ j)
        = ((-1 : K) ^ j * (-1 : K) ^ j) * (q ^ j * (q ^ j)⁻¹) *
            QAnalogue.qBinom q (k + j) j * (q ^ (j * k))⁻¹ * (q ^ j.choose 2)⁻¹ := by ring
    _ = QAnalogue.qBinom q (k + j) j * (q ^ (j * k))⁻¹ * (q ^ j.choose 2)⁻¹ := by
          rw [h1, mul_inv_cancel₀ hqj, one_mul, one_mul]

/-- Formal deformed negative-binomial power series
$(1 \ominus_{1,1} q x Y)_q^{(-k-1)} = \sum_{j=0}^\infty c_q(k, j) x^j Y^j \in K\llbracket Y
\rrbracket$. -/
noncomputable def negDeformedBinomSeries {K : Type*} [Field K] (q x : K) (k : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun j ↦ negDeformedBinomCoeff q k j * x ^ j

theorem negDeformedBinomSeries_def {K : Type*} [Field K] (q x : K) (k : ℕ) :
    negDeformedBinomSeries q x k =
      PowerSeries.mk fun j ↦ negDeformedBinomCoeff q k j * x ^ j := by
  rfl

@[simp, grind =]
theorem coeff_negDeformedBinomSeries {K : Type*} [Field K] (q x : K) (k j : ℕ) :
    PowerSeries.coeff j (negDeformedBinomSeries q x k) = negDeformedBinomCoeff q k j * x ^ j := by
  rw [negDeformedBinomSeries_def, PowerSeries.coeff_mk]

/-- Formal partial theta series $\Theta_0(x Y, q^{-1}) = \sum_{m=0}^\infty q^{-\binom{m}{2}} x^m
Y^m \in K\llbracket Y \rrbracket$. -/
noncomputable def partialThetaSeries {K : Type*} [Field K] (q x : K) : K⟦X⟧ :=
  PowerSeries.mk fun m ↦ (q ^ m.choose 2)⁻¹ * x ^ m

theorem partialThetaSeries_def {K : Type*} [Field K] (q x : K) :
    partialThetaSeries q x = PowerSeries.mk fun m ↦ (q ^ m.choose 2)⁻¹ * x ^ m := by
  rfl

@[simp, grind =]
theorem coeff_partialThetaSeries {K : Type*} [Field K] (q x : K) (m : ℕ) :
    PowerSeries.coeff m (partialThetaSeries q x) = (q ^ m.choose 2)⁻¹ * x ^ m := by
  rw [partialThetaSeries_def, PowerSeries.coeff_mk]

end Theorem6Defs

/-! ### Theorem 6 (Formal Power Series Form & $n \to \infty$ Limit, `L339–362`) -/

section FormalTheorem6

open scoped PowerSeries.WithPiTopology

/-- Iterated Chen--Liu derivative of the formal partial theta series: for all $q \in K$,
$D_q^k\{\Theta_0(x Y, q^{-1})\} = (q; q)_k q^{-\binom{k}{2}} x^k (1 \ominus_{1,1} q x
Y)_q^{(-k-1)}$. -/
theorem iterate_chenLiuSeriesDeriv_partialThetaSeries {K : Type*} [Field K] (q x : K) (k : ℕ) :
    (chenLiuSeriesDeriv q)^[k] (partialThetaSeries q x) =
      (TauCeti.qPochhammer q q k * (q ^ k.choose 2)⁻¹ * x ^ k) •
        negDeformedBinomSeries q x k := by
  ext j
  rw [coeff_iterate_chenLiuSeriesDeriv, coeff_partialThetaSeries, LinearMap.map_smul, smul_eq_mul,
    coeff_negDeformedBinomSeries, negDeformedBinomCoeff_def, add_comm j k,
    ← QAnalogue.qBinom_sub_self q (Nat.le_add_right k j), Nat.add_sub_cancel_left,
    choose_two_add k j, pow_add, pow_add, mul_inv, mul_inv, pow_add x k j,
    show k * j = j * k by ring]
  ring

/-- Exact finite-sum coefficient identity for the partial theta generating function of
$\Phi_m^{(q^n)}(b, x \mid q)$ over any field `K` and $q \in K$:
$q^{-\binom{m}{2}} \Phi_m^{(q^n)}(b, x \mid q) =
\sum_{k=0}^m (q^n; q)_k q^{-\binom{k}{2}} b^k c_q(k, m - k) x^{m - k}$. -/
theorem coeff_partialThetaSeries_hahnPoly {K : Type*} [Field K] (q : K) (n : ℕ)
    (b x : K) (m : ℕ) :
    (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x =
      ∑ k ∈ Finset.range (m + 1),
        TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ * b ^ k *
          negDeformedBinomCoeff q k (m - k) * x ^ (m - k) := by
  rw [hahnPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
  have hcho : m.choose 2 = k.choose 2 + k * (m - k) + (m - k).choose 2 := by
    conv_lhs => rw [hm]
    exact choose_two_add k (m - k)
  rw [negDeformedBinomCoeff_def, show k + (m - k) = m by omega,
    QAnalogue.qBinom_sub_self q hkm, hcho, pow_add, pow_add, mul_inv, mul_inv,
    show (m - k) * k = k * (m - k) by ring]
  ring

/-- Formal `HasSum` expansion of
$\sum_{m=0}^\infty q^{-\binom{m}{2}} \Phi_m^{(q^n)}(b, x \mid q) Y^m$ in $K\llbracket Y \rrbracket$
with `PowerSeries.WithPiTopology`, valid for any field `K` with topology and any $q \in K$. -/
theorem hasSum_partialThetaSeries_hahnPoly {K : Type*} [Field K] [TopologicalSpace K] (q : K)
    (n : ℕ) (b x : K) :
    HasSum
      (fun k : ℕ ↦
        (TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ * b ^ k) •
          (PowerSeries.X ^ k * negDeformedBinomSeries q x k))
      (PowerSeries.mk fun m : ℕ ↦ (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m
  rw [PowerSeries.coeff_mk, coeff_partialThetaSeries_hahnPoly q n b x m]
  have hsupp : ∀ k ∉ Finset.range (m + 1),
      PowerSeries.coeff m
        ((TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ * b ^ k) •
          (PowerSeries.X ^ k * negDeformedBinomSeries q x k)) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [LinearMap.map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]
  have hsum_eq :
      (∑ k ∈ Finset.range (m + 1),
          TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ * b ^ k *
            negDeformedBinomCoeff q k (m - k) * x ^ (m - k)) =
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff m
            ((TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ * b ^ k) •
              (PowerSeries.X ^ k * negDeformedBinomSeries q x k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [LinearMap.map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkm)), coeff_negDeformedBinomSeries]
    ring
  rw [hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hsupp

/-- Formal power series expansion in $K\llbracket Y \rrbracket$ over any `T2Space` field `K` and
any $q \in K$:
$\sum_{m=0}^\infty q^{-\binom{m}{2}} \Phi_m^{(q^n)}(b, x \mid q) Y^m =
\sum_{k=0}^\infty (q^n; q)_k q^{-\binom{k}{2}} b^k Y^k (1 \ominus_{1,1} q x Y)_q^{(-k-1)}$. -/
theorem tsum_partialThetaSeries_hahnPoly {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]
    (q : K) (n : ℕ) (b x : K) :
    Summable (fun k : ℕ ↦
        (TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ * b ^ k) •
          (PowerSeries.X ^ k * negDeformedBinomSeries q x k)) ∧
      PowerSeries.mk (fun m : ℕ ↦ (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x) =
        ∑' k : ℕ,
          (TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ * b ^ k) •
            (PowerSeries.X ^ k * negDeformedBinomSeries q x k) := by
  have hhas := hasSum_partialThetaSeries_hahnPoly q n b x
  exact ⟨hhas.summable, hhas.tsum_eq.symm⟩

/-- Exact coefficient identity for the $n \to \infty$ Rogers--Szegő partial theta series over any
field `K` and $q \in K$:
$q^{-\binom{m}{2}} \mathrm{r}_m(b, x \mid q) =
\sum_{k=0}^m q^{-\binom{k}{2}} b^k c_q(k, m - k) x^{m - k}$. -/
theorem coeff_partialThetaSeries_rogersSzego {K : Type*} [Field K] (q b x : K) (m : ℕ) :
    (q ^ m.choose 2)⁻¹ * rogersSzego m q b x =
      ∑ k ∈ Finset.range (m + 1),
        (q ^ k.choose 2)⁻¹ * b ^ k * negDeformedBinomCoeff q k (m - k) * x ^ (m - k) := by
  rw [rogersSzego_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
  have hcho : m.choose 2 = k.choose 2 + k * (m - k) + (m - k).choose 2 := by
    conv_lhs => rw [hm]
    exact choose_two_add k (m - k)
  rw [negDeformedBinomCoeff_def, show k + (m - k) = m by omega,
    QAnalogue.qBinom_sub_self q hkm, hcho, pow_add, pow_add, mul_inv, mul_inv,
    show (m - k) * k = k * (m - k) by ring]
  ring

/-- Formal $n \to \infty$ limit in $\mathbb{k}\llbracket Y \rrbracket$: for $\lVert q \rVert < 1$,
the partial theta generating series of $\Phi_m^{(q^n)}(b, x \mid q)$ converges coefficientwise to
$\sum_{m=0}^\infty q^{-\binom{m}{2}} \mathrm{r}_m(b, x \mid q) Y^m$. -/
theorem tendsto_partialThetaSeries_hahnPoly {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq1 : ‖q‖ < 1) (b x : 𝕜) :
    Filter.Tendsto
        (fun n : ℕ ↦
          PowerSeries.mk fun m : ℕ ↦ (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x)
        Filter.atTop
        (nhds (PowerSeries.mk fun m : ℕ ↦ (q ^ m.choose 2)⁻¹ * rogersSzego m q b x)) ∧
      PowerSeries.mk (fun m : ℕ ↦ (q ^ m.choose 2)⁻¹ * rogersSzego m q b x) =
        ∑' k : ℕ,
          ((q ^ k.choose 2)⁻¹ * b ^ k) • (PowerSeries.X ^ k * negDeformedBinomSeries q x k) := by
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro m
    simpa only [PowerSeries.coeff_mk] using
      (tendsto_hahnPoly_pow_rogersSzego hq1 m b x).const_mul (q ^ m.choose 2)⁻¹
  · have hhas : HasSum
        (fun k : ℕ ↦
          ((q ^ k.choose 2)⁻¹ * b ^ k) • (PowerSeries.X ^ k * negDeformedBinomSeries q x k))
        (PowerSeries.mk fun m : ℕ ↦ (q ^ m.choose 2)⁻¹ * rogersSzego m q b x) := by
      rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
      intro m
      rw [PowerSeries.coeff_mk, coeff_partialThetaSeries_rogersSzego q b x m]
      have hsupp : ∀ k ∉ Finset.range (m + 1),
          PowerSeries.coeff m
            (((q ^ k.choose 2)⁻¹ * b ^ k) •
              (PowerSeries.X ^ k * negDeformedBinomSeries q x k)) = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [LinearMap.map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]
      have hsum_eq :
          (∑ k ∈ Finset.range (m + 1),
              (q ^ k.choose 2)⁻¹ * b ^ k * negDeformedBinomCoeff q k (m - k) * x ^ (m - k)) =
            ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff m
                (((q ^ k.choose 2)⁻¹ * b ^ k) •
                  (PowerSeries.X ^ k * negDeformedBinomSeries q x k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [LinearMap.map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkm)), coeff_negDeformedBinomSeries]
        ring
      rw [hsum_eq]
      exact hasSum_sum_of_ne_finset_zero hsupp
    exact hhas.tsum_eq.symm

end FormalTheorem6

/-! ### Theorem 6 (Analytic Convergence for $1 < \lVert q \rVert$) -/

section AnalyticTheorem6

private lemma summable_pow_choose_two_mul_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {u : ℝ}
    (hu : 0 ≤ u) :
    Summable fun k : ℕ ↦ r ^ k.choose 2 * u ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ r ^ k * u) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const u
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ r ^ k.choose 2 * u ^ k := by positivity
  have hnn1 : 0 ≤ r ^ (k + 1).choose 2 * u ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  calc
    r ^ k.choose 2 * r ^ k * (u ^ k * u) = (r ^ k * u) * (r ^ k.choose 2 * u ^ k) := by ring
    _ ≤ (1 / 2) * (r ^ k.choose 2 * u ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

/-- Nonvanishing $(q; q)_k \ne 0$ in any normed field when $1 < \lVert q \rVert$. -/
theorem qPochhammer_self_ne_zero_of_one_lt_norm {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : 1 < ‖q‖) (k : ℕ) :
    TauCeti.qPochhammer q q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  have hgt : 1 < ‖q * q ^ j‖ := by
    rw [← pow_succ', norm_pow]
    exact one_lt_pow₀ hq (Nat.succ_ne_zero j)
  rw [h, norm_one] at hgt
  exact lt_irrefl 1 hgt

private lemma qPochhammer_pow_mul_inv_pow_choose_two {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (n k : ℕ) :
    TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹ =
      (-1 : K) ^ k * q ^ (n * k) * TauCeti.qPochhammer ((q ^ n)⁻¹) q⁻¹ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hq
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
    have hstep : (1 - q ^ n * q ^ k) * (q ^ k)⁻¹ =
        -q ^ n * (1 - (q ^ n)⁻¹ * (q⁻¹) ^ k) := by
      rw [inv_pow]
      field_simp [hqk, hqn]
      ring
    calc
      TauCeti.qPochhammer (q ^ n) q (k + 1) * (q ^ (k + 1).choose 2)⁻¹
          = (TauCeti.qPochhammer (q ^ n) q k * (q ^ k.choose 2)⁻¹) *
              ((1 - q ^ n * q ^ k) * (q ^ k)⁻¹) := by
            rw [TauCeti.qPochhammer_succ, hch, pow_add, mul_inv]; ring
      _ = ((-1 : K) ^ k * q ^ (n * k) * TauCeti.qPochhammer ((q ^ n)⁻¹) q⁻¹ k) *
            (-q ^ n * (1 - (q ^ n)⁻¹ * (q⁻¹) ^ k)) := by rw [ih, hstep]
      _ = (-1 : K) ^ (k + 1) * q ^ (n * (k + 1)) *
            TauCeti.qPochhammer ((q ^ n)⁻¹) q⁻¹ (k + 1) := by
          rw [TauCeti.qPochhammer_succ, pow_succ (-1 : K) k, Nat.mul_succ, pow_add]; ring

/-- Analytic partial theta generating function for $1 < \lVert q \rVert$: over any complete
nontrivially normed field $\mathbb{k}$, when $1 < \lVert q \rVert$ ($\lVert q^{-1} \rVert < 1$) and
$n = 0 \lor \lVert q^n b y \rVert < 1$, both series converge unconditionally and satisfy
$\sum_{m=0}^\infty q^{-\binom{m}{2}} \Phi_m^{(q^n)}(b, x \mid q) y^m =
\sum_{k=0}^\infty (q^n; q)_k (b y)^k q^{-\binom{k}{2}}
\sum_{j=0}^\infty c_q(k, j) (x y)^j$. -/
theorem tsum_inv_qPow_choose_two_hahnPoly_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : 1 < ‖q‖) (n : ℕ) (b x y : 𝕜)
    (hn : n = 0 ∨ ‖q ^ n * b * y‖ < 1) :
    Summable (fun m : ℕ ↦ (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x * y ^ m) ∧
      Summable (fun k : ℕ ↦
        TauCeti.qPochhammer (q ^ n) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
          ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j) ∧
      (∑' m : ℕ, (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x * y ^ m) =
        ∑' k : ℕ,
          TauCeti.qPochhammer (q ^ n) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
            ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq; linarith
  have hqinv : ‖q⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hq
  rcases hn with rfl | hby
  · have hsum_j : Summable fun j : ℕ ↦ (q ^ j.choose 2)⁻¹ * (x * y) ^ j := by
      refine Summable.of_norm_bounded (summable_pow_choose_two_mul_real (norm_nonneg _) hqinv
        (norm_nonneg (x * y))) fun j ↦ ?_
      rw [norm_mul, norm_inv, norm_pow, norm_pow, ← inv_pow, ← norm_inv]
    have hsum_lhs : Summable fun m : ℕ ↦
        (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ 0) b x * y ^ m := by
      refine hsum_j.congr fun m ↦ ?_
      rw [pow_zero, hahnPoly_one_param, mul_pow]
      ring
    have hterm_k : ∀ k : ℕ,
        TauCeti.qPochhammer (q ^ 0) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
            ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j =
          if k = 0 then ∑' j : ℕ, (q ^ j.choose 2)⁻¹ * (x * y) ^ j else 0 := fun k ↦ by
      cases k with
      | zero =>
        simp only [pow_zero, TauCeti.qPochhammer_zero, show Nat.choose 0 2 = 0 by decide,
          inv_one, mul_one, one_mul, ↓reduceIte]
        refine tsum_congr fun j ↦ ?_
        rw [negDeformedBinomCoeff_def, zero_add, QAnalogue.qBinom_self, mul_zero, pow_zero,
          inv_one, mul_one, one_mul]
      | succ k =>
        rw [pow_zero, TauCeti.qPochhammer_one_left_succ, zero_mul, zero_mul, zero_mul,
          ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.succ_ne_zero k h)]
    have hsum_rhs : Summable fun k : ℕ ↦
        TauCeti.qPochhammer (q ^ 0) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
          ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j := by
      refine (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_).congr fun k ↦ (hterm_k k).symm
      rw [Finset.mem_singleton] at hk
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)
    refine ⟨hsum_lhs, hsum_rhs, ?_⟩
    calc
      ∑' m : ℕ, (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ 0) b x * y ^ m
          = ∑' j : ℕ, (q ^ j.choose 2)⁻¹ * (x * y) ^ j := by
            refine tsum_congr fun m ↦ ?_
            rw [pow_zero, hahnPoly_one_param, mul_pow]
            ring
      _ = ∑' k : ℕ,
            TauCeti.qPochhammer (q ^ 0) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
              ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j := by
            rw [tsum_congr hterm_k, tsum_ite_eq]
  · let F : ℕ × ℕ → 𝕜 := fun p ↦
      TauCeti.qPochhammer (q ^ n) q p.1 * (b * y) ^ p.1 * (q ^ p.1.choose 2)⁻¹ *
        (negDeformedBinomCoeff q p.1 p.2 * (x * y) ^ p.2)
    let C_B : ℝ := 2 * Real.exp (2 / (1 - ‖q⁻¹‖)) / ‖TauCeti.qPochhammerInf q⁻¹ q⁻¹‖
    let C_P : ℝ := Real.exp (‖(q ^ n)⁻¹‖ / (1 - ‖q⁻¹‖))
    let C : ℝ := C_P * C_B
    have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
      have h1 : Summable fun k : ℕ ↦ C * ‖q ^ n * b * y‖ ^ k :=
        (summable_geometric_of_lt_one (norm_nonneg _) hby).mul_left C
      have h2 : Summable fun j : ℕ ↦ ‖q⁻¹‖ ^ j.choose 2 * ‖x * y‖ ^ j :=
        summable_pow_choose_two_mul_real (norm_nonneg _) hqinv (norm_nonneg _)
      have hprod : Summable fun p : ℕ × ℕ ↦
          (C * ‖q ^ n * b * y‖ ^ p.1) * (‖q⁻¹‖ ^ p.2.choose 2 * ‖x * y‖ ^ p.2) :=
        h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod
      dsimp [F]
      rw [show TauCeti.qPochhammer (q ^ n) q p.1 * (b * y) ^ p.1 * (q ^ p.1.choose 2)⁻¹ =
          (-1 : 𝕜) ^ p.1 * TauCeti.qPochhammer ((q ^ n)⁻¹) q⁻¹ p.1 * (q ^ n * b * y) ^ p.1 by
        rw [mul_right_comm _ ((b * y) ^ p.1), qPochhammer_pow_mul_inv_pow_choose_two hq0 n p.1,
          mul_pow, mul_pow, pow_mul]; ring]
      rw [negDeformedBinomCoeff_eq_qBinom_inv hq0 p.1 p.2, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hqp := norm_qPochhammer_le_exp ((q ^ n)⁻¹) hqinv p.1
      have hqb := norm_qBinom_le hqinv (p.1 + p.2) p.2
      calc
        ‖TauCeti.qPochhammer ((q ^ n)⁻¹) q⁻¹ p.1‖ * ‖q ^ n * b * y‖ ^ p.1 *
            (‖QAnalogue.qBinom q⁻¹ (p.1 + p.2) p.2‖ * ‖q⁻¹‖ ^ p.2.choose 2 * ‖x * y‖ ^ p.2)
            = (‖TauCeti.qPochhammer ((q ^ n)⁻¹) q⁻¹ p.1‖ *
                  ‖QAnalogue.qBinom q⁻¹ (p.1 + p.2) p.2‖) *
                ‖q ^ n * b * y‖ ^ p.1 * (‖q⁻¹‖ ^ p.2.choose 2 * ‖x * y‖ ^ p.2) := by ring
        _ ≤ C * ‖q ^ n * b * y‖ ^ p.1 * (‖q⁻¹‖ ^ p.2.choose 2 * ‖x * y‖ ^ p.2) := by
              have hle : ‖TauCeti.qPochhammer ((q ^ n)⁻¹) q⁻¹ p.1‖ *
                  ‖QAnalogue.qBinom q⁻¹ (p.1 + p.2) p.2‖ ≤ C :=
                mul_le_mul hqp hqb (norm_nonneg _) (Real.exp_nonneg _)
              gcongr
        _ = (C * ‖q ^ n * b * y‖ ^ p.1) * (‖q⁻¹‖ ^ p.2.choose 2 * ‖x * y‖ ^ p.2) := by ring
    have hF : Summable F := hF_norm.of_norm
    let sigmaEquiv : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨m, k⟩ ↦ (k.1, m - k.1)
        invFun := fun ⟨k, j⟩ ↦ ⟨k + j, ⟨k, by omega⟩⟩
        left_inv := fun ⟨m, ⟨k, hk⟩⟩ ↦ by
          have hadd : k + (m - k) = m := by omega
          refine Sigma.ext hadd ?_
          exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
        right_inv := fun ⟨k, j⟩ ↦ by
          ext
          · rfl
          · dsimp; omega }
    have hsigma_norm : Summable fun s : (Σ m : ℕ, Fin (m + 1)) ↦ ‖F (sigmaEquiv s)‖ :=
      sigmaEquiv.summable_iff.mpr hF_norm
    have hsigma : Summable fun s : (Σ m : ℕ, Fin (m + 1)) ↦ F (sigmaEquiv s) :=
      sigmaEquiv.summable_iff.mpr hF
    have hfiber : ∀ m : ℕ,
        (∑' k : Fin (m + 1), F (sigmaEquiv ⟨m, k⟩)) =
          (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x * y ^ m := fun m ↦ by
      rw [tsum_fintype]
      dsimp [sigmaEquiv]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ F (k, m - k)) (m + 1),
        coeff_partialThetaSeries_hahnPoly q n b x m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [F]
      rw [mul_pow, mul_pow, show y ^ m = y ^ k * y ^ (m - k) by
        rw [← pow_add, Nat.add_sub_cancel' hkm]]
      ring
    have hsum_lhs : Summable fun m : ℕ ↦
        (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x * y ^ m := by
      rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsigma_norm
      refine Summable.of_norm_bounded hsigma_norm.2 fun m ↦ ?_
      rw [← hfiber m, tsum_fintype, tsum_fintype]
      exact norm_sum_le _ _
    have hrow : ∀ k : ℕ, Summable fun j : ℕ ↦ F (k, j) := fun k ↦
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hF_norm).1 k |>.of_norm
    have hcol_norm : Summable fun k : ℕ ↦ ∑' j : ℕ, ‖F (k, j)‖ :=
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hF_norm).2
    have hsum_rhs : Summable fun k : ℕ ↦
        TauCeti.qPochhammer (q ^ n) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
          ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j := by
      refine Summable.of_norm_bounded hcol_norm fun k ↦ ?_
      have hrew :
          TauCeti.qPochhammer (q ^ n) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
              ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j =
            ∑' j : ℕ, F (k, j) := by
        dsimp [F]; rw [← tsum_mul_left]
      rw [hrew]
      exact norm_tsum_le_tsum_norm (((summable_prod_of_nonneg
        (fun _ ↦ norm_nonneg _)).mp hF_norm).1 k)
    refine ⟨hsum_lhs, hsum_rhs, ?_⟩
    have hway1 :
        ∑' p : ℕ × ℕ, F p =
          ∑' m : ℕ, (q ^ m.choose 2)⁻¹ * hahnPoly m q (q ^ n) b x * y ^ m := by
      rw [← sigmaEquiv.tsum_eq F, hsigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
      exact tsum_congr hfiber
    have hway2 :
        ∑' p : ℕ × ℕ, F p =
          ∑' k : ℕ,
            TauCeti.qPochhammer (q ^ n) q k * (b * y) ^ k * (q ^ k.choose 2)⁻¹ *
              ∑' j : ℕ, negDeformedBinomCoeff q k j * (x * y) ^ j := by
      rw [hF.tsum_prod' hrow]
      refine tsum_congr fun k ↦ ?_
      dsimp [F]
      rw [tsum_mul_left]
    rw [← hway1, hway2]

end AnalyticTheorem6

/-! ### Theorems 7–9: Ordinary and $q$-Exponential Generating Functions -/

section GeneratingFunctions789

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Ordinary generating function of homogeneous Hahn polynomials: for $\lVert q \rVert < 1$,
$\lVert x y \rVert < 1$, and $\lVert b y \rVert < 1$,
$\sum_{m=0}^\infty \Phi_m^{(q^n)}(b, x \mid q) y^m =
\frac{1}{1 - x y} {}_2\phi_1(q^n, q; q x y; q, b y)$. -/
theorem tsum_hahnPoly_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) {b x y : 𝕜} (hxy : ‖x * y‖ < 1)
    (hby : ‖b * y‖ < 1) :
    Summable (fun m : ℕ ↦ hahnPoly m q (q ^ n) b x * y ^ m) ∧
      (∑' m : ℕ, hahnPoly m q (q ^ n) b x * y ^ m) =
        (1 - x * y)⁻¹ * phi21 (q ^ n) q (q * x * y) q (b * y) := by
  by_cases hy : y = 0
  · subst hy
    have hsum : Summable fun m : ℕ ↦ hahnPoly m q (q ^ n) b x * (0 : 𝕜) ^ m := by
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      rw [Finset.mem_singleton] at hm
      rw [zero_pow hm, mul_zero]
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_single 0 (fun m hm ↦ by rw [zero_pow hm, mul_zero]), pow_zero, mul_one,
      hahnPoly_zero, mul_zero, sub_zero, inv_one, one_mul, phi21_eq_tsum, tsum_eq_single 0]
    · simp
    · intro k hk; rw [mul_zero, mul_zero, zero_pow hk, mul_zero]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hb_lt : ‖b‖ < ‖y‖⁻¹ := by
      rw [← one_div, lt_div_iff₀ hy_pos]
      simpa [norm_mul] using hby
    have hx_lt : ‖x‖ < ‖y‖⁻¹ := by
      rw [← one_div, lt_div_iff₀ hy_pos]
      simpa [norm_mul] using hxy
    let R : ℝ := ‖y‖⁻¹
    let ρ : ℝ := (max ‖b‖ ‖x‖ + R) / 2
    have hmax_lt : max ‖b‖ ‖x‖ < R := max_lt hb_lt hx_lt
    have hρ_lt_R : ρ < R := by dsimp [ρ]; linarith
    have hbρ : ‖b‖ < ρ := by
      have : max ‖b‖ ‖x‖ < ρ := by dsimp [ρ]; linarith
      exact (le_max_left _ _).trans_lt this
    have hxρ : ‖x‖ < ρ := by
      have : max ‖b‖ ‖x‖ < ρ := by dsimp [ρ]; linarith
      exact (le_max_right _ _).trans_lt this
    have hsum_disk : ∀ t : 𝕜, ‖t‖ < R → Summable fun m : ℕ ↦ ‖y ^ m‖ * ‖t‖ ^ m := fun t ht ↦ by
      have hyt : ‖y * t‖ < 1 := by
        rw [norm_mul, mul_comm, ← lt_div_iff₀ hy_pos, one_div]
        exact ht
      refine (summable_geometric_of_lt_one (norm_nonneg (y * t)) hyt).congr fun m ↦ ?_
      rw [norm_mul, mul_pow, norm_pow]
    have hsum_ρ : Summable fun m : ℕ ↦ ‖y ^ m‖ * ρ ^ m := by
      have hyρ_nn : 0 ≤ ‖y‖ * ρ := mul_nonneg (norm_nonneg y) ((norm_nonneg b).trans hbρ.le)
      have hyρ_lt : ‖y‖ * ρ < 1 := by
        rw [mul_comm, ← lt_div_iff₀ hy_pos, one_div]
        exact hρ_lt_R
      refine (summable_geometric_of_lt_one hyρ_nn hyρ_lt).congr fun m ↦ ?_
      rw [mul_pow, norm_pow]
    have hf : ∀ t : 𝕜, ‖t‖ < R → (1 - y * t)⁻¹ = ∑' m : ℕ, y ^ m * t ^ m := fun t ht ↦ by
      have hyt : ‖y * t‖ < 1 := by
        rw [norm_mul, mul_comm, ← lt_div_iff₀ hy_pos, one_div]
        exact ht
      rw [← tsum_geometric_of_norm_lt_one hyt]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow]
    obtain ⟨hsum_c, h_eq⟩ := sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow hq b x n hρ_lt_R hbρ hxρ
      hsum_disk hsum_ρ hf
    refine ⟨hsum_c.congr fun m ↦ mul_comm _ _, ?_⟩
    rw [tsum_congr (fun m ↦ mul_comm (hahnPoly m q (q ^ n) b x) (y ^ m)), h_eq, heineBinomialOp_def,
      phi21_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hyx : ‖y * x‖ < 1 := by rwa [mul_comm]
    have hne_inf : TauCeti.qPochhammerInf (y * x) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hyx
    have hne : TauCeti.qPochhammer (y * x) q (k + 1) ≠ 0 :=
      left_ne_zero_of_mul
        ((TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (y * x) (k + 1)) ▸ hne_inf)
    have hqk := qPochhammer_self_ne_zero_of_norm_lt_one hq k
    rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k,
      iterate_chenLiuDeriv_inv_one_sub_mul hq y k hne, TauCeti.qPochhammer_succ_left,
      show y * x * q = q * x * y by ring, show y * x = x * y by ring, mul_pow]
    field_simp [hqk]

/-- First Euler $q$-exponential generating function of homogeneous Hahn polynomials: for
$\lVert q \rVert < 1$, $\lVert x y \rVert < 1$, and $\lVert b y \rVert < 1$,
$\sum_{m=0}^\infty \Phi_m^{(q^n)}(b, x \mid q) \frac{y^m}{(q; q)_m} =
\frac{(q^n b y; q)_\infty}{(x y, b y; q)_\infty}$. -/
theorem tsum_hahnPoly_mul_pow_div_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) {b x y : 𝕜}
    (hxy : ‖x * y‖ < 1) (hby : ‖b * y‖ < 1) :
    Summable (fun m : ℕ ↦ hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m) ∧
      (∑' m : ℕ, hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m) =
        TauCeti.qPochhammerInf (q ^ n * b * y) q /
          (TauCeti.qPochhammerInf (x * y) q * TauCeti.qPochhammerInf (b * y) q) := by
  by_cases hy : y = 0
  · subst hy
    have hsum : Summable fun m : ℕ ↦
        hahnPoly m q (q ^ n) b x * (0 : 𝕜) ^ m / TauCeti.qPochhammer q q m := by
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      rw [Finset.mem_singleton] at hm
      rw [zero_pow hm, mul_zero, zero_div]
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_single 0 (fun m hm ↦ by rw [zero_pow hm, mul_zero, zero_div])]
    simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hb_lt : ‖b‖ < ‖y‖⁻¹ := by
      rw [← one_div, lt_div_iff₀ hy_pos]
      simpa [norm_mul] using hby
    have hx_lt : ‖x‖ < ‖y‖⁻¹ := by
      rw [← one_div, lt_div_iff₀ hy_pos]
      simpa [norm_mul] using hxy
    let R : ℝ := ‖y‖⁻¹
    let ρ : ℝ := (max ‖b‖ ‖x‖ + R) / 2
    have hmax_lt : max ‖b‖ ‖x‖ < R := max_lt hb_lt hx_lt
    have hρ_lt_R : ρ < R := by dsimp [ρ]; linarith
    have hbρ : ‖b‖ < ρ := by
      have : max ‖b‖ ‖x‖ < ρ := by dsimp [ρ]; linarith
      exact (le_max_left _ _).trans_lt this
    have hxρ : ‖x‖ < ρ := by
      have : max ‖b‖ ‖x‖ < ρ := by dsimp [ρ]; linarith
      exact (le_max_right _ _).trans_lt this
    have hsum_disk : ∀ t : 𝕜, ‖t‖ < R →
        Summable fun m : ℕ ↦ ‖y ^ m / TauCeti.qPochhammer q q m‖ * ‖t‖ ^ m := fun t ht ↦ by
      have hyt : ‖y * t‖ < 1 := by
        rw [norm_mul, mul_comm, ← lt_div_iff₀ hy_pos, one_div]
        exact ht
      refine (summable_norm_qBinomial_term 0 hq hyt).congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, mul_pow, norm_div, norm_div, norm_mul,
        norm_pow, norm_pow]
      ring
    let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    have hsum_ρ : Summable fun m : ℕ ↦ ‖y ^ m / TauCeti.qPochhammer q q m‖ * ρ ^ m := by
      have hyρ_nn : 0 ≤ ‖y‖ * ρ := mul_nonneg (norm_nonneg y) ((norm_nonneg b).trans hbρ.le)
      have hyρ_lt : ‖y‖ * ρ < 1 := by
        rw [mul_comm, ← lt_div_iff₀ hy_pos, one_div]
        exact hρ_lt_R
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one hyρ_nn hyρ_lt).mul_left C_q)
      rw [div_eq_mul_inv, norm_mul, norm_pow, mul_pow]
      have h1 := norm_inv_qPochhammer_self_le hq m
      calc
        ‖y‖ ^ m * ‖(TauCeti.qPochhammer q q m)⁻¹‖ * ρ ^ m
            = ‖(TauCeti.qPochhammer q q m)⁻¹‖ * (‖y‖ ^ m * ρ ^ m) := by ring
        _ ≤ C_q * (‖y‖ ^ m * ρ ^ m) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hf : ∀ t : 𝕜, ‖t‖ < R →
        (TauCeti.qPochhammerInf (y * t) q)⁻¹ =
          ∑' m : ℕ, (y ^ m / TauCeti.qPochhammer q q m) * t ^ m := fun t ht ↦ by
      have hyt : ‖y * t‖ < 1 := by
        rw [norm_mul, mul_comm, ← lt_div_iff₀ hy_pos, one_div]
        exact ht
      rw [← one_div, ← tsum_inv_qPochhammer_mul_pow hq hyt]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow]; ring
    obtain ⟨hsum_c, h_eq⟩ := sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow hq b x n hρ_lt_R hbρ hxρ
      hsum_disk hsum_ρ hf
    have hterm : ∀ m : ℕ,
        (y ^ m / TauCeti.qPochhammer q q m) * hahnPoly m q (q ^ n) b x =
          hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m := fun m ↦ by ring
    refine ⟨hsum_c.congr hterm, ?_⟩
    have hyx : ‖y * x‖ < 1 := by rwa [mul_comm]
    have hyb : ‖y * b‖ < 1 := by rwa [mul_comm]
    have hne : TauCeti.qPochhammerInf (y * x) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hyx
    rw [← tsum_congr hterm, h_eq, (heineBinomialOp_inv_qPochhammerInf hq hyb hne n).2,
      show q ^ n * y * b = q ^ n * b * y by ring, show y * x = x * y by ring,
      show y * b = b * y by ring]

/-- Second Euler $q$-exponential generating series of homogeneous Hahn polynomials in
infinite-product form, valid unconditionally for all $b, x, y \in \mathbb{k}$ and
$\lVert q \rVert < 1$. -/
theorem tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_eq_tsum {q : 𝕜} (hq : ‖q‖ < 1)
    (n : ℕ) (b x y : 𝕜) :
    Summable (fun m : ℕ ↦
        q ^ m.choose 2 * hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m) ∧
      (∑' m : ℕ,
          q ^ m.choose 2 * hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m) =
        ∑' k : ℕ,
          (TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k) * (b * y) ^ k *
            q ^ k.choose 2 * TauCeti.qPochhammerInf (-x * q ^ k * y) q := by
  let ρ : ℝ := max ‖b‖ ‖x‖ + 1
  let R : ℝ := ρ + 1
  have hρ_lt_R : ρ < R := by dsimp [R]; linarith
  have hbρ : ‖b‖ < ρ := by dsimp [ρ]; linarith [le_max_left ‖b‖ ‖x‖]
  have hxρ : ‖x‖ < ρ := by dsimp [ρ]; linarith [le_max_right ‖b‖ ‖x‖]
  let C_q : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hsum_disk : ∀ t : 𝕜, ‖t‖ < R →
      Summable fun m : ℕ ↦
        ‖q ^ m.choose 2 * y ^ m / TauCeti.qPochhammer q q m‖ * ‖t‖ ^ m := fun t _ ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_pow_choose_two_mul_real (norm_nonneg q) hq
        (norm_nonneg (y * t))).mul_left C_q)
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, mul_pow]
    have h1 := norm_inv_qPochhammer_self_le hq m
    calc
      ‖q‖ ^ m.choose 2 * ‖y‖ ^ m * ‖(TauCeti.qPochhammer q q m)⁻¹‖ * ‖t‖ ^ m
          = ‖(TauCeti.qPochhammer q q m)⁻¹‖ * (‖q‖ ^ m.choose 2 * (‖y‖ ^ m * ‖t‖ ^ m)) := by ring
      _ ≤ C_q * (‖q‖ ^ m.choose 2 * (‖y‖ ^ m * ‖t‖ ^ m)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum_ρ : Summable fun m : ℕ ↦
      ‖q ^ m.choose 2 * y ^ m / TauCeti.qPochhammer q q m‖ * ρ ^ m := by
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_pow_choose_two_mul_real (norm_nonneg q) hq
        (mul_nonneg (norm_nonneg y) hρ_nn)).mul_left C_q)
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, mul_pow]
    have h1 := norm_inv_qPochhammer_self_le hq m
    calc
      ‖q‖ ^ m.choose 2 * ‖y‖ ^ m * ‖(TauCeti.qPochhammer q q m)⁻¹‖ * ρ ^ m
          = ‖(TauCeti.qPochhammer q q m)⁻¹‖ * (‖q‖ ^ m.choose 2 * (‖y‖ ^ m * ρ ^ m)) := by ring
      _ ≤ C_q * (‖q‖ ^ m.choose 2 * (‖y‖ ^ m * ρ ^ m)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
  have hf : ∀ t : 𝕜, ‖t‖ < R →
      TauCeti.qPochhammerInf (-y * t) q =
        ∑' m : ℕ, (q ^ m.choose 2 * y ^ m / TauCeti.qPochhammer q q m) * t ^ m := fun t _ ↦ by
    rw [← tsum_euler_qPochhammerInf hq (-y * t)]
    refine tsum_congr fun m ↦ ?_
    have hneg : (-1 : 𝕜) ^ m * (-y * t) ^ m = y ^ m * t ^ m := by
      rw [← mul_pow, show (-1 : 𝕜) * (-y * t) = y * t by ring, mul_pow]
    calc
      (-1 : 𝕜) ^ m * q ^ m.choose 2 * (-y * t) ^ m / TauCeti.qPochhammer q q m
          = ((-1 : 𝕜) ^ m * (-y * t) ^ m) * q ^ m.choose 2 / TauCeti.qPochhammer q q m := by ring
      _ = (y ^ m * t ^ m) * q ^ m.choose 2 / TauCeti.qPochhammer q q m := by rw [hneg]
      _ = q ^ m.choose 2 * y ^ m / TauCeti.qPochhammer q q m * t ^ m := by ring
  obtain ⟨hsum_c, h_eq⟩ := sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow hq b x n hρ_lt_R hbρ hxρ
    hsum_disk hsum_ρ hf
  have hterm : ∀ m : ℕ,
      (q ^ m.choose 2 * y ^ m / TauCeti.qPochhammer q q m) * hahnPoly m q (q ^ n) b x =
        q ^ m.choose 2 * hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m :=
    fun m ↦ by ring
  refine ⟨hsum_c.congr hterm, ?_⟩
  rw [← tsum_congr hterm, h_eq, (heineBinomialOp_qPochhammerInf_eq_tsum hq (-y) b x n).2]
  refine tsum_congr fun k ↦ ?_
  rw [heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k, show -(-y) * b = b * y by ring,
    show -y * q ^ k * x = -x * q ^ k * y by ring]

/-- Second Euler $q$-exponential generating function of homogeneous Hahn polynomials: for
$\lVert q \rVert < 1$ and $(-x y; q)_\infty \ne 0$,
$\sum_{m=0}^\infty q^{\binom{m}{2}} \Phi_m^{(q^n)}(b, x \mid q) \frac{y^m}{(q; q)_m} =
(-x y; q)_\infty {}_1\phi_1(q^n; -x y; q, -b y)$,
with the generating series converging unconditionally. -/
theorem tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_repaired {q : 𝕜} (hq : ‖q‖ < 1)
    (n : ℕ) {b x y : 𝕜} (hxy : TauCeti.qPochhammerInf (-(x * y)) q ≠ 0) :
    Summable (fun m : ℕ ↦
        q ^ m.choose 2 * hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m) ∧
      (∑' m : ℕ,
          q ^ m.choose 2 * hahnPoly m q (q ^ n) b x * y ^ m / TauCeti.qPochhammer q q m) =
        TauCeti.qPochhammerInf (-(x * y)) q * phi11 (q ^ n) (-(x * y)) q (-(b * y)) := by
  obtain ⟨hsum, heq⟩ :=
    tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_eq_tsum hq n b x y
  refine ⟨hsum, ?_⟩
  rw [heq, phi11_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-(x * y)) k
  have hne : TauCeti.qPochhammer (-(x * y)) q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ hxy)
  have hdiv : TauCeti.qPochhammerInf (-x * q ^ k * y) q =
      TauCeti.qPochhammerInf (-(x * y)) q / TauCeti.qPochhammer (-(x * y)) q k := by
    rw [show -x * q ^ k * y = -(x * y) * q ^ k by ring]
    exact (eq_div_iff hne).mpr (by rw [mul_comm, ← hfac])
  have hneg1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hdiv, show (-(b * y)) ^ k = (-1 : 𝕜) ^ k * (b * y) ^ k by
    rw [← neg_one_mul, mul_pow]]
  calc
    TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k * (b * y) ^ k *
          q ^ k.choose 2 *
          (TauCeti.qPochhammerInf (-(x * y)) q / TauCeti.qPochhammer (-(x * y)) q k)
        = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) *
            (TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k * (b * y) ^ k *
              q ^ k.choose 2 *
              (TauCeti.qPochhammerInf (-(x * y)) q / TauCeti.qPochhammer (-(x * y)) q k)) := by
          rw [hneg1, one_mul]
    _ = TauCeti.qPochhammerInf (-(x * y)) q *
          (TauCeti.qPochhammer (q ^ n) q k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-(x * y)) q k) *
            ((-1 : 𝕜) ^ k * q ^ k.choose 2) * ((-1 : 𝕜) ^ k * (b * y) ^ k)) := by ring

end GeneratingFunctions789

end Papers.arxiv_2410_18058
