module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Partition Eisenstein Traces and Ramanujan Theta Derivatives

This module defines the partition Eisenstein series, partition Eisenstein traces, partition
weights $\phi_U$ and $\phi_V$, Ramanujan's $q$-series $V_{2t}(q)$, character theta series
$\Theta(\chi; q)$, normalized theta derivatives $R_{2t}(\chi; q)$, and Lambert series
$\mathbf{S}_{2r-1}(q)$ and $\mathbf{A}_{2r-1}(q)$, built atop the canonical `PaperLib` carriers
`PowerSeries.eisensteinSeriesQ`, `PowerSeries.jacobiOddMomentSeries`,
`PowerSeries.jacobiCubeSeries`, and `PowerSeries.ramanujanUSeries`.

## Main declarations

- `Papers.arxiv_2407_08437.qDeriv`: differential operator $D = q \frac{d}{dq}$ on $R⟦q⟧$.
- `Papers.arxiv_2407_08437.partitionEisensteinSeries`: partition Eisenstein series
  $E_\lambda(q) = \prod_{k=1}^n E_{2k}(q)^{m_k}$ over `PowerSeries.eisensteinSeriesQ`.
- `Papers.arxiv_2407_08437.partitionEisensteinTrace`: weight-$2n$ partition Eisenstein trace
  $\mathrm{Tr}_n(\phi; q) = \sum_{\lambda \vdash n} \phi(\lambda) E_\lambda(q)$.
- `Papers.arxiv_2407_08437.phiU`, `Papers.arxiv_2407_08437.phiV`: partition weights for
  $U_{2t}(q)$ and $V_{2t}(q)$.
- `Papers.arxiv_2407_08437.ramanujanV`: Ramanujan's $q$-series $V_{2t}(q)$ (paired with
  `PowerSeries.ramanujanUSeries`).
- `Papers.arxiv_2407_08437.thetaCharSeries`, `Papers.arxiv_2407_08437.generalizedR`: formal
  character theta series $\Theta(\chi; q)$ and normalized derivatives $R_{2t}(\chi; q)$.
- `Papers.arxiv_2407_08437.lambertOddSeries`, `Papers.arxiv_2407_08437.altLambertOddSeries`:
  Lambert series $\mathbf{S}_{2r-1}(q)$ and alternating Lambert series $\mathbf{A}_{2r-1}(q)$.

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Equations `\eqref{U}`,
  `\eqref{V}`, `\eqref{diffeq}`, `\eqref{Eisenstein}`, `\eqref{PartitionTrace}`, `\eqref{phiu}`,
  `\eqref{phiv}`, `\eqref{Rdef}`, `\eqref{Sj}`, and `\eqref{AA}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries PaperLib PaperLib.PowerSeries

section Definitions

variable (R : Type*) [CommRing R]

/-- Differential operator $D := q \frac{d}{dq}$ on formal power series $R⟦q⟧$, acting on
$\sum_{n \ge 0} a_n q^n$ by $\sum_{n \ge 0} n a_n q^n$. -/
noncomputable def qDeriv : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := mk fun n ↦ n • coeff n f
  map_add' f g := by ext n; simp
  map_smul' c f := by ext n; simp [smul_eq_mul, nsmul_eq_mul]; ring

theorem qDeriv_def (f : R⟦X⟧) :
    qDeriv R f = mk fun n ↦ n • coeff n f := by
  rw [qDeriv]; rfl

@[simp]
theorem coeff_qDeriv (f : R⟦X⟧) (n : ℕ) :
    coeff n (qDeriv R f) = n • coeff n f := by
  rw [qDeriv_def, coeff_mk]

@[simp]
theorem constantCoeff_qDeriv (f : R⟦X⟧) :
    constantCoeff (qDeriv R f) = 0 := by
  simp [← coeff_zero_eq_constantCoeff]

theorem qDeriv_iter_coeff (f : R⟦X⟧) (t n : ℕ) :
    coeff n ((qDeriv R)^[t] f) = (n ^ t) • coeff n f := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, coeff_qDeriv, ← mul_nsmul', Nat.pow_succ]

/-- The weight-$2n$ partition Eisenstein series
$E_\lambda(q) = \prod_{k=1}^n E_{2k}(q)^{m_k}$ attached to a partition $\lambda \vdash n$. -/
noncomputable def partitionEisensteinSeries [Algebra ℚ R] {n : ℕ} (μ : n.Partition) : R⟦X⟧ :=
  ∏ k ∈ Finset.Icc 1 n, PowerSeries.eisensteinSeriesQ R k ^ TauCeti.partMultiplicity μ k

theorem partitionEisensteinSeries_def [Algebra ℚ R] {n : ℕ} (μ : n.Partition) :
    partitionEisensteinSeries R μ =
      ∏ k ∈ Finset.Icc 1 n, PowerSeries.eisensteinSeriesQ R k ^ TauCeti.partMultiplicity μ k := by
  rw [partitionEisensteinSeries]

@[simp]
theorem partitionEisensteinSeries_zero [Algebra ℚ R] (μ : (0 : ℕ).Partition) :
    partitionEisensteinSeries R μ = 1 := by
  simp [partitionEisensteinSeries]

@[simp]
theorem constantCoeff_partitionEisensteinSeries [Algebra ℚ R] {n : ℕ} (μ : n.Partition) :
    constantCoeff (partitionEisensteinSeries R μ) = 1 := by
  rw [partitionEisensteinSeries_def, map_prod]
  exact Finset.prod_eq_one fun k _ ↦ by simp

/-- The weight-$2n$ partition Eisenstein trace
$\mathrm{Tr}_n(\phi; q) = \sum_{\lambda \vdash n} \phi(\lambda) E_\lambda(q)$. -/
noncomputable def partitionEisensteinTrace [Algebra ℚ R] (n : ℕ) (φ : n.Partition → R) : R⟦X⟧ :=
  ∑ μ : n.Partition, C (φ μ) * partitionEisensteinSeries R μ

theorem partitionEisensteinTrace_def [Algebra ℚ R] (n : ℕ) (φ : n.Partition → R) :
    partitionEisensteinTrace R n φ =
      ∑ μ : n.Partition, C (φ μ) * partitionEisensteinSeries R μ := by
  rw [partitionEisensteinTrace]

/-- Partition weight $\phi_U(\lambda)$ for $\lambda = (1^{m_1}, \dots, n^{m_n}) \vdash n$:
$\phi_U(\lambda) = 4^n (2n+1)! \prod_{k=1}^n \frac{1}{m_k!}
  \left(\frac{B_{2k}}{(2k)(2k)!}\right)^{m_k}$. -/
def phiU [Algebra ℚ R] {n : ℕ} (μ : n.Partition) : R :=
  algebraMap ℚ R ((4 : ℚ) ^ n * ((2 * n + 1).factorial : ℚ) *
    ∏ k ∈ Finset.Icc 1 n,
      (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
        (bernoulli (2 * k) / (2 * (k : ℚ) * ((2 * k).factorial : ℚ))) ^
          TauCeti.partMultiplicity μ k))

theorem phiU_def [Algebra ℚ R] {n : ℕ} (μ : n.Partition) :
    phiU R μ = algebraMap ℚ R ((4 : ℚ) ^ n * ((2 * n + 1).factorial : ℚ) *
      ∏ k ∈ Finset.Icc 1 n,
        (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
          (bernoulli (2 * k) / (2 * (k : ℚ) * ((2 * k).factorial : ℚ))) ^
            TauCeti.partMultiplicity μ k)) := by
  rw [phiU]

@[simp]
theorem phiU_zero [Algebra ℚ R] (μ : (0 : ℕ).Partition) :
    phiU R μ = 1 := by
  simp [phiU]

/-- Partition weight $\phi_V(\lambda)$ for $\lambda = (1^{m_1}, \dots, n^{m_n}) \vdash n$:
$\phi_V(\lambda) = 4^n (2n)! \prod_{k=1}^n \frac{1}{m_k!}
  \left(\frac{(4^k - 1) B_{2k}}{(2k)(2k)!}\right)^{m_k}$. -/
def phiV [Algebra ℚ R] {n : ℕ} (μ : n.Partition) : R :=
  algebraMap ℚ R ((4 : ℚ) ^ n * ((2 * n).factorial : ℚ) *
    ∏ k ∈ Finset.Icc 1 n,
      (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
        (((4 : ℚ) ^ k - 1) * bernoulli (2 * k) /
          (2 * (k : ℚ) * ((2 * k).factorial : ℚ))) ^
          TauCeti.partMultiplicity μ k))

theorem phiV_def [Algebra ℚ R] {n : ℕ} (μ : n.Partition) :
    phiV R μ = algebraMap ℚ R ((4 : ℚ) ^ n * ((2 * n).factorial : ℚ) *
      ∏ k ∈ Finset.Icc 1 n,
        (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹ *
          (((4 : ℚ) ^ k - 1) * bernoulli (2 * k) /
            (2 * (k : ℚ) * ((2 * k).factorial : ℚ))) ^
            TauCeti.partMultiplicity μ k)) := by
  rw [phiV]

@[simp]
theorem phiV_zero [Algebra ℚ R] (μ : (0 : ℕ).Partition) :
    phiV R μ = 1 := by
  simp [phiV]

/-- Numerator $q$-series $\sum_{n \in \mathbb{Z}} (-1)^n (6n+1)^{2t} q^{n(3n+1)/2}$
of $V_{2t}(q)$. -/
def ramanujanVNum (t : ℕ) : R⟦X⟧ :=
  mk fun m ↦ ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    if pentagonal (-n) = m then
      (Int.negOnePow n : R) * ((6 * n + 1 : ℤ) : R) ^ (2 * t) else 0

theorem ramanujanVNum_def (t : ℕ) :
    ramanujanVNum R t = mk fun m ↦ ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      if pentagonal (-n) = m then
        (Int.negOnePow n : R) * ((6 * n + 1 : ℤ) : R) ^ (2 * t) else 0 := by
  rw [ramanujanVNum]

@[simp]
theorem constantCoeff_ramanujanVNum (t : ℕ) :
    constantCoeff (ramanujanVNum R t) = 1 := by
  have hp0 : pentagonal 0 = 0 := by rw [pentagonal_def]; norm_num
  simp [ramanujanVNum, hp0]

/-- Denominator $q$-series $\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n+1)/2}$ of $V_{2t}(q)$,
coinciding with Euler's pentagonal series. -/
noncomputable def ramanujanVDenom : R⟦X⟧ :=
  pentagonalSeries R

theorem ramanujanVDenom_def :
    ramanujanVDenom R = pentagonalSeries R := by
  rw [ramanujanVDenom]

/-- Ramanujan's $q$-series $V_{2t}(q)$ defined as the quotient of
$\sum_{n \in \mathbb{Z}} (-1)^n (6n+1)^{2t} q^{n(3n+1)/2}$ by
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n+1)/2}$ in $R⟦q⟧$. -/
noncomputable def ramanujanV (t : ℕ) : R⟦X⟧ :=
  ramanujanVNum R t * ↑(isUnit_pentagonalSeries (R := R)).unit⁻¹

theorem ramanujanV_def (t : ℕ) :
    ramanujanV R t = ramanujanVNum R t * ↑(isUnit_pentagonalSeries (R := R)).unit⁻¹ := by
  rw [ramanujanV]

@[simp]
theorem constantCoeff_ramanujanV (t : ℕ) :
    constantCoeff (ramanujanV R t) = 1 := by
  rw [ramanujanV_def, map_mul, constantCoeff_ramanujanVNum, one_mul]
  have h := congrArg constantCoeff (Units.mul_inv (isUnit_pentagonalSeries (R := R)).unit)
  rw [map_mul, (isUnit_pentagonalSeries (R := R)).unit_spec, constantCoeff_pentagonalSeries,
    one_mul, map_one] at h
  exact h

/-- Formal character theta series $\Theta(\chi; q) = \sum_{n=1}^{\infty} \chi(n) n^a q^{n^2}$. -/
noncomputable def thetaCharSeries (χ : ℤ → R) (a : ℕ) : R⟦X⟧ :=
  mk fun m ↦
    if m = 0 then 0
    else if m.sqrt ^ 2 = m then χ (m.sqrt : ℤ) * ((m.sqrt : ℕ) : R) ^ a
    else 0

theorem thetaCharSeries_def (χ : ℤ → R) (a : ℕ) :
    thetaCharSeries R χ a = mk fun m ↦
      if m = 0 then 0
      else if m.sqrt ^ 2 = m then χ (m.sqrt : ℤ) * ((m.sqrt : ℕ) : R) ^ a
      else 0 := by
  rw [thetaCharSeries]

@[simp]
theorem constantCoeff_thetaCharSeries (χ : ℤ → R) (a : ℕ) :
    constantCoeff (thetaCharSeries R χ a) = 0 := by
  simp [thetaCharSeries]

theorem qDeriv_pow_iter_thetaCharSeries (χ : ℤ → R) (a t : ℕ) :
    (qDeriv R)^[t] (thetaCharSeries R χ a) = thetaCharSeries R χ (2 * t + a) := by
  ext m
  rw [qDeriv_iter_coeff]
  repeat rw [thetaCharSeries_def, coeff_mk]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    split_ifs with hsq
    · rw [nsmul_eq_mul]
      conv_lhs => arg 1; arg 1; rw [← hsq]
      push_cast
      rw [← pow_mul, pow_add]
      ring
    · simp

/-- Shifted theta series $\tilde{\Theta}(\chi; q) = \sum_{n=1}^{\infty} \chi(n) n^a q^{n^2 - 1}$,
satisfying $q \cdot \tilde{\Theta}(\chi; q) = \Theta(\chi; q)$. -/
noncomputable def thetaCharDivX (χ : ℤ → R) (a : ℕ) : R⟦X⟧ :=
  mk fun m ↦ coeff (m + 1) (thetaCharSeries R χ a)

theorem thetaCharDivX_def (χ : ℤ → R) (a : ℕ) :
    thetaCharDivX R χ a = mk fun m ↦ coeff (m + 1) (thetaCharSeries R χ a) := by
  rw [thetaCharDivX]

@[simp]
theorem constantCoeff_thetaCharDivX (χ : ℤ → R) (a : ℕ) :
    constantCoeff (thetaCharDivX R χ a) = χ 1 := by
  simp [thetaCharDivX, thetaCharSeries]

theorem X_mul_thetaCharDivX (χ : ℤ → R) (a : ℕ) :
    (X : R⟦X⟧) * thetaCharDivX R χ a = thetaCharSeries R χ a := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul]
    simp [thetaCharDivX]

theorem isUnit_thetaCharDivX {χ : ℤ → R} (hχ1 : χ 1 = 1) (a : ℕ) :
    IsUnit (thetaCharDivX R χ a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_thetaCharDivX, hχ1]
  exact isUnit_one

/-- Normalized theta derivative $R_{2t}(\chi; q) = \frac{D^t(\Theta(\chi; q))}{\Theta(\chi; q)}$
for a character/function $\chi$ with $\chi(1) = 1$ and parity $a \in \{0, 1\}$. -/
noncomputable def generalizedR {χ : ℤ → R} (hχ1 : χ 1 = 1) (a t : ℕ) : R⟦X⟧ :=
  thetaCharDivX R χ (2 * t + a) * ↑(isUnit_thetaCharDivX R hχ1 a).unit⁻¹

theorem generalizedR_def {χ : ℤ → R} (hχ1 : χ 1 = 1) (a t : ℕ) :
    generalizedR R hχ1 a t =
      thetaCharDivX R χ (2 * t + a) * ↑(isUnit_thetaCharDivX R hχ1 a).unit⁻¹ := by
  rw [generalizedR]

@[simp]
theorem generalizedR_zero {χ : ℤ → R} (hχ1 : χ 1 = 1) (a : ℕ) :
    generalizedR R hχ1 a 0 = 1 := by
  rw [generalizedR_def, Nat.mul_zero, Nat.zero_add]
  conv_lhs => arg 1; rw [← (isUnit_thetaCharDivX R hχ1 a).unit_spec]
  exact Units.mul_inv (isUnit_thetaCharDivX R hχ1 a).unit

theorem thetaCharSeries_mul_generalizedR {χ : ℤ → R} (hχ1 : χ 1 = 1) (a t : ℕ) :
    thetaCharSeries R χ a * generalizedR R hχ1 a t =
      (qDeriv R)^[t] (thetaCharSeries R χ a) := by
  rw [qDeriv_pow_iter_thetaCharSeries, ← X_mul_thetaCharDivX R χ a,
    ← X_mul_thetaCharDivX R χ (2 * t + a), generalizedR_def]
  calc (X : R⟦X⟧) * thetaCharDivX R χ a *
        (thetaCharDivX R χ (2 * t + a) * ↑(isUnit_thetaCharDivX R hχ1 a).unit⁻¹)
      = (X : R⟦X⟧) * thetaCharDivX R χ (2 * t + a) *
          (thetaCharDivX R χ a * ↑(isUnit_thetaCharDivX R hχ1 a).unit⁻¹) := by ring
    _ = (X : R⟦X⟧) * thetaCharDivX R χ (2 * t + a) *
          (↑(isUnit_thetaCharDivX R hχ1 a).unit * ↑(isUnit_thetaCharDivX R hχ1 a).unit⁻¹) := by
          rw [(isUnit_thetaCharDivX R hχ1 a).unit_spec]
    _ = (X : R⟦X⟧) * thetaCharDivX R χ (2 * t + a) * 1 := by
          rw [Units.mul_inv (isUnit_thetaCharDivX R hχ1 a).unit]
    _ = (X : R⟦X⟧) * thetaCharDivX R χ (2 * t + a) := mul_one _

/-- Lambert series $\mathbf{S}_{2r-1}(q) = \sum_{m \ge 1} \frac{m^{2r-1} q^m}{1 - q^m}$
for $r \ge 1$. -/
noncomputable def lambertOddSeries (r : ℕ) : R⟦X⟧ :=
  TauCeti.divisorSumSeries (2 * r - 1)

theorem lambertOddSeries_def (r : ℕ) :
    lambertOddSeries R r = TauCeti.divisorSumSeries (2 * r - 1) := by
  rw [lambertOddSeries]

/-- Formal Lambert series $\sum_{k \ge 1} f(k) \frac{X^k}{1 - X^k}$ in `R⟦X⟧`. -/
noncomputable def lambertSeries {A : Type*} [Semiring A] (f : ℕ → A) : A⟦X⟧ :=
  mk fun n ↦ ∑ d ∈ n.divisors, f d

theorem coeff_lambertSeries {A : Type*} [Semiring A] (f : ℕ → A) (n : ℕ) :
    coeff n (lambertSeries f) = ∑ d ∈ n.divisors, f d :=
  coeff_mk n _

@[simp]
theorem constantCoeff_lambertSeries {A : Type*} [Semiring A] (f : ℕ → A) :
    constantCoeff (lambertSeries f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lambertSeries, Nat.divisors_zero, Finset.sum_empty]

/-- Formal inverse $(1 - X^m)^{-1} = \sum_{k \ge 0} X^{km}$ of $1 - X^m$ in `A⟦X⟧`. -/
noncomputable def invOneSubXPow (A : Type*) [Semiring A] (m : ℕ) : A⟦X⟧ :=
  mk fun n ↦ if m ∣ n then 1 else 0

theorem coeff_invOneSubXPow (A : Type*) [Semiring A] (m n : ℕ) :
    coeff n (invOneSubXPow A m) = if m ∣ n then 1 else 0 :=
  coeff_mk n _

theorem one_sub_X_pow_mul_invOneSubXPow {A : Type*} [Ring A] {m : ℕ} (hm : m ≠ 0) :
    (1 - (X : A⟦X⟧) ^ m) * invOneSubXPow A m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_invOneSubXPow, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · have hsub : m ∣ n - m := by
      obtain ⟨k, hk⟩ := h1
      cases k with
      | zero => exact absurd (by omega) hm
      | succ k => exact ⟨k, by rw [Nat.mul_succ] at hk; omega⟩
    rw [coeff_invOneSubXPow, ite_eq_left hsub, sub_self, coeff_one,
      ite_eq_right (by omega : n ≠ 0)]
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [sub_zero, coeff_one, ite_eq_left rfl]
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1) h2
  · have hsub : ¬ m ∣ n - m := fun hd ↦ h1 (by
      have := dvd_add hd (dvd_refl m)
      rwa [Nat.sub_add_cancel h2] at this)
    rw [coeff_invOneSubXPow, ite_eq_right hsub, sub_self, coeff_one,
      ite_eq_right (by omega : n ≠ 0)]
  · have hn : n ≠ 0 := fun h ↦ h1 (h ▸ dvd_zero m)
    rw [sub_zero, coeff_one, ite_eq_right hn]

theorem mul_one_sub_X_pow_invOneSubXPow {A : Type*} [Ring A] {m : ℕ} (hm : m ≠ 0) :
    invOneSubXPow A m * (1 - (X : A⟦X⟧) ^ m) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_invOneSubXPow, coeff_mul_X_pow']
  split_ifs with h1 h2 h2
  · have hsub : m ∣ n - m := by
      obtain ⟨k, hk⟩ := h1
      cases k with
      | zero => exact absurd (by omega) hm
      | succ k => exact ⟨k, by rw [Nat.mul_succ] at hk; omega⟩
    rw [coeff_invOneSubXPow, ite_eq_left hsub, sub_self, coeff_one,
      ite_eq_right (by omega : n ≠ 0)]
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [sub_zero, coeff_one, ite_eq_left rfl]
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1) h2
  · have hsub : ¬ m ∣ n - m := fun hd ↦ h1 (by
      have := dvd_add hd (dvd_refl m)
      rwa [Nat.sub_add_cancel h2] at this)
    rw [coeff_invOneSubXPow, ite_eq_right hsub, sub_self, coeff_one,
      ite_eq_right (by omega : n ≠ 0)]
  · have hn : n ≠ 0 := fun h ↦ h1 (h ▸ dvd_zero m)
    rw [sub_zero, coeff_one, ite_eq_right hn]

/-- Alternating Lambert series
$\mathbf{A}_{2r-1}(q) = \sum_{k \ge 1} \frac{(-1)^{k-1} k^{2r-1} q^k}{1 - q^k}$ for $r \ge 1$. -/
noncomputable def altLambertOddSeries (r : ℕ) : R⟦X⟧ :=
  lambertSeries fun k ↦ (-1 : R) ^ (k - 1) * ((k : ℕ) : R) ^ (2 * r - 1)

theorem altLambertOddSeries_def (r : ℕ) :
    altLambertOddSeries R r =
      lambertSeries fun k ↦ (-1 : R) ^ (k - 1) * ((k : ℕ) : R) ^ (2 * r - 1) := by
  rw [altLambertOddSeries]

end Definitions

end Papers.arxiv_2407_08437

end
