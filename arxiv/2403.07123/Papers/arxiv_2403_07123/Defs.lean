module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.LSeries.HurwitzLerchContinuation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.HurwitzZetaZero

/-!
# Definitions for "On certain harmonic zeta functions" (`arXiv:2403.07123`)

Defines all mathematical sequences, generating coefficients, Mellin/Hankel integrals, meromorphic
harmonic zeta functions, and generalized Stieltjes constants introduced or analyzed in
`C_H_Zeta.tex`:

- Harmonic sequences and modular coefficients: `shiftedHarmonic` ($H_n(a)$), `skewHarmonic`
  ($H_n^-$), `shiftedSkewHarmonic` ($H_n^-(a)$), `paramHarmonic` ($\mathcal{H}_n^{(1)}(a)$),
  `periodIndicator` ($f_n(j)$), `periodicHarmonic` ($A_n(k)$), and `bernoulliLogCoeff` ($D_{n,k}$).
- Canonical positive-real Hurwitz zeta extension `hurwitzZetaPos`, its regular part at $s = 1$
  `hurwitzZetaReg`, and generalized Stieltjes constants `stieltjesConst` ($\gamma(m, a)$).
- Hankel contour kernel `hankelKernel`, contour integral `hankelIntegralWith`, `hankelIntegral`
  ($I(s, k)$), Mellin splice `hankelMellinTerm`, `gammaMulZeta`, `gammaZetaLogDeriv`, and the
  harmonic-type zeta function `zetaA` ($\zeta_{A(k)}(s)$).
- Analytic continuations of the parametric, alternating, and odd harmonic zeta functions:
  `zetaH3` ($\zeta_H(s, a, b)$), `zetaH` ($\zeta_H(s, a)$), `paramEulerSumPP`
  ($S_{1,s}^{++}(a, b)$), `etaH` ($\eta_H(s, a)$), `etaHMinus` ($\eta_{H^-}(s, a)$),
  `zetaHMinus` ($\zeta_{H^-}(s)$), and `zetaOdd` ($\zeta_O(s)$).
- Auxiliary constants, integrals, and Stieltjes coefficients: `invGammaDerivAtOne` ($g_m$),
  `zetaAI` ($i_{m,k}$), `altLogIntegral` ($J_m$), `asympConst` ($C_k$), `asympError` ($E(x, k)$),
  `asympAuxiliary` ($f(s, k)$), `laurentCoeffAtOne`, `gammaA`, `gammaH`, `gammaHTilde`,
  `gammaHMinus`, `gammaO`, and `dCoeff`.

## Source correspondence (`C_H_Zeta.tex`)

- Arithmetic definitions: L194, L245, L261, L276–279, Eq. `gAnk` (L332), Eq. `Ank` (L732), Eq.
  `Dnk` (L954–973), Eq. `11` (L1473), Eq. `17` (L1631).
- Analytic functions: L165, L174, Eq. `hhz` (L256), Eq. `hzetaL` (L266), Eq. `Isk` (L668), Eq.
  `2` (L356), Eq. `azetaL` (L814), Eq. `gm-im` (L871), Eq. `Ck` (L1190), Eq. `5` (L1262), Lemma
  `lem3` (L1271), Proposition `ghm1b2-2` (L1431), L1553–1576, Eq. `19` (L391), Eq. `ozeta` (L397),
  Corollaries `ozetaL` (L1698) and `dnL` (L1718).

## Formalization notes

None in definitions; errata in statements and tables are documented in subsequent modules and
`README.md#formalization-notes`.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### Finite Harmonic Sequences and Modular Coefficients -/

/-- Shifted harmonic number $H_n(a) = \sum_{k=0}^n \frac{1}{k + a}$. -/
noncomputable def shiftedHarmonic (n : ℕ) (a : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((k : ℂ) + a)⁻¹

/-- Definitional unfolding of `shiftedHarmonic`. -/
lemma shiftedHarmonic_def (n : ℕ) (a : ℂ) :
    shiftedHarmonic n a = ∑ k ∈ Finset.range (n + 1), ((k : ℂ) + a)⁻¹ := by rfl

@[simp, grind =]
lemma shiftedHarmonic_zero (a : ℂ) : shiftedHarmonic 0 a = a⁻¹ := by
  simp [shiftedHarmonic_def]

/-- Recurrence relation $H_{n+1}(a) = H_n(a) + \frac{1}{n + 1 + a}$. -/
lemma shiftedHarmonic_succ (n : ℕ) (a : ℂ) :
    shiftedHarmonic (n + 1) a = shiftedHarmonic n a + (((n + 1 : ℕ) : ℂ) + a)⁻¹ := by
  simp [shiftedHarmonic_def, Finset.sum_range_succ]

/-- Specialization $H_n(1) = H_{n+1}$. -/
lemma shiftedHarmonic_one_eq_genHarmonic (n : ℕ) :
    shiftedHarmonic n 1 = (Harmonic.genHarmonic (n + 1) 1 : ℂ) := by
  rw [shiftedHarmonic_def, Harmonic.genHarmonic_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_neg_one]
  push_cast
  ring

/-- Skew harmonic number $H_n^- = \sum_{k=1}^n \frac{(-1)^{k-1}}{k}$. -/
noncomputable def skewHarmonic (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) / k

/-- Definitional unfolding of `skewHarmonic`. -/
lemma skewHarmonic_def (n : ℕ) :
    skewHarmonic n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) / k := by rfl

@[simp, grind =]
lemma skewHarmonic_zero : skewHarmonic 0 = 0 := by
  simp [skewHarmonic_def]

/-- Recurrence relation $H_{n+1}^- = H_n^- + \frac{(-1)^n}{n + 1}$. -/
lemma skewHarmonic_succ (n : ℕ) :
    skewHarmonic (n + 1) = skewHarmonic n + (-1 : ℝ) ^ n / (n + 1 : ℕ) := by
  rw [skewHarmonic_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  simp [skewHarmonic_def]

/-- Shifted skew harmonic number $H_n^-(a) = \sum_{j=0}^n \frac{(-1)^j}{j + a}$. -/
noncomputable def shiftedSkewHarmonic (n : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j / ((j : ℂ) + a)

/-- Definitional unfolding of `shiftedSkewHarmonic`. -/
lemma shiftedSkewHarmonic_def (n : ℕ) (a : ℂ) :
    shiftedSkewHarmonic n a = ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j / ((j : ℂ) + a) := by
  rfl

@[simp, grind =]
lemma shiftedSkewHarmonic_zero (a : ℂ) : shiftedSkewHarmonic 0 a = a⁻¹ := by
  simp [shiftedSkewHarmonic_def, div_eq_mul_inv]

/-- Specialization $H_n^-(1) = H_{n+1}^-$. -/
lemma shiftedSkewHarmonic_one_succ (n : ℕ) :
    shiftedSkewHarmonic n 1 = (skewHarmonic (n + 1) : ℂ) := by
  rw [shiftedSkewHarmonic_def, skewHarmonic_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_add' (fun k : ℕ ↦ (-1 : ℝ) ^ (k - 1) / (k : ℝ)) 0 (n + 1) 1]
  simp only [← Finset.range_eq_Ico]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Parametric harmonic number $\mathcal{H}_n^{(1)}(a) = \sum_{k=1}^n \frac{1}{k + a}$. -/
noncomputable def paramHarmonic (n : ℕ) (a : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) + a)⁻¹

/-- Definitional unfolding of `paramHarmonic`. -/
lemma paramHarmonic_def (n : ℕ) (a : ℂ) :
    paramHarmonic n a = ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) + a)⁻¹ := by rfl

@[simp, grind =]
lemma paramHarmonic_zero (a : ℂ) : paramHarmonic 0 a = 0 := by
  simp [paramHarmonic_def]

/-- Shift relation $\mathcal{H}_{n+1}^{(1)}(a) = H_n(a + 1)$. -/
lemma paramHarmonic_succ_eq_shiftedHarmonic (n : ℕ) (a : ℂ) :
    paramHarmonic (n + 1) a = shiftedHarmonic n (a + 1) := by
  rw [paramHarmonic_def, shiftedHarmonic_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_add' (fun k : ℕ ↦ ((k : ℂ) + a)⁻¹) 0 (n + 1) 1]
  simp only [← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast; ring_nf

/-- Modular congruence indicator $f_n(j) = 1$ if $j \equiv n \pmod{k}$, else $0$. -/
def periodIndicator (k n j : ℕ) : ℕ :=
  if j % k = n % k then 1 else 0

/-- Definitional unfolding of `periodIndicator`. -/
lemma periodIndicator_def (k n j : ℕ) :
    periodIndicator k n j = if j % k = n % k then 1 else 0 := by rfl

@[simp, grind =]
lemma periodIndicator_self (k n : ℕ) : periodIndicator k n n = 1 := by
  simp [periodIndicator_def]

/-- Harmonic-type modular sequence $A_n(k) = \sum_{j=1}^n \frac{f_n(j)}{j}$. -/
noncomputable def periodicHarmonic (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (periodIndicator k n j : ℝ) / j

/-- Definitional unfolding of `periodicHarmonic`. -/
lemma periodicHarmonic_def (k n : ℕ) :
    periodicHarmonic k n = ∑ j ∈ Finset.Icc 1 n, (periodIndicator k n j : ℝ) / j := by rfl

@[simp, grind =]
lemma periodicHarmonic_zero (k : ℕ) : periodicHarmonic k 0 = 0 := by
  simp [periodicHarmonic_def]

/-- Specialization $A_n(1) = H_n$. -/
lemma periodicHarmonic_one_eq_harmonic (n : ℕ) :
    periodicHarmonic 1 n = Harmonic.genHarmonic n 1 := by
  rw [periodicHarmonic_def, Harmonic.genHarmonic_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [periodIndicator_def, Nat.mod_one, Real.rpow_neg_one, one_div]

/-- Base-range evaluation $A_n(k) = \frac{1}{n}$ for $1 \le n \le k$. -/
lemma periodicHarmonic_of_le {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    periodicHarmonic k n = 1 / (n : ℝ) := by
  rw [periodicHarmonic_def, Finset.sum_eq_single n]
  · simp [periodIndicator_self]
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    have hmod : j % k ≠ n % k := by
      intro heq
      have hjk : j < k := lt_of_lt_of_le (lt_of_le_of_ne hj.2 hne) hnk
      rw [Nat.mod_eq_of_lt hjk] at heq
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · rw [Nat.mod_self] at heq; omega
      · rw [Nat.mod_eq_of_lt hlt] at heq; exact hne heq
    simp [periodIndicator_def, hmod]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩) hnot

/-- Step recurrence $A_{n-k}(k) = A_n(k) - \frac{1}{n}$ for $1 \le k < n$. -/
lemma periodicHarmonic_sub_eq {k n : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    periodicHarmonic k (n - k) = periodicHarmonic k n - 1 / (n : ℝ) := by
  rw [periodicHarmonic_def, periodicHarmonic_def]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Ioc (n - k) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Ioc (n - k) n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1; rw [Finset.mem_Ioc] at hj2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ j ∈ Finset.Icc 1 (n - k), (periodIndicator k (n - k) j : ℝ) / j =
      ∑ j ∈ Finset.Icc 1 (n - k), (periodIndicator k n j : ℝ) / j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmod : (n - k) % k = n % k := by
      have hn' : n = (n - k) + k := by omega
      conv_rhs => rw [hn', Nat.add_mod_right]
    simp [periodIndicator_def, hmod]
  have htail : ∑ j ∈ Finset.Ioc (n - k) n, (periodIndicator k n j : ℝ) / j = 1 / (n : ℝ) := by
    rw [Finset.sum_eq_single n]
    · simp [periodIndicator_self]
    · intro j hj hne
      rw [Finset.mem_Ioc] at hj
      have hmod : j % k ≠ n % k := by
        intro heq
        have hjlt : j < n := lt_of_le_of_ne hj.2 hne
        have hdj := Nat.div_add_mod j k
        have hdn := Nat.div_add_mod n k
        have hlt1 : n - j < k := by omega
        have hdiv : j / k < n / k := by
          by_contra hle
          have hge : n / k ≤ j / k := Nat.le_of_not_lt hle
          have : k * (n / k) ≤ k * (j / k) := Nat.mul_le_mul_left k hge
          omega
        have : k * (n / k - j / k) ≤ n - j := by
          have : k * (n / k) - k * (j / k) = k * (n / k - j / k) := (Nat.mul_sub _ _ _).symm
          omega
        have hge : 1 ≤ n / k - j / k := by omega
        have : k ≤ k * (n / k - j / k) := Nat.le_mul_of_pos_right k hge
        omega
      simp [periodIndicator_def, hmod]
    · intro hnot
      exact absurd (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩) hnot
  rw [hhead, htail]
  ring

/-- Generating coefficient $D_{n,k}$ appearing in the negative-integer values and poles of
$\zeta_{A(k)}(s)$:
$$D_{n,k} = \frac{(-1)^n}{n!} \sum_{j=1}^n \binom{n}{j} \frac{k^{n - 1 - j}}{j} B_{n-j} B_j.$$ -/
noncomputable def bernoulliLogCoeff (n k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
    ∑ j ∈ Finset.Icc 1 n,
      ((n.choose j : ℂ) * ((k : ℂ) ^ ((n : ℤ) - 1 - (j : ℤ))) / (j : ℂ)) *
        ((bernoulli (n - j) : ℚ) : ℂ) * ((bernoulli j : ℚ) : ℂ)

/-- Definitional unfolding of `bernoulliLogCoeff`. -/
lemma bernoulliLogCoeff_def (n k : ℕ) :
    bernoulliLogCoeff n k =
      ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
        ∑ j ∈ Finset.Icc 1 n,
          ((n.choose j : ℂ) * ((k : ℂ) ^ ((n : ℤ) - 1 - (j : ℤ))) / (j : ℂ)) *
            ((bernoulli (n - j) : ℚ) : ℂ) * ((bernoulli j : ℚ) : ℂ) := by rfl

@[simp, grind =]
lemma bernoulliLogCoeff_zero (k : ℕ) : bernoulliLogCoeff 0 k = 0 := by
  simp [bernoulliLogCoeff_def]

/-! ### Positive-Real Hurwitz Zeta Extension and Generalized Stieltjes Constants -/

/-- Positive-real extension of the Hurwitz zeta function for $a > 0$, matching
`HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s` on $(0, 1]$ and shifted by finite terms for
$a > 1$. -/
noncomputable def hurwitzZetaPos (a : ℝ) (s : ℂ) : ℂ :=
  HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
    ∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s)

/-- Definitional unfolding of `hurwitzZetaPos`. -/
lemma hurwitzZetaPos_def (a : ℝ) (s : ℂ) :
    hurwitzZetaPos a s =
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
        ∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) := by rfl

lemma hurwitzZetaPos_eq_of_mem_Ioc {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (s : ℂ) :
    hurwitzZetaPos a s = HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s := by
  have hpos : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr ha.1
  have hle : ⌈a⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using ha.2)
  simp [hurwitzZetaPos_def, show ⌈a⌉₊ - 1 = 0 by omega]

@[simp, grind =]
lemma hurwitzZetaPos_one (s : ℂ) : hurwitzZetaPos 1 s = riemannZeta s := by
  rw [hurwitzZetaPos_eq_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩,
    show ((1 : ℝ) : UnitAddCircle) = 0 by simp, HurwitzZeta.hurwitzZeta_zero]

/-- Entire regularization $\zeta(s, a) - (s - 1)^{-1}$ for $a > 0$, constructed without a removable
singularity at $s = 1$ via `riemannZeta₀`. -/
noncomputable def hurwitzZetaReg (a : ℝ) (s : ℂ) : ℂ :=
  (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - riemannZeta s) -
    (∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s)) +
    riemannZeta₀ s

/-- Definitional unfolding of `hurwitzZetaReg`. -/
lemma hurwitzZetaReg_def (a : ℝ) (s : ℂ) :
    hurwitzZetaReg a s =
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - riemannZeta s) -
        (∑ k ∈ Finset.range (⌈a⌉₊ - 1), (((a - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s)) +
        riemannZeta₀ s := by rfl

lemma hurwitzZetaReg_eq_sub_inv {a : ℝ} {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaReg a s = hurwitzZetaPos a s - (s - 1)⁻¹ := by
  rw [hurwitzZetaReg_def, hurwitzZetaPos_def, riemannZeta_eq_inv_sub_add hs]
  ring

@[simp, grind =]
lemma hurwitzZetaReg_one (s : ℂ) : hurwitzZetaReg 1 s = riemannZeta₀ s := by
  have h1 : ⌈(1 : ℝ)⌉₊ - 1 = 0 := by norm_num
  rw [hurwitzZetaReg_def, h1, Finset.range_zero, Finset.sum_empty,
    show ((1 : ℝ) : UnitAddCircle) = 0 by simp, HurwitzZeta.hurwitzZeta_zero, sub_self, sub_zero,
    zero_add]

/-- Generalized Stieltjes constant $\gamma(m, a)$ defined by the Laurent expansion
$\zeta(s, a) = \frac{1}{s - 1} + \sum_{m=0}^\infty (-1)^m \frac{\gamma(m, a)}{m!} (s - 1)^m$. -/
noncomputable def stieltjesConst (m : ℕ) (a : ℝ) : ℂ :=
  (-1 : ℂ) ^ m * iteratedDeriv m (hurwitzZetaReg a) 1

/-- Definitional unfolding of `stieltjesConst`. -/
lemma stieltjesConst_def (m : ℕ) (a : ℝ) :
    stieltjesConst m a = (-1 : ℂ) ^ m * iteratedDeriv m (hurwitzZetaReg a) 1 := by rfl

@[simp, grind =]
lemma stieltjesConst_zero_one :
    stieltjesConst 0 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simp [stieltjesConst_def, hurwitzZetaReg_one, riemannZeta₀_one]

/-- Helper extracting the $m$-th Stieltjes-type Laurent coefficient around $s = 1$ of a function
with expansion $\frac{c_2}{(s-1)^2} + \frac{c_1}{s-1} + \sum_{m=0}^\infty (-1)^m \frac{a_m}{m!}
(s-1)^m$. -/
noncomputable def laurentCoeffAtOne (f : ℂ → ℂ) (c₂ c₁ : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m *
    iteratedDeriv m
      (fun s : ℂ ↦
        if s = 1 then
          limUnder (𝓝[≠] (1 : ℂ)) (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1))
        else f s - c₂ / (s - 1) ^ 2 - c₁ / (s - 1))
      1

/-- Definitional unfolding of `laurentCoeffAtOne`. -/
lemma laurentCoeffAtOne_def (f : ℂ → ℂ) (c₂ c₁ : ℂ) (m : ℕ) :
    laurentCoeffAtOne f c₂ c₁ m =
      (-1 : ℂ) ^ m *
        iteratedDeriv m
          (fun s : ℂ ↦
            if s = 1 then
              limUnder (𝓝[≠] (1 : ℂ)) (fun z ↦ f z - c₂ / (z - 1) ^ 2 - c₁ / (z - 1))
            else f s - c₂ / (s - 1) ^ 2 - c₁ / (s - 1))
          1 := by rfl

/-! ### Hankel Contour Integral and $\zeta_{A(k)}(s)$ -/

/-- Holomorphic kernel $\frac{e^{kz}}{e^{kz} - 1} \log\left(\frac{e^z - 1}{z}\right)$ inside the
Hankel contour integral `hankelIntegral`, regularly extended at $z = 0$ by $\frac{1}{2k}$. -/
noncomputable def hankelKernel (k : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then (2 * (k : ℂ))⁻¹
  else Complex.exp ((k : ℂ) * z) / (Complex.exp ((k : ℂ) * z) - 1) *
    Complex.log ((Complex.exp z - 1) / z)

/-- Definitional unfolding of `hankelKernel`. -/
lemma hankelKernel_def (k : ℕ) (z : ℂ) :
    hankelKernel k z =
      if z = 0 then (2 * (k : ℂ))⁻¹
      else Complex.exp ((k : ℂ) * z) / (Complex.exp ((k : ℂ) * z) - 1) *
        Complex.log ((Complex.exp z - 1) / z) := by rfl

/-- Hankel contour integral $I_\varepsilon(s, k) = \frac{1}{2\pi i} \int_{C(\varepsilon)}
\frac{z^{s-1} e^{kz}}{e^{kz}-1} \log\left(\frac{e^z-1}{z}\right)\,dz$ decomposed along the lower
and upper branch-cut rays and circle $C_\varepsilon$. -/
noncomputable def hankelIntegralWith (k : ℕ) (ε : ℝ) (s : ℂ) : ℂ :=
  (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
      (∫ x in Set.Ioi ε,
        (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
          Complex.log ((1 - Complex.exp (-x)) / x)) +
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
          hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ))

/-- Definitional unfolding of `hankelIntegralWith`. -/
lemma hankelIntegralWith_def (k : ℕ) (ε : ℝ) (s : ℂ) :
    hankelIntegralWith k ε s =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (∫ x in Set.Ioi ε,
            (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
              Complex.log ((1 - Complex.exp (-x)) / x)) +
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            (ε : ℂ) ^ s * Complex.exp (Complex.I * s * θ) *
              hankelKernel k ((ε : ℂ) * Complex.exp (Complex.I * θ)) := by rfl

/-- Canonical Hankel integral $I(s, k)$ using cutoff radius $\varepsilon = (2k)^{-1} < 2\pi / k$. -/
noncomputable def hankelIntegral (k : ℕ) (s : ℂ) : ℂ :=
  hankelIntegralWith k (2 * (k : ℝ))⁻¹ s

/-- Definitional unfolding of `hankelIntegral`. -/
lemma hankelIntegral_def (k : ℕ) (s : ℂ) :
    hankelIntegral k s = hankelIntegralWith k (2 * (k : ℝ))⁻¹ s := by rfl

/-- Regularized Mellin term agreeing with $\Gamma(1 - s) I(s, k)$ for $\mathrm{Re}(s) < 1$ and
with $\Gamma(s)^{-1} \int_0^\infty x^{s-1} \frac{e^{-kx}}{e^{-kx}-1}
\log\left(\frac{1-e^{-x}}{x}\right)\,dx$ for $\mathrm{Re}(s) > 0$. -/
noncomputable def hankelMellinTerm (k : ℕ) (s : ℂ) : ℂ :=
  if 0 < s.re then
    (Complex.Gamma s)⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
          Complex.log ((1 - Complex.exp (-x)) / x)
  else Complex.Gamma (1 - s) * hankelIntegral k s

/-- Definitional unfolding of `hankelMellinTerm`. -/
lemma hankelMellinTerm_def (k : ℕ) (s : ℂ) :
    hankelMellinTerm k s =
      if 0 < s.re then
        (Complex.Gamma s)⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ (s - 1) *
              (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
              Complex.log ((1 - Complex.exp (-x)) / x)
      else Complex.Gamma (1 - s) * hankelIntegral k s := by rfl

/-- Meromorphic splice for $\Gamma(s)\zeta(s)$, holomorphic at non-positive even integers $-2m$
($m \ge 1$) via the functional equation $(2\pi)^s \zeta(1 - s) / (2 \cos(\pi s / 2))$. -/
noncomputable def gammaMulZeta (s : ℂ) : ℂ :=
  if 0 < s.re then Complex.Gamma s * riemannZeta s
  else (2 * (Real.pi : ℂ)) ^ s * riemannZeta (1 - s) / (2 * Complex.cos ((Real.pi : ℂ) * s / 2))

/-- Definitional unfolding of `gammaMulZeta`. -/
lemma gammaMulZeta_def (s : ℂ) :
    gammaMulZeta s =
      if 0 < s.re then Complex.Gamma s * riemannZeta s
      else
        (2 * (Real.pi : ℂ)) ^ s * riemannZeta (1 - s) /
          (2 * Complex.cos ((Real.pi : ℂ) * s / 2)) := by rfl

/-- Regularized evaluation of $\psi(s)\zeta(s) + \zeta'(s) = \Gamma(s)^{-1}
\frac{d}{ds}\bigl(\Gamma(s)\zeta(s)\bigr)$, avoiding totalization pitfalls at $-2m$. -/
noncomputable def gammaZetaLogDeriv (s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ * deriv gammaMulZeta s

/-- Definitional unfolding of `gammaZetaLogDeriv`. -/
lemma gammaZetaLogDeriv_def (s : ℂ) :
    gammaZetaLogDeriv s = (Complex.Gamma s)⁻¹ * deriv gammaMulZeta s := by rfl

/-- Meromorphic continuation of $\zeta_{A(k)}(s) = \sum_{n=1}^\infty \frac{A_n(k)}{n^s}$. -/
noncomputable def zetaA (k : ℕ) (s : ℂ) : ℂ :=
  hankelMellinTerm k s + riemannZeta (s + 1) -
    (k : ℂ) ^ (-s) * (gammaZetaLogDeriv s - riemannZeta s * Complex.log k)

/-- Definitional unfolding of `zetaA`. -/
lemma zetaA_def (k : ℕ) (s : ℂ) :
    zetaA k s =
      hankelMellinTerm k s + riemannZeta (s + 1) -
        (k : ℂ) ^ (-s) * (gammaZetaLogDeriv s - riemannZeta s * Complex.log k) := by rfl

/-! ### Parametric, Alternating, and Odd Harmonic Zeta Functions -/

/-- Upper-tail Mellin kernel $G_a(x) = \int_x^\infty \frac{e^{-a w}}{1 - e^{-w}}\,dw$. -/
noncomputable def upperMellinTail (a x : ℝ) : ℝ :=
  ∫ w in Set.Ioi x, Real.exp (-a * w) / (1 - Real.exp (-w))

/-- Definitional unfolding of `upperMellinTail`. -/
lemma upperMellinTail_def (a x : ℝ) :
    upperMellinTail a x = ∫ w in Set.Ioi x, Real.exp (-a * w) / (1 - Real.exp (-w)) := by rfl

/-- Regularized constant term $c(a) = G_a(1) + \int_0^1 \left(\frac{e^{-a w}}{1 - e^{-w}} -
\frac{1}{w}\right)\,dw = -\psi(a) - \gamma$. -/
noncomputable def tailConst (a : ℝ) : ℝ :=
  upperMellinTail a 1 + ∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹)

/-- Definitional unfolding of `tailConst`. -/
lemma tailConst_def (a : ℝ) :
    tailConst a =
      upperMellinTail a 1 +
        ∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹) := by rfl

/-- Real-parameter Bernoulli polynomial evaluation $((B_n).map (\mathbb{Q}\to\mathbb{R}))(u)$. -/
noncomputable def realBernoulliEval (n : ℕ) (u : ℝ) : ℝ :=
  ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval u

/-- Definitional unfolding of `realBernoulliEval`. -/
lemma realBernoulliEval_def (n : ℕ) (u : ℝ) :
    realBernoulliEval n u = ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval u := by rfl

/-- Singular truncation of $e^{(a-b)x}/(1 - e^{-x})$ on $(0, 1]$ up to degree $M - 1$. -/
noncomputable def kernelSingularPoly (u : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (M + 1), realBernoulliEval n (u + 1) / (n.factorial : ℝ) * x ^ ((n : ℤ) - 1)

/-- Definitional unfolding of `kernelSingularPoly`. -/
lemma kernelSingularPoly_def (u : ℝ) (M : ℕ) (x : ℝ) :
    kernelSingularPoly u M x =
      ∑ n ∈ Finset.range (M + 1),
        realBernoulliEval n (u + 1) / (n.factorial : ℝ) * x ^ ((n : ℤ) - 1) := by rfl

/-- Singular truncation of $G_a(x)$ on $(0, 1]$ up to degree $M$. -/
noncomputable def tailSingularPoly (a : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  (-Real.log x + tailConst a) -
    ∑ j ∈ Finset.Ico 1 (M + 1), realBernoulliEval j (1 - a) / ((j.factorial : ℝ) * j) * x ^ j

/-- Definitional unfolding of `tailSingularPoly`. -/
lemma tailSingularPoly_def (a : ℝ) (M : ℕ) (x : ℝ) :
    tailSingularPoly a M x =
      (-Real.log x + tailConst a) -
        ∑ j ∈ Finset.Ico 1 (M + 1),
          realBernoulliEval j (1 - a) / ((j.factorial : ℝ) * j) * x ^ j := by rfl

/-- Closed-form Mellin integral of `kernelSingularPoly (a - b) M x * tailSingularPoly a M x` on
$(0, 1]$, continued meromorphically to $\mathbb{C}$. -/
noncomputable def zetaH3RationalPart (M : ℕ) (a b : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (M + 1),
    ((realBernoulliEval n (1 + a - b) : ℂ) / (n.factorial : ℂ)) *
      (((s + (n : ℂ) - 1) ^ 2)⁻¹ + (tailConst a : ℂ) / (s + (n : ℂ) - 1) -
        ∑ j ∈ Finset.Ico 1 (M + 1),
          ((realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))) /
            (s + (n : ℂ) + (j : ℂ) - 1))

/-- Definitional unfolding of `zetaH3RationalPart`. -/
lemma zetaH3RationalPart_def (M : ℕ) (a b : ℝ) (s : ℂ) :
    zetaH3RationalPart M a b s =
      ∑ n ∈ Finset.range (M + 1),
        ((realBernoulliEval n (1 + a - b) : ℂ) / (n.factorial : ℂ)) *
          (((s + (n : ℂ) - 1) ^ 2)⁻¹ + (tailConst a : ℂ) / (s + (n : ℂ) - 1) -
            ∑ j ∈ Finset.Ico 1 (M + 1),
              ((realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))) /
                (s + (n : ℂ) + (j : ℂ) - 1)) := by rfl

/-- Order-$M$ regularized expression for $\zeta_H(s, a, b)$ valid on $\mathrm{Re}(s) > -M$,
resolving removable singularities at $s = -n$ ($n < M$) where $B_{n+1}(1 + a - b) = 0$. -/
noncomputable def zetaH3With (M : ℕ) (s : ℂ) (a b : ℝ) : ℂ :=
  if _h : ∃ n : ℕ, n < M ∧ s = -(n : ℂ) ∧
      realBernoulliEval (n + 1) (1 + a - b) = 0 then
    (let n : ℕ := Nat.floor (-s.re);
    -((-1 : ℂ) ^ n * (n.factorial : ℂ)) *
      ∑ k ∈ Finset.range (n + 1),
        ((realBernoulliEval k (1 + a - b) : ℂ) / (k.factorial : ℂ)) *
          ((realBernoulliEval (n + 1 - k) (1 - a) : ℂ) /
            (((n + 1 - k).factorial : ℂ) * ((n + 1 - k : ℕ) : ℂ))))
  else
    (Complex.Gamma s)⁻¹ *
      ((∫ x in Set.Ioo (0 : ℝ) 1,
          (x : ℂ) ^ (s - 1) *
            ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
              kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) +
        (∫ x in Set.Ioi (1 : ℝ),
          (x : ℂ) ^ (s - 1) *
            ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) *
              upperMellinTail a x : ℝ) : ℂ)) +
        zetaH3RationalPart M a b s)

/-- Definitional unfolding of `zetaH3With`. -/
lemma zetaH3With_def (M : ℕ) (s : ℂ) (a b : ℝ) :
    zetaH3With M s a b =
      if _h : ∃ n : ℕ, n < M ∧ s = -(n : ℂ) ∧
          realBernoulliEval (n + 1) (1 + a - b) = 0 then
        (let n : ℕ := Nat.floor (-s.re);
        -((-1 : ℂ) ^ n * (n.factorial : ℂ)) *
          ∑ k ∈ Finset.range (n + 1),
            ((realBernoulliEval k (1 + a - b) : ℂ) / (k.factorial : ℂ)) *
              ((realBernoulliEval (n + 1 - k) (1 - a) : ℂ) /
                (((n + 1 - k).factorial : ℂ) * ((n + 1 - k : ℕ) : ℂ))))
      else
        (Complex.Gamma s)⁻¹ *
          ((∫ x in Set.Ioo (0 : ℝ) 1,
              (x : ℂ) ^ (s - 1) *
                ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
                  kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) +
            (∫ x in Set.Ioi (1 : ℝ),
              (x : ℂ) ^ (s - 1) *
                ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) *
                  upperMellinTail a x : ℝ) : ℂ)) +
            zetaH3RationalPart M a b s) := by rfl

/-- Evaluation of `zetaH3With` away from removable non-positive integer singularities. -/
lemma zetaH3With_eq_of_not_neg_nat {M : ℕ} {s : ℂ} {a b : ℝ}
    (hs : ¬ ∃ n : ℕ, n < M ∧ s = -(n : ℂ) ∧
      realBernoulliEval (n + 1) (1 + a - b) = 0) :
    zetaH3With M s a b =
      (Complex.Gamma s)⁻¹ *
        ((∫ x in Set.Ioo (0 : ℝ) 1,
            (x : ℂ) ^ (s - 1) *
              ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
                kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) +
          (∫ x in Set.Ioi (1 : ℝ),
            (x : ℂ) ^ (s - 1) *
              ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) *
                upperMellinTail a x : ℝ) : ℂ)) +
          zetaH3RationalPart M a b s) := by
  rw [zetaH3With_def]
  split_ifs
  rfl

/-- Evaluation of `zetaH3With` on the right half-plane $\mathrm{Re}(s) > 0$. -/
lemma zetaH3With_eq_of_re_pos (M : ℕ) {s : ℂ} (hs : 0 < s.re) (a b : ℝ) :
    zetaH3With M s a b =
      (Complex.Gamma s)⁻¹ *
        ((∫ x in Set.Ioo (0 : ℝ) 1,
            (x : ℂ) ^ (s - 1) *
              ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
                kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) +
          (∫ x in Set.Ioi (1 : ℝ),
            (x : ℂ) ^ (s - 1) *
              ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) *
                upperMellinTail a x : ℝ) : ℂ)) +
          zetaH3RationalPart M a b s) := by
  refine zetaH3With_eq_of_not_neg_nat ?_
  rintro ⟨n, _, rfl, _⟩
  simp only [Complex.neg_re, Complex.natCast_re, Left.neg_pos_iff] at hs
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Evaluation of `zetaH3With` at a removable singularity $s = -n$ ($n < M$). -/
lemma zetaH3With_neg_nat {M n : ℕ} (hnM : n < M) {a b : ℝ}
    (hB : realBernoulliEval (n + 1) (1 + a - b) = 0) :
    zetaH3With M (-(n : ℂ)) a b =
      -((-1 : ℂ) ^ n * (n.factorial : ℂ)) *
        ∑ k ∈ Finset.range (n + 1),
          ((realBernoulliEval k (1 + a - b) : ℂ) / (k.factorial : ℂ)) *
            ((realBernoulliEval (n + 1 - k) (1 - a) : ℂ) /
              (((n + 1 - k).factorial : ℂ) * ((n + 1 - k : ℕ) : ℂ))) := by
  rw [zetaH3With_def]
  split_ifs with h
  · have hfloor : Nat.floor (-(-(n : ℂ)).re) = n := by simp
    rw [hfloor]
  · exact absurd ⟨n, hnM, rfl, hB⟩ h

/-- Meromorphic continuation of the three-parameter harmonic Hurwitz zeta function
$\zeta_H(s, a, b) = \sum_{n=0}^\infty \frac{H_n(a)}{(n + b)^s}$ for $a, b > 0$. -/
noncomputable def zetaH3 (s : ℂ) (a b : ℝ) : ℂ :=
  zetaH3With (Nat.floor (max 1 (2 - s.re))) s a b

/-- Definitional unfolding of `zetaH3`. -/
lemma zetaH3_def (s : ℂ) (a b : ℝ) :
    zetaH3 s a b = zetaH3With (Nat.floor (max 1 (2 - s.re))) s a b := by rfl

/-- Meromorphic continuation of the harmonic Hurwitz zeta function
$\zeta_H(s, a) = \sum_{n=0}^\infty \frac{H_n(a)}{(n + a)^s}$ for $a > 0$. -/
noncomputable def zetaH (s : ℂ) (a : ℝ) : ℂ :=
  zetaH3 s a a

/-- Definitional unfolding of `zetaH`. -/
lemma zetaH_def (s : ℂ) (a : ℝ) : zetaH s a = zetaH3 s a a := by rfl

/-- Parametric Euler sum $S_{1,s}^{++}(a, b) = \sum_{n=1}^\infty \frac{\mathcal{H}_n^{(1)}(a)}
{(n + b)^s} = \zeta_H(s, a + 1, b + 1)$ for $a, b > -1$. -/
noncomputable def paramEulerSumPP (s : ℂ) (a b : ℝ) : ℂ :=
  zetaH3 s (a + 1) (b + 1)

/-- Definitional unfolding of `paramEulerSumPP`. -/
lemma paramEulerSumPP_def (s : ℂ) (a b : ℝ) :
    paramEulerSumPP s a b = zetaH3 s (a + 1) (b + 1) := by rfl

/-- Kernel $k_a(x) = \frac{e^{-a x}}{1 + e^{-x}} \Phi(-e^{-x}, 1; a)$ for the alternating harmonic
zeta function $\eta_H(s, a)$. -/
noncomputable def etaHKernel (a : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * x) / (1 + Complex.exp (-(x : ℂ))) *
    Complex.hurwitzLerchPhi (-Complex.exp (-(x : ℂ))) 1 (a : ℂ)

/-- Definitional unfolding of `etaHKernel`. -/
lemma etaHKernel_def (a : ℝ) (x : ℝ) :
    etaHKernel a x =
      Complex.exp (-(a : ℂ) * x) / (1 + Complex.exp (-(x : ℂ))) *
        Complex.hurwitzLerchPhi (-Complex.exp (-(x : ℂ))) 1 (a : ℂ) := by rfl

/-- Entire analytic continuation of $\eta_H(s, a) = \sum_{n=0}^\infty \frac{(-1)^n H_n(a)}
{(n + a)^s}$ via $N$-fold Mellin integration by parts for $a > 0$. -/
noncomputable def etaH (s : ℂ) (a : ℝ) : ℂ :=
  let N : ℕ := Nat.floor (max 0 (1 - s.re)) + 1
  (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) * iteratedDeriv N (etaHKernel a) t

/-- Definitional unfolding of `etaH`. -/
lemma etaH_def (s : ℂ) (a : ℝ) :
    etaH s a =
      let N : ℕ := Nat.floor (max 0 (1 - s.re)) + 1
      (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s + (N : ℂ) - 1) * iteratedDeriv N (etaHKernel a) t := by rfl

/-- Analytic continuation of $\eta_{H^-}(s, a) = \sum_{n=0}^\infty \frac{(-1)^n H_n^-(a)}
{(n + a)^s}$ for $a > 0$, given by the Mellin integral on $\mathrm{Re}(s) > 0$ and the relation
(12)+(16) elsewhere. -/
noncomputable def etaHMinus (s : ℂ) (a : ℝ) : ℂ :=
  if 0 < s.re then
    (Complex.Gamma s)⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * ((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
          Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)
  else
    (2 : ℂ) ^ (-s) * (zetaH s (a / 2) + zetaH s ((a + 1) / 2)) - zetaH s a

/-- Definitional unfolding of `etaHMinus`. -/
lemma etaHMinus_def (s : ℂ) (a : ℝ) :
    etaHMinus s a =
      if 0 < s.re then
        (Complex.Gamma s)⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ (s - 1) * ((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
              Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)
      else
        (2 : ℂ) ^ (-s) * (zetaH s (a / 2) + zetaH s ((a + 1) / 2)) - zetaH s a := by rfl

/-- Meromorphic continuation of $\zeta_{H^-}(s) = \sum_{n=1}^\infty \frac{H_n^-}{n^s}$,
with the removable singularity at $s = 0$ resolved to $\frac{\log 2 - 1}{2}$. -/
noncomputable def zetaHMinus (s : ℂ) : ℂ :=
  if s = 0 then ((Real.log 2 : ℂ) - 1) / 2
  else (2 : ℂ) ^ (-s) * (zetaH s (1 / 2) - zetaH s 1) - etaH s 1

/-- Definitional unfolding of `zetaHMinus`. -/
lemma zetaHMinus_def (s : ℂ) :
    zetaHMinus s =
      if s = 0 then ((Real.log 2 : ℂ) - 1) / 2
      else (2 : ℂ) ^ (-s) * (zetaH s (1 / 2) - zetaH s 1) - etaH s 1 := by rfl

@[simp, grind =]
lemma zetaHMinus_zero : zetaHMinus 0 = ((Real.log 2 : ℂ) - 1) / 2 := by
  simp [zetaHMinus_def]

/-- Evaluation of `zetaHMinus` away from $s = 0$. -/
lemma zetaHMinus_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    zetaHMinus s = (2 : ℂ) ^ (-s) * (zetaH s (1 / 2) - zetaH s 1) - etaH s 1 := by
  rw [zetaHMinus_def, ite_eq_right hs]

/-- Meromorphic continuation of the odd harmonic zeta function
$\zeta_O(s) = \sum_{n=1}^\infty \frac{O_n}{n^s}$, with the removable singularity at $s = 0$
resolved to $0$. -/
noncomputable def zetaOdd (s : ℂ) : ℂ :=
  if s = 0 then 0
  else (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1) * zetaH s 1 - (2 : ℂ) ^ (s - 1) * etaH s 1

/-- Definitional unfolding of `zetaOdd`. -/
lemma zetaOdd_def (s : ℂ) :
    zetaOdd s =
      if s = 0 then 0
      else (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1) * zetaH s 1 - (2 : ℂ) ^ (s - 1) * etaH s 1 := by
  rfl

@[simp, grind =]
lemma zetaOdd_zero : zetaOdd 0 = 0 := by
  simp [zetaOdd_def]

/-- Evaluation of `zetaOdd` away from $s = 0$. -/
lemma zetaOdd_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    zetaOdd s =
      (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1) * zetaH s 1 - (2 : ℂ) ^ (s - 1) * etaH s 1 := by
  rw [zetaOdd_def, ite_eq_right hs]

/-! ### Auxiliary Constants, Integrals, Asymptotics, and Stieltjes Coefficients -/

/-- Taylor derivative $g_m = \left.\frac{d^m}{ds^m} \frac{1}{\Gamma(s)}\right|_{s=1}$. -/
noncomputable def invGammaDerivAtOne (m : ℕ) : ℂ :=
  iteratedDeriv m (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 1

/-- Definitional unfolding of `invGammaDerivAtOne`. -/
lemma invGammaDerivAtOne_def (m : ℕ) :
    invGammaDerivAtOne m = iteratedDeriv m (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 1 := by rfl

/-- Mellin-logarithm integral $i_{m,k} = \int_0^\infty \frac{e^{-kx}}{e^{-kx}-1}
\log\left(\frac{1-e^{-x}}{x}\right) \log^m x\,dx$. -/
noncomputable def zetaAI (m k : ℕ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
      Complex.log ((1 - Complex.exp (-x)) / x) * (Complex.log x) ^ m

/-- Definitional unfolding of `zetaAI`. -/
lemma zetaAI_def (m k : ℕ) :
    zetaAI m k =
      ∫ x in Set.Ioi (0 : ℝ),
        (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
          Complex.log ((1 - Complex.exp (-x)) / x) * (Complex.log x) ^ m := by rfl

/-- Alternating logarithmic integral $J_m = \int_0^\infty \frac{\log(1 - e^{-x})}{1 + e^{-x}}
\log^m x\,dx$. -/
noncomputable def altLogIntegral (m : ℕ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    Complex.log (1 - Complex.exp (-x)) / (1 + Complex.exp (-x)) * (Complex.log x) ^ m

/-- Definitional unfolding of `altLogIntegral`. -/
lemma altLogIntegral_def (m : ℕ) :
    altLogIntegral m =
      ∫ x in Set.Ioi (0 : ℝ),
        Complex.log (1 - Complex.exp (-x)) / (1 + Complex.exp (-x)) * (Complex.log x) ^ m := by rfl

/-- Asymptotic constant $C_k = \frac{1}{2} + \frac{\gamma}{k} - \gamma - \frac{3 + k}{2k} \log k
+ \frac{1}{k^2} \sum_{j=1}^k j\,\gamma(0, j / k)$. -/
noncomputable def asympConst (k : ℕ) : ℝ :=
  1 / 2 + Real.eulerMascheroniConstant / k - Real.eulerMascheroniConstant -
    (3 + (k : ℝ)) / (2 * k) * Real.log k +
    (1 / ((k : ℝ) ^ 2)) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (stieltjesConst 0 ((j : ℝ) / k)).re

/-- Definitional unfolding of `asympConst`. -/
lemma asympConst_def (k : ℕ) :
    asympConst k =
      1 / 2 + Real.eulerMascheroniConstant / k - Real.eulerMascheroniConstant -
        (3 + (k : ℝ)) / (2 * k) * Real.log k +
        (1 / ((k : ℝ) ^ 2)) *
          ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (stieltjesConst 0 ((j : ℝ) / k)).re := by rfl

/-- Remainder term $E(x, k) = \sum_{n \le x} A_n(k) - \frac{x}{k}\log x - \frac{x}{k}(\gamma - 1)
- C_k$. -/
noncomputable def asympError (x : ℝ) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n) -
    x / k * Real.log x - x / k * (Real.eulerMascheroniConstant - 1) - asympConst k

/-- Definitional unfolding of `asympError`. -/
lemma asympError_def (x : ℝ) (k : ℕ) :
    asympError x k =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n) -
        x / k * Real.log x - x / k * (Real.eulerMascheroniConstant - 1) - asympConst k := by rfl

/-- Auxiliary Mellin transform $f(s, k) = s \int_1^\infty t^{-s-1} E(t, k)\,dt$. -/
noncomputable def asympAuxiliary (s : ℂ) (k : ℕ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (asympError t k : ℂ)

/-- Definitional unfolding of `asympAuxiliary`. -/
lemma asympAuxiliary_def (s : ℂ) (k : ℕ) :
    asympAuxiliary s k =
      s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (asympError t k : ℂ) := by rfl

/-- Stieltjes constants $\gamma_{A(k)}(m)$ from the Laurent expansion of $\zeta_{A(k)}(s)$ around
$s = 1$. -/
noncomputable def gammaA (k m : ℕ) : ℂ :=
  laurentCoeffAtOne (zetaA k) (k : ℂ)⁻¹ ((Real.eulerMascheroniConstant : ℂ) / k) m

/-- Definitional unfolding of `gammaA`. -/
lemma gammaA_def (k m : ℕ) :
    gammaA k m =
      laurentCoeffAtOne (zetaA k) (k : ℂ)⁻¹ ((Real.eulerMascheroniConstant : ℂ) / k) m := by
  rfl

/-- Harmonic Hurwitz Stieltjes constants $\gamma_H(m, a)$ from the Laurent expansion of
$\zeta_H(s, a)$ around $s = 1$. -/
noncomputable def gammaH (m : ℕ) (a : ℝ) : ℂ :=
  laurentCoeffAtOne (fun s ↦ zetaH s a) 1 (stieltjesConst 0 a) m

/-- Definitional unfolding of `gammaH`. -/
lemma gammaH_def (m : ℕ) (a : ℝ) :
    gammaH m a = laurentCoeffAtOne (fun s ↦ zetaH s a) 1 (stieltjesConst 0 a) m := by rfl

/-- Alternating harmonic Stieltjes constants $\gamma_{\widetilde{H}}(m)$ from the Taylor expansion
of $\eta_H(s)$ around $s = 1$. -/
noncomputable def gammaHTilde (m : ℕ) : ℂ :=
  laurentCoeffAtOne (fun s ↦ etaH s 1) 0 0 m

/-- Definitional unfolding of `gammaHTilde`. -/
lemma gammaHTilde_def (m : ℕ) :
    gammaHTilde m = laurentCoeffAtOne (fun s ↦ etaH s 1) 0 0 m := by rfl

/-- Skew harmonic Stieltjes constants $\gamma_{H^-}(m)$ from the Laurent expansion of
$\zeta_{H^-}(s)$ around $s = 1$. -/
noncomputable def gammaHMinus (m : ℕ) : ℂ :=
  laurentCoeffAtOne zetaHMinus 0 (Real.log 2) m

/-- Definitional unfolding of `gammaHMinus`. -/
lemma gammaHMinus_def (m : ℕ) :
    gammaHMinus m = laurentCoeffAtOne zetaHMinus 0 (Real.log 2) m := by rfl

/-- Odd harmonic Stieltjes constants $\gamma_O(m)$ from the Laurent expansion of $\zeta_O(s)$ around
$s = 1$. -/
noncomputable def gammaO (m : ℕ) : ℂ :=
  laurentCoeffAtOne zetaOdd (1 / 2 : ℂ) (Real.log 2 + Real.eulerMascheroniConstant / 2) m

/-- Definitional unfolding of `gammaO`. -/
lemma gammaO_def (m : ℕ) :
    gammaO m =
      laurentCoeffAtOne zetaOdd (1 / 2 : ℂ) (Real.log 2 + Real.eulerMascheroniConstant / 2) m := by
  rfl

/-- Laurent coefficients $d_n$ of $S_{1,s}^{++}(0, 1/2)$ around $s = 1$. -/
noncomputable def dCoeff (n : ℕ) : ℂ :=
  laurentCoeffAtOne (fun s ↦ paramEulerSumPP s 0 (1 / 2)) 1 Real.eulerMascheroniConstant n

/-- Definitional unfolding of `dCoeff`. -/
lemma dCoeff_def (n : ℕ) :
    dCoeff n =
      laurentCoeffAtOne (fun s ↦ paramEulerSumPP s 0 (1 / 2)) 1 Real.eulerMascheroniConstant n := by
  rfl

end Papers.arxiv_2403_07123
