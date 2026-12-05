module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Vishnu Namboothiri K, "Some
   asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2411.11890,
   https://arxiv.org/abs/2411.11890. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.DirichletSeries
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Definitions and Basic Arithmetic Estimates (`arXiv:2411.11890` Sections 1–2)

This module defines Cohen–Ramanujan series expansions, shifted arithmetical functions, and
arithmetic mean values on canonical `Mathlib` and `PaperLib` carriers, and proves the two
foundational estimates in Section 2 of Chandran–Namboothiri (`arXiv:2411.11890`):

- Theorem 2.1: the harmonic sum asymptotic
  $\sum_{n \le x} 1/n = \log x + \gamma + O(1/x)$ for $x \ge 1$.
- Lemma 2.2: common-divisor counting bounds
  $\#\{1 \le n \le N : d \mid n \wedge e \mid n\} = \lfloor N / [d, e] \rfloor$ and
  $\#\{1 \le n \le N : d \mid n + h \wedge e \mid n + h\} \le \lfloor (N + h) / [d, e] \rfloor$.
-/

@[expose] public section

namespace Papers.arxiv_2411_11890

open Filter Finset PaperLib
open scoped Topology Asymptotics

/-! ### Cohen–Ramanujan Expansions, Shifts, and Arithmetic Mean Values -/

section CoreDefinitions

/-- An arithmetical function $f : \mathbb{N} \to \mathbb{C}$ admits a Cohen–Ramanujan expansion
$f(n) = \sum_{r=1}^\infty \widehat{f}(r) c_r^s(n)$ of order $s$ with coefficients $\widehat{f}$
if the series converges pointwise to $f(n)$ for every $n \ge 1$. -/
def HasCohenRamanujanExpansion (s : ℕ) (f : ℕ → ℂ) (fHat : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Summable (fun r : ℕ+ ↦ fHat r * Complex.cohenRamanujanSum s r (n : ℤ)) ∧
      (∑' r : ℕ+, fHat r * Complex.cohenRamanujanSum s r (n : ℤ)) = f n

/-- Definitional equality for `HasCohenRamanujanExpansion`. -/
theorem hasCohenRamanujanExpansion_def (s : ℕ) (f : ℕ → ℂ) (fHat : ℕ → ℂ) :
    HasCohenRamanujanExpansion s f fHat ↔
      ∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ+ ↦ fHat r * Complex.cohenRamanujanSum s r (n : ℤ)) ∧
          (∑' r : ℕ+, fHat r * Complex.cohenRamanujanSum s r (n : ℤ)) = f n :=
  Iff.rfl

/-- An arithmetical function $f : \mathbb{N} \to \mathbb{C}$ admits an *absolutely convergent*
Cohen–Ramanujan expansion $f(n) = \sum_{r=1}^\infty \widehat{f}(r) c_r^s(n)$ of order $s$ if
$\sum_{r=1}^\infty |\widehat{f}(r) c_r^s(n)| < \infty$ and the sum equals $f(n)$ for all
$n \ge 1$. -/
def HasAbsConvCohenRamanujanExpansion (s : ℕ) (f : ℕ → ℂ) (fHat : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Summable (fun r : ℕ+ ↦ ‖fHat r * Complex.cohenRamanujanSum s r (n : ℤ)‖) ∧
      (∑' r : ℕ+, fHat r * Complex.cohenRamanujanSum s r (n : ℤ)) = f n

/-- Definitional equality for `HasAbsConvCohenRamanujanExpansion`. -/
theorem hasAbsConvCohenRamanujanExpansion_def (s : ℕ) (f : ℕ → ℂ) (fHat : ℕ → ℂ) :
    HasAbsConvCohenRamanujanExpansion s f fHat ↔
      ∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ+ ↦ ‖fHat r * Complex.cohenRamanujanSum s r (n : ℤ)‖) ∧
          (∑' r : ℕ+, fHat r * Complex.cohenRamanujanSum s r (n : ℤ)) = f n :=
  Iff.rfl

/-- Every absolutely convergent Cohen–Ramanujan expansion is pointwise convergent. -/
theorem HasAbsConvCohenRamanujanExpansion.hasCohenRamanujanExpansion {s : ℕ} {f fHat : ℕ → ℂ}
    (h : HasAbsConvCohenRamanujanExpansion s f fHat) :
    HasCohenRamanujanExpansion s f fHat := fun n hn ↦
  ⟨(h n hn).1.of_norm, (h n hn).2⟩

/-- The $h$-shifted arithmetical function $f_h(n) := f(n + h)$. -/
def shiftedFun (h : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n ↦ f (n + h)

/-- Definitional equality for `shiftedFun`. -/
theorem shiftedFun_def (h : ℕ) (f : ℕ → ℂ) : shiftedFun h f = fun n ↦ f (n + h) :=
  rfl

/-- Pointwise evaluation of `shiftedFun`. -/
@[simp]
theorem shiftedFun_apply (h : ℕ) (f : ℕ → ℂ) (n : ℕ) : shiftedFun h f n = f (n + h) :=
  rfl

/-- At shift $h = 0$, `shiftedFun 0 f = f`. -/
@[simp]
theorem shiftedFun_zero (f : ℕ → ℂ) : shiftedFun 0 f = f := by
  ext n
  simp [shiftedFun]

/-- Predicate asserting that the arithmetic mean value
$M(f) = \lim_{N \to \infty} \frac{1}{N} \sum_{1 \le n \le N} f(n)$ exists and equals $L$. -/
def HasArithMeanValue (f : ℕ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 L)

/-- Definitional equality for `HasArithMeanValue`. -/
theorem hasArithMeanValue_def (f : ℕ → ℂ) (L : ℂ) :
    HasArithMeanValue f L ↔
      Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 L) :=
  Iff.rfl

/-- The arithmetic mean value $M(f) = \lim_{N \to \infty} \frac{1}{N} \sum_{1 \le n \le N} f(n)$.
-/
noncomputable def arithMeanValue (f : ℕ → ℂ) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n)

/-- Definitional equality for `arithMeanValue`. -/
theorem arithMeanValue_def (f : ℕ → ℂ) :
    arithMeanValue f = limUnder atTop (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) :=
  rfl

/-- Uniqueness of the arithmetic mean value when `HasArithMeanValue f L` holds. -/
theorem HasArithMeanValue.arithMeanValue_eq {f : ℕ → ℂ} {L : ℂ} (h : HasArithMeanValue f L) :
    arithMeanValue f = L :=
  h.limUnder_eq

end CoreDefinitions

/-! ### Harmonic Asymptotic and Divisor Counting -/

section BasicEstimates

/-- **Theorem 2.1 (`\label{l1}`, integer case)**: for every integer $N \ge 1$,
$0 < \sum_{n=1}^N \frac{1}{n} - \log N - \gamma \le \frac{1}{N}$. -/
theorem harmonic_Icc_sub_log_sub_eulerMascheroni_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 < (∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹) - Real.log N - Real.eulerMascheroniConstant ∧
      (∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹) - Real.log N - Real.eulerMascheroniConstant ≤
        ((N : ℝ))⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hharm : (∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  rw [hharm]
  have hlow := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  have hhigh := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', show N ≠ 0 by omega,
    ↓reduceIte] at hlow hhigh
  have hlog_step : Real.log ((N : ℝ) + 1) - Real.log N ≤ ((N : ℝ))⁻¹ := by
    have hdiv : Real.log ((N : ℝ) + 1) - Real.log N = Real.log (((N : ℝ) + 1) / (N : ℝ)) :=
      (Real.log_div (by linarith) hN_pos.ne').symm
    rw [hdiv, add_div, div_self hN_pos.ne', add_comm (1 : ℝ)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; exact le_rfl)
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.1 (`\label{l1}`, real $x \ge 1$)**: for every real $x \ge 1$,
$\left|\sum_{1 \le n \le \lfloor x \rfloor} \frac{1}{n} - \log x - \gamma\right| \le \frac{2}{x}$.
-/
theorem harmonic_floor_sub_log_sub_eulerMascheroni_abs_le {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ))⁻¹) - Real.log x - Real.eulerMascheroniConstant| ≤
      2 / x := by
  set N : ℕ := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.floor_pos.mpr hx
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx_pos : (0 : ℝ) < x := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hbounds := harmonic_Icc_sub_log_sub_eulerMascheroni_bounds hN
  have hlog_nonneg : 0 ≤ Real.log x - Real.log N :=
    sub_nonneg.mpr (Real.log_le_log hN_pos hNx)
  have hlog_le : Real.log x - Real.log N ≤ ((N : ℝ))⁻¹ := by
    have h1 : Real.log x - Real.log N ≤ Real.log ((N : ℝ) + 1) - Real.log N :=
      sub_le_sub_right (Real.log_le_log hx_pos hxN1.le) _
    have h2 : Real.log ((N : ℝ) + 1) - Real.log N = Real.log (((N : ℝ) + 1) / (N : ℝ)) :=
      (Real.log_div (by linarith) hN_pos.ne').symm
    rw [h2, add_div, div_self hN_pos.ne', add_comm (1 : ℝ)] at h1
    exact h1.trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; exact le_rfl))
  have hx_le_twoN : x ≤ 2 * (N : ℝ) := by
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hinv_le : ((N : ℝ))⁻¹ ≤ 2 / x := by
    rw [inv_eq_one_div, div_le_div_iff₀ hN_pos hx_pos]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma 2.2 (`\label{l3}`, first part)**: for positive integers $d, e$ and $N \in \mathbb{N}$,
$\#\{1 \le n \le N : d \mid n \wedge e \mid n\} = \lfloor N / [d, e] \rfloor$. -/
theorem card_Icc_dvd_and_dvd_eq {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n)).card = N / Nat.lcm d e := by
  set L := Nat.lcm d e
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hfilt : (Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ e ∣ n) =
      (Finset.Icc 1 (N / L)).image (fun k ↦ L * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.lcm_dvd_iff.symm]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        simp at hn1
      · exact (Nat.le_div_iff_mul_le hL).mpr (by simpa [mul_comm] using hnN)
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hL hk1, ?_⟩, dvd_mul_right L k⟩
      have hmul := (Nat.le_div_iff_mul_le hL).mp hkN
      linarith [show L * k = k * L from mul_comm L k]
  rw [hfilt, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : L ≠ 0)),
    Nat.card_Icc, Nat.add_sub_cancel]

/-- **Lemma 2.2 (`\label{l3}`, second part)**: for positive integers $d, e$ and
$N, h \in \mathbb{N}$,
$\#\{1 \le n \le N : d \mid n + h \wedge e \mid n + h\} \le \lfloor (N + h) / [d, e] \rfloor$. -/
theorem card_Icc_dvd_and_dvd_add_le {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (N h : ℕ) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n + h ∧ e ∣ n + h)).card ≤ (N + h) / Nat.lcm d e := by
  rw [← card_Icc_dvd_and_dvd_eq hd he (N + h)]
  refine Finset.card_le_card_of_injOn (fun n ↦ n + h) ?_ ?_
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    dsimp only
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro n₁ _ n₂ _ heq
    dsimp only at heq
    omega

end BasicEstimates

end Papers.arxiv_2411_11890
