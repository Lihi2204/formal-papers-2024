module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Length Spectrum and Polylogarithmic Tail Convergence

This module formalizes the asymptotic length-spectrum analysis and convergence-divergence
dichotomy for the hyperbolic spectral zeta series in J. S. Dowker, *Casimir energy of hyperbolic
elements*, `arXiv:2402.04107v1`, under standard Lean axioms:

1. **Universal asymptotic geodesic length**: `asymptoticLength x = log x + log (log x)`, its
   positivity for `2 ≤ x`, strict monotonicity on `(1, ∞)`, logarithmic asymptotic equivalence
   `asymptoticLength x / log x → 1`, and the exponential identity
   `exp (-asymptoticLength x * a) = 1 / (x * log x) ^ a`.
2. **Prefix-tail decomposition and strict discrepancy witness**: `polylogPathTerm` and
   `asymptoticPolylogTerm`, exact splitting of `∑_{j=1}^∞` into `Finset.Icc 1 J` plus the shifted
   tail `j ≥ J + 1`, a concrete strictly decreasing-to-`L(j)` sequence `exampleLength` showing
   that replacing `l(j)` by `L(j)` at fixed `J = 50`, `m = 1`, `s = -1 / 2` strictly changes the
   convergent tail sum, and the sharp asymptotic repair showing that the ratio of the two tails
   tends to `1` as `J → ∞`.
3. **Bertrand convergence-divergence dichotomy**: `ser2Term s μ j = (log j)^(2s - μ - 1/2) /
   j^(μ + 1/2)`, proved summable for all `s : ℝ` when `1 / 2 < μ`, summable iff `s < 0` when
   `μ = 1 / 2`, and non-summable for all `s : ℝ` when `μ < 1 / 2`, specializing for integer
   occupation number `m : ℕ` to summability iff `1 ≤ m`.
4. **Polylogarithmic tail dichotomy and asymptotic transfer**: termwise asymptotic equivalence
   `‖polylogPathTerm s (l j) m‖ / ser2Term s.re m j → 1` whenever `l j - asymptoticLength j → 0`,
   establishing absolute summability of `asymptoticPolylogTerm s m` and `polylogPathTerm s (l ·) m`
   for `1 ≤ m` and divergence at `m = 0` for all real `s`.
-/

public section

namespace Papers.arxiv_2402_04107

open Filter Topology

/-! ### 1. Universal Asymptotic Length Function -/

/-- Universal prime-geodesic asymptotic length model `L(x) = log x + log (log x)`. -/
noncomputable def asymptoticLength (x : ℝ) : ℝ :=
  Real.log x + Real.log (Real.log x)

/-- Unapplied definitional equality for `asymptoticLength`. -/
theorem asymptoticLength_def :
    asymptoticLength = fun x ↦ Real.log x + Real.log (Real.log x) := by
  ext x
  rw [asymptoticLength]

/-- Pointwise evaluation of `asymptoticLength`. -/
@[simp]
theorem asymptoticLength_apply (x : ℝ) :
    asymptoticLength x = Real.log x + Real.log (Real.log x) := by
  rw [asymptoticLength]

/-- For `1 < x`, exponentiating `asymptoticLength x` yields `x * log x`. -/
theorem exp_asymptoticLength {x : ℝ} (hx : 1 < x) :
    Real.exp (asymptoticLength x) = x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [asymptoticLength_apply, Real.exp_add, Real.exp_log hx0, Real.exp_log hlog]

/-- Exponential-to-power identity rewriting `exp (-L(x) * a)` as `1 / (x * log x) ^ a` for
`1 < x`. -/
theorem exp_neg_asymptoticLength_mul {x : ℝ} (hx : 1 < x) (a : ℝ) :
    Real.exp (-asymptoticLength x * a) = 1 / (x * Real.log x) ^ a := by
  have hprod : 0 < x * Real.log x := mul_pos (by linarith) (Real.log_pos hx)
  rw [show -asymptoticLength x * a = asymptoticLength x * (-a) by ring,
    Real.exp_mul, exp_asymptoticLength hx, Real.rpow_neg hprod.le, one_div]

/-- For `2 ≤ x`, `1 < x * log x`. -/
theorem one_lt_mul_log {x : ℝ} (hx : 2 ≤ x) : 1 < x * Real.log x := by
  have h2log : 1 < 2 * Real.log 2 := by
    have hexp4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog4 : 1 < Real.log 4 := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hmono : 2 * Real.log 2 ≤ x * Real.log x :=
    mul_le_mul hx (Real.log_le_log (by norm_num) hx)
      (Real.log_nonneg (by norm_num)) (by linarith)
  exact h2log.trans_le hmono

/-- The asymptotic length `L(x) = log x + log (log x)` is strictly positive for all `2 ≤ x`. -/
theorem asymptoticLength_pos {x : ℝ} (hx : 2 ≤ x) : 0 < asymptoticLength x := by
  rw [← Real.one_lt_exp_iff, exp_asymptoticLength (by linarith)]
  exact one_lt_mul_log hx

/-- In particular, `asymptoticLength x` is strictly positive whenever `exp 1 < x`. -/
theorem asymptoticLength_pos_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) :
    0 < asymptoticLength x :=
  asymptoticLength_pos (by linarith [Real.exp_one_gt_d9])

/-- `asymptoticLength` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_asymptoticLength : StrictMonoOn asymptoticLength (Set.Ioi 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlogy : Real.log x < Real.log y := Real.log_lt_log hx0 hxy
  exact add_lt_add hlogy (Real.log_lt_log hlogx hlogy)

/-- `asymptoticLength x → ∞` as `x → ∞`. -/
theorem tendsto_asymptoticLength_atTop :
    Tendsto asymptoticLength atTop atTop := by
  rw [asymptoticLength_def]
  exact Filter.tendsto_atTop_add_right_of_le' atTop 0
    Real.tendsto_log_atTop
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0)

/-- Logarithmic asymptotic equivalence `asymptoticLength x / log x → 1` as `x → ∞`. -/
theorem tendsto_asymptoticLength_div_log :
    Tendsto (fun x : ℝ ↦ asymptoticLength x / Real.log x) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hcomp : Tendsto (fun x : ℝ ↦ 1 + Real.log (Real.log x) / Real.log x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlog_div.comp Real.tendsto_log_atTop)
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [asymptoticLength_apply, add_div, div_self hlog]

/-! ### 2. Polylogarithmic Path-Length Summands and Prefix-Tail Splitting -/

/-- General single-mode polylogarithmic path-length term `l^(2s) Li_{1-2s}(e^{-l(m + 1/2)})`. -/
noncomputable def polylogPathTerm (s : ℂ) (l : ℝ) (m : ℕ) : ℂ :=
  (l : ℂ) ^ (2 * s) *
    Complex.polylog (1 - 2 * s) ((Real.exp (-l * ((m : ℝ) + 1 / 2)) : ℝ) : ℂ)

/-- Unapplied definitional equality for `polylogPathTerm`. -/
theorem polylogPathTerm_def :
    polylogPathTerm = fun (s : ℂ) (l : ℝ) (m : ℕ) ↦
      (l : ℂ) ^ (2 * s) *
        Complex.polylog (1 - 2 * s) ((Real.exp (-l * ((m : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
  ext s l m
  rw [polylogPathTerm]

/-- Pointwise evaluation of `polylogPathTerm`. -/
@[simp]
theorem polylogPathTerm_apply (s : ℂ) (l : ℝ) (m : ℕ) :
    polylogPathTerm s l m =
      (l : ℂ) ^ (2 * s) *
        Complex.polylog (1 - 2 * s) ((Real.exp (-l * ((m : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
  rw [polylogPathTerm]

/-- Universal asymptotic polylogarithmic term `L(j)^(2s) Li_{1-2s}(1 / (j log j)^(m + 1/2))`. -/
noncomputable def asymptoticPolylogTerm (s : ℂ) (m j : ℕ) : ℂ :=
  (asymptoticLength (j : ℝ) : ℂ) ^ (2 * s) *
    Complex.polylog (1 - 2 * s)
      ((1 / ((j : ℝ) * Real.log (j : ℝ)) ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ)

/-- Unapplied definitional equality for `asymptoticPolylogTerm`. -/
theorem asymptoticPolylogTerm_def :
    asymptoticPolylogTerm = fun (s : ℂ) (m j : ℕ) ↦
      (asymptoticLength (j : ℝ) : ℂ) ^ (2 * s) *
        Complex.polylog (1 - 2 * s)
          ((1 / ((j : ℝ) * Real.log (j : ℝ)) ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  ext s m j
  rw [asymptoticPolylogTerm]

/-- Pointwise evaluation of `asymptoticPolylogTerm`. -/
@[simp]
theorem asymptoticPolylogTerm_apply (s : ℂ) (m j : ℕ) :
    asymptoticPolylogTerm s m j =
      (asymptoticLength (j : ℝ) : ℂ) ^ (2 * s) *
        Complex.polylog (1 - 2 * s)
          ((1 / ((j : ℝ) * Real.log (j : ℝ)) ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  rw [asymptoticPolylogTerm]

/-- For `2 ≤ j`, evaluating `polylogPathTerm` at `asymptoticLength j` equals
`asymptoticPolylogTerm s m j`. -/
theorem polylogPathTerm_asymptoticLength_eq (s : ℂ) (m : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    polylogPathTerm s (asymptoticLength (j : ℝ)) m = asymptoticPolylogTerm s m j := by
  have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hj
  simp only [polylogPathTerm_apply, asymptoticPolylogTerm_apply, exp_neg_asymptoticLength_mul hj1]

/-- Exact finite-prefix plus infinite-tail decomposition of the `j ≥ 1` polylogarithmic series
at any cutoff `J : ℕ`. -/
theorem tsum_polylogPathTerm_eq_sum_Icc_add_tsum (s : ℂ) (l : ℕ → ℝ) (m J : ℕ)
    (hsum : Summable fun j : ℕ ↦ polylogPathTerm s (l (j + 1)) m) :
    ∑' j : ℕ, polylogPathTerm s (l (j + 1)) m =
      (∑ j ∈ Finset.Icc 1 J, polylogPathTerm s (l j) m) +
        ∑' j : ℕ, polylogPathTerm s (l (j + J + 1)) m := by
  have hsplit := (hsum.sum_add_tsum_nat_add J).symm
  have hfin : (∑ k ∈ Finset.range J, polylogPathTerm s (l (k + 1)) m) =
      ∑ j ∈ Finset.Icc 1 J, polylogPathTerm s (l j) m := by
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro k _
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      omega
  simpa only [hfin, add_assoc] using hsplit

/-! ### 3. Bertrand Series Convergence-Divergence Dichotomy -/

/-- Leading asymptotic Bertrand-series term `(log j)^(2s - μ - 1/2) / j^(μ + 1/2)` with real
parameter `μ : ℝ`. -/
noncomputable def ser2Term (s μ : ℝ) (j : ℕ) : ℝ :=
  (Real.log (j : ℝ)) ^ (2 * s - μ - 1 / 2) / (j : ℝ) ^ (μ + 1 / 2)

/-- Unapplied definitional equality for `ser2Term`. -/
theorem ser2Term_def :
    ser2Term = fun (s μ : ℝ) (j : ℕ) ↦
      (Real.log (j : ℝ)) ^ (2 * s - μ - 1 / 2) / (j : ℝ) ^ (μ + 1 / 2) := by
  ext s μ j
  rw [ser2Term]

/-- Pointwise evaluation of `ser2Term`. -/
@[simp]
theorem ser2Term_apply (s μ : ℝ) (j : ℕ) :
    ser2Term s μ j =
      (Real.log (j : ℝ)) ^ (2 * s - μ - 1 / 2) / (j : ℝ) ^ (μ + 1 / 2) := by
  rw [ser2Term]

/-- Every Bertrand term `ser2Term s μ j` is strictly positive for `2 ≤ j`. -/
theorem ser2Term_pos (s μ : ℝ) {j : ℕ} (hj : 2 ≤ j) : 0 < ser2Term s μ j := by
  have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hj1) _) (Real.rpow_pos_of_pos hj0 _)

private lemma summable_ser2Term_base_of_half_lt {μ : ℝ} (hμ : 1 / 2 < μ) (s : ℝ) :
    Summable (ser2Term s μ) := by
  set p : ℝ := μ + 1 / 2
  set q : ℝ := (1 + p) / 2
  set r : ℝ := 2 * s - μ - 1 / 2
  have hp : 1 < p := by dsimp [p]; linarith
  have hq : 1 < q := by dsimp [q]; linarith
  have hpq : 0 < p - q := by dsimp [q]; linarith
  have ho := (isLittleO_log_rpow_rpow_atTop r hpq).bound zero_lt_one
  have hev : ∀ᶠ j : ℕ in atTop, ser2Term s μ j ≤ ((j : ℝ) ^ q)⁻¹ := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
        eventually_ge_atTop 2] with j hj hj2
    have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hj2
    have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos hj1
    have hbound : (Real.log (j : ℝ)) ^ r ≤ (j : ℝ) ^ (p - q) := by
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le r),
        Real.norm_of_nonneg (Real.rpow_nonneg hj0.le (p - q))] using hj
    rw [ser2Term_apply]
    calc
      (Real.log (j : ℝ)) ^ r / (j : ℝ) ^ p
          ≤ (j : ℝ) ^ (p - q) / (j : ℝ) ^ p :=
            div_le_div_of_nonneg_right hbound (Real.rpow_nonneg hj0.le p)
      _ = ((j : ℝ) ^ q)⁻¹ := by
            rw [← Real.rpow_sub hj0, show p - q - p = -q by ring, Real.rpow_neg hj0.le]
  have hq_sum : Summable fun j : ℕ ↦ ((j : ℝ) ^ q)⁻¹ := Real.summable_nat_rpow_inv.mpr hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff (N + 2)]
  refine ((summable_nat_add_iff (N + 2)).mpr hq_sum).of_nonneg_of_le
    (fun k ↦ (ser2Term_pos s μ (by omega)).le) (fun k ↦ hN (k + (N + 2)) (by omega))

private lemma not_summable_ser2Term_base_of_lt_half {μ : ℝ} (hμ : μ < 1 / 2) (s : ℝ) :
    ¬ Summable (ser2Term s μ) := by
  set p : ℝ := μ + 1 / 2
  set r : ℝ := 2 * s - μ - 1 / 2
  have hp : 0 < 1 - p := by dsimp [p]; linarith
  have ho := (isLittleO_log_rpow_rpow_atTop (-r) hp).bound zero_lt_one
  have hev : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ ser2Term s μ j := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
        eventually_ge_atTop 2] with j hj hj2
    have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hj2
    have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos hj1
    have hbound : (Real.log (j : ℝ)) ^ (-r) ≤ (j : ℝ) ^ (1 - p) := by
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le (-r)),
        Real.norm_of_nonneg (Real.rpow_nonneg hj0.le (1 - p))] using hj
    have hinv : (j : ℝ) ^ (p - 1) ≤ (Real.log (j : ℝ)) ^ r := by
      have h1 : ((j : ℝ) ^ (1 - p))⁻¹ ≤ ((Real.log (j : ℝ)) ^ (-r))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hlog_pos (-r)) hbound
      simpa [← Real.rpow_neg hj0.le, ← Real.rpow_neg hlog_pos.le] using h1
    rw [ser2Term_apply]
    calc
      (j : ℝ)⁻¹ = (j : ℝ) ^ (p - 1) / (j : ℝ) ^ p := by
        rw [← Real.rpow_sub hj0, show p - 1 - p = (-1 : ℝ) by ring, Real.rpow_neg hj0.le,
          Real.rpow_one]
      _ ≤ (Real.log (j : ℝ)) ^ r / (j : ℝ) ^ p :=
        div_le_div_of_nonneg_right hinv (Real.rpow_nonneg hj0.le p)
  intro hsum
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hharm : Summable fun k : ℕ ↦ ((k + (N + 2) : ℕ) : ℝ)⁻¹ :=
    ((summable_nat_add_iff (N + 2)).mpr hsum).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun k ↦ hN (k + (N + 2)) (by omega))
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N + 2)).mp hharm)

private lemma summable_ser2Term_base_half_iff (s : ℝ) :
    Summable (ser2Term s (1 / 2)) ↔ s < 0 := by
  by_cases hs : 1 / 2 ≤ s
  · refine iff_of_false ?_ (by linarith)
    intro hsum
    have hharm : Summable fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ)⁻¹ := by
      refine ((summable_nat_add_iff 3).mpr hsum).of_nonneg_of_le (fun _ ↦ by positivity) ?_
      intro k
      have hj3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
      have hj0 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by linarith
      have hexp : Real.exp 1 < ((k + 3 : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hlog1 : 1 ≤ Real.log ((k + 3 : ℕ) : ℝ) := by
        have h := Real.log_lt_log (Real.exp_pos 1) hexp
        rw [Real.log_exp] at h
        exact h.le
      have hpow : 1 ≤ (Real.log ((k + 3 : ℕ) : ℝ)) ^ (2 * s - 1) :=
        Real.one_le_rpow hlog1 (by linarith)
      rw [ser2Term_apply]
      have hden : ((k + 3 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) = ((k + 3 : ℕ) : ℝ) := by
        norm_num
      rw [show 2 * s - 1 / 2 - 1 / 2 = 2 * s - 1 by ring, hden, inv_eq_one_div]
      exact div_le_div_of_nonneg_right hpow hj0.le
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 3).mp hharm)
  · push Not at hs
    set r : ℝ := 2 * s - 1
    have hr : r ≤ 0 := by dsimp [r]; linarith
    have h_nonneg : 0 ≤ᶠ[atTop] ser2Term s (1 / 2) := by
      filter_upwards [eventually_ge_atTop 2] with k hk using (ser2Term_pos s (1 / 2) hk).le
    have h_mono : ∀ᶠ k in atTop, ser2Term s (1 / 2) (k + 1) ≤ ser2Term s (1 / 2) k := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
      have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hk0 hkle
      have hrpow_le : (Real.log ((k + 1 : ℕ) : ℝ)) ^ r ≤ (Real.log (k : ℝ)) ^ r :=
        Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le hr
      have hden1 : (k : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) = (k : ℝ) := by norm_num
      have hden2 : ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) = ((k + 1 : ℕ) : ℝ) := by norm_num
      simp only [ser2Term_apply, show 2 * s - 1 / 2 - 1 / 2 = r by dsimp [r]; ring, hden1, hden2]
      calc
        (Real.log ((k + 1 : ℕ) : ℝ)) ^ r / ((k + 1 : ℕ) : ℝ)
            ≤ (Real.log (k : ℝ)) ^ r / ((k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hrpow_le (by linarith)
        _ ≤ (Real.log (k : ℝ)) ^ r / (k : ℝ) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hlog_pos.le r) hk0 hkle
    rw [← summable_condensed_iff_of_eventually_nonneg h_nonneg h_mono]
    have hcond : ∀ᶠ k : ℕ in atTop,
        (2 : ℝ) ^ k * ser2Term s (1 / 2) (2 ^ k) =
          (Real.log 2) ^ r * ((k : ℝ) ^ (-r))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hpow2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      simp only [ser2Term_apply, show 2 * s - 1 / 2 - 1 / 2 = r by dsimp [r]; ring,
        Nat.cast_pow, Nat.cast_ofNat]
      have hden : ((2 : ℝ) ^ k) ^ ((1 / 2 : ℝ) + 1 / 2) = (2 : ℝ) ^ k := by norm_num
      rw [hden, mul_div_cancel₀ _ hpow2, Real.log_pow, mul_comm (k : ℝ) (Real.log 2),
        Real.mul_rpow hlog2.le hk0.le, Real.rpow_neg hk0.le, inv_inv]
    rw [summable_congr_atTop hcond]
    have hc : (Real.log 2) ^ r ≠ 0 := (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) r).ne'
    rw [summable_mul_left_iff hc, Real.summable_nat_rpow_inv]
    dsimp [r]
    constructor <;> intro h <;> linarith

/-- When `1 / 2 < μ`, the shifted Bertrand tail `k ↦ ser2Term s μ (k + J + 1)` is summable for
every real `s` and every cutoff `J`. -/
theorem ser2_summable_of_half_lt {μ : ℝ} (hμ : 1 / 2 < μ) (s : ℝ) (J : ℕ) :
    Summable fun k : ℕ ↦ ser2Term s μ (k + J + 1) := by
  have h := (summable_nat_add_iff (J + 1)).mpr (summable_ser2Term_base_of_half_lt hμ s)
  simpa only [add_assoc] using h

/-- At the critical parameter `μ = 1 / 2`, the shifted Bertrand tail `k ↦ ser2Term s (1/2)
(k + J + 1)` is summable if and only if `s < 0`. -/
theorem ser2_summable_half_iff (s : ℝ) (J : ℕ) :
    Summable (fun k : ℕ ↦ ser2Term s (1 / 2) (k + J + 1)) ↔ s < 0 := by
  simpa only [add_assoc] using
    (summable_nat_add_iff (f := ser2Term s (1 / 2)) (J + 1)).trans
      (summable_ser2Term_base_half_iff s)

/-- When `μ < 1 / 2`, the shifted Bertrand tail `k ↦ ser2Term s μ (k + J + 1)` diverges for
every real `s` and every cutoff `J`. -/
theorem ser2_not_summable_of_lt_half {μ : ℝ} (hμ : μ < 1 / 2) (s : ℝ) (J : ℕ) :
    ¬ Summable fun k : ℕ ↦ ser2Term s μ (k + J + 1) := by
  have h : ¬ Summable fun k : ℕ ↦ ser2Term s μ (k + (J + 1)) := by
    rw [summable_nat_add_iff (J + 1)]
    exact not_summable_ser2Term_base_of_lt_half hμ s
  simpa only [add_assoc] using h

/-- Complete Bertrand convergence-divergence dichotomy for real parameter `μ : ℝ`: the shifted
tail `k ↦ ser2Term s μ (k + J + 1)` is summable iff `1 / 2 < μ` or (`μ = 1 / 2` and `s < 0`). -/
theorem ser2_summable_iff_real (s μ : ℝ) (J : ℕ) :
    Summable (fun k : ℕ ↦ ser2Term s μ (k + J + 1)) ↔
      1 / 2 < μ ∨ (μ = 1 / 2 ∧ s < 0) := by
  rcases lt_trichotomy μ (1 / 2) with hlt | rfl | hgt
  · refine iff_of_false (ser2_not_summable_of_lt_half hlt s J) ?_
    rintro (h1 | ⟨h2, _⟩) <;> linarith
  · rw [ser2_summable_half_iff s J]
    simp
  · exact iff_of_true (ser2_summable_of_half_lt hgt s J) (Or.inl hgt)

/-- For integer occupation `1 ≤ m`, the shifted Bertrand tail `k ↦ ser2Term s m (k + J + 1)`
converges for every real `s`. -/
theorem ser2_nat_summable_of_one_le {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (J : ℕ) :
    Summable fun k : ℕ ↦ ser2Term s (m : ℝ) (k + J + 1) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact ser2_summable_of_half_lt (by linarith) s J

/-- At `m = 0`, the shifted Bertrand tail `k ↦ ser2Term s 0 (k + J + 1)` diverges for every
real `s`. -/
theorem ser2_nat_not_summable_zero (s : ℝ) (J : ℕ) :
    ¬ Summable fun k : ℕ ↦ ser2Term s 0 (k + J + 1) :=
  ser2_not_summable_of_lt_half (by norm_num) s J

/-- For natural occupation number `m : ℕ` and any real `s`, the shifted Bertrand tail
`k ↦ ser2Term s m (k + J + 1)` is summable if and only if `1 ≤ m`. -/
theorem ser2_nat_summable_iff (s : ℝ) (m J : ℕ) :
    Summable (fun k : ℕ ↦ ser2Term s (m : ℝ) (k + J + 1)) ↔ 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact iff_of_false (by simpa using ser2_nat_not_summable_zero s J) (by omega)
  · exact iff_of_true (ser2_nat_summable_of_one_le hm s J) hm

/-! ### 4. Polylogarithmic Tail Dichotomy, Asymptotic Transfer, and Discrepancy Witness -/

private lemma polylog_ofReal_eq_ofReal_tsum (σ : ℝ) {w : ℝ} :
    Complex.polylog (σ : ℂ) (w : ℂ) =
      ((∑' n : ℕ, w ^ (n + 1) / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [Complex.polylog_def]
  have hterm : ∀ n : ℕ, (w : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (σ : ℂ)) =
      ((w ^ (n + 1) / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    rw [show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_pow, ← Complex.ofReal_cpow hn, Complex.ofReal_div]
  simp_rw [hterm]
  exact (Complex.ofReal_tsum _).symm

private lemma summable_real_polylog_term (σ : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Summable fun n : ℕ ↦ w ^ (n + 1) / (n + 1 : ℝ) ^ σ := by
  have hw_norm : ‖(w : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hw0] using hw1
  have hsum := Complex.summable_polylog_term (σ : ℂ) hw_norm
  have hre := Complex.reCLM.summable hsum
  refine hre.congr fun n ↦ ?_
  have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  rw [show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_pow, ← Complex.ofReal_cpow hn, ← Complex.ofReal_div]
  rfl

private lemma polylog_ofReal_im_zero (σ : ℝ) (w : ℝ) :
    (Complex.polylog (σ : ℂ) (w : ℂ)).im = 0 := by
  rw [polylog_ofReal_eq_ofReal_tsum σ, Complex.ofReal_im]

private lemma polylog_ofReal_re_pos (σ : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    0 < (Complex.polylog (σ : ℂ) (w : ℂ)).re := by
  rw [polylog_ofReal_eq_ofReal_tsum σ, Complex.ofReal_re]
  have hsum := summable_real_polylog_term σ hw0.le hw1
  exact hsum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

private lemma polylog_ofReal_re_strictMono (σ : ℝ) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₁₂ : w₁ < w₂) (hw₂ : w₂ < 1) :
    (Complex.polylog (σ : ℂ) (w₁ : ℂ)).re < (Complex.polylog (σ : ℂ) (w₂ : ℂ)).re := by
  rw [polylog_ofReal_eq_ofReal_tsum σ, polylog_ofReal_eq_ofReal_tsum σ,
    Complex.ofReal_re, Complex.ofReal_re]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 0) (fun _ ↦ by positivity)
    (fun n ↦ (div_lt_div_of_pos_right (pow_lt_pow_left₀ hw₁₂ hw₁.le (Nat.succ_ne_zero n))
      (by positivity)).le)
    (div_lt_div_of_pos_right (by simpa using hw₁₂) (by positivity))
    (summable_real_polylog_term σ (hw₁.trans hw₁₂).le hw₂)

private lemma tendsto_add_atTop_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : Tendsto (fun j ↦ f j - g j) atTop (𝓝 0)) (hg : Tendsto g atTop atTop) :
    Tendsto f atTop atTop := by
  have h1 : Tendsto (fun j ↦ (f j - g j) + g j) atTop atTop :=
    Filter.tendsto_atTop_add_left_of_le' atTop (-1 : ℝ)
      ((hf.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun j hj ↦ by
        rw [Real.dist_eq, sub_zero] at hj
        linarith [(abs_lt.mp hj).1])
      hg
  simpa [sub_add_cancel] using h1

private lemma tendsto_polylog_div_self (s : ℂ) :
    Tendsto (fun w : ℂ ↦ Complex.polylog s w / w) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-s.re)
  have hmaj_sum : Summable fun n : ℕ ↦ ((n + 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n := by
    have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
    have hshift : Summable fun n : ℕ ↦ (1 / 4 : ℝ) * (((n + 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n) := by
      refine ((summable_nat_add_iff 2).mpr hbase).congr fun n ↦ ?_
      push_cast
      ring
    exact (summable_mul_left_iff (by norm_num : (1 / 4 : ℝ) ≠ 0)).mp hshift
  set C : ℝ := ∑' n : ℕ, ((n + 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun w : ℂ ↦ ‖w‖ * C) (𝓝[≠] 0) (𝓝 0) := by
    have hnorm0 : Tendsto (fun w : ℂ ↦ ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hnorm0.mul_const C
  refine squeeze_zero_norm' ?_ hzero
  have hball1 : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ Metric.closedBall (0 : ℂ) (1 / 2) :=
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  have hball : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖w‖ ≤ 1 / 2 ∧ w ≠ 0 := by
    filter_upwards [hball1, self_mem_nhdsWithin] with w hw1 hw2
    exact ⟨by simpa [dist_zero_right] using hw1, hw2⟩
  filter_upwards [hball] with w ⟨hw_half, hw_ne⟩
  have hw1 : ‖w‖ < 1 := by linarith
  have hsplit : Complex.polylog s w = w + ∑' n : ℕ, w ^ (n + 2) / ((n + 2 : ℂ) ^ s) := by
    have hsum := Complex.summable_polylog_term s hw1
    rw [Complex.polylog_def, hsum.tsum_eq_zero_add]
    simp only [zero_add, pow_one, Nat.cast_zero, Complex.one_cpow, div_one]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [add_assoc, Nat.cast_add, Nat.cast_one]
    norm_num
  have htail_norm : Summable fun n : ℕ ↦ ‖w ^ (n + 2) / ((n + 2 : ℂ) ^ s)‖ := by
    refine ((summable_nat_add_iff 1).mpr (Complex.summable_norm_polylog_term s hw1)).congr
      fun n ↦ ?_
    simp only [add_assoc, Nat.cast_add, Nat.cast_one]
    norm_num
  have hterm_le : ∀ n : ℕ,
      ‖w ^ (n + 2) / ((n + 2 : ℂ) ^ s)‖ ≤
        ‖w‖ ^ 2 * (((n + 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n) := by
    intro n
    have hn : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    rw [norm_div, norm_pow, show ((n + 2 : ℂ)) = ((n + 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn, div_eq_mul_inv, ← Real.rpow_neg hn.le]
    have hrpow : (n + 2 : ℝ) ^ (-s.re) ≤ (n + 2 : ℝ) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le h1 hk).trans_eq (Real.rpow_natCast _ k)
    have hw_pow : ‖w‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg w) hw_half n
    calc
      ‖w‖ ^ (n + 2) * (n + 2 : ℝ) ^ (-s.re)
          = ‖w‖ ^ 2 * ((n + 2 : ℝ) ^ (-s.re) * ‖w‖ ^ n) := by ring
      _ ≤ ‖w‖ ^ 2 * (((n + 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrpow hw_pow (by positivity) (by positivity)) (sq_nonneg ‖w‖)
  have hsub_le : ‖Complex.polylog s w - w‖ ≤ ‖w‖ ^ 2 * C := by
    rw [hsplit, add_sub_cancel_left]
    refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
    calc
      ∑' n : ℕ, ‖w ^ (n + 2) / ((n + 2 : ℂ) ^ s)‖
          ≤ ∑' n : ℕ, ‖w‖ ^ 2 * (((n + 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n) :=
            htail_norm.tsum_le_tsum hterm_le (hmaj_sum.mul_left (‖w‖ ^ 2))
      _ = ‖w‖ ^ 2 * C := tsum_mul_left
  have hdiv : Complex.polylog s w / w - 1 = (Complex.polylog s w - w) / w := by
    rw [sub_div, div_self hw_ne]
  rw [Real.norm_of_nonneg (norm_nonneg _), hdiv, norm_div]
  calc
    ‖Complex.polylog s w - w‖ / ‖w‖ ≤ (‖w‖ ^ 2 * C) / ‖w‖ :=
      div_le_div_of_nonneg_right hsub_le (norm_nonneg w)
    _ = ‖w‖ * C := by
      have hw_pos : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
      field_simp [hw_pos]

/-- Under the prime-geodesic asymptotic hypothesis `l j - asymptoticLength j → 0`, the norm of
`polylogPathTerm s (l j) m` is asymptotically equivalent to `ser2Term s.re m j` as `j → ∞` for
every `s : ℂ` and `m : ℕ`. -/
theorem tendsto_norm_polylogPathTerm_div_ser2Term (s : ℂ) (m : ℕ) {l : ℕ → ℝ}
    (hl : Tendsto (fun j : ℕ ↦ l j - asymptoticLength (j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ ↦ ‖polylogPathTerm s (l j) m‖ / ser2Term s.re (m : ℝ) j)
      atTop (𝓝 1) := by
  have hL_top : Tendsto (fun j : ℕ ↦ asymptoticLength (j : ℝ)) atTop atTop :=
    tendsto_asymptoticLength_atTop.comp tendsto_natCast_atTop_atTop
  have hl_top : Tendsto l atTop atTop := tendsto_add_atTop_of_tendsto_zero hl hL_top
  have hl_div_L : Tendsto (fun j : ℕ ↦ l j / asymptoticLength (j : ℝ)) atTop (𝓝 1) := by
    have hzero : Tendsto
        (fun j : ℕ ↦ (l j - asymptoticLength (j : ℝ)) / asymptoticLength (j : ℝ))
        atTop (𝓝 0) :=
      hl.div_atTop hL_top
    have h1 : Tendsto
        (fun j : ℕ ↦ 1 + (l j - asymptoticLength (j : ℝ)) / asymptoticLength (j : ℝ))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hzero
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with j hj
    have hL_ne : asymptoticLength (j : ℝ) ≠ 0 :=
      (asymptoticLength_pos (by exact_mod_cast hj)).ne'
    field_simp [hL_ne]
    ring
  have hl_div_log : Tendsto (fun j : ℕ ↦ l j / Real.log (j : ℝ)) atTop (𝓝 1) := by
    have hL_log : Tendsto (fun j : ℕ ↦ asymptoticLength (j : ℝ) / Real.log (j : ℝ)) atTop (𝓝 1) :=
      tendsto_asymptoticLength_div_log.comp tendsto_natCast_atTop_atTop
    have hmul := hl_div_L.mul hL_log
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with j hj
    have hL_ne : asymptoticLength (j : ℝ) ≠ 0 :=
      (asymptoticLength_pos (by exact_mod_cast hj)).ne'
    have hlog_ne : Real.log (j : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hj)).ne'
    field_simp [hL_ne, hlog_ne]
  have hf1 : Tendsto (fun j : ℕ ↦ (l j / Real.log (j : ℝ)) ^ (2 * s.re)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (2 * s.re)) 1 :=
      Real.continuousAt_rpow_const 1 (2 * s.re) (Or.inl one_ne_zero)
    have hlim := hcont.tendsto.comp hl_div_log
    rw [Real.one_rpow] at hlim
    exact hlim
  have hf2 : Tendsto
      (fun j : ℕ ↦ Real.exp (-(l j - asymptoticLength (j : ℝ)) * ((m : ℝ) + 1 / 2)))
      atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun j : ℕ ↦ -(l j - asymptoticLength (j : ℝ)) * ((m : ℝ) + 1 / 2))
        atTop (𝓝 0) := by
      simpa using (hl.neg).mul_const ((m : ℝ) + 1 / 2)
    have hlim := Real.continuous_exp.continuousAt.tendsto.comp hexp0
    rw [Real.exp_zero] at hlim
    exact hlim
  set w : ℕ → ℝ := fun j ↦ Real.exp (-l j * ((m : ℝ) + 1 / 2))
  have hw_zero : Tendsto (fun j : ℕ ↦ (w j : ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun j ↦
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'⟩
    have harg : Tendsto (fun j : ℕ ↦ -l j * ((m : ℝ) + 1 / 2)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hl_top).atBot_mul_const (by positivity)
    have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp harg)
    rw [Complex.ofReal_zero] at hlim
    exact hlim
  have hf3 : Tendsto
      (fun j : ℕ ↦ ‖Complex.polylog (1 - 2 * s) (w j : ℂ)‖ / w j) atTop (𝓝 1) := by
    have hnorm : Tendsto (fun j : ℕ ↦ ‖Complex.polylog (1 - 2 * s) (w j : ℂ) / (w j : ℂ)‖)
        atTop (𝓝 1) := by
      have hlim := continuous_norm.continuousAt.tendsto.comp
        ((tendsto_polylog_div_self (1 - 2 * s)).comp hw_zero)
      rw [norm_one] at hlim
      exact hlim
    refine hnorm.congr fun j ↦ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hprod : Tendsto
      (fun j : ℕ ↦ (l j / Real.log (j : ℝ)) ^ (2 * s.re) *
        Real.exp (-(l j - asymptoticLength (j : ℝ)) * ((m : ℝ) + 1 / 2)) *
          (‖Complex.polylog (1 - 2 * s) (w j : ℂ)‖ / w j)) atTop (𝓝 1) := by
    simpa using (hf1.mul hf2).mul hf3
  refine hprod.congr' ?_
  filter_upwards [hl_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with j hlj hj2
  have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hj2
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  have hlog : 0 < Real.log (j : ℝ) := Real.log_pos hj1
  have hnorm_term : ‖polylogPathTerm s (l j) m‖ =
      (l j) ^ (2 * s.re) * ‖Complex.polylog (1 - 2 * s) (w j : ℂ)‖ := by
    rw [polylogPathTerm_apply, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlj]
    simp [w]
  have hw_split : w j =
      Real.exp (-(l j - asymptoticLength (j : ℝ)) * ((m : ℝ) + 1 / 2)) *
        (1 / ((j : ℝ) * Real.log (j : ℝ)) ^ ((m : ℝ) + 1 / 2)) := by
    dsimp [w]
    rw [show -l j * ((m : ℝ) + 1 / 2) =
        -(l j - asymptoticLength (j : ℝ)) * ((m : ℝ) + 1 / 2) +
          (-asymptoticLength (j : ℝ) * ((m : ℝ) + 1 / 2)) by ring,
      Real.exp_add, exp_neg_asymptoticLength_mul hj1]
  have hser2 : ser2Term s.re (m : ℝ) j =
      (Real.log (j : ℝ)) ^ (2 * s.re) *
        (1 / ((j : ℝ) * Real.log (j : ℝ)) ^ ((m : ℝ) + 1 / 2)) := by
    rw [ser2Term_apply, Real.mul_rpow hj0.le hlog.le,
      show 2 * s.re - (m : ℝ) - 1 / 2 = 2 * s.re - ((m : ℝ) + 1 / 2) by ring,
      Real.rpow_sub hlog]
    field_simp [(Real.rpow_pos_of_pos hj0 _).ne', (Real.rpow_pos_of_pos hlog _).ne']
  have hdiv_rpow : (l j / Real.log (j : ℝ)) ^ (2 * s.re) =
      (l j) ^ (2 * s.re) / (Real.log (j : ℝ)) ^ (2 * s.re) :=
    Real.div_rpow hlj.le hlog.le (2 * s.re)
  have hlog_rpow_ne : (Real.log (j : ℝ)) ^ (2 * s.re) ≠ 0 :=
    (Real.rpow_pos_of_pos hlog _).ne'
  have hjlog_ne : ((j : ℝ) * Real.log (j : ℝ)) ^ ((m : ℝ) + 1 / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos hj0 hlog) _).ne'
  have hexp_ne : Real.exp (-(l j - asymptoticLength (j : ℝ)) * ((m : ℝ) + 1 / 2)) ≠ 0 :=
    (Real.exp_pos _).ne'
  rw [hnorm_term, hser2, hdiv_rpow, hw_split]
  field_simp [hlog_rpow_ne, hjlog_ne, hexp_ne]

/-- Specialization to `l = asymptoticLength`: `‖asymptoticPolylogTerm s m j‖ / ser2Term s.re m j
→ 1` as `j → ∞` for every `s : ℂ` and `m : ℕ`. -/
theorem tendsto_norm_asymptoticPolylogTerm_div_ser2Term (s : ℂ) (m : ℕ) :
    Tendsto (fun j : ℕ ↦ ‖asymptoticPolylogTerm s m j‖ / ser2Term s.re (m : ℝ) j)
      atTop (𝓝 1) := by
  have h0 : Tendsto (fun j : ℕ ↦ asymptoticLength (j : ℝ) - asymptoticLength (j : ℝ))
      atTop (𝓝 0) := by simp
  refine (tendsto_norm_polylogPathTerm_div_ser2Term s m h0).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  rw [polylogPathTerm_asymptoticLength_eq s m hj]

private lemma summable_iff_of_tendsto_div_one {f g : ℕ → ℝ}
    (hf : 0 ≤ᶠ[atTop] f) (hg : ∀ᶠ j in atTop, 0 < g j)
    (hlim : Tendsto (fun j : ℕ ↦ f j / g j) atTop (𝓝 1)) :
    Summable f ↔ Summable g := by
  have hbounds : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) * g j ≤ f j ∧ f j ≤ (3 / 2 : ℝ) * g j := by
    have hnhds : Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hlim.eventually hnhds, hg] with j hj hgj
    exact ⟨(lt_div_iff₀ hgj).mp hj.1 |>.le, (div_lt_iff₀ hgj).mp hj.2 |>.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.and (hg.and hbounds))
  rw [← summable_nat_add_iff N, ← summable_nat_add_iff (f := g) N]
  constructor
  · intro hfN
    have hg_half : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * g (k + N) :=
      hfN.of_nonneg_of_le (fun k ↦ by linarith [(hN (k + N) (by omega)).2.1])
        (fun k ↦ (hN (k + N) (by omega)).2.2.1)
    exact (summable_mul_left_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp hg_half
  · intro hgN
    exact (hgN.mul_left (3 / 2)).of_nonneg_of_le
      (fun k ↦ (hN (k + N) (by omega)).1) (fun k ↦ (hN (k + N) (by omega)).2.2.2)

/-- Norm-summability dichotomy for `polylogPathTerm` under `l j - asymptoticLength j → 0`:
for any `s : ℂ`, `m : ℕ`, and cutoff `J : ℕ`, `k ↦ ‖polylogPathTerm s (l (k + J + 1)) m‖` is
summable if and only if `1 ≤ m`. -/
theorem summable_norm_polylogPathTerm_iff (s : ℂ) (m J : ℕ) {l : ℕ → ℝ}
    (hl : Tendsto (fun j : ℕ ↦ l j - asymptoticLength (j : ℝ)) atTop (𝓝 0)) :
    Summable (fun k : ℕ ↦ ‖polylogPathTerm s (l (k + J + 1)) m‖) ↔ 1 ≤ m := by
  have hbase : Summable (fun j : ℕ ↦ ‖polylogPathTerm s (l j) m‖) ↔
      Summable (ser2Term s.re (m : ℝ)) :=
    summable_iff_of_tendsto_div_one (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop 2] with j hj using ser2Term_pos s.re (m : ℝ) hj)
      (tendsto_norm_polylogPathTerm_div_ser2Term s m hl)
  have hshift1 : Summable (fun k : ℕ ↦ ‖polylogPathTerm s (l (k + J + 1)) m‖) ↔
      Summable (fun j : ℕ ↦ ‖polylogPathTerm s (l j) m‖) := by
    simpa only [add_assoc] using
      summable_nat_add_iff (f := fun j : ℕ ↦ ‖polylogPathTerm s (l j) m‖) (J + 1)
  have hshift2 : Summable (fun k : ℕ ↦ ser2Term s.re (m : ℝ) (k + J + 1)) ↔
      Summable (ser2Term s.re (m : ℝ)) := by
    simpa only [add_assoc] using summable_nat_add_iff (f := ser2Term s.re (m : ℝ)) (J + 1)
  exact hshift1.trans (hbase.trans (hshift2.symm.trans (ser2_nat_summable_iff s.re m J)))

/-- Norm-summability dichotomy for `asymptoticPolylogTerm`: for any `s : ℂ`, `m : ℕ`, and cutoff
`J : ℕ`, `k ↦ ‖asymptoticPolylogTerm s m (k + J + 1)‖` is summable if and only if `1 ≤ m`. -/
theorem summable_norm_asymptoticPolylogTerm_iff (s : ℂ) (m J : ℕ) :
    Summable (fun k : ℕ ↦ ‖asymptoticPolylogTerm s m (k + J + 1)‖) ↔ 1 ≤ m := by
  have hbase : Summable (fun j : ℕ ↦ ‖asymptoticPolylogTerm s m j‖) ↔
      Summable (ser2Term s.re (m : ℝ)) :=
    summable_iff_of_tendsto_div_one (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop 2] with j hj using ser2Term_pos s.re (m : ℝ) hj)
      (tendsto_norm_asymptoticPolylogTerm_div_ser2Term s m)
  have hshift1 : Summable (fun k : ℕ ↦ ‖asymptoticPolylogTerm s m (k + J + 1)‖) ↔
      Summable (fun j : ℕ ↦ ‖asymptoticPolylogTerm s m j‖) := by
    simpa only [add_assoc] using
      summable_nat_add_iff (f := fun j : ℕ ↦ ‖asymptoticPolylogTerm s m j‖) (J + 1)
  have hshift2 : Summable (fun k : ℕ ↦ ser2Term s.re (m : ℝ) (k + J + 1)) ↔
      Summable (ser2Term s.re (m : ℝ)) := by
    simpa only [add_assoc] using summable_nat_add_iff (f := ser2Term s.re (m : ℝ)) (J + 1)
  exact hshift1.trans (hbase.trans (hshift2.symm.trans (ser2_nat_summable_iff s.re m J)))

/-- For `1 ≤ m`, the universal polylogarithmic tail `k ↦ asymptoticPolylogTerm s m (k + J + 1)`
converges absolutely for every complex `s : ℂ` and every cutoff `J : ℕ`. -/
theorem summable_norm_asymptoticPolylogTerm_of_one_le (s : ℂ) {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    Summable fun k : ℕ ↦ ‖asymptoticPolylogTerm s m (k + J + 1)‖ :=
  (summable_norm_asymptoticPolylogTerm_iff s m J).mpr hm

/-- For `1 ≤ m`, the universal polylogarithmic tail `k ↦ asymptoticPolylogTerm s m (k + J + 1)`
is summable in `ℂ` for every complex `s : ℂ` and every cutoff `J : ℕ`. -/
theorem summable_asymptoticPolylogTerm_of_one_le (s : ℂ) {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    Summable fun k : ℕ ↦ asymptoticPolylogTerm s m (k + J + 1) :=
  (summable_norm_asymptoticPolylogTerm_of_one_le s hm J).of_norm

private lemma polylogPathTerm_ofReal_eq_re (s : ℝ) {l : ℝ} (hl : 0 < l) (m : ℕ) :
    polylogPathTerm (s : ℂ) l m = ((polylogPathTerm (s : ℂ) l m).re : ℂ) := by
  have hl_cpow : (l : ℂ) ^ (2 * (s : ℂ)) = ((l ^ (2 * s) : ℝ) : ℂ) := by
    rw [show 2 * (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hl.le]
  have hli : Complex.polylog (1 - 2 * (s : ℂ)) (Real.exp (-l * ((m : ℝ) + 1 / 2)) : ℂ) =
      (((Complex.polylog (((1 - 2 * s : ℝ) : ℂ))
        (Real.exp (-l * ((m : ℝ) + 1 / 2)) : ℂ)).re : ℝ) : ℂ) := by
    have him := polylog_ofReal_im_zero (1 - 2 * s) (Real.exp (-l * ((m : ℝ) + 1 / 2)))
    rw [show (1 : ℂ) - 2 * (s : ℂ) = ((1 - 2 * s : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext
    · rfl
    · simpa using him
  rw [polylogPathTerm_apply, hl_cpow, hli, ← Complex.ofReal_mul]
  rfl

private lemma polylogPathTerm_ofReal_re_pos (s : ℝ) {l : ℝ} (hl : 0 < l) (m : ℕ) :
    0 < (polylogPathTerm (s : ℂ) l m).re := by
  have hw0 : 0 < Real.exp (-l * ((m : ℝ) + 1 / 2)) := Real.exp_pos _
  have hw1 : Real.exp (-l * ((m : ℝ) + 1 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hl) (by positivity)
  have hl_cpow : (l : ℂ) ^ (2 * (s : ℂ)) = ((l ^ (2 * s) : ℝ) : ℂ) := by
    rw [show 2 * (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hl.le]
  have hpos := polylog_ofReal_re_pos (1 - 2 * s) hw0 hw1
  rw [polylogPathTerm_apply, hl_cpow,
    show (1 : ℂ) - 2 * (s : ℂ) = ((1 - 2 * s : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (Real.rpow_pos_of_pos hl _) hpos

/-- At `m = 0` and any real `s : ℝ`, the universal polylogarithmic tail
`k ↦ asymptoticPolylogTerm (s : ℂ) 0 (k + J + 1)` diverges. -/
theorem not_summable_asymptoticPolylogTerm_zero (s : ℝ) (J : ℕ) :
    ¬ Summable fun k : ℕ ↦ asymptoticPolylogTerm (s : ℂ) 0 (k + J + 1) := by
  intro hsum
  have hbase : Summable fun j : ℕ ↦ asymptoticPolylogTerm (s : ℂ) 0 j := by
    rw [← summable_nat_add_iff (J + 1)]
    simpa only [add_assoc] using hsum
  have hre : Summable fun k : ℕ ↦ (asymptoticPolylogTerm (s : ℂ) 0 (k + 2)).re :=
    Complex.reCLM.summable ((summable_nat_add_iff 2).mpr hbase)
  have hnorm : Summable fun k : ℕ ↦ ‖asymptoticPolylogTerm (s : ℂ) 0 (k + 2)‖ := by
    refine hre.congr fun k ↦ ?_
    have hj2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
    have hL : 0 < asymptoticLength ((k + 2 : ℕ) : ℝ) :=
      asymptoticLength_pos (by exact_mod_cast hj2)
    rw [← polylogPathTerm_asymptoticLength_eq (s : ℂ) 0 hj2]
    have hreal := polylogPathTerm_ofReal_eq_re s hL 0
    have hpos := polylogPathTerm_ofReal_re_pos s hL 0
    conv_rhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hnorm' : Summable fun k : ℕ ↦ ‖asymptoticPolylogTerm (s : ℂ) 0 (k + 1 + 1)‖ := by
    simpa only [add_assoc] using hnorm
  have hcontra := (summable_norm_asymptoticPolylogTerm_iff (s : ℂ) 0 1).mp hnorm'
  omega

/-- Complete convergence-divergence dichotomy for `asymptoticPolylogTerm` at real `s : ℝ`:
the tail `k ↦ asymptoticPolylogTerm (s : ℂ) m (k + J + 1)` is summable iff `1 ≤ m`. -/
theorem summable_asymptoticPolylogTerm_iff (s : ℝ) (m J : ℕ) :
    Summable (fun k : ℕ ↦ asymptoticPolylogTerm (s : ℂ) m (k + J + 1)) ↔ 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact iff_of_false (not_summable_asymptoticPolylogTerm_zero s J) (by omega)
  · exact iff_of_true (summable_asymptoticPolylogTerm_of_one_le (s : ℂ) hm J) hm

/-- Transfer of convergence-divergence dichotomy under `l j - asymptoticLength j → 0`:
for any sequence `l : ℕ → ℝ` asymptotic to `asymptoticLength` and any real `s : ℝ`, the tail
`k ↦ polylogPathTerm (s : ℂ) (l (k + J + 1)) m` is summable if and only if `1 ≤ m`. -/
theorem summable_polylogPathTerm_iff (s : ℝ) (m J : ℕ) {l : ℕ → ℝ}
    (hl : Tendsto (fun j : ℕ ↦ l j - asymptoticLength (j : ℝ)) atTop (𝓝 0)) :
    Summable (fun k : ℕ ↦ polylogPathTerm (s : ℂ) (l (k + J + 1)) m) ↔ 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine iff_of_false ?_ (by omega)
    intro hsum
    have hL_top : Tendsto (fun j : ℕ ↦ asymptoticLength (j : ℝ)) atTop atTop :=
      tendsto_asymptoticLength_atTop.comp tendsto_natCast_atTop_atTop
    have hl_top : Tendsto l atTop atTop := tendsto_add_atTop_of_tendsto_zero hl hL_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl_top.eventually_gt_atTop 0)
    have hbase : Summable fun j : ℕ ↦ polylogPathTerm (s : ℂ) (l j) 0 := by
      rw [← summable_nat_add_iff (J + 1)]
      simpa only [add_assoc] using hsum
    have hre : Summable fun k : ℕ ↦ (polylogPathTerm (s : ℂ) (l (k + (N + 1))) 0).re :=
      Complex.reCLM.summable ((summable_nat_add_iff (N + 1)).mpr hbase)
    have hnorm : Summable fun k : ℕ ↦ ‖polylogPathTerm (s : ℂ) (l (k + N + 1)) 0‖ := by
      refine hre.congr fun k ↦ ?_
      have hpos_l : 0 < l (k + (N + 1)) := hN (k + (N + 1)) (by omega)
      have hreal := polylogPathTerm_ofReal_eq_re s hpos_l 0
      have hpos := polylogPathTerm_ofReal_re_pos s hpos_l 0
      rw [show k + N + 1 = k + (N + 1) by omega]
      conv_rhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hcontra := (summable_norm_polylogPathTerm_iff (s : ℂ) 0 N hl).mp hnorm
    omega
  · exact iff_of_true (((summable_norm_polylogPathTerm_iff (s : ℂ) m J hl).mpr hm).of_norm) hm

/-- Sharp asymptotic repair of the tail substitution for convergent modes `1 ≤ m` and real `s`:
under `l j - asymptoticLength j → 0`, the ratio of the true `l(j)` tail sum to the universal
`L(j)` tail sum converges to `1` as the cutoff `J → ∞`. -/
theorem tendsto_tsum_polylogPathTerm_div_asymptoticPolylogTerm (s : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {l : ℕ → ℝ} (hl : Tendsto (fun j : ℕ ↦ l j - asymptoticLength (j : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun J : ℕ ↦
        (∑' k : ℕ, polylogPathTerm (s : ℂ) (l (k + J + 1)) m) /
          (∑' k : ℕ, asymptoticPolylogTerm (s : ℂ) m (k + J + 1)))
      atTop (𝓝 1) := by
  have hL_top : Tendsto (fun j : ℕ ↦ asymptoticLength (j : ℝ)) atTop atTop :=
    tendsto_asymptoticLength_atTop.comp tendsto_natCast_atTop_atTop
  have hl_top : Tendsto l atTop atTop := tendsto_add_atTop_of_tendsto_zero hl hL_top
  have hlim_a := tendsto_norm_polylogPathTerm_div_ser2Term (s : ℂ) m hl
  have hlim_b := tendsto_norm_asymptoticPolylogTerm_div_ser2Term (s : ℂ) m
  have hratio_re : Tendsto
      (fun j : ℕ ↦ (polylogPathTerm (s : ℂ) (l j) m).re /
        (asymptoticPolylogTerm (s : ℂ) m j).re) atTop (𝓝 1) := by
    have hq := hlim_a.div hlim_b one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hl_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with j hlj hj2
    have hL : 0 < asymptoticLength (j : ℝ) := asymptoticLength_pos (by exact_mod_cast hj2)
    have ha_eq : ‖polylogPathTerm (s : ℂ) (l j) m‖ = (polylogPathTerm (s : ℂ) (l j) m).re := by
      conv_lhs => rw [polylogPathTerm_ofReal_eq_re s hlj m]
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg
        (polylogPathTerm_ofReal_re_pos s hlj m).le)
    have hb_eq : ‖asymptoticPolylogTerm (s : ℂ) m j‖ =
        (asymptoticPolylogTerm (s : ℂ) m j).re := by
      rw [← polylogPathTerm_asymptoticLength_eq (s : ℂ) m hj2]
      conv_lhs => rw [polylogPathTerm_ofReal_eq_re s hL m]
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg
        (polylogPathTerm_ofReal_re_pos s hL m).le)
    have hser_ne : ser2Term s (m : ℝ) j ≠ 0 := (ser2Term_pos s (m : ℝ) hj2).ne'
    have hb_ne : (asymptoticPolylogTerm (s : ℂ) m j).re ≠ 0 := by
      rw [← polylogPathTerm_asymptoticLength_eq (s : ℂ) m hj2]
      exact (polylogPathTerm_ofReal_re_pos s hL m).ne'
    change (‖polylogPathTerm (s : ℂ) (l j) m‖ / ser2Term (s : ℂ).re (m : ℝ) j) /
        (‖asymptoticPolylogTerm (s : ℂ) m j‖ / ser2Term (s : ℂ).re (m : ℝ) j) =
      (polylogPathTerm (s : ℂ) (l j) m).re / (asymptoticPolylogTerm (s : ℂ) m j).re
    simp only [Complex.ofReal_re] at ha_eq hb_eq hser_ne hb_ne ⊢
    rw [ha_eq, hb_eq]
    field_simp [hser_ne, hb_ne]
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hl_top.eventually_gt_atTop 0)
  have hreal_lim : Tendsto
      (fun J : ℕ ↦
        (∑' k : ℕ, (polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re) /
          (∑' k : ℕ, (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hratio_re) (ε / 2) (half_pos hε)
    refine ⟨max N₁ 2, fun J hJ ↦ ?_⟩
    have hJ1 : N₁ ≤ J := le_trans (le_max_left _ _) hJ
    have hsum_a : Summable fun k : ℕ ↦ (polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re :=
      Complex.reCLM.summable ((summable_polylogPathTerm_iff s m J hl).mpr hm)
    have hsum_b : Summable fun k : ℕ ↦ (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re :=
      Complex.reCLM.summable (summable_asymptoticPolylogTerm_of_one_le (s : ℂ) hm J)
    have hb_pos_term : ∀ k : ℕ, 0 < (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re := by
      intro k
      have hk2 : 2 ≤ k + J + 1 := by omega
      rw [← polylogPathTerm_asymptoticLength_eq (s : ℂ) m hk2]
      exact polylogPathTerm_ofReal_re_pos s (asymptoticLength_pos (by exact_mod_cast hk2)) m
    have hb_tsum_pos : 0 < ∑' k : ℕ, (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re :=
      hsum_b.tsum_pos (fun k ↦ (hb_pos_term k).le) 0 (hb_pos_term 0)
    have hdiff_le : ∀ k : ℕ,
        |(polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re -
            (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re| ≤
          (ε / 2) * (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re := by
      intro k
      have hkN1 : N₁ ≤ k + J + 1 := by omega
      have hdist := (Real.dist_eq _ _ ▸ hN₁ (k + J + 1) hkN1).le
      have hbk := hb_pos_term k
      have hmul := mul_le_mul_of_nonneg_right hdist hbk.le
      rw [← abs_of_pos hbk, ← abs_mul, sub_mul, one_mul, abs_of_pos hbk,
        div_mul_cancel₀ _ hbk.ne'] at hmul
      exact hmul
    have hsum_diff : Summable fun k : ℕ ↦
        |(polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re -
          (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re| :=
      (hsum_a.sub hsum_b).abs
    have htsum_diff :
        |(∑' k : ℕ, (polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re) -
            (∑' k : ℕ, (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re)| ≤
          (ε / 2) * ∑' k : ℕ, (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re := by
      rw [← hsum_a.tsum_sub hsum_b]
      exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsum_diff).trans
        ((hsum_diff.tsum_le_tsum hdiff_le (hsum_b.mul_left (ε / 2))).trans_eq tsum_mul_left)
    rw [Real.dist_eq, div_sub_one hb_tsum_pos.ne', abs_div, abs_of_pos hb_tsum_pos]
    exact ((div_le_iff₀ hb_tsum_pos).mpr htsum_diff).trans_lt (half_lt_self hε)
  have hcomplex : Tendsto (fun J : ℕ ↦
      (((∑' k : ℕ, (polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re) /
          (∑' k : ℕ, (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
    rw [Complex.ofReal_one] at hlim
    exact hlim
  refine hcomplex.congr' ?_
  filter_upwards [eventually_ge_atTop (max N₂ 2)] with J hJ
  have hJ_N₂ : N₂ ≤ J := le_trans (le_max_left _ _) hJ
  have hnum : (∑' k : ℕ, polylogPathTerm (s : ℂ) (l (k + J + 1)) m) =
      ((∑' k : ℕ, (polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re : ℝ) : ℂ) := by
    have hcongr : (∑' k : ℕ, polylogPathTerm (s : ℂ) (l (k + J + 1)) m) =
        ∑' k : ℕ, ((polylogPathTerm (s : ℂ) (l (k + J + 1)) m).re : ℂ) :=
      tsum_congr fun k ↦ polylogPathTerm_ofReal_eq_re s (hN₂ (k + J + 1) (by omega)) m
    exact hcongr.trans (Complex.ofReal_tsum _).symm
  have hden : (∑' k : ℕ, asymptoticPolylogTerm (s : ℂ) m (k + J + 1)) =
      ((∑' k : ℕ, (asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re : ℝ) : ℂ) := by
    have hcongr : (∑' k : ℕ, asymptoticPolylogTerm (s : ℂ) m (k + J + 1)) =
        ∑' k : ℕ, ((asymptoticPolylogTerm (s : ℂ) m (k + J + 1)).re : ℂ) := by
      refine tsum_congr fun k ↦ ?_
      have hk2 : 2 ≤ k + J + 1 := by omega
      rw [← polylogPathTerm_asymptoticLength_eq (s : ℂ) m hk2]
      exact polylogPathTerm_ofReal_eq_re s (asymptoticLength_pos (by exact_mod_cast hk2)) m
    exact hcongr.trans (Complex.ofReal_tsum _).symm
  rw [Complex.ofReal_div, hnum, hden]

/-- Concrete length sequence `l(j) = L(j) + 1 / j` (for `j ≥ 2`, `1` for `j < 2`) decreasing
strictly toward `asymptoticLength j` from above. -/
noncomputable def exampleLength (j : ℕ) : ℝ :=
  if j < 2 then 1 else asymptoticLength (j : ℝ) + 1 / (j : ℝ)

/-- Unapplied definitional equality for `exampleLength`. -/
theorem exampleLength_def :
    exampleLength = fun j : ℕ ↦ if j < 2 then 1 else asymptoticLength (j : ℝ) + 1 / (j : ℝ) := by
  ext j
  rw [exampleLength]

/-- Pointwise evaluation of `exampleLength`. -/
@[simp]
theorem exampleLength_apply (j : ℕ) :
    exampleLength j =
      if j < 2 then 1 else asymptoticLength (j : ℝ) + 1 / (j : ℝ) := by
  rw [exampleLength]

/-- Every value of `exampleLength` is strictly positive. -/
theorem exampleLength_pos (j : ℕ) : 0 < exampleLength j := by
  rw [exampleLength_apply]
  split_ifs with hj
  · exact zero_lt_one
  · push Not at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hj
    exact add_pos (asymptoticLength_pos (by exact_mod_cast hj)) (one_div_pos.mpr hj_pos)

/-- For `2 ≤ j`, `exampleLength j` lies strictly above `asymptoticLength j`. -/
theorem asymptoticLength_lt_exampleLength {j : ℕ} (hj : 2 ≤ j) :
    asymptoticLength (j : ℝ) < exampleLength j := by
  have hj_not_lt : ¬ j < 2 := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hj
  rw [exampleLength_apply, ite_eq_right_iff.mpr (fun h ↦ (hj_not_lt h).elim)]
  linarith [one_div_pos.mpr hj_pos]

/-- The positive excess `exampleLength j - asymptoticLength j = 1 / j` decreases strictly to `0`
on `{j | 2 ≤ j}`. -/
theorem strictAntiOn_exampleLength_sub_asymptoticLength :
    StrictAntiOn (fun j : ℕ ↦ exampleLength j - asymptoticLength (j : ℝ)) (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have ha_lt : ¬ a < 2 := by omega
  have hb_lt : ¬ b < 2 := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two ha
  have hab_real : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  dsimp only
  rw [exampleLength_apply, exampleLength_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hb_lt h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (ha_lt h).elim),
    add_sub_cancel_left, add_sub_cancel_left]
  exact one_div_lt_one_div_of_lt ha_pos hab_real

/-- `exampleLength j - asymptoticLength j → 0` as `j → ∞`. -/
theorem tendsto_exampleLength_sub_asymptoticLength :
    Tendsto (fun j : ℕ ↦ exampleLength j - asymptoticLength (j : ℝ)) atTop (𝓝 0) := by
  refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hj_lt : ¬ j < 2 := by omega
  rw [exampleLength_apply, ite_eq_right_iff.mpr (fun h ↦ (hj_lt h).elim), add_sub_cancel_left]

/-- For negative real `s < 0` and `0 < L < l`, `polylogPathTerm s l m` has strictly smaller real
part than `polylogPathTerm s L m`. -/
theorem polylogPathTerm_re_lt_of_lt {s : ℝ} (hs : s < 0) {L l : ℝ} (hL : 0 < L) (hLl : L < l)
    (m : ℕ) :
    (polylogPathTerm (s : ℂ) l m).re < (polylogPathTerm (s : ℂ) L m).re := by
  set wL : ℝ := Real.exp (-L * ((m : ℝ) + 1 / 2))
  set wl : ℝ := Real.exp (-l * ((m : ℝ) + 1 / 2))
  have hw_lt : wl < wL := by
    dsimp [wl, wL]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hLl) (by positivity))
  have hwL1 : wL < 1 := by
    dsimp [wL]
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hL) (by positivity)
  have hwl0 : 0 < wl := Real.exp_pos _
  have hli_lt : (Complex.polylog (((1 - 2 * s : ℝ) : ℂ)) (wl : ℂ)).re <
      (Complex.polylog (((1 - 2 * s : ℝ) : ℂ)) (wL : ℂ)).re :=
    polylog_ofReal_re_strictMono (1 - 2 * s) hwl0 hw_lt hwL1
  have hli_pos : 0 < (Complex.polylog (((1 - 2 * s : ℝ) : ℂ)) (wl : ℂ)).re :=
    polylog_ofReal_re_pos (1 - 2 * s) hwl0 (hw_lt.trans hwL1)
  have hrpow_lt : l ^ (2 * s) < L ^ (2 * s) :=
    Real.rpow_lt_rpow_of_neg hL hLl (by linarith)
  have hre_eq : ∀ x : ℝ, 0 < x →
      (polylogPathTerm (s : ℂ) x m).re =
        x ^ (2 * s) *
          (Complex.polylog (((1 - 2 * s : ℝ) : ℂ))
            (Real.exp (-x * ((m : ℝ) + 1 / 2)) : ℂ)).re := by
    intro x hx
    have hx_cpow : (x : ℂ) ^ (2 * (s : ℂ)) = ((x ^ (2 * s) : ℝ) : ℂ) := by
      rw [show 2 * (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hx.le]
    rw [polylogPathTerm_apply, hx_cpow,
      show (1 : ℂ) - 2 * (s : ℂ) = ((1 - 2 * s : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_eq l (hL.trans hLl), hre_eq L hL]
  exact mul_lt_mul'' hrpow_lt hli_lt (Real.rpow_pos_of_pos (hL.trans hLl) _).le hli_pos.le

/-- Concrete counterexample at `s = -1 / 2`, `m = 1`, `J = 50`: although `exampleLength j > 0`
and `exampleLength j - asymptoticLength j ↓ 0`, both `j ≥ 51` tails converge to strictly positive
real sums and replacing `exampleLength` by `asymptoticLength` strictly increases the tail sum. -/
theorem tsum_polylogPathTerm_exampleLength_lt_asymptotic :
    Summable (fun k : ℕ ↦ polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1) ∧
      Summable (fun k : ℕ ↦ asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1)) ∧
      0 < (∑' k : ℕ, polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1).re ∧
      (∑' k : ℕ, polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1).re <
        (∑' k : ℕ, asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1)).re ∧
      (∑' k : ℕ, polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1) ≠
        (∑' k : ℕ, asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1)) := by
  have hs_cast : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by push_cast; rfl
  have hsum_l : Summable
      (fun k : ℕ ↦ polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1) := by
    rw [← hs_cast]
    exact (summable_polylogPathTerm_iff (-1 / 2) 1 50
      tendsto_exampleLength_sub_asymptoticLength).mpr le_rfl
  have hsum_L : Summable (fun k : ℕ ↦ asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1)) :=
    summable_asymptoticPolylogTerm_of_one_le (-1 / 2 : ℂ) le_rfl 50
  have hre_l : Summable fun k : ℕ ↦
      (polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1).re :=
    Complex.reCLM.summable hsum_l
  have hre_L : Summable fun k : ℕ ↦ (asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1)).re :=
    Complex.reCLM.summable hsum_L
  have hre_nonneg : ∀ k : ℕ,
      0 ≤ (polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1).re := by
    intro k
    rw [← hs_cast]
    exact (polylogPathTerm_ofReal_re_pos (-1 / 2) (exampleLength_pos _) 1).le
  have hpos_l : 0 < (∑' k : ℕ, polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1).re := by
    rw [Complex.re_tsum hsum_l]
    refine hre_l.tsum_pos hre_nonneg 0 ?_
    rw [← hs_cast]
    exact polylogPathTerm_ofReal_re_pos (-1 / 2) (exampleLength_pos _) 1
  have hlt_re :
      (∑' k : ℕ, polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1).re <
        (∑' k : ℕ, asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1)).re := by
    rw [Complex.re_tsum hsum_l, Complex.re_tsum hsum_L]
    have hterm_lt : ∀ k : ℕ,
        (polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1).re <
          (asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1)).re := by
      intro k
      have hk2 : 2 ≤ k + 50 + 1 := by omega
      rw [← polylogPathTerm_asymptoticLength_eq (-1 / 2 : ℂ) 1 hk2, ← hs_cast]
      exact polylogPathTerm_re_lt_of_lt (by norm_num)
        (asymptoticLength_pos (by exact_mod_cast hk2))
        (asymptoticLength_lt_exampleLength hk2) 1
    exact Summable.tsum_lt_tsum_of_nonneg (i := 0) hre_nonneg
      (fun k ↦ (hterm_lt k).le) (hterm_lt 0) hre_L
  refine ⟨hsum_l, hsum_L, hpos_l, hlt_re, ?_⟩
  intro heq
  exact hlt_re.ne (congrArg Complex.re heq)

/-- Consequently, the full split series at cutoff `J = 50`, `m = 1`, `s = -1 / 2` is strictly
changed when replacing `exampleLength` by `asymptoticLength` on the `j ≥ 51` tail. -/
theorem sum_Icc_add_tsum_exampleLength_ne_asymptotic :
    (∑ j ∈ Finset.Icc 1 50, polylogPathTerm (-1 / 2 : ℂ) (exampleLength j) 1) +
        ∑' k : ℕ, polylogPathTerm (-1 / 2 : ℂ) (exampleLength (k + 50 + 1)) 1 ≠
      (∑ j ∈ Finset.Icc 1 50, polylogPathTerm (-1 / 2 : ℂ) (exampleLength j) 1) +
        ∑' k : ℕ, asymptoticPolylogTerm (-1 / 2 : ℂ) 1 (k + 50 + 1) := by
  intro heq
  exact tsum_polylogPathTerm_exampleLength_lt_asymptotic.2.2.2.2 (add_left_cancel heq)

end Papers.arxiv_2402_04107
