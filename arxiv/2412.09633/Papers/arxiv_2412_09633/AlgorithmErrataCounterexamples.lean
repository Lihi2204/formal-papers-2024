module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantia Yarahmadian, Maryam Rahmani,
   Michael Mazzola, "A Novel Wavelet-base Algorithm for Reconstruction of the Time-Domain
   Impulse Response from Band-limited Scattering Parameters with Applications", arXiv:2412.09633
   (v1), https://arxiv.org/abs/2412.09633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ExponentialSumChebyshev.DiffOp
public import Papers.arxiv_2412_09633.AlternationAndBenchmark
public import Papers.arxiv_2412_09633.DiscreteAlgorithm

import PaperLib.Analysis.Approximation.ExponentialSumChebyshev.HaarTangent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete-Algorithm and Section 9 Errata Counterexamples for `arXiv:2412.09633v1`

Formal counterexamples verifying the discrete-algorithm and exponential-approximation discrepancies
documented in `README.md#formalization-notes` against `RYM10.tex`:

1. **Section 6/7, Eqs. (25)–(27) (`RYM10.tex:386–406`)**:
   * `erratum_eq25_vs_eq27_Ts`: `samplingPeriod (100 / 1000) = 20π ≠ 0.01`, and even in
     ordinary-frequency units `Δf = 0.1` (`Δω = 2π * 0.1`), `samplingPeriod (2π * 0.1) = 10`
     equals `t_max`, not `T_s = t_max / N = 0.01` (which divides by `Ω_max = 2π * ω_N = 200π`).
   * `erratum_eq27_ns_exceeds_bound`: for `N = 1000, ω_N = 100, s₁ = 0.02, ds = 39/80`, both
     `n_s = 20` and `n_s = 19` violate Eq. (26) (`18` is the unique maximal integer).
2. **Section 7, Eqs. (28)–(29) (`RYM10.tex:417–447`)**:
   * `eq29PsiMatrix` & `erratum_eq28_29_psiMatrix`: literal `n_s × (2N + 1)` matrix `[Ψ_{ij}^1]`
     zeros columns `2..2N` (`3..2N+1` in 1-based indexing), places `ω_{N-1}` in column `1`, uses
     growing exponentials `exp(+s_i ω)` (with row `1` using `s_0`), maps `(2N + 1)`-vectors to
     `n_s`-vectors (`18 ≠ 2001`), and differs from `cwtSum` / `reconstructTimeWithDC ... 0`.
3. **Section 7, Eqs. (42)–(44), (51) (`RYM10.tex:550–571, 646–649`)**:
   * `erratum_eq42_44_dc_and_circular`: `X⁰(ω₁)/N` fails on constant signals (`X⁰(ω₁) = 0`) and
     uses wrong DC normalization `1/N` vs `(2N+1)⁻¹`; Eq. (42)/(43) is circular in `x̃`; Eq. (44)
     scales `x̃` by `∑ (C √s_k)⁻¹ ≠ C⁻¹` when placing `-x̃` inside the scale sum.
4. **Section 7, Eqs. (49)–(50) (`RYM10.tex:628–641`)**:
   * `erratum_eq49_50_lookup`: omitting `|·|` in `[DD_l] = [tab_val - m]` selects index `0` and
     returns `tab_val 0 = 1 ≠ 5/3`; even with `|·|`, `[index - 1, index + 1]` interpolation differs
     from piecewise-linear lookup `muWavInterp` across `[index, index + 1]`.
5. **Section 8, Eqs. (52)–(53) (`RYM10.tex:656–678`)**:
   * `erratum_eq53_bound_constant_and_pos`: on `paperAlgoClamped` with `N = 2, n_s = 1, m = 4`, the
     Eq. (53) quantity `B(n, j)` is constant in `n`, positive at `j = 0`, sums to `0`, and takes
     a strictly negative value at some `j₀`, falsifying Eq. (53) at all `n ≥ 1`.
   * `erratum_eq52_paperAlgo_issues`: on `paperAlgo`, step `0 → 1` produces a strictly nonzero
     increment `0 < paperAlgoDC ... 1` (so Eq. (52) fails for `n_s = 0` or `n = 0`), while `n ≥ 1`
     stabilizes blindly at `c₁` regardless of the true signal DC offset `δ`.
6. **Section 9, Lemma (`RYM10.tex:698–700`)**:
   * `erratum_sec9_k_gt_n`: when `k > n` (`n = 1, k = 2`), `1 + e^t` admits an alternating error
     with `3 = n + k` alternations yet lies outside `V_1(ℝ)` (`ExponentialSumSpace 1`).
   * `erratum_sec9_discontinuous`: omitting `ContinuousOn F (Set.Icc 0 b)` yields a discontinuous
     `F` whose unique best approximation in `V_1(ℝ)` is `Y = 1` without `F - 1` alternating
     `2 = n + k` times.
7. **Section 10, Eq. (56) (`RYM10.tex:706–710`)**:
   * `erratum_eq56_sum_missing_inv_n`: at `t = 1`, the expanded `1/n`-weighted `benchmarkSignal`
     strictly differs from Eq. (56)'s literal sigma LHS `∑_{n=1}^{10} t^n e^{-n|t|}`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2412_09633

open Complex ExponentialSumApprox Real Set
open scoped BigOperators ZMod

/-! ### 1. Section 6/7, Eqs. (25)–(27): `T_s` Factor and Scale Count `n_s` -/

/-- **Erratum 6a (Sec 6/7, Eq. (25) vs Eq. (27), `RYM10.tex:386–404`)**: with
`Δω = ω_N / N = 100 / 1000 = 0.1`, Eq. (25) yields `T_s = 2π / Δω = 20π ≠ 0.01`; even in
ordinary-frequency units (`Δω = 2π * 0.1`), `2π / Δω = 10 = t_max` is the total window duration
rather than `T_s = t_max / N = 0.01` (`= 2π / (2π * 100)`). -/
theorem erratum_eq25_vs_eq27_Ts :
    samplingPeriod ((100 : ℝ) / 1000) = 20 * Real.pi ∧
      samplingPeriod ((100 : ℝ) / 1000) ≠ (1 / 100 : ℝ) ∧
      samplingPeriod (2 * Real.pi * ((100 : ℝ) / 1000)) = (10 : ℝ) ∧
      samplingPeriod (2 * Real.pi * ((100 : ℝ) / 1000)) ≠ (1 / 100 : ℝ) ∧
      samplingPeriod (2 * Real.pi * 100) = (1 / 100 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [samplingPeriod_def]; ring
  · rw [samplingPeriod_def]
    have hpi := Real.pi_gt_three
    intro heq
    have hgt : (60 : ℝ) < 2 * Real.pi / ((100 : ℝ) / 1000) := by linarith
    linarith
  · rw [samplingPeriod_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; norm_num
  · rw [samplingPeriod_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq10 : 2 * Real.pi / (2 * Real.pi * ((100 : ℝ) / 1000)) = 10 := by
      field_simp [hpi]; norm_num
    rw [heq10]
    norm_num
  · rw [samplingPeriod_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]

/-- **Erratum 6b (Sec 6/7, Eq. (27) vs Eq. (26), `RYM10.tex:406`)**: for `N = 1000`, `ω_N = 100`,
`s₁ = 0.02`, and `ds = 39/80`, both `n_s = 20` and `n_s = 19` violate Eq. (26), whereas `n_s = 18`
is the unique maximal integer solution. -/
theorem erratum_eq27_ns_exceeds_bound :
    ¬ ((20 : ℝ) ≤ Real.log ((1000 : ℝ) / (defaultFirstScale * 100)) /
        (defaultScaleStep * Real.log 2)) ∧
    ¬ ((19 : ℝ) ≤ Real.log ((1000 : ℝ) / (defaultFirstScale * 100)) /
        (defaultScaleStep * Real.log 2)) ∧
    ((18 : ℝ) ≤ Real.log ((1000 : ℝ) / (defaultFirstScale * 100)) /
        (defaultScaleStep * Real.log 2)) := by
  have hs1 : (0 : ℝ) < defaultFirstScale := by simp [defaultFirstScale_def]
  have hds : (0 : ℝ) < defaultScaleStep := by simp [defaultScaleStep_def]
  have h20 : ¬ ((20 : ℝ) ≤ Real.log ((1000 : ℝ) / (defaultFirstScale * 100)) /
      (defaultScaleStep * Real.log 2)) := by
    have hc := (scaleCoverage_iff hs1 hds (by norm_num : (0 : ℝ) < 100)
      (by omega : 0 < 1000) 20).not.mp (not_le.mpr scaleCoverage_example_20_gt)
    simpa using hc
  have h19_scale : (1000 : ℝ) / 100 < scaleAt defaultFirstScale defaultScaleStep 19 := by
    rw [scaleAt_def, defaultFirstScale_def, defaultScaleStep_def]
    have hpow : (500 : ℝ) < (2 : ℝ) ^ (((19 : ℕ) : ℝ) * (39 / 80)) := by
      have h512 : (500 : ℝ) < (2 : ℝ) ^ (9 : ℝ) := by norm_num
      have hexp : (9 : ℝ) ≤ ((19 : ℕ) : ℝ) * (39 / 80) := by norm_num
      exact lt_of_lt_of_le h512 (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
    linarith
  have h19 : ¬ ((19 : ℝ) ≤ Real.log ((1000 : ℝ) / (defaultFirstScale * 100)) /
      (defaultScaleStep * Real.log 2)) := by
    have hc := (scaleCoverage_iff hs1 hds (by norm_num : (0 : ℝ) < 100)
      (by omega : 0 < 1000) 19).not.mp (not_le.mpr h19_scale)
    simpa using hc
  exact ⟨h20, h19, scaleCoverage_example_18.2⟩

/-! ### 2. Section 7, Eqs. (42)–(44), (51): DC Normalization, Circularity, and Eq. (44) -/

private theorem dft_const_eq_zero_ne {M : ℕ} [NeZero M] (c : ℂ) {k : ZMod M} (hk : k ≠ 0) :
    ZMod.dft (fun _ : ZMod M ↦ c) k = 0 := by
  rw [ZMod.dft_apply]
  have hprim : ZMod.stdAddChar.mulShift (-k) ≠ 1 :=
    ZMod.isPrimitive_stdAddChar M (neg_ne_zero.mpr hk)
  have hsum : ∑ j : ZMod M, ZMod.stdAddChar (-(j * k)) = 0 := by
    have hre : (∑ j : ZMod M, ZMod.stdAddChar (-(j * k))) =
        ∑ j : ZMod M, (ZMod.stdAddChar.mulShift (-k)) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [AddChar.mulShift_apply, neg_mul, mul_comm k j]
    rw [hre]
    exact AddChar.sum_eq_zero_of_ne_one hprim
  simp only [smul_eq_mul, ← Finset.sum_mul, hsum, zero_mul]

/-- **Erratum 7 (Sec 7, Eqs. (42)–(44), (51), `RYM10.tex:550–571, 646–649`)**:
1. On the constant signal `x(j) = 1` over `ZMod 5` (`N = 2`), its first non-DC bin `X⁰(ω₁)` is `0`,
   so `X⁰(ω₁) / N = 0 ≠ 1 = timeMean x` (and `≠ 5 = Re(dft x 0)`).
2. Conversely, for `X0 = ![3, 0]`, adding Eq. (42)'s `+ (X0 0).re / 2 = 3/2` to the zero-mean
   wavelet reconstruction yields DFT DC bin `15/2 ≠ 3` (whereas `reconstructTimeWithDC` with
   `dcVal = 3` achieves exact DFT DC bin `3`).
3. Literal Eqs. (42)–(43) form a circular RHS `x_rec ↦ (Sum/C - timeMean x_rec)/μ + d` that does
   not match `x_rec` (`0 ↦ 1 ≠ 0` when `Sum = 0, μ = 1, d = 1`).
4. Literal Eq. (44) places `-x̃` inside `∑_k ... / (C √s_k)`, scaling `-x̃` by `∑_k (C √s_k)⁻¹`
   (`3/2` for `S = ![1, 4], C = 1`) instead of `C⁻¹` (`-3 ≠ -2` for `x̃ = 2, μ = 1`). -/
theorem erratum_eq42_44_dc_and_circular {n_s : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * 2 + 1) → ℝ) (C μ_wav : ℝ) :
    let xConst : ZMod 5 → ℝ := fun _ ↦ 1
    let X0_const : Fin 2 → ℂ := fun i ↦
      ZMod.dft (fun j ↦ (xConst j : ℂ))
        ⟨i.1 + 1, Nat.lt_trans (Nat.succ_lt_succ i.isLt) (by decide : 2 + 1 < 5)⟩
    let X0 : Fin 2 → ℂ := ![3, 0]
    let xNaive : ZMod 5 → ℝ := fun j ↦
      cwtReconstructZeroMean dω m S ω C μ_wav X0 j + (X0 0).re / 2
    let eq42Op : (ZMod 5 → ℝ) → (ZMod 5 → ℝ) := fun x _ ↦
      ((0 : ℝ) / 1 - timeMean x) / 1 + 1
    ((X0_const 0).re / 2 = 0 ∧ (X0_const 0).re / 2 ≠ timeMean xConst) ∧
      (ZMod.dft (fun j ↦ (xNaive j : ℂ)) 0 = (15 / 2 : ℂ) ∧
        ZMod.dft (fun j ↦ (xNaive j : ℂ)) 0 ≠ (3 : ℂ) ∧
        ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav 3 X0 j : ℂ)) 0 = (3 : ℂ)) ∧
      (eq42Op (fun _ ↦ 0) 0 = 1 ∧ eq42Op (fun _ ↦ 0) 0 ≠ 0) ∧
      ((∑ k : Fin 2, ((0 : ℝ) - 2) / (1 * Real.sqrt ((![(1 : ℝ), 4] : Fin 2 → ℝ) k))) / 1 =
          -3 ∧
        ((∑ k : Fin 2, (0 : ℝ) / Real.sqrt ((![(1 : ℝ), 4] : Fin 2 → ℝ) k)) / 1 - 2) / 1 =
          -2 ∧
        (-3 : ℝ) ≠ -2) := by
  intro xConst X0_const X0 xNaive eq42Op
  have hx0_const0 : X0_const 0 = 0 := by
    have h1ne : ((⟨(0 : Fin 2).1 + 1, by decide⟩ : ZMod 5) ≠ 0) := by decide
    exact dft_const_eq_zero_ne (1 : ℂ) h1ne
  have hmean_const : timeMean xConst = 1 := by
    rw [timeMean_def, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
  have hdft_naive : ZMod.dft (fun j ↦ (xNaive j : ℂ)) 0 = (15 / 2 : ℂ) := by
    rw [ZMod.dft_apply_zero]
    have hadd : (fun j : ZMod 5 ↦ (xNaive j : ℂ)) =
        (fun j ↦ (cwtReconstructZeroMean dω m S ω C μ_wav X0 j : ℂ)) +
          (fun _ ↦ (((3 / 2 : ℝ) : ℂ))) := by
      ext j
      simp only [xNaive, Pi.add_apply, X0, Matrix.cons_val_zero, Complex.ofReal_add,
        Complex.ofReal_div]
      norm_num
    rw [hadd, Pi.add_def, Finset.sum_add_distrib]
    have hsum0 : (∑ j : ZMod 5, (cwtReconstructZeroMean dω m S ω C μ_wav X0 j : ℂ)) = 0 := by
      have hr := sum_cwtReconstructZeroMean dω m S ω C μ_wav X0
      have hcast : (∑ j : ZMod (2 * 2 + 1),
          (cwtReconstructZeroMean dω m S ω C μ_wav X0 j : ℂ)) =
          ((∑ j : ZMod (2 * 2 + 1), cwtReconstructZeroMean dω m S ω C μ_wav X0 j : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, hr, Complex.ofReal_zero]
    rw [hsum0, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  have hdft_rec :
      ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav 3 X0 j : ℂ)) 0 = (3 : ℂ) :=
    dft_reconstructTimeWithDC_zero dω m S ω C μ_wav 3 X0
  have heq44 : (∑ k : Fin 2, ((0 : ℝ) - 2) / (1 * Real.sqrt ((![(1 : ℝ), 4] : Fin 2 → ℝ) k))) /
      1 = -3 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4]
    norm_num
  have heq42 : eq42Op (fun _ ↦ 0) 0 = 1 := by simp [eq42Op, timeMean_def]
  refine ⟨⟨by simp [hx0_const0], ?_⟩, ⟨hdft_naive, ?_, hdft_rec⟩,
    ⟨heq42, ?_⟩, ⟨heq44, ?_, by norm_num⟩⟩
  · rw [hx0_const0, hmean_const]; norm_num
  · rw [hdft_naive]; intro h; have := congrArg Complex.re h; norm_num at this
  · rw [heq42]; norm_num
  · simp

/-! ### 3. Section 7, Eqs. (49)–(50): `μ_wav` Lookup Table Formula -/

/-- **Erratum 8 (Sec 7, Eqs. (49)–(50), `RYM10.tex:628–641`)**:
1. Literal Eq. (49) omits `|·|` in `[DD_l] = [tab_val(l) - m]`, minimizing at `l = 0` (`DD_0 = -3`),
   so Eq. (50)'s `min < √ε` branch returns `defaultTabVal 0 = 1 ≠ 5/3` (`muWavInterp` at `m = 4`).
2. Even with `|tab_val(l) - m|`, on a strictly positive convex ordinate table `tabMuQuad` at
   `m = 4 + 1/20`, the unique nearest node is `index = 24`, yet Eq. (50)'s `[index - 1, index + 1]`
   secant differs strictly from `muWavInterp` across the true enclosing interval `[24, 25]`. -/
theorem erratum_eq49_50_lookup :
    let m₀ : ℝ := 4
    let ddSigned : Fin 37 → ℝ := fun l ↦ defaultTabVal l - m₀
    let m₁ : ℝ := 4 + 1 / 20
    let tabMuQuad : Fin 37 → ℝ := fun i ↦ 1 + ((i.1 : ℝ) / 36) ^ 2
    let eq50Interp : ℝ :=
      ((defaultTabVal ⟨25, by omega⟩ - m₁) * tabMuQuad ⟨23, by omega⟩ +
        (m₁ - defaultTabVal ⟨23, by omega⟩) * tabMuQuad ⟨25, by omega⟩) /
        (defaultTabVal ⟨25, by omega⟩ - defaultTabVal ⟨23, by omega⟩)
    (∀ l : Fin 37, ddSigned 0 ≤ ddSigned l) ∧
      ddSigned 0 < Real.sqrt ((222 : ℝ) * 10 ^ (-18 : ℤ)) ∧
      defaultTabVal 0 = 1 ∧
      muWavInterp defaultTabVal defaultTabMu m₀ = 5 / 3 ∧
      defaultTabVal 0 ≠ muWavInterp defaultTabVal defaultTabMu m₀ ∧
      (∀ l : Fin 37, l ≠ ⟨24, by omega⟩ →
        |defaultTabVal ⟨24, by omega⟩ - m₁| < |defaultTabVal l - m₁|) ∧
      Real.sqrt ((222 : ℝ) * 10 ^ (-18 : ℤ)) ≤ |defaultTabVal ⟨24, by omega⟩ - m₁| ∧
      muWavInterp defaultTabVal tabMuQuad m₁ < eq50Interp ∧
      muWavInterp defaultTabVal tabMuQuad m₁ ≠ eq50Interp := by
  intro m₀ ddSigned m₁ tabMuQuad eq50Interp
  have hdd_min : ∀ l : Fin 37, ddSigned 0 ≤ ddSigned l := fun l ↦ by
    dsimp only [ddSigned]
    linarith [defaultTabVal_strictMono.monotone (Fin.zero_le l)]
  have hdd_lt_eps : ddSigned 0 < Real.sqrt ((222 : ℝ) * 10 ^ (-18 : ℤ)) := by
    have h0 : ddSigned 0 = -3 := by simp only [ddSigned, m₀, defaultTabVal_apply]; norm_num
    rw [h0]
    exact lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)
  have hgrid4 : defaultTabVal ⟨24, by omega⟩ = m₀ := by
    simp only [defaultTabVal_apply, m₀]; norm_num
  have hmu_exact : muWavInterp defaultTabVal defaultTabMu m₀ = 5 / 3 := by
    rw [← hgrid4, muWavInterp_grid defaultTabVal_strictMono ⟨24, by omega⟩, defaultTabMu_apply]
    norm_num
  have hdist_min : ∀ l : Fin 37, l ≠ ⟨24, by omega⟩ →
      |defaultTabVal ⟨24, by omega⟩ - m₁| < |defaultTabVal l - m₁| := by
    intro l hl
    have hval24 : |defaultTabVal ⟨24, by omega⟩ - m₁| = 1 / 20 := by
      simp only [defaultTabVal_apply, m₁]; norm_num
    rw [hval24]
    have hne : l.1 ≠ 24 := fun h ↦ hl (Fin.ext h)
    simp only [defaultTabVal_apply, m₁]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (l.1 : ℝ) ≤ 23 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have hge : (25 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hdist_ge_eps :
      Real.sqrt ((222 : ℝ) * 10 ^ (-18 : ℤ)) ≤ |defaultTabVal ⟨24, by omega⟩ - m₁| := by
    have hval24 : |defaultTabVal ⟨24, by omega⟩ - m₁| = 1 / 20 := by
      simp only [defaultTabVal_apply, m₁]; norm_num
    rw [hval24]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    norm_num
  have hmu_on_seg : muWavInterp defaultTabVal tabMuQuad m₁ =
      ((defaultTabVal ⟨25, by omega⟩ - m₁) * tabMuQuad ⟨24, by omega⟩ +
        (m₁ - defaultTabVal ⟨24, by omega⟩) * tabMuQuad ⟨25, by omega⟩) /
        (defaultTabVal ⟨25, by omega⟩ - defaultTabVal ⟨24, by omega⟩) := by
    refine muWavInterp_on_segment defaultTabVal_strictMono ⟨24, by omega⟩ ?_ ?_
    · simp only [defaultTabVal_apply, m₁]; norm_num
    · simp only [defaultTabVal_apply, m₁]; norm_num
  have hlt_interp : muWavInterp defaultTabVal tabMuQuad m₁ < eq50Interp := by
    rw [hmu_on_seg]
    dsimp only [eq50Interp, tabMuQuad, m₁]
    simp only [defaultTabVal_apply]
    norm_num
  refine ⟨hdd_min, hdd_lt_eps, by simp [defaultTabVal_apply], hmu_exact, ?_,
    hdist_min, hdist_ge_eps, hlt_interp, hlt_interp.ne⟩
  rw [hmu_exact]; simp only [defaultTabVal_apply]; norm_num

/-! ### 4. Section 8, Eqs. (52)–(53): Negative/Constant `B` and Non-Recovery of `paperAlgo` -/

/-- Exact evaluation of `cwtRow 10 2 4 1 ω (hermitianExpand ![0, 1])` as a real inverse DFT on
`ZMod 5` supported at bins `2` and `3`. -/
private lemma cwtRow_ex2_eq_invDFT (ω : ZMod 5 → ℝ) :
    let X0 : Fin 2 → ℂ := ![0, 1]
    let w₂ : ℝ := (paulWaveletFilter 10 2 4 1 ω 2).re
    let Gsymm : ZMod 5 → ℂ := fun i ↦
      if i = (2 : ZMod 5) then ((w₂ / 2 : ℝ) : ℂ)
      else if i = (3 : ZMod 5) then ((w₂ / 2 : ℝ) : ℂ)
      else 0
    ∀ j : ZMod 5, (cwtRow 10 2 4 1 ω (hermitianExpand X0) j : ℂ) = ZMod.dft.symm Gsymm j := by
  intro X0 w₂ Gsymm j
  have hp2 : paulWaveletFilter 10 2 4 1 ω 2 = (w₂ : ℂ) := by
    dsimp only [w₂]
    have hcond : 1 ≤ (2 : ZMod 5).val ∧ (2 : ZMod 5).val ≤ 2 := by decide
    rw [paulWaveletFilter_def, ite_eq_left hcond, Complex.ofReal_re]
  have hfun : (fun i : ZMod 5 ↦ paulWaveletFilter 10 2 4 1 ω i * hermitianExpand X0 i) =
      fun i : ZMod 5 ↦ if i = (2 : ZMod 5) then (w₂ : ℂ) else 0 := by
    ext i
    fin_cases i
    · change paulWaveletFilter 10 2 4 1 ω 0 * hermitianExpand X0 0 =
        if (0 : ZMod 5) = 2 then (w₂ : ℂ) else 0
      rw [hermitianExpand_def, hermitianExpandWithDC_zero, Complex.ofReal_zero, mul_zero,
        ite_eq_right (by decide : (0 : ZMod 5) ≠ 2)]
    · change paulWaveletFilter 10 2 4 1 ω 1 * hermitianExpand X0 1 =
        if (1 : ZMod 5) = 2 then (w₂ : ℂ) else 0
      have h1 : hermitianExpand X0 (1 : ZMod 5) = 0 := by
        rw [hermitianExpand_def,
          hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
        have hv1 : (1 : ZMod 5).val = 1 := by decide
        simp [X0, hv1]
      rw [h1, mul_zero, ite_eq_right (by decide : (1 : ZMod 5) ≠ 2)]
    · change paulWaveletFilter 10 2 4 1 ω 2 * hermitianExpand X0 2 =
        if (2 : ZMod 5) = 2 then (w₂ : ℂ) else 0
      have h2 : hermitianExpand X0 (2 : ZMod 5) = 1 := by
        rw [hermitianExpand_def, hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
        have hv2 : (2 : ZMod 5).val = 2 := by decide
        simp [X0, hv2]
      rw [h2, mul_one, hp2]; rfl
    · change paulWaveletFilter 10 2 4 1 ω 3 * hermitianExpand X0 3 =
        if (3 : ZMod 5) = 2 then (w₂ : ℂ) else 0
      have h3 : paulWaveletFilter 10 2 4 1 ω (3 : ZMod 5) = 0 :=
        paulWaveletFilter_negBin 10 2 4 1 ω (by decide)
      rw [h3, zero_mul, ite_eq_right (by decide : (3 : ZMod 5) ≠ 2)]
    · change paulWaveletFilter 10 2 4 1 ω 4 * hermitianExpand X0 4 =
        if (4 : ZMod 5) = 2 then (w₂ : ℂ) else 0
      have h4 : paulWaveletFilter 10 2 4 1 ω (4 : ZMod 5) = 0 :=
        paulWaveletFilter_negBin 10 2 4 1 ω (by decide)
      rw [h4, zero_mul, ite_eq_right (by decide : (4 : ZMod 5) ≠ 2)]
  have hsymm_G : ∀ i : ZMod 5, Gsymm (-i) = starRingEnd ℂ (Gsymm i) := fun i ↦ by
    fin_cases i
    · change Gsymm (-0) = starRingEnd ℂ (Gsymm 0)
      have hc0 : (-0 : ZMod 5) = 0 := by decide
      dsimp only [Gsymm]
      rw [hc0, ite_eq_right (by decide : (0 : ZMod 5) ≠ 2),
        ite_eq_right (by decide : (0 : ZMod 5) ≠ 3), map_zero]
    · change Gsymm (-1) = starRingEnd ℂ (Gsymm 1)
      have hc1 : (-1 : ZMod 5) = 4 := by decide
      dsimp only [Gsymm]; rw [hc1]
      rw [ite_eq_right (by decide : (4 : ZMod 5) ≠ 2),
        ite_eq_right (by decide : (4 : ZMod 5) ≠ 3),
        ite_eq_right (by decide : (1 : ZMod 5) ≠ 2),
        ite_eq_right (by decide : (1 : ZMod 5) ≠ 3), map_zero]
    · change Gsymm (-2) = starRingEnd ℂ (Gsymm 2)
      have hc2 : (-2 : ZMod 5) = 3 := by decide
      dsimp only [Gsymm]
      rw [hc2, ite_eq_right (by decide : (3 : ZMod 5) ≠ 2),
        ite_eq_left (rfl : (3 : ZMod 5) = 3),
        ite_eq_left (rfl : (2 : ZMod 5) = 2), Complex.conj_ofReal]
    · change Gsymm (-3) = starRingEnd ℂ (Gsymm 3)
      have hc3 : (-3 : ZMod 5) = 2 := by decide
      dsimp only [Gsymm]
      rw [hc3, ite_eq_left (rfl : (2 : ZMod 5) = 2),
        ite_eq_right (by decide : (3 : ZMod 5) ≠ 2),
        ite_eq_left (rfl : (3 : ZMod 5) = 3), Complex.conj_ofReal]
    · change Gsymm (-4) = starRingEnd ℂ (Gsymm 4)
      have hc4 : (-4 : ZMod 5) = 1 := by decide
      dsimp only [Gsymm]; rw [hc4]
      rw [ite_eq_right (by decide : (1 : ZMod 5) ≠ 2),
        ite_eq_right (by decide : (1 : ZMod 5) ≠ 3),
        ite_eq_right (by decide : (4 : ZMod 5) ≠ 2),
        ite_eq_right (by decide : (4 : ZMod 5) ≠ 3), map_zero]
  have him0 : (ZMod.dft.symm Gsymm j).im = 0 := invDFT_im_eq_zero_of_hermitian hsymm_G j
  have hre_eq : (ZMod.dft.symm Gsymm j).re = cwtRow 10 2 4 1 ω (hermitianExpand X0) j := by
    rw [cwtRow_def, hfun, ZMod.invDFT_apply, ZMod.invDFT_apply]
    have hL : (∑ k : ZMod 5, ZMod.stdAddChar (k * j) • Gsymm k) =
        ((w₂ / 2 : ℝ) : ℂ) * (ZMod.stdAddChar (2 * j) + ZMod.stdAddChar (3 * j)) := by
      have hsum5 : (∑ k : ZMod 5, ZMod.stdAddChar (k * j) • Gsymm k) =
          ZMod.stdAddChar (0 * j) • Gsymm 0 + ZMod.stdAddChar (1 * j) • Gsymm 1 +
          ZMod.stdAddChar (2 * j) • Gsymm 2 + ZMod.stdAddChar (3 * j) • Gsymm 3 +
          ZMod.stdAddChar (4 * j) • Gsymm 4 := Fin.sum_univ_five _
      rw [hsum5]
      have h0 : Gsymm 0 = 0 := by
        dsimp only [Gsymm]
        rw [ite_eq_right (by decide : (0 : ZMod 5) ≠ 2),
          ite_eq_right (by decide : (0 : ZMod 5) ≠ 3)]
      have h1 : Gsymm 1 = 0 := by
        dsimp only [Gsymm]
        rw [ite_eq_right (by decide : (1 : ZMod 5) ≠ 2),
          ite_eq_right (by decide : (1 : ZMod 5) ≠ 3)]
      have h2 : Gsymm 2 = ((w₂ / 2 : ℝ) : ℂ) := by
        dsimp only [Gsymm]; exact ite_eq_left rfl
      have h3 : Gsymm 3 = ((w₂ / 2 : ℝ) : ℂ) := by
        dsimp only [Gsymm]
        rw [ite_eq_right (by decide : (3 : ZMod 5) ≠ 2), ite_eq_left rfl]
      have h4 : Gsymm 4 = 0 := by
        dsimp only [Gsymm]
        rw [ite_eq_right (by decide : (4 : ZMod 5) ≠ 2),
          ite_eq_right (by decide : (4 : ZMod 5) ≠ 3)]
      simp only [h0, h1, h2, h3, h4, smul_eq_mul]
      ring
    have hR : (∑ k : ZMod 5, ZMod.stdAddChar (k * j) •
          (if k = (2 : ZMod 5) then (w₂ : ℂ) else 0)) =
        (w₂ : ℂ) * ZMod.stdAddChar (2 * j) := by
      rw [Finset.sum_eq_single (2 : ZMod 5)]
      · simp [smul_eq_mul, mul_comm]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hconj3 : ZMod.stdAddChar (3 * j) = starRingEnd ℂ (ZMod.stdAddChar (2 * j)) := by
      have hneg2 : (-(2 : ZMod 5)) = 3 := by decide
      rw [← hneg2, neg_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
        AddChar.map_neg_eq_inv ZMod.toCircle (2 * j), Circle.coe_inv_eq_conj]
    rw [hL, hR, hconj3, smul_eq_mul, smul_eq_mul]
    have hsum_re : (ZMod.stdAddChar (2 * j) + starRingEnd ℂ (ZMod.stdAddChar (2 * j))).re =
        2 * (ZMod.stdAddChar (2 * j)).re := by
      simp only [Complex.add_re, Complex.conj_re]; ring
    rw [show (((5 : ℕ) : ℂ)⁻¹) = (((5 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hsum_re]
    ring
  exact Complex.ext (hre_eq.symm) (by simp [him0])

private lemma cwtRow_ex2_sum_zero (ω : ZMod 5 → ℝ) :
    let X0 : Fin 2 → ℂ := ![0, 1]
    ∑ j : ZMod 5, cwtRow 10 2 4 1 ω (hermitianExpand X0) j = 0 := by
  intro X0
  let Gsymm : ZMod 5 → ℂ := fun i ↦
    if i = (2 : ZMod 5) then (((paulWaveletFilter 10 2 4 1 ω 2).re / 2 : ℝ) : ℂ)
    else if i = (3 : ZMod 5) then (((paulWaveletFilter 10 2 4 1 ω 2).re / 2 : ℝ) : ℂ)
    else 0
  have hsumC : (∑ j : ZMod 5, (cwtRow 10 2 4 1 ω (hermitianExpand X0) j : ℂ)) = 0 := by
    have hpt : (fun j : ZMod 5 ↦ (cwtRow 10 2 4 1 ω (hermitianExpand X0) j : ℂ)) =
        ZMod.dft.symm Gsymm := funext (cwtRow_ex2_eq_invDFT ω)
    rw [hpt, ← ZMod.dft_apply_zero, ZMod.dft.apply_symm_apply Gsymm]
    dsimp only [Gsymm]
    rw [ite_eq_right (by decide : (0 : ZMod 5) ≠ 2),
      ite_eq_right (by decide : (0 : ZMod 5) ≠ 3)]
  have hre := congrArg Complex.re hsumC
  simpa using hre

private lemma cwtRow_ex2_zero_pos :
    let ω : ZMod 5 → ℝ := fun j ↦ freqGrid 10 j.val
    let X0 : Fin 2 → ℂ := ![0, 1]
    0 < cwtRow 10 2 4 1 ω (hermitianExpand X0) 0 := by
  intro ω X0
  rw [cwtRow_def]
  have hp2 : paulWaveletFilter 10 2 4 1 ω 2 = ((paulWaveletFilter 10 2 4 1 ω 2).re : ℂ) := by
    have hcond : 1 ≤ (2 : ZMod 5).val ∧ (2 : ZMod 5).val ≤ 2 := by decide
    rw [paulWaveletFilter_def, ite_eq_left hcond, Complex.ofReal_re]
  have hfun : (fun i : ZMod 5 ↦ paulWaveletFilter 10 2 4 1 ω i * hermitianExpand X0 i) =
      fun i : ZMod 5 ↦ if i = (2 : ZMod 5) then paulWaveletFilter 10 2 4 1 ω 2 else 0 := by
    ext i
    fin_cases i
    · change paulWaveletFilter 10 2 4 1 ω 0 * hermitianExpand X0 0 =
        if (0 : ZMod 5) = 2 then paulWaveletFilter 10 2 4 1 ω 2 else 0
      rw [hermitianExpand_def, hermitianExpandWithDC_zero, Complex.ofReal_zero, mul_zero,
        ite_eq_right (by decide : (0 : ZMod 5) ≠ 2)]
    · change paulWaveletFilter 10 2 4 1 ω 1 * hermitianExpand X0 1 =
        if (1 : ZMod 5) = 2 then paulWaveletFilter 10 2 4 1 ω 2 else 0
      have h1 : hermitianExpand X0 (1 : ZMod 5) = 0 := by
        rw [hermitianExpand_def,
          hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
        have hv1 : (1 : ZMod 5).val = 1 := by decide
        simp [X0, hv1]
      rw [h1, mul_zero, ite_eq_right (by decide : (1 : ZMod 5) ≠ 2)]
    · change paulWaveletFilter 10 2 4 1 ω 2 * hermitianExpand X0 2 =
        if (2 : ZMod 5) = 2 then paulWaveletFilter 10 2 4 1 ω 2 else 0
      have h2 : hermitianExpand X0 (2 : ZMod 5) = 1 := by
        rw [hermitianExpand_def, hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
        have hv2 : (2 : ZMod 5).val = 2 := by decide
        simp [X0, hv2]
      rw [h2, mul_one]; rfl
    · change paulWaveletFilter 10 2 4 1 ω 3 * hermitianExpand X0 3 =
        if (3 : ZMod 5) = 2 then paulWaveletFilter 10 2 4 1 ω 2 else 0
      have h3 : paulWaveletFilter 10 2 4 1 ω (3 : ZMod 5) = 0 :=
        paulWaveletFilter_negBin 10 2 4 1 ω (by decide)
      rw [h3, zero_mul, ite_eq_right (by decide : (3 : ZMod 5) ≠ 2)]
    · change paulWaveletFilter 10 2 4 1 ω 4 * hermitianExpand X0 4 =
        if (4 : ZMod 5) = 2 then paulWaveletFilter 10 2 4 1 ω 2 else 0
      have h4 : paulWaveletFilter 10 2 4 1 ω (4 : ZMod 5) = 0 :=
        paulWaveletFilter_negBin 10 2 4 1 ω (by decide)
      rw [h4, zero_mul, ite_eq_right (by decide : (4 : ZMod 5) ≠ 2)]
  rw [hfun, ZMod.invDFT_apply]
  have hsum : (∑ j : ZMod 5, ZMod.stdAddChar (j * 0) •
      (if j = (2 : ZMod 5) then paulWaveletFilter 10 2 4 1 ω 2 else 0)) =
      paulWaveletFilter 10 2 4 1 ω 2 := by
    rw [Finset.sum_eq_single (2 : ZMod 5)]
    · simp [AddChar.map_zero_eq_one]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, smul_eq_mul, show (((5 : ℕ) : ℂ)⁻¹) = (((5 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul]
  have hpos : 0 < (paulWaveletFilter 10 2 4 1 ω 2).re :=
    paulWaveletFilter_posBin_re_pos (by norm_num : (0 : ℝ) < 10) 2
      (by omega : 1 ≤ 4) one_pos (j := (2 : ZMod 5)) (by decide) (by decide)
      (freqGrid_pos (by norm_num) (by decide : 1 ≤ (2 : ZMod 5).val))
  positivity

/-- **Erratum 9a (Sec 8, Eq. (53), `RYM10.tex:665–678`)**: on `paperAlgoClamped` with
`N = 2, n_s = 1, m = 4`, `S = ![1]`, `dω = 10`, `X0 = ![0, 1]`, and any `μ_wav > 0`, the Eq. (53)
expression `B_bound n j = cwtSum ... (paperAlgoClamped ... n) j / (C * μ_wav)` satisfies:
1. `B_bound n j = B_bound 0 j` for all `n, j` (constant in iteration `n`);
2. `0 < B_bound 0 0` and `∑ j, B_bound 0 j = 0`;
3. `∃ j₀, B_bound 0 j₀ < 0`, so for every `n ≥ 1`, `paperAlgoTime ... (n + 1) j₀ -
   paperAlgoTime ... n j₀ = 0 > B_bound n j₀`, directly refuting Eq. (53). -/
theorem erratum_eq53_bound_constant_and_pos (κ : ℝ) (sSeq : ℕ → ℝ) {μ_wav : ℝ}
    (hmu : 0 < μ_wav) :
    let S : Fin 1 → ℝ := ![1]
    let ω : ZMod (2 * 2 + 1) → ℝ := fun j ↦ freqGrid 10 j.val
    let C : ℝ := discreteAdmissibility 10 2 4 S ω
    let X0 : Fin 2 → ℂ := ![0, 1]
    let B_bound (n : ℕ) (j : ZMod (2 * 2 + 1)) : ℝ :=
      cwtSum 10 2 4 S ω (paperAlgoClamped 10 4 S ω C μ_wav κ sSeq X0 n) j / (C * μ_wav)
    (∀ n j, B_bound n j = B_bound 0 j) ∧
      0 < B_bound 0 0 ∧
      ∑ j : ZMod (2 * 2 + 1), B_bound 0 j = 0 ∧
      ∃ j₀ : ZMod (2 * 2 + 1), B_bound 0 j₀ < 0 ∧
        ∀ n ≥ 1, B_bound n j₀ <
          paperAlgoTime 10 4 S ω C μ_wav κ sSeq X0 (n + 1) j₀ -
            paperAlgoTime 10 4 S ω C μ_wav κ sSeq X0 n j₀ := by
  intro S ω C X0 B_bound
  have hC : 0 < C := discreteAdmissibility_pos le_rfl (by omega) (by omega) (by norm_num)
    (fun k ↦ by fin_cases k; exact one_pos)
    (fun j hj1 _ ↦ freqGrid_pos (by norm_num) hj1)
  have hconst : ∀ n j, B_bound n j = B_bound 0 j := fun n j ↦ by
    dsimp only [B_bound]
    rw [paperAlgoClamped_def, paperAlgoClamped_def, clampedSpectrum_def, clampedSpectrum_def,
      cwtSum_hermitianExpandWithDC_eq 10 4 S ω
        (paperAlgoDC 10 4 S ω C μ_wav κ sSeq X0 n)
        (paperAlgoDC 10 4 S ω C μ_wav κ sSeq X0 0) X0 j]
  have hsum_eq : ∀ j, cwtSum 10 2 4 S ω (paperAlgoClamped 10 4 S ω C μ_wav κ sSeq X0 0) j =
      cwtRow 10 2 4 1 ω (hermitianExpand X0) j := fun j ↦ by
    rw [paperAlgoClamped_def, clampedSpectrum_def,
      cwtSum_hermitianExpandWithDC_eq 10 4 S ω _ 0 X0 j, ← hermitianExpand_def, cwtSum_def,
      Fin.sum_univ_one]
    simp [S]
  have hpos0 : 0 < B_bound 0 0 := by
    dsimp only [B_bound]; rw [hsum_eq 0]
    exact div_pos cwtRow_ex2_zero_pos (mul_pos hC hmu)
  have hsum0 : ∑ j : ZMod (2 * 2 + 1), B_bound 0 j = 0 := by
    dsimp only [B_bound]
    simp_rw [hsum_eq]
    rw [← Finset.sum_div, cwtRow_ex2_sum_zero, zero_div]
  have hj0 : ∃ j₀ : ZMod (2 * 2 + 1), B_bound 0 j₀ < 0 := by
    by_contra hnn; push Not at hnn
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum0
    have h0 := hall0 0 (Finset.mem_univ 0)
    linarith
  obtain ⟨j₀, hj₀⟩ := hj0
  refine ⟨hconst, hpos0, hsum0, j₀, hj₀, fun n hn ↦ ?_⟩
  have hstab := paperAlgo_stabilizes_from_one (by omega : 1 ≤ 2) 10 4 S ω C μ_wav κ sSeq X0 n hn j₀
  have hdiff0 : paperAlgoTime 10 4 S ω C μ_wav κ sSeq X0 (n + 1) j₀ -
      paperAlgoTime 10 4 S ω C μ_wav κ sSeq X0 n j₀ = 0 := abs_eq_zero.mp hstab
  rw [hdiff0, hconst n j₀]
  exact hj₀

/-- **Erratum 9b (Sec 8, Eq. (52), `RYM10.tex:656–678`)**: on `paperAlgo`, for concrete data
`N = 2, n_s = 1, m = 4`, `dω = 10`, `S = ![1]`, `sSeq _ = 1 / 2`, `κ = 2`, `μ_wav = 1`, and
`X0 = ![0, 1]`:
1. Iteration `0 → 1` yields a strictly positive DC shift `0 < paperAlgoDC ... 1`, so
   `0 < |paperAlgoTime ... 1 j - paperAlgoTime ... 0 j|` for all `j` (falsifying Eq. (52) when
   `n_s = 0` or `n = 0`) and even `B_bound 0 j₀ < paperAlgoTime ... 1 j₀ - paperAlgoTime ... 0 j₀`
   where `B_bound 0 j₀ < 0`.
2. Furthermore, any two time-domain signals `xA, xB : ZMod 5 → ℝ` sharing the non-DC spectrum `X0`
   with distinct DC values `cA ≠ cB` yield identical `paperAlgoDC`, `paperAlgoTime`, and
   `paperAlgoDFT` sequences, so `paperAlgoDFT ... n 0` cannot recover arbitrary DC values as
   `n → n_s` or `n → ∞`. -/
theorem erratum_eq52_paperAlgo_issues :
    let S : Fin 1 → ℝ := ![1]
    let ω : ZMod (2 * 2 + 1) → ℝ := fun j ↦ freqGrid 10 j.val
    let C : ℝ := discreteAdmissibility 10 2 4 S ω
    let sSeq : ℕ → ℝ := fun _ ↦ 1 / 2
    let X0 : Fin 2 → ℂ := ![0, 1]
    0 < paperAlgoDC 10 4 S ω C 1 2 sSeq X0 1 ∧
      (∀ j : ZMod (2 * 2 + 1),
        0 < |paperAlgoTime 10 4 S ω C 1 2 sSeq X0 1 j -
          paperAlgoTime 10 4 S ω C 1 2 sSeq X0 0 j|) ∧
      (∀ cTrue : ℝ, cTrue ≠ paperAlgoDC 10 4 S ω C 1 2 sSeq X0 1 →
        let xTrue : ZMod 5 → ℝ := fun j ↦ (ZMod.dft.symm (hermitianExpandWithDC cTrue X0) j).re
        (ZMod.dft (fun j ↦ (xTrue j : ℂ)) 0).re = cTrue ∧
        ∀ n ≥ 1, paperAlgoDC 10 4 S ω C 1 2 sSeq X0 n =
          paperAlgoDC 10 4 S ω C 1 2 sSeq X0 1 ∧
          (paperAlgoDFT 10 4 S ω C 1 2 sSeq X0 n 0).re ≠ cTrue) := by
  intro S ω C sSeq X0
  have hC_eq : C = ((paulWaveletFilter 10 2 4 1 ω 1).re +
      (paulWaveletFilter 10 2 4 1 ω 2).re) / 5 := by
    dsimp only [C]
    rw [discreteAdmissibility_def, Fin.sum_univ_one]
    simp only [S, Matrix.cons_val_zero, admissibilityTerm_def, Real.sqrt_one, div_one, wDelta_def]
    have hinv5 : ((2 * ((2 : ℕ) : ℂ) + 1)⁻¹) = (((5 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [hinv5, Complex.re_ofReal_mul, Complex.re_sum]
    have hsum5 : (∑ j : ZMod (2 * 2 + 1), (paulWaveletFilter 10 2 4 1 ω j).re) =
        (paulWaveletFilter 10 2 4 1 ω 0).re + (paulWaveletFilter 10 2 4 1 ω 1).re +
        (paulWaveletFilter 10 2 4 1 ω 2).re + (paulWaveletFilter 10 2 4 1 ω 3).re +
        (paulWaveletFilter 10 2 4 1 ω 4).re := Fin.sum_univ_five _
    rw [hsum5]
    have h0 : (paulWaveletFilter 10 2 4 1 ω 0).re = 0 := by simp [paulWaveletFilter_zero]
    have h3 : (paulWaveletFilter 10 2 4 1 ω 3).re = 0 := by
      rw [paulWaveletFilter_negBin 10 2 4 1 ω (by decide : 2 < (3 : ZMod 5).val), Complex.zero_re]
    have h4 : (paulWaveletFilter 10 2 4 1 ω 4).re = 0 := by
      rw [paulWaveletFilter_negBin 10 2 4 1 ω (by decide : 2 < (4 : ZMod 5).val), Complex.zero_re]
    rw [h0, h3, h4]
    ring
  have hw1_pos : 0 < (paulWaveletFilter 10 2 4 1 ω 1).re :=
    paulWaveletFilter_posBin_re_pos (by norm_num : (0 : ℝ) < 10) 2 (by omega : 1 ≤ 4) one_pos
      (by decide) (by decide) (freqGrid_pos (by norm_num) (by decide : 1 ≤ (1 : ZMod 5).val))
  have hw2_pos : 0 < (paulWaveletFilter 10 2 4 1 ω 2).re :=
    paulWaveletFilter_posBin_re_pos (by norm_num : (0 : ℝ) < 10) 2 (by omega : 1 ≤ 4) one_pos
      (by decide) (by decide) (freqGrid_pos (by norm_num) (by decide : 1 ≤ (2 : ZMod 5).val))
  have hC_pos : 0 < C := by rw [hC_eq]; linarith
  have hw_ratio : (paulWaveletFilter 10 2 4 1 ω 2).re <
      (1 / 64 : ℝ) * (paulWaveletFilter 10 2 4 1 ω 1).re := by
    have h1 : (paulWaveletFilter 10 2 4 1 ω 1).re =
        paulMu 10 2 4 1 * (1 * (10 : ℝ)) ^ 4 * Real.exp (-(1 * (10 : ℝ))) := by
      have hcond : 1 ≤ (1 : ZMod 5).val ∧ (1 : ZMod 5).val ≤ 2 := by decide
      have hv1 : ((1 : ZMod 5).val : ℝ) = 1 := by
        rw [ZMod.val_one'' (by decide)]; norm_num
      have hω1 : ω 1 = 10 := by dsimp only [ω]; rw [freqGrid_def, hv1]; norm_num
      rw [paulWaveletFilter_def, ite_eq_left hcond, Complex.ofReal_re, hω1]
    have h2 : (paulWaveletFilter 10 2 4 1 ω 2).re =
        paulMu 10 2 4 1 * (1 * (20 : ℝ)) ^ 4 * Real.exp (-(1 * (20 : ℝ))) := by
      have hcond : 1 ≤ (2 : ZMod 5).val ∧ (2 : ZMod 5).val ≤ 2 := by decide
      have hv2 : ((2 : ZMod 5).val : ℝ) = 2 := by
        have h : (2 : ZMod 5).val = 2 := by decide
        rw [h]; norm_num
      have hω2 : ω 2 = 20 := by dsimp only [ω]; rw [freqGrid_def, hv2]; norm_num
      rw [paulWaveletFilter_def, ite_eq_left hcond, Complex.ofReal_re, hω2]
    have hexp2 : Real.exp 1 > 2 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp10 : (1024 : ℝ) < Real.exp 10 := by
      have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
        pow_lt_pow_left₀ hexp2 (by norm_num) (by norm_num)
      have heq : (Real.exp 1) ^ 10 = Real.exp 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num]
    have hsplit : Real.exp (-(1 * (20 : ℝ))) = Real.exp (-10) * Real.exp (-10) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmu_pos : 0 < paulMu 10 2 4 1 := paulMu_pos (by norm_num) 2 (by omega) one_pos
    have hexp_neg10 : Real.exp (-10) < (1024 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_lt_inv₀ (Real.exp_pos 10) (by norm_num) |>.mpr hexp10
    rw [h1, h2, hsplit]
    have hmul : paulMu 10 2 4 1 * (1 * (20 : ℝ)) ^ 4 * (Real.exp (-10) * Real.exp (-10)) =
        (16 * Real.exp (-10)) * (paulMu 10 2 4 1 * (1 * (10 : ℝ)) ^ 4 * Real.exp (-10)) := by
      ring
    rw [hmul]
    have hcoef : 16 * Real.exp (-10) < 1 / 64 := by linarith
    have hfac_pos : 0 < paulMu 10 2 4 1 * (1 * (10 : ℝ)) ^ 4 * Real.exp (-10) := by
      positivity
    nlinarith
  have hx0_fun : (fun j : ZMod 5 ↦ (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) =
      fun j ↦ (C⁻¹ : ℂ) * ZMod.dft.symm (fun i : ZMod 5 ↦
        if i = 2 then (((paulWaveletFilter 10 2 4 1 ω 2).re / 2 : ℝ) : ℂ)
        else if i = 3 then (((paulWaveletFilter 10 2 4 1 ω 2).re / 2 : ℝ) : ℂ)
        else 0) j := by
    ext j
    have ht0 : timeMean (fun i ↦ cwtSum 10 2 4 S ω (hermitianExpand X0) i / C) = 0 := by
      rw [timeMean_def, ← Finset.sum_div]
      have hs0 : (∑ i : ZMod 5, cwtSum 10 2 4 S ω (hermitianExpand X0) i) = 0 := by
        have hsum : ∀ i, cwtSum 10 2 4 S ω (hermitianExpand X0) i =
            cwtRow 10 2 4 1 ω (hermitianExpand X0) i := fun i ↦ by
          rw [cwtSum_def, Fin.sum_univ_one]; simp [S]
        simp_rw [hsum]
        exact cwtRow_ex2_sum_zero ω
      rw [hs0, zero_div, zero_div]
    have hpt_real : reconstructTimeWithDC 10 4 S ω C 1 0 X0 j =
        C⁻¹ * cwtRow 10 2 4 1 ω (hermitianExpand X0) j := by
      rw [reconstructTimeWithDC_def, cwtReconstructZeroMean_def]
      dsimp only
      rw [ht0, sub_zero, zero_div, add_zero, div_one, cwtSum_def, Fin.sum_univ_one]
      simp only [S, Matrix.cons_val_zero, Real.sqrt_one, div_one]
      ring
    rw [hpt_real, Complex.ofReal_mul, Complex.ofReal_inv, cwtRow_ex2_eq_invDFT ω]
  let Gsymm : ZMod 5 → ℂ := fun i ↦
    if i = 2 then (((paulWaveletFilter 10 2 4 1 ω 2).re / 2 : ℝ) : ℂ)
    else if i = 3 then (((paulWaveletFilter 10 2 4 1 ω 2).re / 2 : ℝ) : ℂ)
    else 0
  have hdft_X1 : ZMod.dft (fun j ↦ (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) =
      fun i ↦ (C⁻¹ : ℂ) * Gsymm i := by
    rw [hx0_fun, show (fun j ↦ (C⁻¹ : ℂ) * ZMod.dft.symm Gsymm j) =
      (C⁻¹ : ℂ) • ZMod.dft.symm Gsymm from rfl, map_smul, ZMod.dft.apply_symm_apply Gsymm]
    ext i; rfl
  have hX1_1 : (ZMod.dft (fun j ↦ (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) 1).re = 0 := by
    rw [hdft_X1]
    have hG1 : Gsymm 1 = 0 := by
      dsimp only [Gsymm]
      rw [ite_eq_right (by decide : (1 : ZMod 5) ≠ 2),
        ite_eq_right (by decide : (1 : ZMod 5) ≠ 3)]
    simp [hG1]
  have hX1_2 : (ZMod.dft (fun j ↦ (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) 2).re =
      C⁻¹ * ((paulWaveletFilter 10 2 4 1 ω 2).re / 2) := by
    rw [hdft_X1]
    have hG2 : Gsymm 2 = (((paulWaveletFilter 10 2 4 1 ω 2).re / 2 : ℝ) : ℂ) := by
      dsimp only [Gsymm]; exact ite_eq_left rfl
    dsimp only
    rw [hG2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hX1_2_pos : 0 <
      (ZMod.dft (fun j ↦ (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) 2).re := by
    rw [hX1_2]; positivity
  have hX1_2_lt : (ZMod.dft (fun j ↦ (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) 2).re <
      (hermitianExpand X0 2).re := by
    have h02 : (hermitianExpand X0 2).re = 1 := by
      rw [hermitianExpand_def, hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
      have hv2 : (2 : ZMod 5).val = 2 := by decide
      simp [X0, hv2]
    rw [h02, hX1_2, hC_eq]
    have hden_pos : 0 < ((paulWaveletFilter 10 2 4 1 ω 1).re +
        (paulWaveletFilter 10 2 4 1 ω 2).re) := by linarith
    rw [inv_div, div_mul_eq_mul_div, div_lt_one hden_pos]
    linarith
  have hdc1_pos : 0 < paperAlgoDC 10 4 S ω C 1 2 sSeq X0 1 := by
    rw [paperAlgoDC_one, dcUpdateEq30_def, dcUpdateGain_def]
    have hlog10 : 0 < Real.logb 10 (10 / (2 * Real.pi)) := by
      refine Real.logb_pos (by norm_num) ?_
      rw [one_lt_div (by positivity)]
      linarith [Real.pi_lt_four]
    have hlog_half : Real.log (sSeq 0) < 0 := by
      dsimp only [sSeq]
      exact Real.log_neg (by norm_num) (by norm_num)
    have hsign1 : Real.sign ((ZMod.dft (fun j ↦
        (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) 2).re -
        (ZMod.dft (fun j ↦
        (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) 1).re) = 1 := by
      rw [hX1_1, sub_zero]
      exact Real.sign_of_pos hX1_2_pos
    rw [hsign1, mul_one]
    have hprod_neg : 2 * Real.logb 10 (10 / (2 * Real.pi)) * Real.log (sSeq 0) < 0 := by
      nlinarith
    have hdiff_neg : (ZMod.dft (fun j ↦
        (reconstructTimeWithDC 10 4 S ω C 1 0 X0 j : ℂ)) 2).re -
        (hermitianExpand X0 2).re < 0 := sub_lt_zero.mpr hX1_2_lt
    exact mul_pos_of_neg_of_neg hprod_neg hdiff_neg
  refine ⟨hdc1_pos, fun j ↦ ?_, fun cTrue hcTrue ↦ ?_⟩
  · rw [paperAlgoTime_def, paperAlgoTime_def, reconstructTimeWithDC_sub_eq, paperAlgoDC_zero,
      sub_zero, abs_div, abs_of_pos hdc1_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) + 1)]
    positivity
  · refine ⟨?_, fun n hn ↦ ?_⟩
    · have hspec : (fun j : ZMod 5 ↦ ((ZMod.dft.symm (hermitianExpandWithDC
          cTrue X0) j).re : ℂ)) =
          ZMod.dft.symm (hermitianExpandWithDC cTrue X0) := by
        ext j
        exact Complex.conj_eq_iff_re.mp (by
          rw [Complex.conj_eq_iff_im]
          exact invDFT_hermitianExpandWithDC_im_eq_zero _ X0 j)
      rw [hspec, ZMod.dft.apply_symm_apply]
      simp [hermitianExpandWithDC_zero]
    · have hdc_eq : paperAlgoDC 10 4 S ω C 1 2 sSeq X0 n =
          paperAlgoDC 10 4 S ω C 1 2 sSeq X0 1 := by
        rcases Nat.eq_or_lt_of_le hn with rfl | hgt
        · rfl
        · rw [show n = (n - 1) + 1 by omega]
          exact paperAlgoDC_stabilizes_from_one (by omega : 1 ≤ 2) 10 4 S ω C 1 2 sSeq X0
            (n - 1) (by omega)
      refine ⟨hdc_eq, ?_⟩
      rw [paperAlgoDFT_zero_bin, hdc_eq, Complex.ofReal_re]
      exact hcTrue.symm

/-! ### 5. Section 9, Lemma (`RYM10.tex:698–700`): Omitted `k ≤ n` and `ContinuousOn F` -/

/-- Any `Y ∈ ExponentialSumSpace 1` has the exact single-exponential form `t ↦ Y 0 * exp(-α t)`. -/
private lemma eq_mul_exp_of_mem_exponentialSumSpace_one {Y : ℝ → ℝ}
    (hY : Y ∈ ExponentialSumSpace 1) :
    ∃ α : ℝ, ∀ t : ℝ, Y t = Y 0 * Real.exp (-α * t) := by
  rw [mem_exponentialSumSpace_iff] at hY
  rcases hY with ⟨hC, lam, hlen, hode⟩
  rw [List.length_eq_one_iff] at hlen
  obtain ⟨α, rfl⟩ := hlen
  simp only [applyDiffPoly_cons, applyDiffPoly_nil] at hode
  have hdiff : Differentiable ℝ Y := hC.differentiable (by simp)
  have hprod_deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ Y x * Real.exp (α * x)) 0 t := fun t ↦ by
    have h1 := (hdiff t).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (α * x)) (α * Real.exp (α * t)) t := by
      have h := ((hasDerivAt_id t).const_mul α).exp
      simpa [mul_comm] using h
    have hmul := h1.mul h2
    have hode_t : deriv Y t + α * Y t = 0 := by
      have h := congrFun hode t
      simpa [applyDiffFactor_apply] using h
    convert hmul using 1
    calc (0 : ℝ)
        = (deriv Y t + α * Y t) * Real.exp (α * t) := by rw [hode_t, zero_mul]
      _ = deriv Y t * Real.exp (α * t) + Y t * (α * Real.exp (α * t)) := by ring
  have hdiff_prod : Differentiable ℝ (fun x : ℝ ↦ Y x * Real.exp (α * x)) :=
    hdiff.mul (by fun_prop)
  have hconst : ∀ t : ℝ, Y t * Real.exp (α * t) = Y 0 * Real.exp (α * 0) := fun t ↦
    is_const_of_deriv_eq_zero hdiff_prod (fun x ↦ (hprod_deriv x).deriv) t 0
  refine ⟨α, fun t ↦ ?_⟩
  have ht := hconst t
  rw [mul_zero, Real.exp_zero, mul_one] at ht
  calc Y t = (Y t * Real.exp (α * t)) * Real.exp (-α * t) := by
        rw [mul_assoc, neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Y 0 * Real.exp (-α * t) := by rw [ht]

/-- **Erratum 10a (Sec 9, `RYM10.tex:698–700`)**: omitting `k ≤ n` breaks the backward claim of
Section 9's Lemma: for `n = 1, k = 2`, `Y(t) = 1 + e^t` and `F(t) = Y(t) + cos(3π t)` have `F - Y`
alternating `n + k = 3` times (`4` nodes) on `[0, 1]`, yet `Y ∉ ExponentialSumSpace 1`. -/
theorem erratum_sec9_k_gt_n :
    let Y : ℝ → ℝ := fun t ↦ 1 + Real.exp t
    let F : ℝ → ℝ := fun t ↦ Y t + Real.cos (3 * Real.pi * t)
    ContinuousOn F (Set.Icc 0 1) ∧
      AlternatesAtLeast (1 + 2) (fun t ↦ F t - Y t) 0 1 ∧
      Y ∉ ExponentialSumSpace 1 := by
  intro Y F
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := Continuous.continuousOn (by continuity)
  have hdiff_eq : (fun t ↦ F t - Y t) = fun t ↦ Real.cos (3 * Real.pi * t) := by
    ext t; simp only [F]; ring
  have hnorm_eq : uniformIntervalNorm (fun t ↦ F t - Y t) 0 1 = 1 := by
    rw [hdiff_eq]
    refine le_antisymm ?_ ?_
    · exact uniformIntervalNorm_le zero_le_one fun t _ ↦ Real.abs_cos_le_one (3 * Real.pi * t)
    · have h0 := abs_le_uniformIntervalNorm
        (Continuous.continuousOn (by continuity : Continuous (fun t ↦ Real.cos (3 * Real.pi * t))))
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      simpa using h0
  have halt : AlternatesAtLeast (1 + 2) (fun t ↦ F t - Y t) 0 1 := by
    rw [alternatesAtLeast_iff, hnorm_eq]
    refine ⟨fun j : Fin 4 ↦ (j.1 : ℝ) / 3, 1, Or.inl rfl, ?_, ?_, ?_⟩
    · intro i j hij
      have h : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
      linarith
    · intro j; fin_cases j <;> norm_num
    · intro j
      have hval : F ((j.1 : ℝ) / 3) - Y ((j.1 : ℝ) / 3) =
          Real.cos (3 * Real.pi * ((j.1 : ℝ) / 3)) := congrFun hdiff_eq _
      rw [hval]
      fin_cases j
      · change 1 * (-1 : ℝ) ^ (0 : ℕ) * Real.cos (3 * Real.pi * ((0 : ℕ) / 3)) = 1
        simp
      · change 1 * (-1 : ℝ) ^ (1 : ℕ) * Real.cos (3 * Real.pi * ((1 : ℕ) / 3)) = 1
        rw [pow_one, show 3 * Real.pi * ((1 : ℕ) / 3) = Real.pi by norm_num; ring, Real.cos_pi]
        norm_num
      · change 1 * (-1 : ℝ) ^ (2 : ℕ) * Real.cos (3 * Real.pi * ((2 : ℕ) / 3)) = 1
        rw [show 3 * Real.pi * ((2 : ℕ) / 3) = 2 * Real.pi by norm_num; ring, Real.cos_two_pi]
        norm_num
      · change 1 * (-1 : ℝ) ^ (3 : ℕ) * Real.cos (3 * Real.pi * ((3 : ℕ) / 3)) = 1
        rw [show 3 * Real.pi * ((3 : ℕ) / 3) = Real.pi + 2 * Real.pi by norm_num; ring,
          Real.cos_add_two_pi, Real.cos_pi]
        norm_num
  have hnot_mem : Y ∉ ExponentialSumSpace 1 := by
    intro hmem
    obtain ⟨α, hα⟩ := eq_mul_exp_of_mem_exponentialSumSpace_one hmem
    have h0 : Y 0 = 2 := by simp only [Y, Real.exp_zero]; norm_num
    have h1 := hα 1
    have h2 := hα 2
    rw [h0] at h1 h2
    have hsq : (1 + Real.exp 1) ^ 2 = 2 * (1 + Real.exp 2) := by
      have hy1 : Y 1 = 1 + Real.exp 1 := rfl
      have hy2 : Y 2 = 1 + Real.exp 2 := rfl
      have hexp2 : Real.exp (-α * 2) = (Real.exp (-α * 1)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [← hy1, ← hy2, h1, h2, hexp2]
      ring
    have hexp_sq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp_sq] at hsq
    have hsq0 : (Real.exp 1 - 1) ^ 2 = 0 := by linarith
    have he1 : Real.exp 1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hgt := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  exact ⟨hF_cont, halt, hnot_mem⟩

/-- **Erratum 10b (Sec 9, `RYM10.tex:698–700`)**: omitting `ContinuousOn F (Set.Icc 0 b)` breaks
the forward claim of Section 9's Lemma: for `n = 1, k = 1, b = 1`, `Y = 1`, and `F(0) = F(1) = 2`,
`F(t) = t` on `(0, 1/2]`, `F(t) = 1 - t` on `(1/2, 1)`, `Y` is the unique best uniform
approximation to `F` on `[0, 1]` in `V_1(ℝ)`, yet `F - Y` does not alternate `n + k = 2` times. -/
theorem erratum_sec9_discontinuous :
    let F : ℝ → ℝ := fun t ↦ if t = 0 ∨ t = 1 then 2 else if t ≤ 1 / 2 then t else 1 - t
    let Y : ℝ → ℝ := fun _ ↦ 1
    IsUniqueBestUniformApprox (ExponentialSumSpace 1) F Y 0 1 ∧
      ¬ AlternatesAtLeast (1 + 1) (fun t ↦ F t - Y t) 0 1 := by
  intro F Y
  have hF_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t - Y t| ≤ 1 ∧ |F t| ≤ 2 := fun t ht ↦ by
    dsimp only [F, Y]
    split_ifs with h01 hle
    · norm_num
    · constructor <;> rw [abs_le] <;> constructor <;> linarith [ht.1]
    · constructor <;> rw [abs_le] <;> constructor <;> linarith [ht.2]
  have hFY_norm : uniformIntervalNorm (fun t ↦ F t - Y t) 0 1 = 1 := by
    refine le_antisymm (uniformIntervalNorm_le zero_le_one fun t ht ↦ (hF_bd t ht).1) ?_
    rw [uniformIntervalNorm_def]
    have hbdd : BddAbove ((fun t ↦ |F t - Y t|) '' Set.Icc 0 1) :=
      ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hF_bd t ht).1⟩
    have hval0 : |F 0 - Y 0| = 1 := by dsimp only [F, Y]; norm_num
    have hmem0 : |F 0 - Y 0| ∈ (fun t ↦ |F t - Y t|) '' Set.Icc 0 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hle := le_csSup hbdd hmem0
    linarith
  have hunique : ∀ Z ∈ ExponentialSumSpace 1,
      uniformIntervalNorm (fun t ↦ F t - Z t) 0 1 ≤ 1 → Z = Y := by
    intro Z hZ hZ_le
    obtain ⟨α, hα⟩ := eq_mul_exp_of_mem_exponentialSumSpace_one hZ
    have hZ_cont : Continuous Z := by
      have hfun : Z = fun t ↦ Z 0 * Real.exp (-α * t) := funext hα
      rw [hfun]; fun_prop
    obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hZ_cont.norm.continuousOn
    have hbdd : BddAbove ((fun t ↦ |F t - Z t|) '' Set.Icc 0 1) := by
      refine ⟨2 + |Z tM|, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      calc |F t - Z t| ≤ |F t| + |Z t| := abs_sub _ _
        _ ≤ 2 + |Z tM| := add_le_add (hF_bd t ht).2 (htM ht)
    have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t - Z t| ≤ 1 := fun t ht ↦
      (le_csSup hbdd ⟨t, ht, rfl⟩).trans (by simpa [uniformIntervalNorm_def] using hZ_le)
    have h0_ge : 1 ≤ Z 0 := by
      have h := (abs_le.mp (hpt_le 0 ⟨le_rfl, zero_le_one⟩)).2
      have hF0 : F 0 = 2 := by
        dsimp only [F]; exact ite_eq_left (Or.inl rfl)
      rw [hF0] at h; linarith
    have h1_ge : 1 ≤ Z 1 := by
      have h := (abs_le.mp (hpt_le 1 ⟨zero_le_one, le_rfl⟩)).2
      have hF1 : F 1 = 2 := by
        dsimp only [F]; exact ite_eq_left (Or.inr rfl)
      rw [hF1] at h; linarith
    have h0_eq : Z 0 = 1 := by
      by_contra hne
      have hgt : 1 < Z 0 := lt_of_le_of_ne h0_ge (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hZ_cont.continuousAt
        ((Z 0 - 1) / 2) (by linarith)
      let t₀ : ℝ := min (1 / 2) (min ((Z 0 - 1) / 4) (δ / 2))
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
      have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, by linarith⟩
      have hZt₀ := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
                          exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
                            (by linarith))
      rw [Real.dist_eq, abs_lt] at hZt₀
      have hFt₀ : F t₀ = t₀ := by
        have hne0 : t₀ ≠ 0 := ht₀_pos.ne'
        have hne1 : t₀ ≠ 1 := by linarith
        simp only [F, hne0, hne1, or_self, ↓reduceIte, ht₀_le]
      have hbound := (abs_le.mp (hpt_le t₀ ht₀_mem)).1
      have ht₀_quarter : t₀ ≤ (Z 0 - 1) / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have h1_eq : Z 1 = 1 := by
      by_contra hne
      have hgt : 1 < Z 1 := lt_of_le_of_ne h1_ge (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hZ_cont.continuousAt
        ((Z 1 - 1) / 2) (by linarith)
      let ε₀ : ℝ := min (1 / 4) (min ((Z 1 - 1) / 4) (δ / 2))
      have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
      let t₁ : ℝ := 1 - ε₀
      have hε₀_quarter : ε₀ ≤ 1 / 4 := min_le_left _ _
      have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hZt₁ := hδ (by rw [Real.dist_eq, show t₁ - 1 = -ε₀ by ring, abs_neg,
                            abs_of_pos hε₀_pos]
                          exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
                            (by linarith))
      rw [Real.dist_eq, abs_lt] at hZt₁
      have hFt₁ : F t₁ = ε₀ := by
        have hne0 : t₁ ≠ 0 := by linarith
        have hne1 : t₁ ≠ 1 := by linarith
        have hnotle : ¬ t₁ ≤ 1 / 2 := by linarith
        simp only [F, hne0, hne1, or_self, ↓reduceIte, hnotle]
        ring
      have hbound := (abs_le.mp (hpt_le t₁ ht₁_mem)).1
      have hε₀_lin : ε₀ ≤ (Z 1 - 1) / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hα0 : α = 0 := by
      have h1 := hα 1
      rw [h0_eq, h1_eq, one_mul, mul_one, eq_comm, Real.exp_eq_one_iff] at h1
      linarith
    ext t
    rw [hα t, h0_eq, hα0, neg_zero, zero_mul, Real.exp_zero, mul_one]
  have hY_mem : Y ∈ ExponentialSumSpace 1 := by
    have hY_eq : Y = fun t ↦ ∑ _i : Fin 1, (1 : ℝ) * Real.exp ((0 : ℝ) * t) := by
      ext t; simp [Y]
    rw [hY_eq]
    exact mem_exponentialSumSpace_of_sum_exp le_rfl _ _
  have hbest : IsBestUniformApprox (ExponentialSumSpace 1) F Y 0 1 := by
    refine ⟨hY_mem, fun Z hZ ↦ ?_⟩
    rw [hFY_norm]
    by_contra hlt
    push Not at hlt
    have heq := hunique Z hZ hlt.le
    rw [heq, hFY_norm] at hlt
    exact lt_irrefl 1 hlt
  have huniq_best : IsUniqueBestUniformApprox (ExponentialSumSpace 1) F Y 0 1 := by
    refine ⟨hbest, fun Z hZ hle t _ ↦ ?_⟩
    rw [hFY_norm] at hle
    exact congrFun (hunique Z hZ hle) t
  refine ⟨huniq_best, fun halt ↦ ?_⟩
  rw [alternatesAtLeast_iff, hFY_norm] at halt
  obtain ⟨t, σ, hσ, hmono, hmem, halt_eq⟩ := halt
  have h1 := halt_eq ⟨1, by omega⟩
  have h01 : t 0 < t 1 := hmono (by decide : (0 : Fin 3) < 1)
  have h12 : t 1 < t 2 := hmono (by decide : (1 : Fin 3) < 2)
  have ht1_pos : 0 < t 1 := lt_of_le_of_lt (hmem 0).1 h01
  have ht1_lt1 : t 1 < 1 := lt_of_lt_of_le h12 (hmem 2).2
  have hlt1 : |F (t 1) - Y (t 1)| < 1 := by
    dsimp only [F, Y]
    have hne0 : t 1 ≠ 0 := ht1_pos.ne'
    have hne1 : t 1 ≠ 1 := ht1_lt1.ne
    simp only [hne0, hne1, or_self, ↓reduceIte]
    split_ifs with hle
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have habs : |σ * ((-1 : ℝ) ^ (1 : ℕ)) * (F (t 1) - Y (t 1))| = 1 := by
    have h1' : σ * ((-1 : ℝ) ^ (1 : ℕ)) * (F (t 1) - Y (t 1)) = 1 := h1
    rw [h1', abs_one]
  rcases hσ with rfl | rfl <;> simp only [pow_one, mul_neg_one, one_mul, neg_one_mul, abs_neg,
    neg_neg] at habs <;> linarith

/-! ### 6. Section 7, Eqs. (28)–(29): First-Iteration Matrix `[Ψ_{ij}^1]` Defects -/

/-- Literal `n_s × (2N + 1)` matrix `[Ψ_{ij}^1]` from Eq. (29) (`RYM10.tex:435–446`), indexed on
`0..n_s-1` and `0..2N` (`1..n_s` and `1..2N+1` in 1-based source notation):
only columns `0` (`ω_0` / source `ω_1`) and `1` (`ω_{N-1}` / source `ω_N`) are populated; columns
`2..2N` vanish identically; exponentials carry `+s_i ω` (positive sign) instead of `e^{-s_i ω}`,
with row `1` (source row `2`) printed with `s_0` (`s_1` in source) inside `exp(...)`. -/
def eq29PsiMatrix {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) : Matrix (Fin n_s) (Fin (2 * N + 1)) ℂ :=
  Matrix.of fun i j ↦
    let μ_i : ℝ := paulMu dω N m (S i)
    let s_exp : ℝ := if i.1 = 1 then S ⟨0, Nat.zero_lt_of_lt i.isLt⟩ else S i
    if j.1 = 0 then
      ((μ_i * (S i * ω 1) ^ m * Real.exp (s_exp * ω 1) : ℝ) : ℂ)
    else if j.1 = 1 then
      let kN : ZMod (2 * N + 1) := (N : ZMod (2 * N + 1))
      ((μ_i * (S i * ω kN) ^ m * Real.exp (s_exp * ω kN) : ℝ) : ℂ)
    else 0

theorem eq29PsiMatrix_def {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) :
    eq29PsiMatrix dω m S ω = Matrix.of fun i j ↦
      let μ_i : ℝ := paulMu dω N m (S i)
      let s_exp : ℝ := if i.1 = 1 then S ⟨0, Nat.zero_lt_of_lt i.isLt⟩ else S i
      if j.1 = 0 then
        ((μ_i * (S i * ω 1) ^ m * Real.exp (s_exp * ω 1) : ℝ) : ℂ)
      else if j.1 = 1 then
        let kN : ZMod (2 * N + 1) := (N : ZMod (2 * N + 1))
        ((μ_i * (S i * ω kN) ^ m * Real.exp (s_exp * ω kN) : ℝ) : ℂ)
      else 0 := by rfl

/-- **Erratum 11 (Sec 7, Eqs. (28)–(29), `RYM10.tex:417–447`)**: on concrete discrete inputs
(`N = 3`, `n_s = 2`, `S = ![1, 2]`, `ω j = freqGrid 1 j.val`, `X0 = ![0, 1, 0]`, `m = 4`):
1. Columns `j ≥ 2` of `eq29PsiMatrix` vanish identically while `X0` is supported on bin `ω_2`
   (Hermitian index `2 ∈ {2..2N}`), so `Matrix.mulVec eq29PsiMatrix Xhat = 0` whereas
   `cwtSum ... Xhat 0 > 0` (matching repaired first iteration `paperAlgoTime ... 0`).
2. Entries in columns `0..1` use positive exponentials `Real.exp (+s * ω)` strictly exceeding `1`
   (growing exponentially, contrary to Eq. (36)'s decaying `Real.exp (-s * ω) < 1`), and row `1`
   uses `S 0` rather than `S 1` in `exp(s_exp * ω_1)`.
3. Output dimension of `Matrix.mulVec eq29PsiMatrix` is `n_s` (`18 ≠ 2 * 1000 + 1` in Section 7's
   benchmark), mismatched with `(2N + 1)`-point `ZMod.dft.symm` (`iFFT`) in Eq. (28). -/
theorem erratum_eq28_29_psiMatrix :
    let S : Fin 2 → ℝ := ![1, 2]
    let ω : ZMod (2 * 3 + 1) → ℝ := fun j ↦ freqGrid 1 j.val
    let Ψ : Matrix (Fin 2) (Fin (2 * 3 + 1)) ℂ := eq29PsiMatrix 1 4 S ω
    let X0 : Fin 3 → ℂ := ![0, 1, 0]
    let Xvec : Fin (2 * 3 + 1) → ℂ := fun j ↦ hermitianExpand X0 (j.1 : ZMod (2 * 3 + 1))
    (∀ i : Fin 2, ∀ j : Fin (2 * 3 + 1), 2 ≤ j.1 → Ψ i j = 0) ∧
      (∀ i : Fin 2, Matrix.mulVec Ψ Xvec i = 0) ∧
      0 < cwtSum 1 3 4 S ω (hermitianExpand X0) 0 ∧
      1 < Real.exp (S 0 * ω 1) ∧
      (paulWaveletFilter 1 3 4 (S 0) ω 1).re < (Ψ 0 0).re ∧
      (Ψ 1 0).re ≠ (paulMu 1 3 4 (S 1) * (S 1 * ω 1) ^ 4 * Real.exp (S 1 * ω 1)) ∧
      (18 : ℕ) ≠ 2 * 1000 + 1 := by
  intro S ω Ψ X0 Xvec
  have hcols : ∀ i : Fin 2, ∀ j : Fin (2 * 3 + 1), 2 ≤ j.1 → Ψ i j = 0 := by
    intro i j hj
    have hj0 : j.1 ≠ 0 := by omega
    have hj1 : j.1 ≠ 1 := by omega
    simp only [Ψ, eq29PsiMatrix_def, Matrix.of_apply, hj0, hj1, ↓reduceIte]
  have hXvec0 : Xvec 0 = 0 := by
    dsimp only [Xvec]
    change hermitianExpand X0 0 = 0
    simp
  have hXvec1 : Xvec 1 = 0 := by
    dsimp only [Xvec]
    have h1 : ((1 : Fin 7).1 : ZMod 7) = 1 := rfl
    rw [h1, hermitianExpand_def, hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
    have hv1 : (1 : ZMod 7).val = 1 := by decide
    simp [X0, hv1]
  have hmul : ∀ i : Fin 2, Matrix.mulVec Ψ Xvec i = 0 := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
    have h2 : Ψ i 2 = 0 := hcols i 2 (by decide)
    have h3 : Ψ i 3 = 0 := hcols i 3 (by decide)
    have h4 : Ψ i 4 = 0 := hcols i 4 (by decide)
    have h5 : Ψ i 5 = 0 := hcols i 5 (by decide)
    have h6 : Ψ i 6 = 0 := hcols i 6 (by decide)
    simp only [hXvec0, hXvec1, h2, h3, h4, h5, h6, mul_zero, zero_mul, add_zero]
  have hrow_pos : ∀ k : Fin 2, 0 < cwtRow 1 3 4 (S k) ω (hermitianExpand X0) 0 := by
    intro k
    have hs_pos : 0 < S k := by fin_cases k <;> norm_num [S]
    rw [cwtRow_def, ZMod.invDFT_apply]
    have hfun : ∀ i : ZMod 7, paulWaveletFilter 1 3 4 (S k) ω i * hermitianExpand X0 i =
        if i = (2 : ZMod 7) then paulWaveletFilter 1 3 4 (S k) ω 2 else 0 := by
      intro i
      fin_cases i
      · change paulWaveletFilter 1 3 4 (S k) ω 0 * hermitianExpand X0 0 =
          if (0 : ZMod 7) = 2 then paulWaveletFilter 1 3 4 (S k) ω 2 else 0
        rw [hermitianExpand_def, hermitianExpandWithDC_zero, Complex.ofReal_zero, mul_zero,
          ite_eq_right (by decide : (0 : ZMod 7) ≠ 2)]
      · change paulWaveletFilter 1 3 4 (S k) ω 1 * hermitianExpand X0 1 =
          if (1 : ZMod 7) = 2 then paulWaveletFilter 1 3 4 (S k) ω 2 else 0
        have h1 : hermitianExpand X0 (1 : ZMod 7) = 0 := by
          rw [hermitianExpand_def, hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
          have hv1 : (1 : ZMod 7).val = 1 := by decide
          simp [X0, hv1]
        rw [h1, mul_zero, ite_eq_right (by decide : (1 : ZMod 7) ≠ 2)]
      · change paulWaveletFilter 1 3 4 (S k) ω 2 * hermitianExpand X0 2 =
          if (2 : ZMod 7) = 2 then paulWaveletFilter 1 3 4 (S k) ω 2 else 0
        have h2 : hermitianExpand X0 (2 : ZMod 7) = 1 := by
          rw [hermitianExpand_def, hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
          have hv2 : (2 : ZMod 7).val = 2 := by decide
          simp [X0, hv2]
        rw [h2, mul_one]; rfl
      · change paulWaveletFilter 1 3 4 (S k) ω 3 * hermitianExpand X0 3 =
          if (3 : ZMod 7) = 2 then paulWaveletFilter 1 3 4 (S k) ω 2 else 0
        have h3 : hermitianExpand X0 (3 : ZMod 7) = 0 := by
          rw [hermitianExpand_def, hermitianExpandWithDC_posBin 0 X0 (by decide) (by decide)]
          have hv3 : (3 : ZMod 7).val = 3 := by decide
          simp [X0, hv3]
        rw [h3, mul_zero, ite_eq_right (by decide : (3 : ZMod 7) ≠ 2)]
      · change paulWaveletFilter 1 3 4 (S k) ω 4 * hermitianExpand X0 4 =
          if (4 : ZMod 7) = 2 then paulWaveletFilter 1 3 4 (S k) ω 2 else 0
        have h4 : paulWaveletFilter 1 3 4 (S k) ω (4 : ZMod 7) = 0 :=
          paulWaveletFilter_negBin 1 3 4 (S k) ω (by decide)
        rw [h4, zero_mul, ite_eq_right (by decide : (4 : ZMod 7) ≠ 2)]
      · change paulWaveletFilter 1 3 4 (S k) ω 5 * hermitianExpand X0 5 =
          if (5 : ZMod 7) = 2 then paulWaveletFilter 1 3 4 (S k) ω 2 else 0
        have h5 : paulWaveletFilter 1 3 4 (S k) ω (5 : ZMod 7) = 0 :=
          paulWaveletFilter_negBin 1 3 4 (S k) ω (by decide)
        rw [h5, zero_mul, ite_eq_right (by decide : (5 : ZMod 7) ≠ 2)]
      · change paulWaveletFilter 1 3 4 (S k) ω 6 * hermitianExpand X0 6 =
          if (6 : ZMod 7) = 2 then paulWaveletFilter 1 3 4 (S k) ω 2 else 0
        have h6 : paulWaveletFilter 1 3 4 (S k) ω (6 : ZMod 7) = 0 :=
          paulWaveletFilter_negBin 1 3 4 (S k) ω (by decide)
        rw [h6, zero_mul, ite_eq_right (by decide : (6 : ZMod 7) ≠ 2)]
    simp_rw [hfun]
    have hsum : (∑ j : ZMod 7, ZMod.stdAddChar (j * 0) •
        (if j = (2 : ZMod 7) then paulWaveletFilter 1 3 4 (S k) ω 2 else 0)) =
        paulWaveletFilter 1 3 4 (S k) ω 2 := by
      rw [Finset.sum_eq_single (2 : ZMod 7)]
      · simp [AddChar.map_zero_eq_one]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, smul_eq_mul, show (((7 : ℕ) : ℂ)⁻¹) = (((7 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul]
    have hpos : 0 < (paulWaveletFilter 1 3 4 (S k) ω 2).re :=
      paulWaveletFilter_posBin_re_pos one_pos 3 (by omega : 1 ≤ 4) hs_pos (by decide)
        (by decide) (freqGrid_pos one_pos (by decide : 1 ≤ (2 : ZMod 7).val))
    positivity
  have hcwt_pos : 0 < cwtSum 1 3 4 S ω (hermitianExpand X0) 0 := by
    rw [cwtSum_def]
    refine Finset.sum_pos (fun k _ ↦ div_pos (hrow_pos k) (Real.sqrt_pos.mpr ?_))
      Finset.univ_nonempty
    fin_cases k <;> norm_num [S]
  have hS0 : S 0 = 1 := rfl
  have hS1 : S 1 = 2 := rfl
  have hω1 : ω 1 = 1 := by
    have hv1 : (1 : ZMod 7).val = 1 := by decide
    simp only [ω, freqGrid_def, hv1, Nat.cast_one, mul_one]
  have hexp_gt : 1 < Real.exp (S 0 * ω 1) := by
    rw [hS0, hω1, mul_one]; exact Real.one_lt_exp_iff.mpr one_pos
  have hΨ_gt_wft : (paulWaveletFilter 1 3 4 (S 0) ω 1).re < (Ψ 0 0).re := by
    have h00 : (Ψ 0 0).re =
        paulMu 1 3 4 (S 0) * (S 0 * ω 1) ^ 4 * Real.exp (S 0 * ω 1) := by
      have h01 : ((0 : Fin 2) : ℕ) ≠ 1 := by decide
      have h00' : ((0 : Fin 7) : ℕ) = 0 := rfl
      simp only [Ψ, eq29PsiMatrix_def, Matrix.of_apply, h01, h00', ↓reduceIte, Complex.ofReal_re]
    have hw : (paulWaveletFilter 1 3 4 (S 0) ω 1).re =
        paulMu 1 3 4 (S 0) * (S 0 * ω 1) ^ 4 * Real.exp (-(S 0 * ω 1)) := by
      have hcond : 1 ≤ (1 : ZMod 7).val ∧ (1 : ZMod 7).val ≤ 3 := by decide
      simp only [paulWaveletFilter_def, hcond, and_self, ↓reduceIte, Complex.ofReal_re]
    rw [h00, hw]
    have hpref : 0 < paulMu 1 3 4 (S 0) * (S 0 * ω 1) ^ 4 := by
      rw [hS0, hω1]
      exact mul_pos (paulMu_pos one_pos 3 (by omega) one_pos) (by norm_num)
    refine mul_lt_mul_of_pos_left ?_ hpref
    exact Real.exp_lt_exp.mpr (by rw [hS0, hω1]; norm_num)
  have hrow1_ne : (Ψ 1 0).re ≠ paulMu 1 3 4 (S 1) * (S 1 * ω 1) ^ 4 * Real.exp (S 1 * ω 1) := by
    have h10 : (Ψ 1 0).re =
        paulMu 1 3 4 (S 1) * (S 1 * ω 1) ^ 4 * Real.exp (S 0 * ω 1) := by
      have h11 : ((1 : Fin 2) : ℕ) = 1 := rfl
      have h00' : ((0 : Fin 7) : ℕ) = 0 := rfl
      simp only [Ψ, eq29PsiMatrix_def, Matrix.of_apply, h11, h00', ↓reduceIte, Complex.ofReal_re]
      rfl
    rw [h10]
    have hpref : 0 < paulMu 1 3 4 (S 1) * (S 1 * ω 1) ^ 4 := by
      rw [hS1, hω1]
      exact mul_pos (paulMu_pos one_pos 3 (by omega) (by norm_num)) (by norm_num)
    intro heq
    have hexp_eq := mul_left_cancel₀ hpref.ne' heq
    have harg : S 0 * ω 1 = S 1 * ω 1 := Real.exp_injective hexp_eq
    rw [hS0, hS1, hω1] at harg
    norm_num at harg
  exact ⟨hcols, hmul, hcwt_pos, hexp_gt, hΨ_gt_wft, hrow1_ne, by omega⟩

/-! ### 7. Section 10, Eq. (56): Missing `1 / n` Factor in Sigma Notation -/

/-- **Erratum 12 (Sec 10, Eq. (56), `RYM10.tex:706–710`)**: literal Eq. (56) writes
`∑_{n=1}^{10} t^n e^{-n|t|}` on the LHS without `1 / n`, disagreeing with the expanded RHS
`t e^{-|t|} + (1/2) t^2 e^{-2|t|} + ⋯ + (1/10) t^{10} e^{-10|t|}` (`benchmarkSignal`).
Evaluated at `t = 1`, `benchmarkSignal 1` is strictly less than `∑ n, 1^(n+1) e^{-(n+1)}`. -/
theorem erratum_eq56_sum_missing_inv_n :
    let lhsSum (t : ℝ) : ℝ :=
      ∑ n : Fin 10, t ^ ((n : ℕ) + 1) * Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))
    benchmarkSignal 1 < lhsSum 1 ∧ benchmarkSignal 1 ≠ lhsSum 1 := by
  intro lhsSum
  have hlt : benchmarkSignal 1 < lhsSum 1 := by
    rw [benchmarkSignal_def]
    refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
    · have hinv : (((n : ℕ) + 1 : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n.1)
      have hexp : 0 < Real.exp (-(((n : ℕ) + 1 : ℝ) * |(1 : ℝ)|)) := Real.exp_pos _
      simpa only [one_pow, mul_one, one_mul] using
        mul_le_mul_of_nonneg_right hinv hexp.le
    · have hfin1 : ((⟨1, by decide⟩ : Fin 10) : ℕ) = 1 := rfl
      have hinv : ((2 : ℝ)⁻¹) < 1 := by norm_num
      have hexp : 0 < Real.exp (-((2 : ℝ) * |(1 : ℝ)|)) := Real.exp_pos _
      simpa only [hfin1, Nat.cast_one, one_add_one_eq_two, one_pow, mul_one, one_mul] using
        mul_lt_mul_of_pos_right hinv hexp
  exact ⟨hlt, hlt.ne⟩

end Papers.arxiv_2412_09633
