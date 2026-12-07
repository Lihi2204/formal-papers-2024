module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v3),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.TrigonometricInterpolation
public import Papers.arxiv_2410_22720.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exponentially Weighted Wiener Algebras and Space-Time Fourier Series

Exponentially weighted `ℓ¹_σ(ℤ^d)` Banach-algebra structure under discrete `ℤ^d` convolution,
termwise action of the covariant APFC operator `ς_k = Δ + 2 i k · ∇` on absolutely convergent
plane-wave expansions, and Osgood-type joint space-time real-analyticity criteria for Fourier
series with holomorphic complex-time mode trajectories under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_22720.freqL1Norm`, `WienerSummable`, `wienerNorm`: `ℓ¹` frequency norm on
  `ℤ^d` and exponentially weighted `ℓ¹_σ(ℤ^d)` summability and norm.
- `Papers.arxiv_2410_22720.modeDelta`, `modeConv`, `wienerNorm_modeConv_le`, `conjNegMode`:
  discrete unit, `ℤ^d` convolution, Banach-algebra submultiplicativity, and conjugate-negated mode
  involution.
- `Papers.arxiv_2410_22720.fourierEval`, `apfcSigmaSymbol`, `apfcSigmaOp_fourierEval`,
  `apfcSigmaOp_iter_two_fourierEval`: plane-wave Fourier evaluation, Cauchy product identity, and
  termwise evaluation of `ς_k` and `ς_k²`.
- `Papers.arxiv_2410_22720.analyticOnNhd_spacetime_fourierEval`, `analyticOnNhd_fourierEval`:
  joint space-time and spatial real analyticity (`AnalyticOnNhd ℝ`) from complex-time
  holomorphicity and uniform `ℓ¹_σ(ℤ^d)` mode bounds.

## Source correspondence

- `sec:APFC Model` and `thm:analytic` (`template.tex`, lines 234-274): Fourier multiplier symbol
  of `ς_j = Δ + 2i k_j · ∇` and exponentially weighted Fourier analyticity infrastructure.
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian
open NumericalAnalysis

/-! ### Section 1: Frequency `ℓ¹`-Norm and Exponentially Weighted `ℓ¹_σ(ℤ^d)` -/

/-- Frequency `ℓ¹`-norm `|m|_1 = ∑ i, |m_i|` of an integer wavevector `m : Fin d → ℤ`. -/
noncomputable def freqL1Norm {d : ℕ} (m : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, |(m i : ℝ)|

theorem freqL1Norm_def {d : ℕ} (m : Fin d → ℤ) :
    freqL1Norm m = ∑ i : Fin d, |(m i : ℝ)| := by
  rfl

@[simp]
theorem freqL1Norm_zero {d : ℕ} : freqL1Norm (0 : Fin d → ℤ) = 0 := by
  simp [freqL1Norm]

@[simp]
theorem freqL1Norm_neg {d : ℕ} (m : Fin d → ℤ) : freqL1Norm (-m) = freqL1Norm m := by
  simp [freqL1Norm]

theorem freqL1Norm_nonneg {d : ℕ} (m : Fin d → ℤ) : 0 ≤ freqL1Norm m :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem freqL1Norm_add_le {d : ℕ} (m n : Fin d → ℤ) :
    freqL1Norm (m + n) ≤ freqL1Norm m + freqL1Norm n := by
  rw [freqL1Norm, freqL1Norm, freqL1Norm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Pi.add_apply, Int.cast_add] using abs_add_le (m i : ℝ) (n i : ℝ)

theorem freqL1Norm_sub_le {d : ℕ} (m n : Fin d → ℤ) :
    freqL1Norm (m - n) ≤ freqL1Norm m + freqL1Norm n := by
  simpa [sub_eq_add_neg] using freqL1Norm_add_le m (-n)

theorem freqL1Norm_le_add_sub {d : ℕ} (m n : Fin d → ℤ) :
    freqL1Norm m ≤ freqL1Norm n + freqL1Norm (m - n) := by
  have h : n + (m - n) = m := add_sub_cancel n m
  simpa [h] using freqL1Norm_add_le n (m - n)

/-- Exponentially weighted Wiener summability `∑' m, exp(σ |m|_1) ‖c_m‖ < ∞`. -/
def WienerSummable {d : ℕ} (σ : ℝ) (c : (Fin d → ℤ) → ℂ) : Prop :=
  Summable (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * ‖c m‖)

theorem wienerSummable_def {d : ℕ} (σ : ℝ) (c : (Fin d → ℤ) → ℂ) :
    WienerSummable σ c = Summable (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * ‖c m‖) := by
  rfl

@[simp]
theorem wienerSummable_iff {d : ℕ} {σ : ℝ} {c : (Fin d → ℤ) → ℂ} :
    WienerSummable σ c ↔ Summable (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * ‖c m‖) := by
  rfl

/-- Exponentially weighted Wiener norm `‖c‖_{ℓ¹_σ} = ∑' m, exp(σ |m|_1) ‖c_m‖`. -/
noncomputable def wienerNorm {d : ℕ} (σ : ℝ) (c : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' m : Fin d → ℤ, Real.exp (σ * freqL1Norm m) * ‖c m‖

theorem wienerNorm_def {d : ℕ} (σ : ℝ) (c : (Fin d → ℤ) → ℂ) :
    wienerNorm σ c = ∑' m : Fin d → ℤ, Real.exp (σ * freqL1Norm m) * ‖c m‖ := by
  rfl

theorem wienerNorm_nonneg {d : ℕ} (σ : ℝ) (c : (Fin d → ℤ) → ℂ) : 0 ≤ wienerNorm σ c :=
  tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

theorem wienerSummable_zero {d : ℕ} (σ : ℝ) : WienerSummable σ (0 : (Fin d → ℤ) → ℂ) := by
  simp [WienerSummable]

@[simp]
theorem wienerNorm_zero {d : ℕ} (σ : ℝ) : wienerNorm σ (0 : (Fin d → ℤ) → ℂ) = 0 := by
  simp [wienerNorm]

theorem WienerSummable.mono {d : ℕ} {σ₁ σ₂ : ℝ} {c : (Fin d → ℤ) → ℂ}
    (hσ : σ₁ ≤ σ₂) (hc : WienerSummable σ₂ c) : WienerSummable σ₁ c := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun m ↦ ?_) hc
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ (freqL1Norm_nonneg m))) (norm_nonneg _)

theorem wienerNorm_mono {d : ℕ} {σ₁ σ₂ : ℝ} {c : (Fin d → ℤ) → ℂ}
    (hσ : σ₁ ≤ σ₂) (hc : WienerSummable σ₂ c) : wienerNorm σ₁ c ≤ wienerNorm σ₂ c := by
  refine (hc.mono hσ).tsum_le_tsum (fun m ↦ ?_) hc
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ (freqL1Norm_nonneg m))) (norm_nonneg _)

theorem WienerSummable.summable_norm {d : ℕ} {σ : ℝ} {c : (Fin d → ℤ) → ℂ}
    (hσ : 0 ≤ σ) (hc : WienerSummable σ c) : Summable (fun m : Fin d → ℤ ↦ ‖c m‖) := by
  have h0 := hc.mono hσ
  simpa [WienerSummable] using h0

theorem WienerSummable.summable {d : ℕ} {σ : ℝ} {c : (Fin d → ℤ) → ℂ}
    (hσ : 0 ≤ σ) (hc : WienerSummable σ c) : Summable c :=
  Summable.of_norm (hc.summable_norm hσ)

theorem norm_le_wienerNorm {d : ℕ} {σ : ℝ} {c : (Fin d → ℤ) → ℂ}
    (hσ : 0 ≤ σ) (hc : WienerSummable σ c) (m : Fin d → ℤ) : ‖c m‖ ≤ wienerNorm σ c := by
  have h1 : 1 ≤ Real.exp (σ * freqL1Norm m) :=
    Real.one_le_exp (mul_nonneg hσ (freqL1Norm_nonneg m))
  calc
    ‖c m‖ ≤ Real.exp (σ * freqL1Norm m) * ‖c m‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    _ ≤ wienerNorm σ c :=
      hc.le_tsum m fun k _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

theorem WienerSummable.add {d : ℕ} {σ : ℝ} {a b : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb : WienerSummable σ b) : WienerSummable σ (a + b) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun m ↦ ?_) (Summable.add ha hb)
  calc
    Real.exp (σ * freqL1Norm m) * ‖a m + b m‖
      ≤ Real.exp (σ * freqL1Norm m) * (‖a m‖ + ‖b m‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
    _ = Real.exp (σ * freqL1Norm m) * ‖a m‖ + Real.exp (σ * freqL1Norm m) * ‖b m‖ := by ring

theorem wienerNorm_add_le {d : ℕ} {σ : ℝ} {a b : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb : WienerSummable σ b) :
    wienerNorm σ (a + b) ≤ wienerNorm σ a + wienerNorm σ b := by
  simp only [wienerNorm, ← Summable.tsum_add ha hb]
  refine (ha.add hb).tsum_le_tsum (fun m ↦ ?_) (Summable.add ha hb)
  calc
    Real.exp (σ * freqL1Norm m) * ‖a m + b m‖
      ≤ Real.exp (σ * freqL1Norm m) * (‖a m‖ + ‖b m‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
    _ = Real.exp (σ * freqL1Norm m) * ‖a m‖ + Real.exp (σ * freqL1Norm m) * ‖b m‖ := by ring

theorem WienerSummable.neg {d : ℕ} {σ : ℝ} {a : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) : WienerSummable σ (-a) := by
  simpa [WienerSummable] using ha

theorem WienerSummable.sub {d : ℕ} {σ : ℝ} {a b : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb : WienerSummable σ b) : WienerSummable σ (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem WienerSummable.const_mul {d : ℕ} {σ : ℝ} (z : ℂ) {a : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) : WienerSummable σ (fun m ↦ z * a m) := by
  have h : (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * ‖z * a m‖) =
      fun m ↦ ‖z‖ * (Real.exp (σ * freqL1Norm m) * ‖a m‖) := by
    ext m; rw [norm_mul]; ring
  rw [WienerSummable, h]
  exact Summable.mul_left ‖z‖ ha

theorem wienerNorm_const_mul {d : ℕ} (σ : ℝ) (z : ℂ) (a : (Fin d → ℤ) → ℂ) :
    wienerNorm σ (fun m ↦ z * a m) = ‖z‖ * wienerNorm σ a := by
  simp only [wienerNorm, norm_mul]
  have h : (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * (‖z‖ * ‖a m‖)) =
      fun m ↦ ‖z‖ * (Real.exp (σ * freqL1Norm m) * ‖a m‖) := by
    ext m; ring
  rw [h, tsum_mul_left]

private lemma summable_exp_neg_abs_int {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℤ ↦ Real.exp (-δ * |(k : ℝ)|)) := by
  have hr0 : 0 ≤ Real.exp (-δ) := Real.exp_nonneg _
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-δ * (n : ℝ))) := by
    have hpow : (fun n : ℕ ↦ Real.exp (-δ * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-δ)) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; ring_nf
    rw [hpow]
    exact summable_geometric_of_lt_one hr0 hr1
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- Geometric series summability of `exp(-δ |m|_1)` over `ℤ^d` for every `δ > 0`. -/
theorem summable_exp_neg_mul_freqL1Norm {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun m : Fin d → ℤ ↦ Real.exp (-δ * freqL1Norm m)) := by
  induction d with
  | zero =>
    exact Summable.of_finite
  | succ n ih =>
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) ↦
        Real.exp (-δ * |(p.1 : ℝ)|) * Real.exp (-δ * freqL1Norm p.2)) :=
      Summable.mul_of_nonneg (summable_exp_neg_abs_int hδ) ih
        (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
    let f2 : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      { toFun := fun m ↦ (m 0, Fin.tail m)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun m ↦ Fin.cons_self_tail m
        right_inv := fun p ↦ by ext <;> simp }
    refine (f2.summable_iff.mpr hprod).congr fun m ↦ ?_
    change Real.exp (-δ * |(m 0 : ℝ)|) * Real.exp (-δ * freqL1Norm (Fin.tail m)) =
      Real.exp (-δ * freqL1Norm m)
    rw [← Real.exp_add, freqL1Norm, freqL1Norm, Fin.sum_univ_succ]
    congr 1
    simp only [Fin.tail]
    ring

/-- Polynomial moments `(1 + |m|_1)^k` are absorbed by any positive decrease in exponential
weight. -/
theorem wienerSummable_pow_mul_of_lt {d : ℕ} {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂) (k : ℕ)
    {c : (Fin d → ℤ) → ℂ} (hc : WienerSummable σ₂ c) :
    Summable (fun m : Fin d → ℤ ↦
      (1 + freqL1Norm m) ^ k * Real.exp (σ₁ * freqL1Norm m) * ‖c m‖) := by
  set δ := (σ₂ - σ₁) / (k + 1 : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hσ) (by positivity)
  set C : ℝ := max 1 (δ⁻¹) ^ k
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ m : Fin d → ℤ,
      (1 + freqL1Norm m) ^ k * Real.exp (σ₁ * freqL1Norm m) ≤
        C * Real.exp (σ₂ * freqL1Norm m) := by
    intro m
    have hm := freqL1Norm_nonneg m
    have h1 : 1 + freqL1Norm m ≤ max 1 (δ⁻¹) * Real.exp (δ * freqL1Norm m) := by
      have hlin : δ * freqL1Norm m + 1 ≤ Real.exp (δ * freqL1Norm m) :=
        Real.add_one_le_exp (δ * freqL1Norm m)
      have ha : (1 : ℝ) ≤ max 1 (δ⁻¹) := le_max_left _ _
      have hb : δ⁻¹ ≤ max 1 (δ⁻¹) := le_max_right _ _
      have hmul : freqL1Norm m = δ⁻¹ * (δ * freqL1Norm m) := by
        field_simp [hδ.ne']
      have hinv : 1 + freqL1Norm m ≤ max 1 (δ⁻¹) * (δ * freqL1Norm m + 1) := by
        have h2 : δ⁻¹ * (δ * freqL1Norm m) ≤ max 1 (δ⁻¹) * (δ * freqL1Norm m) :=
          mul_le_mul_of_nonneg_right hb (mul_nonneg hδ.le hm)
        linarith
      exact hinv.trans (mul_le_mul_of_nonneg_left hlin (by positivity))
    have hpow : (1 + freqL1Norm m) ^ k ≤ C * Real.exp ((k : ℝ) * (δ * freqL1Norm m)) := by
      have hp := pow_le_pow_left₀ (by linarith) h1 k
      rwa [mul_pow, ← Real.exp_nat_mul] at hp
    calc
      (1 + freqL1Norm m) ^ k * Real.exp (σ₁ * freqL1Norm m)
        ≤ (C * Real.exp ((k : ℝ) * (δ * freqL1Norm m))) * Real.exp (σ₁ * freqL1Norm m) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = C * Real.exp (((k : ℝ) * δ + σ₁) * freqL1Norm m) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp (σ₂ * freqL1Norm m) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
          refine mul_le_mul_of_nonneg_right ?_ hm
          have hk1 : (k : ℝ) * δ ≤ (k + 1 : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by linarith) hδ.le
          have hk2 : (k + 1 : ℝ) * δ = σ₂ - σ₁ := mul_div_cancel₀ _ (by positivity)
          linarith
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (mul_nonneg (pow_nonneg (by linarith [freqL1Norm_nonneg m]) k)
      (Real.exp_nonneg _)) (norm_nonneg _))
    (fun m ↦ ?_)
    (Summable.mul_left C hc)
  calc
    (1 + freqL1Norm m) ^ k * Real.exp (σ₁ * freqL1Norm m) * ‖c m‖
      ≤ (C * Real.exp (σ₂ * freqL1Norm m)) * ‖c m‖ :=
        mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg _)
    _ = C * (Real.exp (σ₂ * freqL1Norm m) * ‖c m‖) := by ring

/-! ### Section 2: Discrete `ℤ^d` Convolution and Banach-Algebra Bounds -/

/-- Discrete Kronecker delta mode `z δ_{m, 0}` at frequency `0 ∈ ℤ^d`. -/
def modeDelta {d : ℕ} (z : ℂ) (m : Fin d → ℤ) : ℂ :=
  if m = 0 then z else 0

theorem modeDelta_def {d : ℕ} (z : ℂ) :
    (@modeDelta d z) = fun m ↦ if m = 0 then z else 0 := by
  rfl

@[simp]
theorem modeDelta_apply {d : ℕ} (z : ℂ) (m : Fin d → ℤ) :
    modeDelta z m = if m = 0 then z else 0 := by
  rfl

theorem wienerSummable_modeDelta {d : ℕ} (σ : ℝ) (z : ℂ) :
    WienerSummable σ (modeDelta z : (Fin d → ℤ) → ℂ) := by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
  rw [Finset.mem_singleton] at hm
  simp [modeDelta, hm]

@[simp]
theorem wienerNorm_modeDelta {d : ℕ} (σ : ℝ) (z : ℂ) :
    wienerNorm σ (modeDelta z : (Fin d → ℤ) → ℂ) = ‖z‖ := by
  rw [wienerNorm, tsum_eq_single 0]
  · simp [modeDelta]
  · intro m hm; simp [modeDelta, hm]

/-- Discrete `ℤ^d` convolution `(a ⋆ b)_m = ∑' n, a_n b_{m - n}`. -/
noncomputable def modeConv {d : ℕ} (a b : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ∑' n : Fin d → ℤ, a n * b (m - n)

theorem modeConv_def {d : ℕ} (a b : (Fin d → ℤ) → ℂ) :
    modeConv a b = fun m ↦ ∑' n : Fin d → ℤ, a n * b (m - n) := by
  rfl

@[simp]
theorem modeConv_apply {d : ℕ} (a b : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    modeConv a b m = ∑' n : Fin d → ℤ, a n * b (m - n) := by
  rfl

private def convShearEquiv (d : ℕ) :
    ((Fin d → ℤ) × (Fin d → ℤ)) ≃ ((Fin d → ℤ) × (Fin d → ℤ)) where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

theorem summable_modeConv_term {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {a b : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb : WienerSummable σ b) (m : Fin d → ℤ) :
    Summable (fun n : Fin d → ℤ ↦ ‖a n * b (m - n)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) ((ha.summable_norm hσ).mul_right (wienerNorm σ b))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_wienerNorm hσ hb (m - n)) (norm_nonneg _)

private lemma exp_freqL1Norm_le_mul_sub {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (m n : Fin d → ℤ) :
    Real.exp (σ * freqL1Norm m) ≤
      Real.exp (σ * freqL1Norm n) * Real.exp (σ * freqL1Norm (m - n)) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (freqL1Norm_le_add_sub m n) hσ)

/-- Exponentially weighted `ℓ¹_σ(ℤ^d)` is closed under discrete convolution for `0 ≤ σ`. -/
theorem wienerSummable_modeConv {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {a b : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb : WienerSummable σ b) :
    WienerSummable σ (modeConv a b) := by
  have hprod : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (Real.exp (σ * freqL1Norm q.1) * ‖a q.1‖) *
        (Real.exp (σ * freqL1Norm q.2) * ‖b q.2‖)) :=
    Summable.mul_of_nonneg ha hb
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hshear : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (Real.exp (σ * freqL1Norm p.2) * ‖a p.2‖) *
        (Real.exp (σ * freqL1Norm (p.1 - p.2)) * ‖b (p.1 - p.2)‖)) :=
    ((convShearEquiv d).summable_iff.mpr hprod).congr fun _ ↦ rfl
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (fun m ↦ ?_) hshear.prod
  have hterm_sum := hshear.prod_factor m
  have hnorm_sum := summable_modeConv_term hσ ha hb m
  calc
    Real.exp (σ * freqL1Norm m) * ‖modeConv a b m‖
      ≤ Real.exp (σ * freqL1Norm m) * ∑' n : Fin d → ℤ, ‖a n * b (m - n)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) (Real.exp_nonneg _)
    _ = ∑' n : Fin d → ℤ, Real.exp (σ * freqL1Norm m) * ‖a n * b (m - n)‖ := by
        rw [tsum_mul_left]
    _ ≤ ∑' n : Fin d → ℤ, (Real.exp (σ * freqL1Norm n) * ‖a n‖) *
          (Real.exp (σ * freqL1Norm (m - n)) * ‖b (m - n)‖) := by
        refine (hnorm_sum.mul_left _).tsum_le_tsum (fun n ↦ ?_) hterm_sum
        rw [norm_mul]
        calc
          Real.exp (σ * freqL1Norm m) * (‖a n‖ * ‖b (m - n)‖)
            ≤ (Real.exp (σ * freqL1Norm n) * Real.exp (σ * freqL1Norm (m - n))) *
                (‖a n‖ * ‖b (m - n)‖) :=
              mul_le_mul_of_nonneg_right (exp_freqL1Norm_le_mul_sub hσ m n)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (Real.exp (σ * freqL1Norm n) * ‖a n‖) *
                (Real.exp (σ * freqL1Norm (m - n)) * ‖b (m - n)‖) := by ring

/-- Banach-algebra submultiplicativity `‖a ⋆ b‖_{ℓ¹_σ} ≤ ‖a‖_{ℓ¹_σ} ‖b‖_{ℓ¹_σ}` (`0 ≤ σ`). -/
theorem wienerNorm_modeConv_le {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {a b : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb : WienerSummable σ b) :
    wienerNorm σ (modeConv a b) ≤ wienerNorm σ a * wienerNorm σ b := by
  have hprod : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (Real.exp (σ * freqL1Norm q.1) * ‖a q.1‖) *
        (Real.exp (σ * freqL1Norm q.2) * ‖b q.2‖)) :=
    Summable.mul_of_nonneg ha hb
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hshear : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (Real.exp (σ * freqL1Norm p.2) * ‖a p.2‖) *
        (Real.exp (σ * freqL1Norm (p.1 - p.2)) * ‖b (p.1 - p.2)‖)) :=
    ((convShearEquiv d).summable_iff.mpr hprod).congr fun _ ↦ rfl
  have htsum_eq : (∑' m : Fin d → ℤ, ∑' n : Fin d → ℤ,
      (Real.exp (σ * freqL1Norm n) * ‖a n‖) *
        (Real.exp (σ * freqL1Norm (m - n)) * ‖b (m - n)‖)) =
      wienerNorm σ a * wienerNorm σ b := by
    rw [← hshear.tsum_prod]
    have hev := (convShearEquiv d).tsum_eq (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (Real.exp (σ * freqL1Norm q.1) * ‖a q.1‖) *
        (Real.exp (σ * freqL1Norm q.2) * ‖b q.2‖))
    exact hev.trans (Summable.tsum_mul_tsum ha hb hprod).symm
  rw [← htsum_eq]
  refine (wienerSummable_modeConv hσ ha hb).tsum_le_tsum (fun m ↦ ?_) hshear.prod
  have hterm_sum := hshear.prod_factor m
  have hnorm_sum := summable_modeConv_term hσ ha hb m
  calc
    Real.exp (σ * freqL1Norm m) * ‖modeConv a b m‖
      ≤ Real.exp (σ * freqL1Norm m) * ∑' n : Fin d → ℤ, ‖a n * b (m - n)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) (Real.exp_nonneg _)
    _ = ∑' n : Fin d → ℤ, Real.exp (σ * freqL1Norm m) * ‖a n * b (m - n)‖ := by
        rw [tsum_mul_left]
    _ ≤ ∑' n : Fin d → ℤ, (Real.exp (σ * freqL1Norm n) * ‖a n‖) *
          (Real.exp (σ * freqL1Norm (m - n)) * ‖b (m - n)‖) := by
        refine (hnorm_sum.mul_left _).tsum_le_tsum (fun n ↦ ?_) hterm_sum
        rw [norm_mul]
        calc
          Real.exp (σ * freqL1Norm m) * (‖a n‖ * ‖b (m - n)‖)
            ≤ (Real.exp (σ * freqL1Norm n) * Real.exp (σ * freqL1Norm (m - n))) *
                (‖a n‖ * ‖b (m - n)‖) :=
              mul_le_mul_of_nonneg_right (exp_freqL1Norm_le_mul_sub hσ m n)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (Real.exp (σ * freqL1Norm n) * ‖a n‖) *
                (Real.exp (σ * freqL1Norm (m - n)) * ‖b (m - n)‖) := by ring

@[simp]
theorem modeConv_zero_left {d : ℕ} (b : (Fin d → ℤ) → ℂ) :
    modeConv 0 b = 0 := by
  ext m; simp [modeConv]

@[simp]
theorem modeConv_zero_right {d : ℕ} (a : (Fin d → ℤ) → ℂ) :
    modeConv a 0 = 0 := by
  ext m; simp [modeConv]

@[simp]
theorem modeConv_modeDelta_left {d : ℕ} (z : ℂ) (b : (Fin d → ℤ) → ℂ) :
    modeConv (modeDelta z) b = fun m ↦ z * b m := by
  ext m
  rw [modeConv_apply, tsum_eq_single 0]
  · simp [modeDelta]
  · intro n hn; simp [modeDelta, hn]

@[simp]
theorem modeConv_modeDelta_right {d : ℕ} (a : (Fin d → ℤ) → ℂ) (z : ℂ) :
    modeConv a (modeDelta z) = fun m ↦ a m * z := by
  ext m
  rw [modeConv_apply, tsum_eq_single m]
  · simp [modeDelta]
  · intro n hn
    have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    simp [modeDelta, hsub]

theorem modeConv_sub_left {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {a₁ a₂ b : (Fin d → ℤ) → ℂ}
    (ha₁ : WienerSummable σ a₁) (ha₂ : WienerSummable σ a₂) (hb : WienerSummable σ b) :
    modeConv a₁ b - modeConv a₂ b = modeConv (a₁ - a₂) b := by
  ext m
  simp only [Pi.sub_apply, modeConv_apply]
  rw [← (Summable.of_norm (summable_modeConv_term hσ ha₁ hb m)).tsum_sub
    (Summable.of_norm (summable_modeConv_term hσ ha₂ hb m))]
  refine tsum_congr fun n ↦ by ring

theorem modeConv_sub_right {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {a b₁ b₂ : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb₁ : WienerSummable σ b₁) (hb₂ : WienerSummable σ b₂) :
    modeConv a b₁ - modeConv a b₂ = modeConv a (b₁ - b₂) := by
  ext m
  simp only [Pi.sub_apply, modeConv_apply]
  rw [← (Summable.of_norm (summable_modeConv_term hσ ha hb₁ m)).tsum_sub
    (Summable.of_norm (summable_modeConv_term hσ ha hb₂ m))]
  refine tsum_congr fun n ↦ by ring

/-- Conjugate-negated mode operation `(conjNegMode a)_m = conj(a_{-m})`, corresponding to
pointwise complex conjugation of the reconstructed Fourier series. -/
noncomputable def conjNegMode {d : ℕ} (a : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  starRingEnd ℂ (a (-m))

theorem conjNegMode_def {d : ℕ} (a : (Fin d → ℤ) → ℂ) :
    conjNegMode a = fun m ↦ starRingEnd ℂ (a (-m)) := by
  rfl

@[simp]
theorem conjNegMode_apply {d : ℕ} (a : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    conjNegMode a m = starRingEnd ℂ (a (-m)) := by
  rfl

@[simp]
theorem conjNegMode_conjNegMode {d : ℕ} (a : (Fin d → ℤ) → ℂ) :
    conjNegMode (conjNegMode a) = a := by
  ext m; simp [conjNegMode]

theorem WienerSummable.conjNegMode {d : ℕ} {σ : ℝ} {a : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) : WienerSummable σ (conjNegMode a) := by
  have h := ha.comp_injective (Equiv.neg (Fin d → ℤ)).injective
  simpa [WienerSummable, Function.comp_def, conjNegMode] using h

@[simp]
theorem wienerNorm_conjNegMode {d : ℕ} (σ : ℝ) (a : (Fin d → ℤ) → ℂ) :
    wienerNorm σ (conjNegMode a) = wienerNorm σ a := by
  simp only [wienerNorm, conjNegMode, RCLike.norm_conj]
  simpa using (Equiv.neg (Fin d → ℤ)).tsum_eq
    (fun m ↦ Real.exp (σ * freqL1Norm m) * ‖a m‖)

theorem conjNegMode_modeDelta {d : ℕ} (z : ℂ) :
    conjNegMode (modeDelta z : (Fin d → ℤ) → ℂ) = modeDelta (starRingEnd ℂ z) := by
  ext m
  by_cases hm : m = 0 <;> simp [conjNegMode, modeDelta, hm]

theorem conjNegMode_modeConv {d : ℕ} (a b : (Fin d → ℤ) → ℂ) :
    conjNegMode (modeConv a b) = modeConv (conjNegMode a) (conjNegMode b) := by
  ext m
  simp only [conjNegMode_apply, modeConv_apply, Complex.conj_tsum]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, map_mul]
  congr 2
  abel_nf

/-! ### Section 3: Plane-Wave Evaluation and Termwise APFC Differential Operators -/

/-- Plane-wave series evaluation `fourierEval c r = ∑' m, c_m exp(i m · r)`. -/
noncomputable def fourierEval {d : ℕ} (c : (Fin d → ℤ) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' m : Fin d → ℤ, c m * planeWave m r

theorem fourierEval_def {d : ℕ} (c : (Fin d → ℤ) → ℂ) :
    fourierEval c = fun r ↦ ∑' m : Fin d → ℤ, c m * planeWave m r := by
  rfl

@[simp]
theorem fourierEval_apply {d : ℕ} (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    fourierEval c r = ∑' m : Fin d → ℤ, c m * planeWave m r := by
  rfl

theorem fourierEval_zero {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) :
    fourierEval (0 : (Fin d → ℤ) → ℂ) r = 0 := by
  simp [fourierEval]

theorem isTwoPiPeriodic_fourierEval {d : ℕ} (c : (Fin d → ℤ) → ℂ) :
    IsTwoPiPeriodic (fourierEval c) := by
  rw [isTwoPiPeriodic_iff]
  intro r n
  simp only [fourierEval_apply]
  refine tsum_congr fun m ↦ ?_
  rw [(isTwoPiPeriodic_iff.mp (isTwoPiPeriodic_planeWave m)) r n]

theorem summable_planeWave_mul {d : ℕ} {c : (Fin d → ℤ) → ℂ}
    (hc : Summable c) (r : EuclideanSpace ℝ (Fin d)) :
    Summable (fun m : Fin d → ℤ ↦ c m * planeWave m r) := by
  refine Summable.of_norm ?_
  simpa [norm_mul, norm_planeWave] using hc.norm

theorem fourierEval_modeDelta {d : ℕ} (z : ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    fourierEval (modeDelta z) r = z := by
  rw [fourierEval_apply, tsum_eq_single 0]
  · simp [modeDelta, planeWave_zero]
  · intro m hm; simp [modeDelta, hm]

theorem fourierEval_add {d : ℕ} {a b : (Fin d → ℤ) → ℂ} (ha : Summable a) (hb : Summable b)
    (r : EuclideanSpace ℝ (Fin d)) :
    fourierEval (a + b) r = fourierEval a r + fourierEval b r := by
  simp only [fourierEval_apply, Pi.add_apply, add_mul]
  exact (summable_planeWave_mul ha r).tsum_add (summable_planeWave_mul hb r)

theorem fourierEval_const_mul {d : ℕ} (z : ℂ) (a : (Fin d → ℤ) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    fourierEval (fun m ↦ z * a m) r = z * fourierEval a r := by
  simp only [fourierEval_apply, mul_assoc, tsum_mul_left]

theorem fourierEval_conjNegMode {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    fourierEval (conjNegMode a) r = starRingEnd ℂ (fourierEval a r) := by
  simp only [fourierEval_apply, conjNegMode_apply, Complex.conj_tsum]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, neg_neg, map_mul, planeWave_neg_eq_conj]

/-- Cauchy product identity `fourierEval (a ⋆ b) r = fourierEval a r * fourierEval b r`. -/
theorem fourierEval_modeConv {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {a b : (Fin d → ℤ) → ℂ}
    (ha : WienerSummable σ a) (hb : WienerSummable σ b)
    (r : EuclideanSpace ℝ (Fin d)) :
    fourierEval (modeConv a b) r = fourierEval a r * fourierEval b r := by
  have ha_norm : Summable (fun n : Fin d → ℤ ↦ ‖a n * planeWave n r‖) := by
    simpa [norm_mul, norm_planeWave] using ha.summable_norm hσ
  have hb_norm : Summable (fun k : Fin d → ℤ ↦ ‖b k * planeWave k r‖) := by
    simpa [norm_mul, norm_planeWave] using hb.summable_norm hσ
  simp only [fourierEval_apply]
  rw [tsum_mul_tsum_of_summable_norm ha_norm hb_norm]
  have hprod_sum : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (a q.1 * planeWave q.1 r) * (b q.2 * planeWave q.2 r)) := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_planeWave] using
      Summable.mul_of_nonneg (ha.summable_norm hσ) (hb.summable_norm hσ)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hshear_sum : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (a p.2 * planeWave p.2 r) * (b (p.1 - p.2) * planeWave (p.1 - p.2) r)) :=
    ((convShearEquiv d).summable_iff.mpr hprod_sum).congr fun _ ↦ rfl
  rw [← (convShearEquiv d).tsum_eq]
  change (∑' m : Fin d → ℤ, modeConv a b m * planeWave m r) =
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      (a p.2 * planeWave p.2 r) * (b (p.1 - p.2) * planeWave (p.1 - p.2) r)
  rw [hshear_sum.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  rw [modeConv_apply, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hpw : planeWave n r * planeWave (m - n) r = planeWave m r := by
    rw [← planeWave_add, add_sub_cancel]
  dsimp only
  rw [← hpw]
  ring

/-- Any `2π`-periodic real-analytic function on `ℝ^d` has Fourier coefficients in `ℓ¹_σ(ℤ^d)` for
some `σ > 0` and equals its `fourierEval` expansion everywhere. -/
theorem exists_wienerSummable_torusFourierCoeff_of_analytic {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u)
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) :
    ∃ σ > 0, WienerSummable σ (torusFourierCoeff u) ∧
      ∀ r : EuclideanSpace ℝ (Fin d), fourierEval (torusFourierCoeff u) r = u r := by
  obtain ⟨M, hM, σ₀, hσ₀, hdecay⟩ := exists_torusFourierCoeff_exp_decay_of_analytic hu_per hu_ana
  refine ⟨σ₀ / 2, half_pos hσ₀, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (fun m ↦ ?_)
      (Summable.mul_left M (summable_exp_neg_mul_freqL1Norm (half_pos hσ₀)))
    calc
      Real.exp (σ₀ / 2 * freqL1Norm m) * ‖torusFourierCoeff u m‖
        ≤ Real.exp (σ₀ / 2 * freqL1Norm m) * (M * Real.exp (-σ₀ * freqL1Norm m)) :=
          mul_le_mul_of_nonneg_left (hdecay m) (Real.exp_nonneg _)
      _ = M * (Real.exp (σ₀ / 2 * freqL1Norm m) * Real.exp (-σ₀ * freqL1Norm m)) := by ring
      _ = M * Real.exp (-(σ₀ / 2) * freqL1Norm m) := by
          rw [← Real.exp_add]; congr 2; ring
  · intro r
    exact (hasSum_torusFourierCoeff_planeWave hu_per
      (continuousOn_univ.mp hu_ana.continuousOn)
      (summable_norm_torusFourierCoeff_of_analytic hu_per hu_ana) r).tsum_eq

/-- Joint space-time real-analyticity criterion: if each mode `a m` is `ℂ`-differentiable on an
open domain `Ω ⊆ ℂ` containing the real time set `U` and satisfies `‖a m τ‖ ≤ w m` on `Ω` with
`∑' m, exp(σ |m|_1) w_m < ∞` (`σ > 0`), then `(r, t) ↦ fourierEval (a · t) r` is real-analytic
on `ℝ^d × U`. -/
theorem analyticOnNhd_spacetime_fourierEval {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {U : Set ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hUΩ : ∀ t ∈ U, (t : ℂ) ∈ Ω)
    {a : (Fin d → ℤ) → ℂ → ℂ} {w : (Fin d → ℤ) → ℝ}
    (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable (fun m : Fin d → ℤ ↦ Real.exp (σ * freqL1Norm m) * w m))
    (ha_diff : ∀ m, DifferentiableOn ℂ (a m) Ω)
    (ha_bd : ∀ m, ∀ τ ∈ Ω, ‖a m τ‖ ≤ w m) :
    AnalyticOnNhd ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      fourierEval (fun m ↦ a m (q.2 : ℂ)) q.1) (Set.univ ×ˢ U) := by
  let V : Set (Option (Fin d) → ℂ) :=
    {z | z none ∈ Ω ∧ ∀ i : Fin d, |(z (some i)).im| < σ / 2}
  have hV_open : IsOpen V := by
    have h1 : IsOpen {z : Option (Fin d) → ℂ | z none ∈ Ω} :=
      hΩ.preimage (continuous_apply none)
    have h2 : IsOpen {z : Option (Fin d) → ℂ | ∀ i : Fin d, |(z (some i)).im| < σ / 2} := by
      have heq : {z : Option (Fin d) → ℂ | ∀ i : Fin d, |(z (some i)).im| < σ / 2} =
          ⋂ i : Fin d, (fun z : Option (Fin d) → ℂ ↦ |(z (some i)).im|) ⁻¹'
            Set.Iio (σ / 2) := by
        ext z; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Iio.preimage (continuous_abs.comp (Complex.continuous_im.comp
          (continuous_apply (some i))))
    exact h1.inter h2
  let term : (Fin d → ℤ) → (Option (Fin d) → ℂ) → ℂ := fun m z ↦
    a m (z none) * Complex.exp (Complex.I * ∑ i : Fin d, (m i : ℂ) * z (some i))
  let maj : (Fin d → ℤ) → ℝ := fun m ↦ Real.exp (σ * freqL1Norm m) * w m
  have hterm_le : ∀ (m : Fin d → ℤ) (z : Option (Fin d) → ℂ), z ∈ V → ‖term m z‖ ≤ maj m := by
    intro m z ⟨hz₀, hzi⟩
    dsimp only [term, maj]
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * ∑ i : Fin d, (m i : ℂ) * z (some i)).re ≤ σ * freqL1Norm m := by
      rw [Finset.mul_sum, Complex.re_sum]
      calc
        ∑ i : Fin d, (Complex.I * ((m i : ℂ) * z (some i))).re
          = ∑ i : Fin d, (-(m i : ℝ) * (z (some i)).im) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Complex.mul_re, Complex.mul_im]
        _ ≤ ∑ i : Fin d, |(m i : ℝ)| * (σ / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc
              -(m i : ℝ) * (z (some i)).im ≤ |-(m i : ℝ) * (z (some i)).im| := le_abs_self _
              _ = |(m i : ℝ)| * |(z (some i)).im| := by rw [abs_mul, abs_neg]
              _ ≤ |(m i : ℝ)| * (σ / 2) :=
                mul_le_mul_of_nonneg_left (hzi i).le (abs_nonneg _)
        _ = (σ / 2) * freqL1Norm m := by rw [← Finset.sum_mul, freqL1Norm]; ring
        _ ≤ σ * freqL1Norm m :=
            mul_le_mul_of_nonneg_right (by linarith) (freqL1Norm_nonneg m)
    calc
      ‖a m (z none)‖ * Real.exp (Complex.I * ∑ i : Fin d, (m i : ℂ) * z (some i)).re
        ≤ w m * Real.exp (σ * freqL1Norm m) :=
          mul_le_mul (ha_bd m (z none) hz₀) (Real.exp_le_exp.mpr hre)
            (Real.exp_nonneg _) (hw_nonneg m)
      _ = Real.exp (σ * freqL1Norm m) * w m := by ring
  have hterm_cont : ∀ m, ContinuousOn (term m) V := by
    intro m
    refine ContinuousOn.mul ((ha_diff m).continuousOn.comp (continuous_apply none).continuousOn
      fun z hz ↦ hz.1) ?_
    exact (by fun_prop : Continuous fun z : Option (Fin d) → ℂ ↦
      Complex.exp (Complex.I * ∑ i : Fin d, (m i : ℂ) * z (some i))).continuousOn
  have hG_cont : ContinuousOn (fun z ↦ ∑' m : Fin d → ℤ, term m z) V :=
    continuousOn_tsum hterm_cont hw_sum hterm_le
  have hG_ana : AnalyticOnNhd ℂ (fun z ↦ ∑' m : Fin d → ℤ, term m z) V := by
    refine hG_cont.analyticOnNhd_of_differentiableAt_update hV_open fun y hy idx ↦ ?_
    cases idx with
    | none =>
      have hslice : DifferentiableOn ℂ
          (fun x : ℂ ↦ ∑' m : Fin d → ℤ, term m (Function.update y none x)) Ω := by
        refine Complex.differentiableOn_tsum_of_summable_norm hw_sum (fun m ↦ ?_) hΩ
          fun m x hx ↦ hterm_le m (Function.update y none x) ⟨by simp [hx], fun i ↦ by
            simpa using hy.2 i⟩
        have heq : (fun x : ℂ ↦ term m (Function.update y none x)) =
            fun x : ℂ ↦ a m x *
              Complex.exp (Complex.I * ∑ i : Fin d, (m i : ℂ) * y (some i)) := by
          ext x; simp [term]
        rw [heq]
        exact (ha_diff m).mul (differentiableOn_const _)
      exact hslice.differentiableAt (hΩ.mem_nhds hy.1)
    | some i₀ =>
      let S : Set ℂ := {x : ℂ | |x.im| < σ / 2}
      have hS_open : IsOpen S :=
        isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im)
      have hslice : DifferentiableOn ℂ
          (fun x : ℂ ↦ ∑' m : Fin d → ℤ, term m (Function.update y (some i₀) x)) S := by
        refine Complex.differentiableOn_tsum_of_summable_norm hw_sum (fun m ↦ ?_) hS_open
          fun m x hx ↦ hterm_le m (Function.update y (some i₀) x) ⟨by simpa using hy.1,
            fun i ↦ by
              by_cases h : i = i₀
              · subst h; simp only [Function.update_self]; exact hx
              · simpa [Function.update_of_ne (Option.some_injective _ |>.ne h)] using hy.2 i⟩
        dsimp only [term]
        have heq : (fun x : ℂ ↦ a m (Function.update y (some i₀) x none) *
            Complex.exp (Complex.I * ∑ i : Fin d, (m i : ℂ) *
              Function.update y (some i₀) x (some i))) =
            fun x : ℂ ↦ a m (y none) *
              Complex.exp (Complex.I * ((m i₀ : ℂ) * x +
                ∑ i ∈ Finset.univ.erase i₀, (m i : ℂ) * y (some i))) := by
          ext x
          simp only [Function.update_of_ne (Option.some_ne_none i₀).symm]
          congr 3
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Option.some_injective _ |>.ne (Finset.ne_of_mem_erase hi))]
        rw [heq]
        exact (by fun_prop : Differentiable ℂ _).differentiableOn
      exact hslice.differentiableAt (hS_open.mem_nhds (hy.2 i₀))
  let embedL : (EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] (Option (Fin d) → ℂ) :=
    { toFun := fun q idx ↦ Option.elim idx (q.2 : ℂ) (fun i ↦ (q.1 i : ℂ))
      map_add' := fun q₁ q₂ ↦ by ext idx; cases idx <;> simp
      map_smul' := fun c q ↦ by ext idx; cases idx <;> simp [Complex.real_smul] }
  have hembed_cont : Continuous embedL := by
    refine continuous_pi fun idx ↦ ?_
    cases idx with
    | none => exact Complex.continuous_ofReal.comp continuous_snd
    | some i =>
      exact Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst)
  let embedCLM : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (Option (Fin d) → ℂ) :=
    ⟨embedL, hembed_cont⟩
  intro q hq
  have hmem : embedCLM q ∈ V := by
    refine ⟨hUΩ q.2 hq.2, fun i ↦ ?_⟩
    change |((q.1 i : ℂ)).im| < σ / 2
    simp [half_pos hσ]
  have hcomp : AnalyticAt ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑' m : Fin d → ℤ, term m (embedCLM p)) q :=
    ((hG_ana (embedCLM q) hmem).restrictScalars).comp (embedCLM.analyticAt q)
  refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [fourierEval_apply, term]
  refine tsum_congr fun m ↦ ?_
  change a m (p.2 : ℂ) * Complex.exp (Complex.I * ∑ i : Fin d, (m i : ℂ) * (p.1 i : ℂ)) =
    a m (p.2 : ℂ) * planeWave m p.1
  rw [planeWave_def]
  congr 3
  push_cast
  rfl

/-- Every `c ∈ ℓ¹_σ(ℤ^d)` with `σ > 0` defines a real-analytic function `fourierEval c` on `ℝ^d`. -/
theorem analyticOnNhd_fourierEval {d : ℕ} {σ : ℝ} (hσ : 0 < σ) {c : (Fin d → ℤ) → ℂ}
    (hc : WienerSummable σ c) :
    AnalyticOnNhd ℝ (fourierEval c) Set.univ := by
  have hst := analyticOnNhd_spacetime_fourierEval hσ (U := Set.univ) (Ω := Set.univ)
    isOpen_univ (fun _ _ ↦ trivial) (a := fun m _ ↦ c m) (w := fun m ↦ ‖c m‖)
    (fun _ ↦ norm_nonneg _) hc (fun _ ↦ differentiableOn_const _) (fun _ _ _ ↦ le_rfl)
  let inlCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  intro r _
  have hcomp := (hst (inlCLM r) ⟨trivial, trivial⟩).comp (inlCLM.analyticAt r)
  exact hcomp.congr (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem contDiff_fourierEval {d : ℕ} {σ : ℝ} (hσ : 0 < σ) {c : (Fin d → ℤ) → ℂ}
    (hc : WienerSummable σ c) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fourierEval c) :=
  ((analyticOnNhd_fourierEval hσ hc).contDiff).of_le le_top

/-- Fourier multiplier symbol `-(‖m‖² + 2 k · m)` of the covariant envelope operator
`ς_k = Δ + 2 i k · ∇` on `planeWave m`. -/
noncomputable def apfcSigmaSymbol {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (m : Fin d → ℤ) : ℝ :=
  -(∑ i : Fin d, (m i : ℝ) ^ 2 + 2 * ∑ i : Fin d, k i * (m i : ℝ))

theorem apfcSigmaSymbol_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    apfcSigmaSymbol k m = -(∑ i : Fin d, (m i : ℝ) ^ 2 + 2 * ∑ i : Fin d, k i * (m i : ℝ)) := by
  rfl

@[simp]
theorem apfcSigmaSymbol_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    apfcSigmaSymbol k m = -(∑ i : Fin d, (m i : ℝ) ^ 2 + 2 * ∑ i : Fin d, k i * (m i : ℝ)) := by
  rfl

private noncomputable def phaseCLM {d : ℕ} (m : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Complex.I * (∑ i : Fin d, (m i : ℝ) * v i : ℂ)
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul,
          Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }

private lemma norm_phaseCLM_le {d : ℕ} (m : Fin d → ℤ) :
    ‖phaseCLM m‖ ≤ freqL1Norm m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (freqL1Norm_nonneg m) fun v ↦ ?_
  change ‖Complex.I * (∑ i : Fin d, (m i : ℝ) * v i : ℂ)‖ ≤ freqL1Norm m * ‖v‖
  have hcast : (∑ i : Fin d, (m i : ℝ) * v i : ℂ) = ((∑ i : Fin d, (m i : ℝ) * v i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    freqL1Norm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (abs_nonneg _)

private lemma hasFDerivAt_planeWave {d : ℕ} (m : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (planeWave m) (planeWave m r • phaseCLM m) r := by
  have heq : planeWave m = Complex.exp ∘ phaseCLM m := by
    ext x; rw [planeWave_def, Function.comp_apply]; change _ = Complex.exp (Complex.I * _)
    push_cast; rfl
  have hexp := ((hasDerivAt_iff_hasFDerivAt.mp
    (Complex.hasDerivAt_exp (phaseCLM m r))).restrictScalars ℝ).comp r (phaseCLM m).hasFDerivAt
  have hlin : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (phaseCLM m r))).restrictScalars ℝ
      ∘L phaseCLM m = planeWave m r • phaseCLM m := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul, heq, Function.comp_apply]
    ring
  rw [hlin, ← heq] at hexp
  exact hexp

/-- Termwise Fréchet derivative of `fourierEval c` when `c ∈ ℓ¹_σ(ℤ^d)` (`σ > 0`). -/
theorem fderiv_fourierEval_apply {d : ℕ} {σ : ℝ} (hσ : 0 < σ) {c : (Fin d → ℤ) → ℂ}
    (hc : WienerSummable σ c) (r v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fourierEval c) r v =
      fourierEval (fun m ↦ Complex.I * (∑ i : Fin d, (m i : ℝ) * v i : ℂ) * c m) r := by
  have hmaj : Summable (fun m : Fin d → ℤ ↦ (1 + freqL1Norm m) ^ 1 *
      Real.exp (0 * freqL1Norm m) * ‖c m‖) :=
    wienerSummable_pow_mul_of_lt hσ 1 hc
  have hu : Summable (fun m : Fin d → ℤ ↦ ‖c m‖ * freqL1Norm m) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (freqL1Norm_nonneg m))
      (fun m ↦ ?_) hmaj
    simp only [pow_one, zero_mul, Real.exp_zero, mul_one]
    have h1 := norm_nonneg (c m)
    nlinarith [freqL1Norm_nonneg m]
  have hfderiv_term : ∀ (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun y ↦ c m * planeWave m y) ((c m * planeWave m x) • phaseCLM m) x := by
    intro m x
    simpa [smul_smul, mul_comm (c m)] using (hasFDerivAt_planeWave m x).const_mul (c m)
  have hhas := hasFDerivAt_tsum hu hfderiv_term (fun m x ↦ by
      rw [norm_smul, norm_mul, norm_planeWave, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_phaseCLM_le m) (norm_nonneg _))
    (summable_planeWave_mul (hc.summable hσ.le) 0) r
  rw [fourierEval_def, hhas.fderiv]
  have heval : ((∑' m : Fin d → ℤ, (c m * planeWave m r) • phaseCLM m) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) v =
      ∑' m : Fin d → ℤ, ((c m * planeWave m r) • phaseCLM m) v :=
    (ContinuousLinearMap.apply ℝ ℂ v).map_tsum
      (Summable.of_norm_bounded hu fun m ↦ by
        rw [norm_smul, norm_mul, norm_planeWave, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_phaseCLM_le m) (norm_nonneg _))
  rw [heval, fourierEval_apply]
  refine tsum_congr fun m ↦ ?_
  change (c m * planeWave m r) * (Complex.I * (∑ i : Fin d, (m i : ℝ) * v i : ℂ)) = _
  ring

/-- Termwise Laplacian of `fourierEval c` when `c ∈ ℓ¹_σ(ℤ^d)` (`σ > 0`). -/
theorem laplacian_fourierEval_apply {d : ℕ} {σ : ℝ} (hσ : 0 < σ) {c : (Fin d → ℤ) → ℂ}
    (hc : WienerSummable σ c) (r : EuclideanSpace ℝ (Fin d)) :
    Δ (fourierEval c) r =
      fourierEval (fun m ↦ -(∑ i : Fin d, (m i : ℝ) ^ 2 : ℂ) * c m) r := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hsmooth : ContDiff ℝ (2 : ℕ) (fourierEval c) := contDiff_fourierEval hσ hc
  have hf2 : DifferentiableAt ℝ (fderiv ℝ (fourierEval c)) r :=
    ((hsmooth.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable
      one_ne_zero).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hf2]
  have he_eq : ∀ (i : Fin d) (m : Fin d → ℤ),
      (∑ j : Fin d, (m j : ℝ) * e i j : ℂ) = (m i : ℂ) := by
    intro i m
    simp [e, EuclideanSpace.basisFun_apply, apply_ite Complex.ofReal]
  have hdir : ∀ i : Fin d, WienerSummable (σ / 2)
      (fun m ↦ Complex.I * (∑ j : Fin d, (m j : ℝ) * e i j : ℂ) * c m) := by
    intro i
    simp_rw [he_eq i]
    have hmaj := wienerSummable_pow_mul_of_lt (half_lt_self hσ) 1 hc
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (fun m ↦ ?_) hmaj
    simp only [pow_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hmi : |(m i : ℝ)| ≤ 1 + freqL1Norm m := by
      have hle : |(m i : ℝ)| ≤ freqL1Norm m :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (m j : ℝ)) (Finset.mem_univ i)
      linarith
    calc
      Real.exp (σ / 2 * freqL1Norm m) * (|(m i : ℝ)| * ‖c m‖)
        ≤ Real.exp (σ / 2 * freqL1Norm m) * ((1 + freqL1Norm m) * ‖c m‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmi (norm_nonneg _))
            (Real.exp_nonneg _)
      _ = (1 + freqL1Norm m) * Real.exp (σ / 2 * freqL1Norm m) * ‖c m‖ := by ring
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (fourierEval c) y (e i)) r (e i) =
        fourierEval (fun m ↦ -((m i : ℝ) ^ 2 : ℂ) * c m) r := by
    intro i
    have hfun : (fun y ↦ fderiv ℝ (fourierEval c) y (e i)) =
        fourierEval (fun m ↦ Complex.I * (∑ j : Fin d, (m j : ℝ) * e i j : ℂ) * c m) := by
      ext y; exact fderiv_fourierEval_apply hσ hc y (e i)
    rw [hfun, fderiv_fourierEval_apply (half_pos hσ) (hdir i) r (e i)]
    congr 1; ext m
    rw [he_eq i m]
    calc
      Complex.I * (m i : ℂ) * (Complex.I * (m i : ℂ) * c m)
        = (Complex.I * Complex.I) * ((m i : ℂ) ^ 2) * c m := by ring
      _ = -((m i : ℝ) ^ 2 : ℂ) * c m := by simp
  simp_rw [hterm, fourierEval_apply]
  have hsum_each : ∀ i : Fin d,
      Summable (fun m : Fin d → ℤ ↦ -((m i : ℝ) ^ 2 : ℂ) * c m * planeWave m r) := by
    intro i
    refine summable_planeWave_mul ?_ r
    have hmaj := wienerSummable_pow_mul_of_lt hσ 2 hc
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj)
    simp only [zero_mul, Real.exp_zero, mul_one, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    have hle : |(m i : ℝ)| ≤ freqL1Norm m :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (m j : ℝ)) (Finset.mem_univ i)
    have hmi : |(m i : ℝ)| ≤ 1 + freqL1Norm m := by linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hmi 2) (norm_nonneg _)
  rw [← Summable.tsum_finsetSum (fun i _ ↦ hsum_each i)]
  refine tsum_congr fun m ↦ ?_
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]

/-- Weight-loss closure of `ℓ¹_σ(ℤ^d)` under multiplication by `apfcSigmaSymbol k`. -/
theorem wienerSummable_apfcSigmaSymbol_mul {d : ℕ} {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (k : EuclideanSpace ℝ (Fin d)) {c : (Fin d → ℤ) → ℂ} (hc : WienerSummable σ₂ c) :
    WienerSummable σ₁ (fun m ↦ (apfcSigmaSymbol k m : ℂ) * c m) := by
  have hmaj := wienerSummable_pow_mul_of_lt hσ 2 hc
  set K : ℝ := 1 + 2 * ‖k‖
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun m ↦ ?_) (Summable.mul_left K hmaj)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsym : |apfcSigmaSymbol k m| ≤ K * (1 + freqL1Norm m) ^ 2 := by
    rw [apfcSigmaSymbol, abs_neg]
    have hsq : ∑ i : Fin d, (m i : ℝ) ^ 2 ≤ freqL1Norm m ^ 2 := by
      have h1 : ∑ i : Fin d, (m i : ℝ) ^ 2 = ∑ i : Fin d, |(m i : ℝ)| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      rw [h1, freqL1Norm]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
    have hlin : |2 * ∑ i : Fin d, k i * (m i : ℝ)| ≤ 2 * ‖k‖ * freqL1Norm m := by
      rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), mul_assoc, freqL1Norm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) zero_le_two
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k i) (abs_nonneg _)
    calc
      |∑ i : Fin d, (m i : ℝ) ^ 2 + 2 * ∑ i : Fin d, k i * (m i : ℝ)|
        ≤ |∑ i : Fin d, (m i : ℝ) ^ 2| + |2 * ∑ i : Fin d, k i * (m i : ℝ)| :=
          abs_add_le _ _
      _ ≤ freqL1Norm m ^ 2 + 2 * ‖k‖ * freqL1Norm m := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          linarith
      _ ≤ (1 + 2 * ‖k‖) * (1 + freqL1Norm m) ^ 2 := by
          nlinarith [freqL1Norm_nonneg m, norm_nonneg k]
  calc
    Real.exp (σ₁ * freqL1Norm m) * (|apfcSigmaSymbol k m| * ‖c m‖)
      ≤ Real.exp (σ₁ * freqL1Norm m) * (K * (1 + freqL1Norm m) ^ 2 * ‖c m‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsym (norm_nonneg _))
          (Real.exp_nonneg _)
    _ = K * ((1 + freqL1Norm m) ^ 2 * Real.exp (σ₁ * freqL1Norm m) * ‖c m‖) := by ring

/-- Termwise evaluation `ς_k (fourierEval c) = fourierEval (apfcSigmaSymbol k * c)`. -/
theorem apfcSigmaOp_fourierEval {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (k : EuclideanSpace ℝ (Fin d)) {c : (Fin d → ℤ) → ℂ} (hc : WienerSummable σ c)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k (fourierEval c) r =
      fourierEval (fun m ↦ (apfcSigmaSymbol k m : ℂ) * c m) r := by
  rw [apfcSigmaOp_apply, laplacian_fourierEval_apply hσ hc r,
    fderiv_fourierEval_apply hσ hc r k, ← fourierEval_const_mul]
  have hs1 : Summable (fun m : Fin d → ℤ ↦ -(∑ i : Fin d, (m i : ℝ) ^ 2 : ℂ) * c m) := by
    have h1 := wienerSummable_apfcSigmaSymbol_mul (half_lt_self hσ) 0 hc
    refine (h1.summable (half_pos hσ).le).congr fun m ↦ ?_
    simp [apfcSigmaSymbol]
  have hs2 : Summable (fun m : Fin d → ℤ ↦ (apfcSigmaSymbol k m : ℂ) * c m) :=
    (wienerSummable_apfcSigmaSymbol_mul (half_lt_self hσ) k hc).summable (half_pos hσ).le
  have hs_diff : Summable (fun m : Fin d → ℤ ↦
      2 * Complex.I * (Complex.I * (∑ i : Fin d, (m i : ℝ) * k i : ℂ) * c m)) := by
    refine (hs2.sub hs1).congr fun m ↦ ?_
    change (apfcSigmaSymbol k m : ℂ) * c m - -(∑ i : Fin d, (m i : ℝ) ^ 2 : ℂ) * c m = _
    simp only [apfcSigmaSymbol]
    push_cast
    have hcomm : ∑ i : Fin d, (k i : ℂ) * (m i : ℂ) = ∑ i : Fin d, (m i : ℂ) * (k i : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (-(∑ i : Fin d, (m i : ℂ) ^ 2 + 2 * ∑ i : Fin d, (m i : ℂ) * (k i : ℂ))) * c m -
          -(∑ i : Fin d, (m i : ℂ) ^ 2) * c m
        = -2 * (∑ i : Fin d, (m i : ℂ) * (k i : ℂ)) * c m := by ring
      _ = 2 * (Complex.I * Complex.I) * (∑ i : Fin d, (m i : ℂ) * (k i : ℂ)) * c m := by
          rw [hI]; ring
      _ = 2 * Complex.I * (Complex.I * (∑ i : Fin d, (m i : ℂ) * (k i : ℂ)) * c m) := by ring
  rw [← fourierEval_add hs1 hs_diff r]
  congr 1; ext m
  simp only [Pi.add_apply, apfcSigmaSymbol]
  push_cast
  have hcomm : ∑ i : Fin d, (k i : ℂ) * (m i : ℂ) = ∑ i : Fin d, (m i : ℂ) * (k i : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -(∑ i : Fin d, (m i : ℂ) ^ 2) * c m +
        2 * Complex.I * (Complex.I * (∑ i : Fin d, (m i : ℂ) * (k i : ℂ)) * c m)
      = -(∑ i : Fin d, (m i : ℂ) ^ 2) * c m +
          2 * (Complex.I * Complex.I) * (∑ i : Fin d, (m i : ℂ) * (k i : ℂ)) * c m := by ring
    _ = -(∑ i : Fin d, (m i : ℂ) * (m i : ℂ)) * c m -
          2 * (∑ i : Fin d, (m i : ℂ) * (k i : ℂ)) * c m := by
          rw [hI]; simp_rw [sq]; ring
    _ = (-(∑ i : Fin d, (m i : ℂ) ^ 2 + 2 * ∑ i : Fin d, (m i : ℂ) * (k i : ℂ))) * c m := by
          simp_rw [sq]; ring

/-- Fourth-order termwise identity `ς_k (ς_k (fourierEval c)) = fourierEval (apfcSigmaSymbol k² c)`
for `c ∈ ℓ¹_σ(ℤ^d)` with `σ > 0`. -/
theorem apfcSigmaOp_iter_two_fourierEval {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (k : EuclideanSpace ℝ (Fin d)) {c : (Fin d → ℤ) → ℂ} (hc : WienerSummable σ c)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k (apfcSigmaOp k (fourierEval c)) r =
      fourierEval (fun m ↦ ((apfcSigmaSymbol k m ^ 2 : ℝ) : ℂ) * c m) r := by
  have hfun : apfcSigmaOp k (fourierEval c) =
      fourierEval (fun m ↦ (apfcSigmaSymbol k m : ℂ) * c m) := by
    ext x; exact apfcSigmaOp_fourierEval hσ k hc x
  have hc1 := wienerSummable_apfcSigmaSymbol_mul (half_lt_self hσ) k hc
  rw [hfun, apfcSigmaOp_fourierEval (half_pos hσ) k hc1 r]
  congr 1; ext m
  push_cast
  ring

end Papers.arxiv_2410_22720
