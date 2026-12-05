module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, Max Wenqiang Xu, "Average
   sizes of mixed character sums", arXiv:2411.14181, https://arxiv.org/abs/2411.14181, DOI:
   https://doi.org/10.1017/prm.2026.10123. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14181.Defs
public import TauCeti.Analysis.Fourier.Decay
public import TauCeti.Analysis.Fourier.PoissonSummation
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum

import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Poisson Summation, Gauss Sums, and Congruent Residue-Class Decay (`arXiv:2411.14181`)

Conductor-lowering rational approximation $\theta = k/r + \theta'$ with
$k = \lfloor r\theta \rfloor$ and $0 \le \theta' < 1/r$, modular and Archimedean twisted Fourier
transforms, rapid Archimedean Fourier decay, Poisson summation over
$(\mathbb{Z}/r\mathbb{Z}) \times \mathbb{R}$, Gauss-sum evaluation of
modular Fourier coefficients modulo prime $r$, and rapid decay of the congruent
residue-class tail $m \equiv -k \pmod r$ for irrational $\theta$
(`main.tex`, Section 3).

## Main declarations

- `approxNum`, `approxRem`: rational approximation numerator $k = \lfloor r\theta \rfloor$ and
  remainder $\theta' = \theta - k/r$, with `approxNum_def`, `approxRem_def`, `approxRem_nonneg`,
  `approxRem_lt_inv`, `abs_approxRem_le_inv`, and `eq_approxNum_div_add_approxRem`.
- `modTwistFn`, `archTwistFn`, `modTwistFourier`, `archTwistFourier`: modular and Archimedean
  twisted factors and their discrete and continuous Fourier transforms (`_def` APIs), plus
  `norm_dirichletCharacter_le_one` and `norm_modTwistFourier_le_one`.
- `archTwistFourier_eq_fourier`, `exists_norm_archTwistFourier_le`,
  `exists_norm_archTwistFourier_rpow_le`: dilation formula and rapid Fourier decay bounds.
- `summable_modTwistFourier_mul_archTwistFourier`, `weightedMixedCharSum_eq_tsum_fourier`:
  Poisson summation over $(\mathbb{Z}/r\mathbb{Z}) \times \mathbb{R}$.
- `gaussNormFactor`, `norm_gaussNormFactor_le_one`, `modTwistFourier_eq_of_not_dvd`,
  `modTwistFourier_one_eq_of_dvd`, `modTwistFourier_eq_zero_of_dvd_of_ne_one`: Gauss-sum evaluation
  of modular Fourier coefficients modulo prime $r$.
- `exists_norm_tsum_congr_neg_approxNum_le`, `exists_norm_tsum_congr_neg_approxNum_rpow_le`,
  `exists_norm_tsum_congr_neg_approxNum_rpow_div_sub_one_le`, `eqn_m_eq_k_literal_counterexample`:
  rapid decay of the congruent residue-class tail $m \equiv -k \pmod r$ for irrational $\theta$
  and counterexample to the literal principal-character coefficient in `\eqref{eqn: m=k}`.

## Source correspondence

`main.tex` (Section 3):
- `\label{poisson}`: `summable_modTwistFourier_mul_archTwistFourier` and
  `weightedMixedCharSum_eq_tsum_fourier`.
- `\label{gauss}`: `gaussNormFactor`, `norm_gaussNormFactor_le_one`,
  `modTwistFourier_eq_of_not_dvd`, `modTwistFourier_one_eq_of_dvd`, and
  `modTwistFourier_eq_zero_of_dvd_of_ne_one`.
- `\label{lem:fourier}`: `archTwistFourier_eq_fourier`, `exists_norm_archTwistFourier_le`, and
  `exists_norm_archTwistFourier_rpow_le`.
- `\label{eqn: m=k}`: `exists_norm_tsum_congr_neg_approxNum_le`,
  `exists_norm_tsum_congr_neg_approxNum_rpow_le`,
  `exists_norm_tsum_congr_neg_approxNum_rpow_div_sub_one_le`, and
  `eqn_m_eq_k_literal_counterexample`.

## Formalization Notes

In `main.tex:511`, the principal-character
coefficient is printed as $\frac{1}{r - 1}$ in place of $\frac{r - 1}{r}$. This literal equality
fails under all standing Section 3 assumptions ($\sqrt{r} \le x \le r$), as refuted at $r = 3$,
$x = 2$ by `eqn_m_eq_k_literal_counterexample` and repaired by `modTwistFourier_one_eq_of_dvd`. The
right-hand tail bound $\ll x^{1 - A} / (r - 1)$ remains true for $\sqrt{r} \le x$
(`exists_norm_tsum_congr_neg_approxNum_rpow_div_sub_one_le` via exponent $A + 2$), and
`exists_norm_tsum_congr_neg_approxNum_rpow_le` proves the $O(x^{1 - A})$ bound used at
`main.tex:940`.
-/

public section

open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2411_14181

open DirichletCharacter

/-! ### 1. Conductor-lowering rational approximation of $\theta$ -/

/-- Rational approximation numerator $k = \lfloor r \theta \rfloor$. -/
noncomputable def approxNum (r : ℕ) (θ : ℝ) : ℤ :=
  ⌊(r : ℝ) * θ⌋

/-- Definitional unfolding of `approxNum`. -/
theorem approxNum_def (r : ℕ) (θ : ℝ) :
    approxNum r θ = ⌊(r : ℝ) * θ⌋ := by
  rfl

/-- Rational approximation remainder $\theta' = \theta - \lfloor r \theta \rfloor / r$. -/
noncomputable def approxRem (r : ℕ) (θ : ℝ) : ℝ :=
  θ - (approxNum r θ : ℝ) / r

/-- Definitional unfolding of `approxRem`. -/
theorem approxRem_def (r : ℕ) (θ : ℝ) :
    approxRem r θ = θ - (approxNum r θ : ℝ) / r := by
  rfl

/-- For $r \ge 1$, the approximation remainder $\theta' = \theta - \lfloor r \theta \rfloor / r$
is nonnegative. -/
theorem approxRem_nonneg {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    0 ≤ approxRem r θ := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [approxRem_def, approxNum_def, sub_nonneg, div_le_iff₀ hr_pos]
  simpa [mul_comm] using Int.floor_le ((r : ℝ) * θ)

/-- For $r \ge 1$, the approximation remainder $\theta' = \theta - \lfloor r \theta \rfloor / r$
satisfies $\theta' < 1 / r$. -/
theorem approxRem_lt_inv {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    approxRem r θ < (r : ℝ)⁻¹ := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [approxRem_def, approxNum_def, sub_lt_iff_lt_add, ← one_div, ← add_div, lt_div_iff₀ hr_pos,
    mul_comm θ, add_comm (1 : ℝ)]
  exact Int.lt_floor_add_one ((r : ℝ) * θ)

/-- For $r \ge 1$, $|\theta'| \le 1 / r$. -/
theorem abs_approxRem_le_inv {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    |approxRem r θ| ≤ (r : ℝ)⁻¹ := by
  rw [abs_of_nonneg (approxRem_nonneg hr θ)]
  exact (approxRem_lt_inv hr θ).le

/-- Decomposition $\theta = k / r + \theta'$ for $r \ge 1$. -/
theorem eq_approxNum_div_add_approxRem {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    θ = (approxNum r θ : ℝ) / r + approxRem r θ := by
  have _ := hr
  rw [approxRem_def]
  ring

/-! ### 2. Modular and Archimedean twisted functions and Fourier transforms -/

/-- Modular twisted arithmetic factor $f_{r,\chi}(n) = \chi(n)\, e(k n / r)$ with
$k = \lfloor r\theta \rfloor$. -/
noncomputable def modTwistFn (r : ℕ) (χ : DirichletCharacter ℂ r) (θ : ℝ) (n : ℤ) : ℂ :=
  χ (n : ZMod r) * CircleMethod.stdExp ((approxNum r θ : ℝ) * (n : ℝ) / (r : ℝ))

/-- Definitional unfolding of `modTwistFn`. -/
theorem modTwistFn_def (r : ℕ) (χ : DirichletCharacter ℂ r) (θ : ℝ) (n : ℤ) :
    modTwistFn r χ θ n =
      χ (n : ZMod r) * CircleMethod.stdExp ((approxNum r θ : ℝ) * (n : ℝ) / (r : ℝ)) := by
  rfl

/-- Archimedean smooth twisted factor $f_\infty(t) = w(t / x)\, e(t \theta')$. -/
noncomputable def archTwistFn (w : ℝ → ℝ) (θ x : ℝ) (t : ℝ) : ℂ :=
  (w (t / x) : ℂ) * CircleMethod.stdExp (t * θ)

/-- Definitional unfolding of `archTwistFn`. -/
theorem archTwistFn_def (w : ℝ → ℝ) (θ x : ℝ) (t : ℝ) :
    archTwistFn w θ x t = (w (t / x) : ℂ) * CircleMethod.stdExp (t * θ) := by
  rfl

/-- Discrete Fourier transform $\hat{f}_{r,\chi}(m/r) =
r^{-1} \sum_{t \in \mathbb{Z}/r\mathbb{Z}} \chi(t)\, e((k + m) t / r)$. -/
noncomputable def modTwistFourier (r : ℕ) (χ : DirichletCharacter ℂ r) (θ : ℝ) (m : ℤ) : ℂ :=
  (r : ℂ)⁻¹ * ∑ t : Fin r,
    χ (t.val : ZMod r) *
      CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ))

/-- Definitional unfolding of `modTwistFourier`. -/
theorem modTwistFourier_def (r : ℕ) (χ : DirichletCharacter ℂ r) (θ : ℝ) (m : ℤ) :
    modTwistFourier r χ θ m =
      (r : ℂ)⁻¹ * ∑ t : Fin r,
        χ (t.val : ZMod r) *
          CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ)) := by
  rfl

/-- Continuous Fourier transform $\hat{f}_\infty(m/r) =
\int_{\mathbb{R}} w(t/x)\, e((\theta' - m/r) t)\, \mathrm{d}t$. -/
noncomputable def archTwistFourier (w : ℝ → ℝ) (θ x : ℝ) (r : ℕ) (m : ℤ) : ℂ :=
  ∫ t : ℝ, (w (t / x) : ℂ) *
    CircleMethod.stdExp ((approxRem r θ - (m : ℝ) / (r : ℝ)) * t)

/-- Definitional unfolding of `archTwistFourier`. -/
theorem archTwistFourier_def (w : ℝ → ℝ) (θ x : ℝ) (r : ℕ) (m : ℤ) :
    archTwistFourier w θ x r m =
      ∫ t : ℝ, (w (t / x) : ℂ) *
        CircleMethod.stdExp ((approxRem r θ - (m : ℝ) / (r : ℝ)) * t) := by
  rfl

/-! ### 3. Rapid decay of the Archimedean Fourier transform -/

private lemma fourier_ofReal_apply (w : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (w u : ℂ)) ξ =
      ∫ u : ℝ, (w u : ℂ) * CircleMethod.stdExp (-u * ξ) := by
  rw [Real.fourier_eq]
  congr 1 with u
  rw [Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply, CircleMethod.stdExp_def]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- **Dilation identity for `archTwistFourier`**: for $x > 0$,
$\hat{f}_\infty(m/r) = x\, \mathcal{F} w(x(m/r - \theta'))$. -/
theorem archTwistFourier_eq_fourier (w : ℝ → ℝ) (θ : ℝ) {x : ℝ} (hx : 0 < x)
    (r : ℕ) (m : ℤ) :
    archTwistFourier w θ x r m =
      (x : ℂ) * 𝓕 (fun u : ℝ ↦ (w u : ℂ)) (x * ((m : ℝ) / (r : ℝ) - approxRem r θ)) := by
  have hcov := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ ↦ (w (t / x) : ℂ) *
      CircleMethod.stdExp ((approxRem r θ - (m : ℝ) / (r : ℝ)) * t)) x
  calc
    archTwistFourier w θ x r m
      = (x : ℂ) * (|(x⁻¹ : ℝ)| •
          ∫ t : ℝ, (w (t / x) : ℂ) *
            CircleMethod.stdExp ((approxRem r θ - (m : ℝ) / (r : ℝ)) * t)) := by
          rw [archTwistFourier_def, abs_inv, abs_of_pos hx, Complex.real_smul, Complex.ofReal_inv,
            ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]
    _ = (x : ℂ) *
          ∫ u : ℝ, (w (x * u / x) : ℂ) *
            CircleMethod.stdExp ((approxRem r θ - (m : ℝ) / (r : ℝ)) * (x * u)) := by
          rw [← hcov]
    _ = (x : ℂ) * 𝓕 (fun u : ℝ ↦ (w u : ℂ)) (x * ((m : ℝ) / (r : ℝ) - approxRem r θ)) := by
          rw [fourier_ofReal_apply]
          congr 2 with u
          rw [mul_div_cancel_left₀ u hx.ne']
          congr 2
          ring

/-- **Rapid decay of the Archimedean Fourier transform**: for any
$C^\infty$ weight $w$ supported in $[0, 1]$ and any $N \in \mathbb{N}$, there exists $C_f > 0$
depending only on $w$ and $N$ such that
$|\hat{f}_\infty(m/r)| (1 + x \max(|m| - 1, 0) / r)^N \le C_f x$ for all $r \ge 1$,
$\theta \in \mathbb{R}$, $x > 0$, and $m \in \mathbb{Z}$. -/
theorem exists_norm_archTwistFourier_le {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (N : ℕ) :
    ∃ C_f : ℝ, 0 < C_f ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ (θ : ℝ) {x : ℝ}, 0 < x → ∀ (m : ℤ),
        ‖archTwistFourier w θ x r m‖ *
          (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N ≤ C_f * x := by
  let wC : ℝ → ℂ := fun u ↦ (w u : ℂ)
  have hwC : ContDiff ℝ ∞ wC := Complex.ofRealCLM.contDiff.comp hw
  have hsuppC : HasCompactSupport wC :=
    (hasCompactSupport_of_tsupport_subset_Icc hsupp).comp_left Complex.ofReal_zero
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hwC hsuppC N
  refine ⟨max 1 C₀, by positivity, ?_⟩
  intro r hr θ x hx m
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let ξ : ℝ := x * ((m : ℝ) / (r : ℝ) - approxRem r θ)
  have hfreq_le :
      x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) ≤ ‖ξ‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    rw [div_le_iff₀ hr_pos, max_le_iff]
    refine ⟨?_, mul_nonneg (abs_nonneg _) hr_pos.le⟩
    have htri : |(m : ℝ)| / (r : ℝ) - |approxRem r θ| ≤ |(m : ℝ) / (r : ℝ) - approxRem r θ| := by
      have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) / (r : ℝ)) (approxRem r θ)
      rwa [abs_div, abs_of_pos hr_pos] at h1
    have hrem : |approxRem r θ| ≤ (r : ℝ)⁻¹ := abs_approxRem_le_inv hr θ
    have hmul := mul_le_mul_of_nonneg_right (sub_le_sub htri hrem) hr_pos.le
    have hlhs : (|(m : ℝ)| / (r : ℝ) - (r : ℝ)⁻¹) * (r : ℝ) = |(m : ℝ)| - 1 := by
      field_simp [hr_pos.ne']
    linarith
  have hbase_nn : 0 ≤ 1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by positivity
  have hpow_le :
      (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N ≤ (1 + ‖ξ‖) ^ N :=
    pow_le_pow_left₀ hbase_nn (by linarith) N
  rw [archTwistFourier_eq_fourier w θ hx r m, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx]
  calc
    x * ‖𝓕 wC ξ‖ * (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N
      = x * ((1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N * ‖𝓕 wC ξ‖) := by ring
    _ ≤ x * ((1 + ‖ξ‖) ^ N * ‖𝓕 wC ξ‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) hx.le
    _ ≤ x * C₀ := mul_le_mul_of_nonneg_left (hC₀ ξ) hx.le
    _ ≤ max 1 C₀ * x := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 C₀) hx.le

/-- **Rapid decay of the Archimedean Fourier transform (`\label{lem:fourier}`, real exponent
$A \ge 0$)**: for any $C^\infty$ weight $w$ supported in $[0, 1]$ and any real $A \ge 0$, there
exists $C_f > 0$ depending only on $w$ and $A$ such that
$|\hat{f}_\infty(m/r)| (1 + x \max(|m| - 1, 0) / r)^A \le C_f x$ for all $r \ge 1$,
$\theta \in \mathbb{R}$, $x > 0$, and $m \in \mathbb{Z}$. -/
theorem exists_norm_archTwistFourier_rpow_le {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) {A : ℝ} (_hA : 0 ≤ A) :
    ∃ C_f : ℝ, 0 < C_f ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ (θ : ℝ) {x : ℝ}, 0 < x → ∀ (m : ℤ),
        ‖archTwistFourier w θ x r m‖ *
          (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ A ≤ C_f * x := by
  let N : ℕ := ⌈A⌉₊
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_norm_archTwistFourier_le hw hsupp N
  refine ⟨C_f, hCf_pos, fun {r} hr θ {x} hx m ↦ ?_⟩
  have hbase_ge : 1 ≤ 1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by
    linarith [show 0 ≤ x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) by positivity]
  have hrpow_le :
      (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ A ≤
        (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N := by
    calc
      (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ A
        ≤ (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge (Nat.le_ceil A)
      _ = (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N := Real.rpow_natCast _ N
  exact (mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)).trans (hCf hr θ hx m)

/-! ### 4. Poisson summation on $(\mathbb{Z}/r\mathbb{Z}) \times \mathbb{R}$ -/

private noncomputable def intShiftDecay (c : ℝ) (N : ℕ) (m : ℤ) : ℝ :=
  if |(m : ℝ) - c| < 1 then 1 else |(m : ℝ) - c| ^ (-(N : ℝ))

private lemma intShiftDecay_nonneg (c : ℝ) (N : ℕ) (m : ℤ) :
    0 ≤ intShiftDecay c N m := by
  unfold intShiftDecay
  split_ifs
  · exact zero_le_one
  · positivity

private lemma summable_intShiftDecay (c : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Summable (intShiftDecay c N) := by
  rw [← (Equiv.addLeft ⌊c⌋).summable_iff]
  have hfl_le : (⌊c⌋ : ℝ) ≤ c := Int.floor_le c
  have hc_lt : c < (⌊c⌋ : ℝ) + 1 := Int.lt_floor_add_one c
  have hnat_base : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(N : ℝ)) := by
    have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(N : ℝ)) := by
      have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      exact Real.summable_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff 1).mpr h1
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun _ ↦ intShiftDecay_nonneg c N _) (fun k ↦ ?_) hnat_base
    have hge : ((k + 1 : ℕ) : ℝ) ≤ |((⌊c⌋ + (↑(k + 2 : ℕ) : ℤ) : ℤ) : ℝ) - c| := by
      rw [abs_of_nonneg (by push_cast; linarith)]
      push_cast
      linarith
    have hone_le : (1 : ℝ) ≤ |((⌊c⌋ + (↑(k + 2 : ℕ) : ℤ) : ℤ) : ℝ) - c| :=
      (by exact_mod_cast (by omega : 1 ≤ k + 1) : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)).trans hge
    dsimp only [Function.comp_apply, Equiv.coe_addLeft, intShiftDecay]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hone_le)
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr (Nat.cast_nonneg N))
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ intShiftDecay_nonneg c N _) (fun k ↦ ?_) hnat_base
    have hge : ((k + 1 : ℕ) : ℝ) ≤ |((⌊c⌋ + -(↑(k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - c| := by
      rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith)]
      push_cast
      linarith
    have hone_le : (1 : ℝ) ≤ |((⌊c⌋ + -(↑(k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - c| :=
      (by exact_mod_cast (by omega : 1 ≤ k + 1) : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)).trans hge
    dsimp only [Function.comp_apply, Equiv.coe_addLeft, intShiftDecay]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hone_le)
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr (Nat.cast_nonneg N))

/-- Every complex Dirichlet character satisfies $|\chi(a)| \le 1$. -/
theorem norm_dirichletCharacter_le_one {r : ℕ} (χ : DirichletCharacter ℂ r) (a : ZMod r) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hfin : IsOfFinOrder (χ (u : ZMod r)) := by
      simpa using ((Units.coeHom ℂ).comp (MulChar.toUnitHom χ)).isOfFinOrder
        (isOfFinOrder_of_finite u)
    exact hfin.norm_eq_one.le
  · rw [MulChar.map_nonunit _ ha, norm_zero]
    exact zero_le_one

/-- Trivial upper bound $|\hat{f}_{r,\chi}(m/r)| \le 1$ for $r \ge 1$. -/
theorem norm_modTwistFourier_le_one {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    (θ : ℝ) (m : ℤ) :
    ‖modTwistFourier r χ θ m‖ ≤ 1 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [modTwistFourier_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (r : ℝ)⁻¹ *
        ‖∑ t : Fin r, χ (t.val : ZMod r) *
          CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ))‖
      ≤ (r : ℝ)⁻¹ * ∑ t : Fin r, ‖χ (t.val : ZMod r) *
          CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (r : ℝ)⁻¹ * ∑ _t : Fin r, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
        exact norm_dirichletCharacter_le_one χ _
    _ = 1 := by
        simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hr_pos.ne']

/-- **Summability of the Poisson-dual series** for `C^∞` weights supported in `[0, 1]`. -/
theorem summable_modTwistFourier_mul_archTwistFourier {r : ℕ} (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ r) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable fun m : ℤ ↦ modTwistFourier r χ θ m * archTwistFourier w θ x r m := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_norm_archTwistFourier_le hw hsupp 2
  let M : ℝ := 4 * C_f * x * max 1 (2 * (r : ℝ) / x) ^ 2
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_intShiftDecay 0 (by decide : 2 ≤ 2)).mul_left M)
  rw [norm_mul]
  calc
    ‖modTwistFourier r χ θ m‖ * ‖archTwistFourier w θ x r m‖
      ≤ 1 * ‖archTwistFourier w θ x r m‖ :=
        mul_le_mul_of_nonneg_right (norm_modTwistFourier_le_one hr χ θ m) (norm_nonneg _)
    _ = ‖archTwistFourier w θ x r m‖ := one_mul _
    _ ≤ M * intShiftDecay 0 2 m := by
        by_cases hm : |(m : ℝ)| ≤ 2
        · have hdec_ge : (1 / 4 : ℝ) ≤ intShiftDecay 0 2 m := by
            unfold intShiftDecay
            split_ifs with hlt
            · norm_num
            · simp only [sub_zero, not_lt] at hlt ⊢
              have hm_pos : 0 < |(m : ℝ)| := by linarith
              rw [Real.rpow_neg hm_pos.le, Real.rpow_natCast]
              have hsq_le : |(m : ℝ)| ^ 2 ≤ 4 := by nlinarith
              rw [one_div, inv_le_inv₀ (by norm_num) (pow_pos hm_pos 2)]
              exact hsq_le
          have hle2 : ‖archTwistFourier w θ x r m‖ *
              (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ 2 ≤ C_f * x := hCf hr θ hx m
          have hbase : (1 : ℝ) ≤ 1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by
            linarith [show 0 ≤ x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) by positivity]
          have hsq : (1 : ℝ) ≤ (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ 2 := one_le_pow₀ hbase
          have hcf_le : 4 * C_f * x ≤ M := by
            dsimp only [M]
            conv_lhs => rw [← mul_one (4 * C_f * x)]
            exact mul_le_mul_of_nonneg_left (one_le_pow₀ (le_max_left _ _)) (by positivity)
          have hnorm_le : ‖archTwistFourier w θ x r m‖ ≤ C_f * x := by
            nlinarith [norm_nonneg (archTwistFourier w θ x r m)]
          calc
            ‖archTwistFourier w θ x r m‖ ≤ C_f * x := hnorm_le
            _ = (4 * C_f * x) * (1 / 4) := by ring
            _ ≤ M * intShiftDecay 0 2 m :=
                mul_le_mul hcf_le hdec_ge (by norm_num) (by positivity)
        · push Not at hm
          have h2 := hCf hr θ hx m
          have hmax_eq : max (|(m : ℝ)| - 1) 0 = |(m : ℝ)| - 1 := max_eq_left (by linarith)
          rw [hmax_eq] at h2
          have habs_ge : |(m : ℝ)| / 2 ≤ |(m : ℝ)| - 1 := by linarith
          have hbase_ge : |(m : ℝ)| / (2 * (r : ℝ) / x) ≤
              1 + x * (|(m : ℝ)| - 1) / (r : ℝ) := by
            have h1 : |(m : ℝ)| / (2 * (r : ℝ) / x) = x * (|(m : ℝ)| / 2) / (r : ℝ) := by
              field_simp [hr_pos.ne', hx.ne']
            rw [h1]
            have h2' : x * (|(m : ℝ)| / 2) / (r : ℝ) ≤ x * (|(m : ℝ)| - 1) / (r : ℝ) := by
              gcongr
            linarith
          have hsq_ge : (|(m : ℝ)| / (2 * (r : ℝ) / x)) ^ 2 ≤
              (1 + x * (|(m : ℝ)| - 1) / (r : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbase_ge 2
          have hdec : intShiftDecay 0 2 m = |(m : ℝ)| ^ (-2 : ℝ) := by
            unfold intShiftDecay
            split_ifs with hlt
            · simp only [sub_zero] at hlt
              linarith
            · norm_num
          rw [hdec]
          have hrpow : |(m : ℝ)| ^ (-2 : ℝ) = (|(m : ℝ)| ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
              Real.rpow_natCast]
          rw [hrpow]
          have hden_pos : 0 < 2 * (r : ℝ) / x := by positivity
          have hle_max : 2 * (r : ℝ) / x ≤ max 1 (2 * (r : ℝ) / x) := le_max_right _ _
          have hm_pos : 0 < |(m : ℝ)| ^ 2 := by positivity
          have hstep1 : ‖archTwistFourier w θ x r m‖ * (|(m : ℝ)| / (2 * (r : ℝ) / x)) ^ 2 ≤
              C_f * x :=
            (mul_le_mul_of_nonneg_left hsq_ge (norm_nonneg _)).trans h2
          have hstep2 : ‖archTwistFourier w θ x r m‖ * |(m : ℝ)| ^ 2 ≤
              C_f * x * (2 * (r : ℝ) / x) ^ 2 := by
            have hrew : ‖archTwistFourier w θ x r m‖ * |(m : ℝ)| ^ 2 =
                (‖archTwistFourier w θ x r m‖ * (|(m : ℝ)| / (2 * (r : ℝ) / x)) ^ 2) *
                  (2 * (r : ℝ) / x) ^ 2 := by
              field_simp [hden_pos.ne']
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hstep1 (sq_nonneg _)
          have hstep3 : C_f * x * (2 * (r : ℝ) / x) ^ 2 ≤ M := by
            dsimp only [M]
            have hnonneg_base : 0 ≤ C_f * x * (2 * (r : ℝ) / x) ^ 2 := by positivity
            have hle_base : C_f * x * (2 * (r : ℝ) / x) ^ 2 ≤
                C_f * x * max 1 (2 * (r : ℝ) / x) ^ 2 := by gcongr
            nlinarith
          rw [← div_eq_mul_inv, le_div_iff₀ hm_pos]
          linarith

private def finProdIntEquiv {r : ℕ} (hr : 1 ≤ r) : Fin r × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + (r : ℤ) * p.2
  invFun n :=
    (⟨(n % (r : ℤ)).toNat, by
      have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
      have hmod_nn : 0 ≤ n % (r : ℤ) := Int.emod_nonneg n hr0.ne'
      have hmod_lt : n % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos n hr0
      omega⟩, n / (r : ℤ))
  left_inv p := by
    ext
    · simp only
      have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
      have h1 : ((p.1.val : ℤ) + (r : ℤ) * p.2) % (r : ℤ) = (p.1.val : ℤ) := by
        rw [Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast p.1.isLt)]
      rw [h1, Int.toNat_natCast]
    · simp only
      have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
      rw [Int.add_mul_ediv_left _ _ hr0.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast p.1.isLt), zero_add]
  right_inv n := by
    simp only
    have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n hr0.ne'), Int.emod_add_mul_ediv]

private lemma contDiff_archTwistFn {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiff ℝ ∞ (archTwistFn w θ x) := by
  have _ := hx
  rw [show archTwistFn w θ x = fun t : ℝ ↦ (w (t / x) : ℂ) * CircleMethod.stdExp (t * θ) from
    funext (archTwistFn_def w θ x)]
  refine (Complex.ofRealCLM.contDiff.comp (hw.comp (contDiff_id.div_const x))).mul ?_
  rw [show (fun t : ℝ ↦ CircleMethod.stdExp (t * θ)) =
      fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((t * θ : ℝ) : ℂ)) from
    funext fun t ↦ CircleMethod.stdExp_def (t * θ)]
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)))

private lemma hasCompactSupport_archTwistFn {w : ℝ → ℝ} (hsupp : tsupport w ⊆ Set.Icc 0 1)
    (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasCompactSupport (archTwistFn w θ x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := x)) ?_
  intro t ht
  rw [Function.mem_support, archTwistFn_def, mul_ne_zero_iff] at ht
  have hwt : w (t / x) ≠ 0 := fun h0 ↦ ht.1 (by simp [h0])
  have hmem := support_subset_Icc_of_tsupport_subset hsupp hwt
  rw [Set.mem_Icc, le_div_iff₀ hx, div_le_iff₀ hx, zero_mul, one_mul] at hmem
  exact hmem

private lemma fourier_archTwistFn_shift_dilate {w : ℝ → ℝ} {x : ℝ} (_hx : 0 < x)
    {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) (t : Fin r) (q : ℤ) :
    𝓕 (fun y : ℝ ↦ archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * y)) (q : ℝ) =
      (r : ℂ)⁻¹ * CircleMethod.stdExp (((q : ℝ) * (t.val : ℝ)) / (r : ℝ)) *
        archTwistFourier w θ x r q := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrew1 :
      𝓕 (fun y : ℝ ↦ archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * y)) (q : ℝ) =
      ∫ y : ℝ, archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * y) *
        CircleMethod.stdExp (-((r : ℝ) * y) * ((q : ℝ) / (r : ℝ))) := by
    rw [Real.fourier_eq]
    congr 1 with y
    rw [Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply, CircleMethod.stdExp_def]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrC]
  have hcov_mul := MeasureTheory.Measure.integral_comp_mul_left
    (fun s : ℝ ↦ archTwistFn w (approxRem r θ) x ((t.val : ℝ) + s) *
      CircleMethod.stdExp (-s * ((q : ℝ) / (r : ℝ)))) (r : ℝ)
  have hcov_add := MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume)
    (fun s : ℝ ↦ archTwistFn w (approxRem r θ) x ((t.val : ℝ) + s) *
      CircleMethod.stdExp (-s * ((q : ℝ) / (r : ℝ)))) (-(t.val : ℝ))
  calc
    𝓕 (fun y : ℝ ↦ archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * y)) (q : ℝ)
      = ∫ y : ℝ, archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * y) *
            CircleMethod.stdExp (-((r : ℝ) * y) * ((q : ℝ) / (r : ℝ))) := hrew1
    _ = |(r : ℝ)⁻¹| •
          ∫ s : ℝ, archTwistFn w (approxRem r θ) x ((t.val : ℝ) + s) *
            CircleMethod.stdExp (-s * ((q : ℝ) / (r : ℝ))) := hcov_mul
    _ = (r : ℂ)⁻¹ *
          ∫ s : ℝ, archTwistFn w (approxRem r θ) x ((t.val : ℝ) + s) *
            CircleMethod.stdExp (-s * ((q : ℝ) / (r : ℝ))) := by
          rw [abs_inv, abs_of_pos hr_pos, Complex.real_smul, Complex.ofReal_inv,
            Complex.ofReal_natCast]
    _ = (r : ℂ)⁻¹ *
          ∫ u : ℝ, archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (-(t.val : ℝ) + u)) *
            CircleMethod.stdExp (-(-(t.val : ℝ) + u) * ((q : ℝ) / (r : ℝ))) := by
          rw [← hcov_add]
    _ = (r : ℂ)⁻¹ *
          ∫ u : ℝ, CircleMethod.stdExp (((q : ℝ) * (t.val : ℝ)) / (r : ℝ)) *
            ((w (u / x) : ℂ) * CircleMethod.stdExp ((approxRem r θ - (q : ℝ) / (r : ℝ)) * u)) := by
          congr 2 with u
          rw [add_neg_cancel_left, archTwistFn_def, mul_assoc, ← CircleMethod.stdExp_add,
            mul_left_comm (CircleMethod.stdExp _), ← CircleMethod.stdExp_add]
          congr 2
          field_simp [hr_pos.ne']
          ring
    _ = (r : ℂ)⁻¹ * CircleMethod.stdExp (((q : ℝ) * (t.val : ℝ)) / (r : ℝ)) *
          archTwistFourier w θ x r q := by
          rw [MeasureTheory.integral_const_mul, archTwistFourier_def, mul_assoc]

private lemma weightedMixedCharSum_eq_tsum_modTwist_archTwist {r : ℕ} (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ r) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    weightedMixedCharSum χ w θ x =
      ∑' n : ℤ, modTwistFn r χ θ n * archTwistFn w (approxRem r θ) x n := by
  have hterm_eq (n : ℕ) :
      modTwistFn r χ θ (n : ℤ) * archTwistFn w (approxRem r θ) x (n : ℤ) =
        χ n * CircleMethod.stdExp ((n : ℝ) * θ) * (w ((n : ℝ) / x) : ℂ) := by
    rw [modTwistFn_def, archTwistFn_def, Int.cast_natCast]
    have hθ := eq_approxNum_div_add_approxRem hr θ
    calc
      χ (n : ZMod r) * CircleMethod.stdExp ((approxNum r θ : ℝ) * (n : ℝ) / (r : ℝ)) *
          ((w ((n : ℝ) / x) : ℂ) * CircleMethod.stdExp ((n : ℝ) * approxRem r θ))
        = χ (n : ZMod r) * (CircleMethod.stdExp ((approxNum r θ : ℝ) * (n : ℝ) / (r : ℝ)) *
            CircleMethod.stdExp ((n : ℝ) * approxRem r θ)) * (w ((n : ℝ) / x) : ℂ) := by ring
      _ = χ (n : ZMod r) *
            CircleMethod.stdExp ((n : ℝ) * ((approxNum r θ : ℝ) / r + approxRem r θ)) *
            (w ((n : ℝ) / x) : ℂ) := by
          rw [← CircleMethod.stdExp_add]
          congr 3
          ring
      _ = χ n * CircleMethod.stdExp ((n : ℝ) * θ) * (w ((n : ℝ) / x) : ℂ) := by
          rw [← hθ]
  have hsupp_int :
      Function.support (fun n : ℤ ↦ modTwistFn r χ θ n * archTwistFn w (approxRem r θ) x n) ⊆
        (((Finset.Icc 1 ⌊x⌋₊).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) := by
    intro n hn
    rw [Function.mem_support, modTwistFn_def, archTwistFn_def, mul_ne_zero_iff] at hn
    have hwn : w ((n : ℝ) / x) ≠ 0 := fun h0 ↦ hn.2 (by simp [h0])
    have hpos_n : 0 < n := by
      by_contra hle
      have hdiv_le : (n : ℝ) / x ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega)) hx.le
      exact hwn (weight_eq_zero_of_nonpos hw hsupp hdiv_le)
    have hle_x : (n : ℝ) ≤ x := by
      by_contra hgt
      push Not at hgt
      have hdiv_ge : 1 ≤ (n : ℝ) / x := (one_le_div hx).mpr hgt.le
      exact hwn (weight_eq_zero_of_one_le hw hsupp hdiv_ge)
    refine Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩)
    · rw [Nat.le_floor_iff hx.le]
      have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n)
      rwa [hcast]
    · exact Int.toNat_of_nonneg (by omega)
  rw [tsum_eq_sum (s := (Finset.Icc 1 ⌊x⌋₊).image (Nat.cast : ℕ → ℤ)) fun n hn ↦ by
    by_contra hne
    exact hn (Finset.mem_coe.mp (hsupp_int (Function.mem_support.mpr hne)))]
  rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective hab), weightedMixedCharSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ (hterm_eq n).symm

/-- **Poisson summation formula**: for $r \ge 1$, a $C^\infty$ weight $w$
supported in $[0, 1]$, $x > 0$, $\theta \in \mathbb{R}$, and $\chi \bmod r$,
$$\sum_{1 \le n \le x} \chi(n)\, e(n\theta)\, w(n/x) =
\sum_{m \in \mathbb{Z}} \hat{f}_{r,\chi}(m/r)\, \hat{f}_\infty(m/r).$$ -/
theorem weightedMixedCharSum_eq_tsum_fourier {r : ℕ} (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ r) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    weightedMixedCharSum χ w θ x =
      ∑' m : ℤ, modTwistFourier r χ θ m * archTwistFourier w θ x r m := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [weightedMixedCharSum_eq_tsum_modTwist_archTwist hr χ hw hsupp θ hx]
  rw [← (finProdIntEquiv hr).tsum_eq]
  have hsplit_term (p : Fin r × ℤ) :
      modTwistFn r χ θ (finProdIntEquiv hr p) *
        archTwistFn w (approxRem r θ) x (finProdIntEquiv hr p) =
      (χ (p.1.val : ZMod r) *
        CircleMethod.stdExp ((approxNum r θ : ℝ) * (p.1.val : ℝ) / (r : ℝ))) *
        archTwistFn w (approxRem r θ) x ((p.1.val : ℝ) + (r : ℝ) * (p.2 : ℝ)) := by
    simp only [finProdIntEquiv, Equiv.coe_fn_mk, modTwistFn_def, Int.cast_add, Int.cast_natCast,
      Int.cast_mul]
    have hχ_eq : χ ((p.1.val : ZMod r) + (r : ZMod r) * (p.2 : ZMod r)) = χ (p.1.val : ZMod r) := by
      simp
    have hexp_eq :
        CircleMethod.stdExp
            ((approxNum r θ : ℝ) * ((p.1.val : ℝ) + (r : ℝ) * (p.2 : ℝ)) / (r : ℝ)) =
          CircleMethod.stdExp ((approxNum r θ : ℝ) * (p.1.val : ℝ) / (r : ℝ)) := by
      have harg : (approxNum r θ : ℝ) * ((p.1.val : ℝ) + (r : ℝ) * (p.2 : ℝ)) / (r : ℝ) =
          (approxNum r θ : ℝ) * (p.1.val : ℝ) / (r : ℝ) + ((approxNum r θ * p.2 : ℤ) : ℝ) := by
        push_cast
        field_simp [hr_pos.ne']
      rw [harg, CircleMethod.stdExp_add_intCast]
    rw [hχ_eq, hexp_eq, mul_assoc]
  simp_rw [hsplit_term]
  have hΦ : ∀ t : Fin r,
      ∃ Φ : 𝓢(ℝ, ℂ), (Φ : ℝ → ℂ) =
        fun y : ℝ ↦ archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * y) := by
    intro t
    let φ : ℝ → ℂ := fun y ↦ archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * y)
    have hφ_smooth : ContDiff ℝ ∞ φ :=
      (contDiff_archTwistFn hw (approxRem r θ) hx).comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(t.val : ℝ) / (r : ℝ)) (b := (x - (t.val : ℝ)) / (r : ℝ))) ?_
      intro y hy
      rw [Function.mem_support] at hy
      have hmem : (t.val : ℝ) + (r : ℝ) * y ∈
          Function.support (archTwistFn w (approxRem r θ) x) := hy
      rw [Function.mem_support, archTwistFn_def, mul_ne_zero_iff] at hmem
      have hwy : w (((t.val : ℝ) + (r : ℝ) * y) / x) ≠ 0 := fun h0 ↦ hmem.1 (by simp [h0])
      have hicc := support_subset_Icc_of_tsupport_subset hsupp hwy
      rw [Set.mem_Icc, le_div_iff₀ hx, div_le_iff₀ hx, zero_mul, one_mul] at hicc
      rw [Set.mem_Icc, div_le_iff₀ hr_pos, le_div_iff₀ hr_pos]
      exact ⟨by linarith [hicc.1], by linarith [hicc.2]⟩
    exact ⟨hφ_supp.toSchwartzMap hφ_smooth, funext (hφ_supp.toSchwartzMap_toFun hφ_smooth)⟩
  have hsum_prod : Summable fun p : Fin r × ℤ ↦
      (χ (p.1.val : ZMod r) *
        CircleMethod.stdExp ((approxNum r θ : ℝ) * (p.1.val : ℝ) / (r : ℝ))) *
        archTwistFn w (approxRem r θ) x ((p.1.val : ℝ) + (r : ℝ) * (p.2 : ℝ)) := by
    refine summable_of_ne_finset_zero
      (s := ((Finset.Icc 1 ⌊x⌋₊).image (Nat.cast : ℕ → ℤ)).map
        (finProdIntEquiv hr).symm.toEmbedding) fun p hp ↦ ?_
    by_contra hne
    have harch : archTwistFn w (approxRem r θ) x ((p.1.val : ℝ) + (r : ℝ) * (p.2 : ℝ)) ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, mul_zero])
    rw [archTwistFn_def, mul_ne_zero_iff] at harch
    have hwn : w (((p.1.val : ℝ) + (r : ℝ) * (p.2 : ℝ)) / x) ≠ 0 := fun h0 ↦ harch.1 (by simp [h0])
    set n : ℤ := finProdIntEquiv hr p
    have hn_r : (n : ℝ) = (p.1.val : ℝ) + (r : ℝ) * (p.2 : ℝ) := by
      simp [n, finProdIntEquiv]
    rw [← hn_r] at hwn
    have hpos_n : 0 < n := by
      by_contra hle
      have hdiv_le : (n : ℝ) / x ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega)) hx.le
      exact hwn (weight_eq_zero_of_nonpos hw hsupp hdiv_le)
    have hle_x : (n : ℝ) ≤ x := by
      by_contra hgt
      push Not at hgt
      have hdiv_ge : 1 ≤ (n : ℝ) / x := (one_le_div hx).mpr hgt.le
      exact hwn (weight_eq_zero_of_one_le hw hsupp hdiv_ge)
    apply hp
    rw [Finset.mem_map]
    refine ⟨n, Finset.mem_image.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩,
      Int.toNat_of_nonneg (by omega)⟩, (finProdIntEquiv hr).symm_apply_apply p⟩
    rw [Nat.le_floor_iff hx.le]
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n)
    rwa [hcast]
  rw [hsum_prod.tsum_prod]
  have hpoisson_row (t : Fin r) :
      (∑' ℓ : ℤ,
        (χ (t.val : ZMod r) *
          CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ))) *
          archTwistFn w (approxRem r θ) x ((t.val : ℝ) + (r : ℝ) * (ℓ : ℝ))) =
      ∑' m : ℤ,
        ((r : ℂ)⁻¹ *
          (χ (t.val : ZMod r) *
            CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ)))) *
          archTwistFourier w θ x r m := by
    obtain ⟨Φ, hΦ_eq⟩ := hΦ t
    have hps := SchwartzMap.tsum_eq_tsum_fourier Φ 0
    simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one,
      SchwartzMap.fourier_coe, hΦ_eq] at hps
    rw [tsum_mul_left, hps, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [fourier_archTwistFn_shift_dilate hx hr θ t m]
    have hexp_comb :
        CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ)) *
          CircleMethod.stdExp (((m : ℝ) * (t.val : ℝ)) / (r : ℝ)) =
        CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ)) := by
      rw [← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    calc
      χ (t.val : ZMod r) *
          CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ)) *
          ((r : ℂ)⁻¹ * CircleMethod.stdExp (((m : ℝ) * (t.val : ℝ)) / (r : ℝ)) *
            archTwistFourier w θ x r m)
        = (r : ℂ)⁻¹ * (χ (t.val : ZMod r) *
            (CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ)) *
              CircleMethod.stdExp (((m : ℝ) * (t.val : ℝ)) / (r : ℝ)))) *
            archTwistFourier w θ x r m := by ring
      _ = (r : ℂ)⁻¹ * (χ (t.val : ZMod r) *
            CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ))) *
            archTwistFourier w θ x r m := by rw [hexp_comb]
  simp_rw [hpoisson_row]
  have hsum_dual_row : ∀ t : Fin r,
      Summable fun m : ℤ ↦
        ((r : ℂ)⁻¹ *
          (χ (t.val : ZMod r) *
            CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ)))) *
          archTwistFourier w θ x r m := by
    intro t
    obtain ⟨Φ, hΦ_eq⟩ := hΦ t
    have h1 : Summable fun m : ℤ ↦ (𝓕 Φ) (m : ℝ) :=
      summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
        (((𝓕 Φ).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
    simp_rw [SchwartzMap.fourier_coe, hΦ_eq] at h1
    have h2 := h1.mul_left
      (χ (t.val : ZMod r) * CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ)))
    refine h2.congr fun m ↦ ?_
    rw [fourier_archTwistFn_shift_dilate hx hr θ t m]
    have hexp_comb :
        CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ)) *
          CircleMethod.stdExp (((m : ℝ) * (t.val : ℝ)) / (r : ℝ)) =
        CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ)) := by
      rw [← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    calc
      χ (t.val : ZMod r) *
          CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ)) *
          ((r : ℂ)⁻¹ * CircleMethod.stdExp (((m : ℝ) * (t.val : ℝ)) / (r : ℝ)) *
            archTwistFourier w θ x r m)
        = (r : ℂ)⁻¹ * (χ (t.val : ZMod r) *
            (CircleMethod.stdExp ((approxNum r θ : ℝ) * (t.val : ℝ) / (r : ℝ)) *
              CircleMethod.stdExp (((m : ℝ) * (t.val : ℝ)) / (r : ℝ)))) *
            archTwistFourier w θ x r m := by ring
      _ = (r : ℂ)⁻¹ * (χ (t.val : ZMod r) *
            CircleMethod.stdExp (((approxNum r θ + m : ℤ) : ℝ) * (t.val : ℝ) / (r : ℝ))) *
            archTwistFourier w θ x r m := by rw [hexp_comb]
  rw [tsum_fintype, ← Summable.tsum_finsetSum (fun t _ ↦ hsum_dual_row t)]
  refine tsum_congr fun m ↦ ?_
  rw [modTwistFourier_def, ← Finset.sum_mul, Finset.mul_sum]

/-! ### 5. Gauss-sum evaluation of $\hat{f}_{r,\chi}(m/r)$ -/

/-- Normalized Gauss-sum factor $C(\chi)$ of modulus $\le 1$ for a Dirichlet character
$\chi \bmod r$, equal to $g(\chi, e_r) / \sqrt{r}$ when $\chi \neq 1$ and $-r^{-1/2}$ when
$\chi = 1$. -/
noncomputable def gaussNormFactor {r : ℕ} (χ : DirichletCharacter ℂ r) : ℂ :=
  if h : r = 0 then 0
  else
    let _ : Decidable (χ = 1) := Classical.dec _
    if χ = 1 then -((Real.sqrt r : ℝ) : ℂ)⁻¹
    else
      let _ : NeZero r := ⟨h⟩
      gaussSum χ ZMod.stdAddChar / ((Real.sqrt r : ℝ) : ℂ)

/-- For a prime modulus $r$, $|C(\chi)| \le 1$. -/
theorem norm_gaussNormFactor_le_one {r : ℕ} (hr : r.Prime) (χ : DirichletCharacter ℂ r) :
    ‖gaussNormFactor χ‖ ≤ 1 := by
  have hr_ne : r ≠ 0 := hr.ne_zero
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hr_pos.le]
    exact_mod_cast hr.one_le
  simp only [gaussNormFactor, hr_ne, ↓reduceDIte]
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsqrt_pos]
    exact inv_le_one_of_one_le₀ hsqrt_ge_one
  · rw [ite_eq_right hχ]
    let _ : NeZero r := ⟨hr_ne⟩
    have hprim : χ.IsPrimitive := by
      rw [isPrimitive_def]
      rcases hr.eq_one_or_self_of_dvd (conductor χ) (conductor_dvd_level χ) with h1 | hself
      · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) hχ
      · exact hself
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
      hprim.norm_gaussSum (ZMod.isPrimitive_stdAddChar r), div_self hsqrt_pos.ne']

private lemma fin_val_eq_finEquiv {r : ℕ} [NeZero r] (t : Fin r) :
    (t.val : ZMod r) = (ZMod.finEquiv r).toEquiv t := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne r) with ⟨m', rfl⟩
  exact Fin.cast_val_eq_self t

private lemma modTwistFourier_eq_inv_mul_gaussSum {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (θ : ℝ) (m : ℤ) :
    modTwistFourier r χ θ m =
      (r : ℂ)⁻¹ *
        gaussSum χ (ZMod.stdAddChar.mulShift ((approxNum r θ + m : ℤ) : ZMod r)) := by
  rw [modTwistFourier_def]
  congr 1
  rw [gaussSum, ← (ZMod.finEquiv r).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [fin_val_eq_finEquiv, AddChar.mulShift_apply]
  congr 1
  have hcast : ((approxNum r θ + m : ℤ) : ZMod r) * (ZMod.finEquiv r).toEquiv t =
      (((approxNum r θ + m) * (t.val : ℤ) : ℤ) : ZMod r) := by
    rw [← fin_val_eq_finEquiv]
    push_cast
    rfl
  rw [hcast, ← CircleMethod.stdExp_div_eq_stdAddChar]
  congr 1
  push_cast
  ring

/-- **Gauss-sum identity**: for prime $r$ and $k + m \not\equiv 0 \pmod r$,
$\hat{f}_{r,\chi}(m/r) = \chi(k + m)^{-1} \frac{C(\chi)}{r^{1/2}}$. -/
theorem modTwistFourier_eq_of_not_dvd {r : ℕ} (hr : r.Prime) (χ : DirichletCharacter ℂ r)
    (θ : ℝ) (m : ℤ) (hdvd : ¬ ((r : ℤ) ∣ approxNum r θ + m)) :
    modTwistFourier r χ θ m =
      χ ((approxNum r θ + m : ℤ) : ZMod r)⁻¹ * (gaussNormFactor χ / Real.sqrt r) := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr_ne : r ≠ 0 := hr.ne_zero
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hsqrt_ne : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
  have hsqrt_sq : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le, Complex.ofReal_natCast]
  let a : ZMod r := ((approxNum r θ + m : ℤ) : ZMod r)
  have ha_ne : a ≠ 0 := by
    intro ha0
    exact hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (approxNum r θ + m) r).mp ha0)
  have ha_unit : IsUnit a := ha_ne.isUnit
  have hχ_inv : χ a⁻¹ = χ⁻¹ a := by
    obtain ⟨u, hu⟩ := ha_unit
    rw [← hu, ← Units.val_inv_eq_inv_val, MulChar.inv_apply_unit]
  rw [modTwistFourier_eq_inv_mul_gaussSum]
  simp only [gaussNormFactor, hr_ne, ↓reduceDIte]
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ]
    subst hχ
    have hunit_a : (1 : DirichletCharacter ℂ r) a⁻¹ = 1 :=
      MulChar.one_apply (ha_unit.inv)
    rw [hunit_a, one_mul]
    have hgs_one :
        gaussSum (1 : DirichletCharacter ℂ r) (ZMod.stdAddChar.mulShift a) = -1 := by
      have hfull : ∑ x : ZMod r, (ZMod.stdAddChar.mulShift a) x = 0 :=
        AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar r) ha_ne)
      rw [gaussSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod r))]
      have hzero_term :
          (1 : DirichletCharacter ℂ r) (0 : ZMod r) * (ZMod.stdAddChar.mulShift a) 0 = 0 := by
        rw [MulChar.map_nonunit _ not_isUnit_zero, zero_mul]
      have herase_sum :
          ∑ x ∈ Finset.univ.erase (0 : ZMod r),
            (1 : DirichletCharacter ℂ r) x * (ZMod.stdAddChar.mulShift a) x =
          ∑ x ∈ Finset.univ.erase (0 : ZMod r), (ZMod.stdAddChar.mulShift a) x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_ne : x ≠ 0 := (Finset.mem_erase.mp hx).1
        rw [MulChar.one_apply hx_ne.isUnit, one_mul]
      rw [hzero_term, zero_add, herase_sum]
      have h0_val : (ZMod.stdAddChar.mulShift a) 0 = 1 := AddChar.map_zero_eq_one _
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod r)), h0_val] at hfull
      linear_combination hfull
    rw [hgs_one, mul_neg_one, ← hsqrt_sq]
    field_simp [hsqrt_ne]
  · rw [ite_eq_right hχ]
    have hprim : χ.IsPrimitive := by
      rw [isPrimitive_def]
      rcases hr.eq_one_or_self_of_dvd (conductor χ) (conductor_dvd_level χ) with h1 | hself
      · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) hχ
      · exact hself
    rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim a, hχ_inv, ← hsqrt_sq]
    field_simp [hsqrt_ne]

/-- **Congruent residue-class formula for the principal character**: for prime
$r$ and $k + m \equiv 0 \pmod r$, $\hat{f}_{r,1}(m/r) = (r - 1)/r$. -/
theorem modTwistFourier_one_eq_of_dvd {r : ℕ} (hr : r.Prime) (θ : ℝ) (m : ℤ)
    (hdvd : (r : ℤ) ∣ approxNum r θ + m) :
    modTwistFourier r 1 θ m = (((r : ℝ) - 1 : ℝ) : ℂ) / (r : ℂ) := by
  let _ : Fact r.Prime := ⟨hr⟩
  have ha0 : ((approxNum r θ + m : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (approxNum r θ + m) r).mpr hdvd
  rw [modTwistFourier_eq_inv_mul_gaussSum]
  have hshift0 : ZMod.stdAddChar.mulShift ((approxNum r θ + m : ℤ) : ZMod r) = 1 := by
    rw [ha0, AddChar.mulShift_zero]
  rw [hshift0, gaussSum]
  simp only [one_apply, mul_one]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod r)),
    MulChar.map_nonunit _ not_isUnit_zero, zero_add]
  have herase : ∑ x ∈ Finset.univ.erase (0 : ZMod r), (1 : DirichletCharacter ℂ r) x =
      ((r - 1 : ℕ) : ℂ) := by
    have h1 : ∑ x ∈ Finset.univ.erase (0 : ZMod r), (1 : DirichletCharacter ℂ r) x =
        ∑ _x ∈ Finset.univ.erase (0 : ZMod r), (1 : ℂ) :=
      Finset.sum_congr rfl fun x hx ↦ MulChar.one_apply (Finset.mem_erase.mp hx).1.isUnit
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  rw [herase, Nat.cast_sub hr.one_le, Nat.cast_one]
  push_cast
  ring

/-- **Congruent residue-class vanishing for non-principal characters**: for
prime $r$, $\chi \neq 1$, and $k + m \equiv 0 \pmod r$, $\hat{f}_{r,\chi}(m/r) = 0$. -/
theorem modTwistFourier_eq_zero_of_dvd_of_ne_one {r : ℕ} (hr : r.Prime)
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) (θ : ℝ) (m : ℤ)
    (hdvd : (r : ℤ) ∣ approxNum r θ + m) :
    modTwistFourier r χ θ m = 0 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have ha0 : ((approxNum r θ + m : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (approxNum r θ + m) r).mpr hdvd
  rw [modTwistFourier_eq_inv_mul_gaussSum]
  have hshift0 : ZMod.stdAddChar.mulShift ((approxNum r θ + m : ℤ) : ZMod r) = 1 := by
    rw [ha0, AddChar.mulShift_zero]
  rw [hshift0, gaussSum]
  simp only [one_apply, mul_one]
  rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-! ### 6. Decay of the congruent residue-class tail -/

private lemma approxRem_sub_neg_approxNum_add_mul_div {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) (q : ℤ) :
    approxRem r θ - ((-approxNum r θ + q * (r : ℤ) : ℤ) : ℝ) / (r : ℝ) = θ - (q : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [approxRem_def]
  push_cast
  field_simp [hr_pos.ne']
  ring

/-- **Congruent residue-class tail bound**: for irrational $\theta$, a
$C^\infty$ weight $w$ supported in $[0, 1]$, and $N \ge 2$, there exists $C_k > 0$ depending only
on $w$, $\theta$, and $N$ such that
$\left|\sum_{q \in \mathbb{Z}} \hat{f}_{r,\chi}((-k + qr)/r)\, \hat{f}_\infty((-k + qr)/r)\right|
\le C_k x^{1 - N}$ for every prime $r$, character $\chi \bmod r$, and $x \ge 1$. -/
theorem exists_norm_tsum_congr_neg_approxNum_le {θ : ℝ} (hθ : Irrational θ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {r : ℕ}, r.Prime → ∀ (χ : DirichletCharacter ℂ r) {x : ℝ}, 1 ≤ x →
        ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ≤
          C_k * x ^ (1 - (N : ℤ)) := by
  let wC : ℝ → ℂ := fun u ↦ (w u : ℂ)
  have hwC : ContDiff ℝ ∞ wC := Complex.ofRealCLM.contDiff.comp hw
  have hsuppC : HasCompactSupport wC :=
    (hasCompactSupport_of_tsupport_subset_Icc hsupp).comp_left Complex.ofReal_zero
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := TauCeti.exists_norm_pow_mul_norm_fourier_le hwC hsuppC N
  let δ : ℝ := min (θ - (⌊θ⌋ : ℝ)) ((⌊θ⌋ : ℝ) + 1 - θ)
  have hδ_pos : 0 < δ := by
    have hne_fl : (⌊θ⌋ : ℝ) ≠ θ := fun h ↦ hθ ⟨⌊θ⌋, h⟩
    have hne_ceil : ((⌊θ⌋ + 1 : ℤ) : ℝ) ≠ θ := fun h ↦ hθ ⟨(⌊θ⌋ + 1 : ℤ), h⟩
    have hlt1 : (⌊θ⌋ : ℝ) < θ := lt_of_le_of_ne (Int.floor_le θ) hne_fl
    have hlt2 : θ < (⌊θ⌋ : ℝ) + 1 := Int.lt_floor_add_one θ
    push_cast at hne_ceil
    exact lt_min (by linarith) (by linarith)
  have hdist_ge : ∀ q : ℤ, δ ≤ |(q : ℝ) - θ| := by
    intro q
    rcases le_or_gt q ⌊θ⌋ with hq | hq
    · have hq_real : (q : ℝ) ≤ (⌊θ⌋ : ℝ) := by exact_mod_cast hq
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Int.floor_le θ])]
      exact (min_le_left _ _).trans (by linarith)
    · have hq1 : (⌊θ⌋ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : ⌊θ⌋ + 1 ≤ q)
      rw [abs_of_nonneg (by linarith [Int.lt_floor_add_one θ])]
      exact (min_le_right _ _).trans (by linarith)
  let K : ℝ := (min 1 δ)⁻¹ ^ N
  have hK_pos : 0 < K := pow_pos (inv_pos.mpr (lt_min zero_lt_one hδ_pos)) N
  have hdecay_dom : ∀ q : ℤ, |(q : ℝ) - θ| ^ (-(N : ℝ)) ≤ K * intShiftDecay θ N q := by
    intro q
    have hq_pos : 0 < |(q : ℝ) - θ| := lt_of_lt_of_le hδ_pos (hdist_ge q)
    unfold intShiftDecay
    split_ifs with hlt
    · rw [mul_one, show -(N : ℝ) = -((N : ℕ) : ℝ) by rfl, Real.rpow_neg hq_pos.le,
        Real.rpow_natCast, ← inv_pow]
      have hmin_le : min 1 δ ≤ |(q : ℝ) - θ| := (min_le_right 1 δ).trans (hdist_ge q)
      exact pow_le_pow_left₀ (inv_nonneg.mpr hq_pos.le)
        (inv_anti₀ (lt_min zero_lt_one hδ_pos) hmin_le) N
    · have hK_ge_one : 1 ≤ K :=
        one_le_pow₀ ((one_le_inv₀ (lt_min zero_lt_one hδ_pos)).mpr (min_le_left 1 δ))
      exact le_mul_of_one_le_left (Real.rpow_nonneg hq_pos.le _) hK_ge_one
  have hsum_dom : Summable fun q : ℤ ↦ (C₀ * K) * intShiftDecay θ N q :=
    (summable_intShiftDecay θ hN).mul_left (C₀ * K)
  let S_dom : ℝ := ∑' q : ℤ, (C₀ * K) * intShiftDecay θ N q
  have hS_dom_pos : 0 < S_dom := by
    have h0_pos : 0 < (C₀ * K) * intShiftDecay θ N 0 := by
      have : 0 < intShiftDecay θ N 0 := by
        unfold intShiftDecay
        split_ifs
        · exact zero_lt_one
        · exact Real.rpow_pos_of_pos (lt_of_lt_of_le hδ_pos (hdist_ge 0)) _
      positivity
    exact h0_pos.trans_le (Summable.le_tsum hsum_dom 0 fun q _ ↦
      mul_nonneg (by positivity) (intShiftDecay_nonneg θ N q))
  refine ⟨S_dom, hS_dom_pos, ?_⟩
  intro r hr χ x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hterm_le : ∀ q : ℤ,
      ‖modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
        archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ≤
        x ^ (1 - (N : ℤ)) * ((C₀ * K) * intShiftDecay θ N q) := by
    intro q
    rw [norm_mul]
    have hmod_le :
        ‖modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ))‖ ≤ 1 :=
      norm_modTwistFourier_le_one hr.one_le χ θ _
    have hfreq_id :
        x * (((-approxNum r θ + q * (r : ℤ) : ℤ) : ℝ) / (r : ℝ) - approxRem r θ) =
          x * ((q : ℝ) - θ) := by
      have h := approxRem_sub_neg_approxNum_add_mul_div hr.one_le θ q
      calc
        x * (((-approxNum r θ + q * (r : ℤ) : ℤ) : ℝ) / (r : ℝ) - approxRem r θ)
          = -(x * (approxRem r θ - ((-approxNum r θ + q * (r : ℤ) : ℤ) : ℝ) / (r : ℝ))) := by
              ring
        _ = -(x * (θ - (q : ℝ))) := by rw [h]
        _ = x * ((q : ℝ) - θ) := by ring
    have harch_eq :
        ‖archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ =
          x * ‖𝓕 wC (x * ((q : ℝ) - θ))‖ := by
      rw [archTwistFourier_eq_fourier w θ hx_pos r _, hfreq_id, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx_pos]
    have hq_pos : 0 < |(q : ℝ) - θ| := lt_of_lt_of_le hδ_pos (hdist_ge q)
    have hxq_pos : 0 < x * |(q : ℝ) - θ| := mul_pos hx_pos hq_pos
    have hfourier_le :
        ‖𝓕 wC (x * ((q : ℝ) - θ))‖ ≤
          C₀ * (x ^ (-(N : ℤ)) * |(q : ℝ) - θ| ^ (-(N : ℝ))) := by
      have hb := hC₀ (x * ((q : ℝ) - θ))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx_pos] at hb
      have hpow_pos : 0 < (x * |(q : ℝ) - θ|) ^ N := pow_pos hxq_pos N
      rw [mul_comm] at hb
      rw [← le_div_iff₀ hpow_pos] at hb
      refine hb.trans_eq ?_
      rw [mul_pow, div_eq_mul_inv, mul_inv, zpow_neg, zpow_natCast,
        show -(N : ℝ) = -((N : ℕ) : ℝ) by rfl, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
    have hzpow_id : x * x ^ (-(N : ℤ)) = x ^ (1 - (N : ℤ)) := by
      conv_lhs => arg 1; rw [← zpow_one x]
      rw [← zpow_add₀ hx_pos.ne', sub_eq_add_neg]
    calc
      ‖modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ))‖ *
          ‖archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖
        ≤ 1 * (x * ‖𝓕 wC (x * ((q : ℝ) - θ))‖) := by
          rw [← harch_eq]
          exact mul_le_mul_of_nonneg_right hmod_le (norm_nonneg _)
      _ = x * ‖𝓕 wC (x * ((q : ℝ) - θ))‖ := one_mul _
      _ ≤ x * (C₀ * (x ^ (-(N : ℤ)) * |(q : ℝ) - θ| ^ (-(N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hfourier_le hx_pos.le
      _ = x ^ (1 - (N : ℤ)) * (C₀ * |(q : ℝ) - θ| ^ (-(N : ℝ))) := by
          rw [← hzpow_id]
          ring
      _ ≤ x ^ (1 - (N : ℤ)) * (C₀ * (K * intShiftDecay θ N q)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hdecay_dom q) hC₀_pos.le) (zpow_nonneg hx_pos.le _)
      _ = x ^ (1 - (N : ℤ)) * ((C₀ * K) * intShiftDecay θ N q) := by ring
  have hsum_maj : Summable fun q : ℤ ↦ x ^ (1 - (N : ℤ)) * ((C₀ * K) * intShiftDecay θ N q) :=
    hsum_dom.mul_left _
  calc
    ‖∑' q : ℤ,
        modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
          archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖
      ≤ ∑' q : ℤ,
          ‖modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ :=
        norm_tsum_le_tsum_norm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_maj)
    _ ≤ ∑' q : ℤ, x ^ (1 - (N : ℤ)) * ((C₀ * K) * intShiftDecay θ N q) :=
        Summable.tsum_le_tsum hterm_le
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_maj) hsum_maj
    _ = x ^ (1 - (N : ℤ)) * S_dom := tsum_mul_left
    _ = S_dom * x ^ (1 - (N : ℤ)) := mul_comm _ _

/-- **Congruent residue-class tail bound (`\label{eqn: m=k}`, real exponent $A > 1$)**: for
irrational $\theta$, a $C^\infty$ weight $w$ supported in $[0, 1]$, and real $A > 1$, there exists
$C_k > 0$ depending only on $w$, $\theta$, and $A$ such that
$\left|\sum_{q \in \mathbb{Z}} \hat{f}_{r,\chi}((-k + qr)/r)\, \hat{f}_\infty((-k + qr)/r)\right|
\le C_k x^{1 - A}$ for every prime $r$, character $\chi \bmod r$, and $x \ge 1$. -/
theorem exists_norm_tsum_congr_neg_approxNum_rpow_le {θ : ℝ} (hθ : Irrational θ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    {A : ℝ} (hA : 1 < A) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {r : ℕ}, r.Prime → ∀ (χ : DirichletCharacter ℂ r) {x : ℝ}, 1 ≤ x →
        ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ≤
          C_k * x ^ (1 - A) := by
  let N : ℕ := ⌈A⌉₊
  have hN : 2 ≤ N := Nat.lt_ceil.mpr (by exact_mod_cast hA)
  obtain ⟨C_k, hCk_pos, hCk⟩ := exists_norm_tsum_congr_neg_approxNum_le hθ hw hsupp hN
  refine ⟨C_k, hCk_pos, fun {r} hr χ {x} hx ↦ ?_⟩
  have hpow_le : x ^ (1 - (N : ℤ)) ≤ x ^ (1 - A) := by
    have hAN : A ≤ (N : ℝ) := Nat.le_ceil A
    calc
      x ^ (1 - (N : ℤ))
        = x ^ (((1 - (N : ℤ) : ℤ) : ℝ)) := (Real.rpow_intCast x (1 - (N : ℤ))).symm
      _ = x ^ (1 - (N : ℝ)) := by push_cast; rfl
      _ ≤ x ^ (1 - A) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact (hCk hr χ hx).trans (mul_le_mul_of_nonneg_left hpow_le hCk_pos.le)

/-- **Congruent residue-class tail bound with $(r - 1)^{-1}$ factor (`\label{eqn: m=k}`,
$\sqrt{r} \le x$)**: throughout Section 3's standing regime $\sqrt{r} \le x$, applying
`exists_norm_tsum_congr_neg_approxNum_rpow_le` at exponent $A + 2 > 1$ yields
$\|\sum_{m \equiv -k \bmod r} \hat{f}_{r,\chi}(m/r) \hat{f}_\infty(m/r)\| \le C_k x^{1 - A} /
(r - 1)$, showing that the right-hand bound printed in `\eqref{eqn: m=k}` holds in Section 3 even
though the middle equality has coefficient $(r - 1)/r$ rather than $1/(r - 1)$. -/
theorem exists_norm_tsum_congr_neg_approxNum_rpow_div_sub_one_le {θ : ℝ} (hθ : Irrational θ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    {A : ℝ} (hA : 1 < A) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {r : ℕ}, r.Prime → ∀ (χ : DirichletCharacter ℂ r) {x : ℝ}, Real.sqrt r ≤ x →
        ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ≤
          C_k * x ^ (1 - A) / ((r : ℝ) - 1) := by
  obtain ⟨C_k, hCk_pos, hCk⟩ :=
    exists_norm_tsum_congr_neg_approxNum_rpow_le hθ hw hsupp (A := A + 2) (by linarith)
  refine ⟨C_k, hCk_pos, fun {r} hr χ {x} hx_lo ↦ ?_⟩
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hx_sq : (r : ℝ) ≤ x ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg r) hx_lo 2
    rwa [Real.sq_sqrt hr_pos.le] at hsq
  have hx1 : 1 ≤ x := by
    have h1r : (1 : ℝ) ≤ Real.sqrt r := by
      rw [Real.one_le_sqrt]
      linarith
    exact h1r.trans hx_lo
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hbd := hCk hr χ hx1
  have hpow_eq : x ^ (1 - (A + 2)) = x ^ (1 - A) / x ^ 2 := by
    have heq : 1 - (A + 2) = (1 - A) - 2 := by ring
    rw [heq, Real.rpow_sub hx_pos, Real.rpow_two]
  have hr_le_x2 : (r : ℝ) - 1 ≤ x ^ 2 := by linarith
  have hdiv_le : x ^ (1 - A) / x ^ 2 ≤ x ^ (1 - A) / ((r : ℝ) - 1) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) hr1_pos hr_le_x2
  calc
    ‖∑' q : ℤ,
        modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
          archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖
      ≤ C_k * x ^ (1 - (A + 2)) := hbd
    _ = C_k * (x ^ (1 - A) / x ^ 2) := by rw [hpow_eq]
    _ ≤ C_k * (x ^ (1 - A) / ((r : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hdiv_le hCk_pos.le
    _ = C_k * x ^ (1 - A) / ((r : ℝ) - 1) := mul_div_assoc' _ _ _

/-- **Counterexample to the literal coefficient in `\eqref{eqn: m=k}` (`main.tex:511`)**: under
all standing hypotheses ($w$ smooth on $[0, 1]$ with $\int_0^1 w^2 > 0$, irrational $\theta \in
(0, 1)$ satisfying `\eqref{1.4}`, prime $r$, and $\sqrt{r} \le x \le r$), evaluated at
`w = smoothUnitBump`, $\theta = \sqrt{2} - 1$, $r = 3$, $x = 2$, and $\chi = 1$, the printed
middle coefficient $(r - 1)^{-1}$ disagrees with the true coefficient $(r - 1) / r$. -/
theorem eqn_m_eq_k_literal_counterexample :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ tsupport w ⊆ Set.Icc 0 1 ∧
      0 < ∫ t in (0 : ℝ)..1, (w t) ^ 2 ∧
      ∃ θ C : ℝ, Irrational θ ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
        (∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
          Real.distInt ((q : ℝ) * θ)) ∧
        ∃ r : ℕ, r.Prime ∧ ∃ x : ℝ, Real.sqrt (r : ℝ) ≤ x ∧ x ≤ (r : ℝ) ∧
          (∑' q : ℤ,
            modTwistFourier r (1 : DirichletCharacter ℂ r) θ (-approxNum r θ + q * (r : ℤ)) *
              archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))) ≠
            (((r : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
              ∑' q : ℤ, archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ)) := by
  let θ : ℝ := Real.sqrt 2 - 1
  have hw : ContDiff ℝ ∞ smoothUnitBump := contDiff_smoothUnitBump
  have hsupp : tsupport smoothUnitBump ⊆ Set.Icc 0 1 := tsupport_smoothUnitBump_subset
  have hpos : 0 < ∫ t in (0 : ℝ)..1, (smoothUnitBump t) ^ 2 :=
    intervalIntegral_smoothUnitBump_sq_pos
  have hθ_irr : Irrational θ := by
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q + 1, by dsimp [θ] at hq; push_cast; linarith⟩
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  obtain ⟨C, hC_pos, hC⟩ := exists_exp_le_distInt_mul_sqrt_two
  have hθ_dioph : ∀ q : ℕ, 1 ≤ q →
      C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤ Real.distInt ((q : ℝ) * θ) := by
    intro q hq
    have hshift : (q : ℝ) * θ = (q : ℝ) * Real.sqrt 2 - ((q : ℤ) : ℝ) := by
      dsimp [θ]; push_cast; ring
    rw [hshift, Real.distInt_sub_intCast]
    exact hC q hq
  have htsum_arch : ∀ {r : ℕ}, r.Prime →
      (∑' q : ℤ, archTwistFourier smoothUnitBump θ 2 r (-approxNum r θ + q * (r : ℤ))) =
        CircleMethod.stdExp θ := by
    intro r hr
    let φ : ℝ → ℂ := archTwistFn smoothUnitBump θ 2
    have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_archTwistFn hw θ (by norm_num)
    have hφ_supp : HasCompactSupport φ := hasCompactSupport_archTwistFn hsupp θ (by norm_num)
    let Φ : 𝓢(ℝ, ℂ) := hφ_supp.toSchwartzMap hφ_smooth
    have hΦ_eq : (Φ : ℝ → ℂ) = φ := funext (hφ_supp.toSchwartzMap_toFun hφ_smooth)
    have hps := SchwartzMap.tsum_eq_tsum_fourier Φ 0
    simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one,
      SchwartzMap.fourier_coe, hΦ_eq] at hps
    have hfour (q : ℤ) :
        𝓕 φ (q : ℝ) =
          archTwistFourier smoothUnitBump θ 2 r (-approxNum r θ + q * (r : ℤ)) := by
      have h1 : 𝓕 φ (q : ℝ) = ∫ t : ℝ, φ t * CircleMethod.stdExp (-t * (q : ℝ)) := by
        rw [Real.fourier_eq]
        congr 1 with t
        rw [Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply, CircleMethod.stdExp_def]
        congr 2
        simp only [RCLike.inner_apply, conj_trivial]
        push_cast
        ring
      rw [h1, archTwistFourier_def]
      congr 1 with t
      rw [show φ t = (smoothUnitBump (t / 2) : ℂ) * CircleMethod.stdExp (t * θ) from rfl,
        mul_assoc, ← CircleMethod.stdExp_add]
      congr 2
      have hsub := approxRem_sub_neg_approxNum_add_mul_div hr.one_le θ q
      calc t * θ + -t * (q : ℝ) = (θ - (q : ℝ)) * t := by ring
        _ = (approxRem r θ - ((-approxNum r θ + q * (r : ℤ) : ℤ) : ℝ) / (r : ℝ)) * t := by
            rw [hsub]
    have hspatial : (∑' n : ℤ, φ (n : ℝ)) = CircleMethod.stdExp θ := by
      rw [tsum_eq_single (1 : ℤ)]
      · have hhalf : smoothUnitBump (1 / 2 : ℝ) = 1 := by
          rw [smoothUnitBump_def]
          exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
        simp only [φ, archTwistFn_def, Int.cast_one, one_mul, hhalf, Complex.ofReal_one]
      · intro n hn
        rw [show φ (n : ℝ) = archTwistFn smoothUnitBump θ 2 (n : ℝ) from rfl, archTwistFn_def]
        rcases lt_trichotomy n 1 with hn0 | rfl | hn2
        · have hle0 : (n : ℝ) / 2 ≤ 0 := by
            have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
            linarith
          rw [weight_eq_zero_of_nonpos hw hsupp hle0, Complex.ofReal_zero, zero_mul]
        · exact absurd rfl hn
        · have hge1 : 1 ≤ (n : ℝ) / 2 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            linarith
          rw [weight_eq_zero_of_one_le hw hsupp hge1, Complex.ofReal_zero, zero_mul]
    simp_rw [← hfour]
    exact hps.symm.trans hspatial
  have htsum_lhs : ∀ {r : ℕ}, r.Prime →
      (∑' q : ℤ,
        modTwistFourier r (1 : DirichletCharacter ℂ r) θ (-approxNum r θ + q * (r : ℤ)) *
          archTwistFourier smoothUnitBump θ 2 r (-approxNum r θ + q * (r : ℤ))) =
        ((((r : ℝ) - 1 : ℝ) : ℂ) / (r : ℂ)) * CircleMethod.stdExp θ := by
    intro r hr
    have hmod : ∀ q : ℤ,
        modTwistFourier r (1 : DirichletCharacter ℂ r) θ (-approxNum r θ + q * (r : ℤ)) =
          (((r : ℝ) - 1 : ℝ) : ℂ) / (r : ℂ) := fun q ↦
      modTwistFourier_one_eq_of_dvd hr θ _ ⟨q, by ring⟩
    simp_rw [hmod]
    rw [tsum_mul_left, htsum_arch hr]
  refine ⟨smoothUnitBump, hw, hsupp, hpos, θ, C, hθ_irr, hθ_pos, hθ_lt1, hC_pos, hθ_dioph,
    3, Nat.prime_three, 2, Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [htsum_lhs Nat.prime_three, htsum_arch Nat.prime_three]
  intro heq
  have hstd_ne : CircleMethod.stdExp θ ≠ 0 :=
    norm_pos_iff.mp (by rw [CircleMethod.norm_stdExp]; exact zero_lt_one)
  have hcoeff := mul_right_cancel₀ hstd_ne heq
  norm_num at hcoeff

end Papers.arxiv_2411_14181
