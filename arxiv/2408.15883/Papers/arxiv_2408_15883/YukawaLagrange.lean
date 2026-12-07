module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15883.SeriesSystem
public import PaperLib.Analysis.Asymptotics.FactoriallyDivergent.Calculus
import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stein–Everett Functional Equation, Lagrange Inversion, and Tail Bounds for Yukawa

Establishes the real formal power series `yukawaReal` ($m = 1, a_1 = 1$, OEIS A000699), proves
the Stein–Everett functional equation $\gamma_{\mathrm{Yukawa}}(x C(x)^2) = C(x) - 1$ for the
chord-diagram double-factorial generating series $C(x) = 1 + \sum_{n \ge 1} (2n - 1)!! x^n$,
extracts the Lagrange inversion formula $(2n - 1) g_n^{\mathrm{Yukawa}} = -[x^n] C(x)^{-(2n - 1)}$,
and proves the exponential factorization $C(x)^{-1} = e^{-x} (1 + W(x))$ together with uniform
Gamma-convolution tail bounds for `yukawaTailTerm`.

## Main declarations

- `Papers.arxiv_2408_15883.yukawaReal`: the real formal power series anomalous dimension
  $\gamma_{\mathrm{Yukawa}}(x) \in \mathbb{R}\llbracket x \rrbracket$ for $m = 1, a_1 = 1$.
- `Papers.arxiv_2408_15883.subst_X_mul_doubleFactorialSeries_sq_yukawaReal`: the Stein–Everett
  functional equation $\gamma_{\mathrm{Yukawa}}(x C(x)^2) = C(x) - 1$.
- `Papers.arxiv_2408_15883.mul_coeff_yukawaReal_eq_neg_coeff_ringInverse_pow`: Lagrange
  inversion identity $(2n - 1) g_n^{\mathrm{Yukawa}} = -[x^n] C(x)^{-(2n - 1)}$ for $n \ge 1$.
- `Papers.arxiv_2408_15883.yukawaW`, `Papers.arxiv_2408_15883.yukawaHeadTerm`,
  `Papers.arxiv_2408_15883.yukawaTailTerm`, `Papers.arxiv_2408_15883.coeff_yukawaReal_decomp`:
  binomial decomposition of $g_n^{\mathrm{Yukawa}}$ after factoring out $e^{-(2n - 1)x}$.
- `Papers.arxiv_2408_15883.exists_tail_cutoff_isBigO`: asymptotic negligibility of the high-$r$
  binomial tail relative to $\Gamma^2_{1/2}(n - R)$.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - `\label{eg de}`, `\label{eq:hopfm1}` (lines 431–469): `yukawaReal`, `ode_yukawaReal`,
    `coeff_yukawaReal_low`, `subst_X_mul_doubleFactorialSeries_sq_yukawaReal`,
    `mul_coeff_yukawaReal_eq_neg_coeff_ringInverse_pow`.
  - `\label{ring}` (lines 706, 810–820): exponential factorization and tail bounds feeding the
    unconditional $\mathbb{R}^2_{1/2}\llbracket x \rrbracket$ proof in `YukawaResurgence.lean`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2408_15883

open Filter Finset PowerSeries
open scoped Topology BigOperators Nat

section SteinEverettAndLagrange

/-- The real Yukawa anomalous dimension $\gamma_{\mathrm{Yukawa}}(x) \in \mathbb{R}\llbracket x
\rrbracket$ solving $[1 - \gamma(x)(2x\partial_x - 1)]\gamma(x) = x$ ($m = 1, a_1 = 1$). -/
noncomputable def yukawaReal : PowerSeries ℝ :=
  anomalousDimODE (![(1 : ℝ)] : Fin 1 → ℝ)

theorem yukawaReal_def : yukawaReal = anomalousDimODE (![(1 : ℝ)] : Fin 1 → ℝ) := by rfl

@[simp]
theorem constantCoeff_yukawaReal : constantCoeff yukawaReal = 0 :=
  constantCoeff_anomalousDimODE (![(1 : ℝ)] : Fin 1 → ℝ)

/-- Compatibility of `yukawaReal` over `ℝ` with `yukawaAnomalousDim` over `ℚ`. -/
theorem coeff_yukawaReal_eq_ratCast (n : ℕ) :
    coeff n yukawaReal = ((PowerSeries.coeff (R := ℚ) n yukawaAnomalousDim : ℚ) : ℝ) := by
  have hyukQ : yukawaAnomalousDim = anomalousDimODE (![(1 : ℚ)] : Fin 1 → ℚ) := by
    refine (eq_anomalousDimODE_of_isCombDESolution (L := fun _ ↦ yukawaAnomalousDim - X)
      ⟨?_, fun _ ↦ ?_, ?_, fun j ↦ ?_⟩).1
    · rw [← coeff_zero_eq_constantCoeff]; exact coeff_yukawaAnomalousDim.1
    · rw [← coeff_zero_eq_constantCoeff, map_sub, coeff_yukawaAnomalousDim.1]; simp
    · simp
    · fin_cases j
      have hode := ode_yukawaAnomalousDim
      rw [odeStepOp_def, map_one, one_mul] at hode
      have hsub : yukawaAnomalousDim - X = yukawaAnomalousDim * pointingOp yukawaAnomalousDim := by
        calc yukawaAnomalousDim - X
            = yukawaAnomalousDim -
                (yukawaAnomalousDim - yukawaAnomalousDim * pointingOp yukawaAnomalousDim) := by
              rw [hode]
          _ = yukawaAnomalousDim * pointingOp yukawaAnomalousDim := by ring
      simpa [show X + (yukawaAnomalousDim - X) = yukawaAnomalousDim by abel] using hsub
  rw [yukawaReal_def, hyukQ, coeff_anomalousDimODE, coeff_anomalousDimODE]
  have h := map_anomalousDimCoeff (Rat.castHom ℝ) (![(1 : ℚ)] : Fin 1 → ℚ) n
  have hfn : (fun i : Fin 1 ↦ (Rat.castHom ℝ) ((![(1 : ℚ)] : Fin 1 → ℚ) i)) =
      (![(1 : ℝ)] : Fin 1 → ℝ) := funext fun i ↦ by fin_cases i; simp
  rw [hfn] at h
  exact h.symm

/-- Low-order coefficients of `yukawaReal` ($0, 1, 1, 4, 27$, OEIS A000699). -/
theorem coeff_yukawaReal_low :
    coeff 0 yukawaReal = 0 ∧
    coeff 1 yukawaReal = 1 ∧
    coeff 2 yukawaReal = 1 ∧
    coeff 3 yukawaReal = 4 ∧
    coeff 4 yukawaReal = 27 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeff_yukawaAnomalousDim
  simp only [coeff_yukawaReal_eq_ratCast, h0, h1, h2, h3, h4]
  norm_num

/-- The real Yukawa series satisfies $[1 - \gamma(x)(2x\partial_x - 1)]\gamma(x) = x$. -/
theorem ode_yukawaReal : odeStepOp (1 : ℝ) yukawaReal yukawaReal = X := by
  simpa [yukawaReal_def, nonlinearODEChain_succ] using
    nonlinearODEChain_anomalousDimODE (![(1 : ℝ)] : Fin 1 → ℝ)

/-- Polynomial-form Yukawa ODE $\gamma + \gamma^2 - 2 x \gamma \gamma' = x$ in `PowerSeries ℝ`. -/
theorem yukawaReal_add_sq_sub_eq_X :
    yukawaReal + yukawaReal ^ 2 - 2 * X * yukawaReal * derivative yukawaReal = X := by
  have h := ode_yukawaReal
  rw [odeStepOp_def, map_one, one_mul, pointingOp_def] at h
  calc yukawaReal + yukawaReal ^ 2 - 2 * X * yukawaReal * derivative yukawaReal
      = yukawaReal - yukawaReal * (2 * (X * derivative yukawaReal) - yukawaReal) := by ring
    _ = X := h

/-- Linear differential equation $C(x) - 1 = x C(x) + 2 x^2 C'(x)$ for the chord-diagram
double-factorial generating series $C(x) = 1 + \sum_{n \ge 1} (2n - 1)!! x^n$. -/
theorem doubleFactorialSeries_sub_one_eq :
    doubleFactorialSeries - 1 =
      X * doubleFactorialSeries + 2 * X ^ 2 * derivative doubleFactorialSeries := by
  ext n
  rcases n with _ | m
  · rw [map_sub, coeff_doubleFactorialSeries]; simp
  · rw [map_sub, coeff_doubleFactorialSeries, show coeff (m + 1) (1 : PowerSeries ℝ) = 0 from by
      simp, sub_zero, map_add, coeff_succ_X_mul, coeff_doubleFactorialSeries]
    rcases m with _ | k
    · simp [pow_two, mul_assoc]
    · have hdf : ((2 * (k + 2) - 1 : ℕ)‼ : ℝ) =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) := by
        have h1 : 2 * (k + 2) - 1 = (2 * k + 1) + 2 := by omega
        have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h1, h2, Nat.doubleFactorial_add_two]
        push_cast; ring
      have hX2 : coeff (k + 2) (2 * X ^ 2 * derivative doubleFactorialSeries) =
          2 * ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) := by
        have hmul : (2 : PowerSeries ℝ) * X ^ 2 * derivative doubleFactorialSeries =
            X ^ 2 * (C (2 : ℝ) * derivative doubleFactorialSeries) := by
          rw [← map_ofNat C 2]; ring
        rw [hmul, coeff_X_pow_mul, coeff_C_mul, coeff_derivative, coeff_doubleFactorialSeries]
        push_cast; ring
      rw [hdf, hX2]; ring

private theorem X_mul_cancel {f g : PowerSeries ℝ} (h : X * f = X * g) : f = g := by
  ext n
  simpa only [coeff_succ_X_mul] using congrArg (coeff (n + 1)) h

private theorem coeff_mul_eq_sum_range (n : ℕ) (f g : PowerSeries ℝ) :
    coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ coeff i f * coeff j g]

private theorem eq_of_yukawa_transformed_ode {P H₁ H₂ : PowerSeries ℝ}
    (hP0 : constantCoeff P = 0) (hdP0 : constantCoeff (derivative P) = 1)
    (hH₁0 : constantCoeff H₁ = 0) (hH₂0 : constantCoeff H₂ = 0)
    (h₁ : derivative P * (H₁ + H₁ ^ 2) - 2 * P * H₁ * derivative H₁ = P * derivative P)
    (h₂ : derivative P * (H₂ + H₂ ^ 2) - 2 * P * H₂ * derivative H₂ = P * derivative P) :
    H₁ = H₂ := by
  have hcP0 : coeff 0 P = 0 := by rwa [coeff_zero_eq_constantCoeff]
  have hcdP0 : coeff 0 (derivative P) = 1 := by rwa [coeff_zero_eq_constantCoeff]
  have hcH₁0 : coeff 0 H₁ = 0 := by rwa [coeff_zero_eq_constantCoeff]
  have hcH₂0 : coeff 0 H₂ = 0 := by rwa [coeff_zero_eq_constantCoeff]
  have hPH_zero : ∀ {H : PowerSeries ℝ}, coeff 0 H = 0 →
      coeff 0 (P * H) = 0 ∧ coeff 1 (P * H) = 0 := fun {H} hH0 ↦ by
    refine ⟨by simp [coeff_zero_eq_constantCoeff, hP0], ?_⟩
    rw [coeff_mul_eq_sum_range, sum_range_succ, sum_range_one]
    simp [hcP0, hH0]
  suffices hall : ∀ n : ℕ, coeff n H₁ = coeff n H₂ from PowerSeries.ext hall
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · rw [hcH₁0, hcH₂0]
    · have hsq : ∀ m ≤ n + 1, coeff m (H₁ ^ 2) = coeff m (H₂ ^ 2) := fun m hm ↦ by
        rw [pow_two, pow_two, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
        refine sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rcases eq_zero_or_pos i with rfl | hi0
        · simp [hcH₁0, hcH₂0]
        · rcases eq_zero_or_pos (m - i) with hmi | hmi
          · rw [hmi, hcH₁0, hcH₂0, mul_zero, mul_zero]
          · rw [ih i (by omega), ih (m - i) (by omega)]
      have hdP_sq : coeff (n + 1) (derivative P * H₁ ^ 2) =
          coeff (n + 1) (derivative P * H₂ ^ 2) := by
        rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
        exact sum_congr rfl fun i hi ↦ by
          have := mem_range.mp hi; rw [hsq (n + 1 - i) (by omega)]
      have hPH_eq : ∀ m ≤ n + 1, coeff m (P * H₁) = coeff m (P * H₂) := fun m hm ↦ by
        rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
        refine sum_congr rfl fun i hi ↦ ?_
        have := mem_range.mp hi
        rcases eq_zero_or_pos i with rfl | hi0
        · simp [hcP0]
        · rw [ih (m - i) (by omega)]
      have hnonlin : coeff (n + 1) (2 * P * H₁ * derivative H₁) =
          coeff (n + 1) (2 * P * H₂ * derivative H₂) := by
        have hrw : ∀ H : PowerSeries ℝ, 2 * P * H * derivative H =
            C (2 : ℝ) * ((P * H) * derivative H) := fun H ↦ by rw [← map_ofNat C 2]; ring
        rw [hrw H₁, hrw H₂, coeff_C_mul, coeff_C_mul, coeff_mul_eq_sum_range,
          coeff_mul_eq_sum_range]
        congr 1
        refine sum_congr rfl fun i hi ↦ ?_
        have := mem_range.mp hi
        rcases le_or_gt i 1 with hle1 | hgt1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
          · simp [(hPH_zero hcH₁0).1, (hPH_zero hcH₂0).1]
          · simp [(hPH_zero hcH₁0).2, (hPH_zero hcH₂0).2]
        · rw [hPH_eq i (by omega), coeff_derivative, coeff_derivative,
            ih (n + 1 - i + 1) (by omega)]
      have hlin : ∀ H : PowerSeries ℝ, coeff (n + 1) (derivative P * H) =
          coeff (n + 1) H +
            ∑ i ∈ range (n + 1), coeff (i + 1) (derivative P) * coeff (n - i) H := fun H ↦ by
        rw [coeff_mul_eq_sum_range, sum_range_succ', hcdP0, one_mul, Nat.sub_zero, add_comm]
        congr 1
        exact sum_congr rfl fun i _ ↦ by rw [show n + 1 - (i + 1) = n - i by omega]
      have htail : ∑ i ∈ range (n + 1), coeff (i + 1) (derivative P) * coeff (n - i) H₁ =
          ∑ i ∈ range (n + 1), coeff (i + 1) (derivative P) * coeff (n - i) H₂ :=
        sum_congr rfl fun i _ ↦ by rw [ih (n - i) (by omega)]
      have heq : coeff (n + 1)
            (derivative P * (H₁ + H₁ ^ 2) - 2 * P * H₁ * derivative H₁) =
          coeff (n + 1)
            (derivative P * (H₂ + H₂ ^ 2) - 2 * P * H₂ * derivative H₂) := by rw [h₁, h₂]
      simp only [mul_add, map_sub, map_add] at heq
      rw [hlin H₁, hlin H₂, htail, hdP_sq, hnonlin] at heq
      linarith

/-- Stein–Everett functional equation $\gamma_{\mathrm{Yukawa}}(x C(x)^2) = C(x) - 1$ relating the
Yukawa anomalous dimension (connected chord diagrams, OEIS A000699) to the double-factorial
generating series $C(x) = 1 + \sum_{n \ge 1} (2n - 1)!! x^n$. -/
theorem subst_X_mul_doubleFactorialSeries_sq_yukawaReal :
    yukawaReal.subst (X * doubleFactorialSeries ^ 2) = doubleFactorialSeries - 1 := by
  let C₀ : PowerSeries ℝ := doubleFactorialSeries
  let P : PowerSeries ℝ := X * C₀ ^ 2
  have hC0 : constantCoeff C₀ = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_doubleFactorialSeries]; simp
  have hP0 : constantCoeff P = 0 := by simp [P]
  have hPs : HasSubst P := HasSubst.of_constantCoeff_zero' hP0
  have hdP : derivative P = C₀ ^ 2 + 2 * X * C₀ * derivative C₀ := by
    have h1 : P = X * (C₀ * C₀) := by dsimp [P]; ring
    rw [h1, Derivation.leibniz, derivative_X, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  have hdP0 : constantCoeff (derivative P) = 1 := by
    rw [hdP, map_add, map_pow, hC0]; simp
  have hXdP : X * derivative P = C₀ * (C₀ - 1) := by
    calc X * derivative P
        = C₀ * (X * C₀ + 2 * X ^ 2 * derivative C₀) := by rw [hdP]; ring
      _ = C₀ * (C₀ - 1) := by dsimp [C₀]; rw [← doubleFactorialSeries_sub_one_eq]
  let G : PowerSeries ℝ := yukawaReal.subst P
  have hG0 : constantCoeff G = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hPs, finsum_eq_zero_of_forall_eq_zero]
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp [coeff_zero_eq_constantCoeff]
    · rw [coeff_zero_eq_constantCoeff, map_pow, hP0, zero_pow hd, smul_zero]
  have hG_ode : derivative P * (G + G ^ 2) - 2 * P * G * derivative G = P * derivative P := by
    have hsub := congrArg (substAlgHom hPs) yukawaReal_add_sq_sub_eq_X
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, coe_substAlgHom, subst_X hPs] at hsub
    have hchain : derivative G = (derivative yukawaReal).subst P * derivative P :=
      derivative_subst hPs
    calc derivative P * (G + G ^ 2) - 2 * P * G * derivative G
        = derivative P * (G + G ^ 2 - 2 * P * G * (derivative yukawaReal).subst P) := by
          rw [hchain]; ring
      _ = derivative P * P := by rw [hsub]
      _ = P * derivative P := mul_comm _ _
  let H : PowerSeries ℝ := C₀ - 1
  have hH0 : constantCoeff H = 0 := by simp [H, hC0]
  have hH_ode : derivative P * (H + H ^ 2) - 2 * P * H * derivative H = P * derivative P := by
    apply X_mul_cancel
    have hdH : derivative H = derivative C₀ := by
      dsimp [H]; rw [map_sub, derivative_one, sub_zero]
    have h2X2 : 2 * X ^ 2 * derivative C₀ = (C₀ - 1) - X * C₀ := by
      dsimp [C₀]; rw [doubleFactorialSeries_sub_one_eq]; ring
    calc X * (derivative P * (H + H ^ 2) - 2 * P * H * derivative H)
        = (X * derivative P) * (H + H ^ 2) - C₀ ^ 2 * H * (2 * X ^ 2 * derivative C₀) := by
          rw [hdH]; dsimp [P]; ring
      _ = (C₀ * (C₀ - 1)) * (H + H ^ 2) - C₀ ^ 2 * H * ((C₀ - 1) - X * C₀) := by
          rw [hXdP, h2X2]
      _ = X * C₀ ^ 3 * (C₀ - 1) := by dsimp [H]; ring
      _ = P * (X * derivative P) := by rw [hXdP]; dsimp [P]; ring
      _ = X * (P * derivative P) := by ring
  exact eq_of_yukawa_transformed_ode hP0 hdP0 hG0 hH0 hG_ode hH_ode

/-- Lagrange coefficient identity $(2n - 1) g_n^{\mathrm{Yukawa}} = -[x^n] C(x)^{-(2n - 1)}$ for
all $n \ge 1$, extracted from $\gamma_{\mathrm{Yukawa}}(x C(x)^2) = C(x) - 1$. -/
theorem mul_coeff_yukawaReal_eq_neg_coeff_ringInverse_pow {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n - 1 : ℕ) : ℝ) * coeff n yukawaReal =
      -coeff n (Ring.inverse doubleFactorialSeries ^ (2 * n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m]
  let C₀ : PowerSeries ℝ := doubleFactorialSeries
  let D₀ : PowerSeries ℝ := Ring.inverse C₀
  have hC0 : constantCoeff C₀ = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_doubleFactorialSeries]; simp
  have huC : IsUnit C₀ := isUnit_iff_constantCoeff.mpr (hC0 ▸ isUnit_one)
  let uC : (PowerSeries ℝ)ˣ := huC.unit
  have huC_coe : (uC : PowerSeries ℝ) = C₀ := huC.unit_spec
  have huC_inv : (↑(uC⁻¹) : PowerSeries ℝ) = D₀ := by
    dsimp [D₀]
    rw [← huC_coe, Ring.inverse_unit]
  let u : (PowerSeries ℝ)ˣ := uC ^ 2
  let P : PowerSeries ℝ := X * (u : PowerSeries ℝ)
  have hP_eq : P = X * C₀ ^ 2 := by
    dsimp [P, u]
    rw [huC_coe]
  have hP0 : constantCoeff P = 0 := by simp [P]
  have hP1_val : coeff 1 P = 1 := by
    rw [hP_eq, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_pow, hC0, one_pow]
  have hP1 : IsUnit (coeff 1 P) := hP1_val ▸ isUnit_one
  let Q : PowerSeries ℝ := P.substInvOfIsUnit hP1
  have hQs : HasSubst Q := HasSubst.substInvOfIsUnit P hP1
  have hPs : HasSubst P := HasSubst.of_constantCoeff_zero' hP0
  have hyuk_eq : yukawaReal = (C₀ - 1).subst Q := by
    have h1 := congrArg (PowerSeries.subst Q) subst_X_mul_doubleFactorialSeries_sq_yukawaReal
    rw [← hP_eq, subst_comp_subst_apply hPs hQs,
      P.subst_substInvOfIsUnit_right hP0 hP1, X_subst] at h1
    simpa [C₀] using h1
  have hlag := nsmul_coeff_succ_subst_substInvOfIsUnit (P := P) (C₀ - 1) (u := u) rfl hP1 m
  rw [← hyuk_eq] at hlag
  have hu_inv : (↑(u⁻¹) : PowerSeries ℝ) ^ (m + 1) = D₀ ^ (2 * m + 2) := by
    have h1 : (↑(u⁻¹) : PowerSeries ℝ) = D₀ ^ 2 := by
      dsimp [u]
      rw [huC_inv]
    rw [h1, ← pow_mul]
    congr 1
  have hdC1 : derivative (C₀ - 1) = derivative C₀ := by rw [map_sub, derivative_one, sub_zero]
  rw [hu_inv, hdC1, nsmul_eq_mul] at hlag
  have hCD : C₀ * D₀ = 1 := Ring.mul_inverse_cancel C₀ huC
  have hdD : derivative D₀ = -(D₀ ^ 2 * derivative C₀) := by
    have h0 : derivative (C₀ * D₀) = 0 := by rw [hCD, derivative_one]
    rw [Derivation.leibniz] at h0
    simp only [smul_eq_mul] at h0
    have hmul := congrArg (D₀ * ·) h0
    simp only [mul_add, mul_zero] at hmul
    have hCD1 : D₀ * (C₀ * derivative D₀) = derivative D₀ := by
      calc D₀ * (C₀ * derivative D₀) = (C₀ * D₀) * derivative D₀ := by ring
        _ = derivative D₀ := by rw [hCD, one_mul]
    rw [hCD1] at hmul
    calc derivative D₀ = -(D₀ * (D₀ * derivative C₀)) := eq_neg_of_add_eq_zero_left hmul
      _ = -(D₀ ^ 2 * derivative C₀) := by ring
  have hdD_pow : derivative (D₀ ^ (2 * m + 1)) =
      -C ((2 * m + 1 : ℕ) : ℝ) * (derivative C₀ * D₀ ^ (2 * m + 2)) := by
    rw [derivative_pow, hdD]
    simp only [Nat.add_sub_cancel, map_natCast]
    ring
  have hc_pow := congrArg (coeff m) hdD_pow
  rw [coeff_derivative, neg_mul, map_neg, coeff_C_mul, ← hlag] at hc_pow
  have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2m1]
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hlin : (coeff (m + 1) (D₀ ^ (2 * m + 1)) +
      ((2 * m + 1 : ℕ) : ℝ) * coeff (m + 1) yukawaReal) * ((m : ℝ) + 1) = 0 := by
    push_cast at hc_pow ⊢; linarith
  have hzero := (mul_eq_zero.mp hlin).resolve_right hm1_ne
  linarith

end SteinEverettAndLagrange

section ExponentialFactorizationAndTailBounds

/-- Formal exponential series $e^{-a x} \in \mathbb{R}\llbracket x \rrbracket$. -/
noncomputable def expNeg (a : ℝ) : PowerSeries ℝ :=
  rescale (-a) (PowerSeries.exp ℝ)

theorem expNeg_def (a : ℝ) : expNeg a = rescale (-a) (PowerSeries.exp ℝ) := by rfl

@[simp]
theorem coeff_expNeg (a : ℝ) (j : ℕ) :
    coeff j (expNeg a) = (-a) ^ j / (j.factorial : ℝ) := by
  rw [expNeg_def, coeff_rescale, coeff_exp, Algebra.algebraMap_eq_smul_one]
  simp [div_eq_mul_inv]

private lemma expNeg_pow (k : ℕ) : expNeg 1 ^ k = expNeg (k : ℝ) := by
  induction k with
  | zero => simp [expNeg_def]
  | succ k ih =>
    rw [pow_succ, ih, expNeg_def, expNeg_def, expNeg_def, exp_mul_exp_eq_exp_add]
    congr 2; push_cast; ring

private lemma exp_mul_expNeg_one : PowerSeries.exp ℝ * expNeg 1 = 1 := by
  simpa [expNeg_def] using exp_mul_exp_eq_exp_add (1 : ℝ) (-1)

/-- Exponentially preconditioned reciprocal series $U(x) = e^x C(x)^{-1}$. -/
noncomputable def yukawaU : PowerSeries ℝ :=
  PowerSeries.exp ℝ * Ring.inverse doubleFactorialSeries

theorem yukawaU_def : yukawaU = PowerSeries.exp ℝ * Ring.inverse doubleFactorialSeries := by rfl

/-- Zero-constant-term perturbation $W(x) = e^x C(x)^{-1} - 1 = O(x^2)$. -/
noncomputable def yukawaW : PowerSeries ℝ :=
  yukawaU - 1

theorem yukawaW_def : yukawaW = yukawaU - 1 := by rfl

/-- Shifted series $V(x)$ satisfying $W(x) = x^2 V(x)$. -/
noncomputable def yukawaV : PowerSeries ℝ :=
  mk fun m ↦ coeff (m + 2) yukawaW

theorem yukawaV_def : yukawaV = mk fun m ↦ coeff (m + 2) yukawaW := by rfl

private lemma ringInverse_doubleFactorialSeries_eq :
    Ring.inverse doubleFactorialSeries = expNeg 1 * yukawaU := by
  calc Ring.inverse doubleFactorialSeries
      = (expNeg 1 * PowerSeries.exp ℝ) * Ring.inverse doubleFactorialSeries := by
        rw [mul_comm (expNeg 1), exp_mul_expNeg_one, one_mul]
    _ = expNeg 1 * yukawaU := by rw [yukawaU_def]; ring

private lemma constantCoeff_doubleFactorialSeries_eq_one :
    constantCoeff doubleFactorialSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_doubleFactorialSeries]; simp

private lemma constantCoeff_ringInverse_doubleFactorialSeries :
    constantCoeff (Ring.inverse doubleFactorialSeries) = 1 := by
  have hu : IsUnit doubleFactorialSeries :=
    isUnit_iff_constantCoeff.mpr (constantCoeff_doubleFactorialSeries_eq_one ▸ isUnit_one)
  have h1 := congrArg constantCoeff (Ring.mul_inverse_cancel doubleFactorialSeries hu)
  simpa [constantCoeff_doubleFactorialSeries_eq_one] using h1

/-- Membership $U(x) = e^x C(x)^{-1} \in \mathbb{R}^2_{1/2}\llbracket x \rrbracket$. -/
theorem isFactoriallyDivergent_yukawaU :
    IsFactoriallyDivergent 2 (1 / 2) yukawaU :=
  (isFactoriallyDivergent_exp (by norm_num) (1 / 2)).mul
    isFactoriallyDivergent_ringInverse_doubleFactorialSeries

/-- Leading asymptotic derivation coefficient $[x^0] \mathcal{A}^2_{1/2} U = -1 / \sqrt{2\pi}$. -/
theorem constantCoeff_asymptoticDeriv_yukawaU :
    constantCoeff (asymptoticDeriv 2 (1 / 2) yukawaU) = -(Real.sqrt (2 * Real.pi))⁻¹ := by
  have hC0 : constantCoeff doubleFactorialSeries ≠ 0 := by
    rw [constantCoeff_doubleFactorialSeries_eq_one]; exact one_ne_zero
  rw [yukawaU_def, asymptoticDeriv_mul (isFactoriallyDivergent_exp (by norm_num) (1 / 2))
    isFactoriallyDivergent_ringInverse_doubleFactorialSeries, asymptoticDeriv_exp, zero_mul,
    zero_add, asymptoticDeriv_ringInverse isFactoriallyDivergent_doubleFactorialSeries hC0,
    asymptoticDeriv_doubleFactorialSeries]
  simp [constantCoeff_ringInverse_doubleFactorialSeries, one_div]

private lemma coeff_zero_yukawaW : coeff 0 yukawaW = 0 := by
  rw [yukawaW_def, map_sub, coeff_zero_eq_constantCoeff, yukawaU_def, map_mul, constantCoeff_exp,
    constantCoeff_ringInverse_doubleFactorialSeries]
  simp

private lemma coeff_one_yukawaW : coeff 1 yukawaW = 0 := by
  have hu : IsUnit doubleFactorialSeries :=
    isUnit_iff_constantCoeff.mpr (constantCoeff_doubleFactorialSeries_eq_one ▸ isUnit_one)
  have h1 := congrArg (coeff 1) (Ring.mul_inverse_cancel doubleFactorialSeries hu)
  rw [coeff_mul_eq_sum_range, sum_range_succ, sum_range_one] at h1
  have hdf0 : coeff 0 doubleFactorialSeries = 1 := by rw [coeff_doubleFactorialSeries]; simp
  have hdf1 : coeff 1 doubleFactorialSeries = 1 := by rw [coeff_doubleFactorialSeries]; simp
  simp only [Nat.sub_zero, Nat.sub_self, hdf0, hdf1, one_mul, coeff_zero_eq_constantCoeff,
    constantCoeff_ringInverse_doubleFactorialSeries, mul_one,
    show coeff 1 (1 : PowerSeries ℝ) = 0 from by simp] at h1
  have hd1 : coeff 1 (Ring.inverse doubleFactorialSeries) = -1 := by linarith
  rw [yukawaW_def, map_sub, show coeff 1 (1 : PowerSeries ℝ) = 0 from by simp, sub_zero,
    yukawaU_def, coeff_mul_eq_sum_range, sum_range_succ, sum_range_one]
  simp [coeff_zero_eq_constantCoeff, constantCoeff_ringInverse_doubleFactorialSeries, hd1]

/-- Exact vanishing of the $x^0$ and $x^1$ terms of $W(x) = e^x C(x)^{-1} - 1 = x^2 V(x)$. -/
theorem yukawaW_eq_X_sq_mul : yukawaW = X ^ 2 * yukawaV := by
  ext n
  rcases n with _ | _ | m
  · simp [coeff_zero_yukawaW, pow_two]
  · simp [coeff_one_yukawaW, pow_two, mul_assoc]
  · change coeff (m + 2) yukawaW = coeff (m + 2) (X ^ 2 * yukawaV)
    rw [coeff_X_pow_mul, yukawaV_def, coeff_mk]

/-- Membership $W(x) = e^x C(x)^{-1} - 1 \in \mathbb{R}^2_{1/2}\llbracket x \rrbracket$. -/
theorem isFactoriallyDivergent_yukawaW :
    IsFactoriallyDivergent 2 (1 / 2) yukawaW :=
  isFactoriallyDivergent_yukawaU.sub (isFactoriallyDivergent_one (by norm_num) (1 / 2))

/-- Subtracting $1$ leaves $\mathcal{A}^2_{1/2}$ unchanged:
$\mathcal{A}^2_{1/2} W = \mathcal{A}^2_{1/2} U$. -/
theorem asymptoticDeriv_yukawaW :
    asymptoticDeriv 2 (1 / 2) yukawaW = asymptoticDeriv 2 (1 / 2) yukawaU := by
  rw [yukawaW_def, asymptoticDeriv_sub isFactoriallyDivergent_yukawaU
    (isFactoriallyDivergent_one (by norm_num) (1 / 2)), asymptoticDeriv_one, sub_zero]

/-- Leading asymptotic derivation coefficient $[x^0] \mathcal{A}^2_{1/2} W = -1 / \sqrt{2\pi}$. -/
theorem constantCoeff_asymptoticDeriv_yukawaW :
    constantCoeff (asymptoticDeriv 2 (1 / 2) yukawaW) = -(Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [asymptoticDeriv_yukawaW, constantCoeff_asymptoticDeriv_yukawaU]

/-- Order-$2(r - 1)$ valuation of $\mathcal{A}^2_{1/2}(W^r)$ coming from $W = x^2 V$. -/
theorem coeff_asymptoticDeriv_yukawaW_pow_eq_zero {r k : ℕ} (hk : k < 2 * (r - 1)) :
    coeff k (asymptoticDeriv 2 (1 / 2) (yukawaW ^ r)) = 0 := by
  rw [asymptoticDeriv_pow isFactoriallyDivergent_yukawaW r, map_smul, smul_eq_mul]
  have hpow : yukawaW ^ (r - 1) * asymptoticDeriv 2 (1 / 2) yukawaW =
      X ^ (2 * (r - 1)) * (yukawaV ^ (r - 1) * asymptoticDeriv 2 (1 / 2) yukawaW) := by
    rw [yukawaW_eq_X_sq_mul, mul_pow, ← pow_mul, mul_assoc]
  rw [hpow, coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ absurd hk (not_lt.mpr hle), mul_zero]

private lemma isFactoriallyDivergent_X_mul_yukawaV :
    IsFactoriallyDivergent 2 (3 / 2) (X * yukawaV) := by
  have hW := hasFactorialExpansion_asymptoticDeriv isFactoriallyDivergent_yukawaW
  refine ⟨fun k ↦ coeff k (asymptoticDeriv 2 (1 / 2) yukawaW), by norm_num,
    Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  have hpull := (Asymptotics.hasPoincareExpansion_iff.mp
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hW.2 R)).comp_tendsto
    (tendsto_add_atTop_nat 1)
  refine Asymptotics.hasPoincareExpansion_iff.mpr (hpull.congr'
    (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_))
  · simp only [Function.comp_apply]
    have hcm : coeff (m + 1) yukawaW = coeff m (X * yukawaV) := by
      rcases m with _ | m'
      · simp [coeff_one_yukawaW]
      · rw [coeff_succ_X_mul, yukawaV_def, coeff_mk]
    rw [hcm]
    refine congrArg (coeff m (X * yukawaV) - ·) (sum_congr rfl fun k _ ↦ ?_)
    simp only [smul_eq_mul, Asymptotics.factorialScale_apply]
    have h1 : (((m + 1 : ℕ) : ℝ) - (k : ℝ)) + 1 / 2 = (m : ℝ) - (k : ℝ) + 3 / 2 := by
      push_cast; ring
    rw [h1]
  · simp only [Function.comp_apply, Asymptotics.factorialScale_apply]
    have h1 : (((m + 1 : ℕ) : ℝ) - (R : ℝ)) + 1 / 2 = (m : ℝ) - (R : ℝ) + 3 / 2 := by
      push_cast; ring
    rw [h1]

private lemma exists_yukawaV_pow_bound :
    ∃ D₀ > 0, ∃ γ > 0, ∀ r m : ℕ, 1 ≤ r →
      |coeff m (yukawaV ^ r)| ≤ (2 * D₀) ^ r * 2 ^ m * Real.Gamma ((m : ℝ) + γ) := by
  obtain ⟨D₀, hD₀, γ, hγ, hb⟩ :=
    isFactoriallyDivergent_X_mul_yukawaV.exists_abs_coeff_pow_le (by simp)
  refine ⟨D₀, hD₀, γ, hγ, fun r m hr ↦ ?_⟩
  have h1 := hb r (m + r) hr (by omega)
  have h2 : coeff (m + r) ((X * yukawaV) ^ r) = coeff m (yukawaV ^ r) := by
    rw [mul_pow, coeff_X_pow_mul]
  have h3 : ((m + r : ℕ) : ℝ) - (r : ℝ) + γ = (m : ℝ) + γ := by push_cast; ring
  rw [h2, h3] at h1
  calc |coeff m (yukawaV ^ r)| ≤ D₀ ^ r * 2 ^ (m + r) * Real.Gamma ((m : ℝ) + γ) := h1
    _ = (2 * D₀) ^ r * 2 ^ m * Real.Gamma ((m : ℝ) + γ) := by rw [pow_add, mul_pow]; ring

private lemma gamma_add_nat_eq_prod {x : ℝ} (hx : 0 < x) (d : ℕ) :
    Real.Gamma (x + (d : ℝ)) = (∏ i ∈ range d, (x + (i : ℝ))) * Real.Gamma x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpos : 0 < x + (d : ℝ) := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ih, prod_range_succ]
    ring

private lemma nat_choose_le_pow_div_factorial (m r : ℕ) :
    (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (r.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
  rw [le_div_iff₀ hfac_pos]
  have hnat : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  exact_mod_cast hnat

/-- Split-range upper bound on $\sum_{j=0}^M \frac{(An)^j}{j!} \Gamma(M - j + \gamma)$ separating
the large-$(M - j)$ regime from the factorial-damped small-$(M - j)$ regime. -/
theorem sum_pow_div_factorial_mul_gamma_le {γ A : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A)
    (S n M : ℕ) (hn : 4 * S + 12 ≤ n) (hM : M ≤ n - S) :
    ∑ j ∈ range (M + 1),
        ((A * (n : ℝ)) ^ j / (j.factorial : ℝ)) * Real.Gamma (((M - j : ℕ) : ℝ) + γ) ≤
      (if n ≤ 4 * M then Real.exp (4 * A) * Real.Gamma ((M : ℝ) + γ) else 0) +
        ((Real.exp A) ^ n / (γ * ((n / 2).factorial : ℝ))) *
          Real.Gamma (((n - S : ℕ) : ℝ) + γ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : range (M + 1) =
      (range (M + 1)).filter (fun j ↦ n ≤ 4 * (M - j)) ∪
        (range (M + 1)).filter (fun j ↦ 4 * (M - j) < n) := by
    ext j; simp only [mem_union, mem_filter, mem_range]; omega
  have hdisj : Disjoint ((range (M + 1)).filter (fun j ↦ n ≤ 4 * (M - j)))
      ((range (M + 1)).filter (fun j ↦ 4 * (M - j) < n)) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h2 (not_lt.mpr h1)
  rw [hsplit, sum_union hdisj]
  refine add_le_add ?_ ?_
  · by_cases hMn : n ≤ 4 * M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hMn h]
      have hsub_le : ∑ j ∈ (range (M + 1)).filter (fun j ↦ n ≤ 4 * (M - j)),
            (((4 * A) ^ j / (j.factorial : ℝ)) * Real.Gamma ((M : ℝ) + γ)) ≤
          Real.exp (4 * A) * Real.Gamma ((M : ℝ) + γ) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by positivity)).le
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
          (Real.sum_le_exp_of_nonneg (by positivity) (M + 1))
      refine le_trans (sum_le_sum fun j hj ↦ ?_) hsub_le
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
      have hk_ge : (n : ℝ) ≤ 4 * ((M - j : ℕ) : ℝ) := by exact_mod_cast (mem_filter.mp hj).2
      have hprod_ge : ((n : ℝ) / 4) ^ j ≤ ∏ i ∈ range j, (((M - j : ℕ) : ℝ) + γ + (i : ℝ)) := by
        calc ((n : ℝ) / 4) ^ j = ∏ _i ∈ range j, ((n : ℝ) / 4) := by simp [div_pow]
          _ ≤ ∏ i ∈ range j, (((M - j : ℕ) : ℝ) + γ + (i : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
              linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hg_eq : Real.Gamma ((M : ℝ) + γ) =
          (∏ i ∈ range j, (((M - j : ℕ) : ℝ) + γ + (i : ℝ))) *
            Real.Gamma (((M - j : ℕ) : ℝ) + γ) := by
        have hMj : (M : ℝ) + γ = (((M - j : ℕ) : ℝ) + γ) + (j : ℝ) := by
          rw [Nat.cast_sub hjM]; ring
        rw [hMj, gamma_add_nat_eq_prod (by positivity) j]
      have hg_le : ((n : ℝ) / 4) ^ j * Real.Gamma (((M - j : ℕ) : ℝ) + γ) ≤
          Real.Gamma ((M : ℝ) + γ) := by
        rw [hg_eq]
        exact mul_le_mul_of_nonneg_right hprod_ge (Real.Gamma_pos_of_pos (by positivity)).le
      calc ((A * (n : ℝ)) ^ j / (j.factorial : ℝ)) * Real.Gamma (((M - j : ℕ) : ℝ) + γ)
          = ((4 * A) ^ j / (j.factorial : ℝ)) *
              (((n : ℝ) / 4) ^ j * Real.Gamma (((M - j : ℕ) : ℝ) + γ)) := by
            rw [mul_pow, mul_pow, div_pow]
            field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) j).ne']
        _ ≤ ((4 * A) ^ j / (j.factorial : ℝ)) * Real.Gamma ((M : ℝ) + γ) :=
            mul_le_mul_of_nonneg_left hg_le (by positivity)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hMn, sum_eq_zero]
      intro j hj; have := (mem_filter.mp hj).2; omega
  · have hterm : ∀ j ∈ (range (M + 1)).filter (fun j ↦ 4 * (M - j) < n),
        Real.Gamma (((M - j : ℕ) : ℝ) + γ) ≤
          (1 / (γ * ((n / 2).factorial : ℝ))) * Real.Gamma (((n - S : ℕ) : ℝ) + γ) := by
      intro j hj
      have hk_lt : 4 * (M - j) < n := (mem_filter.mp hj).2
      let k : ℕ := M - j
      have hk_le : k ≤ n - S := by omega
      let L : ℕ := n - S - k - 1
      have hL_ge : n / 2 ≤ L := by dsimp [L, k]; omega
      have harg : ((n - S : ℕ) : ℝ) + γ = ((k : ℝ) + γ) + ((L + 1 : ℕ) : ℝ) := by
        have h1 : n - S = k + (L + 1) := by dsimp [L, k]; omega
        rw [h1]; push_cast; ring
      have hg_prod : Real.Gamma (((n - S : ℕ) : ℝ) + γ) =
          (∏ i ∈ range (L + 1), ((k : ℝ) + γ + (i : ℝ))) * Real.Gamma ((k : ℝ) + γ) := by
        rw [harg, gamma_add_nat_eq_prod (by positivity) (L + 1)]
      have hfac_le : γ * ((n / 2).factorial : ℝ) ≤
          ∏ i ∈ range (L + 1), ((k : ℝ) + γ + (i : ℝ)) := by
        rw [prod_range_succ']
        have h0 : γ ≤ (k : ℝ) + γ + (0 : ℕ) := by
          simp only [Nat.cast_zero, add_zero]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have h1 : (L.factorial : ℝ) ≤ ∏ i ∈ range L, ((k : ℝ) + γ + ((i + 1 : ℕ) : ℝ)) := by
          rw [← Finset.prod_Ico_id_eq_factorial, prod_Ico_eq_prod_range]; push_cast
          exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
            linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have h2 : ((n / 2).factorial : ℝ) ≤ (L.factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le hL_ge)
        calc γ * ((n / 2).factorial : ℝ) ≤ γ * (L.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left h2 hγ.le
          _ = (L.factorial : ℝ) * γ := mul_comm _ _
          _ ≤ (∏ i ∈ range L, ((k : ℝ) + γ + ((i + 1 : ℕ) : ℝ))) *
                ((k : ℝ) + γ + ((0 : ℕ) : ℝ)) :=
              mul_le_mul h1 h0 hγ.le (Finset.prod_nonneg fun _ _ ↦ by positivity)
      have hden_pos : 0 < γ * ((n / 2).factorial : ℝ) :=
        mul_pos hγ (Nat.cast_pos.mpr (n / 2).factorial_pos)
      rw [one_div_mul_eq_div, le_div_iff₀ hden_pos, mul_comm, hg_prod]
      exact mul_le_mul_of_nonneg_right hfac_le (Real.Gamma_pos_of_pos (by positivity)).le
    calc ∑ j ∈ (range (M + 1)).filter (fun j ↦ 4 * (M - j) < n),
            ((A * (n : ℝ)) ^ j / (j.factorial : ℝ)) * Real.Gamma (((M - j : ℕ) : ℝ) + γ)
        ≤ ∑ j ∈ (range (M + 1)).filter (fun j ↦ 4 * (M - j) < n),
            ((A * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
              ((1 / (γ * ((n / 2).factorial : ℝ))) * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hterm j hj) (by positivity)
      _ = (∑ j ∈ (range (M + 1)).filter (fun j ↦ 4 * (M - j) < n),
            (A * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
              ((1 / (γ * ((n / 2).factorial : ℝ))) * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) :=
          (sum_mul _ _ _).symm
      _ ≤ Real.exp (A * (n : ℝ)) *
            ((1 / (γ * ((n / 2).factorial : ℝ))) * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
            (Real.sum_le_exp_of_nonneg (by positivity) (M + 1))
      _ = ((Real.exp A) ^ n / (γ * ((n / 2).factorial : ℝ))) *
            Real.Gamma (((n - S : ℕ) : ℝ) + γ) := by
          rw [mul_comm A (n : ℝ), Real.exp_nat_mul]; ring

/-- Eventual bound $B^n / \lfloor n / 2 \rfloor! \le 1$ as $n \to \infty$ for $B > 0$. -/
theorem pow_div_half_factorial_eventually_le_one (B : ℝ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, B ^ n / ((n / 2).factorial : ℝ) ≤ 1 := by
  let K : ℝ := max B 1 ^ 2
  have hlim : Tendsto (fun m : ℕ ↦ K ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial K).tendsto_atTop_zero
  have hdiv_top : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ Nat.div_le_div_right hab)
      fun m ↦ ⟨2 * m, by omega⟩
  have hev := hdiv_top.eventually (hlim.eventually
    (gt_mem_nhds (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right B 1)))))
  refine hev.mono fun n hn ↦ ?_
  have hBn : B ^ n ≤ max B 1 * K ^ (n / 2) := by
    have h1 : B ^ n ≤ max B 1 ^ n := pow_le_pow_left₀ hB.le (le_max_left B 1) n
    have h2 : n ≤ 2 * (n / 2) + 1 := by omega
    have h3 : max B 1 ^ n ≤ max B 1 ^ (2 * (n / 2) + 1) :=
      pow_le_pow_right₀ (le_max_right B 1) h2
    have h4 : max B 1 ^ (2 * (n / 2) + 1) = max B 1 * K ^ (n / 2) := by
      dsimp [K]; rw [pow_add, pow_one, pow_mul, mul_comm]
    exact h1.trans (h3.trans h4.le)
  have hfac_pos : (0 : ℝ) < ((n / 2).factorial : ℝ) := Nat.cast_pos.mpr (n / 2).factorial_pos
  calc B ^ n / ((n / 2).factorial : ℝ)
      ≤ (max B 1 * K ^ (n / 2)) / ((n / 2).factorial : ℝ) :=
        div_le_div_of_nonneg_right hBn hfac_pos.le
    _ = max B 1 * (K ^ (n / 2) / ((n / 2).factorial : ℝ)) := mul_div_assoc _ _ _
    _ ≤ max B 1 * (max B 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hn.le (le_trans zero_le_one (le_max_right B 1))
    _ = 1 := mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (le_max_right B 1)).ne'

/-- The $r = 0$ contribution $-(2n - 1)^{-1} [x^n] e^{-(2n - 1)x}$ in the binomial expansion of
$-(2n - 1)^{-1} [x^n] C(x)^{-(2n - 1)}$. -/
noncomputable def yukawaR0Term (n : ℕ) : ℝ :=
  -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ))

theorem yukawaR0Term_def :
    yukawaR0Term = fun n ↦ -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ)) := by
  rfl

@[simp]
theorem yukawaR0Term_apply (n : ℕ) :
    yukawaR0Term n = -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ)) := by
  rfl

/-- The $r$-th head binomial summand $-(2n - 1)^{-1} \binom{2n - 1}{r} [x^n] (e^{-(2n - 1)x} W^r)$
in the decomposition of $g_n^{\mathrm{Yukawa}}$. -/
noncomputable def yukawaHeadTerm (r n : ℕ) : ℝ :=
  -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * ((2 * n - 1).choose r : ℝ) *
    coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaW ^ r)

theorem yukawaHeadTerm_def (r : ℕ) :
    yukawaHeadTerm r = fun n ↦
      -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * ((2 * n - 1).choose r : ℝ) *
        coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaW ^ r) := by
  rfl

@[simp]
theorem yukawaHeadTerm_apply (r n : ℕ) :
    yukawaHeadTerm r n =
      -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * ((2 * n - 1).choose r : ℝ) *
        coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaW ^ r) := by
  rfl

/-- The tail sum over $r \ge S$ in the binomial decomposition of $g_n^{\mathrm{Yukawa}}$. -/
noncomputable def yukawaTailTerm (S n : ℕ) : ℝ :=
  -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * ∑ r ∈ Ico S (n / 2 + 1),
    ((2 * n - 1).choose r : ℝ) *
      coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)

theorem yukawaTailTerm_def (S : ℕ) :
    yukawaTailTerm S = fun n ↦
      -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * ∑ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) *
          coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r) := by
  rfl

@[simp]
theorem yukawaTailTerm_apply (S n : ℕ) :
    yukawaTailTerm S n =
      -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * ∑ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) *
          coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r) := by
  rfl

/-- Exact decomposition of $g_n^{\mathrm{Yukawa}}$ into `yukawaR0Term`, finitely many
`yukawaHeadTerm r` terms ($1 \le r < S$), and `yukawaTailTerm S`. -/
theorem coeff_yukawaReal_decomp {S n : ℕ} (hS : 1 ≤ S) (hn : 2 * S ≤ n) :
    coeff n yukawaReal =
      yukawaR0Term n + (∑ r ∈ Ico 1 S, yukawaHeadTerm r n) + yukawaTailTerm S n := by
  have hn1 : 1 ≤ n := by omega
  have h2n1_pos : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_coeff_yukawaReal_eq_neg_coeff_ringInverse_pow hn1
  have hcoeff : coeff n yukawaReal =
      -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * coeff n (Ring.inverse doubleFactorialSeries ^ (2 * n - 1)) := by
    field_simp [h2n1_pos.ne']; linarith
  have hpow : Ring.inverse doubleFactorialSeries ^ (2 * n - 1) =
      expNeg ((2 * n - 1 : ℕ) : ℝ) *
        ∑ r ∈ range (2 * n), C ((2 * n - 1).choose r : ℝ) * yukawaW ^ r := by
    have hU : yukawaU = yukawaW + 1 := by rw [yukawaW_def]; ring
    rw [ringInverse_doubleFactorialSeries_eq, mul_pow, expNeg_pow, hU, add_pow]
    congr 1
    rw [show 2 * n - 1 + 1 = 2 * n by omega]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, ← map_natCast C, mul_comm (yukawaW ^ r)]
  rw [hcoeff, hpow, mul_sum, map_sum]
  have htrunc : ∑ r ∈ range (2 * n),
        coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ) * (C ((2 * n - 1).choose r : ℝ) * yukawaW ^ r)) =
      ∑ r ∈ range (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) *
          coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaW ^ r) := by
    have hsub : range (n / 2 + 1) ⊆ range (2 * n) := fun r hr ↦ by
      simp only [mem_range] at hr ⊢; omega
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun r _ ↦ ?_
      rw [show expNeg ((2 * n - 1 : ℕ) : ℝ) * (C ((2 * n - 1).choose r : ℝ) * yukawaW ^ r) =
        C ((2 * n - 1).choose r : ℝ) * (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaW ^ r) by ring,
        coeff_C_mul]
    · intro r _ hr_not
      have hr_gt : 2 * r > n := by
        simp only [mem_range, not_lt] at hr_not; omega
      have hX : expNeg ((2 * n - 1 : ℕ) : ℝ) * (C ((2 * n - 1).choose r : ℝ) * yukawaW ^ r) =
          X ^ (2 * r) * (C ((2 * n - 1).choose r : ℝ) *
            (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)) := by
        rw [yukawaW_eq_X_sq_mul, mul_pow, ← pow_mul]; ring
      rw [hX, coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ by omega]
  rw [htrunc]
  have hsplit1 : range (n / 2 + 1) = range S ∪ Ico S (n / 2 + 1) := by
    ext r; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj1 : Disjoint (range S) (Ico S (n / 2 + 1)) :=
    disjoint_iff_ne.mpr fun a ha b hb _ ↦ by
      have := mem_range.mp ha; have := (mem_Ico.mp hb).1; omega
  have hsplit2 : range S = {0} ∪ Ico 1 S := by
    ext r; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
  have hdisj2 : Disjoint ({0} : Finset ℕ) (Ico 1 S) := by simp
  rw [hsplit1, sum_union hdisj1, hsplit2, sum_union hdisj2, sum_singleton]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
    yukawaR0Term_apply, yukawaHeadTerm_apply, yukawaTailTerm_apply]
  have htail_rw : ∑ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) * coeff n (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaW ^ r) =
      ∑ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) *
          coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r) := by
    refine sum_congr rfl fun r hr ↦ ?_
    have h2r : 2 * r ≤ n := by have := (mem_Ico.mp hr).2; omega
    have hX : expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaW ^ r =
        X ^ (2 * r) * (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r) := by
      rw [yukawaW_eq_X_sq_mul, mul_pow, ← pow_mul]; ring
    rw [hX, coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd h2r h]
  rw [htail_rw]
  simp only [mul_add, mul_sum, neg_mul, sum_neg_distrib, add_assoc, mul_assoc]

/-- The $r = 0$ term grows at most exponentially and is therefore $O(\Gamma^2_{1/2}(n - R))$ for
every order $R$. -/
theorem yukawaR0Term_isBigO (R : ℕ) :
    yukawaR0Term =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - (R : ℝ))) := by
  have hgeom : yukawaR0Term =O[atTop] (fun n : ℕ ↦ (2 * Real.exp 1) ^ n) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul,
      yukawaR0Term_apply, coeff_expNeg, abs_mul, abs_neg, abs_div, abs_pow]
    have h1 : (((2 * n - 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n - 1))
    have h2 : |(-(((2 * n - 1 : ℕ) : ℝ)))| ≤ 2 * (n : ℝ) := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : 2 * n - 1 ≤ 2 * n)
    have hfac : |(n.factorial : ℝ)| = (n.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr n.factorial_pos)
    rw [abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))), hfac]
    have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
      have hle := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
      have hmem : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
          ∑ i ∈ range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self n))
      simpa [Real.exp_nat_mul, mul_one] using hmem.trans hle
    calc (((2 * n - 1 : ℕ) : ℝ))⁻¹ * (|(-(((2 * n - 1 : ℕ) : ℝ)))| ^ n / (n.factorial : ℝ))
        ≤ 1 * ((2 * (n : ℝ)) ^ n / (n.factorial : ℝ)) := by gcongr
      _ = 2 ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ 2 ^ n * (Real.exp 1) ^ n := by gcongr
      _ = (2 * Real.exp 1) ^ n := (mul_pow _ _ _).symm
  exact hgeom.trans ((Asymptotics.geom_isLittleO_factorialScale (by norm_num : (0 : ℝ) < 2)
    (by positivity : 0 < 2 * Real.exp 1) (1 / 2 - (R : ℝ))).isBigO.congr_right
      fun n ↦ Asymptotics.factorialScale_sub_nat_eq 2 (1 / 2) n R)

private lemma two_pow_mul_gamma_shift_isBigO {γ : ℝ} (hγ : 0 < γ) (R S : ℕ)
    (hS : R + ⌈|γ - 1 / 2|⌉₊ + 2 ≤ S) :
    (fun n : ℕ ↦ (2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - (R : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 : ℝ) ^ ((R : ℝ) - 1 / 2), ?_⟩
  filter_upwards [eventually_ge_atTop (S + 2)] with n hn
  have hnS : S ≤ n := by omega
  have harg_ge : 2 ≤ ((n - S : ℕ) : ℝ) + γ := by
    have : (2 : ℝ) ≤ ((n - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - S)
    linarith
  have harg_le : ((n - S : ℕ) : ℝ) + γ ≤ (n : ℝ) - (R : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub hnS]
    have h1 : γ - 1 / 2 ≤ (⌈|γ - 1 / 2|⌉₊ : ℝ) := (le_abs_self _).trans (Nat.le_ceil _)
    have h2 : (R : ℝ) + (⌈|γ - 1 / 2|⌉₊ : ℝ) + 2 ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  have hpos_rhs : 0 < Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - (R : ℝ)) :=
    Asymptotics.factorialScale_pos (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos_rhs.le]
  have hg_mono := Asymptotics.gamma_mono_of_two_le harg_ge harg_le
  have hpow : (2 : ℝ) ^ ((R : ℝ) - 1 / 2) * (2 : ℝ) ^ ((n : ℝ) - (R : ℝ) + 1 / 2) =
      (2 : ℝ) ^ n := by
    rw [← Real.rpow_add two_pos,
      show (R : ℝ) - 1 / 2 + ((n : ℝ) - (R : ℝ) + 1 / 2) = (n : ℝ) by ring, Real.rpow_natCast]
  calc (2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)
      ≤ (2 : ℝ) ^ n * Real.Gamma ((n : ℝ) - (R : ℝ) + 1 / 2) :=
        mul_le_mul_of_nonneg_left hg_mono (by positivity)
    _ = (2 : ℝ) ^ ((R : ℝ) - 1 / 2) *
          Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - (R : ℝ)) := by
        rw [Asymptotics.factorialScale_apply, ← hpow]; ring

/-- For every target truncation order $R$, there exists a cutoff $S \ge 2$ such that
`yukawaTailTerm S` is $O(\Gamma^2_{1/2}(n - R))$ as $n \to \infty$. -/
theorem exists_tail_cutoff_isBigO (R : ℕ) :
    ∃ S ≥ 2, yukawaTailTerm S =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - (R : ℝ))) := by
  obtain ⟨D₀, hD₀, γ, hγ, hVb⟩ := exists_yukawaV_pow_bound
  let S : ℕ := R + ⌈|γ - 1 / 2|⌉₊ + 2
  refine ⟨S, by omega, ?_⟩
  let B : ℝ := 8 * max (2 * D₀) 1 * Real.exp 1
  suffices hdom : yukawaTailTerm S =O[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) from
    hdom.trans (two_pow_mul_gamma_shift_isBigO hγ R S le_rfl)
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp 4 * Real.exp (16 * D₀) + γ⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * S + 12),
    pow_div_half_factorial_eventually_le_one B (by positivity)] with n hn hB_le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Real.Gamma_pos_of_pos (by positivity)).le), yukawaTailTerm_apply]
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))]
  have hinv_le : (((2 * n - 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n - 1))
  have hstep1 : ∀ r ∈ Ico S (n / 2 + 1),
      |coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)| ≤
        (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
          ((if n ≤ 4 * (n - 2 * r) then
              Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) else 0) +
            ((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
              Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
    intro r hr
    have hrS : S ≤ r := (mem_Ico.mp hr).1
    have h2r : 2 * r ≤ n := by have := (mem_Ico.mp hr).2; omega
    let M : ℕ := n - 2 * r
    rw [coeff_mul_eq_sum_range]
    have h1 : |∑ j ∈ range (M + 1), coeff j (expNeg ((2 * n - 1 : ℕ) : ℝ)) *
          coeff (M - j) (yukawaV ^ r)| ≤
        (2 * D₀) ^ r * 2 ^ M * ∑ j ∈ range (M + 1),
          (((1 : ℝ) * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
            Real.Gamma (((M - j : ℕ) : ℝ) + γ) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [abs_mul, coeff_expNeg, abs_div, abs_pow, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Nat.cast_pos.mpr j.factorial_pos)]
      have h2n_le : (((2 * n - 1 : ℕ) : ℝ)) ^ j ≤ (2 * (n : ℝ)) ^ j :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 2 * n - 1 ≤ 2 * n)) j
      have hpow2 : (2 : ℝ) ^ j * (2 : ℝ) ^ (M - j) = (2 : ℝ) ^ M := by
        rw [← pow_add, Nat.add_sub_of_le hjM]
      calc (((2 * n - 1 : ℕ) : ℝ) ^ j / (j.factorial : ℝ)) * |coeff (M - j) (yukawaV ^ r)|
          ≤ ((2 * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
              ((2 * D₀) ^ r * 2 ^ (M - j) * Real.Gamma (((M - j : ℕ) : ℝ) + γ)) :=
            mul_le_mul (div_le_div_of_nonneg_right h2n_le (by positivity))
              (hVb r (M - j) (by omega)) (abs_nonneg _) (by positivity)
        _ = (2 * D₀) ^ r * 2 ^ M * ((((1 : ℝ) * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
              Real.Gamma (((M - j : ℕ) : ℝ) + γ)) := by
            rw [mul_pow, one_mul, ← hpow2]; ring
    have h2 := sum_pow_div_factorial_mul_gamma_le hγ zero_le_one S n M hn (by dsimp [M]; omega)
    rw [mul_one] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hpart1 : ∑ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
          (if n ≤ 4 * (n - 2 * r) then
            Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) else 0) ≤
      Real.exp 4 * Real.exp (16 * D₀) *
        ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
    have hterm1 : ∀ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
          (if n ≤ 4 * (n - 2 * r) then
            Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) else 0) ≤
        ((16 * D₀) ^ r / (r.factorial : ℝ)) *
          (Real.exp 4 * (2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
      intro r hr
      have hrS : S ≤ r := (mem_Ico.mp hr).1
      have h2r : 2 * r ≤ n := by have := (mem_Ico.mp hr).2; omega
      by_cases hcond : n ≤ 4 * (n - 2 * r)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        have hch : ((2 * n - 1).choose r : ℝ) ≤ (2 * (n : ℝ)) ^ r / (r.factorial : ℝ) :=
          (nat_choose_le_pow_div_factorial (2 * n - 1) r).trans
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast (by omega : 2 * n - 1 ≤ 2 * n)) r) (by positivity))
        have hk_ge : (n : ℝ) ≤ 4 * (((n - 2 * r : ℕ) : ℝ)) := by exact_mod_cast hcond
        have hprod_ge : ((n : ℝ) / 4) ^ r ≤
            ∏ i ∈ range r, (((n - 2 * r : ℕ) : ℝ) + γ + (i : ℝ)) := by
          calc ((n : ℝ) / 4) ^ r = ∏ _i ∈ range r, ((n : ℝ) / 4) := by simp [div_pow]
            _ ≤ ∏ i ∈ range r, (((n - 2 * r : ℕ) : ℝ) + γ + (i : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
                linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
        have hg_r : ((n : ℝ) / 4) ^ r * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) ≤
            Real.Gamma (((n - S : ℕ) : ℝ) + γ) := by
          have harg : ((n - r : ℕ) : ℝ) + γ = (((n - 2 * r : ℕ) : ℝ) + γ) + (r : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub h2r]; push_cast; ring
          have h1 : ((n : ℝ) / 4) ^ r * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) ≤
              Real.Gamma (((n - r : ℕ) : ℝ) + γ) := by
            rw [harg, gamma_add_nat_eq_prod (by positivity) r]
            exact mul_le_mul_of_nonneg_right hprod_ge (Real.Gamma_pos_of_pos (by positivity)).le
          have hnr2 : (2 : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - r)
          have hnrS : ((n - r : ℕ) : ℝ) + γ ≤ ((n - S : ℕ) : ℝ) + γ := by
            have : n - r ≤ n - S := by omega
            gcongr
          exact h1.trans (Asymptotics.gamma_mono_of_two_le (by linarith) hnrS)
        have h2pow : (2 : ℝ) ^ (n - 2 * r) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        calc ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
                (Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ))
            ≤ ((2 * (n : ℝ)) ^ r / (r.factorial : ℝ)) * (2 * D₀) ^ r * (2 : ℝ) ^ n *
                (Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ)) := by gcongr
          _ = ((16 * D₀) ^ r / (r.factorial : ℝ)) * Real.exp 4 * (2 : ℝ) ^ n *
                (((n : ℝ) / 4) ^ r * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ)) := by
              have h16 : (16 * D₀) ^ r = (2 : ℝ) ^ r * (4 : ℝ) ^ r * (2 * D₀) ^ r := by
                rw [← mul_pow, ← mul_pow]; ring
              rw [h16, mul_pow, div_pow]
              field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) r).ne']
          _ ≤ ((16 * D₀) ^ r / (r.factorial : ℝ)) *
                (Real.exp 4 * (2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
              nlinarith [mul_le_mul_of_nonneg_left hg_r
                (by positivity : 0 ≤ ((16 * D₀) ^ r / (r.factorial : ℝ)) * Real.exp 4 * 2 ^ n)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mul_zero]; positivity
    have hsub : Ico S (n / 2 + 1) ⊆ range (n / 2 + 1) :=
      fun _ hx ↦ mem_range.mpr (mem_Ico.mp hx).2
    have hexp16 : ∑ r ∈ Ico S (n / 2 + 1), (16 * D₀) ^ r / (r.factorial : ℝ) ≤
        Real.exp (16 * D₀) :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (Real.sum_le_exp_of_nonneg (by positivity) (n / 2 + 1))
    calc ∑ r ∈ Ico S (n / 2 + 1),
            ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
              (if n ≤ 4 * (n - 2 * r) then
                Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) else 0)
        ≤ (∑ r ∈ Ico S (n / 2 + 1), (16 * D₀) ^ r / (r.factorial : ℝ)) *
            (Real.exp 4 * (2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
          rw [sum_mul]; exact sum_le_sum hterm1
      _ ≤ Real.exp 4 * Real.exp (16 * D₀) *
            ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
          nlinarith [mul_le_mul_of_nonneg_right hexp16
            (by positivity : 0 ≤ Real.exp 4 * (2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ))]
  have hpart2 : ∑ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
          (((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
            Real.Gamma (((n - S : ℕ) : ℝ) + γ)) ≤
      γ⁻¹ * ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
    have hterm_b : ∀ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) ≤
          (4 * max (2 * D₀) 1) ^ n * (2 : ℝ) ^ n := by
      intro r hr
      have hr_le : r ≤ n := by have := (mem_Ico.mp hr).2; omega
      have hch : ((2 * n - 1).choose r : ℝ) ≤ (4 : ℝ) ^ n := by
        let m : ℕ := 2 * n - 1
        have h2 : m.choose r ≤ ∑ i ∈ range (m + 1), m.choose i :=
          Finset.single_le_sum (f := fun i ↦ m.choose i) (fun _ _ ↦ Nat.zero_le _)
            (mem_range.mpr (by dsimp [m]; omega))
        rw [Nat.sum_range_choose] at h2
        have h3 : 2 ^ m ≤ 4 ^ n :=
          (Nat.pow_le_pow_right (by omega) (by dsimp [m]; omega : m ≤ 2 * n)).trans
            (by rw [pow_mul]; rfl)
        exact_mod_cast h2.trans h3
      have hD : (2 * D₀) ^ r ≤ max (2 * D₀) 1 ^ n :=
        (pow_le_pow_left₀ (by positivity) (le_max_left _ _) r).trans
          (pow_le_pow_right₀ (le_max_right _ _) hr_le)
      have h2p : (2 : ℝ) ^ (n - 2 * r) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      calc ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r)
          ≤ (4 : ℝ) ^ n * max (2 * D₀) 1 ^ n * (2 : ℝ) ^ n := by gcongr
        _ = (4 * max (2 * D₀) 1) ^ n * (2 : ℝ) ^ n := by rw [mul_pow]
    have hcard : ((Ico S (n / 2 + 1)).card : ℝ) ≤ (2 : ℝ) ^ n := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : n / 2 + 1 - S ≤ n + 1).trans
        (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    have hBpow : B ^ n = (2 : ℝ) ^ n * (4 * max (2 * D₀) 1) ^ n * (Real.exp 1) ^ n := by
      dsimp [B]; rw [show 8 * max (2 * D₀) 1 * Real.exp 1 =
        2 * (4 * max (2 * D₀) 1) * Real.exp 1 by ring, mul_pow, mul_pow]
    calc ∑ r ∈ Ico S (n / 2 + 1),
            ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
              (((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
                Real.Gamma (((n - S : ℕ) : ℝ) + γ))
        ≤ ∑ _r ∈ Ico S (n / 2 + 1), (((4 * max (2 * D₀) 1) ^ n * (2 : ℝ) ^ n) *
            (((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
              Real.Gamma (((n - S : ℕ) : ℝ) + γ))) :=
          sum_le_sum fun r hr ↦
            mul_le_mul_of_nonneg_right (hterm_b r hr) (by positivity)
      _ = ((Ico S (n / 2 + 1)).card : ℝ) * (((4 * max (2 * D₀) 1) ^ n * (2 : ℝ) ^ n) *
            (((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
              Real.Gamma (((n - S : ℕ) : ℝ) + γ))) := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * (((4 * max (2 * D₀) 1) ^ n * (2 : ℝ) ^ n) *
            (((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
              Real.Gamma (((n - S : ℕ) : ℝ) + γ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (B ^ n / ((n / 2).factorial : ℝ)) *
            (γ⁻¹ * ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ))) := by rw [hBpow]; ring
      _ ≤ 1 * (γ⁻¹ * ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ))) :=
          mul_le_mul_of_nonneg_right hB_le
            (by positivity : 0 ≤ γ⁻¹ * ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)))
      _ = γ⁻¹ * ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := one_mul _
  have hsum_abs : |∑ r ∈ Ico S (n / 2 + 1),
        ((2 * n - 1).choose r : ℝ) *
          coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)| ≤
      (Real.exp 4 * Real.exp (16 * D₀) + γ⁻¹) *
        ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
    calc |∑ r ∈ Ico S (n / 2 + 1),
            ((2 * n - 1).choose r : ℝ) *
              coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)|
        ≤ ∑ r ∈ Ico S (n / 2 + 1),
            |((2 * n - 1).choose r : ℝ) *
              coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Ico S (n / 2 + 1),
            (((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
              (if n ≤ 4 * (n - 2 * r) then
                Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) else 0) +
            ((2 * n - 1).choose r : ℝ) * (2 * D₀) ^ r * 2 ^ (n - 2 * r) *
              (((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
                Real.Gamma (((n - S : ℕ) : ℝ) + γ))) := by
          refine sum_le_sum fun r hr ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc ((2 * n - 1).choose r : ℝ) *
                  |coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)|
              ≤ ((2 * n - 1).choose r : ℝ) * ((2 * D₀) ^ r * 2 ^ (n - 2 * r) *
                  ((if n ≤ 4 * (n - 2 * r) then
                      Real.exp 4 * Real.Gamma (((n - 2 * r : ℕ) : ℝ) + γ) else 0) +
                    ((Real.exp 1) ^ n / (γ * ((n / 2).factorial : ℝ))) *
                      Real.Gamma (((n - S : ℕ) : ℝ) + γ))) :=
                mul_le_mul_of_nonneg_left (hstep1 r hr) (Nat.cast_nonneg _)
            _ = _ := by ring
      _ ≤ (Real.exp 4 * Real.exp (16 * D₀) + γ⁻¹) *
            ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
          rw [sum_add_distrib]; linarith
  calc (((2 * n - 1 : ℕ) : ℝ))⁻¹ * |∑ r ∈ Ico S (n / 2 + 1),
          ((2 * n - 1).choose r : ℝ) *
            coeff (n - 2 * r) (expNeg ((2 * n - 1 : ℕ) : ℝ) * yukawaV ^ r)|
      ≤ 1 * ((Real.exp 4 * Real.exp (16 * D₀) + γ⁻¹) *
          ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ))) :=
        mul_le_mul hinv_le hsum_abs (abs_nonneg _) zero_le_one
    _ = (Real.exp 4 * Real.exp (16 * D₀) + γ⁻¹) *
          ((2 : ℝ) ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := one_mul _

end ExponentialFactorizationAndTailBounds

end Papers.arxiv_2408_15883
