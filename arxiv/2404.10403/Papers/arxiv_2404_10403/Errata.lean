module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Ilyoskhuja Sulaymonov,
   "Determining the order of time and spatial fractional derivatives", arXiv:2404.10403v1,
   https://arxiv.org/abs/2404.10403v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10403.Defs
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.Spectral.HilbertScale
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2404.10403v1`

Concrete, `sorry`-free Lean 4 counterexamples on genuine carriers for the five source discrepancies
documented in Ravshan Ashurov and Ilyoskhuja Sulaymonov, *Determining the order of time and
spatial fractional derivatives* (`arXiv:2404.10403v1`, `CC BY 4.0`):

1. **Spatial regularity in Definition 2.1 (`main.tex:225`)**:
   `errataDatum` and `errataEigval` witness that the forward Fourier-Mittag-Leffler series
   $u(t)$ at $t = 1$ lies in $D(A^{1/2})$ (the domain required by the PDE $D_t^\rho u + A^\sigma u
   = 0$ for $\sigma = 1/2$) without lying in $D(A^1)$ (`erratum_def1_not_mem_domain_A`).
2. **Arc derivative bound as $t \to 1^+$ (Lemma 3.2, `main.tex:361`)**:
   `erratum_lem3_not_bound_near_one` shows that $\|g'(1/2)\|$ is strictly positive at $t = 1$ and
   continuous at $t = 1$, so $\|g'(1/2)\| \le C \ln t / (\lambda^\sigma t^{1/2})^2$ cannot hold
   for all $t > 1$.
3. **Principal-part derivative bound near $t = 1$ (Lemma 3.3, Eq. (3.6),
   `main.tex:391-392`)**:
   `erratum_lem1_principal_deriv_near_one` exhibits explicit $t = 11/10 > 1$ and $\rho = 1/100
   \in (0, 1)$ where $\partial_\rho p(\rho, 1, t) > -1 / (1^1 t^\rho)$.
4. **Missing $\lambda_1^\sigma$ factor in Theorem 2.5 (Eq. (2.5),
   `main.tex:265`)**:
   `erratum_t2_missing_lambda_pow_sigma` shows that for $\lambda_1 = 2$, $\sigma = 1$,
   $\rho_0 = 1/2$, and any $t_0 \ge 2$, the upper endpoint $E_{1/2}(-t_0^{1/2})$ in Eq. (2.5)
   strictly exceeds the true upper endpoint $E_{1/2}(-2 t_0^{1/2})$, leaving a non-empty gap of
   admissible $d_0$ values with no solution $\rho \in [1/2, 1)$.
5. **Decoupled box inequalities vs. curvilinear image in Theorem 2.7
   (Eqs. (2.5) and (2.7), `main.tex:294-298`)**:
   `erratum_t3_box_not_in_image` constructs data $(d_0, d_1)$ in the decoupled product rectangle
   that do not lie in the image of $[1/4, 3/4] \times (0, \infty)$ under
   $(\rho, \sigma) \mapsto
   (E_\rho(-\lambda_1^\sigma t_0^\rho), E_\rho(-\lambda_1^\sigma t_1^\rho))$.
-/

@[expose] public section

open scoped InnerProductSpace Real Topology Interval
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

/-! ### Note 1: Spatial Regularity in Definition 2.1 (`main.tex:225`) -/

section ErratumDef1

/-- Concrete initial datum $\varphi = ((k + 1)^{-1})_{k \ge 0} \in \ell^2(\mathbb{N}, \mathbb{R})$
with $\varphi \in D(A^0) \setminus D(A^{1/2})$ for $\lambda_k = (k + 1)^2$. -/
noncomputable def errataDatum : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, by
    change Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr fun k ↦ ?_
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, one_div, inv_pow]⟩

/-- Coordinate evaluation of `errataDatum`. -/
@[simp]
theorem errataDatum_apply (k : ℕ) : errataDatum k = ((k : ℝ) + 1)⁻¹ := rfl

/-- Concrete spectral eigenvalue sequence $\lambda_k = (k + 1)^2$. -/
def errataEigval (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

/-- Coordinate evaluation of `errataEigval`. -/
@[simp, grind =]
theorem errataEigval_apply (k : ℕ) : errataEigval k = ((k : ℝ) + 1) ^ 2 := rfl

/-- `errataEigval` satisfies the standing spectral assumptions $0 < \lambda_0 \le \lambda_1 \le
\dots \to +\infty$. -/
theorem isSpectralEigenvalues_errataEigval : IsSpectralEigenvalues errataEigval := by
  refine ⟨by norm_num [errataEigval], fun m n hmn ↦ ?_,
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩
  dsimp [errataEigval]
  have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]

private lemma summable_inv_nat_add_one_sq : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹ :=
  ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr fun k ↦ by
    rw [one_div, Real.rpow_two, sq_abs]

private lemma repr_forwardSeries_errata (k : ℕ) :
    HilbertBasis.stdL2Basis.repr
        (forwardSeries HilbertBasis.stdL2Basis errataEigval errataDatum (1 / 2) (1 / 2) 1) k =
      ((k : ℝ) + 1)⁻¹ * Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1)) := by
  obtain ⟨_, _, C₂, hC₂, hbound⟩ := Real.exists_two_sided_mittagLefflerOne_neg_bound
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by norm_num : (1 / 2 : ℝ) < 1)
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  let c : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹ * Real.mittagLefflerOne (1 / 2) (-((j : ℝ) + 1))
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine (summable_inv_nat_add_one_sq.mul_left ((C₂ / Real.Gamma (1 / 2)) ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun j ↦ ?_)
    have hj : 0 ≤ (j : ℝ) + 1 := by positivity
    have hml_pos := Real.mittagLeffler_neg_pos (α := 1 / 2) (β := 1) (ξ := (j : ℝ) + 1)
      (by norm_num) (by norm_num) (by norm_num) hj
    have hml_up := (hbound (1 / 2) ⟨le_rfl, le_rfl⟩ ((j : ℝ) + 1) hj).2
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hml_up
    have hml_le : Real.mittagLefflerOne (1 / 2) (-((j : ℝ) + 1)) ≤ C₂ / Real.Gamma (1 / 2) :=
      hml_up.trans (div_le_div_of_nonneg_left hC₂.le hG (by nlinarith))
    have hc_pos : 0 < c j := mul_pos (by positivity) hml_pos
    have hc_le : c j ≤ (C₂ / Real.Gamma (1 / 2)) * ((j : ℝ) + 1)⁻¹ := by
      dsimp [c]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hml_le (by positivity)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos hc_pos]
    calc (c j) ^ 2 ≤ ((C₂ / Real.Gamma (1 / 2)) * ((j : ℝ) + 1)⁻¹) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hc_pos, abs_of_nonneg (by positivity)]; exact hc_le)
      _ = (C₂ / Real.Gamma (1 / 2)) ^ 2 * (((j : ℝ) + 1) ^ 2)⁻¹ := by rw [← inv_pow]; ring
  have hseries : forwardSeries HilbertBasis.stdL2Basis errataEigval errataDatum (1 / 2) (1 / 2) 1 =
      ∑' j : ℕ, c j • HilbertBasis.stdL2Basis j := by
    rw [forwardSeries_def]; congr 1; ext j
    have heig : (errataEigval j) ^ (1 / 2 : ℝ) = (j : ℝ) + 1 := by
      rw [errataEigval_apply, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    simp only [HilbertBasis.stdL2Basis_repr_apply, errataDatum_apply, heig,
      Real.one_rpow, mul_one, c]
  rw [hseries, (HilbertBasis.stdL2Basis.hasSum_repr_symm ⟨c, hmem⟩).tsum_eq,
    HilbertBasis.stdL2Basis.repr.apply_symm_apply]

/-- **Note 1 (Definition 2.1, `main.tex:225`)**: for $\varphi = ((k+1)^{-1}) \in H$,
$\lambda_k = (k+1)^2$, $\sigma = 1/2$, $\rho = 1/2$, and $t = 1$, the forward series $u(1)$ belongs
to $D(A^{1/2})$ (the spatial domain required by the PDE $D_t^\rho u + A^\sigma u = 0$) yet fails
to belong to $D(A^1)$. -/
theorem erratum_def1_not_mem_domain_A :
    HilbertBasis.stdL2Basis.MemHilbertScale errataEigval (1 / 2)
        (forwardSeries HilbertBasis.stdL2Basis errataEigval errataDatum (1 / 2) (1 / 2) 1) ∧
      ¬ HilbertBasis.stdL2Basis.MemHilbertScale errataEigval 1
        (forwardSeries HilbertBasis.stdL2Basis errataEigval errataDatum (1 / 2) (1 / 2) 1) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := Real.exists_two_sided_mittagLefflerOne_neg_bound
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by norm_num : (1 / 2 : ℝ) < 1)
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [HilbertBasis.memHilbertScale_def]
    refine (summable_inv_nat_add_one_sq.mul_left ((C₂ / Real.Gamma (1 / 2)) ^ 2)).of_nonneg_of_le
      (fun k ↦ by dsimp only [errataEigval]; positivity)
      (fun k ↦ ?_)
    rw [repr_forwardSeries_errata k, errataEigval_apply,
      show (((k : ℝ) + 1) ^ 2) ^ (2 * (1 / 2 : ℝ)) = ((k : ℝ) + 1) ^ 2 by norm_num]
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hml_up := (hbound (1 / 2) ⟨le_rfl, le_rfl⟩ ((k : ℝ) + 1) hk.le).2
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hml_up
    have hml_le : Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1)) ≤
        (C₂ / Real.Gamma (1 / 2)) * ((k : ℝ) + 1)⁻¹ :=
      hml_up.trans (by
        calc C₂ / (Real.Gamma (1 / 2) * (1 + ((k : ℝ) + 1)))
            ≤ C₂ / (Real.Gamma (1 / 2) * ((k : ℝ) + 1)) :=
              div_le_div_of_nonneg_left hC₂.le (by positivity) (by nlinarith)
          _ = (C₂ / Real.Gamma (1 / 2)) * ((k : ℝ) + 1)⁻¹ := by
              field_simp [hG.ne', hk.ne'])
    have hterm_eq : ((k : ℝ) + 1) ^ 2 *
        (((k : ℝ) + 1)⁻¹ * Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1))) ^ 2 =
        (Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1))) ^ 2 := by field_simp [hk.ne']
    rw [hterm_eq]
    have hml_nn : 0 ≤ Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1)) :=
      (Real.mittagLeffler_neg_pos (α := 1 / 2) (β := 1) (ξ := (k : ℝ) + 1)
        (by norm_num) (by norm_num) (by norm_num) hk.le).le
    calc (Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1))) ^ 2
        ≤ ((C₂ / Real.Gamma (1 / 2)) * ((k : ℝ) + 1)⁻¹) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hml_nn, abs_of_nonneg (by positivity)]; exact hml_le)
      _ = (C₂ / Real.Gamma (1 / 2)) ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by rw [← inv_pow]; ring
  · rw [HilbertBasis.memHilbertScale_def]
    intro hsum
    let c₀ : ℝ := (C₁ / (2 * Real.Gamma (1 / 2))) ^ 2
    have hge (k : ℕ) : c₀ ≤ (errataEigval k) ^ (2 * (1 : ℝ)) *
        (HilbertBasis.stdL2Basis.repr
          (forwardSeries HilbertBasis.stdL2Basis errataEigval errataDatum
            (1 / 2) (1 / 2) 1) k) ^ 2 := by
      rw [repr_forwardSeries_errata k, errataEigval_apply]
      have hk : 0 < (k : ℝ) + 1 := by positivity
      have hpow : (((k : ℝ) + 1) ^ 2) ^ (2 * (1 : ℝ)) = ((k : ℝ) + 1) ^ 4 := by
        rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
      rw [hpow]
      have hml_low := (hbound (1 / 2) ⟨le_rfl, le_rfl⟩ ((k : ℝ) + 1) hk.le).1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hml_low
      have hdiv : C₁ / (Real.Gamma (1 / 2) * (2 * ((k : ℝ) + 1))) ≤
          C₁ / (Real.Gamma (1 / 2) * (1 + ((k : ℝ) + 1))) :=
        div_le_div_of_nonneg_left hC₁.le (by positivity) (by nlinarith)
      have hml_ge : (C₁ / (2 * Real.Gamma (1 / 2))) * ((k : ℝ) + 1)⁻¹ ≤
          Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1)) :=
        (le_of_eq (by field_simp [hG.ne', hk.ne'])).trans (hdiv.trans hml_low)
      have hprod_ge : C₁ / (2 * Real.Gamma (1 / 2)) ≤
          ((k : ℝ) + 1) ^ 2 *
            (((k : ℝ) + 1)⁻¹ * Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1))) := by
        calc C₁ / (2 * Real.Gamma (1 / 2))
            = ((k : ℝ) + 1) ^ 2 *
                (((k : ℝ) + 1)⁻¹ * ((C₁ / (2 * Real.Gamma (1 / 2))) * ((k : ℝ) + 1)⁻¹)) := by
              field_simp [hk.ne']
          _ ≤ _ := by gcongr
      calc c₀ = (C₁ / (2 * Real.Gamma (1 / 2))) ^ 2 := rfl
        _ ≤ (((k : ℝ) + 1) ^ 2 *
              (((k : ℝ) + 1)⁻¹ * Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1)))) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos (by positivity), abs_of_pos (lt_of_lt_of_le (by positivity) hprod_ge)]
              exact hprod_ge)
        _ = ((k : ℝ) + 1) ^ 4 *
              (((k : ℝ) + 1)⁻¹ * Real.mittagLefflerOne (1 / 2) (-((k : ℝ) + 1))) ^ 2 := by ring
    linarith [ge_of_tendsto hsum.tendsto_atTop_zero (Eventually.of_forall hge),
      show 0 < c₀ by positivity]

end ErratumDef1

/-! ### Note 2: Hankel Arc Derivative Bound Near $t = 1$ (Lemma 3.2, `main.tex:361`) -/

section ErratumLem3

private noncomputable def hankelArcSimple (t ρ s : ℝ) : ℂ :=
  ((3 / 8 : ℝ) : ℂ) / ((t ^ ρ : ℝ) : ℂ) *
    (Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((3 * Real.pi / 2 * ρ * s : ℝ) : ℂ)) /
      (Complex.exp (Complex.I * ((3 * Real.pi / 4 * ρ * s : ℝ) : ℂ)) + ((t ^ ρ : ℝ) : ℂ)))

private lemma hankelArcDenom_re_pos {t ρ s : ℝ} (ht : 1 / 2 < t)
    (hρ : ρ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (Complex.exp (Complex.I * ((3 * Real.pi / 4 * ρ * s : ℝ) : ℂ)) +
      ((t ^ ρ : ℝ) : ℂ)).re := by
  have harg : Complex.I * ((3 * Real.pi / 4 * ρ * s : ℝ) : ℂ) =
      ((3 * Real.pi / 4 * ρ * s : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [Complex.add_re, harg, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2⟩
  have habs : |3 * Real.pi / 4 * ρ * s| ≤ 9 * Real.pi / 16 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * Real.pi / 4),
      abs_of_pos hρ0]
    have h1 : 3 * Real.pi / 4 * ρ * |s| ≤ 3 * Real.pi / 4 * ρ * 1 :=
      mul_le_mul_of_nonneg_left hs_abs (by positivity)
    nlinarith [Real.pi_pos, hρ.2]
  have hcos_two_thirds : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hcos : -(1 / 2 : ℝ) < Real.cos (3 * Real.pi / 4 * ρ * s) := by
    rw [← Real.cos_abs, ← hcos_two_thirds]
    exact Real.strictAntiOn_cos
      ⟨by positivity, by nlinarith [Real.pi_pos, abs_nonneg (3 * Real.pi / 4 * ρ * s)]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hrpow : (1 / 2 : ℝ) < t ^ ρ := by
    have h1 : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (y := (1 : ℝ))
        (z := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hρ.2.le).trans_lt
      (Real.rpow_lt_rpow (by norm_num) ht (by linarith [hρ.1])))
  linarith

private lemma hankelArc_eq_integral_simple {t ρ : ℝ} (ht : 0 < t)
    (hρ : ρ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    hankelArc 1 1 t ρ = ∫ s in (-1 : ℝ)..(1 : ℝ), hankelArcSimple t ρ s := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have htr : 0 < t ^ ρ := Real.rpow_pos_of_pos ht ρ
  change Complex.I * ((3 * Real.pi / 4 * ρ : ℝ) : ℂ) *
      ∫ s in (-1 : ℝ)..(1 : ℝ),
        hankelKernel 1 1 t
          (Complex.exp (Complex.I * ((3 * Real.pi / 4 * ρ : ℝ) : ℂ) * (s : ℂ))) ρ *
          Complex.exp (Complex.I * ((3 * Real.pi / 4 * ρ : ℝ) : ℂ) * (s : ℂ)) = _
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  rw [hankelKernel_def]; dsimp only [hankelArcSimple]
  set β : ℂ := ((3 * Real.pi / 4 * ρ : ℝ) : ℂ)
  set z : ℂ := Complex.I * β * (s : ℂ)
  have hzim : z.im = 3 * Real.pi / 4 * ρ * s := by simp [z, β, mul_left_comm, mul_comm]
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2⟩
  have hzim_bound : |z.im| < Real.pi := by
    rw [hzim, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * Real.pi / 4),
      abs_of_pos hρ0]
    have h1 : 3 * Real.pi / 4 * ρ * |s| ≤ 3 * Real.pi / 4 * ρ * 1 :=
      mul_le_mul_of_nonneg_left hs_abs (by positivity)
    nlinarith [Real.pi_pos, hρ.2]
  have hcpow : (Complex.exp z) ^ ((1 / ρ : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero z),
      Complex.log_exp (abs_lt.mp hzim_bound).1 (abs_lt.mp hzim_bound).2.le]
    congr 1; simp only [z, β, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one]; field_simp [hρ0.ne']
  have hexp_mul : Complex.exp z * Complex.exp z =
      Complex.exp (Complex.I * ((3 * Real.pi / 2 * ρ * s : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [z, β, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have harg_den : z = Complex.I * ((3 * Real.pi / 4 * ρ * s : ℝ) : ℂ) := by
    simp only [z, β, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  rw [hcpow, Real.one_rpow, Complex.ofReal_one, one_mul]
  have hpref : Complex.I * β *
      (1 / (2 * (Real.pi : ℂ) * Complex.I * 1 * (ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ))) =
      ((3 / 8 : ℝ) : ℂ) / ((t ^ ρ : ℝ) : ℂ) := by
    simp only [β, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hρ0.ne', htr.ne']; norm_num
  calc Complex.I * β *
        ((1 / (2 * (Real.pi : ℂ) * Complex.I * 1 * (ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ))) *
          (Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ))) *
            Complex.exp z / (Complex.exp z + ((t ^ ρ : ℝ) : ℂ))) * Complex.exp z)
      = (Complex.I * β *
          (1 / (2 * (Real.pi : ℂ) * Complex.I * 1 * (ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ)))) *
          (Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ))) *
            (Complex.exp z * Complex.exp z) / (Complex.exp z + ((t ^ ρ : ℝ) : ℂ))) := by ring
    _ = ((3 / 8 : ℝ) : ℂ) / ((t ^ ρ : ℝ) : ℂ) *
          (Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((3 * Real.pi / 2 * ρ * s : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * ((3 * Real.pi / 4 * ρ * s : ℝ) : ℂ)) +
              ((t ^ ρ : ℝ) : ℂ))) := by rw [hpref, hexp_mul, harg_den]

private lemma contDiffOn_hankelArcSimple :
    ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ hankelArcSimple p.1.1 p.1.2 p.2)
      ((Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4)) ×ˢ Set.uIcc (-1 : ℝ) 1) := by
  set U := (Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4)) ×ˢ Set.uIcc (-1 : ℝ) 1
  have ht_pos : ∀ p ∈ U, 0 < p.1.1 := fun p hp ↦ by linarith [hp.1.1.1]
  have hrpow : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ ((p.1.1 ^ p.1.2 : ℝ) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiff_fst.fst.contDiffOn.rpow contDiff_fst.snd.contDiffOn fun p hp ↦ (ht_pos p hp).ne')
  have hexp0 : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * p.2 : ℝ) : ℂ)))) U :=
    (Complex.contDiff_exp.comp (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd))))).contDiffOn
  have hexp1 : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.I * ((3 * Real.pi / 2 * p.1.2 * p.2 : ℝ) : ℂ))) U :=
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_fst.snd).mul contDiff_snd)))).contDiffOn
  have hexp2 : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.I * ((3 * Real.pi / 4 * p.1.2 * p.2 : ℝ) : ℂ))) U :=
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_fst.snd).mul contDiff_snd)))).contDiffOn
  have hleft : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦
      ((3 / 8 : ℝ) : ℂ) / ((p.1.1 ^ p.1.2 : ℝ) : ℂ)) U := by
    simp_rw [div_eq_mul_inv]
    exact (contDiffOn_const (𝕜 := ℝ)).mul (hrpow.inv fun p hp h0 ↦ by
      have hre := congrArg Complex.re h0; rw [Complex.ofReal_re, Complex.zero_re] at hre
      exact (Real.rpow_pos_of_pos (ht_pos p hp) p.1.2).ne' hre)
  have hnum : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * p.2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((3 * Real.pi / 2 * p.1.2 * p.2 : ℝ) : ℂ))) U :=
    hexp0.mul hexp1
  have hden : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.I * ((3 * Real.pi / 4 * p.1.2 * p.2 : ℝ) : ℂ)) +
        ((p.1.1 ^ p.1.2 : ℝ) : ℂ)) U :=
    hexp2.add hrpow
  have hright : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * p.2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((3 * Real.pi / 2 * p.1.2 * p.2 : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * ((3 * Real.pi / 4 * p.1.2 * p.2 : ℝ) : ℂ)) +
          ((p.1.1 ^ p.1.2 : ℝ) : ℂ))) U := by
    simp_rw [div_eq_mul_inv]
    exact hnum.mul (hden.inv fun p hp h0 ↦ by
      have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre
      linarith [hankelArcDenom_re_pos hp.1.1.1 hp.1.2
        (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hp.2)])
  exact hleft.mul hright

private lemma continuousAt_deriv_hankelArc_one :
    ContinuousAt (fun t : ℝ ↦ deriv (hankelArc 1 1 t) (1 / 2)) 1 := by
  let V : Set (ℝ × ℝ) := Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  let G : ℝ → ℝ → ℂ := fun t ρ ↦ ∫ s in (-1 : ℝ)..(1 : ℝ), hankelArcSimple t ρ s
  have hG_cd : ContDiffOn ℝ 2 (Function.uncurry G) V :=
    contDiffOn_hankelArcSimple.parametric_intervalIntegral hV
  have hG_deriv (t : ℝ) (ht : t ∈ Set.Ioo (1 / 2 : ℝ) 2) :
      deriv (hankelArc 1 1 t) (1 / 2) = fderiv ℝ (G t) (1 / 2) 1 := by
    have heq : hankelArc 1 1 t =ᶠ[𝓝 (1 / 2 : ℝ)] G t := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with ρ hρ
      exact hankelArc_eq_integral_simple (by linarith [ht.1]) hρ
    have hGt_cd : ContDiffOn ℝ 2 (G t) (Set.Ioo (1 / 4 : ℝ) (3 / 4)) :=
      hG_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun ρ hρ ↦ ⟨ht, hρ⟩
    have hGt_at := ((hGt_cd.contDiffAt (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 4))).differentiableAt (by norm_num)).hasFDerivAt
    rw [heq.deriv_eq, hGt_at.hasDerivAt.deriv]
  have hG_cd' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (Function.uncurry G)
      (Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4)) := hG_cd
  have hG_fderiv_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (G p.1) p.2) V :=
    hG_cd'.fderiv_right isOpen_Ioo
  have hcont1 : ContinuousAt (fun t : ℝ ↦ fderiv ℝ (G t) (1 / 2) 1) 1 :=
    ((hG_fderiv_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, by norm_num⟩).clm_apply continuousOn_const).continuousAt
      (isOpen_Ioo.mem_nhds (by norm_num))
  refine hcont1.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2)] with t ht
  exact (hG_deriv t ht).symm

private noncomputable def hankelArcOneDerivIntegrand (s : ℝ) : ℂ :=
  ((3 / 8 : ℝ) : ℂ) * Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ))) *
    (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((3 * Real.pi / 8 * s : ℝ) : ℂ)) + 2) /
      (Complex.exp (Complex.I * ((3 * Real.pi / 8 * s : ℝ) : ℂ)) + 1) ^ 2)

private lemma hasDerivAt_hankelArcSimple_one (s : ℝ) (hs : s ∈ Set.uIcc (-1 : ℝ) 1) :
    HasDerivAt (fun ρ : ℝ ↦ hankelArcSimple 1 ρ s)
      (hankelArcOneDerivIntegrand s) (1 / 2) := by
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  let a : ℝ := 3 * Real.pi / 4
  let w : ℝ → ℂ := fun ρ ↦ Complex.exp (Complex.I * ((a * ρ * s : ℝ) : ℂ))
  have hw_deriv (ρ : ℝ) : HasDerivAt w (Complex.I * ((a * s : ℝ) : ℂ) * w ρ) ρ := by
    have h1 : HasDerivAt (fun r : ℝ ↦ ((a * r * s : ℝ) : ℂ)) ((a * s : ℝ) : ℂ) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul a |>.mul_const s).ofReal_comp
    have h2 : HasDerivAt (fun r : ℝ ↦ Complex.I * ((a * r * s : ℝ) : ℂ))
        (Complex.I * ((a * s : ℝ) : ℂ)) ρ := h1.const_mul Complex.I
    simpa [w, mul_comm, mul_assoc] using h2.cexp
  have hw_sq (ρ : ℝ) : Complex.exp (Complex.I * ((3 * Real.pi / 2 * ρ * s : ℝ) : ℂ)) = w ρ ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1
    simp only [a, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hden_ne : w (1 / 2) + 1 ≠ 0 := by
    intro h0
    have hre : (Complex.exp (Complex.I * ((3 * Real.pi / 4 * (1 / 2) * s : ℝ) : ℂ)) +
        (((1 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)).re = 0 := by
      simpa [w, a] using congrArg Complex.re h0
    exact (hankelArcDenom_re_pos (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) hs).ne' hre
  have hquot : HasDerivAt (fun ρ : ℝ ↦ w ρ ^ 2 / (w ρ + 1))
      (Complex.I * ((a * s : ℝ) : ℂ) * w (1 / 2) ^ 2 * (w (1 / 2) + 2) /
        (w (1 / 2) + 1) ^ 2) (1 / 2) := by
    have hnum : HasDerivAt (fun ρ : ℝ ↦ w ρ ^ 2)
        (2 * w (1 / 2) * (Complex.I * ((a * s : ℝ) : ℂ) * w (1 / 2))) (1 / 2) := by
      simp_rw [sq]
      refine ((hw_deriv (1 / 2)).mul (hw_deriv (1 / 2))).congr_deriv ?_; ring
    refine (hnum.div ((hw_deriv (1 / 2)).add_const 1) hden_ne).congr_deriv ?_; ring
  let C : ℂ := ((3 / 8 : ℝ) : ℂ) *
    Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ)))
  have hfunc : (fun ρ : ℝ ↦ hankelArcSimple 1 ρ s) = fun ρ : ℝ ↦ C * (w ρ ^ 2 / (w ρ + 1)) := by
    ext ρ; simp only [hankelArcSimple, Real.one_rpow, Complex.ofReal_one, div_one, hw_sq, C, w, a]
    ring
  rw [hfunc]; refine (hquot.const_mul C).congr_deriv ?_
  have hw_half : w (1 / 2) = Complex.exp (Complex.I * ((3 * Real.pi / 8 * s : ℝ) : ℂ)) := by
    simp only [w, a]; congr 2; ring_nf
  have hw_half_sq : w (1 / 2) ^ 2 = Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ)) := by
    rw [hw_half, sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have ha_eq : ((a * s : ℝ) : ℂ) = ((3 * Real.pi / 4 * s : ℝ) : ℂ) := by dsimp [a]
  dsimp only [hankelArcOneDerivIntegrand, C]; rw [hw_half_sq, hw_half, ha_eq]

private lemma hankelArcOneDerivIntegrand_re (s : ℝ) :
    (hankelArcOneDerivIntegrand s).re =
      -(3 / 8) * Real.exp (Real.cos (3 * Real.pi / 4 * s)) * (3 * Real.pi / 4 * s) *
        (Real.sin (3 * Real.pi / 4 * s + Real.sin (3 * Real.pi / 4 * s)) +
          2 * Real.sin (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s))) /
        (4 * Real.cos (3 * Real.pi / 16 * s) ^ 2) := by
  let θ : ℝ := 3 * Real.pi / 8 * s
  have hφ2 : 3 * Real.pi / 4 * s = 2 * θ := by dsimp [θ]; ring
  have hθ2 : θ / 2 = 3 * Real.pi / 16 * s := by dsimp [θ]; ring
  have hw_re : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hw_im : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hw_sq_re : (Complex.exp (Complex.I * (θ : ℂ)) ^ 2).re = Real.cos (2 * θ) := by
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hw_sq_im : (Complex.exp (Complex.I * (θ : ℂ)) ^ 2).im = Real.sin (2 * θ) := by
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have hden_id : Complex.exp (Complex.I * (θ : ℂ)) /
      (Complex.exp (Complex.I * (θ : ℂ)) + 1) ^ 2 =
      ((1 / (4 * Real.cos (θ / 2) ^ 2) : ℝ) : ℂ) := by
    have hhalf : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsum : Complex.exp (Complex.I * (θ : ℂ)) + 1 =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
      rw [hhalf]
      have hconj : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
        have hpos_arg : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
        have hneg_arg : -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        apply Complex.ext
        · simp only [Complex.add_re, hpos_arg, hneg_arg, Complex.exp_ofReal_mul_I_re,
            Real.cos_neg, Complex.ofReal_re]; ring
        · simp only [Complex.add_im, hpos_arg, hneg_arg, Complex.exp_ofReal_mul_I_im,
            Real.sin_neg, Complex.ofReal_im]; ring
      have hone : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      calc Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) + 1
          = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
                Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
            rw [mul_add, hone]
        _ = _ := by rw [hconj]
    rw [hsum, mul_pow, hhalf]
    by_cases hc : Real.cos (θ / 2) = 0
    · simp [hc]
    · push_cast
      have hexp_ne := Complex.exp_ne_zero (Complex.I * ((θ / 2 : ℝ) : ℂ))
      have hcC : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      field_simp [hexp_ne, hcC]; norm_num
  have hE : Complex.exp (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) =
      (Real.exp (Real.cos (2 * θ)) : ℂ) *
        ((Real.cos (Real.sin (2 * θ)) : ℂ) + (Real.sin (Real.sin (2 * θ)) : ℂ) * Complex.I) := by
    have hinner : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) =
        (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_ofReal_mul_I]
    rw [hinner, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  have hsplit : hankelArcOneDerivIntegrand s =
      (((3 / 8 : ℝ) : ℂ) * Complex.exp (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) *
        (Complex.I * ((2 * θ : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) ^ 2 +
          2 * Complex.exp (Complex.I * (θ : ℂ))))) *
        (Complex.exp (Complex.I * (θ : ℂ)) /
          (Complex.exp (Complex.I * (θ : ℂ)) + 1) ^ 2) := by
    have h1 : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    change ((3 / 8 : ℝ) : ℂ) *
      Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ))) *
      (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) + 2) /
        (Complex.exp (Complex.I * (θ : ℂ)) + 1) ^ 2) = _
    rw [hφ2, h1]; ring
  have hfac1_re : (((3 / 8 : ℝ) : ℂ) *
      Complex.exp (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))).re =
      (3 / 8) * Real.exp (Real.cos (2 * θ)) * Real.cos (Real.sin (2 * θ)) := by
    simp only [hE, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]; ring
  have hfac1_im : (((3 / 8 : ℝ) : ℂ) *
      Complex.exp (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))).im =
      (3 / 8) * Real.exp (Real.cos (2 * θ)) * Real.sin (Real.sin (2 * θ)) := by
    simp only [hE, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]; ring
  have hfac2_re : (Complex.I * ((2 * θ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (θ : ℂ)) ^ 2 + 2 * Complex.exp (Complex.I * (θ : ℂ)))).re =
      -(2 * θ) * (Real.sin (2 * θ) + 2 * Real.sin θ) := by
    simp [hw_im, hw_sq_im]
  have hfac2_im : (Complex.I * ((2 * θ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (θ : ℂ)) ^ 2 + 2 * Complex.exp (Complex.I * (θ : ℂ)))).im =
      (2 * θ) * (Real.cos (2 * θ) + 2 * Real.cos θ) := by
    simp [hw_re, hw_sq_re]
  rw [hsplit, hden_id, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hfac1_re, hfac1_im,
    hfac2_re, hfac2_im]
  have htrig : Real.cos (Real.sin (2 * θ)) * (Real.sin (2 * θ) + 2 * Real.sin θ) +
      Real.sin (Real.sin (2 * θ)) * (Real.cos (2 * θ) + 2 * Real.cos θ) =
      Real.sin (2 * θ + Real.sin (2 * θ)) + 2 * Real.sin (θ + Real.sin (2 * θ)) := by
    rw [Real.sin_add, Real.sin_add]; ring
  rw [hφ2, hθ2]
  linear_combination
    -(3 / 8) * Real.exp (Real.cos (2 * θ)) * (2 * θ) / (4 * Real.cos (3 * Real.pi / 16 * s) ^ 2) *
      htrig

private lemma hankelArcOneDerivIntegrand_re_even (s : ℝ) :
    (hankelArcOneDerivIntegrand (-s)).re = (hankelArcOneDerivIntegrand s).re := by
  rw [hankelArcOneDerivIntegrand_re, hankelArcOneDerivIntegrand_re]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, ← neg_add]; ring

private lemma hankelArcOneDerivIntegrand_re_nonpos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (hankelArcOneDerivIntegrand s).re ≤ 0 := by
  rw [hankelArcOneDerivIntegrand_re]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hnum1 : 0 ≤ (3 / 8 : ℝ) * Real.exp (Real.cos (3 * Real.pi / 4 * s)) *
      (3 * Real.pi / 4 * s) := by
    have := Real.exp_pos (Real.cos (3 * Real.pi / 4 * s)); have := Real.pi_pos; have := hs.1
    positivity
  have hden : 0 ≤ 4 * Real.cos (3 * Real.pi / 16 * s) ^ 2 := by positivity
  have hsin_bound : 0 ≤ Real.sin (3 * Real.pi / 4 * s) ∧ Real.sin (3 * Real.pi / 4 * s) ≤ 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hs.1])
      (by nlinarith [Real.pi_pos, hs.2]), Real.sin_le_one _⟩
  have hsum_nonneg : 0 ≤ Real.sin (3 * Real.pi / 4 * s + Real.sin (3 * Real.pi / 4 * s)) +
      2 * Real.sin (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s)) := by
    rcases le_total s (2 / 3) with hsle | hsge
    · have h1 : 0 ≤ Real.sin (3 * Real.pi / 4 * s + Real.sin (3 * Real.pi / 4 * s)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos, hs.1, hsin_bound.1])
          (by nlinarith [Real.pi_pos, hpi3, hsle, hsin_bound.2])
      have h2 : 0 ≤ Real.sin (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos, hs.1, hsin_bound.1])
          (by nlinarith [Real.pi_pos, hpi3, hsle, hsin_bound.2])
      linarith
    · have harg2_low : Real.pi / 4 ≤ 3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s) := by
        nlinarith [Real.pi_pos, hsge, hsin_bound.1]
      have harg2_high : 3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s) ≤ 3 * Real.pi / 4 := by
        nlinarith [Real.pi_pos, hpi3, hs.2, hsin_bound.2]
      have hcos_anti : Real.sin (Real.pi / 4) ≤
          Real.sin (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s)) := by
        have h2 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
          rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
        conv_rhs => rw [← Real.cos_pi_div_two_sub]
        rw [h2]
        rcases le_total (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s)) (Real.pi / 2) with
          hle2 | hge2
        · have hm1 : Real.pi / 2 - (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s)) ∈
              Set.Icc (0 : ℝ) Real.pi :=
            ⟨by linarith [hle2], by linarith [Real.pi_pos, harg2_low]⟩
          have hm2 : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          exact Real.strictAntiOn_cos.antitoneOn hm1 hm2 (by linarith [harg2_low])
        · conv_rhs => rw [← Real.cos_neg]
          have hm1 : -(Real.pi / 2 - (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s))) ∈
              Set.Icc (0 : ℝ) Real.pi :=
            ⟨by linarith [hge2], by linarith [Real.pi_pos, harg2_high]⟩
          have hm2 : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          exact Real.strictAntiOn_cos.antitoneOn hm1 hm2 (by linarith [harg2_high])
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 4) := by
        rw [Real.sin_pi_div_four]
        have : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        linarith
      linarith [Real.neg_one_le_sin (3 * Real.pi / 4 * s + Real.sin (3 * Real.pi / 4 * s))]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden

private lemma hankelArcOneDerivIntegrand_re_half_neg :
    (hankelArcOneDerivIntegrand (1 / 2)).re < 0 := by
  rw [hankelArcOneDerivIntegrand_re]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hnum1 : 0 < (3 / 8 : ℝ) * Real.exp (Real.cos (3 * Real.pi / 4 * (1 / 2))) *
      (3 * Real.pi / 4 * (1 / 2)) := by
    have := Real.exp_pos (Real.cos (3 * Real.pi / 4 * (1 / 2))); positivity
  have hcos_pos : 0 < Real.cos (3 * Real.pi / 16 * (1 / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hden : 0 < 4 * Real.cos (3 * Real.pi / 16 * (1 / 2)) ^ 2 := by positivity
  have hsin_bound : 0 < Real.sin (3 * Real.pi / 4 * (1 / 2)) ∧
      Real.sin (3 * Real.pi / 4 * (1 / 2)) ≤ 1 :=
    ⟨Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]), Real.sin_le_one _⟩
  have hsin1 : 0 < Real.sin (3 * Real.pi / 4 * (1 / 2) + Real.sin (3 * Real.pi / 4 * (1 / 2))) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hsin_bound.1])
      (by nlinarith [hpi3, hsin_bound.2])
  have hsin2 : 0 < Real.sin (3 * Real.pi / 8 * (1 / 2) + Real.sin (3 * Real.pi / 4 * (1 / 2))) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hsin_bound.1])
      (by nlinarith [hpi3, hsin_bound.2])
  exact div_neg_of_neg_of_pos (by nlinarith [hnum1, hsin1, hsin2]) hden

private lemma norm_deriv_hankelArc_one_pos : 0 < ‖deriv (hankelArc 1 1 1) (1 / 2)‖ := by
  have heq : hankelArc 1 1 1 =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun ρ : ℝ ↦ ∫ s in (-1 : ℝ)..(1 : ℝ), hankelArcSimple 1 ρ s := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with ρ hρ
    exact hankelArc_eq_integral_simple zero_lt_one hρ
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun ρ s : ℝ ↦ hankelArcSimple 1 ρ s)
    (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 4))
    ((contDiffOn_hankelArcSimple.comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Set.uIcc (-1 : ℝ) 1) ↦
        ⟨⟨by norm_num, hp.1⟩, hp.2⟩).of_le (by norm_num))
  have hcont_c : ContinuousOn hankelArcOneDerivIntegrand (Set.Icc (-1) 1) := by
    unfold hankelArcOneDerivIntegrand
    have hpre : ContinuousOn (fun s : ℝ ↦
        ((3 / 8 : ℝ) : ℂ) *
          Complex.exp (Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ))))
        (Set.Icc (-1) 1) := by fun_prop
    have hnum : ContinuousOn (fun s : ℝ ↦
        Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((3 * Real.pi / 4 * s : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((3 * Real.pi / 8 * s : ℝ) : ℂ)) + 2))
        (Set.Icc (-1) 1) := by fun_prop
    have hden : ContinuousOn (fun s : ℝ ↦
        (Complex.exp (Complex.I * ((3 * Real.pi / 8 * s : ℝ) : ℂ)) + 1) ^ 2)
        (Set.Icc (-1) 1) := by fun_prop
    refine hpre.mul (hnum.div hden fun s hs h0 ↦ ?_)
    have hre : (Complex.exp (Complex.I * ((3 * Real.pi / 4 * (1 / 2) * s : ℝ) : ℂ)) +
        (((1 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)).re = 0 := by
      have hre0 := congrArg Complex.re (sq_eq_zero_iff.mp h0)
      rw [Complex.zero_re] at hre0
      rw [show (3 * Real.pi / 4 * (1 / 2) * s : ℝ) = 3 * Real.pi / 8 * s by ring]
      simpa using hre0
    exact (hankelArcDenom_re_pos (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) hs).ne' hre
  have hcont_fd : ContinuousOn
      (fun s : ℝ ↦ fderiv ℝ (fun x : ℝ ↦ hankelArcSimple 1 x s) (1 / 2)) (Set.Icc (-1) 1) := by
    refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
      hcont_c).congr fun s hs ↦ ?_
    have hfd1 : HasFDerivAt (fun x : ℝ ↦ hankelArcSimple 1 x s)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hankelArcOneDerivIntegrand s)) (1 / 2) :=
      (hasDerivAt_hankelArcSimple_one s
        (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hs)).hasFDerivAt
    exact hfd1.fderiv
  have hd_val : deriv (hankelArc 1 1 1) (1 / 2) =
      ∫ s in (-1 : ℝ)..(1 : ℝ), hankelArcOneDerivIntegrand s := by
    have hderiv_eq : deriv (hankelArc 1 1 1) (1 / 2) =
        deriv (fun ρ : ℝ ↦ ∫ s in (-1 : ℝ)..(1 : ℝ), hankelArcSimple 1 ρ s) (1 / 2) :=
      heq.deriv_eq
    have hfd_at : HasDerivAt (fun ρ : ℝ ↦ ∫ s in (-1 : ℝ)..(1 : ℝ), hankelArcSimple 1 ρ s)
        ((∫ s in (-1 : ℝ)..(1 : ℝ), fderiv ℝ (fun x : ℝ ↦ hankelArcSimple 1 x s) (1 / 2)) 1)
        (1 / 2) := hfd.hasDerivAt
    have hfd_val : deriv (fun ρ : ℝ ↦ ∫ s in (-1 : ℝ)..(1 : ℝ), hankelArcSimple 1 ρ s) (1 / 2) =
        (∫ s in (-1 : ℝ)..(1 : ℝ), fderiv ℝ (fun x : ℝ ↦ hankelArcSimple 1 x s) (1 / 2)) 1 :=
      hfd_at.deriv
    rw [hderiv_eq, hfd_val,
      ContinuousLinearMap.intervalIntegral_apply
        (hcont_fd.intervalIntegrable_of_Icc (by norm_num)) 1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hfd1 : HasFDerivAt (fun x : ℝ ↦ hankelArcSimple 1 x s)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hankelArcOneDerivIntegrand s)) (1 / 2) :=
      (hasDerivAt_hankelArcSimple_one s hs).hasFDerivAt
    rw [hfd1.fderiv, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  let g : ℝ → ℝ := fun s ↦ -(hankelArcOneDerivIntegrand s).re
  have hden_ne : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 4 * Real.cos (3 * Real.pi / 16 * s) ^ 2 ≠ 0 := by
    intro s hs
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2⟩
    have habs : |3 * Real.pi / 16 * s| ≤ 3 * Real.pi / 16 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * Real.pi / 16)]
      nlinarith [Real.pi_pos]
    have hc : 0 < Real.cos (3 * Real.pi / 16 * s) := by
      rw [← Real.cos_abs]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg (3 * Real.pi / 16 * s)],
        by linarith [Real.pi_pos]⟩
    positivity
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) :=
    ContinuousOn.congr ((by fun_prop : Continuous fun s : ℝ ↦
      (3 / 8) * Real.exp (Real.cos (3 * Real.pi / 4 * s)) * (3 * Real.pi / 4 * s) *
        (Real.sin (3 * Real.pi / 4 * s + Real.sin (3 * Real.pi / 4 * s)) +
          2 * Real.sin (3 * Real.pi / 8 * s + Real.sin (3 * Real.pi / 4 * s)))).continuousOn.div
      (by fun_prop) hden_ne) fun s _ ↦ by
        change -(hankelArcOneDerivIntegrand s).re = _
        dsimp only [Pi.div_apply]
        rw [hankelArcOneDerivIntegrand_re]; ring_nf
  have hg_nonneg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g s := by
    intro s hs
    change 0 ≤ -(hankelArcOneDerivIntegrand s).re
    rcases le_total 0 s with hs0 | hs0
    · linarith [hankelArcOneDerivIntegrand_re_nonpos ⟨hs0, hs.2⟩]
    · have hev := hankelArcOneDerivIntegrand_re_even s
      have hnonpos := hankelArcOneDerivIntegrand_re_nonpos (s := -s)
        ⟨by linarith, by linarith [hs.1]⟩
      linarith
  have hg_pos_int : 0 < ∫ s in Set.Ioc (-1 : ℝ) 1, g s := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hg_nonneg s (Ioc_subset_Icc_self hs))
      (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    let U : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {s : ℝ | 0 < g s}
    have hU_open : IsOpen U :=
      (hg_cont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    refine lt_of_lt_of_le (hU_open.measure_pos volume ⟨1 / 2, by norm_num, ?_⟩)
      (measure_mono fun s hs ↦ ⟨ne_of_gt hs.2, Ioo_subset_Ioc_self hs.1⟩)
    change 0 < -(hankelArcOneDerivIntegrand (1 / 2)).re
    linarith [hankelArcOneDerivIntegrand_re_half_neg]
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (f := hankelArcOneDerivIntegrand) (a := -1) (b := 1) (μ := volume)
    (hcont_c.intervalIntegrable_of_Icc (by norm_num))
  have hre_neg : (deriv (hankelArc 1 1 1) (1 / 2)).re < 0 := by
    change (Complex.reCLM (deriv (hankelArc 1 1 1) (1 / 2))) < 0
    rw [hd_val, ← hcomm, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hneg : (∫ s in Set.Ioc (-1 : ℝ) 1, g s) =
        -∫ s in Set.Ioc (-1 : ℝ) 1, Complex.reCLM (hankelArcOneDerivIntegrand s) := by
      rw [← integral_neg]; rfl
    linarith
  have habs := Complex.abs_re_le_norm (deriv (hankelArc 1 1 1) (1 / 2))
  rw [abs_of_neg hre_neg] at habs; linarith

/-- **Note 2 (Lemma 3.2, `main.tex:361`)**: there is no constant $C > 0$ such that
$\|g'(1/2)\| \le C \ln t / (\lambda^\sigma t^{1/2})^2$ for all $t > 1$ (here at $\lambda = 1,
\sigma = 1$), since $\|g'(1/2)\| > 0$ at $t = 1$ and $t \mapsto \|g'(1/2)\|$ is continuous at
$t = 1$, whereas $C \ln t / t \to 0$ as $t \to 1^+$. -/
theorem erratum_lem3_not_bound_near_one :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < t →
      ‖deriv (hankelArc 1 1 t) (1 / 2)‖ ≤
        C * Real.log t / ((1 : ℝ) ^ (1 : ℝ) * t ^ (1 / 2 : ℝ)) ^ 2 := by
  rintro ⟨C, hC, hbound⟩
  have hpos := norm_deriv_hankelArc_one_pos
  have hrhs_tend : Tendsto
      (fun t : ℝ ↦ C * Real.log t / ((1 : ℝ) ^ (1 : ℝ) * t ^ (1 / 2 : ℝ)) ^ 2)
      (𝓝[>] 1) (𝓝 0) := by
    have hnum : Tendsto (fun t : ℝ ↦ C * Real.log t) (𝓝[>] 1) (𝓝 0) := by
      have hlog : Tendsto Real.log (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hlog.const_mul C
    have hden : Tendsto (fun t : ℝ ↦ ((1 : ℝ) ^ (1 : ℝ) * t ^ (1 / 2 : ℝ)) ^ 2)
        (𝓝[>] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ ((1 : ℝ) ^ (1 : ℝ) * t ^ (1 / 2 : ℝ)) ^ 2) 1 :=
        (continuousAt_const.mul
          (Real.continuousAt_rpow_const 1 (1 / 2 : ℝ) (Or.inl one_ne_zero))).pow 2
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    convert hnum.div hden one_ne_zero using 1; simp
  have hlhs_tend : Tendsto (fun t : ℝ ↦ ‖deriv (hankelArc 1 1 t) (1 / 2)‖)
      (𝓝[>] 1) (𝓝 ‖deriv (hankelArc 1 1 1) (1 / 2)‖) :=
    continuousAt_deriv_hankelArc_one.norm.tendsto.mono_left nhdsWithin_le_nhds
  linarith [le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (eventually_nhdsWithin_of_forall fun t ht ↦ hbound t ht)]

end ErratumLem3

/-! ### Note 3: Principal-Part Bound Near $t = 1$ (Lemma 3.3, Eq. (3.6), `main.tex:391-392`) -/

section ErratumLem1

private lemma hasDerivAt_mlPrincipalPart_one_one {t ρ : ℝ} (ht : 0 < t) (hρ : ρ < 1) :
    HasDerivAt (mlPrincipalPart 1 1 t)
      (-((1 - ρ) * (Real.log t - Real.digamma (2 - ρ)) + 1) /
        (Real.Gamma (2 - ρ) * t ^ ρ)) ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hG_reg : ∀ m : ℕ, 1 - ρ ≠ -(m : ℝ) := fun m hm ↦ by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  have hG1 : HasDerivAt (fun r : ℝ ↦ Real.Gamma (1 - r))
      (-(Real.Gamma (1 - ρ) * Real.digamma (1 - ρ))) ρ := by
    have hd := (Real.differentiableAt_Gamma hG_reg).hasDerivAt.comp ρ
      ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ))
    have hlog := Real.digamma_eq_deriv_log_Gamma hG_reg
    rw [Function.comp_def, deriv.log (Real.differentiableAt_Gamma hG_reg)
      (Real.Gamma_ne_zero hG_reg)] at hlog
    have hmul : deriv Real.Gamma (1 - ρ) = Real.Gamma (1 - ρ) * Real.digamma (1 - ρ) := by
      rw [hlog, mul_div_cancel₀ _ (Real.Gamma_ne_zero hG_reg)]
    refine hd.congr_deriv ?_
    rw [hmul]; ring
  have htr : HasDerivAt (fun r : ℝ ↦ t ^ r) (t ^ ρ * Real.log t) ρ :=
    ((hasDerivAt_id ρ).const_rpow ht).congr_deriv (by simp only [id_eq]; ring)
  have heq_fn : mlPrincipalPart 1 1 t = fun r : ℝ ↦ (Real.Gamma (1 - r) * t ^ r)⁻¹ := by
    ext r; simp [mlPrincipalPart_def]
  rw [heq_fn]
  refine ((hG1.mul htr).inv
    (mul_ne_zero (Real.Gamma_pos_of_pos h1ρ).ne' (Real.rpow_pos_of_pos ht ρ).ne')).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [show 2 - ρ = (1 - ρ) + 1 by ring, Real.Gamma_add_one h1ρ.ne',
    Real.digamma_apply_add_one hG_reg]
  field_simp [h1ρ.ne', (Real.Gamma_pos_of_pos h1ρ).ne', (Real.rpow_pos_of_pos ht ρ).ne']; ring

/-- **Note 3 (Lemma 3.3, Eq. (3.6), `main.tex:391-392`)**: the inequality
$\partial_\rho p(\rho, \sigma, t) \le -1 / (\lambda^\sigma t^\rho)$ fails for
$1 < t < e^{1 - \gamma}$; specifically, at $\lambda = 1$, $\sigma = 1$, $t = 11/10 > 1$, and
$\rho = 1/100 \in (0, 1)$, $\partial_\rho p(\rho, 1, t) > -1 / (1^1 t^\rho)$. -/
theorem erratum_lem1_principal_deriv_near_one :
    ∃ t : ℝ, 1 < t ∧ ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      -(1 / ((1 : ℝ) ^ (1 : ℝ) * t ^ ρ)) < deriv (mlPrincipalPart 1 1 t) ρ := by
  refine ⟨11 / 10, by norm_num, 1 / 100, by norm_num, ?_⟩
  have ht : (0 : ℝ) < 11 / 10 := by norm_num
  rw [(hasDerivAt_mlPrincipalPart_one_one ht (by norm_num)).deriv, Real.one_rpow, one_mul]
  have hlog : Real.log (11 / 10) < 1 / 10 := by
    linarith [Real.log_lt_sub_one_of_pos ht (by norm_num : (11 / 10 : ℝ) ≠ 1)]
  have hpsi_gt : 97 / 300 < Real.digamma (2 - 1 / 100) := by
    have hcomb := Real.strictConcaveOn_digamma_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num)
    have hpsi2 : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
        Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
        Real.digamma_one]; ring
    rw [show (1 / 100 : ℝ) • (1 : ℝ) + (99 / 100 : ℝ) • (2 : ℝ) = 2 - 1 / 100 by
      simp only [smul_eq_mul]; norm_num,
      smul_eq_mul, smul_eq_mul, Real.digamma_one, hpsi2] at hcomb
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hG_ge : 99 / 100 ≤ Real.Gamma (2 - 1 / 100) := by
    have hconv := Real.convexOn_Gamma.2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 99 / 100))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (by norm_num : (0 : ℝ) ≤ 100 / 101) (by norm_num : (0 : ℝ) ≤ 1 / 101) (by norm_num)
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, one_mul]
    rw [show (100 / 101 : ℝ) • (99 / 100 : ℝ) + (1 / 101 : ℝ) • (2 : ℝ) = 1 by
      simp only [smul_eq_mul]; norm_num, Real.Gamma_one, hG2, smul_eq_mul, smul_eq_mul] at hconv
    rw [show (2 : ℝ) - 1 / 100 = (99 / 100 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num)]; linarith
  have htr : 0 < (11 / 10 : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos ht _
  have hnum_lt : (1 - 1 / 100 : ℝ) * (Real.log (11 / 10) - Real.digamma (2 - 1 / 100)) + 1 <
      23367 / 30000 := by nlinarith
  have hden_ge : (99 / 100) * (11 / 10 : ℝ) ^ (1 / 100 : ℝ) ≤
      Real.Gamma (2 - 1 / 100) * (11 / 10 : ℝ) ^ (1 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_right hG_ge htr.le
  have hfrac_lt : ((1 - 1 / 100 : ℝ) * (Real.log (11 / 10) - Real.digamma (2 - 1 / 100)) + 1) /
      (Real.Gamma (2 - 1 / 100) * (11 / 10 : ℝ) ^ (1 / 100 : ℝ)) <
      1 / (11 / 10 : ℝ) ^ (1 / 100 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) htr]; nlinarith
  rw [neg_div]; linarith

end ErratumLem1

/-! ### Notes 4 & 5: Inverse-Problem Endpoint & Box Inequalities (Theorems 2.5 and 2.7) -/

section ErrataInverseProblems

private noncomputable def branchCutIntegrand (α χ u : ℝ) : ℝ :=
  χ * u ^ (α - 1) * Real.exp (-u) /
    (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (Real.pi * α) + χ ^ 2)

private lemma branchCutDenom_lower_bound {α χ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (hχ : 0 < χ) :
    (1 + Real.cos (Real.pi * α)) / 2 * (u ^ α + χ) ^ 2 ≤
      u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (Real.pi * α) + χ ^ 2 ∧
    0 < (1 + Real.cos (Real.pi * α)) / 2 * (u ^ α + χ) ^ 2 := by
  have hcos_gt : 0 < 1 + Real.cos (Real.pi * α) := by
    have hltc : Real.cos Real.pi < Real.cos (Real.pi * α) :=
      Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos, hα0, hα1]⟩
        ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos, hα0, hα1])
    rw [Real.cos_pi] at hltc; linarith
  have hv2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le]; congr 1; ring
  have hid : u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (Real.pi * α) + χ ^ 2 =
      (1 + Real.cos (Real.pi * α)) / 2 * (u ^ α + χ) ^ 2 +
        (1 - Real.cos (Real.pi * α)) / 2 * (u ^ α - χ) ^ 2 := by rw [hv2]; ring
  have hcos_le : 0 ≤ (1 - Real.cos (Real.pi * α)) / 2 * (u ^ α - χ) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
  have huα : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  exact ⟨by linarith, by positivity⟩

private lemma integrableOn_branchCutIntegrand {α χ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hχ : 0 < χ) : IntegrableOn (branchCutIntegrand α χ) (Set.Ioi 0) := by
  have hcos_gt : 0 < 1 + Real.cos (Real.pi * α) := by
    have hltc : Real.cos Real.pi < Real.cos (Real.pi * α) :=
      Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos, hα0, hα1]⟩
        ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos, hα0, hα1])
    rw [Real.cos_pi] at hltc; linarith
  let C : ℝ := 2 / ((1 + Real.cos (Real.pi * α)) * χ)
  have hC : 0 < C := by positivity
  have hpow1 : ContinuousOn (fun u : ℝ ↦ u ^ (2 * α)) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (Set.mem_Ioi.mp hu).ne'
  have hpow2 : ContinuousOn (fun u : ℝ ↦ u ^ α) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (Set.mem_Ioi.mp hu).ne'
  have hmid : ContinuousOn (fun u : ℝ ↦ 2 * u ^ α * χ * Real.cos (Real.pi * α)) (Set.Ioi 0) :=
    ((continuousOn_const.mul hpow2).mul continuousOn_const).mul continuousOn_const
  have hden_cont : ContinuousOn
      (fun u : ℝ ↦ u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (Real.pi * α) + χ ^ 2)
      (Set.Ioi 0) :=
    (hpow1.add hmid).add continuousOn_const
  have hmeas : AEStronglyMeasurable (branchCutIntegrand α χ) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (Set.mem_Ioi.mp hu).ne')).mul
      (Real.continuous_exp.comp_continuousOn continuousOn_neg)).div hden_cont fun u hu ↦ ?_
    obtain ⟨h1, h2⟩ := branchCutDenom_lower_bound hα0 hα1 (Set.mem_Ioi.mp hu) hχ; linarith
  have hnonneg {u : ℝ} (hu : 0 < u) : 0 ≤ branchCutIntegrand α χ u := by
    obtain ⟨h1, h2⟩ := branchCutDenom_lower_bound hα0 hα1 hu hχ
    dsimp only [branchCutIntegrand]
    exact div_nonneg (mul_nonneg (mul_nonneg hχ.le (Real.rpow_nonneg hu.le _))
      (Real.exp_pos _).le) (by linarith)
  have hden_ge {u : ℝ} (hu : 0 < u) :
      (1 + Real.cos (Real.pi * α)) / 2 * χ ^ 2 ≤
        u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (Real.pi * α) + χ ^ 2 := by
    obtain ⟨h1, _⟩ := branchCutDenom_lower_bound hα0 hα1 hu hχ
    have hsq : χ ^ 2 ≤ (u ^ α + χ) ^ 2 := by have := Real.rpow_nonneg hu.le α; nlinarith
    linarith [mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ (1 + Real.cos (Real.pi * α)) / 2)]
  have h1 : IntegrableOn (branchCutIntegrand α χ) (Set.Ioc 0 1) := by
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).const_mul C).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (hnonneg hu.1)]
    have hnum : χ * u ^ (α - 1) * Real.exp (-u) ≤ χ * u ^ (α - 1) :=
      mul_le_of_le_one_right (mul_nonneg hχ.le (Real.rpow_nonneg hu.1.le (α - 1)))
        (Real.exp_le_one_iff.mpr (by linarith [hu.1] : -u ≤ 0))
    calc branchCutIntegrand α χ u
        ≤ (χ * u ^ (α - 1)) / ((1 + Real.cos (Real.pi * α)) / 2 * χ ^ 2) :=
          div_le_div₀ (mul_nonneg hχ.le (Real.rpow_nonneg hu.1.le (α - 1))) hnum (by positivity)
            (hden_ge hu.1)
      _ = C * u ^ (α - 1) := by dsimp [C]; field_simp [hcos_gt.ne', hχ.ne']
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 1) := by
    refine ((Real.GammaIntegral_convergent zero_lt_one).mono_set
      (Ioi_subset_Ioi zero_le_one)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp
  have h2 : IntegrableOn (branchCutIntegrand α χ) (Set.Ioi 1) := by
    refine (hexp_int.const_mul C).mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_of_nonneg (hnonneg hu0)]
    have hnum : χ * u ^ (α - 1) * Real.exp (-u) ≤ χ * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hχ.le
          (Real.rpow_le_one_of_one_le_of_nonpos hu.le (by linarith : α - 1 ≤ 0)))
        (Real.exp_pos (-u)).le
    calc branchCutIntegrand α χ u
        ≤ (χ * Real.exp (-u)) / ((1 + Real.cos (Real.pi * α)) / 2 * χ ^ 2) :=
          div_le_div₀ (mul_nonneg hχ.le (Real.exp_pos _).le) hnum (by positivity) (hden_ge hu0)
      _ = C * Real.exp (-u) := by dsimp [C]; field_simp [hcos_gt.ne', hχ.ne']
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2

private lemma strictAntiOn_mittagLefflerOne_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun χ : ℝ ↦ Real.mittagLefflerOne α (-χ)) (Set.Ioi 0) := by
  intro χ₁ hχ₁ χ₂ hχ₂ hlt; dsimp only
  have hχ₁0 : 0 < χ₁ := hχ₁; have hχ₂0 : 0 < χ₂ := hχ₂
  rw [Real.mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 hχ₁0,
    Real.mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 hχ₂0]
  refine mul_lt_mul_of_pos_left ?_ (div_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, hα1])) Real.pi_pos)
  let c : ℝ := χ₂ / χ₁
  have hc1 : 1 < c := (one_lt_div hχ₁0).mpr hlt
  let a : ℝ := c ^ (1 / α)
  have ha0 : 0 < a := zero_lt_one.trans (Real.one_lt_rpow hc1 (by positivity))
  have ha1 : 1 < a := Real.one_lt_rpow hc1 (by positivity)
  have hscale : ∫ u in Set.Ioi (0 : ℝ), branchCutIntegrand α χ₂ u =
      ∫ v in Set.Ioi (0 : ℝ), a * branchCutIntegrand α χ₂ (a * v) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (branchCutIntegrand α χ₂) 0 ha0
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
  change ∫ u in Set.Ioi (0 : ℝ), branchCutIntegrand α χ₂ u <
    ∫ u in Set.Ioi (0 : ℝ), branchCutIntegrand α χ₁ u
  rw [hscale]
  have hpoint (v : ℝ) (hv : 0 < v) :
      a * branchCutIntegrand α χ₂ (a * v) =
        χ₁ * v ^ (α - 1) * Real.exp (-(a * v)) /
          (v ^ (2 * α) + 2 * v ^ α * χ₁ * Real.cos (Real.pi * α) + χ₁ ^ 2) := by
    have haα : a ^ α = c := by
      dsimp [a]; rw [← Real.rpow_mul (zero_le_one.trans hc1.le), one_div_mul_cancel hα0.ne',
        Real.rpow_one]
    have ha2α : a ^ (2 * α) = c ^ 2 := by
      rw [show (2 : ℝ) * α = α * 2 by ring, Real.rpow_mul ha0.le, haα]; norm_num
    have haα1 : a ^ (α - 1) = c * a⁻¹ := by
      rw [Real.rpow_sub ha0, haα, Real.rpow_one, div_eq_mul_inv]
    have hχ₂_eq : χ₂ = c * χ₁ := (div_mul_cancel₀ χ₂ hχ₁0.ne').symm
    obtain ⟨hden1, hden2⟩ := branchCutDenom_lower_bound hα0 hα1 hv hχ₁0
    have hden_ne : v ^ (2 * α) + 2 * v ^ α * χ₁ * Real.cos (Real.pi * α) + χ₁ ^ 2 ≠ 0 := by
      linarith
    dsimp only [branchCutIntegrand]
    rw [Real.mul_rpow ha0.le hv.le, Real.mul_rpow ha0.le hv.le,
      Real.mul_rpow ha0.le hv.le, haα, ha2α, haα1, hχ₂_eq]
    field_simp [ha0.ne', (zero_lt_one.trans hc1).ne', hden_ne]
  have hint1 := integrableOn_branchCutIntegrand hα0 hα1 hχ₁0
  have hint2 : IntegrableOn (fun v : ℝ ↦ a * branchCutIntegrand α χ₂ (a * v)) (Set.Ioi 0) :=
    ((MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := branchCutIntegrand α χ₂) (c := 0) ha0).mpr
      (by simpa [mul_zero] using integrableOn_branchCutIntegrand hα0 hα1 hχ₂0)).const_mul a
  have hint_sub : IntegrableOn
      (fun v : ℝ ↦ branchCutIntegrand α χ₁ v - a * branchCutIntegrand α χ₂ (a * v)) (Set.Ioi 0) :=
    hint1.sub hint2
  have hstrict_pt : ∀ v ∈ Set.Ioi (0 : ℝ),
      0 < branchCutIntegrand α χ₁ v - a * branchCutIntegrand α χ₂ (a * v) := by
    intro v hv; rw [hpoint v hv]
    obtain ⟨hden1, hden2⟩ := branchCutDenom_lower_bound hα0 hα1 hv hχ₁0
    have hden_pos : 0 < v ^ (2 * α) + 2 * v ^ α * χ₁ * Real.cos (Real.pi * α) + χ₁ ^ 2 := by
      linarith
    exact sub_pos.mpr (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [show (0 : ℝ) < v from hv]))
        (mul_pos hχ₁0 (Real.rpow_pos_of_pos hv _))) hden_pos)
  have hdiff_pos : 0 < ∫ v in Set.Ioi (0 : ℝ),
      (branchCutIntegrand α χ₁ v - a * branchCutIntegrand α χ₂ (a * v)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ (hstrict_pt v hv).le) hint_sub]
    refine lt_of_lt_of_le (by simp [Real.volume_Ioi] : 0 < volume (Set.Ioi (0 : ℝ)))
      (measure_mono fun v hv ↦ ⟨(hstrict_pt v hv).ne', hv⟩)
  rw [integral_sub hint1 hint2] at hdiff_pos; linarith

/-- **Note 4 (Theorem 2.5, Eq. (2.5), `main.tex:265`)**: for $\lambda_1 = 2$,
$\sigma = 1$, $\rho_0 = 1/2$, and any $t_0 \ge 2$, the missing $\lambda_1^\sigma$ factor in the
right endpoint $E_{\rho_0}(-t_0^{\rho_0})$ of Eq. (2.5) creates a non-empty interval
$(E_{1/2}(-2 t_0^{1/2}), E_{1/2}(-t_0^{1/2}))$ of data $d_0$ that satisfy Eq. (2.5) yet admit
no parameter $\rho \in [1/2, 1)$ solving $E_\rho(-2 t_0^\rho) = d_0$. -/
theorem erratum_t2_missing_lambda_pow_sigma {t₀ : ℝ} (ht₀ : 2 ≤ t₀)
    (hant : AntitoneOn (fun ρ : ℝ ↦ Real.mittagLefflerOne ρ (-2 * t₀ ^ ρ)) (Set.Ico (1 / 2) 1)) :
    ∃ d₀ : ℝ, Real.exp (-2 * t₀) ≤ d₀ ∧
      d₀ < Real.mittagLefflerOne (1 / 2) (-t₀ ^ (1 / 2 : ℝ)) ∧
      ∀ ρ ∈ Set.Ico (1 / 2) 1, Real.mittagLefflerOne ρ (-2 * t₀ ^ ρ) ≠ d₀ := by
  have ht₀_pos : 0 < t₀ := by linarith
  have hstrict : Real.mittagLefflerOne (1 / 2) (-2 * t₀ ^ (1 / 2 : ℝ)) <
      Real.mittagLefflerOne (1 / 2) (-t₀ ^ (1 / 2 : ℝ)) := by
    simpa [neg_mul] using strictAntiOn_mittagLefflerOne_neg (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (Real.rpow_pos_of_pos ht₀_pos _)
      (by positivity : 0 < 2 * t₀ ^ (1 / 2 : ℝ))
      (by linarith [Real.rpow_pos_of_pos ht₀_pos (1 / 2 : ℝ)])
  let d₀ : ℝ := (Real.mittagLefflerOne (1 / 2) (-2 * t₀ ^ (1 / 2 : ℝ)) +
    Real.mittagLefflerOne (1 / 2) (-t₀ ^ (1 / 2 : ℝ))) / 2
  refine ⟨d₀, ?_, by dsimp [d₀]; linarith, fun ρ hρ heq ↦ ?_⟩
  · have hlow_ml : Real.exp (-2 * t₀) ≤ Real.mittagLefflerOne (1 / 2) (-2 * t₀ ^ (1 / 2 : ℝ)) := by
      let χ : ℝ := 2 * t₀ ^ (1 / 2 : ℝ)
      have hχ0 : 0 < χ := by dsimp [χ]; positivity
      have hχ_ge2 : 2 ≤ χ := by
        have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ t₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        dsimp [χ]; linarith
      have hχ_sq : χ ^ 2 = 4 * t₀ := by
        have hsq : (t₀ ^ (1 / 2 : ℝ)) ^ 2 = t₀ := by
          rw [← Real.rpow_natCast (t₀ ^ (1 / 2 : ℝ)), ← Real.rpow_mul ht₀_pos.le]; norm_num
        dsimp [χ]; linear_combination 4 * hsq
      rw [show -2 * t₀ ^ (1 / 2 : ℝ) = -χ by dsimp [χ]; ring,
        Real.mittagLefflerOne_neg_eq_branchCutIntegral (by norm_num) (by norm_num) hχ0]
      have hint := integrableOn_branchCutIntegrand (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hχ0
      have hsub : (∫ u in Set.Ioc (0 : ℝ) 1, branchCutIntegrand (1 / 2) χ u) ≤
          ∫ u in Set.Ioi (0 : ℝ), branchCutIntegrand (1 / 2) χ u := by
        refine setIntegral_mono_set hint ?_ Ioc_subset_Ioi_self.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        obtain ⟨h1, h2⟩ := branchCutDenom_lower_bound (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) hu hχ0
        dsimp only [branchCutIntegrand]
        exact div_nonneg (mul_nonneg (mul_nonneg hχ0.le (Real.rpow_nonneg (le_of_lt hu) _))
          (Real.exp_pos _).le) (by linarith)
      have hconst_int : ∫ u in Set.Ioc (0 : ℝ) 1,
            (χ * Real.exp (-1) / (1 + χ ^ 2)) * u ^ (-(1 / 2 : ℝ)) =
          2 * χ * Real.exp (-1) / (1 + χ ^ 2) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]; norm_num; ring
      have hbox : 2 * χ * Real.exp (-1) / (1 + χ ^ 2) ≤
          ∫ u in Set.Ioc (0 : ℝ) 1, branchCutIntegrand (1 / 2) χ u := by
        rw [← hconst_int]
        refine setIntegral_mono_on
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
            (intervalIntegral.intervalIntegrable_rpow'
              (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))).const_mul _)
          (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
        dsimp only [branchCutIntegrand]
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        have hu0 : 0 < u := hu.1
        have hrpow_nn : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
        have hden_pos : 0 < u + 2 * u ^ (1 / 2 : ℝ) * χ * 0 + χ ^ 2 := by
          simp only [mul_zero, add_zero]; positivity
        calc (χ * Real.exp (-1) / (1 + χ ^ 2)) * u ^ (-(1 / 2 : ℝ))
            = χ * u ^ (-(1 / 2 : ℝ)) * Real.exp (-1) / (1 + χ ^ 2) := by ring
          _ ≤ χ * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) /
                (u + 2 * u ^ (1 / 2 : ℝ) * χ * 0 + χ ^ 2) :=
              div_le_div₀ (mul_nonneg (mul_nonneg hχ0.le hrpow_nn) (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2]))
                  (mul_nonneg hχ0.le hrpow_nn))
                hden_pos (by linarith [hu.2])
      have hexp1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hml_ge : 1 / (15 * t₀) ≤
          (Real.sin (Real.pi * (1 / 2)) / Real.pi) *
            ∫ u in Set.Ioi (0 : ℝ), branchCutIntegrand (1 / 2) χ u := by
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
        have h1 : 1 / (15 * t₀) ≤ (1 / Real.pi) * (2 * χ * Real.exp (-1) / (1 + χ ^ 2)) := by
          rw [hχ_sq, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnum_ge : 20 * t₀ ≤ 2 * χ * Real.exp (-1) * (15 * t₀) := by
            have h2 : 4 / 3 ≤ 2 * χ * Real.exp (-1) := by nlinarith
            calc 20 * t₀ = (4 / 3) * (15 * t₀) := by ring
              _ ≤ (2 * χ * Real.exp (-1)) * (15 * t₀) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
          nlinarith [Real.pi_pos]
        exact h1.trans (mul_le_mul_of_nonneg_left (hbox.trans hsub)
          (div_nonneg zero_le_one Real.pi_pos.le))
      have hexp_lt : Real.exp (-2 * t₀) ≤ 1 / (15 * t₀) := by
        rw [show -2 * t₀ = -(2 * t₀) by ring, Real.exp_neg, one_div]
        refine inv_anti₀ (by positivity : (0 : ℝ) < 15 * t₀) ?_
        have hsum5 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * t₀) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          pow_zero, pow_one, zero_add, div_one] at hsum5
        rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num,
          show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at hsum5
        have ht2 : 2 * t₀ ≤ t₀ ^ 2 := by nlinarith
        have ht3 : 4 * t₀ ≤ t₀ ^ 3 := by
          calc 4 * t₀ = 2 * (2 * t₀) := by ring
            _ ≤ 2 * t₀ ^ 2 := by linarith
            _ ≤ t₀ * t₀ ^ 2 := mul_le_mul_of_nonneg_right ht₀ (sq_nonneg t₀)
            _ = t₀ ^ 3 := by ring
        have ht4 : 8 * t₀ ≤ t₀ ^ 4 := by
          calc 8 * t₀ = 2 * (4 * t₀) := by ring
            _ ≤ 2 * t₀ ^ 3 := by linarith
            _ ≤ t₀ * t₀ ^ 3 := mul_le_mul_of_nonneg_right ht₀ (pow_nonneg ht₀_pos.le 3)
            _ = t₀ ^ 4 := by ring
        linarith
      exact hexp_lt.trans hml_ge
    dsimp [d₀]; linarith
  · have hle := hant ⟨le_rfl, by norm_num⟩ hρ hρ.1
    dsimp [d₀] at heq; linarith

/-- **Note 5 (Theorem 2.7, Eqs. (2.5) and (2.7), `main.tex:294-298`)**:
for $\lambda_1 = 2$, $\rho_0 = 1/4$, $\rho_1 = 3/4$, and any $t_0 > t_1 \ge 2$, the decoupled
box inequalities on $(d_0, d_1)$ do not characterize the curvilinear image of
$[1/4, 3/4] \times (0, \infty)$ under
$(\rho, \sigma) \mapsto (E_\rho(-2^\sigma t_0^\rho), E_\rho(-2^\sigma t_1^\rho))$:
taking $d_0$ sufficiently small forces $2^\sigma$ large and therefore forces
$E_\rho(-2^\sigma t_1^\rho) < d_1$ for a fixed $d_1 \in (0, E_{1/4}(-t_1^{1/4}))$. -/
theorem erratum_t3_box_not_in_image {t₀ t₁ : ℝ} (ht₁ : 2 ≤ t₁) (ht₀ : t₁ < t₀) :
    ∃ d₀ d₁ : ℝ,
      0 < d₀ ∧ d₀ < Real.mittagLefflerOne (1 / 4) (-t₀ ^ (1 / 4 : ℝ)) ∧
      0 < d₁ ∧ d₁ < Real.mittagLefflerOne (1 / 4) (-t₁ ^ (1 / 4 : ℝ)) ∧
      ∀ p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Ioi (0 : ℝ),
        (Real.mittagLefflerOne p.1 (-2 ^ p.2 * t₀ ^ p.1),
          Real.mittagLefflerOne p.1 (-2 ^ p.2 * t₁ ^ p.1)) ≠ (d₀, d₁) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := Real.exists_two_sided_mittagLefflerOne_neg_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hml0_pos := Real.mittagLeffler_neg_pos (α := 1 / 4) (β := 1) (ξ := t₀ ^ (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (Real.rpow_nonneg ht₀_pos.le _)
  have hml1_pos := Real.mittagLeffler_neg_pos (α := 1 / 4) (β := 1) (ξ := t₁ ^ (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (Real.rpow_nonneg ht₁_pos.le _)
  let d₁ : ℝ := Real.mittagLefflerOne (1 / 4) (-t₁ ^ (1 / 4 : ℝ)) / 2
  have hd₁_pos : 0 < d₁ := half_pos hml1_pos
  let d₀ : ℝ := min (Real.mittagLefflerOne (1 / 4) (-t₀ ^ (1 / 4 : ℝ)) / 2)
    (C₁ / (4 * (t₀ * (C₂ / d₁) + 2)))
  refine ⟨d₀, d₁, lt_min (half_pos hml0_pos) (by positivity),
    (min_le_left _ _).trans_lt (half_lt_self hml0_pos),
    hd₁_pos, half_lt_self hml1_pos, fun ⟨ρ, σ⟩ ⟨hρ, _⟩ heq ↦ ?_⟩
  have heq0 : Real.mittagLefflerOne ρ (-2 ^ σ * t₀ ^ ρ) = d₀ := congrArg Prod.fst heq
  have heq1 : Real.mittagLefflerOne ρ (-2 ^ σ * t₁ ^ ρ) = d₁ := congrArg Prod.snd heq
  have h1ρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have h1ρ_le1 : 1 - ρ ≤ 1 := by linarith [hρ.1]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, one_mul]
  have hG_ge1 : 1 ≤ Real.Gamma (1 - ρ) := by
    have h2 : 0 < 2 - (1 - ρ) := by linarith
    have hconv := Real.convexOn_Gamma.2 (Set.mem_Ioi.mpr h1ρ_pos)
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (inv_nonneg.mpr h2.le) (div_nonneg (sub_nonneg.mpr h1ρ_le1) h2.le)
      (by field_simp [h2.ne']; ring)
    have hcomb : (2 - (1 - ρ))⁻¹ * (1 - ρ) + (1 - (1 - ρ)) / (2 - (1 - ρ)) * 2 = 1 := by
      field_simp [h2.ne']; ring
    simp only [smul_eq_mul, hcomb, Real.Gamma_one, hG2, mul_one] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv h2.le
    have hlhs : (2 - (1 - ρ)) * ((2 - (1 - ρ))⁻¹ * Real.Gamma (1 - ρ) +
        (1 - (1 - ρ)) / (2 - (1 - ρ))) = Real.Gamma (1 - ρ) + (1 - (1 - ρ)) := by
      field_simp [h2.ne']
    linarith
  have hG_le4 : Real.Gamma (1 - ρ) ≤ 4 := by
    have hconv := Real.convexOn_Gamma.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (sub_nonneg.mpr h1ρ_le1) h1ρ_pos.le (by ring)
    simp only [smul_eq_mul, Real.Gamma_one, hG2, mul_one] at hconv
    rw [show 1 - (1 - ρ) + (1 - ρ) * 2 = (1 - ρ) + 1 by ring] at hconv
    have hle1 : Real.Gamma ((1 - ρ) + 1) ≤ 1 := by linarith
    rw [Real.Gamma_add_one h1ρ_pos.ne'] at hle1
    have hinv : Real.Gamma (1 - ρ) ≤ (1 - ρ)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1ρ_pos, mul_comm]; exact hle1
    exact hinv.trans ((inv_le_comm₀ h1ρ_pos (by norm_num : (0 : ℝ) < 4)).mpr (by linarith [hρ.2]))
  let χ₀ : ℝ := 2 ^ σ * t₀ ^ ρ
  let χ₁ : ℝ := 2 ^ σ * t₁ ^ ρ
  have hχ₀_pos : 0 < χ₀ := mul_pos (Real.rpow_pos_of_pos two_pos σ) (Real.rpow_pos_of_pos ht₀_pos ρ)
  have hχ₁_pos : 0 < χ₁ := mul_pos (Real.rpow_pos_of_pos two_pos σ) (Real.rpow_pos_of_pos ht₁_pos ρ)
  have hlow₀ := (hbound ρ hρ χ₀ hχ₀_pos.le).1
  rw [show -χ₀ = -2 ^ σ * t₀ ^ ρ by dsimp [χ₀]; ring, heq0] at hlow₀
  have hχ₀_large : t₀ * (C₂ / d₁) + 1 ≤ χ₀ := by
    have h3 : C₁ / (4 * (1 + χ₀)) ≤ C₁ / (4 * (t₀ * (C₂ / d₁) + 2)) :=
      ((div_le_div_of_nonneg_left hC₁.le (by positivity)
        (mul_le_mul_of_nonneg_right hG_le4 (by positivity))).trans hlow₀).trans (min_le_right _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
    nlinarith [mul_pos hC₁ (by norm_num : (0 : ℝ) < 4)]
  have hχ_ratio : χ₀ ≤ t₀ * χ₁ := by
    have ht₀_le : t₀ ^ ρ ≤ t₀ := by
      calc t₀ ^ ρ ≤ t₀ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hρ.2])
        _ = t₀ := Real.rpow_one t₀
    have ht₁_ge : 1 ≤ t₁ ^ ρ := Real.one_le_rpow (by linarith) (by linarith [hρ.1])
    dsimp [χ₀, χ₁]; nlinarith [Real.rpow_pos_of_pos two_pos σ]
  have hχ₁_large : C₂ / d₁ < χ₁ := by nlinarith
  have hup₁ := (hbound ρ hρ χ₁ hχ₁_pos.le).2
  rw [show -χ₁ = -2 ^ σ * t₁ ^ ρ by dsimp [χ₁]; ring, heq1] at hup₁
  have hd₁_lt : d₁ < d₁ := by
    calc d₁ ≤ C₂ / (Real.Gamma (1 - ρ) * (1 + χ₁)) := hup₁
      _ ≤ C₂ / (1 * χ₁) :=
        div_le_div_of_nonneg_left hC₂.le (by positivity) (by nlinarith)
      _ = C₂ / χ₁ := by ring
      _ < C₂ / (C₂ / d₁) := div_lt_div_of_pos_left hC₂ (by positivity) hχ₁_large
      _ = d₁ := div_div_cancel₀ hC₂.ne'
  exact lt_irrefl d₁ hd₁_lt

end ErrataInverseProblems

end Papers.arxiv_2404_10403
