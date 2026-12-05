module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.BargmannTransform

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.MeasureTheory.Integral.Torus.ContinuousMap

/-!
# Bargmann Image Characterizations on Pilipović and Gel'fand–Shilov Duals

Formalization of the Bargmann transform image characterizations `\eqref{Eq:PilDistBarg}` and
`\eqref{Eq:GeShDistBarg}` from P. K. Ratnakumar, J. Toft, and J. Vindas, *Non-isometric
translation and modulation invariant Hilbert spaces* (`arXiv:2407.08435v1`, Section 2), under
standard Lean axioms.

## Main declarations

- `polydiscPolyCoeff`, `polydiscTaylorCoeff`, `norm_polydiscPolyCoeff_le`,
  `norm_polydiscTaylorCoeff_le`, `hasSum_polydiscPolyCoeff`: multivariable Cauchy coefficient
  extraction, polydisc estimates, and power series expansion on `ℂᵈ`.
- `injective_bargmannTransformPilipovicDual`, `surjective_bargmannTransformPilipovicDual`,
  `BargmannEntireSpace`, `bargmannTransformPilipovicDualCLE`: the homeomorphism and
  continuous linear equivalence $\mathfrak{V}_d : \mathcal{H}_\flat'(\mathbf{R}^d) \to
  \mathcal{A}_\flat'(\mathbf{C}^d) = A(\mathbf{C}^d)$ (`\eqref{Eq:PilDistBarg}`).
- `IsInBargmannSigmaOneDual`, `bargmannTransform_mem_sigmaOneDual_iff`: Bargmann image
  characterization $\mathfrak{V}_d : \Sigma_1'(\mathbf{R}^d) \to
  \mathcal{A}_{0,1}'(\mathbf{C}^d)$ (`\eqref{Eq:GeShDistBarg}`).

## Source correspondence

- Section 2 (`\eqref{Eq:PilDistBarg}`): `injective_bargmannTransformPilipovicDual`,
  `surjective_bargmannTransformPilipovicDual`, `BargmannEntireSpace`,
  `bargmannTransformPilipovicDualCLE`.
- Section 2 (`\eqref{Eq:GeShDistBarg}`): `IsInBargmannSigmaOneDual`,
  `bargmannTransform_mem_sigmaOneDual_iff`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_08435

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff NNReal Real SchwartzMap

/-! ### Multivariable Cauchy estimates and Taylor coefficients on polydiscs -/

/-- The `α`-th Taylor coefficient of `F : (Fin d → ℂ) → ℂ` at `0` extracted by torus
integration over the polyradius `R : Fin d → ℝ`. -/
def polydiscPolyCoeff (d : ℕ) (R : Fin d → ℝ) (F : (Fin d → ℂ) → ℂ) (α : Fin d → ℕ) : ℂ :=
  ((2 * Real.pi * Complex.I) ^ d)⁻¹ *
    (∯ ζ in T((0 : Fin d → ℂ), R), (∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * F ζ)

/-- The `α`-th Taylor coefficient of `F : (Fin d → ℂ) → ℂ` at `0` extracted by torus
integration over the uniform polydisc of radius `r : ℝ`. -/
def polydiscTaylorCoeff (d : ℕ) (r : ℝ) (F : (Fin d → ℂ) → ℂ) (α : Fin d → ℕ) : ℂ :=
  polydiscPolyCoeff d (fun _ ↦ r) F α

theorem polydiscTaylorCoeff_def (d : ℕ) (r : ℝ) (F : (Fin d → ℂ) → ℂ) (α : Fin d → ℕ) :
    polydiscTaylorCoeff d r F α =
      ((2 * Real.pi * Complex.I) ^ d)⁻¹ *
        (∯ ζ in T((0 : Fin d → ℂ), fun _ ↦ r), (∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * F ζ) :=
  rfl

/-- Polydisc Cauchy estimate for `polydiscPolyCoeff` over an arbitrary positive polyradius `R`. -/
theorem norm_polydiscPolyCoeff_le {d : ℕ} {R : Fin d → ℝ} (hR : ∀ j, 0 < R j)
    {F : (Fin d → ℂ) → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hF : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ R j) → ‖F ζ‖ ≤ M) (α : Fin d → ℕ) :
    ‖polydiscPolyCoeff d R F α‖ ≤ M / ∏ j : Fin d, (R j) ^ (α j) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hprodR_pos : 0 < ∏ j : Fin d, (R j) ^ (α j) :=
    Finset.prod_pos fun j _ ↦ pow_pos (hR j) _
  have htorus : ∀ θ : Fin d → ℝ,
      ‖(∏ j : Fin d, (torusMap (0 : Fin d → ℂ) R θ j) ^ (α j + 1))⁻¹ *
        F (torusMap (0 : Fin d → ℂ) R θ)‖ ≤
        M / ((∏ j : Fin d, R j) * ∏ j : Fin d, (R j) ^ (α j)) := fun θ ↦ by
    have hcoord : ∀ j : Fin d, ‖torusMap (0 : Fin d → ℂ) R θ j‖ = R j := fun j ↦ by
      simpa only [Pi.zero_apply, sub_zero] using
        TauCeti.norm_torusMap_apply_sub_center (c := (0 : Fin d → ℂ)) θ j (hR j).le
    rw [norm_mul, norm_inv, norm_prod]
    simp_rw [norm_pow, hcoord]
    have hp1 : (∏ j : Fin d, (R j) ^ (α j + 1)) =
        (∏ j : Fin d, R j) * ∏ j : Fin d, (R j) ^ (α j) := by
      simp_rw [pow_succ']; exact Finset.prod_mul_distrib
    rw [hp1, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hF _ fun j ↦ (hcoord j).le)
      (mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hR j).le)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _))
  have hint := norm_torusIntegral_le_of_norm_le_const (c := (0 : Fin d → ℂ)) (R := R)
    (f := fun ζ ↦ (∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * F ζ) htorus
  have habsR : ∀ j : Fin d, |R j| = R j := fun j ↦ abs_of_pos (hR j)
  simp_rw [habsR] at hint
  rw [polydiscPolyCoeff, norm_mul, norm_inv, norm_pow, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]
  have h2pid : (2 * Real.pi) ^ d ≠ 0 := pow_ne_zero d h2pi.ne'
  have hprodR0 : (∏ j : Fin d, R j) ≠ 0 := (Finset.prod_pos fun j _ ↦ hR j).ne'
  calc ((2 * Real.pi) ^ d)⁻¹ *
        ‖∯ ζ in T((0 : Fin d → ℂ), R), (∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * F ζ‖
      ≤ ((2 * Real.pi) ^ d)⁻¹ *
          (((2 * Real.pi) ^ d * ∏ j : Fin d, R j) *
            (M / ((∏ j : Fin d, R j) * ∏ j : Fin d, (R j) ^ (α j)))) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M / ∏ j : Fin d, (R j) ^ (α j) := by
        field_simp [h2pid, hprodR0, hprodR_pos.ne']

/-- Uniform-radius Cauchy estimate `‖polydiscTaylorCoeff d r F α‖ ≤ M / r ^ |α|`. -/
theorem norm_polydiscTaylorCoeff_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    {F : (Fin d → ℂ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ ζ ∈ Metric.closedBall (0 : Fin d → ℂ) r, ‖F ζ‖ ≤ M) (α : Fin d → ℕ) :
    ‖polydiscTaylorCoeff d r F α‖ ≤ M / r ^ multiAbs α := by
  have h1 := norm_polydiscPolyCoeff_le (fun _ : Fin d ↦ hr) hM
    (fun ζ hζ ↦ hF ζ (Metric.mem_closedBall.2 (by
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
      exact hζ))) α
  rwa [multiAbs_def, ← Finset.prod_pow_eq_pow_sum]

private theorem circleIntegral_zpow_coeff {r : ℝ} (hr : 0 < r) (a b : ℕ) :
    (∮ z in C((0 : ℂ), r), (z ^ (a + 1))⁻¹ * z ^ b) =
      if b = a then 2 * Real.pi * Complex.I else 0 := by
  by_cases hba : b = a
  · subst hba
    have hcongr : Set.EqOn (fun z : ℂ ↦ (z ^ (b + 1))⁻¹ * z ^ b) (fun z : ℂ ↦ (z - 0)⁻¹)
        (Metric.sphere (0 : ℂ) r) := fun z hz ↦ by
      have hz0 : z ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hz
        exact norm_ne_zero_iff.1 (hz ▸ hr.ne')
      dsimp only
      rw [sub_zero, pow_succ', mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hz0), mul_one]
    rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h, circleIntegral.integral_congr hr.le hcongr,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hba]
    have hne : ((b : ℤ) - ((a + 1 : ℕ) : ℤ)) ≠ -1 := by omega
    have hcongr : Set.EqOn (fun z : ℂ ↦ (z ^ (a + 1))⁻¹ * z ^ b)
        (fun z : ℂ ↦ (z - 0) ^ ((b : ℤ) - ((a + 1 : ℕ) : ℤ)))
        (Metric.sphere (0 : ℂ) r) := fun z hz ↦ by
      have hz0 : z ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hz
        exact norm_ne_zero_iff.1 (hz ▸ hr.ne')
      dsimp only
      rw [sub_zero, zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_inv_mul]
    rw [circleIntegral.integral_congr hr.le hcongr,
      circleIntegral.integral_sub_zpow_of_ne hne 0 0 r]

/-- Orthogonality of monomials under torus integration on a polydisc. -/
theorem torusIntegral_prod_pow_mul_inv_pow {d : ℕ} {R : Fin d → ℝ} (hR : ∀ j, 0 < R j)
    (α β : Fin d → ℕ) :
    (∯ ζ in T((0 : Fin d → ℂ), R),
      (∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * (∏ j : Fin d, (ζ j) ^ (β j))) =
      if α = β then (2 * Real.pi * Complex.I) ^ d else 0 := by
  induction d with
  | zero =>
    have heq : α = β := Subsingleton.elim α β
    simp [heq, torusIntegral_dim0]
  | succ d ih =>
    have hti : TorusIntegrable
        (fun ζ : Fin (d + 1) → ℂ ↦
          (∏ j : Fin (d + 1), (ζ j) ^ (α j + 1))⁻¹ * (∏ j : Fin (d + 1), (ζ j) ^ (β j)))
        (0 : Fin (d + 1) → ℂ) R := by
      refine Continuous.integrableOn_Icc (Continuous.mul ?_ ?_)
      · refine (continuous_finsetProd _ fun j _ ↦
          ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 R)).pow _).inv₀ fun θ ↦ ?_
        refine Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ ?_
        have hn : ‖torusMap (0 : Fin (d + 1) → ℂ) R θ j - 0‖ = R j :=
          TauCeti.norm_torusMap_apply_sub_center θ j (hR j).le
        rw [sub_zero] at hn
        exact norm_ne_zero_iff.1 (hn ▸ (hR j).ne')
      · exact continuous_finsetProd _ fun j _ ↦
          ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 R)).pow _
    rw [torusIntegral_succ hti]
    have hinner : ∀ x ∈ Metric.sphere (0 : ℂ) (R 0),
        (∯ y in T((0 : Fin (d + 1) → ℂ) ∘ Fin.succ, R ∘ Fin.succ),
          (∏ j : Fin (d + 1), ((Fin.cons x y : Fin (d + 1) → ℂ) j) ^ (α j + 1))⁻¹ *
            (∏ j : Fin (d + 1), ((Fin.cons x y : Fin (d + 1) → ℂ) j) ^ (β j))) =
          ((x ^ (α 0 + 1))⁻¹ * x ^ (β 0)) *
            if Fin.tail α = Fin.tail β then (2 * Real.pi * Complex.I) ^ d else 0 := by
      intro x _
      have hcongr : ∀ y : Fin d → ℂ,
          (∏ j : Fin (d + 1), ((Fin.cons x y : Fin (d + 1) → ℂ) j) ^ (α j + 1))⁻¹ *
            (∏ j : Fin (d + 1), ((Fin.cons x y : Fin (d + 1) → ℂ) j) ^ (β j)) =
          ((x ^ (α 0 + 1))⁻¹ * x ^ (β 0)) *
            ((∏ j : Fin d, (y j) ^ (Fin.tail α j + 1))⁻¹ *
              (∏ j : Fin d, (y j) ^ (Fin.tail β j))) := fun y ↦ by
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail, mul_inv]
        ring
      simp_rw [hcongr]
      rw [torusIntegral_const_mul]
      congr 1
      exact ih (fun j ↦ hR j.succ) (Fin.tail α) (Fin.tail β)
    change (∮ x in C((0 : ℂ), R 0), _) = _
    rw [circleIntegral.integral_congr (hR 0).le hinner]
    simp_rw [mul_comm _ (if Fin.tail α = Fin.tail β then (2 * Real.pi * Complex.I) ^ d else 0)]
    rw [circleIntegral.integral_const_mul, circleIntegral_zpow_coeff (hR 0) (α 0) (β 0)]
    by_cases h0 : α 0 = β 0 <;> by_cases htail : Fin.tail α = Fin.tail β
    · have hab : α = β := by
        ext j; exact Fin.cases h0 (fun i ↦ congrFun htail i) j
      simp [h0.symm, hab, pow_succ', mul_comm]
    · have hab : α ≠ β := fun h ↦ htail (congrArg Fin.tail h)
      simp [h0.symm, htail, hab]
    · have hab : α ≠ β := fun h ↦ h0 (congrArg (fun γ ↦ γ 0) h)
      simp [Ne.symm h0, hab]
    · have hab : α ≠ β := fun h ↦ h0 (congrArg (fun γ ↦ γ 0) h)
      simp [Ne.symm h0, htail, hab]

private theorem two_pi_I_pow_ne_zero (d : ℕ) : (2 * Real.pi * Complex.I) ^ d ≠ 0 :=
  pow_ne_zero d (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    Complex.I_ne_zero)

private theorem hasSum_powerSeries_torusIntegral {d : ℕ} {R : Fin d → ℝ} (hR : ∀ j, 0 < R j)
    (c : (Fin d → ℕ) → ℂ)
    (hc : Summable fun β : Fin d → ℕ ↦ ‖c β‖ * ∏ j : Fin d, (R j) ^ (β j))
    (α : Fin d → ℕ) :
    polydiscPolyCoeff d R (fun z ↦ ∑' β : Fin d → ℕ, c β * ∏ j : Fin d, (z j) ^ (β j)) α =
      c α := by
  let X := (i : Fin d) → Metric.sphere (0 : ℂ) |R i|
  let fTerm : (Fin d → ℕ) → C(X, ℂ) := fun β ↦
    ⟨fun ζ ↦ ((∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹) *
      (c β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j)),
      ((TauCeti.continuous_inv_prod_sub_pow (c := 0) (R := R) (fun j ↦ (hR j).ne') α).congr
        fun ζ ↦ by simp).mul (by fun_prop)⟩
  let K : ℝ := (∏ j : Fin d, (R j) ^ (α j + 1))⁻¹
  have hK : 0 ≤ K := inv_nonneg.2 (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _)
  have hnorm_term : ∀ β : Fin d → ℕ,
      ‖fTerm β‖ ≤ K * (‖c β‖ * ∏ j : Fin d, (R j) ^ (β j)) := fun β ↦ by
    rw [ContinuousMap.norm_le _ (mul_nonneg hK (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _)))]
    intro ζ
    have hζ_norm : ∀ j : Fin d, ‖(ζ j : ℂ)‖ = R j := fun j ↦
      (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos (hR j))
    simp only [fTerm, ContinuousMap.coe_mk, norm_mul, norm_inv, norm_prod]
    simp_rw [norm_pow, hζ_norm]
    rfl
  have hsum_C : Summable fTerm := Summable.of_norm_bounded (hc.mul_left K) hnorm_term
  let G : C(X, ℂ) := ⟨fun ζ ↦ (∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹ *
      (∑' β : Fin d → ℕ, c β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j)),
    ((TauCeti.continuous_inv_prod_sub_pow (c := 0) (R := R) (fun j ↦ (hR j).ne') α).congr
      fun ζ ↦ by simp).mul
      (continuous_tsum (fun β ↦ (by fun_prop : Continuous fun ζ : X ↦
        c β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j))) hc fun β ζ ↦ by
          have hζ_norm : ∀ j : Fin d, ‖(ζ j : ℂ)‖ = R j := fun j ↦
            (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos (hR j))
          simp only [norm_mul, norm_prod]; simp_rw [norm_pow, hζ_norm]; exact le_rfl)⟩
  have hG_eq : (∑' β : Fin d → ℕ, fTerm β) = G := by
    ext ζ
    have hev := ((ContinuousMap.evalCLM ℂ ζ).hasSum hsum_C.hasSum).tsum_eq
    have hpt : Summable fun β : Fin d → ℕ ↦ c β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j) := by
      refine Summable.of_norm_bounded hc fun β ↦ ?_
      have hζ_norm : ∀ j : Fin d, ‖(ζ j : ℂ)‖ = R j := fun j ↦
        (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos (hR j))
      simp only [norm_mul, norm_prod]; simp_rw [norm_pow, hζ_norm]; exact le_rfl
    have hpt' := (hpt.hasSum.mul_left (∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹).tsum_eq
    exact hev.symm.trans hpt'
  have hint_sum := (TauCeti.torusIntegralCLM (E := ℂ) (0 : Fin d → ℂ) R).hasSum hsum_C.hasSum
  rw [hG_eq] at hint_sum
  rw [TauCeti.torusIntegralCLM_eq_torusIntegral (0 : Fin d → ℂ) R G
    (fun ζ ↦ (∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ *
      (∑' β : Fin d → ℕ, c β * ∏ j : Fin d, (ζ j) ^ (β j))) (fun _ ↦ rfl)] at hint_sum
  have hterm_int : ∀ β : Fin d → ℕ,
      TauCeti.torusIntegralCLM (E := ℂ) (0 : Fin d → ℂ) R (fTerm β) =
        if α = β then c α * (2 * Real.pi * Complex.I) ^ d else 0 := fun β ↦ by
    rw [TauCeti.torusIntegralCLM_eq_torusIntegral (0 : Fin d → ℂ) R (fTerm β)
      (fun ζ ↦ c β * ((∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * (∏ j : Fin d, (ζ j) ^ (β j))))
      (fun ζ ↦ by simp only [fTerm, ContinuousMap.coe_mk]; ring),
      torusIntegral_const_mul, torusIntegral_prod_pow_mul_inv_pow hR α β]
    split_ifs with h
    · subst h; ring
    · simp
  have hint_sum' := hint_sum.congr_fun fun β ↦ (hterm_int β).symm
  have hsingle : (∑' β : Fin d → ℕ,
      if α = β then c α * (2 * Real.pi * Complex.I) ^ d else 0) =
      c α * (2 * Real.pi * Complex.I) ^ d :=
    (tsum_eq_single α fun β hβ ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hβ).trans
      (ite_eq_left_iff.2 fun h ↦ absurd rfl h)
  rw [polydiscPolyCoeff, ← hint_sum'.tsum_eq, hsingle,
    mul_comm (c α), inv_mul_cancel_left₀ (two_pi_I_pow_ne_zero d)]

/-- The Cauchy coefficients of `bargmannTransformPilipovicDual d u` equal
`u.coeff α / √(α!)` for every radius `r > 0`. -/
theorem polydiscTaylorCoeff_bargmannTransformPilipovicDual (d : ℕ) (u : PilipovicFlatDual d)
    {r : ℝ} (hr : 0 < r) (α : Fin d → ℕ) :
    polydiscTaylorCoeff d r (bargmannTransformPilipovicDual d u) α =
      u.coeff α / Real.sqrt (multiFactorial α) := by
  let h : {t : ℝ // 0 < t} := ⟨1 / (2 * r), by positivity⟩
  let M : ℝ := pilipovicDualSeminorm d h u
  have hc : Summable fun β : Fin d → ℕ ↦
      ‖u.coeff β / Real.sqrt (multiFactorial β)‖ * ∏ j : Fin d, r ^ (β j) := by
    refine Summable.of_norm_bounded ((summable_half_pow_multiAbs d).mul_left M) fun β ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr.le _)), norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Finset.prod_pow_eq_pow_sum, ← multiAbs_def]
    have hsqrt_pos : 0 < Real.sqrt (multiFactorial β) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos β))
    rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]
    calc ‖u.coeff β‖ * r ^ multiAbs β
        ≤ (M * (Real.sqrt (multiFactorial β) * h.1 ^ multiAbs β)) * r ^ multiAbs β :=
          mul_le_mul_of_nonneg_right (norm_coeff_le_pilipovicDualSeminorm h u β)
            (pow_nonneg hr.le _)
      _ = M * (h.1 * r) ^ multiAbs β * Real.sqrt (multiFactorial β) := by rw [mul_pow]; ring
      _ = M * (1 / 2 : ℝ) ^ multiAbs β * Real.sqrt (multiFactorial β) := by
          have hhr : h.1 * r = 1 / 2 := by simp only [h]; field_simp [hr.ne']
          rw [hhr]
  have hfun : bargmannTransformPilipovicDual d u =
      fun z ↦ ∑' β : Fin d → ℕ,
        (u.coeff β / Real.sqrt (multiFactorial β)) * ∏ j : Fin d, (z j) ^ (β j) := by
    ext z; rw [bargmannTransformPilipovicDual_eq_tsum]; exact tsum_congr fun β ↦ by ring
  rw [polydiscTaylorCoeff, hfun]
  exact hasSum_powerSeries_torusIntegral (fun _ ↦ hr) _ hc α

/-- Multivariable power series expansion of an entire function `F : (Fin d → ℂ) → ℂ` inside
any open polydisc `∀ j, ‖w j‖ < R j`. -/
theorem hasSum_polydiscPolyCoeff {d : ℕ} {F : (Fin d → ℂ) → ℂ} (hF : Differentiable ℂ F)
    {R : Fin d → ℝ} (hR : ∀ j, 0 < R j) {w : Fin d → ℂ} (hw : ∀ j, ‖w j‖ < R j) :
    HasSum (fun α : Fin d → ℕ ↦ polydiscPolyCoeff d R F α * ∏ j : Fin d, (w j) ^ (α j)) (F w) := by
  let X := (i : Fin d) → Metric.sphere (0 : ℂ) |R i|
  have hF_torus : Continuous fun ζ : X ↦ F (fun j ↦ (ζ j : ℂ)) :=
    hF.continuous.comp (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_torus.continuousOn
  let M' : ℝ := max M 0
  have hM' : ∀ ζ : X, ‖F (fun j ↦ (ζ j : ℂ))‖ ≤ M' := fun ζ ↦
    (hM ζ (mem_univ ζ)).trans (le_max_left M 0)
  let K : ℝ := M' * ∏ j : Fin d, (R j)⁻¹
  have hK : 0 ≤ K := mul_nonneg (le_max_right M 0)
    (Finset.prod_nonneg fun j _ ↦ inv_nonneg.2 (hR j).le)
  let q : Fin d → ℝ := fun j ↦ ‖w j‖ / R j
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ div_nonneg (norm_nonneg _) (hR j).le
  have hq_lt : ∀ j, q j < 1 := fun j ↦ (div_lt_one (hR j)).2 (hw j)
  have hsum_q : Summable fun α : Fin d → ℕ ↦ ∏ j : Fin d, (q j) ^ (α j) :=
    summable_pi_of_summable_coord (fun j n ↦ (q j) ^ n)
      (fun j ↦ summable_geometric_of_lt_one (hq_nn j) (hq_lt j))
      (fun j n ↦ pow_nonneg (hq_nn j) n)
  let gTerm : (Fin d → ℕ) → C(X, ℂ) := fun α ↦
    ⟨fun ζ ↦ ((∏ j : Fin d, (w j) ^ (α j)) *
        (∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹) * F (fun j ↦ (ζ j : ℂ)),
      (((continuous_const : Continuous fun _ : X ↦ ∏ j : Fin d, (w j) ^ (α j)).mul
        ((TauCeti.continuous_inv_prod_sub_pow (c := 0) (R := R) (fun j ↦ (hR j).ne') α).congr
          fun ζ ↦ by simp)).mul hF_torus)⟩
  have hnorm_g : ∀ α : Fin d → ℕ, ‖gTerm α‖ ≤ K * ∏ j : Fin d, (q j) ^ (α j) := fun α ↦ by
    rw [ContinuousMap.norm_le _ (mul_nonneg hK
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hq_nn j) _))]
    intro ζ
    have hζ_norm : ∀ j : Fin d, ‖(ζ j : ℂ)‖ = R j := fun j ↦
      (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos (hR j))
    simp only [gTerm, ContinuousMap.coe_mk, norm_mul, norm_inv, norm_prod]
    simp_rw [norm_pow, hζ_norm]
    have hp1 : (∏ j : Fin d, (R j) ^ (α j + 1)) =
        (∏ j : Fin d, R j) * ∏ j : Fin d, (R j) ^ (α j) := by
      simp_rw [pow_succ']; exact Finset.prod_mul_distrib
    rw [hp1, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    have hprod_eq : (∏ j : Fin d, ‖w j‖ ^ (α j)) * (∏ j : Fin d, ((R j) ^ (α j))⁻¹) =
        ∏ j : Fin d, (q j) ^ (α j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by simp only [q, div_eq_mul_inv, mul_pow, ← inv_pow]
    calc (∏ j : Fin d, ‖w j‖ ^ (α j)) *
          ((∏ j : Fin d, (R j)⁻¹) * (∏ j : Fin d, ((R j) ^ (α j))⁻¹)) *
          ‖F (fun j ↦ (ζ j : ℂ))‖
        ≤ ((∏ j : Fin d, (R j)⁻¹) *
            ((∏ j : Fin d, ‖w j‖ ^ (α j)) * (∏ j : Fin d, ((R j) ^ (α j))⁻¹))) * M' := by
          have heq : (∏ j : Fin d, ‖w j‖ ^ (α j)) *
              ((∏ j : Fin d, (R j)⁻¹) * (∏ j : Fin d, ((R j) ^ (α j))⁻¹)) =
              (∏ j : Fin d, (R j)⁻¹) *
                ((∏ j : Fin d, ‖w j‖ ^ (α j)) * (∏ j : Fin d, ((R j) ^ (α j))⁻¹)) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hM' ζ)
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.2 (hR _).le)
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
                (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.2 (pow_nonneg (hR _).le _))))
      _ = K * ∏ j : Fin d, (q j) ^ (α j) := by rw [hprod_eq]; simp only [K]; ring
  have hsum_g : Summable gTerm := Summable.of_norm_bounded (hsum_q.mul_left K) hnorm_g
  let G : C(X, ℂ) := ⟨fun ζ ↦ (∏ j : Fin d, ((ζ j : ℂ) - w j))⁻¹ * F (fun j ↦ (ζ j : ℂ)),
    ((continuous_finsetProd _ fun j _ ↦
      (continuous_subtype_val.comp (continuous_apply j)).sub continuous_const).inv₀ fun ζ ↦ by
        refine Finset.prod_ne_zero_iff.2 fun j _ ↦ sub_ne_zero.2 fun heq ↦ ?_
        have hj := (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos (hR j))
        dsimp only [Function.comp_apply] at heq
        rw [heq] at hj
        exact (hw j).ne hj).mul hF_torus⟩
  have hG_eq : (∑' α : Fin d → ℕ, gTerm α) = G := by
    ext ζ
    have hev := ((ContinuousMap.evalCLM ℂ ζ).hasSum hsum_g.hasSum).tsum_eq
    have hcoord : ∀ j : Fin d,
        HasSum (fun n : ℕ ↦ (w j) ^ n * (((ζ j : ℂ)) ^ (n + 1))⁻¹) (((ζ j : ℂ) - w j)⁻¹) := by
      intro j
      have hj := (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos (hR j))
      have hζ0 : (ζ j : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hj]; exact (hR j).ne')
      have hnorm_lt : ‖w j / (ζ j : ℂ)‖ < 1 := by
        rw [norm_div, hj]; exact hq_lt j
      have hg := hasSum_geometric_of_norm_lt_one hnorm_lt
      have hsum_eq : (1 - w j / (ζ j : ℂ))⁻¹ * ((ζ j : ℂ))⁻¹ = ((ζ j : ℂ) - w j)⁻¹ := by
        rw [← mul_inv, sub_mul, one_mul, div_mul_cancel₀ _ hζ0]
      have hg' := hg.mul_right (((ζ j : ℂ))⁻¹)
      rw [hsum_eq] at hg'
      exact hg'.congr_fun fun n ↦ by
        rw [div_pow, pow_succ', mul_inv, div_eq_mul_inv]; ring
    have hpi := hasSum_pi_of_hasSum_coord
      (fun j n ↦ (w j) ^ n * (((ζ j : ℂ)) ^ (n + 1))⁻¹)
      (fun j ↦ ((ζ j : ℂ) - w j)⁻¹) hcoord fun j ↦ by
        refine ((summable_geometric_of_lt_one (hq_nn j) (hq_lt j)).mul_right
          (R j)⁻¹).of_norm_bounded fun n ↦ ?_
        have hj := (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos (hR j))
        simp only [norm_mul, norm_inv, norm_pow, hj, q, div_eq_mul_inv, mul_pow, pow_succ',
          mul_inv, ← inv_pow, Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (hR j).le]
        ring_nf
        exact le_rfl
    have hpi' : HasSum (fun α : Fin d → ℕ ↦
          (∏ j : Fin d, (w j) ^ (α j)) * (∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹)
        (∏ j : Fin d, ((ζ j : ℂ) - w j))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact hpi.congr_fun fun α ↦ by rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hmul := (hpi'.mul_right (F (fun j ↦ (ζ j : ℂ)))).tsum_eq
    exact hev.symm.trans hmul
  have hint := (TauCeti.torusIntegralCLM (E := ℂ) (0 : Fin d → ℂ) R).hasSum hsum_g.hasSum
  rw [hG_eq] at hint
  rw [TauCeti.torusIntegralCLM_eq_torusIntegral (0 : Fin d → ℂ) R G
    (fun ζ ↦ (∏ j : Fin d, (ζ j - w j))⁻¹ * F ζ) (fun _ ↦ rfl)] at hint
  have hcauchy : (∯ ζ in T((0 : Fin d → ℂ), R), (∏ j : Fin d, (ζ j - w j))⁻¹ * F ζ) =
      (2 * Real.pi * Complex.I) ^ d * F w := by
    have h1 := (hF.differentiableOn.mono (subset_univ _)).torusIntegral_prod_sub_inv_smul
      (c := (0 : Fin d → ℂ)) (R := R) fun j _ ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hw j
    simpa only [smul_eq_mul] using h1
  rw [hcauchy] at hint
  have hint' := hint.mul_left (((2 * Real.pi * Complex.I) ^ d)⁻¹)
  rw [inv_mul_cancel_left₀ (two_pi_I_pow_ne_zero d)] at hint'
  exact hint'.congr_fun fun α ↦ by
    rw [TauCeti.torusIntegralCLM_eq_torusIntegral (0 : Fin d → ℂ) R (gTerm α)
      (fun ζ ↦ (∏ j : Fin d, (w j) ^ (α j)) *
        ((∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * F ζ))
      (fun ζ ↦ by simp only [gTerm, ContinuousMap.coe_mk, mul_assoc]),
      torusIntegral_const_mul, polydiscPolyCoeff]
    ring

/-- The polydisc Cauchy coefficient `polydiscPolyCoeff d R F α` of an entire function is
independent of the positive polyradius `R`. -/
theorem polydiscPolyCoeff_eq_taylorCoeff {d : ℕ} {F : (Fin d → ℂ) → ℂ} (hF : Differentiable ℂ F)
    {R : Fin d → ℝ} (hR : ∀ j, 0 < R j) (α : Fin d → ℕ) :
    polydiscPolyCoeff d R F α = polydiscTaylorCoeff d 1 F α := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    simp [polydiscTaylorCoeff, polydiscPolyCoeff, torusIntegral_dim0]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
    let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty R
    have hrMin : 0 < rMin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hR j
    let ρ : ℝ := (1 / 2 : ℝ) * min 1 rMin
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt1 : ρ < 1 := by
      have h1 : min 1 rMin ≤ 1 := min_le_left 1 rMin
      dsimp only [ρ]; linarith
    have hρ_ltR : ∀ j : Fin d, ρ < R j := fun j ↦ by
      have h1 : min 1 rMin ≤ rMin := min_le_right 1 rMin
      have h2 : rMin ≤ R j := Finset.inf'_le R (Finset.mem_univ j)
      dsimp only [ρ]; linarith
    have hcoeff_eq : ∀ (R' : Fin d → ℝ) (hR' : ∀ j, 0 < R' j) (hρ' : ∀ j, ρ < R' j),
        polydiscPolyCoeff d R' F α = polydiscTaylorCoeff d ρ F α := by
      intro R' hR' hρ'
      let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty R'
      have hrMax_nn : 0 ≤ rMax := (hR' ⟨0, hd⟩).le.trans (Finset.le_sup' R' (Finset.mem_univ _))
      obtain ⟨M, hM⟩ := (ProperSpace.isCompact_closedBall (0 : Fin d → ℂ) rMax
        ).exists_bound_of_continuousOn hF.continuous.continuousOn
      let M' : ℝ := max M 0
      have hM' : ∀ ζ ∈ Metric.closedBall (0 : Fin d → ℂ) rMax, ‖F ζ‖ ≤ M' := fun ζ hζ ↦
        (hM ζ hζ).trans (le_max_left M 0)
      have hc_sum : Summable fun β : Fin d → ℕ ↦
          ‖polydiscPolyCoeff d R' F β‖ * ∏ j : Fin d, ρ ^ (β j) := by
        let q : Fin d → ℝ := fun j ↦ ρ / R' j
        have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ div_nonneg hρ_pos.le (hR' j).le
        have hq_lt : ∀ j, q j < 1 := fun j ↦ (div_lt_one (hR' j)).2 (hρ' j)
        have hsq : Summable fun β : Fin d → ℕ ↦ ∏ j : Fin d, (q j) ^ (β j) :=
          summable_pi_of_summable_coord (fun j n ↦ (q j) ^ n)
            (fun j ↦ summable_geometric_of_lt_one (hq_nn j) (hq_lt j))
            (fun j n ↦ pow_nonneg (hq_nn j) n)
        refine Summable.of_norm_bounded (hsq.mul_left M') fun β ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ_pos.le _))]
        have hb := norm_polydiscPolyCoeff_le hR' (le_max_right M 0)
          (fun ζ hζ ↦ hM' ζ (Metric.mem_closedBall.2 (by
            rw [dist_zero_right, pi_norm_le_iff_of_nonneg hrMax_nn]
            intro j; exact (hζ j).trans (Finset.le_sup' R' (Finset.mem_univ j))))) β
        calc ‖polydiscPolyCoeff d R' F β‖ * ∏ j : Fin d, ρ ^ (β j)
            ≤ (M' / ∏ j : Fin d, (R' j) ^ (β j)) * ∏ j : Fin d, ρ ^ (β j) :=
              mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ_pos.le _)
          _ = M' * ∏ j : Fin d, (q j) ^ (β j) := by
              rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Finset.prod_inv_distrib,
                ← Finset.prod_mul_distrib]
              congr 1
              exact Finset.prod_congr rfl fun j _ ↦ by
                simp only [q, div_eq_mul_inv, mul_pow, ← inv_pow]
      let Xρ := (i : Fin d) → Metric.sphere (0 : ℂ) |ρ|
      let fTerm : (Fin d → ℕ) → C(Xρ, ℂ) := fun β ↦
        ⟨fun ζ ↦ ((∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹) *
          (polydiscPolyCoeff d R' F β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j)),
          ((TauCeti.continuous_inv_prod_sub_pow (c := 0) (R := fun _ ↦ ρ)
            (fun _ ↦ hρ_pos.ne') α).congr fun _ ↦ by simp).mul (by fun_prop)⟩
      let K : ℝ := (∏ j : Fin d, ρ ^ (α j + 1))⁻¹
      have hK : 0 ≤ K := inv_nonneg.2 (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ_pos.le _)
      have hsum_C : Summable fTerm := by
        refine Summable.of_norm_bounded (hc_sum.mul_left K) fun β ↦ ?_
        rw [ContinuousMap.norm_le _ (mul_nonneg hK (mul_nonneg (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ_pos.le _)))]
        intro ζ
        have hζ_norm : ∀ j : Fin d, ‖(ζ j : ℂ)‖ = ρ := fun j ↦
          (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos hρ_pos)
        simp only [fTerm, ContinuousMap.coe_mk, norm_mul, norm_inv, norm_prod]
        simp_rw [norm_pow, hζ_norm]; rfl
      let G : C(Xρ, ℂ) := ⟨fun ζ ↦ (∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹ *
          (∑' β : Fin d → ℕ, polydiscPolyCoeff d R' F β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j)),
        ((TauCeti.continuous_inv_prod_sub_pow (c := 0) (R := fun _ ↦ ρ)
          (fun _ ↦ hρ_pos.ne') α).congr fun _ ↦ by simp).mul
          (continuous_tsum (fun β ↦ (by fun_prop : Continuous fun ζ : Xρ ↦
            polydiscPolyCoeff d R' F β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j))) hc_sum fun β ζ ↦ by
              have hζ_norm : ∀ j : Fin d, ‖(ζ j : ℂ)‖ = ρ := fun j ↦
                (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos hρ_pos)
              simp only [norm_mul, norm_prod]; simp_rw [norm_pow, hζ_norm]; exact le_rfl)⟩
      have hG_eq : (∑' β : Fin d → ℕ, fTerm β) = G := by
        ext ζ
        have hev := ((ContinuousMap.evalCLM ℂ ζ).hasSum hsum_C.hasSum).tsum_eq
        have hpt : Summable fun β : Fin d → ℕ ↦
            polydiscPolyCoeff d R' F β * ∏ j : Fin d, ((ζ j : ℂ)) ^ (β j) := by
          refine Summable.of_norm_bounded hc_sum fun β ↦ ?_
          have hζ_norm : ∀ j : Fin d, ‖(ζ j : ℂ)‖ = ρ := fun j ↦
            (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos hρ_pos)
          simp only [norm_mul, norm_prod]; simp_rw [norm_pow, hζ_norm]; exact le_rfl
        exact hev.symm.trans ((hpt.hasSum.mul_left
          (∏ j : Fin d, ((ζ j : ℂ)) ^ (α j + 1))⁻¹).tsum_eq)
      have hint_sum := (TauCeti.torusIntegralCLM (E := ℂ) (0 : Fin d → ℂ) (fun _ ↦ ρ)).hasSum
        hsum_C.hasSum
      rw [hG_eq] at hint_sum
      rw [TauCeti.torusIntegralCLM_eq_torusIntegral (0 : Fin d → ℂ) (fun _ ↦ ρ) G
        (fun ζ ↦ (∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * F ζ) (fun ζ ↦ by
          simp only [G, ContinuousMap.coe_mk]
          congr 1
          refine (hasSum_polydiscPolyCoeff hF hR' fun j ↦ ?_).tsum_eq
          have hj : ‖(ζ j : ℂ)‖ = ρ :=
            (mem_sphere_zero_iff_norm.1 (ζ j).2).trans (abs_of_pos hρ_pos)
          rw [hj]; exact hρ' j)] at hint_sum
      have hterm_int : ∀ β : Fin d → ℕ,
          TauCeti.torusIntegralCLM (E := ℂ) (0 : Fin d → ℂ) (fun _ ↦ ρ) (fTerm β) =
            if α = β then polydiscPolyCoeff d R' F α * (2 * Real.pi * Complex.I) ^ d else 0 :=
        fun β ↦ by
          rw [TauCeti.torusIntegralCLM_eq_torusIntegral (0 : Fin d → ℂ) (fun _ ↦ ρ) (fTerm β)
            (fun ζ ↦ polydiscPolyCoeff d R' F β *
              ((∏ j : Fin d, (ζ j) ^ (α j + 1))⁻¹ * (∏ j : Fin d, (ζ j) ^ (β j))))
            (fun ζ ↦ by simp only [fTerm, ContinuousMap.coe_mk]; ring),
            torusIntegral_const_mul, torusIntegral_prod_pow_mul_inv_pow (fun _ ↦ hρ_pos) α β]
          split_ifs with h
          · subst h; ring
          · simp
      have hint_sum' := hint_sum.congr_fun fun β ↦ (hterm_int β).symm
      have hsingle : (∑' β : Fin d → ℕ,
          if α = β then polydiscPolyCoeff d R' F α * (2 * Real.pi * Complex.I) ^ d else 0) =
          polydiscPolyCoeff d R' F α * (2 * Real.pi * Complex.I) ^ d :=
        (tsum_eq_single α fun β hβ ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hβ).trans
          (ite_eq_left_iff.2 fun h ↦ absurd rfl h)
      rw [polydiscTaylorCoeff_def, ← hint_sum'.tsum_eq, hsingle,
        mul_comm (polydiscPolyCoeff d R' F α), inv_mul_cancel_left₀ (two_pi_I_pow_ne_zero d)]
    exact (hcoeff_eq R hR hρ_ltR).trans
      (hcoeff_eq (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ hρ_lt1)).symm

theorem polydiscTaylorCoeff_eq_one {d : ℕ} {F : (Fin d → ℂ) → ℂ} (hF : Differentiable ℂ F)
    {r : ℝ} (hr : 0 < r) (α : Fin d → ℕ) :
    polydiscTaylorCoeff d r F α = polydiscTaylorCoeff d 1 F α :=
  polydiscPolyCoeff_eq_taylorCoeff hF (fun _ ↦ hr) α

/-- Global Taylor power series expansion of an entire function `F : (Fin d → ℂ) → ℂ`. -/
theorem hasSum_polydiscTaylorCoeff {d : ℕ} {F : (Fin d → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (z : Fin d → ℂ) :
    HasSum (fun α : Fin d → ℕ ↦ polydiscTaylorCoeff d 1 F α * ∏ j : Fin d, (z j) ^ (α j))
      (F z) := by
  let r : ℝ := ‖z‖ + 1
  have hr : 0 < r := by positivity
  have hz : ∀ j : Fin d, ‖z j‖ < r := fun j ↦ lt_of_le_of_lt (norm_le_pi_norm z j) (by simp [r])
  exact (hasSum_polydiscPolyCoeff hF (fun _ ↦ hr) hz).congr_fun fun α ↦ by
    rw [polydiscPolyCoeff_eq_taylorCoeff hF (fun _ ↦ hr) α]

/-! ### Bargmann image on $\mathcal{H}_\flat'(\mathbf{R}^d)$ (`\eqref{Eq:PilDistBarg}`) -/

/-- Injectivity of the Bargmann transform `bargmannTransformPilipovicDual d` on
$\mathcal{H}_\flat'(\mathbf{R}^d)$. -/
theorem injective_bargmannTransformPilipovicDual (d : ℕ) :
    Function.Injective (bargmannTransformPilipovicDual d) := by
  intro u v huv
  ext α
  have h1 := congrArg (fun F ↦ polydiscTaylorCoeff d 1 F α) huv
  simp only [polydiscTaylorCoeff_bargmannTransformPilipovicDual d _ zero_lt_one α] at h1
  have hsqrt0 : (Real.sqrt (multiFactorial α) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))).ne'
  exact div_left_inj₀ hsqrt0 |>.1 h1

/-- Surjectivity of `bargmannTransformPilipovicDual d` onto the space $A(\mathbf{C}^d)$ of
all entire functions (`\eqref{Eq:PilDistBarg}`). -/
theorem surjective_bargmannTransformPilipovicDual (d : ℕ) (F : (Fin d → ℂ) → ℂ)
    (hF : Differentiable ℂ F) :
    ∃ u : PilipovicFlatDual d, bargmannTransformPilipovicDual d u = F := by
  let c : (Fin d → ℕ) → ℂ := fun α ↦ polydiscTaylorCoeff d 1 F α * Real.sqrt (multiFactorial α)
  have hc_bdd : ∀ h : {t : ℝ // 0 < t},
      BddAbove (Set.range fun α : Fin d → ℕ ↦
        ‖c α‖ / (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α)) := by
    intro h
    let r : ℝ := 1 / h.1
    have hr : 0 < r := one_div_pos.2 h.2
    obtain ⟨M, hM⟩ := (ProperSpace.isCompact_closedBall (0 : Fin d → ℂ) r
      ).exists_bound_of_continuousOn hF.continuous.continuousOn
    let M' : ℝ := max M 0
    refine ⟨M', ?_⟩
    rintro _ ⟨α, rfl⟩
    dsimp only
    have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
    have hc_norm : ‖c α‖ / (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α) =
        ‖polydiscTaylorCoeff d r F α‖ / h.1 ^ multiAbs α := by
      rw [polydiscTaylorCoeff_eq_one hF hr α]
      simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
      field_simp [hsqrt_pos.ne', pow_ne_zero (multiAbs α) h.2.ne']
    rw [hc_norm]
    have hb := norm_polydiscTaylorCoeff_le hr (le_max_right M 0)
      (fun ζ hζ ↦ (hM ζ hζ).trans (le_max_left M 0)) α
    calc ‖polydiscTaylorCoeff d r F α‖ / h.1 ^ multiAbs α
        ≤ (M' / r ^ multiAbs α) / h.1 ^ multiAbs α :=
          div_le_div_of_nonneg_right hb (pow_nonneg h.2.le _)
      _ = M' := by
          simp only [r, one_div, inv_pow, div_inv_eq_mul]
          field_simp [pow_ne_zero (multiAbs α) h.2.ne']
  refine ⟨⟨c, fun h hh ↦ hc_bdd ⟨h, hh⟩⟩, ?_⟩
  ext z
  rw [bargmannTransformPilipovicDual_eq_tsum]
  have hsqrt_ne : ∀ α : Fin d → ℕ, (Real.sqrt (multiFactorial α) : ℂ) ≠ 0 := fun α ↦
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))).ne'
  exact ((hasSum_polydiscTaylorCoeff hF z).congr_fun fun α ↦ by
    simp only [c]
    field_simp [hsqrt_ne α]).tsum_eq

/-- The Fréchet space $\mathcal{A}_\flat'(\mathbf{C}^d) = A(\mathbf{C}^d)$ of entire functions on
`Fin d → ℂ`, equipped with the locally uniform topology generated by supremum seminorms over
closed balls `Metric.closedBall 0 r` for `r > 0` (`\eqref{Eq:PilDistBarg}`). -/
@[ext]
structure BargmannEntireSpace (d : ℕ) where
  /-- The underlying entire function `(Fin d → ℂ) → ℂ`. -/
  toFun : (Fin d → ℂ) → ℂ
  /-- Entirety of `toFun`. -/
  differentiable' : Differentiable ℂ toFun

instance (d : ℕ) : CoeFun (BargmannEntireSpace d) (fun _ ↦ (Fin d → ℂ) → ℂ) where
  coe F := F.toFun

instance (d : ℕ) : AddCommGroup (BargmannEntireSpace d) where
  zero := ⟨0, differentiable_const 0⟩
  add F G := ⟨F.toFun + G.toFun, F.differentiable'.add G.differentiable'⟩
  neg F := ⟨-F.toFun, F.differentiable'.neg⟩
  sub F G := ⟨F.toFun - G.toFun, F.differentiable'.sub G.differentiable'⟩
  nsmul n F := ⟨n • F.toFun,
    by convert (differentiable_const (n : ℂ)).mul F.differentiable' using 1; ext x; simp⟩
  zsmul n F := ⟨n • F.toFun,
    by convert (differentiable_const (n : ℂ)).mul F.differentiable' using 1; ext x; simp⟩
  nsmul_zero _ := BargmannEntireSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := BargmannEntireSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := BargmannEntireSpace.ext (zero_zsmul _)
  zsmul_succ' n F := BargmannEntireSpace.ext (funext fun _ ↦ SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n F := BargmannEntireSpace.ext (funext fun _ ↦ SubNegMonoid.zsmul_neg' n _)
  add_assoc _ _ _ := BargmannEntireSpace.ext (add_assoc _ _ _)
  zero_add _ := BargmannEntireSpace.ext (zero_add _)
  add_zero _ := BargmannEntireSpace.ext (add_zero _)
  neg_add_cancel _ := BargmannEntireSpace.ext (neg_add_cancel _)
  add_comm _ _ := BargmannEntireSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BargmannEntireSpace.ext (sub_eq_add_neg _ _)

instance (d : ℕ) : Module ℂ (BargmannEntireSpace d) where
  smul c F := ⟨c • F.toFun, F.differentiable'.const_smul c⟩
  one_smul _ := BargmannEntireSpace.ext (one_smul _ _)
  mul_smul _ _ _ := BargmannEntireSpace.ext (mul_smul _ _ _)
  smul_zero _ := BargmannEntireSpace.ext (smul_zero _)
  zero_smul _ := BargmannEntireSpace.ext (zero_smul ℂ _)
  smul_add c F G := BargmannEntireSpace.ext (smul_add c F.toFun G.toFun)
  add_smul _ _ _ := BargmannEntireSpace.ext (add_smul _ _ _)

private theorem bddAbove_image_closedBall {d : ℕ} (r : {t : ℝ // 0 < t})
    (F : BargmannEntireSpace d) :
    BddAbove ((fun z ↦ ‖F.toFun z‖) '' Metric.closedBall (0 : Fin d → ℂ) r.1) :=
  ((ProperSpace.isCompact_closedBall (0 : Fin d → ℂ) r.1).image
    F.differentiable'.continuous.norm).bddAbove

/-- Supremum seminorm `‖F‖_{B_r(0)}` on `BargmannEntireSpace d` for `r > 0`
(`\eqref{Eq:PilDistBarg}`). -/
def entireSupSeminorm (d : ℕ) (r : {t : ℝ // 0 < t}) : Seminorm ℂ (BargmannEntireSpace d) where
  toFun F := sSup ((fun z ↦ ‖F.toFun z‖) '' Metric.closedBall (0 : Fin d → ℂ) r.1)
  map_zero' := by
    have himg : ((fun z ↦ ‖(0 : BargmannEntireSpace d).toFun z‖) ''
        Metric.closedBall (0 : Fin d → ℂ) r.1) = {(0 : ℝ)} := by
      ext x; simp only [mem_image, mem_singleton_iff]; constructor
      · rintro ⟨_, _, rfl⟩; exact norm_zero
      · rintro rfl; exact ⟨0, Metric.mem_closedBall_self r.2.le, norm_zero⟩
    exact (congrArg sSup himg).trans (csSup_singleton 0)
  add_le' F G := by
    have hne : ((fun z ↦ ‖(F + G).toFun z‖) '' Metric.closedBall (0 : Fin d → ℂ) r.1).Nonempty :=
      ⟨_, ⟨0, Metric.mem_closedBall_self r.2.le, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_add_le (F.toFun z) (G.toFun z)).trans (add_le_add
      (le_csSup (bddAbove_image_closedBall r F) ⟨z, hz, rfl⟩)
      (le_csSup (bddAbove_image_closedBall r G) ⟨z, hz, rfl⟩))
  neg' F := by
    congr 1; ext x
    simp only [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (norm_neg (F.toFun z)).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, norm_neg (F.toFun z)⟩
  smul' c F := by
    by_cases hc : c = 0
    · subst hc
      have himg : ((fun z ↦ ‖((0 : ℂ) • F).toFun z‖) ''
          Metric.closedBall (0 : Fin d → ℂ) r.1) = {(0 : ℝ)} := by
        ext x; simp only [mem_image, mem_singleton_iff]; constructor
        · rintro ⟨z, _, rfl⟩
          change ‖(0 : ℂ) * F.toFun z‖ = 0
          rw [zero_mul, norm_zero]
        · rintro rfl
          refine ⟨0, Metric.mem_closedBall_self r.2.le, ?_⟩
          change ‖(0 : ℂ) * F.toFun 0‖ = 0
          rw [zero_mul, norm_zero]
      rw [congrArg sSup himg, csSup_singleton, norm_zero, zero_mul]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
      have hne : ((fun z ↦ ‖(c • F).toFun z‖) '' Metric.closedBall (0 : Fin d → ℂ) r.1).Nonempty :=
        ⟨_, ⟨0, Metric.mem_closedBall_self r.2.le, rfl⟩⟩
      refine le_antisymm (csSup_le hne ?_) ?_
      · rintro _ ⟨z, hz, rfl⟩
        change ‖c * F.toFun z‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_image_closedBall r F) ⟨z, hz, rfl⟩) hcpos.le
      · rw [← le_div_iff₀' hcpos]
        have hneF : ((fun z ↦ ‖F.toFun z‖) '' Metric.closedBall (0 : Fin d → ℂ) r.1).Nonempty :=
          ⟨_, ⟨0, Metric.mem_closedBall_self r.2.le, rfl⟩⟩
        refine csSup_le hneF ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [le_div_iff₀' hcpos, ← norm_mul]
        exact le_csSup (bddAbove_image_closedBall r (c • F)) ⟨z, hz, rfl⟩

instance (d : ℕ) : TopologicalSpace (BargmannEntireSpace d) :=
  (SeminormFamily.moduleFilterBasis (entireSupSeminorm d)).topology

theorem withSeminorms_bargmannEntireSpace (d : ℕ) :
    WithSeminorms (entireSupSeminorm d) := ⟨rfl⟩

instance (d : ℕ) : IsTopologicalAddGroup (BargmannEntireSpace d) :=
  (withSeminorms_bargmannEntireSpace d).isTopologicalAddGroup

instance (d : ℕ) : ContinuousSMul ℂ (BargmannEntireSpace d) :=
  (withSeminorms_bargmannEntireSpace d).continuousSMul

theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- The Bargmann transform as a topological isomorphism (continuous linear equivalence)
$\mathfrak{V}_d : \mathcal{H}_\flat'(\mathbf{R}^d) \xrightarrow{\sim}
\mathcal{A}_\flat'(\mathbf{C}^d) = A(\mathbf{C}^d)$ (`\eqref{Eq:PilDistBarg}`). -/
def bargmannTransformPilipovicDualCLE (d : ℕ) :
    PilipovicFlatDual d ≃L[ℂ] BargmannEntireSpace d :=
  let toLM : PilipovicFlatDual d →ₗ[ℂ] BargmannEntireSpace d :=
    { toFun := fun u ↦ ⟨bargmannTransformPilipovicDual d u,
        differentiable_bargmannTransformPilipovicDual d u⟩
      map_add' := fun u v ↦
        BargmannEntireSpace.ext (funext fun z ↦ bargmannTransformPilipovicDual_add d u v z)
      map_smul' := fun c u ↦
        BargmannEntireSpace.ext (funext fun z ↦ bargmannTransformPilipovicDual_smul d c u z) }
  let invLM : BargmannEntireSpace d →ₗ[ℂ] PilipovicFlatDual d :=
    { toFun := fun F ↦ Classical.choose (surjective_bargmannTransformPilipovicDual d F.toFun
        F.differentiable')
      map_add' := fun F G ↦ injective_bargmannTransformPilipovicDual d (by
        have hF := Classical.choose_spec (surjective_bargmannTransformPilipovicDual d F.toFun
          F.differentiable')
        have hG := Classical.choose_spec (surjective_bargmannTransformPilipovicDual d G.toFun
          G.differentiable')
        have hFG := Classical.choose_spec (surjective_bargmannTransformPilipovicDual d
          (F + G).toFun (F + G).differentiable')
        rw [hFG]
        ext z
        change F.toFun z + G.toFun z = bargmannTransformPilipovicDual d _ z
        rw [bargmannTransformPilipovicDual_add, hF, hG])
      map_smul' := fun c F ↦ injective_bargmannTransformPilipovicDual d (by
        have hF := Classical.choose_spec (surjective_bargmannTransformPilipovicDual d F.toFun
          F.differentiable')
        have hcF := Classical.choose_spec (surjective_bargmannTransformPilipovicDual d
          (c • F).toFun (c • F).differentiable')
        rw [hcF]
        ext z
        change (RingHom.id ℂ) c • F.toFun z = bargmannTransformPilipovicDual d _ z
        simp only [RingHom.id_apply, smul_eq_mul, bargmannTransformPilipovicDual_smul, hF]) }
  have hleft : ∀ u : PilipovicFlatDual d, invLM (toLM u) = u := fun u ↦
    injective_bargmannTransformPilipovicDual d
      (Classical.choose_spec (surjective_bargmannTransformPilipovicDual d (toLM u).toFun
        (toLM u).differentiable'))
  have hright : ∀ F : BargmannEntireSpace d, toLM (invLM F) = F := fun F ↦
    BargmannEntireSpace.ext (Classical.choose_spec
      (surjective_bargmannTransformPilipovicDual d F.toFun F.differentiable'))
  have hcont_to : Continuous toLM := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms_pilipovicDual d)
      (withSeminorms_bargmannEntireSpace d) toLM fun r ↦ ?_
    let h : {t : ℝ // 0 < t} := ⟨1 / (2 * r.1), div_pos zero_lt_one (mul_pos zero_lt_two r.2)⟩
    let C : ℝ≥0 := ⟨∑' α : Fin d → ℕ, (1 / 2 : ℝ) ^ multiAbs α,
      tsum_nonneg fun α ↦ pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _⟩
    refine ⟨{h}, C, fun u ↦ ?_⟩
    simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul]
    have hne : ((fun z ↦ ‖(toLM u).toFun z‖) '' Metric.closedBall (0 : Fin d → ℂ) r.1).Nonempty :=
      ⟨_, ⟨0, Metric.mem_closedBall_self r.2.le, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨z, hz, rfl⟩
    change ‖bargmannTransformPilipovicDual d u z‖ ≤ _
    rw [bargmannTransformPilipovicDual_eq_tsum]
    have hterm : ∀ α : Fin d → ℕ,
        ‖u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ ≤
          pilipovicDualSeminorm d h u * (1 / 2 : ℝ) ^ multiAbs α := fun α ↦ by
      have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, norm_prod]
      simp_rw [norm_pow]
      rw [div_le_iff₀ hsqrt_pos]
      have hz_prod : (∏ j : Fin d, ‖z j‖ ^ (α j)) ≤ r.1 ^ multiAbs α := by
        rw [multiAbs_def, ← Finset.prod_pow_eq_pow_sum]
        refine prod_le_prod_of_nonneg Finset.univ
          (fun j _ ↦ pow_nonneg (norm_nonneg (z j)) (α j)) fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg (z j)) ?_ (α j)
        have hz' := Metric.mem_closedBall.1 hz
        rw [dist_zero_right] at hz'
        exact (norm_le_pi_norm z j).trans hz'
      calc ‖u.coeff α‖ * (∏ j : Fin d, ‖z j‖ ^ (α j))
          ≤ (pilipovicDualSeminorm d h u * (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α)) *
              r.1 ^ multiAbs α :=
            mul_le_mul (norm_coeff_le_pilipovicDualSeminorm h u α) hz_prod
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (apply_nonneg _ _)
                (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg h.2.le _)))
        _ = pilipovicDualSeminorm d h u * (h.1 * r.1) ^ multiAbs α *
              Real.sqrt (multiFactorial α) := by rw [mul_pow]; ring
        _ = pilipovicDualSeminorm d h u * (1 / 2 : ℝ) ^ multiAbs α *
              Real.sqrt (multiFactorial α) := by
            have hhr : h.1 * r.1 = 1 / 2 := by simp only [h]; field_simp [r.2.ne']
            rw [hhr]
    have hsum_maj : Summable fun α : Fin d → ℕ ↦
        pilipovicDualSeminorm d h u * (1 / 2 : ℝ) ^ multiAbs α :=
      (summable_half_pow_multiAbs d).mul_left _
    have hsum_norm : Summable fun α : Fin d → ℕ ↦
        ‖u.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ :=
      hsum_maj.of_norm_bounded fun α ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm α
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm hsum_maj).trans_eq (tsum_mul_left.trans (mul_comm _ _)))
  have hcont_inv : Continuous invLM := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms_bargmannEntireSpace d)
      (withSeminorms_pilipovicDual d) invLM fun h ↦ ?_
    let r : {t : ℝ // 0 < t} := ⟨1 / h.1, one_div_pos.2 h.2⟩
    refine ⟨{r}, 1, fun F ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul]
    refine ciSup_le fun α ↦ ?_
    have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
    have hcoeff : (invLM F).coeff α =
        polydiscTaylorCoeff d r.1 F.toFun α * Real.sqrt (multiFactorial α) := by
      have hF_eq : bargmannTransformPilipovicDual d (invLM F) = F.toFun :=
        congrArg BargmannEntireSpace.toFun (hright F)
      have h1 := congrArg (fun G ↦ polydiscTaylorCoeff d r.1 G α) hF_eq
      rw [polydiscTaylorCoeff_bargmannTransformPilipovicDual d (invLM F) r.2 α] at h1
      have hsqrt0 : (Real.sqrt (multiFactorial α) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 hsqrt_pos.ne'
      exact (div_eq_iff hsqrt0).1 h1
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      mul_div_assoc, div_mul_eq_div_div, div_self hsqrt_pos.ne', one_div]
    have hb := norm_polydiscTaylorCoeff_le r.2 (apply_nonneg (entireSupSeminorm d r) F)
      (fun ζ hζ ↦ le_csSup (bddAbove_image_closedBall r F) ⟨ζ, hζ, rfl⟩) α
    calc ‖polydiscTaylorCoeff d r.1 F.toFun α‖ * (h.1 ^ multiAbs α)⁻¹
        ≤ (entireSupSeminorm d r F / r.1 ^ multiAbs α) * (h.1 ^ multiAbs α)⁻¹ :=
          mul_le_mul_of_nonneg_right hb (inv_nonneg.2 (pow_nonneg h.2.le _))
      _ = entireSupSeminorm d r F := by
          simp only [r, one_div, inv_pow, div_inv_eq_mul]
          exact mul_inv_cancel_right₀ (pow_ne_zero _ h.2.ne') _
  { toLinearEquiv :=
      { toFun := toLM
        invFun := invLM
        left_inv := hleft
        right_inv := hright
        map_add' := toLM.map_add'
        map_smul' := toLM.map_smul' }
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

/-! ### Bargmann image on $\Sigma_1'(\mathbf{R}^d)$ (`\eqref{Eq:GeShDistBarg}`) -/

/-- Membership in the Bargmann–Gel'fand–Shilov space $\mathcal{A}_{0,1}'(\mathbf{C}^d)$
(`\eqref{Eq:GeShDistBarg}`): entire functions `F : (Fin d → ℂ) → ℂ` satisfying
`‖F z‖ ≤ C * exp((1/2) * ∑ j, ‖z j‖^2 + r * ∑ j, ‖z j‖)` for some `C, r > 0`. -/
def IsInBargmannSigmaOneDual (d : ℕ) (F : (Fin d → ℂ) → ℂ) : Prop :=
  Differentiable ℂ F ∧
    ∃ C > 0, ∃ r > 0, ∀ z : Fin d → ℂ,
      ‖F z‖ ≤ C * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r * ∑ j : Fin d, ‖z j‖)

private theorem exp_one_le_one_add_inv_pow (n : ℕ) (hn : 1 ≤ n) :
    Real.exp 1 ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hy_pos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hy_pos
  have h1 : 1 - (1 + 1 / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp [hn_pos.ne']; ring
  rw [h1] at hlog
  have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (n : ℝ)) := by
    push_cast
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    rwa [mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0)] at this
  rw [← Real.log_pow] at h2
  calc Real.exp 1 ≤ Real.exp (Real.log ((1 + 1 / (n : ℝ)) ^ (n + 1))) := Real.exp_le_exp.2 h2
    _ = (1 + 1 / (n : ℝ)) ^ (n + 1) := Real.exp_log (pow_pos hy_pos _)

private theorem natFactorial_le_succ_mul_div_exp_pow :
    ∀ k : ℕ, (k.factorial : ℝ) ≤ (k + 1 : ℝ) * (((k + 1 : ℝ) / Real.exp 1) ^ k)
  | 0 => by simp
  | k + 1 => by
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have ih := natFactorial_le_succ_mul_div_exp_pow k
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    have hstep : Real.exp 1 * ((k + 1 : ℝ) ^ (k + 2)) ≤ ((k + 2 : ℝ) ^ (k + 2)) := by
      have he := exp_one_le_one_add_inv_pow (k + 1) (by omega)
      have h1 : 1 + 1 / ((k + 1 : ℕ) : ℝ) = (k + 2 : ℝ) / (k + 1 : ℝ) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      rw [h1, div_pow] at he
      have := mul_le_mul_of_nonneg_right he (pow_nonneg hk1_pos.le (k + 2))
      rwa [div_mul_cancel₀ _ (pow_ne_zero (k + 2) hk1_pos.ne')] at this
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = ((k : ℝ) + 1) ^ (k + 2) / (Real.exp 1) ^ k := by
          rw [div_pow]; ring
      _ = (Real.exp 1 * ((k : ℝ) + 1) ^ (k + 2)) / (Real.exp 1) ^ (k + 1) := by
          rw [pow_succ]; field_simp [hexp_pos.ne']; ring
      _ ≤ ((k : ℝ) + 2) ^ (k + 2) / (Real.exp 1) ^ (k + 1) :=
          div_le_div_of_nonneg_right hstep (pow_nonneg hexp_pos.le _)
      _ = ((k : ℝ) + 1 + 1) * (((k : ℝ) + 1 + 1) / Real.exp 1) ^ (k + 1) := by
          rw [div_pow]; ring

theorem one_add_sum_le_prod_one_add {d : ℕ} (a : Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) :
    1 + ∑ j : Fin d, a j ≤ ∏ j : Fin d, (1 + a j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have ha0 : 0 ≤ a 0 := ha 0
    have hsum_nn : 0 ≤ ∑ j : Fin d, a j.succ := Finset.sum_nonneg fun j _ ↦ ha j.succ
    have htail := ih (fun j ↦ a j.succ) (fun j ↦ ha j.succ)
    have hprod_nn : 0 ≤ ∏ j : Fin d, (1 + a j.succ) :=
      Finset.prod_nonneg fun j _ ↦ by linarith [ha j.succ]
    nlinarith

theorem summable_prod_inv_one_add_sq (d : ℕ) :
    Summable fun α : Fin d → ℕ ↦ ∏ j : Fin d, ((1 + (α j : ℝ)) ^ 2)⁻¹ := by
  have h1d : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    refine summable_of_sum_range_le (c := (2 : ℝ)) (fun _ ↦ by positivity) fun N ↦ ?_
    have hterm : ∀ i : ℕ, ((1 + (i : ℝ)) ^ 2)⁻¹ ≤
        2 * (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) := fun i ↦ by
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hi2 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + 1 := by positivity
      have hdiff : 2 * (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) =
          2 / (((i : ℝ) + 1) * (((i + 1 : ℕ) : ℝ) + 1)) := by
        field_simp [hi1.ne', hi2.ne']; push_cast; ring
      rw [hdiff, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    calc ∑ i ∈ Finset.range N, ((1 + (i : ℝ)) ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range N, 2 * (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * ∑ i ∈ Finset.range N, (((i : ℝ) + 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + 1)⁻¹) := by
          rw [← Finset.mul_sum]
      _ = 2 * (((0 : ℝ) + 1)⁻¹ - ((N : ℝ) + 1)⁻¹) := by
          rw [Finset.sum_range_sub' (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) N]; simp
      _ ≤ 2 := by nlinarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
  exact summable_pi_of_summable_coord (fun (_ : Fin d) n ↦ ((1 + (n : ℝ)) ^ 2)⁻¹)
    (fun _ ↦ h1d) (fun _ _ ↦ by positivity)

theorem summable_inv_one_add_multiAbs_pow_two_mul (d : ℕ) :
    Summable fun α : Fin d → ℕ ↦ ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
  refine (summable_prod_inv_one_add_sq d).of_nonneg_of_le (fun _ ↦ by positivity) fun α ↦ ?_
  rw [Finset.prod_inv_distrib, ← one_div, ← one_div]
  have hprod_le : ∏ j : Fin d, (1 + (α j : ℝ)) ^ 2 ≤ (1 + (multiAbs α : ℝ)) ^ (2 * d) := by
    calc ∏ j : Fin d, (1 + (α j : ℝ)) ^ 2
        ≤ ∏ _j : Fin d, (1 + (multiAbs α : ℝ)) ^ 2 := by
          refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [multiAbs_def, Nat.cast_sum]
          linarith [Finset.single_le_sum
            (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i)) (Finset.mem_univ j)]
      _ = ((1 + (multiAbs α : ℝ)) ^ 2) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (1 + (multiAbs α : ℝ)) ^ (2 * d) := by rw [← pow_mul]
  exact one_div_le_one_div_of_le (Finset.prod_pos fun _ _ ↦ by positivity) hprod_le

private theorem sqrt_sum_le_sum_sqrt : ∀ (d : ℕ) (a : Fin d → ℝ), (∀ j, 0 ≤ a j) →
    Real.sqrt (∑ j : Fin d, a j) ≤ ∑ j : Fin d, Real.sqrt (a j)
  | 0, _, _ => by simp
  | d + 1, a, ha => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have ha0 : 0 ≤ a 0 := ha 0
    have hb0 : 0 ≤ ∑ j : Fin d, a j.succ := Finset.sum_nonneg fun j _ ↦ ha j.succ
    have h1 : Real.sqrt (a 0 + ∑ j : Fin d, a j.succ) ≤
        Real.sqrt (a 0) + Real.sqrt (∑ j : Fin d, a j.succ) := by
      suffices hsq : (Real.sqrt (a 0 + ∑ j : Fin d, a j.succ)) ^ 2 ≤
          (Real.sqrt (a 0) + Real.sqrt (∑ j : Fin d, a j.succ)) ^ 2 by
        nlinarith [Real.sqrt_nonneg (a 0 + ∑ j : Fin d, a j.succ),
          Real.sqrt_nonneg (a 0), Real.sqrt_nonneg (∑ j : Fin d, a j.succ)]
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
      nlinarith [Real.sqrt_nonneg (a 0), Real.sqrt_nonneg (∑ j : Fin d, a j.succ)]
    linarith [sqrt_sum_le_sum_sqrt d (fun j ↦ a j.succ) (fun j ↦ ha j.succ)]

theorem cauchy_radius_sqrt_coeff_bound {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (α : Fin d → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hFM : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ Real.sqrt ((α j : ℝ) + 1)) → ‖F ζ‖ ≤ M) :
    ‖polydiscTaylorCoeff d 1 F α * Real.sqrt (multiFactorial α)‖ ≤
      M * Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
        ∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1) := by
  let R : Fin d → ℝ := fun j ↦ Real.sqrt ((α j : ℝ) + 1)
  have hR : ∀ j, 0 < R j := fun j ↦ Real.sqrt_pos.2 (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  rw [← polydiscPolyCoeff_eq_taylorCoeff hF hR α, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_pos.le]
  have hb := norm_polydiscPolyCoeff_le hR hM hFM α
  have hfact_le : Real.sqrt (multiFactorial α) ≤
      (∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) *
        Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) * ∏ j : Fin d, (R j) ^ (α j) := by
    have hprod_pos : 0 < ∏ j : Fin d, (R j) ^ (α j) :=
      Finset.prod_pos fun j _ ↦ pow_pos (hR j) _
    have hrhs_nn : 0 ≤ (∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) *
        Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) * ∏ j : Fin d, (R j) ^ (α j) := by positivity
    suffices hsq : (Real.sqrt (multiFactorial α)) ^ 2 ≤
        ((∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) *
          Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) * ∏ j : Fin d, (R j) ^ (α j)) ^ 2 by
      nlinarith [Real.sqrt_nonneg (multiFactorial α)]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Real.exp_nat_mul, multiFactorial_def, Nat.cast_prod, multiAbs_def, Nat.cast_sum]
    have hsqR : ∀ j : Fin d, (R j) ^ 2 = (α j : ℝ) + 1 := fun j ↦ Real.sq_sqrt (by positivity)
    have hsqR_pow : ∀ j : Fin d, ((R j) ^ (α j)) ^ 2 = ((α j : ℝ) + 1) ^ (α j) := fun j ↦ by
      rw [← pow_mul, mul_comm (α j) 2, pow_mul, hsqR j]
    rw [Finset.prod_congr rfl fun j _ ↦ hsqR j, Finset.prod_congr rfl fun j _ ↦ hsqR_pow j]
    have hexp_eq : Real.exp (((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) * ∑ j : Fin d, (α j : ℝ))) =
        ∏ j : Fin d, ((Real.exp 1)⁻¹) ^ (α j) := by
      have h1 : ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) * ∑ j : Fin d, (α j : ℝ)) =
          ∑ j : Fin d, -(α j : ℝ) := by
        rw [Finset.sum_neg_distrib]; norm_num; ring
      rw [h1, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Real.exp_neg, ← mul_one (α j : ℝ), Real.exp_nat_mul, inv_pow]
    rw [hexp_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
    calc ((α j).factorial : ℝ)
        ≤ ((α j : ℝ) + 1) * ((((α j : ℝ) + 1) / Real.exp 1) ^ (α j)) :=
          natFactorial_le_succ_mul_div_exp_pow (α j)
      _ = ((α j : ℝ) + 1) * ((Real.exp 1)⁻¹) ^ (α j) * ((α j : ℝ) + 1) ^ (α j) := by
          rw [div_eq_mul_inv, mul_pow]; ring
  have hprod_pos : 0 < ∏ j : Fin d, (R j) ^ (α j) :=
    Finset.prod_pos fun j _ ↦ pow_pos (hR j) _
  calc ‖polydiscPolyCoeff d R F α‖ * Real.sqrt (multiFactorial α)
      ≤ (M / ∏ j : Fin d, (R j) ^ (α j)) *
          ((∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) *
            Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) * ∏ j : Fin d, (R j) ^ (α j)) :=
        mul_le_mul hb hfact_le (Real.sqrt_nonneg _) (by positivity)
    _ = M * Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
          ∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1) := by
        field_simp [hprod_pos.ne']

private theorem oneD_exp_sqrt_small_k {r₀ x Csq : ℝ} (hr₀ : 0 < r₀) (hx : 0 ≤ x)
    (hC_le : 40320 * (Real.exp (r₀ + 3)) ^ 8 *
      Real.exp (4 * r₀ ^ 2 * Real.exp (r₀ + 3) + 16 * r₀ + 8) ≤ Csq)
    {k : ℕ} (hk : (k : ℝ) ≤ (x + 2 * r₀) ^ 2 * (Real.exp (r₀ + 3)) ^ 2) :
    (1 + (k : ℝ)) ^ 4 * x ^ (k * 2) * Real.exp (2 * (r₀ * Real.sqrt k)) ≤
      Csq * Real.exp (x ^ 2 + 2 * (r₀ * Real.exp (r₀ + 3) + 4) * x) * (k.factorial : ℝ) := by
  set A : ℝ := Real.exp (r₀ + 3)
  set r₁ : ℝ := r₀ * A + 4
  have hA : 1 ≤ A := Real.one_le_exp (by linarith)
  have hA_nn : 0 ≤ A := Real.exp_nonneg _
  have hfact_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hsqrt_le : Real.sqrt k ≤ (x + 2 * r₀) * A := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (x + 2 * r₀) * A)]
    exact Real.sqrt_le_sqrt (hk.trans_eq (by ring))
  have h2r : 2 * (r₀ * Real.sqrt k) ≤ 2 * r₀ * A * x + 4 * r₀ ^ 2 * A := by nlinarith
  have hpow_le : x ^ (k * 2) ≤ Real.exp (x ^ 2) * (k.factorial : ℝ) := by
    rw [mul_comm, pow_mul]
    exact (div_le_iff₀ hfact_pos).1 (Real.pow_div_factorial_le_exp (x ^ 2) (sq_nonneg x) k)
  have hk_poly : (1 + (k : ℝ)) ^ 4 ≤ 40320 * A ^ 8 * Real.exp (8 * x + 16 * r₀ + 8) := by
    have h1 : 1 + (k : ℝ) ≤ A ^ 2 * (x + 2 * r₀ + 1) ^ 2 := by
      have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
      nlinarith [sq_nonneg (x + 2 * r₀)]
    have h2 : (1 + (k : ℝ)) ^ 4 ≤ A ^ 8 * (x + 2 * r₀ + 1) ^ 8 := by
      calc (1 + (k : ℝ)) ^ 4 ≤ (A ^ 2 * (x + 2 * r₀ + 1) ^ 2) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1 4
        _ = A ^ 8 * (x + 2 * r₀ + 1) ^ 8 := by ring
    have h8 : (x + 2 * r₀ + 1) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ Real.exp (x + 2 * r₀ + 1) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 8
    have h8' : (x + 2 * r₀ + 1) ^ 8 ≤ 40320 * Real.exp (x + 2 * r₀ + 1) := by
      have h40320 : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
      rw [h40320] at h8
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 40320)).1 h8]
    have hexp8 : Real.exp (x + 2 * r₀ + 1) ≤ Real.exp (8 * x + 16 * r₀ + 8) :=
      Real.exp_le_exp.2 (by linarith)
    calc (1 + (k : ℝ)) ^ 4 ≤ A ^ 8 * (x + 2 * r₀ + 1) ^ 8 := h2
      _ ≤ A ^ 8 * (40320 * Real.exp (x + 2 * r₀ + 1)) :=
            mul_le_mul_of_nonneg_left h8' (by positivity)
      _ ≤ 40320 * A ^ 8 * Real.exp (8 * x + 16 * r₀ + 8) := by nlinarith [pow_nonneg hA_nn 8]
  calc (1 + (k : ℝ)) ^ 4 * x ^ (k * 2) * Real.exp (2 * (r₀ * Real.sqrt k))
      ≤ (40320 * A ^ 8 * Real.exp (8 * x + 16 * r₀ + 8)) *
          (Real.exp (x ^ 2) * (k.factorial : ℝ)) *
          Real.exp (2 * r₀ * A * x + 4 * r₀ ^ 2 * A) := by
        refine mul_le_mul (mul_le_mul hk_poly hpow_le (pow_nonneg hx _) (by positivity))
          (Real.exp_le_exp.2 h2r) (Real.exp_nonneg _) (by positivity)
    _ = (40320 * A ^ 8 * Real.exp (4 * r₀ ^ 2 * A + 16 * r₀ + 8)) *
          Real.exp (x ^ 2 + 2 * r₁ * x) * (k.factorial : ℝ) := by
        have hexp_id : Real.exp (8 * x + 16 * r₀ + 8) * Real.exp (x ^ 2) *
            Real.exp (2 * r₀ * A * x + 4 * r₀ ^ 2 * A) =
            Real.exp (4 * r₀ ^ 2 * A + 16 * r₀ + 8) * Real.exp (x ^ 2 + 2 * r₁ * x) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          dsimp only [r₁]; ring_nf
        calc (40320 * A ^ 8 * Real.exp (8 * x + 16 * r₀ + 8)) *
                (Real.exp (x ^ 2) * (k.factorial : ℝ)) *
                Real.exp (2 * r₀ * A * x + 4 * r₀ ^ 2 * A)
            = 40320 * A ^ 8 * (Real.exp (8 * x + 16 * r₀ + 8) * Real.exp (x ^ 2) *
                Real.exp (2 * r₀ * A * x + 4 * r₀ ^ 2 * A)) * (k.factorial : ℝ) := by ring
          _ = _ := by rw [hexp_id]; ring
    _ ≤ Csq * Real.exp (x ^ 2 + 2 * r₁ * x) * (k.factorial : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (Real.exp_nonneg _)) hfact_pos.le

private theorem oneD_exp_sqrt_large_k {r₀ x Csq : ℝ} (hr₀ : 0 < r₀) (hx : 0 ≤ x)
    (hCsq1 : 1 ≤ Csq) {k : ℕ}
    (hk : (x + 2 * r₀) ^ 2 * (Real.exp (r₀ + 3)) ^ 2 < (k : ℝ)) :
    (1 + (k : ℝ)) ^ 4 * x ^ (k * 2) * Real.exp (2 * (r₀ * Real.sqrt k)) ≤
      Csq * Real.exp (x ^ 2 + 2 * (r₀ * Real.exp (r₀ + 3) + 4) * x) * (k.factorial : ℝ) := by
  have hfact_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hx2_le : x ^ 2 ≤ (k : ℝ) * Real.exp (-(2 * r₀ + 6)) := by
    have hx_le : x ^ 2 ≤ (x + 2 * r₀) ^ 2 := by nlinarith
    have hA2 : (Real.exp (r₀ + 3)) ^ 2 = Real.exp (2 * r₀ + 6) := by
      rw [← Real.exp_nat_mul]; norm_num; ring
    have h1 : x ^ 2 * Real.exp (2 * r₀ + 6) ≤ (k : ℝ) := by
      rw [← hA2]; nlinarith [sq_nonneg (Real.exp (r₀ + 3))]
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1
  have hpow_le : x ^ (k * 2) ≤
      Real.exp (k : ℝ) * Real.exp (-(2 * r₀ + 6) * (k : ℝ)) * (k.factorial : ℝ) := by
    rw [mul_comm, pow_mul]
    have hkpow : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) :=
      (div_le_iff₀ hfact_pos).1 (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k)
    calc (x ^ 2) ^ k ≤ ((k : ℝ) * Real.exp (-(2 * r₀ + 6))) ^ k :=
          pow_le_pow_left₀ (sq_nonneg x) hx2_le k
      _ = (k : ℝ) ^ k * Real.exp (-(2 * r₀ + 6) * (k : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ)]
      _ ≤ (Real.exp (k : ℝ) * (k.factorial : ℝ)) * Real.exp (-(2 * r₀ + 6) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hkpow (Real.exp_nonneg _)
      _ = Real.exp (k : ℝ) * Real.exp (-(2 * r₀ + 6) * (k : ℝ)) * (k.factorial : ℝ) := by ring
  have h1k : (1 + (k : ℝ)) ^ 4 ≤ Real.exp (4 * (k : ℝ)) := by
    have h1 := Real.add_one_le_exp (k : ℝ)
    have h2 : (1 + (k : ℝ)) ^ 4 ≤ (Real.exp (k : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h2
  have hsk : Real.sqrt k ≤ (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
      calc Real.sqrt k ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (k : ℝ) := Real.sqrt_sq (Nat.cast_nonneg k)
  have h2r : 2 * (r₀ * Real.sqrt k) ≤ 2 * r₀ * (k : ℝ) := by nlinarith
  have hexp_neg : Real.exp (4 * (k : ℝ)) * (Real.exp (k : ℝ) * Real.exp (-(2 * r₀ + 6) * (k : ℝ))) *
      Real.exp (2 * r₀ * (k : ℝ)) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hexp1 : 1 ≤ Real.exp (x ^ 2 + 2 * (r₀ * Real.exp (r₀ + 3) + 4) * x) :=
    Real.one_le_exp (by positivity)
  have hCexp1 : 1 ≤ Csq * Real.exp (x ^ 2 + 2 * (r₀ * Real.exp (r₀ + 3) + 4) * x) :=
    one_le_mul_of_one_le_of_one_le hCsq1 hexp1
  calc (1 + (k : ℝ)) ^ 4 * x ^ (k * 2) * Real.exp (2 * (r₀ * Real.sqrt k))
      ≤ Real.exp (4 * (k : ℝ)) *
          (Real.exp (k : ℝ) * Real.exp (-(2 * r₀ + 6) * (k : ℝ)) * (k.factorial : ℝ)) *
          Real.exp (2 * r₀ * (k : ℝ)) := by
        refine mul_le_mul (mul_le_mul h1k hpow_le (pow_nonneg hx _) (by positivity))
          (Real.exp_le_exp.2 h2r) (Real.exp_nonneg _) (by positivity)
    _ = (Real.exp (4 * (k : ℝ)) * (Real.exp (k : ℝ) * Real.exp (-(2 * r₀ + 6) * (k : ℝ))) *
          Real.exp (2 * r₀ * (k : ℝ))) * (k.factorial : ℝ) := by ring
    _ ≤ 1 * (k.factorial : ℝ) := mul_le_mul_of_nonneg_right hexp_neg hfact_pos.le
    _ ≤ Csq * Real.exp (x ^ 2 + 2 * (r₀ * Real.exp (r₀ + 3) + 4) * x) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hCexp1 hfact_pos.le

private theorem oneD_exp_sqrt_pointwise_bound {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C₁ > 0, ∃ r₁ > 0, ∀ (x : ℝ) (_ : 0 ≤ x) (k : ℕ),
      (1 + (k : ℝ)) ^ 2 * x ^ k * Real.exp (r₀ * Real.sqrt k) / Real.sqrt (k.factorial) ≤
        C₁ * Real.exp ((1 / 2 : ℝ) * x ^ 2 + r₁ * x) := by
  let A : ℝ := Real.exp (r₀ + 3)
  let r₁ : ℝ := r₀ * A + 4
  have hr₁ : 0 < r₁ := by positivity
  let Csq : ℝ := 40320 * A ^ 8 * Real.exp (4 * r₀ ^ 2 * A + 16 * r₀ + 8) + 1
  have hCsq1 : 1 ≤ Csq := by
    dsimp only [Csq]
    have hnn : 0 ≤ 40320 * A ^ 8 * Real.exp (4 * r₀ ^ 2 * A + 16 * r₀ + 8) := by positivity
    linarith
  have hCsq : 0 < Csq := by linarith
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.2 hCsq, r₁, hr₁, fun x hx k ↦ ?_⟩
  have hfact_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hsqrt_pos : 0 < Real.sqrt (k.factorial) := Real.sqrt_pos.2 hfact_pos
  rw [div_le_iff₀ hsqrt_pos]
  have hlhs_nn : 0 ≤ (1 + (k : ℝ)) ^ 2 * x ^ k * Real.exp (r₀ * Real.sqrt k) := by positivity
  have hrhs_nn : 0 ≤ Real.sqrt Csq * Real.exp ((1 / 2 : ℝ) * x ^ 2 + r₁ * x) *
      Real.sqrt (k.factorial) := by positivity
  suffices hsq : ((1 + (k : ℝ)) ^ 2 * x ^ k * Real.exp (r₀ * Real.sqrt k)) ^ 2 ≤
      (Real.sqrt Csq * Real.exp ((1 / 2 : ℝ) * x ^ 2 + r₁ * x) * Real.sqrt (k.factorial)) ^ 2 by
    nlinarith
  have hsq_lhs : ((1 + (k : ℝ)) ^ 2 * x ^ k * Real.exp (r₀ * Real.sqrt k)) ^ 2 =
      (1 + (k : ℝ)) ^ 4 * x ^ (k * 2) * Real.exp (2 * (r₀ * Real.sqrt k)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; norm_num
  have hsq_rhs : (Real.sqrt Csq * Real.exp ((1 / 2 : ℝ) * x ^ 2 + r₁ * x) *
      Real.sqrt (k.factorial)) ^ 2 =
      Csq * Real.exp (x ^ 2 + 2 * (r₀ * Real.exp (r₀ + 3) + 4) * x) * (k.factorial : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hCsq.le, ← Real.exp_nat_mul, Real.sq_sqrt hfact_pos.le]
    have hexp_eq : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * x ^ 2 + r₁ * x) =
        x ^ 2 + 2 * (r₀ * Real.exp (r₀ + 3) + 4) * x := by
      dsimp only [r₁, A]; norm_num; ring
    rw [hexp_eq]
  rw [hsq_lhs, hsq_rhs]
  rcases le_or_gt (k : ℝ) ((x + 2 * r₀) ^ 2 * (Real.exp (r₀ + 3)) ^ 2) with hk | hk
  · exact oneD_exp_sqrt_small_k hr₀ hx (by dsimp only [Csq, A]; linarith) hk
  · exact oneD_exp_sqrt_large_k hr₀ hx hCsq1 hk

/-- Bargmann image characterization `\eqref{Eq:GeShDistBarg}`: an entire function `F` lies in the
image of $\Sigma_1'(\mathbf{R}^d)$ under $\mathfrak{V}_d$ if and only if
`F ∈ 𝒜_{0,1}'(ℂᵈ)`. -/
theorem bargmannTransform_mem_sigmaOneDual_iff (d : ℕ) (F : (Fin d → ℂ) → ℂ) :
    (∃ v : GelfandShilovSigmaOneDual d,
        bargmannTransformPilipovicDual d (sigmaOneDualToPilipovicDual d v) = F) ↔
      IsInBargmannSigmaOneDual d F := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨differentiable_bargmannTransformPilipovicDual d _, ?_⟩
    obtain ⟨r₀, hr₀, M, hM⟩ := v.bdd'
    let M' : ℝ := max M 1
    have hM' : 0 < M' := by positivity
    obtain ⟨C₁, hC₁, r₁, hr₁, h1d⟩ := oneD_exp_sqrt_pointwise_bound hr₀
    let S₀ : ℝ := ∑' α : Fin d → ℕ, ∏ j : Fin d, ((1 + (α j : ℝ)) ^ 2)⁻¹
    have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
    refine ⟨M' * C₁ ^ d * (S₀ + 1), by positivity, r₁, hr₁, fun z ↦ ?_⟩
    rw [bargmannTransformPilipovicDual_eq_tsum]
    have hterm : ∀ α : Fin d → ℕ,
        ‖(sigmaOneDualToPilipovicDual d v).coeff α *
            (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ ≤
          (M' * C₁ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
            r₁ * ∑ j : Fin d, ‖z j‖)) * ∏ j : Fin d, ((1 + (α j : ℝ)) ^ 2)⁻¹ := by
      intro α
      have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
      rw [sigmaOneDualToPilipovicDual_coeff, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hsqrt_pos.le, norm_prod]
      simp_rw [norm_pow]
      rw [div_le_iff₀ hsqrt_pos]
      have hv_coeff : ‖v.coeff α‖ ≤ M' * Real.exp (r₀ * Real.sqrt (multiAbs α)) := by
        have h1 := (hM (Set.mem_range_self α)).trans (le_max_left M 1)
        rwa [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
      have hsqrt_sub : Real.sqrt (multiAbs α) ≤ ∑ j : Fin d, Real.sqrt (α j) := by
        rw [multiAbs_def, Nat.cast_sum]
        exact sqrt_sum_le_sum_sqrt d (fun j ↦ (α j : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
      have hexp_split : Real.exp (r₀ * Real.sqrt (multiAbs α)) ≤
          ∏ j : Fin d, Real.exp (r₀ * Real.sqrt (α j)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsqrt_sub hr₀.le)
      have hprod_le : (∏ j : Fin d, (1 + (α j : ℝ)) ^ 2) *
          ((∏ j : Fin d, ‖z j‖ ^ (α j)) * ∏ j : Fin d, Real.exp (r₀ * Real.sqrt (α j))) ≤
          (∏ j : Fin d, C₁ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2 + r₁ * ‖z j‖)) *
            Real.sqrt (multiFactorial α) := by
        rw [multiFactorial_def, Nat.cast_prod, Real.sqrt_prod _ (fun _ _ ↦ Nat.cast_nonneg _)]
        calc (∏ j : Fin d, (1 + (α j : ℝ)) ^ 2) *
              ((∏ j : Fin d, ‖z j‖ ^ (α j)) * ∏ j : Fin d, Real.exp (r₀ * Real.sqrt (α j)))
            = ∏ j : Fin d, ((1 + (α j : ℝ)) ^ 2 * ‖z j‖ ^ (α j) *
                Real.exp (r₀ * Real.sqrt (α j))) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦ by ring
          _ ≤ ∏ j : Fin d, (C₁ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2 + r₁ * ‖z j‖) *
                Real.sqrt ((α j).factorial)) := by
              refine prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ by positivity) fun j _ ↦ ?_
              have h1j := h1d ‖z j‖ (norm_nonneg _) (α j)
              rwa [div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos (α j))))] at h1j
          _ = (∏ j : Fin d, C₁ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2 + r₁ * ‖z j‖)) *
                ∏ j : Fin d, Real.sqrt ((α j).factorial) := Finset.prod_mul_distrib
      have hprod_rhs : (∏ j : Fin d, C₁ * Real.exp ((1 / 2 : ℝ) * ‖z j‖ ^ 2 + r₁ * ‖z j‖)) =
          C₁ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r₁ * ∑ j : Fin d, ‖z j‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hprod_rhs] at hprod_le
      have hprod2_pos : (0 : ℝ) < ∏ j : Fin d, (1 + (α j : ℝ)) ^ 2 :=
        Finset.prod_pos fun _ _ ↦ by positivity
      calc ‖v.coeff α‖ * (∏ j : Fin d, ‖z j‖ ^ (α j))
          ≤ (M' * Real.exp (r₀ * Real.sqrt (multiAbs α))) *
              (∏ j : Fin d, ‖z j‖ ^ (α j)) :=
            mul_le_mul_of_nonneg_right hv_coeff (Finset.prod_nonneg fun _ _ ↦ by positivity)
        _ = M' * (Real.exp (r₀ * Real.sqrt (multiAbs α)) * ∏ j : Fin d, ‖z j‖ ^ (α j)) := by ring
        _ ≤ M' * ((∏ j : Fin d, Real.exp (r₀ * Real.sqrt (α j))) *
              ∏ j : Fin d, ‖z j‖ ^ (α j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_split
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)) hM'.le
        _ = M' * ((∏ j : Fin d, ‖z j‖ ^ (α j)) *
              ∏ j : Fin d, Real.exp (r₀ * Real.sqrt (α j))) := by ring
        _ ≤ M' * ((C₁ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
              r₁ * ∑ j : Fin d, ‖z j‖) * Real.sqrt (multiFactorial α)) /
              ∏ j : Fin d, (1 + (α j : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hM'.le
            rw [le_div_iff₀ hprod2_pos, mul_comm]
            exact hprod_le
        _ = (M' * C₁ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
              r₁ * ∑ j : Fin d, ‖z j‖)) * (∏ j : Fin d, ((1 + (α j : ℝ)) ^ 2)⁻¹) *
              Real.sqrt (multiFactorial α) := by
            rw [Finset.prod_inv_distrib]; ring
    let B : ℝ := M' * C₁ ^ d * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
      r₁ * ∑ j : Fin d, ‖z j‖)
    have hB : 0 ≤ B := by positivity
    have hsum_maj : Summable fun α : Fin d → ℕ ↦
        B * ∏ j : Fin d, ((1 + (α j : ℝ)) ^ 2)⁻¹ :=
      (summable_prod_inv_one_add_sq d).mul_left B
    have hsum_norm : Summable fun α : Fin d → ℕ ↦
        ‖(sigmaOneDualToPilipovicDual d v).coeff α *
          (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ :=
      hsum_maj.of_norm_bounded fun α ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm α
    calc ‖∑' α : Fin d → ℕ, (sigmaOneDualToPilipovicDual d v).coeff α *
            (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖
        ≤ ∑' α : Fin d → ℕ, ‖(sigmaOneDualToPilipovicDual d v).coeff α *
            (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' α : Fin d → ℕ, B * ∏ j : Fin d, ((1 + (α j : ℝ)) ^ 2)⁻¹ :=
          hsum_norm.tsum_le_tsum hterm hsum_maj
      _ = B * S₀ := tsum_mul_left
      _ ≤ M' * C₁ ^ d * (S₀ + 1) * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
            r₁ * ∑ j : Fin d, ‖z j‖) := by
          dsimp only [B]
          nlinarith [Real.exp_pos ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
            r₁ * ∑ j : Fin d, ‖z j‖)]
  · rintro ⟨hF, C, hC, r, hr, hFbound⟩
    obtain ⟨u, hu⟩ := surjective_bargmannTransformPilipovicDual d F hF
    let r' : ℝ := r * d + 1
    have hr' : 0 < r' := by positivity
    obtain ⟨Cd, _, hCd⟩ := exists_one_add_pow_le_exp_sqrt d 1 zero_lt_one
    let M₀ : ℝ := C * Real.exp ((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)) * Cd
    have hM₀ : 0 ≤ M₀ := by positivity
    have hcoeff_bound : ∀ α : Fin d → ℕ,
        ‖u.coeff α‖ * Real.exp (-r' * Real.sqrt (multiAbs α)) ≤ M₀ := by
      intro α
      have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
      have hu_coeff : u.coeff α =
          polydiscTaylorCoeff d 1 F α * Real.sqrt (multiFactorial α) := by
        have h1 := congrArg (fun G ↦ polydiscTaylorCoeff d 1 G α) hu
        rw [polydiscTaylorCoeff_bargmannTransformPilipovicDual d u zero_lt_one α] at h1
        have hsqrt0 : (Real.sqrt (multiFactorial α) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 hsqrt_pos.ne'
        exact (div_eq_iff hsqrt0).1 h1
      rw [hu_coeff]
      have hFM : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ Real.sqrt ((α j : ℝ) + 1)) →
          ‖F ζ‖ ≤ C * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
            r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) := by
        intro ζ hζ
        have hsq_sum : ∑ j : Fin d, ‖ζ j‖ ^ 2 ≤ (multiAbs α : ℝ) + (d : ℝ) := by
          have hd_sum : (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
          rw [multiAbs_def, Nat.cast_sum, hd_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hζ j) 2
          rwa [Real.sq_sqrt (by positivity)] at h1
        have hlin_sum : ∑ j : Fin d, ‖ζ j‖ ≤ (d : ℝ) * (Real.sqrt (multiAbs α) + 1) := by
          calc ∑ j : Fin d, ‖ζ j‖
              ≤ ∑ _j : Fin d, (Real.sqrt (multiAbs α) + 1) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt ((multiAbs α : ℝ) + 1) := by
                  refine Real.sqrt_le_sqrt ?_
                  rw [multiAbs_def, Nat.cast_sum]
                  linarith [Finset.single_le_sum (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i))
                    (Finset.mem_univ j)]
                have h2 : Real.sqrt ((multiAbs α : ℝ) + 1) ≤ Real.sqrt (multiAbs α) + 1 := by
                  suffices hsq : (Real.sqrt ((multiAbs α : ℝ) + 1)) ^ 2 ≤
                      (Real.sqrt (multiAbs α) + 1) ^ 2 by
                    nlinarith [Real.sqrt_nonneg ((multiAbs α : ℝ) + 1),
                      Real.sqrt_nonneg (multiAbs α)]
                  rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
                  nlinarith [Real.sqrt_nonneg (multiAbs α)]
                exact (hζ j).trans (h1.trans h2)
            _ = (d : ℝ) * (Real.sqrt (multiAbs α) + 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact (hFbound ζ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC.le)
      have hcb := cauchy_radius_sqrt_coeff_bound hF α (by positivity) hFM
      have hprod_sqrt : (∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) ≤
          Cd * Real.exp (Real.sqrt (multiAbs α)) := by
        calc ∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)
            ≤ ∏ _j : Fin d, (1 + Real.sqrt (multiAbs α)) := by
              refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ ?_
              have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt ((multiAbs α : ℝ) + 1) := by
                refine Real.sqrt_le_sqrt ?_
                rw [multiAbs_def, Nat.cast_sum]
                linarith [Finset.single_le_sum (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i))
                  (Finset.mem_univ j)]
              have h2 : Real.sqrt ((multiAbs α : ℝ) + 1) ≤ 1 + Real.sqrt (multiAbs α) := by
                suffices hsq : (Real.sqrt ((multiAbs α : ℝ) + 1)) ^ 2 ≤
                    (1 + Real.sqrt (multiAbs α)) ^ 2 by
                  nlinarith [Real.sqrt_nonneg ((multiAbs α : ℝ) + 1),
                    Real.sqrt_nonneg (multiAbs α)]
                rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
                nlinarith [Real.sqrt_nonneg (multiAbs α)]
              exact h1.trans h2
          _ = (1 + Real.sqrt (multiAbs α)) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (1 + (multiAbs α : ℝ)) ^ d := by
              refine pow_le_pow_left₀ (by positivity) ?_ d
              have hsk : Real.sqrt (multiAbs α) ≤ (multiAbs α : ℝ) := by
                rcases Nat.eq_zero_or_pos (multiAbs α) with h0 | hk1
                · simp [h0]
                · have hk1' : (1 : ℝ) ≤ multiAbs α := Nat.one_le_cast.2 hk1
                  calc Real.sqrt (multiAbs α) ≤ Real.sqrt ((multiAbs α : ℝ) ^ 2) :=
                        Real.sqrt_le_sqrt (by nlinarith)
                    _ = (multiAbs α : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
              linarith
          _ ≤ Cd * Real.exp (1 * Real.sqrt (multiAbs α)) := hCd (multiAbs α)
          _ = Cd * Real.exp (Real.sqrt (multiAbs α)) := by rw [one_mul]
      calc ‖polydiscTaylorCoeff d 1 F α * Real.sqrt (multiFactorial α)‖ *
            Real.exp (-r' * Real.sqrt (multiAbs α))
          ≤ (C * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
              r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
              Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
              (Cd * Real.exp (Real.sqrt (multiAbs α)))) *
              Real.exp (-r' * Real.sqrt (multiAbs α)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            exact hcb.trans (mul_le_mul_of_nonneg_left hprod_sqrt (by positivity))
        _ = M₀ := by
            have hexp_all : Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
                r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
                Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
                Real.exp (Real.sqrt (multiAbs α)) *
                Real.exp (-r' * Real.sqrt (multiAbs α)) =
                Real.exp ((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; dsimp only [r']; ring
            calc C * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
                    r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
                  Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
                  (Cd * Real.exp (Real.sqrt (multiAbs α))) *
                  Real.exp (-r' * Real.sqrt (multiAbs α))
                = C * (Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
                    r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
                    Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
                    Real.exp (Real.sqrt (multiAbs α)) *
                    Real.exp (-r' * Real.sqrt (multiAbs α))) * Cd := by ring
              _ = M₀ := by rw [hexp_all]
    let v : GelfandShilovSigmaOneDual d :=
      ⟨u.coeff, r', hr', ⟨M₀, by rintro _ ⟨α, rfl⟩; exact hcoeff_bound α⟩⟩
    refine ⟨v, ?_⟩
    rw [show sigmaOneDualToPilipovicDual d v = u from rfl, hu]

end Papers.arxiv_2407_08435

