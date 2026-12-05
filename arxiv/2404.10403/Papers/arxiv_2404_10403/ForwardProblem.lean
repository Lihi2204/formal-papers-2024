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

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Forward Space-Time Fractional Diffusion Problem (Section 4)

Formalizes Section 4 (`main.tex:472-517`) and proves Theorem 2.2
(`main.tex:232-237`) and Remark 2.3 (`main.tex:243-244`) of Ravshan Ashurov and Ilyoskhuja
Sulaymonov, *Determining the order of time and spatial fractional derivatives*
(`arXiv:2404.10403v1`), under standard Lean axioms:

1. **Scalar fractional mode equation** (Eq. (4.3), `main.tex:489-495`):
   - `Papers.arxiv_2404_10403.scalarMode_riemannLiouvilleIntegral_eq`: Riemann–Liouville
     fractional integral identity
     $I_{0^+}^{1 - \rho}(E_\rho(-c s^\rho) - 1)(t) = -c \int_0^t E_\rho(-c s^\rho)\,\mathrm{d}s$.
   - `Papers.arxiv_2404_10403.scalarMode_caputoDerivFromZero`: verification that
     $t \mapsto E_\rho(-c t^\rho)$ solves $D_t^\rho T(t) + c T(t) = 0$ on $(0, \infty)$.
   - `Papers.arxiv_2404_10403.scalarMode_unique`: uniqueness for the homogeneous scalar
     Caputo Cauchy problem $D_t^\rho y(t) + c y(t) = 0$ on $(0, T]$ with $y(0) = 0$ via
     Volterra iteration.
2. **Fourier–Mittag-Leffler series regularity and Parseval estimates** (`main.tex:501-515`):
   - `Papers.arxiv_2404_10403.forwardSeries_inner_basis`: Fourier coefficient extraction
     $\langle v_k, u(t) \rangle = \varphi_k E_\rho(-\lambda_k^\sigma t^\rho)$.
   - `Papers.arxiv_2404_10403.forwardSeries_memHilbertScale_and_norm_bound`: Parseval bound
     $\|A^\sigma u(t)\| \le C t^{-\rho} \|\varphi\|$ for $t > 0$.
   - `Papers.arxiv_2404_10403.forwardSeries_differentiableOn_riemannLiouvilleIntegral` and
     `Papers.arxiv_2404_10403.forwardSeries_isForwardSolution`: strong solution verification
     $u \in C([0, T]; H)$, $A^\sigma u \in C((0, T]; H)$, and $D_t^\rho u + A^\sigma u = 0$.
3. **Existence and uniqueness for the forward problem** (Theorem 2.2, `main.tex:232-237`) and
   **Remark 2.3** (`main.tex:243-244`):
   - `Papers.arxiv_2404_10403.forward_problem_unique`,
     `Papers.arxiv_2404_10403.exists_unique_isForwardSolution_on_Icc`, and
     `Papers.arxiv_2404_10403.exists_unique_strong_forward_solution_with_domain`.

## Source correspondence

- Eq. (4.3) (`main.tex:489-495`): `scalarMode_riemannLiouvilleIntegral_eq`,
  `scalarMode_caputoDerivFromZero`, `scalarMode_unique`.
- `main.tex:501-515`: `forwardSeries_inner_basis`, `forwardSeries_memHilbertScale_and_norm_bound`,
  `forwardSeries_differentiableOn_riemannLiouvilleIntegral`, `forwardSeries_isForwardSolution`.
- Theorem 2.2 (`main.tex:232-237`): `forward_problem_unique`,
  `exists_unique_isForwardSolution_on_Icc`.
- Remark 2.3 (`main.tex:243-244`): `exists_unique_strong_forward_solution_with_domain`.
-/

@[expose] public section

open scoped InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

section ScalarFractionalMode

private lemma hasSum_mittagLefflerOne_neg_mul_rpow {c ρ s : ℝ} (hρ0 : 0 < ρ) (hs : 0 ≤ s) :
    HasSum (fun n : ℕ ↦ (-c) ^ n / Real.Gamma (ρ * (n : ℝ) + 1) * s ^ (ρ * (n : ℝ)))
      (Real.mittagLefflerOne ρ (-c * s ^ ρ)) := by
  refine (Real.hasSum_mittagLeffler hρ0 1 (-c * s ^ ρ)).congr_fun fun n ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (s ^ ρ), ← Real.rpow_mul hs]
  ring

private lemma hasSum_mittagLefflerOne_neg_mul_rpow_sub_one {c ρ s : ℝ} (hρ0 : 0 < ρ) (hs : 0 ≤ s) :
    HasSum (fun n : ℕ ↦
        (-c) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) *
          s ^ (ρ * ((n + 1 : ℕ) : ℝ)))
      (Real.mittagLefflerOne ρ (-c * s ^ ρ) - 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_mittagLefflerOne_neg_mul_rpow (c := c) hρ0 hs)
  simpa using h

private lemma integral_rpow_Ioo_zero {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    (∫ s in Set.Ioo 0 t, s ^ α) = t ^ (α + 1) / (α + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_rpow_Ioo_zero {α t : ℝ} (hα : -1 < α) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s ^ α) (Set.Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegral.intervalIntegrable_rpow' hα)

private lemma riemannLiouvilleIntegral_rpow_zero {α β t : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ s ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * t ^ (α + β) := by
  have hfun : (fun s : ℝ ↦ s ^ β) = fun s : ℝ ↦ (s - 0) ^ β := by ext s; simp
  rw [hfun, riemannLiouvilleIntegral_sub_rpow hα hβ ht, sub_zero]

private lemma integral_ml_rl_term {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t)
    (d : ℝ) (n : ℕ) :
    (∫ s in Set.Ioo 0 t, ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) *
        (d ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) *
          s ^ (ρ * ((n + 1 : ℕ) : ℝ)))) =
      d ^ (n + 1) / Real.Gamma (ρ * (n : ℝ) + 2) * t ^ (ρ * (n : ℝ) + 1) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrl : (∫ s in Set.Ioo 0 t, ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) *
        (d ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) *
          s ^ (ρ * ((n + 1 : ℕ) : ℝ)))) =
      (d ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1)) *
        riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ s ^ (ρ * ((n + 1 : ℕ) : ℝ))) t := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hrl,
    riemannLiouvilleIntegral_rpow_zero h1ρ
      (by linarith [show (0 : ℝ) ≤ ρ * ((n + 1 : ℕ) : ℝ) by positivity]) ht]
  have hGpos : 0 < Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h1 : (1 - ρ) + ρ * ((n + 1 : ℕ) : ℝ) + 1 = ρ * (n : ℝ) + 2 := by push_cast; ring
  have h2 : (1 - ρ) + ρ * ((n + 1 : ℕ) : ℝ) = ρ * (n : ℝ) + 1 := by push_cast; ring
  rw [h1, h2]
  field_simp [hGpos.ne']

private lemma integral_ml_term {ρ t : ℝ} (hρ0 : 0 < ρ) (ht : 0 < t) (d : ℝ) (n : ℕ) :
    (∫ s in Set.Ioo 0 t, d ^ n / Real.Gamma (ρ * (n : ℝ) + 1) * s ^ (ρ * (n : ℝ))) =
      d ^ n / Real.Gamma (ρ * (n : ℝ) + 2) * t ^ (ρ * (n : ℝ) + 1) := by
  rw [integral_const_mul,
    integral_rpow_Ioo_zero (by linarith [show (0 : ℝ) ≤ ρ * (n : ℝ) by positivity]) ht]
  have hpos1 : 0 < ρ * (n : ℝ) + 1 := by positivity
  have hG1 : Real.Gamma (ρ * (n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos1).ne'
  have hG2 : Real.Gamma (ρ * (n : ℝ) + 2) =
      (ρ * (n : ℝ) + 1) * Real.Gamma (ρ * (n : ℝ) + 1) := by
    rw [show ρ * (n : ℝ) + 2 = (ρ * (n : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hpos1.ne']
  rw [hG2]
  field_simp [hpos1.ne', hG1]

/-- Term-by-term fractional integral identity for the scalar Mittag-Leffler mode:
for $c > 0$, $0 < \rho < 1$, and $t \ge 0$,
$$I_{0^+}^{1 - \rho}\bigl(E_\rho(-c s^\rho) - 1\bigr)(t) =
  -c \int_0^t E_\rho(-c s^\rho)\,\mathrm{d}s.$$ -/
theorem scalarMode_riemannLiouvilleIntegral_eq {c ρ t : ℝ} (hc : 0 < c) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
      (fun s ↦ Real.mittagLefflerOne ρ (-c * s ^ ρ) - 1) t =
    -c * ∫ s in (0 : ℝ)..t, Real.mittagLefflerOne ρ (-c * s ^ ρ) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hG1ρ : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos h1ρ
    let F : ℕ → ℝ → ℝ := fun n s ↦
      ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) *
        ((-c) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) *
          s ^ (ρ * ((n + 1 : ℕ) : ℝ)))
    have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioo 0 t) := fun n ↦ by
      have hcont : ContinuousOn
          (fun s : ℝ ↦ (-c) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) *
            s ^ (ρ * ((n + 1 : ℕ) : ℝ))) (Set.Icc 0 t) :=
        continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity))
      exact hcont.riemannLiouvilleIntegrable h1ρ
    have hF_sum_norm : Summable fun n : ℕ ↦ ∫ s in Set.Ioo 0 t, ‖F n s‖ := by
      have hnorm : ∀ n : ℕ, (∫ s in Set.Ioo 0 t, ‖F n s‖) =
          (c * t) * ((c * t ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 2)) := fun n ↦ by
        have hcongr : (∫ s in Set.Ioo 0 t, ‖F n s‖) =
            ∫ s in Set.Ioo 0 t, ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) *
              (c ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) *
                s ^ (ρ * ((n + 1 : ℕ) : ℝ))) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          dsimp only [F]
          have hts : 0 < t - s := sub_pos.mpr hs.2
          have hGpos : 0 < Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1) :=
            Real.Gamma_pos_of_pos (by positivity)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_neg,
            abs_of_pos hc, abs_of_pos (Real.rpow_pos_of_pos hts _),
            abs_of_pos (Real.rpow_pos_of_pos hs.1 _), abs_of_pos hG1ρ, abs_of_pos hGpos]
        rw [hcongr, integral_ml_rl_term hρ0 hρ1 ht_pos c n, mul_pow,
          ← Real.rpow_natCast (t ^ ρ), ← Real.rpow_mul ht_pos.le, Real.rpow_add ht_pos,
          Real.rpow_one, pow_succ']
        ring
      rw [funext hnorm]
      exact (Real.hasSum_mittagLeffler hρ0 2 (c * t ^ ρ)).summable.mul_left (c * t)
    have hLHS_sum := hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
    have hLHS_eq : (∫ s in Set.Ioo 0 t, ∑' n : ℕ, F n s) =
        riemannLiouvilleIntegral (1 - ρ) 0
          (fun s ↦ Real.mittagLefflerOne ρ (-c * s ^ ρ) - 1) t := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [F]
      rw [smul_eq_mul,
        ← (hasSum_mittagLefflerOne_neg_mul_rpow_sub_one (c := c) hρ0 hs.1.le).tsum_eq,
        ← tsum_mul_left]
    rw [hLHS_eq, funext (integral_ml_rl_term hρ0 hρ1 ht_pos (-c))] at hLHS_sum
    let G : ℕ → ℝ → ℝ := fun n s ↦
      (-c) ^ n / Real.Gamma (ρ * (n : ℝ) + 1) * s ^ (ρ * (n : ℝ))
    have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Set.Ioo 0 t) := fun n ↦
      (integrableOn_rpow_Ioo_zero
        (by linarith [show (0 : ℝ) ≤ ρ * (n : ℝ) by positivity]) ht_pos.le).const_mul _
    have hG_sum_norm : Summable fun n : ℕ ↦ ∫ s in Set.Ioo 0 t, ‖G n s‖ := by
      have hnorm : ∀ n : ℕ, (∫ s in Set.Ioo 0 t, ‖G n s‖) =
          t * ((c * t ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 2)) := fun n ↦ by
        have hcongr : (∫ s in Set.Ioo 0 t, ‖G n s‖) =
            ∫ s in Set.Ioo 0 t, c ^ n / Real.Gamma (ρ * (n : ℝ) + 1) * s ^ (ρ * (n : ℝ)) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          dsimp only [G]
          have hGpos : 0 < Real.Gamma (ρ * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hc,
            abs_of_pos hGpos, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        rw [hcongr, integral_ml_term hρ0 ht_pos c n, mul_pow, ← Real.rpow_natCast (t ^ ρ),
          ← Real.rpow_mul ht_pos.le, Real.rpow_add ht_pos, Real.rpow_one]
        ring
      rw [funext hnorm]
      exact (Real.hasSum_mittagLeffler hρ0 2 (c * t ^ ρ)).summable.mul_left t
    have hRHS_sum := (hasSum_integral_of_summable_integral_norm hG_int hG_sum_norm).mul_left (-c)
    have hRHS_eq : (∫ s in Set.Ioo 0 t, ∑' n : ℕ, G n s) =
        ∫ s in (0 : ℝ)..t, Real.mittagLefflerOne ρ (-c * s ^ ρ) := by
      rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      exact (hasSum_mittagLefflerOne_neg_mul_rpow (c := c) hρ0 hs.1.le).tsum_eq
    rw [hRHS_eq] at hRHS_sum
    have hRHS_sum' : HasSum (fun n : ℕ ↦
        (-c) ^ (n + 1) / Real.Gamma (ρ * (n : ℝ) + 2) * t ^ (ρ * (n : ℝ) + 1))
        (-c * ∫ s in (0 : ℝ)..t, Real.mittagLefflerOne ρ (-c * s ^ ρ)) := by
      refine hRHS_sum.congr_fun fun n ↦ ?_
      rw [integral_ml_term hρ0 ht_pos (-c) n, pow_succ']
      ring
    exact hLHS_sum.unique hRHS_sum'

/-- The scalar Mittag-Leffler mode $T(t) = E_\rho(-c t^\rho)$ satisfies
$D_t^\rho T(t) + c T(t) = 0$ for all $t > 0$ (Eq. (4.3), `main.tex:489-495`). -/
theorem scalarMode_caputoDerivFromZero {c ρ t : ℝ} (hc : 0 < c) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (ht : 0 < t) :
    caputoDerivFromZero ρ (fun s ↦ Real.mittagLefflerOne ρ (-c * s ^ ρ)) t +
      c * Real.mittagLefflerOne ρ (-c * t ^ ρ) = 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne ρ (-c * (max s 0) ^ ρ)
  have hg_cont : Continuous g :=
    (Real.contDiff_mittagLefflerOne hρ0).continuous.comp
      (continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr hρ0.le))
  have hg_eq : ∀ s : ℝ, 0 ≤ s → g s = Real.mittagLefflerOne ρ (-c * s ^ ρ) := fun s hs ↦ by
    simp [g, max_eq_left hs]
  have hd_int : HasDerivAt (fun x : ℝ ↦ -c * ∫ s in (0 : ℝ)..x, g s) (-c * g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_mul (-c)
  have hev : riemannLiouvilleIntegral (1 - ρ) 0
      (fun s ↦ Real.mittagLefflerOne ρ (-c * s ^ ρ) -
        Real.mittagLefflerOne ρ (-c * (0 : ℝ) ^ ρ)) =ᶠ[𝓝 t]
      fun x : ℝ ↦ -c * ∫ s in (0 : ℝ)..x, g s := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    simp only [Real.zero_rpow hρ0.ne', mul_zero, Real.mittagLefflerOne_zero]
    rw [scalarMode_riemannLiouvilleIntegral_eq hc hρ0 hρ1 hx0]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx0] at hs
    exact (hg_eq s hs.1).symm
  rw [caputoDerivFromZero_def, riemannLiouvilleDeriv_def,
    (hd_int.congr_of_eventuallyEq hev).deriv, hg_eq t ht.le]
  ring

private lemma eqOn_Icc_of_eqOn_Ioo {b : ℝ} {f g : ℝ → ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hg : ContinuousOn g (Set.Icc 0 b))
    (h : Set.EqOn f g (Set.Ioo 0 b)) : Set.EqOn f g (Set.Icc 0 b) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 b] 0 :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hb) Ioo_subset_Icc_self)
    exact tendsto_nhds_unique ((hf 0 ⟨le_rfl, hb.le⟩).mono_left hle)
      (((hg 0 ⟨le_rfl, hb.le⟩).mono_left hle).congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hb) fun s hs ↦ (h hs).symm))
  · rcases ht.2.eq_or_lt with htb_eq | htb
    · rw [htb_eq]
      have hle : 𝓝[<] b ≤ 𝓝[Set.Icc 0 b] b :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hb) Ioo_subset_Icc_self)
      exact tendsto_nhds_unique ((hf b ⟨hb.le, le_rfl⟩).mono_left hle)
        (((hg b ⟨hb.le, le_rfl⟩).mono_left hle).congr'
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hb) fun s hs ↦ (h hs).symm))
    · exact h ⟨ht0, htb⟩

private lemma scalarMode_volterra_eq {c ρ T : ℝ} {y : ℝ → ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) (hcont : ContinuousOn y (Set.Icc 0 T)) (h0 : y 0 = 0)
    (hdiff : DifferentiableOn ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 y)
      (Set.Ioo 0 T))
    (heq : ∀ t ∈ Set.Ioo 0 T, caputoDerivFromZero ρ y t + c * y t = 0) :
    ∀ t ∈ Set.Icc 0 T, y t = -c * MeasureTheory.riemannLiouvilleIntegral ρ 0 y t := by
  let F : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 y
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral h1ρ hT.le hcont
  have hF_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt F (-c * y s) s := by
    intro s hs
    have hd_at : DifferentiableAt ℝ F s := (hdiff s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)
    have hval := heq s hs
    rw [caputoDerivFromZero_def, h0] at hval
    simp only [sub_zero, riemannLiouvilleDeriv_def] at hval
    have hderiv : deriv F s = -c * y s := by linarith [hval]
    exact hderiv ▸ hd_at.hasDerivAt
  have hF_eq : ∀ t ∈ Set.Icc 0 T, F t = -c * MeasureTheory.riemannLiouvilleIntegral 1 0 y t := by
    intro t ht
    have hint_t : IntervalIntegrable (fun s ↦ -c * y s) volume 0 t :=
      ((continuousOn_const.mul hcont).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
        ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hF_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hF_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hint_t
    have hF0 : F 0 = 0 := riemannLiouvilleIntegral_same (1 - ρ) 0 y
    rw [hF0, sub_zero, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, ← riemannLiouvilleIntegral_one] at hftc
    exact hftc.symm
  have h1_eq : ∀ t ∈ Set.Icc 0 T,
      MeasureTheory.riemannLiouvilleIntegral 1 0 y t =
        -c * MeasureTheory.riemannLiouvilleIntegral 1 0
          (MeasureTheory.riemannLiouvilleIntegral ρ 0 y) t := by
    intro t ht
    have hcongr : MeasureTheory.riemannLiouvilleIntegral ρ 0 F t =
        MeasureTheory.riemannLiouvilleIntegral ρ 0
          (fun r ↦ -c * MeasureTheory.riemannLiouvilleIntegral 1 0 y r) t :=
      riemannLiouvilleIntegral_congr fun r hr ↦ hF_eq r ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have hlhs : MeasureTheory.riemannLiouvilleIntegral ρ 0 F t =
        MeasureTheory.riemannLiouvilleIntegral 1 0 y t := by
      have hsg := riemannLiouvilleIntegral_riemannLiouvilleIntegral hρ0 h1ρ hcont ht
      rwa [add_sub_cancel] at hsg
    have hrhs : MeasureTheory.riemannLiouvilleIntegral ρ 0
          (fun r ↦ -c * MeasureTheory.riemannLiouvilleIntegral 1 0 y r) t =
        -c * MeasureTheory.riemannLiouvilleIntegral 1 0
          (MeasureTheory.riemannLiouvilleIntegral ρ 0 y) t := by
      change MeasureTheory.riemannLiouvilleIntegral ρ 0
        ((-c) • MeasureTheory.riemannLiouvilleIntegral 1 0 y) t = _
      rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hρ0 one_pos hcont ht, add_comm ρ 1,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hρ0 hcont ht]
    rw [← hlhs, hcongr, hrhs]
  have hIρ_cont : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral ρ 0 y) (Set.Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral hρ0 hT.le hcont
  have hd_I1 : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc 0 T) →
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt (MeasureTheory.riemannLiouvilleIntegral 1 0 g) (g t) t := by
    intro g hg t ht
    let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
    have hclamp_mem : ∀ s, clamp s ∈ Set.Icc 0 T := fun s ↦
      ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hclamp_eq : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs ↦ by
      simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
    have hg_ext : Continuous fun s ↦ g (clamp s) :=
      hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
    have hd0 := intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable 0 t)
      hg_ext.aestronglyMeasurable.stronglyMeasurableAtFilter hg_ext.continuousAt
    rw [hclamp_eq t (Ioo_subset_Icc_self ht)] at hd0
    refine hd0.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.1.le]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1.le] at hs
    exact congrArg g (hclamp_eq s ⟨hs.1, hs.2.trans hr.2.le⟩).symm
  have h_Ioo : Set.EqOn y (fun t ↦ -c * MeasureTheory.riemannLiouvilleIntegral ρ 0 y t)
      (Set.Ioo 0 T) := by
    intro t ht
    have hdL := hd_I1 hcont t ht
    have hdR := ((hd_I1 hIρ_cont t ht).const_mul (-c)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ h1_eq r hr)
    exact hdL.unique hdR
  exact eqOn_Icc_of_eqOn_Ioo hT hcont (continuousOn_const.mul hIρ_cont) h_Ioo

private lemma scalarMode_unique_of_Ioo {c ρ T : ℝ} {y : ℝ → ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) (hcont : ContinuousOn y (Set.Icc 0 T)) (h0 : y 0 = 0)
    (hdiff : DifferentiableOn ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 y)
      (Set.Ioo 0 T))
    (heq : ∀ t ∈ Set.Ioo 0 T, caputoDerivFromZero ρ y t + c * y t = 0) :
    ∀ t ∈ Set.Icc 0 T, y t = 0 := by
  have hvol := scalarMode_volterra_eq hρ0 hρ1 hT hcont h0 hdiff heq
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ t ∈ Set.Icc 0 T, |y t| ≤ M := fun t ht ↦
    (Real.norm_eq_abs (y t) ▸ hM₀ t ht).trans (le_max_left M₀ 0)
  have hiter : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      |y t| ≤ M * (|c| * t ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hM t ht
    | succ n ih =>
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [h0, abs_zero]; positivity
      · rw [hvol t ht, abs_mul, abs_neg, riemannLiouvilleIntegral_def]
        simp only [smul_eq_mul]
        have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ0
        have hGn : 0 < Real.Gamma (ρ * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hdom_int : IntegrableOn
            (fun s : ℝ ↦ ((t - s) ^ (ρ - 1) / Real.Gamma ρ) *
              (M * (|c| * s ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 1))) (Set.Ioo 0 t) := by
          have hcont_s : ContinuousOn
              (fun s : ℝ ↦ M * (|c| * s ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 1)) (Set.Icc 0 t) :=
            ((continuousOn_const.mul ((continuousOn_const.mul
              (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hρ0.le)).pow n)).div_const
              _)
          exact hcont_s.riemannLiouvilleIntegrable hρ0
        have habs_le : |∫ s in Set.Ioo 0 t, ((t - s) ^ (ρ - 1) / Real.Gamma ρ) * y s| ≤
            ∫ s in Set.Ioo 0 t, ((t - s) ^ (ρ - 1) / Real.Gamma ρ) *
              (M * (|c| * s ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 1)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le hdom_int (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            calc ‖((t - s) ^ (ρ - 1) / Real.Gamma ρ) * y s‖
                = |(t - s) ^ (ρ - 1)| / |Real.Gamma ρ| * |y s| := by
                  rw [Real.norm_eq_abs, abs_mul, abs_div]
              _ = (t - s) ^ (ρ - 1) / Real.Gamma ρ * |y s| := by
                  rw [abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) (ρ - 1)),
                    abs_of_pos hGρ]
              _ ≤ (t - s) ^ (ρ - 1) / Real.Gamma ρ *
                    (M * (|c| * s ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 1)) := by
                  have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
                  exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
                    (by positivity))
        have hint_eval : (∫ s in Set.Ioo 0 t, ((t - s) ^ (ρ - 1) / Real.Gamma ρ) *
              (M * (|c| * s ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 1))) =
            (M * |c| ^ n / Real.Gamma (ρ * (n : ℝ) + 1)) *
              riemannLiouvilleIntegral ρ 0 (fun s ↦ s ^ (ρ * (n : ℝ))) t := by
          rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          rw [smul_eq_mul, mul_pow, ← Real.rpow_natCast (s ^ ρ), ← Real.rpow_mul hs.1.le]
          ring
        rw [hint_eval,
          riemannLiouvilleIntegral_rpow_zero hρ0
            (by linarith [show (0 : ℝ) ≤ ρ * (n : ℝ) by positivity]) ht_pos] at habs_le
        refine (mul_le_mul_of_nonneg_left habs_le (abs_nonneg c)).trans_eq ?_
        have h1 : ρ + ρ * (n : ℝ) + 1 = ρ * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have h2 : ρ + ρ * (n : ℝ) = ρ * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, h2, mul_pow, ← Real.rpow_natCast (t ^ ρ), ← Real.rpow_mul ht_pos.le, pow_succ']
        field_simp [hGn.ne']
  intro t ht
  have hlim : Tendsto (fun n : ℕ ↦ M * ((|c| * T ^ ρ) ^ n / Real.Gamma (ρ * (n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.hasSum_mittagLeffler hρ0 1 (|c| * T ^ ρ)).summable.tendsto_atTop_zero
  have hsq : Tendsto (fun _ : ℕ ↦ |y t|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hlim
    refine (hiter n t ht).trans ?_
    have hGpos : 0 < Real.Gamma (ρ * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hpow_le : (|c| * t ^ ρ) ^ n ≤ (|c| * T ^ ρ) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg c) (Real.rpow_nonneg ht.1 ρ))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hρ0.le) (abs_nonneg c)) n
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le hGpos.le) hM_nn
  exact abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hsq)

/-- Uniqueness for the homogeneous scalar fractional Cauchy problem
$D_t^\rho y(t) + c y(t) = 0$ ($0 < t \le T$), $y(0) = 0$, proved via Volterra iteration
(`main.tex:492-495`). -/
theorem scalarMode_unique {c ρ T : ℝ} {y : ℝ → ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hT : 0 < T)
    (hcont : ContinuousOn y (Set.Icc 0 T)) (h0 : y 0 = 0)
    (hdiff : DifferentiableOn ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 y)
      (Set.Ioo 0 T))
    (heq : ∀ t ∈ Set.Ioc 0 T, caputoDerivFromZero ρ y t + c * y t = 0) :
    ∀ t ∈ Set.Icc 0 T, y t = 0 :=
  scalarMode_unique_of_Ioo hρ0 hρ1 hT hcont h0 hdiff fun t ht ↦ heq t ⟨ht.1, ht.2.le⟩

end ScalarFractionalMode

section FourierSeriesRegularity

private lemma memℓp_of_summable_sq {a : ℕ → ℝ} (ha : Summable fun k : ℕ ↦ (a k) ^ 2) :
    Memℓp a 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using ha

private lemma hasSum_hilbertBasis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {a : ℕ → ℝ}
    (ha : Summable fun k : ℕ ↦ (a k) ^ 2) :
    HasSum (fun k : ℕ ↦ a k • b k) (∑' k : ℕ, a k • b k) := by
  have h := b.hasSum_repr_symm ⟨a, memℓp_of_summable_sq ha⟩
  rwa [h.tsum_eq]

private lemma repr_tsum_hilbertBasis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {a : ℕ → ℝ}
    (ha : Summable fun k : ℕ ↦ (a k) ^ 2) (i : ℕ) :
    b.repr (∑' k : ℕ, a k • b k) i = a i := by
  have h := b.hasSum_repr_symm ⟨a, memℓp_of_summable_sq ha⟩
  rw [h.tsum_eq, b.repr.apply_symm_apply]

private lemma norm_sq_sub_sum_range_hilbertBasis_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {a : ℕ → ℝ}
    (ha : Summable fun k : ℕ ↦ (a k) ^ 2) (N : ℕ) :
    ‖(∑' k : ℕ, a k • b k) - ∑ k ∈ Finset.range N, a k • b k‖ ^ 2 =
      ∑' k : ℕ, (a (k + N)) ^ 2 := by
  set x : H := ∑' k : ℕ, a k • b k
  set r : H := x - ∑ k ∈ Finset.range N, a k • b k
  have hr_sum : HasSum (fun k : ℕ ↦ a (k + N) • b (k + N)) r :=
    (hasSum_nat_add_iff' N).mpr (hasSum_hilbertBasis_smul b ha)
  have hr_repr : ∀ i : ℕ, b.repr r i = if i < N then 0 else a i := by
    intro i
    have hcl : HasSum (fun k : ℕ ↦ ⟪b i, a (k + N) • b (k + N)⟫_ℝ) (⟪b i, r⟫_ℝ) :=
      (innerSL ℝ (b i)).hasSum hr_sum
    rw [← b.repr_apply_apply] at hcl
    have hterm : (fun k : ℕ ↦ ⟪b i, a (k + N) • b (k + N)⟫_ℝ) =
        fun k : ℕ ↦ if k + N = i then a (k + N) else 0 := by
      ext k
      rw [inner_smul_right, ← b.repr_apply_apply, b.repr_self, lp.single_apply]
      simp [Pi.single_apply, eq_comm]
    rw [hterm] at hcl
    by_cases hi : i < N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      have h0 : (fun k : ℕ ↦ if k + N = i then a (k + N) else 0) = fun _ ↦ 0 := by
        ext k; exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [h0] at hcl
      exact hcl.unique hasSum_zero
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have h1 : HasSum (fun k : ℕ ↦ if k + N = i then a (k + N) else 0) (a i) := by
        have hs := hasSum_single (i - N)
          (f := fun k : ℕ ↦ if k + N = i then a (k + N) else 0)
          (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
        have hsub : i - N + N = i := Nat.sub_add_cancel (Nat.not_lt.mp hi)
        simpa [hsub] using hs
      exact hcl.unique h1
  rw [← b.tsum_norm_sq_inner r]
  have hsq : (fun i : ℕ ↦ ‖⟪b i, r⟫_ℝ‖ ^ 2) =
      fun i : ℕ ↦ if i < N then 0 else (a i) ^ 2 := by
    ext i; rw [← b.repr_apply_apply, hr_repr i]
    split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  have hfin : ∑ i ∈ Finset.range N, (if i < N then 0 else (a i) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h
  have hshift : (fun k : ℕ ↦ if k + N < N then 0 else (a (k + N)) ^ 2) =
      fun k : ℕ ↦ (a (k + N)) ^ 2 := by
    ext k; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hg_sum : Summable fun i : ℕ ↦ if i < N then 0 else (a i) ^ 2 := by
    rw [← summable_nat_add_iff N, hshift]
    exact (summable_nat_add_iff N).mpr ha
  have hg := (hasSum_nat_add_iff' N).mpr hg_sum.hasSum
  rw [hfin, sub_zero, hshift] at hg
  exact hg.tsum_eq.symm

private lemma continuousOn_finset_sum' {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendstoUniformlyOn_of_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    {F : ℕ → ℝ → H} {f : ℝ → H} {s : Set ℝ} {R : ℕ → ℝ}
    (hR : Tendsto R atTop (𝓝 0)) (hbd : ∀ N : ℕ, ∀ t ∈ s, ‖f t - F N t‖ ^ 2 ≤ R N) :
    TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp hR).2 (ε ^ 2) (sq_pos_of_pos hε)] with N hN t ht
  rw [dist_eq_norm]
  have h1 := (hbd N t ht).trans_lt hN
  nlinarith [norm_nonneg (f t - F N t)]

private lemma summable_repr_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (φ : H) :
    Summable fun k : ℕ ↦ (b.repr φ k) ^ 2 := by
  simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.summable_norm_sq_inner φ

private lemma tsum_repr_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (φ : H) :
    ∑' k : ℕ, (b.repr φ k) ^ 2 = ‖φ‖ ^ 2 := by
  simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.tsum_norm_sq_inner φ

private lemma abs_mittagLefflerOne_neg_mul_rpow_le_one {ρ σ t lam : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    |Real.mittagLefflerOne ρ (-lam ^ σ * t ^ ρ)| ≤ 1 := by
  have hξ : 0 ≤ lam ^ σ * t ^ ρ :=
    mul_nonneg (Real.rpow_nonneg hlam σ) (Real.rpow_nonneg ht ρ)
  rw [neg_mul, Real.mittagLefflerOne_def]
  have hpos := Real.mittagLeffler_neg_pos (β := 1) hρ0 hρ1.le hρ1.le hξ
  have hle := Real.mittagLeffler_neg_le_inv_Gamma (β := 1) hρ0 hρ1.le hρ1.le hξ
  rw [Real.Gamma_one, inv_one] at hle
  rwa [abs_of_pos hpos]

private lemma sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg x]

private lemma summable_forwardSeries_coeff_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : ∀ i, 0 ≤ eigval i) (φ : H) {ρ : ℝ} (σ : ℝ) {t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : 0 ≤ t) :
    Summable fun i : ℕ ↦
      (b.repr φ i * Real.mittagLefflerOne ρ (-(eigval i) ^ σ * t ^ ρ)) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (summable_repr_sq b φ)
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (sq_le_one_of_abs_le_one
      (abs_mittagLefflerOne_neg_mul_rpow_le_one (σ := σ) hρ0 hρ1 ht (heig i)))

private lemma exists_spectralMode_bound {eigval : ℕ → ℝ} (heig : IsSpectralEigenvalues eigval)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (σ : ℝ) :
    ∃ C₀ > 0, ∀ (k : ℕ) {t : ℝ}, 0 < t →
      (eigval k) ^ σ * |Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)| ≤ C₀ * t ^ (-ρ) := by
  obtain ⟨C₀, hC₀, hdecay⟩ :=
    Real.exists_abs_mittagLeffler_neg_le_div_one_add hρ0 (by linarith : ρ < 2) 1
  refine ⟨C₀, hC₀, fun k {t} ht ↦ ?_⟩
  have hlam : 0 < (eigval k) ^ σ := Real.rpow_pos_of_pos (heig.pos k) σ
  have htρ : 0 < t ^ ρ := Real.rpow_pos_of_pos ht ρ
  have h1 := hdecay ((eigval k) ^ σ * t ^ ρ) (mul_nonneg hlam.le htρ.le)
  rw [neg_mul]
  have h2 : (eigval k) ^ σ * (C₀ / (1 + (eigval k) ^ σ * t ^ ρ)) ≤ C₀ * t ^ (-ρ) := by
    have hden : (eigval k) ^ σ * t ^ ρ ≤ 1 + (eigval k) ^ σ * t ^ ρ := by linarith
    calc (eigval k) ^ σ * (C₀ / (1 + (eigval k) ^ σ * t ^ ρ))
        ≤ (eigval k) ^ σ * (C₀ / ((eigval k) ^ σ * t ^ ρ)) := by gcongr
      _ = C₀ * (t ^ ρ)⁻¹ := by field_simp [hlam.ne', htρ.ne']
      _ = C₀ * t ^ (-ρ) := by rw [← Real.rpow_neg ht.le]
  exact (mul_le_mul_of_nonneg_left h1 hlam.le).trans h2

/-- Fourier coefficient extraction along the orthonormal eigenbasis `b`:
$\langle v_k, u(t) \rangle = \varphi_k E_\rho(-\lambda_k^\sigma t^\rho)$ (Eq. (4.3),
`main.tex:489-495`). -/
theorem forwardSeries_inner_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : ∀ i, 0 ≤ eigval i) (φ : H) {ρ σ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : 0 ≤ t) (k : ℕ) :
    ⟪b k, forwardSeries b eigval φ ρ σ t⟫_ℝ =
      b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ) := by
  rw [← b.repr_apply_apply, forwardSeries_def,
    repr_tsum_hilbertBasis_smul b (summable_forwardSeries_coeff_sq b heig φ σ hρ0 hρ1 ht) k]

/-- Parseval regularity and $t^{-\rho}$ norm decay for $A^\sigma u(t)$ at $t > 0$
(`main.tex:506-513`): there exists $C > 0$ such that for all $t > 0$,
$u(t) \in D(A^\sigma)$ and $\|A^\sigma u(t)\| \le C t^{-\rho} \|\varphi\|$. -/
theorem forwardSeries_memHilbertScale_and_norm_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      b.MemHilbertScale eigval σ (forwardSeries b eigval φ ρ σ t) ∧
      ‖fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t)‖ ≤ C * t ^ (-ρ) * ‖φ‖ := by
  obtain ⟨C₀, hC₀, hmode_bd⟩ := exists_spectralMode_bound heig hρ0 hρ1 σ
  refine ⟨C₀, hC₀, fun t ht ↦ ?_⟩
  have hterm_le : ∀ k : ℕ,
      (eigval k) ^ (2 * σ) * (b.repr (forwardSeries b eigval φ ρ σ t) k) ^ 2 ≤
        (C₀ * t ^ (-ρ)) ^ 2 * (b.repr φ k) ^ 2 := by
    intro k
    rw [b.repr_apply_apply,
      forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 ht.le k]
    have hpow : (eigval k) ^ (2 * σ) = ((eigval k) ^ σ) ^ 2 := by
      rw [mul_comm 2 σ, Real.rpow_mul (heig.pos k).le, Real.rpow_two]
    calc (eigval k) ^ (2 * σ) *
          (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)) ^ 2
        = ((eigval k) ^ σ * |Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)|) ^ 2 *
            (b.repr φ k) ^ 2 := by
          rw [hpow, mul_pow, ← sq_abs (Real.mittagLefflerOne ρ _)]; ring
      _ ≤ (C₀ * t ^ (-ρ)) ^ 2 * (b.repr φ k) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀
              (mul_nonneg (Real.rpow_nonneg (heig.pos k).le σ) (abs_nonneg _)) (hmode_bd k ht) 2)
            (sq_nonneg _)
  have hmem : b.MemHilbertScale eigval σ (forwardSeries b eigval φ ρ σ t) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) hterm_le
      ((summable_repr_sq b φ).mul_left ((C₀ * t ^ (-ρ)) ^ 2))
    exact mul_nonneg (Real.rpow_nonneg (heig.pos k).le _) (sq_nonneg _)
  refine ⟨hmem, ?_⟩
  have htsum_le : ∑' k : ℕ,
      (eigval k) ^ (2 * σ) * (b.repr (forwardSeries b eigval φ ρ σ t) k) ^ 2 ≤
      (C₀ * t ^ (-ρ) * ‖φ‖) ^ 2 := by
    calc ∑' k : ℕ, (eigval k) ^ (2 * σ) * (b.repr (forwardSeries b eigval φ ρ σ t) k) ^ 2
        ≤ ∑' k : ℕ, (C₀ * t ^ (-ρ)) ^ 2 * (b.repr φ k) ^ 2 :=
          hmem.tsum_le_tsum hterm_le ((summable_repr_sq b φ).mul_left _)
      _ = (C₀ * t ^ (-ρ)) ^ 2 * ∑' k : ℕ, (b.repr φ k) ^ 2 := tsum_mul_left
      _ = (C₀ * t ^ (-ρ) * ‖φ‖) ^ 2 := by rw [tsum_repr_sq b φ]; ring
  have hnorm_sq : ‖fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t)‖ ^ 2 =
      ∑' k : ℕ, (eigval k) ^ (2 * σ) * (b.repr (forwardSeries b eigval φ ρ σ t) k) ^ 2 := by
    rw [← b.tsum_norm_sq_inner]
    congr 1; ext k
    rw [← b.repr_apply_apply,
      repr_fractionalPower_of_memHilbertScale b (fun i ↦ (heig.pos i).le) σ hmem k,
      Real.norm_eq_abs, sq_abs, mul_pow, mul_comm 2 σ, Real.rpow_mul (heig.pos k).le,
      Real.rpow_two]
  have hrhs_nn : 0 ≤ C₀ * t ^ (-ρ) * ‖φ‖ := by positivity
  nlinarith [norm_nonneg (fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t)), hnorm_sq]

private lemma continuousOn_forwardSeries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ T : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ContinuousOn (forwardSeries b eigval φ ρ σ) (Set.Icc 0 T) := by
  let term : ℕ → ℝ → H := fun k t ↦
    (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)) • b k
  let partialSum : ℕ → ℝ → H := fun N t ↦ ∑ k ∈ Finset.range N, term k t
  have hterm_cont : ∀ k : ℕ, ContinuousOn (term k) (Set.Icc 0 T) := fun k ↦ by
    have hpow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Set.Icc 0 T) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hρ0.le
    have hml : ContinuousOn (fun t : ℝ ↦ Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ))
        (Set.Icc 0 T) :=
      (Real.contDiff_mittagLefflerOne hρ0).continuous.comp_continuousOn
        (continuousOn_const.mul hpow)
    exact (continuousOn_const.mul hml).smul continuousOn_const
  have hunif :
      TendstoUniformlyOn partialSum (forwardSeries b eigval φ ρ σ) atTop (Set.Icc 0 T) := by
    refine tendstoUniformlyOn_of_norm_sq_le
      (R := fun N : ℕ ↦ ∑' k : ℕ, (b.repr φ (k + N)) ^ 2)
      (tendsto_sum_nat_add fun k ↦ (b.repr φ k) ^ 2) ?_
    intro N t ht
    have hsum_t :=
      summable_forwardSeries_coeff_sq b (fun i ↦ (heig.pos i).le) φ σ hρ0 hρ1 ht.1
    rw [forwardSeries_def, norm_sq_sub_sum_range_hilbertBasis_smul b hsum_t N]
    refine ((summable_nat_add_iff N).mpr hsum_t).tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr (summable_repr_sq b φ))
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (sq_le_one_of_abs_le_one
        (abs_mittagLefflerOne_neg_mul_rpow_le_one (σ := σ) hρ0 hρ1 ht.1
          (heig.pos (k + N)).le))
  exact hunif.continuousOn
    (Eventually.of_forall (p := fun N ↦ ContinuousOn (partialSum N) (Set.Icc 0 T)) fun N ↦
      continuousOn_finset_sum' (Finset.range N) fun k _ ↦ hterm_cont k).frequently

private lemma continuousOn_fractionalPower_forwardSeries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ T : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ContinuousOn (fun t ↦ fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t))
      (Set.Ioc 0 T) := by
  obtain ⟨C₀, hC₀, hmode_bd⟩ := exists_spectralMode_bound heig hρ0 hρ1 σ
  have hcont_Icc : ∀ δ : ℝ, 0 < δ →
      ContinuousOn (fun t ↦ fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t))
        (Set.Icc δ T) := by
    intro δ hδ
    let term : ℕ → ℝ → H := fun k t ↦
      ((eigval k) ^ σ *
        (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ))) • b k
    let partialSum : ℕ → ℝ → H := fun N t ↦ ∑ k ∈ Finset.range N, term k t
    have hterm_cont : ∀ k : ℕ, ContinuousOn (term k) (Set.Icc δ T) := fun k ↦ by
      have hpow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Set.Icc δ T) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hδ.trans_le ht.1).ne'
      have hml : ContinuousOn (fun t : ℝ ↦ Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ))
          (Set.Icc δ T) :=
        (Real.contDiff_mittagLefflerOne hρ0).continuous.comp_continuousOn
          (continuousOn_const.mul hpow)
      exact (continuousOn_const.mul (continuousOn_const.mul hml)).smul continuousOn_const
    let Mδ : ℝ := C₀ * δ ^ (-ρ)
    have hunif : TendstoUniformlyOn partialSum
        (fun t ↦ fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t))
        atTop (Set.Icc δ T) := by
      refine tendstoUniformlyOn_of_norm_sq_le
        (R := fun N : ℕ ↦ Mδ ^ 2 * ∑' k : ℕ, (b.repr φ (k + N)) ^ 2)
        (by simpa using tendsto_const_nhds.mul (tendsto_sum_nat_add fun k ↦ (b.repr φ k) ^ 2)) ?_
      intro N t ht
      have ht_pos : 0 < t := hδ.trans_le ht.1
      have hδ_le : t ^ (-ρ) ≤ δ ^ (-ρ) := Real.rpow_le_rpow_of_nonpos hδ ht.1 (by linarith)
      have hcoeff_bd : ∀ k : ℕ,
          ((eigval k) ^ σ *
            (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ))) ^ 2 ≤
          Mδ ^ 2 * (b.repr φ k) ^ 2 := fun k ↦ by
        have h1 : (eigval k) ^ σ *
            |Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)| ≤ Mδ :=
          (hmode_bd k ht_pos).trans (mul_le_mul_of_nonneg_left hδ_le hC₀.le)
        calc ((eigval k) ^ σ *
              (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ))) ^ 2
            = ((eigval k) ^ σ * |Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ)|) ^ 2 *
                (b.repr φ k) ^ 2 := by
              rw [mul_pow, mul_pow, ← sq_abs (Real.mittagLefflerOne ρ _)]; ring
          _ ≤ Mδ ^ 2 * (b.repr φ k) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀
                  (mul_nonneg (Real.rpow_nonneg (heig.pos k).le σ) (abs_nonneg _)) h1 2)
                (sq_nonneg _)
      have hsum_t : Summable fun k : ℕ ↦
          ((eigval k) ^ σ *
            (b.repr φ k * Real.mittagLefflerOne ρ (-(eigval k) ^ σ * t ^ ρ))) ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcoeff_bd
          ((summable_repr_sq b φ).mul_left (Mδ ^ 2))
      have hfp_eq : fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t) =
          ∑' k : ℕ, term k t := by
        rw [fractionalPower_def]; congr 1; ext k
        rw [b.repr_apply_apply,
          forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 ht_pos.le k]
      rw [hfp_eq, norm_sq_sub_sum_range_hilbertBasis_smul b hsum_t N, ← tsum_mul_left]
      exact ((summable_nat_add_iff N).mpr hsum_t).tsum_le_tsum (fun k ↦ hcoeff_bd (k + N))
        (((summable_nat_add_iff N).mpr (summable_repr_sq b φ)).mul_left (Mδ ^ 2))
    exact hunif.continuousOn
      (Eventually.of_forall (p := fun N ↦ ContinuousOn (partialSum N) (Set.Icc δ T)) fun N ↦
        continuousOn_finset_sum' (Finset.range N) fun k _ ↦ hterm_cont k).frequently
  intro t ht
  have hmem : Set.Icc (t / 2) T ∈ 𝓝[Set.Ioc 0 T] t :=
    mem_nhdsWithin.mpr ⟨Set.Ioi (t / 2), isOpen_Ioi, show t / 2 < t by linarith [ht.1],
      fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
  exact ((hcont_Icc (t / 2) (half_pos ht.1) t ⟨by linarith [ht.1], ht.2⟩).mono_left
    (nhdsWithin_le_of_mem hmem))

private lemma integrableOn_fractionalPower_forwardSeries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ : ℝ} (σ : ℝ) {t : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ s))
      (Set.Ioo 0 t) := by
  obtain ⟨C, _, hbd⟩ := forwardSeries_memHilbertScale_and_norm_bound b heig φ hρ0 hρ1
  have hdom : IntegrableOn (fun s : ℝ ↦ (C * ‖φ‖) * s ^ (-ρ)) (Set.Ioo 0 t) :=
    (integrableOn_rpow_Ioo_zero (by linarith) ht.le).const_mul (C * ‖φ‖)
  have hcont_Ioo : ContinuousOn
      (fun s : ℝ ↦ fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ s)) (Set.Ioo 0 t) :=
    (continuousOn_fractionalPower_forwardSeries b heig φ hρ0 hρ1 (T := t)).mono Ioo_subset_Ioc_self
  refine hdom.mono' (hcont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  calc ‖fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ s)‖
      ≤ C * s ^ (-ρ) * ‖φ‖ := (hbd s hs.1).2
    _ = (C * ‖φ‖) * s ^ (-ρ) := by ring

private lemma forwardSeries_riemannLiouvilleIntegral_eq_neg_integral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ} (heig : IsSpectralEigenvalues eigval)
    (φ : H) {ρ σ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
      (fun s ↦ forwardSeries b eigval φ ρ σ s - φ) t =
    -∫ s in Set.Ioo 0 t, fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ s) := by
  obtain ⟨C, _, hbd⟩ := forwardSeries_memHilbertScale_and_norm_bound b heig φ hρ0 hρ1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hint_rl : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) •
        (forwardSeries b eigval φ ρ σ s - φ)) (Set.Ioo 0 t) :=
    (((continuousOn_forwardSeries b heig φ hρ0 hρ1).sub
      continuousOn_const).riemannLiouvilleIntegrable h1ρ)
  have hint_fp := integrableOn_fractionalPower_forwardSeries b heig φ σ hρ0 hρ1 ht
  apply b.repr.injective
  ext k
  let L : H →L[ℝ] ℝ := innerSL ℝ (b k)
  have hL_apply : ∀ v : H, L v = b.repr v k := fun v ↦ (b.repr_apply_apply v k).symm
  have hcomm1 := L.integral_comp_comm hint_rl
  have hcomm2 := L.integral_comp_comm hint_fp
  rw [← hL_apply, ← hL_apply, riemannLiouvilleIntegral_def, ← hcomm1, map_neg, ← hcomm2]
  have hL_lhs : (∫ s in Set.Ioo 0 t,
        L (((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) •
          (forwardSeries b eigval φ ρ σ s - φ))) =
      b.repr φ k * riemannLiouvilleIntegral (1 - ρ) 0
        (fun s ↦ Real.mittagLefflerOne ρ (-(eigval k) ^ σ * s ^ ρ) - 1) t := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun (s : ℝ) hs ↦ ?_
    change ⟪b k, ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) •
      (forwardSeries b eigval φ ρ σ s - φ)⟫_ℝ = _
    rw [inner_smul_right, inner_sub_right,
      forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 hs.1.le k,
      b.repr_apply_apply, smul_eq_mul]
    ring
  have hL_rhs : (-∫ s in Set.Ioo 0 t,
        L (fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ s))) =
      b.repr φ k * (-(eigval k) ^ σ *
        ∫ s in (0 : ℝ)..t, Real.mittagLefflerOne ρ (-(eigval k) ^ σ * s ^ ρ)) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
      ← mul_assoc, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun (s : ℝ) hs ↦ ?_
    rw [hL_apply,
      repr_fractionalPower_of_memHilbertScale b (fun i ↦ (heig.pos i).le) σ (hbd s hs.1).1 k,
      b.repr_apply_apply,
      forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 hs.1.le k]
    ring
  rw [hL_lhs, hL_rhs,
    scalarMode_riemannLiouvilleIntegral_eq
      (Real.rpow_pos_of_pos (heig.pos k) σ) hρ0 hρ1 ht.le]

private lemma forwardSeries_hasDerivAt_riemannLiouvilleIntegral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ} (heig : IsSpectralEigenvalues eigval)
    (φ : H) {ρ σ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
        (fun s ↦ forwardSeries b eigval φ ρ σ s - forwardSeries b eigval φ ρ σ 0))
      (-fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t)) t := by
  let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  let v : ℝ → H := fun s ↦ fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ s)
  let c₀ : H := -∫ s in Set.Ioo 0 a, v s
  have hv_cont : ContinuousOn v (Set.Ioc 0 (t + 1)) :=
    continuousOn_fractionalPower_forwardSeries b heig φ hρ0 hρ1
  have hv_cont_a : ContinuousOn v (Set.Icc a (t + 1)) :=
    hv_cont.mono fun s hs ↦ ⟨ha.trans_le hs.1, hs.2⟩
  let clamp : ℝ → ℝ := fun s ↦ max a (min (t + 1) s)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc a (t + 1) := fun s ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc a (t + 1), clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hv_ext : Continuous fun s ↦ v (clamp s) :=
    hv_cont_a.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hd_int : HasDerivAt (fun x : ℝ ↦ c₀ - ∫ s in a..x, v (clamp s)) (-v (clamp t)) t :=
    ((hasDerivAt_const t c₀).sub
      (intervalIntegral.integral_hasDerivAt_right (hv_ext.intervalIntegrable a t)
        hv_ext.aestronglyMeasurable.stronglyMeasurableAtFilter hv_ext.continuousAt)).congr_deriv
      (by simp)
  rw [hclamp_eq t ⟨hat.le, by linarith⟩] at hd_int
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
      (fun s ↦ forwardSeries b eigval φ ρ σ s - forwardSeries b eigval φ ρ σ 0) =ᶠ[𝓝 t]
      fun x : ℝ ↦ c₀ - ∫ s in a..x, v (clamp s) := by
    filter_upwards [Ioo_mem_nhds hat (lt_add_one t)] with x hx
    have hx_pos : 0 < x := ha.trans hx.1
    rw [forwardSeries_zero b eigval φ hρ0 σ,
      forwardSeries_riemannLiouvilleIntegral_eq_neg_integral b heig φ hρ0 hρ1 hx_pos]
    change -∫ s in Set.Ioo 0 x, v s = c₀ - ∫ s in a..x, v (clamp s)
    have hint_0x : IntegrableOn v (Set.Ioo 0 x) :=
      integrableOn_fractionalPower_forwardSeries b heig φ σ hρ0 hρ1 hx_pos
    have hsplit : (∫ s in Set.Ioo 0 x, v s) =
        (∫ s in Set.Ioo 0 a, v s) + ∫ s in Set.Ioo a x, v s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx_pos.le,
        ← intervalIntegral.integral_of_le ha.le, ← intervalIntegral.integral_of_le hx.1.le]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
          (hint_0x.mono_set (Ioo_subset_Ioo_right hx.1.le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr
          (hint_0x.mono_set (Ioo_subset_Ioo_left ha.le)))).symm
    have hax : (∫ s in a..x, v (clamp s)) = ∫ s in Set.Ioo a x, v s := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun (s : ℝ) hs ↦ ?_
      exact congrArg v (hclamp_eq s ⟨hs.1.le, hs.2.le.trans hx.2.le⟩)
    dsimp only [c₀]
    rw [hsplit, hax]
    abel
  exact hd_int.congr_of_eventuallyEq hev

/-- The Riemann–Liouville fractional integral $I_{0^+}^{1 - \rho}(u - u(0))$ of the
Fourier–Mittag-Leffler candidate `forwardSeries` is differentiable on $(0, T)$. -/
theorem forwardSeries_differentiableOn_riemannLiouvilleIntegral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ} (heig : IsSpectralEigenvalues eigval)
    (φ : H) {ρ σ T : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
        (fun s ↦ forwardSeries b eigval φ ρ σ s - forwardSeries b eigval φ ρ σ 0))
      (Set.Ioo 0 T) := by
  intro t ht
  exact (forwardSeries_hasDerivAt_riemannLiouvilleIntegral b heig φ hρ0 hρ1
    ht.1).differentiableAt.differentiableWithinAt

/-- The Fourier–Mittag-Leffler series `forwardSeries b eigval φ ρ σ` is a strong solution of the
forward problem (`IsForwardSolution`, `main.tex:501-515`). -/
theorem forwardSeries_isForwardSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ T : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsForwardSolution b eigval φ ρ σ T (forwardSeries b eigval φ ρ σ) := by
  obtain ⟨_, _, hbd⟩ := forwardSeries_memHilbertScale_and_norm_bound b heig φ hρ0 hρ1
  have hcap_eq : ∀ t : ℝ, 0 < t →
      caputoDerivFromZero ρ (forwardSeries b eigval φ ρ σ) t =
        -fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t) := fun t ht ↦ by
    rw [caputoDerivFromZero_def, riemannLiouvilleDeriv_def]
    exact (forwardSeries_hasDerivAt_riemannLiouvilleIntegral b heig φ hρ0 hρ1 ht).deriv
  have hfp_cont : ContinuousOn
      (fun t ↦ fractionalPower b eigval σ (forwardSeries b eigval φ ρ σ t)) (Set.Ioc 0 T) :=
    continuousOn_fractionalPower_forwardSeries b heig φ hρ0 hρ1
  refine ⟨continuousOn_forwardSeries b heig φ hρ0 hρ1, forwardSeries_zero b eigval φ hρ0 σ,
    fun t ht ↦ (hbd t ht.1).1, hfp_cont, ?_, fun t ht ↦ ?_⟩
  · exact hfp_cont.neg.congr fun t ht ↦ hcap_eq t ht.1
  · rw [hcap_eq t ht.1, neg_add_cancel]

end FourierSeriesRegularity

section ForwardProblemTheorem

/-- **Theorem 2.2 (Uniqueness, `main.tex:232-237`)**: any strong solution $u$ of the
forward problem $D_t^\rho u(t) + A^\sigma u(t) = 0$ on $(0, T]$ with $u(0) = \varphi$ coincides on
$[0, T]$ with the Fourier–Mittag-Leffler series `forwardSeries b eigval φ ρ σ`. -/
theorem forward_problem_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ T : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hT : 0 < T) {u : ℝ → H}
    (hu : IsForwardSolution b eigval φ ρ σ T u)
    (hdiff : DifferentiableOn ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0)) (Set.Ioo 0 T)) :
    ∀ t ∈ Set.Icc 0 T, u t = forwardSeries b eigval φ ρ σ t := by
  let u₀ : ℝ → H := forwardSeries b eigval φ ρ σ
  have hu₀ := forwardSeries_isForwardSolution (σ := σ) (T := T) b heig φ hρ0 hρ1
  have hdiff₀ :=
    forwardSeries_differentiableOn_riemannLiouvilleIntegral (σ := σ) (T := T) b heig φ hρ0 hρ1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hmode_zero : ∀ (k : ℕ), ∀ t ∈ Set.Icc 0 T, ⟪b k, u t - u₀ t⟫_ℝ = 0 := by
    intro k
    let L : H →L[ℝ] ℝ := innerSL ℝ (b k)
    have hL_apply : ∀ v : H, L v = b.repr v k := fun v ↦ (b.repr_apply_apply v k).symm
    let y : ℝ → ℝ := fun t ↦ ⟪b k, u t - u₀ t⟫_ℝ
    have hy_cont : ContinuousOn y (Set.Icc 0 T) := L.continuous.comp_continuousOn (hu.1.sub hu₀.1)
    have hy0 : y 0 = 0 := by
      dsimp only [y, u₀]
      rw [hu.2.1, forwardSeries_zero b eigval φ hρ0 σ, sub_self, inner_zero_right]
    have hrl_y : ∀ t ∈ Set.Icc 0 T,
        MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 y t =
          L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0) t) -
          L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u₀ s - u₀ 0) t) := by
      intro t ht
      have hint1 : IntegrableOn
          (fun s : ℝ ↦ ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) • (u s - u 0))
          (Set.Ioo 0 t) :=
        ((hu.1.sub continuousOn_const).mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable
          h1ρ
      have hint2 : IntegrableOn
          (fun s : ℝ ↦ ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) • (u₀ s - u₀ 0))
          (Set.Ioo 0 t) :=
        ((hu₀.1.sub continuousOn_const).mono
          (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable h1ρ
      have hcomm1 := L.integral_comp_comm hint1
      have hcomm2 := L.integral_comp_comm hint2
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← hcomm1, ← hcomm2,
        ← integral_sub (L.integrable_comp hint1) (L.integrable_comp hint2)]
      refine setIntegral_congr_fun measurableSet_Ioo fun (s : ℝ) _ ↦ ?_
      change ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) * ⟪b k, u s - u₀ s⟫_ℝ =
        ⟪b k, ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) • (u s - u 0)⟫_ℝ -
        ⟪b k, ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) • (u₀ s - u₀ 0)⟫_ℝ
      dsimp only [u₀]
      rw [inner_smul_right, inner_smul_right, hu.2.1, hu₀.2.1,
        inner_sub_right, inner_sub_right, inner_sub_right]
      ring
    have hy_diff : DifferentiableOn ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 y)
        (Set.Ioo 0 T) := by
      intro t ht
      have hd1 : DifferentiableAt ℝ
          (fun r ↦ L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0) r)) t :=
        L.differentiableAt.comp t ((hdiff t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2))
      have hd2 : DifferentiableAt ℝ
          (fun r ↦ L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u₀ s - u₀ 0) r))
          t :=
        L.differentiableAt.comp t ((hdiff₀ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2))
      exact ((hd1.sub hd2).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
          hrl_y r hr)).differentiableWithinAt
    have hy_eq : ∀ t ∈ Set.Ioo 0 T,
        caputoDerivFromZero ρ y t + (eigval k) ^ σ * y t = 0 := by
      intro t ht
      have hrl_nhds : MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ y s - y 0) =ᶠ[𝓝 t]
          fun r ↦ L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0) r) -
            L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u₀ s - u₀ 0) r) := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
        simpa only [hy0, sub_zero] using hrl_y r hr
      have hd1 : HasDerivAt
          (fun r ↦ L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0) r))
          (L (caputoDerivFromZero ρ u t)) t :=
        L.hasFDerivAt.comp_hasDerivAt t
          ((hdiff t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      have hd2 : HasDerivAt
          (fun r ↦ L (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u₀ s - u₀ 0) r))
          (L (caputoDerivFromZero ρ u₀ t)) t :=
        L.hasFDerivAt.comp_hasDerivAt t
          ((hdiff₀ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      have hcap_y : caputoDerivFromZero ρ y t =
          L (caputoDerivFromZero ρ u t) - L (caputoDerivFromZero ρ u₀ t) := by
        rw [caputoDerivFromZero_def, riemannLiouvilleDeriv_def]
        exact ((hd1.sub hd2).congr_of_eventuallyEq hrl_nhds).deriv
      have hfp1 : L (fractionalPower b eigval σ (u t)) = (eigval k) ^ σ * L (u t) := by
        rw [hL_apply, hL_apply]
        exact repr_fractionalPower_of_memHilbertScale b (fun i ↦ (heig.pos i).le) σ
          (hu.2.2.1 t ⟨ht.1, ht.2.le⟩) k
      have hfp2 : L (fractionalPower b eigval σ (u₀ t)) = (eigval k) ^ σ * L (u₀ t) := by
        rw [hL_apply, hL_apply]
        exact repr_fractionalPower_of_memHilbertScale b (fun i ↦ (heig.pos i).le) σ
          (hu₀.2.2.1 t ⟨ht.1, ht.2.le⟩) k
      have hpde1 := congrArg L (hu.2.2.2.2.2 t ⟨ht.1, ht.2.le⟩)
      have hpde2 := congrArg L (hu₀.2.2.2.2.2 t ⟨ht.1, ht.2.le⟩)
      rw [map_add, map_zero, hfp1] at hpde1
      rw [map_add, map_zero, hfp2] at hpde2
      have hy_val : y t = L (u t) - L (u₀ t) := inner_sub_right (b k) (u t) (u₀ t)
      rw [hcap_y, hy_val]
      linear_combination hpde1 - hpde2
    exact scalarMode_unique_of_Ioo hρ0 hρ1 hT hy_cont hy0 hy_diff hy_eq
  intro t ht
  apply sub_eq_zero.mp
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact hmode_zero k t ht

/-- **Theorem 2.2 (Existence and Uniqueness, `main.tex:232-237`)**: for every
$\varphi \in H$, $\rho \in (0, 1)$, $\sigma \in \mathbb{R}$, and $T > 0$, there exists a strong
solution of the forward problem (`IsForwardSolution`), and any two strong solutions coincide on
$[0, T]$. -/
theorem exists_unique_isForwardSolution_on_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ T : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hT : 0 < T) :
    (∃ u, IsForwardSolution b eigval φ ρ σ T u ∧
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0)) (Set.Ioo 0 T)) ∧
    ∀ u₁ u₂, IsForwardSolution b eigval φ ρ σ T u₁ →
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u₁ s - u₁ 0)) (Set.Ioo 0 T) →
      IsForwardSolution b eigval φ ρ σ T u₂ →
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u₂ s - u₂ 0)) (Set.Ioo 0 T) →
      Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  refine ⟨⟨forwardSeries b eigval φ ρ σ,
    forwardSeries_isForwardSolution b heig φ hρ0 hρ1,
    forwardSeries_differentiableOn_riemannLiouvilleIntegral b heig φ hρ0 hρ1⟩, ?_⟩
  intro u₁ u₂ hu₁ hd₁ hu₂ hd₂ t ht
  rw [forward_problem_unique b heig φ hρ0 hρ1 hT hu₁ hd₁ t ht,
    forward_problem_unique b heig φ hρ0 hρ1 hT hu₂ hd₂ t ht]

/-- **Remark 2.3 (`main.tex:243-244`)**: for any initial datum $\varphi \in H$ (such as
$\varphi \in L_2(\Omega)$ for a bounded domain $\Omega$ with Dirichlet Laplacian eigenbasis), the
Fourier–Mittag-Leffler series `forwardSeries b eigval φ ρ σ` is a strong solution satisfying
$u(t) \in D(A^\sigma)$ for every $t \in (0, T]$. -/
theorem exists_unique_strong_forward_solution_with_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (φ : H) {ρ σ T : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u, IsForwardSolution b eigval φ ρ σ T u ∧
      (∀ t ∈ Set.Ioc 0 T, b.MemHilbertScale eigval σ (u t)) ∧
      Set.EqOn u (forwardSeries b eigval φ ρ σ) (Set.Icc 0 T) := by
  have hsol := forwardSeries_isForwardSolution (σ := σ) (T := T) b heig φ hρ0 hρ1
  exact ⟨forwardSeries b eigval φ ρ σ, hsol, hsol.2.2.1, fun _ _ ↦ rfl⟩

end ForwardProblemTheorem

end Papers.arxiv_2404_10403
