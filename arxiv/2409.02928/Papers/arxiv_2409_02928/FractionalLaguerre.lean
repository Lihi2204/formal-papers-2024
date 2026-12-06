module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Riccardo Droghei, Roberto
   Garra, "A note on exact results for Burgers-like equations involving Laguerre derivatives",
   arXiv:2409.02928 (v1), https://arxiv.org/abs/2409.02928. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2409_02928.BurgersLaguerre
public import Papers.arxiv_2409_02928.TricomiLaguerre

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional Burgers-Like and KdV-Like Equations and Three-Parameter Hyper-Bessel Function

Formalizes the Caputo fractional calculus foundations, Example 1, the time-fractional KdV-like
equation, and the definition and convergence of the three-parameter hyper-Bessel function
$\mathcal{W}_{\alpha,\beta,\nu}$ from Section 2 of
"A note on exact results for Burgers-like equations involving Laguerre derivatives"
(`arXiv:2409.02928v1`):
- the Caputo eigenvalue equation ${}^C D_{0^+}^\alpha E_\alpha(w t^\alpha) = w E_\alpha(w t^\alpha)$
  for $\alpha \in (0, 1)$ and $t > 0$, yielding exact Mittag-Leffler solutions
  $u(x, t) = R e^{k x} E_\alpha(-r t^\alpha)$ to the time-fractional Burgers-like equation
  (Example 1, eqs. (2.8)--(2.10)) under $r = k^2$ and to the time-fractional
  KdV-like equation (eq. (2.20)) under $r = k^3$;
- Example 2 (eqs. (2.11)--(2.13)): the 3-parameter hyper-Bessel
  operator
  ${}_t\hat{D}_{\alpha,\beta,\nu} f(t) =
  t^{\alpha - \nu} {}^C D_{0^+}^\beta (s^\nu {}^C D_{0^+}^\alpha f)(t)$
  and multi-index function $\mathcal{W}_{\alpha,\beta,\nu}$, proving absolute convergence of its
  power series and the reduction $\mathcal{W}_{1,1,1}(t) = C_0(-t)$ (see
  `Papers.arxiv_2409_02928.HyperBesselFractional` for the eigenvalue relation, hyper-Bessel
  Burgers solution, and Section 4 fractional Laguerre monomials).

## Main declarations

- `Papers.arxiv_2409_02928.caputoDeriv_zero_const_mul`,
  `Papers.arxiv_2409_02928.caputoDeriv_zero_rpow`,
  `Papers.arxiv_2409_02928.riemannLiouvilleIntegral_zero_tsum_rpow`,
  `Papers.arxiv_2409_02928.caputoDeriv_zero_mittagLefflerOne_mul_rpow`: Caputo power and
  Mittag-Leffler eigenvalue identities for $\alpha \in (0, 1)$ and $t > 0$.
- `Papers.arxiv_2409_02928.timeFractionalBurgersResidual`,
  `Papers.arxiv_2409_02928.timeFractionalBurgers_mittagLeffler_solution`: Example 1
  (eqs. (2.8)--(2.10)) exact Mittag-Leffler solution.
- `Papers.arxiv_2409_02928.timeFractionalKdvResidual`,
  `Papers.arxiv_2409_02928.timeFractionalKdv_mittagLeffler_solution`: time-fractional KdV-like
  equation exact Mittag-Leffler solution (eq. (2.20)).
- `Papers.arxiv_2409_02928.hyperBesselDeriv`, `Papers.arxiv_2409_02928.hyperBesselCoeff`,
  `Papers.arxiv_2409_02928.hyperBesselW`, `Papers.arxiv_2409_02928.hyperBesselW_one_one_one`,
  `Papers.arxiv_2409_02928.summable_norm_hyperBesselW_term`: Example 2 (eqs. (2.11)--(2.13))
  hyper-Bessel operator, series convergence, and $\mathcal{W}_{1,1,1}(t) = C_0(-t)$ reduction.

## Source correspondence

* `main.tex` (Section 2, lines 175--254):
  - Example 1 (eqs. (2.8)--(2.10)):
    `caputoDeriv_zero_mittagLefflerOne_mul_rpow`, `timeFractionalBurgersResidual`,
    `timeFractionalBurgers_mittagLeffler_solution`.
  - Eq. (2.20) time-fractional KdV-like equation: `timeFractionalKdvResidual`,
    `timeFractionalKdv_mittagLeffler_solution`.
  - Example 2 (eqs. (2.11)--(2.13)):
    `hyperBesselDeriv`, `hyperBesselCoeff`, `hyperBesselW`, `hyperBesselW_one_one_one`,
    `summable_norm_hyperBesselW_term`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_02928

/-! ### Caputo Power Rules and Termwise Riemann--Liouville Integration of Power Series -/

/-- Homogeneity of `MeasureTheory.caputoDeriv α 0` under real scalar multiplication. -/
theorem caputoDeriv_zero_const_mul (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.caputoDeriv α 0 (fun s : ℝ ↦ c * f s) t =
      c * MeasureTheory.caputoDeriv α 0 f t := by
  rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
  have hd : deriv (fun s : ℝ ↦ c * f s) = c • deriv f := by
    ext s
    exact deriv_const_mul_field c
  rw [hd, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]

/-- Power-law Caputo derivative on $(0, \infty)$: for $\alpha < 1$, $\gamma > 0$, and $t > 0$,
$({}^C D_{0^+}^\alpha (s \mapsto s^\gamma))(t) =
\frac{\Gamma(\gamma + 1)}{\Gamma(\gamma + 1 - \alpha)} t^{\gamma - \alpha}$. -/
theorem caputoDeriv_zero_rpow {α γ t : ℝ} (hα1 : α < 1) (hγ : 0 < γ) (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (fun s : ℝ ↦ s ^ γ) t =
      Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α) * t ^ (γ - α) := by
  simpa using MeasureTheory.caputoDeriv_sub_rpow hα1 hγ ht

private lemma integrableOn_rlKernel_mul_rpow {δ γ x : ℝ}
    (hδ : 0 < δ) (hγ : -1 < γ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ ((x - t) ^ (δ - 1) / Real.Gamma δ) * t ^ γ) (Ioo 0 x) := by
  have hhalf : 0 < x / 2 := half_pos hx
  have hx2 : x / 2 < x := half_lt_self hx
  have hunion : Ioo 0 x = Ioc 0 (x / 2) ∪ Ioo (x / 2) x :=
    (Ioc_union_Ioo_eq_Ioo hhalf.le hx2).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hbase : IntervalIntegrable (fun t : ℝ ↦ t ^ γ) volume 0 (x / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hγ
    have hbase_ioc : IntegrableOn (fun t : ℝ ↦ t ^ γ) (Ioc 0 (x / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf.le).mp hbase
    have hcont : ContinuousOn (fun t : ℝ ↦ (x - t) ^ (δ - 1) / Real.Gamma δ) (Icc 0 (x / 2)) := by
      refine (ContinuousOn.rpow_const ((continuousOn_const (s := Icc 0 (x / 2))).sub
        continuousOn_id) fun t ht ↦ Or.inl ?_).div_const _
      dsimp
      linarith [ht.2, hx2]
    exact (hbase_ioc.mul_continuousOn_of_subset
      hcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ mul_comm _ _) measurableSet_Ioc
  · have hsub0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (δ - 1)) volume 0 (x - x / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hsub1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (δ - 1)) volume (x / 2) x := by
      simpa [sub_self] using (hsub0.comp_sub_left x).symm
    have hsub_ioo : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (δ - 1) / Real.Gamma δ) (Ioo (x / 2) x) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx2.le).mp hsub1).div_const _
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Icc (x / 2) x) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (hhalf.trans_le ht.1).ne'
    exact hsub_ioo.mul_continuousOn_of_subset
      hcont measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

theorem riemannLiouvilleIntegral_zero_tsum_rpow {δ x : ℝ} {γ : ℕ → ℝ} {a : ℕ → ℝ}
    {g : ℝ → ℝ} (hδ : 0 < δ) (hx : 0 < x)
    (hγ_mono : Monotone γ) (hγ0 : -1 < γ 0)
    (ha : Summable fun m : ℕ ↦ |a m| * x ^ (γ m + 1))
    (hg : ∀ t ∈ Ioo 0 x, g t = ∑' m : ℕ, a m * t ^ (γ m)) :
    HasSum
      (fun m : ℕ ↦ a m * (Real.Gamma (γ m + 1) / Real.Gamma (γ m + 1 + δ) * x ^ (γ m + δ)))
      (MeasureTheory.riemannLiouvilleIntegral δ 0 g x) := by
  let b : ℕ → ℝ := fun m ↦ |a m| * x ^ (γ m - γ 0)
  have hxpow_pos : 0 < x ^ (γ 0 + 1) := Real.rpow_pos_of_pos hx _
  have hb : Summable b := by
    refine (ha.div_const (x ^ (γ 0 + 1))).congr fun m ↦ ?_
    dsimp only [b]
    rw [mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  have hterm_le : ∀ t ∈ Ioo 0 x, ∀ m : ℕ, |a m * t ^ (γ m)| ≤ b m * t ^ (γ 0) := by
    intro t ht m
    have hgm : 0 ≤ γ m - γ 0 := sub_nonneg.mpr (hγ_mono (Nat.zero_le m))
    have hpow : t ^ (γ m) = t ^ (γ m - γ 0) * t ^ (γ 0) := by
      rw [← Real.rpow_add ht.1, sub_add_cancel]
    have hle : t ^ (γ m - γ 0) ≤ x ^ (γ m - γ 0) :=
      Real.rpow_le_rpow ht.1.le ht.2.le hgm
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), hpow]
    dsimp only [b]
    calc |a m| * (t ^ (γ m - γ 0) * t ^ (γ 0))
        = (|a m| * t ^ (γ m - γ 0)) * t ^ (γ 0) := by ring
      _ ≤ (|a m| * x ^ (γ m - γ 0)) * t ^ (γ 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
            (Real.rpow_nonneg ht.1.le _)
  have hsum_t : ∀ t ∈ Ioo 0 x, Summable fun m : ℕ ↦ a m * t ^ (γ m) := by
    intro t ht
    refine Summable.of_norm_bounded (hb.mul_right (t ^ (γ 0))) fun m ↦ ?_
    rw [Real.norm_eq_abs]
    exact hterm_le t ht m
  let φ₀ : ℝ → ℝ := fun t ↦ ((x - t) ^ (δ - 1) / Real.Gamma δ) * t ^ (γ 0)
  have hφ₀_int : IntegrableOn φ₀ (Ioo 0 x) := integrableOn_rlKernel_mul_rpow hδ hγ0 hx
  have hφ₀_nn : ∀ t ∈ Ioo 0 x, 0 ≤ φ₀ t := by
    intro t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    have hG : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
    dsimp only [φ₀]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hxt.le _) hG.le) (Real.rpow_nonneg ht.1.le _)
  let M₀ : ℝ := ∫ t in Ioo 0 x, φ₀ t
  have hM₀_nn : 0 ≤ M₀ := setIntegral_nonneg measurableSet_Ioo hφ₀_nn
  let φ : ℕ → ℝ → ℝ := fun m t ↦ ((x - t) ^ (δ - 1) / Real.Gamma δ) * (a m * t ^ (γ m))
  have hφ_int : ∀ m : ℕ, IntegrableOn (φ m) (Ioo 0 x) := by
    intro m
    refine (hφ₀_int.const_mul (b m)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo 0 x)).sub
        continuousOn_id) fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne').div_const _).mul ?_
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hxt : 0 < x - t := sub_pos.mpr ht.2
      have hG : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
      dsimp only [φ, φ₀]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxt _),
        abs_of_pos hG]
      calc (x - t) ^ (δ - 1) / Real.Gamma δ * |a m * t ^ (γ m)|
          ≤ (x - t) ^ (δ - 1) / Real.Gamma δ * (b m * t ^ (γ 0)) := by
            gcongr
            exact hterm_le t ht m
        _ = b m * (((x - t) ^ (δ - 1) / Real.Gamma δ) * t ^ (γ 0)) := by ring
  let c : ℕ → ℝ := fun m ↦
    a m * (Real.Gamma (γ m + 1) / Real.Gamma (γ m + 1 + δ) * x ^ (γ m + δ))
  have hφ_eq_c : ∀ m : ℕ, (∫ t in Ioo 0 x, φ m t) = c m := by
    intro m
    have hterm := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
      (a := 0) (β := γ m) hδ (by linarith [hγ0, hγ_mono (Nat.zero_le m)]) hx
    simp only [sub_zero] at hterm
    have hsmul := MeasureTheory.riemannLiouvilleIntegral_const_smul
      δ 0 (a m) (fun t : ℝ ↦ t ^ (γ m)) x
    rw [smul_eq_mul, hterm, show δ + γ m + 1 = γ m + 1 + δ by ring,
      show δ + γ m = γ m + δ by ring] at hsmul
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hsmul
    refine (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_).trans hsmul
    dsimp only [φ]
    simp only [Pi.smul_apply, smul_eq_mul]
  let ψ : ℝ → ℝ := fun t ↦ ((x - t) ^ (δ - 1) / Real.Gamma δ) * g t
  have hψ_int : IntegrableOn ψ (Ioo 0 x) := by
    refine (hφ₀_int.const_mul (∑' m : ℕ, b m)).mono' ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun N ↦ (Finset.aestronglyMeasurable_sum (Finset.range N) fun m _ ↦
          (hφ_int m).aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hlim := ((hsum_t t ht).hasSum.tendsto_sum_nat).const_mul
        ((x - t) ^ (δ - 1) / Real.Gamma δ)
      simpa [ψ, φ, Finset.mul_sum, hg t ht] using hlim
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hxt : 0 < x - t := sub_pos.mpr ht.2
      have hG : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
      have hg_bd : |g t| ≤ (∑' m : ℕ, b m) * t ^ (γ 0) := by
        rw [hg t ht]
        calc |∑' m : ℕ, a m * t ^ (γ m)|
            ≤ ∑' m : ℕ, |a m * t ^ (γ m)| := norm_tsum_le_tsum_norm (hsum_t t ht).norm
          _ ≤ ∑' m : ℕ, b m * t ^ (γ 0) :=
              (hsum_t t ht).norm.tsum_mono (hb.mul_right (t ^ (γ 0))) (hterm_le t ht)
          _ = (∑' m : ℕ, b m) * t ^ (γ 0) := tsum_mul_right
      dsimp only [ψ, φ₀]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxt _),
        abs_of_pos hG]
      calc (x - t) ^ (δ - 1) / Real.Gamma δ * |g t|
          ≤ (x - t) ^ (δ - 1) / Real.Gamma δ * ((∑' m : ℕ, b m) * t ^ (γ 0)) := by gcongr
        _ = (∑' m : ℕ, b m) * (((x - t) ^ (δ - 1) / Real.Gamma δ) * t ^ (γ 0)) := by ring
  have hc_sum : Summable c := by
    refine Summable.of_norm_bounded (hb.mul_right M₀) fun m ↦ ?_
    rw [← hφ_eq_c m]
    calc ‖∫ t in Ioo 0 x, φ m t‖
        ≤ ∫ t in Ioo 0 x, b m * φ₀ t := by
          refine norm_integral_le_of_norm_le (hφ₀_int.const_mul (b m)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hxt : 0 < x - t := sub_pos.mpr ht.2
          have hG : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
          dsimp only [φ, φ₀]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxt _),
            abs_of_pos hG]
          calc (x - t) ^ (δ - 1) / Real.Gamma δ * |a m * t ^ (γ m)|
              ≤ (x - t) ^ (δ - 1) / Real.Gamma δ * (b m * t ^ (γ 0)) := by
                gcongr
                exact hterm_le t ht m
            _ = b m * (((x - t) ^ (δ - 1) / Real.Gamma δ) * t ^ (γ 0)) := by ring
      _ = b m * M₀ := integral_const_mul _ _
  have htail_tendsto : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, b (N + k)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∑' k : ℕ, b (N + k)) =
        fun N : ℕ ↦ (∑' m : ℕ, b m) - ∑ m ∈ Finset.range N, b m := by
      ext N
      have h := hb.sum_add_tsum_nat_add N
      have hshift : (∑' k : ℕ, b (k + N)) = ∑' k : ℕ, b (N + k) := by
        congr 1
        ext k
        rw [Nat.add_comm]
      linarith
    rw [heq]
    simpa using (tendsto_const_nhds (x := ∑' m : ℕ, b m)).sub hb.hasSum.tendsto_sum_nat
  have hpart_tendsto : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, c m) atTop
      (𝓝 (MeasureTheory.riemannLiouvilleIntegral δ 0 g x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using htail_tendsto.mul_const M₀)
    have hsum_pair : IntegrableOn (fun t ↦ ∑ m ∈ Finset.range N, φ m t) (Ioo 0 x) ∧
        (∑ m ∈ Finset.range N, c m) = ∫ t in Ioo 0 x, ∑ m ∈ Finset.range N, φ m t := by
      induction N with
      | zero => exact ⟨by simp, by simp⟩
      | succ k ih =>
        have hsum_fn : (fun t ↦ ∑ m ∈ Finset.range (k + 1), φ m t) =
            (fun t ↦ ∑ m ∈ Finset.range k, φ m t) + φ k := by
          ext t
          exact Finset.sum_range_succ _ k
        refine ⟨?_, ?_⟩
        · rw [hsum_fn]
          exact ih.1.add (hφ_int k)
        · rw [Finset.sum_range_succ, ih.2, ← hφ_eq_c k, ← integral_add ih.1 (hφ_int k)]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          exact (Finset.sum_range_succ (fun m ↦ φ m t) k).symm
    have hdiff : (∑ m ∈ Finset.range N, c m) - MeasureTheory.riemannLiouvilleIntegral δ 0 g x =
        ∫ t in Ioo 0 x, ((∑ m ∈ Finset.range N, φ m t) - ψ t) := by
      have hrl : MeasureTheory.riemannLiouvilleIntegral δ 0 g x = ∫ t in Ioo 0 x, ψ t := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [ψ]
        rw [smul_eq_mul]
      rw [hsum_pair.2, hrl, ← integral_sub hsum_pair.1 hψ_int]
    rw [hdiff]
    calc ‖∫ t in Ioo 0 x, ((∑ m ∈ Finset.range N, φ m t) - ψ t)‖
        ≤ ∫ t in Ioo 0 x, (∑' k : ℕ, b (N + k)) * φ₀ t := by
          refine norm_integral_le_of_norm_le (hφ₀_int.const_mul (∑' k : ℕ, b (N + k))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hxt : 0 < x - t := sub_pos.mpr ht.2
          have hG : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
          have htail_eq : g t - ∑ m ∈ Finset.range N, a m * t ^ (γ m) =
              ∑' k : ℕ, a (N + k) * t ^ (γ (N + k)) := by
            rw [hg t ht, ← (hsum_t t ht).sum_add_tsum_nat_add N]
            have hshift : (∑' i : ℕ, a (i + N) * t ^ (γ (i + N))) =
                ∑' k : ℕ, a (N + k) * t ^ (γ (N + k)) := by
              congr 1
              ext k
              rw [Nat.add_comm]
            linarith
          have htail_bd : |g t - ∑ m ∈ Finset.range N, a m * t ^ (γ m)| ≤
              (∑' k : ℕ, b (N + k)) * t ^ (γ 0) := by
            rw [htail_eq]
            have hnorm_sum : |∑' k : ℕ, a (N + k) * t ^ (γ (N + k))| ≤
                ∑' k : ℕ, |a (N + k) * t ^ (γ (N + k))| := by
              simpa [Real.norm_eq_abs] using
                norm_tsum_le_tsum_norm ((hsum_t t ht).comp_injective (add_right_injective N)).norm
            have hmono_sum : (∑' k : ℕ, |a (N + k) * t ^ (γ (N + k))|) ≤
                ∑' k : ℕ, b (N + k) * t ^ (γ 0) := by
              refine (((hsum_t t ht).comp_injective (add_right_injective N)).norm).tsum_mono
                ((hb.comp_injective (add_right_injective N)).mul_right (t ^ (γ 0))) ?_
              intro k
              simpa [Real.norm_eq_abs] using hterm_le t ht (N + k)
            exact hnorm_sum.trans (hmono_sum.trans_eq tsum_mul_right)
          have hsub_eq : (∑ m ∈ Finset.range N, φ m t) - ψ t =
              -((x - t) ^ (δ - 1) / Real.Gamma δ) *
                (g t - ∑ m ∈ Finset.range N, a m * t ^ (γ m)) := by
            dsimp only [φ, ψ]
            rw [← Finset.mul_sum]
            ring
          rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hxt _), abs_of_pos hG]
          dsimp only [φ₀]
          calc (x - t) ^ (δ - 1) / Real.Gamma δ * |g t - ∑ m ∈ Finset.range N, a m * t ^ (γ m)|
              ≤ (x - t) ^ (δ - 1) / Real.Gamma δ * ((∑' k : ℕ, b (N + k)) * t ^ (γ 0)) := by
                gcongr
            _ = (∑' k : ℕ, b (N + k)) * (((x - t) ^ (δ - 1) / Real.Gamma δ) * t ^ (γ 0)) := by
                ring
      _ = (∑' k : ℕ, b (N + k)) * M₀ := integral_const_mul _ _
  have heq_lim := tendsto_nhds_unique hc_sum.hasSum.tendsto_sum_nat hpart_tendsto
  rw [← heq_lim]
  exact hc_sum.hasSum

/-! ### One-Parameter Mittag-Leffler Eigenvalue & Time-Fractional PDEs (Example 1) -/

/-- **Caputo eigenvalue equation for the one-parameter Mittag-Leffler function**:
for $\alpha \in (0, 1)$, $w \in \mathbb{R}$, and $t > 0$,
$({}^C D_{0^+}^\alpha (s \mapsto E_\alpha(w s^\alpha)))(t) = w E_\alpha(w t^\alpha)$. -/
theorem caputoDeriv_zero_mittagLefflerOne_mul_rpow {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ) (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (fun s : ℝ ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      w * Real.mittagLefflerOne α (w * t ^ α) := by
  rw [MeasureTheory.caputoDeriv_def]
  let γ : ℕ → ℝ := fun m ↦ α * ((m + 1 : ℕ) : ℝ) - 1
  let a : ℕ → ℝ := fun m ↦ w ^ (m + 1) / Real.Gamma (α * (m : ℝ) + α)
  have hγ_mono : Monotone γ := by
    intro m n hmn
    dsimp only [γ]
    have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    nlinarith
  have hγ0 : -1 < γ 0 := by
    dsimp only [γ]
    push_cast
    linarith
  have ha : Summable fun m : ℕ ↦ |a m| * t ^ (γ m + 1) := by
    have hs := (Real.summable_norm_prabhakar_term hα0 α 1 (|w| * t ^ α)).mul_left (|w| * t ^ α)
    refine hs.congr fun m ↦ ?_
    dsimp only [a, γ]
    have hG : 0 < Real.Gamma (α * (m : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
    have hpow : t ^ (α * ((m + 1 : ℕ) : ℝ) - 1 + 1) = (t ^ α) ^ (m + 1) := by
      rw [sub_add_cancel, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
    have hnn : 0 ≤ |w| ^ m * (t ^ α) ^ m := by positivity
    rw [ascPochhammer_eval_one, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hG, hpow,
      pow_succ', pow_succ', mul_pow, abs_mul, abs_of_nonneg hnn]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [abs_of_pos (by positivity :
      0 < (m.factorial : ℝ) / ((m.factorial : ℝ) * Real.Gamma (α * (m : ℝ) + α)))]
    field_simp [hfac, hG.ne']
  have hg : ∀ s ∈ Ioo 0 t,
      deriv (fun u : ℝ ↦ Real.mittagLefflerOne α (w * u ^ α)) s =
        ∑' m : ℕ, a m * s ^ (γ m) := by
    intro s hs
    rw [(Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hs.1).deriv,
      ← (Real.hasSum_mittagLeffler hα0 α (w * s ^ α)).tsum_eq, ← tsum_mul_left]
    congr 1
    ext m
    dsimp only [a, γ]
    have hpow : s ^ (α - 1) * (s ^ α) ^ m = s ^ (α * ((m + 1 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1]
      congr 1
      push_cast
      ring
    rw [mul_pow, pow_succ']
    calc w * s ^ (α - 1) * ((w ^ m * (s ^ α) ^ m) / Real.Gamma (α * (m : ℝ) + α))
        = (w * w ^ m / Real.Gamma (α * (m : ℝ) + α)) * (s ^ (α - 1) * (s ^ α) ^ m) := by ring
      _ = (w * w ^ m / Real.Gamma (α * (m : ℝ) + α)) * s ^ (α * ((m + 1 : ℕ) : ℝ) - 1) := by
          rw [hpow]
  have hsum := riemannLiouvilleIntegral_zero_tsum_rpow
    (by linarith : 0 < 1 - α) ht hγ_mono hγ0 ha hg
  have hrhs := ((Real.hasSum_mittagLeffler hα0 1 (w * t ^ α)).mul_left w)
  have hterm_eq : (fun m : ℕ ↦
      a m * (Real.Gamma (γ m + 1) / Real.Gamma (γ m + 1 + (1 - α)) * t ^ (γ m + (1 - α)))) =
      fun m : ℕ ↦ w * ((w * t ^ α) ^ m / Real.Gamma (α * (m : ℝ) + 1)) := by
    ext m
    dsimp only [a, γ]
    have h1 : α * ((m + 1 : ℕ) : ℝ) - 1 + 1 = α * (m : ℝ) + α := by
      push_cast
      ring
    have h2 : α * (m : ℝ) + α + (1 - α) = α * (m : ℝ) + 1 := by
      ring
    have h3 : t ^ (α * ((m + 1 : ℕ) : ℝ) - 1 + (1 - α)) = (t ^ α) ^ m := by
      rw [show α * ((m + 1 : ℕ) : ℝ) - 1 + (1 - α) = α * (m : ℝ) by push_cast; ring,
        ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
    have hG_ne : Real.Gamma (α * (m : ℝ) + α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [h1, h2, h3, pow_succ', mul_pow]
    field_simp [hG_ne]
  rw [hterm_eq] at hsum
  exact hsum.unique hrhs

/-- PDE residual of the time-fractional Burgers-like equation
${}^C D_{0^+}^\alpha u + \left(\frac{2 u_x}{u}\right) u_x - u_{xx}$
(Example 1, eq. (2.8)). -/
@[nolint defsWithUnderscore]
noncomputable def timeFractionalBurgersResidual
    (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  operatorBurgersResidual (MeasureTheory.caputoDeriv α 0) u x t

/-- Definitional unfolding of `timeFractionalBurgersResidual`. -/
lemma timeFractionalBurgersResidual_def (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeFractionalBurgersResidual α u x t =
      MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
        (2 * deriv (fun y ↦ u y t) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (fun y ↦ u y t)) x := by
  rw [timeFractionalBurgersResidual, operatorBurgersResidual_def]

/-- **Example 1 (eqs. (2.8)--(2.10))**: for $\alpha \in (0, 1)$ and $t > 0$,
$u(x, t) = R e^{k x} E_\alpha(-r t^\alpha)$ solves the time-fractional Burgers-like equation
${}^C D_{0^+}^\alpha u + (2 u_x / u) u_x - u_{xx} = 0$ under $r = k^2$
(whenever $R \ne 0$ and $E_\alpha(-r t^\alpha) \ne 0$). -/
theorem timeFractionalBurgers_mittagLeffler_solution {α R k r t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hR : R ≠ 0) (hE : Real.mittagLefflerOne α (-r * t ^ α) ≠ 0)
    (hr : r = k ^ 2) (x : ℝ) :
    timeFractionalBurgersResidual α
      (fun y s ↦ R * Real.exp (k * y) * Real.mittagLefflerOne α (-r * s ^ α)) x t = 0 := by
  subst hr
  rw [timeFractionalBurgersResidual_def]
  have hCt : MeasureTheory.caputoDeriv α 0
      (fun s ↦ R * Real.exp (k * x) * Real.mittagLefflerOne α (-(k ^ 2) * s ^ α)) t =
      (R * Real.exp (k * x)) * (-(k ^ 2) * Real.mittagLefflerOne α (-(k ^ 2) * t ^ α)) := by
    rw [caputoDeriv_zero_const_mul,
      caputoDeriv_zero_mittagLefflerOne_mul_rpow hα0 hα1 (-(k ^ 2)) ht]
  let c : ℝ := R * Real.mittagLefflerOne α (-(k ^ 2) * t ^ α)
  have hfun_x : (fun y ↦ R * Real.exp (k * y) * Real.mittagLefflerOne α (-(k ^ 2) * t ^ α)) =
      fun y ↦ c * Real.exp (k * y) := by
    ext y
    dsimp only [c]
    ring
  have hdx : deriv (fun y ↦ c * Real.exp (k * y)) x = k * (c * Real.exp (k * x)) := by
    have hd : HasDerivAt (fun y : ℝ ↦ c * Real.exp (k * y)) (k * (c * Real.exp (k * x))) x :=
      ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul c
        |>.congr_deriv (by ring)
    exact hd.deriv
  have hdxx : deriv (deriv (fun y ↦ c * Real.exp (k * y))) x =
      k ^ 2 * (c * Real.exp (k * x)) := by
    have hd1 : deriv (fun y ↦ c * Real.exp (k * y)) =
        fun y : ℝ ↦ (k * c) * Real.exp (k * y) := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ c * Real.exp (k * z)) ((k * c) * Real.exp (k * y)) y :=
        ((Real.hasDerivAt_exp (k * y)).comp y ((hasDerivAt_id' y).const_mul k)).const_mul c
          |>.congr_deriv (by ring)
      exact hd.deriv
    have hd2 : HasDerivAt (fun y ↦ (k * c) * Real.exp (k * y))
        (k ^ 2 * (c * Real.exp (k * x))) x :=
      ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul (k * c)
        |>.congr_deriv (by ring)
    rw [hd1, hd2.deriv]
  have hu_ne : R * Real.exp (k * x) * Real.mittagLefflerOne α (-(k ^ 2) * t ^ α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR (Real.exp_ne_zero _)) hE
  rw [hCt, hfun_x, hdx, hdxx]
  dsimp only [c]
  field_simp [hu_ne]
  ring

/-- PDE residual of the time-fractional Korteweg--de Vries-like equation
${}^C D_{0^+}^\alpha u + \left(\frac{2 u_{xx}}{u}\right) u_x - u_{xxx}$ (eq. (2.20)). -/
@[nolint defsWithUnderscore]
noncomputable def timeFractionalKdvResidual
    (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  operatorKdvResidual (MeasureTheory.caputoDeriv α 0) u x t

/-- Definitional unfolding of `timeFractionalKdvResidual`. -/
lemma timeFractionalKdvResidual_def (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeFractionalKdvResidual α u x t =
      MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
        (2 * deriv (deriv (fun y ↦ u y t)) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (deriv (fun y ↦ u y t))) x := by
  rw [timeFractionalKdvResidual, operatorKdvResidual_def]

/-- Exact Mittag-Leffler solution $u(x, t) = R e^{k x} E_\alpha(-r t^\alpha)$ to the
time-fractional KdV-like equation ${}^C D_{0^+}^\alpha u + (2 u_{xx} / u) u_x - u_{xxx} = 0$
for $\alpha \in (0, 1)$ and $t > 0$ under $r = k^3$ (eq. (2.20)). -/
theorem timeFractionalKdv_mittagLeffler_solution {α R k r t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hR : R ≠ 0) (hE : Real.mittagLefflerOne α (-r * t ^ α) ≠ 0)
    (hr : r = k ^ 3) (x : ℝ) :
    timeFractionalKdvResidual α
      (fun y s ↦ R * Real.exp (k * y) * Real.mittagLefflerOne α (-r * s ^ α)) x t = 0 := by
  subst hr
  rw [timeFractionalKdvResidual_def]
  have hCt : MeasureTheory.caputoDeriv α 0
      (fun s ↦ R * Real.exp (k * x) * Real.mittagLefflerOne α (-(k ^ 3) * s ^ α)) t =
      (R * Real.exp (k * x)) * (-(k ^ 3) * Real.mittagLefflerOne α (-(k ^ 3) * t ^ α)) := by
    rw [caputoDeriv_zero_const_mul,
      caputoDeriv_zero_mittagLefflerOne_mul_rpow hα0 hα1 (-(k ^ 3)) ht]
  let c : ℝ := R * Real.mittagLefflerOne α (-(k ^ 3) * t ^ α)
  have hfun_x : (fun y ↦ R * Real.exp (k * y) * Real.mittagLefflerOne α (-(k ^ 3) * t ^ α)) =
      fun y ↦ c * Real.exp (k * y) := by
    ext y
    dsimp only [c]
    ring
  have hd1 : deriv (fun y : ℝ ↦ c * Real.exp (k * y)) =
      fun y : ℝ ↦ (k * c) * Real.exp (k * y) := by
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ c * Real.exp (k * z)) ((k * c) * Real.exp (k * y)) y :=
      ((Real.hasDerivAt_exp (k * y)).comp y ((hasDerivAt_id' y).const_mul k)).const_mul c
        |>.congr_deriv (by ring)
    exact hd.deriv
  have hd2 : deriv (deriv (fun y : ℝ ↦ c * Real.exp (k * y))) =
      fun y : ℝ ↦ (k ^ 2 * c) * Real.exp (k * y) := by
    ext y
    rw [hd1]
    have hd : HasDerivAt (fun z : ℝ ↦ (k * c) * Real.exp (k * z))
        ((k ^ 2 * c) * Real.exp (k * y)) y :=
      ((Real.hasDerivAt_exp (k * y)).comp y ((hasDerivAt_id' y).const_mul k)).const_mul (k * c)
        |>.congr_deriv (by ring)
    exact hd.deriv
  have hd3 : deriv (deriv (deriv (fun y : ℝ ↦ c * Real.exp (k * y)))) x =
      (k ^ 3 * c) * Real.exp (k * x) := by
    rw [hd2]
    have hd : HasDerivAt (fun z : ℝ ↦ (k ^ 2 * c) * Real.exp (k * z))
        ((k ^ 3 * c) * Real.exp (k * x)) x :=
      ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul
        (k ^ 2 * c) |>.congr_deriv (by ring)
    exact hd.deriv
  have hu_ne : R * Real.exp (k * x) * Real.mittagLefflerOne α (-(k ^ 3) * t ^ α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR (Real.exp_ne_zero _)) hE
  rw [hCt, hfun_x, hd3, hd2, hd1]
  dsimp only [c]
  field_simp [hu_ne]
  ring

/-! ### Three-Parameter Hyper-Bessel Operator and $\mathcal{W}_{\alpha,\beta,\nu}$ (Example 2) -/

/-- Three-parameter hyper-Bessel fractional differential operator
${}_t\hat{D}_{\alpha,\beta,\nu} f(t) =
t^{\alpha - \nu} \, {}^C D_{0^+}^\beta \bigl(s \mapsto s^\nu \, {}^C D_{0^+}^\alpha f(s)\bigr)(t)$
(Example 2, eq. (2.11)). -/
@[nolint defsWithUnderscore]
noncomputable def hyperBesselDeriv (α β ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (α - ν) *
    MeasureTheory.caputoDeriv β 0 (fun s : ℝ ↦ s ^ ν * MeasureTheory.caputoDeriv α 0 f s) t

/-- Definitional unfolding of `hyperBesselDeriv`. -/
lemma hyperBesselDeriv_def (α β ν : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hyperBesselDeriv α β ν f t =
      t ^ (α - ν) *
        MeasureTheory.caputoDeriv β 0
          (fun s : ℝ ↦ s ^ ν * MeasureTheory.caputoDeriv α 0 f s) t := by
  rfl

/-- Power-series coefficients of the multi-index special function $\mathcal{W}_{\alpha,\beta,\nu}$
(Example 2). -/
@[nolint defsWithUnderscore]
noncomputable def hyperBesselCoeff (α β ν : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 k, Real.Gamma (β * (i : ℝ) + 1 - α) / Real.Gamma (β * (i : ℝ) + 1)) /
    Real.Gamma (β * (k : ℝ) + 1 - α + ν)

/-- Definitional unfolding of `hyperBesselCoeff`. -/
lemma hyperBesselCoeff_def (α β ν : ℝ) (k : ℕ) :
    hyperBesselCoeff α β ν k =
      (∏ i ∈ Finset.Icc 1 k, Real.Gamma (β * (i : ℝ) + 1 - α) / Real.Gamma (β * (i : ℝ) + 1)) /
        Real.Gamma (β * (k : ℝ) + 1 - α + ν) := by rfl

/-- Three-parameter multi-index hyper-Bessel function
$\mathcal{W}_{\alpha,\beta,\nu}(z) = \sum_{k=0}^\infty
\left(\prod_{i=1}^k \frac{\Gamma(\beta i + 1 - \alpha)}{\Gamma(\beta i + 1)}\right)
\frac{z^k}{\Gamma(\beta k + 1 - \alpha + \nu)}$ (Example 2). -/
@[nolint defsWithUnderscore]
noncomputable def hyperBesselW (α β ν z : ℝ) : ℝ :=
  ∑' k : ℕ, hyperBesselCoeff α β ν k * z ^ k

/-- Definitional unfolding of `hyperBesselW`. -/
lemma hyperBesselW_def (α β ν z : ℝ) :
    hyperBesselW α β ν z = ∑' k : ℕ, hyperBesselCoeff α β ν k * z ^ k := by rfl

/-- Reduction $\mathcal{W}_{1, 1, 1}(t) = C_0(-t)$ to the zeroth-order Tricomi function
(Example 2). -/
theorem hyperBesselW_one_one_one (t : ℝ) : hyperBesselW 1 1 1 t = tricomiC0 (-t) := by
  rw [hyperBesselW_def, tricomiC0_def]
  congr 1
  ext k
  have hprod : (∏ i ∈ Finset.Icc 1 k,
      Real.Gamma (1 * (i : ℝ) + 1 - 1) / Real.Gamma (1 * (i : ℝ) + 1)) =
      (k.factorial : ℝ)⁻¹ := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, Nat.cast_mul,
        mul_inv]
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hG_ne : Real.Gamma ((m + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have h1 : 1 * ((m + 1 : ℕ) : ℝ) + 1 - 1 = ((m + 1 : ℕ) : ℝ) := by ring
      have h2 : 1 * ((m + 1 : ℕ) : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) + 1 := by ring
      rw [h1, h2, Real.Gamma_add_one hm1_ne]
      field_simp [hm1_ne, hG_ne]
  have hG_den : Real.Gamma (1 * (k : ℝ) + 1 - 1 + 1) = (k.factorial : ℝ) := by
    rw [show 1 * (k : ℝ) + 1 - 1 + 1 = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  rw [hyperBesselCoeff_def, hprod, hG_den, show -t = -1 * t by ring, mul_pow]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfac]
  rw [← pow_mul, mul_comm k 2, pow_mul]
  norm_num

private lemma gamma_ratio_le_exp_two_add_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.Gamma a / Real.Gamma b ≤ Real.exp 2 + 1 := by
  have hb : 1 ≤ b := ha.trans hab
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hGb_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb_pos
  have hGa_le : Real.Gamma a ≤ 1 + Real.Gamma b := by
    rw [Real.Gamma_eq_integral ha_pos, Real.Gamma_eq_integral hb_pos]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi_same
    conv_lhs =>
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        ((Real.GammaIntegral_convergent ha_pos).mono_set Ioc_subset_Ioi_self)
        ((Real.GammaIntegral_convergent ha_pos).mono_set (Ioi_subset_Ioi zero_le_one))]
    have h1 : (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (a - 1)) ≤ 1 := by
      calc (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (a - 1))
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on
              ((Real.GammaIntegral_convergent ha_pos).mono_set Ioc_subset_Ioi_self)
              (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦ ?_
            have hx1 : x ^ (a - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith)
            have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
            nlinarith [Real.rpow_nonneg hx.1.le (a - 1), Real.exp_pos (-x)]
        _ = 1 := by simp
    have h2 : (∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ (a - 1)) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (b - 1) := by
      calc (∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ (a - 1))
          ≤ ∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ (b - 1) := by
            refine setIntegral_mono_on
              ((Real.GammaIntegral_convergent ha_pos).mono_set (Ioi_subset_Ioi zero_le_one))
              ((Real.GammaIntegral_convergent hb_pos).mono_set (Ioi_subset_Ioi zero_le_one))
              measurableSet_Ioi fun x hx ↦ ?_
            have hx_ge : 1 ≤ x := (mem_Ioi.mp hx).le
            have hpow : x ^ (a - 1) ≤ x ^ (b - 1) :=
              Real.rpow_le_rpow_of_exponent_le hx_ge (by linarith)
            exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-x)).le
        _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (b - 1) := by
            refine setIntegral_mono_set (Real.GammaIntegral_convergent hb_pos) ?_
              (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx0 : 0 < x := mem_Ioi.mp hx
            exact mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le _)
    linarith
  have hGb_ge : Real.exp (-2) ≤ Real.Gamma b := by
    rw [Real.Gamma_eq_integral hb_pos]
    calc Real.exp (-2) = ∫ _ in Ioc (1 : ℝ) 2, Real.exp (-2) := by norm_num
      _ ≤ ∫ x in Ioc (1 : ℝ) 2, Real.exp (-x) * x ^ (b - 1) := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            ((Real.GammaIntegral_convergent hb_pos).mono_set
              (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
            measurableSet_Ioc fun x hx ↦ ?_
          have hx_ge : 1 ≤ x := hx.1.le
          have hpow1 : 1 ≤ x ^ (b - 1) := Real.one_le_rpow hx_ge (by linarith)
          have hexp_ge : Real.exp (-2) ≤ Real.exp (-x) :=
            Real.exp_le_exp.mpr (by linarith [hx.2])
          nlinarith [Real.exp_pos (-2)]
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (b - 1) := by
          refine setIntegral_mono_set (Real.GammaIntegral_convergent hb_pos) ?_
            (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := mem_Ioi.mp hx
          exact mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le _)
  rw [div_le_iff₀ hGb_pos]
  have h1_le : 1 ≤ Real.exp 2 * Real.Gamma b := by
    calc (1 : ℝ) = Real.exp 2 * Real.exp (-2) := by
          rw [← Real.exp_add]
          simp
      _ ≤ Real.exp 2 * Real.Gamma b := mul_le_mul_of_nonneg_left hGb_ge (Real.exp_pos 2).le
  linarith

/-- Absolute summability of the series defining `hyperBesselW α β ν z` for $\alpha \in (0, 1)$ and
$\beta > 0$. -/
theorem summable_norm_hyperBesselW_term {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ν z : ℝ) :
    Summable fun k : ℕ ↦ ‖hyperBesselCoeff α β ν k * z ^ k‖ := by
  let C : ℝ := Real.exp 2 + 1
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / β)
  have hN_ge : 1 ≤ β * (N : ℝ) := by
    rw [div_le_iff₀ hβ] at hN
    linarith
  let R₀ : ℝ :=
    (∑ i ∈ Finset.Icc 1 N,
      |Real.Gamma (β * (i : ℝ) + 1 - α) / Real.Gamma (β * (i : ℝ) + 1)|) + C
  have hR₀_pos : 0 < R₀ := by
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 N,
        |Real.Gamma (β * (i : ℝ) + 1 - α) / Real.Gamma (β * (i : ℝ) + 1)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [R₀, C]
    positivity
  have hfac_le : ∀ i : ℕ, 1 ≤ i →
      |Real.Gamma (β * (i : ℝ) + 1 - α) / Real.Gamma (β * (i : ℝ) + 1)| ≤ R₀ := by
    intro i hi1
    by_cases hiN : i ≤ N
    · have hmem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hi1, hiN⟩
      have hle := Finset.single_le_sum (f := fun j : ℕ ↦
        |Real.Gamma (β * (j : ℝ) + 1 - α) / Real.Gamma (β * (j : ℝ) + 1)|)
        (fun _ _ ↦ abs_nonneg _) hmem
      dsimp only [R₀, C]
      linarith [Real.exp_pos 2]
    · have hi_ge : 1 ≤ β * (i : ℝ) := by
        have : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show N ≤ i by omega)
        nlinarith
      have ha_pos : 0 < β * (i : ℝ) + 1 - α := by linarith
      have hb_pos : 0 < β * (i : ℝ) + 1 := by linarith
      rw [abs_of_pos (div_pos (Real.Gamma_pos_of_pos ha_pos) (Real.Gamma_pos_of_pos hb_pos))]
      have hle := gamma_ratio_le_exp_two_add_one
        (a := β * (i : ℝ) + 1 - α) (b := β * (i : ℝ) + 1) (by linarith) (by linarith)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 N,
          |Real.Gamma (β * (j : ℝ) + 1 - α) / Real.Gamma (β * (j : ℝ) + 1)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [R₀, C]
      linarith
  have hprod_le : ∀ k : ℕ,
      |∏ i ∈ Finset.Icc 1 k, Real.Gamma (β * (i : ℝ) + 1 - α) / Real.Gamma (β * (i : ℝ) + 1)| ≤
        R₀ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), abs_mul, pow_succ]
      exact mul_le_mul ih (hfac_le (m + 1) (by omega)) (abs_nonneg _) (pow_nonneg hR₀_pos.le m)
  have hbase : Summable fun k : ℕ ↦ (R₀ * |z|) ^ k / |Real.Gamma (β * (k : ℝ) + 1 - α + ν)| := by
    refine (Complex.summable_pow_div_norm_Gamma
      (α := (β : ℂ)) (by simpa using hβ) ((1 - α + ν : ℝ) : ℂ)
      (mul_nonneg hR₀_pos.le (abs_nonneg z))).congr fun k ↦ ?_
    have hG : ((Real.Gamma (β * (k : ℝ) + 1 - α + ν) : ℝ) : ℂ) =
        Complex.Gamma ((β : ℂ) * (k : ℂ) + ((1 - α + ν : ℝ) : ℂ)) := by
      rw [← Complex.Gamma_ofReal]
      push_cast
      ring_nf
    rw [← hG, Complex.norm_real, Real.norm_eq_abs]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbase
  rw [hyperBesselCoeff_def, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, mul_pow]
  calc |∏ i ∈ Finset.Icc 1 k, Real.Gamma (β * (i : ℝ) + 1 - α) / Real.Gamma (β * (i : ℝ) + 1)| /
        |Real.Gamma (β * (k : ℝ) + 1 - α + ν)| * |z| ^ k
      ≤ R₀ ^ k / |Real.Gamma (β * (k : ℝ) + 1 - α + ν)| * |z| ^ k := by gcongr; exact hprod_le k
    _ = R₀ ^ k * |z| ^ k / |Real.Gamma (β * (k : ℝ) + 1 - α + ν)| := by ring

end Papers.arxiv_2409_02928
