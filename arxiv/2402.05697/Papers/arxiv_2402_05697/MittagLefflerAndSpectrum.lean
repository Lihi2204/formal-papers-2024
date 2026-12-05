module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.EigenfunctionBounds

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mittag–Leffler Expansion of the Weyl Function and Eigenvalue Enumeration (Eq. (2.8))

This module proves the partial-fraction / Mittag–Leffler expansion of $M(\lambda)$ along expanding
off-spectrum circles and constructs the complete eventually-simple two-branch enumeration of the
eigenvalues of $L$ for V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for
Differential Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `charDeltaZeroFinset`, `coe_charDeltaZeroFinset`, `mem_charDeltaZeroFinset`:
  canonical finset of characteristic zeros inside `Metric.ball 0 R`.
* `weylM_circle_remainder_eq_circleIntegral`: exact Cauchy circle-integral representation of the
  Mittag–Leffler remainder on `C(0, R)`.
* `weylM_mittagLeffler_expansion`, `weylM_mittagLeffler_expansion_of_simple`:
  Eq. (2.8) partial-fraction expansion of $M(\lambda)$ (both general multiplicities and simple
  poles).
* `exists_enumeration_eigenvalues`: complete injective enumeration $\lambda_k$ of the spectrum of
  $L$ partitioned into finitely many small eigenvalues plus the two simple asymptotic branches
  $\lambda_{k1}, \lambda_{k2}$ ($m_k = 1$ for $k \ge k^*$).

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 237–248 (Eq. (2.8),
  eventual simplicity and Mittag–Leffler expansion of $M(\lambda)$).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set Topology

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Canonical Zero Finset and Circle-Integral Helpers -/

/-- Canonical finset of zeros of `L.charDelta` inside `Metric.ball (0 : ℂ) R`. -/
def charDeltaZeroFinset (L : JumpSturmLiouville) (R : ℝ) : Finset ℂ := by
  classical
  exact if h : {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0}.Finite then h.toFinset else ∅

/-- Characterization of `charDeltaZeroFinset L R` when `L.charDelta` has no zeros on
`Metric.sphere 0 R`. -/
theorem coe_charDeltaZeroFinset (L : JumpSturmLiouville) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0) :
    (charDeltaZeroFinset L R : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0} := by
  obtain ⟨S, hS⟩ := exists_finset_zeros_of_entire_ball L.differentiable_charDelta hR hsph
  have hfin : {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0}.Finite := by
    rw [← hS]; exact S.finite_toSet
  rw [charDeltaZeroFinset, dite_eq_left hfin, Set.Finite.coe_toFinset]

@[simp]
theorem mem_charDeltaZeroFinset (L : JumpSturmLiouville) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0) (z : ℂ) :
    z ∈ charDeltaZeroFinset L R ↔ z ∈ Metric.ball (0 : ℂ) R ∧ L.charDelta z = 0 := by
  have h := Set.ext_iff.mp (coe_charDeltaZeroFinset L hR hsph) z
  simpa only [Finset.mem_coe, Set.mem_ofPred_eq] using h

private lemma exists_sq_eq_complex (z : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private lemma circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {R : ℝ} (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {R : ℝ} (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := circleIntegrable_finset_sum s f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, circleIntegral.integral_add h1 h2,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Elementary vanishing of `∮_{C(0, R)} (ζ - z₀)⁻¹ ^ m dζ = 0` for `m ≥ 2` and `z₀ ∈ ball 0 R`. -/
private lemma circleIntegral_sub_inv_pow_eq_zero {R : ℝ} (hR : 0 < R) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R) {m : ℕ} (hm : 2 ≤ m) :
    (∮ ζ in C(0, R), (ζ - z₀)⁻¹ ^ m) = 0 := by
  have hne : ∀ θ : ℝ, circleMap 0 R θ - z₀ ≠ 0 := by
    intro θ h0
    have heq : circleMap 0 R θ = z₀ := sub_eq_zero.mp h0
    have hnorm : ‖z₀‖ = R := by rw [← heq, norm_circleMap_zero, abs_of_pos hR]
    rw [Metric.mem_ball, dist_zero_right] at hz₀
    linarith
  set k : ℕ := m - 1
  have hk_pos : 0 < k := by omega
  have hm_eq : m = k + 1 := by omega
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  let F : ℝ → ℂ := fun θ ↦ -((k : ℂ)⁻¹) * (circleMap 0 R θ - z₀)⁻¹ ^ k
  have hF_deriv : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (deriv (circleMap 0 R) θ • (circleMap 0 R θ - z₀)⁻¹ ^ m) θ := by
    intro θ _
    have hcm : HasDerivAt (fun t ↦ circleMap 0 R t - z₀) (deriv (circleMap 0 R) θ) θ := by
      simpa using (hasDerivAt_circleMap 0 R θ).sub_const z₀
    have hinv : HasDerivAt (fun t ↦ (circleMap 0 R t - z₀)⁻¹)
        (-(deriv (circleMap 0 R) θ) / (circleMap 0 R θ - z₀) ^ 2) θ := hcm.inv (hne θ)
    have hpow : HasDerivAt (fun t ↦ (circleMap 0 R t - z₀)⁻¹ ^ k)
        ((k : ℂ) * (circleMap 0 R θ - z₀)⁻¹ ^ (k - 1) *
          (-(deriv (circleMap 0 R) θ) / (circleMap 0 R θ - z₀) ^ 2)) θ := hinv.pow k
    have hmul := hpow.const_mul (-((k : ℂ)⁻¹))
    refine hmul.congr_deriv ?_
    have hexp : (circleMap 0 R θ - z₀)⁻¹ ^ (k - 1) / (circleMap 0 R θ - z₀) ^ 2 =
        (circleMap 0 R θ - z₀)⁻¹ ^ m := by
      rw [hm_eq, div_eq_mul_inv, ← inv_pow, ← pow_add]
      congr 1; omega
    rw [smul_eq_mul]
    calc
      -(k : ℂ)⁻¹ * ((k : ℂ) * (circleMap 0 R θ - z₀)⁻¹ ^ (k - 1) *
          (-(deriv (circleMap 0 R) θ) / (circleMap 0 R θ - z₀) ^ 2))
          = ((k : ℂ)⁻¹ * (k : ℂ)) * deriv (circleMap 0 R) θ *
              ((circleMap 0 R θ - z₀)⁻¹ ^ (k - 1) / (circleMap 0 R θ - z₀) ^ 2) := by ring
      _ = 1 * deriv (circleMap 0 R) θ * (circleMap 0 R θ - z₀)⁻¹ ^ m := by
            rw [inv_mul_cancel₀ hk_ne, hexp]
      _ = deriv (circleMap 0 R) θ * (circleMap 0 R θ - z₀)⁻¹ ^ m := by ring
  have hint : IntervalIntegrable
      (fun θ ↦ deriv (circleMap 0 R) θ • (circleMap 0 R θ - z₀)⁻¹ ^ m)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun θ ↦ deriv (circleMap 0 R) θ • (circleMap 0 R θ - z₀)⁻¹ ^ m) := by
      have hd : (fun θ ↦ deriv (circleMap 0 R) θ • (circleMap 0 R θ - z₀)⁻¹ ^ m) =
          fun θ ↦ (circleMap 0 R θ * Complex.I) • (circleMap 0 R θ - z₀)⁻¹ ^ m := by
        ext θ; rw [deriv_circleMap 0 R θ]
      rw [hd]
      refine ((continuous_circleMap 0 R).mul continuous_const).smul ?_
      exact (((continuous_circleMap 0 R).sub continuous_const).inv₀ hne).pow m
    exact hcont.intervalIntegrable _ _
  rw [circleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  have h2pi : circleMap 0 R (2 * Real.pi) = circleMap 0 R 0 := by simp [circleMap]
  simp [F, h2pi]

/-- Elementary vanishing of `∮_{C(0, R)} (ζ - z₀)⁻¹ ^ m / (ζ - lam) dζ = 0` for `m ≥ 1` and
distinct `z₀, lam ∈ ball 0 R`. -/
private lemma circleIntegral_sub_inv_pow_div_sub_eq_zero {R : ℝ} (hR : 0 < R) {z₀ lam : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R) (hlam : lam ∈ Metric.ball (0 : ℂ) R) (hne : z₀ ≠ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    (∮ ζ in C(0, R), (ζ - z₀)⁻¹ ^ m / (ζ - lam)) = 0 := by
  have hne_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ζ - z₀ ≠ 0 ∧ ζ - lam ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_zero_right] at hz₀ hlam
    exact ⟨sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith,
      sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith⟩
  have hlz : lam - z₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hci_inv : ∀ w ∈ Metric.ball (0 : ℂ) R, CircleIntegrable (fun ζ ↦ (ζ - w)⁻¹) 0 R := by
    intro w hw
    have hcont : ContinuousOn (fun ζ ↦ (ζ - w)⁻¹) (Metric.sphere 0 R) := by
      refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith
    exact hcont.circleIntegrable hR.le
  have hci_pow : ∀ k : ℕ, CircleIntegrable (fun ζ ↦ (ζ - z₀)⁻¹ ^ k) 0 R := by
    intro k
    have hcont : ContinuousOn (fun ζ ↦ (ζ - z₀)⁻¹ ^ k) (Metric.sphere 0 R) :=
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun ζ hζ ↦ (hne_sph ζ hζ).1).pow k
    exact hcont.circleIntegrable hR.le
  have hci_prod : ∀ k : ℕ, CircleIntegrable (fun ζ ↦ (ζ - z₀)⁻¹ ^ k / (ζ - lam)) 0 R := by
    intro k
    have hcont : ContinuousOn (fun ζ ↦ (ζ - z₀)⁻¹ ^ k / (ζ - lam)) (Metric.sphere 0 R) :=
      ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun ζ hζ ↦ (hne_sph ζ hζ).1).pow k).div
        (continuousOn_id.sub continuousOn_const) fun ζ hζ ↦ (hne_sph ζ hζ).2
    exact hcont.circleIntegrable hR.le
  induction m, hm using Nat.le_induction with
  | base =>
    have hcongr : (∮ ζ in C(0, R), (ζ - z₀)⁻¹ ^ 1 / (ζ - lam)) =
        ∮ ζ in C(0, R), (lam - z₀)⁻¹ * ((ζ - lam)⁻¹ - (ζ - z₀)⁻¹) := by
      refine circleIntegral.integral_congr hR.le fun ζ hζ ↦ ?_
      obtain ⟨h1, h2⟩ := hne_sph ζ hζ
      rw [pow_one]
      field_simp [hlz, h1, h2]
      ring
    rw [hcongr, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub (hci_inv lam hlam) (hci_inv z₀ hz₀),
      circleIntegral.integral_sub_inv_of_mem_ball hlam,
      circleIntegral.integral_sub_inv_of_mem_ball hz₀, sub_self, mul_zero]
  | succ n hn ih =>
    have hcongr : (∮ ζ in C(0, R), (ζ - z₀)⁻¹ ^ (n + 1) / (ζ - lam)) =
        ∮ ζ in C(0, R), (lam - z₀)⁻¹ * ((ζ - z₀)⁻¹ ^ n / (ζ - lam) - (ζ - z₀)⁻¹ ^ (n + 1)) := by
      refine circleIntegral.integral_congr hR.le fun ζ hζ ↦ ?_
      obtain ⟨h1, h2⟩ := hne_sph ζ hζ
      rw [pow_succ]
      field_simp [hlz, h1, h2]
      ring
    rw [hcongr, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub (hci_prod n) (hci_pow (n + 1)), ih,
      circleIntegral_sub_inv_pow_eq_zero hR hz₀ (by omega), sub_self, mul_zero]

/-! ### Part 2: Eq. (2.8) Mittag–Leffler Partial-Fraction Expansion of `M(λ)` -/

/-- Exact Cauchy circle-integral representation of the Mittag–Leffler remainder on `C(0, R)`:
`M(λ) - ∑_{z₀ ∈ S} P_{z₀}((λ - z₀)⁻¹) = (2πi)⁻¹ ∮_{C(0, R)} M(ζ) / (ζ - λ) dζ`. -/
theorem weylM_circle_remainder_eq_circleIntegral (L : JumpSturmLiouville) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) R) (hΔlam : L.charDelta lam ≠ 0) :
    L.weylM lam -
        ∑ z₀ ∈ charDeltaZeroFinset L R,
          (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ζ in C(0, R), L.weylM ζ / (ζ - lam)) := by
  set S := charDeltaZeroFinset L R
  have hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0} :=
    coe_charDeltaZeroFinset L hR hsph
  obtain ⟨R_hol, hR_diff, hR_cont, hR_eq⟩ :=
    weylM_circle_mittagLeffler_remainder L hR hsph S hS
  have hR_lam : R_hol lam = L.weylM lam -
      ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹ := by
    have h1 := hR_eq lam ⟨hlam, hΔlam⟩
    linear_combination -h1
  have hcauchy : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ζ in C(0, R), R_hol ζ / (ζ - lam)) =
      R_hol lam := by
    have h1 :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) Set.countable_empty hlam hR_cont (fun x hx ↦ (hR_diff x hx.1).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx.1))
    have hcongr : (∮ ζ in C(0, R), (ζ - lam)⁻¹ • R_hol ζ) =
        ∮ ζ in C(0, R), R_hol ζ / (ζ - lam) :=
      circleIntegral.integral_congr hR.le fun ζ _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    rw [hcongr, smul_eq_mul] at h1
    exact h1
  have hR_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      R_hol ζ = L.weylM ζ -
        ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (ζ - z₀)⁻¹ := by
    intro ζ hζ
    let seq : ℕ → ℂ := fun k ↦ ((1 - ((k + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ζ
    have hseq_tend : Tendsto seq atTop (𝓝 ζ) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
      rw [sub_zero] at h1
      simpa [seq] using ((Complex.continuous_ofReal.tendsto 1).comp h1).mul tendsto_const_nhds
    have hseq_ball : ∀ k : ℕ, seq k ∈ Metric.ball (0 : ℂ) R := by
      intro k
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk_gt : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
      have hcoeff_pos : 0 < 1 - ((k + 2 : ℕ) : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk_gt)
      have hcoeff_lt : 1 - ((k + 2 : ℕ) : ℝ)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hk_pos)
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [seq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_pos.le]
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      rw [hζ]
      nlinarith
    have hR_lim : Tendsto (fun k ↦ R_hol (seq k)) atTop (𝓝 (R_hol ζ)) := by
      have hwithin : Tendsto seq atTop (𝓝[Metric.closedBall 0 R] ζ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hseq_ball k))
      exact (hR_cont ζ (Metric.sphere_subset_closedBall hζ)).tendsto.comp hwithin
    have hraw_cont : ContinuousAt (fun w ↦ L.weylM w -
        ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹) ζ := by
      have hM_c : ContinuousAt L.weylM ζ := (L.differentiableAt_weylM (hsph ζ hζ)).continuousAt
      have hsum_c : ContinuousAt (fun w ↦ ∑ z₀ ∈ S,
          (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹) ζ := by
        have hterm : ∀ z₀ ∈ S, ContinuousAt (fun w ↦
            (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹) ζ := by
          intro z₀ hz₀
          have hz₀_b := ((mem_charDeltaZeroFinset L hR hsph z₀).mp hz₀).1
          have hsub_ne : ζ - z₀ ≠ 0 := by
            rw [Metric.mem_sphere, dist_zero_right] at hζ
            rw [Metric.mem_ball, dist_zero_right] at hz₀_b
            exact sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith
          exact (Polynomial.continuous _).continuousAt.comp
            ((continuousAt_id.sub continuousAt_const).inv₀ hsub_ne)
        classical
        suffices ∀ T : Finset ℂ, (∀ z₀ ∈ T, ContinuousAt (fun w ↦
            (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹) ζ) →
            ContinuousAt (fun w ↦ ∑ z₀ ∈ T,
              (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹) ζ from
          this S hterm
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simpa using continuousAt_const
        | insert a s ha ih =>
          intro hT
          have heq : (fun w ↦ ∑ z₀ ∈ insert a s,
              (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹) =
              fun w ↦ (meromPrincipalPoly L.charDeltaZero L.charDelta a).eval (w - a)⁻¹ +
                ∑ z₀ ∈ s, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹ := by
            ext w; exact Finset.sum_insert ha
          rw [heq]
          exact (hT a (Finset.mem_insert_self a s)).add
            (ih fun z₀ hz₀ ↦ hT z₀ (Finset.mem_insert_of_mem hz₀))
      exact hM_c.sub hsum_c
    have hraw_lim : Tendsto (fun k ↦ L.weylM (seq k) -
        ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (seq k - z₀)⁻¹)
        atTop (𝓝 (L.weylM ζ -
          ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (ζ - z₀)⁻¹)) :=
      hraw_cont.tendsto.comp hseq_tend
    have hev : ∀ᶠ k : ℕ in atTop, R_hol (seq k) = L.weylM (seq k) -
        ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (seq k - z₀)⁻¹ := by
      have hne_ev := ((L.differentiable_charDelta.continuous.continuousAt (x := ζ)).eventually_ne
        (hsph ζ hζ))
      filter_upwards [hseq_tend.eventually hne_ev] with k hk
      have h1 := hR_eq (seq k) ⟨hseq_ball k, hk⟩
      linear_combination -h1
    exact tendsto_nhds_unique hR_lim (hraw_lim.congr' (hev.mono fun _ h ↦ h.symm))
  have hne_lam_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ζ - lam ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_zero_right] at hlam
    exact sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith
  have hpoly_zero : ∀ z₀ ∈ S,
      (∮ ζ in C(0, R), (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (ζ - z₀)⁻¹ /
        (ζ - lam)) = 0 := by
    intro z₀ hz₀
    obtain ⟨hz₀_b, hΔz₀⟩ := (mem_charDeltaZeroFinset L hR hsph z₀).mp hz₀
    have hz₀_ne_lam : z₀ ≠ lam := fun h ↦ hΔlam (h ▸ hΔz₀)
    have hne_z₀_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ζ - z₀ ≠ 0 := by
      intro ζ hζ
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      rw [Metric.mem_ball, dist_zero_right] at hz₀_b
      exact sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith
    set P := meromPrincipalPoly L.charDeltaZero L.charDelta z₀
    have hP0 : P.coeff 0 = 0 := coeff_zero_meromPrincipalPoly L.charDeltaZero L.charDelta z₀
    have hcongr : (∮ ζ in C(0, R), P.eval (ζ - z₀)⁻¹ / (ζ - lam)) =
        ∮ ζ in C(0, R), ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i * ((ζ - z₀)⁻¹ ^ i / (ζ - lam)) := by
      refine circleIntegral.integral_congr hR.le fun ζ _ ↦ ?_
      rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr]
    have hint_i : ∀ i ∈ Finset.range (P.natDegree + 1),
        CircleIntegrable (fun ζ ↦ P.coeff i * ((ζ - z₀)⁻¹ ^ i / (ζ - lam))) 0 R := by
      intro i _
      have hcont : ContinuousOn (fun ζ ↦ P.coeff i * ((ζ - z₀)⁻¹ ^ i / (ζ - lam)))
          (Metric.sphere 0 R) :=
        continuousOn_const.mul (((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
          hne_z₀_sph).pow i).div (continuousOn_id.sub continuousOn_const) hne_lam_sph)
      exact hcont.circleIntegrable hR.le
    rw [circleIntegral_finset_sum (Finset.range (P.natDegree + 1)) _ hint_i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [circleIntegral.integral_const_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [hP0, zero_mul]
    · rw [circleIntegral_sub_inv_pow_div_sub_eq_zero hR hz₀_b hlam hz₀_ne_lam hi_pos, mul_zero]
  have hM_ci : CircleIntegrable (fun ζ ↦ L.weylM ζ / (ζ - lam)) 0 R := by
    have hcont : ContinuousOn (fun ζ ↦ L.weylM ζ / (ζ - lam)) (Metric.sphere 0 R) :=
      ContinuousOn.div (fun ζ hζ ↦ (L.differentiableAt_weylM (hsph ζ hζ)).continuousAt
        |>.continuousWithinAt) (continuousOn_id.sub continuousOn_const) hne_lam_sph
    exact hcont.circleIntegrable hR.le
  have hS_ci : ∀ z₀ ∈ S, CircleIntegrable (fun ζ ↦
      (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (ζ - z₀)⁻¹ / (ζ - lam)) 0 R := by
    intro z₀ hz₀
    have hz₀_b := ((mem_charDeltaZeroFinset L hR hsph z₀).mp hz₀).1
    have hne_z₀_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ζ - z₀ ≠ 0 := by
      intro ζ hζ
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      rw [Metric.mem_ball, dist_zero_right] at hz₀_b
      exact sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith
    have hcont : ContinuousOn (fun ζ ↦
        (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (ζ - z₀)⁻¹ / (ζ - lam))
        (Metric.sphere 0 R) :=
      ((Polynomial.continuous _).continuousOn.comp
        (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hne_z₀_sph)
        (mapsTo_univ _ _)).div (continuousOn_id.sub continuousOn_const) hne_lam_sph
    exact hcont.circleIntegrable hR.le
  have hsum_ci : CircleIntegrable (fun ζ ↦ ∑ z₀ ∈ S,
      (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (ζ - z₀)⁻¹ / (ζ - lam)) 0 R :=
    circleIntegrable_finset_sum S _ hS_ci
  have hint_eq : (∮ ζ in C(0, R), R_hol ζ / (ζ - lam)) = ∮ ζ in C(0, R), L.weylM ζ / (ζ - lam) := by
    have h1 : (∮ ζ in C(0, R), R_hol ζ / (ζ - lam)) =
        ∮ ζ in C(0, R), (L.weylM ζ / (ζ - lam) -
          ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (ζ - z₀)⁻¹ /
            (ζ - lam)) := by
      refine circleIntegral.integral_congr hR.le fun ζ hζ ↦ ?_
      rw [hR_sph ζ hζ, sub_div, Finset.sum_div]
    rw [h1, circleIntegral.integral_sub hM_ci hsum_ci, circleIntegral_finset_sum S _ hS_ci,
      Finset.sum_eq_zero hpoly_zero, sub_zero]
  rw [← hR_lam, ← hcauchy, hint_eq]

/-- **Eq. (2.8) Mittag–Leffler partial-fraction expansion of `M(λ)`** (general multiplicities):
there exists a strictly increasing sequence of off-spectrum circle radii `R n → +∞` such that for
every non-eigenvalue `lam`, the finite sum of principal parts inside `Metric.ball 0 (R n)`
converges to `L.weylM lam`. -/
theorem weylM_mittagLeffler_expansion (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop atTop ∧ 0 < R 0 ∧
      (∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) (R n), L.charDelta z ≠ 0) ∧
      ∀ lam : ℂ, L.charDelta lam ≠ 0 →
        Tendsto (fun n : ℕ ↦ ∑ z₀ ∈ charDeltaZeroFinset L (R n),
          (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹)
          atTop (𝓝 (L.weylM lam)) := by
  let F := canonicalBirkhoffSectorFSS L
  obtain ⟨δ, hδ, r, hr_mono, hr_tend, hr0, hr_mem⟩ := exists_offSpectrum_circle_seq L F
  obtain ⟨ρ₀, _, C, hC, hM_bd⟩ := weylM_upper_bound_on_offSpectrumGDelta L F hδ
  obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.mp hr_tend ρ₀
  let R : ℕ → ℝ := fun n ↦ (r (n + n₀)) ^ 2
  have hR_mono : StrictMono R := fun i j hij ↦ by
    dsimp only [R]
    have hi_pos : 0 ≤ r (i + n₀) := le_trans (by linarith) (hr_mono.monotone (Nat.zero_le _))
    exact sq_lt_sq' (by linarith [hr_mono (Nat.add_lt_add_right hij n₀)])
      (hr_mono (Nat.add_lt_add_right hij n₀))
  have hR_tend : Tendsto R atTop atTop := by
    have hr_shift : Tendsto (fun n : ℕ ↦ r (n + n₀)) atTop atTop :=
      hr_tend.comp (tendsto_add_atTop_nat n₀)
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := by
      simpa only [sq, id_eq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
    exact hsq.comp hr_shift
  have hR0 : 0 < R 0 := by
    have h1 : 1 ≤ r (0 + n₀) := le_trans hr0 (hr_mono.monotone (Nat.zero_le _))
    dsimp only [R]; positivity
  have hR_sph : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      L.charDelta z ≠ 0 ∧ ‖L.weylM z‖ ≤ C / r (n + n₀) := by
    intro n z hz
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex z
    have hρ_norm : ‖ρ‖ = r (n + n₀) := by
      have h1 : ‖ρ‖ ^ 2 = (r (n + n₀)) ^ 2 := by
        rw [← norm_pow, hρ_sq]
        simpa [R, Metric.mem_sphere, dist_zero_right] using hz
      have hpos : 0 ≤ r (n + n₀) := le_trans (by linarith) (hr_mono.monotone (Nat.zero_le _))
      nlinarith [norm_nonneg ρ]
    have hρ_off : ρ ∈ offSpectrumGDelta L δ := hr_mem (n + n₀) ρ hρ_norm
    have hρ_ge : ρ₀ ≤ ‖ρ‖ := by
      rw [hρ_norm]; exact hn₀ (n + n₀) (Nat.le_add_left n₀ n)
    rw [← hρ_sq]
    exact ⟨charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ_off,
      hρ_norm ▸ hM_bd ρ hρ_off hρ_ge⟩
  refine ⟨R, hR_mono, hR_tend, hR0, fun n z hz ↦ (hR_sph n z hz).1, fun lam hΔlam ↦ ?_⟩
  have hrem_tend : Tendsto (fun n : ℕ ↦ L.weylM lam - ∑ z₀ ∈ charDeltaZeroFinset L (R n),
      (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        ‖L.weylM lam - ∑ z₀ ∈ charDeltaZeroFinset L (R n),
          (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹‖ ≤
          2 * C / r (n + n₀) := by
      filter_upwards [hR_tend.eventually (eventually_ge_atTop (2 * ‖lam‖ + 1))] with n hn
      have hRn_pos : 0 < R n := by linarith [norm_nonneg lam]
      have hlam_ball : lam ∈ Metric.ball (0 : ℂ) (R n) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg lam]
      rw [weylM_circle_remainder_eq_circleIntegral L hRn_pos (fun z hz ↦ (hR_sph n z hz).1)
        hlam_ball hΔlam, norm_mul, norm_inv]
      have hpi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hrn_pos : 0 < r (n + n₀) :=
        lt_of_lt_of_le zero_lt_one (le_trans hr0 (hr_mono.monotone (Nat.zero_le (n + n₀))))
      have h_int_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) (R n),
          ‖L.weylM ζ / (ζ - lam)‖ ≤ (C / r (n + n₀)) / (R n / 2) := by
        intro ζ hζ
        rw [norm_div]
        have hden : R n / 2 ≤ ‖ζ - lam‖ := by
          have htri := norm_sub_norm_le ζ lam
          rw [Metric.mem_sphere, dist_zero_right] at hζ
          linarith
        exact div_le_div₀ (div_nonneg hC.le hrn_pos.le) (hR_sph n ζ hζ).2 (by positivity) hden
      have hci := circleIntegral.norm_integral_le_of_norm_le_const hRn_pos.le h_int_le
      calc
        (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, R n), L.weylM ζ / (ζ - lam)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R n * ((C / r (n + n₀)) / (R n / 2))) :=
              mul_le_mul_of_nonneg_left hci (by positivity)
        _ = 2 * C / r (n + n₀) := by field_simp [Real.pi_ne_zero, hRn_pos.ne']
    have hzero : Tendsto (fun n : ℕ ↦ 2 * C / r (n + n₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hr_tend.comp (tendsto_add_atTop_nat n₀))
    exact squeeze_zero_norm' hbound hzero
  have h1 := tendsto_const_nhds (x := L.weylM lam) |>.sub hrem_tend
  simpa only [sub_zero, sub_sub_cancel] using h1

/-- **Eq. (2.8) for simple eigenvalues**: when every zero of `Δ` is simple, the Mittag–Leffler
partial-fraction expansion takes the simple-pole residue form `∑ weylRes L z₀ / (lam - z₀)`. -/
theorem weylM_mittagLeffler_expansion_of_simple (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop atTop ∧ 0 < R 0 ∧
      (∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) (R n), L.charDelta z ≠ 0) ∧
      ∀ lam : ℂ, L.charDelta lam ≠ 0 →
        Tendsto (fun n : ℕ ↦ ∑ z₀ ∈ charDeltaZeroFinset L (R n), weylRes L z₀ / (lam - z₀))
          atTop (𝓝 (L.weylM lam)) := by
  obtain ⟨R, hR_mono, hR_tend, hR0, hR_sph, hexp⟩ := weylM_mittagLeffler_expansion L
  refine ⟨R, hR_mono, hR_tend, hR0, hR_sph, fun lam hΔlam ↦ ?_⟩
  refine (hexp lam hΔlam).congr fun n ↦ Finset.sum_congr rfl fun z₀ hz₀ ↦ ?_
  have hRn_pos : 0 < R n := lt_of_lt_of_le hR0 (hR_mono.monotone (Nat.zero_le n))
  have hΔz₀ : L.charDelta z₀ = 0 := ((mem_charDeltaZeroFinset L hRn_pos (hR_sph n) z₀).mp hz₀).2
  rw [simple_pole_principalPart L.differentiable_charDeltaZero L.differentiable_charDelta
    hΔz₀ (hsimple z₀ hΔz₀) lam, ← div_eq_mul_inv, weylRes_apply]

/-! ### Part 3: Complete Eventually-Simple Two-Branch Eigenvalue Enumeration (`main.tex:237–241`) -/

/-- **Complete two-branch eigenvalue enumeration with eventual simplicity (`main.tex`, lines
237–241)**: every regular operator `L` admits an injective enumeration `lam : ℕ → ℂ` of its full
eigenvalue set `{z : ℂ | L.charDelta z = 0}`, partitioned into finitely many small eigenvalues
(`k < k_star`) and the two disjoint simple asymptotic branches `L.lambdaBranch1` and
`L.lambdaBranch2` (`deriv L.charDelta (lam k) ≠ 0` for all `k ≥ k_star`). -/
theorem exists_enumeration_eigenvalues (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ (lam : ℕ → ℂ) (k_star k₁ k₂ : ℕ),
      Function.Injective lam ∧
      Set.range lam = {z : ℂ | L.charDelta z = 0} ∧
      (∀ k ≥ k_star, deriv L.charDelta (lam k) ≠ 0) ∧
      (∀ m : ℕ, lam (k_star + 2 * m) = L.lambdaBranch1 (m + k₁)) ∧
      (∀ m : ℕ, lam (k_star + 2 * m + 1) = L.lambdaBranch2 (m + k₂)) := by
  classical
  let F := canonicalBirkhoffSectorFSS L
  obtain ⟨k_b1, _, _, hrho1⟩ := rhoBranch1_asymptotics L F
  obtain ⟨k_b2, _, _, hrho2⟩ := rhoBranch2_asymptotics L F
  obtain ⟨k_tail1, _, _, _, hmono1, htend1, _⟩ := branch1_tail_properties L F rfl
  obtain ⟨k_tail2, hmono2, htend2, _⟩ := branch2_tail_properties_im L F rfl
  set c₁ : ℝ := ‖(2 : ℂ) / (L.a₁ ^ 2 * (L.l₁ : ℂ))‖
  have hc₁_pos : 0 < c₁ := norm_pos_iff.mpr (div_ne_zero two_ne_zero
    (mul_ne_zero (pow_ne_zero 2 L.ha₁_ne) (Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne')))
  obtain ⟨k_w1, hk_w1⟩ := Metric.tendsto_atTop.mp (tendsto_weylRes_branch1 L) (c₁ / 2)
    (half_pos hc₁_pos)
  obtain ⟨k_w2, hk_w2⟩ := Metric.tendsto_atTop.mp (tendsto_weylRes_branch2_zero L) (c₁ / 4)
    (by positivity)
  obtain ⟨N_pos1, hN_pos1⟩ := tendsto_atTop_atTop.mp htend1 1
  obtain ⟨N_pos2, hN_pos2⟩ := tendsto_atTop_atTop.mp htend2 1
  set k₁ : ℕ := max (max k_b1 k_w1) (k_tail1 + N_pos1)
  set k₂ : ℕ := max (max k_b2 k_w2) (k_tail2 + N_pos2)
  have h1_inj : Function.Injective (fun m : ℕ ↦ L.lambdaBranch1 (m + k₁)) := by
    intro m₁ m₂ heq
    dsimp only at heq
    rw [L.lambdaBranch1_def, L.lambdaBranch1_def] at heq
    have hsq := sq_eq_sq_iff_eq_or_eq_neg.mp heq
    have hre_pos : ∀ m : ℕ, 0 < -(L.rhoBranch1 (m + k₁) * L.a₁).re := by
      intro m
      have hidx : N_pos1 ≤ m + (k₁ - k_tail1) := by omega
      have hge := hN_pos1 (m + (k₁ - k_tail1)) hidx
      have hsum : m + (k₁ - k_tail1) + k_tail1 = m + k₁ := by omega
      rw [hsum] at hge; linarith
    rcases hsq with hpos | hneg
    · have hf_eq : -(L.rhoBranch1 ((m₁ + (k₁ - k_tail1)) + k_tail1) * L.a₁).re =
          -(L.rhoBranch1 ((m₂ + (k₁ - k_tail1)) + k_tail1) * L.a₁).re := by
        have h1 : m₁ + (k₁ - k_tail1) + k_tail1 = m₁ + k₁ := by omega
        have h2 : m₂ + (k₁ - k_tail1) + k_tail1 = m₂ + k₁ := by omega
        rw [h1, h2, hpos]
      have := hmono1.injective hf_eq
      omega
    · exfalso
      have h1 := hre_pos m₁
      have h2 := hre_pos m₂
      rw [hneg, neg_mul, Complex.neg_re, neg_neg] at h1
      linarith
  have h2_inj : Function.Injective (fun m : ℕ ↦ L.lambdaBranch2 (m + k₂)) := by
    intro m₁ m₂ heq
    dsimp only at heq
    rw [L.lambdaBranch2_def, L.lambdaBranch2_def] at heq
    have hsq := sq_eq_sq_iff_eq_or_eq_neg.mp heq
    have him_pos : ∀ m : ℕ, 0 < (L.rhoBranch2 (m + k₂) * L.a₁).im := by
      intro m
      have hidx : N_pos2 ≤ m + (k₂ - k_tail2) := by omega
      have hge := hN_pos2 (m + (k₂ - k_tail2)) hidx
      have hsum : m + (k₂ - k_tail2) + k_tail2 = m + k₂ := by omega
      rw [hsum] at hge; linarith
    rcases hsq with hpos | hneg
    · have hf_eq : (L.rhoBranch2 ((m₁ + (k₂ - k_tail2)) + k_tail2) * L.a₁).im =
          (L.rhoBranch2 ((m₂ + (k₂ - k_tail2)) + k_tail2) * L.a₁).im := by
        have h1 : m₁ + (k₂ - k_tail2) + k_tail2 = m₁ + k₂ := by omega
        have h2 : m₂ + (k₂ - k_tail2) + k_tail2 = m₂ + k₂ := by omega
        rw [h1, h2, hpos]
      have := hmono2.injective hf_eq
      omega
    · exfalso
      have h1 := him_pos m₁
      have h2 := him_pos m₂
      rw [hneg, neg_mul, Complex.neg_im] at h1
      linarith
  have hdisj : ∀ m₁ m₂ : ℕ, L.lambdaBranch1 (m₁ + k₁) ≠ L.lambdaBranch2 (m₂ + k₂) := by
    intro m₁ m₂ heq
    have h1 := hk_w1 (m₁ + k₁) (by omega)
    have h2 := hk_w2 (m₂ + k₂) (by omega)
    rw [dist_eq_norm] at h1 h2
    rw [sub_zero] at h2
    rw [heq] at h1
    have htri := norm_sub_norm_le ((2 : ℂ) / (L.a₁ ^ 2 * (L.l₁ : ℂ)))
      (weylRes L (L.lambdaBranch2 (m₂ + k₂)))
    rw [norm_sub_rev] at htri
    linarith
  set T₁ : Set ℂ := Set.range (fun m : ℕ ↦ L.lambdaBranch1 (m + k₁))
  set T₂ : Set ℂ := Set.range (fun m : ℕ ↦ L.lambdaBranch2 (m + k₂))
  obtain ⟨R_loc, hR_loc, C_loc, hC_loc, hloc⟩ := charDelta_large_zero_near_asymp L F
  obtain ⟨δ_c, hδ_c, r_c, _, hr_tend, _, hr_mem⟩ := exists_offSpectrum_circle_seq L F
  set r₁_ball := branchBallRadius L.a₁ L.l₁
  set r₂_ball := branchBallRadius L.a₂ L.l₂
  have hr₁_bpos : 0 < r₁_ball := branchBallRadius_pos L.ha₁_ne L.hl₁_pos
  have hr₂_bpos : 0 < r₂_ball := branchBallRadius_pos L.ha₂_ne L.hl₂_pos
  set M_small_c : ℝ :=
    (∑ j ∈ Finset.range k₁, ‖L.asympRhoBranch1 j‖) +
      (∑ j ∈ Finset.range k₂, ‖L.asympRhoBranch2 j‖) + 1
  set R_cut : ℝ :=
    max (max R_loc (max (C_loc / r₁_ball + 1) (C_loc / r₂_ball + 1)))
      (M_small_c + max r₁_ball r₂_ball + 1)
  obtain ⟨N_sph, hN_sph⟩ := tendsto_atTop_atTop.mp hr_tend R_cut
  set R_big : ℝ := (r_c N_sph) ^ 2
  have hrc_ge1 : 1 ≤ r_c N_sph := by
    have h1 : 1 ≤ R_cut := le_trans hR_loc ((le_max_left _ _).trans (le_max_left _ _))
    exact le_trans h1 (hN_sph N_sph le_rfl)
  have hrc_pos : 0 < r_c N_sph := by linarith
  have hR_big_pos : 0 < R_big := by dsimp only [R_big]; positivity
  have hR_big_sph : ∀ z ∈ Metric.sphere (0 : ℂ) R_big, L.charDelta z ≠ 0 := by
    intro z hz
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex z
    have hρ_norm : ‖ρ‖ = r_c N_sph := by
      have h1 : ‖ρ‖ ^ 2 = (r_c N_sph) ^ 2 := by
        rw [← norm_pow, hρ_sq]
        simpa [R_big, Metric.mem_sphere, dist_zero_right] using hz
      nlinarith [norm_nonneg ρ, hrc_pos]
    rw [← hρ_sq]
    exact charDelta_ne_zero_of_mem_offSpectrumGDelta hδ_c (hr_mem N_sph ρ hρ_norm)
  have hrem_subset : ({z : ℂ | L.charDelta z = 0} \ (T₁ ∪ T₂)) ⊆
      (charDeltaZeroFinset L R_big : Set ℂ) := by
    intro z ⟨hΔz, hz_not⟩
    rw [coe_charDeltaZeroFinset L hR_big_pos hR_big_sph]
    refine ⟨?_, hΔz⟩
    by_contra hnot_ball
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot_ball
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex z
    have hρ_ge_rc : r_c N_sph ≤ ‖ρ‖ := by
      have h1 : (r_c N_sph) ^ 2 ≤ ‖ρ‖ ^ 2 := by rw [← norm_pow, hρ_sq]; exact hnot_ball
      nlinarith [norm_nonneg ρ, hrc_pos]
    have hρ_ge_cut : R_cut ≤ ‖ρ‖ := (hN_sph N_sph le_rfl).trans hρ_ge_rc
    have hρ_ge_loc : R_loc ≤ ‖ρ‖ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hρ_ge_cut
    have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith) hρ_ge_loc
    have hΔρ : L.charDelta (ρ ^ 2) = 0 := hρ_sq.symm ▸ hΔz
    have hhandle1 : ∀ w : ℂ, w ^ 2 = z → ‖w‖ = ‖ρ‖ →
        ∀ m : ℕ, ‖w - L.asympRhoBranch1 m‖ ≤ C_loc / ‖w‖ → False := by
      intro w hw_sq hw_norm m hm
      have hw_lt_r1 : ‖w - L.asympRhoBranch1 m‖ < r₁_ball := by
        have h1 : C_loc / r₁_ball + 1 ≤ ‖w‖ := by
          rw [hw_norm]
          exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
            hρ_ge_cut
        have h2 : C_loc / ‖w‖ < r₁_ball := by
          rw [div_lt_iff₀ (by rw [hw_norm]; exact hρ_pos)]
          have h3 : C_loc < r₁_ball * (C_loc / r₁_ball + 1) := by
            field_simp [hr₁_bpos.ne']; linarith
          nlinarith
        exact hm.trans_lt h2
      have hm_ge : k₁ ≤ m := by
        by_contra hlt; push Not at hlt
        have hc_le : ‖L.asympRhoBranch1 m‖ ≤ M_small_c := by
          have hmem : m ∈ Finset.range k₁ := Finset.mem_range.mpr hlt
          have h1 : ‖L.asympRhoBranch1 m‖ ≤ ∑ j ∈ Finset.range k₁, ‖L.asympRhoBranch1 j‖ :=
            Finset.single_le_sum (fun j _ ↦ norm_nonneg _) hmem
          have h2 : 0 ≤ ∑ j ∈ Finset.range k₂, ‖L.asympRhoBranch2 j‖ :=
            Finset.sum_nonneg fun j _ ↦ norm_nonneg _
          dsimp only [M_small_c]; linarith
        have htri := norm_sub_norm_le w (L.asympRhoBranch1 m)
        have hcut : M_small_c + max r₁_ball r₂_ball + 1 ≤ ‖w‖ := by
          rw [hw_norm]; exact (le_max_right _ _).trans hρ_ge_cut
        linarith [le_max_left r₁_ball r₂_ball]
      have hw_ball : w ∈ Metric.ball (L.asympRhoBranch1 m) r₁_ball := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hw_lt_r1
      have hw_eq : w = L.rhoBranch1 m :=
        (hrho1 m (by omega)).2.2.2.2 w hw_ball (hw_sq.symm ▸ hΔz)
      apply hz_not
      refine Or.inl ⟨m - k₁, ?_⟩
      dsimp only
      rw [Nat.sub_add_cancel hm_ge, L.lambdaBranch1_def, ← hw_eq, hw_sq]
    have hhandle2 : ∀ w : ℂ, w ^ 2 = z → ‖w‖ = ‖ρ‖ →
        ∀ m : ℕ, ‖w - L.asympRhoBranch2 m‖ ≤ C_loc / ‖w‖ → False := by
      intro w hw_sq hw_norm m hm
      have hw_lt_r2 : ‖w - L.asympRhoBranch2 m‖ < r₂_ball := by
        have h1 : C_loc / r₂_ball + 1 ≤ ‖w‖ := by
          rw [hw_norm]
          exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
            hρ_ge_cut
        have h2 : C_loc / ‖w‖ < r₂_ball := by
          rw [div_lt_iff₀ (by rw [hw_norm]; exact hρ_pos)]
          have h3 : C_loc < r₂_ball * (C_loc / r₂_ball + 1) := by
            field_simp [hr₂_bpos.ne']; linarith
          nlinarith
        exact hm.trans_lt h2
      have hm_ge : k₂ ≤ m := by
        by_contra hlt; push Not at hlt
        have hc_le : ‖L.asympRhoBranch2 m‖ ≤ M_small_c := by
          have hmem : m ∈ Finset.range k₂ := Finset.mem_range.mpr hlt
          have h1 : ‖L.asympRhoBranch2 m‖ ≤ ∑ j ∈ Finset.range k₂, ‖L.asympRhoBranch2 j‖ :=
            Finset.single_le_sum (fun j _ ↦ norm_nonneg _) hmem
          have h2 : 0 ≤ ∑ j ∈ Finset.range k₁, ‖L.asympRhoBranch1 j‖ :=
            Finset.sum_nonneg fun j _ ↦ norm_nonneg _
          dsimp only [M_small_c]; linarith
        have htri := norm_sub_norm_le w (L.asympRhoBranch2 m)
        have hcut : M_small_c + max r₁_ball r₂_ball + 1 ≤ ‖w‖ := by
          rw [hw_norm]; exact (le_max_right _ _).trans hρ_ge_cut
        linarith [le_max_right r₁_ball r₂_ball]
      have hw_ball : w ∈ Metric.ball (L.asympRhoBranch2 m) r₂_ball := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hw_lt_r2
      have hw_eq : w = L.rhoBranch2 m :=
        (hrho2 m (by omega)).2.2.2.2 w hw_ball (hw_sq.symm ▸ hΔz)
      apply hz_not
      refine Or.inr ⟨m - k₂, ?_⟩
      dsimp only
      rw [Nat.sub_add_cancel hm_ge, L.lambdaBranch2_def, ← hw_eq, hw_sq]
    rcases hloc ρ hρ_ge_loc hΔρ with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hhandle1 ρ hρ_sq rfl m hm
    · exact hhandle1 (-ρ) (by rw [neg_sq]; exact hρ_sq) (norm_neg ρ) m (by
        rw [norm_neg]; simpa only [sub_neg_eq_add, neg_sub_neg,
          show -ρ - L.asympRhoBranch1 m = -(ρ - -L.asympRhoBranch1 m) by ring, norm_neg] using hm)
    · exact hhandle2 ρ hρ_sq rfl m hm
    · exact hhandle2 (-ρ) (by rw [neg_sq]; exact hρ_sq) (norm_neg ρ) m (by
        rw [norm_neg]; simpa only [sub_neg_eq_add, neg_sub_neg,
          show -ρ - L.asympRhoBranch2 m = -(ρ - -L.asympRhoBranch2 m) by ring, norm_neg] using hm)
  have hrem_fin : ({z : ℂ | L.charDelta z = 0} \ (T₁ ∪ T₂)).Finite :=
    (charDeltaZeroFinset L R_big).finite_toSet.subset hrem_subset
  let S_small : Finset ℂ := hrem_fin.toFinset
  let e_small : Fin S_small.card ≃ {z : ℂ // z ∈ S_small} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S_small)).symm
  let k_star : ℕ := S_small.card
  let lam : ℕ → ℂ := fun k ↦
    if h : k < k_star then (e_small ⟨k, h⟩).1
    else if (k - k_star) % 2 = 0 then L.lambdaBranch1 ((k - k_star) / 2 + k₁)
    else L.lambdaBranch2 ((k - k_star) / 2 + k₂)
  have hlam_small : ∀ (k : ℕ) (hk : k < k_star),
      lam k ∈ {z : ℂ | L.charDelta z = 0} \ (T₁ ∪ T₂) := by
    intro k hk
    have hmem : lam k ∈ S_small := by simp only [lam, dite_eq_left hk]; exact (e_small ⟨k, hk⟩).2
    simpa [S_small] using hmem
  have hlam_even : ∀ m : ℕ, lam (k_star + 2 * m) = L.lambdaBranch1 (m + k₁) := by
    intro m
    dsimp only [lam]
    rw [dite_eq_right (by omega), ite_eq_left (by omega)]
    have hdiv : (k_star + 2 * m - k_star) / 2 = m := by omega
    rw [hdiv]
  have hlam_odd : ∀ m : ℕ, lam (k_star + 2 * m + 1) = L.lambdaBranch2 (m + k₂) := by
    intro m
    dsimp only [lam]
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    have hdiv : (k_star + 2 * m + 1 - k_star) / 2 = m := by omega
    rw [hdiv]
  refine ⟨lam, k_star, k₁, k₂, ?_, ?_, ?_, hlam_even, hlam_odd⟩
  · intro i j hij
    by_cases hi : i < k_star <;> by_cases hj : j < k_star
    · have h1 : (e_small ⟨i, hi⟩).1 = (e_small ⟨j, hj⟩).1 := by
        simpa only [lam, dite_eq_left hi, dite_eq_left hj] using hij
      have h2 := e_small.injective (Subtype.ext h1)
      exact congrArg Fin.val h2
    · exfalso
      have hnot := (hlam_small i hi).2
      rw [hij] at hnot
      dsimp only [lam] at hnot
      rw [dite_eq_right hj] at hnot
      split_ifs at hnot
      · exact hnot (Or.inl ⟨(j - k_star) / 2, rfl⟩)
      · exact hnot (Or.inr ⟨(j - k_star) / 2, rfl⟩)
    · exfalso
      have hnot := (hlam_small j hj).2
      rw [← hij] at hnot
      dsimp only [lam] at hnot
      rw [dite_eq_right hi] at hnot
      split_ifs at hnot
      · exact hnot (Or.inl ⟨(i - k_star) / 2, rfl⟩)
      · exact hnot (Or.inr ⟨(i - k_star) / 2, rfl⟩)
    · push Not at hi hj
      dsimp only [lam] at hij
      rw [dite_eq_right (not_lt.mpr hi), dite_eq_right (not_lt.mpr hj)] at hij
      split_ifs at hij with hmi hmj hmj
      · have := h1_inj hij; omega
      · exact absurd hij (hdisj _ _)
      · exact absurd hij.symm (hdisj _ _)
      · have := h2_inj hij; omega
  · ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k < k_star
      · exact (hlam_small k hk).1
      · push Not at hk
        dsimp only [lam]
        rw [dite_eq_right (not_lt.mpr hk)]
        split_ifs
        · exact (hrho1 ((k - k_star) / 2 + k₁) (by omega)).2.1
        · exact (hrho2 ((k - k_star) / 2 + k₂) (by omega)).2.1
    · intro hΔz
      by_cases hzT : z ∈ T₁ ∪ T₂
      · rcases hzT with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨k_star + 2 * m, hlam_even m⟩
        · exact ⟨k_star + 2 * m + 1, hlam_odd m⟩
      · have hzS : z ∈ S_small := by simpa [S_small] using And.intro hΔz hzT
        let idx : Fin k_star := e_small.symm ⟨z, hzS⟩
        refine ⟨idx.1, ?_⟩
        dsimp only [lam]
        rw [dite_eq_left idx.2]
        exact congrArg Subtype.val (e_small.apply_symm_apply ⟨z, hzS⟩)
  · intro k hk
    dsimp only [lam]
    rw [dite_eq_right (not_lt.mpr hk)]
    split_ifs
    · exact (hrho1 ((k - k_star) / 2 + k₁) (by omega)).2.2.1
    · exact (hrho2 ((k - k_star) / 2 + k₂) (by omega)).2.2.1

end Papers.arxiv_2402_05697
