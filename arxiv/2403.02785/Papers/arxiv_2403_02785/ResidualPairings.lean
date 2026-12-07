module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.PriceCompactness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Residual Scaling, Regularity, and Measure/Price Pairing Limits

This module isolates the scaling identities, compact-support vanishing, continuous residual
regularity, and discrete-to-continuous Hamilton–Jacobi and market-clearing pairing limits used in
the proof of `Proposition 7.7` (`\label{prop:convergence}`, lines 1586–1660) of `arXiv:2403.02785v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02785.discreteFPRes_smul`,
  `Papers.arxiv_2403_02785.discreteBalRes_smul_div`,
  `Papers.arxiv_2403_02785.discreteFPRes_dirac_eq_zero_of_abs_gt`: scaling and finite-speed
  compact support of discrete Fokker–Planck and balance residuals.
* `Papers.arxiv_2403_02785.continuous_continuousHJResidual`,
  `Papers.arxiv_2403_02785.continuousOn_continuousBalResidual`,
  `Papers.arxiv_2403_02785.continuous_continuousFPResidual_and_supp`: joint continuity and support
  of continuous MFG residuals on smooth compactly supported test triples.
* `Papers.arxiv_2403_02785.tendsto_discreteHJRes_measure_pairing`,
  `Papers.arxiv_2403_02785.tendsto_discreteBalRes_price_pairing`: discrete-to-continuous limits
  against weakly convergent spacetime measures and $L^\infty([0, T])$ weak-* convergent prices.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory

/-- Linearity of `discreteFPRes` under constant scalar rescaling `fun l j ↦ c * m l j` on
compactly supported grid densities. -/
theorem discreteFPRes_smul {ρ h R c : ℝ} {N k : ℕ} {m : ℕ → ℤ → ℝ}
    {μ : ℕ → ℤ → ProbabilityMeasure ℝ} (hρ : 0 < ρ)
    (hm_supp : ∀ l ≤ N, ∀ j : ℤ, R < |gridX ρ j| → m l j = 0) (hk : k < N) (i : ℤ) :
    discreteFPRes ρ h (fun l j ↦ c * m l j) μ k i = c * discreteFPRes ρ h m μ k i := by
  rw [discreteFPRes_apply, discreteFPRes_apply,
    tsum_eq_sum_ceil_Icc hρ (R := R) _ (fun j hj ↦ by rw [hm_supp k hk.le j hj, mul_zero,
      mul_zero]),
    tsum_eq_sum_ceil_Icc hρ (R := R) _ (fun j hj ↦ by rw [hm_supp k hk.le j hj, mul_zero])]
  have hsum : (∑ n ∈ Finset.Icc (-(Nat.ceil (R / ρ) : ℤ)) (Nat.ceil (R / ρ) : ℤ),
        (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * (c * m k n)) =
      c * ∑ n ∈ Finset.Icc (-(Nat.ceil (R / ρ) : ℤ)) (Nat.ceil (R / ρ) : ℤ),
        (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum]; ring

/-- Affine scaling law for `discreteBalRes Q ρ h (fun l j ↦ c * m l j) μ k / h` under constant
density rescaling. -/
theorem discreteBalRes_smul_div {Q : ℝ → ℝ} {ρ h R c : ℝ} {k : ℕ} {m : ℕ → ℤ → ℝ}
    {μ : ℕ → ℤ → ProbabilityMeasure ℝ} (hρ : 0 < ρ) (hh : h ≠ 0)
    (hm_supp : ∀ j : ℤ, R < |gridX ρ j| → m k j = 0) :
    discreteBalRes Q ρ h (fun l j ↦ c * m l j) μ k / h =
      c * (discreteBalRes Q ρ h m μ k / h) + (1 - c) * Q (gridT h k) := by
  rw [discreteBalRes_apply, discreteBalRes_apply,
    tsum_eq_sum_ceil_Icc hρ (R := R) _
      (fun j hj ↦ by rw [hm_supp j hj, mul_zero, mul_zero, zero_mul]),
    tsum_eq_sum_ceil_Icc hρ (R := R) _ (fun j hj ↦ by rw [hm_supp j hj, mul_zero, zero_mul])]
  have hsum : (∑ i ∈ Finset.Icc (-(Nat.ceil (R / ρ) : ℤ)) (Nat.ceil (R / ρ) : ℤ),
        (∫ α, α ∂(μ k i : Measure ℝ)) * (c * m k i) * ρ) =
      c * ∑ i ∈ Finset.Icc (-(Nat.ceil (R / ρ) : ℤ)) (Nat.ceil (R / ρ) : ℤ),
        (∫ α, α ∂(μ k i : Measure ℝ)) * m k i * ρ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; field_simp [hh]; ring

/-- Compact-support vanishing of `discreteFPRes` under deterministic `diracControlSelection`
controls when `ρ ≤ 1` and `h * R_α ≤ 1`. -/
theorem discreteFPRes_dirac_eq_zero_of_abs_gt {ρ h R_T R_α : ℝ} {N k : ℕ}
    {m : ℕ → ℤ → ℝ} {α : ℕ → ℤ → ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 ≤ h)
    (hhR : h * R_α ≤ 1) (hm_supp : ∀ l ≤ N, ∀ j : ℤ, R_T < |gridX ρ j| → m l j = 0)
    (hα_bd : ∀ j : ℤ, |α k j| ≤ R_α) (hk : k < N) {i : ℤ} (hi : R_T + 2 < |gridX ρ i|) :
    discreteFPRes ρ h m (diracControlSelection α) k i = 0 := by
  rw [discreteFPRes_apply, hm_supp (k + 1) hk i (by linarith), zero_sub, neg_eq_zero]
  suffices hzero : ∀ j : ℤ,
      (∫ α', p1Basis ρ i (charFoot ρ h j α') ∂(diracControlSelection α k j : Measure ℝ)) *
        m k j = 0 by
    simp_rw [hzero, tsum_zero]
  intro j
  rw [integral_diracControlSelection]
  rcases le_or_gt |gridX ρ j| R_T with hj | hj
  · have hfoot : |charFoot ρ h j (α k j)| ≤ R_T + 1 := by
      rw [charFoot_apply]
      calc |gridX ρ j + h * α k j| ≤ |gridX ρ j| + |h * α k j| := abs_add_le _ _
        _ = |gridX ρ j| + h * |α k j| := by rw [abs_mul, abs_of_nonneg hh]
        _ ≤ R_T + h * R_α := add_le_add hj (mul_le_mul_of_nonneg_left (hα_bd j) hh)
        _ ≤ R_T + 1 := by linarith
    have hdist : ρ ≤ |charFoot ρ h j (α k j) - gridX ρ i| := by
      have htri := abs_sub_abs_le_abs_sub (gridX ρ i) (charFoot ρ h j (α k j))
      rw [abs_sub_comm] at htri; linarith
    rw [p1Basis_eq_zero_of_abs_ge hρ hdist, zero_mul]
  · rw [hm_supp k hk.le j hj, mul_zero]

/-- Joint continuity of `continuousHJResidual H u ϖ` for `V` continuous, `u ∈ C^2`, `ϖ ∈ C^1`. -/
theorem continuous_continuousHJResidual {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    {u : ℝ → ℝ → ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hV : Continuous V)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) :
    Continuous (Function.uncurry fun x t ↦ continuousHJResidual H u ϖ x t) := by
  have heq : (Function.uncurry fun x t ↦ continuousHJResidual H u ϖ x t) = fun z : ℝ × ℝ ↦
      deriv (fun s ↦ u z.1 s) z.2 -
        (H 0 (ϖ z.2 + deriv (fun y ↦ u y z.2) z.1) - V z.1 + V 0) := by
    ext ⟨x, t⟩
    rw [Function.uncurry_apply_pair, continuousHJResidual_apply, hLeg.apply_eq x _,
      hLeg.apply_eq 0 _]
    ring
  rw [heq]
  exact (partial_t_contDiff hu).continuous.sub
    ((((hLeg.contDiff_two_p 0).continuous.comp ((hϖ.continuous.comp continuous_snd).add
      (partial_x_contDiff hu).continuous)).sub (hV.comp continuous_fst)).add continuous_const)

/-- Continuity on `[0, T]` of `continuousBalResidual H Q m u ϖ` for compactly supported continuous
`m`, `u ∈ C^2`, `ϖ ∈ C^1`, and continuous supply `Q` on `[0, T]`. -/
theorem continuousOn_continuousBalResidual {l₀ V Q ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ T R : ℝ}
    {m u : ℝ → ℝ → ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hQ : ContinuousOn Q (Set.Icc 0 T)) (hm : Continuous (Function.uncurry m))
    (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0) (hR : 0 < R)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) :
    ContinuousOn (continuousBalResidual H Q m u ϖ) (Set.Icc 0 T) := by
  let flux : ℝ → ℝ → ℝ := fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t
  have hflux_cont : Continuous (Function.uncurry flux) :=
    (flux_c1_and_cont hLeg hϖ hu).continuous.mul hm
  have hI : Continuous (fun t : ℝ ↦ ∫ x : ℝ, flux x t) := by
    rw [show (fun t : ℝ ↦ ∫ x : ℝ, flux x t) = fun t ↦ ∫ x in (-R - 1)..(R + 1), flux x t from
      funext fun t ↦ integral_real_eq_intervalIntegral_of_support hR.le fun x hx ↦ by
        dsimp only [flux]; rw [hm_supp t x hx, mul_zero]]
    exact continuous_intervalIntegral_swap hflux_cont
  exact hI.continuousOn.add hQ

/-- Joint continuity and compact spatial support of `continuousFPResidual H m u ϖ` for compactly
supported `m ∈ C^2`, `u ∈ C^2`, and `ϖ ∈ C^1`. -/
theorem continuous_continuousFPResidual_and_supp {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ R : ℝ}
    {m u : ℝ → ℝ → ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) :
    Continuous (Function.uncurry fun x t ↦ continuousFPResidual H m u ϖ x t) ∧
      (∀ t x : ℝ, R < |x| → continuousFPResidual H m u ϖ x t = 0) := by
  let flux : ℝ → ℝ → ℝ := fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t
  have hflux_c1 : ContDiff ℝ 1 (Function.uncurry flux) :=
    (flux_c1_and_cont hLeg hϖ hu).mul (hm.of_le (by norm_cast))
  refine ⟨?_, fun t x hx ↦ ?_⟩
  · have heq : (Function.uncurry fun x t ↦ continuousFPResidual H m u ϖ x t) =
        fun z : ℝ × ℝ ↦ deriv (fun s ↦ m z.1 s) z.2 - deriv (fun y ↦ flux y z.2) z.1 := by
      ext ⟨x, t⟩; rfl
    rw [heq]; exact (partial_t_contDiff hm).continuous.sub (partial_x_continuous_of_c1 hflux_c1)
  · rw [continuousFPResidual_apply, funext fun s ↦ hm_supp s x hx, deriv_const,
      deriv_eq_zero_of_abs_gt (fun y hy ↦ by rw [hm_supp t y hy, mul_zero]) hx, sub_self]

/-- Convergence of the discrete Hamilton–Jacobi residual paired against a uniformly compactly
supported finite-mass density sequence whose spacetime step measure converges weakly to `μ`. -/
theorem tendsto_discreteHJRes_measure_pairing {l₀ V ϖT : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux R C_m : ℝ} {uHat : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μT : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} {mSeq : ℕ → ℕ → ℤ → ℝ} {μ : Measure (ℝ × ℝ)}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hV : Continuous V)
    (hu : ContDiff ℝ 2 (Function.uncurry uHat)) (hϖ : ContDiff ℝ 1 ϖT) (hT : 0 < T)
    (hCm : 0 ≤ C_m) (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ uHat y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμT : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ uHat (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖT (gridT (h n) k)) (μT n))
    (hm_nn : ∀ n, ∀ k < N n, ∀ i : ℤ, 0 ≤ mSeq n k i)
    (hm_supp : ∀ n, ∀ k < N n, ∀ i : ℤ, R < |gridX (ρ n) i| → mSeq n k i = 0)
    (hm_mass : ∀ n, ∀ k < N n, (∑' i : ℤ, mSeq n k i * ρ n) ≤ C_m)
    (hmeas_grid : ∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N n), h n *
        (ρ n * ∑' i : ℤ, g (gridX (ρ n) i, gridT (h n) k) * mSeq n k i))
      Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ))) :
    Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N n), h n * (ρ n * ∑' i : ℤ,
        (discreteHJRes l₀ V (ρ n) (h n)
          (fun k' j ↦ uHat (gridX (ρ n) j) (gridT (h n) k')) (fun k' ↦ ϖT (gridT (h n) k'))
          (μT n) k i / h n) * mSeq n k i))
      Filter.atTop (nhds (∫ z : ℝ × ℝ, continuousHJResidual H uHat ϖT z.1 z.2 ∂μ)) := by
  let g_hj : ℝ × ℝ → ℝ := fun z ↦ continuousHJResidual H uHat ϖT z.1 z.2
  have hg_cont : Continuous g_hj := continuous_continuousHJResidual hLeg hV hu hϖ
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (2 * (T * C_m + 1)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hmeas_grid g_hj hg_cont) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (uniform_discreteHJRes_consistency_on_compact
    (K := R) hLeg hu hϖ hT hu_dx hρ hh hNh hρ0 hh0 hratio hμT hη)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn); have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at h1 ⊢
  let dRes : ℕ → ℤ → ℝ := fun k i ↦ discreteHJRes l₀ V (ρ n) (h n)
    (fun k' j ↦ uHat (gridX (ρ n) j) (gridT (h n) k')) (fun k' ↦ ϖT (gridT (h n) k')) (μT n) k i /
    h n
  have hk_err : ∀ k ∈ Finset.range (N n),
      |h n * (ρ n * ∑' i : ℤ, dRes k i * mSeq n k i) -
        h n * (ρ n * ∑' i : ℤ, g_hj (gridX (ρ n) i, gridT (h n) k) * mSeq n k i)| ≤
        h n * (η * C_m) := fun k hk ↦ by
    have hkN := Finset.mem_range.mp hk
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos (hh n)]
    refine mul_le_mul_of_nonneg_left ?_ (hh n).le
    rw [tsum_eq_sum_ceil_Icc (hρ n) (R := R) _
        (fun i hi ↦ by rw [hm_supp n k hkN i hi, mul_zero]),
      tsum_eq_sum_ceil_Icc (hρ n) (R := R) _
        (fun i hi ↦ by rw [hm_supp n k hkN i hi, mul_zero]),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hts : (∑' i : ℤ, mSeq n k i * ρ n) =
        ∑ i ∈ Finset.Icc (-(Nat.ceil (R / ρ n) : ℤ)) (Nat.ceil (R / ρ n) : ℤ),
          mSeq n k i * ρ n :=
      tsum_eq_sum_ceil_Icc (hρ n) (R := R) _ fun i hi ↦ by rw [hm_supp n k hkN i hi, zero_mul]
    have hterm : ∀ i ∈ Finset.Icc (-(Nat.ceil (R / ρ n) : ℤ)) (Nat.ceil (R / ρ n) : ℤ),
        |ρ n * (dRes k i * mSeq n k i - g_hj (gridX (ρ n) i, gridT (h n) k) * mSeq n k i)| ≤
          η * (mSeq n k i * ρ n) := fun i _ ↦ by
      rw [show ρ n * (dRes k i * mSeq n k i - g_hj (gridX (ρ n) i, gridT (h n) k) * mSeq n k i) =
        (dRes k i - g_hj (gridX (ρ n) i, gridT (h n) k)) * (mSeq n k i * ρ n) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg (hm_nn n k hkN i) (hρ n).le)]
      rcases le_or_gt |gridX (ρ n) i| R with hiR | hiR
      · exact mul_le_mul_of_nonneg_right (h2 k hkN i hiR).le
          (mul_nonneg (hm_nn n k hkN i) (hρ n).le)
      · simp only [hm_supp n k hkN i hiR, mul_zero, zero_mul, le_rfl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, ← hts]
    exact mul_le_mul_of_nonneg_left (hm_mass n k hkN) hη.le
  have hdiff_le : |(∑ k ∈ Finset.range (N n), h n * (ρ n * ∑' i : ℤ, dRes k i * mSeq n k i)) -
      (∑ k ∈ Finset.range (N n),
        h n * (ρ n * ∑' i : ℤ, g_hj (gridX (ρ n) i, gridT (h n) k) * mSeq n k i))| < ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hk_err).trans_lt ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hNh n]
    dsimp only [η]
    rw [show T * (ε / (2 * (T * C_m + 1)) * C_m) = (T * ε * C_m) / (2 * (T * C_m + 1)) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hT hε]
  dsimp only [dRes] at hdiff_le
  linarith [abs_sub_le (∑ k ∈ Finset.range (N n), h n * (ρ n * ∑' i : ℤ, dRes k i * mSeq n k i))
    (∑ k ∈ Finset.range (N n),
      h n * (ρ n * ∑' i : ℤ, g_hj (gridX (ρ n) i, gridT (h n) k) * mSeq n k i))
    (∫ z : ℝ × ℝ, g_hj z ∂μ)]

/-- Convergence of the discrete market-clearing balance residual paired against a uniformly bounded
price sequence converging weak-* in $L^\infty([0, T])$ to `ϖ`. -/
theorem tendsto_discreteBalRes_price_pairing {l₀ V Q ϖT : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux R M_ϖ : ℝ} {mT uHat : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μT : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} {ϖSeq : ℕ → ℕ → ℝ} {ϖ : ℝ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hQ : ContinuousOn Q (Set.Icc 0 T))
    (hmT : Continuous (Function.uncurry mT)) (hmT_supp : ∀ t x : ℝ, R < |x| → mT x t = 0)
    (hR : 0 < R) (hu : ContDiff ℝ 2 (Function.uncurry uHat)) (hϖT : ContDiff ℝ 1 ϖT) (hT : 0 < T)
    (hMϖ : 0 ≤ M_ϖ) (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ uHat y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμT : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ uHat (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖT (gridT (h n) k)) (μT n))
    (hϖ_bd : ∀ n, ∀ k < N n, |ϖSeq n k| ≤ M_ϖ)
    (hprice_sum : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N n), h n * (g (gridT (h n) k) * ϖSeq n k))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..T, g t * ϖ t))) :
    Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N n), h n * ((discreteBalRes Q (ρ n) (h n)
        (fun k' j ↦ mT (gridX (ρ n) j) (gridT (h n) k')) (μT n) k / h n) * ϖSeq n k))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..T, continuousBalResidual H Q mT uHat ϖT t * ϖ t)) := by
  let G_bal : ℝ → ℝ := continuousBalResidual H Q mT uHat ϖT
  have hG_cont : ContinuousOn G_bal (Set.Icc 0 T) :=
    continuousOn_continuousBalResidual hLeg hQ hmT hmT_supp hR hu hϖT
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (2 * (T * M_ϖ + 1)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hprice_sum G_bal hG_cont) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (uniform_discreteBalRes_consistency hLeg hmT hmT_supp hR hu hϖT hT hu_dx hρ hh hNh hρ0 hh0
      hratio hμT hη)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn); have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at h1 ⊢
  let dBal : ℕ → ℝ := fun k ↦ discreteBalRes Q (ρ n) (h n)
    (fun k' j ↦ mT (gridX (ρ n) j) (gridT (h n) k')) (μT n) k / h n
  have hdiff_le : |(∑ k ∈ Finset.range (N n), h n * (dBal k * ϖSeq n k)) -
      (∑ k ∈ Finset.range (N n), h n * (G_bal (gridT (h n) k) * ϖSeq n k))| < ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (N n),
        |h n * (dBal k * ϖSeq n k) - h n * (G_bal (gridT (h n) k) * ϖSeq n k)| ≤
          h n * (η * M_ϖ) := fun k hk ↦ by
      have hkN := Finset.mem_range.mp hk
      rw [← mul_sub, ← sub_mul, abs_mul, abs_of_pos (hh n), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h2 k hkN).le (hϖ_bd n k hkN) (abs_nonneg _) hη.le) (hh n).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hNh n]
    dsimp only [η]
    rw [show T * (ε / (2 * (T * M_ϖ + 1)) * M_ϖ) = (T * ε * M_ϖ) / (2 * (T * M_ϖ + 1)) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hT hε]
  dsimp only [dBal, G_bal] at hdiff_le
  linarith [abs_sub_le (∑ k ∈ Finset.range (N n), h n * (dBal k * ϖSeq n k))
    (∑ k ∈ Finset.range (N n), h n * (G_bal (gridT (h n) k) * ϖSeq n k))
    (∫ t in (0 : ℝ)..T, G_bal t * ϖ t)]

end Papers.arxiv_2403_02785
