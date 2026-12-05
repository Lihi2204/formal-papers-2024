module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_04990.SequentialGradientDefs
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Dynamics.Flow.Variational

/-!
# Exponential Stability, Barbalat's Lemma, and One-Dimensional Trapping

Analytical building blocks for the inductive convergence proof of `Lemma \ref{lemma:convergence}`
(Section 5.2 and Section `\ref{sec:proof_lemma_convergence}`) in Karagodin, Polyanskiy, and
Rigollet (`arXiv:2411.04990v1`): exponential convergence near strongly stable equilibria,
Barbalat's lemma for Lipschitz square-integrable velocities, finiteness of isolated zeros on
compact intervals, and one-dimensional trapping for periodic drift fields.

## Main declarations

- `Papers.«arxiv-2411.04990».exponential_convergence_of_tendsto_stronglyStable`: any trajectory of
  a $C^1$ globally Lipschitz vector field converging to a strongly stable equilibrium converges at
  an exponential rate.
- `Papers.«arxiv-2411.04990».tendsto_zero_of_lipschitz_sq_integral_bdd`: Barbalat's lemma for
  globally Lipschitz functions with uniformly bounded $L^2([0, T])$ integral.
- `Papers.«arxiv-2411.04990».finite_zeros_on_Icc_of_isolated`: a continuous function with isolated
  zeros has finitely many zeros in every compact interval.
- `Papers.«arxiv-2411.04990».tendsto_last_coord_of_deriv_tendsto_zero`: one-dimensional trapping
  yielding convergence of the last coordinate when the prefix converges and the $2\pi$-periodic
  velocity tends to zero.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`),
Section `\ref{sec:proof_lemma_convergence}` (lines 1618–1679).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped BigOperators ContDiff ENNReal Matrix NNReal

/-! ### Exponential Convergence at Strongly Stable Equilibria -/

section ExponentialStability

private lemma coe_aeval_clm' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (p : ℝ[X]) :
    ((Polynomial.aeval A p : E →L[ℝ] E) : E →ₗ[ℝ] E) = Polynomial.aeval (A : E →ₗ[ℝ] E) p := by
  refine Polynomial.induction_on' p (fun p₁ p₂ ih₁ ih₂ ↦ ?_) (fun n r ↦ ?_)
  · simp [ih₁, ih₂]
  · ext v
    simp [Algebra.algebraMap_eq_smul_one]

/-- Any trajectory of a $C^1$ globally Lipschitz vector field `F : (Fin m → ℝ) → (Fin m → ℝ)`
that converges to a strongly stable equilibrium `p` approaches `p` at an exponential rate. -/
theorem exponential_convergence_of_tendsto_stronglyStable {m : ℕ}
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {K : ℝ≥0} {p u₀ : Fin m → ℝ}
    (hF : ContDiff ℝ 1 F) (hLip : LipschitzWith K F)
    (hstab : IsStronglyStableCritPt F p)
    (htend : Filter.Tendsto (fun t : ℝ ↦ TauCeti.flowOfLipschitz F hLip t u₀)
      Filter.atTop (𝓝 p)) :
    ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t →
      ‖TauCeti.flowOfLipschitz F hLip t u₀ - p‖ ≤ C * Real.exp (-α * t) := by
  let φ := TauCeti.flowOfLipschitz F hLip
  obtain ⟨hFp, hroots⟩ := isStronglyStableCritPt_iff F p |>.mp hstab
  let B : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fderiv ℝ F p
  have hpB : Polynomial.aeval B (B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = 0 := by
    ext v i
    have hch := DFunLike.congr_fun
      (LinearMap.aeval_self_charpoly (B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) v
    have hcoe := DFunLike.congr_fun
      (coe_aeval_clm' B (B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly) v
    exact congr_fun (hcoe.trans hch) i
  obtain ⟨K₀, α₀, hK₀, hα₀, hexpB⟩ := B.exists_norm_exp_smul_le_of_aeval_eq_zero hpB hroots
  let N : ℝ := max 1 ((Real.log (4 * K₀) + 1) / α₀)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_exp_le : ‖NormedSpace.exp (N • B)‖ ≤ 1 / 4 := by
    have h1 := hexpB N hN_pos.le
    have hlog : Real.log (4 * K₀) < α₀ * N := by
      have hge : (Real.log (4 * K₀) + 1) / α₀ ≤ N := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hge hα₀.le
      have hcanc : α₀ * ((Real.log (4 * K₀) + 1) / α₀) = Real.log (4 * K₀) + 1 := by
        field_simp [hα₀.ne']
      linarith
    have hexp_lt : Real.exp (-α₀ * N) < (4 * K₀)⁻¹ := by
      rw [show -α₀ * N = -(α₀ * N) by ring, Real.exp_neg]
      refine inv_strictAnti₀ (by positivity) ?_
      calc
        4 * K₀ = Real.exp (Real.log (4 * K₀)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (α₀ * N) := Real.exp_lt_exp.mpr hlog
    have hprod : K₀ * Real.exp (-α₀ * N) < 1 / 4 := by
      calc
        K₀ * Real.exp (-α₀ * N) < K₀ * (4 * K₀)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hK₀
        _ = 1 / 4 := by field_simp [hK₀.ne']
    exact h1.trans hprod.le
  have hφp : ∀ t : ℝ, φ t p = p :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hLip p).mpr hFp
  have hvarN : fderiv ℝ (φ N) p = NormedSpace.exp (N • B) := by
    ext w j
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ fderiv ℝ (φ r) p w)
        (B (fderiv ℝ (φ u) p w)) (Ici u) u := fun u _ ↦ by
      have h := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hLip hF p w u
      simp only [φ, hφp u, B] at h ⊢
      exact h.hasDerivWithinAt
    have h := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      ((TauCeti.continuous_fderiv_flowOfLipschitz hLip hF p).clm_apply
        continuous_const).continuousOn hderiv hN_pos.le
    have h0 : fderiv ℝ (φ 0) p w = w := by
      rw [show φ 0 = id from funext fun x ↦ φ.map_zero_apply x, fderiv_id]
      rfl
    have heqw : fderiv ℝ (φ N) p w = NormedSpace.exp (N • B) w :=
      h.trans (by rw [h0])
    exact congrFun heqw j
  have hφN_diff : DifferentiableAt ℝ (φ N) p :=
    (TauCeti.contDiff_flowOfLipschitz_apply 0 F hLip (by simpa using hF) N).differentiable
      one_ne_zero p
  have hfdN : HasFDerivAt (φ N) (NormedSpace.exp (N • B)) p := hvarN ▸ hφN_diff.hasFDerivAt
  have ho := hfdN.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp ho
  have hstep : ∀ x : Fin m → ℝ, ‖x - p‖ < δ → ‖φ N x - p‖ ≤ (1 / 2 : ℝ) * ‖x - p‖ := by
    intro x hx
    have h1 := hδ x (mem_ball_iff_norm.mpr hx)
    rw [hφp N] at h1
    have h2 : ‖NormedSpace.exp (N • B) (x - p)‖ ≤ (1 / 4 : ℝ) * ‖x - p‖ := by
      calc
        ‖NormedSpace.exp (N • B) (x - p)‖ ≤ ‖NormedSpace.exp (N • B)‖ * ‖x - p‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 4 : ℝ) * ‖x - p‖ := mul_le_mul_of_nonneg_right hnorm_exp_le (norm_nonneg _)
    calc
      ‖φ N x - p‖ = ‖(φ N x - p - NormedSpace.exp (N • B) (x - p)) +
          NormedSpace.exp (N • B) (x - p)‖ := by abel_nf
      _ ≤ ‖φ N x - p - NormedSpace.exp (N • B) (x - p)‖ +
          ‖NormedSpace.exp (N • B) (x - p)‖ := norm_add_le _ _
      _ ≤ (1 / 4 : ℝ) * ‖x - p‖ + (1 / 4 : ℝ) * ‖x - p‖ := add_le_add h1 h2
      _ = (1 / 2 : ℝ) * ‖x - p‖ := by ring
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Metric.ball_mem_nhds p hδ_pos))
  let T₀ : ℝ := max T₁ 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right _ _
  have h_iter : ∀ q : ℕ, ‖φ (T₀ + q * N) u₀ - p‖ ≤ (1 / 2 : ℝ) ^ q * δ := by
    intro q
    induction q with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
      exact (mem_ball_iff_norm.mp (hT₁ T₀ (le_max_left _ _))).le
    | succ q ih =>
      have hq_lt : ‖φ (T₀ + q * N) u₀ - p‖ < δ :=
        mem_ball_iff_norm.mp (hT₁ (T₀ + q * N)
          ((le_max_left T₁ 0).trans (le_add_of_nonneg_right (by positivity))))
      have heq_flow : φ (T₀ + (q + 1 : ℕ) * N) u₀ = φ N (φ (T₀ + q * N) u₀) := by
        rw [← φ.map_add]
        congr 1
        push_cast
        ring
      rw [heq_flow, pow_succ', mul_assoc]
      exact (hstep _ hq_lt).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let α : ℝ := Real.log 2 / N
  have hα_pos : 0 < α := div_pos (Real.log_pos one_lt_two) hN_pos
  have hcont_seg : ContinuousOn (fun s : ℝ ↦ ‖φ s u₀ - p‖) (Icc 0 T₀) :=
    (((φ.continuous continuous_id continuous_const).sub continuous_const).norm).continuousOn
  obtain ⟨s_max, -, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT₀_nonneg) hcont_seg
  let C₁ : ℝ := (‖φ s_max u₀ - p‖ + 1) * Real.exp (α * T₀)
  let C₂ : ℝ := 2 * Real.exp ((K : ℝ) * N) * δ * Real.exp (α * T₀) + 1
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _), α, hα_pos, ?_⟩
  intro t ht
  rcases le_or_gt t T₀ with ht_le | ht_gt
  · have hle : ‖φ t u₀ - p‖ ≤ ‖φ s_max u₀ - p‖ := hs_max ⟨ht, ht_le⟩
    have hexp_ge : 1 ≤ Real.exp (α * (T₀ - t)) :=
      Real.one_le_exp (mul_nonneg hα_pos.le (sub_nonneg.mpr ht_le))
    calc
      ‖φ t u₀ - p‖ ≤ ‖φ s_max u₀ - p‖ + 1 := by linarith
      _ ≤ (‖φ s_max u₀ - p‖ + 1) * Real.exp (α * (T₀ - t)) :=
        le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C₁ * Real.exp (-α * t) := by
        dsimp [C₁]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ max C₁ C₂ * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · let q : ℕ := ⌊(t - T₀) / N⌋₊
    let r : ℝ := t - (T₀ + q * N)
    have hr_nonneg : 0 ≤ r := by
      dsimp [r, q]
      have h1 := Nat.floor_le (div_nonneg (sub_pos.mpr ht_gt).le hN_pos.le)
      have h2 := (le_div_iff₀ hN_pos).mp h1
      linarith
    have hr_le : r ≤ N := by
      dsimp [r, q]
      have h1 := (div_lt_iff₀ hN_pos).mp (Nat.lt_floor_add_one ((t - T₀) / N))
      linarith
    have hflow_split : φ t u₀ = φ r (φ (T₀ + q * N) u₀) := by
      rw [← φ.map_add]
      congr 1
      dsimp [r]
      ring
    have hlip_r := (TauCeti.lipschitzWith_flowOfLipschitz hLip r).dist_le_mul
      (φ (T₀ + q * N) u₀) p
    rw [hφp r, dist_eq_norm, dist_eq_norm] at hlip_r
    have hexp_lip_le : ((Real.exp ((K : ℝ) * |r|)).toNNReal : ℝ) ≤ Real.exp ((K : ℝ) * N) := by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, abs_of_nonneg hr_nonneg]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_le (NNReal.coe_nonneg K))
    have hpow_le : (1 / 2 : ℝ) ^ q ≤ 2 * Real.exp (-α * (t - T₀)) := by
      have hqp1 : t - T₀ < (q + 1 : ℝ) * N := by
        have h1 := (div_lt_iff₀ hN_pos).mp (Nat.lt_floor_add_one ((t - T₀) / N))
        simpa [q] using h1
      have hexp_pow : (1 / 2 : ℝ) ^ q = Real.exp (-(q : ℝ) * Real.log 2) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow,
          ← Real.rpow_natCast 2 q, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
        congr 1
        ring
      have h2_eq : (2 : ℝ) * Real.exp (-α * (t - T₀)) =
          Real.exp (Real.log 2 - α * (t - T₀)) := by
        rw [Real.exp_sub, Real.exp_log zero_lt_two, div_eq_mul_inv, ← Real.exp_neg,
          show -(α * (t - T₀)) = -α * (t - T₀) by ring]
      rw [hexp_pow, h2_eq, Real.exp_le_exp]
      have hmul_log : α * (t - T₀) < (q + 1 : ℝ) * Real.log 2 := by
        dsimp [α]
        calc
          Real.log 2 / N * (t - T₀) < Real.log 2 / N * ((q + 1 : ℝ) * N) :=
            mul_lt_mul_of_pos_left hqp1 (div_pos (Real.log_pos one_lt_two) hN_pos)
          _ = (q + 1 : ℝ) * Real.log 2 := by field_simp [hN_pos.ne']
      linarith
    calc
      ‖φ t u₀ - p‖ = ‖φ r (φ (T₀ + q * N) u₀) - p‖ := by rw [hflow_split]
      _ ≤ ((Real.exp ((K : ℝ) * |r|)).toNNReal : ℝ) * ‖φ (T₀ + q * N) u₀ - p‖ := hlip_r
      _ ≤ Real.exp ((K : ℝ) * N) * ((1 / 2 : ℝ) ^ q * δ) :=
        mul_le_mul hexp_lip_le (h_iter q) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp ((K : ℝ) * N) * (2 * Real.exp (-α * (t - T₀)) * δ) := by
        gcongr
      _ = (2 * Real.exp ((K : ℝ) * N) * δ * Real.exp (α * T₀)) * Real.exp (-α * t) := by
        have hexp_split : Real.exp (-α * (t - T₀)) = Real.exp (α * T₀) * Real.exp (-α * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_split]
        ring
      _ ≤ C₂ * Real.exp (-α * t) := by
        dsimp [C₂]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ max C₁ C₂ * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end ExponentialStability

/-! ### Barbalat's Lemma and One-Dimensional Critical Trapping -/

section BarbalatAndTrapping

/-- Barbalat's lemma for globally Lipschitz functions: if `h : ℝ → ℝ` is `K`-Lipschitz and
`∫ t in 0..T, (h t)^2` is uniformly bounded for `T ≥ 0`, then `h t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_lipschitz_sq_integral_bdd {h : ℝ → ℝ} {K B : ℝ}
    (hK : 0 < K) (hlip : ∀ t s : ℝ, |h t - h s| ≤ K * |t - s|)
    (hint_bdd : ∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, (h t) ^ 2 ≤ B) :
    Filter.Tendsto h Filter.atTop (𝓝 0) := by
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε / K, div_pos hε hK, fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs ⊢
    calc
      |h s - h t| ≤ K * |s - t| := hlip s t
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hs hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  let I : Ici (0 : ℝ) → ℝ := fun T ↦ ∫ t in (0 : ℝ)..(T : ℝ), (h t) ^ 2
  have hI_mono : Monotone I := by
    intro T₁ T₂ hle
    exact intervalIntegral.integral_mono_interval le_rfl T₁.2 hle
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg (h t))
      ((hcont.pow 2).intervalIntegrable _ _)
  have hI_bdd : BddAbove (Set.range I) := ⟨B, by rintro _ ⟨T, rfl⟩; exact hint_bdd T T.2⟩
  have hI_tend : Filter.Tendsto I Filter.atTop (𝓝 (⨆ T : Ici (0 : ℝ), I T)) :=
    tendsto_atTop_ciSup hI_mono hI_bdd
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let η : ℝ := ε ^ 3 / (16 * K)
  have hη : 0 < η := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hI_tend η hη
  obtain ⟨t, ht_ge, ht_big⟩ := hfreq (max (T₀ : ℝ) 0)
  rw [Real.dist_eq, sub_zero] at ht_big
  have ht_nonneg : 0 ≤ t := (le_max_right _ _).trans ht_ge
  let δ : ℝ := ε / (2 * K)
  have hδ : 0 < δ := by positivity
  have hsub_int : ∫ s in t..(t + δ), (h s) ^ 2 =
      I ⟨t + δ, Set.mem_Ici.mpr (by linarith)⟩ - I ⟨t, ht_nonneg⟩ := by
    dsimp [I]
    symm
    rw [sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcont.pow 2).intervalIntegrable 0 t)
      ((hcont.pow 2).intervalIntegrable t (t + δ))).symm
  have hlower : ε ^ 3 / (8 * K) ≤ ∫ s in t..(t + δ), (h s) ^ 2 := by
    have hpt : ∀ s ∈ Icc t (t + δ), ε ^ 2 / 4 ≤ (h s) ^ 2 := by
      intro s hs
      have hdiff : |h t - h s| ≤ ε / 2 := by
        calc
          |h t - h s| ≤ K * |t - s| := hlip t s
          _ = K * (s - t) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          _ ≤ K * δ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hs.2) hK.le
          _ = ε / 2 := by dsimp [δ]; field_simp [hK.ne']
      have habs_s : ε / 2 ≤ |h s| := by
        have htri : |h t| - |h s| ≤ |h t - h s| := abs_sub_abs_le_abs_sub (h t) (h s)
        linarith
      calc
        ε ^ 2 / 4 = (ε / 2) ^ 2 := by ring
        _ ≤ |h s| ^ 2 := pow_le_pow_left₀ (by positivity) habs_s 2
        _ = (h s) ^ 2 := sq_abs (h s)
    calc
      ε ^ 3 / (8 * K) = δ * (ε ^ 2 / 4) := by dsimp [δ]; field_simp [hK.ne']; ring
      _ = ∫ _s in t..(t + δ), (ε ^ 2 / 4) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ s in t..(t + δ), (h s) ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_const) ((hcont.pow 2).intervalIntegrable _ _) hpt
  have ht_ge_T₀ : T₀ ≤ ⟨t, ht_nonneg⟩ := Subtype.mk_le_mk.mpr ((le_max_left _ _).trans ht_ge)
  have hdist1 := hT₀ ⟨t, ht_nonneg⟩ ht_ge_T₀
  have hle_sup : I ⟨t + δ, Set.mem_Ici.mpr (by linarith)⟩ ≤ ⨆ T : Ici (0 : ℝ), I T :=
    le_ciSup hI_bdd _
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_ciSup hI_bdd _))] at hdist1
  have hupper : I ⟨t + δ, Set.mem_Ici.mpr (by linarith)⟩ - I ⟨t, ht_nonneg⟩ < η := by linarith
  rw [← hsub_int] at hupper
  have hlt_eta : ε ^ 3 / (8 * K) < η := hlower.trans_lt hupper
  dsimp [η] at hlt_eta
  have hdiv : ε ^ 3 / (16 * K) < ε ^ 3 / (8 * K) := by
    gcongr
    linarith
  linarith

/-- A continuous real function whose zeros are all isolated has finitely many zeros on any
compact interval `[a, b]`. -/
theorem finite_zeros_on_Icc_of_isolated {g : ℝ → ℝ} {a b : ℝ} (hg : Continuous g)
    (hisol : ∀ ψ : ℝ, g ψ = 0 → ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ → g ψ' = 0 → ψ' = ψ) :
    ({ψ ∈ Icc a b | g ψ = 0}).Finite := by
  let S : Set ℝ := {ψ ∈ Icc a b | g ψ = 0}
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hS_disc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨ψ, hψ_ab, hψ0⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hisol ψ hψ0
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball ψ δ, Metric.isOpen_ball, ?_⟩
    ext ⟨ψ', hψ'_ab, hψ'0⟩
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨fun hlt ↦ hδ ψ' hlt hψ'0, fun heq ↦ by subst heq; simpa using hδ_pos⟩
  exact hS_comp.finite (isDiscrete_iff_discreteTopology.mpr hS_disc)

/-- One-dimensional critical trapping: if `Ψ : (Fin m → ℝ) × ℝ → ℝ` is continuous,
$2\pi$-periodic in its second argument, and has isolated zeros at `p_prev`, and if a continuous
coordinate trajectory `y_traj` satisfies `v_traj t → p_prev` and `Ψ (v_traj t, y_traj t) → 0`,
then `y_traj t` converges to a zero `y_star` of `Ψ (p_prev, ·)`. -/
theorem tendsto_last_coord_of_deriv_tendsto_zero {m : ℕ}
    {Ψ : (Fin m → ℝ) × ℝ → ℝ} {v_traj : ℝ → Fin m → ℝ} {y_traj : ℝ → ℝ} {p_prev : Fin m → ℝ}
    (hΨ_cont : Continuous Ψ)
    (hΨ_per : ∀ (v : Fin m → ℝ) (s : ℝ), Ψ (v, s + 2 * Real.pi) = Ψ (v, s))
    (hΨ_isol : ∀ ψ : ℝ, Ψ (p_prev, ψ) = 0 →
      ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ → Ψ (p_prev, ψ') = 0 → ψ' = ψ)
    (hy_cont : Continuous y_traj)
    (hv_tend : Filter.Tendsto v_traj Filter.atTop (𝓝 p_prev))
    (hΨ_tend : Filter.Tendsto (fun t : ℝ ↦ Ψ (v_traj t, y_traj t)) Filter.atTop (𝓝 0)) :
    ∃ y_star : ℝ, Ψ (p_prev, y_star) = 0 ∧
      Filter.Tendsto y_traj Filter.atTop (𝓝 y_star) := by
  have hΨ_zper : ∀ (v : Fin m → ℝ) (q : ℤ) (s : ℝ),
      Ψ (v, s + q * (2 * Real.pi)) = Ψ (v, s) := by
    intro v q s
    have hper1 : Function.Periodic (fun r ↦ Ψ (v, r)) (2 * Real.pi) := fun r ↦ hΨ_per v r
    simpa [mul_comm] using hper1.int_mul q s
  have hfin_per : ({ψ ∈ Icc (0 : ℝ) (2 * Real.pi) | Ψ (p_prev, ψ) = 0}).Finite :=
    finite_zeros_on_Icc_of_isolated (hΨ_cont.comp (continuous_const.prodMk continuous_id)) hΨ_isol
  have hinf_Ioo : (Ioo (0 : ℝ) (2 * Real.pi)).Infinite :=
    Ioo_infinite (by positivity)
  have hex_reg : ∃ s_reg ∈ Ioo (0 : ℝ) (2 * Real.pi), Ψ (p_prev, s_reg) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hinf_Ioo
    refine hfin_per.subset fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hall s hs⟩
  obtain ⟨s_reg, -, hs_reg_ne⟩ := hex_reg
  let η : ℝ := |Ψ (p_prev, s_reg)| / 2
  have hη_pos : 0 < η := half_pos (abs_pos.mpr hs_reg_ne)
  have h_reg_tend : Filter.Tendsto (fun t : ℝ ↦ Ψ (v_traj t, s_reg)) Filter.atTop
      (𝓝 (Ψ (p_prev, s_reg))) :=
    (hΨ_cont.tendsto (p_prev, s_reg)).comp (hv_tend.prodMk_nhds tendsto_const_nhds)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp h_reg_tend η hη_pos)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hΨ_tend η hη_pos)
  let T_trap : ℝ := max T₀ T₁
  have hno_cross : ∀ t ≥ T_trap, ∀ q : ℤ, y_traj t ≠ s_reg + q * (2 * Real.pi) := by
    intro t ht q hy_eq
    have h1 := hT₀ t ((le_max_left _ _).trans ht)
    have h2 := hT₁ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq] at h1 h2
    rw [sub_zero] at h2
    have hper_eq : Ψ (v_traj t, y_traj t) = Ψ (v_traj t, s_reg) := by
      rw [hy_eq, hΨ_zper]
    rw [hper_eq] at h2
    have htri : |Ψ (p_prev, s_reg)| - |Ψ (v_traj t, s_reg)| ≤
        |Ψ (v_traj t, s_reg) - Ψ (p_prev, s_reg)| :=
      abs_sub_abs_le_abs_sub _ _ |>.trans (abs_sub_comm _ _).le
    dsimp [η] at h1 h2
    linarith
  let q₀ : ℤ := ⌊(y_traj T_trap - s_reg) / (2 * Real.pi)⌋
  let a₀ : ℝ := s_reg + q₀ * (2 * Real.pi)
  let b₀ : ℝ := s_reg + (q₀ + 1 : ℤ) * (2 * Real.pi)
  have hy_Ttrap : y_traj T_trap ∈ Icc a₀ b₀ := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlo := Int.sub_floor_div_mul_nonneg (y_traj T_trap - s_reg) h2pi
    have hhi := (Int.sub_floor_div_mul_lt (y_traj T_trap - s_reg) h2pi).le
    dsimp [a₀, b₀, q₀]
    push_cast
    constructor <;> linarith
  have htrap : ∀ t ≥ T_trap, y_traj t ∈ Icc a₀ b₀ := by
    intro t ht
    constructor
    · by_contra hlt
      push Not at hlt
      have ha_le : a₀ ≤ y_traj T_trap := hy_Ttrap.1
      have ha_mem : a₀ ∈ uIcc (y_traj T_trap) (y_traj t) := by
        rw [uIcc_of_ge (hlt.le.trans ha_le)]
        exact ⟨hlt.le, ha_le⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_uIcc hy_cont.continuousOn ha_mem
      rw [uIcc_of_le ht] at hs_mem
      exact hno_cross s hs_mem.1 q₀ hs_eq
    · by_contra hgt
      push Not at hgt
      have hb_ge : y_traj T_trap ≤ b₀ := hy_Ttrap.2
      have hb_mem : b₀ ∈ uIcc (y_traj T_trap) (y_traj t) := by
        rw [uIcc_of_le (hb_ge.trans hgt.le)]
        exact ⟨hb_ge, hgt.le⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_uIcc hy_cont.continuousOn hb_mem
      rw [uIcc_of_le ht] at hs_mem
      exact hno_cross s hs_mem.1 (q₀ + 1) hs_eq
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop y_traj :=
    ⟨b₀, Filter.eventually_atTop.mpr ⟨T_trap, fun t ht ↦ (htrap t ht).2⟩⟩
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop y_traj :=
    ⟨a₀, Filter.eventually_atTop.mpr ⟨T_trap, fun t ht ↦ (htrap t ht).1⟩⟩
  have hcobdd_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop y_traj :=
    hbdd_below.isCobounded_le
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop y_traj :=
    hbdd_above.isCobounded_ge
  let L_inf : ℝ := Filter.liminf y_traj Filter.atTop
  let L_sup : ℝ := Filter.limsup y_traj Filter.atTop
  have hL_le : L_inf ≤ L_sup := Filter.liminf_le_limsup hbdd_above hbdd_below
  have hL_eq : L_inf = L_sup := by
    by_contra hne
    have hlt : L_inf < L_sup := lt_of_le_of_ne hL_le hne
    have hfin_ab : ({ψ ∈ Icc a₀ b₀ | Ψ (p_prev, ψ) = 0}).Finite :=
      finite_zeros_on_Icc_of_isolated (hΨ_cont.comp (continuous_const.prodMk continuous_id)) hΨ_isol
    have ha_le_inf : a₀ ≤ L_inf :=
      le_liminf_of_le hcobdd_ge (Filter.eventually_atTop.mpr ⟨T_trap, fun t ht ↦ (htrap t ht).1⟩)
    have hsup_le_b : L_sup ≤ b₀ :=
      limsup_le_of_le hcobdd_le (Filter.eventually_atTop.mpr ⟨T_trap, fun t ht ↦ (htrap t ht).2⟩)
    have hex_c : ∃ c ∈ Ioo L_inf L_sup, Ψ (p_prev, c) ≠ 0 := by
      by_contra hall_c
      push Not at hall_c
      apply Ioo_infinite hlt
      refine hfin_ab.subset fun c hc ↦ ⟨⟨ha_le_inf.trans hc.1.le, hc.2.le.trans hsup_le_b⟩,
        hall_c c hc⟩
    obtain ⟨c, hc_Ioo, hc_ne⟩ := hex_c
    let η' : ℝ := |Ψ (p_prev, c)| / 2
    have hη'_pos : 0 < η' := half_pos (abs_pos.mpr hc_ne)
    have hc_tend : Filter.Tendsto (fun t : ℝ ↦ Ψ (v_traj t, c)) Filter.atTop
        (𝓝 (Ψ (p_prev, c))) :=
      (hΨ_cont.tendsto (p_prev, c)).comp (hv_tend.prodMk_nhds tendsto_const_nhds)
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hc_tend η' hη'_pos)
    obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hΨ_tend η' hη'_pos)
    let S_all : ℝ := max S₀ S₁
    have hfreq_lt : ∃ᶠ t in Filter.atTop, y_traj t < c :=
      Filter.frequently_lt_of_liminf_lt hcobdd_ge hc_Ioo.1
    have hfreq_gt : ∃ᶠ t in Filter.atTop, c < y_traj t :=
      Filter.frequently_lt_of_lt_limsup hcobdd_le hc_Ioo.2
    obtain ⟨t₁, ht₁_ge, ht₁_lt⟩ := (Filter.frequently_atTop.mp hfreq_lt) S_all
    obtain ⟨t₂, ht₂_ge, ht₂_gt⟩ := (Filter.frequently_atTop.mp hfreq_gt) S_all
    have hc_uIcc : c ∈ uIcc (y_traj t₁) (y_traj t₂) := by
      rw [uIcc_of_le (ht₁_lt.le.trans ht₂_gt.le)]
      exact ⟨ht₁_lt.le, ht₂_gt.le⟩
    obtain ⟨t₃, ht₃_mem, ht₃_eq⟩ := intermediate_value_uIcc hy_cont.continuousOn hc_uIcc
    have ht₃_ge : S_all ≤ t₃ := by
      rcases le_total t₁ t₂ with h12 | h21
      · rw [uIcc_of_le h12] at ht₃_mem; exact ht₁_ge.trans ht₃_mem.1
      · rw [uIcc_of_ge h21] at ht₃_mem; exact ht₂_ge.trans ht₃_mem.1
    have hd1 := hS₀ t₃ ((le_max_left _ _).trans ht₃_ge)
    have hd2 := hS₁ t₃ ((le_max_right _ _).trans ht₃_ge)
    rw [Real.dist_eq] at hd1 hd2
    rw [sub_zero, ht₃_eq] at hd2
    have htri : |Ψ (p_prev, c)| - |Ψ (v_traj t₃, c)| ≤
        |Ψ (v_traj t₃, c) - Ψ (p_prev, c)| :=
      (abs_sub_abs_le_abs_sub _ _).trans (abs_sub_comm _ _).le
    dsimp [η'] at hd1 hd2
    linarith
  have hy_tend : Filter.Tendsto y_traj Filter.atTop (𝓝 L_inf) :=
    tendsto_of_liminf_eq_limsup rfl hL_eq.symm hbdd_above hbdd_below
  have hΨ_lim : Filter.Tendsto (fun t : ℝ ↦ Ψ (v_traj t, y_traj t)) Filter.atTop
      (𝓝 (Ψ (p_prev, L_inf))) :=
    (hΨ_cont.tendsto (p_prev, L_inf)).comp (hv_tend.prodMk_nhds hy_tend)
  exact ⟨L_inf, tendsto_nhds_unique hΨ_lim hΨ_tend, hy_tend⟩

end BarbalatAndTrapping

end Papers.arxiv_2411_04990
