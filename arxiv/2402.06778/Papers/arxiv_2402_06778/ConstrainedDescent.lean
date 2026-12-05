module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.ConstrainedPotentials

import Papers.arxiv_2402_06778.ConstrainedOneStepDescent
import Papers.arxiv_2402_06778.ConstrainedPrimalDecay

/-!
# EC-DQN Convergence Core

Proves the general EC-DQN convergence core (`ecdqn_descent_general`) from arbitrary
initialization under heterogeneous bounded step-size schedules for `arXiv:2402.06778v1`
(Theorem 3).
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

section Helpers

private lemma tendsto_zero_of_sum_sq_le {a : ℕ → ℝ} {U : ℝ}
    (h : ∀ t : ℕ, ∑ l ∈ Finset.range (t + 1), a l ^ 2 ≤ U) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  let s n := ∑ l ∈ Finset.range n, a l ^ 2
  have hbd : BddAbove (Set.range s) := ⟨max U 0, by
    rintro _ ⟨_ | m, rfl⟩
    · simp only [s, Finset.range_zero, Finset.sum_empty, le_max_iff, le_refl, or_true]
    · exact (h m).trans (le_max_left U 0)⟩
  have hl := tendsto_atTop_ciSup (f := s) (fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hmn) fun _ _ _ ↦ sq_nonneg _) hbd
  have hsq : Filter.Tendsto (fun l ↦ a l ^ 2) Filter.atTop (nhds 0) := by
    have hd := (hl.comp (Filter.tendsto_add_atTop_nat 1)).sub hl; rw [sub_self] at hd
    exact hd.congr fun l ↦ by dsimp only [Function.comp_def, s]; rw [Finset.sum_range_succ]; ring
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at hs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hs)

private lemma sum_sq_le_of_sqrt_le {u : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (h : Real.sqrt (∑ l ∈ Finset.range n, u l ^ 2) ≤ C) : ∑ l ∈ Finset.range n, u l ^ 2 ≤ C ^ 2 :=
  (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

private lemma sum_range_mul_le_const {u v : ℕ → ℝ} {U V : ℝ} {n : ℕ}
    (hU : Real.sqrt (∑ l ∈ Finset.range n, u l ^ 2) ≤ U)
    (hV : Real.sqrt (∑ l ∈ Finset.range n, v l ^ 2) ≤ V) :
    ∑ l ∈ Finset.range n, u l * v l ≤ U * V := by
  refine ((le_abs_self _).trans ?_).trans
    (mul_le_mul hU hV (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hU))
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) u v)

private lemma sum_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, q ^ l ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (sub_pos.mpr hq1)]
  have hid : (∑ l ∈ Finset.range n, q ^ l) * (1 - q) = 1 - q ^ n := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, sub_self]
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [hid]; linarith only [pow_nonneg hq0 n]

private lemma sqrt_sum_range_const_mul {c : ℝ} (hc : 0 ≤ c) (u : ℕ → ℝ) (n : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range n, (c * u l) ^ 2) =
      c * Real.sqrt (∑ l ∈ Finset.range n, u l ^ 2) := by
  rw [show ∑ l ∈ Finset.range n, (c * u l) ^ 2 = c ^ 2 * ∑ l ∈ Finset.range n, u l ^ 2 by
    simp_rw [mul_pow, ← Finset.mul_sum], Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma ecdqn_stepBound_unpack {lam Lmax μB γB rα αmax : ℝ} {N : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hLmax : 0 < Lmax) (hμ : 0 < μB) (hrp : 0 < rα)
    (hα0 : 0 < αmax) (hN : 0 < N) (hα_lt : αmax < ecdqnStepBound lam Lmax μB γB rα N) :
    let Cx := μB⁻¹ * Lmax; let Cp := μB⁻¹ * Real.sqrt (N : ℝ)
    let mxp := ecdqnCoeffXP lam Lmax μB Cp; let mvp := ecdqnCoeffVP lam Lmax μB Cp
    let qC := (μB⁻¹ / Real.sqrt (N : ℝ)) * (mvp + Lmax * mxp) +
      3 * (Lmax / (2 * (N : ℝ))) * (Cp + μB⁻¹ * mvp + Cx * mxp) ^ 2
    αmax ≤ 1 ∧ αmax * lam * (lam + 2 * rα) < (1 - lam) / 2 ∧
      lam * αmax * Cx < (1 - lam) / 2 ∧ lam * Lmax * αmax * μB⁻¹ < (1 - lam) / 2 ∧
      αmax * Cx ≤ 1 ∧ 4 * lam ^ 2 * Lmax * (2 + lam) * μB⁻¹ / (1 - lam) ^ 2 * αmax < 1 / 2 ∧
      αmax * qC < γB⁻¹ / (2 * rα) := by
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1; have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmxp := ecdqnCoeffXP_nonneg hlam0 hlam1 hLmax.le hμ (by positivity : 0 ≤ μB⁻¹ * Real.sqrt N)
  have hmvp := ecdqnCoeffVP_nonneg hlam0 hlam1 hLmax.le hμ (by positivity : 0 ≤ μB⁻¹ * Real.sqrt N)
  rw [ecdqnStepBound_def] at hα_lt
  have h1 := lt_of_lt_of_le hα_lt (min_le_right _ _)
  have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have h3 := lt_of_lt_of_le h2 (min_le_right _ _)
  have h4 := lt_of_lt_of_le h3 (min_le_right _ _)
  have hdiv {a b c : ℝ} (hb : 0 ≤ b) (h : αmax < a / (c * (b + 1))) (hc : 0 < c) :
      αmax * b < a / c := by
    rw [lt_div_iff₀ (by positivity)] at h; rw [lt_div_iff₀ hc]; nlinarith only [h, hα0, hc]
  have hcv : lam * Lmax * αmax * μB⁻¹ < (1 - lam) / 2 := by
    convert hdiv (by positivity) (lt_of_lt_of_le h2 (min_le_left _ _)) two_pos using 1; ring
  refine ⟨(lt_of_lt_of_le hα_lt (min_le_left _ _)).le,
    by rw [mul_assoc]; exact hdiv (by positivity) (lt_of_lt_of_le h1 (min_le_left _ _)) two_pos,
    by convert hcv using 1; ring, hcv,
    by have h := lt_of_lt_of_le h3 (min_le_left _ _); rw [lt_div_iff₀ (by positivity)] at h
       nlinarith only [h, hα0],
    by have h := lt_of_lt_of_le h4 (min_le_left _ _); rw [lt_div_iff₀ (by positivity)] at h
       rw [mul_comm _ αmax, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos h1m)]
       nlinarith only [h, hα0],
    by convert hdiv (by positivity) (lt_of_lt_of_le h4 (min_le_right _ _))
         (by linarith only [hrp]) using 2; ring⟩

private lemma ecdqn_tele_quad_le {αmax γinv rα cPV Lmax cD mvp mxp dP V0 X0 D0 P : ℝ}
    (hα0 : 0 ≤ αmax) (hrp : 0 < rα)
    (hq : αmax * (cPV * (mvp + Lmax * mxp) + 3 * cD * dP ^ 2) < γinv / (2 * rα)) :
    αmax * (-(γinv / rα) * P ^ 2 + cPV * (P * (mvp * αmax * P + V0)) +
        (cPV * Lmax) * (P * (mxp * αmax * P + X0))) +
      cD * αmax ^ 2 * (3 * dP ^ 2 * P ^ 2 + 3 * D0 ^ 2) ≤
      -(αmax * γinv / (2 * rα)) * P ^ 2 +
        (αmax * (cPV * V0 + (cPV * Lmax) * X0)) * P + 3 * cD * αmax ^ 2 * D0 ^ 2 := by
  have h1 : αmax * (-(γinv / rα) + αmax * (cPV * (mvp + Lmax * mxp) + 3 * cD * dP ^ 2)) ≤
      -(αmax * γinv / (2 * rα)) := by
    have hq' : -(γinv / rα) + αmax * (cPV * (mvp + Lmax * mxp) + 3 * cD * dP ^ 2) ≤
        -(γinv / (2 * rα)) := by
      linarith only [hq, show γinv / rα = 2 * (γinv / (2 * rα)) by field_simp [hrp.ne']]
    exact (mul_le_mul_of_nonneg_left hq' hα0).trans_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg P),
    show αmax * (-(γinv / rα) * P ^ 2 + cPV * (P * (mvp * αmax * P + V0)) +
      (cPV * Lmax) * (P * (mxp * αmax * P + X0))) +
      cD * αmax ^ 2 * (3 * dP ^ 2 * P ^ 2 + 3 * D0 ^ 2) =
      αmax * (-(γinv / rα) + αmax * (cPV * (mvp + Lmax * mxp) + 3 * cD * dP ^ 2)) * P ^ 2 +
      (αmax * (cPV * V0 + (cPV * Lmax) * X0)) * P + 3 * cD * αmax ^ 2 * D0 ^ 2 by ring]

private lemma gronwall_tele_sum_sq {Δ p η : ℕ → ℝ} {a Bp Cp0 Lmax H C q : ℝ} (ha : 0 < a)
    (hL : 0 < Lmax) (hH : 0 ≤ H) (hCp0 : 0 ≤ Cp0) (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hΔ0 : ∀ n, 0 ≤ Δ n) (hη0 : ∀ n, 0 ≤ η n) (hη_le : ∀ n, η n ≤ C * q ^ n)
    (hη_sum : ∀ n, ∑ l ∈ Finset.range n, η l ≤ H)
    (htele : ∀ t, let P := Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2)
      Δ (t + 1) - Δ 0 ≤ (∑ l ∈ Finset.range (t + 1), η l * Δ l) + (Lmax / 2) * H -
        a * P ^ 2 + Bp * P + Cp0) :
    ∃ MΔ UP : ℝ, 0 ≤ MΔ ∧ (∀ k, Δ k ≤ MΔ) ∧ (∀ t, ∑ l ∈ Finset.range (t + 1), p l ^ 2 ≤ UP) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  let E := Δ 0 + (Lmax / 2) * H + Bp ^ 2 / (4 * a) + Cp0
  have hrec : ∀ n, Δ n ≤ E + ∑ l ∈ Finset.range n, η l * Δ l
    | 0 => by dsimp only [E]; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
              linarith only [show 0 ≤ (Lmax / 2) * H + Bp ^ 2 / (4 * a) + Cp0 by positivity]
    | t + 1 => by
      let P := Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2)
      dsimp only [E]; linarith only [htele t,
        div_nonneg (sq_nonneg (2 * a * P - Bp)) (by positivity : (0 : ℝ) ≤ 4 * a),
        show Bp ^ 2 / (4 * a) - (-a * P ^ 2 + Bp * P) =
          (2 * a * P - Bp) ^ 2 / (4 * a) by field_simp [ha.ne']; ring]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (by simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C / (1 - q))) (1 / 2) (by norm_num)
  have htail (n : ℕ) : ∑ l ∈ Finset.Ico N₀ n, η l ≤ 1 / 2 := by
    have h2 := (Real.dist_eq _ 0).symm ▸ (hN₀ N₀ le_rfl).le
    rw [sub_zero, abs_of_nonneg (by positivity)] at h2
    rw [Finset.sum_Ico_eq_sum_range]
    have hstep1 : ∑ k ∈ Finset.range (n - N₀), η (N₀ + k) ≤
        (C * q ^ N₀) * ∑ k ∈ Finset.range (n - N₀), q ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ (hη_le (N₀ + k)).trans_eq (by rw [pow_add]; ring)
    have hstep2 : (C * q ^ N₀) * ∑ k ∈ Finset.range (n - N₀), q ^ k ≤
        C / (1 - q) * q ^ N₀ :=
      (mul_le_mul_of_nonneg_left (sum_geom_le hq0 hq1 (n - N₀)) (by positivity)).trans_eq
        (by field_simp [h1mq.ne'])
    exact (hstep1.trans hstep2).trans h2
  let E₀ := E + ∑ l ∈ Finset.range N₀, η l * Δ l
  let MΔ := max (∑ l ∈ Finset.range N₀, Δ l) (2 * E₀)
  have hMΔ : 0 ≤ MΔ := le_trans (by
    have h1 : 0 ≤ E := by have := hΔ0 0; dsimp only [E]; positivity
    have h2 := Finset.sum_nonneg fun l (_ : l ∈ Finset.range N₀) ↦ mul_nonneg (hη0 l) (hΔ0 l)
    dsimp only [E₀]; linarith only [h1, h2]) (le_max_right _ _)
  have hΔ_bd (n : ℕ) : Δ n ≤ MΔ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < N₀
      · exact (Finset.single_le_sum (fun l _ ↦ hΔ0 l) (Finset.mem_range.mpr hlt)).trans
          (le_max_left _ _)
      · have hge := Nat.not_lt.mp hlt
        have hico := ((Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
          (ih l (Finset.mem_Ico.mp hl).2) (hη0 l)).trans_eq (Finset.sum_mul ..).symm).trans
          (mul_le_mul_of_nonneg_right (htail n) hMΔ)
        linarith only [hrec n, (Finset.sum_range_add_sum_Ico (fun l ↦ η l * Δ l) hge).symm, hico,
          show 2 * E₀ ≤ MΔ from le_max_right _ _]
  let c := Cp0 + Δ 0 + (MΔ + Lmax / 2) * H
  refine ⟨MΔ, 2 * (Bp / a) ^ 2 + 2 * c / a, hMΔ, hΔ_bd, fun t ↦ ?_⟩
  let P := Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2)
  have hηΔ := ((Finset.sum_le_sum fun l (_ : l ∈ Finset.range (t + 1)) ↦
    mul_le_mul_of_nonneg_left (hΔ_bd l) (hη0 l)).trans_eq
    (by rw [← Finset.sum_mul, mul_comm])).trans (mul_le_mul_of_nonneg_left (hη_sum (t + 1)) hMΔ)
  have h1 : a ^ 2 * P ^ 2 ≤ 2 * Bp ^ 2 + 2 * a * c := by
    have hle : a * P ^ 2 ≤ Bp * P + c := by
      dsimp only [c]; linarith only [htele t, hΔ0 (t + 1), hηΔ]
    nlinarith only [sq_nonneg (a * P - Bp), sq_nonneg Bp, mul_le_mul_of_nonneg_left hle ha.le]
  have h2 := div_le_div_of_nonneg_right h1 (sq_pos_of_pos ha).le
  rw [show (a ^ 2 * P ^ 2) / a ^ 2 = P ^ 2 by field_simp [ha.ne'],
    show (2 * Bp ^ 2 + 2 * a * c) / a ^ 2 = 2 * (Bp / a) ^ 2 + 2 * c / a by field_simp [ha.ne'],
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2; exact h2

end Helpers

section DisagreementAndDescent

variable {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ]

/-- General EC-DQN convergence core from arbitrary initialization under heterogeneous bounded
step sizes on general smooth convex coercive objectives (`Theorem 3`). -/
theorem ecdqn_descent_general {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 < Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ} (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} (hB : ∀ k i, HasSpectralBounds (B k i) μB γB) {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα)
    (hα_lt : αmax < ecdqnStepBound (mixingRate W) Lmax μB γB rα (Fintype.card ι))
    {xStar : EuclideanSpace ℝ κ} {βStar : EuclideanSpace ℝ μ}
    (hKKT : IsConstrainedKKT g A b xStar βStar) :
    Filter.Tendsto (fun k ↦ ‖(LinearMap.ker A.toEuclideanLin).starProjection
      (aggAvgGrad g (agentMeanVec (x k)))‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ecdqnPrimalRes A b (x k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ agentDisagreement (x k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ agentDisagreement (v k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto dx Filter.atTop (nhds 0) ∧ Filter.Tendsto d Filter.atTop (nhds 0) ∧
    ∃ M : ℝ, ∀ k, shiftedConstrainedObj f A b βStar (agentMeanVec (x k)) ≤ M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hB0 := (hasSpectralBounds_iff _ _ _).mp (hB 0 i₀)
  have hμ := hB0.2.1; have hγ := hμ.trans_le hB0.2.2.1; have hW' := (isConsensusMixing_iff W).mp hW
  have hlam0 := mixingRate_nonneg W; have hlam1 := hW'.2
  have hα0 := ((isBoundedStepSchedule_iff ..).mp hα).1
  have hrp : 0 < rα := lt_of_lt_of_le zero_lt_one (one_le_stepSizeRatio hα)
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hα1, hres_gap, hcx_gap, hcv_gap, hc_one, hprod, hq_lt⟩ :=
    ecdqn_stepBound_unpack hlam0 hlam1 hLmax hμ hrp hα0 Fintype.card_pos hα_lt
  let lam := mixingRate W; let sN := Real.sqrt (Fintype.card ι : ℝ)
  let Cx := μB⁻¹ * Lmax; let Cp := μB⁻¹ * sN; let K := kktLiftConstant A μB γB
  let mxp := ecdqnCoeffXP lam Lmax μB Cp; let mvp := ecdqnCoeffVP lam Lmax μB Cp
  let mxr := ecdqnCoeffXP lam Lmax μB K; let mvr := ecdqnCoeffVP lam Lmax μB K
  let dP := Cp + μB⁻¹ * mvp + Cx * mxp; let dR := K + μB⁻¹ * mvr + Cx * mxr
  have hCx : 0 ≤ Cx := by dsimp only [Cx]; positivity
  have hCp : 0 ≤ Cp := by dsimp only [Cp, sN]; positivity
  have hKnn := kktLiftConstant_nonneg A μB γB
  have hmxp0 := ecdqnCoeffXP_nonneg hlam0 hlam1 hLmax.le hμ hCp
  have hmvp0 := ecdqnCoeffVP_nonneg hlam0 hlam1 hLmax.le hμ hCp
  obtain ⟨qRes, R0, hq0, hq1, hR0, hr_bd⟩ :=
    ecdqn_primalRes_geometric_decay hW hseq hα hα1 hres_gap
  have hr_tend : Filter.Tendsto (fun k ↦ ecdqnPrimalRes A b (x k)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul R0)
      (fun _ ↦ norm_nonneg _) hr_bd)
  let R1 := R0 / (1 - qRes); have hR1 : 0 ≤ R1 := div_nonneg hR0 (sub_pos.mpr hq1).le
  have hr_l1 (n : ℕ) : ∑ l ∈ Finset.range n, ‖ecdqnPrimalRes A b (x l)‖ ≤ R1 :=
    ((Finset.sum_le_sum fun l _ ↦ hr_bd l).trans_eq (Finset.mul_sum ..).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_geom_le hq0 hq1 n) hR0).trans_eq (by dsimp only [R1]; ring))
  let p k := ‖(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g (agentMeanVec (x k)))‖
  let q k := Cp * p k + K * ‖ecdqnPrimalRes A b (x k)‖
  have hdx_q (k : ℕ) : ‖dx k‖ ≤ μB⁻¹ * ‖agentDisagreement (v k)‖ +
      Cx * ‖agentDisagreement (x k)‖ + q k :=
    (norm_dx_le_decomposed_primalRes hW'.1 hf hLmax.le hL hA hseq (hB k)).trans_eq
      (by dsimp only [Cx, Cp, K, p, q, sN]; ring)
  let eX := 2 * (‖agentDisagreement (x 0)‖ / Real.sqrt ((1 - lam) / 2) +
    (2 * lam * μB⁻¹ / (1 - lam)) * (‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2)))
  let eV := (2 * lam * Lmax * (2 + lam) / (1 - lam)) * eX +
    ‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2)
  let X0 := mxr * αmax * R1 + eX; let V0 := mvr * αmax * R1 + eV
  let D0 := dR * R1 + (μB⁻¹ * eV + Cx * eX)
  have hcum_all : ∀ t : ℕ, let P := Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2)
      cumDisagreementX x t ≤ mxp * αmax * P + X0 ∧ cumDisagreementV v t ≤ mvp * αmax * P + V0 ∧
      Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖dx l‖ ^ 2) ≤ dP * P + D0 := fun t ↦ by
    have hcb := ecdqn_cum_disagreement_bounds hW hf hLmax.le hL hseq hμ hCx hdx_q hα hα1
      hcx_gap hcv_gap hc_one hprod t
    have hQt : Real.sqrt (∑ l ∈ Finset.range (t + 1), q l ^ 2) ≤
        Cp * Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2) + K * R1 := by
      have ht := cum_l2_triangle_le (Finset.range (t + 1)) (fun l ↦ Cp * p l)
        (fun l ↦ K * ‖ecdqnPrimalRes A b (x l)‖)
      rw [sqrt_sum_range_const_mul hCp p (t + 1), sqrt_sum_range_const_mul hKnn _ (t + 1)] at ht
      have hsum_sq : ∑ l ∈ Finset.range (t + 1), ‖ecdqnPrimalRes A b (x l)‖ ^ 2 ≤
          (∑ l ∈ Finset.range (t + 1), ‖ecdqnPrimalRes A b (x l)‖) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_le_sum fun l hl ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun l ↦ ‖ecdqnPrimalRes A b (x l)‖)
              (fun _ _ ↦ norm_nonneg _) hl) (norm_nonneg _)
      have hsq_le : Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖ecdqnPrimalRes A b (x l)‖ ^ 2) ≤ R1 :=
        ((Real.sqrt_le_sqrt hsum_sq).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans (hr_l1 (t + 1))
      exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_le hKnn))
    have hX1 := ecdqnCoeffXP_nonneg hlam0 hlam1 hLmax.le hμ zero_le_one
    have hV1 := ecdqnCoeffVP_nonneg hlam0 hlam1 hLmax.le hμ zero_le_one
    refine ⟨(hcb.1.trans (add_le_add (mul_le_mul_of_nonneg_left hQt (mul_nonneg hX1 hα0.le))
      le_rfl)).trans_eq ?_, (hcb.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left hQt
        (mul_nonneg hV1 hα0.le)) le_rfl)).trans_eq ?_, (hcb.2.2.trans (add_le_add
        (mul_le_mul_of_nonneg_left hQt (by positivity)) le_rfl)).trans_eq ?_⟩
    · dsimp only [X0, mxp, mxr, eX, lam]
      rw [ecdqnCoeffXP_eq_mul_one _ Lmax μB Cp, ecdqnCoeffXP_eq_mul_one _ Lmax μB K]; ring
    · dsimp only [V0, mvp, mvr, eV, eX, lam]
      rw [ecdqnCoeffVP_eq_mul_one _ Lmax μB Cp, ecdqnCoeffVP_eq_mul_one _ Lmax μB K]; ring
    · dsimp only [D0, dP, dR, mxp, mvp, mxr, mvr, eV, eX, lam]
      rw [ecdqnCoeffXP_eq_mul_one _ Lmax μB Cp, ecdqnCoeffVP_eq_mul_one _ Lmax μB Cp,
        ecdqnCoeffXP_eq_mul_one _ Lmax μB K, ecdqnCoeffVP_eq_mul_one _ Lmax μB K]; ring
  let Ψ := shiftedConstrainedObj f A b βStar
  have hΨ_min := isMinOn_shiftedConstrainedObj_of_kkt hf hKKT
  let Δ l := Ψ (agentMeanVec (x l)) - Ψ xStar
  let η l := (αmax * K / sN) * ‖ecdqnPrimalRes A b (x l)‖; let H := (αmax * K / sN) * R1
  let cPV := μB⁻¹ / sN; let cD := Lmax / (2 * (Fintype.card ι : ℝ))
  let a := αmax * γB⁻¹ / (2 * rα); let Bp := αmax * (cPV * V0 + (cPV * Lmax) * X0)
  let Cp0 := 3 * cD * αmax ^ 2 * D0 ^ 2
  have hη_sum (n : ℕ) : ∑ l ∈ Finset.range n, η l ≤ H := by
    dsimp only [η, H, sN]; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hr_l1 n)
      (by positivity)
  have htele (t : ℕ) : let P := Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2)
      Δ (t + 1) - Δ 0 ≤ (∑ l ∈ Finset.range (t + 1), η l * Δ l) + (Lmax / 2) * H -
        a * P ^ 2 + Bp * P + Cp0 := by
    let P := Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2)
    obtain ⟨hXt, hVt, hDt⟩ := hcum_all t
    have hstep := Finset.sum_le_sum (s := Finset.range (t + 1)) fun l _ ↦
      ecdqn_step_psi_le hW'.1 hf hLmax hL hA hseq (hB l) hα hKKT
    rw [Finset.sum_range_sub (fun l ↦ Ψ (agentMeanVec (x l))) (t + 1)] at hstep
    have hD_sq : ∑ l ∈ Finset.range (t + 1), ‖dx l‖ ^ 2 ≤ 3 * dP ^ 2 * P ^ 2 + 3 * D0 ^ 2 :=
      (sum_sq_le_of_sqrt_le hDt).trans (by
        nlinarith only [sq_nonneg (dP * P - D0), sq_nonneg (dP * P), sq_nonneg D0])
    have hrhs : ∑ l ∈ Finset.range (t + 1), (-(γB⁻¹ / rα) * p l ^ 2 +
        cPV * (p l * ‖agentDisagreement (v l)‖) +
          (cPV * Lmax) * (p l * ‖agentDisagreement (x l)‖)) ≤
        -(γB⁻¹ / rα) * P ^ 2 + cPV * (P * (mvp * αmax * P + V0)) +
          (cPV * Lmax) * (P * (mxp * αmax * P + X0)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [(Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_range_mul_le_const (le_rfl : P ≤ P) (cumDisagreementV_def v t ▸ hVt))
        (by dsimp only [cPV, sN]; positivity))) (mul_le_mul_of_nonneg_left
          (sum_range_mul_le_const (le_rfl : P ≤ P) (cumDisagreementX_def x t ▸ hXt))
          (by dsimp only [cPV, sN]; positivity))
    have hη' : (αmax * K / sN) * ∑ l ∈ Finset.range (t + 1), ‖ecdqnPrimalRes A b (x l)‖ ≤ H := by
      have := hη_sum (t + 1); dsimp only [η] at this; rwa [← Finset.mul_sum] at this
    have hq' := ecdqn_tele_quad_le (cPV := cPV) (cD := cD) (mvp := mvp) (mxp := mxp) (dP := dP)
      (V0 := V0) (X0 := X0) (D0 := D0) (P := P) hα0.le hrp hq_lt
    have hcD_sq := mul_le_mul_of_nonneg_left hD_sq
      (show 0 ≤ cD * αmax ^ 2 by dsimp only [cD]; positivity)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep hrhs
    rw [show Δ (t + 1) - Δ 0 = Ψ (agentMeanVec (x (t + 1))) - Ψ (agentMeanVec (x 0)) by
      dsimp only [Δ]; ring]
    dsimp only [η, H, Δ, Ψ, a, Bp, Cp0, cPV, cD, K, sN, p, P] at hstep hrhs hη' hq' hcD_sq ⊢
    linarith only [hstep, mul_le_mul_of_nonneg_left hrhs hα0.le, hcD_sq,
      mul_le_mul_of_nonneg_left hη' (half_pos hLmax).le, hq']
  obtain ⟨MΔ, UP, _, hΔ_bd, hP_sq⟩ := gronwall_tele_sum_sq
    (Δ := Δ) (p := p) (η := η) (a := a) (Bp := Bp) (Cp0 := Cp0) (H := H)
    (C := (αmax * K / sN) * R0)
    (by dsimp only [a]; positivity) hLmax (by dsimp only [H, K, sN]; positivity)
    (by dsimp only [Cp0, cD]; positivity) (by dsimp only [K, sN]; positivity) hq0 hq1
    (fun l ↦ sub_nonneg.mpr (hΨ_min (Set.mem_univ _)))
    (fun _ ↦ by dsimp only [η, K, sN]; positivity)
    (fun l ↦ (mul_le_mul_of_nonneg_left (hr_bd l) (by dsimp only [K, sN]; positivity)).trans_eq
      (by ring)) hη_sum htele
  have hp_t := tendsto_zero_of_sum_sq_le hP_sq
  have hdis_t {u : ℕ → AgentState ι κ} {c0 e0 : ℝ} (hc0 : 0 ≤ c0)
      (hb : ∀ t, Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentDisagreement (u l)‖ ^ 2) ≤
        c0 * Real.sqrt (∑ l ∈ Finset.range (t + 1), p l ^ 2) + e0) :
      Filter.Tendsto (fun k ↦ agentDisagreement (u k)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_zero_of_sum_sq_le
      (U := (c0 * Real.sqrt UP + e0) ^ 2) fun t ↦ sum_sq_le_of_sqrt_le ((hb t).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hP_sq t)) hc0) le_rfl)))
  have hx_t := hdis_t (mul_nonneg hmxp0 hα0.le) fun t ↦ cumDisagreementX_def x t ▸ (hcum_all t).1
  have hv_t := hdis_t (mul_nonneg hmvp0 hα0.le) fun t ↦ cumDisagreementV_def v t ▸ (hcum_all t).2.1
  have hdx_bound : Filter.Tendsto
      (fun k ↦ μB⁻¹ * ‖agentDisagreement (v k)‖ + Cx * ‖agentDisagreement (x k)‖ +
        Cp * p k + K * ‖ecdqnPrimalRes A b (x k)‖) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      ((((tendsto_zero_iff_norm_tendsto_zero.mp hv_t).const_mul μB⁻¹).add
        ((tendsto_zero_iff_norm_tendsto_zero.mp hx_t).const_mul Cx)).add
        (hp_t.const_mul Cp)).add
        ((tendsto_zero_iff_norm_tendsto_zero.mp hr_tend).const_mul K)
  have hdx_t : Filter.Tendsto dx Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hdx_bound
      (fun _ ↦ norm_nonneg _) fun k ↦ by simpa only [q, add_assoc] using hdx_q k)
  have hd_t : Filter.Tendsto d Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp hdx_t) (fun _ ↦ norm_nonneg _)
      fun k ↦ by rw [((isECDQNSequence_iff ..).mp hseq).2.2.1 k]
                 exact norm_kronIdMap_le_of_mem_doublyStochastic hW'.1 (dx k))
  exact ⟨hp_t, hr_tend, hx_t, hv_t, hdx_t, hd_t, ⟨Ψ xStar + MΔ, fun k ↦ by linarith only [hΔ_bd k]⟩⟩

end DisagreementAndDescent

end

end Papers.arxiv_2402_06778
