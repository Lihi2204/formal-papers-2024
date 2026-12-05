module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v1,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.RieszProjection.Basic
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Spectral Dichotomy and Orbit Shadowing on the Unit Circle

Riesz-projection spectral splitting and discrete Green's function shadowing for any bounded
linear operator `T : E →L[ℂ] E` on a complex Banach space `E` whose spectrum is disjoint from the
unit circle `‖z‖ = 1` (used in `Theorem \ref{motivthm1}` and `Theorem \ref{mainresult2}` of
Backes, Dragičević, and Pituk, `arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».exists_pow_norm_le_exp`: exponential power decay for operators with
  spectrum inside the open unit disc via Gelfand's spectral radius formula.
* `Papers.«arxiv-2401.10767».isSpectralCycle_circleCycle_unit`: the unit circle `circleCycle 0 1`
  is a spectral cycle for `spectrum ℂ T ∩ Metric.ball 0 1` when `σ(T) ∩ S¹ = ∅`.
* `Papers.«arxiv-2401.10767».exists_discreteDichotomy_of_disjoint_sphere`: Riesz-projection
  discrete exponential dichotomy (`P`, backward unstable inverse `Uinv`, constants `D, lam > 0`).
* `Papers.«arxiv-2401.10767».exists_orbit_shadowing_of_disjoint_sphere`: orbit shadowing for
  bounded-perturbation pseudo-orbits `y (n + 1) = T (y n) + g n` via the discrete Green's
  function.
-/

public section

namespace Papers.arxiv_2401_10767

open Complex Metric Set TauCeti.Contour
open scoped NNReal

/-- Exponential decay of operator powers `‖S ^ n‖ ≤ D * exp (-lam * n)` when `σ(S)` lies inside
the open unit disc `Metric.ball 0 1`. -/
theorem exists_pow_norm_le_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (S : F →L[ℂ] F) (hS : spectrum ℂ S ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ (D lam : ℝ), 0 < D ∧ 0 < lam ∧ ∀ n : ℕ, ‖S ^ n‖ ≤ D * Real.exp (-lam * (n : ℝ)) := by
  by_cases hF : Subsingleton F
  · have : Subsingleton (F →L[ℂ] F) := inferInstance
    refine ⟨1, 1, one_pos, one_pos, fun n ↦ ?_⟩
    rw [Subsingleton.elim (S ^ n) 0, norm_zero]
    positivity
  have : Nontrivial F := not_subsingleton_iff_nontrivial.mp hF
  obtain ⟨z₀, hz₀, hz₀_rad⟩ := _root_.spectrum.exists_nnNorm_eq_spectralRadius S
  have hz₀_lt : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hS hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hr_gt : ‖z₀‖ < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hr_gt
  set lam : ℝ := -Real.log r
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  have hexp_eq : ∀ n : ℕ, Real.exp (-lam * (n : ℝ)) = r ^ n := fun n ↦ by
    dsimp only [lam]
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr_pos]
  have hlt_enn : spectralRadius ℂ S < ENNReal.ofReal r := by
    rw [← hz₀_rad, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by simpa using hr_gt)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((_root_.spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius S).eventually_lt_const
      hlt_enn)
  set M : ℕ := max N 1
  have htail : ∀ n : ℕ, M ≤ n → ‖S ^ n‖ ≤ r ^ n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
    have hroot := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hN n ((le_max_left N 1).trans hn))
    calc ‖S ^ n‖ = (‖S ^ n‖ ^ (1 / n : ℝ)) ^ (n : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ r ^ (n : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hroot.le hn_pos.le
      _ = r ^ n := Real.rpow_natCast r n
  set D : ℝ := max 1 (∑ k ∈ Finset.range M, ‖S ^ k‖ / r ^ k)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨D, lam, hD_pos, hlam_pos, fun n ↦ ?_⟩
  rw [hexp_eq n]
  by_cases hn : M ≤ n
  · calc ‖S ^ n‖ ≤ r ^ n := htail n hn
      _ = 1 * r ^ n := (one_mul _).symm
      _ ≤ D * r ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le n)
  · have hn_mem : n ∈ Finset.range M := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hle_sum : ‖S ^ n‖ / r ^ n ≤ ∑ k ∈ Finset.range M, ‖S ^ k‖ / r ^ k :=
      Finset.single_le_sum (fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le k)) hn_mem
    exact (div_le_iff₀ (pow_pos hr_pos n)).mp (hle_sum.trans (le_max_right _ _))

/-- When `σ(T)` is disjoint from the unit circle `‖z‖ = 1`, the unit circle cycle
`circleCycle 0 1` is a spectral cycle for `spectrum ℂ T ∩ Metric.ball 0 1`. -/
theorem isSpectralCycle_circleCycle_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ T ∩ Metric.ball (0 : ℂ) 1) (TauCeti.Contour.circleCycle (0 : ℂ) 1) where
  isIn_resolventSet := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_one]
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [ContinuousLinearMap.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff]
    simpa [_root_.spectrum.mem_iff] using hT z hz
  subset_spectrum := by
    rw [ContinuousLinearMap.spectrum_toPMap_top]
    exact inter_subset_left
  isCompact := by
    have heq : spectrum ℂ T ∩ Metric.ball (0 : ℂ) 1 =
        spectrum ℂ T ∩ Metric.closedBall (0 : ℂ) 1 := by
      ext z
      simp only [mem_inter_iff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨hz, hlt.le⟩,
        fun ⟨hz, hle⟩ ↦ ⟨hz, lt_of_le_of_ne hle fun heq ↦ hT z heq hz⟩⟩
    rw [heq]
    exact (_root_.spectrum.isCompact T).inter_right Metric.isClosed_closedBall
  isClosed_sdiff := by
    rw [ContinuousLinearMap.spectrum_toPMap_top]
    have heq : spectrum ℂ T \ (spectrum ℂ T ∩ Metric.ball (0 : ℂ) 1) =
        spectrum ℂ T ∩ (Metric.ball (0 : ℂ) 1)ᶜ := by
      ext z
      simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
      tauto
    rw [heq]
    exact (_root_.spectrum.isClosed T).inter Metric.isOpen_ball.isClosed_compl
  windingNumber_eq_one s hs :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (Metric.mem_ball.mp hs.2)
  windingNumber_eq_zero s hs := by
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hs
    have hge : 1 ≤ dist s 0 := not_lt.mp fun hlt ↦ hs.2 ⟨hs.1, Metric.mem_ball.mpr hlt⟩
    have hne : dist s 0 ≠ 1 := by
      rw [dist_zero_right]
      intro h1
      exact hT s h1 hs.1
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
      (lt_of_le_of_ne hge hne.symm)

/-- Riesz-projection exponential dichotomy for a bounded linear operator `T : E →L[ℂ] E` on a
complex Banach space whose spectrum is disjoint from the unit circle `‖z‖ = 1`. -/
theorem exists_discreteDichotomy_of_disjoint_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ T) :
    ∃ (P : E →L[ℂ] E) (Uinv : ℕ → (E →L[ℂ] E)) (D lam : ℝ),
      0 < D ∧ 0 < lam ∧
      P * P = P ∧
      P * T = T * P ∧
      Uinv 0 = 1 - P ∧
      (∀ n : ℕ, T.comp (Uinv (n + 1)) = Uinv n) ∧
      (∀ n : ℕ, ‖T ^ n * P‖ ≤ D * Real.exp (-lam * (n : ℝ))) ∧
      (∀ n : ℕ, ‖Uinv n‖ ≤ D * Real.exp (-lam * (n : ℝ))) := by
  let AT : E →ₗ.[ℂ] E := T.toLinearMap.toPMap ⊤
  let C : Cycle := TauCeti.Contour.circleCycle (0 : ℂ) 1
  have hC : AT.IsSpectralCycle (spectrum ℂ T ∩ Metric.ball (0 : ℂ) 1) C :=
    isSpectralCycle_circleCycle_unit T hT
  let P : E →L[ℂ] E := AT.rieszProjection C
  have hPP : P * P = P := LinearPMap.rieszProjection_mul_self hC
  have hPP_apply : ∀ x : E, P (P x) = P x := fun x ↦ LinearPMap.rieszProjection_apply_idem hC x
  have hPT : P * T = T * P := by
    ext x
    exact LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩
  let M : Submodule ℂ E := LinearMap.range P.toLinearMap
  let N : Submodule ℂ E := LinearMap.ker P.toLinearMap
  have hM_closed : _root_.IsClosed (M : Set E) := LinearPMap.isClosed_range_rieszProjection hC
  have hN_closed : _root_.IsClosed (N : Set E) := LinearPMap.isClosed_ker_rieszProjection AT C
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have : CompleteSpace N := hN_closed.completeSpace_coe
  let T_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
  have hT_M_spec : spectrum ℂ T_M ⊆ Metric.ball (0 : ℂ) 1 := by
    rw [LinearPMap.spectrum_spectralPartOnRange hC]
    exact inter_subset_right
  obtain ⟨D_s, lam_s, hD_s, hlam_s, hbound_s⟩ := exists_pow_norm_le_exp T_M hT_M_spec
  let P_M : E →L[ℂ] M := P.codRestrict M fun x ↦ ⟨x, rfl⟩
  have hT_M_pow : ∀ (n : ℕ) (y : M), ((T_M ^ n) y : E) = (T ^ n) (y : E) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, LinearPMap.coe_spectralPartOnRange_apply,
        pow_succ', mul_apply_eq_comp]
      exact congrArg T (ih y)
  have hbound_P : ∀ n : ℕ, ‖T ^ n * P‖ ≤ (D_s * max 1 ‖P‖) * Real.exp (-lam_s * (n : ℝ)) := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hnorm_eq : ‖(T ^ n * P) x‖ = ‖(T_M ^ n) (P_M x)‖ := by
      change ‖(T ^ n) (P x)‖ = ‖((T_M ^ n) (P_M x) : E)‖
      rw [hT_M_pow n (P_M x)]
      rfl
    have hPM_norm : ‖P_M x‖ = ‖P x‖ := rfl
    calc ‖(T ^ n * P) x‖ = ‖(T_M ^ n) (P_M x)‖ := hnorm_eq
      _ ≤ ‖T_M ^ n‖ * ‖P_M x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D_s * Real.exp (-lam_s * (n : ℝ))) * (‖P‖ * ‖x‖) := by
          rw [hPM_norm]
          exact mul_le_mul (hbound_s n) (ContinuousLinearMap.le_opNorm P x) (norm_nonneg _)
            (by positivity)
      _ ≤ (D_s * max 1 ‖P‖) * Real.exp (-lam_s * (n : ℝ)) * ‖x‖ := by
          have h1 : ‖P‖ ≤ max 1 ‖P‖ := le_max_right _ _
          have h2 : 0 ≤ D_s * Real.exp (-lam_s * (n : ℝ)) * ‖x‖ := by positivity
          calc (D_s * Real.exp (-lam_s * (n : ℝ))) * (‖P‖ * ‖x‖)
              = ‖P‖ * (D_s * Real.exp (-lam_s * (n : ℝ)) * ‖x‖) := by ring
            _ ≤ max 1 ‖P‖ * (D_s * Real.exp (-lam_s * (n : ℝ)) * ‖x‖) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = (D_s * max 1 ‖P‖) * Real.exp (-lam_s * (n : ℝ)) * ‖x‖ := by ring
  have hN_inv : ∀ x ∈ N, T x ∈ N := by
    intro x hx
    change P (T x) = 0
    have hPTx : P (T x) = T (P x) := DFunLike.congr_fun hPT x
    have hx0 : P x = 0 := hx
    rw [hPTx, hx0, T.map_zero]
  let T_N : N →L[ℂ] N := T.restrict hN_inv
  have hTN_eq : T_N.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ Subtype.ext ?_
    · rw [LinearPMap.spectralPartOnKer_def, LinearPMap.restrict_domain]
      change ⊤ = (⊤ : Submodule ℂ E).comap N.subtype
      rw [Submodule.comap_top]
    · change ((T_N x : N) : E) =
        ((LinearPMap.spectralPartOnKer hC.isIn_resolventSet ⟨x, hx₂⟩ : N) : E)
      rw [ContinuousLinearMap.coe_restrict_apply, LinearPMap.coe_spectralPartOnKer_apply]
      rfl
  have hTN_spec : spectrum ℂ T_N = spectrum ℂ T \ (spectrum ℂ T ∩ Metric.ball (0 : ℂ) 1) := by
    rw [← ContinuousLinearMap.spectrum_toPMap_top T_N, hTN_eq,
      LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top T]
  have hTN_unit : IsUnit T_N := by
    have h0_not : (0 : ℂ) ∉ spectrum ℂ T_N := by
      rw [hTN_spec]
      rintro ⟨h0T, hnot⟩
      exact hnot ⟨h0T, Metric.mem_ball_self zero_lt_one⟩
    have h0_res : IsUnit (algebraMap ℂ (N →L[ℂ] N) 0 - T_N) := by
      simpa [_root_.spectrum.mem_iff] using h0_not
    rw [map_zero, zero_sub] at h0_res
    simpa using h0_res.neg
  let u : (N →L[ℂ] N)ˣ := hTN_unit.unit
  let U : N →L[ℂ] N := (u⁻¹ : (N →L[ℂ] N)ˣ)
  have hTU_id : T_N * U = 1 := by
    rw [← hTN_unit.unit_spec]
    exact u.mul_inv
  have hUT_id : U * T_N = 1 := by
    rw [← hTN_unit.unit_spec]
    exact u.inv_mul
  have hU_spec : spectrum ℂ U ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! hw_ge
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_ge
      linarith
    have hwinv_le : ‖w⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hw_ge
    have hwinv_not : w⁻¹ ∉ spectrum ℂ T_N := by
      rw [hTN_spec]
      rcases eq_or_lt_of_le hwinv_le with h1 | hlt
      · exact fun hmem ↦ hT w⁻¹ h1 hmem.1
      · exact fun hmem ↦ hmem.2 ⟨hmem.1, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
    have hwinv_unit : IsUnit (algebraMap ℂ (N →L[ℂ] N) w⁻¹ - T_N) := by
      simpa [_root_.spectrum.mem_iff] using hwinv_not
    have hfac : algebraMap ℂ (N →L[ℂ] N) w - U =
        algebraMap ℂ (N →L[ℂ] N) (-w) * (U * (algebraMap ℂ (N →L[ℂ] N) w⁻¹ - T_N)) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      calc w • (1 : N →L[ℂ] N) - U
          = -((w * w⁻¹) • U - w • 1) := by rw [mul_inv_cancel₀ hw_ne, one_smul, neg_sub]
        _ = (-w) • (w⁻¹ • U - 1) := by rw [mul_smul, ← smul_sub, ← neg_smul]
        _ = ((-w) • (1 : N →L[ℂ] N)) * (U * (w⁻¹ • 1 - T_N)) := by
            rw [mul_sub, mul_smul_comm, mul_one, hUT_id, smul_mul_assoc, one_mul]
    have hw_unit : IsUnit (algebraMap ℂ (N →L[ℂ] N) w - U) := by
      rw [hfac]
      exact (IsUnit.map (algebraMap ℂ (N →L[ℂ] N)) (neg_ne_zero.mpr hw_ne).isUnit).mul
        ((u⁻¹).isUnit.mul hwinv_unit)
    exact hw hw_unit
  obtain ⟨D_u, lam_u, hD_u, hlam_u, hbound_u⟩ := exists_pow_norm_le_exp U hU_spec
  let Q_N : E →L[ℂ] N := (1 - P).codRestrict N fun x ↦ by
    change P (x - P x) = 0
    rw [P.map_sub, hPP_apply, sub_self]
  let Uinv : ℕ → (E →L[ℂ] E) := fun n ↦ N.subtypeL.comp ((U ^ n).comp Q_N)
  have hU0 : Uinv 0 = 1 - P := by
    ext x
    change ((U ^ 0) (Q_N x) : E) = (1 - P) x
    simp [Q_N]
  have hU_step : ∀ n : ℕ, T.comp (Uinv (n + 1)) = Uinv n := by
    intro n
    ext x
    change T ((U ^ (n + 1)) (Q_N x) : E) = ((U ^ n) (Q_N x) : E)
    have hTcoe : T ((U ^ (n + 1)) (Q_N x) : E) = ((T_N ((U ^ (n + 1)) (Q_N x)) : N) : E) :=
      (ContinuousLinearMap.coe_restrict_apply hN_inv _).symm
    rw [hTcoe, pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp T_N U,
      hTU_id, one_apply_eq_self]
  have hbound_Uinv : ∀ n : ℕ,
      ‖Uinv n‖ ≤ (D_u * max 1 ‖1 - P‖) * Real.exp (-lam_u * (n : ℝ)) := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hnorm_eq : ‖Uinv n x‖ = ‖(U ^ n) (Q_N x)‖ := rfl
    have hQN_norm : ‖Q_N x‖ = ‖(1 - P) x‖ := rfl
    calc ‖Uinv n x‖ = ‖(U ^ n) (Q_N x)‖ := hnorm_eq
      _ ≤ ‖U ^ n‖ * ‖Q_N x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D_u * Real.exp (-lam_u * (n : ℝ))) * (‖1 - P‖ * ‖x‖) := by
          rw [hQN_norm]
          exact mul_le_mul (hbound_u n) (ContinuousLinearMap.le_opNorm (1 - P) x) (norm_nonneg _)
            (by positivity)
      _ ≤ (D_u * max 1 ‖1 - P‖) * Real.exp (-lam_u * (n : ℝ)) * ‖x‖ := by
          have h1 : ‖1 - P‖ ≤ max 1 ‖1 - P‖ := le_max_right _ _
          have h2 : 0 ≤ D_u * Real.exp (-lam_u * (n : ℝ)) * ‖x‖ := by positivity
          calc (D_u * Real.exp (-lam_u * (n : ℝ))) * (‖1 - P‖ * ‖x‖)
              = ‖1 - P‖ * (D_u * Real.exp (-lam_u * (n : ℝ)) * ‖x‖) := by ring
            _ ≤ max 1 ‖1 - P‖ * (D_u * Real.exp (-lam_u * (n : ℝ)) * ‖x‖) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = (D_u * max 1 ‖1 - P‖) * Real.exp (-lam_u * (n : ℝ)) * ‖x‖ := by ring
  let D : ℝ := max (D_s * max 1 ‖P‖) (D_u * max 1 ‖1 - P‖) + 1
  let lam : ℝ := min lam_s lam_u
  have hD_pos : 0 < D := by positivity
  have hlam_pos : 0 < lam := lt_min hlam_s hlam_u
  refine ⟨P, Uinv, D, lam, hD_pos, hlam_pos, hPP, hPT, hU0, hU_step, ?_, ?_⟩
  · intro n
    have hexp : Real.exp (-lam_s * (n : ℝ)) ≤ Real.exp (-lam * (n : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (Nat.cast_nonneg n))
    have hD_le : D_s * max 1 ‖P‖ ≤ D :=
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc ‖T ^ n * P‖ ≤ (D_s * max 1 ‖P‖) * Real.exp (-lam_s * (n : ℝ)) := hbound_P n
      _ ≤ D * Real.exp (-lam * (n : ℝ)) :=
          mul_le_mul hD_le hexp (Real.exp_pos _).le hD_pos.le
  · intro n
    have hexp : Real.exp (-lam_u * (n : ℝ)) ≤ Real.exp (-lam * (n : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (Nat.cast_nonneg n))
    have hD_le : D_u * max 1 ‖1 - P‖ ≤ D :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc ‖Uinv n‖ ≤ (D_u * max 1 ‖1 - P‖) * Real.exp (-lam_u * (n : ℝ)) := hbound_Uinv n
      _ ≤ D * Real.exp (-lam * (n : ℝ)) :=
          mul_le_mul hD_le hexp (Real.exp_pos _).le hD_pos.le

/-- Discrete Green's function shadowing for any bounded linear operator `T : E →L[ℂ] E` on a
complex Banach space whose spectrum is disjoint from the unit circle `‖z‖ = 1`. -/
theorem exists_orbit_shadowing_of_disjoint_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ T) (Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (y g : ℕ → E),
        (∀ n : ℕ, y (n + 1) = T (y n) + g n) →
        (∀ n : ℕ, ‖g n‖ ≤ Cg * δ) →
        ∃ x₀ : E, ∀ n : ℕ, ‖(T ^ n) x₀ - y n‖ ≤ ε := by
  intro ε hε
  obtain ⟨P, Uinv, D, lam, hD, hlam, _, _, hU0, hTU, hbound_s, hbound_u⟩ :=
    exists_discreteDichotomy_of_disjoint_sphere T hT
  set q : ℝ := Real.exp (-lam)
  have hq_pos : 0 < q := Real.exp_pos (-lam)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hq_pow : ∀ k : ℕ, Real.exp (-lam * (k : ℝ)) = q ^ k := fun k ↦ by
    dsimp only [q]
    rw [mul_comm, Real.exp_nat_mul]
  set C_tot : ℝ := (D / (1 - q) + D * q / (1 - q)) * Cg + 1
  have hC_tot : 0 < C_tot := by positivity
  set δ : ℝ := ε / C_tot
  have hδ : 0 < δ := div_pos hε hC_tot
  refine ⟨δ, hδ, fun y g hy hg ↦ ?_⟩
  have hsum_norm : ∀ n : ℕ, Summable fun j : ℕ ↦ ‖Uinv (j + 1) (g (n + j))‖ := by
    intro n
    refine Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (D * q * (Cg * δ)))
    calc ‖Uinv (j + 1) (g (n + j))‖
        ≤ ‖Uinv (j + 1)‖ * ‖g (n + j)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D * Real.exp (-lam * ((j + 1 : ℕ) : ℝ))) * (Cg * δ) :=
          mul_le_mul (hbound_u (j + 1)) (hg (n + j)) (norm_nonneg _) (by positivity)
      _ = (D * q * (Cg * δ)) * q ^ j := by
          rw [hq_pow (j + 1), pow_succ']
          ring
  have hsum_u : ∀ n : ℕ, Summable fun j : ℕ ↦ Uinv (j + 1) (g (n + j)) := fun n ↦
    (hsum_norm n).of_norm
  let w_s (n : ℕ) : E := ∑ k ∈ Finset.range n, (T ^ (n - 1 - k) * P) (g k)
  let w_u (n : ℕ) : E := - ∑' j : ℕ, Uinv (j + 1) (g (n + j))
  let w (n : ℕ) : E := w_s n + w_u n
  have hw_s_bound : ∀ n : ℕ, ‖w_s n‖ ≤ (D / (1 - q)) * (Cg * δ) := by
    intro n
    calc ‖w_s n‖ ≤ ∑ k ∈ Finset.range n, ‖(T ^ (n - 1 - k) * P) (g k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (D * (Cg * δ)) * q ^ (n - 1 - k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc ‖(T ^ (n - 1 - k) * P) (g k)‖
              ≤ ‖T ^ (n - 1 - k) * P‖ * ‖g k‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (D * Real.exp (-lam * ((n - 1 - k : ℕ) : ℝ))) * (Cg * δ) :=
                mul_le_mul (hbound_s (n - 1 - k)) (hg k) (norm_nonneg _) (by positivity)
            _ = (D * (Cg * δ)) * q ^ (n - 1 - k) := by rw [hq_pow]; ring
      _ = (D * (Cg * δ)) * ∑ k ∈ Finset.range n, q ^ (n - 1 - k) := by rw [Finset.mul_sum]
      _ = (D * (Cg * δ)) * ∑ j ∈ Finset.range n, q ^ j := by
          rw [Finset.sum_range_reflect (fun j ↦ q ^ j) n]
      _ ≤ (D * (Cg * δ)) * (1 / (1 - q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq hq_lt.ne]
          have hqn : 0 ≤ q ^ n := pow_nonneg hq_pos.le n
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right (sub_le_self 1 hqn) h1q_pos.le
      _ = (D / (1 - q)) * (Cg * δ) := by ring
  have hw_u_bound : ∀ n : ℕ, ‖w_u n‖ ≤ (D * q / (1 - q)) * (Cg * δ) := by
    intro n
    calc ‖w_u n‖ = ‖∑' j : ℕ, Uinv (j + 1) (g (n + j))‖ := norm_neg _
      _ ≤ ∑' j : ℕ, ‖Uinv (j + 1) (g (n + j))‖ := norm_tsum_le_tsum_norm (hsum_norm n)
      _ ≤ ∑' j : ℕ, (D * q * (Cg * δ)) * q ^ j := by
          refine (hsum_norm n).tsum_le_tsum (fun j ↦ ?_)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (D * q * (Cg * δ)))
          calc ‖Uinv (j + 1) (g (n + j))‖
              ≤ ‖Uinv (j + 1)‖ * ‖g (n + j)‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (D * Real.exp (-lam * ((j + 1 : ℕ) : ℝ))) * (Cg * δ) :=
                mul_le_mul (hbound_u (j + 1)) (hg (n + j)) (norm_nonneg _) (by positivity)
            _ = (D * q * (Cg * δ)) * q ^ j := by rw [hq_pow (j + 1), pow_succ']; ring
      _ = (D * q * (Cg * δ)) * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
      _ = (D * q / (1 - q)) * (Cg * δ) := by ring
  have hw_bound : ∀ n : ℕ, ‖w n‖ ≤ ε := fun n ↦ by
    calc ‖w n‖ ≤ ‖w_s n‖ + ‖w_u n‖ := norm_add_le _ _
      _ ≤ (D / (1 - q)) * (Cg * δ) + (D * q / (1 - q)) * (Cg * δ) :=
          add_le_add (hw_s_bound n) (hw_u_bound n)
      _ = ((D / (1 - q) + D * q / (1 - q)) * Cg) * δ := by ring
      _ ≤ C_tot * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := mul_div_cancel₀ ε hC_tot.ne'
  have hw_s_rec : ∀ n : ℕ, w_s (n + 1) = T (w_s n) + P (g n) := fun n ↦ by
    dsimp only [w_s]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc, mul_apply_eq_comp]
  have hw_u_rec : ∀ n : ℕ, w_u (n + 1) = T (w_u n) + (1 - P) (g n) := fun n ↦ by
    have hsum_shift : Summable fun j : ℕ ↦ Uinv j (g (n + j)) := by
      rw [← summable_nat_add_iff 1]
      refine (hsum_u (n + 1)).congr fun j ↦ ?_
      rw [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]
    have hT_wu : T (w_u n) = - ∑' j : ℕ, Uinv j (g (n + j)) := by
      dsimp only [w_u]
      rw [T.map_neg, T.map_tsum (hsum_u n)]
      congr 1
      refine tsum_congr fun j ↦ ?_
      exact DFunLike.congr_fun (hTU j) (g (n + j))
    have hsplit : ∑' j : ℕ, Uinv j (g (n + j)) =
        (1 - P) (g n) + ∑' j : ℕ, Uinv (j + 1) (g ((n + 1) + j)) := by
      rw [hsum_shift.tsum_eq_zero_add, add_zero, hU0]
      congr 1
      refine tsum_congr fun j ↦ ?_
      rw [add_comm j 1, Nat.add_assoc]
    rw [hT_wu, hsplit]
    dsimp only [w_u]
    abel
  have hw_rec : ∀ n : ℕ, w (n + 1) = T (w n) + g n := fun n ↦ by
    dsimp only [w]
    rw [hw_s_rec n, hw_u_rec n, T.map_add, sub_apply, one_apply_eq_self]
    abel
  refine ⟨y 0 - w 0, fun n ↦ ?_⟩
  have hdiff : ∀ n : ℕ, (T ^ n) (y 0 - w 0) = y n - w n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, T.map_sub, hy n, hw_rec n]
      abel
  rw [hdiff n, sub_sub_cancel_left, norm_neg]
  exact hw_bound n

end Papers.arxiv_2401_10767
