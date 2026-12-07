module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_10146.BridgeParticles

/-!
# Single-Level Ensemble Convergence Rate and Computational Cost

Formalization of the single-level parameter allocation, convergence rate, and cost complexity from
Sections 4.2 and 6 of
Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for
discrete ensemble Kalman methods* (`arXiv:2405.10146v2`, `ms.tex`).
All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

* **Concrete single-level sample allocation**: `slSampleCount`, `slSampleCount_def`,
  `slSampleCount_pos`, `le_slSampleCount`, `slSampleCount_le`, `slSampleCount_asymptoticEquiv`.
* **Section 6 — Lemma 5 ($L^{\ge 2}$ propagation and $O(\varepsilon)$ convergence)**:
  `slEnsemble_memLpGeTwo`, `slEnsembleParticle_sub_meanField_le`, `slThetaHat_sub_meanField_le`,
  `slThetaHatDag_sub_meanField_le`.
* **Section 4.2 — Theorem 2 (single-level QoI error and computational cost)**:
  `slEnsembleQoI_error_asymptoticLe`, `slAlgorithmCost_asymptoticLe`,
  `slAlgorithmCost_asymptoticEquiv`, `singleLevel_convergence_and_cost`,
  `singleLevel_convergence_and_cost_slSampleCount`.

## Source correspondence

Anchored to `ms.tex`, Sections 4.2 and 6:
* Equation (19) (`ms.tex:295`): `slSampleCount`, `slSampleCount_asymptoticEquiv`.
* Lemma 5 (`ms.tex:419`):
  * $L^{\ge 2}$ ensemble integrability: `slEnsemble_memLpGeTwo`.
  * Equation (25a) (`ms.tex:422`): `slEnsembleParticle_sub_meanField_le`.
  * Equation (25b) (`ms.tex:422`): `slThetaHat_sub_meanField_le`.
  * Equation (25c) (`ms.tex:422`): `slThetaHatDag_sub_meanField_le`.
* Theorem 2 and Equation (20) (`ms.tex:293–305`): `slEnsembleQoI_error_asymptoticLe`,
  `slAlgorithmCost_asymptoticLe`, `slAlgorithmCost_asymptoticEquiv`,
  `singleLevel_convergence_and_cost`, `singleLevel_convergence_and_cost_slSampleCount`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. Concrete Single-Level Sample Allocation -/

section SampleAllocation

/-- Concrete integer sample size `J = max 1 ⌈cJ * ε ^ (-2)⌉` realizing `J ≂ ε ^ (-2)` for the
single-level simulation algorithm. -/
def slSampleCount (cJ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (cJ * ε ^ (-2 : ℝ)))

/-- Definitional expansion of `slSampleCount`. -/
theorem slSampleCount_def (cJ ε : ℝ) :
    slSampleCount cJ ε = max 1 (Nat.ceil (cJ * ε ^ (-2 : ℝ))) := by rfl

/-- The concrete single-level sample count `slSampleCount cJ ε` is always strictly positive. -/
theorem slSampleCount_pos (cJ ε : ℝ) : 0 < slSampleCount cJ ε := by
  rw [slSampleCount_def]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Lower bound `cJ * ε ^ (-2) ≤ slSampleCount cJ ε`. -/
theorem le_slSampleCount (cJ ε : ℝ) :
    cJ * ε ^ (-2 : ℝ) ≤ (slSampleCount cJ ε : ℝ) := by
  rw [slSampleCount_def]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- Upper bound `slSampleCount cJ ε ≤ cJ * ε ^ (-2) + 1` for `0 ≤ cJ` and `0 ≤ ε`. -/
theorem slSampleCount_le {cJ ε : ℝ} (hcJ : 0 ≤ cJ) (hε0 : 0 ≤ ε) :
    (slSampleCount cJ ε : ℝ) ≤ cJ * ε ^ (-2 : ℝ) + 1 := by
  rw [slSampleCount_def, Nat.cast_max, Nat.cast_one]
  have hnn : 0 ≤ cJ * ε ^ (-2 : ℝ) := mul_nonneg hcJ (Real.rpow_nonneg hε0 _)
  exact max_le (le_add_of_nonneg_left hnn) (Nat.ceil_lt_add_one hnn).le

/-- For `cJ > 0`, the concrete sample allocation `slSampleCount cJ ε` satisfies the asymptotic
equivalence `slSampleCount cJ ε ≂ ε ^ (-2)` as `ε → 0⁺`. -/
theorem slSampleCount_asymptoticEquiv {cJ : ℝ} (hcJ : 0 < cJ) :
    AsymptoticEquiv (fun ε ↦ (slSampleCount cJ ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)) := by
  rw [asymptoticEquiv_iff]
  refine ⟨asymptoticLe_iff.mpr ⟨1, zero_lt_one, cJ + 1, by positivity, fun ε hε0 hε1 ↦ ?_⟩,
    asymptoticLe_iff.mpr ⟨1, zero_lt_one, cJ⁻¹, inv_pos.mpr hcJ, fun ε _ _ ↦ ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ ε ^ (-2 : ℝ) := by
      have hr := Real.rpow_le_rpow_of_nonpos hε0 hε1 (by norm_num : (-2 : ℝ) ≤ 0)
      rwa [Real.one_rpow] at hr
    have hup := slSampleCount_le hcJ.le hε0.le
    linarith
  · have hlo := le_slSampleCount cJ ε
    calc ε ^ (-2 : ℝ) = cJ⁻¹ * (cJ * ε ^ (-2 : ℝ)) := by field_simp [hcJ.ne']
      _ ≤ cJ⁻¹ * (slSampleCount cJ ε : ℝ) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hcJ.le)

private lemma sampleCount_pos_and_inv_sqrt_le {J : ℝ → ℕ}
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ))) :
    ∃ ε_J > (0 : ℝ), ∃ C_J > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_J →
      0 < J ε ∧ (J ε : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_J * ε := by
  obtain ⟨ε_J, hε_J, c₂, hc₂, hJ_lo⟩ := asymptoticLe_iff.mp (asymptoticEquiv_iff.mp hJ).2
  let C_J : ℝ := (c₂⁻¹) ^ (-(1 / 2 : ℝ))
  have hC_J : 0 < C_J := Real.rpow_pos_of_pos (inv_pos.mpr hc₂) _
  refine ⟨ε_J, hε_J, C_J, hC_J, fun ε hε0 hε ↦ ?_⟩
  have hpow_pos : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε0 _
  have hle := hJ_lo ε hε0 hε
  have hJ_real_pos : 0 < (J ε : ℝ) := by
    by_contra hnp
    have hle0 : (J ε : ℝ) ≤ 0 := le_of_not_gt hnp
    have : c₂ * (J ε : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂.le hle0
    linarith
  have hJ_pos : 0 < J ε := Nat.cast_pos.mp hJ_real_pos
  have hdiv : c₂⁻¹ * ε ^ (-2 : ℝ) ≤ (J ε : ℝ) := by
    calc c₂⁻¹ * ε ^ (-2 : ℝ) ≤ c₂⁻¹ * (c₂ * (J ε : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc₂.le)
      _ = (J ε : ℝ) := inv_mul_cancel_left₀ hc₂.ne' _
  refine ⟨hJ_pos, ?_⟩
  have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hc₂) hpow_pos) hdiv
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  calc (J ε : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (c₂⁻¹ * ε ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := hrpow
    _ = C_J * (ε ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow (inv_nonneg.mpr hc₂.le) hpow_pos.le
    _ = C_J * ε := by
        rw [← Real.rpow_mul hε0.le, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by ring, Real.rpow_one]

end SampleAllocation

/-! ### 2. Single-Level Ensemble $L^{\ge 2}$ Propagation and $O(\varepsilon)$ Convergence -/

section SingleLevelDoubleLemma

private lemma rvLpNorm_sub_comm {Ω' E : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [NormedAddCommGroup E] (p : ℝ) (u v : Ω' → E) :
    rvLpNorm P' p (fun ω' ↦ u ω' - v ω') = rvLpNorm P' p (fun ω' ↦ v ω' - u ω') := by
  have heq : (fun ω' ↦ u ω' - v ω') = -(fun ω' ↦ v ω' - u ω') := by
    ext ω'; exact (neg_sub (v ω') (u ω')).symm
  rw [heq, rvLpNorm_neg]

private lemma rvLpNorm_mono_le {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] {r r' B : ℝ}
    (hr : 2 ≤ r) (hrr : r ≤ r') {w : Ω' → E} (hw : MemLpGeTwo P' w)
    (hb : rvLpNorm P' r' w ≤ B) :
    rvLpNorm P' r w ≤ B :=
  (rvLpNorm_le_of_le (by linarith) hrr (hw.memLp r' (hr.trans hrr))).trans hb

private lemma slEstimator_step {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ E' : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup E']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θ' : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → E'}
    {thetaHat' : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → E'}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ k < N, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N)
    (h_mem : ∃ ε_mem > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_mem →
      0 < J ε ∧ ∀ j : Fin (J ε),
        MemLpGeTwo (slEnsembleMeasure P (J ε))
          (slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) n j))
    (h_u : ∀ q : ℝ, 2 ≤ q → ∃ ε_q > (0 : ℝ), ∃ C_q > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_q →
      ∀ j : Fin (J ε),
        rvLpNorm (slEnsembleMeasure P (J ε)) q
          (fun ωs ↦ slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ
              (mlNumLevels β ε) (J ε) n j ωs -
            meanFieldParticleStep G Θ Ψ u₀ ξ n (ωs j)) ≤ C_q * ε)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let P' := slEnsembleMeasure P (J ε)
      let uEns := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let gUEns : Fin (J ε) → (Fin (J ε) → Ω) → EuclideanSpace ℝ (Fin dg) :=
        fun j ↦ evalModel (G_approx n L) (fun ωs ↦ ωs j) (uEns j)
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      0 < J ε ∧ (∀ j, MemLpGeTwo P' (gUEns j)) ∧ MemLpGeTwo P' (thetaHat' uEns gUEns) ∧
        rvLpNorm P' p
          (fun ωs ↦ thetaHat' uEns gUEns ωs - Θ' uBar (evalModel (G n) id uBar)) ≤
          C * ε := by
  have huBar : MemLpGeTwo P (meanFieldParticleStep G Θ Ψ u₀ ξ n) :=
    memLpGeTwo_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hn
  have hguBar : MemLpGeTwo P (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n)) :=
    memLpGeTwo_evalModel_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hn
  obtain ⟨hβ, _, hmod⟩ := isModelHierarchy_iff.mp (hG n hn)
  let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
  obtain ⟨rθ, hrθ, dθ, hdθ, c₁θ, hc₁θ, _, _, c₃θ, hc₃θ, _, _, hθ_i, _, hθ_iii, _⟩ :=
    (isEstimatorRegular_iff.mp hΘ') huBar p hp
  obtain ⟨d_g, hd_g, cg₁, hcg₁, _, _, cg₃, hcg₃, _, _, rg, hrg, hG_loc⟩ := hmod rθ hrθ huBar
  let r_eff : ℝ := max rθ rg
  have hr_eff : 2 ≤ r_eff := le_trans hrθ (le_max_left _ _)
  let d_eff : ℝ := min dθ d_g
  have hd_eff : 0 < d_eff := lt_min hdθ hd_g
  obtain ⟨ε_mem, hε_mem_pos, h_mem_ε⟩ := h_mem
  obtain ⟨ε_u, hε_u_pos, C_u, hC_u_pos, h_u_ε⟩ := h_u r_eff hr_eff
  obtain ⟨ε_J, hε_J_pos, C_J, hC_J_pos, h_J_ε⟩ := sampleCount_pos_and_inv_sqrt_le hJ
  let ε_ball : ℝ := d_eff / C_u
  have hε_ball_pos : 0 < ε_ball := div_pos hd_eff hC_u_pos
  let ε₀ : ℝ := min (min 1 ε_mem) (min ε_u (min ε_J ε_ball))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min zero_lt_one hε_mem_pos) (lt_min hε_u_pos (lt_min hε_J_pos hε_ball_pos))
  let C : ℝ := c₁θ * ((1 + cg₁) * C_u + cg₃ * (2 : ℝ) ^ (β / 2)) + c₃θ * C_J
  refine ⟨ε₀, hε₀_pos, C, by positivity, fun ε hε0 hε ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_m : ε ≤ ε_mem := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_ue : ε ≤ ε_u := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_Je : ε ≤ ε_J :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_be : ε ≤ ε_ball :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let L := mlNumLevels β ε
  let J' := J ε
  let P' := slEnsembleMeasure P J'
  let π : Fin J' → (Fin J' → Ω) → Ω := fun j ωs ↦ ωs j
  let uEns := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J' n
  let uBarEns : Fin J' → (Fin J' → Ω) → EuclideanSpace ℝ (Fin du) := fun j ωs ↦ uBar (π j ωs)
  let gUEns : Fin J' → (Fin J' → Ω) → EuclideanSpace ℝ (Fin dg) :=
    fun j ↦ evalModel (G_approx n L) (π j) (uEns j)
  let gUBarEns : Fin J' → (Fin J' → Ω) → EuclideanSpace ℝ (Fin dg) :=
    fun j ↦ evalModel (G n) (π j) (uBarEns j)
  obtain ⟨hJ'_pos, huEns_mem⟩ := h_mem_ε ε hε0 hε_m
  have hJ_inv := (h_J_ε ε hε0 hε_Je).2
  have hL_bounds := two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1
  have hπ_mp : ∀ j, MeasurePreserving (π j) P' P := fun j ↦ measurePreserving_slParticleProj P J' j
  have hπ_indep : iIndepFun π P' := iIndepFun_slParticleProj P J'
  have huBarEns_mem : ∀ j, MemLpGeTwo P' (uBarEns j) :=
    fun j ↦ huBar.comp_measurePreserving (hπ_mp j)
  have hdiff_eff : ∀ j, rvLpNorm P' r_eff (uEns j - uBarEns j) ≤ C_u * ε :=
    fun j ↦ h_u_ε ε hε0 hε_ue j
  have hball_eff : ∀ j, rvLpNorm P' r_eff (uEns j - uBarEns j) ≤ d_eff := fun j ↦
    (hdiff_eff j).trans (by
      calc C_u * ε ≤ C_u * ε_ball := mul_le_mul_of_nonneg_left hε_be hC_u_pos.le
        _ = d_eff := mul_div_cancel₀ d_eff hC_u_pos.ne')
  have hb_ens_θ : ∀ j, rvLpNorm P' rθ (uEns j - uBar ∘ π j) ≤ dθ := fun j ↦
    (rvLpNorm_mono_le hrθ (le_max_left _ _) ((huEns_mem j).sub (huBarEns_mem j))
      (hball_eff j)).trans (min_le_left _ _)
  have hb_ens_g : ∀ j, rvLpNorm P' rg (uEns j - uBar ∘ π j) ≤ d_g := fun j ↦
    (rvLpNorm_mono_le hrg (le_max_right _ _) ((huEns_mem j).sub (huBarEns_mem j))
      (hball_eff j)).trans (min_le_right _ _)
  have hb_bar_θ : ∀ j, rvLpNorm P' rθ (uBarEns j - uBar ∘ π j) ≤ dθ := fun j ↦ by
    have h0 : uBarEns j - uBar ∘ π j = 0 := by ext ωs i; simp [uBarEns]
    rw [h0, rvLpNorm_zero (by linarith)]; exact hdθ.le
  have hb_bar_g : ∀ j, rvLpNorm P' rg (uBarEns j - uBar ∘ π j) ≤ d_g := fun j ↦ by
    have h0 : uBarEns j - uBar ∘ π j = 0 := by ext ωs i; simp [uBarEns]
    rw [h0, rvLpNorm_zero (by linarith)]; exact hd_g.le
  have hG_ens := fun j ↦ hG_loc (Fin J' → Ω) P' (π j) (hπ_mp j) (huEns_mem j) (huBarEns_mem j)
    (hb_ens_g j) (hb_bar_g j) L
  have hG_bar := fun j ↦ hG_loc (Fin J' → Ω) P' (π j) (hπ_mp j) (huBarEns_mem j) (huEns_mem j)
    (hb_bar_g j) (hb_ens_g j) L
  have hgUEns_mem : ∀ j, MemLpGeTwo P' (gUEns j) := fun j ↦ (hG_ens j).1
  have hgUBarEns_mem : ∀ j, MemLpGeTwo P' (gUBarEns j) := fun j ↦ (hG_bar j).2.1
  have hgU_diff : ∀ j, rvLpNorm P' rθ (gUEns j - gUBarEns j) ≤
      cg₁ * (C_u * ε) + cg₃ * ((2 : ℝ) ^ (β / 2) * ε) := fun j ↦ by
    have hsplit : gUEns j - gUBarEns j =
        (evalModel (G_approx n L) (π j) (uEns j) - evalModel (G_approx n L) (π j) (uBarEns j)) +
        (evalModel (G_approx n L) (π j) (uBarEns j) - evalModel (G n) (π j) (uBarEns j)) := by
      ext ωs i; simp [gUEns, gUBarEns]
    rw [hsplit]
    have htri := rvLpNorm_add_le (by linarith : 1 ≤ rθ)
      (((hgUEns_mem j).sub (hG_bar j).1).memLp rθ hrθ)
      (((hG_bar j).1.sub (hgUBarEns_mem j)).memLp rθ hrθ)
    have hu_g : rvLpNorm P' rg (uEns j - uBarEns j) ≤ C_u * ε :=
      rvLpNorm_mono_le hrg (le_max_right _ _) ((huEns_mem j).sub (huBarEns_mem j)) (hdiff_eff j)
    exact htri.trans (add_le_add
      ((hG_ens j).2.2.1.trans (mul_le_mul_of_nonneg_left hu_g hcg₁.le))
      ((hG_bar j).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL_bounds.2 hcg₃.le)))
  have hu_θ : ∀ j, rvLpNorm P' rθ (uEns j - uBarEns j) ≤ C_u * ε := fun j ↦
    rvLpNorm_mono_le hrθ (le_max_left _ _) ((huEns_mem j).sub (huBarEns_mem j)) (hdiff_eff j)
  have hθ_lip := hθ_i (Fin J' → Ω) P' hJ'_pos π hπ_mp (hGapprox_adm n hn L) (hG_adm n hn)
    huEns_mem huBarEns_mem hgUEns_mem hgUBarEns_mem hb_ens_θ hb_bar_θ
  have hθ_bar_mem := (hθ_i (Fin J' → Ω) P' hJ'_pos π hπ_mp (hG_adm n hn) (hG_adm n hn)
    huBarEns_mem huBarEns_mem hgUBarEns_mem hgUBarEns_mem hb_bar_θ hb_bar_θ).1
  have hb_uBar_self : rvLpNorm P rθ (uBar - uBar) ≤ dθ := by
    rw [sub_self, rvLpNorm_zero (by linarith)]; exact hdθ.le
  have hθ_mc := hθ_iii (Fin J' → Ω) P' hJ'_pos π hπ_indep hπ_mp (hG_adm n hn) huBar hguBar
    hb_uBar_self
  have h_eval_eq : (fun j ω'' ↦ evalModel (G n) id uBar (π j ω'')) = gUBarEns := by
    ext j ωs i; simp [gUBarEns, uBarEns]
  rw [h_eval_eq] at hθ_mc
  refine ⟨hJ'_pos, hgUEns_mem, hθ_lip.1, ?_⟩
  have hne : (Finset.univ : Finset (Fin J')).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ'_pos)
  have hsup_u : Finset.univ.sup' hne (fun j ↦ rvLpNorm P' rθ (uEns j - uBarEns j)) ≤ C_u * ε :=
    Finset.sup'_le hne _ fun j _ ↦ hu_θ j
  have hsup_g : Finset.univ.sup' hne (fun j ↦ rvLpNorm P' rθ (gUEns j - gUBarEns j)) ≤
      cg₁ * (C_u * ε) + cg₃ * ((2 : ℝ) ^ (β / 2) * ε) :=
    Finset.sup'_le hne _ fun j _ ↦ hgU_diff j
  have hdecomp : (fun ωs ↦ thetaHat' uEns gUEns ωs - Θ' uBar (evalModel (G n) id uBar)) =
      fun ωs ↦ (thetaHat' uEns gUEns ωs - thetaHat' uBarEns gUBarEns ωs) +
        (thetaHat' uBarEns gUBarEns ωs - Θ' uBar (evalModel (G n) id uBar)) := by
    ext ωs; abel
  rw [hdecomp]
  have htri := rvLpNorm_add_le (by linarith : 1 ≤ p)
    ((hθ_lip.1.sub hθ_bar_mem).memLp p hp)
    ((hθ_bar_mem.sub (MemLpGeTwo.const (Θ' uBar (evalModel (G n) id uBar)))).memLp p hp)
  calc rvLpNorm P' p (fun ωs ↦ (thetaHat' uEns gUEns ωs - thetaHat' uBarEns gUBarEns ωs) +
          (thetaHat' uBarEns gUBarEns ωs - Θ' uBar (evalModel (G n) id uBar)))
      ≤ rvLpNorm P' p (thetaHat' uEns gUEns - thetaHat' uBarEns gUBarEns) +
          rvLpNorm P' p (fun ωs ↦ thetaHat' uBarEns gUBarEns ωs -
            Θ' uBar (evalModel (G n) id uBar)) := htri
    _ ≤ c₁θ * (C_u * ε + (cg₁ * (C_u * ε) + cg₃ * ((2 : ℝ) ^ (β / 2) * ε))) +
          c₃θ * (C_J * ε) :=
        add_le_add (hθ_lip.2.trans (mul_le_mul_of_nonneg_left (add_le_add hsup_u hsup_g) hc₁θ.le))
          (hθ_mc.trans (mul_le_mul_of_nonneg_left hJ_inv hc₃θ.le))
    _ = C * ε := by dsimp only [C]; ring

private lemma slEnsemble_inductive {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ))) :
    ∀ n ≤ N,
      (∃ ε_mem > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_mem →
        0 < J ε ∧ ∀ j : Fin (J ε),
          MemLpGeTwo (slEnsembleMeasure P (J ε))
            (slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) n j)) ∧
      (∀ p : ℝ, 2 ≤ p → ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ j : Fin (J ε),
          rvLpNorm (slEnsembleMeasure P (J ε)) p
            (fun ωs ↦ slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ
                (mlNumLevels β ε) (J ε) n j ωs -
              meanFieldParticleStep G Θ Ψ u₀ ξ n (ωs j)) ≤ C * ε) := by
  intro n hn
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · obtain ⟨ε_J, hε_J, _, _, h_J_ε⟩ := sampleCount_pos_and_inv_sqrt_le hJ
        refine ⟨ε_J, hε_J, fun ε hε0 hε ↦ ⟨(h_J_ε ε hε0 hε).1, fun j ↦ ?_⟩⟩
        have heq : slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) 0 j =
            u₀ ∘ (fun ωs : Fin (J ε) → Ω ↦ ωs j) :=
          funext
            (slEnsembleParticleStep_zero G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) j)
        rw [heq]
        exact hu₀.comp_measurePreserving (measurePreserving_slParticleProj P (J ε) j)
      · intro p hp
        refine ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε0 _ j ↦ ?_⟩
        have h0 : (fun ωs : Fin (J ε) → Ω ↦
              slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) 0 j ωs -
                meanFieldParticleStep G Θ Ψ u₀ ξ 0 (ωs j)) = fun _ ↦ 0 := by
          ext ωs; simp [slEnsembleParticleStep_zero, meanFieldParticleStep_zero]
        rw [h0, rvLpNorm_fun_zero (by linarith), one_mul]
        exact hε0.le
  | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hn
      have hk_lt : k < N := hn
      obtain ⟨ih_mem, ih_u⟩ := ih hk_le
      obtain ⟨hΨ_mem, hΨ_lip⟩ := isUpdateLipschitzOn_iff.mp hΨ
      obtain ⟨hβ, _, hmod⟩ := isModelHierarchy_iff.mp (hG k hk_le)
      refine ⟨?_, ?_⟩
      · obtain ⟨ε_θ, hε_θ, _, _, h_step_2⟩ :=
          slEstimator_step hG hG_adm hGapprox_adm hΨ hΘ hu₀ hξ hJ hk_le ih_mem ih_u
            (p := 2) le_rfl
        obtain ⟨ε_mem_k, hε_mem_k, h_mem_k⟩ := ih_mem
        refine ⟨min ε_mem_k ε_θ, lt_min hε_mem_k hε_θ, fun ε hε0 hε ↦ ?_⟩
        obtain ⟨hJ_pos, hu_k⟩ := h_mem_k ε hε0 (hε.trans (min_le_left _ _))
        obtain ⟨_, hgU_k, hθ_k, _⟩ := h_step_2 ε hε0 (hε.trans (min_le_right _ _))
        refine ⟨hJ_pos, fun j ↦ ?_⟩
        let L := mlNumLevels β ε
        let P' := slEnsembleMeasure P (J ε)
        have hπ_j := measurePreserving_slParticleProj P (J ε) j
        have hξ_j := hasLaw_comp_measurePreserving (hξ k hk_lt) hπ_j
        have hmem_succ := hΨ_mem hk_lt (Fin (J ε) → Ω) P' (fun ωs ↦ ωs j) hπ_j
          (hGapprox_adm k hk_le L) (hu_k j) (hgU_k j) hθ_k hξ_j
        have heq : slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) (k + 1) j =
            fun ωs ↦
              let u := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) k
              let gU := fun j' ↦ evalModel (G_approx k L) (fun ωs' ↦ ωs' j') (u j')
              Ψ k (u j ωs) (gU j ωs) (thetaHat u gU ωs) (ξ k (ωs j)) :=
          funext (slEnsembleParticleStep_succ G_approx thetaHat Ψ u₀ ξ L (J ε) k j)
        rwa [heq]
      · intro p hp
        let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ k
        let guBar := evalModel (G k) id uBar
        let θBar := Θ uBar guBar
        have huBar : MemLpGeTwo P uBar :=
          memLpGeTwo_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hk_le
        have hguBar : MemLpGeTwo P guBar :=
          memLpGeTwo_evalModel_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hk_le
        obtain ⟨dψ, hdψ, cψ, hcψ, rψ, hrψ, hΨ_loc⟩ :=
          hΨ_lip huBar (MemLpGeTwo.const θBar) p hp
        obtain ⟨d_g, hd_g, cg₁, hcg₁, _, _, cg₃, hcg₃, _, _, rg, hrg, hG_loc⟩ :=
          hmod rψ hrψ huBar
        let r_eff : ℝ := max rψ rg
        have hr_eff : 2 ≤ r_eff := le_trans hrψ (le_max_left _ _)
        let d_eff : ℝ := min dψ d_g
        have hd_eff : 0 < d_eff := lt_min hdψ hd_g
        obtain ⟨ε_θ, hε_θ, C_θ, hC_θ, h_θ_k⟩ :=
          slEstimator_step hG hG_adm hGapprox_adm hΨ hΘ hu₀ hξ hJ hk_le ih_mem ih_u hrψ
        obtain ⟨ε_mem_k, hε_mem_k, h_mem_k⟩ := ih_mem
        obtain ⟨ε_u, hε_u, C_u, hC_u, h_u_k⟩ := ih_u r_eff hr_eff
        let ε_bu : ℝ := d_eff / C_u
        let ε_bθ : ℝ := dψ / C_θ
        have hε_bu : 0 < ε_bu := div_pos hd_eff hC_u
        have hε_bθ : 0 < ε_bθ := div_pos hdψ hC_θ
        let ε₀ : ℝ := min (min 1 ε_mem_k) (min (min ε_u ε_θ) (min ε_bu ε_bθ))
        have hε₀ : 0 < ε₀ := lt_min (lt_min zero_lt_one hε_mem_k)
          (lt_min (lt_min hε_u hε_θ) (lt_min hε_bu hε_bθ))
        let C : ℝ := cψ * ((1 + cg₁) * C_u + cg₃ * (2 : ℝ) ^ (β / 2) + C_θ)
        refine ⟨ε₀, hε₀, C, by positivity, fun ε hε0 hε j ↦ ?_⟩
        have hε1 : ε ≤ 1 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
        have hε_m : ε ≤ ε_mem_k := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
        have hε_ue : ε ≤ ε_u :=
          hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        have hε_θe : ε ≤ ε_θ :=
          hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        have hε_bue : ε ≤ ε_bu :=
          hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hε_bθe : ε ≤ ε_bθ :=
          hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        let L := mlNumLevels β ε
        let J' := J ε
        let P' := slEnsembleMeasure P J'
        let πj : (Fin J' → Ω) → Ω := fun ωs ↦ ωs j
        let uEns := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J' k
        let gUEns : Fin J' → (Fin J' → Ω) → EuclideanSpace ℝ (Fin dg) :=
          fun j' ↦ evalModel (G_approx k L) (fun ωs ↦ ωs j') (uEns j')
        let θHat := thetaHat uEns gUEns
        let uBarj : (Fin J' → Ω) → EuclideanSpace ℝ (Fin du) := uBar ∘ πj
        have hπj : MeasurePreserving πj P' P := measurePreserving_slParticleProj P J' j
        have hξj : HasLaw (ξ k ∘ πj) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P' :=
          hasLaw_comp_measurePreserving (hξ k hk_lt) hπj
        have hL_bounds := two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1
        have huEns_j : MemLpGeTwo P' (uEns j) := (h_mem_k ε hε0 hε_m).2 j
        have huBar_j : MemLpGeTwo P' uBarj := huBar.comp_measurePreserving hπj
        have hguBar_j : MemLpGeTwo P' (evalModel (G k) πj uBarj) := by
          rw [← evalModel_comp_id (G k) πj uBar]
          exact hguBar.comp_measurePreserving hπj
        obtain ⟨_, hgUEns_mem, hθHat_mem, hθHat_bound⟩ := h_θ_k ε hε0 hε_θe
        have hu_eff : rvLpNorm P' r_eff (uEns j - uBarj) ≤ C_u * ε := h_u_k ε hε0 hε_ue j
        have hball_u_eff : rvLpNorm P' r_eff (uEns j - uBarj) ≤ d_eff :=
          hu_eff.trans (by
            calc C_u * ε ≤ C_u * ε_bu := mul_le_mul_of_nonneg_left hε_bue hC_u.le
              _ = d_eff := mul_div_cancel₀ d_eff hC_u.ne')
        have hb_uEns_ψ : rvLpNorm P' rψ (uEns j - uBar ∘ πj) ≤ dψ :=
          (rvLpNorm_mono_le hrψ (le_max_left _ _) (huEns_j.sub huBar_j)
            hball_u_eff).trans (min_le_left _ _)
        have hb_uEns_g : rvLpNorm P' rg (uEns j - uBar ∘ πj) ≤ d_g :=
          (rvLpNorm_mono_le hrg (le_max_right _ _) (huEns_j.sub huBar_j)
            hball_u_eff).trans (min_le_right _ _)
        have hb_uBar_ψ : rvLpNorm P' rψ (uBarj - uBar ∘ πj) ≤ dψ := by
          rw [sub_self, rvLpNorm_zero (by linarith)]; exact hdψ.le
        have hb_uBar_g : rvLpNorm P' rg (uBarj - uBar ∘ πj) ≤ d_g := by
          rw [sub_self, rvLpNorm_zero (by linarith)]; exact hd_g.le
        have hb_θBar : rvLpNorm P' rψ ((fun _ : Fin J' → Ω ↦ θBar) -
            (fun _ : Ω ↦ θBar) ∘ πj) ≤ dψ := by
          have h0 : (fun _ : Fin J' → Ω ↦ θBar) - (fun _ : Ω ↦ θBar) ∘ πj = 0 := by
            ext ωs; simp
          rw [h0, rvLpNorm_zero (by linarith)]; exact hdψ.le
        have hb_θHat : rvLpNorm P' rψ (θHat - (fun _ : Ω ↦ θBar) ∘ πj) ≤ dψ := by
          have hrew : θHat - (fun _ : Ω ↦ θBar) ∘ πj = fun ωs ↦ θHat ωs - θBar := rfl
          rw [hrew]
          exact hθHat_bound.trans (by
            calc C_θ * ε ≤ C_θ * ε_bθ := mul_le_mul_of_nonneg_left hε_bθe hC_θ.le
              _ = dψ := mul_div_cancel₀ dψ hC_θ.ne')
        have hΨ_step := hΨ_loc (Fin J' → Ω) P' πj hπj hk_lt (hG_adm k hk_le)
          (hGapprox_adm k hk_le L) huBar_j huEns_j hguBar_j (hgUEns_mem j) (hSθ k hk_lt)
          hθHat_mem hξj hb_uBar_ψ hb_uEns_ψ hb_θBar hb_θHat
        have hG_ens := hG_loc (Fin J' → Ω) P' πj hπj huEns_j huBar_j hb_uEns_g hb_uBar_g L
        have hG_bar := hG_loc (Fin J' → Ω) P' πj hπj huBar_j huEns_j hb_uBar_g hb_uEns_g L
        have hg_diff : rvLpNorm P' rψ (evalModel (G k) πj uBarj - gUEns j) ≤
            cg₁ * (C_u * ε) + cg₃ * ((2 : ℝ) ^ (β / 2) * ε) := by
          rw [show evalModel (G k) πj uBarj - gUEns j =
              fun ωs ↦ evalModel (G k) πj uBarj ωs - gUEns j ωs from rfl,
            rvLpNorm_sub_comm P' rψ (evalModel (G k) πj uBarj) (gUEns j)]
          have hsplit : (fun ωs ↦ gUEns j ωs - evalModel (G k) πj uBarj ωs) =
              (gUEns j - evalModel (G_approx k L) πj uBarj) +
              (evalModel (G_approx k L) πj uBarj - evalModel (G k) πj uBarj) := by
            ext ωs i; simp
          rw [hsplit]
          have htri := rvLpNorm_add_le (by linarith : 1 ≤ rψ)
            (((hgUEns_mem j).sub hG_bar.1).memLp rψ hrψ)
            ((hG_bar.1.sub hguBar_j).memLp rψ hrψ)
          have hu_g : rvLpNorm P' rg (uEns j - uBarj) ≤ C_u * ε :=
            rvLpNorm_mono_le hrg (le_max_right _ _) (huEns_j.sub huBar_j) hu_eff
          exact htri.trans (add_le_add
            (hG_ens.2.2.1.trans (mul_le_mul_of_nonneg_left hu_g hcg₁.le))
            (hG_bar.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL_bounds.2 hcg₃.le)))
        have hu_ψ : rvLpNorm P' rψ (uBarj - uEns j) ≤ C_u * ε := by
          rw [show (uBarj - uEns j) = fun ωs ↦ uBarj ωs - uEns j ωs from rfl,
            rvLpNorm_sub_comm P' rψ uBarj (uEns j)]
          exact rvLpNorm_mono_le hrψ (le_max_left _ _) (huEns_j.sub huBar_j) hu_eff
        have hθ_ψ : rvLpNorm P' rψ (fun ωs ↦ θBar - θHat ωs) ≤ C_θ * ε := by
          rw [rvLpNorm_sub_comm P' rψ (fun _ ↦ θBar) θHat]
          exact hθHat_bound
        have hstep_eq : (fun ωs ↦
              slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J' (k + 1) j ωs -
                meanFieldParticleStep G Θ Ψ u₀ ξ (k + 1) (ωs j)) =
            fun ωs ↦
              Ψ k (uEns j ωs) (gUEns j ωs) (θHat ωs) ((ξ k ∘ πj) ωs) -
                Ψ k (uBarj ωs) (evalModel (G k) πj uBarj ωs) θBar ((ξ k ∘ πj) ωs) := by
          ext ωs i
          rw [slEnsembleParticleStep_succ, meanFieldParticleStep_succ]
          rfl
        rw [hstep_eq, rvLpNorm_sub_comm P' p]
        calc rvLpNorm P' p (fun ωs ↦
                Ψ k (uBarj ωs) (evalModel (G k) πj uBarj ωs) θBar ((ξ k ∘ πj) ωs) -
                  Ψ k (uEns j ωs) (gUEns j ωs) (θHat ωs) ((ξ k ∘ πj) ωs))
            ≤ cψ * (rvLpNorm P' rψ (uBarj - uEns j) +
                rvLpNorm P' rψ (fun ωs ↦ θBar - θHat ωs) +
                rvLpNorm P' rψ (evalModel (G k) πj uBarj - gUEns j)) := hΨ_step
          _ ≤ cψ * (C_u * ε + C_θ * ε +
                (cg₁ * (C_u * ε) + cg₃ * ((2 : ℝ) ^ (β / 2) * ε))) :=
              mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu_ψ hθ_ψ) hg_diff) hcψ.le
          _ = C * ε := by dsimp only [C]; ring

/-- Step-indexed version of `slEnsemble_memLpGeTwo`. -/
theorem slEnsembleStep_memLpGeTwo {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      0 < J ε ∧ ∀ j : Fin (J ε),
        MemLpGeTwo (slEnsembleMeasure P (J ε))
          (slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) n j) :=
  (slEnsemble_inductive hG hG_adm hGapprox_adm hΨ hSθ hΘ hu₀ hξ hJ n hn).1

/-- For every time step `n ≤ N`, there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀`, the sample
count `J ε` is positive and every single-level ensemble particle `u_n^{L, j}` at level
`L = mlNumLevels β ε` belongs to `MemLpGeTwo (slEnsembleMeasure P (J ε))`. -/
theorem slEnsemble_memLpGeTwo {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      0 < J ε ∧ ∀ j : Fin (J ε),
        MemLpGeTwo (slEnsembleMeasure P (J ε))
          (slEnsembleParticle G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) n j) :=
  slEnsembleStep_memLpGeTwo (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm) (fun _ _ ↦ hGapprox_adm)
    hΨ hSθ hΘ hu₀ hξ hJ hn

/-- Step-indexed version of `slEnsembleParticle_sub_meanField_le`. -/
theorem slEnsembleParticleStep_sub_meanFieldStep_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ j : Fin (J ε),
        rvLpNorm (slEnsembleMeasure P (J ε)) p
          (fun ωs ↦ slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ
              (mlNumLevels β ε) (J ε) n j ωs -
            meanFieldParticleStep G Θ Ψ u₀ ξ n (ωs j)) ≤ C * ε :=
  (slEnsemble_inductive hG hG_adm hGapprox_adm hΨ hSθ hΘ hu₀ hξ hJ n hn).2 p hp

/-- Single-level particle convergence rate: for every `n ≤ N` and `p ≥ 2`, there exist `ε₀ > 0`
and `C > 0` such that for all `0 < ε ≤ ε₀` and all particle indices `j : Fin (J ε)`, the `L^p`
distance between the single-level particle `u_n^{L, j}` (`L = mlNumLevels β ε`) and the coupled
mean-field particle `\bar u_n(\omega^j)` is bounded by `C * ε`. -/
theorem slEnsembleParticle_sub_meanField_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ j : Fin (J ε),
        rvLpNorm (slEnsembleMeasure P (J ε)) p
          (fun ωs ↦ slEnsembleParticle G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) n j ωs -
            meanFieldParticle G Θ Ψ u₀ ξ n (ωs j)) ≤ C * ε :=
  slEnsembleParticleStep_sub_meanFieldStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hu₀ hξ hJ hn hp

/-- Step-indexed version of `slThetaHat_sub_meanField_le`. -/
theorem slThetaHatStep_sub_meanFieldStep_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uEns := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      rvLpNorm (slEnsembleMeasure P (J ε)) p
        (fun ωs ↦
          thetaHat uEns (fun j ↦ evalModel (G_approx n L) (fun ωs' ↦ ωs' j) (uEns j)) ωs -
            Θ uBar (evalModel (G n) id uBar)) ≤ C * ε := by
  obtain ⟨ih_mem, ih_u⟩ := slEnsemble_inductive hG hG_adm hGapprox_adm hΨ hSθ hΘ hu₀ hξ hJ n hn
  obtain ⟨ε₀, hε₀, C, hC, hstep⟩ :=
    slEstimator_step hG hG_adm hGapprox_adm hΨ hΘ hu₀ hξ hJ hn ih_mem ih_u hp
  exact ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ (hstep ε hε0 hε).2.2.2⟩

/-- Single-level interaction-statistic convergence rate: for every `n ≤ N` and `p ≥ 2`, there exist
`ε₀ > 0` and `C > 0` such that for all `0 < ε ≤ ε₀`, the `L^p` error between the single-level
ensemble statistic `\widehat\Theta^{\mathcal G_L}(\bm u_n^L)` (`L = mlNumLevels β ε`) and the
mean-field parameter `\Theta^{\mathcal G}[\bar u_n]` is bounded by `C * ε`. -/
theorem slThetaHat_sub_meanField_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uEns := slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticle G Θ Ψ u₀ ξ n
      rvLpNorm (slEnsembleMeasure P (J ε)) p
        (fun ωs ↦ thetaHat uEns (fun j ↦ evalModel (G_approx L) (fun ωs' ↦ ωs' j) (uEns j)) ωs -
          Θ uBar (evalModel G id uBar)) ≤ C * ε :=
  slThetaHatStep_sub_meanFieldStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hu₀ hξ hJ hn hp

/-- Step-indexed version of `slThetaHatDag_sub_meanField_le`. -/
theorem slThetaHatDagStep_sub_meanFieldStep_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uEns := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      rvLpNorm (slEnsembleMeasure P (J ε)) p
        (fun ωs ↦
          thetaHatDag uEns (fun j ↦ evalModel (G_approx n L) (fun ωs' ↦ ωs' j) (uEns j)) ωs -
            Θdag uBar (evalModel (G n) id uBar)) ≤ C * ε := by
  obtain ⟨ih_mem, ih_u⟩ := slEnsemble_inductive hG hG_adm hGapprox_adm hΨ hSθ hΘ hu₀ hξ hJ n hn
  obtain ⟨ε₀, hε₀, C, hC, hstep⟩ :=
    slEstimator_step hG hG_adm hGapprox_adm hΨ hΘdag hu₀ hξ hJ hn ih_mem ih_u hp
  exact ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ (hstep ε hε0 hε).2.2.2⟩

/-- Single-level quantity-of-interest statistic convergence rate: for every `n ≤ N` and `p ≥ 2`,
given any regular QoI estimator pair `(Θdag, thetaHatDag)`, there exist `ε₀ > 0` and `C > 0` such
that for all `0 < ε ≤ ε₀`, the `L^p` error between `\widehat\Theta^\dagger(\bm u_n^L)`
(`L = mlNumLevels β ε`) and `\Theta^\dagger[\bar u_n]` is bounded by `C * ε`. -/
theorem slThetaHatDag_sub_meanField_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uEns := slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticle G Θ Ψ u₀ ξ n
      rvLpNorm (slEnsembleMeasure P (J ε)) p
        (fun ωs ↦
          thetaHatDag uEns (fun j ↦ evalModel (G_approx L) (fun ωs' ↦ ωs' j) (uEns j)) ωs -
            Θdag uBar (evalModel G id uBar)) ≤ C * ε :=
  slThetaHatDagStep_sub_meanFieldStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hJ hn hp

end SingleLevelDoubleLemma

/-! ### 3. Single-Level QoI Convergence Rate and Computational Cost -/

section SingleLevelMainTheorem

/-- Step-indexed version of `slEnsembleQoI_error_asymptoticLe`. -/
theorem slEnsembleQoIStep_error_asymptoticLe {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {p : ℝ} (hp : 2 ≤ p) :
    AsymptoticLe
      (fun ε ↦ rvLpNorm (slEnsembleMeasure P (J ε)) p
        (fun ωs ↦ slEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (J ε) N ωs - meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
      id := by
  obtain ⟨ε₀, hε₀, C, hC, hbound⟩ :=
    slThetaHatDagStep_sub_meanFieldStep_le hG hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag hu₀ hξ hJ
      (le_refl N) hp
  refine asymptoticLe_iff.mpr ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ ?_⟩
  simpa only [slEnsembleQoIStep_apply, meanFieldQoIStep_def, id_eq] using hbound ε hε0 hε

/-- Asymptotic `O(ε)` error bound in `L^p` (`p ≥ 2`) for the single-level terminal quantity-of-
interest estimator `slEnsembleQoI` with level choice `L = mlNumLevels β ε` and sample allocation
`J ε ≂ ε ^ (-2)`. -/
theorem slEnsembleQoI_error_asymptoticLe {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ)))
    {p : ℝ} (hp : 2 ≤ p) :
    AsymptoticLe
      (fun ε ↦ rvLpNorm (slEnsembleMeasure P (J ε)) p
        (fun ωs ↦ slEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (J ε) N ωs - meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
      id :=
  slEnsembleQoIStep_error_asymptoticLe (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hJ hp

/-- Upper asymptotic complexity bound `slAlgorithmCost ≲ ε ^ (-(2 + 2 * γ / β))` for the single-
level simulation algorithm with `L = mlNumLevels β ε` and `J ε ≂ ε ^ (-2)`. -/
theorem slAlgorithmCost_asymptoticLe {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {N : ℕ} {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hu₀ : MemLpGeTwo P u₀)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ))) :
    AsymptoticLe
      (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-(2 + 2 * γ / β))) := by
  by_cases hN : N = 0
  · subst hN
    refine asymptoticLe_iff.mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε0 _ ↦ ?_⟩
    rw [slAlgorithmCost_def, Nat.cast_zero, zero_mul, zero_mul, one_mul]
    exact Real.rpow_nonneg hε0.le _
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    obtain ⟨hβ, hcost_nn, hmod⟩ := isModelHierarchy_iff.mp hG
    obtain ⟨d, hd, _, _, _, _, _, _, c₄, hc₄, r, hr, hbound⟩ := hmod 2 le_rfl hu₀
    have hball : rvLpNorm P r (u₀ - u₀ ∘ id) ≤ d := by
      have h0 : u₀ - u₀ ∘ id = 0 := by ext ω i; simp
      rw [h0, rvLpNorm_zero (by linarith)]; exact hd.le
    have hcost_up : ∀ ℓ : ℕ, cost ℓ ≤ c₄ * (2 : ℝ) ^ (γ * (ℓ : ℝ)) := fun ℓ ↦
      (hbound Ω P id (MeasurePreserving.id P) hu₀ hu₀ hball hball ℓ).2.2.2.2.2
    obtain ⟨ε₁, hε₁, cJ_up, hcJ_up, hJ_up⟩ := asymptoticLe_iff.mp (asymptoticEquiv_iff.mp hJ).1
    obtain ⟨ε₂, hε₂, cL_up, hcL_up, hL_up⟩ := asymptoticLe_iff.mp
      (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := γ) hβ)).1
    refine asymptoticLe_iff.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (N : ℝ) * cJ_up * c₄ * cL_up,
      by positivity, fun ε hε0 hε ↦ ?_⟩
    let L := mlNumLevels β ε
    have hj := hJ_up ε hε0 (hε.trans (min_le_left _ _))
    have hl := hL_up ε hε0 (hε.trans (min_le_right _ _))
    have hcl : cost L ≤ c₄ * (cL_up * ε ^ (-2 * γ / β)) :=
      (hcost_up L).trans (mul_le_mul_of_nonneg_left hl hc₄.le)
    rw [slAlgorithmCost_def]
    calc (N : ℝ) * (J ε : ℝ) * cost L
        ≤ (N : ℝ) * (cJ_up * ε ^ (-2 : ℝ)) * (c₄ * (cL_up * ε ^ (-2 * γ / β))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hj hN_pos.le) hcl (hcost_nn L) ?_
          exact mul_nonneg hN_pos.le (mul_nonneg hcJ_up.le (Real.rpow_nonneg hε0.le _))
      _ = ((N : ℝ) * cJ_up * c₄ * cL_up) * (ε ^ (-2 : ℝ) * ε ^ (-2 * γ / β)) := by ring
      _ = ((N : ℝ) * cJ_up * c₄ * cL_up) * ε ^ (-(2 + 2 * γ / β)) := by
          rw [← Real.rpow_add hε0]
          congr 2; ring

/-- Two-sided asymptotic cost complexity `slAlgorithmCost ≂ ε ^ (-(2 + 2 * γ / β))` for the
single-level simulation algorithm over `N > 0` time steps under two-sided model-cost scaling. -/
theorem slAlgorithmCost_asymptoticEquiv {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {N : ℕ} {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hu₀ : MemLpGeTwo P u₀)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hN : 0 < N)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ))) :
    AsymptoticEquiv
      (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-(2 + 2 * γ / β))) := by
  rw [asymptoticEquiv_iff]
  refine ⟨slAlgorithmCost_asymptoticLe hG hu₀ hJ, ?_⟩
  have hβ : 0 < β := (isModelHierarchy_iff.mp hG).1
  have hcost_nn : ∀ ℓ, 0 ≤ cost ℓ := (isModelHierarchy_iff.mp hG).2.1
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨c_lo, hc_lo, hlo⟩ := isModelHierarchyCostLower_iff.mp hcost_lo
  obtain ⟨ε₁, hε₁, cJ_lo, hcJ_lo, hJ_lo⟩ := asymptoticLe_iff.mp (asymptoticEquiv_iff.mp hJ).2
  obtain ⟨ε₂, hε₂, cL_lo, hcL_lo, hL_lo⟩ := asymptoticLe_iff.mp
    (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := γ) hβ)).2
  refine asymptoticLe_iff.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
    cJ_lo * cL_lo * c_lo⁻¹ * (N : ℝ)⁻¹, by positivity, fun ε hε0 hε ↦ ?_⟩
  let L := mlNumLevels β ε
  have hj := hJ_lo ε hε0 (hε.trans (min_le_left _ _))
  have hl : ε ^ (-2 * γ / β) ≤ cL_lo * (c_lo⁻¹ * cost L) := by
    refine (hL_lo ε hε0 (hε.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_left ?_ hcL_lo.le)
    calc (2 : ℝ) ^ (γ * (L : ℝ)) = c_lo⁻¹ * (c_lo * (2 : ℝ) ^ (γ * (L : ℝ))) :=
          (inv_mul_cancel_left₀ hc_lo.ne' _).symm
      _ ≤ c_lo⁻¹ * cost L := mul_le_mul_of_nonneg_left (hlo L) (inv_nonneg.mpr hc_lo.le)
  have hexp : -(2 + 2 * γ / β) = (-2 : ℝ) + (-2 * γ / β) := by ring
  rw [hexp, Real.rpow_add hε0, slAlgorithmCost_def]
  calc ε ^ (-2 : ℝ) * ε ^ (-2 * γ / β)
      ≤ (cJ_lo * (J ε : ℝ)) * (cL_lo * (c_lo⁻¹ * cost L)) :=
        mul_le_mul hj hl (Real.rpow_nonneg hε0.le _)
          (mul_nonneg hcJ_lo.le (Nat.cast_nonneg (J ε)))
    _ = (cJ_lo * cL_lo * c_lo⁻¹ * (N : ℝ)⁻¹) * ((N : ℝ) * (J ε : ℝ) * cost L) := by
        field_simp [hN_pos.ne']

/-- Step-indexed version of `singleLevel_convergence_and_cost`. -/
theorem singleLevel_convergence_and_cost_step {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ))) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (slEnsembleMeasure P (J ε)) p
          (fun ωs ↦ slEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (J ε) N ωs - meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
        id) ∧
    AsymptoticEquiv
      (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-(2 + 2 * γ / β))) :=
  ⟨fun _ hp ↦
    slEnsembleQoIStep_error_asymptoticLe hG hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag hu₀ hξ hJ hp,
   slAlgorithmCost_asymptoticEquiv (hG 0 (Nat.zero_le N)) hu₀ hcost_lo hN hJ⟩

/-- Single-level convergence rate and cost complexity: with level `L = mlNumLevels β ε` and sample
allocation `J ε ≂ ε ^ (-2)`, the single-level terminal QoI estimator achieves `L^p` error `O(ε)`
for every `p ≥ 2` at computational cost `slAlgorithmCost ≂ ε ^ (-(2 + 2 * γ / β))`. -/
theorem singleLevel_convergence_and_cost {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    {J : ℝ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : IsAdmissible G) (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N)
    (hJ : AsymptoticEquiv (fun ε ↦ (J ε : ℝ)) (fun ε ↦ ε ^ (-2 : ℝ))) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (slEnsembleMeasure P (J ε)) p
          (fun ωs ↦ slEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (J ε) N ωs - meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
        id) ∧
    AsymptoticEquiv
      (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-(2 + 2 * γ / β))) :=
  singleLevel_convergence_and_cost_step (fun _ _ ↦ hG) hcost_lo (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hN hJ

/-- Step-indexed specialization of `singleLevel_convergence_and_cost_step` to `slSampleCount`. -/
theorem singleLevel_convergence_and_cost_slSampleCount_step {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (slEnsembleMeasure P (slSampleCount cJ ε)) p
          (fun ωs ↦ slEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (slSampleCount cJ ε) N ωs - meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
        id) ∧
    AsymptoticEquiv
      (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (slSampleCount cJ ε))
      (fun ε ↦ ε ^ (-(2 + 2 * γ / β))) :=
  singleLevel_convergence_and_cost_step hG hcost_lo hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag
    hu₀ hξ hN (slSampleCount_asymptoticEquiv hcJ)

/-- Specialization of `singleLevel_convergence_and_cost` to the concrete integer sample allocation
`slSampleCount cJ` (`cJ > 0`). -/
theorem singleLevel_convergence_and_cost_slSampleCount {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : IsAdmissible G) (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (slEnsembleMeasure P (slSampleCount cJ ε)) p
          (fun ωs ↦ slEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (slSampleCount cJ ε) N ωs - meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
        id) ∧
    AsymptoticEquiv
      (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (slSampleCount cJ ε))
      (fun ε ↦ ε ^ (-(2 + 2 * γ / β))) :=
  singleLevel_convergence_and_cost_slSampleCount_step (fun _ _ ↦ hG) hcost_lo (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hN hcJ

end SingleLevelMainTheorem

end Papers.arxiv_2405_10146
