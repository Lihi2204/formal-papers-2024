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

public import Papers.arxiv_2405_10146.MultilevelConvergence

/-!
# Multilevel Inductive Error Bounds, Convergence Rates, and Remark 3

Formalization of Lemma 4, the Theorem 1 error bound, and Remark 3
of Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for
discrete ensemble Kalman methods* (`arXiv:2405.10146v2`, `ms.tex`),
proved under standard Lean axioms. (The computational-cost regimes in
Equation (18) (`ms.tex:282–288`), combined Theorem 1, and Equation (18) erratum live in
`MultilevelCost.lean`.)

## Main declarations & source correspondence

Anchored to `ms.tex`, Sections 4.2 and 5:
* **Lemma 4**: `mlEnsemble_memLpGeTwo`,
  `mlFineParticle_sub_aux_le`, `mlCoarseParticle_sub_aux_le`, `mlThetaHat_sub_meanField_le`,
  `mlThetaHatDag_sub_meanField_le`.
* **Theorem 1 Error & Remark 3**:
  `mlEnsembleQoI_error_asymptoticLe` and `mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`.

## Formalization Notes

None. (See `MultilevelCost.lean` for Theorem 1, Equation (18) in the $\beta = \gamma$
boundary regime.)
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 0. Private Norm, Threshold, and Auxiliary Helpers -/

section PrivateDouble

variable {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Eθ' : Type*}
  [NormedAddCommGroup Eθ] [NormedAddCommGroup Eθ'] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
  {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
  {cost : ℕ → ℝ} {β γ : ℝ}
  {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
  {Sθ : ℕ → Eθ → Prop}
  {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
  {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) → (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) →
    Ω' → Eθ}
  {Θ' : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ'}
  {thetaHat' : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) → (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) →
    Ω' → Eθ'}
  {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
  {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
  {J : ℝ → ℕ → ℕ}

private lemma exists_eps_mul_logb_pow_le (k : ℕ) {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ ε_small > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_small →
      C * ε * (Real.logb 2 ε⁻¹) ^ k ≤ d := by
  obtain ⟨ε₁, hε₁, c, hc, H⟩ :=
    asymptoticLe_iff.mp (asymptoticLe_mul_logb_pow_rpow_one_sub k (δ := 1 / 2) (by norm_num))
  refine ⟨min ε₁ ((d / (C * c)) ^ (2 : ℝ)),
    lt_min hε₁ (Real.rpow_pos_of_pos (by positivity) 2), fun ε hε0 hε ↦ ?_⟩
  have h1 := H ε hε0 (hε.trans (min_le_left _ _))
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
  have h2 : ε ^ (1 / 2 : ℝ) ≤ d / (C * c) :=
    (Real.rpow_le_rpow hε0.le (hε.trans (min_le_right _ _)) (by norm_num)).trans_eq (by
      rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one])
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)) hC.le).trans_eq
    (by field_simp [hC.ne', hc.ne'])

private lemma rvLpNorm_sub_comm {Ω' E : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [NormedAddCommGroup E] (p : ℝ) (u v : Ω' → E) :
    rvLpNorm P' p (fun ω' ↦ u ω' - v ω') = rvLpNorm P' p (fun ω' ↦ v ω' - u ω') := by
  rw [show (fun ω' ↦ u ω' - v ω') = -(fun ω' ↦ v ω' - u ω') from
    funext fun ω' ↦ (neg_sub (v ω') (u ω')).symm, rvLpNorm_neg]

private lemma rvLpNorm_mono_le {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] {r r' B : ℝ} (hr : 2 ≤ r) (hrr : r ≤ r')
    {w : Ω' → E} (hw : MemLpGeTwo P' w) (hb : rvLpNorm P' r' w ≤ B) : rvLpNorm P' r w ≤ B :=
  (rvLpNorm_le_of_le (by linarith) hrr (hw.memLp r' (hr.trans hrr))).trans hb

private lemma two_rpow_neg_half_beta_le_threshold {β C d : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hd : 0 < d) : ∃ ℓ₂ : ℕ, ∀ k ≥ ℓ₂, C * (2 : ℝ) ^ (-β * (k : ℝ) / 2) ≤ d := by
  refine ⟨Nat.ceil (2 * Real.logb 2 (d / C)⁻¹ / β), fun k hk ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)) hβ.le
  rw [mul_div_cancel₀ _ hβ.ne'] at hmul
  calc C * (2 : ℝ) ^ (-β * (k : ℝ) / 2) ≤ C * (2 : ℝ) ^ (-Real.logb 2 (d / C)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) hC.le
    _ = d := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
          inv_inv, mul_div_cancel₀ d hC.ne']

private lemma le_mlNumLevels_of_le_rpow {β ε : ℝ} {ℓ₀ : ℕ} (hβ : 0 < β) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ) ^ (-β * (ℓ₀ : ℝ) / 2)) : ℓ₀ ≤ mlNumLevels β ε := by
  by_contra hlt; rw [not_le] at hlt
  have hL1 : ((mlNumLevels β ε : ℝ) + 1) ≤ ℓ₀ := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hmul := mul_lt_mul_of_pos_right (lt_mlNumLevels_cast_add_one β ε) hβ
  rw [div_mul_cancel₀ _ hβ.ne'] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hL1 hβ.le
  have hpow : (2 : ℝ) ^ (-β * (ℓ₀ : ℝ) / 2) < ε :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (show -β * (ℓ₀ : ℝ) / 2 < -Real.logb 2 ε⁻¹ by linarith)).trans_eq (by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (inv_pos.mpr hε0),
        inv_inv])
  exact absurd hε (not_le_of_gt hpow)

section SharedHyps

variable (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
  (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
  (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N) (hu₀ : MemLpGeTwo P u₀)
  (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)

include hG hGapprox_adm hΨ hu₀ hξ

private lemma memLpGeTwo_thetaHat_aux_proj
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat') {n : ℕ} (hn : n ≤ N) {L : ℕ}
    {Jm : ℕ → ℕ} (m : Fin (L + 1)) (hJm : 0 < Jm m) (k : ℕ) :
    MemLpGeTwo (mlEnsembleMeasure P L Jm) (thetaHat'
      (fun j ωs ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ k n (ωs ⟨m, j⟩))
      (fun j ↦ evalModel (G_approx n k) (fun ωs ↦ ωs ⟨m, j⟩)
        (fun ωs ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ k n (ωs ⟨m, j⟩)))) := by
  let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ k n
  have huAux := memLpGeTwo_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ k hn
  have hguAux := memLpGeTwo_evalModel_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ k hn
  obtain ⟨r, hr, d, hd, _, _, _, _, _, _, _, _, h_i, -, -, -⟩ :=
    (isEstimatorRegular_iff.mp hΘ') huAux 2 le_rfl
  let P' := mlEnsembleMeasure P L Jm
  let π : Fin (Jm m) → (((ℓ' : Fin (L + 1)) × Fin (Jm ℓ')) → Ω) → Ω := fun j ωs ↦ ωs ⟨m, j⟩
  have hπ := measurePreserving_mlParticleProj P L Jm m
  have hb0 : ∀ j, rvLpNorm P' r ((fun ωs ↦ uAux (π j ωs)) - uAux ∘ π j) ≤ d := fun j ↦ by
    rw [show (fun ωs ↦ uAux (π j ωs)) - uAux ∘ π j = 0 from funext fun _ ↦ sub_self _,
      rvLpNorm_zero (by linarith)]; exact hd.le
  exact (h_i _ P' hJm π hπ (hGapprox_adm n hn k) (hGapprox_adm n hn k)
    (fun j ↦ huAux.comp_measurePreserving (hπ j)) (fun j ↦ huAux.comp_measurePreserving (hπ j))
    (fun j ↦ hguAux.comp_measurePreserving (hπ j)) (fun j ↦ hguAux.comp_measurePreserving (hπ j))
    hb0 hb0).1

variable (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
  (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
    (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))

include hG_adm hSθ

private lemma theta'_auxParticle_sub_meanField_le
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat') {n : ℕ} (hn : n ≤ N) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ L n
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      ‖Θ' uAux (evalModel (G_approx n L) id uAux) - Θ' uBar (evalModel (G n) id uBar)‖ ≤
        C * ε := by
  obtain ⟨hβ, _, hmod⟩ := isModelHierarchy_iff.mp (hG n hn)
  let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
  have huBar := memLpGeTwo_meanFieldParticleStep (Θ := Θ) hG hG_adm hΨ hu₀ hξ hn
  have hguBar := memLpGeTwo_evalModel_meanFieldParticleStep (Θ := Θ) hG hG_adm hΨ hu₀ hξ hn
  obtain ⟨rθ, hrθ, dθ, hdθ, c₁θ, hc₁θ, c₂θ, hc₂θ, hΘ_loc⟩ := meanFieldTheta_sub_le hΘ' huBar
  obtain ⟨dg, hdg, cg₁, hcg₁, _, _, cg₃, hcg₃, _, _, rg, hrg, hG_loc⟩ := hmod rθ hrθ huBar
  obtain ⟨ℓ₀, C_u, hC_u, haux⟩ :=
    meanFieldParticleStep_sub_auxParticleStep_le hG hG_adm hGapprox_adm
      hΨ hSθ hu₀ hξ hn (le_trans hrθ (le_max_left rθ rg))
  let d_eff := min dθ dg; have hd_eff : 0 < d_eff := lt_min hdθ hdg
  let C : ℝ := (c₁θ + c₂θ) * ((1 + cg₁) * C_u * (2 : ℝ) ^ (β / 2) + cg₃ * (2 : ℝ) ^ (β / 2))
  refine ⟨min 1 (min ((2 : ℝ) ^ (-β * (ℓ₀ : ℝ) / 2)) (d_eff / (C_u * (2 : ℝ) ^ (β / 2)))),
    lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos zero_lt_two _) (by positivity)),
    C, by positivity, fun ε hε0 hε ↦ ?_⟩
  have hL_b := two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 (hε.trans (min_le_left _ _))
  let L := mlNumLevels β ε; let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ L n
  let guAux := evalModel (G_approx n L) id uAux
  have huAux := memLpGeTwo_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ L hn
  have hguAux := memLpGeTwo_evalModel_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ L hn
  have hdiff : rvLpNorm P (max rθ rg) (uAux - uBar) ≤ C_u * (2 : ℝ) ^ (β / 2) * ε := by
    rw [show uAux - uBar = -(uBar - uAux) from by ext ω i; simp, rvLpNorm_neg]
    exact (haux L (le_mlNumLevels_of_le_rpow hβ hε0
      (hε.trans ((min_le_right _ _).trans (min_le_left _ _))))).trans
      ((mul_le_mul_of_nonneg_left hL_b.2 hC_u.le).trans_eq (by ring))
  have hball : rvLpNorm P (max rθ rg) (uAux - uBar) ≤ d_eff :=
    hdiff.trans ((mul_le_mul_of_nonneg_left
      (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)).trans_eq
      (mul_div_cancel₀ d_eff (by positivity)))
  have hb_sθ : rvLpNorm P rθ (uBar - uBar) ≤ dθ := by
    rw [sub_self, rvLpNorm_zero (by linarith)]; exact hdθ.le
  have hb_sg : rvLpNorm P rg (uBar - uBar ∘ id) ≤ dg := by
    rw [show uBar - uBar ∘ id = 0 from funext fun _ ↦ sub_self _, rvLpNorm_zero (by linarith)]
    exact hdg.le
  have hb_g : rvLpNorm P rg (uAux - uBar ∘ id) ≤ dg :=
    (rvLpNorm_mono_le hrg (le_max_right _ _) (huAux.sub huBar) hball).trans (min_le_right _ _)
  have hguBar_ap := (memLpGeTwo_evalModel_approx_of_id (hG n hn) huBar L).1
  have hgu_diff : rvLpNorm P rθ (guAux - evalModel (G n) id uBar) ≤
      cg₁ * rvLpNorm P rg (uAux - uBar) + cg₃ * (2 : ℝ) ^ (-β * (L : ℝ) / 2) := by
    rw [show guAux - evalModel (G n) id uBar = (guAux - evalModel (G_approx n L) id uBar) +
        (evalModel (G_approx n L) id uBar - evalModel (G n) id uBar) from by
      ext ω i; simp [guAux]]
    exact (rvLpNorm_add_le (by linarith) ((hguAux.sub hguBar_ap).memLp rθ hrθ)
      ((hguBar_ap.sub hguBar).memLp rθ hrθ)).trans (add_le_add
        (hG_loc Ω P id (MeasurePreserving.id P) huAux huBar hb_g hb_sg L).2.2.1
        (hG_loc Ω P id (MeasurePreserving.id P) huBar huAux hb_sg hb_g L).2.2.2.2.1)
  have hθ_step := hΘ_loc (hGapprox_adm n hn L) (hG_adm n hn) huAux huBar hguAux hguBar
    ((rvLpNorm_mono_le hrθ (le_max_left _ _) (huAux.sub huBar) hball).trans (min_le_left _ _))
    hb_sθ
  exact hθ_step.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (rvLpNorm_mono_le hrθ (le_max_left _ _) (huAux.sub huBar) hdiff)
    (hgu_diff.trans (add_le_add (mul_le_mul_of_nonneg_left
      (rvLpNorm_mono_le hrg (le_max_right _ _) (huAux.sub huBar) hdiff) hcg₁.le)
      (mul_le_mul_of_nonneg_left hL_b.2 hcg₃.le)))) (add_pos hc₁θ hc₂θ).le).trans_eq
    (by dsimp only [C]; ring))

/-! ### 1. Lemma 4: Multilevel Ensemble $L^{\ge 2}$ Propagation and Convergence Rates -/

private lemma mlEstimator_level_bound
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ r_eff ≥ (2 : ℝ), ∃ d_eff > (0 : ℝ), ∃ C_est > (0 : ℝ),
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        {Jm : ℕ}, 0 < Jm → ∀ (π : Fin Jm → Ω' → Ω), (∀ j, MeasurePreserving (π j) P' P) →
        ∀ (k : ℕ) {uEns : Fin Jm → Ω' → EuclideanSpace ℝ (Fin du)} {err : ℝ},
          (∀ j, MemLpGeTwo P' (uEns j)) → 0 ≤ err → err ≤ d_eff →
          (∀ j, rvLpNorm P' r_eff (fun ω' ↦
            uEns j ω' - auxParticleStep G G_approx Θ Ψ u₀ ξ k n (π j ω')) ≤ err) →
          (∀ j, MemLpGeTwo P' (evalModel (G_approx n k) (π j) (uEns j))) ∧
          MemLpGeTwo P' (thetaHat' uEns (fun j ↦ evalModel (G_approx n k) (π j) (uEns j))) ∧
          rvLpNorm P' p (fun ω' ↦
            thetaHat' uEns (fun j ↦ evalModel (G_approx n k) (π j) (uEns j)) ω' -
            thetaHat' (fun j ω'' ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ k n (π j ω''))
              (fun j ω'' ↦ evalModel (G_approx n k) id
                (auxParticleStep G G_approx Θ Ψ u₀ ξ k n) (π j ω'')) ω') ≤ C_est * err := by
  obtain ⟨hβ, _, hmod⟩ := isModelHierarchy_iff.mp (hG n hn)
  let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
  have huBar := memLpGeTwo_meanFieldParticleStep (Θ := Θ) hG hG_adm hΨ hu₀ hξ hn
  let uAux := fun k : ℕ ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ k n
  have huAux := fun k ↦ memLpGeTwo_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ k hn
  have h_center (uC : Ω → EuclideanSpace ℝ (Fin du)) (huC : MemLpGeTwo P uC) :
      ∃ r ≥ (2 : ℝ), ∃ d > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          {Jm : ℕ}, 0 < Jm → ∀ (π : Fin Jm → Ω' → Ω), (∀ j, MeasurePreserving (π j) P' P) →
          ∀ (k : ℕ) {uEns : Fin Jm → Ω' → EuclideanSpace ℝ (Fin du)} {err : ℝ},
            (∀ j, MemLpGeTwo P' (uEns j)) → (∀ j, rvLpNorm P' r (uEns j - uC ∘ π j) ≤ d) →
            (∀ j, rvLpNorm P' r (fun ω' ↦ uAux k (π j ω') - uC (π j ω')) ≤ d) →
            (∀ j, rvLpNorm P' r (fun ω' ↦ uEns j ω' - uAux k (π j ω')) ≤ err) →
            (∀ j, MemLpGeTwo P' (evalModel (G_approx n k) (π j) (uEns j))) ∧
            MemLpGeTwo P' (thetaHat' uEns (fun j ↦ evalModel (G_approx n k) (π j) (uEns j))) ∧
            rvLpNorm P' p (fun ω' ↦
              thetaHat' uEns (fun j ↦ evalModel (G_approx n k) (π j) (uEns j)) ω' -
              thetaHat' (fun j ω'' ↦ uAux k (π j ω''))
                (fun j ω'' ↦ evalModel (G_approx n k) id (uAux k) (π j ω'')) ω') ≤ c * err := by
    obtain ⟨rθ, hrθ, dθ, hdθ, c₁θ, hc₁θ, _, _, _, _, _, _, h_i, -, -, -⟩ :=
      (isEstimatorRegular_iff.mp hΘ') huC p hp
    obtain ⟨dg, hdg, cg₁, hcg₁, _, _, _, _, _, _, rg, hrg, hG_c⟩ := hmod rθ hrθ huC
    refine ⟨max rθ rg, le_trans hrθ (le_max_left _ _), min dθ dg, lt_min hdθ hdg,
      c₁θ * (1 + cg₁), by positivity, fun Ω' _ P' _ Jm hJm π hπ k uEns err huEns hb1 hb2 herr ↦ ?_⟩
    have huC_mp := fun j ↦ huC.comp_measurePreserving (hπ j)
    have huA_mp := fun j ↦ (huAux k).comp_measurePreserving (hπ j)
    have hG1 := fun j ↦ hG_c Ω' P' (π j) (hπ j) (huEns j) (huA_mp j)
      ((rvLpNorm_mono_le hrg (le_max_right _ _) ((huEns j).sub (huC_mp j)) (hb1 j)).trans
        (min_le_right _ _))
      ((rvLpNorm_mono_le hrg (le_max_right _ _) ((huA_mp j).sub (huC_mp j)) (hb2 j)).trans
        (min_le_right _ _)) k
    have hθ := h_i Ω' P' hJm π hπ (hGapprox_adm n hn k) (hGapprox_adm n hn k) huEns huA_mp
      (fun j ↦ (hG1 j).1) (fun j ↦ by
        change MemLpGeTwo P' (evalModel (G_approx n k) (π j) (uAux k ∘ π j))
        rw [← evalModel_comp_id]; exact (memLpGeTwo_evalModel_auxParticleStep (Θ := Θ)
          hG hGapprox_adm hΨ hu₀ hξ k hn).comp_measurePreserving (hπ j))
      (fun j ↦ (rvLpNorm_mono_le hrθ (le_max_left _ _) ((huEns j).sub (huC_mp j)) (hb1 j)).trans
        (min_le_left _ _))
      (fun j ↦ (rvLpNorm_mono_le hrθ (le_max_left _ _) ((huA_mp j).sub (huC_mp j)) (hb2 j)).trans
        (min_le_left _ _))
    have hne : (Finset.univ : Finset (Fin Jm)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJm)
    exact ⟨fun j ↦ (hG1 j).1, hθ.1, hθ.2.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sup'_le hne _ fun j _ ↦
        rvLpNorm_mono_le hrθ (le_max_left _ _) ((huEns j).sub (huA_mp j)) (herr j))
      (Finset.sup'_le hne _ fun j _ ↦ (hG1 j).2.2.1.trans (mul_le_mul_of_nonneg_left
        (rvLpNorm_mono_le hrg (le_max_right _ _) ((huEns j).sub (huA_mp j)) (herr j)) hcg₁.le)))
      hc₁θ.le).trans_eq (by ring))⟩
  obtain ⟨r_f, hr_f, d_f, hd_f, c_f, hc_f, h_fine⟩ := h_center uBar huBar
  obtain ⟨ℓ₁, C_bar, hC_bar, h_bar_le⟩ :=
    meanFieldParticleStep_sub_auxParticleStep_le hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ hn hr_f
  obtain ⟨ℓ₂, hℓ₂⟩ := two_rpow_neg_half_beta_le_threshold hβ hC_bar (half_pos hd_f)
  let ℓ₀ : ℕ := max ℓ₁ ℓ₂
  choose r_vec hr_vec d_vec hd_vec c_vec hc_vec h_coarse using
    fun k : Fin (ℓ₀ + 1) ↦ h_center (uAux k.1) (huAux k.1)
  refine ⟨max r_f (Finset.univ.sup' Finset.univ_nonempty r_vec), le_trans hr_f (le_max_left _ _),
    min (d_f / 2) (Finset.univ.inf' Finset.univ_nonempty d_vec),
    lt_min (half_pos hd_f) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hd_vec k),
    max c_f (Finset.univ.sup' Finset.univ_nonempty c_vec), lt_max_of_lt_left hc_f,
    fun Ω' _ P' _ Jm hJm π hπ k uEns err huEns herr0 herrd hball ↦ ?_⟩
  have huA_mp := fun j ↦ (huAux k).comp_measurePreserving (hπ j)
  by_cases hk : k ≤ ℓ₀
  · let kF : Fin (ℓ₀ + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hball_k := fun j ↦ rvLpNorm_mono_le (hr_vec kF) ((Finset.le_sup' r_vec
      (Finset.mem_univ kF)).trans (le_max_right _ _)) ((huEns j).sub (huA_mp j)) (hball j)
    have hb2 : ∀ j, rvLpNorm P' (r_vec kF)
        (fun ω' ↦ uAux kF.1 (π j ω') - uAux kF.1 (π j ω')) ≤ d_vec kF := fun j ↦ by
      rw [show (fun ω' ↦ uAux kF.1 (π j ω') - uAux kF.1 (π j ω')) = 0 from
        funext fun _ ↦ sub_self _, rvLpNorm_zero (by linarith [hr_vec kF])]; exact (hd_vec kF).le
    obtain ⟨hm1, hm2, hbd⟩ := h_coarse kF Ω' P' hJm π hπ kF.1 huEns (fun j ↦ (hball_k j).trans
      (herrd.trans ((min_le_right _ _).trans (Finset.inf'_le d_vec (Finset.mem_univ kF)))))
      hb2 hball_k
    exact ⟨hm1, hm2, hbd.trans (mul_le_mul_of_nonneg_right
      ((Finset.le_sup' c_vec (Finset.mem_univ kF)).trans (le_max_right _ _)) herr0)⟩
  · have hk_ge : ℓ₀ ≤ k := le_of_not_ge hk
    have hball_aux : ∀ j, rvLpNorm P' r_f (fun ω' ↦ uAux k (π j ω') - uBar (π j ω')) ≤ d_f / 2 :=
      fun j ↦ by
        change rvLpNorm P' r_f ((fun ω ↦ uAux k ω - uBar ω) ∘ π j) ≤ d_f / 2
        rw [rvLpNorm_comp_measurePreserving ((huAux k).sub huBar).aestronglyMeasurable (hπ j),
          rvLpNorm_sub_comm P r_f]
        exact (h_bar_le k (le_trans (le_max_left _ _) hk_ge)).trans
          (hℓ₂ k (le_trans (le_max_right _ _) hk_ge))
    have hball_f := fun j ↦
      rvLpNorm_mono_le hr_f (le_max_left _ _) ((huEns j).sub (huA_mp j)) (hball j)
    have hb1 : ∀ j, rvLpNorm P' r_f (uEns j - uBar ∘ π j) ≤ d_f := fun j ↦ by
      rw [show uEns j - uBar ∘ π j = (fun ω' ↦ uEns j ω' - uAux k (π j ω')) +
          (fun ω' ↦ uAux k (π j ω') - (uBar ∘ π j) ω') from
        funext fun _ ↦ (sub_add_sub_cancel _ _ _).symm]
      exact (rvLpNorm_add_le (by linarith : 1 ≤ r_f) (((huEns j).sub (huA_mp j)).memLp r_f hr_f)
        (((huA_mp j).sub (huBar.comp_measurePreserving (hπ j))).memLp r_f hr_f)).trans
        ((add_le_add ((hball_f j).trans (herrd.trans (min_le_left _ _)))
          (hball_aux j)).trans_eq (add_halves d_f))
    obtain ⟨hm1, hm2, hbd⟩ := h_fine Ω' P' hJm π hπ k huEns hb1
      (fun j ↦ (hball_aux j).trans (half_le_self hd_f.le)) hball_f
    exact ⟨hm1, hm2, hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) herr0)⟩

private lemma mlEstimator_step
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N)
    (h_mem : ∃ ε_mem > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_mem →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      (∀ ℓ ≤ L, 0 < J ε ℓ) ∧
      (∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)),
        MemLpGeTwo P' (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j)) ∧
      (∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))),
        MemLpGeTwo P' (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j)))
    (h_u : ∀ q : ℝ, 2 ≤ q → ∃ ε_q > (0 : ℝ), ∃ C_q > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_q →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      (∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)), rvLpNorm P' q (fun ωs ↦
        mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
          mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
        C_q * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1)) ∧
      (∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))), rvLpNorm P' q (fun ωs ↦
        mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
          mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
        C_q * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1))) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      let uF := mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uC := mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      (∀ ℓ ≤ L, 0 < J ε ℓ) ∧
      (∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)),
        MemLpGeTwo P' (evalModel (G_approx n ℓ.1) (fun ωs ↦ ωs ⟨ℓ, j⟩) (uF ℓ j))) ∧
      (∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))),
        MemLpGeTwo P' (evalModel (G_approx n ℓ.1) (fun ωs ↦ ωs ⟨ℓ.succ, j⟩) (uC ℓ j))) ∧
      MemLpGeTwo P' (mlThetaHatStep G_approx thetaHat' n L (J ε) uF uC) ∧
      rvLpNorm P' p (fun ωs ↦
        mlThetaHatStep G_approx thetaHat' n L (J ε) uF uC ωs -
          Θ' uBar (evalModel (G n) id uBar)) ≤
        C * ε * (Real.logb 2 ε⁻¹) ^ n := by
  have hβ : 0 < β := (isModelHierarchy_iff.mp (hG n hn)).1; have hp1 : 1 ≤ p := by linarith
  obtain ⟨ε₂, hε₂, C₂, hC₂, h_bridge⟩ :=
    mlThetaHatStep_aux_sub_theta_aux_le hG hG_adm hGapprox_adm hΨ hSθ hΘ' hu₀ hξ hJ hn hp
  obtain ⟨ε₃, hε₃, C₃, hC₃, h_aux⟩ := theta'_auxParticle_sub_meanField_le hG hGapprox_adm hΨ hu₀ hξ
    hG_adm hSθ hΘ' hn
  obtain ⟨ε_mem, hε_mem, h_mem_ε⟩ := h_mem
  cases n with
  | zero =>
      refine ⟨min ε_mem (min ε₂ ε₃), lt_min hε_mem (lt_min hε₂ hε₃), C₂ + C₃,
        add_pos hC₂ hC₃, fun ε hε0 hε ↦ ?_⟩
      obtain ⟨hJ_pos, _, _⟩ := h_mem_ε ε hε0 (hε.trans (min_le_left _ _))
      have hb2 := h_bridge ε hε0 (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hb3 := h_aux ε hε0 (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      let uAuxF := mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) 0
      let uAuxC := mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) 0
      have hF_eq : mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0 = uAuxF := funext fun _ ↦
        funext fun _ ↦ funext fun _ ↦ by rw [mlFineParticleStep_zero]; simp [uAuxF]
      have hC_eq : mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0 = uAuxC :=
        funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
          rw [mlCoarseParticleStep_zero]; simp [uAuxC]
      have hm_aux := memLpGeTwo_mlThetaHatStep_aux (Θ := Θ) hG hGapprox_adm hΨ hΘ' hu₀ hξ hJ_pos hn
      have hm_ens : MemLpGeTwo P' (mlThetaHatStep G_approx thetaHat' 0 L (J ε)
          (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0)
          (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0)) := by
        rwa [hF_eq, hC_eq]
      refine ⟨hJ_pos, fun ℓ j ↦ ?_, fun ℓ j ↦ ?_, hm_ens, ?_⟩
      · rw [show mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0 ℓ j =
            u₀ ∘ fun ωs ↦ ωs ⟨ℓ, j⟩ from by ext ωs; simp, ← evalModel_comp_id]
        exact (memLpGeTwo_evalModel_approx_of_id (hG 0 hn) hu₀ ℓ.1).1.comp_measurePreserving
          (measurePreserving_mlParticleProj P L (J ε) ℓ j)
      · rw [show mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0 ℓ j =
            u₀ ∘ fun ωs ↦ ωs ⟨ℓ.succ, j⟩ from by ext ωs; simp, ← evalModel_comp_id]
        exact (memLpGeTwo_evalModel_approx_of_id (hG 0 hn) hu₀ ℓ.1).1.comp_measurePreserving
          (measurePreserving_mlParticleProj P L (J ε) ℓ.succ j)
      · let θA := Θ' (auxParticleStep G G_approx Θ Ψ u₀ ξ L 0)
          (evalModel (G_approx 0 L) id (auxParticleStep G G_approx Θ Ψ u₀ ξ L 0))
        let θD := θA - Θ' (meanFieldParticleStep G Θ Ψ u₀ ξ 0)
          (evalModel (G 0) id (meanFieldParticleStep G Θ Ψ u₀ ξ 0))
        rw [show (fun ωs ↦ mlThetaHatStep G_approx thetaHat' 0 L (J ε)
              (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0)
              (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) 0) ωs -
            Θ' (meanFieldParticleStep G Θ Ψ u₀ ξ 0)
              (evalModel (G 0) id (meanFieldParticleStep G Θ Ψ u₀ ξ 0))) =
            fun ωs ↦ (mlThetaHatStep G_approx thetaHat' 0 L (J ε) uAuxF uAuxC ωs - θA) + θD from
          by ext ωs; rw [hF_eq, hC_eq]; dsimp only [θA, θD]; abel, pow_zero, mul_one]
        have htri := rvLpNorm_add_le hp1 ((hm_aux.sub (MemLpGeTwo.const θA)).memLp p hp)
          ((MemLpGeTwo.const θD).memLp p hp)
        rw [rvLpNorm_const (by linarith : 0 < p)] at htri; linarith
  | succ m =>
      obtain ⟨r_eff, hr_eff, d_eff, hd_eff, C_est, hC_est, h_lvl⟩ :=
        mlEstimator_level_bound hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ' hn hp
      obtain ⟨ε_u, hε_u, C_u, hC_u, h_u_ε⟩ := h_u r_eff hr_eff
      obtain ⟨ε_ball, hε_ball, h_ball_ε⟩ := exists_eps_mul_logb_pow_le m hC_u hd_eff
      let C_L : ℝ := 2 * (2 / β + 1) * C_est * C_u; let C : ℝ := C_L + (C₂ + C₃)
      refine ⟨min (min (1 / 2) ε_mem) (min (min ε_u ε_ball) (min ε₂ ε₃)),
        lt_min (lt_min (by norm_num) hε_mem) (lt_min (lt_min hε_u hε_ball) (lt_min hε₂ hε₃)),
        C, by positivity, fun ε hε0 hε ↦ ?_⟩
      have hε_half : ε ≤ 1 / 2 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
      obtain ⟨hJ_pos, huF_mem, huC_mem⟩ :=
        h_mem_ε ε hε0 (hε.trans ((min_le_left _ _).trans (min_le_right _ _)))
      obtain ⟨huF_bd, huC_bd⟩ := h_u_ε ε hε0
        (hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      have herr_d := h_ball_ε ε hε0
        (hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      have hb2 := h_bridge ε hε0
        (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hb3 := h_aux ε hε0
        (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      let uF := mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) (m + 1)
      let uC := mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) (m + 1)
      let uAuxF := mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) (m + 1)
      let uAuxC := mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) (m + 1)
      let E := ((ℓ' : Fin (L + 1)) × Fin (J ε ℓ')) → Ω
      let estF (ℓ : Fin (L + 1)) (uℓ : Fin (J ε ℓ) → E → EuclideanSpace ℝ (Fin du)) :=
        thetaHat' uℓ (fun j ↦ evalModel (G_approx (m + 1) ℓ.1) (fun ωs ↦ ωs ⟨ℓ, j⟩) (uℓ j))
      let estC (ℓ : Fin L) (uℓ : Fin (J ε (ℓ.1 + 1)) → E → EuclideanSpace ℝ (Fin du)) :=
        thetaHat' uℓ (fun j ↦ evalModel (G_approx (m + 1) ℓ.1) (fun ωs ↦ ωs ⟨ℓ.succ, j⟩) (uℓ j))
      let err : ℝ := C_u * ε * (Real.logb 2 ε⁻¹) ^ m
      have herr_nn : 0 ≤ err := by have := one_le_logb_two_inv hε0 hε_half; positivity
      have hzpow : (Real.logb 2 ε⁻¹) ^ (((m + 1 : ℕ) : ℤ) - 1) = (Real.logb 2 ε⁻¹) ^ m := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]
      have hF_lvl : ∀ ℓ : Fin (L + 1),
          (∀ j, MemLpGeTwo P'
            (evalModel (G_approx (m + 1) ℓ.1) (fun ωs ↦ ωs ⟨ℓ, j⟩) (uF ℓ j))) ∧
          MemLpGeTwo P' (estF ℓ (uF ℓ)) ∧
          rvLpNorm P' p (fun ωs ↦ estF ℓ (uF ℓ) ωs - estF ℓ (uAuxF ℓ) ωs) ≤ C_est * err :=
        fun ℓ ↦ by
          dsimp only [estF, uAuxF]; rw [mlAuxFineParticleStep_def]
          exact h_lvl _ P' (hJ_pos ℓ.1 (Nat.lt_succ_iff.mp ℓ.2)) (fun j ωs ↦ ωs ⟨ℓ, j⟩)
            (measurePreserving_mlParticleProj P L (J ε) ℓ) ℓ.1 (huF_mem ℓ) herr_nn herr_d
            fun j ↦ by simpa only [mlAuxFineParticleStep_apply, hzpow] using huF_bd ℓ j
      have hC_lvl : ∀ ℓ : Fin L,
          (∀ j, MemLpGeTwo P'
            (evalModel (G_approx (m + 1) ℓ.1) (fun ωs ↦ ωs ⟨ℓ.succ, j⟩) (uC ℓ j))) ∧
          MemLpGeTwo P' (estC ℓ (uC ℓ)) ∧
          rvLpNorm P' p (fun ωs ↦ estC ℓ (uC ℓ) ωs - estC ℓ (uAuxC ℓ) ωs) ≤ C_est * err :=
        fun ℓ ↦ by
          dsimp only [estC, uAuxC]; rw [mlAuxCoarseParticleStep_def]
          exact h_lvl _ P' (hJ_pos (ℓ.1 + 1) (by omega)) (fun j ωs ↦ ωs ⟨ℓ.succ, j⟩)
            (measurePreserving_mlParticleProj P L (J ε) ℓ.succ) ℓ.1 (huC_mem ℓ) herr_nn herr_d
            fun j ↦ by simpa only [mlAuxCoarseParticleStep_apply, hzpow] using huC_bd ℓ j
      have hm_ens : MemLpGeTwo P' (mlThetaHatStep G_approx thetaHat' (m + 1) L (J ε) uF uC) := by
        rw [mlThetaHatStep_def]; exact (hF_lvl 0).2.1.add (MemLpGeTwo.sum Finset.univ fun ℓ _ ↦
          (hF_lvl ℓ.succ).2.1.sub (hC_lvl ℓ).2.1)
      have hm_aux := memLpGeTwo_mlThetaHatStep_aux (Θ := Θ) hG hGapprox_adm hΨ hΘ' hu₀ hξ hJ_pos hn
      refine ⟨hJ_pos, fun ℓ ↦ (hF_lvl ℓ).1, fun ℓ ↦ (hC_lvl ℓ).1, hm_ens, ?_⟩
      have hm_auxF : ∀ ℓ : Fin (L + 1), MemLpGeTwo P' (estF ℓ (uAuxF ℓ)) := fun ℓ ↦ by
        dsimp only [estF, uAuxF]; rw [mlAuxFineParticleStep_def]
        exact memLpGeTwo_thetaHat_aux_proj hG hGapprox_adm hΨ hu₀ hξ hΘ' hn ℓ
          (hJ_pos ℓ.1 (Nat.lt_succ_iff.mp ℓ.2)) ℓ.1
      have hm_auxC : ∀ ℓ : Fin L, MemLpGeTwo P' (estC ℓ (uAuxC ℓ)) := fun ℓ ↦ by
        dsimp only [estC, uAuxC]; rw [mlAuxCoarseParticleStep_def]
        exact memLpGeTwo_thetaHat_aux_proj hG hGapprox_adm hΨ hu₀ hξ hΘ' hn ℓ.succ
          (hJ_pos (ℓ.1 + 1) (by omega)) ℓ.1
      let dF : Fin (L + 1) → E → Eθ' := fun ℓ ωs ↦ estF ℓ (uF ℓ) ωs - estF ℓ (uAuxF ℓ) ωs
      let dC : Fin L → E → Eθ' := fun ℓ ωs ↦ estC ℓ (uC ℓ) ωs - estC ℓ (uAuxC ℓ) ωs
      have hm_dF := fun ℓ ↦ (hF_lvl ℓ).2.1.sub (hm_auxF ℓ)
      have hm_dC := fun ℓ ↦ (hC_lvl ℓ).2.1.sub (hm_auxC ℓ)
      have hm_diff := fun ℓ : Fin L ↦ (hm_dF ℓ.succ).sub (hm_dC ℓ)
      have hterm : ∀ ℓ : Fin L, rvLpNorm P' p (dF ℓ.succ - dC ℓ) ≤ 2 * (C_est * err) := fun ℓ ↦
        (rvLpNorm_sub_le hp1 ((hm_dF ℓ.succ).memLp p hp) ((hm_dC ℓ).memLp p hp)).trans
          ((add_le_add (hF_lvl ℓ.succ).2.2 (hC_lvl ℓ).2.2).trans_eq (two_mul _).symm)
      have hL_le : (L : ℝ) + 1 ≤ (2 / β + 1) * Real.logb 2 ε⁻¹ := by
        nlinarith [mlNumLevels_cast_le hβ hε0 (by linarith), one_le_logb_two_inv hε0 hε_half,
          show (2 / β) * Real.logb 2 ε⁻¹ = 2 * Real.logb 2 ε⁻¹ / β by ring]
      let dEns : E → Eθ' := fun ωs ↦
        mlThetaHatStep G_approx thetaHat' (m + 1) L (J ε) uF uC ωs -
        mlThetaHatStep G_approx thetaHat' (m + 1) L (J ε) uAuxF uAuxC ωs
      have h_ens_aux_log : rvLpNorm P' p dEns ≤ C_L * ε * (Real.logb 2 ε⁻¹) ^ (m + 1) := by
        rw [show dEns = fun ωs ↦ dF 0 ωs + ∑ ℓ : Fin L, (dF ℓ.succ - dC ℓ) ωs from by
          ext ωs; dsimp only [dEns]
          rw [mlThetaHatStep_apply, mlThetaHatStep_apply, add_sub_add_comm,
            ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          dsimp only [dF, dC, estF, estC, Fin.val_succ, Pi.sub_apply]; abel]
        have htri := (rvLpNorm_add_le hp1 ((hm_dF 0).memLp p hp)
          ((MemLpGeTwo.sum Finset.univ fun ℓ _ ↦ hm_diff ℓ).memLp p hp)).trans
          (add_le_add le_rfl (rvLpNorm_sum_le Finset.univ hp1 fun ℓ _ ↦ (hm_diff ℓ).memLp p hp))
        have hsum : (∑ ℓ : Fin L, rvLpNorm P' p (dF ℓ.succ - dC ℓ)) ≤
            (L : ℝ) * (2 * (C_est * err)) :=
          (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans_eq (by simp [Finset.sum_const])
        calc rvLpNorm P' p _ ≤ 2 * (C_est * err) + (L : ℝ) * (2 * (C_est * err)) := htri.trans
              (add_le_add ((hF_lvl 0).2.2.trans (le_mul_of_one_le_left (by positivity) one_le_two))
                hsum)
          _ ≤ 2 * ((2 / β + 1) * Real.logb 2 ε⁻¹) * (C_est * err) := by
              rw [show 2 * (C_est * err) + (L : ℝ) * (2 * (C_est * err)) =
                2 * ((L : ℝ) + 1) * (C_est * err) by ring]; gcongr
          _ = C_L * ε * (Real.logb 2 ε⁻¹) ^ (m + 1) := by dsimp only [C_L, err]; rw [pow_succ]; ring
      let θA := Θ' (auxParticleStep G G_approx Θ Ψ u₀ ξ L (m + 1))
        (evalModel (G_approx (m + 1) L) id (auxParticleStep G G_approx Θ Ψ u₀ ξ L (m + 1)))
      let θD := θA - Θ' (meanFieldParticleStep G Θ Ψ u₀ ξ (m + 1))
        (evalModel (G (m + 1)) id (meanFieldParticleStep G Θ Ψ u₀ ξ (m + 1)))
      let dAux : E → Eθ' := fun ωs ↦
        mlThetaHatStep G_approx thetaHat' (m + 1) L (J ε) uAuxF uAuxC ωs - θA
      have hm_dAux := hm_aux.sub (MemLpGeTwo.const θA)
      rw [show (fun ωs ↦ mlThetaHatStep G_approx thetaHat' (m + 1) L (J ε) uF uC ωs -
            Θ' (meanFieldParticleStep G Θ Ψ u₀ ξ (m + 1))
              (evalModel (G (m + 1)) id (meanFieldParticleStep G Θ Ψ u₀ ξ (m + 1)))) =
          fun ωs ↦ dEns ωs + (dAux ωs + θD) from by
        ext ωs; dsimp only [dEns, dAux, θA, θD]; abel]
      have htri := (rvLpNorm_add_le hp1 ((hm_ens.sub hm_aux).memLp p hp)
        ((hm_dAux.add (MemLpGeTwo.const θD)).memLp p hp)).trans (add_le_add le_rfl
          (rvLpNorm_add_le hp1 (hm_dAux.memLp p hp) ((MemLpGeTwo.const θD).memLp p hp)))
      rw [rvLpNorm_const (by linarith : 0 < p)] at htri
      have hle := one_le_pow₀ (n := m + 1) (one_le_logb_two_inv hε0 hε_half)
      exact htri.trans ((add_le_add h_ens_aux_log (add_le_add hb2 hb3)).trans (by
        calc C_L * ε * (Real.logb 2 ε⁻¹) ^ (m + 1) + (C₂ * ε + C₃ * ε)
            ≤ C_L * ε * (Real.logb 2 ε⁻¹) ^ (m + 1) +
                (C₂ + C₃) * ε * (Real.logb 2 ε⁻¹) ^ (m + 1) := by
              nlinarith [mul_nonneg (add_pos hC₂ hC₃).le hε0.le]
          _ = C * ε * (Real.logb 2 ε⁻¹) ^ (m + 1) := by dsimp only [C]; ring))

private lemma mlPsi_step_bound {k : ℕ} (hk_lt : k < N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ r_u ≥ (2 : ℝ), ∃ r_θ ≥ (2 : ℝ), ∃ d_u > (0 : ℝ), ∃ d_θ > (0 : ℝ),
      ∃ C_u > (0 : ℝ), ∃ C_θ > (0 : ℝ),
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (π : Ω' → Ω), MeasurePreserving π P' P →
        ∀ (m : ℕ) {uEns : Ω' → EuclideanSpace ℝ (Fin du)} {θML : Ω' → Eθ},
          MemLpGeTwo P' uEns → MemLpGeTwo P' (evalModel (G_approx k m) π uEns) →
          MemLpGeTwo P' θML →
          rvLpNorm P' r_u (uEns - auxParticleStep G G_approx Θ Ψ u₀ ξ m k ∘ π) ≤ d_u →
          rvLpNorm P' r_θ (fun ω' ↦ θML ω' -
            Θ (meanFieldParticleStep G Θ Ψ u₀ ξ k)
              (evalModel (G k) id (meanFieldParticleStep G Θ Ψ u₀ ξ k))) ≤ d_θ →
          rvLpNorm P' p (fun ω' ↦
            Ψ k (uEns ω') (evalModel (G_approx k m) π uEns ω') (θML ω') (ξ k (π ω')) -
            auxParticleStep G G_approx Θ Ψ u₀ ξ m (k + 1) (π ω')) ≤
            C_u * rvLpNorm P' r_u (uEns - auxParticleStep G G_approx Θ Ψ u₀ ξ m k ∘ π) +
            C_θ * rvLpNorm P' r_θ (fun ω' ↦ θML ω' -
              Θ (meanFieldParticleStep G Θ Ψ u₀ ξ k)
                (evalModel (G k) id (meanFieldParticleStep G Θ Ψ u₀ ξ k))) := by
  have hk_le : k ≤ N := Nat.le_of_lt hk_lt
  obtain ⟨hβ, _, hmod⟩ := isModelHierarchy_iff.mp (hG k hk_le)
  let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ k; let θBar := Θ uBar (evalModel (G k) id uBar)
  have huBar := memLpGeTwo_meanFieldParticleStep (Θ := Θ) hG hG_adm hΨ hu₀ hξ hk_le
  let uAux := fun m : ℕ ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ m k
  have huAux := fun m ↦ memLpGeTwo_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ m hk_le
  have h_center (uC : Ω → EuclideanSpace ℝ (Fin du)) (huC : MemLpGeTwo P uC) :
      ∃ ru ≥ (2 : ℝ), ∃ rθ ≥ (2 : ℝ), ∃ du_c > (0 : ℝ), ∃ dθ_c > (0 : ℝ),
        ∃ cu > (0 : ℝ), ∃ cθ > (0 : ℝ),
        ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (π : Ω' → Ω), MeasurePreserving π P' P →
          ∀ (m : ℕ) {uEns : Ω' → EuclideanSpace ℝ (Fin du)} {θML : Ω' → Eθ},
            MemLpGeTwo P' uEns → MemLpGeTwo P' (evalModel (G_approx k m) π uEns) →
            MemLpGeTwo P' θML → rvLpNorm P' ru (uEns - uC ∘ π) ≤ du_c →
            rvLpNorm P' ru (uAux m ∘ π - uC ∘ π) ≤ du_c →
            rvLpNorm P' rθ (fun ω' ↦ θML ω' - θBar) ≤ dθ_c →
            rvLpNorm P' p (fun ω' ↦
              Ψ k (uEns ω') (evalModel (G_approx k m) π uEns ω') (θML ω') (ξ k (π ω')) -
              auxParticleStep G G_approx Θ Ψ u₀ ξ m (k + 1) (π ω')) ≤
              cu * rvLpNorm P' ru (uEns - uAux m ∘ π) +
              cθ * rvLpNorm P' rθ (fun ω' ↦ θML ω' - θBar) := by
    obtain ⟨dψ, hdψ, cψ, hcψ, rψ, hrψ, hΨ_loc⟩ :=
      (isUpdateLipschitzOn_iff.mp hΨ).2 huC (MemLpGeTwo.const θBar) p hp
    obtain ⟨dg_c, hdg_c, cg₁, hcg₁, _, _, _, _, _, _, rg, hrg, hG_loc⟩ := hmod rψ hrψ huC
    refine ⟨max rψ rg, le_trans hrψ (le_max_left _ _), rψ, hrψ, min dψ dg_c,
      lt_min hdψ hdg_c, dψ, hdψ, cψ * (1 + cg₁), by positivity, cψ, hcψ,
      fun Ω' _ P' _ π hπ m uEns θML huEns hgEns hθML hb_ens hb_aux hb_θ ↦ ?_⟩
    have huAux_mp := (huAux m).comp_measurePreserving hπ
    have hguAux_mp : MemLpGeTwo P' (evalModel (G_approx k m) π (uAux m ∘ π)) := by
      rw [← evalModel_comp_id]
      exact (memLpGeTwo_evalModel_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ m
        hk_le).comp_measurePreserving hπ
    have huC_mp := huC.comp_measurePreserving hπ
    have hb_θ0 : rvLpNorm P' rψ ((fun _ : Ω' ↦ θBar) - (fun _ : Ω ↦ θBar) ∘ π) ≤ dψ := by
      rw [show (fun _ : Ω' ↦ θBar) - (fun _ : Ω ↦ θBar) ∘ π = 0 from funext fun _ ↦ sub_self _,
        rvLpNorm_zero (by linarith)]; exact hdψ.le
    have hΨ_step := hΨ_loc Ω' P' π hπ hk_lt (hGapprox_adm k hk_le m) (hGapprox_adm k hk_le m)
      huAux_mp huEns hguAux_mp hgEns (hSθ k hk_lt) hθML
      (hasLaw_comp_measurePreserving (hξ k hk_lt) hπ)
      ((rvLpNorm_mono_le hrψ (le_max_left _ _) (huAux_mp.sub huC_mp) hb_aux).trans
        (min_le_left _ _))
      ((rvLpNorm_mono_le hrψ (le_max_left _ _) (huEns.sub huC_mp) hb_ens).trans (min_le_left _ _))
      hb_θ0 hb_θ
    have hG_step := (hG_loc Ω' P' π hπ huAux_mp huEns
      ((rvLpNorm_mono_le hrg (le_max_right _ _) (huAux_mp.sub huC_mp) hb_aux).trans
        (min_le_right _ _))
      ((rvLpNorm_mono_le hrg (le_max_right _ _) (huEns.sub huC_mp) hb_ens).trans
        (min_le_right _ _)) m).2.2.1
    have hnorm_u : ∀ {q}, 2 ≤ q → q ≤ max rψ rg →
        rvLpNorm P' q (uAux m ∘ π - uEns) ≤ rvLpNorm P' (max rψ rg) (uEns - uAux m ∘ π) :=
      fun {q} hq hqm ↦ by
        rw [show uAux m ∘ π - uEns = fun ω' ↦ uAux m (π ω') - uEns ω' from rfl, rvLpNorm_sub_comm]
        exact rvLpNorm_mono_le hq hqm (huEns.sub huAux_mp) le_rfl
    have hrew : (fun ω' ↦
          Ψ k (uEns ω') (evalModel (G_approx k m) π uEns ω') (θML ω') (ξ k (π ω')) -
            auxParticleStep G G_approx Θ Ψ u₀ ξ m (k + 1) (π ω')) =
        -(fun ω' ↦ Ψ k ((uAux m ∘ π) ω') (evalModel (G_approx k m) π (uAux m ∘ π) ω') θBar
            (ξ k (π ω')) -
          Ψ k (uEns ω') (evalModel (G_approx k m) π uEns ω') (θML ω') (ξ k (π ω'))) := by
      ext ω' i; dsimp only [uAux, θBar, uBar]; rw [auxParticleStep_succ, ← evalModel_comp_id]
      simp only [Pi.neg_apply, PiLp.neg_apply, PiLp.sub_apply, Function.comp_apply]; ring
    have hθ_comm := rvLpNorm_sub_comm P' rψ (fun _ ↦ θBar) θML
    dsimp only [θBar, uBar] at hθ_comm; rw [hθ_comm] at hΨ_step; rw [hrew, rvLpNorm_neg]
    exact hΨ_step.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (hnorm_u hrψ (le_max_left _ _)) le_rfl) (hG_step.trans (mul_le_mul_of_nonneg_left
      (hnorm_u hrg (le_max_right _ _)) hcg₁.le))) hcψ.le).trans_eq (by ring))
  obtain ⟨r_f, hr_f, rθ_f, hrθ_f, du_f, hdu_f, dθ_f, hdθ_f, cu_f, hcu_f, cθ_f, hcθ_f, h_fine⟩ :=
    h_center uBar huBar
  obtain ⟨ℓ₁, C_bar, hC_bar, h_bar_le⟩ :=
    meanFieldParticleStep_sub_auxParticleStep_le hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ hk_le hr_f
  obtain ⟨ℓ₂, hℓ₂⟩ := two_rpow_neg_half_beta_le_threshold hβ hC_bar (half_pos hdu_f)
  let ℓ₀ : ℕ := max ℓ₁ ℓ₂
  choose ru_vec hru_vec rθ_vec hrθ_vec du_vec hdu_vec dθ_vec hdθ_vec
    cu_vec hcu_vec cθ_vec hcθ_vec h_coarse using
    fun m : Fin (ℓ₀ + 1) ↦ h_center (uAux m.1) (huAux m.1)
  refine ⟨max r_f (Finset.univ.sup' Finset.univ_nonempty ru_vec), le_trans hr_f (le_max_left _ _),
    max rθ_f (Finset.univ.sup' Finset.univ_nonempty rθ_vec), le_trans hrθ_f (le_max_left _ _),
    min (du_f / 2) (Finset.univ.inf' Finset.univ_nonempty du_vec),
    lt_min (half_pos hdu_f) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hdu_vec m),
    min dθ_f (Finset.univ.inf' Finset.univ_nonempty dθ_vec),
    lt_min hdθ_f ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hdθ_vec m),
    max cu_f (Finset.univ.sup' Finset.univ_nonempty cu_vec), lt_max_of_lt_left hcu_f,
    max cθ_f (Finset.univ.sup' Finset.univ_nonempty cθ_vec), lt_max_of_lt_left hcθ_f,
    fun Ω' _ P' _ π hπ m uEns θML huEns hgEns hθML hb_u hb_θ ↦ ?_⟩
  have huAux_mp := (huAux m).comp_measurePreserving hπ
  have hθ_mem := hθML.sub (MemLpGeTwo.const θBar)
  by_cases hm : m ≤ ℓ₀
  · let mF : Fin (ℓ₀ + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hru_m := (Finset.le_sup' ru_vec (Finset.mem_univ mF)).trans (le_max_right r_f _)
    have hrθ_m := (Finset.le_sup' rθ_vec (Finset.mem_univ mF)).trans (le_max_right rθ_f _)
    have hcu_m := (Finset.le_sup' cu_vec (Finset.mem_univ mF)).trans (le_max_right cu_f _)
    have hcθ_m := (Finset.le_sup' cθ_vec (Finset.mem_univ mF)).trans (le_max_right cθ_f _)
    have hb_self : rvLpNorm P' (ru_vec mF) (uAux m ∘ π - uAux mF.1 ∘ π) ≤ du_vec mF := by
      rw [sub_self, rvLpNorm_zero (by linarith [hru_vec mF])]; exact (hdu_vec mF).le
    exact (h_coarse mF Ω' P' π hπ m huEns hgEns hθML
      ((rvLpNorm_mono_le (hru_vec mF) hru_m (huEns.sub huAux_mp) hb_u).trans
        ((min_le_right _ _).trans (Finset.inf'_le du_vec (Finset.mem_univ mF)))) hb_self
      ((rvLpNorm_mono_le (hrθ_vec mF) hrθ_m hθ_mem hb_θ).trans
        ((min_le_right _ _).trans (Finset.inf'_le dθ_vec (Finset.mem_univ mF))))).trans
      (add_le_add (mul_le_mul hcu_m (rvLpNorm_mono_le (hru_vec mF) hru_m (huEns.sub huAux_mp)
        le_rfl) (rvLpNorm_nonneg _ _ _) (le_trans (hcu_vec mF).le hcu_m))
        (mul_le_mul hcθ_m (rvLpNorm_mono_le (hrθ_vec mF) hrθ_m hθ_mem le_rfl)
          (rvLpNorm_nonneg _ _ _) (le_trans (hcθ_vec mF).le hcθ_m)))
  · have hm_ge : ℓ₀ ≤ m := le_of_not_ge hm
    have hball_aux : rvLpNorm P' r_f (uAux m ∘ π - uBar ∘ π) ≤ du_f / 2 := by
      change rvLpNorm P' r_f ((fun ω ↦ uAux m ω - uBar ω) ∘ π) ≤ du_f / 2
      rw [rvLpNorm_comp_measurePreserving ((huAux m).sub huBar).aestronglyMeasurable hπ,
        rvLpNorm_sub_comm P r_f]
      exact (h_bar_le m (le_trans (le_max_left _ _) hm_ge)).trans
        (hℓ₂ m (le_trans (le_max_right _ _) hm_ge))
    have hb_du := (rvLpNorm_mono_le hr_f (le_max_left _ _) (huEns.sub huAux_mp) hb_u).trans
      (min_le_left _ _)
    have hball_ens_rf : rvLpNorm P' r_f (uEns - uBar ∘ π) ≤ du_f := by
      rw [show uEns - uBar ∘ π = (uEns - uAux m ∘ π) + (uAux m ∘ π - uBar ∘ π) from
        funext fun _ ↦ (sub_add_sub_cancel _ _ _).symm]
      exact (rvLpNorm_add_le (by linarith : 1 ≤ r_f) ((huEns.sub huAux_mp).memLp r_f hr_f)
        ((huAux_mp.sub (huBar.comp_measurePreserving hπ)).memLp r_f hr_f)).trans
        ((add_le_add hb_du hball_aux).trans_eq (add_halves du_f))
    exact (h_fine Ω' P' π hπ m huEns hgEns hθML hball_ens_rf
      (hball_aux.trans (half_le_self hdu_f.le))
      ((rvLpNorm_mono_le hrθ_f (le_max_left _ _) hθ_mem hb_θ).trans (min_le_left _ _))).trans
      (add_le_add (mul_le_mul (le_max_left _ _) (rvLpNorm_mono_le hr_f (le_max_left _ _)
        (huEns.sub huAux_mp) le_rfl) (rvLpNorm_nonneg _ _ _) (le_trans hcu_f.le (le_max_left _ _)))
        (mul_le_mul (le_max_left _ _) (rvLpNorm_mono_le hrθ_f (le_max_left _ _) hθ_mem le_rfl)
          (rvLpNorm_nonneg _ _ _) (le_trans hcθ_f.le (le_max_left _ _))))

private lemma mlEnsemble_inductive
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat) (hJ : IsMlSampleAllocation β γ J) :
    ∀ n ≤ N,
      (∃ ε_mem > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_mem →
        let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
        (∀ ℓ ≤ L, 0 < J ε ℓ) ∧
        (∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)),
          MemLpGeTwo P' (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j)) ∧
        (∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))),
          MemLpGeTwo P' (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j))) ∧
      (∀ p : ℝ, 2 ≤ p → ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
        (∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)), rvLpNorm P' p (fun ωs ↦
          mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
            mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
          C * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1)) ∧
        (∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))), rvLpNorm P' p (fun ωs ↦
          mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
            mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
          C * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1))) := by
  intro n hn; induction n with
  | zero =>
      refine ⟨?_, fun p hp ↦ ⟨1 / 2, by norm_num, 1, zero_lt_one, fun ε hε0 hε ↦ ?_⟩⟩
      · obtain ⟨ε_J, hε_J, _, _, _, _, hJ_bds⟩ := isMlSampleAllocation_iff.mp hJ
        refine ⟨ε_J, hε_J, fun ε hε0 hε ↦
          ⟨fun ℓ hℓ ↦ (hJ_bds ε hε0 hε ℓ hℓ).1, fun ℓ j ↦ ?_, fun ℓ j ↦ ?_⟩⟩
        · rw [show mlFineParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) 0 ℓ j =
              u₀ ∘ fun ωs ↦ ωs ⟨ℓ, j⟩ from by ext ωs; simp]
          exact hu₀.comp_measurePreserving
            (measurePreserving_mlParticleProj P (mlNumLevels β ε) (J ε) ℓ j)
        · rw [show mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε) 0 ℓ j =
              u₀ ∘ fun ωs ↦ ωs ⟨ℓ.succ, j⟩ from by ext ωs; simp]
          exact hu₀.comp_measurePreserving
            (measurePreserving_mlParticleProj P (mlNumLevels β ε) (J ε) ℓ.succ j)
      · have hrhs : 0 ≤ 1 * ε * (Real.logb 2 ε⁻¹) ^ ((0 : ℤ) - 1) := mul_nonneg
          (mul_nonneg zero_le_one hε0.le)
          (zpow_nonneg (le_trans zero_le_one (one_le_logb_two_inv hε0 hε)) _)
        refine ⟨fun ℓ j ↦ ?_, fun ℓ j ↦ ?_⟩
        · rw [show (fun ωs ↦ mlFineParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε)
                0 ℓ j ωs - mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ (mlNumLevels β ε) (J ε)
                0 ℓ j ωs) = 0 from funext fun _ ↦ by
            rw [Pi.zero_apply, mlFineParticleStep_zero, mlAuxFineParticleStep_apply,
              auxParticleStep_zero, sub_self], rvLpNorm_zero (by linarith)]; exact hrhs
        · rw [show (fun ωs ↦ mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ (mlNumLevels β ε) (J ε)
                0 ℓ j ωs - mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ (mlNumLevels β ε) (J ε)
                0 ℓ j ωs) = 0 from funext fun _ ↦ by
            rw [Pi.zero_apply, mlCoarseParticleStep_zero, mlAuxCoarseParticleStep_apply,
              auxParticleStep_zero, sub_self], rvLpNorm_zero (by linarith)]; exact hrhs
  | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hn
      obtain ⟨ih_mem, ih_u⟩ := ih hk_le; obtain ⟨hΨ_mem, _⟩ := isUpdateLipschitzOn_iff.mp hΨ
      refine ⟨?_, fun p hp ↦ ?_⟩
      · obtain ⟨ε_θ, hε_θ, _, _, h_step_2⟩ :=
          mlEstimator_step hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ hk_le ih_mem ih_u le_rfl
        obtain ⟨ε_mem_k, hε_mem_k, h_mem_k⟩ := ih_mem
        refine ⟨min ε_mem_k ε_θ, lt_min hε_mem_k hε_θ, fun ε hε0 hε ↦ ?_⟩
        obtain ⟨hJ_pos, huF_k, huC_k⟩ := h_mem_k ε hε0 (hε.trans (min_le_left _ _))
        obtain ⟨_, hgF_k, hgC_k, hθ_k, _⟩ := h_step_2 ε hε0 (hε.trans (min_le_right _ _))
        let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
        refine ⟨hJ_pos, fun ℓ j ↦ ?_, fun ℓ j ↦ ?_⟩
        · have hπ := measurePreserving_mlParticleProj P L (J ε) ℓ j
          rw [show mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) (k + 1) ℓ j = _ from
            funext (mlFineParticleStep_succ G_approx thetaHat Ψ u₀ ξ L (J ε) k ℓ j)]
          exact hΨ_mem hn _ P' _ hπ (hGapprox_adm k hk_le ℓ.1) (huF_k ℓ j) (hgF_k ℓ j) hθ_k
            (hasLaw_comp_measurePreserving (hξ k hn) hπ)
        · have hπ := measurePreserving_mlParticleProj P L (J ε) ℓ.succ j
          rw [show mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) (k + 1) ℓ j = _ from
            funext (mlCoarseParticleStep_succ G_approx thetaHat Ψ u₀ ξ L (J ε) k ℓ j)]
          exact hΨ_mem hn _ P' _ hπ (hGapprox_adm k hk_le ℓ.1) (huC_k ℓ j) (hgC_k ℓ j) hθ_k
            (hasLaw_comp_measurePreserving (hξ k hn) hπ)
      · obtain ⟨r_u, hr_u, r_θ, hr_θ, d_u, hd_u, d_θ, hd_θ, C_ψu, hC_ψu, C_ψθ, hC_ψθ, hψ_bd⟩ :=
          mlPsi_step_bound hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hn hp
        obtain ⟨ε_u, hε_u, C_u, hC_u, h_u_k⟩ := ih_u r_u hr_u
        obtain ⟨ε_θ, hε_θ, C_θ, hC_θ, h_θ_k⟩ :=
          mlEstimator_step hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ hk_le ih_mem ih_u hr_θ
        obtain ⟨ε_mem_k, hε_mem_k, h_mem_k⟩ := ih_mem
        obtain ⟨ε_bu, hε_bu, h_bu_ε⟩ := exists_eps_mul_logb_pow_le k hC_u hd_u
        obtain ⟨ε_bθ, hε_bθ, h_bθ_ε⟩ := exists_eps_mul_logb_pow_le k hC_θ hd_θ
        let C : ℝ := C_ψu * C_u + C_ψθ * C_θ
        refine ⟨min (min (1 / 2) ε_mem_k) (min (min ε_u ε_θ) (min ε_bu ε_bθ)),
          lt_min (lt_min (by norm_num) hε_mem_k)
            (lt_min (lt_min hε_u hε_θ) (lt_min hε_bu hε_bθ)), C, by positivity, fun ε hε0 hε ↦ ?_⟩
        obtain ⟨_, huF_mem, huC_mem⟩ :=
          h_mem_k ε hε0 (hε.trans ((min_le_left _ _).trans (min_le_right _ _)))
        obtain ⟨huF_bd, huC_bd⟩ := h_u_k ε hε0
          (hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        obtain ⟨_, hgF_mem, hgC_mem, hθ_mem, hθ_bd⟩ := h_θ_k ε hε0
          (hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        have hzpow_le : (Real.logb 2 ε⁻¹) ^ ((k : ℤ) - 1) ≤ (Real.logb 2 ε⁻¹) ^ k := by
          rw [← zpow_natCast]
          exact zpow_le_zpow_right₀ (one_le_logb_two_inv hε0
            (hε.trans ((min_le_left _ _).trans (min_le_left _ _)))) (by omega)
        let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
        let uF := mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) k
        let uC := mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) k
        let θML := mlThetaHatStep G_approx thetaHat k L (J ε) uF uC
        have h_comb : ∀ (m : ℕ) (π : _ → Ω) (uEns : _ → EuclideanSpace ℝ (Fin du)),
            MeasurePreserving π P' P → MemLpGeTwo P' uEns →
            MemLpGeTwo P' (evalModel (G_approx k m) π uEns) →
            rvLpNorm P' r_u
                (fun ωs ↦ uEns ωs - auxParticleStep G G_approx Θ Ψ u₀ ξ m k (π ωs)) ≤
              C_u * ε * (Real.logb 2 ε⁻¹) ^ ((k : ℤ) - 1) →
            rvLpNorm P' p (fun ωs ↦
              Ψ k (uEns ωs) (evalModel (G_approx k m) π uEns ωs) (θML ωs) (ξ k (π ωs)) -
              auxParticleStep G G_approx Θ Ψ u₀ ξ m (k + 1) (π ωs)) ≤
              C * ε * (Real.logb 2 ε⁻¹) ^ (((k + 1 : ℕ) : ℤ) - 1) := by
          intro m π uEns hπ huE hgE hbd
          have hu_j : rvLpNorm P' r_u (uEns - auxParticleStep G G_approx Θ Ψ u₀ ξ m k ∘ π) ≤
              C_u * ε * (Real.logb 2 ε⁻¹) ^ k :=
            hbd.trans (mul_le_mul_of_nonneg_left hzpow_le (mul_nonneg hC_u.le hε0.le))
          have hstep := hψ_bd _ P' π hπ m huE hgE hθ_mem (hu_j.trans (h_bu_ε ε hε0
            (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
            (hθ_bd.trans (h_bθ_ε ε hε0 (hε.trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
          rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, zpow_natCast]
          exact hstep.trans ((add_le_add (mul_le_mul_of_nonneg_left hu_j hC_ψu.le)
            (mul_le_mul_of_nonneg_left hθ_bd hC_ψθ.le)).trans_eq (by dsimp only [C]; ring))
        refine ⟨fun ℓ j ↦ ?_, fun ℓ j ↦ ?_⟩
        · simpa only [mlFineParticleStep_succ, mlAuxFineParticleStep_apply] using
            h_comb ℓ.1 (fun ωs ↦ ωs ⟨ℓ, j⟩) (uF ℓ j)
              (measurePreserving_mlParticleProj P L (J ε) ℓ j) (huF_mem ℓ j) (hgF_mem ℓ j)
              (by simpa only [mlAuxFineParticleStep_apply] using huF_bd ℓ j)
        · simpa only [mlCoarseParticleStep_succ, mlAuxCoarseParticleStep_apply] using
            h_comb ℓ.1 (fun ωs ↦ ωs ⟨ℓ.succ, j⟩) (uC ℓ j)
              (measurePreserving_mlParticleProj P L (J ε) ℓ.succ j) (huC_mem ℓ j) (hgC_mem ℓ j)
              (by simpa only [mlAuxCoarseParticleStep_apply] using huC_bd ℓ j)

end SharedHyps

end PrivateDouble

section MultilevelStepPublicRates

variable {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
  [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag] {P : Measure Ω} [IsProbabilityMeasure P]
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
  {J : ℝ → ℕ → ℕ}
  (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
  (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
  (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
  (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
  (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
    (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
  (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)

include hG hG_adm hGapprox_adm hΨ hSθ hΘ

/-- Step-indexed version of `mlEnsemble_memLpGeTwo`. -/
theorem mlEnsembleStep_memLpGeTwo (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      (∀ ℓ ≤ L, 0 < J ε ℓ) ∧
      (∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)),
        MemLpGeTwo P' (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j)) ∧
      (∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))),
        MemLpGeTwo P' (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j)) :=
  (mlEnsemble_inductive hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ n hn).1

/-- Step-indexed version of `mlFineParticle_sub_aux_le`. -/
theorem mlFineParticleStep_sub_aux_le (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      ∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)),
        rvLpNorm P' p (fun ωs ↦
          mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
            mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
          C * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1) :=
  let ⟨ε₀, hε₀, C, hC, H⟩ :=
    (mlEnsemble_inductive hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ n hn).2 p hp
  ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ (H ε hε0 hε).1⟩

/-- Step-indexed version of `mlCoarseParticle_sub_aux_le`. -/
theorem mlCoarseParticleStep_sub_aux_le (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      ∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))),
        rvLpNorm P' p (fun ωs ↦
          mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
            mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
          C * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1) :=
  let ⟨ε₀, hε₀, C, hC, H⟩ :=
    (mlEnsemble_inductive hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ n hn).2 p hp
  ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ (H ε hε0 hε).2⟩

/-- Step-indexed version of `mlThetaHat_sub_meanField_le`. -/
theorem mlThetaHatStep_sub_meanFieldStep_le (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uF := mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uC := mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      rvLpNorm (mlEnsembleMeasure P L (J ε)) p
        (fun ωs ↦ mlThetaHatStep G_approx thetaHat n L (J ε) uF uC ωs -
          Θ uBar (evalModel (G n) id uBar)) ≤ C * ε * (Real.logb 2 ε⁻¹) ^ n := by
  obtain ⟨ih_mem, ih_u⟩ := mlEnsemble_inductive hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ n hn
  obtain ⟨ε₀, hε₀, C, hC, hstep⟩ :=
    mlEstimator_step hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ hn ih_mem ih_u hp
  exact ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ (hstep ε hε0 hε).2.2.2.2⟩

/-- Step-indexed version of `mlThetaHatDag_sub_meanField_le`. -/
theorem mlThetaHatDagStep_sub_meanFieldStep_le
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uF := mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uC := mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      rvLpNorm (mlEnsembleMeasure P L (J ε)) p
        (fun ωs ↦ mlThetaHatStep G_approx thetaHatDag n L (J ε) uF uC ωs -
          Θdag uBar (evalModel (G n) id uBar)) ≤ C * ε * (Real.logb 2 ε⁻¹) ^ n := by
  obtain ⟨ih_mem, ih_u⟩ := mlEnsemble_inductive hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘ hJ n hn
  obtain ⟨ε₀, hε₀, C, hC, hstep⟩ :=
    mlEstimator_step hG hGapprox_adm hΨ hu₀ hξ hG_adm hSθ hΘdag hJ hn ih_mem ih_u hp
  exact ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ (hstep ε hε0 hε).2.2.2.2⟩

/-- Step-indexed version of `mlEnsembleQoI_error_asymptoticLe`. -/
theorem mlEnsembleQoIStep_error_asymptoticLe
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {p : ℝ} (hp : 2 ≤ p) :
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (J ε)) p
        (fun ωs ↦ mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (J ε) N ωs - meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
      (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N) := by
  obtain ⟨ε₀, hε₀, C, hC, hbound⟩ := mlThetaHatDagStep_sub_meanFieldStep_le
    hG hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag hu₀ hξ hJ (le_refl N) hp
  refine asymptoticLe_iff.mpr ⟨ε₀, hε₀, C, hC, fun ε hε0 hε ↦ ?_⟩
  simpa only [mlEnsembleQoIStep_apply, meanFieldQoIStep_def, mul_assoc] using hbound ε hε0 hε

/-- Step-indexed version of `mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`. -/
theorem mlEnsembleQoIStep_error_asymptoticLe_rpow_one_sub
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (J ε)) p
        (fun ωs ↦ mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (J ε) N ωs - meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
      (fun ε ↦ ε ^ (1 - δ)) :=
  asymptoticLe_trans
    (mlEnsembleQoIStep_error_asymptoticLe hG hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag hu₀ hξ hJ hp)
    (asymptoticLe_mul_logb_pow_rpow_one_sub N hδ)

end MultilevelStepPublicRates

section MultilevelPublicRates

variable {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
  [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag] {P : Measure Ω} [IsProbabilityMeasure P]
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
  {J : ℝ → ℕ → ℕ}
  (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
  (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
  (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
  (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
    (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
  (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)

include hG hG_adm hGapprox_adm hΨ hSθ hΘ

/-- For every time step `n ≤ N`, there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀`, all active
sample counts `J ε ℓ` (`ℓ ≤ mlNumLevels β ε`) are positive and every fine and coarse multilevel
ensemble particle belongs to `MemLpGeTwo (mlEnsembleMeasure P (mlNumLevels β ε) (J ε))`. -/
theorem mlEnsemble_memLpGeTwo (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      (∀ ℓ ≤ L, 0 < J ε ℓ) ∧
      (∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)),
        MemLpGeTwo P' (mlFineParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j)) ∧
      (∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))),
        MemLpGeTwo P' (mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j)) :=
  mlEnsembleStep_memLpGeTwo (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm) (fun _ _ ↦ hGapprox_adm)
    hΨ hSθ hΘ hu₀ hξ hJ hn

/-- Fine multilevel particle convergence rate: for
`n ≤ N` and `p ≥ 2`, there exist `ε₀ > 0` and `C > 0` such that for all `0 < ε ≤ ε₀`, the `L^p`
distance `rvLpNorm P' p (mlFineParticle ... - mlAuxFineParticle ...)` is bounded by
`C * ε * (log₂ ε⁻¹) ^ ((n : ℤ) - 1)`. -/
theorem mlFineParticle_sub_aux_le (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      ∀ (ℓ : Fin (L + 1)) (j : Fin (J ε ℓ)),
        rvLpNorm P' p (fun ωs ↦
          mlFineParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
            mlAuxFineParticle G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
          C * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1) := by
  have h := mlFineParticleStep_sub_aux_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hu₀ hξ hJ hn hp
  simp only [mlAuxFineParticle_apply, mlAuxFineParticleStep_apply] at h ⊢
  exact h

/-- Coarse multilevel particle convergence rate: for
`n ≤ N` and `p ≥ 2`, there exist `ε₀ > 0` and `C > 0` such that for all `0 < ε ≤ ε₀`, the `L^p`
distance `rvLpNorm P' p (mlCoarseParticle ... - mlAuxCoarseParticle ...)` is bounded by
`C * ε * (log₂ ε⁻¹) ^ ((n : ℤ) - 1)`. -/
theorem mlCoarseParticle_sub_aux_le (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε; let P' := mlEnsembleMeasure P L (J ε)
      ∀ (ℓ : Fin L) (j : Fin (J ε (ℓ.1 + 1))),
        rvLpNorm P' p (fun ωs ↦
          mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n ℓ j ωs -
            mlAuxCoarseParticle G G_approx Θ Ψ u₀ ξ L (J ε) n ℓ j ωs) ≤
          C * ε * (Real.logb 2 ε⁻¹) ^ ((n : ℤ) - 1) := by
  have h := mlCoarseParticleStep_sub_aux_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hu₀ hξ hJ hn hp
  simp only [mlAuxCoarseParticle_apply, mlAuxCoarseParticleStep_apply] at h ⊢
  exact h

/-- Multilevel interaction-statistic convergence rate: for `n ≤ N` and `p ≥ 2`,
`rvLpNorm P' p (mlThetaHat ... - Θ uBar (evalModel G id uBar)) ≤ C * ε * (Real.logb 2 ε⁻¹) ^ n`.
-/
theorem mlThetaHat_sub_meanField_le (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uF := mlFineParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uC := mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticle G Θ Ψ u₀ ξ n
      rvLpNorm (mlEnsembleMeasure P L (J ε)) p
        (fun ωs ↦ mlThetaHat G_approx thetaHat L (J ε) uF uC ωs -
          Θ uBar (evalModel G id uBar)) ≤ C * ε * (Real.logb 2 ε⁻¹) ^ n :=
  mlThetaHatStep_sub_meanFieldStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm) (fun _ _ ↦ hGapprox_adm)
    hΨ hSθ hΘ hu₀ hξ hJ hn hp

/-- Multilevel quantity-of-interest statistic convergence rate: for `n ≤ N` and `p ≥ 2`,
`rvLpNorm P' p (mlThetaHat ... thetaHatDag ... - Θdag uBar (evalModel G id uBar)) ≤
C * ε * (Real.logb 2 ε⁻¹) ^ n`. -/
theorem mlThetaHatDag_sub_meanField_le
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uF := mlFineParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uC := mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L (J ε) n
      let uBar := meanFieldParticle G Θ Ψ u₀ ξ n
      rvLpNorm (mlEnsembleMeasure P L (J ε)) p
        (fun ωs ↦ mlThetaHat G_approx thetaHatDag L (J ε) uF uC ωs -
          Θdag uBar (evalModel G id uBar)) ≤ C * ε * (Real.logb 2 ε⁻¹) ^ n :=
  mlThetaHatDagStep_sub_meanFieldStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hJ hn hp

/-! ### 2. Theorem 1 Error Rate and Remark 3 -/

/-- **Theorem 1 Error Rate**: for every
`p ≥ 2`, the terminal multilevel QoI estimator `mlEnsembleQoI` converges in `L^p` at rate
`ε * (Real.logb 2 ε⁻¹) ^ N`. -/
theorem mlEnsembleQoI_error_asymptoticLe
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {p : ℝ} (hp : 2 ≤ p) :
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (J ε)) p
        (fun ωs ↦ mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (J ε) N ωs - meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
      (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N) :=
  mlEnsembleQoIStep_error_asymptoticLe (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hJ hp

/-- **Remark 3**: for every `p ≥ 2` and `δ > 0`, the multilevel
QoI estimator error satisfies `rvLpNorm ... ≲ ε ^ (1 - δ)`. -/
theorem mlEnsembleQoI_error_asymptoticLe_rpow_one_sub
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hJ : IsMlSampleAllocation β γ J) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (J ε)) p
        (fun ωs ↦ mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (J ε) N ωs - meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
      (fun ε ↦ ε ^ (1 - δ)) :=
  mlEnsembleQoIStep_error_asymptoticLe_rpow_one_sub (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hJ hp hδ

end MultilevelPublicRates

end Papers.arxiv_2405_10146
