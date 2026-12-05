module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.WellPosedness
public import Papers.arxiv_2412_12457.ConservationProofs

/-!
# Low-Regularity Conservation Laws and Full-Range `\eqref{CQ4}` Counterexample

This module extends the smooth ($s > N/2 + 3$) conservation laws of `ConservationProofs` to all
`IsBOSolution`s at the full local well-posedness threshold $N \ge 2$, $s > N/2 + 1$ (`L1980–2006`),
and closes the `\eqref{CQ4}` counterexample for every $s > 2$:

1. Smooth `H^{s+3}_{qp}` lifting of `QPSobolev.dataReg δ u₀` solutions on the fixed time horizon
   `uniformExistTime N s α ‖u₀‖` (`exists_smooth_approx_boSol`) and stepping conservation
   `eq_of_local_eq`.
2. Unconditional energy conservation `\eqref{CQ3}` for all `s > N/2 + 1`, `2 ≤ N`:
   `cqEnergy_conserved`, `hasAveragedIntegral_cqEnergy_of_isBOSolution_gt`, and
   `averagedIntegral_cqEnergy_conserved`.
3. Repaired $H^1$ conservation (`L2006`) for all `s > N/2 + 1`, `2 ≤ N`, `IsNonresonant α`:
   `cqH1Repaired_conserved`, `hasAveragedIntegral_cqH1Repaired_of_isBOSolution_gt`, and
   `averagedIntegral_cqH1Repaired_conserved`.
4. Full-range counterexample `exists_isBOSolution_cqH1Stated_not_conserved` refuting the stated
   `-3/2 u_x^2` coefficient in `\eqref{CQ4}` for every $s > 2$ ($N = 2$, `sqrtTwoFreq`,
   `sinThreeModeWitness s`).

## Source correspondence

Formalizes Section 5 (`L1980–2006`) energy (`\eqref{CQ3}`) and repaired $H^1$ conservation at the
full local well-posedness regularity $s > N/2 + 1$, together with the full-range counterexample to
`\eqref{CQ4}` (`L1997–2005`), of Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16).
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Real Topology

noncomputable section

namespace Papers.arxiv_2412_12457

section SteppingHelpers

private lemma dataReg_dataRegLift_eq {N : ℕ} {s j δ δ' : ℝ} (hj : 0 ≤ j) (hδ : δ ≤ δ')
    (u₀ : QPSobolev N s) :
    QPSobolev.dataReg δ' (QPSobolev.dataRegLift δ hj u₀) = QPSobolev.dataRegLift δ hj u₀ := by
  ext k
  simp only [QPSobolev.dataReg_coeff, QPSobolev.dataRegLift_coeff]
  split_ifs <;> first | rfl | (exfalso; linarith)

private lemma dataReg_dataReg_eq {N : ℕ} {s δ δ' : ℝ} (hδ : δ ≤ δ') (u₀ : QPSobolev N s) :
    QPSobolev.dataReg δ' (QPSobolev.dataReg δ u₀) = QPSobolev.dataReg δ u₀ := by
  ext k
  simp only [QPSobolev.dataReg_coeff]
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- Generic finite-step propagation of an invariant `F (u t)` along `[0, T]` from uniform local
step preservation of size `τ₀ > 0`. -/
private lemma eq_of_local_eq {E : Type*} (F : E → ℝ) (u : ℝ → E) {T τ₀ : ℝ}
    (hτ₀ : 0 < τ₀)
    (hloc : ∀ t₀ ∈ Icc 0 T, ∀ τ ∈ Icc 0 (min (T - t₀) τ₀), F (u (t₀ + τ)) = F (u t₀)) :
    ∀ t ∈ Icc 0 T, F (u t) = F (u 0) := by
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc 0 T, t ≤ (k : ℝ) * τ₀ → F (u t) = F (u 0) := by
    intro k
    induction k with
    | zero =>
        intro t ht hle
        have ht0 : t = 0 := le_antisymm (by simpa using hle) ht.1
        rw [ht0]
    | succ k ih =>
        intro t ht hle
        by_cases hprev : t ≤ (k : ℝ) * τ₀
        · exact ih t ht hprev
        · push Not at hprev
          let t₀ : ℝ := (k : ℝ) * τ₀
          have ht₀_mem : t₀ ∈ Icc 0 T :=
            ⟨mul_nonneg (Nat.cast_nonneg k) hτ₀.le, hprev.le.trans ht.2⟩
          have hτ_mem : t - t₀ ∈ Icc 0 (min (T - t₀) τ₀) := by
            refine ⟨sub_nonneg.mpr hprev.le, le_min (sub_le_sub_right ht.2 t₀) ?_⟩
            have hcast : ((k + 1 : ℕ) : ℝ) * τ₀ = t₀ + τ₀ := by push_cast; ring
            linarith
          have heq := hloc t₀ ht₀_mem (t - t₀) hτ_mem
          rw [add_sub_cancel] at heq
          exact heq.trans (ih t₀ ht₀_mem le_rfl)
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (t / τ₀)
  exact hstep k t ht ((div_lt_iff₀ hτ₀).mp hk).le

/-- Lifting `boApprox` for truncated data `dataReg δ u₀` to `H^{s + 3}_{qp}` (`n → ∞`), yielding a
uniformly bounded smooth curve `w : ℝ → QPSobolev N (s + 3)` on `[0, uniformExistTime N s α ‖u₀‖]`
whose `H^s_{qp}` projection is `boSol hs α (dataReg δ u₀)`. -/
private lemma exists_smooth_approx_boSol {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u₀ : QPSobolev N s) {δ : ℝ} (hδ : 1 ≤ δ) :
    ∃ M ≥ 0, ∃ w : ℝ → QPSobolev N (s + 3),
      w 0 = QPSobolev.dataRegLift δ (by norm_num : (0 : ℝ) ≤ 3) u₀ ∧
      (∀ t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖), ‖w t‖ ≤ M) ∧
      (∀ t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖),
        QPSobolev.castLE (by linarith : s ≤ s + 3) (w t) =
          boSol hs α (QPSobolev.dataReg δ u₀) t) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs2 : 2 < s := by linarith
  let T : ℝ := uniformExistTime N s α ‖u₀‖
  have hT_pos : 0 < T := uniformExistTime_pos N s α ‖u₀‖
  have hT_le : T ≤ uniformExistTime N s α ‖QPSobolev.dataReg δ u₀‖ :=
    uniformExistTime_anti N s α (QPSobolev.norm_dataReg_le δ u₀)
  let B : ℝ := uniformHsBound s * ‖u₀‖
  have hB_nn : 0 ≤ B := mul_nonneg (uniformHsBound_pos s).le (norm_nonneg u₀)
  let s' : ℝ := s + 3
  have hs' : (N : ℝ) / 2 + 1 < s' := by dsimp only [s']; linarith
  let v₀ : QPSobolev N s' := QPSobolev.dataRegLift δ (by norm_num : (0 : ℝ) ≤ 3) u₀
  let ε : ℝ := defaultEps s
  have hε_eq : ε = 5 / 6 * ((s - 2) / s) := defaultEps_def s
  have hs2s : 0 < (s - 2) / s := by positivity
  have hε_high : ε < (s - 2) / s := by rw [hε_eq]; nlinarith
  let n : ℕ → ℝ := fun k ↦ nRegParam s ε (δ + k)
  have hn_ge1 : ∀ k : ℕ, 1 ≤ n k := fun k ↦
    one_le_nRegParam hε_high (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hn_mono : Monotone n := fun k₁ k₂ hk ↦
    nRegParam_mono hε_high (by linarith [Nat.cast_nonneg (α := ℝ) k₁])
      (add_le_add le_rfl (Nat.cast_le.mpr hk))
  have hlifted : ∀ k : ℕ, ∃ v : ℝ → QPSobolev N s',
      IsRegBOSolution (by linarith : (N : ℝ) / 2 < s') α (n k) v₀ T v ∧
      (∀ t ∈ Icc 0 T, QPSobolev.castLE (by linarith : s ≤ s') (v t) =
        boApprox hs α (QPSobolev.dataReg δ u₀) (δ + k) t) ∧
      ∀ t ∈ Icc 0 T, ‖v t‖ ≤ refinedBoundConst N s 3 α B T * δ ^ (3 : ℝ) * ‖u₀‖ := by
    intro k
    have happrox := (isRegBOSolution_boApprox hs α (QPSobolev.dataReg δ u₀) (δ + k)).mono hT_le
    rw [dataReg_dataReg_eq (by linarith [Nat.cast_nonneg (α := ℝ) k]) u₀] at happrox
    have hbdd : ∀ t ∈ Icc 0 T, ‖boApprox hs α (QPSobolev.dataReg δ u₀) (δ + k) t‖ ≤ B :=
      fun t ht ↦ (norm_boApprox_le hs α (QPSobolev.dataReg δ u₀) (δ + k)
        ⟨ht.1, ht.2.trans hT_le⟩).trans
        (mul_le_mul_of_nonneg_left (QPSobolev.norm_dataReg_le δ u₀) (uniformHsBound_pos s).le)
    exact exists_isRegBOSolution_lift_of_bound hs (by norm_num : (0 : ℝ) ≤ 3) α (n k) hδ u₀
      hT_pos.le happrox hbdd
  choose v hv_sol hv_cast hv_bd using hlifted
  let M : ℝ := max (refinedBoundConst N s 3 α B T * δ ^ (3 : ℝ) * ‖u₀‖) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hv_M : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖v k t‖ ≤ M := fun k t ht ↦
    (hv_bd k t ht).trans (le_max_left _ _)
  let ε' : ℝ := defaultEps s'
  have hε'_eq : ε' = 5 / 6 * ((s' - 2) / s') := defaultEps_def s'
  have hs'2 : 2 < s' := by dsimp only [s']; linarith
  have hs'2s' : 0 < (s' - 2) / s' := by positivity
  have hε'_low : 2 / 3 * ((s' - 2) / s') < ε' := by rw [hε'_eq]; nlinarith
  have hε'_high : ε' < (s' - 2) / s' := by rw [hε'_eq]; nlinarith
  let p' : ℝ := (s' - 2) / s' - ε'
  have hp'_pos : 0 < p' := sub_pos.mpr hε'_high
  let rate' : ℝ := min ε' (3 * ε' - 2 * ((s' - 2) / s'))
  have hrate'_pos : 0 < rate' := lt_min (by linarith) (by linarith)
  let p : ℝ := (s - 2) / s - ε
  have hp_pos : 0 < p := sub_pos.mpr hε_high
  have htend_n : Tendsto n atTop atTop := by
    have heq : n = fun k : ℕ ↦ (δ + (k : ℝ)) ^ p⁻¹ := funext fun k ↦ nRegParam_def s ε (δ + k)
    rw [heq]
    exact (tendsto_rpow_atTop (inv_pos.mpr hp_pos)).comp
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  have htend_np' : Tendsto (fun k : ℕ ↦ (n k) ^ p') atTop atTop :=
    (tendsto_rpow_atTop hp'_pos).comp htend_n
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend_np'.eventually_ge_atTop δ)
  let C_hs : ℝ := hsCauchyConst N s' α M T ‖v₀‖
  have hC_pos : 0 < C_hs := hsCauchyConst_pos hM_nn hT_pos.le (norm_nonneg v₀)
  have htend_err : Tendsto (fun k : ℕ ↦ C_hs * (n k) ^ (-rate')) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hrate'_pos).comp htend_n)
  have hbound_pair : ∀ {k₁ k₂ : ℕ}, K₀ ≤ k₁ → k₁ ≤ k₂ → ∀ t ∈ Icc 0 T,
      ‖v k₁ t - v k₂ t‖ ≤ C_hs * (n k₁) ^ (-rate') := fun {k₁ k₂} hk₁ hle t ht ↦ by
    have hsol1 : IsRegBOSolution (by linarith : (N : ℝ) / 2 < s') α (n k₁)
        (QPSobolev.dataReg δ v₀) T (v k₁) := by
      rw [dataReg_dataRegLift_eq (by norm_num : (0 : ℝ) ≤ 3) le_rfl u₀]
      exact hv_sol k₁
    have hsol2 : IsRegBOSolution (by linarith : (N : ℝ) / 2 < s') α (n k₂)
        (QPSobolev.dataReg δ v₀) T (v k₂) := by
      rw [dataReg_dataRegLift_eq (by norm_num : (0 : ℝ) ≤ 3) le_rfl u₀]
      exact hv_sol k₂
    have hbd := norm_sub_regBOSolution_dataReg_le hN hs' α (hn_ge1 k₁) (hn_mono hle) hδ le_rfl
      hε'_low hε'_high (hK₀ k₁ hk₁) v₀ hsol1 hsol2 (fun τ hτ ↦ ⟨hv_M k₁ τ hτ, hv_M k₂ τ hτ⟩)
      t ht
    have hzero : QPSobolev.dataReg δ v₀ - v₀ = 0 := by
      rw [dataReg_dataRegLift_eq (by norm_num : (0 : ℝ) ≤ 3) le_rfl u₀, sub_self]
    rw [hzero, norm_zero, Real.zero_rpow (by positivity : (1 / s') ≠ 0),
      add_zero, add_zero, add_zero, add_zero] at hbd
    exact hbd
  have hwcauchy : ∀ t ∈ Icc 0 T, CauchySeq (fun k : ℕ ↦ v k t) := fun t ht ↦ by
    refine Metric.cauchySeq_iff.mpr fun η hη ↦ ?_
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htend_err) η hη
    refine ⟨max K₀ K₁, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    rw [dist_eq_norm]
    have hlt_min : C_hs * (n (min k₁ k₂)) ^ (-rate') < η := by
      have hk := hK₁ (min k₁ k₂) (le_min ((le_max_right K₀ K₁).trans hk₁)
        ((le_max_right K₀ K₁).trans hk₂))
      have hnn : 0 ≤ C_hs * (n (min k₁ k₂)) ^ (-rate') :=
        mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith [hn_ge1 (min k₁ k₂)]) _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
    rcases le_total k₁ k₂ with hle | hle
    · rw [min_eq_left hle] at hlt_min
      exact (hbound_pair ((le_max_left K₀ K₁).trans hk₁) hle t ht).trans_lt hlt_min
    · rw [min_eq_right hle] at hlt_min
      rw [norm_sub_rev]
      exact (hbound_pair ((le_max_left K₀ K₁).trans hk₂) hle t ht).trans_lt hlt_min
  let w : ℝ → QPSobolev N s' := fun t ↦ limUnder atTop (fun k : ℕ ↦ v k t)
  have hw_tend : ∀ t ∈ Icc 0 T, Tendsto (fun k : ℕ ↦ v k t) atTop (𝓝 (w t)) := fun t ht ↦
    (hwcauchy t ht).tendsto_limUnder
  refine ⟨M, hM_nn, w, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hv0 : Tendsto (fun k : ℕ ↦ v k 0) atTop (𝓝 v₀) := by
      simpa only [fun k ↦ (hv_sol k).init] using tendsto_const_nhds
    exact tendsto_nhds_unique (hw_tend 0 ⟨le_rfl, hT_pos.le⟩) hv0
  · exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hw_tend t ht))
      (Eventually.of_forall fun k ↦ hv_M k t ht)
  · have htend1 : Tendsto (fun k : ℕ ↦ QPSobolev.castLE (by linarith : s ≤ s') (v k t))
        atTop (𝓝 (QPSobolev.castLE (by linarith : s ≤ s') (w t))) :=
      (QPSobolev.castLE (N := N) (by linarith : s ≤ s')).continuous.continuousAt.tendsto.comp
        (hw_tend t ht)
    have htend2 : Tendsto (fun k : ℕ ↦ QPSobolev.castLE (by linarith : s ≤ s') (v k t))
        atTop (𝓝 (boSol hs α (QPSobolev.dataReg δ u₀) t)) := by
      have heq : (fun k : ℕ ↦ QPSobolev.castLE (by linarith : s ≤ s') (v k t)) =
          fun k : ℕ ↦ boApprox hs α (QPSobolev.dataReg δ u₀) (δ + k) t :=
        funext fun k ↦ hv_cast k t ht
      rw [heq]
      have htend_base := tendsto_boSol_atTop hN hs α (QPSobolev.dataReg δ u₀)
        ⟨ht.1, ht.2.trans hT_le⟩
      exact htend_base.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    exact tendsto_nhds_unique htend1 htend2

end SteppingHelpers

/-! ### Section 5 (`L1980–2006`): Energy Conservation `\eqref{CQ3}` for All $s > N/2 + 1$ -/

section EnergyConservation

private lemma cqEnergy_boSol_dataReg_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u₀ : QPSobolev N s) {δ : ℝ} (hδ : 1 ≤ δ)
    {t : ℝ} (ht : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖)) :
    cqEnergy hs α (boSol hs α (QPSobolev.dataReg δ u₀) t) =
      cqEnergy hs α (QPSobolev.dataReg δ u₀) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs3 : (N : ℝ) / 2 + 3 < s + 3 := by linarith
  have hs' : (N : ℝ) / 2 + 1 < s + 3 := by linarith
  obtain ⟨M, _, w, hw0, hw_bd, hw_cast⟩ := exists_smooth_approx_boSol hN hs α u₀ hδ
  let τ_δ : ℝ := uniformExistTime N (s + 3) α M
  have hτ_pos : 0 < τ_δ := uniformExistTime_pos N (s + 3) α M
  let T : ℝ := uniformExistTime N s α ‖u₀‖
  have hT_le : T ≤ uniformExistTime N s α ‖QPSobolev.dataReg δ u₀‖ :=
    uniformExistTime_anti N s α (QPSobolev.norm_dataReg_le δ u₀)
  have hloc : ∀ t₀ ∈ Icc 0 T, ∀ τ ∈ Icc 0 (min (T - t₀) τ_δ),
      cqEnergy hs' α (w (t₀ + τ)) = cqEnergy hs' α (w t₀) := fun t₀ ht₀ τ hτ ↦ by
    let z : ℝ → QPSobolev N (s + 3) := boSol hs' α (w t₀)
    have hτ_z : min (T - t₀) τ_δ ≤ uniformExistTime N (s + 3) α ‖w t₀‖ :=
      (min_le_right _ _).trans (uniformExistTime_anti N (s + 3) α (hw_bd t₀ ht₀))
    have hz_sol : IsBOSolution hs' α (w t₀) (min (T - t₀) τ_δ) z :=
      (isBOSolution_boSol hN hs' α (w t₀)).mono hτ_z
    have hz_cast : IsBOSolution hs α (QPSobolev.castLE (by linarith : s ≤ s + 3) (w t₀))
        (min (T - t₀) τ_δ) (fun r ↦ QPSobolev.castLE (by linarith : s ≤ s + 3) (z r)) :=
      hz_sol.castLE hs (by linarith : s ≤ s + 3)
    have hbo_shift : IsBOSolution hs α (boSol hs α (QPSobolev.dataReg δ u₀) t₀)
        (min (T - t₀) τ_δ) (fun r ↦ boSol hs α (QPSobolev.dataReg δ u₀) (t₀ + r)) :=
      ((isBOSolution_boSol hN hs α (QPSobolev.dataReg δ u₀)).mono hT_le).timeShift ht₀ |>.mono
        (min_le_left _ _)
    rw [← hw_cast t₀ ht₀] at hbo_shift
    have heq_cast := eqOn_of_isBOSolution hN hz_cast hbo_shift hτ
    have ht_mem : t₀ + τ ∈ Icc 0 T :=
      ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2, min_le_left (T - t₀) τ_δ]⟩
    rw [← hw_cast (t₀ + τ) ht_mem] at heq_cast
    have hzw : z τ = w (t₀ + τ) := QPSobolev.castLE_injective (by linarith : s ≤ s + 3) heq_cast
    rw [← hzw]
    exact cqEnergy_conserved_smooth hs3 hz_sol τ hτ
  have hcons_w := eq_of_local_eq (cqEnergy hs' α) w hτ_pos hloc t ht
  rw [← hw_cast t ht, cqEnergy_castLE hs hs' (by linarith : s ≤ s + 3) α (w t), hcons_w, hw0,
    ← cqEnergy_castLE hs hs' (by linarith : s ≤ s + 3) α,
    QPSobolev.castLE_dataRegLift δ (by norm_num : (0 : ℝ) ≤ 3) u₀]

private lemma cqEnergy_boSol_conserved_of_lt {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u₀ : QPSobolev N s) {R : ℝ} (hR : ‖u₀‖ < R)
    {t : ℝ} (ht : t ∈ Icc 0 (uniformExistTime N s α R)) :
    cqEnergy hs α (boSol hs α u₀ t) = cqEnergy hs α u₀ := by
  let T : ℝ := uniformExistTime N s α R
  have hT_u₀ : T ≤ uniformExistTime N s α ‖u₀‖ := uniformExistTime_anti N s α hR.le
  have ht_u₀ : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖) := ⟨ht.1, ht.2.trans hT_u₀⟩
  have hpoint : ∀ᶠ δ : ℝ in atTop,
      cqEnergy hs α (boSol hs α (QPSobolev.dataReg δ u₀) t) =
        cqEnergy hs α (QPSobolev.dataReg δ u₀) :=
    eventually_ge_atTop (1 : ℝ) |>.mono fun δ hδ ↦
      cqEnergy_boSol_dataReg_conserved hN hs α u₀ hδ ht_u₀
  have htend_rhs : Tendsto (fun δ : ℝ ↦ cqEnergy hs α (QPSobolev.dataReg δ u₀)) atTop
      (𝓝 (cqEnergy hs α u₀)) :=
    (continuous_cqEnergy hs α).continuousAt.tendsto.comp (QPSobolev.tendsto_dataReg_self u₀)
  have htend_sol : Tendsto (fun δ : ℝ ↦ boSol hs α (QPSobolev.dataReg δ u₀) t) atTop
      (𝓝 (boSol hs α u₀ t)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨r, hr, hdep⟩ := continuous_dependence_boSol hN hs α u₀ hR hε
    obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp (QPSobolev.tendsto_dataReg_self u₀)) r hr
    refine ⟨D, fun δ hδ ↦ ?_⟩
    rw [dist_eq_norm]
    exact hdep (QPSobolev.dataReg δ u₀) (by simpa [dist_eq_norm] using hD δ hδ) t ht
  have htend_lhs : Tendsto (fun δ : ℝ ↦ cqEnergy hs α (boSol hs α (QPSobolev.dataReg δ u₀) t))
      atTop (𝓝 (cqEnergy hs α (boSol hs α u₀ t))) :=
    (continuous_cqEnergy hs α).continuousAt.tendsto.comp htend_sol
  exact tendsto_nhds_unique_of_eventuallyEq htend_lhs htend_rhs hpoint

/-- Conservation of energy `\eqref{CQ3}` for every `IsBOSolution` at the full local well-posedness
threshold $N \ge 2$, $s > N/2 + 1$ (`L1980–2006`). -/
theorem cqEnergy_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    cqEnergy hs α (u t) = cqEnergy hs α u₀ := by
  obtain ⟨B₀, hB₀⟩ := hu.bddAbove
  let B : ℝ := max B₀ 0
  have hB : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ B := fun τ hτ ↦ (hB₀ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  let τ₀ : ℝ := uniformExistTime N s α (B + 1)
  have hτ₀ : 0 < τ₀ := uniformExistTime_pos N s α (B + 1)
  have hloc : ∀ t₀ ∈ Icc 0 T, ∀ τ ∈ Icc 0 (min (T - t₀) τ₀),
      cqEnergy hs α (u (t₀ + τ)) = cqEnergy hs α (u t₀) := fun t₀ ht₀ τ hτ ↦ by
    have hτ_le : min (T - t₀) τ₀ ≤ uniformExistTime N s α ‖u t₀‖ :=
      (min_le_right _ _).trans (uniformExistTime_anti N s α (by linarith [hB t₀ ht₀]))
    have heq := eqOn_boSol_of_isBOSolution hN hτ_le ((hu.timeShift ht₀).mono (min_le_left _ _)) hτ
    rw [heq]
    exact cqEnergy_boSol_conserved_of_lt hN hs α (u t₀) (by linarith [hB t₀ ht₀])
      ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  simpa [hu.init] using eq_of_local_eq (cqEnergy hs α) u hτ₀ hloc t ht

/-- Existence of the spatial averaged integral for the energy density `\eqref{CQ3}` along any
`IsBOSolution` with $N \ge 2$, $s > N/2 + 1$, and non-resonant `α`. -/
theorem hasAveragedIntegral_cqEnergy_of_isBOSolution_gt {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasAveragedIntegral (fun x ↦
      QPSobolev.eval α (u t) x ^ 3 / 3 +
        QPSobolev.eval α (u t) x *
          QPSobolev.eval α (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))) x)
      (cqEnergy hs α u₀) := by
  rw [← cqEnergy_conserved hN hu ht]
  exact hasAveragedIntegral_cqEnergy hs hα (u t)

/-- Averaged-integral form of energy conservation `\eqref{CQ3}` for all $N \ge 2$, $s > N/2 + 1$,
and non-resonant `α`. -/
theorem averagedIntegral_cqEnergy_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    averagedIntegral (fun x ↦
      QPSobolev.eval α (u t) x ^ 3 / 3 +
        QPSobolev.eval α (u t) x *
          QPSobolev.eval α (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))) x) =
      averagedIntegral (fun x ↦
        QPSobolev.eval α u₀ x ^ 3 / 3 +
          QPSobolev.eval α u₀ x *
            QPSobolev.eval α (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u₀)) x) := by
  rw [← cqEnergy_eq_averagedIntegral hs hα (u t), ← cqEnergy_eq_averagedIntegral hs hα u₀]
  exact cqEnergy_conserved hN hu ht

end EnergyConservation

/-! ### Section 5 (`L1997–2006`): Repaired $H^1$ Law and Full-Range `\eqref{CQ4}` Refutation -/

section H1ConservationAndCounterexample

private lemma cqH1Repaired_boSol_dataReg_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (u₀ : QPSobolev N s) {δ : ℝ} (hδ : 1 ≤ δ)
    {t : ℝ} (ht : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖)) :
    cqH1Repaired hs α (boSol hs α (QPSobolev.dataReg δ u₀) t) =
      cqH1Repaired hs α (QPSobolev.dataReg δ u₀) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs3 : (N : ℝ) / 2 + 3 < s + 3 := by linarith
  have hs' : (N : ℝ) / 2 + 1 < s + 3 := by linarith
  obtain ⟨M, _, w, hw0, hw_bd, hw_cast⟩ := exists_smooth_approx_boSol hN hs α u₀ hδ
  let τ_δ : ℝ := uniformExistTime N (s + 3) α M
  have hτ_pos : 0 < τ_δ := uniformExistTime_pos N (s + 3) α M
  let T : ℝ := uniformExistTime N s α ‖u₀‖
  have hT_le : T ≤ uniformExistTime N s α ‖QPSobolev.dataReg δ u₀‖ :=
    uniformExistTime_anti N s α (QPSobolev.norm_dataReg_le δ u₀)
  have hloc : ∀ t₀ ∈ Icc 0 T, ∀ τ ∈ Icc 0 (min (T - t₀) τ_δ),
      cqH1Repaired hs' α (w (t₀ + τ)) = cqH1Repaired hs' α (w t₀) := fun t₀ ht₀ τ hτ ↦ by
    let z : ℝ → QPSobolev N (s + 3) := boSol hs' α (w t₀)
    have hτ_z : min (T - t₀) τ_δ ≤ uniformExistTime N (s + 3) α ‖w t₀‖ :=
      (min_le_right _ _).trans (uniformExistTime_anti N (s + 3) α (hw_bd t₀ ht₀))
    have hz_sol : IsBOSolution hs' α (w t₀) (min (T - t₀) τ_δ) z :=
      (isBOSolution_boSol hN hs' α (w t₀)).mono hτ_z
    have hz_cast : IsBOSolution hs α (QPSobolev.castLE (by linarith : s ≤ s + 3) (w t₀))
        (min (T - t₀) τ_δ) (fun r ↦ QPSobolev.castLE (by linarith : s ≤ s + 3) (z r)) :=
      hz_sol.castLE hs (by linarith : s ≤ s + 3)
    have hbo_shift : IsBOSolution hs α (boSol hs α (QPSobolev.dataReg δ u₀) t₀)
        (min (T - t₀) τ_δ) (fun r ↦ boSol hs α (QPSobolev.dataReg δ u₀) (t₀ + r)) :=
      ((isBOSolution_boSol hN hs α (QPSobolev.dataReg δ u₀)).mono hT_le).timeShift ht₀ |>.mono
        (min_le_left _ _)
    rw [← hw_cast t₀ ht₀] at hbo_shift
    have heq_cast := eqOn_of_isBOSolution hN hz_cast hbo_shift hτ
    have ht_mem : t₀ + τ ∈ Icc 0 T :=
      ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2, min_le_left (T - t₀) τ_δ]⟩
    rw [← hw_cast (t₀ + τ) ht_mem] at heq_cast
    have hzw : z τ = w (t₀ + τ) := QPSobolev.castLE_injective (by linarith : s ≤ s + 3) heq_cast
    rw [← hzw]
    exact cqH1Repaired_conserved_smooth hs3 hα hz_sol τ hτ
  have hcons_w := eq_of_local_eq (cqH1Repaired hs' α) w hτ_pos hloc t ht
  rw [← hw_cast t ht, cqH1Repaired_castLE hs hs' (by linarith : s ≤ s + 3) α (w t), hcons_w,
    hw0, ← cqH1Repaired_castLE hs hs' (by linarith : s ≤ s + 3) α,
    QPSobolev.castLE_dataRegLift δ (by norm_num : (0 : ℝ) ≤ 3) u₀]

private lemma cqH1Repaired_boSol_conserved_of_lt {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (u₀ : QPSobolev N s) {R : ℝ} (hR : ‖u₀‖ < R)
    {t : ℝ} (ht : t ∈ Icc 0 (uniformExistTime N s α R)) :
    cqH1Repaired hs α (boSol hs α u₀ t) = cqH1Repaired hs α u₀ := by
  let T : ℝ := uniformExistTime N s α R
  have hT_u₀ : T ≤ uniformExistTime N s α ‖u₀‖ := uniformExistTime_anti N s α hR.le
  have ht_u₀ : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖) := ⟨ht.1, ht.2.trans hT_u₀⟩
  have hpoint : ∀ᶠ δ : ℝ in atTop,
      cqH1Repaired hs α (boSol hs α (QPSobolev.dataReg δ u₀) t) =
        cqH1Repaired hs α (QPSobolev.dataReg δ u₀) :=
    eventually_ge_atTop (1 : ℝ) |>.mono fun δ hδ ↦
      cqH1Repaired_boSol_dataReg_conserved hN hs hα u₀ hδ ht_u₀
  have htend_rhs : Tendsto (fun δ : ℝ ↦ cqH1Repaired hs α (QPSobolev.dataReg δ u₀)) atTop
      (𝓝 (cqH1Repaired hs α u₀)) :=
    (continuous_cqH1Repaired hs α).continuousAt.tendsto.comp (QPSobolev.tendsto_dataReg_self u₀)
  have htend_sol : Tendsto (fun δ : ℝ ↦ boSol hs α (QPSobolev.dataReg δ u₀) t) atTop
      (𝓝 (boSol hs α u₀ t)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨r, hr, hdep⟩ := continuous_dependence_boSol hN hs α u₀ hR hε
    obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp (QPSobolev.tendsto_dataReg_self u₀)) r hr
    refine ⟨D, fun δ hδ ↦ ?_⟩
    rw [dist_eq_norm]
    exact hdep (QPSobolev.dataReg δ u₀) (by simpa [dist_eq_norm] using hD δ hδ) t ht
  have htend_lhs : Tendsto (fun δ : ℝ ↦ cqH1Repaired hs α (boSol hs α (QPSobolev.dataReg δ u₀) t))
      atTop (𝓝 (cqH1Repaired hs α (boSol hs α u₀ t))) :=
    (continuous_cqH1Repaired hs α).continuousAt.tendsto.comp htend_sol
  exact tendsto_nhds_unique_of_eventuallyEq htend_lhs htend_rhs hpoint

/-- Conservation of the repaired $H^1$ invariant (`+2 u_x^2` repairing `-3/2 u_x^2` in
`\eqref{CQ4}`) for every `IsBOSolution` at the full local well-posedness threshold $N \ge 2$,
$s > N/2 + 1$ with non-resonant `α` (`L2006`). -/
theorem cqH1Repaired_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} (hα : IsNonresonant α) {u₀ : QPSobolev N s} {T : ℝ}
    {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    cqH1Repaired hs α (u t) = cqH1Repaired hs α u₀ := by
  obtain ⟨B₀, hB₀⟩ := hu.bddAbove
  let B : ℝ := max B₀ 0
  have hB : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ B := fun τ hτ ↦ (hB₀ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  let τ₀ : ℝ := uniformExistTime N s α (B + 1)
  have hτ₀ : 0 < τ₀ := uniformExistTime_pos N s α (B + 1)
  have hloc : ∀ t₀ ∈ Icc 0 T, ∀ τ ∈ Icc 0 (min (T - t₀) τ₀),
      cqH1Repaired hs α (u (t₀ + τ)) = cqH1Repaired hs α (u t₀) := fun t₀ ht₀ τ hτ ↦ by
    have hτ_le : min (T - t₀) τ₀ ≤ uniformExistTime N s α ‖u t₀‖ :=
      (min_le_right _ _).trans (uniformExistTime_anti N s α (by linarith [hB t₀ ht₀]))
    have heq := eqOn_boSol_of_isBOSolution hN hτ_le ((hu.timeShift ht₀).mono (min_le_left _ _)) hτ
    rw [heq]
    exact cqH1Repaired_boSol_conserved_of_lt hN hs hα (u t₀) (by linarith [hB t₀ ht₀])
      ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  simpa [hu.init] using eq_of_local_eq (cqH1Repaired hs α) u hτ₀ hloc t ht

/-- Existence of the spatial averaged integral for the repaired $H^1$ density (`+2 u_x^2`) along
any `IsBOSolution` with $N \ge 2$, $s > N/2 + 1$, and non-resonant `α`. -/
theorem hasAveragedIntegral_cqH1Repaired_of_isBOSolution_gt {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasAveragedIntegral (fun x ↦
      QPSobolev.eval α (u t) x ^ 4 / 4 +
        3 / 2 * QPSobolev.eval α (u t) x ^ 2 *
          QPSobolev.eval α (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))) x +
        2 * QPSobolev.eval α (QPSobolev.derivOp α (u t)) x ^ 2)
      (cqH1Repaired hs α u₀) := by
  rw [← cqH1Repaired_conserved hN hα hu ht]
  exact hasAveragedIntegral_cqH1Repaired hs hα (u t)

/-- Averaged-integral form of the repaired $H^1$ conservation law (`L2006`) for all $N \ge 2$,
$s > N/2 + 1$, and non-resonant `α`. -/
theorem averagedIntegral_cqH1Repaired_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    averagedIntegral (fun x ↦
      QPSobolev.eval α (u t) x ^ 4 / 4 +
        3 / 2 * QPSobolev.eval α (u t) x ^ 2 *
          QPSobolev.eval α (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))) x +
        2 * QPSobolev.eval α (QPSobolev.derivOp α (u t)) x ^ 2) =
      averagedIntegral (fun x ↦
        QPSobolev.eval α u₀ x ^ 4 / 4 +
          3 / 2 * QPSobolev.eval α u₀ x ^ 2 *
            QPSobolev.eval α (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u₀)) x +
          2 * QPSobolev.eval α (QPSobolev.derivOp α u₀) x ^ 2) := by
  rw [← cqH1Repaired_eq_averagedIntegral hs hα (u t),
    ← cqH1Repaired_eq_averagedIntegral hs hα u₀]
  exact cqH1Repaired_conserved hN hα hu ht

/-- Full-range refutation of the stated `\eqref{CQ4}` conserved quantity (`-3/2 u_x^2`) for every
`s > 2` ($N = 2$, `sqrtTwoFreq`, `sinThreeModeWitness s`): there exists `T > 0` and an explicit
`IsBOSolution` `u` from `sinThreeModeWitness s` on `[0, T]` with `cqH1Stated hs sqrtTwoFreq (u t) <
cqH1Stated hs sqrtTwoFreq (sinThreeModeWitness s)` at some `t ∈ (0, T)`. -/
theorem exists_isBOSolution_cqH1Stated_not_conserved {s : ℝ} (hs : (2 : ℝ) / 2 + 1 < s) :
    ∃ T > 0, ∃ u : ℝ → QPSobolev 2 s,
      IsBOSolution hs sqrtTwoFreq (sinThreeModeWitness s) T u ∧
      ∃ t ∈ Set.Ioo 0 T,
        cqH1Stated hs sqrtTwoFreq (u t) <
          cqH1Stated hs sqrtTwoFreq (sinThreeModeWitness s) := by
  let s_hi : ℝ := max s 5
  have hle : s ≤ s_hi := le_max_left s 5
  have hs_hi3 : (2 : ℝ) / 2 + 3 < s_hi := by dsimp only [s_hi]; linarith [le_max_right s 5]
  have hs_hi : (2 : ℝ) / 2 + 1 < s_hi := by linarith
  let u₀_hi : QPSobolev 2 s_hi := sinThreeModeWitness s_hi
  let T : ℝ := uniformExistTime 2 s_hi sqrtTwoFreq ‖u₀_hi‖
  have hT : 0 < T := uniformExistTime_pos 2 s_hi sqrtTwoFreq ‖u₀_hi‖
  let u_hi : ℝ → QPSobolev 2 s_hi := boSol hs_hi sqrtTwoFreq u₀_hi
  have hu_hi : IsBOSolution hs_hi sqrtTwoFreq u₀_hi T u_hi :=
    isBOSolution_boSol (by decide : 2 ≤ 2) hs_hi sqrtTwoFreq u₀_hi
  obtain ⟨t, ht, hstrict⟩ := cqH1Stated_not_conserved hs_hi3 hT hu_hi
  have hcast_init : QPSobolev.castLE hle u₀_hi = sinThreeModeWitness s := by
    ext k
    simp only [QPSobolev.castLE_coeff, u₀_hi, sinThreeModeWitness_coeff]
  let u : ℝ → QPSobolev 2 s := fun τ ↦ QPSobolev.castLE hle (u_hi τ)
  have hu : IsBOSolution hs sqrtTwoFreq (sinThreeModeWitness s) T u := by
    rw [← hcast_init]
    exact hu_hi.castLE hs hle
  refine ⟨T, hT, u, hu, t, ht, ?_⟩
  dsimp only [u]
  rw [← cqH1Stated_castLE hs hs_hi hle sqrtTwoFreq (u_hi t),
    ← cqH1Stated_castLE hs hs_hi hle sqrtTwoFreq u₀_hi, hcast_init] at hstrict
  exact hstrict

end H1ConservationAndCounterexample

end Papers.arxiv_2412_12457

end
