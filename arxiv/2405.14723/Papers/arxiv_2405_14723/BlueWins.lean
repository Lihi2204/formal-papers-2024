module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.DiscreteProtection
public import Papers.arxiv_2405_14723.RedFreeArea
public import Papers.arxiv_2405_14723.Theorem1Part1AndRedWins

/-!
# Blue Wins (`thm:1vrho(3)`) and Complete Theorem 1 (`thm:1vrho`)

Formalizes part (3) of `thm:1vrho` for arbitrary `ρ ≥ 1` and `r > 0` (`B = leftwardNbhd`,
`R = ballL1 ρ`, `q = a * p ^ (1 + ρ / (ρ + 1))`), its nearest-neighbor (`ρ = 1`) specialization,
and the bundled three-part `thm_1vrho`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_14723.eventuallyBlue_of_axis_seed_and_no_red`
- `Papers.arxiv_2405_14723.liminf_eventuallyBlue_oneVsRho_pos`
- `Papers.arxiv_2405_14723.tendsto_liminf_eventuallyBlue_oneVsRho_one`
- `Papers.arxiv_2405_14723.liminf_eventuallyBlue_nearestNeighbors_pos`
- `Papers.arxiv_2405_14723.tendsto_liminf_eventuallyBlue_nearestNeighbors_one`
- `Papers.arxiv_2405_14723.thm_1vrho`
- `Papers.arxiv_2405_14723.exists_blueWins_nonvacuity_witness`

## Source correspondence

`main.tex`:
- Theorem `thm:1vrho` (Sec. 1, ll. 318-336): `thm_1vrho`.
- `thm:1vrho(3)` (`ρ = 1`, Sec. 3.3, ll. 982-1009; `ρ ≥ 1`, Sec. 4, ll. 1052-1077):
  `eventuallyBlue_of_axis_seed_and_no_red`, `liminf_eventuallyBlue_oneVsRho_pos`,
  `tendsto_liminf_eventuallyBlue_oneVsRho_one`, `liminf_eventuallyBlue_nearestNeighbors_pos`,
  `tendsto_liminf_eventuallyBlue_nearestNeighbors_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section AxisReachAndProtectionBridge

/-- If `(x₀, 0)` is initially `.blue`, `x₀ ≤ T`, and no site in `[0, x₀] × {0}` is `.red` at
time `T`, then `leftwardNbhd` propagates `.blue` along the axis to `(0, 0)`. -/
theorem eventuallyBlue_of_axis_seed_and_no_red {ρ : ℕ} {r T : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool) {x₀ : ℕ} (hx₀T : (x₀ : ℝ) ≤ T)
    (hseed : ω ((x₀ : ℤ), 0) = .blue)
    (hnoRed : ∀ x : ℤ, 0 ≤ x → x ≤ (x₀ : ℤ) →
      stateAt leftwardNbhd (ballL1 ρ) r ω coin T (x, 0) ≠ .red) :
    eventuallyBlue leftwardNbhd (ballL1 ρ) r ω coin (0, 0) := by
  have hstep : ∀ d : ℕ, d ≤ x₀ →
      stateAt leftwardNbhd (ballL1 ρ) r ω coin (d : ℝ) ((x₀ : ℤ) - (d : ℤ), 0) = .blue := by
    intro d; induction d with
    | zero => exact fun _ ↦ by simpa [stateAt_zero] using hseed
    | succ d ih =>
      intro hd
      let x : ℤ := (x₀ : ℤ) - ((d + 1 : ℕ) : ℤ)
      have hplus : (x, 0) + unitE1 = ((x₀ : ℤ) - (d : ℤ), 0) := by
        ext <;> simp [x, unitE1_def]; omega
      have hne := stateAt_ne_empty_of_blue_step (B := leftwardNbhd) (R := ballL1 ρ) hr
        (Nat.succ_pos d) (by exact_mod_cast Nat.lt_succ_self d) le_rfl
        (mem_leftwardNbhd_iff.mpr rfl) (hplus ▸ ih (Nat.le_of_succ_le hd))
      have hnr : stateAt leftwardNbhd (ballL1 ρ) r ω coin ((d + 1 : ℕ) : ℝ) (x, 0) ≠ .red :=
        fun hred ↦ hnoRed x (by omega) (by omega) (by
          have hT := stateAt_mono_time hr ((by exact_mod_cast hd :
            ((d + 1 : ℕ) : ℝ) ≤ (x₀ : ℝ)).trans hx₀T) (by rw [hred]; decide)
          rwa [hred] at hT)
      cases hval : stateAt leftwardNbhd (ballL1 ρ) r ω coin ((d + 1 : ℕ) : ℝ) (x, 0) <;>
        [rfl; exact absurd hval hne; exact absurd hval hnr]
  exact ⟨(x₀ : ℝ), Nat.cast_nonneg x₀, by simpa using hstep x₀ le_rfl⟩

private lemma strip_rad_mul_scale_eq {ρ : ℕ} {C r' p : ℝ} (hr' : 0 < r') (hp : 0 < p) :
    p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * (3 * C * (ρ : ℝ) / (r' * p ^ (1 / ((ρ : ℝ) + 1)))) =
      3 * C * (ρ : ℝ) / (r' * p) := by
  have hp1 : p ^ (1 / ((ρ : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hp_inv : p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) / p ^ (1 / ((ρ : ℝ) + 1)) = p⁻¹ := by
    have hρp1 : (ρ : ℝ) + 1 ≠ 0 := by positivity
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le, ← Real.rpow_add hp,
      show -(ρ : ℝ) / ((ρ : ℝ) + 1) + -(1 / ((ρ : ℝ) + 1)) = -1 from by field_simp; ring,
      Real.rpow_neg_one]
  have hmul : p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) *
      (3 * C * (ρ : ℝ) / (r' * p ^ (1 / ((ρ : ℝ) + 1)))) =
      (3 * C * (ρ : ℝ) / r') * (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) / p ^ (1 / ((ρ : ℝ) + 1))) := by
    field_simp [hr'.ne', hp1]
  rw [hmul, hp_inv]; field_simp [hr'.ne', hp.ne']

private lemma neg_rescale_sigmaConst_ge {L α : ℝ} {m : ℕ} (hL1 : 1 ≤ L) :
    -L * (sigmaConst α m + blockingG α m 1 / α + 1) ≤
      -(rescale L (sigmaConst α m) : ℝ) - L * blockingG α m 1 / α := by
  have hceil := rescale_lt_add_one L (sigmaConst α m)
  have hexp : -L * (sigmaConst α m + blockingG α m 1 / α + 1) =
      -(L * sigmaConst α m) - L * blockingG α m 1 / α - L := by ring
  linarith

private lemma mem_Icc_floor_of_abs_le {k : ℤ} {R : ℝ} (hk : |(k : ℝ)| ≤ R) :
    k ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ :=
  Finset.mem_Icc.mpr ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hk).1])),
    Int.le_floor.mpr (abs_le.mp hk).2⟩

private lemma no_red_axis_of_blocking_avoid_red {ρ m : ℕ} {r' α αBar C_sub p_sub : ℝ}
    (hr' : 0 < r') (hp_pos : 0 < p_sub) (hp1 : p_sub ≤ 1) (ℓ_max : ℕ) :
    let L := p_sub ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
    let R_strip := 3 * C_sub * (ρ : ℝ) / (r' * p_sub ^ (1 / ((ρ : ℝ) + 1)))
    let σCone := sigmaConst α m + blockingG α m 1 / α + 1
    (∀ {K K' : ℕ} (x : Fin K → ℝ) (x' : Fin K' → ℝ) (ω : ℤ × ℤ → SiteColor)
      (coin : ℤ × ℤ → Bool),
      (∀ k : Fin K, IsSuccessfulBlockingUpTo L α αBar m ρ ℓ_max
        (rescale L (x k), -rescale L (sigmaConst α m)) ω) →
      (∀ k' : Fin K', IsSuccessfulTransBlockingUpTo L α αBar m ρ ℓ_max
        (rescale L (x' k'), rescale L (sigmaConst α m)) ω) →
      (∀ z : ℤ × ℤ, ω z = .red →
        (∃ k : Fin K, ((z.1 : ℝ), (z.2 : ℝ)) ∈ affineConeDown (L * x k)
          (-(rescale L (sigmaConst α m) : ℝ) - L * blockingG α m 1 / α)) ∨
        (∃ k' : Fin K', ((z.1 : ℝ), (z.2 : ℝ)) ∈ affineConeUp (L * x' k')
          ((rescale L (sigmaConst α m) : ℝ) + L * blockingG α m 1 / α)) ∨
        ¬ (-(3 * C_sub * (ρ : ℝ) / (r' * p_sub)) ≤ (z.1 : ℝ) ∧
          (z.1 : ℝ) ≤ 3 * C_sub * (ρ : ℝ) / (r' * p_sub))) →
      ∀ xCoord : ℤ, -(C_sub / p_sub) ≤ (xCoord : ℝ) → (xCoord : ℝ) ≤ C_sub / p_sub →
        stateAt leftwardNbhd (ballL1 ρ) r' ω coin (C_sub / p_sub) (xCoord, 0) ≠ .red) →
    ∀ {β_base : ℤ × ℤ → Bool} {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool),
    (∀ z : ℤ × ℤ, β_base z = true → ω z = .blue) →
    (∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ blockingUpToBoolInd L α αBar m ρ ℓ_max k β_base) →
    (∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧
      blockingUpToBoolInd L α αBar m ρ ℓ_max k (fun w ↦ β_base (reflectY w))) →
    (∀ z ∈ redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max) L R_strip σCone β_base ∪
      (redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max) L R_strip σCone
        (fun w ↦ β_base (reflectY w))).image reflectY, ω z ≠ .red) →
    ∀ xCoord : ℤ, -(C_sub / p_sub) ≤ (xCoord : ℝ) → (xCoord : ℝ) ≤ C_sub / p_sub →
      stateAt leftwardNbhd (ballL1 ρ) r' ω coin (C_sub / p_sub) (xCoord, 0) ≠ .red := by
  classical
  intro L R_strip σCone hprot β_base ω coin hblue hact_lo hact_hi havoid
  let I := blockingUpToBoolInd L α αBar m ρ ℓ_max
  have hL1 : 1 ≤ L := by
    dsimp only [L]; simpa using Real.rpow_le_rpow_of_nonpos hp_pos hp1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg ρ)) (by positivity))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLR : L * R_strip = 3 * C_sub * (ρ : ℝ) / (r' * p_sub) := strip_rad_mul_scale_eq hr' hp_pos
  let cand := Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋
  let act_lo := cand.filter fun k : ℤ ↦ |(k : ℝ)| ≤ R_strip ∧ I k β_base
  let act_hi := cand.filter fun k : ℤ ↦ |(k : ℝ)| ≤ R_strip ∧ I k (fun w ↦ β_base (reflectY w))
  let e_lo := act_lo.equivFin; let e_hi := act_hi.equivFin
  let x : Fin act_lo.card → ℝ := fun i ↦ ((e_lo.symm i : ℤ) : ℝ)
  let x' : Fin act_hi.card → ℝ := fun i ↦ ((e_hi.symm i : ℤ) : ℝ)
  have hsuc_lo : ∀ k : Fin act_lo.card, IsSuccessfulBlockingUpTo L α αBar m ρ ℓ_max
      (rescale L (x k), -rescale L (sigmaConst α m)) ω := fun k ↦
    isSuccessfulBlockingUpTo_of_bool_le hblue (by
      simpa [I, blockingUpToBoolInd_iff] using ((Finset.mem_filter.mp (e_lo.symm k).2).2).2)
  have hsuc_hi : ∀ k' : Fin act_hi.card, IsSuccessfulTransBlockingUpTo L α αBar m ρ ℓ_max
      (rescale L (x' k'), rescale L (sigmaConst α m)) ω := fun k' ↦ by
    have hb := isSuccessfulBlockingUpTo_of_bool_le (fun w hw ↦ hblue _ hw) (by
      simpa [I, blockingUpToBoolInd_iff] using ((Finset.mem_filter.mp (e_hi.symm k').2).2).2)
    rw [isSuccessfulTransBlockingUpTo_iff_reflectY, reflectY_def]; simpa using hb
  have hcone_scale : ∀ {k : ℤ} {z : ℤ × ℤ},
      ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∈ affineConeDown (k : ℝ) (-σCone) →
      ((z.1 : ℝ), (z.2 : ℝ)) ∈ affineConeDown (L * (k : ℝ))
        (-(rescale L (sigmaConst α m) : ℝ) - L * blockingG α m 1 / α) := fun {k z} hz ↦ by
    rw [mem_affineConeDown_iff] at hz ⊢
    have hmul := mul_le_mul_of_nonneg_left hz hL_pos.le
    rw [mul_div_cancel₀ _ hL_pos.ne', mul_sub, mul_neg] at hmul
    have habs : L * |(z.1 : ℝ) / L - (k : ℝ)| = |(z.1 : ℝ) - L * (k : ℝ)| := by
      rw [← abs_of_pos hL_pos, ← abs_mul, abs_of_pos hL_pos, mul_sub,
        mul_div_cancel₀ _ hL_pos.ne']
    have := neg_rescale_sigmaConst_ge (α := α) (m := m) hL1
    dsimp only [σCone] at hmul; linarith
  refine hprot x x' ω coin hsuc_lo hsuc_hi fun z hz_red ↦ ?_
  by_cases hstrip : -(3 * C_sub * (ρ : ℝ) / (r' * p_sub)) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ 3 * C_sub * (ρ : ℝ) / (r' * p_sub)
  · have hz1_lo : -R_strip ≤ (z.1 : ℝ) / L :=
      (le_div_iff₀ hL_pos).mpr (by linarith [hstrip.1, hLR])
    have hz1_hi : (z.1 : ℝ) / L ≤ R_strip :=
      (div_le_iff₀ hL_pos).mpr (by linarith [hstrip.2, hLR])
    by_cases hz2 : z.2 ≤ 0
    · have hnot_reg : ((z.1 : ℝ) / L, (z.2 : ℝ) / L) ∉ redFreeRegion I R_strip σCone β_base :=
        fun hr ↦ havoid z (Finset.mem_union_left _
          (mem_redFreeLatticeFinset_of_mem hL_pos hact_lo hr)) hz_red
      rw [mem_redFreeRegion_iff] at hnot_reg; push Not at hnot_reg
      obtain ⟨k, hkR, hkI, hkcone⟩ :=
        hnot_reg hz1_lo hz1_hi (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz2) hL_pos.le)
      have hk_mem : k ∈ act_lo := Finset.mem_filter.mpr ⟨mem_Icc_floor_of_abs_le hkR, hkR, hkI⟩
      refine Or.inl ⟨e_lo ⟨k, hk_mem⟩, ?_⟩
      simpa [x] using hcone_scale (mem_affineConeDown_iff.mpr hkcone)
    · have hz2' : (reflectY z).2 ≤ 0 := by simp [reflectY_def]; omega
      have hnot_reg : (((reflectY z).1 : ℝ) / L, ((reflectY z).2 : ℝ) / L) ∉
          redFreeRegion I R_strip σCone (fun w ↦ β_base (reflectY w)) := fun hr ↦
        havoid z (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨reflectY z,
          mem_redFreeLatticeFinset_of_mem hL_pos hact_hi hr, reflectY_reflectY z⟩)) hz_red
      rw [mem_redFreeRegion_iff] at hnot_reg; push Not at hnot_reg
      obtain ⟨k', hkR, hkI, hkcone⟩ := hnot_reg (by simpa [reflectY_def] using hz1_lo)
        (by simpa [reflectY_def] using hz1_hi)
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz2') hL_pos.le)
      have hk'_mem : k' ∈ act_hi := Finset.mem_filter.mpr ⟨mem_Icc_floor_of_abs_le hkR, hkR, hkI⟩
      refine Or.inr (Or.inl ⟨e_hi ⟨k', hk'_mem⟩, ?_⟩)
      rw [show x' (e_hi ⟨k', hk'_mem⟩) = (k' : ℝ) by simp [x'], ← reflectY_mem_affineConeDown_iff]
      simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using
        hcone_scale (mem_affineConeDown_iff.mpr hkcone)
  · exact Or.inr (Or.inr hstrip)

end AxisReachAndProtectionBridge

section SprinklingLowerBound

private lemma measurableSet_blockingUpToBoolInd (L α αBar : ℝ) (m ρ ℓ_max : ℕ) (k : ℤ) :
    MeasurableSet {β : ℤ × ℤ → Bool | blockingUpToBoolInd L α αBar m ρ ℓ_max k β} := by
  simpa [blockingUpToBoolInd_def] using measurableSet_isSuccessfulBlockingUpToBool
    L α αBar m ρ ℓ_max (rescale L (k : ℝ), -rescale L (sigmaConst α m))

private lemma measurableSet_blocking_fail_or_large {L α αBar R_strip σCone w p_sub : ℝ}
    {ρ m ℓ_max : ℕ} :
    MeasurableSet {β : ℤ × ℤ → Bool |
      (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ blockingUpToBoolInd L α αBar m ρ ℓ_max k β) ∨
      w / p_sub ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤
        ((redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max)
          L R_strip σCone β).card : ℝ)} := by
  classical
  have h1 : MeasurableSet {β : ℤ × ℤ → Bool |
      ¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ blockingUpToBoolInd L α αBar m ρ ℓ_max k β} := by
    rw [show {β : ℤ × ℤ → Bool | ¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧
          blockingUpToBoolInd L α αBar m ρ ℓ_max k β} =
        (⋃ k ∈ (Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋).filter fun k : ℤ ↦ |(k : ℝ)| ≤ R_strip,
          {β | blockingUpToBoolInd L α αBar m ρ ℓ_max k β})ᶜ by
      ext; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq]
      exact not_congr ⟨fun ⟨k, hk1, hk2⟩ ↦ ⟨k, ⟨mem_Icc_floor_of_abs_le hk1, hk1⟩, hk2⟩,
        fun ⟨k, ⟨_, hk1⟩, hk2⟩ ↦ ⟨k, hk1, hk2⟩⟩]
    exact (Finset.measurableSet_biUnion _ fun k _ ↦
      measurableSet_blockingUpToBoolInd L α αBar m ρ ℓ_max k).compl
  exact h1.union (measurableSet_le measurable_const
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_card_redFreeLatticeFinset _
        (measurableSet_blockingUpToBoolInd L α αBar m ρ ℓ_max) L R_strip σCone)))

private lemma measurableSet_mem_redFreeLatticeFinset {L α αBar R_strip σCone : ℝ}
    {ρ m ℓ_max : ℕ} (z : ℤ × ℤ) :
    MeasurableSet {β : ℤ × ℤ → Bool |
      z ∈ redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max) L R_strip σCone β} := by
  classical
  by_cases hz : -⌈L * R_strip⌉ ≤ z.1 ∧ z.1 ≤ ⌈L * R_strip⌉ ∧
      -⌈L * (σCone + 2 * R_strip)⌉ ≤ z.2 ∧ z.2 ≤ 0 ∧
      -R_strip ≤ (z.1 : ℝ) / L ∧ (z.1 : ℝ) / L ≤ R_strip ∧ (z.2 : ℝ) / L ≤ 0
  · let badK := (Finset.Icc (-⌊R_strip⌋) ⌊R_strip⌋).filter fun k : ℤ ↦
      |(k : ℝ)| ≤ R_strip ∧ ¬ (-σCone - |(z.1 : ℝ) / L - (k : ℝ)| < (z.2 : ℝ) / L)
    rw [show {β : ℤ × ℤ → Bool | z ∈ redFreeLatticeFinset
          (blockingUpToBoolInd L α αBar m ρ ℓ_max) L R_strip σCone β} =
        ⋂ k ∈ badK, {β | blockingUpToBoolInd L α αBar m ρ ℓ_max k β}ᶜ by
      ext; simp only [Set.mem_ofPred_eq, mem_redFreeLatticeFinset_iff, Set.mem_iInter,
        Set.mem_compl_iff, badK, Finset.mem_filter]
      exact ⟨fun h k ⟨_, hkR, hkcone⟩ hI ↦ hkcone (h.2.2.2.2.2.2.2 k hkR hI), fun h ↦
        ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2,
          fun k hkR hI ↦ by_contra fun hkcone ↦
            h k ⟨mem_Icc_floor_of_abs_le hkR, hkR, hkcone⟩ hI⟩⟩]
    exact Finset.measurableSet_biInter _ fun k _ ↦
      (measurableSet_blockingUpToBoolInd L α αBar m ρ ℓ_max k).compl
  · rw [show {β : ℤ × ℤ → Bool | z ∈ redFreeLatticeFinset
          (blockingUpToBoolInd L α αBar m ρ ℓ_max) L R_strip σCone β} = ∅ by
      ext; simp only [Set.mem_ofPred_eq, mem_redFreeLatticeFinset_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun h ↦ hz ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩]; exact MeasurableSet.empty

private lemma measurable_reflectY_cfg :
    Measurable (fun β : ℤ × ℤ → Bool ↦ fun w : ℤ × ℤ ↦ β (reflectY w)) :=
  measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (reflectY w)

private lemma map_reflectY_bernoulliHomMeasure (pU : unitInterval) :
    (bernoulliHomMeasure (ℤ × ℤ) pU).map (fun β w ↦ β (reflectY w)) =
      bernoulliHomMeasure (ℤ × ℤ) pU := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := ⟨reflectY, reflectY, reflectY_reflectY, reflectY_reflectY⟩
  rw [show (fun β : ℤ × ℤ → Bool ↦ fun w ↦ β (reflectY w)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm) from by
      ext β w; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e], bernoulliHomMeasure_def]
  exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ pU) e.symm

private lemma map_snd_fst_sprinklingCouplingMeasure (p₁ p₂ q' : unitInterval) :
    (sprinklingCouplingMeasure p₁ p₂ q').map (fun w ↦ w.1.2) =
      bernoulliHomMeasure (ℤ × ℤ) (sprinklingProb p₁ p₂) := by
  rw [sprinklingCouplingMeasure_def, show (fun w ↦ w.1.2) = Prod.snd ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul, Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_fst_pair_sprinklingCouplingMeasure (p₁ p₂ q' : unitInterval) :
    (sprinklingCouplingMeasure p₁ p₂ q').map (fun w ↦ (w.1.1, w.2.1)) =
      (bernoulliHomMeasure (ℤ × ℤ) p₁).prod (bernoulliHomMeasure (ℤ × ℤ) q') := by
  rw [sprinklingCouplingMeasure_def,
    show (fun w ↦ (w.1.1, w.2.1)) = Prod.map Prod.fst Prod.fst from rfl,
    ← Measure.map_prod_map _ _ measurable_fst measurable_fst, Measure.map_fst_prod,
    Measure.map_fst_prod, measure_univ, measure_univ, one_smul, one_smul]

private lemma tendsto_id_nhdsWithin :
    Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Filter.Tendsto.mono_left Filter.tendsto_id nhdsWithin_le_nhds

private lemma tendsto_q_nhdsWithin (ρ : ℕ) (a : ℝ) :
    Filter.Tendsto (fun p : ℝ ↦ a * p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa using (tendsto_const_nhds (x := a)).mul
    (tendsto_id_nhdsWithin.rpow_const_nhds_zero (by positivity : 0 < 1 + (ρ : ℝ) / ((ρ : ℝ) + 1)))

private lemma sprinkling_blue_lower_bound {ρ m : ℕ} (hρ : 1 ≤ ρ) {r a B C_sub w ε : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hB : 0 < B) (hC : 0 < C_sub) (hw : 0 < w)
    (hred_free : let r' := min r 1; let α := r' / (4 * (ρ : ℝ)); let αBar := r' / (2 * (ρ : ℝ))
      let σCone := sigmaConst α m + blockingG α m 1 / α + 1
      ∃ p₀_red > 0, ∀ p_sub, 0 < p_sub → p_sub ≤ p₀_red →
        B * p_sub ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p_sub →
          ∀ ℓ_max : ℕ,
            p_sub ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤
              compLambda α m * (C_sub / p_sub) →
              let L := p_sub ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
              let R_strip := 3 * C_sub * (ρ : ℝ) / (r' * p_sub ^ (1 / ((ρ : ℝ) + 1)))
              (bernoulliHomMeasure (ℤ × ℤ) BpU).real
                {ω | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧
                    blockingUpToBoolInd L α αBar m ρ ℓ_max k ω) ∨
                  w / p_sub ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤
                    ((redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max)
                      L R_strip σCone ω).card : ℝ)} < ε)
    (hprot_all : let r' := min r 1; let α := r' / (4 * (ρ : ℝ)); 2 / α < (m : ℝ)) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 - Real.exp (-C_sub / 2)) *
          max 0 (1 - 2 * ε - 4 * a * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w) ≤
        (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
          {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)} := by
  let r' := min r 1; have hr' : 0 < r' := lt_min hr zero_lt_one
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  let α := r' / (4 * (ρ : ℝ)); let αBar := r' / (2 * (ρ : ℝ))
  let σCone := sigmaConst α m + blockingG α m 1 / α + 1
  have hα : 0 < α := by positivity
  have hαBar : α < αBar := div_lt_div_of_pos_left hr' (by positivity) (by linarith)
  have hαBar_r' : αBar < r' / (ρ : ℝ) := div_lt_div_of_pos_left hr' hρ_pos (by linarith)
  obtain ⟨p₀_prot, hp₀_prot, hprot_fn⟩ :=
    protection_lemma hρ hr' (min_le_right r 1) hα hαBar hαBar_r' hprot_all hC
  obtain ⟨p₀_red, hp₀_red, hred_fn⟩ := hred_free
  have hBp1 : 0 < B + 1 := by linarith
  have hle := fun (c : ℝ) (hc : 0 < c) ↦ tendsto_id_nhdsWithin.eventually_le_const hc
  filter_upwards [eventually_mem_nhdsWithin, hle _ (by norm_num : (0 : ℝ) < 1 / 2),
    (tendsto_q_nhdsWithin ρ a).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hle _ (mul_pos hBp1 hp₀_prot), hle _ (mul_pos hBp1 hp₀_red),
    hle _ (mul_pos hBp1 zero_lt_one), hle _ (mul_pos hBp1 (half_pos hC))]
    with p hp_mem hp_half hq_half hp_prot hp_red hp_one hp_C
  have hp : 0 < p := Set.mem_Ioi.mp hp_mem
  let q : ℝ := a * p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)); let p_sub : ℝ := p / (B + 1)
  have hp_sub_pos : 0 < p_sub := div_pos hp hBp1
  have hp_sub_le : ∀ {t : ℝ}, p ≤ (B + 1) * t → p_sub ≤ t :=
    fun ht ↦ (div_le_iff₀ hBp1).mpr (by linarith)
  have hp_sub_1 : p_sub ≤ 1 := hp_sub_le hp_one
  have hp_sub_C : p_sub ≤ C_sub / 2 := hp_sub_le hp_C
  obtain ⟨hBp_le1, hred_p⟩ := hred_fn p_sub hp_sub_pos (hp_sub_le hp_red)
  obtain ⟨ℓ_max, _, hTub, _, hprot⟩ := hprot_fn p_sub hp_sub_pos (hp_sub_le hp_prot)
  let p₁ : ℝ := B * p_sub
  have hp_eq : p = (B + 1) * p_sub := by dsimp only [p_sub]; field_simp [hBp1.ne']
  have hp₁_le_p : p₁ ≤ p := by
    simpa [p₁, ← hp_eq] using mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) hp_sub_pos.le
  have hp₁_lt : p₁ < 1 := lt_of_le_of_lt hp₁_le_p (by linarith)
  let p₁U : unitInterval := ⟨p₁, mul_nonneg hB.le hp_sub_pos.le, hBp_le1⟩
  let p₂U : unitInterval := ⟨p, hp.le, by linarith⟩
  let q' : ℝ := q / (1 - p); have hq'_nonneg : 0 ≤ q' := div_nonneg (by positivity) (by linarith)
  let q'U : unitInterval := ⟨q', hq'_nonneg, (div_le_one (by linarith)).mpr (by linarith)⟩
  let L : ℝ := p_sub ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
  let R_strip : ℝ := 3 * C_sub * (ρ : ℝ) / (r' * p_sub ^ (1 / ((ρ : ℝ) + 1)))
  let I := blockingUpToBoolInd L α αBar m ρ ℓ_max
  let F_lo : (ℤ × ℤ → Bool) → Finset (ℤ × ℤ) := fun β ↦ redFreeLatticeFinset I L R_strip σCone β
  let F_hi : (ℤ × ℤ → Bool) → Finset (ℤ × ℤ) :=
    fun β ↦ (F_lo (fun z ↦ β (reflectY z))).image reflectY
  let H_lo : Set (ℤ × ℤ → Bool) := {β | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧ I k β) ∨
    w / p_sub ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤ ((F_lo β).card : ℝ)}
  let H_hi : Set (ℤ × ℤ → Bool) := (fun β w ↦ β (reflectY w)) ⁻¹' H_lo
  let μ_base := bernoulliHomMeasure (ℤ × ℤ) p₁U
  let μ_s := bernoulliHomMeasure (ℤ × ℤ) (sprinklingProb p₁U p₂U)
  let μ_R := bernoulliHomMeasure (ℤ × ℤ) q'U
  let μ_spr := sprinklingCouplingMeasure p₁U p₂U q'U
  have hH_lo_meas : MeasurableSet H_lo := measurableSet_blocking_fail_or_large
  have hH_hi_meas : MeasurableSet H_hi := hH_lo_meas.preimage measurable_reflectY_cfg
  have hH_lo_lt : μ_base.real H_lo < ε := hred_p p₁U rfl ℓ_max hTub
  have hH_hi_lt : μ_base.real H_hi < ε := by
    rwa [← map_measureReal_apply measurable_reflectY_cfg hH_lo_meas,
      map_reflectY_bernoulliHomMeasure]
  have hH_compl_ge : 1 - 2 * ε ≤ μ_base.real (H_loᶜ ∩ H_hiᶜ) := by
    rw [← Set.compl_union, probReal_compl_eq_one_sub (hH_lo_meas.union hH_hi_meas)]
    linarith [measureReal_union_le (μ := μ_base) H_lo H_hi]
  let BBox := rectBox (-⌈L * R_strip⌉) ⌈L * R_strip⌉ (-⌈L * (σCone + 2 * R_strip)⌉) 0
  let BBox2 := BBox ∪ BBox.image reflectY
  have hF_sub : ∀ β : ℤ × ℤ → Bool, F_lo β ∪ F_hi β ⊆ BBox2 := fun β z hz ↦
    (Finset.mem_union.mp hz).elim
      (fun h1 ↦ Finset.mem_union_left _ (mem_redFreeLatticeFinset_iff_mem_region.mp h1).1)
      (fun h2 ↦ let ⟨_, hy, hyz⟩ := Finset.mem_image.mp h2; hyz ▸ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_redFreeLatticeFinset_iff_mem_region.mp hy).1))
  let A_badR : Set ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) :=
    {v | v.1 ∈ H_loᶜ ∩ H_hiᶜ ∧ ∃ z ∈ F_lo v.1 ∪ F_hi v.1, v.2 z = true}
  have hA_badR_meas : MeasurableSet A_badR := by
    rw [show A_badR = (Prod.fst ⁻¹' (H_loᶜ ∩ H_hiᶜ)) ∩ ⋃ z ∈ BBox2,
        (Prod.fst ⁻¹' ({β | z ∈ F_lo β} ∪
          {β | reflectY z ∈ F_lo (fun w ↦ β (reflectY w))})) ∩
        ((fun v : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ v.2 z) ⁻¹' {true}) by
      ext ⟨β, βR⟩
      simp only [A_badR, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
        Set.mem_union, Set.mem_singleton_iff, exists_prop]
      refine ⟨fun ⟨hH, z, hzF, hzR⟩ ↦ ⟨hH, z, hF_sub β hzF, (Finset.mem_union.mp hzF).elim
          Or.inl (fun h2 ↦ let ⟨_, hy, hyz⟩ := Finset.mem_image.mp h2
            Or.inr (by rw [← hyz]; simpa using hy)), hzR⟩,
        fun ⟨hH, z, _, hzF, hzR⟩ ↦ ⟨hH, z, hzF.elim (Finset.mem_union_left _) fun h2 ↦
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h2, reflectY_reflectY z⟩), hzR⟩⟩]
    refine ((hH_lo_meas.compl.inter hH_hi_meas.compl).preimage measurable_fst).inter
      (Finset.measurableSet_biUnion BBox2 fun z _ ↦ MeasurableSet.inter
        (((measurableSet_mem_redFreeLatticeFinset z).union
          ((measurableSet_mem_redFreeLatticeFinset (reflectY z)).preimage
            measurable_reflectY_cfg)).preimage measurable_fst)
        ((measurableSet_singleton true).preimage ((measurable_pi_apply z).comp measurable_snd)))
  let W_bd : ℝ := w / p_sub ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1))
  have hbadR_le : (μ_base.prod μ_R).real A_badR ≤ 2 * W_bd * q' := by
    have hterm : ∀ z : ℤ × ℤ, μ_R {βR | βR z = true} = ENNReal.ofReal q' := fun z ↦ by
      dsimp only [μ_R]; rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eval_true,
        ENNReal.ofReal_eq_coe_nnreal hq'_nonneg]; rfl
    have hslice : ∀ β, μ_R (Prod.mk β ⁻¹' A_badR) ≤ ENNReal.ofReal (2 * W_bd * q') := fun β ↦ by
      by_cases hH : β ∈ H_loᶜ ∩ H_hiᶜ
      · have hclo : ((F_lo β).card : ℝ) < W_bd := not_le.mp fun h ↦ hH.1 (Or.inr h)
        have hchi : ((F_hi β).card : ℝ) < W_bd := by
          simpa [F_hi, Finset.card_image_of_injective _ reflectY_injective] using
            not_le.mp fun h ↦ hH.2 (Or.inr h)
        have hcu : ((F_lo β ∪ F_hi β).card : ℝ) ≤ 2 * W_bd :=
          (Nat.cast_le (α := ℝ).mpr (Finset.card_union_le _ _)).trans (by push_cast; linarith)
        rw [show Prod.mk β ⁻¹' A_badR = ⋃ z ∈ F_lo β ∪ F_hi β, {βR | βR z = true} by
          ext; exact ⟨fun ⟨_, hz⟩ ↦ by simpa using hz, fun hz ↦ ⟨hH, by simpa using hz⟩⟩]
        refine (measure_biUnion_finset_le _ _).trans ?_
        simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcu hq'_nonneg)
      · rw [show Prod.mk β ⁻¹' A_badR = ∅ by ext; exact ⟨fun h ↦ hH h.1, False.elim⟩,
          measure_empty]; exact bot_le
    rw [measureReal_def, Measure.prod_apply hA_badR_meas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| (lintegral_mono hslice).trans_eq <|
      by rw [lintegral_const, measure_univ, mul_one]).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hbadR_bd : 2 * W_bd * q' ≤ 4 * a * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w := by
    have heq : 2 * W_bd * q' =
        (2 * a * (B + 1) ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) * w) * (1 / (1 - p)) := by
      dsimp only [W_bd, q', q]; rw [hp_eq, Real.mul_rpow hBp1.le hp_sub_pos.le]
      field_simp [(Real.rpow_pos_of_pos hp_sub_pos _).ne', (by linarith : 1 - p ≠ 0)]
    have hinv : 1 / (1 - p) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (heq ▸ mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
  let E_good : Set ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) := (Prod.fst ⁻¹' (H_loᶜ ∩ H_hiᶜ)) \ A_badR
  have hE_good_meas : MeasurableSet E_good :=
    ((hH_lo_meas.compl.inter hH_hi_meas.compl).preimage measurable_fst).diff hA_badR_meas
  have hE_good_ge : max 0 (1 - 2 * ε - 4 * a * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w) ≤
      (μ_base.prod μ_R).real E_good := by
    refine max_le measureReal_nonneg ?_
    have hfst : (μ_base.prod μ_R).real (Prod.fst ⁻¹' (H_loᶜ ∩ H_hiᶜ)) =
        μ_base.real (H_loᶜ ∩ H_hiᶜ) := by
      rw [← map_measureReal_apply measurable_fst (hH_lo_meas.compl.inter hH_hi_meas.compl),
        Measure.map_fst_prod, measure_univ, one_smul]
    have hdiff := (measureReal_mono
      (Set.subset_sdiff_union (Prod.fst ⁻¹' (H_loᶜ ∩ H_hiᶜ)) A_badR)
      (measure_ne_top (μ_base.prod μ_R) _)).trans (measureReal_union_le E_good A_badR)
    linarith [hH_compl_ge, hbadR_le, hbadR_bd]
  let N_sprink : ℕ := ⌊C_sub / p_sub⌋₊
  let F_sprink : Finset (ℤ × ℤ) := (Finset.Icc 1 N_sprink).image (fun x : ℕ ↦ ((x : ℤ), 0))
  have hF_sprink_card : F_sprink.card = N_sprink := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by have := (Prod.mk.inj h).1; omega),
      Nat.card_Icc]; omega
  let A_sprink : Set (ℤ × ℤ → Bool) := {β | ∃ z ∈ F_sprink, β z = true}
  have hA_sprink_meas : MeasurableSet A_sprink := by
    rw [show A_sprink = ⋃ z ∈ F_sprink, (fun β ↦ β z) ⁻¹' {true} by ext; simp [A_sprink]]
    exact Finset.measurableSet_biUnion F_sprink fun z _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply z)
  have hsprob_ge : p_sub ≤ (sprinklingProb p₁U p₂U : ℝ) := by
    rw [coe_sprinklingProb (hp₁_le_p : p₁U ≤ p₂U) hp₁_lt,
      show (p₂U : ℝ) - (p₁U : ℝ) = p_sub from by dsimp only [p₂U, p₁U, p₁]; linarith]
    exact (le_div_iff₀ (sub_pos.mpr hp₁_lt)).mpr
      (mul_le_of_le_one_right hp_sub_pos.le (sub_le_self 1 (mul_nonneg hB.le hp_sub_pos.le)))
  have hA_sprink_ge : 1 - Real.exp (-C_sub / 2) ≤ μ_s.real A_sprink := by
    have hex_ge := bernoulliHomMeasure_real_exists_true_ge (sprinklingProb p₁U p₂U) F_sprink
    have hpN : C_sub / 2 ≤ p_sub * (N_sprink : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (show C_sub / p_sub - 1 ≤ (N_sprink : ℝ) by
        linarith [Nat.lt_floor_add_one (C_sub / p_sub)]) hp_sub_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_sub_pos.ne'] at hmul; linarith
    have hprod_ge : C_sub / 2 ≤ (sprinklingProb p₁U p₂U : ℝ) * F_sprink.card := by
      rw [hF_sprink_card]
      exact hpN.trans (mul_le_mul_of_nonneg_right hsprob_ge (Nat.cast_nonneg _))
    have hexp_le := Real.exp_le_exp.mpr (show -(sprinklingProb p₁U p₂U : ℝ) * F_sprink.card ≤
      -C_sub / 2 by rw [neg_mul]; linarith)
    dsimp only [μ_s, A_sprink] at hex_ge ⊢; linarith
  let Ωspr := ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))
  let G₁ : Set Ωspr := (fun w : Ωspr ↦ w.1.2) ⁻¹' A_sprink
  let G₂ : Set Ωspr := (fun w : Ωspr ↦ (w.1.1, w.2.1)) ⁻¹' E_good
  have hmul_inter : μ_spr.real (G₁ ∩ G₂) = μ_spr.real G₁ * μ_spr.real G₂ := by
    have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_sprinkling_sprinklingCouplingMeasure p₁U p₂U q'U)) A_sprink _ hA_sprink_meas
      (hE_good_meas.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    change μ_spr (G₁ ∩ G₂) = μ_spr G₁ * μ_spr G₂ at hind
    rw [measureReal_def, measureReal_def, measureReal_def, hind, ENNReal.toReal_mul]
  have hG₁_eq : μ_spr.real G₁ = μ_s.real A_sprink := by
    have hm1 : Measurable (fun w : Ωspr ↦ w.1.2) := measurable_snd.comp measurable_fst
    rw [show G₁ = (fun w : Ωspr ↦ w.1.2) ⁻¹' A_sprink from rfl,
      ← map_measureReal_apply hm1 hA_sprink_meas, map_snd_fst_sprinklingCouplingMeasure]
  have hG₂_eq : μ_spr.real G₂ = (μ_base.prod μ_R).real E_good := by
    have hm2 : Measurable (fun w : Ωspr ↦ (w.1.1, w.2.1)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    rw [show G₂ = (fun w : Ωspr ↦ (w.1.1, w.2.1)) ⁻¹' E_good from rfl,
      ← map_measureReal_apply hm2 hE_good_meas, map_fst_pair_sprinklingCouplingMeasure]
  have hG_sub : G₁ ∩ G₂ ⊆
      sprinklingGrowthMap ⁻¹' {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)} := by
    rintro ⟨⟨β_base, β_sprink⟩, ⟨β_R, coin⟩⟩ ⟨⟨z₀, hz₀_mem, hz₀_true⟩, h2⟩
    dsimp only at hz₀_true
    rcases Finset.mem_image.mp hz₀_mem with ⟨x₀, hx₀_Icc, rfl⟩
    have hx₀_le : (x₀ : ℝ) ≤ C_sub / p_sub := le_trans
      (by exact_mod_cast (Finset.mem_Icc.mp hx₀_Icc).2)
      (Nat.floor_le (div_nonneg hC.le hp_sub_pos.le))
    have havoid : ∀ z ∈ F_lo β_base ∪ F_hi β_base,
        (sprinklingGrowthMap ((β_base, β_sprink), (β_R, coin))).1 z ≠ .red := fun z hz hred ↦ by
      simp only [sprinklingGrowthMap_apply, blueFirstCombine_apply] at hred
      split_ifs at hred with hb hr_b; exact h2.2 ⟨h2.1, z, hz, hr_b⟩
    have hno_red := no_red_axis_of_blocking_avoid_red hr' hp_sub_pos hp_sub_1 ℓ_max hprot coin
      (β_base := β_base)
      (fun z hz ↦ by simp [sprinklingGrowthMap_apply, blueFirstCombine_apply, hz])
      (by_contra fun hnot ↦ h2.1.1 (Or.inl hnot)) (by_contra fun hnot ↦ h2.1.2 (Or.inl hnot))
      havoid
    exact eventuallyBlue_mono_r hr' (min_le_left r 1) (eventuallyBlue_of_axis_seed_and_no_red hr'
      coin hx₀_le (by simp [sprinklingGrowthMap_apply, blueFirstCombine_apply, hz₀_true])
      fun x hx0 hxx₀ ↦ hno_red x
        (by linarith [div_nonneg hC.le hp_sub_pos.le, (by exact_mod_cast hx0 : (0 : ℝ) ≤ x)])
        (le_trans (by exact_mod_cast hxx₀) hx₀_le))
  refine (mul_le_mul hA_sprink_ge hE_good_ge (le_max_left _ _) measureReal_nonneg).trans ?_
  rw [← hG₁_eq, ← hG₂_eq, ← hmul_inter]
  refine (measureReal_mono hG_sub (measure_ne_top _ _)).trans_eq ?_
  rw [← map_measureReal_apply measurable_sprinklingGrowthMap
      (measurableSet_eventuallyBlue leftwardNbhd (ballL1 ρ) hr (0, 0)),
    map_sprinklingGrowthMap_sprinklingCouplingMeasure (p₁U := p₁U) (p₂U := p₂U)
      (q'U := q'U) (p₂ := p) (q := q) (hp₁_le_p : p₁U ≤ p₂U) hp₁_lt (by linarith) rfl rfl]

end SprinklingLowerBound

section Theorem1Part3AndFullTheorem1

private lemma nhdsWithin_Ioi_zero_neBot' : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)

private lemma growthMeasure_real_eventuallyBlue_le_one {ρ : ℕ} (r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
        {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)} ≤ 1 := by
  filter_upwards [eventually_mem_nhdsWithin,
    tendsto_id_nhdsWithin.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (tendsto_q_nhdsWithin ρ a).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with p hp_mem hp_half hq_half
  have := isProbabilityMeasure_growthMeasure (Set.mem_Ioi.mp hp_mem).le
    (mul_nonneg ha (Real.rpow_nonneg (Set.mem_Ioi.mp hp_mem).le _)) (by linarith)
  exact measureReal_le_one

private lemma exists_redFree_base {ρ : ℕ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r) :
    let r' := min r 1; let α := r' / (4 * (ρ : ℝ)); let αBar := r' / (2 * (ρ : ℝ))
    let m := ⌈2 / α⌉₊ + 1; let σCone := sigmaConst α m + blockingG α m 1 / α + 1
    2 / α < (m : ℝ) ∧ ∃ B > 0, ∀ ε > 0,
      let P : ℝ → ℝ → Prop := fun C w ↦ ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ →
        B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p → ∀ ℓ_max : ℕ,
          p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
            let L := p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
            let R_strip := 3 * C * (ρ : ℝ) / (r' * p ^ (1 / ((ρ : ℝ) + 1)))
            (bernoulliHomMeasure (ℤ × ℤ) BpU).real
              {ω | (¬ ∃ k : ℤ, |(k : ℝ)| ≤ R_strip ∧
                  blockingUpToBoolInd L α αBar m ρ ℓ_max k ω) ∨
                w / p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤
                  ((redFreeLatticeFinset (blockingUpToBoolInd L α αBar m ρ ℓ_max)
                    L R_strip σCone ω).card : ℝ)} < ε
      (∀ C > 0, ∃ w > 0, P C w) ∧ (∀ w > 0, ∃ C > 0, P C w) := by
  let r' := min r 1; have hr' : 0 < r' := lt_min hr zero_lt_one
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  let α := r' / (4 * (ρ : ℝ)); let αBar := r' / (2 * (ρ : ℝ)); let m := ⌈2 / α⌉₊ + 1
  let σCone := sigmaConst α m + blockingG α m 1 / α + 1
  have hα : 0 < α := by positivity
  have hαBar : α < αBar := div_lt_div_of_pos_left hr' (by positivity) (by linarith)
  have hm : 2 / α < (m : ℝ) := by have := Nat.le_ceil (2 / α); push_cast [m]; linarith
  have hσ : 0 ≤ σCone := by
    have hm2 := (div_lt_iff₀' hα).mp hm
    have := sigmaConst_pos hm2 hα; have := blockingG_pos hm2 1; dsimp only [σCone]; positivity
  obtain ⟨B₀, _, hcount⟩ := red_free_lattice_count_rho hρ hα hαBar hm hr' hσ
  exact ⟨hm, max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1),
    fun ε hε ↦ hcount (max B₀ 1) (le_max_left B₀ 1) ε hε⟩

/-- Lower bound for `thm:1vrho(3)`: for `1 ≤ ρ`, `r > 0`, and `a > 0`,
`liminf_{p → 0⁺} P_{p, a p^{1 + ρ/(ρ+1)}}(0 is eventually blue) > 0` when `B = {unitE1}`. -/
theorem liminf_eventuallyBlue_oneVsRho_pos {ρ : ℕ} (hρ : 1 ≤ ρ) {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) :
    0 < Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
      {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) := by
  have := nhdsWithin_Ioi_zero_neBot'
  obtain ⟨hm, B, hB, hcount⟩ := exists_redFree_base hρ hr
  let w : ℝ := 1 / (16 * a * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)))
  obtain ⟨C_sub, hC_sub, hred_free⟩ := (hcount (1 / 8) (by norm_num)).2 w (by positivity)
  have hbound := sprinkling_blue_lower_bound hρ hr ha hB hC_sub (by positivity) hred_free hm
  have hcoeff_eq : 4 * a * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w = 1 / 4 := by
    have hpow : (B + 1) ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≠ 0 := by positivity
    dsimp only [w]; field_simp [ha.ne', hpow]; ring
  rw [hcoeff_eq] at hbound
  have hc_pos : 0 < (1 - Real.exp (-C_sub / 2)) * max 0 (1 - 2 * (1 / 8 : ℝ) - 1 / 4) := by
    norm_num [sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -C_sub / 2 < 0))]
  exact lt_of_lt_of_le hc_pos (Filter.le_liminf_of_le (Filter.isBoundedUnder_of_eventually_le
    (growthMeasure_real_eventuallyBlue_le_one r ha.le)).isCoboundedUnder_ge hbound)

/-- Convergence of the `liminf` in `thm:1vrho(3)` as `a → 0⁺`:
for `1 ≤ ρ` and `r > 0`, `liminf_{p → 0⁺} P_{p, a p^{1 + ρ/(ρ+1)}}(0 is eventually blue) → 1`
as `a → 0⁺` when `B = {unitE1}`. -/
theorem tendsto_liminf_eventuallyBlue_oneVsRho_one {ρ : ℕ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun a ↦ Filter.liminf (fun p ↦
        (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
          {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have := nhdsWithin_Ioi_zero_neBot'
  obtain ⟨hm, B, hB, hcount⟩ := exists_redFree_base hρ hr
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  let δ : ℝ := min (η / 4) (1 / 4); have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let ε : ℝ := δ / 2; let C_sub : ℝ := 2 * max 1 (-Real.log δ)
  have hC_sub : 0 < C_sub := by positivity
  have hexp_le : Real.exp (-C_sub / 2) ≤ δ := (Real.exp_le_exp.mpr <| by
    have := le_max_right (1 : ℝ) (-Real.log δ); dsimp only [C_sub]; linarith).trans_eq
    (Real.exp_log hδ)
  obtain ⟨w, hw, hred_free⟩ := (hcount ε (half_pos hδ)).1 C_sub hC_sub
  let a₀ : ℝ := δ / (4 * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w)
  refine ⟨a₀, by positivity, fun {a} ha_mem ha_dist ↦ ?_⟩
  have ha : 0 < a := Set.mem_Ioi.mp ha_mem
  have ha_lt : a < a₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ha] at ha_dist
  have ha_coeff : 4 * a * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w ≤ δ := by
    have heq : 4 * a₀ * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w = δ := by
      dsimp only [a₀]
      field_simp [hw.ne', (by positivity : (B + 1) ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≠ 0)]
    nlinarith [show 0 ≤ 4 * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w by positivity]
  have hbound := sprinkling_blue_lower_bound hρ hr ha hB hC_sub hw hred_free hm
  let f : ℝ → ℝ := fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
    {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)}
  have hle1_ev := growthMeasure_real_eventuallyBlue_le_one (ρ := ρ) r ha.le
  have hlim_le : Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) ≤ 1 := Filter.liminf_le_of_le
    (Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg))
    fun _ hb ↦ let ⟨_, hp1, hp2⟩ := (hb.and hle1_ev).exists; hp2.trans' hp1
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _; have hδη : δ ≤ η / 4 := min_le_left _ _
  have h4 : (1 - δ) * (1 - 2 * δ) ≤ (1 - Real.exp (-C_sub / 2)) *
      max 0 (1 - 2 * ε - 4 * a * (B + 1) ^ (1 + (ρ : ℝ) / (ρ + 1)) * w) :=
    mul_le_mul (by linarith) (le_trans (by dsimp only [ε]; linarith) (le_max_right _ _))
      (by linarith) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hlim_ge : 1 - 3 * δ ≤ Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) := le_trans
    (le_trans (by nlinarith [sq_nonneg δ]) h4)
    (Filter.le_liminf_of_le (Filter.isBoundedUnder_of_eventually_le hle1_ev).isCoboundedUnder_ge
      hbound)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma growthMeasure_real_blue_nearestNeighbors_eq (r a p : ℝ) :
    (growthMeasure p (a * p ^ (3 / 2 : ℝ))).real
        {u | eventuallyBlue leftwardNbhd {unitE1, -unitE1, unitE2, -unitE2} r u.1 u.2 (0, 0)} =
      (growthMeasure p (a * p ^ (1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1)))).real
        {u | eventuallyBlue leftwardNbhd (ballL1 1) r u.1 u.2 (0, 0)} := by
  rw [show (3 / 2 : ℝ) = 1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) by norm_num]
  congr 2; ext u; exact (eventuallyBlue_ballL1_one_iff leftwardNbhd r u.1 u.2 (0, 0)).symm

/-- Nearest-neighbor (`ρ = 1`) specialization of `thm:1vrho(3)`: for `B = {unitE1}`,
`R = {unitE1, -unitE1, unitE2, -unitE2}`, `r > 0`, and `q = a * p ^ (3 / 2)` (`a > 0`),
`liminf_{p → 0⁺} P(0 is eventually blue) > 0`. -/
theorem liminf_eventuallyBlue_nearestNeighbors_pos {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    0 < Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (3 / 2 : ℝ))).real
      {u | eventuallyBlue leftwardNbhd {unitE1, -unitE1, unitE2, -unitE2} r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) := by
  simp_rw [growthMeasure_real_blue_nearestNeighbors_eq]
  exact liminf_eventuallyBlue_oneVsRho_pos (ρ := 1) le_rfl hr ha

/-- Nearest-neighbor (`ρ = 1`) convergence of the `liminf` in `thm:1vrho(3)` as `a → 0⁺`:
for `B = {unitE1}`, `R = {unitE1, -unitE1, unitE2, -unitE2}`, and `r > 0`,
`liminf_{p → 0⁺} P_{p, a p^{3/2}}(0 is eventually blue) → 1` as `a → 0⁺`. -/
theorem tendsto_liminf_eventuallyBlue_nearestNeighbors_one {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun a ↦ Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (3 / 2 : ℝ))).real
      {u | eventuallyBlue leftwardNbhd {unitE1, -unitE1, unitE2, -unitE2} r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  simp_rw [growthMeasure_real_blue_nearestNeighbors_eq]
  exact tendsto_liminf_eventuallyBlue_oneVsRho_one (ρ := 1) le_rfl hr

/-- Full `Theorem 1` (`thm:1vrho`, `main.tex` lines 318-336) for all `1 ≤ ρ` and `r > 0`:
1. Almost sure eventual nonemptiness of every site whenever `unitE1 ∈ B` and `0 < p + q`.
2. For `B = horizNbhd τ` (`1 ≤ τ`) and `q = a * p ^ (1 + ρ / (ρ + 1))`, `limsup_{p → 0⁺}` of
   `P(0 is eventually blue)` is strictly `< 1` for all `a > 0` and tends to `0` as `a → ∞`.
3. For `B = leftwardNbhd` and `q = a * p ^ (1 + ρ / (ρ + 1))`, `liminf_{p → 0⁺}` of
   `P(0 is eventually blue)` is strictly `> 0` for all `a > 0` and tends to `1` as `a → 0⁺`. -/
theorem thm_1vrho {ρ : ℕ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r) :
    (∀ (B : Finset (ℤ × ℤ)), unitE1 ∈ B → ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → p + q ≤ 1 →
        0 < p + q → ∀ᵐ u ∂(growthMeasure p q),
          ∀ x : ℤ × ℤ, eventuallyNonempty B (ballL1 ρ) r u.1 u.2 x) ∧
    (∀ {τ : ℕ}, 1 ≤ τ →
      (∀ {a : ℝ}, 0 < a →
        Filter.limsup (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
          {u | eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
          (nhdsWithin 0 (Set.Ioi 0)) < 1) ∧
      Filter.Tendsto (fun a ↦ Filter.limsup (fun p ↦
          (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
            {u | eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop (nhds 0)) ∧
    ((∀ {a : ℝ}, 0 < a →
        0 < Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
          {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)})
          (nhdsWithin 0 (Set.Ioi 0))) ∧
      Filter.Tendsto (fun a ↦ Filter.liminf (fun p ↦
          (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
            {u | eventuallyBlue leftwardNbhd (ballL1 ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :=
  ⟨fun _ hb _ _ hp hq hpq hpos ↦ ae_forall_eventuallyNonempty_ballL1 hρ hr hb hp hq hpq hpos,
   fun hτ ↦ ⟨fun ha ↦ limsup_eventuallyBlue_oneVsRho_lt_one hρ hτ hr ha,
     tendsto_limsup_eventuallyBlue_oneVsRho_zero hρ hτ hr⟩,
   ⟨fun ha ↦ liminf_eventuallyBlue_oneVsRho_pos hρ hr ha,
    tendsto_liminf_eventuallyBlue_oneVsRho_one hρ hr⟩⟩

/-- Concrete non-vacuity witness for `BlueWins`: for `1 ≤ ρ` and `r = 1 / 2`, an explicit
configuration `ω₀` with `.blue` at `(1, 0)` and `.red` at `(0, 3 * ρ)` keeps `[0, 1] × {0}` free
of `.red` at time `1` (`eventuallyBlue_of_axis_seed_and_no_red`), and
`growthMeasure (1 / 2) (1 / 4)` assigns `eventuallyBlue leftwardNbhd (ballL1 ρ) (1 / 2)`
at `(0, 0)` probability strictly in `(0, 1)`. -/
theorem exists_blueWins_nonvacuity_witness {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ∃ (ω₀ : ℤ × ℤ → SiteColor),
      ω₀ (1, 0) = .blue ∧ ω₀ (0, 3 * (ρ : ℤ)) = .red ∧
      (∀ coin : ℤ × ℤ → Bool,
        (∀ x : ℤ, 0 ≤ x → x ≤ 1 →
          stateAt leftwardNbhd (ballL1 ρ) (1 / 2) ω₀ coin 1 (x, 0) ≠ .red) ∧
        eventuallyBlue leftwardNbhd (ballL1 ρ) (1 / 2) ω₀ coin (0, 0)) ∧
      0 < (growthMeasure (1 / 2) (1 / 4)).real
        {u | eventuallyBlue leftwardNbhd (ballL1 ρ) (1 / 2) u.1 u.2 (0, 0)} ∧
      (growthMeasure (1 / 2) (1 / 4)).real
        {u | eventuallyBlue leftwardNbhd (ballL1 ρ) (1 / 2) u.1 u.2 (0, 0)} < 1 := by
  let ω₀ : ℤ × ℤ → SiteColor :=
    fun z ↦ if z = (1, 0) then .blue else if z = (0, 3 * (ρ : ℤ)) then .red else .empty
  have hne_pt : ((0 : ℤ), 3 * (ρ : ℤ)) ≠ (1, 0) := fun h ↦ by have := (Prod.mk.inj h).1; omega
  have hnoRed : ∀ coin : ℤ × ℤ → Bool, ∀ x : ℤ, 0 ≤ x → x ≤ 1 →
      stateAt leftwardNbhd (ballL1 ρ) (1 / 2) ω₀ coin 1 (x, 0) ≠ .red := fun coin x _ _ hred ↦ by
    obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _⟩ :=
      exists_red_chain_of_stateAt_eq_red (show (0 : ℝ) < 1 / 2 by norm_num) zero_le_one hred
    have hch_y := isChain_abs_snd_sub_le_of_subset_ballL1 (le_refl (ballL1 ρ)) hch
    have hhead_y : (γ.head hγ).2 = 3 * (ρ : ℤ) := by
      dsimp only [ω₀] at hhead; split_ifs at hhead with h1 h2; simp [h2]
    have hdiff_aux : ∀ (l : List (ℤ × ℤ)) (hl : l ≠ []),
        l.IsChain (fun u v : ℤ × ℤ ↦ |v.2 - u.2| ≤ (ρ : ℤ)) →
        |(l.getLast hl).2 - (l.head hl).2| ≤ ((l.length - 1 : ℕ) : ℤ) * (ρ : ℤ) := by
      intro l hl hcl; induction l with
      | nil => exact absurd rfl hl
      | cons a rest ih => cases rest with
        | nil => simp
        | cons b rs =>
          rw [List.isChain_cons_cons] at hcl
          have ih' := ih (List.cons_ne_nil b rs) hcl.2; rw [List.head_cons] at ih'
          have htri := abs_sub_le ((b :: rs).getLast (List.cons_ne_nil b rs)).2 b.2 a.2
          rw [List.getLast_cons (List.cons_ne_nil b rs), List.head_cons,
            show ((a :: b :: rs).length - 1 : ℕ) = (b :: rs).length - 1 + 1 from rfl]
          push_cast; linarith [hcl.1, ih', htri]
    have hdiff := hdiff_aux γ hγ hch_y
    rw [hhead_y, hlast, zero_sub, abs_neg, abs_of_pos (by omega : 0 < 3 * (ρ : ℤ))] at hdiff
    have : ((γ.length - 1 : ℕ) : ℤ) * (ρ : ℤ) ≤ 2 * (ρ : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans hlen (by norm_num)) (by omega)
    omega
  have := isProbabilityMeasure_siteColorLaw (p := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have := isProbabilityMeasure_growthMeasure (p := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have hinit_le : ∀ {c : SiteColor} {S : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool))},
      {u | u.1 (0, 0) = c} ⊆ S →
      (siteColorLaw (1 / 2) (1 / 4) {c}).toReal ≤ (growthMeasure (1 / 2) (1 / 4)).real S := by
    intro c S hsub; refine le_trans ?_ (measureReal_mono hsub (measure_ne_top _ _))
    rw [show {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | u.1 (0, 0) = c} =
        {ω : ℤ × ℤ → SiteColor | ω (0, 0) = c} ×ˢ Set.univ from by ext u; simp,
      measureReal_def, growthMeasure_def, Measure.prod_prod, measure_univ, mul_one,
      show {ω : ℤ × ℤ → SiteColor | ω (0, 0) = c} = (fun ω ↦ ω (0, 0)) ⁻¹' {c} from rfl,
      ← Measure.map_apply (measurable_pi_apply (0, 0)) (measurableSet_singleton c),
      initConfigMeasure_def, Measure.infinitePi_map_eval]
  let EB : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) :=
    {u | eventuallyBlue leftwardNbhd (ballL1 ρ) (1 / 2) u.1 u.2 (0, 0)}
  let ER : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) :=
    {u | eventuallyRed leftwardNbhd (ballL1 ρ) (1 / 2) u.1 u.2 (0, 0)}
  have hb_ge : (1 / 2 : ℝ) ≤ (growthMeasure (1 / 2) (1 / 4)).real EB := by
    simpa [siteColorLaw_blue] using hinit_le (c := .blue) fun _ h ↦ eventuallyBlue_of_init h
  have hr_ge : (1 / 4 : ℝ) ≤ (growthMeasure (1 / 2) (1 / 4)).real ER := by
    simpa [siteColorLaw_red] using hinit_le (c := .red) fun _ h ↦ eventuallyRed_of_init h
  have hsum : (growthMeasure (1 / 2) (1 / 4)).real EB +
      (growthMeasure (1 / 2) (1 / 4)).real ER ≤ 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr fun _ hb hr' ↦
        not_eventuallyBlue_and_eventuallyRed (by norm_num : (0 : ℝ) < 1 / 2) ⟨hb, hr'⟩)
      (measurableSet_eventuallyRed leftwardNbhd (ballL1 ρ) (by norm_num) (0, 0))]
    exact measureReal_le_one
  refine ⟨ω₀, by simp [ω₀], by simp [ω₀, hne_pt], fun coin ↦ ⟨hnoRed coin,
    eventuallyBlue_of_axis_seed_and_no_red (by norm_num) coin (x₀ := 1) le_rfl (by simp [ω₀])
      fun x hx0 hxx1 ↦ by simpa using hnoRed coin x hx0 (by simpa using hxx1)⟩,
    by linarith, by linarith⟩

end Theorem1Part3AndFullTheorem1

end Papers.arxiv_2405_14723
