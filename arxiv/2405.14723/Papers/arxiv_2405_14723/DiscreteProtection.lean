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

public import Papers.arxiv_2405_14723.DiscreteBlockingLemmas

/-!
# Two-Sided Discrete Protection Lemmas

Proves the finite-time protection lemmas on the `x`-axis (`protection_from_below_lemma` and
`protection_lemma`) using rescaled blocking and transposed blocking configurations up to scale
`L = p ^ (-ρ / (ρ + 1))`.

## Main declarations

- `Papers.arxiv_2405_14723.exists_blocking_scale_threshold`
- `Papers.arxiv_2405_14723.protection_from_below_lemma`
- `Papers.arxiv_2405_14723.protection_lemma`

## Source correspondence

Corresponds to `main.tex` (Section 3.2, lines 800-904, and
Section 4, lines 1052-1054; `r ≤ 1` matches line 510, generalized from `ρ = 1` to `ρ ≥ 1` with
speed-of-light strip radius `2C/p + Cρ/(rp) ≤ 3Cρ/(rp)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

section ProtectionLemmas
/-- Threshold `p₀` yielding scale `L ≥ blockingMinScale` and max layer `ℓ_max`. -/
lemma exists_blocking_scale_threshold {ρ m : ℕ} (hρ : 1 ≤ ρ) {r α αBar C : ℝ}
    (_hr : 0 < r) (hα : 0 < α) (_hαBar : α < αBar) (_hαBar_r : αBar < r / (ρ : ℝ))
    (hm : 2 / α < (m : ℝ)) (hC : 0 < C) : ∃ p₀ > 0, ∀ p : ℝ, 0 < p → p ≤ p₀ →
      let L := p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))
      blockingMinScale α αBar m ρ r ≤ L ∧ ∃ ℓ_max : ℕ, C / p < L * blockingG α m ℓ_max ∧
        L * blockingG α m ℓ_max ≤ compLambda α m * (C / p) ∧
        layerBaseY L α m (ℓ_max + 1) - 1 < rescale L (sigmaConst α m) := by
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm; have hm_pos : (0 : ℝ) < m := (by nlinarith)
  have hlam := one_lt_compLambda hα hm; have hδ := sub_pos.mpr hlam
  have : (1 : ℝ) ≤ (ρ : ℝ) := (by exact_mod_cast hρ); have hρp1 : (0 : ℝ) < (ρ : ℝ) + 1 :=
    (by linarith)
  let q := (ρ : ℝ) / ((ρ : ℝ) + 1); have hq : 0 < q := div_pos (by linarith) hρp1
  let e := (2 * (ρ : ℝ) - 1) / (2 * ((ρ : ℝ) + 1))
  have he : 0 < e := div_pos (by linarith) (by linarith)
  let L₀ := blockingMinScale α αBar m ρ r; have hL₀ := blockingMinScale_pos α αBar m ρ r
  let K₂ := max 9 (16 / (compLambda α m - 1) ^ 2) * (2 * C / α); have hK₂ : 0 < K₂ :=
    mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by positivity)
  let A := (sigmaConst α m / 2) / ((m : ℝ) * Real.sqrt K₂); have := sigmaConst_pos hm2 hα
  have hA : 0 < A := div_pos (by linarith) (mul_pos hm_pos (Real.sqrt_pos.mpr hK₂))
  refine ⟨min (1 / 2) (min (L₀ ^ (-1 / q)) (min ((2 * C / α) ^ ((ρ : ℝ) + 1)) (A ^ (1 / e)))),
    lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos hL₀ _) (lt_min (Real.rpow_pos_of_pos
      (by positivity) _) (Real.rpow_pos_of_pos hA _))), fun p hp hp_le ↦ ?_⟩
  let L := p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)); let M := (2 * C / α) * p ^ (-1 / ((ρ : ℝ) + 1))
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.rpow_le_rpow_of_nonpos hp (le_trans hp_le (le_trans (min_le_right _ _)
      (min_le_left _ _))) (by linarith : (-q) ≤ 0)
    rw [← Real.rpow_mul hL₀.le, show (-1 / q) * (-q) = 1 from by field_simp [hq.ne'],
      Real.rpow_one] at h1; dsimp only [L]; rwa [show -(ρ : ℝ) / ((ρ : ℝ) + 1) = -q from by
        dsimp only [q]; ring]
  have hL_pos := lt_of_lt_of_le hL₀ hL_ge; have hM_ge : 1 ≤ M := by
    have h1 := Real.rpow_le_rpow_of_nonpos hp (le_trans hp_le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hρp1.le : -1 / ((ρ : ℝ) + 1) ≤ 0)
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * C / α), show ((ρ : ℝ) + 1) * (-1 / ((ρ : ℝ) + 1))
      = -1 from by field_simp [hρp1.ne'], Real.rpow_neg_one] at h1
    nlinarith [mul_inv_cancel₀ (by positivity : 2 * C / α ≠ 0), mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2 * C / α)]
  classical
  have hex := pow_unbounded_of_one_lt M hlam; let ℓ_max := Nat.find hex
  have hCp_eq : C / p = L * (α / 2 * M) := by
    have hadd : p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * p ^ (-1 / ((ρ : ℝ) + 1)) = p⁻¹ := by
      rw [← Real.rpow_add hp, show -(ρ : ℝ) / ((ρ : ℝ) + 1) + -1 / ((ρ : ℝ) + 1) = -1 from by
        field_simp [hρp1.ne']; ring, Real.rpow_neg_one]
    dsimp only [L, M]; rw [div_eq_mul_inv, show C * p⁻¹ = (α / 2) * (2 * C / α) *
      (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * p ^ (-1 / ((ρ : ℝ) + 1))) from by
      rw [hadd]; field_simp [hα.ne']]; ring
  have hC_lt : C / p < L * blockingG α m ℓ_max := by
    rw [hCp_eq, blockingG_def]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Nat.find_spec hex) (half_pos hα)) hL_pos
  have hC_ub : L * blockingG α m ℓ_max ≤ compLambda α m * (C / p) := by
    have hℓ1 : 1 ≤ ℓ_max := Nat.pos_of_ne_zero fun h0 ↦ by
      have hs : M < compLambda α m ^ ℓ_max := Nat.find_spec hex; rw [h0, pow_zero] at hs; linarith
    have hm1 : compLambda α m ^ (ℓ_max - 1) ≤ M :=
      le_of_not_gt (Nat.find_min hex (Nat.sub_lt hℓ1 zero_lt_one))
    rw [hCp_eq, blockingG_def, ← Nat.sub_add_cancel hℓ1, pow_succ', show L * (α / 2 *
      (compLambda α m * compLambda α m ^ (ℓ_max - 1))) = compLambda α m * (L * (α / 2 *
        compLambda α m ^ (ℓ_max - 1))) from by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1
      (half_pos hα).le) hL_pos.le) (zero_lt_one.trans hlam).le
  have hsq_le : ((ℓ_max : ℝ) + 1) ^ 2 ≤ K₂ * p ^ (-1 / ((ρ : ℝ) + 1)) := by
    rcases lt_or_ge ℓ_max 3 with hlt3 | hge3
    · have : (ℓ_max : ℝ) ≤ 2 := (by exact_mod_cast (by omega : ℓ_max ≤ 2))
      have : ((ℓ_max : ℝ) + 1) ^ 2 ≤ 9 := (by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ_max])
      exact le_trans (le_trans this (le_mul_of_one_le_right (by norm_num) hM_ge))
        (by dsimp only [K₂, M]; rw [mul_assoc]; gcongr; exact le_max_left _ _)
    · let n := ℓ_max - 1; have := le_of_not_gt (Nat.find_min hex (by omega : n < ℓ_max))
      have := quad_le_one_add_pow hδ.le n
      rw [show 1 + (compLambda α m - 1) = compLambda α m from by ring] at this
      have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast (by omega : 2 ≤ n))
      have hterm : ((n : ℝ) * ((n : ℝ) - 1) / 2) * (compLambda α m - 1) ^ 2 ≤ M := by
        have : 0 ≤ (n : ℝ) * (compLambda α m - 1) := (by positivity); linarith
      have h16 := mul_le_mul_of_nonneg_left hterm
        (by positivity : 0 ≤ 16 / (compLambda α m - 1) ^ 2)
      rw [show (16 / (compLambda α m - 1) ^ 2) * (((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (compLambda α m - 1) ^ 2) = 8 * ((n : ℝ) * ((n : ℝ) - 1)) by field_simp [hδ.ne']; ring]
        at h16
      have : (16 / (compLambda α m - 1) ^ 2) * M ≤ K₂ * p ^ (-1 / ((ρ : ℝ) + 1)) := by
        dsimp only [K₂, M]; rw [mul_assoc]; gcongr; exact le_max_right _ _
      rw [show (ℓ_max : ℝ) + 1 = (n : ℝ) + 2 from by exact_mod_cast (by omega : ℓ_max + 1 = n + 2)]
      nlinarith
  have hℓ_bound : (m : ℝ) * ((ℓ_max : ℝ) + 1) ≤ L * (sigmaConst α m / 2) := by
    have hsqrt := Real.sqrt_le_sqrt hsq_le; rw [Real.sqrt_sq (by positivity), Real.sqrt_mul hK₂.le,
      Real.sqrt_eq_rpow (p ^ (-1 / ((ρ : ℝ) + 1))), ← Real.rpow_mul hp.le,
      show p ^ (-1 / ((ρ : ℝ) + 1) * (1 / 2)) = p ^ e * L from by
        dsimp only [e, L]; rw [← Real.rpow_add hp]; congr 1; field_simp [hρp1.ne']; ring] at hsqrt
    have hpe : p ^ e ≤ A := by
      have h1 := Real.rpow_le_rpow hp.le (le_trans hp_le (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))) he.le
      rwa [← Real.rpow_mul hA.le, show (1 / e) * e = 1 from by field_simp [he.ne'],
        Real.rpow_one] at h1
    have : (m : ℝ) * Real.sqrt K₂ * A = sigmaConst α m / 2 := by
      dsimp only [A]; field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hK₂).ne']
    have := mul_le_mul_of_nonneg_left hsqrt hm_pos.le; have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpe (mul_nonneg hm_pos.le (Real.sqrt_nonneg K₂))) hL_pos.le
    nlinarith
  have hht_lt : layerBaseY L α m (ℓ_max + 1) - 1 < rescale L (sigmaConst α m) := by
    have := layerBaseY_sub_one_lt_sigmaConst hL_pos hm2 hα ℓ_max; have := le_rescale L
      (sigmaConst α m); exact_mod_cast (by linarith :
      ((layerBaseY L α m (ℓ_max + 1) - 1 : ℤ) : ℝ) < (rescale L (sigmaConst α m) : ℝ))
  exact ⟨hL_ge, ℓ_max, hC_lt, hC_ub, hht_lt⟩
private lemma not_mem_cone_of_band {L α : ℝ} {m j : ℕ} (hL_pos : 0 < L) (hα : 0 < α)
    (hm2 : 2 < α * (m : ℝ)) (hlam_pos : 0 < compLambda α m) {yOff : ℤ} {z : ℤ × ℤ}
    (hlo : layerBaseY L α m j - yOff ≤ z.2) (hhi : z.2 ≤ yOff - layerBaseY L α m j)
    (hc : (∃ x₀ : ℝ, ((z.1 : ℝ), (z.2 : ℝ)) ∈
        affineConeDown x₀ (-(yOff : ℝ) - L * blockingG α m 1 / α)) ∨
      (∃ x₁ : ℝ, ((z.1 : ℝ), (z.2 : ℝ)) ∈
        affineConeUp x₁ ((yOff : ℝ) + L * blockingG α m 1 / α))) : False := by
  have : (1 : ℝ) ≤ (layerBaseY L α m j : ℝ) :=
    (by exact_mod_cast one_le_layerBaseY hL_pos hlam_pos j)
  have := div_pos (mul_pos hL_pos (blockingG_pos hm2 1)) hα
  rcases hc with ⟨x₀, h⟩ | ⟨x₁, h⟩
  · have hm := mem_affineConeDown_iff.mp h; have : (layerBaseY L α m j - yOff : ℝ) ≤ (z.2 : ℝ) :=
      (by exact_mod_cast hlo)
    rw [show -(yOff : ℝ) - L * blockingG α m 1 / α = -(yOff : ℝ) - (L * blockingG α m 1 / α) by
      ring] at hm; linarith [abs_nonneg ((z.1 : ℝ) - x₀)]
  · have hm := mem_affineConeUp_iff.mp h; have : (z.2 : ℝ) ≤ (yOff - layerBaseY L α m j : ℝ) :=
      (by exact_mod_cast hhi); linarith [abs_nonneg ((z.1 : ℝ) - x₁)]
private lemma layer_band_subset {L α : ℝ} {m ρ j ℓ_max : ℕ} (hρ : 1 ≤ ρ) (hL_pos : 0 < L)
    (hlam_pos : 0 < compLambda α m) (hj : j ≤ ℓ_max)
    (hht : layerBaseY L α m (ℓ_max + 1) - 1 < rescale L (sigmaConst α m))
    {i : Fin m} {y₀ y : ℤ} (hy1 : boxYLo L α m j i.1 ≤ y₀)
    (hy2 : y₀ + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1) (hly : y₀ ≤ y) (huy : y ≤ y₀ + (ρ : ℤ) - 1) :
    layerBaseY L α m j ≤ y ∧ y < rescale L (sigmaConst α m) := by
  have := layerBaseY_le_boxYLo hL_pos hlam_pos j i.1; have := boxYHi_lt_layerBaseY_succ hL_pos
    hlam_pos j i.2
  have : layerBaseY L α m (j + 1) ≤ layerBaseY L α m (ℓ_max + 1) := by
    by_cases hlt : j < ℓ_max
    · exact layerBaseY_le_of_le hL_pos hlam_pos (by omega : j + 1 ≤ ℓ_max + 1)
    · obtain rfl : j = ℓ_max := le_antisymm hj (not_lt.mp hlt); exact le_rfl
  have : (1 : ℤ) ≤ (ρ : ℤ) := (by exact_mod_cast hρ); omega
private lemma layerBaseY_lt_rescale_sigmaConst {L α : ℝ} {m ℓ_max : ℕ} (hL_pos : 0 < L)
    (hlam_pos : 0 < compLambda α m) (hm_pos : 0 < m)
    (hht : layerBaseY L α m (ℓ_max + 1) - 1 < rescale L (sigmaConst α m)) :
    layerBaseY L α m ℓ_max < rescale L (sigmaConst α m) := by
  have := boxYHi_lt_layerBaseY_succ hL_pos hlam_pos ℓ_max (Nat.sub_lt hm_pos zero_lt_one)
  have := layerBaseY_le_boxYLo hL_pos hlam_pos ℓ_max (m - 1); have := boxYLo_le_boxYHi hL_pos
    hlam_pos ℓ_max (m - 1); omega
private lemma simultaneous_protection_of_scale {ρ m K K' : ℕ} (hρ : 1 ≤ ρ) {r α αBar L T : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ))
    (hm : 2 / α < (m : ℝ)) (hL : blockingMinScale α αBar m ρ r ≤ L) (ℓ_max : ℕ)
    (hT : T < L * blockingG α m ℓ_max)
    (hht : layerBaseY L α m (ℓ_max + 1) - 1 < rescale L (sigmaConst α m))
    (x : Fin K → ℝ) (x' : Fin K' → ℝ) {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    (hsuc_lo : ∀ k : Fin K, IsSuccessfulBlockingUpTo L α αBar m ρ ℓ_max
      (rescale L (x k), -rescale L (sigmaConst α m)) ω)
    (hsuc_hi : ∀ k' : Fin K', IsSuccessfulTransBlockingUpTo L α αBar m ρ ℓ_max
      (rescale L (x' k'), rescale L (sigmaConst α m)) ω)
    (hred : ∀ z : ℤ × ℤ, ω z = .red →
      (∃ k : Fin K, ((z.1 : ℝ), (z.2 : ℝ)) ∈
        affineConeDown (L * x k) (-(rescale L (sigmaConst α m) : ℝ) - L * blockingG α m 1 / α)) ∨
      (∃ k' : Fin K', ((z.1 : ℝ), (z.2 : ℝ)) ∈
        affineConeUp (L * x' k') ((rescale L (sigmaConst α m) : ℝ) + L * blockingG α m 1 / α))) :
    ∀ t : ℝ, t ≤ T → ∀ z : ℤ × ℤ, layerBaseY L α m ℓ_max - rescale L (sigmaConst α m) ≤ z.2 →
      z.2 ≤ rescale L (sigmaConst α m) - layerBaseY L α m ℓ_max →
      stateAt leftwardNbhd (ballL1 ρ) r ω coin t z ≠ .red := by
  let yOff := rescale L (sigmaConst α m)
  have hL_pos := lt_of_lt_of_le (blockingMinScale_pos α αBar m ρ r) hL
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam_pos := zero_lt_one.trans (one_lt_compLambda hα hm); have hind : ∀ j ≤ ℓ_max,
      (∀ t < L * (blockingG α m j + actWidth α αBar m j) + 1, ∀ z : ℤ × ℤ,
        layerBaseY L α m j - yOff ≤ z.2 → z.2 ≤ yOff - layerBaseY L α m j →
        stateAt leftwardNbhd (ballL1 ρ) r ω coin t z ≠ .red) ∧
      (∀ k : Fin K, ∀ i : Fin m, ∃ y₀ : ℤ, boxYLo L α m j i.1 ≤ y₀ ∧
        y₀ + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1 ∧ ∀ z ∈ rectBox (rescale L (x k) + boxXLo L α m j i.1)
          (rescale L (x k) + boxXHi L α m j i.1) (-yOff + y₀) (-yOff + y₀ + (ρ : ℤ) - 1),
          stateAt leftwardNbhd (ballL1 ρ) r ω coin (boxSpanTime L α αBar m j) z = .blue) ∧
      (∀ k' : Fin K', ∀ i : Fin m, ∃ y₀ : ℤ, boxYLo L α m j i.1 ≤ y₀ ∧
        y₀ + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1 ∧
        ∀ z ∈ rectBox (rescale L (x' k') + boxXLo L α m j i.1)
          (rescale L (x' k') + boxXHi L α m j i.1) (-yOff + y₀) (-yOff + y₀ + (ρ : ℤ) - 1),
          stateAt leftwardNbhd (ballL1 ρ) r ω coin
            (boxSpanTime L α αBar m j) (reflectY z) = .blue) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hno_red : ∀ t < L * (blockingG α m j + actWidth α αBar m j) + 1, ∀ z : ℤ × ℤ,
          layerBaseY L α m j - yOff ≤ z.2 → z.2 ≤ yOff - layerBaseY L α m j →
          stateAt leftwardNbhd (ballL1 ρ) r ω coin t z ≠ .red := by
        intro t ht z hz_lo hz_hi hstate; by_cases ht0 : t ≤ 0
        · rw [stateAt_of_nonpos leftwardNbhd (ballL1 ρ) hr _ _ ht0] at hstate
          rcases hred z hstate with ⟨k, hk⟩ | ⟨k', hk'⟩
          · exact not_mem_cone_of_band hL_pos hα hm2 hlam_pos hz_lo hz_hi (Or.inl ⟨_, hk⟩)
          · exact not_mem_cone_of_band hL_pos hα hm2 hlam_pos hz_lo hz_hi (Or.inr ⟨_, hk'⟩)
        have ht_nn : 0 ≤ t := (lt_of_not_ge ht0).le
        obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _, _, _, _, _, ⟨_, hnb⟩⟩ :=
          exists_red_chain_of_stateAt_eq_red hr ht_nn hstate
        have := redChain_len_mul_r_le hr ht_nn hlen
        rcases hred (γ.head hγ) hhead with ⟨k₀, hk₀⟩ | ⟨k₀', hk₀'⟩
        · choose y hyl hyh hyb using fun j' (hj' : j' < j) (i : Fin m) ↦
            (ih j' hj' (le_trans (Nat.le_of_lt hj') hj)).2.1 k₀ i
          have := redChain_time_ge_of_avoids_strips (c := (rescale L (x k₀), -yOff))
            (x₀ := L * x k₀) hρ hr hα hαBar hαBar_r hm hL (abs_sub_rescale_lt_one L (x k₀)).le
            y hyl hyh hγ hch (by
              rw [mem_affineConeDown_iff] at hk₀ ⊢; dsimp only [yOff]; push_cast; linarith)
            (by rw [hlast]; dsimp only; omega) fun w hw j' hj' i hwbox ↦ hnb w hw
              (boxSpanTime L α αBar m j') (hyb j' hj' i w (by simpa [add_assoc] using hwbox))
          linarith
        · choose y hyl hyh hyb using fun j' (hj' : j' < j) (i : Fin m) ↦
            (ih j' hj' (le_trans (Nat.le_of_lt hj') hj)).2.2 k₀' i
          let γR := γ.map reflectY; have hγR : γR ≠ [] := by simpa [γR] using hγ
          have hchR : γR.IsChain (fun u v ↦ u - v ∈ ballL1 ρ) := by
            rw [List.isChain_iff_getElem]; intro i hi
            have := (List.isChain_iff_getElem.mp hch) i (by simpa [γR] using hi)
            simp only [γR, List.getElem_map, mem_ballL1_abs_iff, reflectY_def, Prod.fst_sub,
              Prod.snd_sub] at this ⊢
            rwa [show -((γ[i]'(by simp [γR] at hi; omega)).2) - -((γ[i + 1]'(by
              simpa [γR] using hi)).2) = -((γ[i]'(by simp [γR] at hi; omega)).2 -
              (γ[i + 1]'(by simpa [γR] using hi)).2) by ring, abs_neg]
          have hge := redChain_time_ge_of_avoids_strips (c := (rescale L (x' k₀'), -yOff))
            (x₀ := L * x' k₀') hρ hr hα hαBar hαBar_r hm hL (abs_sub_rescale_lt_one L (x' k₀')).le
            y hyl hyh hγR hchR (by
              rw [show γR.head hγR = reflectY (γ.head hγ) by simp [γR, List.head_map],
                show (((rescale L (x' k₀'), -yOff).2 : ℤ) : ℝ) - L * blockingG α m 1 / α =
                  -((yOff : ℝ) + L * blockingG α m 1 / α) by dsimp only; push_cast; ring]
              exact (reflectY_mem_affineConeDown_iff _ _ _).mpr hk₀')
            (by rw [show γR.getLast hγR = reflectY (γ.getLast hγ) by simp [γR, List.getLast_map],
                  reflectY_def, hlast]; dsimp only; omega)
            fun w hw j' hj' i hwbox ↦ by
              rcases List.mem_map.mp hw with ⟨u, huγ, rfl⟩
              have hbu := hyb j' hj' i (reflectY u) (by simpa [add_assoc] using hwbox)
              rw [reflectY_reflectY] at hbu; exact hnb u huγ (boxSpanTime L α αBar m j') hbu
          rw [show γR.length = γ.length from List.length_map _] at hge; linarith
      have hband : ∀ {i : Fin m} {y₀ yb y : ℤ}, boxYLo L α m j i.1 ≤ y₀ + yOff →
          y₀ + yOff + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1 → y₀ + yOff ≤ yb + yOff →
          yb + yOff ≤ y₀ + yOff + (ρ : ℤ) - 1 → (y = yb ∨ y = -yb) → ∀ x1 : ℤ, ∀ d : ℕ,
          (d : ℝ) ≤ boxSpanTime L α αBar m j →
          stateAt leftwardNbhd (ballL1 ρ) r ω coin (d : ℝ) (x1, y) ≠ .red :=
        fun {i y₀ yb y} hy1' hy2' hly huy hy_eq x1 d hd ↦ by
          have := layer_band_subset hρ hL_pos hlam_pos hj hht hy1' hy2' hly huy
          have := layerBaseY_le_of_le hL_pos hlam_pos (by omega : j ≤ ℓ_max + 1)
          have := one_le_layerBaseY hL_pos hlam_pos j; exact hno_red (d : ℝ)
            (lt_of_le_of_lt hd (boxSpanTime_lt L α αBar m j)) (x1, y)
            (by rcases hy_eq with rfl | rfl <;> omega) (by rcases hy_eq with rfl | rfl <;> omega)
      refine ⟨hno_red, fun k i ↦ ?_, fun k' i ↦ ?_⟩
      · obtain ⟨y₀, hy1, hy2, hact⟩ := hsuc_lo k j hj i.1 i.2
        have hy1' : boxYLo L α m j i.1 ≤ y₀ + yOff := by dsimp only at hy1; omega
        have hy2' : y₀ + yOff + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1 := by dsimp only at hy2; omega
        refine ⟨y₀ + yOff, hy1', hy2', fun z hz ↦ ?_⟩; rw [mem_rectBox_iff] at hz
        exact blue_strip_of_no_red_box (ballL1 ρ) hr hL_pos hm2 ρ coin
          (fun y hly huy ↦ by simpa using hact y hly huy) (fun y hly huy x1 _ _ d hd ↦
            hband (yb := y) hy1' hy2' (by omega) (by omega) (Or.inl rfl) x1 d hd)
          z (mem_rectBox_iff.mpr ⟨hz.1, hz.2.1, by omega, by omega⟩)
      · obtain ⟨y₀, hy1, hy2, hact⟩ := ((isSuccessfulTransBlockingUpTo_iff_reflectY L α αBar m ρ
          ℓ_max (rescale L (x' k'), yOff) ω).mp (hsuc_hi k')) j hj i.1 i.2
        rw [reflectY_def] at hy1 hy2
        have hy1' : boxYLo L α m j i.1 ≤ y₀ + yOff := by dsimp only at hy1; omega
        have hy2' : y₀ + yOff + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1 := by dsimp only at hy2; omega
        refine ⟨y₀ + yOff, hy1', hy2', fun z hz ↦ ?_⟩; rw [mem_rectBox_iff] at hz
        exact blue_strip_of_no_red_box (ballL1 ρ) (cx := rescale L (x' k'))
          (y₀ := -(y₀ + (ρ : ℤ) - 1)) hr hL_pos hm2 ρ coin (fun y hly huy ↦
            let ⟨xAct, hx1, hx2, hblue⟩ := hact (-y) (by omega) (by omega)
            ⟨xAct, hx1, hx2, by simpa [reflectY_def] using hblue⟩) (fun y hly huy x1 _ _ d hd ↦
              hband (yb := -y) hy1' hy2' (by omega) (by omega) (Or.inr (by omega)) x1 d hd)
          (reflectY z) (by rw [mem_rectBox_iff, reflectY_def]; dsimp only at hz ⊢; omega)
  intro t ht z hz_lo hz_hi; have := (actWidth_pos hαBar hm2 ℓ_max).le
  exact (hind ℓ_max le_rfl).1 t (by nlinarith) z hz_lo hz_hi
/-- One-sided vertical protection (`main.tex` `\label{protection from below lemma}`, line 801):
for `L = p ^ (-ρ / (ρ + 1))` and sufficiently small `p > 0`, choosing `ℓ_max` so that
`C / p < L * blockingG α m ℓ_max`, successful blocking configurations centered at
`(rescale L (x k), -rescale L (sigmaConst α m))` prevent red starting in the union of downward
cones from reaching `ℤ × {0}` through time `C / p`. -/
theorem protection_from_below_lemma {ρ m : ℕ} (hρ : 1 ≤ ρ) {r α αBar C : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ)) (hm : 2 / α < (m : ℝ))
    (hC : 0 < C) : ∃ p₀ > 0, ∀ p : ℝ, 0 < p → p ≤ p₀ → ∃ ℓ_max : ℕ,
      C / p < p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ∧
      p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) ∧
      layerBaseY (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α m (ℓ_max + 1) - 1 <
        rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m) ∧
      ∀ {K : ℕ} (x : Fin K → ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool),
        (∀ k : Fin K, IsSuccessfulBlockingUpTo (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α αBar m ρ ℓ_max
          (rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (x k),
            -rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m)) ω) →
        (∀ z : ℤ × ℤ, ω z = .red → ∃ k : Fin K, ((z.1 : ℝ), (z.2 : ℝ)) ∈
          affineConeDown (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * x k)
            (-(rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m) : ℝ) -
              p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m 1 / α)) →
        ∀ t : ℝ, t ≤ C / p → ∀ xCoord : ℤ,
          stateAt leftwardNbhd (ballL1 ρ) r ω coin t (xCoord, 0) ≠ .red := by
  obtain ⟨p₀, hp₀, hthresh⟩ := exists_blocking_scale_threshold hρ hr hα hαBar hαBar_r hm hC
  refine ⟨p₀, hp₀, fun p hp hp_le ↦ ?_⟩; obtain ⟨hL, ℓ_max, hT, hTub, hht⟩ := hthresh p hp hp_le
  have := layerBaseY_lt_rescale_sigmaConst (lt_of_lt_of_le (blockingMinScale_pos α αBar m ρ r) hL)
    (zero_lt_one.trans (one_lt_compLambda hα hm))
    (by exact_mod_cast (by nlinarith [div_pos zero_lt_two hα] : (0 : ℝ) < m)) hht
  exact ⟨ℓ_max, hT, hTub, hht, fun {K} x ω coin hsuc hred t ht xCoord ↦
    simultaneous_protection_of_scale hρ hr hα hαBar hαBar_r hm hL ℓ_max hT hht
      x (Fin.elim0 : Fin 0 → ℝ) coin hsuc (fun k' ↦ Fin.elim0 k')
      (fun z hz ↦ Or.inl (hred z hz)) t ht (xCoord, 0) (by dsimp; omega) (by dsimp; omega)⟩
private lemma protection_strip_of_scale {ρ m K K' : ℕ} (hρ : 1 ≤ ρ) {r α αBar L C p : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ))
    (hm : 2 / α < (m : ℝ)) (hL : blockingMinScale α αBar m ρ r ≤ L) (hC : 0 < C) (hp : 0 < p)
    (ℓ_max : ℕ) (hT : C / p < L * blockingG α m ℓ_max)
    (hht : layerBaseY L α m (ℓ_max + 1) - 1 < rescale L (sigmaConst α m))
    (x : Fin K → ℝ) (x' : Fin K' → ℝ) {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    (hsuc_lo : ∀ k : Fin K, IsSuccessfulBlockingUpTo L α αBar m ρ ℓ_max
      (rescale L (x k), -rescale L (sigmaConst α m)) ω)
    (hsuc_hi : ∀ k' : Fin K', IsSuccessfulTransBlockingUpTo L α αBar m ρ ℓ_max
      (rescale L (x' k'), rescale L (sigmaConst α m)) ω)
    {R_strip : ℝ} (hR_strip : 2 * C / p + C * (ρ : ℝ) / (r * p) ≤ R_strip)
    (hred : ∀ z : ℤ × ℤ, ω z = .red →
      (∃ k : Fin K, ((z.1 : ℝ), (z.2 : ℝ)) ∈
        affineConeDown (L * x k) (-(rescale L (sigmaConst α m) : ℝ) - L * blockingG α m 1 / α)) ∨
      (∃ k' : Fin K', ((z.1 : ℝ), (z.2 : ℝ)) ∈
        affineConeUp (L * x' k') ((rescale L (sigmaConst α m) : ℝ) + L * blockingG α m 1 / α)) ∨
      ¬ (-R_strip ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ R_strip)) :
    ∀ xCoord : ℤ, -(C / p) ≤ (xCoord : ℝ) → (xCoord : ℝ) ≤ C / p →
      stateAt leftwardNbhd (ballL1 ρ) r ω coin (C / p) (xCoord, 0) ≠ .red := by classical
  have := layerBaseY_lt_rescale_sigmaConst (lt_of_lt_of_le (blockingMinScale_pos α αBar m ρ r) hL)
    (zero_lt_one.trans (one_lt_compLambda hα hm))
    (by exact_mod_cast (by nlinarith [div_pos zero_lt_two hα] : (0 : ℝ) < m)) hht
  let ω_cut : ℤ × ℤ → SiteColor := fun z ↦
    if -R_strip ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ R_strip then ω z else if ω z = .red then .empty else ω z
  have hcb {z} (hz : ω z = .blue) : ω_cut z = .blue := by dsimp [ω_cut]; split_ifs <;> simp_all
  have hprot_cut := simultaneous_protection_of_scale hρ hr hα hαBar hαBar_r hm hL ℓ_max hT hht
    x x' (ω := ω_cut) coin (fun k j hj i hi ↦ let ⟨y₀, hy1, hy2, h⟩ := hsuc_lo k j hj i hi
      ⟨y₀, hy1, hy2, fun y h1 h2 ↦ let ⟨x0, hx1, hx2, hb⟩ := h y h1 h2; ⟨x0, hx1, hx2, hcb hb⟩⟩)
    (fun k' j hj i hi ↦ let ⟨y₀, hy1, hy2, h⟩ := hsuc_hi k' j hj i hi
      ⟨y₀, hy1, hy2, fun y h1 h2 ↦ let ⟨x0, hx1, hx2, hb⟩ := h y h1 h2; ⟨x0, hx1, hx2, hcb hb⟩⟩)
    (fun z hz ↦ by
      dsimp only [ω_cut] at hz; by_cases hst : -R_strip ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ R_strip
      · simp only [hst] at hz; rcases hred z hz with h1 | h2 | h3 <;>
          [exact Or.inl h1; exact Or.inr h2; exact absurd hst h3]
      · simp only [hst, ↓reduceIte] at hz; by_cases hzr : ω z = .red <;> simp_all) (C / p) le_rfl
  let M : ℕ := ⌊C / p⌋₊; have hCp_nn : 0 ≤ C / p := div_nonneg hC.le hp.le
  have hloc := stateAt_eqOn_rectBox_of_agree (B := leftwardNbhd) (R := ballL1 ρ) hr (bx := 1)
    (by_ := 0) (rx := ρ) (ry := ρ) (ω₁ := ω) (ω₂ := ω_cut) (coin₁ := coin) (coin₂ := coin)
    (t := C / p) (xLo := -(M : ℤ)) (xHi := (M : ℤ)) (yLo := 0) (yHi := 0)
    (by simpa using leftwardNbhd_subset_rectBox) (ballL1_subset_rectBox ρ) (fun z hz ↦ by
      rw [mem_rectBox_iff] at hz; have := Nat.floor_le hCp_nn; have := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg hCp_nn hr.le)) (Nat.cast_nonneg ρ)
      rw [show ((C / p) / r) * (ρ : ℝ) = C * (ρ : ℝ) / (r * p) from by ring] at this
      have : 2 * (C / p) + C * (ρ : ℝ) / (r * p) ≤ R_strip := by
        rw [show 2 * (C / p) = 2 * C / p from by ring]; exact hR_strip
      have : (z.1 : ℝ) ≤ (M : ℝ) + ((M : ℝ) * 1 + (⌊(C / p) / r⌋₊ : ℝ) * (ρ : ℝ)) :=
        (by exact_mod_cast hz.2.1); have : -((M : ℝ) + ((M : ℝ) * 1 +
          (⌊(C / p) / r⌋₊ : ℝ) * (ρ : ℝ))) ≤ (z.1 : ℝ) := (by exact_mod_cast
        (by omega : -((M : ℤ) + ((M * 1 + ⌊(C / p) / r⌋₊ * ρ : ℕ) : ℤ)) ≤ z.1))
      refine ⟨?_, rfl⟩; dsimp only [ω_cut]; simp [show -R_strip ≤ (z.1 : ℝ) by linarith,
        show (z.1 : ℝ) ≤ R_strip by linarith])
  intro xCoord hx_lo hx_hi; refine (hloc (xCoord, 0) (mem_rectBox_iff.mpr
    ⟨?_, ?_, le_rfl, le_rfl⟩)).symm ▸ hprot_cut (xCoord, 0) (by dsimp; omega) (by dsimp; omega)
  · have h1 : (-xCoord : ℤ) ≤ ⌊C / p⌋ := Int.le_floor.mpr (by push_cast; linarith)
    rw [← Int.natCast_floor_eq_floor hCp_nn] at h1; omega
  · have := Int.le_floor.mpr hx_hi; rwa [← Int.natCast_floor_eq_floor hCp_nn] at this
/-- Two-sided protection lemma (`main.tex` `\label{protection lemma}`, line 891) under Section 3's
`r ≤ 1`, with strip `([-3 * C * ρ / (r * p), 3 * C * ρ / (r * p)] × ℤ)ᶜ`. -/
theorem protection_lemma {ρ m : ℕ} (hρ : 1 ≤ ρ) {r α αBar C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hα : 0 < α) (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ)) (hm : 2 / α < (m : ℝ))
    (hC : 0 < C) : ∃ p₀ > 0, ∀ p : ℝ, 0 < p → p ≤ p₀ → ∃ ℓ_max : ℕ,
      C / p < p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ∧
      p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) ∧
      layerBaseY (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α m (ℓ_max + 1) - 1 <
        rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m) ∧
      ∀ {K K' : ℕ} (x : Fin K → ℝ) (x' : Fin K' → ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool),
        (∀ k : Fin K, IsSuccessfulBlockingUpTo (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α αBar m ρ ℓ_max
          (rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (x k),
            -rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m)) ω) →
        (∀ k' : Fin K', IsSuccessfulTransBlockingUpTo (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α αBar m ρ
          ℓ_max (rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (x' k'),
            rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m)) ω) →
        (∀ z : ℤ × ℤ, ω z = .red →
          (∃ k : Fin K, ((z.1 : ℝ), (z.2 : ℝ)) ∈
            affineConeDown (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * x k)
              (-(rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m) : ℝ) -
                p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m 1 / α)) ∨
          (∃ k' : Fin K', ((z.1 : ℝ), (z.2 : ℝ)) ∈
            affineConeUp (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * x' k')
              ((rescale (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) (sigmaConst α m) : ℝ) +
                p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m 1 / α)) ∨
          ¬ (-(3 * C * (ρ : ℝ) / (r * p)) ≤ (z.1 : ℝ) ∧
            (z.1 : ℝ) ≤ 3 * C * (ρ : ℝ) / (r * p))) →
        ∀ xCoord : ℤ, -(C / p) ≤ (xCoord : ℝ) → (xCoord : ℝ) ≤ C / p →
          stateAt leftwardNbhd (ballL1 ρ) r ω coin (C / p) (xCoord, 0) ≠ .red := by
  obtain ⟨p₀, hp₀, hthresh⟩ := exists_blocking_scale_threshold hρ hr hα hαBar hαBar_r hm hC
  refine ⟨p₀, hp₀, fun p hp hp_le ↦ ?_⟩; obtain ⟨hL, ℓ_max, hT, hTub, hht⟩ := hthresh p hp hp_le
  have : (1 : ℝ) ≤ (ρ : ℝ) := (by exact_mod_cast hρ)
  have hR_strip : 2 * C / p + C * (ρ : ℝ) / (r * p) ≤ 3 * C * (ρ : ℝ) / (r * p) := by
    rw [show 2 * C / p + C * (ρ : ℝ) / (r * p) = (2 * C * r + C * (ρ : ℝ)) / (r * p) by
      field_simp [hr.ne', hp.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hr hp).le
  exact ⟨ℓ_max, hT, hTub, hht, fun {K K'} x x' ω coin hsuc_lo hsuc_hi hred ↦
    protection_strip_of_scale hρ hr hα hαBar hαBar_r hm hL hC hp ℓ_max hT hht
      x x' coin hsuc_lo hsuc_hi hR_strip hred⟩
end ProtectionLemmas

end Papers.arxiv_2405_14723
