module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439,
   https://arxiv.org/abs/2412.07439, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07439.WholeSpaceDecomposition

/-!
# Exterior Cylinder Fractional Hardy Estimates on $\mathbb{H}^n$

Establishes the exterior horizontal cylinder weighted $L^p$ fractional Hardy estimates on the
Heisenberg group $\mathbb{H}^n$ (`HeisenbergGroupN n`) using the localized bad-set shifting and
dyadic cylindrical cell decomposition from `WholeSpaceDecomposition`:

- the subcritical ($s p + \alpha < Q - 2$) exterior cylinder estimate (`lemma_3_1` and its
  fixed-radius specialization `lemma_3_1_of_pos`), proved by upward shell iteration terminating
  outside the compact support of $f \in C_c(\mathbb{H}^n)$;
- the repaired supercritical ($s p + \alpha > Q - 2$) exterior cylinder estimates
  (`lemma_3_2_asymmetric` and `lemma_3_2`), proved by downward shell iteration onto the inner shell
  band $B_z(0, 2^m r) \setminus B_z(0, r)$ with inner integration domain $B_z(0, r)^c$ in accordance
  with the counterexample in `WholeSpaceErratum`.

## Main declarations

- `Papers.arxiv_2412_07439.lemma_3_1`
- `Papers.arxiv_2412_07439.lemma_3_1_of_pos`
- `Papers.arxiv_2412_07439.lemma_3_2_asymmetric`
- `Papers.arxiv_2412_07439.lemma_3_2`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 3 (`\label{lemma 3.1}`, lines 584–610):
    `Papers.arxiv_2412_07439.lemma_3_1`, `Papers.arxiv_2412_07439.lemma_3_1_of_pos`.
  - Section 3 (`\label{lemma 3.2}`, lines 612–648, repaired inner domain
    $B_z(0, r)^c$):
    `Papers.arxiv_2412_07439.lemma_3_2_asymmetric`, `Papers.arxiv_2412_07439.lemma_3_2`.

## Formalization Notes

- **Inner domain in supercritical exterior estimate (`\label{lemma 3.2}`, lines
  615 & 646)**: As disproved in `WholeSpaceErratum.lean` and documented in `README.md`
  (`## Formalization Notes`), integrating both variables over $B^c \times B^c$ fails;
  `lemma_3_2_asymmetric` and `lemma_3_2` use the inner domain $\mathscr{D} = B_z(0, r)^c$ matching
  line 620 and `\label{property 4}` (with `m` depending on `n, p, s, α` and independent of
  `r > 0`, matching lines 632 and 659).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Cell Distance, Shell Iteration, and Exterior Cylinder Estimates -/

section ExteriorCylinderEstimates
variable {n : ℕ}

private lemma dist_lt_of_mem_cylCell {r : ℝ} (hr : 0 < r) {j₁ j₂ k M : ℕ} {ℓ : ℤ}
    (hj₁ : j₁ ≤ M) (hj₂ : j₂ ≤ M) (hk : k ≤ M)
    {ξ ξ' : HeisenbergGroupN n} (hξ : ξ ∈ cylCell r j₁ k ℓ) (hξ' : ξ' ∈ cylCell r j₂ k ℓ) :
    dist ξ' ξ < (50 : ℝ) ^ (1 / 4 : ℝ) * (2 ^ (M + 1) * r) := by
  obtain ⟨_, hξ_hi, hξ_tlo, hξ_thi⟩ := mem_cylCell_iff.mp hξ
  obtain ⟨_, hξ'_hi, hξ'_tlo, hξ'_thi⟩ := mem_cylCell_iff.mp hξ'
  let U : ℝ := 2 ^ (M + 1) * r
  have hU : 0 < U := by positivity
  have hz₁ : ‖horizProj ξ‖ < U := hξ_hi.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hj₁ 1)) hr.le)
  have hz₂ : ‖horizProj ξ'‖ < U := hξ'_hi.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hj₂ 1)) hr.le)
  have hz_diff : ‖horizProj ξ' - horizProj ξ‖ < 2 * U := (norm_sub_le _ _).trans_lt (by linarith)
  have hτ_diff : |ξ'.τ - ξ.τ| < U ^ 2 := by
    have hstep : |ξ'.τ - ξ.τ| < 2 ^ (2 * k) * r ^ 2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hkM : 2 * k ≤ 2 * (M + 1) := by omega
    exact hstep.trans_le ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hkM) (sq_nonneg r)).trans_eq
      (by dsimp only [U]; rw [mul_pow, ← pow_mul, mul_comm (M + 1) 2]))
  have hterm1 : ‖horizProj ξ' - horizProj ξ‖ ^ 4 < 16 * U ^ 4 :=
    (pow_lt_pow_left₀ hz_diff (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hterm2 : (ξ'.τ - ξ.τ) ^ 2 < U ^ 4 := by
    rw [← sq_abs]; exact (pow_lt_pow_left₀ hτ_diff (abs_nonneg _) two_ne_zero).trans_eq (by ring)
  have hterm3 : ‖horizProj ξ‖ ^ 2 * ‖horizProj ξ' - horizProj ξ‖ ^ 2 ≤ 4 * U ^ 4 :=
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁.le 2)
      (pow_le_pow_left₀ (norm_nonneg _) hz_diff.le 2) (sq_nonneg _) (sq_nonneg U)).trans_eq
      (by ring)
  have h50_pow : ((50 : ℝ) ^ (1 / 4 : ℝ) * U) ^ 4 = 50 * U ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((50 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50)]; norm_num
  have h4 : dist ξ' ξ ^ 4 < ((50 : ℝ) ^ (1 / 4 : ℝ) * U) ^ 4 := by
    have hd4 := dist_pow_four_le ξ ξ'; rw [h50_pow]; linarith
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4

private lemma sInf_norm_cylCell_ge [NeZero n] {r : ℝ} (hr : 0 < r) (j k : ℕ) (ℓ : ℤ) :
    2 ^ j * r ≤ sInf ((fun ξ : HeisenbergGroupN n ↦ ‖horizProj ξ‖) '' cylCell r j k ℓ) :=
  le_csInf (Set.Nonempty.image _ (cylCell_nonempty hr j k ℓ)) <| by
    rintro _ ⟨ξ, hξ, rfl⟩; exact (mem_cylCell_iff.mp hξ).1.le

private lemma sSup_norm_cylCell_le [NeZero n] {r : ℝ} (hr : 0 < r) (j k : ℕ) (ℓ : ℤ) :
    sSup ((fun ξ : HeisenbergGroupN n ↦ ‖horizProj ξ‖) '' cylCell r j k ℓ) ≤ 2 ^ (j + 1) * r :=
  csSup_le (Set.Nonempty.image _ (cylCell_nonempty hr j k ℓ)) <| by
    rintro _ ⟨ξ, hξ, rfl⟩; exact (mem_cylCell_iff.mp hξ).2.1.le

private lemma setLIntegral_cylShell_inter_eq_tsum [NeZero n] {r : ℝ} (hr : 0 < r)
    {M : Set (HeisenbergGroupN n)} (hM : MeasurableSet M) (j k : ℕ)
    (g : HeisenbergGroupN n → ℝ≥0∞) :
    ∫⁻ ξ in cylShell r j ∩ M, g ξ = ∑' ℓ : ℤ, ∫⁻ ξ in cylCell r j k ℓ ∩ M, g ξ := by
  let U : Set (HeisenbergGroupN n) := ⋃ ℓ : ℤ, cylCell r j k ℓ ∩ M
  have hsub : U ⊆ cylShell r j ∩ M :=
    iUnion_subset fun ℓ ↦ inter_subset_inter_left M (cylCell_subset_cylShell r j k ℓ)
  have hdiff_sub : (cylShell r j ∩ M) \ U ⊆ cylShell r j \ ⋃ ℓ : ℤ, cylCell r j k ℓ := by
    intro ξ ⟨⟨hsh, hMξ⟩, hnot⟩
    exact ⟨hsh, fun hmem ↦ by
      obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hmem; exact hnot (Set.mem_iUnion.mpr ⟨ℓ, hℓ, hMξ⟩)⟩
  have hae : U =ᵐ[volume] cylShell r j ∩ M :=
    (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty])).antisymm
      (ae_subset.mpr (measure_mono_null hdiff_sub (volume_cylShell_diff_iUnion_cylCell hr j k)))
  rw [← setLIntegral_congr hae]
  exact lintegral_iUnion (fun ℓ ↦ (measurableSet_cylCell r j k ℓ).inter hM)
    (fun ℓ₁ ℓ₂ hne ↦ ((pairwise_disjoint_cylCell r j k hne).mono
      inter_subset_left inter_subset_left)) g

private lemma lintegral_cylShell_bad_le_shift [NeZero n] {D : Set (HeisenbergGroupN n)}
    {p s α R S r γ : ℝ} (hD : MeasurableSet D) (hp : 0 < p) (hspα : 0 ≤ s * p + α)
    (hR : 0 < R) (hS : 0 < S) (hr : 0 < r) (j j' : ℕ)
    (hsub₁ : cylShell (n := n) r j ⊆ D) (hsub₂ : cylShell (n := n) r j' ⊆ D)
    (hdist : ∀ ℓ : ℤ, ∀ ξ ∈ cylCell (n := n) r j j ℓ, ∀ ξ' ∈ cylCell (n := n) r j' j ℓ,
      dist ξ' ξ < R * ‖horizProj ξ‖)
    (hvol : ∀ ℓ : ℤ, ∀ ξ ∈ cylCell (n := n) r j j ℓ,
      ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n) ≤ volume (cylCell (n := n) r j' j ℓ))
    (hconst : ∀ ℓ : ℤ, 2 ^ (p + 1) * ((volume (cylCell (n := n) r j j ℓ)).toReal /
        (volume (cylCell (n := n) r j' j ℓ)).toReal) *
        (2 ^ (j' + 1) * r / (2 ^ j * r)) ^ (s * p + α) ≤ γ)
    (f : C_c(HeisenbergGroupN n, ℝ)) :
    ∫⁻ ξ in cylShell r j ∩ wholeSpaceBadSet D p R S f,
        ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
      ENNReal.ofReal γ *
        ∫⁻ ξ' in cylShell r j', ENNReal.ofReal (|f ξ'| ^ p / ‖horizProj ξ'‖ ^ (s * p + α)) := by
  let G := wholeSpaceBadSet D p R S f
  let w : HeisenbergGroupN n → ℝ≥0∞ :=
    fun ξ ↦ ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))
  have hG_meas : MeasurableSet G := measurableSet_wholeSpaceBadSet hD f.continuous.measurable
  rw [setLIntegral_cylShell_inter_eq_tsum hr hG_meas j j w,
    show cylShell (n := n) r j' = cylShell r j' ∩ Set.univ from (Set.inter_univ _).symm,
    setLIntegral_cylShell_inter_eq_tsum hr MeasurableSet.univ j' j w, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ℓ ↦ ?_
  rw [Set.inter_univ]
  have hInf_ge := sInf_norm_cylCell_ge (n := n) hr j j ℓ
  have hSup_le := sSup_norm_cylCell_le (n := n) hr j' j ℓ
  have hInf_pos : 0 < sInf ((fun ξ : HeisenbergGroupN n ↦ ‖horizProj ξ‖) '' cylCell r j j ℓ) :=
    lt_of_lt_of_le (by positivity) hInf_ge
  have hE₁_fin : volume (cylCell (n := n) r j j ℓ) ≠ ⊤ := by
    rw [volume_cylCell hr j j ℓ]; exact ENNReal.ofReal_ne_top
  have h6 := property_6 hp hspα hR hS hD (measurableSet_cylCell r j j ℓ)
    (measurableSet_cylCell r j' j ℓ) ((cylCell_subset_cylShell r j j ℓ).trans hsub₁)
    hE₁_fin hInf_pos f fun ξ hξ ↦
      ⟨fun ξ' hξ' ↦ ⟨Metric.mem_ball.mpr (hdist ℓ ξ hξ ξ' hξ'),
        hsub₂ (cylCell_subset_cylShell r j' j ℓ hξ')⟩, hvol ℓ ξ hξ⟩
  refine h6.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  obtain ⟨ξ'₀, hξ'₀⟩ := cylCell_nonempty (n := n) hr j' j ℓ
  have hSup_nn : 0 ≤ sSup ((fun ξ' : HeisenbergGroupN n ↦ ‖horizProj ξ'‖) '' cylCell r j' j ℓ) :=
    (norm_nonneg _).trans <| le_csSup
      ⟨2 ^ (j' + 1) * r, by rintro _ ⟨ξ', hξ', rfl⟩; exact (mem_cylCell_iff.mp hξ').2.1.le⟩
      ⟨ξ'₀, hξ'₀, rfl⟩
  have hpow_le := Real.rpow_le_rpow (div_nonneg hSup_nn hInf_pos.le)
    (div_le_div₀ (by positivity) hSup_le (by positivity) hInf_ge) hspα
  exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans (hconst ℓ)

private lemma cylCell_vol_ratio_eq [NeZero n] {r : ℝ} (hr : 0 < r) (j₁ j₂ k : ℕ) (ℓ : ℤ) :
    (volume (cylCell (n := n) r j₁ k ℓ)).toReal / (volume (cylCell (n := n) r j₂ k ℓ)).toReal =
      (2 : ℝ) ^ (j₁ * (2 * n)) / 2 ^ (j₂ * (2 * n)) := by
  have hv₁_pos : 0 < (volume (Metric.ball (0 : HorizSpace n) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hsub_pos : (0 : ℝ) < 2 ^ (2 * n) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (mul_ne_zero two_ne_zero (NeZero.ne n)))
  rw [volume_cylCell hr j₁ k ℓ, volume_cylCell hr j₂ k ℓ,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have := (pow_pos hr (2 * n)).ne'; have := hsub_pos.ne'; have := hv₁_pos.ne'
  have := (mul_pos (pow_pos (zero_lt_two : (0 : ℝ) < 2) (2 * k)) (sq_pos_of_pos hr)).ne'
  field_simp

private lemma exists_shift_step {p s α δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ 2 ^ (p + 1 + (s * p + α)) < (2 : ℝ) ^ (δ * (m : ℝ)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 ^ (p + 1 + (s * p + α)))
    (Real.one_lt_rpow one_lt_two hδ)
  refine ⟨m + 1, Nat.succ_pos m, hm.trans ?_⟩
  rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) m, ← Real.rpow_mul zero_le_two]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (by have : (m : ℝ) < (m + 1 : ℕ) := by push_cast; linarith
        nlinarith)

private lemma one_add_tsum_geom_succ {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 : ℝ≥0∞) + ∑' i : ℕ, ENNReal.ofReal γ ^ (i + 1) = ENNReal.ofReal (1 - γ)⁻¹ := by
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal γ * (1 - ENNReal.ofReal γ)⁻¹ =
      (1 - ENNReal.ofReal γ)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hγ0,
      ← ENNReal.ofReal_inv_of_pos hsub, ← ENNReal.ofReal_mul hγ0,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1; have := hsub.ne'; field_simp; ring
  rw [ENNReal.tsum_geometric_add_one, h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hγ0,
    ← ENNReal.ofReal_inv_of_pos hsub]

/-- **Subcritical exterior cylinder fractional Hardy inequality**: for $n \ge 1$, $p \ge 1$,
$s \in (0, 1)$, $\alpha \ge 0$ with $s p + \alpha < Q - 2$, there exists a constant $C > 0$
independent of $r > 0$ such that for every $f \in C_c(\mathbb{H}^n)$,
$\int_{B_z(0, r)^c} |f(\xi)|^p \|z\|^{-(sp+\alpha)} \, d\xi \le C \mathcal{E}_{B_z(0, r)^c}(f)$. -/
theorem lemma_3_1 [NeZero n] {p s α : ℝ} (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1)
    (hα : 0 ≤ α) (hsub : s * p + α < (homDimNat n : ℝ) - 2) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → ∀ f : C_c(HeisenbergGroupN n, ℝ),
      ∫⁻ ξ in (horizCylinder 0 r)ᶜ,
          ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (horizCylinder 0 r)ᶜ p s α f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hspα : 0 ≤ s * p + α := add_nonneg (mul_nonneg hs.1.le hp_pos.le) hα
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  let δ : ℝ := ((homDimNat n : ℝ) - 2) - (s * p + α)
  have hδ : 0 < δ := sub_pos.mpr hsub
  have hv₁_pos : 0 < (volume (Metric.ball (0 : HorizSpace n) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hsub2n_pos : (0 : ℝ) < 2 ^ (2 * n) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (mul_ne_zero two_ne_zero (NeZero.ne n)))
  let A_ann : ℝ := (2 ^ (2 * n) - 1) * (volume (Metric.ball (0 : HorizSpace n) 1)).toReal
  have hA_pos : 0 < A_ann := mul_pos hsub2n_pos hv₁_pos
  obtain ⟨m, hm_pos, hm_gt⟩ := exists_shift_step (p := p) (s := s) (α := α) hδ
  let γ : ℝ := 2 ^ (p + 1 + (s * p + α)) / (2 : ℝ) ^ (δ * (m : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 := (div_lt_one (Real.rpow_pos_of_pos zero_lt_two _)).mpr hm_gt
  let R : ℝ := (50 : ℝ) ^ (1 / 4 : ℝ) * 2 ^ (m + 1)
  have hR_pos : 0 < R := by positivity
  let S : ℝ := (2 : ℝ) ^ (m * (2 * n)) / 2 ^ (homDimNat n) * A_ann
  have hS_pos : 0 < S := by positivity
  let C : ℝ := (1 - γ)⁻¹ * (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S)
  refine ⟨C, by positivity, fun {r} hr f ↦ ?_⟩
  let D : Set (HeisenbergGroupN n) := (horizCylinder 0 r)ᶜ
  have hD_meas : MeasurableSet D := (measurableSet_horizCylinder 0 r).compl
  let G : Set (HeisenbergGroupN n) := wholeSpaceBadSet D p R S f
  have hG_meas : MeasurableSet G := measurableSet_wholeSpaceBadSet hD_meas f.continuous.measurable
  let w : HeisenbergGroupN n → ℝ≥0∞ :=
    fun ξ ↦ ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))
  have hshell_sub : ∀ j : ℕ, cylShell (n := n) r j ⊆ D := fun j ξ hξ ↦ by
    dsimp only [D]; rw [compl_horizCylinder_eq_iUnion_cylShell hr]; exact Set.mem_iUnion.mpr ⟨j, hξ⟩
  have hshift : ∀ j : ℕ, ∫⁻ ξ in cylShell r j ∩ G, w ξ ≤
      ENNReal.ofReal γ * ∫⁻ ξ' in cylShell r (j + m), w ξ' := fun j ↦ by
    refine lintegral_cylShell_bad_le_shift hD_meas hp_pos hspα hR_pos hS_pos hr j (j + m)
      (hshell_sub j) (hshell_sub (j + m)) ?_ ?_ ?_ f
    · intro ℓ ξ hξ ξ' hξ'
      have hd := dist_lt_of_mem_cylCell hr (Nat.le_add_right j m) le_rfl (Nat.le_add_right j m)
        hξ hξ'
      have hpow : (2 : ℝ) ^ (j + m + 1) * r = 2 ^ (m + 1) * (2 ^ j * r) := by
        rw [show j + m + 1 = (m + 1) + j by omega, pow_add]; ring
      calc dist ξ' ξ < (50 : ℝ) ^ (1 / 4 : ℝ) * (2 ^ (j + m + 1) * r) := hd
        _ = R * (2 ^ j * r) := by dsimp only [R]; rw [hpow]; ring
        _ < R * ‖horizProj ξ‖ := mul_lt_mul_of_pos_left (mem_cylCell_iff.mp hξ).1 hR_pos
    · intro ℓ ξ hξ
      rw [volume_cylCell hr (j + m) j ℓ]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz_pow : ‖horizProj ξ‖ ^ homDimNat n ≤ (2 ^ (j + 1) * r) ^ homDimNat n :=
        pow_le_pow_left₀ (norm_nonneg _) (mem_cylCell_iff.mp hξ).2.1.le _
      have heq : S * (2 ^ (j + 1) * r) ^ homDimNat n =
          (2 ^ ((j + m) * (2 * n)) * r ^ (2 * n) * (2 ^ (2 * n) - 1) *
            (volume (Metric.ball (0 : HorizSpace n) 1)).toReal) * (2 ^ (2 * j) * r ^ 2) := by
        have hQn : homDimNat n = 2 * n + 2 := rfl
        have h2j1 : ((2 : ℝ) ^ (j + 1) * r) ^ homDimNat n =
            2 ^ (j * (2 * n)) * 2 ^ (2 * j) * 2 ^ (homDimNat n) * (r ^ (2 * n) * r ^ 2) := by
          rw [mul_pow, ← pow_mul, add_mul, one_mul, pow_add, hQn, mul_add, pow_add, pow_add,
            mul_comm j 2]
          ring
        have h3 : (2 : ℝ) ^ ((j + m) * (2 * n)) = 2 ^ (j * (2 * n)) * 2 ^ (m * (2 * n)) := by
          rw [add_mul, pow_add]
        dsimp only [S, A_ann]
        have h2Q : (2 : ℝ) ^ (homDimNat n) ≠ 0 := by positivity
        rw [h2j1, h3]; field_simp
      exact (mul_le_mul_of_nonneg_left hz_pow hS_pos.le).trans_eq heq
    · intro ℓ
      rw [cylCell_vol_ratio_eq hr j (j + m) j ℓ]
      have hdiv_r : (2 : ℝ) ^ (j + m + 1) * r / (2 ^ j * r) = 2 ^ (m + 1) := by
        rw [show j + m + 1 = j + (m + 1) by omega, pow_add]
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) j).ne'; have := hr.ne'; field_simp
      have h2m_rpow : ((2 : ℝ) ^ (m + 1)) ^ (s * p + α) =
          (2 : ℝ) ^ (s * p + α) * (2 : ℝ) ^ ((s * p + α) * (m : ℝ)) := by
        rw [← Real.rpow_natCast 2 (m + 1), ← Real.rpow_mul zero_le_two,
          show ((m + 1 : ℕ) : ℝ) * (s * p + α) = (s * p + α) + (s * p + α) * (m : ℝ) by
            push_cast; ring, Real.rpow_add zero_lt_two]
      have hvol_eq : (2 : ℝ) ^ (j * (2 * n)) / 2 ^ ((j + m) * (2 * n)) =
          ((2 : ℝ) ^ (((homDimNat n : ℝ) - 2) * (m : ℝ)))⁻¹ := by
        rw [add_mul, pow_add, show ((homDimNat n : ℝ) - 2) * (m : ℝ) = ((m * (2 * n) : ℕ) : ℝ) by
            rw [hQ]; push_cast; ring, Real.rpow_natCast]
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) (j * (2 * n))).ne'
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) (m * (2 * n))).ne'
        field_simp
      rw [hdiv_r, h2m_rpow, hvol_eq]
      refine le_of_eq ?_
      dsimp only [γ, δ]
      have hnum : (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (s * p + α) = 2 ^ (p + 1 + (s * p + α)) :=
        (Real.rpow_add zero_lt_two _ _).symm
      have hden : (2 : ℝ) ^ (((homDimNat n : ℝ) - 2 - (s * p + α)) * (m : ℝ)) =
          (2 : ℝ) ^ (((homDimNat n : ℝ) - 2) * (m : ℝ)) / (2 : ℝ) ^ ((s * p + α) * (m : ℝ)) := by
        rw [sub_mul, Real.rpow_sub zero_lt_two]
      rw [hden, ← hnum]
      have := (Real.rpow_pos_of_pos zero_lt_two (((homDimNat n : ℝ) - 2) * (m : ℝ))).ne'
      have := (Real.rpow_pos_of_pos zero_lt_two ((s * p + α) * (m : ℝ))).ne'
      field_simp
  let J_good : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ ξ in cylShell r j \ G, w ξ
  let J_bad : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ ξ in cylShell r j ∩ G, w ξ
  have hsplit_shell : ∀ j : ℕ, ∫⁻ ξ in cylShell r j, w ξ = J_good j + J_bad j := fun j ↦ by
    have hdisj : Disjoint (cylShell (n := n) r j \ G) (cylShell r j ∩ G) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    rw [← lintegral_union ((measurableSet_cylShell r j).inter hG_meas) hdisj,
      Set.sdiff_union_inter]
  have hvanish : ∃ J₀ : ℕ, ∀ j ≥ J₀, J_bad j = 0 := by
    obtain ⟨B, hB⟩ :=
      f.hasCompactSupport.isCompact.isBounded.subset_closedBall (1 : HeisenbergGroupN n)
    obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt (B / r) one_lt_two
    refine ⟨J₀, fun j hj ↦ ?_⟩
    have hzero : ∀ ξ ∈ cylShell (n := n) r j ∩ G, w ξ = 0 := fun ξ ⟨hsh, _⟩ ↦ by
      have hz_gt : B < ‖horizProj ξ‖ := ((div_lt_iff₀ hr).mp hJ₀).trans_le
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hj) hr.le).trans
          (mem_cylShell_iff.mp hsh).1)
      have hnot : ξ ∉ tsupport f := fun hmem ↦ by
        have hle : koranyiNorm ξ ≤ B := by
          have hd := Metric.mem_closedBall.mp (hB hmem)
          rwa [HeisenbergGroupN.dist_one_right] at hd
        exact not_lt_of_ge ((norm_horizProj_le_koranyiNorm ξ).trans hle) hz_gt
      simp [w, image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hp_pos.ne']
    dsimp only [J_bad]
    rw [setLIntegral_congr_fun ((measurableSet_cylShell r j).inter hG_meas) hzero, lintegral_zero]
  obtain ⟨J₀, hJ₀⟩ := hvanish
  have hiter : ∀ k j : ℕ, J_bad j ≤
      (∑ i ∈ Finset.range k, ENNReal.ofReal γ ^ (i + 1) * J_good (j + (i + 1) * m)) +
        ENNReal.ofReal γ ^ k * J_bad (j + k * m) := by
    intro k; induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      have hstep : J_bad (j + k * m) ≤ ENNReal.ofReal γ * J_good (j + (k + 1) * m) +
          ENNReal.ofReal γ * J_bad (j + (k + 1) * m) := by
        rw [show j + (k + 1) * m = (j + k * m) + m by ring, ← mul_add, ← hsplit_shell]
        exact hshift (j + k * m)
      calc J_bad j ≤ (∑ i ∈ Finset.range k, ENNReal.ofReal γ ^ (i + 1) * J_good (j + (i + 1) * m)) +
            ENNReal.ofReal γ ^ k * J_bad (j + k * m) := ih j
        _ ≤ (∑ i ∈ Finset.range k, ENNReal.ofReal γ ^ (i + 1) * J_good (j + (i + 1) * m)) +
            ENNReal.ofReal γ ^ k * (ENNReal.ofReal γ * J_good (j + (k + 1) * m) +
              ENNReal.ofReal γ * J_bad (j + (k + 1) * m)) := by gcongr
        _ = (∑ i ∈ Finset.range (k + 1), ENNReal.ofReal γ ^ (i + 1) * J_good (j + (i + 1) * m)) +
            ENNReal.ofReal γ ^ (k + 1) * J_bad (j + (k + 1) * m) := by
            rw [Finset.sum_range_succ, mul_add, ← mul_assoc, ← mul_assoc, ← pow_succ, add_assoc]
  have hbad_bound : ∀ j : ℕ, J_bad j ≤
      ∑' i : ℕ, ENNReal.ofReal γ ^ (i + 1) * J_good (j + (i + 1) * m) := fun j ↦ by
    have hrem : J_bad (j + J₀ * m) = 0 := hJ₀ _ (by nlinarith [hm_pos])
    refine (hiter J₀ j).trans ?_
    rw [hrem, mul_zero, add_zero]
    exact sum_le_tsum (Finset.range J₀)
  have hD_good : ∑' j : ℕ, J_good j = ∫⁻ ξ in D \ G, w ξ := by
    have hunion : D \ G = ⋃ j : ℕ, cylShell r j \ G := by
      rw [show D = ⋃ j : ℕ, cylShell r j from compl_horizCylinder_eq_iUnion_cylShell hr,
        Set.iUnion_sdiff]
    rw [hunion, lintegral_iUnion (fun j ↦ (measurableSet_cylShell r j).diff hG_meas)
      (fun i j hij ↦ (pairwise_disjoint_cylShell r hij).mono sdiff_subset sdiff_subset)]
  have hD_bad : ∑' j : ℕ, J_bad j = ∫⁻ ξ in D ∩ G, w ξ := by
    have hunion : D ∩ G = ⋃ j : ℕ, cylShell r j ∩ G := by
      rw [show D = ⋃ j : ℕ, cylShell r j from compl_horizCylinder_eq_iUnion_cylShell hr,
        Set.iUnion_inter]
    rw [hunion, lintegral_iUnion (fun j ↦ (measurableSet_cylShell r j).inter hG_meas)
      (fun i j hij ↦ (pairwise_disjoint_cylShell r hij).mono inter_subset_left inter_subset_left)]
  have hbad_total : ∫⁻ ξ in D ∩ G, w ξ ≤
      (∑' i : ℕ, ENNReal.ofReal γ ^ (i + 1)) * ∫⁻ ξ in D \ G, w ξ := by
    rw [← hD_bad, ← ENNReal.tsum_mul_right]
    calc ∑' j : ℕ, J_bad j
        ≤ ∑' j : ℕ, ∑' i : ℕ, ENNReal.ofReal γ ^ (i + 1) * J_good (j + (i + 1) * m) :=
          tsum_le_tsum hbad_bound
      _ = ∑' i : ℕ, ∑' j : ℕ, ENNReal.ofReal γ ^ (i + 1) * J_good (j + (i + 1) * m) := tsum_comm
      _ ≤ ∑' i : ℕ, ENNReal.ofReal γ ^ (i + 1) * ∫⁻ ξ in D \ G, w ξ := by
          refine tsum_le_tsum fun i ↦ ?_
          rw [ENNReal.tsum_mul_left, ← hD_good]
          exact mul_le_mul_right
            (tsum_comp_le_tsum_of_injective (add_left_injective ((i + 1) * m)) J_good) _
  have htotal : ∫⁻ ξ in D, w ξ ≤ ENNReal.ofReal (1 - γ)⁻¹ * ∫⁻ ξ in D \ G, w ξ := by
    have hdisj : Disjoint (D \ G) (D ∩ G) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hsplit_D : ∫⁻ ξ in D, w ξ = (∫⁻ ξ in D \ G, w ξ) + ∫⁻ ξ in D ∩ G, w ξ := by
      rw [← lintegral_union (hD_meas.inter hG_meas) hdisj, Set.sdiff_union_inter]
    rw [hsplit_D, ← one_add_tsum_geom_succ hγ_pos.le hγ_lt, add_mul, one_mul]; gcongr
  calc ∫⁻ ξ in D, w ξ
      ≤ ENNReal.ofReal (1 - γ)⁻¹ * ∫⁻ ξ in D \ G, w ξ := htotal
    _ ≤ ENNReal.ofReal (1 - γ)⁻¹ *
          (ENNReal.ofReal (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S) *
            ∫⁻ ξ in D \ G, ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
              (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α))) := by
        gcongr; exact property_4 hD_meas f.continuous.measurable hp_pos hs.1 hα hR_pos hS_pos
    _ = ENNReal.ofReal C * ∫⁻ ξ in D \ G, ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hγ_lt.le))]
    _ ≤ ENNReal.ofReal C * horizGagliardoEnergy D p s α f := by
        rw [horizGagliardoEnergy_def]; gcongr; exact sdiff_subset

/-- Fixed-radius specialization of `lemma_3_1`. -/
theorem lemma_3_1_of_pos [NeZero n] {p s α r : ℝ} (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1)
    (hα : 0 ≤ α) (hsub : s * p + α < (homDimNat n : ℝ) - 2) (hr : 0 < r) :
    ∃ C > 0, ∀ f : C_c(HeisenbergGroupN n, ℝ),
      ∫⁻ ξ in (horizCylinder 0 r)ᶜ,
          ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (horizCylinder 0 r)ᶜ p s α f := by
  obtain ⟨C, hC, h⟩ := lemma_3_1 (n := n) hp hs hα hsub
  exact ⟨C, hC, h hr⟩

private lemma downward_shell_iteration {m : ℕ} (hm : 0 < m) {g : ℝ≥0∞}
    (J_good J_bad J_all : ℕ → ℝ≥0∞) (hsplit : ∀ j, J_all j = J_good j + J_bad j)
    (hshift : ∀ j, m ≤ j → J_bad j ≤ g * J_all (j - m)) :
    ∑' t : ℕ, J_bad (t + m) ≤
      (∑' i : ℕ, g ^ (i + 1)) * (∑' u : ℕ, J_good (u + m)) +
        (∑' k : ℕ, g ^ (k + 1)) * (∑ r₀ ∈ Finset.range m, J_all r₀) := by
  have hdown : ∀ k r₀ : ℕ, J_bad (r₀ + (k + 1) * m) ≤
      (∑ i ∈ Finset.range k, g ^ (i + 1) * J_good (r₀ + (k - i) * m)) +
        g ^ (k + 1) * J_all r₀ := by
    intro k; induction k with
    | zero =>
      intro r₀
      simpa only [Finset.range_zero, Finset.sum_empty, zero_add, one_mul, pow_one,
        Nat.add_sub_cancel] using hshift (r₀ + m) (Nat.le_add_left m r₀)
    | succ k ih =>
      intro r₀
      have hsub_eq : r₀ + (k + 2) * m - m = r₀ + (k + 1) * m := by
        rw [show r₀ + (k + 2) * m = (r₀ + (k + 1) * m) + m by ring, Nat.add_sub_cancel]
      have h1 : J_bad (r₀ + (k + 2) * m) ≤ g * J_good (r₀ + (k + 1) * m) +
          g * J_bad (r₀ + (k + 1) * m) := by
        rw [← mul_add, ← hsplit]
        exact hsub_eq ▸ hshift (r₀ + (k + 2) * m) (by
          rw [show r₀ + (k + 2) * m = (r₀ + (k + 1) * m) + m by ring]; exact Nat.le_add_left _ _)
      have h2 : g * J_good (r₀ + (k + 1) * m) + g * J_bad (r₀ + (k + 1) * m) ≤
          g * J_good (r₀ + (k + 1) * m) + g * ((∑ i ∈ Finset.range k,
            g ^ (i + 1) * J_good (r₀ + (k - i) * m)) + g ^ (k + 1) * J_all r₀) :=
        add_le_add_right (mul_le_mul_right (ih r₀) g) _
      refine (h1.trans h2).trans_eq ?_
      rw [mul_add, Finset.mul_sum, ← add_assoc, ← mul_assoc, ← pow_succ']
      congr 1
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, zero_add, pow_one, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← pow_succ', show i + 1 + 1 = 1 + (i + 1) by omega]
  have hbad_pt : ∀ t : ℕ, J_bad (t + m) ≤
      (∑' i : ℕ, if (i + 1) * m ≤ t then g ^ (i + 1) * J_good (t + m - (i + 1) * m) else 0) +
      g ^ (t / m + 1) * J_all (t % m) := fun t ↦ by
    let k := t / m; let r₀ := t % m
    have ht_eq : r₀ + (k + 1) * m = t + m := by
      have := Nat.mod_add_div t m; dsimp only [k, r₀]; nlinarith
    refine (ht_eq ▸ hdown k r₀).trans (add_le_add_left ?_ _)
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (sum_le_tsum (Finset.range k))
    have hcond : (i + 1) * m ≤ t :=
      (Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans
        (Nat.div_mul_le_self t m)
    have hidx : r₀ + (k - i) * m = t + m - (i + 1) * m := by
      have h1 : (k - i) * m + (i + 1) * m = (k + 1) * m := by
        rw [← add_mul]; congr 1; have := Finset.mem_range.mp hi; omega
      have h2 : r₀ + (k - i) * m + (i + 1) * m = t + m := by
        rw [add_assoc, h1]; exact ht_eq
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hidx]
  have htsum_good : (∑' t : ℕ, ∑' i : ℕ, if (i + 1) * m ≤ t then
      g ^ (i + 1) * J_good (t + m - (i + 1) * m) else 0) =
      (∑' i : ℕ, g ^ (i + 1)) * (∑' u : ℕ, J_good (u + m)) := by
    rw [tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨u, _⟩ ↦ u + (i + 1) * m) ?_ ?_ ?_
    · intro ⟨u₁, _⟩ ⟨u₂, _⟩ h; dsimp only at h; exact Subtype.ext (Nat.add_right_cancel h)
    · intro t ht
      simp only [Function.mem_support, ne_eq] at ht
      have hle : (i + 1) * m ≤ t := by
        by_contra h; exact ht (ite_eq_right_iff.mpr fun hc ↦ absurd hc h)
      have hne : g ^ (i + 1) * J_good (t - (i + 1) * m + m) ≠ 0 := by
        have : t - (i + 1) * m + m = t + m - (i + 1) * m := by omega
        rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), ← this] at ht
      exact ⟨⟨t - (i + 1) * m, hne⟩, by dsimp only; exact Nat.sub_add_cancel hle⟩
    · intro ⟨u, _⟩
      dsimp only
      have hle : (i + 1) * m ≤ u + (i + 1) * m := Nat.le_add_left _ _
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
        show u + (i + 1) * m + m - (i + 1) * m = u + m by omega]
  have htsum_A : (∑' t : ℕ, g ^ (t / m + 1) * J_all (t % m)) =
      (∑' k : ℕ, g ^ (k + 1)) * (∑ r₀ ∈ Finset.range m, J_all r₀) := by
    rw [← ENNReal.tsum_mul_right]
    let e : ℕ × Fin m ≃ ℕ :=
      { toFun := fun q ↦ q.1 * m + q.2.1
        invFun := fun t ↦ (t / m, ⟨t % m, Nat.mod_lt t hm⟩)
        left_inv := fun ⟨k, ⟨r₀, hr₀⟩⟩ ↦ Prod.ext
          (by dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr₀,
                zero_add])
          (Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]))
        right_inv := fun t ↦ by dsimp only; rw [mul_comm, Nat.div_add_mod] }
    rw [← e.tsum_eq, tsum_prod']
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range J_all m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    have he : e (k, r₀) = k * m + r₀.1 := rfl
    have h1 : (k * m + r₀.1) / m = k := by
      rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r₀.2, zero_add]
    have h2 : (k * m + r₀.1) % m = r₀.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₀.2]
    rw [he, h1, h2]
  exact (tsum_le_tsum hbad_pt).trans_eq (by rw [tsum_add, htsum_good, htsum_A])

/-- **Repaired supercritical exterior cylinder inequality (asymmetric form)**: for $n \ge 1$,
$p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with $s p + \alpha > Q - 2$, there exist $C > 0$ and
$m \in \mathbb{N}$ independent of $r > 0$ controlling the exterior weighted $L^p$ integral on
$B_z(0, 2^m r)^c$ by the asymmetric fractional Gagliardo integral over
$B_z(0, 2^m r)^c \times B_z(0, r)^c$ plus the shell integral on
$B_z(0, 2^m r) \setminus B_z(0, r)$. -/
theorem lemma_3_2_asymmetric [NeZero n] {p s α : ℝ} (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1)
    (hα : 0 ≤ α) (hsup : (homDimNat n : ℝ) - 2 < s * p + α) :
    ∃ C > 0, ∃ m : ℕ, ∀ {r : ℝ}, 0 < r → ∀ f : C_c(HeisenbergGroupN n, ℝ),
      ∫⁻ ξ in (horizCylinder 0 (2 ^ m * r))ᶜ,
          ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
        ENNReal.ofReal C *
          ((∫⁻ ξ in (horizCylinder 0 (2 ^ m * r))ᶜ, ∫⁻ ξ' in (horizCylinder 0 r)ᶜ,
              ENNReal.ofReal (|f ξ - f ξ'| ^ p /
                (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α))) +
            ∫⁻ ξ in horizCylinder 0 (2 ^ m * r) \ horizCylinder 0 r,
              ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hspα : 0 ≤ s * p + α := add_nonneg (mul_nonneg hs.1.le hp_pos.le) hα
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  let δ : ℝ := (s * p + α) - ((homDimNat n : ℝ) - 2)
  have hδ : 0 < δ := sub_pos.mpr hsup
  have hv₁_pos : 0 < (volume (Metric.ball (0 : HorizSpace n) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hsub2n_pos : (0 : ℝ) < 2 ^ (2 * n) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (mul_ne_zero two_ne_zero (NeZero.ne n)))
  let A_ann : ℝ := (2 ^ (2 * n) - 1) * (volume (Metric.ball (0 : HorizSpace n) 1)).toReal
  have hA_pos : 0 < A_ann := mul_pos hsub2n_pos hv₁_pos
  obtain ⟨m, hm_pos, hm_gt⟩ := exists_shift_step (p := p) (s := s) (α := α) hδ
  let γ : ℝ := 2 ^ (p + 1 + (s * p + α)) / (2 : ℝ) ^ (δ * (m : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 := (div_lt_one (Real.rpow_pos_of_pos zero_lt_two _)).mpr hm_gt
  let R : ℝ := 2 * (50 : ℝ) ^ (1 / 4 : ℝ)
  have hR_pos : 0 < R := by positivity
  let S : ℝ := A_ann / ((2 : ℝ) ^ (m * (2 * n)) * 2 ^ (homDimNat n))
  have hS_pos : 0 < S := by positivity
  let C₁ : ℝ := (1 - γ)⁻¹ * (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S)
  let C₂ : ℝ := γ * (1 - γ)⁻¹
  let C : ℝ := max C₁ C₂
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _), m, fun {r} hr f ↦ ?_⟩
  let D : Set (HeisenbergGroupN n) := (horizCylinder 0 r)ᶜ
  let Bc : Set (HeisenbergGroupN n) := (horizCylinder 0 (2 ^ m * r))ᶜ
  let A_set : Set (HeisenbergGroupN n) := horizCylinder 0 (2 ^ m * r) \ horizCylinder 0 r
  have hD_meas : MeasurableSet D := (measurableSet_horizCylinder 0 r).compl
  have hBc_meas : MeasurableSet Bc := (measurableSet_horizCylinder 0 _).compl
  have hBc_sub_D : Bc ⊆ D := fun ξ hξ ↦ by
    simp only [Bc, D, Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt] at *
    exact (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)) hr.le :
      r ≤ 2 ^ m * r).trans hξ
  let G : Set (HeisenbergGroupN n) := wholeSpaceBadSet D p R S f
  have hG_meas : MeasurableSet G := measurableSet_wholeSpaceBadSet hD_meas f.continuous.measurable
  let w : HeisenbergGroupN n → ℝ≥0∞ :=
    fun ξ ↦ ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))
  have hshell_sub : ∀ j : ℕ, cylShell (n := n) r j ⊆ D := fun j ξ hξ ↦ by
    dsimp only [D]; rw [compl_horizCylinder_eq_iUnion_cylShell hr]; exact Set.mem_iUnion.mpr ⟨j, hξ⟩
  have hshift : ∀ j : ℕ, m ≤ j → ∫⁻ ξ in cylShell r j ∩ G, w ξ ≤
      ENNReal.ofReal γ * ∫⁻ ξ' in cylShell r (j - m), w ξ' := fun j hjm ↦ by
    refine lintegral_cylShell_bad_le_shift hD_meas hp_pos hspα hR_pos hS_pos hr j (j - m)
      (hshell_sub j) (hshell_sub (j - m)) ?_ ?_ ?_ f
    · intro ℓ ξ hξ ξ' hξ'
      have hd := dist_lt_of_mem_cylCell hr le_rfl (Nat.sub_le j m) le_rfl hξ hξ'
      have hpow : (2 : ℝ) ^ (j + 1) * r = 2 * (2 ^ j * r) := by rw [pow_succ]; ring
      calc dist ξ' ξ < (50 : ℝ) ^ (1 / 4 : ℝ) * (2 ^ (j + 1) * r) := hd
        _ = R * (2 ^ j * r) := by dsimp only [R]; rw [hpow]; ring
        _ < R * ‖horizProj ξ‖ := mul_lt_mul_of_pos_left (mem_cylCell_iff.mp hξ).1 hR_pos
    · intro ℓ ξ hξ
      rw [volume_cylCell hr (j - m) j ℓ]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz_pow : ‖horizProj ξ‖ ^ homDimNat n ≤ (2 ^ (j + 1) * r) ^ homDimNat n :=
        pow_le_pow_left₀ (norm_nonneg _) (mem_cylCell_iff.mp hξ).2.1.le _
      have heq : S * (2 ^ (j + 1) * r) ^ homDimNat n =
          (2 ^ ((j - m) * (2 * n)) * r ^ (2 * n) * (2 ^ (2 * n) - 1) *
            (volume (Metric.ball (0 : HorizSpace n) 1)).toReal) * (2 ^ (2 * j) * r ^ 2) := by
        have hQn : homDimNat n = 2 * n + 2 := rfl
        have h1 : (2 : ℝ) ^ (j * (2 * n)) = 2 ^ ((j - m) * (2 * n)) * 2 ^ (m * (2 * n)) := by
          rw [← pow_add, ← add_mul, Nat.sub_add_cancel hjm]
        have h2j1 : ((2 : ℝ) ^ (j + 1) * r) ^ homDimNat n =
            2 ^ (j * (2 * n)) * 2 ^ (2 * j) * 2 ^ (homDimNat n) * (r ^ (2 * n) * r ^ 2) := by
          rw [mul_pow, ← pow_mul, add_mul, one_mul, pow_add, hQn, mul_add, pow_add, pow_add,
            mul_comm j 2]
          ring
        dsimp only [S, A_ann]
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) (m * (2 * n))).ne'
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) (homDimNat n)).ne'
        rw [h2j1, h1]; field_simp
      exact (mul_le_mul_of_nonneg_left hz_pow hS_pos.le).trans_eq heq
    · intro ℓ
      rw [cylCell_vol_ratio_eq hr j (j - m) j ℓ]
      have hdiv_r : (2 : ℝ) ^ (j - m + 1) * r / (2 ^ j * r) = 2 / 2 ^ m := by
        have h2j : (2 : ℝ) ^ j = 2 ^ (j - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
        rw [pow_succ, h2j]
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) (j - m)).ne'
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) m).ne'; have := hr.ne'; field_simp
      have hvol_eq : (2 : ℝ) ^ (j * (2 * n)) / 2 ^ ((j - m) * (2 * n)) =
          (2 : ℝ) ^ (((homDimNat n : ℝ) - 2) * (m : ℝ)) := by
        have h1 : (2 : ℝ) ^ (j * (2 * n)) = 2 ^ ((j - m) * (2 * n)) * 2 ^ (m * (2 * n)) := by
          rw [← pow_add, ← add_mul, Nat.sub_add_cancel hjm]
        rw [h1, show ((homDimNat n : ℝ) - 2) * (m : ℝ) = ((m * (2 * n) : ℕ) : ℝ) by
            rw [hQ]; push_cast; ring, Real.rpow_natCast]
        have := (pow_pos (zero_lt_two : (0 : ℝ) < 2) ((j - m) * (2 * n))).ne'; field_simp
      rw [hdiv_r, hvol_eq, Real.div_rpow zero_le_two (by positivity),
        ← Real.rpow_natCast 2 m, ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ) (s * p + α)]
      refine le_of_eq ?_
      dsimp only [γ, δ]
      have hnum : (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (s * p + α) = 2 ^ (p + 1 + (s * p + α)) :=
        (Real.rpow_add zero_lt_two _ _).symm
      have hden : (2 : ℝ) ^ ((s * p + α - ((homDimNat n : ℝ) - 2)) * (m : ℝ)) =
          (2 : ℝ) ^ ((s * p + α) * (m : ℝ)) / (2 : ℝ) ^ (((homDimNat n : ℝ) - 2) * (m : ℝ)) := by
        rw [sub_mul, Real.rpow_sub zero_lt_two]
      rw [hden, ← hnum]
      have := (Real.rpow_pos_of_pos zero_lt_two (((homDimNat n : ℝ) - 2) * (m : ℝ))).ne'
      have := (Real.rpow_pos_of_pos zero_lt_two ((s * p + α) * (m : ℝ))).ne'
      field_simp
  let J_good : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ ξ in cylShell r j \ G, w ξ
  let J_bad : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ ξ in cylShell r j ∩ G, w ξ
  let J_all : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ ξ in cylShell r j, w ξ
  have hsplit_shell : ∀ j : ℕ, J_all j = J_good j + J_bad j := fun j ↦ by
    have hdisj : Disjoint (cylShell (n := n) r j \ G) (cylShell r j ∩ G) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    rw [← lintegral_union ((measurableSet_cylShell r j).inter hG_meas) hdisj,
      Set.sdiff_union_inter]
  have hBc_u : Bc = ⋃ t : ℕ, cylShell r (t + m) := by
    dsimp only [Bc]; rw [compl_horizCylinder_eq_iUnion_cylShell (by positivity)]
    exact iUnion_congr fun t ↦ cylShell_two_pow_mul r m t
  have hBc_good : ∑' t : ℕ, J_good (t + m) = ∫⁻ ξ in Bc \ G, w ξ := by
    rw [show Bc \ G = ⋃ t : ℕ, cylShell r (t + m) \ G by rw [hBc_u, Set.iUnion_sdiff],
      lintegral_iUnion (fun t ↦ (measurableSet_cylShell r (t + m)).diff hG_meas)
        (fun t₁ t₂ hne ↦ (pairwise_disjoint_cylShell r (by omega)).mono sdiff_subset sdiff_subset)]
  have hBc_bad : ∑' t : ℕ, J_bad (t + m) = ∫⁻ ξ in Bc ∩ G, w ξ := by
    rw [show Bc ∩ G = ⋃ t : ℕ, cylShell r (t + m) ∩ G by rw [hBc_u, Set.iUnion_inter],
      lintegral_iUnion (fun t ↦ (measurableSet_cylShell r (t + m)).inter hG_meas)
        (fun t₁ t₂ hne ↦ (pairwise_disjoint_cylShell r (by omega)).mono
          inter_subset_left inter_subset_left)]
  have hA_sum : ∑ r₀ ∈ Finset.range m, J_all r₀ = ∫⁻ ξ in A_set, w ξ := by
    dsimp only [A_set]
    rw [horizCylinder_diff_eq_biUnion_cylShell hr.le m,
      lintegral_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_cylShell r hij)
        (fun j _ ↦ measurableSet_cylShell r j)]
  have hbad_total : ∫⁻ ξ in Bc ∩ G, w ξ ≤
      (∑' i : ℕ, ENNReal.ofReal γ ^ (i + 1)) * (∫⁻ ξ in Bc \ G, w ξ) +
        (∑' k : ℕ, ENNReal.ofReal γ ^ (k + 1)) * ∫⁻ ξ in A_set, w ξ := by
    rw [← hBc_bad, ← hBc_good, ← hA_sum]
    exact downward_shell_iteration hm_pos J_good J_bad J_all hsplit_shell hshift
  have hgeom1 : ∑' k : ℕ, ENNReal.ofReal γ ^ (k + 1) = ENNReal.ofReal C₂ := by
    rw [ENNReal.tsum_geometric_add_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hγ_pos.le,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hγ_lt), ← ENNReal.ofReal_mul hγ_pos.le]
  have hsplit_Bc : ∫⁻ ξ in Bc, w ξ = (∫⁻ ξ in Bc \ G, w ξ) + ∫⁻ ξ in Bc ∩ G, w ξ := by
    have hdisj : Disjoint (Bc \ G) (Bc ∩ G) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    rw [← lintegral_union (hBc_meas.inter hG_meas) hdisj, Set.sdiff_union_inter]
  have hgood_Bc : ∫⁻ ξ in Bc \ G, w ξ ≤
      ENNReal.ofReal (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S) *
        ∫⁻ ξ in Bc, ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) :=
    (property_4_subset hD_meas (hBc_meas.diff hG_meas) (sdiff_subset_sdiff hBc_sub_D Subset.rfl)
      hp_pos hs.1 hα hR_pos hS_pos).trans (mul_le_mul_right (lintegral_mono_set sdiff_subset) _)
  calc ∫⁻ ξ in Bc, w ξ
      ≤ (∫⁻ ξ in Bc \ G, w ξ) +
          ((∑' i : ℕ, ENNReal.ofReal γ ^ (i + 1)) * (∫⁻ ξ in Bc \ G, w ξ) +
            (∑' k : ℕ, ENNReal.ofReal γ ^ (k + 1)) * ∫⁻ ξ in A_set, w ξ) := by
        rw [hsplit_Bc]; gcongr
    _ = ENNReal.ofReal (1 - γ)⁻¹ * (∫⁻ ξ in Bc \ G, w ξ) +
          ENNReal.ofReal C₂ * ∫⁻ ξ in A_set, w ξ := by
        rw [← add_assoc, ← one_add_tsum_geom_succ hγ_pos.le hγ_lt, add_mul, one_mul, hgeom1]
    _ ≤ ENNReal.ofReal C₁ * (∫⁻ ξ in Bc, ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α))) +
          ENNReal.ofReal C₂ * ∫⁻ ξ in A_set, w ξ := by
        refine add_le_add_left ?_ _
        calc ENNReal.ofReal (1 - γ)⁻¹ * ∫⁻ ξ in Bc \ G, w ξ
            ≤ ENNReal.ofReal (1 - γ)⁻¹ *
                (ENNReal.ofReal (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S) * _) := by
              gcongr
          _ = ENNReal.ofReal C₁ * _ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hγ_lt.le))]
    _ ≤ ENNReal.ofReal C * _ + ENNReal.ofReal C * ∫⁻ ξ in A_set, w ξ :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    _ = ENNReal.ofReal C * _ := (mul_add _ _ _).symm

/-- **Repaired supercritical exterior cylinder inequality (symmetric energy form)**: for $n \ge 1$,
$p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with $s p + \alpha > Q - 2$, there exist $C > 0$ and
$m \in \mathbb{N}$ independent of $r > 0$ such that for all $f \in C_c(\mathbb{H}^n)$,
$\int_{B_z(0, 2^m r)^c} |f(\xi)|^p \|z\|^{-(sp+\alpha)} \, d\xi \le C (\mathcal{E}_{B_z(0, r)^c}(f)
+ \int_{B_z(0, 2^m r) \setminus B_z(0, r)} |f(\xi)|^p \|z\|^{-(sp+\alpha)} \, d\xi)$. -/
theorem lemma_3_2 [NeZero n] {p s α : ℝ} (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1)
    (hα : 0 ≤ α) (hsup : (homDimNat n : ℝ) - 2 < s * p + α) :
    ∃ C > 0, ∃ m : ℕ, ∀ {r : ℝ}, 0 < r → ∀ f : C_c(HeisenbergGroupN n, ℝ),
      ∫⁻ ξ in (horizCylinder 0 (2 ^ m * r))ᶜ,
          ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
        ENNReal.ofReal C *
          (horizGagliardoEnergy (horizCylinder 0 r)ᶜ p s α f +
            ∫⁻ ξ in horizCylinder 0 (2 ^ m * r) \ horizCylinder 0 r,
              ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))) := by
  obtain ⟨C, hC, m, h⟩ := lemma_3_2_asymmetric (n := n) hp hs hα hsup
  refine ⟨C, hC, m, fun {r} hr f ↦ (h hr f).trans ?_⟩
  rw [horizGagliardoEnergy_def]
  have hsub : (horizCylinder (0 : HorizSpace n) (2 ^ m * r))ᶜ ⊆ (horizCylinder 0 r)ᶜ :=
    fun ξ hξ ↦ by
      simp only [Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt] at *
      exact (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)) hr.le :
        r ≤ 2 ^ m * r).trans hξ
  gcongr

end ExteriorCylinderEstimates

end Papers.arxiv_2412_07439
