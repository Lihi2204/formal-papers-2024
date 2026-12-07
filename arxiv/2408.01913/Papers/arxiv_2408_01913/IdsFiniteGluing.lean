module

public import Papers.arxiv_2408_01913.IdsCollarGluing

/-!
# Finite-Volume Gluing on Resonant-Excised Enlarged Boxes

This module formalizes the core finite-volume gluing step of Section 7 of `arXiv:2408.01913v2`
(`ShiWen-manuscript.tex`):

1. **Goodness after block excision (`ids_good_set_sdiff_blocks`)**: removing all scale-`(s + 1)`
   inner blocks `Ω_k^{s+1}` whose enlarged blocks lie inside `Λtilde` yields an `s`-good subset
   `Λ'_N` (covering both `s = 0` and `s ≥ 1`).
2. **In-strip finite-volume gluing (`ids_in_strip_greenOp_lt`)**: excising only the
   `η^(1/2 - μ/2)`-resonant scale-`(s + 1)` blocks `𝒦` from `Λtilde`, combining `s`-good gluing on
   `Λ'_N` with right-collar elimination (`ids_right_collar_MN_exists`) and 3-zone outer-block row
   bounds (`gluing_row_bounds_threeZone`) on `Λ''_N \ Λ'_N` yields invertibility of
   `shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)` on `Λ''_N` and
   `sobolevNorm 0 (greenOp Λ''_N T) < ENNReal.ofReal ((1 / 2) * η⁻¹)`.

## Main declarations

- `ids_good_set_sdiff_blocks`: `s`-goodness after excising all `(s + 1)`-blocks inside `Λtilde`.
- `ids_in_strip_greenOp_lt`: finite-volume gluing on `Λ''_N` giving `< (1 / 2) * η⁻¹`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 7 (`\eqref{idsql}`,
`\eqref{et-1}`, lines 2911–3017).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Set Topology
open scoped ENNReal NNReal

/-! ### Finite-Volume Gluing on `Λ''_N` -/

section FiniteVolumeGluing

variable {d : ℕ}

/-- Excising every scale-`(s + 1)` inner block `Ω_k^{s+1}` whose enlarged block lies inside
`Λtilde` produces an `s`-good subset `Λ'_N` (both at `s = 0` and at `s ≥ 1`). -/
theorem ids_good_set_sdiff_blocks {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    {s : ℕ} (hAC : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) (hBs1 : ScalePropB H ω γ ε₀ (s + 1))
    (hCs1 : ScalePropC H ω γ ε₀ (s + 1))
    {θ : ℝ} {Λtilde : Finset (Fin d → ℤ)}
    (hclosed : ∀ t ∈ Finset.Icc 1 (s + 1), ∀ k ∈ H.P_set θ t,
      (Λtilde ∩ omegaTildeBlock H t k).Nonempty → omegaTildeBlock H t k ⊆ Λtilde)
    {P_Λ : Finset (Fin d → ℝ)}
    (hP_Λ : ∀ k, k ∈ P_Λ ↔ k ∈ H.P_set θ (s + 1) ∧ omegaTildeBlock H (s + 1) k ⊆ Λtilde) :
    IsGoodAtScale H ω γ ε₀ s θ (Λtilde \ P_Λ.biUnion (omegaBlock H (s + 1))) := by
  let Λ' := Λtilde \ P_Λ.biUnion (omegaBlock H (s + 1))
  refine ⟨fun s' hs' k' hk' k hk hsub1 hsub2 ↦ ?_, fun k hk hsub hq ↦ ?_⟩
  · have hne_k' : (omegaTildeBlock H s' k').Nonempty := omegaTildeBlock_nonempty_of_propAC (by
      rcases Nat.eq_zero_or_pos s' with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (hAC s' (Finset.mem_Icc.mpr ⟨hpos, by omega⟩))) (hk'.elim And.left And.left)
    obtain ⟨x, hx⟩ := hne_k'
    have hxΛ' : x ∈ Λ' := hsub1 hx
    have hxB : x ∈ omegaBlock H (s' + 1) k := hsub2 hx
    have hs'1 : s' + 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hAs'1 : ScalePropA H ω τ γ ε₀ (s' + 1) := by
      rcases Nat.lt_or_eq_of_le (show s' + 1 ≤ s by omega) with hlt | heq
      · exact (hAC (s' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      · exact heq ▸ (hAC s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
    have hxt : x ∈ omegaTildeBlock H (s' + 1) k :=
      intBlockOfTemplate_mono hAs'1.B_sub_Btilde k hxB
    have hsub_t : omegaTildeBlock H (s' + 1) k ⊆ Λtilde :=
      hclosed (s' + 1) hs'1 k hk ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxΛ').1, hxt⟩⟩
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨hsub_t hy, fun hyU ↦ ?_⟩
    rw [Finset.mem_biUnion] at hyU
    obtain ⟨j, hjP, hyB⟩ := hyU
    have hnest := hAs1.nest_B θ j ((hP_Λ j).mp hjP).1 (s' + 1) (by omega) k hk
      ⟨y, Finset.mem_inter.mpr ⟨hyB, hy⟩⟩
    exact (Finset.mem_sdiff.mp hxΛ').2 (Finset.mem_biUnion.mpr ⟨j, hjP, hnest hxt⟩)
  · obtain ⟨j, hjP, hsub_j⟩ := hBs1 θ k (by simpa using hq)
    have hne_k : (omegaTildeBlock H s k).Nonempty := omegaTildeBlock_nonempty_of_propAC (by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (hAC s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩))) hk
    obtain ⟨x, hx⟩ := hne_k
    have hxΛ' : x ∈ Λ' := hsub hx
    have hxB : x ∈ omegaBlock H (s + 1) j := hsub_j hx
    have hxBt : x ∈ omegaTildeBlock H (s + 1) j :=
      intBlockOfTemplate_mono hAs1.B_sub_Btilde j hxB
    have hsub_jt : omegaTildeBlock H (s + 1) j ⊆ Λtilde :=
      hclosed (s + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) j hjP
        ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxΛ').1, hxBt⟩⟩
    have hj_mem : j ∈ P_Λ := (hP_Λ j).mpr ⟨hjP, hsub_jt⟩
    exact (Finset.mem_sdiff.mp hxΛ').2 (Finset.mem_biUnion.mpr ⟨j, hj_mem, hxB⟩)

private def idsThreeZoneRadius (H : ScaleHierarchy d) (ω : Fin d → ℝ) (τ γ ε₀ : ℝ) (s : ℕ) : ℝ :=
  let _ : Decidable (IsCaseC2At H ω τ γ ε₀ 0 s) := Classical.dec _
  if IsCaseC2At H ω τ γ ε₀ 0 s then (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5
  else (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3

private lemma ids_threeZone_geom {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ} {s : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H.P_set θ (s + 1))
    {Λ'' : Finset (Fin d → ℤ)} :
    let X := omegaTildeBlock H (s + 1) k
    let Z₀ := omegaBlock H (s + 1) k
    let R_zone : ℝ := idsThreeZoneRadius H ω τ γ ε₀ s
    let Z₁ := X.filter fun n ↦ ‖intToReal n - k‖ ≤ (1 / 2) * R_zone
    1 ≤ R_zone ∧ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ R_zone ∧
      1 + 4 * R_zone ≤ 5 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 ∧
      Z₀ ⊆ Z₁ ∧ Z₁ ⊆ X ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 4 * R_zone) ∧
      (∀ m ∈ Z₁, ∀ n ∈ Λ'' \ X, R_zone / 4 ≤ ‖m - n‖) ∧
      (∀ m ∈ Z₀, ∀ n ∈ X \ Z₁, R_zone / 8 ≤ ‖m - n‖) := by
  classical
  intro X Z₀ R_zone Z₁
  have hN1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) :=
    Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 (s + 1))
  have hN500 : (500 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) :=
    scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow (by omega)
  have hprev : 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 < (scaleN τ γ ε₀ (s + 1) : ℝ) / 10 := hN_grow s
  have hN3_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := one_le_pow₀ hN1
  have hN5_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := one_le_pow₀ hN1
  have hN3_5 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
    pow_le_pow_right₀ hN1 (by omega)
  have hN1_3 : (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 :=
    le_self_pow₀ hN1 (by omega)
  have hZ₀_out : ∀ m ∈ Z₀, ‖intToReal m - k‖ ≤ R_zone / 4 := fun m hm ↦ by
    have hmB : intToReal m - k ∈ H.B_tpl (s + 1) := mem_omegaBlock.mp hm
    dsimp only [R_zone, idsThreeZoneRadius]; split_ifs with hc2
    · obtain ⟨_, _, _, _, _, hB_out, _, _⟩ := hAs1.caseC2 (by simpa using hc2)
      have h1 := hB_out _ hmB; simp only [Nat.add_sub_cancel] at h1
      have hsq : (404 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 := by nlinarith
      have hp5 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 =
          (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by ring
      nlinarith
    · have hc1 : IsCaseC1At H ω τ γ ε₀ 0 s :=
        (not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2
      obtain ⟨_, _, _, hB_out, _, _⟩ := hAs1.caseC1 (by simpa using hc1)
      have h1 := hB_out _ hmB; simp only [Nat.add_sub_cancel] at h1
      have hsq : (5 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 := by nlinarith
      have hp3 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 =
          (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) := by ring
      nlinarith
  have hX_out : ∀ x ∈ X, ‖intToReal x - k‖ ≤ (11 / 10) * R_zone := fun x hx ↦ by
    have hxBt : intToReal x - k ∈ H.Btilde_tpl (s + 1) := mem_omegaTildeBlock.mp hx
    dsimp only [R_zone, idsThreeZoneRadius]; split_ifs with hc2
    · obtain ⟨_, _, _, _, _, _, _, hBt_out⟩ := hAs1.caseC2 (by simpa using hc2)
      have h1 := hBt_out _ hxBt; simp only [Nat.add_sub_cancel] at h1
      nlinarith [le_trans hN1_3 hN3_5]
    · have hc1 : IsCaseC1At H ω τ γ ε₀ 0 s :=
        (not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2
      obtain ⟨_, _, _, _, _, hBt_out⟩ := hAs1.caseC1 (by simpa using hc1)
      have h1 := hBt_out _ hxBt; simp only [Nat.add_sub_cancel] at h1
      nlinarith
  have hX_in : ∀ n : Fin d → ℤ, n ∉ X → R_zone < ‖intToReal n - k‖ := fun n hn ↦ by
    by_contra hle; push Not at hle
    have hlat := intToReal_sub_mem_shiftedLattice (hAs1.P_sub θ hk) n
    apply hn
    rw [show n ∈ X ↔ intToReal n - k ∈ H.Btilde_tpl (s + 1) from mem_omegaTildeBlock]
    dsimp only [R_zone, idsThreeZoneRadius] at hle; split_ifs at hle with hc2
    · exact (hAs1.caseC2 (by simpa using hc2)).2.2.2.2.2.2.1 _ hlat hle
    · have hc1 : IsCaseC1At H ω τ γ ε₀ 0 s :=
        (not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2
      exact (hAs1.caseC1 (by simpa using hc1)).2.2.2.2.1 _ hlat hle
  have hR1 : 1 ≤ R_zone := by dsimp only [R_zone, idsThreeZoneRadius]; split_ifs <;> assumption
  have hR3 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ R_zone := by
    dsimp only [R_zone, idsThreeZoneRadius]; split_ifs <;> [exact hN3_5; exact le_rfl]
  have h14R : 1 + 4 * R_zone ≤ 5 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
    have hR5 : R_zone ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      dsimp only [R_zone, idsThreeZoneRadius]; split_ifs <;> [exact le_rfl; exact hN3_5]
    linarith
  refine ⟨hR1, hR3, h14R, fun m hm ↦ Finset.mem_filter.mpr
      ⟨intBlockOfTemplate_mono hAs1.B_sub_Btilde k hm, (hZ₀_out m hm).trans (by linarith)⟩,
    Finset.filter_subset _ X, fun x hx y hy ↦ ?_, fun m hm n hn ↦ ?_, fun m hm n hn ↦ ?_⟩
  · have htri : ‖x - y‖ ≤ ‖intToReal x - k‖ + ‖intToReal y - k‖ := by
      rw [← norm_intToReal_sub, show intToReal x - intToReal y =
        (intToReal x - k) - (intToReal y - k) by abel]
      exact norm_sub_le _ _
    linarith [hX_out x hx, hX_out y hy]
  · have hm_le : ‖intToReal m - k‖ ≤ (1 / 2) * R_zone := (Finset.mem_filter.mp hm).2
    have hn_gt : R_zone < ‖intToReal n - k‖ := hX_in n (Finset.mem_sdiff.mp hn).2
    have htri := norm_add_le (intToReal n - intToReal m) (intToReal m - k)
    simp only [sub_add_sub_cancel, norm_intToReal_sub, norm_sub_rev n m] at htri
    linarith
  · have hm_le : ‖intToReal m - k‖ ≤ R_zone / 4 := hZ₀_out m hm
    have hn_gt : (1 / 2) * R_zone < ‖intToReal n - k‖ := by
      by_contra hle; push Not at hle
      exact (Finset.mem_sdiff.mp hn).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1, hle⟩)
    have htri := norm_add_le (intToReal n - intToReal m) (intToReal m - k)
    simp only [sub_add_sub_cancel, norm_intToReal_sub, norm_sub_rev n m] at htri
    linarith

private lemma ids_row_bound_coeff_bounds {d : ℕ} {τ γ α₀ α₁ W_norm ε₀ : ℝ}
    (hτ : 0 < τ) (hdα₀ : (d : ℝ) < α₀) (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    let R_c := (rowsConst d α₀).toReal
    let K_s := max 1 (R_c * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)
    let C_t := tameConst 2 α₁
    let C_s := neumannSeriesConst α₁
    let L_c := R_c * 4 ^ α₀
    let C_MN := max (2 * L_c + C_t * (3 + C_s) * 4 ^ α₁ * (L_c * (1 + K_s) + L_c))
      (1 + C_t * ((5 + C_s) / 2) * 4 ^ α₁ * (1 + K_s))
    2 * step23L0 d τ γ α₀ ε₀ s +
      C_t * (3 + C_s) * (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
        (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
          step23LPos d τ γ α₀ ε₀ s) ≤
      C_MN * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
        (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) ∧
    1 + C_t * ((5 + C_s) / 2) * (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
        (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) ≤
      C_MN * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
        (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by
  intro R_c K_s C_t C_s L_c C_MN
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hds := deltaSeq_pos hγ hε₀ s
  have hds_lt1 := (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 s).le
  have hNs5 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 s))
  have hNs5_pos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) ^ 5 := by positivity
  have hN_pow_mono {a b : ℝ} (hab : a ≤ b) :
      ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ a ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hNs5 hab
  have hδ_pow_mono {a b : ℝ} (hab : a ≤ b) :
      (deltaSeq γ ε₀ s) ^ b ≤ (deltaSeq γ ε₀ s) ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hds hds_lt1 hab
  have h1K : 1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s ≤
      (1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := by
    have hKs_le : step23KPos d τ γ α₀ α₁ W_norm ε₀ s ≤
        K_s * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := by
      refine max_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (Real.one_le_rpow hNs5 hα₀_pos.le))
        (delta_neg_ge_one hγ hγ1 hε₀ hδ0 (r := -(7 : ℝ) / 3) (by norm_num) s)) ?_
      have hW_le : W_norm ≤ max W_norm 1 := le_max_left _ _
      have hpre : R_c * rowBoundConstB α₁ α₀ * W_norm * 4 ^ α₀ * 2 ≤ K_s := by
        refine le_trans ?_ (le_max_right 1 _)
        have hRc0 : 0 ≤ R_c := ENNReal.toReal_nonneg
        have hCbB := (rowBoundConstB_pos α₁ α₀).le
        have h4 : 0 ≤ (4 : ℝ) ^ α₀ := by positivity
        gcongr
      calc _ = (R_c * rowBoundConstB α₁ α₀ * W_norm * 4 ^ α₀ * 2) *
              ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := by ring
        _ ≤ K_s * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := by
            gcongr
    have h1_le : 1 ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hNs5 hα₀_pos.le)
        (delta_neg_ge_one hγ hγ1 hε₀ hδ0 (r := -(7 : ℝ) / 3) (by norm_num) s)
    nlinarith
  have hL0_eq : step23L0 d τ γ α₀ ε₀ s =
      L_c * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15) := by
    rw [step23L0_def]
  have hLp_eq : step23LPos d τ γ α₀ ε₀ s =
      L_c * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := rfl
  have hLc_nn : 0 ≤ L_c := mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hKs_nn : 0 ≤ K_s := zero_le_one.trans (le_max_left 1 _)
  have hCt_nn : 0 ≤ C_t := (tameConst_pos (n := 2) (by omega) α₁).le
  have hCs_nn : 0 ≤ C_s := (neumannSeriesConst_pos α₁).le
  have h4N_rew : (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ =
      4 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ := Real.mul_rpow (by norm_num) hNs5_pos.le
  have hM0_bd : 2 * step23L0 d τ γ α₀ ε₀ s ≤
      2 * L_c * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
        (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by
    rw [hL0_eq]
    have hN := hN_pow_mono (show α₀ ≤ α₁ + 3 * α₀ by linarith)
    have hδ := hδ_pow_mono (show -(101 : ℝ) / 15 ≤ -(31 : ℝ) / 15 by norm_num)
    calc 2 * (L_c * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15))
        = (2 * L_c) * (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
            (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15)) := by ring
      _ ≤ (2 * L_c) * (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
            (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hN hδ (by positivity) (by positivity))
            (by positivity)
      _ = _ := by ring
  have hM1_bd : C_t * (3 + C_s) * (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
        (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
          step23LPos d τ γ α₀ ε₀ s) ≤
      C_t * (3 + C_s) * 4 ^ α₁ * (L_c * (1 + K_s) + L_c) *
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) * (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by
    have hN2a : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ =
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀) := by
      rw [← Real.rpow_add hNs5_pos]; congr 1; ring
    have hδ66 : (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15) * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) =
        (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) := by
      rw [← Real.rpow_add hds]; congr 1; norm_num
    have hterm1 : step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) ≤
        L_c * (1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀) *
          (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by
      have h0 : 0 ≤ step23L0 d τ γ α₀ ε₀ s := step23L0_nonneg hdα₀ hτ hγ hε₀ hδ0 s
      calc step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s)
          ≤ step23L0 d τ γ α₀ ε₀ s * ((1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
              (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3)) := mul_le_mul_of_nonneg_left h1K h0
        _ = L_c * (1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀) *
              (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) := by rw [hL0_eq, ← hN2a, ← hδ66]; ring
        _ ≤ L_c * (1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀) *
              (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) :=
            mul_le_mul_of_nonneg_left (hδ_pow_mono (by norm_num)) (by positivity)
    have hterm2 : step23LPos d τ γ α₀ ε₀ s ≤
        L_c * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀) *
          (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by
      rw [hLp_eq]
      have hN := hN_pow_mono (show α₀ ≤ 2 * α₀ by linarith)
      have hδ := hδ_pow_mono (show -(101 : ℝ) / 15 ≤ -(7 : ℝ) / 3 by norm_num)
      gcongr
    have hsum := add_le_add hterm1 hterm2
    have hNa3 : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀) ≤
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) := by
      rw [← Real.rpow_add hNs5_pos]; exact hN_pow_mono (by linarith)
    calc C_t * (3 + C_s) * (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
            (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
              step23LPos d τ γ α₀ ε₀ s)
        ≤ C_t * (3 + C_s) * (4 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁) *
            ((L_c * (1 + K_s) + L_c) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀) *
              (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15)) := by
          rw [h4N_rew]
          exact mul_le_mul_of_nonneg_left (hsum.trans_eq (by ring)) (by positivity)
      _ = C_t * (3 + C_s) * 4 ^ α₁ * (L_c * (1 + K_s) + L_c) *
            (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (2 * α₀)) *
            (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by ring
      _ ≤ _ := by gcongr
  have hN1_bd : 1 + C_t * ((5 + C_s) / 2) * (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
        (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) ≤
      (1 + C_t * ((5 + C_s) / 2) * 4 ^ α₁ * (1 + K_s)) *
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) * (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by
    have hNa : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ ≤
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) := by
      rw [← Real.rpow_add hNs5_pos]; exact hN_pow_mono (by linarith)
    have hδ := hδ_pow_mono (show -(101 : ℝ) / 15 ≤ -(7 : ℝ) / 3 by norm_num)
    have h1_le : 1 ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
        (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hNs5 (by linarith))
        (delta_neg_ge_one hγ hγ1 hε₀ hδ0 (r := -(101 : ℝ) / 15) (by norm_num) s)
    have h2 : C_t * ((5 + C_s) / 2) * (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
          (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) ≤
        C_t * ((5 + C_s) / 2) * 4 ^ α₁ * (1 + K_s) *
          ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
          (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by
      calc _ ≤ C_t * ((5 + C_s) / 2) * (4 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁) *
              ((1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
                (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3)) := by
            rw [h4N_rew]; exact mul_le_mul_of_nonneg_left h1K (by positivity)
        _ = C_t * ((5 + C_s) / 2) * 4 ^ α₁ * (1 + K_s) *
              (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) *
              (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  refine ⟨(add_le_add hM0_bd hM1_bd).trans ?_, hN1_bd.trans ?_⟩
  · have hle : 2 * L_c + C_t * (3 + C_s) * 4 ^ α₁ * (L_c * (1 + K_s) + L_c) ≤ C_MN :=
      le_max_left _ _
    calc _ = (2 * L_c + C_t * (3 + C_s) * 4 ^ α₁ * (L_c * (1 + K_s) + L_c)) *
            ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
            (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by ring
      _ ≤ _ := by gcongr
  · have hle : 1 + C_t * ((5 + C_s) / 2) * 4 ^ α₁ * (1 + K_s) ≤ C_MN := le_max_right _ _
    gcongr

/-- Main in-strip finite-volume gluing estimate on
`Λ''_N := Λtilde \ 𝒦.biUnion (omegaBlock H (s + 1))`: combines `s`-good gluing on `Λ'_N` with
right-collar elimination and 3-zone outer-block row bounds on `Λ''_N \ Λ'_N` to prove invertibility
of `shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)` on `Λ''_N` and
`sobolevNorm 0 (greenOp Λ''_N T) < ENNReal.ofReal ((1 / 2) * η⁻¹)`. -/
theorem ids_in_strip_greenOp_lt {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hτ : 0 < τ)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε θ₀ : ℂ} {ε₀ : ℝ}
    {E : ℝ} {s : ℕ} {μ η : ℝ}
    (hω : IsDiophantine τ γ ω)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hε₀ : 0 < ε₀) (hb : Step23EpsBounds d τ γ α₀ α₁ κ₁ W_norm R v ε₀)
    (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2)) (hE : (E : ℂ) = v θ₀)
    (hθ0_eq : H.θ_seq 0 = θ₀)
    (hP : ∀ t ≥ 1, SatisfiesPAtScale H R v ω φ ε (E : ℂ) τ γ ε₀ α₁ t)
    (hμ_lo : 3400 * τ / (2 * α₁ + 3097 * τ) ≤ μ) (hμ_hi : μ < 1 / 2)
    (hη_pos : 0 < η) (hη_lo : (deltaSeq γ ε₀ (s + 2)) ^ ((17 : ℝ) / (135 * μ)) ≤ η)
    (hη_hi : η < (deltaSeq γ ε₀ (s + 1)) ^ ((17 : ℝ) / (135 * μ)))
    (hδs1_small : (deltaSeq γ ε₀ (s + 1)) ^ ((16 : ℝ) / 135) ≤ 1 / 2)
    (hRow_ineq : let R_c := (rowsConst d α₀).toReal
      let K_s := max 1 (R_c * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)
      let C_t := tameConst 2 α₁
      let C_s := neumannSeriesConst α₁
      let L_c := R_c * 4 ^ α₀
      let C_MN := max (2 * L_c + C_t * (3 + C_s) * 4 ^ α₁ * (L_c * (1 + K_s) + L_c))
        (1 + C_t * ((5 + C_s) / 2) * 4 ^ α₁ * (1 + K_s))
      let C_row := R_c * threeZoneRowConst α₁ α₀ * max W_norm 1 * C_MN
      C_row * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
          (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) ≤ 1 / 8 ∧
      C_row * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
          (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) *
          (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1) ≤ 1 / 8)
    (hGreen_ineq : 2 * (rowsConst d α₀).toReal * 5 ^ α₀ *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1) < (1 / 2) * η⁻¹)
    {θ : ℝ} {Λtilde : Finset (Fin d → ℤ)}
    (hclosed : ∀ t ∈ Finset.Icc 1 (s + 1), ∀ k ∈ H.P_set θ t,
      (Λtilde ∩ omegaTildeBlock H t k).Nonempty → omegaTildeBlock H t k ⊆ Λtilde)
    {P_Λ : Finset (Fin d → ℝ)}
    (hP_Λ : ∀ k, k ∈ P_Λ ↔ k ∈ H.P_set θ (s + 1) ∧ omegaTildeBlock H (s + 1) k ⊆ Λtilde) :
    let 𝒦 := P_Λ.filter fun k ↦
      min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)))
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1))) <
        η ^ ((1 : ℝ) / 2 - μ / 2)
    let Λ'' := Λtilde \ 𝒦.biUnion (omegaBlock H (s + 1))
    let T := shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)
    IsInvertibleOn (Λ'' : Set (Fin d → ℤ)) T ∧
      sobolevNorm 0 (greenOp (Λ'' : Set (Fin d → ℤ)) T) < ENNReal.ofReal ((1 / 2) * η⁻¹) := by
  classical
  intro 𝒦 Λ'' T
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hds1_lt1 : deltaSeq γ ε₀ (s + 1) < 1 := deltaSeq_lt_one hγ hγ1 hε₀ hδ0 (s + 1)
  have hRc := one_le_rowsConst_toReal d hdα₀
  have hRc_pos : 0 < (rowsConst d α₀).toReal := zero_lt_one.trans_le hRc
  have hP_sub : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε (E : ℂ) τ γ ε₀ α₁ t :=
    fun t ht ↦ hP t (Finset.mem_Icc.mp ht).1
  have hPs1 := hP (s + 1) (by omega)
  have hAs1 := hPs1.propA; have hBs1 := hPs1.propB
  have hCs1 := hPs1.propC; have hDs1 := hPs1.propD
  have hA_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t := fun t ht ↦ (hP_sub t ht).propA
  have hB_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropB H ω γ ε₀ t := fun t ht ↦ (hP_sub t ht).propB
  have hAC_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t :=
    fun t ht ↦ ⟨(hP_sub t ht).propA, (hP_sub t ht).propC⟩
  let Λ' : Finset (Fin d → ℤ) := Λtilde \ P_Λ.biUnion (omegaBlock H (s + 1))
  have hΛ'sub : Λ' ⊆ Λ'' := Finset.sdiff_subset_sdiff Finset.Subset.rfl
    (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ P_Λ))
  have hgoodΛ' : IsGoodAtScale H ω γ ε₀ s θ Λ' :=
    ids_good_set_sdiff_blocks hAC_prev hAs1 hBs1 hCs1 hclosed hP_Λ
  have hΛ'_eq : Λ' = Λ'' \ ((P_Λ \ 𝒦).image fun k ↦ (s + 1, k)).biUnion
      (fun p ↦ omegaBlock H p.1 p.2) := by
    ext x
    simp only [Λ', Λ'', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
      not_exists, not_and]
    constructor
    · rintro ⟨hx, hxP⟩
      refine ⟨⟨hx, fun k hk hxB ↦ hxP k (Finset.mem_filter.mp hk).1 hxB⟩, ?_⟩
      rintro p ⟨k, hk, rfl⟩ hxB
      exact hxP k hk.1 hxB
    · rintro ⟨⟨hx, hxK⟩, hxPK⟩
      refine ⟨hx, fun k hk hxB ↦ ?_⟩
      by_cases hkK : k ∈ 𝒦
      · exact hxK k hkK hxB
      · exact hxPK (s + 1, k) ⟨k, ⟨hk, hkK⟩, rfl⟩ hxB
  have hStayΛ' : ∀ l ∈ Λ', ∀ q ∈ Λ'', ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 →
      intToReal q ∈ QSet H ω γ ε₀ θ 0 → q ∈ Λ' := by
    have hA1 : ScalePropA H ω τ γ ε₀ 1 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact hAs1
      · exact hA_prev 1 (Finset.mem_Icc.mpr ⟨le_rfl, hs_pos⟩)
    have hB1 : ScalePropB H ω γ ε₀ 1 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact hBs1
      · exact hB_prev 1 (Finset.mem_Icc.mpr ⟨le_rfl, hs_pos⟩)
    intro l hl q hq hlq hqQ
    rw [hΛ'_eq] at hl ⊢
    exact stay_in_sdiff_blocks hd hω hτ hγ hγ1 hε₀ hδ0 hb.N_grow (hb.sep_dio 0) hA1 hB1
      (S := (P_Λ \ 𝒦).image fun k ↦ (s + 1, k))
      (fun p hp ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨by omega, ((hP_Λ k).mp (Finset.mem_sdiff.mp hk).1).1, hAs1⟩)
      hl hq hlq hqQ
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
  have hθ_mem : (θ : ℂ) ∈ complexStrip (R / 2) := mem_complexStrip.mpr (by simp; linarith)
  have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩
      exact norm_le_stripSupNorm hper hana.continuousOn
        (by simpa [Complex.ofReal_add] using
          ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))⟩
  have hU_ex (l : Fin d → ℤ) (hl : l ∈ Λ'') : ∃ U : Finset (Fin d → ℤ),
      l ∈ U ∧ U ⊆ Λ'' ∧
      ((U = Λ''.filter (fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2) ∧
        zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U : Set (Fin d → ℤ)) ∧
        ∀ l' ∈ Λ'' \ U, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) ∨
      (∃ t ∈ Finset.Icc 1 s, ∃ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t ∧
        l ∈ omegaBlock H t j ∧ U = omegaTildeBlock H t j ∧ U ⊆ Λ') ∨
      (∃ k ∈ P_Λ \ 𝒦, l ∈ omegaBlock H (s + 1) k ∧ U = omegaTildeBlock H (s + 1) k)) := by
    by_cases hl' : l ∈ Λ'
    · rcases exists_good_patch_of_isGoodAtScale hd hω hτ hγ hγ1 hε₀ hδ0 hb.N_grow
          (hb.sep_dio 0) (fun t ht ↦ ⟨hA_prev t ht, hB_prev t ht⟩) hΛ'sub hgoodΛ' hStayΛ' hl' with
        ⟨hlU, hUX, hzg, hdist⟩ | ⟨t, htm, j, hjP, hjQ, _, hlB, hsubΛ, hsubX⟩
      · exact ⟨Λ''.filter fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2, hlU, hUX,
          Or.inl ⟨rfl, hθ0_eq ▸ hzg, hdist⟩⟩
      · exact ⟨omegaTildeBlock H t j,
          intBlockOfTemplate_mono (hA_prev t htm).B_sub_Btilde j hlB,
          hsubX, Or.inr (Or.inl ⟨t, htm, j, hjP, hjQ, hlB, rfl, hsubΛ⟩)⟩
    · have hl_in_P : ∃ k ∈ P_Λ, l ∈ omegaBlock H (s + 1) k := by
        have hlt : l ∈ Λtilde := (Finset.mem_sdiff.mp hl).1
        have hmem : l ∈ P_Λ.biUnion (omegaBlock H (s + 1)) := by
          by_contra hnot; exact hl' (Finset.mem_sdiff.mpr ⟨hlt, hnot⟩)
        exact Finset.mem_biUnion.mp hmem
      obtain ⟨k, hkP, hlB⟩ := hl_in_P
      have hk_not_K : k ∉ 𝒦 := fun hkK ↦ (Finset.mem_sdiff.mp hl).2
        (Finset.mem_biUnion.mpr ⟨k, hkK, hlB⟩)
      have hk_prop := (hP_Λ k).mp hkP
      have hsub_Λ'' : omegaTildeBlock H (s + 1) k ⊆ Λ'' := fun x hx ↦ by
        refine Finset.mem_sdiff.mpr ⟨hk_prop.2 hx, fun hxU ↦ ?_⟩
        obtain ⟨j, hjK, hxB⟩ := Finset.mem_biUnion.mp hxU
        have hj_not_k : j ≠ k := fun heq ↦ hk_not_K (heq ▸ hjK)
        have hsep := hAs1.sep θ j ((hP_Λ j).mp (Finset.mem_filter.mp hjK).1).1 k hk_prop.1
          hj_not_k x (intBlockOfTemplate_mono hAs1.B_sub_Btilde j hxB) x hx
        simp only [sub_self, norm_zero] at hsep; linarith [zetaTildeSeq_nonneg H (s + 1)]
      exact ⟨omegaTildeBlock H (s + 1) k, intBlockOfTemplate_mono hAs1.B_sub_Btilde k hlB,
        hsub_Λ'', Or.inr (Or.inr ⟨k, Finset.mem_sdiff.mpr ⟨hkP, hk_not_K⟩, hlB, rfl⟩)⟩
  let U : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun l ↦
    if hl : l ∈ Λ'' then Classical.choose (hU_ex l hl) else ∅
  have hU_spec {l : Fin d → ℤ} (hl : l ∈ Λ'') :
      l ∈ U l ∧ U l ⊆ Λ'' ∧
      ((U l = Λ''.filter (fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2) ∧
        zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U l : Set (Fin d → ℤ)) ∧
        ∀ l' ∈ Λ'' \ U l, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) ∨
      (∃ t ∈ Finset.Icc 1 s, ∃ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t ∧
        l ∈ omegaBlock H t j ∧ U l = omegaTildeBlock H t j ∧ U l ⊆ Λ') ∨
      (∃ k ∈ P_Λ \ 𝒦, l ∈ omegaBlock H (s + 1) k ∧ U l = omegaTildeBlock H (s + 1) k)) := by
    simpa only [U, hl, ↓reduceDIte] using Classical.choose_spec (hU_ex l hl)
  have hzm : 2 * tameConst 2 (α₁ + α₀) * ‖ε‖ * κ₁⁻¹ *
      (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤ 1 / 2 := by
    have hc := (tameConst_pos (n := 2) (by omega) (α₁ + α₀)).le
    have h1 : 2 * tameConst 2 (α₁ + α₀) * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 ≤
        2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by gcongr
    exact (mul_le_mul_of_nonneg_right h1 hW0).trans hb.zeroGood_small
  have hExp_pos : 0 < η ^ ((1 : ℝ) / 2 - μ / 2) := Real.rpow_pos_of_pos hη_pos _
  have hCase3_green {k : Fin d → ℝ} (hk_diff : k ∈ P_Λ \ 𝒦) :
      IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) T ∧
      sobolevNorm 0 (greenOp (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) T) ≤
        ENNReal.ofReal ((deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1)) := by
    have hkP := (hP_Λ k).mp (Finset.mem_sdiff.mp hk_diff).1 |>.1
    have hnot_lt : η ^ ((1 : ℝ) / 2 - μ / 2) ≤
        min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)))
          (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1))) := by
      by_contra hlt; push Not at hlt
      exact (Finset.mem_sdiff.mp hk_diff).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hk_diff).1, hlt⟩)
    have hplus : η ^ ((1 : ℝ) / 2 - μ / 2) ≤
        torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)) :=
      hnot_lt.trans (min_le_left _ _)
    have hminus : η ^ ((1 : ℝ) / 2 - μ / 2) ≤
        torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1)) :=
      hnot_lt.trans (min_le_right _ _)
    obtain ⟨hinv, hg0⟩ := hDs1.green_zero θ k hkP
      (ne_of_gt (hExp_pos.trans_le hminus)) (ne_of_gt (hExp_pos.trans_le hplus))
    refine ⟨hinv, hg0.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hinv_m : (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1)))⁻¹ ≤
        (η ^ ((1 : ℝ) / 2 - μ / 2))⁻¹ := inv_anti₀ hExp_pos hminus
    have hinv_p : (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)))⁻¹ ≤
        (η ^ ((1 : ℝ) / 2 - μ / 2))⁻¹ := inv_anti₀ hExp_pos hplus
    have hη_sq : (η ^ ((1 : ℝ) / 2 - μ / 2))⁻¹ * (η ^ ((1 : ℝ) / 2 - μ / 2))⁻¹ =
        η ^ (μ - 1) := by
      rw [← Real.rpow_neg hη_pos.le, ← Real.rpow_add hη_pos]
      congr 1; ring
    have h4 := Real.rpow_nonneg hds1.le (-(1 : ℝ) / 15)
    calc (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1)))⁻¹ *
          (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)))⁻¹
        ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) *
            ((η ^ ((1 : ℝ) / 2 - μ / 2))⁻¹ * (η ^ ((1 : ℝ) / 2 - μ / 2))⁻¹) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hinv_m hinv_p
            (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (inv_nonneg.mpr hExp_pos.le)) h4
      _ = (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1) := by rw [hη_sq]
  have hU_inv : ∀ l ∈ Λ'', IsInvertibleOn (U l : Set (Fin d → ℤ)) T := fun l hl ↦ by
    rcases (hU_spec hl).2.2 with ⟨_, hU_zg, _⟩ |
      ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩ | ⟨k, hk_diff, _, hU_eq⟩
    · have h1 := (sobolevNorm_greenOp_zeroGood_le hv (by positivity) hθ_mem hθ₀
        (deltaSeq_pos hγ hε₀ 0) hW0 hW hzm hU_zg).1
      rwa [← hE] at h1
    · rw [hU_eq]; exact ((hP_sub t htm).propE.nonres_block θ j hjP hjQ).1
    · rw [hU_eq]; exact (hCase3_green hk_diff).1
  let K_op : L2Op d := gluingKOp Λ'' Λ'' U φ ε T
  let L_op : L2Op d := gluingLOp Λ'' U T
  have hgl : L_op ∘L restrictSub T (Λ'' : Set (Fin d → ℤ)) =
      restrictOp (Λ'' : Set (Fin d → ℤ)) + K_op :=
    gluing_L_comp_T_eq Subset.rfl (fun l hl ↦ (hU_spec hl).1) (fun l hl ↦ (hU_spec hl).2.1)
      hvbdd hU_inv
  have hB0 : 0 ≤ zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by
    have := (zeroGoodConst_pos (α₁ + α₀)).le; positivity
  have hN1_nn : 0 ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 := by positivity
  have hε1 : ‖ε‖ ≤ 1 := hε.trans hb.eps_le_one
  have hL0_nn : 0 ≤ step23L0 d τ γ α₀ ε₀ s := step23L0_nonneg hdα₀ hτ hγ hε₀ hδ0 s
  have hLp_nn : 0 ≤ step23LPos d τ γ α₀ ε₀ s :=
    mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) (by positivity))
      (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ s).le _)
  have hKp_nn : 0 ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s :=
    zero_le_one.trans (one_le_step23KPos d τ γ α₀ α₁ W_norm ε₀ s)
  have hCt_nn : 0 ≤ tameConst 2 α₁ := (tameConst_pos (n := 2) (by omega) α₁).le
  have hCs_nn : 0 ≤ neumannSeriesConst α₁ := (neumannSeriesConst_pos α₁).le
  have htz_nn : 0 ≤ threeZoneRowConst α₁ α₀ := (threeZoneRowConst_pos α₁ α₀).le
  have hW1_nn : 0 ≤ max W_norm 1 := zero_le_one.trans (le_max_right _ _)
  have hK_rows : ∀ l ∈ (Λ'' : Set (Fin d → ℤ)),
      sobolevNorm (0 + α₀) (rowRestrict K_op l) ≤
        ENNReal.ofReal ((rowsConst d α₀).toReal⁻¹ * (1 / 2)) := by
    intro l hl; have hl' := Finset.mem_coe.mp hl; rw [zero_add]
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ |
      ⟨t, htm, j, hjP, hjQ, hlB, hU_eq, _⟩ | ⟨k, hk_diff, hlB, hU_eq⟩
    · have hrow := (gluing_row_bounds_zeroGood (G := Λ'') (X := Λ'') (U := U) (φ := φ)
        (ε := ε) (T := T) hα₀_pos (by linarith) hW0 hB0 hN1_nn hW hl' (by
          have hg := (sobolevNorm_greenOp_zeroGood_le hv (by positivity) hθ_mem hθ₀
            (deltaSeq_pos hγ hε₀ 0) hW0 hW hzm hU_zg).2
          rwa [← hE] at hg) hU_dist).1
      refine hrow.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; have hc := (rowBoundConstA_pos α₁ α₀).le
      exact (mul_le_mul_of_nonneg_left (by gcongr) hRc_pos.le).trans hb.caseA_K0_small
    · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htm).1
      have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hb.N_grow ht1 (hA_prev t htm)
      have hq := hjQ
      simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hjP, true_and, not_or,
        not_lt] at hq
      have hdst := deltaSeq_pos hγ hε₀ t
      have hg0 : sobolevNorm 0 (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ)) T) ≤
          ENNReal.ofReal ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
            (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
            (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹) :=
        ((hP_sub t htm).propD.green_zero θ j hjP (ne_of_gt (lt_of_lt_of_le hdst hq.2))
          (ne_of_gt (lt_of_lt_of_le hdst hq.1))).2.le
      have hdiam : ∀ x ∈ omegaTildeBlock H t j, ∀ y ∈ omegaTildeBlock H t j,
          ‖x - y‖ ≤ zetaTildeSeq H t := fun x hx y hy ↦ by
        have hsub : (intToReal x - j) - (intToReal y - j) = intToReal x - intToReal y := by abel
        rw [← norm_intToReal_sub, ← hsub]
        exact hgu.2.2.2.2.2.2 _ (mem_omegaTildeBlock.mp hx) _ (mem_omegaTildeBlock.mp hy)
      have hBz_nn : 0 ≤ (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hdst.le _)
          (inv_nonneg.mpr (torusComplexNorm_nonneg _)))
          (inv_nonneg.mpr (torusComplexNorm_nonneg _))
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
      have hAt := hA_prev (t' + 1) htm
      by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 t'
      · obtain ⟨_, hz2, _, _, hdist⟩ :=
          block_geom_c2 hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAt hc2
        have hrb := (gluing_row_bounds_block (G := Λ'') (X := Λ'') (U := U) (φ := φ) (ε := ε)
          (T := T) (B_pos := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₀_pos (by linarith)
          hε1 hW0 hgu.2.1 (zetaTildeSeq_nonneg H _) (by positivity) hBz_nn
          (Real.rpow_nonneg hdst.le _) hW hl' (by simpa [hU_eq] using hdiam)
          (fun x hx ↦ hdist θ j hjP l hlB x (by rw [← hU_eq]; exact (Finset.mem_sdiff.mp hx).2))
          (by simpa [hU_eq] using hg0) (fun α hα ↦ by
            simpa [hU_eq] using (((hP_sub (t' + 1) htm).propE.nonres_block θ j hjP hjQ).2 α
              hα).le)).1
        refine hrb.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [le_inv_mul_iff₀ hRc_pos]
        exact (ids_caseB_K0_box_le (c := 201) (r := (scaleN τ γ ε₀ (t' + 1) : ℝ) ^ 3)
          (del := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₁_pos.le (by linarith) hW0
          (by norm_num) (by positivity)
          (pow_pos (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (t' + 1)) 5)
          (Real.rpow_nonneg hdst.le _) (zetaSeq_nonneg H _) hz2).trans
          ((hb.caseB_c2_small t').trans (by norm_num))
      · obtain ⟨_, hz2, _, _, hdist⟩ := block_geom_c1 hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAt
          ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 t').mp hc2)
        have hrb := (gluing_row_bounds_block (G := Λ'') (X := Λ'') (U := U) (φ := φ) (ε := ε)
          (T := T) (B_pos := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₀_pos (by linarith)
          hε1 hW0 hgu.2.1 (zetaTildeSeq_nonneg H _) (by positivity) hBz_nn
          (Real.rpow_nonneg hdst.le _) hW hl' (by simpa [hU_eq] using hdiam)
          (fun x hx ↦ hdist θ j hjP l hlB x (by rw [← hU_eq]; exact (Finset.mem_sdiff.mp hx).2))
          (by simpa [hU_eq] using hg0) (fun α hα ↦ by
            simpa [hU_eq] using (((hP_sub (t' + 1) htm).propE.nonres_block θ j hjP hjQ).2 α
              hα).le)).1
        refine hrb.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [le_inv_mul_iff₀ hRc_pos]
        exact (ids_caseB_K0_box_le (c := 11 / 5) (r := (scaleN τ γ ε₀ (t' + 1) : ℝ))
          (del := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₁_pos.le (by linarith) hW0
          (by norm_num) (by positivity)
          (pow_pos (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (t' + 1)) 3)
          (Real.rpow_nonneg hdst.le _) (zetaSeq_nonneg H _) hz2).trans
          ((hb.caseB_c1_small t').trans (by norm_num))
    · have hkP := (hP_Λ k).mp (Finset.mem_sdiff.mp hk_diff).1 |>.1
      obtain ⟨M_r, N_r, hM_blk, hN_blk, hMN, hM0, hMα₁, hNα₁⟩ :=
        ids_right_collar_MN_exists hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 hω hW hε₀ hb hε hθ₀
          hE hθ0_eq hP_sub hAs1 hBs1 hCs1 hkP
      obtain ⟨hinv_k, hg0_k⟩ := hCase3_green hk_diff
      obtain ⟨hR1, hR3, _, hZ₀₁, _, hdiam, hdist₁, hdist₀⟩ :=
        ids_threeZone_geom hτ hγ hε₀ hδ0 hb.N_grow hAs1 hkP (Λ'' := Λ'')
      have hRz_nn : 0 ≤ idsThreeZoneRadius H ω τ γ ε₀ s := zero_le_one.trans hR1
      have htz := (gluing_row_bounds_threeZone (G := Λ'') (X := Λ'') (U := U) (φ := φ) (ε := ε)
        (T := T) (Z₀ := omegaBlock H (s + 1) k)
        (Z₁ := (omegaTildeBlock H (s + 1) k).filter fun n ↦
          ‖intToReal n - k‖ ≤ (1 / 2) * idsThreeZoneRadius H ω τ γ ε₀ s)
        (G₁ := omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k)
        (M_right := M_r) (N_right := N_r)
        hα₀_pos (by linarith) hε1 hW0 hR1 (mul_nonneg (Real.rpow_nonneg hds1.le _)
          (Real.rpow_nonneg hη_pos.le _)) (by positivity) (by positivity) (by positivity) hW
        hl' hlB hZ₀₁ (by simp [hU_eq])
        (by rw [hU_eq]
            exact (Finset.union_sdiff_of_subset
              (intBlockOfTemplate_mono hAs1.B_sub_Btilde k)).symm)
        (by simpa [hU_eq] using hdiam) (by simpa [hU_eq] using hdist₁)
        (by simpa [hU_eq] using hdist₀) (by simpa [hU_eq] using hinv_k)
        (by simpa [hU_eq] using hg0_k) (by simpa [hU_eq] using hM_blk) hN_blk
        (by simpa [hU_eq] using hMN) hM0 hMα₁ hNα₁).1
      refine htz.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]
      obtain ⟨hMN_M, hMN_N⟩ := ids_row_bound_coeff_bounds hτ hdα₀ hα₁ hγ hγ1 hε₀ hδ0 s
      have hR_neg : (idsThreeZoneRadius H ω τ γ ε₀ s) ^ (-α₁ + α₀) ≤
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) :=
        Real.rpow_le_rpow_of_nonpos
          (pow_pos (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (s + 1)) 3) hR3 (by linarith)
      have hW_le : W_norm ≤ max W_norm 1 := le_max_left _ _
      have hfac1 : (rowsConst d α₀).toReal * threeZoneRowConst α₁ α₀ * W_norm *
          (idsThreeZoneRadius H ω τ γ ε₀ s) ^ (-α₁ + α₀) ≤
          (rowsConst d α₀).toReal * threeZoneRowConst α₁ α₀ * max W_norm 1 *
            ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) := by gcongr
      have hsplit : (rowsConst d α₀).toReal * (threeZoneRowConst α₁ α₀ * W_norm *
            (idsThreeZoneRadius H ω τ γ ε₀ s) ^ (-α₁ + α₀) *
            (((deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1)) *
              (1 + tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) *
                (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
                (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s)) +
              2 * step23L0 d τ γ α₀ ε₀ s +
              tameConst 2 α₁ * (3 + neumannSeriesConst α₁) *
                (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
                (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
                  step23LPos d τ γ α₀ ε₀ s))) =
          ((rowsConst d α₀).toReal * threeZoneRowConst α₁ α₀ * W_norm *
            (idsThreeZoneRadius H ω τ γ ε₀ s) ^ (-α₁ + α₀)) *
            (((deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1)) *
              (1 + tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) *
                (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
                (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s))) +
          ((rowsConst d α₀).toReal * threeZoneRowConst α₁ α₀ * W_norm *
            (idsThreeZoneRadius H ω τ γ ε₀ s) ^ (-α₁ + α₀)) *
            (2 * step23L0 d τ γ α₀ ε₀ s +
              tameConst 2 α₁ * (3 + neumannSeriesConst α₁) *
                (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
                (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
                  step23LPos d τ γ α₀ ε₀ s)) := by ring
      rw [hsplit]
      have hterm1 : ((rowsConst d α₀).toReal * threeZoneRowConst α₁ α₀ * W_norm *
            (idsThreeZoneRadius H ω τ γ ε₀ s) ^ (-α₁ + α₀)) *
            (((deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1)) *
              (1 + tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) *
                (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
                (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s))) ≤ 1 / 8 := by
        have hmul1 : ((deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1)) *
              (1 + tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) *
                (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
                (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s)) ≤
            (max (2 * ((rowsConst d α₀).toReal * 4 ^ α₀) + tameConst 2 α₁ *
                (3 + neumannSeriesConst α₁) * 4 ^ α₁ *
                ((rowsConst d α₀).toReal * 4 ^ α₀ * (1 + max 1 ((rowsConst d α₀).toReal *
                  rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)) +
                  (rowsConst d α₀).toReal * 4 ^ α₀))
              (1 + tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) * 4 ^ α₁ *
                (1 + max 1 ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * max W_norm 1 *
                  4 ^ α₀ * 2)))) *
              ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
              (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) *
              (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1) :=
          (mul_le_mul_of_nonneg_left hMN_N (by positivity)).trans_eq (by ring)
        calc _ ≤ ((rowsConst d α₀).toReal * threeZoneRowConst α₁ α₀ * max W_norm 1 *
              ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀)) * _ :=
            mul_le_mul hfac1 hmul1 (by positivity) (by positivity)
          _ = _ := by ring
          _ ≤ 1 / 8 := hRow_ineq.2
      have hterm2 : ((rowsConst d α₀).toReal * threeZoneRowConst α₁ α₀ * W_norm *
            (idsThreeZoneRadius H ω τ γ ε₀ s) ^ (-α₁ + α₀)) *
            (2 * step23L0 d τ γ α₀ ε₀ s +
              tameConst 2 α₁ * (3 + neumannSeriesConst α₁) *
                (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
                (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
                  step23LPos d τ γ α₀ ε₀ s)) ≤ 1 / 8 :=
        (mul_le_mul hfac1 hMN_M (by positivity) (by positivity)).trans_eq (by ring) |>.trans
          hRow_ineq.1
      linarith
  have hK0 : sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2) :=
    ids_sobolevNorm_le_of_rows_inv (inBlockOp_gluingKOp Λ'' Λ'' U φ ε T) hdα₀ hK_rows
  let B_base := (rowsConst d α₀).toReal *
    (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2)
  let B_prev := step23L0 d τ γ α₀ ε₀ s
  let B_case3 := (rowsConst d α₀).toReal * 5 ^ α₀ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
    (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1)
  let L0_final := max B_base (max B_prev B_case3)
  have hL_rows : ∀ l ∈ (Λ'' : Set (Fin d → ℤ)),
      sobolevNorm (0 + α₀) (rowRestrict L_op l) ≤
        ENNReal.ofReal ((rowsConst d α₀).toReal⁻¹ * L0_final) := by
    intro l hl; have hl' := Finset.mem_coe.mp hl
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ |
      ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩ | ⟨k, hk_diff, hlB, hU_eq⟩
    · have hrow := (gluing_row_bounds_zeroGood (G := Λ'') (X := Λ'') (U := U) (φ := φ)
        (ε := ε) (T := T) hα₀_pos (by linarith) hW0 hB0 hN1_nn hW hl' (by
          have hg := (sobolevNorm_greenOp_zeroGood_le hv (by positivity) hθ_mem hθ₀
            (deltaSeq_pos hγ hε₀ 0) hW0 hW hzm hU_zg).2
          rwa [← hE] at hg) hU_dist).2.2 0 ⟨le_rfl, hα₁_pos.le⟩
      refine hrow.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact le_max_left _ _
    · rw [zero_add]
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htm).1
      have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hb.N_grow ht1 (hA_prev t htm)
      have hq := hjQ
      simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hjP, true_and, not_or,
        not_lt] at hq
      have hdst := deltaSeq_pos hγ hε₀ t
      have hg0 : sobolevNorm 0 (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ)) T) ≤
          ENNReal.ofReal ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
            (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
            (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹) :=
        ((hP_sub t htm).propD.green_zero θ j hjP (ne_of_gt (lt_of_lt_of_le hdst hq.2))
          (ne_of_gt (lt_of_lt_of_le hdst hq.1))).2.le
      have hdiam : ∀ x ∈ omegaTildeBlock H t j, ∀ y ∈ omegaTildeBlock H t j,
          ‖x - y‖ ≤ zetaTildeSeq H t := fun x hx y hy ↦ by
        have hsub : (intToReal x - j) - (intToReal y - j) = intToReal x - intToReal y := by abel
        rw [← norm_intToReal_sub, ← hsub]
        exact hgu.2.2.2.2.2.2 _ (mem_omegaTildeBlock.mp hx) _ (mem_omegaTildeBlock.mp hy)
      have hBz_nn : 0 ≤ (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hdst.le _)
          (inv_nonneg.mpr (torusComplexNorm_nonneg _)))
          (inv_nonneg.mpr (torusComplexNorm_nonneg _))
      have hrb := (gluing_row_bounds_block (G := Λ'') (X := Λ'') (U := U) (φ := φ) (ε := ε)
        (T := T) (B_pos := (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) hα₀_pos (by linarith)
        hε1 hW0 hgu.2.1 (zetaTildeSeq_nonneg H _) le_rfl hBz_nn
        (Real.rpow_nonneg hdst.le _) hW hl' (by simpa [hU_eq] using hdiam)
        (fun _ _ ↦ norm_nonneg _) (by simpa [hU_eq] using hg0) (fun α hα ↦ by
          simpa [hU_eq] using (((hP_sub t htm).propE.nonres_block θ j hjP hjQ).2 α hα).le)).2.2.1
      refine hrb.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]
      have hs_pos : 1 ≤ s := ht1.trans (Finset.mem_Icc.mp htm).2
      exact (mono_caseB_L0_le hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow ht1
        (Finset.mem_Icc.mp htm).2 (hA_prev t htm)
        (hA_prev s (Finset.mem_Icc.mpr ⟨hs_pos, le_rfl⟩)) hjP hjQ).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [zero_add]
      have hkP := (hP_Λ k).mp (Finset.mem_sdiff.mp hk_diff).1 |>.1
      obtain ⟨M_r, N_r, hM_blk, hN_blk, hMN, hM0, hMα₁, hNα₁⟩ :=
        ids_right_collar_MN_exists hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 hω hW hε₀ hb hε hθ₀
          hE hθ0_eq hP_sub hAs1 hBs1 hCs1 hkP
      obtain ⟨hinv_k, hg0_k⟩ := hCase3_green hk_diff
      obtain ⟨hR1, _, h14R, hZ₀₁, _, hdiam, hdist₁, hdist₀⟩ :=
        ids_threeZone_geom hτ hγ hε₀ hδ0 hb.N_grow hAs1 hkP (Λ'' := Λ'')
      have hRz_nn : 0 ≤ idsThreeZoneRadius H ω τ γ ε₀ s := zero_le_one.trans hR1
      have htz := (gluing_row_bounds_threeZone (G := Λ'') (X := Λ'') (U := U) (φ := φ) (ε := ε)
        (T := T) (Z₀ := omegaBlock H (s + 1) k)
        (Z₁ := (omegaTildeBlock H (s + 1) k).filter fun n ↦
          ‖intToReal n - k‖ ≤ (1 / 2) * idsThreeZoneRadius H ω τ γ ε₀ s)
        (G₁ := omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k)
        (M_right := M_r) (N_right := N_r)
        hα₀_pos (by linarith) hε1 hW0 hR1 (mul_nonneg (Real.rpow_nonneg hds1.le _)
          (Real.rpow_nonneg hη_pos.le _)) (by positivity) (by positivity) (by positivity) hW
        hl' hlB hZ₀₁ (by simp [hU_eq])
        (by rw [hU_eq]
            exact (Finset.union_sdiff_of_subset
              (intBlockOfTemplate_mono hAs1.B_sub_Btilde k)).symm)
        (by simpa [hU_eq] using hdiam) (by simpa [hU_eq] using hdist₁)
        (by simpa [hU_eq] using hdist₀) (by simpa [hU_eq] using hinv_k)
        (by simpa [hU_eq] using hg0_k) (by simpa [hU_eq] using hM_blk) hN_blk
        (by simpa [hU_eq] using hMN) hM0 hMα₁ hNα₁).2
      refine htz.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]
      have h14R_pow : (1 + 4 * idsThreeZoneRadius H ω τ γ ε₀ s) ^ α₀ ≤
          5 ^ α₀ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ := by
        rw [← Real.mul_rpow (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 5)]
        exact Real.rpow_le_rpow (by positivity) h14R hα₀_pos.le
      have hmul : (rowsConst d α₀).toReal * ((1 + 4 * idsThreeZoneRadius H ω τ γ ε₀ s) ^ α₀ *
            ((deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1))) ≤ B_case3 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h14R_pow (by positivity))
          hRc_pos.le).trans_eq (by dsimp only [B_case3]; ring)
      exact hmul.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL0 : sobolevNorm 0 L_op ≤ ENNReal.ofReal L0_final :=
    ids_sobolevNorm_le_of_rows_inv (inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T) hdα₀
      hL_rows
  obtain ⟨hinv, hg0⟩ := greenOp_zero_bound_of_gluing_cover (inBlockOp_gluingKOp Λ'' Λ'' U φ ε T)
    (inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T) hgl hK0 hL0
  have hden_pos : 0 < 2 * α₁ + 3097 * τ := by linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos (by positivity) hden_pos) hμ_lo
  have hδ215_lt : (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) < (1 / 2) * η⁻¹ := by
    have hsplit : (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) =
        (deltaSeq γ ε₀ (s + 1)) ^ ((16 : ℝ) / 135) *
          (deltaSeq γ ε₀ (s + 1)) ^ (-(34 : ℝ) / 135) := by
      rw [← Real.rpow_add hds1]; congr 1; norm_num
    have hexp : -(17 : ℝ) / (135 * μ) < -(34 : ℝ) / 135 := by
      rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hpow_lt : (deltaSeq γ ε₀ (s + 1)) ^ (-(34 : ℝ) / 135) <
        (deltaSeq γ ε₀ (s + 1)) ^ (-(17 : ℝ) / (135 * μ)) :=
      Real.rpow_lt_rpow_of_exponent_gt hds1 hds1_lt1 hexp
    have hη_inv : (deltaSeq γ ε₀ (s + 1)) ^ (-(17 : ℝ) / (135 * μ)) < η⁻¹ := by
      rw [neg_div, Real.rpow_neg hds1.le]
      exact inv_strictAnti₀ hη_pos hη_hi
    calc (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15)
        ≤ (1 / 2) * (deltaSeq γ ε₀ (s + 1)) ^ (-(34 : ℝ) / 135) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right hδs1_small (Real.rpow_nonneg hds1.le _)
      _ < (1 / 2) * (deltaSeq γ ε₀ (s + 1)) ^ (-(17 : ℝ) / (135 * μ)) :=
          mul_lt_mul_of_pos_left hpow_lt (by norm_num)
      _ < (1 / 2) * η⁻¹ := mul_lt_mul_of_pos_left hη_inv (by norm_num)
  have h2L0_lt : 2 * L0_final < (1 / 2) * η⁻¹ := by
    have h1 : 2 * B_base < (1 / 2) * η⁻¹ := by
      simpa only [B_base, mul_assoc] using (hb.good_zero_base_lt s).trans hδ215_lt
    have h2 : 2 * B_prev < (1 / 2) * η⁻¹ := (hb.good_zero_prev_lt s).trans hδ215_lt
    have h3 : 2 * B_case3 < (1 / 2) * η⁻¹ := by
      simpa only [B_case3, mul_assoc] using hGreen_ineq
    have hm : L0_final < ((1 / 2) * η⁻¹) / 2 :=
      max_lt (by linarith) (max_lt (by linarith) (by linarith))
    linarith
  exact ⟨hinv, hg0.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2L0_lt)⟩

end FiniteVolumeGluing

end Papers.arxiv_2408_01913
