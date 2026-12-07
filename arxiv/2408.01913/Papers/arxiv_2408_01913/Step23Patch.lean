module

public import Papers.arxiv_2408_01913.ConstructiveInverse
public import Papers.arxiv_2408_01913.ScaleResonance

/-!
# Block Geometry Bounds and Good-Set Multiscale Patch Selection

Establishes explicit diameter, monotonicity, and inner-to-outer collar separation bounds for the
multiscale block templates `(B_tpl t, Btilde_tpl t)` under `ScalePropA` in both proximity regimes
`(C1)_{t-1}` and `(C2)_{t-1}`, together with the multiscale good-patch selection theorem on
`m`-good subsets `Λ ⊆ X` used in both the multiscale Green's function induction (Section 4) and
the integrated density of states regularity proof (Section 7).

## Main declarations

- **Scale growth and block geometry bounds**: `scaleN_mono_of_five_lt`, `scaleN_gt_five_hundred`,
  `block_geom_c1`, `block_geom_c2`, `block_geom_uniform`, `zetaSeq_mono_of_propA`,
  `one_le_rowsConst_toReal`, `ten_le_zetaTildeSeq`, `zetaTildeSeq_mono_of_propA`,
  `one_add_zetaTildeSeq_le`.
- **Active centers and multiscale good-patch selection**: `activeBlockCenters`,
  `activeBlockCenters_def`, `exists_good_patch_of_isGoodAtScale`, `stay_in_sdiff_blocks`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 4.2 Step 2 & Step 3 (lines
1200–1600), Section 4.3 Step 2 & Step 3 (lines 2295–2680), and the good-patch covering argument
shared with Section 7 of Yunfeng Shi and Li Wen, *Green's function estimates for quasi-periodic
operators on `ℤ^d` with power-law long-range hopping* (`arXiv:2408.01913v2`).

## Formalization notes

Line 1541 of `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`) writes `‖l - l'‖ ≥ ζ₁ / 2` before
immediately applying `ζ̃₁^{-α₁ + α₀}` on line 1543, matching the intended `ζ̃_t / 2` on line 2413;
`block_geom_c1` and `block_geom_c2` establish the exact inner-to-outer collar separation
`(1 / 2) N_t^3` in Case `(C1)_{t-1}` and `(1 / 2) N_t^5` in Case `(C2)_{t-1}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Block Geometry, Diameter, and Separation Bounds (`ScalePropA`) -/

section BlockGeometryBounds

variable {d : ℕ}

private lemma diam_template_ge_of_ball (hd : 1 ≤ d) {L : Fin d → ℤ} {T : Finset (Fin d → ℝ)}
    {m : ℕ} (hm : 1 ≤ m) (hball : ∀ x ∈ shiftedLattice L, ‖x‖ ≤ (m : ℝ) → x ∈ T) :
    2 * (m : ℝ) - 1 ≤ Metric.diam (T : Set (Fin d → ℝ)) := by
  classical
  let y₀ : Fin d → ℝ := fun i ↦ ((L i % 2 : ℤ) : ℝ) / 2
  have hy₀_mem : y₀ ∈ shiftedLattice L :=
    mem_shiftedLattice_iff_halfVec.mpr ⟨fun i ↦ -(L i / 2), by
      ext i; simp only [y₀, Pi.add_apply, intToReal_apply, halfVec_apply, Int.cast_neg]
      have hdiv : 2 * ((L i / 2 : ℤ) : ℝ) + ((L i % 2 : ℤ) : ℝ) = (L i : ℝ) := by
        exact_mod_cast Int.mul_ediv_add_emod (L i) 2
      linarith⟩
  have hy₀_c : ∀ i, 0 ≤ y₀ i ∧ y₀ i ≤ 1 / 2 := fun i ↦ by
    have h0 : (0 : ℝ) ≤ ((L i % 2 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg (L i) two_ne_zero
    have h1 : ((L i % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : L i % 2 ≤ 1)
    dsimp only [y₀]; constructor <;> linarith
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Fin d → ℤ := Pi.single i₀ 1
  let z₁ : Fin d → ℤ := ((m - 1 : ℕ) : ℤ) • e₀; let z₂ : Fin d → ℤ := (m : ℤ) • e₀
  let y₁ : Fin d → ℝ := y₀ + intToReal z₁; let y₂ : Fin d → ℝ := y₀ - intToReal z₂
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hy₁_n : ‖y₁‖ ≤ (m : ℝ) := pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ by
    rw [Real.norm_eq_abs, abs_le]; dsimp only [y₁, z₁, e₀]
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [Pi.add_apply, intToReal_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, Int.cast_natCast, hm_sub]; constructor <;> linarith [(hy₀_c i₀).1, (hy₀_c i₀).2]
    · simp only [Pi.add_apply, intToReal_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero,
        Int.cast_zero, add_zero]; constructor <;> linarith [(hy₀_c i).1, (hy₀_c i).2]
  have hy₂_n : ‖y₂‖ ≤ (m : ℝ) := pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ by
    rw [Real.norm_eq_abs, abs_le]; dsimp only [y₂, z₂, e₀]
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [Pi.sub_apply, intToReal_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, Int.cast_natCast]; constructor <;> linarith [(hy₀_c i₀).1, (hy₀_c i₀).2]
    · simp only [Pi.sub_apply, intToReal_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero,
        Int.cast_zero, sub_zero]; constructor <;> linarith [(hy₀_c i).1, (hy₀_c i).2]
  have hdiff : y₁ i₀ - y₂ i₀ = 2 * (m : ℝ) - 1 := by
    dsimp only [y₁, y₂, z₁, z₂, e₀]; simp only [Pi.add_apply, Pi.sub_apply, intToReal_apply,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Int.cast_natCast, hm_sub]; ring
  have hdist : 2 * (m : ℝ) - 1 ≤ dist y₁ y₂ := by
    rw [dist_eq_norm]; have hi := norm_le_pi_norm (y₁ - y₂) i₀
    rwa [Pi.sub_apply, Real.norm_eq_abs, hdiff, abs_of_nonneg (by linarith)] at hi
  exact hdist.trans (Metric.dist_le_diam_of_mem T.finite_toSet.isBounded
    (hball y₁ (add_intToReal_mem_shiftedLattice hy₀_mem z₁) hy₁_n)
    (hball y₂ (sub_intToReal_mem_shiftedLattice hy₀_mem z₂) hy₂_n))

private lemma diam_template_le_of_norm_le {T : Finset (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hub : ∀ x ∈ T, ‖x‖ ≤ R) : Metric.diam (T : Set (Fin d → ℝ)) ≤ 2 * R :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
    rw [dist_eq_norm]; exact (norm_sub_le x y).trans (by linarith [hub x hx, hub y hy])

private lemma collar_sep_of_boxes {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ} {t : ℕ}
    (hA : ScalePropA H ω τ γ ε₀ t) {r₁ r₂ : ℝ} (hr : r₁ ≤ (1 / 2) * r₂)
    (hB_out : ∀ x ∈ H.B_tpl t, ‖x‖ ≤ r₁)
    (hBt_in : ∀ x ∈ shiftedLattice (cumShift H.l_seq t), ‖x‖ ≤ r₂ → x ∈ H.Btilde_tpl t)
    {θ : ℝ} {j : Fin d → ℝ} (hj : j ∈ H.P_set θ t) {l l' : Fin d → ℤ}
    (hl : l ∈ omegaBlock H t j) (hl' : l' ∉ omegaTildeBlock H t j) : (1 / 2) * r₂ ≤ ‖l - l'‖ := by
  have hl_le : ‖intToReal l - j‖ ≤ r₁ := hB_out _ (mem_omegaBlock.mp hl)
  have hl'_gt : r₂ < ‖intToReal l' - j‖ := by
    by_contra hle; push Not at hle
    exact hl' (mem_omegaTildeBlock.mpr
      (hBt_in _ (intToReal_sub_mem_shiftedLattice (hA.P_sub θ hj) l') hle))
  have htri := norm_add_le (intToReal l' - intToReal l) (intToReal l - j)
  simp only [sub_add_sub_cancel, norm_intToReal_sub, norm_sub_rev l' l] at htri; linarith

/-- Growth bound `N_r ≤ N_t` for `r ≤ t` under `50 * N_m^5 < N_{m+1} / 10`. -/
lemma scaleN_mono_of_five_lt {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10) :
    Monotone (scaleN τ γ ε₀) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have h1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ m : ℝ) := Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 m)
  have h5 := le_self_pow₀ h1 (by omega : 5 ≠ 0)
  exact_mod_cast (by linarith [hN_grow m] : (scaleN τ γ ε₀ m : ℝ) ≤ (scaleN τ γ ε₀ (m + 1) : ℝ))

/-- Lower bound `500 < N_t` for `t ≥ 1` under `50 * N_m^5 < N_{m+1} / 10`. -/
lemma scaleN_gt_five_hundred {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t : ℕ} (ht : 1 ≤ t) : (500 : ℝ) < (scaleN τ γ ε₀ t : ℝ) := by
  have hm : (1 : ℝ) ≤ (scaleN τ γ ε₀ (t - 1) : ℝ) ^ 5 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 (t - 1)))
  have hg := hN_grow (t - 1); rw [show t - 1 + 1 = t by omega] at hg; linarith

/-- In Case `(C1)_{t-1}` (`t ≥ 1`), `zetaSeq`, `zetaTildeSeq`, and the collar separation satisfy
explicit bounds in terms of `N_t`. -/
theorem block_geom_c1 (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t : ℕ} (ht : 1 ≤ t) (hA : ScalePropA H ω τ γ ε₀ t)
    (hc1 : IsCaseC1At H ω τ γ ε₀ 0 (t - 1)) :
    2 * (scaleN τ γ ε₀ t : ℝ) - 1 ≤ zetaSeq H t ∧
    zetaSeq H t ≤ (11 / 5) * (scaleN τ γ ε₀ t : ℝ) ∧
    2 * (scaleN τ γ ε₀ t : ℝ) ^ 3 - 1 ≤ zetaTildeSeq H t ∧
    zetaTildeSeq H t ≤ (11 / 5) * (scaleN τ γ ε₀ t : ℝ) ^ 3 ∧
    ∀ θ : ℝ, ∀ j ∈ H.P_set θ t, ∀ l ∈ omegaBlock H t j, ∀ l' ∉ omegaTildeBlock H t j,
      (1 / 2) * (scaleN τ γ ε₀ t : ℝ) ^ 3 ≤ ‖l - l'‖ := by
  obtain ⟨_, _, hB_in, hB_out, hBt_in, hBt_out⟩ := hA.caseC1 hc1
  have hNpos := scaleN_pos hτ hγ hε₀ hδ0 t
  have hN1 : 1 ≤ scaleN τ γ ε₀ t := Nat.succ_le_of_lt hNpos
  have hN500 := scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow ht
  have hprev : 50 * (scaleN τ γ ε₀ (t - 1) : ℝ) ^ 5 < (scaleN τ γ ε₀ t : ℝ) / 10 := by
    have hg := hN_grow (t - 1); rwa [show t - 1 + 1 = t by omega] at hg
  have hN13 : (scaleN τ γ ε₀ t : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 3 :=
    le_self_pow₀ (Nat.one_le_cast.mpr hNpos) (by omega)
  refine ⟨by rw [zetaSeq_def]; exact diam_template_ge_of_ball hd hN1 hB_in,
    by rw [zetaSeq_def]
       exact (diam_template_le_of_norm_le (T := H.B_tpl t) (by positivity) hB_out).trans
         (by linarith),
    by rw [zetaTildeSeq_def]
       simpa using diam_template_ge_of_ball hd (m := scaleN τ γ ε₀ t ^ 3)
         (one_le_pow₀ hN1) fun x hx hnorm ↦ hBt_in x hx (by simpa using hnorm),
    by rw [zetaTildeSeq_def]
       exact (diam_template_le_of_norm_le (T := H.Btilde_tpl t) (by positivity) hBt_out).trans
         (by linarith),
    fun θ j hj l hl l' hl' ↦ collar_sep_of_boxes hA
      (r₁ := (11 / 10) * (scaleN τ γ ε₀ t : ℝ))
      (by have hsq : (3 : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 2 := by nlinarith
          have hcube : (scaleN τ γ ε₀ t : ℝ) ^ 3 =
              (scaleN τ γ ε₀ t : ℝ) ^ 2 * (scaleN τ γ ε₀ t : ℝ) := by ring
          nlinarith)
      (fun x hx ↦ by linarith [hB_out x hx]) hBt_in hj hl hl'⟩

/-- In Case `(C2)_{t-1}` (`t ≥ 1`), `zetaSeq`, `zetaTildeSeq`, and the collar separation satisfy
explicit bounds in terms of `N_t`. -/
theorem block_geom_c2 (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t : ℕ} (ht : 1 ≤ t) (hA : ScalePropA H ω τ γ ε₀ t)
    (hc2 : IsCaseC2At H ω τ γ ε₀ 0 (t - 1)) :
    200 * (scaleN τ γ ε₀ t : ℝ) ^ 3 - 1 ≤ zetaSeq H t ∧
    zetaSeq H t ≤ 201 * (scaleN τ γ ε₀ t : ℝ) ^ 3 ∧
    2 * (scaleN τ γ ε₀ t : ℝ) ^ 5 - 1 ≤ zetaTildeSeq H t ∧
    zetaTildeSeq H t ≤ (11 / 5) * (scaleN τ γ ε₀ t : ℝ) ^ 5 ∧
    ∀ θ : ℝ, ∀ j ∈ H.P_set θ t, ∀ l ∈ omegaBlock H t j, ∀ l' ∉ omegaTildeBlock H t j,
      (1 / 2) * (scaleN τ γ ε₀ t : ℝ) ^ 5 ≤ ‖l - l'‖ := by
  obtain ⟨_, _, _, _, hB_in, hB_out, hBt_in, hBt_out⟩ := hA.caseC2 hc2
  have hNpos := scaleN_pos hτ hγ hε₀ hδ0 t
  have hN1 : 1 ≤ scaleN τ γ ε₀ t := Nat.succ_le_of_lt hNpos
  have hN500 := scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow ht
  have hprev : 50 * (scaleN τ γ ε₀ (t - 1) : ℝ) ^ 5 < (scaleN τ γ ε₀ t : ℝ) / 10 := by
    have hg := hN_grow (t - 1); rwa [show t - 1 + 1 = t by omega] at hg
  have hN13 : (scaleN τ γ ε₀ t : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 3 :=
    le_self_pow₀ (Nat.one_le_cast.mpr hNpos) (by omega)
  have hN35 : (scaleN τ γ ε₀ t : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ t : ℝ) ^ 5 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hNpos) (by omega)
  refine ⟨by have h3 := diam_template_ge_of_ball hd (T := H.B_tpl t)
               (m := 100 * scaleN τ γ ε₀ t ^ 3)
               (by have := one_le_pow₀ hN1 (n := 3); omega) fun x hx hnorm ↦
               hB_in x hx (by push_cast at hnorm; exact hnorm)
             rw [← zetaSeq_def] at h3; push_cast at h3; linarith,
    by rw [zetaSeq_def]
       exact (diam_template_le_of_norm_le (T := H.B_tpl t) (by positivity) hB_out).trans
         (by linarith),
    by rw [zetaTildeSeq_def]
       simpa using diam_template_ge_of_ball hd (m := scaleN τ γ ε₀ t ^ 5)
         (one_le_pow₀ hN1) fun x hx hnorm ↦ hBt_in x hx (by simpa using hnorm),
    by rw [zetaTildeSeq_def]
       exact (diam_template_le_of_norm_le (T := H.Btilde_tpl t) (by positivity) hBt_out).trans
         (by linarith),
    fun θ j hj l hl l' hl' ↦ collar_sep_of_boxes hA
      (r₁ := 101 * (scaleN τ γ ε₀ t : ℝ) ^ 3)
      (by have hsq : (202 : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 2 := by nlinarith
          have hp5 : (scaleN τ γ ε₀ t : ℝ) ^ 5 =
              (scaleN τ γ ε₀ t : ℝ) ^ 2 * (scaleN τ γ ε₀ t : ℝ) ^ 3 := by ring
          nlinarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 3 by positivity])
      (fun x hx ↦ by linarith [hB_out x hx]) hBt_in hj hl hl'⟩

/-- Uniform block geometry bounds valid in both `(C1)_{t-1}` and `(C2)_{t-1}` for `t ≥ 1`. -/
theorem block_geom_uniform (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t : ℕ} (ht : 1 ≤ t) (hA : ScalePropA H ω τ γ ε₀ t) :
    (scaleN τ γ ε₀ t : ℝ) ≤ zetaSeq H t ∧ 1 ≤ zetaSeq H t ∧
    zetaSeq H t ≤ zetaTildeSeq H t ∧ zetaSeq H t ≤ 201 * (scaleN τ γ ε₀ t : ℝ) ^ 3 ∧
    zetaTildeSeq H t ≤ (11 / 5) * (scaleN τ γ ε₀ t : ℝ) ^ 5 ∧
    (∀ θ : ℝ, ∀ j ∈ H.P_set θ t, ∀ l ∈ omegaBlock H t j, ‖intToReal l - j‖ ≤ zetaSeq H t) ∧
    (∀ x ∈ H.Btilde_tpl t, ∀ y ∈ H.Btilde_tpl t, ‖x - y‖ ≤ zetaTildeSeq H t) := by
  have hN1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) := Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 t)
  have hN500 := scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow ht
  have hN13 : (scaleN τ γ ε₀ t : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 3 := le_self_pow₀ hN1 (by omega)
  have hN35 : (scaleN τ γ ε₀ t : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ t : ℝ) ^ 5 :=
    pow_le_pow_right₀ hN1 (by omega)
  have hNt_le_z : (scaleN τ γ ε₀ t : ℝ) ≤ zetaSeq H t ∧
      zetaSeq H t ≤ 201 * (scaleN τ γ ε₀ t : ℝ) ^ 3 ∧
      zetaTildeSeq H t ≤ (11 / 5) * (scaleN τ γ ε₀ t : ℝ) ^ 5 := by
    by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 (t - 1)
    · obtain ⟨_, hz2, _, hzt2, _⟩ := block_geom_c2 hd hτ hγ hε₀ hδ0 hN_grow ht hA hc2
      exact ⟨by nlinarith, hz2, hzt2⟩
    · obtain ⟨_, hz2, _, hzt2, _⟩ := block_geom_c1 hd hτ hγ hε₀ hδ0 hN_grow ht hA
        ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 (t - 1)).mp hc2)
      exact ⟨by linarith, by nlinarith, by nlinarith⟩
  refine ⟨hNt_le_z.1, hN1.trans hNt_le_z.1,
    Metric.diam_mono (Finset.coe_subset.mpr hA.B_sub_Btilde)
      (H.Btilde_tpl t).finite_toSet.isBounded,
    hNt_le_z.2.1, hNt_le_z.2.2, fun _ _ _ l hl ↦ ?_,
    fun x hx y hy ↦ by rw [zetaTildeSeq_def, ← dist_eq_norm]; exact
      Metric.dist_le_diam_of_mem (H.Btilde_tpl t).finite_toSet.isBounded hx hy⟩
  have h1 : intToReal l - _ ∈ H.B_tpl t := mem_omegaBlock.mp hl
  have hdist := Metric.dist_le_diam_of_mem (H.B_tpl t).finite_toSet.isBounded h1
    ((hA.B_symm _).mp h1)
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg zero_le_two,
    ← zetaSeq_def] at hdist; linarith [zetaSeq_nonneg H t]

/-- Monotonicity `zetaSeq H t ≤ zetaSeq H u` for `1 ≤ t ≤ u`. -/
theorem zetaSeq_mono_of_propA (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ}
    {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t u : ℕ} (ht : 1 ≤ t) (htu : t ≤ u)
    (hAt : ScalePropA H ω τ γ ε₀ t) (hAu : ScalePropA H ω τ γ ε₀ u) :
    zetaSeq H t ≤ zetaSeq H u := by
  rcases eq_or_lt_of_le htu with rfl | hlt; · exact le_rfl
  have ht_ub := (block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow ht hAt).2.2.2.1
  have hu_lb := (block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow (by omega) hAu).1
  have hN35 := pow_le_pow_right₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 t) : (1 : ℝ) ≤ _)
    (by omega : 3 ≤ 5)
  have hmono : (scaleN τ γ ε₀ (t + 1) : ℝ) ≤ (scaleN τ γ ε₀ u : ℝ) :=
    Nat.cast_le.mpr (scaleN_mono_of_five_lt hτ hγ hε₀ hδ0 hN_grow (show t + 1 ≤ u by omega))
  linarith [hN_grow t]

/-- Positivity `1 ≤ (rowsConst d α₀).toReal` when `d < α₀`. -/
lemma one_le_rowsConst_toReal (d : ℕ) {α₀ : ℝ} (hα₀ : (d : ℝ) < α₀) :
    1 ≤ (rowsConst d α₀).toReal := by
  have h1 : (1 : ℝ≥0∞) ≤ rowsConst d α₀ := by
    rw [rowsConst_def]
    simpa using le_tsum (fun k : Fin d → ℤ ↦ ENNReal.ofReal ((1 + ‖k‖) ^ (-α₀))) 0
  simpa using ENNReal.toReal_mono (rowsConst_lt_top d hα₀).ne h1

/-- Lower bound `10 ≤ zetaTildeSeq H t` and `1 + D_tilde_t ≤ (11 / 10) * D_tilde_t` for `t ≥ 1`. -/
lemma ten_le_zetaTildeSeq (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t : ℕ} (ht : 1 ≤ t) (hA : ScalePropA H ω τ γ ε₀ t) :
    10 ≤ zetaTildeSeq H t ∧ 1 + zetaTildeSeq H t ≤ (11 / 10) * zetaTildeSeq H t := by
  have h500 := scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow ht
  have hub := block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow ht hA
  exact ⟨by linarith [hub.1, hub.2.2.1], by linarith [hub.1, hub.2.2.1]⟩

/-- Monotonicity `zetaTildeSeq H t ≤ zetaTildeSeq H u` for `1 ≤ t ≤ u`. -/
theorem zetaTildeSeq_mono_of_propA (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ}
    {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t u : ℕ} (ht : 1 ≤ t) (htu : t ≤ u)
    (hAt : ScalePropA H ω τ γ ε₀ t) (hAu : ScalePropA H ω τ γ ε₀ u) :
    zetaTildeSeq H t ≤ zetaTildeSeq H u := by
  rcases eq_or_lt_of_le htu with rfl | hlt; · exact le_rfl
  have ht_ub := (block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow ht hAt).2.2.2.2.1
  have hu := block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow (by omega) hAu
  have hmono : (scaleN τ γ ε₀ (t + 1) : ℝ) ≤ (scaleN τ γ ε₀ u : ℝ) :=
    Nat.cast_le.mpr (scaleN_mono_of_five_lt hτ hγ hε₀ hδ0 hN_grow (show t + 1 ≤ u by omega))
  linarith [hN_grow t, hu.1, hu.2.2.1]

/-- Uniform `1 + D_tilde_t ≤ 4 * N_t^5` bound for enlarged templates at scale `t ≥ 1`. -/
lemma one_add_zetaTildeSeq_le (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {t : ℕ} (ht : 1 ≤ t) (hA : ScalePropA H ω τ γ ε₀ t) :
    1 + zetaTildeSeq H t ≤ 4 * (scaleN τ γ ε₀ t : ℝ) ^ 5 := by
  have hN5 : (1 : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 5 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 t))
  linarith [(block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow ht hA).2.2.2.2.1]

end BlockGeometryBounds

/-! ### 2. Good-Set Multiscale Patch Selection -/

section GoodPatchSelection

variable {d : ℕ}

/-- Active center set `\tilde{P}_t(X)` of centers `k ∈ P_t(θ)` containing at least one
enlarged resonant block `Ω̃_{k'}^{t-1} ⊆ X` with `k' ∈ Q_{t-1}(θ)`. -/
@[expose] def activeBlockCenters (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ)
    (X : Finset (Fin d → ℤ)) (t : ℕ) : Set (Fin d → ℝ) :=
  {k ∈ H.P_set θ t | ∃ k' ∈ QSet H ω γ ε₀ θ (t - 1),
    omegaTildeBlock H (t - 1) k' ⊆ X ∧ omegaTildeBlock H (t - 1) k' ⊆ omegaBlock H t k}

/-- Definitional unfolding of `activeBlockCenters`. -/
theorem activeBlockCenters_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ)
    (X : Finset (Fin d → ℤ)) (t : ℕ) :
    activeBlockCenters H ω γ ε₀ θ X t =
      {k ∈ H.P_set θ t | ∃ k' ∈ QSet H ω γ ε₀ θ (t - 1),
        omegaTildeBlock H (t - 1) k' ⊆ X ∧ omegaTildeBlock H (t - 1) k' ⊆ omegaBlock H t k} := rfl

private lemma eq_of_mem_resonant_near {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hSep : 1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 <
      (γ / (20 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3))) ^ (1 / τ))
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {L : Fin d → ℤ} {θ : ℝ} {z : ℂ} {x y : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) (hy : y ∈ shiftedLattice L)
    (hdist : ‖x - y‖ ≤ 1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5)
    (hrx : torusComplexNorm (((θ + realDotOmega x ω : ℝ) : ℂ) + z) <
      10 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3))
    (hry : torusComplexNorm (((θ + realDotOmega y ω : ℝ) : ℂ) + z) <
      10 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3)) : x = y := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice hx hy
  have hm_ne : m ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [← hm, h0]; ext i; simp))
  have hm_pos : (0 : ℝ) < ‖m‖ := norm_pos_iff.mpr hm_ne
  have hm_le : ‖m‖ ≤ 1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := by rw [← norm_intToReal, hm]; exact hdist
  have hdio := (isDiophantine_def τ γ ω).mp hω |>.2 m hm_ne
  have htorus_lt : torusRealNorm (dotOmega m ω) < 20 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3) := by
    rw [← torusComplexNorm_ofReal, ← realDotOmega_intCast, ← intToReal_def, hm, realDotOmega_sub]
    have heq : ((realDotOmega x ω - realDotOmega y ω : ℝ) : ℂ) =
        (((θ + realDotOmega x ω : ℝ) : ℂ) + z) -
          (((θ + realDotOmega y ω : ℝ) : ℂ) + z) := by push_cast; ring
    rw [heq]; exact (torusComplexNorm_sub_le _ _).trans_lt (by linarith)
  have hds0 := deltaSeq_pos hγ hε₀ 0
  have h1 : γ / (20 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3)) < ‖m‖ ^ τ := by
    rw [div_lt_iff₀ (by positivity)]; have h2 := lt_of_le_of_lt hdio htorus_lt
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos τ)] at h2; linarith
  have hpow : (γ / (20 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3))) ^ (1 / τ) < ‖m‖ :=
    (Real.rpow_lt_rpow (by positivity) h1 (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hτ.ne', Real.rpow_one])
  linarith

private lemma mem_omegaBlock_one_of_qzero (hd : 1 ≤ d) {H : ScaleHierarchy d}
    {τ γ ε₀ : ℝ} {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω)
    (hτ : 0 < τ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    (hSep : 1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 <
      (γ / (20 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3))) ^ (1 / τ))
    (hA1 : ScalePropA H ω τ γ ε₀ 1) (hB1 : ScalePropB H ω γ ε₀ 1)
    {θ : ℝ} {l q : Fin d → ℤ} (hq : intToReal q ∈ QSet H ω γ ε₀ θ 0)
    (hlq : ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2) :
    ∃ j₁ ∈ H.P_set θ 1,
      omegaTildeBlock H 0 (intToReal q) ⊆ omegaBlock H 1 j₁ ∧ l ∈ omegaBlock H 1 j₁ := by
  obtain ⟨j₁, hj₁P, hsub⟩ := hB1 θ (intToReal q) hq
  have hqB : q ∈ omegaBlock H 1 j₁ := hsub (by simp)
  have hN1_gt := scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow le_rfl
  have hN1_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ) := by linarith
  have hN1_3 := le_self_pow₀ hN1_1 (by omega : 3 ≠ 0)
  have hN3_5 := pow_le_pow_right₀ hN1_1 (by omega : 3 ≤ 5)
  have hds0 := deltaSeq_pos hγ hε₀ 0; have hds0_lt1 := deltaSeq_lt_one hγ hγ1 hε₀ hδ0 0
  have hlt23 := deltaSeq_lt_two_thirds_rpow hds0 hds0_lt1
  have hl_eq_m : ‖intToReal l - intToReal q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 := by
    rwa [norm_intToReal_sub]
  have h50 : (50 : ℝ) * (scaleN τ γ ε₀ 0 : ℝ) ^ 5 < (scaleN τ γ ε₀ 1 : ℝ) / 10 := hN_grow 0
  have hq0_lat := intToReal_mem_shiftedLattice_zero q
  refine ⟨j₁, hj₁P, hsub, mem_omegaBlock.mpr ?_⟩
  by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 0
  · obtain ⟨_, _, _, ⟨c, hc_val, hc_t, hc_j⟩, _, hB_out, _, _⟩ := hA1.caseC2 (by simpa using hc2)
    have hj₁_t := hc_j θ j₁ hj₁P; have hj₁_lat := hA1.P_sub θ hj₁P
    have hq_dist : ‖intToReal q - j₁‖ ≤
        100 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 + 50 * (scaleN τ γ ε₀ 0 : ℝ) ^ 5 := by
      simpa using hB_out _ (mem_omegaBlock.mp hqB)
    have h2c : torusComplexNorm ((2 * c : ℝ) : ℂ) = 0 := by
      rw [torusComplexNorm_ofReal]; rcases hc_val with rfl | rfl; · simp
      · simpa [show (2 : ℝ) * (1 / 2) = ((1 : ℤ) : ℝ) by norm_num] using torusRealNorm_int 1
    have hhl0_bd : ‖halfVec (H.l_seq 0)‖ ≤ 50 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 := by
      rw [norm_halfVec]; linarith [(hA1.caseC2 (by simpa using hc2)).1]
    have hqj_eq : ‖intToReal q - j₁‖ ≤ 50 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 := by
      rcases hq with hqp | hqm
      · have hkp : j₁ + halfVec (H.l_seq 0) ∈ shiftedLattice (0 : Fin d → ℤ) := by
          rw [cumShift_one] at hj₁_lat; obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp hj₁_lat
          exact mem_shiftedLattice_iff_halfVec.mpr ⟨m + H.l_seq 0, by
            rw [hm]; ext i; simp [intToReal_apply, halfVec_apply]; ring⟩
        have hdist_p : ‖intToReal q - (j₁ + halfVec (H.l_seq 0))‖ ≤
            1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := by
          have h := norm_sub_le (intToReal q - j₁) (halfVec (H.l_seq 0))
          rw [show intToReal q - j₁ - halfVec (H.l_seq 0) =
            intToReal q - (j₁ + halfVec (H.l_seq 0)) by abel] at h; linarith
        have hres_j : torusComplexNorm (((θ + realDotOmega (j₁ + halfVec (H.l_seq 0)) ω : ℝ) : ℂ) +
            H.θ_seq 0) < 10 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3) := by
          have heq : (((θ + realDotOmega (j₁ + halfVec (H.l_seq 0)) ω : ℝ) : ℂ) + H.θ_seq 0) =
              (((θ + realDotOmega j₁ ω - c : ℝ) : ℂ) +
                ((realDotOmega (halfVec (H.l_seq 0)) ω : ℂ) + H.θ_seq 0 - (c : ℂ))) +
              ((2 * c : ℝ) : ℂ) := by simp only [realDotOmega_add]; push_cast; ring
          rw [heq]
          have h1 := torusComplexNorm_add_le (((θ + realDotOmega j₁ ω - c : ℝ) : ℂ) +
            ((realDotOmega (halfVec (H.l_seq 0)) ω : ℂ) + H.θ_seq 0 - (c : ℂ))) ((2 * c : ℝ) : ℂ)
          have h2 := torusComplexNorm_add_le ((θ + realDotOmega j₁ ω - c : ℝ) : ℂ)
            ((realDotOmega (halfVec (H.l_seq 0)) ω : ℂ) + H.θ_seq 0 - (c : ℂ))
          rw [torusComplexNorm_ofReal] at h2; linarith
        have heq_p := eq_of_mem_resonant_near hτ hγ hε₀ hSep hω hq0_lat hkp hdist_p
          ((mem_QPlus.mp hqp).2.trans (by linarith)) hres_j
        rw [show intToReal q - j₁ = halfVec (H.l_seq 0) by rw [heq_p]; abel]; exact hhl0_bd
      · have hkm : j₁ - halfVec (H.l_seq 0) ∈ shiftedLattice (0 : Fin d → ℤ) := by
          rw [cumShift_one] at hj₁_lat; obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp hj₁_lat
          exact mem_shiftedLattice_iff_halfVec.mpr ⟨m, by
            rw [hm]; ext i; simp [intToReal_apply, halfVec_apply]⟩
        have hdist_m : ‖intToReal q - (j₁ - halfVec (H.l_seq 0))‖ ≤
            1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := by
          have h := norm_add_le (intToReal q - j₁) (halfVec (H.l_seq 0))
          rw [show intToReal q - j₁ + halfVec (H.l_seq 0) =
            intToReal q - (j₁ - halfVec (H.l_seq 0)) by abel] at h; linarith
        have hres_j : torusComplexNorm (((θ + realDotOmega (j₁ - halfVec (H.l_seq 0)) ω : ℝ) : ℂ) +
            (-H.θ_seq 0)) < 10 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3) := by
          have heq : (((θ + realDotOmega (j₁ - halfVec (H.l_seq 0)) ω : ℝ) : ℂ) + (-H.θ_seq 0)) =
              ((θ + realDotOmega j₁ ω - c : ℝ) : ℂ) -
                ((realDotOmega (halfVec (H.l_seq 0)) ω : ℂ) + H.θ_seq 0 - (c : ℂ)) := by
            simp only [realDotOmega_sub]; push_cast; ring
          rw [heq]
          have htri := torusComplexNorm_sub_le ((θ + realDotOmega j₁ ω - c : ℝ) : ℂ)
            ((realDotOmega (halfVec (H.l_seq 0)) ω : ℂ) + H.θ_seq 0 - (c : ℂ))
          rw [torusComplexNorm_ofReal] at htri; linarith
        have heq_m := eq_of_mem_resonant_near hτ hγ hε₀ hSep hω hq0_lat hkm hdist_m
          (by rw [← sub_eq_add_neg]; exact (mem_QMinus.mp hqm).2.trans (by linarith)) hres_j
        rw [show intToReal q - j₁ = -halfVec (H.l_seq 0) by rw [heq_m]; abel, norm_neg]
        exact hhl0_bd
    have htri := norm_add_le (intToReal l - intToReal q) (intToReal q - j₁)
    rw [show intToReal l - intToReal q + (intToReal q - j₁) = intToReal l - j₁ by abel] at htri
    exact (hA1.caseC2 (by simpa using hc2)).2.2.2.2.1 _
      (intToReal_sub_mem_shiftedLattice hj₁_lat l) (by linarith)
  · have hc1 : IsCaseC1At H ω τ γ ε₀ 0 0 := (not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 0).mp hc2
    obtain ⟨hl0, hP_eq, hB_in, hB_out, _, _⟩ := hA1.caseC1 (by simpa using hc1)
    have hq_dist : ‖intToReal q - j₁‖ ≤
        (scaleN τ γ ε₀ 1 : ℝ) + 50 * (scaleN τ γ ε₀ 0 : ℝ) ^ 5 := by
      simpa using hB_out _ (mem_omegaBlock.mp hqB)
    have hq_dist' : ‖intToReal q - j₁‖ ≤ 1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 := by linarith
    have hj₁_qset : j₁ ∈ QSet H ω γ ε₀ θ 0 := by rwa [← hP_eq θ]
    have hj₁_lat : j₁ ∈ shiftedLattice (0 : Fin d → ℤ) := by
      have := hA1.P_sub θ hj₁P; rwa [cumShift_one, hl0] at this
    have hc1_θ := (isCaseC1At_iff_zero hd hγ hω
      (hasResonantCapture_zero H ω γ ε₀) hds0 hds0_lt1 θ).mpr hc1
    have hopp : (scaleN τ γ ε₀ 1 : ℝ) + 50 * (scaleN τ γ ε₀ 0 : ℝ) ^ 5 <
        100 * (scaleN τ γ ε₀ 1 : ℝ) ^ 3 := by nlinarith
    have hqj_eq : intToReal q = j₁ := by
      rcases hq with hqp | hqm <;> rcases hj₁_qset with hj₁p | hj₁m
      · exact eq_of_mem_resonant_near hτ hγ hε₀ hSep hω hq0_lat hj₁_lat hq_dist'
          ((mem_QPlus.mp hqp).2.trans (by linarith)) ((mem_QPlus.mp hj₁p).2.trans (by linarith))
      · exfalso; have hsep := dist_gt_QtildePlus_QMinus_of_isCaseC1At hd hγ hω
          (hasResonantCapture_zero H ω γ ε₀) hds0 hds0_lt1 hc1_θ hj₁m
          ⟨(mem_QPlus.mp hqp).1, (mem_QPlus.mp hqp).2.trans hlt23⟩
        rw [norm_sub_rev] at hsep; linarith
      · exfalso; have hsep := hc1_θ j₁ hj₁p (intToReal q)
          ⟨(mem_QMinus.mp hqm).1, (mem_QMinus.mp hqm).2.trans hlt23⟩
        rw [norm_sub_rev] at hsep; linarith
      · exact eq_of_mem_resonant_near hτ hγ hε₀ hSep hω hq0_lat hj₁_lat hq_dist'
          (by rw [← sub_eq_add_neg]; exact (mem_QMinus.mp hqm).2.trans (by linarith))
          (by rw [← sub_eq_add_neg]; exact (mem_QMinus.mp hj₁m).2.trans (by linarith))
    exact hB_in _ (intToReal_sub_mem_shiftedLattice (hA1.P_sub θ hj₁P) l)
      (by rw [← hqj_eq]; linarith)

/-- Multiscale patch selection on any `m`-good subset `Λ ⊆ X`: each `l ∈ Λ` admits a patch
`U ⊆ X` (`l ∈ U`) that is either a `0`-good `(N₁ / 2)`-ball in `X` or an enlarged non-resonant
block `Ω̃_j^t ⊆ Λ` (`1 ≤ t ≤ m`, `j ∈ P_t \ Q_t` and `j ∈ activeBlockCenters H ω γ ε₀ θ Λ t`,
`l ∈ Ω_j^t`). -/
theorem exists_good_patch_of_isGoodAtScale (hd : 1 ≤ d) {H : ScaleHierarchy d}
    {τ γ ε₀ : ℝ} {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω)
    (hτ : 0 < τ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ n, 50 * (scaleN τ γ ε₀ n : ℝ) ^ 5 < (scaleN τ γ ε₀ (n + 1) : ℝ) / 10)
    (hSep : 1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 <
      (γ / (20 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3))) ^ (1 / τ))
    {m : ℕ} (hAB : ∀ t ∈ Finset.Icc 1 m, ScalePropA H ω τ γ ε₀ t ∧ ScalePropB H ω γ ε₀ t)
    {θ : ℝ} {X Λ : Finset (Fin d → ℤ)} (hΛX : Λ ⊆ X) (hgood : IsGoodAtScale H ω γ ε₀ m θ Λ)
    (hStay : ∀ l ∈ Λ, ∀ q ∈ X, ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 →
      intToReal q ∈ QSet H ω γ ε₀ θ 0 → q ∈ Λ)
    {l : Fin d → ℤ} (hl : l ∈ Λ) :
    (let U := X.filter fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2
     l ∈ U ∧ U ⊆ X ∧ zeroGoodSet ω (θ : ℂ) (H.θ_seq 0) (deltaSeq γ ε₀ 0) (U : Set (Fin d → ℤ)) ∧
       ∀ l' ∈ X \ U, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) ∨
    (∃ t ∈ Finset.Icc 1 m, ∃ j ∈ H.P_set θ t,
      j ∉ QSet H ω γ ε₀ θ t ∧ j ∈ activeBlockCenters H ω γ ε₀ θ Λ t ∧
        l ∈ omegaBlock H t j ∧ omegaTildeBlock H t j ⊆ Λ ∧ omegaTildeBlock H t j ⊆ X) := by
  classical
  let U : Finset (Fin d → ℤ) := X.filter fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2
  by_cases hUgood : ∀ q ∈ U, intToReal q ∉ QSet H ω γ ε₀ θ 0
  · left
    have hzero : zeroGoodSet ω (θ : ℂ) (H.θ_seq 0) (deltaSeq γ ε₀ 0) (U : Set (Fin d → ℤ)) := by
      refine (isGoodAtScale_zero_iff_zeroGoodSet H ω γ ε₀ θ U).mp ?_
      rw [isGoodAtScale_zero_iff, Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨hx_img, hxq⟩; rw [Finset.mem_coe, Finset.mem_image] at hx_img
      obtain ⟨q, hqU, rfl⟩ := hx_img; exact hUgood q hqU hxq
    refine ⟨Finset.mem_filter.mpr ⟨hΛX hl, by rw [sub_self, norm_zero]; positivity⟩,
      Finset.filter_subset _ X, hzero, fun l' hl' ↦ ?_⟩
    rw [Finset.mem_sdiff] at hl'; by_contra hlt; push Not at hlt
    exact hl'.2 (Finset.mem_filter.mpr ⟨hl'.1, hlt.le⟩)
  · push Not at hUgood; obtain ⟨q, hqU, hqQ⟩ := hUgood; rw [Finset.mem_filter] at hqU
    have hqΛ : q ∈ Λ := hStay l hl q hqU.1 hqU.2 hqQ
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exfalso; have h0 := (isGoodAtScale_zero_iff H ω γ ε₀ θ Λ).mp hgood
      rw [Set.eq_empty_iff_forall_notMem] at h0
      exact h0 (intToReal q) ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hqΛ), hqQ⟩
    · right
      obtain ⟨hA1, hB1⟩ := hAB 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm_pos⟩)
      obtain ⟨j₁, hj₁P, hsub₁, hlB₁⟩ :=
        mem_omegaBlock_one_of_qzero hd hω hτ hγ hγ1 hε₀ hδ0 hN_grow hSep hA1 hB1 hqQ hqU.2
      have hsub₀ : omegaTildeBlock H 0 (intToReal q) ⊆ Λ := by
        simpa [Finset.singleton_subset_iff] using hqΛ
      have htilde₁ : omegaTildeBlock H 1 j₁ ⊆ Λ :=
        hgood.1 0 hm_pos (intToReal q) hqQ j₁ hj₁P hsub₀ hsub₁
      have hclimb : ∀ (k t : ℕ), 1 ≤ t → t ≤ m → m - t ≤ k →
          ∀ j ∈ H.P_set θ t, j ∈ activeBlockCenters H ω γ ε₀ θ Λ t →
          l ∈ omegaBlock H t j → omegaTildeBlock H t j ⊆ Λ →
          ∃ t' ∈ Finset.Icc 1 m, ∃ j' ∈ H.P_set θ t',
            j' ∉ QSet H ω γ ε₀ θ t' ∧ j' ∈ activeBlockCenters H ω γ ε₀ θ Λ t' ∧
            l ∈ omegaBlock H t' j' ∧ omegaTildeBlock H t' j' ⊆ Λ ∧ omegaTildeBlock H t' j' ⊆ X := by
        intro k; induction k with
        | zero =>
            intro t ht1 htm hsubk j hjP hjAct hlB htilde
            have htm_eq : t = m := by omega
            refine ⟨m, Finset.mem_Icc.mpr ⟨htm_eq ▸ ht1, le_rfl⟩, j, htm_eq ▸ hjP,
              fun hq ↦ hgood.2 j (htm_eq ▸ hjP) (htm_eq ▸ htilde) hq,
              htm_eq ▸ hjAct, htm_eq ▸ hlB, htm_eq ▸ htilde, (htm_eq ▸ htilde).trans hΛX⟩
        | succ k ih =>
            intro t ht1 htm hsubk j hjP hjAct hlB htilde
            by_cases hj_q : j ∈ QSet H ω γ ε₀ θ t
            · have hlt : t < m := by
                rcases Nat.lt_or_eq_of_le htm with hlt | rfl; · exact hlt
                · exact absurd hj_q (hgood.2 j hjP htilde)
              obtain ⟨_, hBt1⟩ := hAB (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              obtain ⟨hAt, _⟩ := hAB t (Finset.mem_Icc.mpr ⟨ht1, htm⟩)
              obtain ⟨j_next, hj_nextP, hsub_next⟩ := hBt1 θ j (by simpa using hj_q)
              have hsub_next' : omegaTildeBlock H t j ⊆ omegaBlock H (t + 1) j_next := by
                simpa using hsub_next
              exact ih (t + 1) (by omega) hlt (by omega) j_next hj_nextP
                ⟨hj_nextP, j, hj_q, htilde, hsub_next'⟩
                (hsub_next' (intBlockOfTemplate_mono hAt.B_sub_Btilde j hlB))
                (hgood.1 t hlt j hj_q j_next hj_nextP htilde hsub_next')
            · exact ⟨t, Finset.mem_Icc.mpr ⟨ht1, htm⟩, j, hjP, hj_q, hjAct, hlB, htilde,
                htilde.trans hΛX⟩
      exact hclimb m 1 le_rfl hm_pos (by omega) j₁ hj₁P
        ⟨hj₁P, intToReal q, hqQ, hsub₀, hsub₁⟩ hlB₁ htilde₁

/-- Helper proving `hStay` automatically whenever `Λ = X \ (⋃ (t, k) ∈ S, Ω_k^t)` is the
complement in `X` of a finite family of inner blocks `(t, k) ∈ S` (`1 ≤ t`, `k ∈ P_t`). -/
theorem stay_in_sdiff_blocks (hd : 1 ≤ d) {H : ScaleHierarchy d}
    {τ γ ε₀ : ℝ} {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω)
    (hτ : 0 < τ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ n, 50 * (scaleN τ γ ε₀ n : ℝ) ^ 5 < (scaleN τ γ ε₀ (n + 1) : ℝ) / 10)
    (hSep : 1000 * (scaleN τ γ ε₀ 1 : ℝ) ^ 5 <
      (γ / (20 * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 3))) ^ (1 / τ))
    (hA1 : ScalePropA H ω τ γ ε₀ 1) (hB1 : ScalePropB H ω γ ε₀ 1)
    {θ : ℝ} {X : Finset (Fin d → ℤ)} {S : Finset (ℕ × (Fin d → ℝ))}
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.2 ∈ H.P_set θ p.1 ∧ ScalePropA H ω τ γ ε₀ p.1)
    {l q : Fin d → ℤ} (hl : l ∈ X \ S.biUnion fun p ↦ omegaBlock H p.1 p.2)
    (hqX : q ∈ X) (hlq : ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2)
    (hqQ : intToReal q ∈ QSet H ω γ ε₀ θ 0) :
    q ∈ X \ S.biUnion fun p ↦ omegaBlock H p.1 p.2 := by
  rw [Finset.mem_sdiff] at hl ⊢; refine ⟨hqX, fun hqU ↦ ?_⟩; rw [Finset.mem_biUnion] at hqU
  obtain ⟨⟨t, k⟩, htkS, hqB⟩ := hqU; obtain ⟨ht1, hkP, hAt⟩ := hS (t, k) htkS
  obtain ⟨j₁, hj₁P, hsub₁, hlB₁⟩ :=
    mem_omegaBlock_one_of_qzero hd hω hτ hγ hγ1 hε₀ hδ0 hN_grow hSep hA1 hB1 hqQ hlq
  have hqB₁ : q ∈ omegaBlock H 1 j₁ := hsub₁ (by simp)
  have hl_blk : l ∈ omegaBlock H t k := by
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · have hj₁_k : j₁ = k := by
        by_contra hne
        have hsep := hA1.sep θ j₁ hj₁P k hkP hne q
          (intBlockOfTemplate_mono hA1.B_sub_Btilde j₁ hqB₁)
          q (intBlockOfTemplate_mono hA1.B_sub_Btilde k hqB)
        simp only [sub_self, norm_zero] at hsep; linarith [zetaTildeSeq_nonneg H 1]
      exact hj₁_k ▸ hlB₁
    · exact hAt.nest_B θ k hkP 1 hlt j₁ hj₁P
        ⟨q, Finset.mem_inter.mpr ⟨hqB, intBlockOfTemplate_mono hA1.B_sub_Btilde j₁ hqB₁⟩⟩
        (intBlockOfTemplate_mono hA1.B_sub_Btilde j₁ hlB₁)
  exact hl.2 (Finset.mem_biUnion.mpr ⟨(t, k), htkS, hl_blk⟩)

end GoodPatchSelection

end Papers.arxiv_2408_01913
