module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_19276.FiniteLInfty

/-!
# Classification of Finite-Dimensional `ℓ_∞` Norm-Parallel and TEA Pair Preservers

Complete classification of linear maps on `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` over `𝕜 ∈ {ℝ, ℂ}`
(`RCLike 𝕜`) preserving norm-parallel pairs or triangle equality attaining (TEA) pairs, together
with the three-way equivalence (`TFAE`) for nonzero linear maps in dimension `n ≥ 3`.

All results are proved under standard Lean axioms.

## Main declarations

- `PiLp.preservesNormParallel_top_iff`: characterization of linear norm-parallel preservers on
  `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` (**Theorem 1.2(a)**).
- `PiLp.preservesTEAPairs_top_iff`: characterization of linear TEA-pair preservers on
  `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` (**Theorem 1.2(b)**).
- `PiLp.preservesTEAPairs_top_real_two_iff`, `PiLp.preservesTEAPairs_top_complex_two_iff`:
  explicit `2 × 2` specializations over `ℝ` and `ℂ`.
- `PiLp.preservesTEAPairs_top_tfae`: three-way equivalence for nonzero linear maps when `3 ≤ n`
  (**Corollary 1.3**).

## Source correspondence

- Section 1 (`\label{s:Intro}`, `arXiv:2407.19276v1`):
  - `\label{p-3.2old}` (Theorem 1.2):
    - Part (a): `PiLp.preservesNormParallel_top_iff`.
    - Part (b): `PiLp.preservesTEAPairs_top_iff`, `PiLp.preservesTEAPairs_top_real_two_iff`,
      `PiLp.preservesTEAPairs_top_complex_two_iff`.
  - `\label{p-3.1}` (Corollary 1.3): `PiLp.preservesTEAPairs_top_tfae`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2407_19276

namespace PiLp

section Helpers

private lemma norm_top_apply_le'' {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) (k : Fin n) : ‖x k‖ ≤ ‖x‖ := by
  rw [← PiLp.norm_ofLp]
  exact norm_le_pi_norm (WithLp.ofLp x) k

private lemma exists_norm_top_eq'' {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) : ∃ k : Fin n, ‖x‖ = ‖x k‖ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ‖x i‖)
    Finset.univ_nonempty
  refine ⟨k, le_antisymm ?_ (norm_top_apply_le'' x k)⟩
  rw [← PiLp.norm_ofLp]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x k))).mpr fun i ↦ hk i (Finset.mem_univ i)

private lemma norm_top_eq_of_le_of_apply_eq' {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)} {r : ℝ} (hr : 0 ≤ r)
    (hall : ∀ i : Fin n, ‖x i‖ ≤ r) {k : Fin n} (hk : ‖x k‖ = r) : ‖x‖ = r := by
  refine le_antisymm ?_ (hk ▸ norm_top_apply_le'' x k)
  rw [← PiLp.norm_ofLp]
  exact (pi_norm_le_iff_of_nonneg hr).mpr hall

private lemma norm_top_two_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)) :
    ‖x‖ = ‖x 0‖ ↔ ‖x 1‖ ≤ ‖x 0‖ := by
  refine ⟨fun h ↦ h ▸ norm_top_apply_le'' x 1, fun hle ↦ ?_⟩
  refine norm_top_eq_of_le_of_apply_eq' (norm_nonneg _) (fun i ↦ ?_) (k := 0) rfl
  fin_cases i
  · exact le_rfl
  · exact hle

private lemma norm_top_two_eq_one_iff {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)) :
    ‖x‖ = ‖x 1‖ ↔ ‖x 0‖ ≤ ‖x 1‖ := by
  refine ⟨fun h ↦ h ▸ norm_top_apply_le'' x 0, fun hle ↦ ?_⟩
  refine norm_top_eq_of_le_of_apply_eq' (norm_nonneg _) (fun i ↦ ?_) (k := 1) rfl
  fin_cases i
  · exact hle
  · exact le_rfl

private lemma ofReal_re_eq_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.I = (0 : 𝕜)) (z : 𝕜) :
    ((RCLike.re z : ℝ) : 𝕜) = z := by
  have h := RCLike.re_add_im z
  rw [hI, mul_zero, add_zero] at h
  exact h

private lemma real_quad_nonneg_of_abs_le {b u₀ u₁ v₀ v₁ : ℝ}
    (hb : |b| ≤ 1) (hu : |u₁| ≤ |u₀|) (hv : |v₁| ≤ |v₀|) (huv : 0 ≤ u₀ * v₀) :
    0 ≤ (u₀ + b * u₁) * (v₀ + b * v₁) := by
  have hbu : |b * u₁| ≤ |u₀| := by
    rw [abs_mul]
    nlinarith [abs_nonneg b, abs_nonneg u₁]
  have hbv : |b * v₁| ≤ |v₀| := by
    rw [abs_mul]
    nlinarith [abs_nonneg b, abs_nonneg v₁]
  obtain ⟨hbu_lo, hbu_hi⟩ := abs_le.mp hbu
  obtain ⟨hbv_lo, hbv_hi⟩ := abs_le.mp hbv
  rcases le_total 0 u₀ with hu₀ | hu₀
  · rw [abs_of_nonneg hu₀] at hbu_lo hbu_hi
    rcases eq_or_lt_of_le hu₀ with rfl | hu₀_pos
    · have : b * u₁ = 0 := by linarith
      simp [this]
    · have hv₀ : 0 ≤ v₀ := nonneg_of_mul_nonneg_right huv hu₀_pos
      rw [abs_of_nonneg hv₀] at hbv_lo hbv_hi
      exact mul_nonneg (by linarith) (by linarith)
  · rw [abs_of_nonpos hu₀] at hbu_lo hbu_hi
    rcases lt_or_eq_of_le hu₀ with hu₀_neg | rfl
    · have hv₀ : v₀ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        nlinarith
      rw [abs_of_nonpos hv₀] at hbv_lo hbv_hi
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : b * u₁ = 0 := by linarith
      simp [this]

private lemma preservesNormParallel_smul_nonneg {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {γ : ℝ} (hγ : 0 ≤ γ)
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T) :
    NormedSpace.PreservesNormParallel (((γ : ℝ) : 𝕜) • T) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simpa using (NormedSpace.preservesNormParallel_zero
      (𝕜 := 𝕜) (V := PiLp ∞ (fun _ : Fin n ↦ 𝕜)) (W := PiLp ∞ (fun _ : Fin n ↦ 𝕜)))
  · intro x y hxy
    simp only [LinearMap.smul_apply]
    exact ((hT x y hxy).smul_left ((γ : ℝ) : 𝕜)).smul_right ((γ : ℝ) : 𝕜)

private lemma preservesTEAPairs_smul_nonneg {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {γ : ℝ} (hγ : 0 ≤ γ)
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesTEAPairs T) :
    NormedSpace.PreservesTEAPairs (((γ : ℝ) : 𝕜) • T) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · intro x y hxy
    simp only [LinearMap.smul_apply]
    exact (hT x y hxy).smul_both ((γ : ℝ) : 𝕜)

private lemma preservesNormParallel_hermitianTwoMatrix {𝕜 : Type*} [RCLike 𝕜]
    {β : 𝕜} (hβ : ‖β‖ < 1) :
    NormedSpace.PreservesNormParallel
      (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)) := by
  intro x y hxy
  rw [PiLp.isNormParallel_top_iff] at hxy ⊢
  obtain ⟨k, hkx, hky⟩ := hxy
  refine ⟨k, ?_, ?_⟩
  · fin_cases k
    · simp only [Fin.zero_eta] at hkx ⊢
      rw [norm_top_two_eq_zero_iff] at hkx ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff hβ (WithLp.ofLp x)).mpr hkx
    · simp only [Fin.mk_one] at hkx ⊢
      rw [norm_top_two_eq_one_iff] at hkx ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff' hβ (WithLp.ofLp x)).mpr hkx
  · fin_cases k
    · simp only [Fin.zero_eta] at hky ⊢
      rw [norm_top_two_eq_zero_iff] at hky ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff hβ (WithLp.ofLp y)).mpr hky
    · simp only [Fin.mk_one] at hky ⊢
      rw [norm_top_two_eq_one_iff] at hky ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff' hβ (WithLp.ofLp y)).mpr hky

private lemma preservesTEAPairs_hermitianTwoMatrix_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.I = (0 : 𝕜)) {β : 𝕜} (hβ : ‖β‖ < 1) :
    NormedSpace.PreservesTEAPairs
      (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)) := by
  let b : ℝ := RCLike.re β
  have hβ_eq : β = (b : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI β).symm
  have hb_lt : |b| < 1 := by
    simpa [hβ_eq, RCLike.norm_ofReal] using hβ
  intro x y hxy
  rw [PiLp.isTEAPair_top_iff] at hxy ⊢
  obtain ⟨k, hkx, hky, hk_nn⟩ := hxy
  let x₀ : ℝ := RCLike.re (x 0)
  let x₁ : ℝ := RCLike.re (x 1)
  let y₀ : ℝ := RCLike.re (y 0)
  let y₁ : ℝ := RCLike.re (y 1)
  have hx0 : x 0 = (x₀ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (x 0)).symm
  have hx1 : x 1 = (x₁ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (x 1)).symm
  have hy0 : y 0 = (y₀ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (y 0)).symm
  have hy1 : y 1 = (y₁ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (y 1)).symm
  refine ⟨k, ?_, ?_, ?_⟩
  · fin_cases k
    · simp only [Fin.zero_eta] at hkx ⊢
      rw [norm_top_two_eq_zero_iff] at hkx ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff hβ (WithLp.ofLp x)).mpr hkx
    · simp only [Fin.mk_one] at hkx ⊢
      rw [norm_top_two_eq_one_iff] at hkx ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff' hβ (WithLp.ofLp x)).mpr hkx
  · fin_cases k
    · simp only [Fin.zero_eta] at hky ⊢
      rw [norm_top_two_eq_zero_iff] at hky ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff hβ (WithLp.ofLp y)).mpr hky
    · simp only [Fin.mk_one] at hky ⊢
      rw [norm_top_two_eq_one_iff] at hky ⊢
      exact (Matrix.hermitianTwoMatrix_mulVec_norm_le_iff' hβ (WithLp.ofLp y)).mpr hky
  · fin_cases k
    · simp only [Fin.zero_eta] at hkx hky hk_nn ⊢
      rw [norm_top_two_eq_zero_iff] at hkx hky
      have hx10 : |x₁| ≤ |x₀| := by
        simpa [hx0, hx1, RCLike.norm_ofReal] using hkx
      have hy10 : |y₁| ≤ |y₀| := by
        simpa [hy0, hy1, RCLike.norm_ofReal] using hky
      have hxy0 : 0 ≤ x₀ * y₀ := by
        have hcast : star (x 0) * y 0 = ((x₀ * y₀ : ℝ) : 𝕜) := by
          rw [hx0, hy0, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
        rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hk_nn
        exact hk_nn
      have hprod : 0 ≤ (x₀ + b * x₁) * (y₀ + b * y₁) :=
        real_quad_nonneg_of_abs_le hb_lt.le hx10 hy10 hxy0
      have hval :
          star (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β) x 0) *
              PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β) y 0 =
            (((x₀ + b * x₁) * (y₀ + b * y₁) : ℝ) : 𝕜) := by
        simp only [PiLp.matrixToLin_apply, Matrix.hermitianTwoMatrix_mulVec_zero, hx0, hx1,
          hy0, hy1, hβ_eq]
        rw [← RCLike.ofReal_mul, ← RCLike.ofReal_add, ← RCLike.ofReal_mul, ← RCLike.ofReal_add,
          RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
      rw [hval, RCLike.isNonnegReal_ofReal_iff]
      exact hprod
    · simp only [Fin.mk_one] at hkx hky hk_nn ⊢
      rw [norm_top_two_eq_one_iff] at hkx hky
      have hx01 : |x₀| ≤ |x₁| := by
        simpa [hx0, hx1, RCLike.norm_ofReal] using hkx
      have hy01 : |y₀| ≤ |y₁| := by
        simpa [hy0, hy1, RCLike.norm_ofReal] using hky
      have hxy1 : 0 ≤ x₁ * y₁ := by
        have hcast : star (x 1) * y 1 = ((x₁ * y₁ : ℝ) : 𝕜) := by
          rw [hx1, hy1, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
        rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hk_nn
        exact hk_nn
      have hprod : 0 ≤ (x₁ + b * x₀) * (y₁ + b * y₀) :=
        real_quad_nonneg_of_abs_le hb_lt.le hx01 hy01 hxy1
      have hval :
          star (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β) x 1) *
              PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β) y 1 =
            (((x₁ + b * x₀) * (y₁ + b * y₀) : ℝ) : 𝕜) := by
        simp only [PiLp.matrixToLin_apply, Matrix.hermitianTwoMatrix_mulVec_one, hx0, hx1,
          hy0, hy1, hβ_eq]
        rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_add,
          ← RCLike.ofReal_mul, ← RCLike.ofReal_add, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
        congr 1
        ring
      rw [hval, RCLike.isNonnegReal_ofReal_iff]
      exact hprod

private lemma eq_zero_of_preservesTEAPairs_hermitianTwoMatrix_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.I ≠ (0 : 𝕜)) {β : 𝕜} (hβ : ‖β‖ < 1)
    (hC : NormedSpace.PreservesTEAPairs
      (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β))) :
    β = 0 := by
  have hI_sq : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I.resolve_left hI
  have him_I : RCLike.im (RCLike.I : 𝕜) = 1 :=
    (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
  have hnorm_I : ‖(RCLike.I : 𝕜)‖ = 1 := by
    have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
      calc
        ‖(RCLike.I : 𝕜)‖ ^ 2 = ‖(RCLike.I : 𝕜) * RCLike.I‖ := by rw [sq, norm_mul]
        _ = ‖(-1 : 𝕜)‖ := by rw [hI_sq]
        _ = 1 := by simp
    nlinarith [norm_nonneg (RCLike.I : 𝕜)]
  let x : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := PiLp.single ∞ 0 1
  let y : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := PiLp.single ∞ 0 1 + PiLp.single ∞ 1 1
  let z : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := PiLp.single ∞ 0 1 + PiLp.single ∞ 1 RCLike.I
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hy_norm : ‖y‖ = 1 := by
    refine norm_top_eq_of_le_of_apply_eq' zero_le_one (fun i ↦ ?_) (k := 0) (by simp [y])
    fin_cases i <;> simp [y]
  have hz_norm : ‖z‖ = 1 := by
    refine norm_top_eq_of_le_of_apply_eq' zero_le_one (fun i ↦ ?_) (k := 0) (by simp [z])
    fin_cases i <;> simp [z, hnorm_I]
  have h1_nn : RCLike.IsNonnegReal (1 : 𝕜) := ⟨1, zero_le_one, RCLike.ofReal_one.symm⟩
  have hxy_tea : NormedSpace.IsTEAPair x y :=
    (PiLp.isTEAPair_top_iff).mpr ⟨0, by simp [x, hx_norm], by simp [y, hy_norm],
      by simpa [x, y] using h1_nn⟩
  have hxz_tea : NormedSpace.IsTEAPair x z :=
    (PiLp.isTEAPair_top_iff).mpr ⟨0, by simp [x, hx_norm], by simp [z, hz_norm],
      by simpa [x, z] using h1_nn⟩
  let C := PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)
  have hCx0 : C x 0 = 1 := by simp [C, PiLp.matrixToLin_apply, x]
  have hCx1 : C x 1 = star β := by simp [C, PiLp.matrixToLin_apply, x]
  have hCx_norm : ‖C x‖ = 1 := by
    refine norm_top_eq_of_le_of_apply_eq' zero_le_one (fun i ↦ ?_) (k := 0) (by simp [hCx0])
    fin_cases i
    · simp [hCx0]
    · simp [hCx1, hβ.le]
  have hCy0 : C y 0 = 1 + β := by simp [C, PiLp.matrixToLin_apply, y]
  have hCz0 : C z 0 = 1 + β * RCLike.I := by simp [C, PiLp.matrixToLin_apply, z]
  obtain ⟨k₁, hk₁_x, _, hk₁_nn⟩ := (PiLp.isTEAPair_top_iff).mp (hC x y hxy_tea)
  have hk₁_zero : k₁ = 0 := by
    fin_cases k₁
    · rfl
    · exfalso
      change ‖C x‖ = ‖C x 1‖ at hk₁_x
      rw [hCx_norm, hCx1, norm_star] at hk₁_x
      linarith
  subst hk₁_zero
  rw [hCx0, hCy0, star_one, one_mul, RCLike.isNonnegReal_iff_re_im] at hk₁_nn
  have him_β : RCLike.im β = 0 := by
    simpa [map_add, RCLike.one_im] using hk₁_nn.2
  obtain ⟨k₂, hk₂_x, _, hk₂_nn⟩ := (PiLp.isTEAPair_top_iff).mp (hC x z hxz_tea)
  have hk₂_zero : k₂ = 0 := by
    fin_cases k₂
    · rfl
    · exfalso
      change ‖C x‖ = ‖C x 1‖ at hk₂_x
      rw [hCx_norm, hCx1, norm_star] at hk₂_x
      linarith
  subst hk₂_zero
  rw [hCx0, hCz0, star_one, one_mul, RCLike.isNonnegReal_iff_re_im] at hk₂_nn
  have hre_β : RCLike.re β = 0 := by
    have hβ_real : β = (RCLike.re β : 𝕜) := by
      have h := RCLike.re_add_im β
      rw [him_β, RCLike.ofReal_zero, zero_mul, add_zero] at h
      exact h.symm
    have h2 := hk₂_nn.2
    rw [hβ_real] at h2
    simp only [map_add, RCLike.one_im, RCLike.im_ofReal_mul, him_I, mul_one, zero_add] at h2
    exact h2
  exact RCLike.ext (by simp [hre_β]) (by simp [him_β])

private lemma rankOne_two_apply {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)}
    {u v : Fin 2 → 𝕜} (hmat : PiLp.linToMatrix ∞ T = Matrix.vecMulVec v u)
    (w : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)) :
    T w = (u 0 * w 0 + u 1 * w 1) • WithLp.toLp ∞ v := by
  ext i
  have hT : T w i = PiLp.matrixToLin ∞ (PiLp.linToMatrix ∞ T) w i := by
    rw [PiLp.matrixToLin_linToMatrix]
  rw [hT, hmat, PiLp.matrixToLin_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.vecMulVec_apply]
  ring

private lemma preservesTEAPairs_rankOne_real_two {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.I = (0 : 𝕜))
    {T : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)}
    {u v : Fin 2 → 𝕜} (hu_eq : ‖u 0‖ = ‖u 1‖)
    (hmat : PiLp.linToMatrix ∞ T = Matrix.vecMulVec v u) :
    NormedSpace.PreservesTEAPairs T := by
  let a₀ : ℝ := RCLike.re (u 0)
  let a₁ : ℝ := RCLike.re (u 1)
  have hu0 : u 0 = (a₀ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (u 0)).symm
  have hu1 : u 1 = (a₁ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (u 1)).symm
  have ha_eq : |a₀| = |a₁| := by
    simpa [hu0, hu1, RCLike.norm_ofReal] using hu_eq
  intro x y hxy
  rw [PiLp.isTEAPair_top_iff] at hxy
  obtain ⟨k, hkx, hky, hk_nn⟩ := hxy
  let x₀ : ℝ := RCLike.re (x 0)
  let x₁ : ℝ := RCLike.re (x 1)
  let y₀ : ℝ := RCLike.re (y 0)
  let y₁ : ℝ := RCLike.re (y 1)
  have hx0 : x 0 = (x₀ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (x 0)).symm
  have hx1 : x 1 = (x₁ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (x 1)).symm
  have hy0 : y 0 = (y₀ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (y 0)).symm
  have hy1 : y 1 = (y₁ : 𝕜) := (ofReal_re_eq_of_I_eq_zero hI (y 1)).symm
  have hsum_nonneg : 0 ≤ (x₀ + x₁) * (y₀ + y₁) := by
    fin_cases k
    · simp only [Fin.zero_eta] at hkx hky hk_nn
      rw [norm_top_two_eq_zero_iff] at hkx hky
      have hx10 : |x₁| ≤ |x₀| := by simpa [hx0, hx1, RCLike.norm_ofReal] using hkx
      have hy10 : |y₁| ≤ |y₀| := by simpa [hy0, hy1, RCLike.norm_ofReal] using hky
      have hxy0 : 0 ≤ x₀ * y₀ := by
        have hcast : star (x 0) * y 0 = ((x₀ * y₀ : ℝ) : 𝕜) := by
          rw [hx0, hy0, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
        rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hk_nn
        exact hk_nn
      simpa using real_quad_nonneg_of_abs_le (b := 1) (by norm_num) hx10 hy10 hxy0
    · simp only [Fin.mk_one] at hkx hky hk_nn
      rw [norm_top_two_eq_one_iff] at hkx hky
      have hx01 : |x₀| ≤ |x₁| := by simpa [hx0, hx1, RCLike.norm_ofReal] using hkx
      have hy01 : |y₀| ≤ |y₁| := by simpa [hy0, hy1, RCLike.norm_ofReal] using hky
      have hxy1 : 0 ≤ x₁ * y₁ := by
        have hcast : star (x 1) * y 1 = ((x₁ * y₁ : ℝ) : 𝕜) := by
          rw [hx1, hy1, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
        rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hk_nn
        exact hk_nn
      have h := real_quad_nonneg_of_abs_le (b := 1) (by norm_num) hx01 hy01 hxy1
      linarith
  have hsub_nonneg : 0 ≤ (x₀ - x₁) * (y₀ - y₁) := by
    fin_cases k
    · simp only [Fin.zero_eta] at hkx hky hk_nn
      rw [norm_top_two_eq_zero_iff] at hkx hky
      have hx10 : |x₁| ≤ |x₀| := by simpa [hx0, hx1, RCLike.norm_ofReal] using hkx
      have hy10 : |y₁| ≤ |y₀| := by simpa [hy0, hy1, RCLike.norm_ofReal] using hky
      have hxy0 : 0 ≤ x₀ * y₀ := by
        have hcast : star (x 0) * y 0 = ((x₀ * y₀ : ℝ) : 𝕜) := by
          rw [hx0, hy0, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
        rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hk_nn
        exact hk_nn
      have h := real_quad_nonneg_of_abs_le (b := -1) (by norm_num) hx10 hy10 hxy0
      linarith
    · simp only [Fin.mk_one] at hkx hky hk_nn
      rw [norm_top_two_eq_one_iff] at hkx hky
      have hx01 : |x₀| ≤ |x₁| := by simpa [hx0, hx1, RCLike.norm_ofReal] using hkx
      have hy01 : |y₀| ≤ |y₁| := by simpa [hy0, hy1, RCLike.norm_ofReal] using hky
      have hxy1 : 0 ≤ x₁ * y₁ := by
        have hcast : star (x 1) * y 1 = ((x₁ * y₁ : ℝ) : 𝕜) := by
          rw [hx1, hy1, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
        rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hk_nn
        exact hk_nn
      have h := real_quad_nonneg_of_abs_le (b := -1) (by norm_num) hx01 hy01 hxy1
      linarith
  have hcoeff : ∃ c₁ c₂ : ℝ, 0 ≤ c₁ * c₂ ∧
      u 0 * x 0 + u 1 * x 1 = (c₁ : 𝕜) ∧ u 0 * y 0 + u 1 * y 1 = (c₂ : 𝕜) := by
    rcases abs_eq_abs.mp ha_eq with ha1 | ha1
    · refine ⟨a₀ * (x₀ + x₁), a₀ * (y₀ + y₁), ?_, ?_, ?_⟩
      · have : (a₀ * (x₀ + x₁)) * (a₀ * (y₀ + y₁)) = a₀ ^ 2 * ((x₀ + x₁) * (y₀ + y₁)) := by ring
        rw [this]
        exact mul_nonneg (sq_nonneg a₀) hsum_nonneg
      · rw [hu0, hu1, hx0, hx1, ← ha1]
        push_cast; ring
      · rw [hu0, hu1, hy0, hy1, ← ha1]
        push_cast; ring
    · refine ⟨a₀ * (x₀ - x₁), a₀ * (y₀ - y₁), ?_, ?_, ?_⟩
      · have : (a₀ * (x₀ - x₁)) * (a₀ * (y₀ - y₁)) = a₀ ^ 2 * ((x₀ - x₁) * (y₀ - y₁)) := by ring
        rw [this]
        exact mul_nonneg (sq_nonneg a₀) hsub_nonneg
      · rw [hu0, hu1, hx0, hx1, show a₁ = -a₀ by linarith]
        push_cast; ring
      · rw [hu0, hu1, hy0, hy1, show a₁ = -a₀ by linarith]
        push_cast; ring
  obtain ⟨c₁, c₂, hc_nn, hcx, hcy⟩ := hcoeff
  rw [NormedSpace.isTEAPair_iff, rankOne_two_apply hmat x, rankOne_two_apply hmat y,
    hcx, hcy, ← add_smul, ← RCLike.ofReal_add, norm_smul, norm_smul, norm_smul,
    RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal, ← add_mul]
  congr 1
  rcases le_total 0 c₁ with hc₁ | hc₁
  · rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
    · simp
    · have hc₂ : 0 ≤ c₂ := nonneg_of_mul_nonneg_right hc_nn hc₁_pos
      rw [abs_of_nonneg (add_nonneg hc₁ hc₂), abs_of_nonneg hc₁, abs_of_nonneg hc₂]
  · rcases lt_or_eq_of_le hc₁ with hc₁_neg | rfl
    · have hc₂ : c₂ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        nlinarith
      rw [abs_of_nonpos (add_nonpos hc₁ hc₂), abs_of_nonpos hc₁, abs_of_nonpos hc₂, neg_add]
    · simp

private lemma rankOne_two_norm_eq_of_preservesTEAPairs {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)}
    (hT : NormedSpace.PreservesTEAPairs T)
    {u v : Fin 2 → 𝕜} (hv : v ≠ 0)
    (hmat : PiLp.linToMatrix ∞ T = Matrix.vecMulVec v u) :
    ‖u 0‖ = ‖u 1‖ := by
  let y₁ : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := PiLp.single ∞ 0 1 + PiLp.single ∞ 1 1
  let y₂ : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) := PiLp.single ∞ 0 1 - PiLp.single ∞ 1 1
  have hy₁_norm : ‖y₁‖ = 1 := by
    refine norm_top_eq_of_le_of_apply_eq' zero_le_one (fun i ↦ ?_) (k := 0) (by simp [y₁])
    fin_cases i <;> simp [y₁]
  have hy₂_norm : ‖y₂‖ = 1 := by
    refine norm_top_eq_of_le_of_apply_eq' zero_le_one (fun i ↦ ?_) (k := 0) (by simp [y₂])
    fin_cases i <;> simp [y₂]
  have h1_nn : RCLike.IsNonnegReal (1 : 𝕜) := ⟨1, zero_le_one, RCLike.ofReal_one.symm⟩
  have h12_tea : NormedSpace.IsTEAPair y₁ y₂ :=
    (PiLp.isTEAPair_top_iff).mpr ⟨0, by simp [y₁, hy₁_norm], by simp [y₂, hy₂_norm],
      by simpa [y₁, y₂] using h1_nn⟩
  have h12'_tea : NormedSpace.IsTEAPair y₁ (-y₂) :=
    (PiLp.isTEAPair_top_iff).mpr ⟨1, by simp [y₁, hy₁_norm],
      by rw [norm_neg]; simp [y₂, hy₂_norm], by simpa [y₁, y₂] using h1_nn⟩
  have hv_lp : (WithLp.toLp ∞ v : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)) ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrFun (congrArg WithLp.ofLp h0) i
  have hv_pos : 0 < ‖(WithLp.toLp ∞ v : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜))‖ := norm_pos_iff.mpr hv_lp
  have hTy₁ : T y₁ = (u 0 + u 1) • WithLp.toLp ∞ v := by
    rw [rankOne_two_apply hmat y₁]
    simp [y₁]
  have hTy₂ : T y₂ = (u 0 - u 1) • WithLp.toLp ∞ v := by
    rw [rankOne_two_apply hmat y₂]
    simp [y₂, sub_eq_add_neg]
  have hnn₁ : RCLike.IsNonnegReal (star (u 0 + u 1) * (u 0 - u 1)) := by
    have htea := hT y₁ y₂ h12_tea
    rw [NormedSpace.isTEAPair_iff, hTy₁, hTy₂, ← add_smul, norm_smul, norm_smul, norm_smul,
      ← add_mul] at htea
    exact RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp (mul_right_cancel₀ hv_pos.ne' htea)
  have hnn₂ : RCLike.IsNonnegReal (star (u 0 + u 1) * (-(u 0 - u 1))) := by
    have htea := hT y₁ (-y₂) h12'_tea
    rw [NormedSpace.isTEAPair_iff, map_neg, hTy₁, hTy₂, ← neg_smul, ← add_smul, norm_smul,
      norm_smul, norm_smul, ← add_mul] at htea
    exact RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp (mul_right_cancel₀ hv_pos.ne' htea)
  obtain ⟨r, hr, hr_eq⟩ := RCLike.isNonnegReal_iff.mp hnn₁
  obtain ⟨s, hs, hs_eq⟩ := RCLike.isNonnegReal_iff.mp hnn₂
  have hrs : ((r + s : ℝ) : 𝕜) = 0 := by
    rw [RCLike.ofReal_add, ← hr_eq, ← hs_eq, mul_neg, add_neg_cancel]
  have hr0 : r = 0 := by
    have : r + s = 0 := RCLike.ofReal_injective (hrs.trans RCLike.ofReal_zero.symm)
    linarith
  have hprod0 : star (u 0 + u 1) * (u 0 - u 1) = 0 := by
    rw [hr_eq, hr0, RCLike.ofReal_zero]
  rcases mul_eq_zero.mp hprod0 with hsum | hsub
  · have hsum0 : u 0 + u 1 = 0 := star_eq_zero.mp hsum
    have hu1_eq : u 1 = -u 0 := eq_neg_of_add_eq_zero_right hsum0
    rw [hu1_eq, norm_neg]
  · rw [sub_eq_zero.mp hsub]

private lemma hermitian_two_solve_T {𝕜 : Type*} [RCLike 𝕜]
    {T U : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)}
    {r : ℝ} (hr : 0 < r) {β' : 𝕜} (hβ' : ‖β'‖ < 1)
    (hrel : ∀ y : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜),
      U y = ((r : ℝ) : 𝕜) • PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix (star β')) (T y)) :
    ∃ (γ : ℝ) (β : 𝕜),
      0 < γ ∧ ‖β‖ < 1 ∧
      T = ((γ : ℝ) : 𝕜) •
        (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)).comp U := by
  let α : 𝕜 := star β'
  have hα : ‖α‖ < 1 := by simpa [α] using hβ'
  let denom : ℝ := 1 - ‖α‖ ^ 2
  have hdenom : 0 < denom := by dsimp [denom]; nlinarith [norm_nonneg α]
  let γ : ℝ := r⁻¹ * denom⁻¹
  have hγ : 0 < γ := mul_pos (inv_pos.mpr hr) (inv_pos.mpr hdenom)
  let β : 𝕜 := -α
  have hβ : ‖β‖ < 1 := by simpa [β] using hα
  refine ⟨γ, β, hγ, hβ, ?_⟩
  ext y i
  have hinv := Matrix.hermitianTwoMatrix_inv_smul_neg_mul hα
  have hlin_inv :
      PiLp.matrixToLin ∞
          (((denom⁻¹ : ℝ) • Matrix.hermitianTwoMatrix β) * Matrix.hermitianTwoMatrix α) (T y) =
        T y := by
    rw [hinv, PiLp.matrixToLin_one, LinearMap.id_apply]
  have hstep1 :
      PiLp.matrixToLin ∞ ((denom⁻¹ : ℝ) • Matrix.hermitianTwoMatrix β) (U y) =
        ((r : ℝ) : 𝕜) • T y := by
    rw [hrel y, map_smul, ← LinearMap.comp_apply, ← PiLp.matrixToLin_mul, hlin_inv]
  have hstep2 :
      (((denom⁻¹ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)) (U y) =
        ((r : ℝ) : 𝕜) • T y := by
    have hsmul_mat :
        ((denom⁻¹ : ℝ) • Matrix.hermitianTwoMatrix β : Matrix (Fin 2) (Fin 2) 𝕜) =
          ((denom⁻¹ : ℝ) : 𝕜) • Matrix.hermitianTwoMatrix β := by
      ext p q
      simp [RCLike.real_smul_eq_coe_mul]
    rw [hsmul_mat, PiLp.matrixToLin_smul] at hstep1
    exact hstep1
  calc
    T y i = (((r⁻¹ : ℝ) : 𝕜) • (((r : ℝ) : 𝕜) • T y)) i := by
      rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr.ne', RCLike.ofReal_one, one_smul]
    _ = (((r⁻¹ : ℝ) : 𝕜) •
          (((denom⁻¹ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)) (U y)) i := by
      rw [hstep2]
    _ = (((γ : ℝ) : 𝕜) •
          (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)).comp U) y i := by
      simp [γ, RCLike.ofReal_mul, smul_smul]

private lemma classify_bijective_preservesNormParallel_top {n : ℕ} (hn : 2 ≤ n)
    {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T) (hbij : Function.Bijective T) :
    ∃ (γ : ℝ) (Q : Matrix (Fin n) (Fin n) 𝕜),
      0 < γ ∧ Matrix.IsGeneralizedPermutation Q ∧
      (T = ((γ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ Q ∨
        ∃ (hn2 : n = 2) (β : 𝕜), ‖β‖ < 1 ∧
          T = ((γ : ℝ) : 𝕜) •
            (PiLp.matrixToLin ∞
              (Matrix.reindex (finCongr hn2).symm (finCongr hn2).symm
                (Matrix.hermitianTwoMatrix β))).comp
              (PiLp.matrixToLin ∞ Q)) := by
  have _ : NeZero n := ⟨by omega⟩
  let eT : PiLp ∞ (fun _ : Fin n ↦ 𝕜) ≃ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
    LinearEquiv.ofBijective T hbij
  let x : Fin n → PiLp ∞ (fun _ : Fin n ↦ 𝕜) := fun j ↦ eT.symm (PiLp.single ∞ j 1)
  have hx_not_par : ∀ i j : Fin n, i ≠ j → ¬ NormedSpace.IsNormParallel 𝕜 (x i) (x j) := by
    intro i j hij hpar
    have hTpar := hT (x i) (x j) hpar
    have hTi : T (x i) = PiLp.single ∞ i 1 := eT.apply_symm_apply _
    have hTj : T (x j) = PiLp.single ∞ j 1 := eT.apply_symm_apply _
    rw [hTi, hTj, PiLp.isNormParallel_top_iff] at hTpar
    obtain ⟨k, hki, hkj⟩ := hTpar
    have hk_eq_i : k = i := by
      by_contra hki'
      simp [hki'] at hki
    have hk_eq_j : k = j := by
      by_contra hkj'
      simp [hkj'] at hkj
    exact hij (hk_eq_i.symm.trans hk_eq_j)
  have hex_max : ∀ j : Fin n, ∃ k : Fin n, ‖x j‖ = ‖x j k‖ := fun j ↦ exists_norm_top_eq'' (x j)
  choose f hf using hex_max
  have hf_inj : Function.Injective f := by
    intro i j hfig
    by_contra hij
    exact hx_not_par i j hij
      ((PiLp.isNormParallel_top_iff).mpr ⟨f i, hf i, hfig ▸ hf j⟩)
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hσ_max : ∀ j : Fin n, ‖x j‖ = ‖x j (σ j)‖ := fun j ↦ hf j
  have hσ_strict : ∀ j k : Fin n, k ≠ σ j → ‖x j k‖ < ‖x j (σ j)‖ := by
    intro j k hk
    refine lt_of_le_of_ne (hσ_max j ▸ norm_top_apply_le'' (x j) k) fun heq ↦ ?_
    obtain ⟨i, rfl⟩ := hf_surj k
    have hij : i ≠ j := fun h ↦ hk (congrArg σ h)
    exact hx_not_par i j hij
      ((PiLp.isNormParallel_top_iff).mpr ⟨f i, hf i, (hσ_max j).trans heq.symm⟩)
  have hex_w : ∀ i : Fin n, ∃ μ : 𝕜, ‖μ‖ = 1 ∧ μ * x i (σ i) = (‖x i (σ i)‖ : 𝕜) :=
    fun i ↦ RCLike.exists_unimodular_mul_eq_norm (x i (σ i))
  choose w hw_norm hw_mul using hex_w
  let U : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i k ↦ if σ i = k then w i else 0
  have hU : Matrix.IsGeneralizedPermutation U := by
    refine ⟨σ⁻¹, w, hw_norm, fun i k ↦ ?_⟩
    simp only [U, Matrix.of_apply, Equiv.Perm.inv_def]
    by_cases h : σ i = k
    · have h' : σ.symm k = i := by rw [← h, σ.symm_apply_apply]
      rw [ite_eq_left_iff.mpr (fun h1 ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h1 ↦ (h1 h').elim)]
    · have h' : σ.symm k ≠ i := fun h1 ↦ h (by rw [← h1, σ.apply_symm_apply])
      rw [ite_eq_right_iff.mpr (fun h1 ↦ (h h1).elim),
        ite_eq_right_iff.mpr (fun h1 ↦ (h' h1).elim)]
  have hU_mulVec : ∀ (z : Fin n → 𝕜) (i : Fin n), (U *ᵥ z) i = w i * z (σ i) := by
    intro z i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ i)]
    · simp [U]
    · intro k _ hk
      simp [U, hk.symm]
    · intro h
      exact (h (Finset.mem_univ (σ i))).elim
  let L : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
    (PiLp.matrixToLin ∞ U).comp eT.symm.toLinearMap
  let A : Matrix (Fin n) (Fin n) 𝕜 := (PiLp.linToMatrix ∞ L)ᵀ
  have hA_apply : ∀ j i : Fin n, A j i = w i * x j (σ i) := by
    intro j i
    change L (PiLp.single ∞ j 1) i = w i * x j (σ i)
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, PiLp.matrixToLin_apply, hU_mulVec, x]
  have hA_diag : ∀ j : Fin n, A j j = (‖x j (σ j)‖ : 𝕜) := fun j ↦ by
    rw [hA_apply, hw_mul j]
  have hA_diag_pos : ∀ j : Fin n, 0 < ‖x j (σ j)‖ := by
    intro j
    rw [← hσ_max j, norm_pos_iff]
    intro h0
    have hsingle : (PiLp.single ∞ j (1 : 𝕜) : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) = 0 := by
      have := congrArg eT h0
      simp [x] at this
    exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa using congrFun (congrArg WithLp.ofLp hsingle) j)
  have hdom :
      (∀ j i : Fin n, j ≠ i → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A j i‖ < r) ∨
      (∀ j i : Fin n, j ≠ i → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A i j‖ < r) := by
    left
    intro j i hji
    refine ⟨‖x j (σ j)‖, hA_diag j, ?_⟩
    rw [hA_apply, norm_mul, hw_norm i, one_mul]
    exact hσ_strict j (σ i) (σ.injective.ne hji.symm)
  have hpres : ∀ (z : Fin n → 𝕜) (r : Fin n),
      (∀ s : Fin n, s ≠ r → ‖z s‖ < ‖z r‖) →
        ∀ s : Fin n, s ≠ r → ‖(Aᵀ *ᵥ z) s‖ ≤ ‖(Aᵀ *ᵥ z) r‖ := by
    intro z r hzr s hsr
    let zlp : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := WithLp.toLp ∞ z
    have hLz : L zlp = WithLp.toLp ∞ (Aᵀ *ᵥ z) := by
      have hmat : PiLp.linToMatrix ∞ L = Aᵀ := by
        dsimp [A]
        rw [Matrix.transpose_transpose]
      rw [← PiLp.matrixToLin_linToMatrix ∞ L, hmat]
      rfl
    obtain ⟨s₀, hs₀⟩ := exists_norm_top_eq'' (L zlp)
    let ys₀ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := L (PiLp.single ∞ s₀ 1)
    have hys₀_apply : ∀ i : Fin n, ys₀ i = w i * x s₀ (σ i) := by
      intro i
      dsimp [ys₀]
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, PiLp.matrixToLin_apply,
        hU_mulVec, x]
    have hys₀_norm : ‖ys₀‖ = ‖ys₀ s₀‖ := by
      refine norm_top_eq_of_le_of_apply_eq' (norm_nonneg _) (fun i ↦ ?_) (k := s₀) rfl
      rw [hys₀_apply i, hys₀_apply s₀, norm_mul, norm_mul, hw_norm i, hw_norm s₀, one_mul, one_mul]
      by_cases his : i = s₀
      · subst his; exact le_rfl
      · exact (hσ_strict s₀ (σ i) (σ.injective.ne his)).le
    have hLz_par : NormedSpace.IsNormParallel 𝕜 (L zlp) ys₀ :=
      (PiLp.isNormParallel_top_iff).mpr ⟨s₀, hs₀, hys₀_norm⟩
    have hU_unit : IsUnit U := (Matrix.IsGeneralizedPermutation.isMonomial hU).isUnit
    let eU : PiLp ∞ (fun _ : Fin n ↦ 𝕜) ≃ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
      LinearEquiv.ofBijective (PiLp.matrixToLin ∞ U)
        ((PiLp.bijective_matrixToLin_iff_isUnit ∞ U).mpr hU_unit)
    have hL_symm : ∀ w' : PiLp ∞ (fun _ : Fin n ↦ 𝕜), L (eT (eU.symm w')) = w' := by
      intro w'
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, eT.symm_apply_apply]
      exact eU.apply_symm_apply w'
    have hU_symm_par :
        NormedSpace.IsNormParallel 𝕜 (eU.symm (L zlp)) (eU.symm ys₀) := by
      have hU_both :=
        NormedSpace.preservesNormParallelBothWays_iff.mp
          (NormedSpace.PreservesTEAPairsBothWays.preservesNormParallelBothWays
            (PiLp.preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation ∞ hU))
      rw [← hU_both]
      simpa [eU] using hLz_par
    have hLinv_par :
        NormedSpace.IsNormParallel 𝕜 (eT (eU.symm (L zlp))) (eT (eU.symm ys₀)) :=
      hT _ _ hU_symm_par
    have hleft_eq : eT (eU.symm (L zlp)) = zlp := by
      apply eT.symm.injective
      apply eU.injective
      have h1 := hL_symm (L zlp)
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      exact h1
    have hright_eq : eT (eU.symm ys₀) = PiLp.single ∞ s₀ 1 := by
      apply eT.symm.injective
      apply eU.injective
      have h1 := hL_symm ys₀
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      exact h1
    rw [hleft_eq, hright_eq, PiLp.isNormParallel_top_iff] at hLinv_par
    obtain ⟨k, hkz, hky⟩ := hLinv_par
    have hks₀ : k = s₀ := by
      by_contra hks₀'
      simp [hks₀'] at hky
    subst hks₀
    have hrs₀ : r = k := by
      by_contra hrs₀'
      have hlt : ‖z k‖ < ‖z r‖ := hzr k (Ne.symm hrs₀')
      have hle : ‖z r‖ ≤ ‖zlp‖ := norm_top_apply_le'' zlp r
      change ‖zlp‖ = ‖z k‖ at hkz
      linarith
    rw [hrs₀] at hsr ⊢
    have hs_le : ‖(L zlp) s‖ ≤ ‖(L zlp) k‖ := by
      rw [← hs₀]
      exact norm_top_apply_le'' (L zlp) s
    simpa [hLz] using hs_le
  rcases (Matrix.strictlyDiagDom_preserves_unique_max_iff A hdom).mp hpres with
    ⟨hn2, hAherm, r₀, hA00, hA11, hA01_lt⟩ | hAscal
  · have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg _) hA01_lt
    subst hn2
    let β' : 𝕜 := ((r₀⁻¹ : ℝ) : 𝕜) * A 0 1
    have hβ' : ‖β'‖ < 1 := by
      dsimp [β']
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr₀_pos)]
      calc
        r₀⁻¹ * ‖A 0 1‖ < r₀⁻¹ * r₀ := mul_lt_mul_of_pos_left hA01_lt (inv_pos.mpr hr₀_pos)
        _ = 1 := inv_mul_cancel₀ hr₀_pos.ne'
    have hA_eq : A = ((r₀ : ℝ) : 𝕜) • Matrix.hermitianTwoMatrix β' := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [RCLike.algebraMap_eq_ofReal] using hA00
      · simp only [Matrix.smul_apply, Matrix.hermitianTwoMatrix_apply, smul_eq_mul]
        dsimp [β']
        rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr₀_pos.ne', RCLike.ofReal_one,
          one_mul]
      · have h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = star (A 0 1) := by
          have := congrFun (congrFun hAherm 1) 0
          simpa [Matrix.conjTranspose_apply] using this
        rw [h10]
        simp only [Matrix.smul_apply, Matrix.hermitianTwoMatrix_apply, smul_eq_mul]
        dsimp [β']
        rw [map_mul, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ hr₀_pos.ne', RCLike.ofReal_one, one_mul]
      · simpa [RCLike.algebraMap_eq_ofReal] using hA11
    have hAT_eq : Aᵀ = ((r₀ : ℝ) : 𝕜) • Matrix.hermitianTwoMatrix (star β') := by
      rw [hA_eq, Matrix.transpose_smul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hrel : ∀ y : PiLp ∞ (fun _ : Fin 2 ↦ 𝕜),
        PiLp.matrixToLin ∞ U y =
          ((r₀ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix (star β')) (T y) := by
      intro y
      have hL_eq :
          L = ((r₀ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix (star β')) := by
        have hmat : PiLp.linToMatrix ∞ L = Aᵀ := by
          dsimp [A]
          rw [Matrix.transpose_transpose]
        rw [← PiLp.matrixToLin_linToMatrix ∞ L, hmat, hAT_eq, PiLp.matrixToLin_smul]
      have hTy : L (T y) = PiLp.matrixToLin ∞ U y := by
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
        change PiLp.matrixToLin ∞ U (eT.symm (eT y)) = PiLp.matrixToLin ∞ U y
        rw [eT.symm_apply_apply]
      rw [← hTy, hL_eq, LinearMap.smul_apply]
    obtain ⟨γ, β, hγ, hβ, hTeq⟩ := hermitian_two_solve_T hr₀_pos hβ' hrel
    refine ⟨γ, U, hγ, hU, Or.inr ⟨rfl, β, hβ, ?_⟩⟩
    have hreidx :
        Matrix.reindex (finCongr rfl).symm (finCongr rfl).symm
            (Matrix.hermitianTwoMatrix β) =
          Matrix.hermitianTwoMatrix β := by
      ext i j
      rfl
    rw [hreidx]
    exact hTeq
  · let i0 : Fin n := ⟨0, by omega⟩
    let r₀ : ℝ := ‖x i0 (σ i0)‖
    have hr₀_pos : 0 < r₀ := hA_diag_pos i0
    have hA_eq : A = ((r₀ : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
      rw [hAscal, hA_diag i0]
    have hL_eq : L = ((r₀ : ℝ) : 𝕜) • LinearMap.id := by
      have hmat : PiLp.linToMatrix ∞ L = Aᵀ := by
        dsimp [A]
        rw [Matrix.transpose_transpose]
      rw [← PiLp.matrixToLin_linToMatrix ∞ L, hmat, hA_eq, Matrix.transpose_smul,
        Matrix.transpose_one, PiLp.matrixToLin_smul, PiLp.matrixToLin_one]
    refine ⟨r₀⁻¹, U, inv_pos.mpr hr₀_pos, hU, Or.inl ?_⟩
    ext y i
    have hTy : L (T y) = PiLp.matrixToLin ∞ U y := by
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
      change PiLp.matrixToLin ∞ U (eT.symm (eT y)) = PiLp.matrixToLin ∞ U y
      rw [eT.symm_apply_apply]
    rw [hL_eq, LinearMap.smul_apply, LinearMap.id_apply] at hTy
    have hleft' :
        (((r₀⁻¹ : ℝ) : 𝕜) • (((r₀ : ℝ) : 𝕜) • T y)) i =
          (((r₀⁻¹ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ U y) i :=
      congrFun (congrArg WithLp.ofLp (congrArg (((r₀⁻¹ : ℝ) : 𝕜) • ·) hTy)) i
    rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr₀_pos.ne', RCLike.ofReal_one,
      one_smul] at hleft'
    exact hleft'

private lemma classify_one_dim_top {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp ∞ (fun _ : Fin 1 ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin 1 ↦ 𝕜)) :
    ∃ (γ : ℝ) (Q : Matrix (Fin 1) (Fin 1) 𝕜),
      0 ≤ γ ∧ Matrix.IsGeneralizedPermutation Q ∧
      T = ((γ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ Q := by
  let a : 𝕜 := T (PiLp.single ∞ 0 1) 0
  obtain ⟨μ, hμ, hμa⟩ := RCLike.exists_unimodular_mul_eq_norm a
  have hstar_mul : star μ * μ = 1 := by
    rw [RCLike.star_def, RCLike.conj_mul, hμ, RCLike.ofReal_one, one_pow]
  have ha_eq : a = ((‖a‖ : ℝ) : 𝕜) * star μ := by
    calc
      a = (star μ * μ) * a := by rw [hstar_mul, one_mul]
      _ = star μ * (μ * a) := by ring
      _ = star μ * ((‖a‖ : ℝ) : 𝕜) := by rw [hμa]
      _ = ((‖a‖ : ℝ) : 𝕜) * star μ := by ring
  let Q : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ star μ
  have hQ : Matrix.IsGeneralizedPermutation Q := by
    refine ⟨1, fun _ ↦ star μ, fun _ ↦ by rw [norm_star, hμ], fun i j ↦ ?_⟩
    fin_cases i; fin_cases j
    simp [Q]
  refine ⟨‖a‖, Q, norm_nonneg a, hQ, ?_⟩
  ext x i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hx : x = x 0 • PiLp.single ∞ 0 1 := by
    ext k
    rw [Fin.eq_zero k]
    simp
  have hQ00 : Q default default = star μ := rfl
  calc
    T x 0 = T (x 0 • PiLp.single ∞ 0 1) 0 := by rw [← hx]
    _ = x 0 * a := by rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    _ = (((‖a‖ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ Q) x 0 := by
      rw [LinearMap.smul_apply, PiLp.smul_apply, PiLp.matrixToLin_apply, Matrix.mulVec,
        dotProduct, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
      conv_lhs => rw [ha_eq]
      change x 0 * (((‖a‖ : ℝ) : 𝕜) * star μ) = ((‖a‖ : ℝ) : 𝕜) * (Q default default * x 0)
      rw [hQ00]
      ring

end Helpers

/-! ### Theorem 1.2: Classification of Finite-Dimensional `ℓ_∞` Preservers -/

section Classification

/-- **Theorem 1.2(a)**: a linear map
`T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)` preserves norm-parallel pairs
if and only if there exist `γ ≥ 0` and a generalized permutation matrix `Q` such that:
- **(a.1)** `T = γ • Q`, or
- **(a.2)** `n = 2` and `T = γ • C ∘ Q` where `C = [[1, β], [conj β, 1]]` with `‖β‖ < 1`, or
- **(a.3)** `T = v uᵀ` has rank one (`u ≠ 0` and `v ≠ 0`). -/
theorem preservesNormParallel_top_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesNormParallel T ↔
      ∃ (γ : ℝ) (Q : Matrix (Fin n) (Fin n) 𝕜),
        0 ≤ γ ∧ Matrix.IsGeneralizedPermutation Q ∧
        (T = ((γ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ Q ∨
          (∃ (hn2 : n = 2) (β : 𝕜), ‖β‖ < 1 ∧
            T = ((γ : ℝ) : 𝕜) •
              (PiLp.matrixToLin ∞
                (Matrix.reindex (finCongr hn2).symm (finCongr hn2).symm
                  (Matrix.hermitianTwoMatrix β))).comp
                (PiLp.matrixToLin ∞ Q)) ∨
          (∃ u v : Fin n → 𝕜, u ≠ 0 ∧ v ≠ 0 ∧
            PiLp.linToMatrix ∞ T = Matrix.vecMulVec v u)) := by
  constructor
  · intro hT
    rcases lt_trichotomy n 1 with hn0 | rfl | hn2
    · have hn_eq : n = 0 := by omega
      subst hn_eq
      refine ⟨0, 1, le_rfl, Matrix.IsGeneralizedPermutation.one, Or.inl ?_⟩
      ext x i
      exact Fin.elim0 i
    · obtain ⟨γ, Q, hγ, hQ, hTeq⟩ := classify_one_dim_top T
      exact ⟨γ, Q, hγ, hQ, Or.inl hTeq⟩
    · by_cases hrank : Module.finrank 𝕜 (LinearMap.range T) ≤ 1
      · by_cases hT0 : T = 0
        · refine ⟨0, 1, le_rfl, Matrix.IsGeneralizedPermutation.one, Or.inl ?_⟩
          simp [hT0]
        · obtain ⟨u, v, hmat⟩ :=
            (PiLp.exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one ∞ T).mpr hrank
          have hmat_ne : PiLp.linToMatrix ∞ T ≠ 0 := by
            intro h0
            apply hT0
            rw [← PiLp.matrixToLin_linToMatrix ∞ T, h0]
            ext x i
            simp
          have hu : u ≠ 0 := by
            intro hu0
            apply hmat_ne
            rw [hmat, hu0]
            ext i j
            simp [Matrix.vecMulVec_apply]
          have hv : v ≠ 0 := by
            intro hv0
            apply hmat_ne
            rw [hmat, hv0]
            ext i j
            simp [Matrix.vecMulVec_apply]
          exact ⟨0, 1, le_rfl, Matrix.IsGeneralizedPermutation.one,
            Or.inr (Or.inr ⟨u, v, hu, hv, hmat⟩)⟩
      · push Not at hrank
        have hbij : Function.Bijective T :=
          PiLp.bijective_of_preservesNormParallel_top_of_one_lt_finrank hT hrank
        obtain ⟨γ, Q, hγ, hQ, hform⟩ :=
          classify_bijective_preservesNormParallel_top (by omega) hT hbij
        refine ⟨γ, Q, hγ.le, hQ, ?_⟩
        rcases hform with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
  · rintro ⟨γ, Q, hγ, hQ, hform⟩
    have hQ_tea : NormedSpace.PreservesTEAPairs (PiLp.matrixToLin ∞ Q) := fun x y hxy ↦
      (NormedSpace.preservesTEAPairsBothWays_iff.mp
        (PiLp.preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation ∞ hQ) x y).mpr hxy
    have hQ_par : NormedSpace.PreservesNormParallel (PiLp.matrixToLin ∞ Q) :=
      hQ_tea.preservesNormParallel
    rcases hform with rfl | ⟨hn2, β, hβ, rfl⟩ | ⟨u, v, -, -, hmat⟩
    · exact preservesNormParallel_smul_nonneg hγ hQ_par
    · subst hn2
      have hreidx :
          Matrix.reindex (finCongr rfl).symm (finCongr rfl).symm
              (Matrix.hermitianTwoMatrix β) =
            Matrix.hermitianTwoMatrix β := by
        ext i j
        rfl
      rw [hreidx]
      exact preservesNormParallel_smul_nonneg hγ
        ((preservesNormParallel_hermitianTwoMatrix hβ).comp hQ_par)
    · have hrank : Module.finrank 𝕜 (LinearMap.range T) ≤ 1 :=
        (PiLp.exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one ∞ T).mp ⟨u, v, hmat⟩
      exact NormedSpace.preservesNormParallel_of_finrank_range_le_one hrank

/-- **Theorem 1.2(b)**: a linear map
`T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)` preserves TEA pairs if and
only if there exist `γ ≥ 0` and a generalized permutation matrix `Q` such that:
- **(b.1)** `T = γ • Q`, or
- **(b.2)** `𝕜` is real (`RCLike.I = 0`), `n = 2`, and `T = γ • C ∘ Q` where
  `C = [[1, β], [conj β, 1]]` with `‖β‖ < 1`, or
- **(b.3)** `𝕜` is real (`RCLike.I = 0`), `n = 2`, and `T = v uᵀ` with `u ≠ 0`, `v ≠ 0`, and
  `‖u 0‖ = ‖u 1‖`. -/
theorem preservesTEAPairs_top_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesTEAPairs T ↔
      ∃ (γ : ℝ) (Q : Matrix (Fin n) (Fin n) 𝕜),
        0 ≤ γ ∧ Matrix.IsGeneralizedPermutation Q ∧
        (T = ((γ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ Q ∨
          (RCLike.I = (0 : 𝕜) ∧ ∃ (hn2 : n = 2) (β : 𝕜), ‖β‖ < 1 ∧
            T = ((γ : ℝ) : 𝕜) •
              (PiLp.matrixToLin ∞
                (Matrix.reindex (finCongr hn2).symm (finCongr hn2).symm
                  (Matrix.hermitianTwoMatrix β))).comp
                (PiLp.matrixToLin ∞ Q)) ∨
          (RCLike.I = (0 : 𝕜) ∧ ∃ (hn2 : n = 2) (u v : Fin n → 𝕜),
            u ≠ 0 ∧ v ≠ 0 ∧
            ‖u ((finCongr hn2).symm 0)‖ = ‖u ((finCongr hn2).symm 1)‖ ∧
            PiLp.linToMatrix ∞ T = Matrix.vecMulVec v u)) := by
  constructor
  · intro hT_tea
    obtain ⟨γ, Q, hγ, hQ, hform⟩ :=
      (preservesNormParallel_top_iff T).mp hT_tea.preservesNormParallel
    rcases hform with h1 | ⟨hn2, β, hβ, h2⟩ | ⟨u, v, hu, hv, hmat⟩
    · exact ⟨γ, Q, hγ, hQ, Or.inl h1⟩
    · subst hn2
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · refine ⟨0, Q, le_rfl, hQ, Or.inl ?_⟩
        simp [h2]
      · by_cases hI : RCLike.I = (0 : 𝕜)
        · exact ⟨γ, Q, hγ, hQ, Or.inr (Or.inl ⟨hI, rfl, β, hβ, h2⟩)⟩
        · have hreidx :
              Matrix.reindex (finCongr rfl).symm (finCongr rfl).symm
                  (Matrix.hermitianTwoMatrix β) =
                Matrix.hermitianTwoMatrix β := by
            ext i j
            rfl
          rw [hreidx] at h2
          let C := PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)
          have hcomp_tea :
              NormedSpace.PreservesTEAPairs
                ((PiLp.matrixToLin ∞ (1 : Matrix (Fin 2) (Fin 2) 𝕜)).comp
                  ((((γ : ℝ) : 𝕜) • C).comp (PiLp.matrixToLin ∞ Q))) := by
            have heq :
                (PiLp.matrixToLin ∞ (1 : Matrix (Fin 2) (Fin 2) 𝕜)).comp
                    ((((γ : ℝ) : 𝕜) • C).comp (PiLp.matrixToLin ∞ Q)) = T := by
              rw [PiLp.matrixToLin_one, LinearMap.id_comp, h2]
              ext x i
              simp [C]
            rwa [heq]
          have hγC_tea : NormedSpace.PreservesTEAPairs (((γ : ℝ) : 𝕜) • C) :=
            (PiLp.preservesTEAPairs_comp_generalizedPermutation_iff ∞
              Matrix.IsGeneralizedPermutation.one hQ (((γ : ℝ) : 𝕜) • C)).mp hcomp_tea
          have hC_tea : NormedSpace.PreservesTEAPairs C := by
            intro x y hxy
            have h := (hγC_tea x y hxy).smul_both ((γ⁻¹ : ℝ) : 𝕜)
            simp only [LinearMap.smul_apply, smul_smul, ← RCLike.ofReal_mul,
              inv_mul_cancel₀ hγ_pos.ne', RCLike.ofReal_one, one_smul] at h
            exact h
          have hβ0 : β = 0 := eq_zero_of_preservesTEAPairs_hermitianTwoMatrix_of_I_ne_zero
            hI hβ hC_tea
          refine ⟨γ, Q, hγ, hQ, Or.inl ?_⟩
          rw [h2]
          simp [hβ0]
    · rcases lt_trichotomy n 1 with hn0 | rfl | hn2
      · have hn_eq : n = 0 := by omega
        subst hn_eq
        exact False.elim (hu (Subsingleton.elim u 0))
      · obtain ⟨γ', Q', hγ', hQ', hTeq⟩ := classify_one_dim_top T
        exact ⟨γ', Q', hγ', hQ', Or.inl hTeq⟩
      · have hmat_ne : PiLp.linToMatrix ∞ T ≠ 0 := by
          rw [hmat]
          intro h0
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
          have hij := congrFun (congrFun h0 i) j
          simp only [Matrix.vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at hij
          rcases hij with hi0 | hj0
          · exact hi hi0
          · exact hj hj0
        have hT_ne : T ≠ 0 := by
          intro h0
          apply hmat_ne
          rw [h0]
          ext i j
          simp
        have hrank : Module.finrank 𝕜 (LinearMap.range T) ≤ 1 :=
          (PiLp.exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one ∞ T).mp ⟨u, v, hmat⟩
        have hnot_bij : ¬ Function.Bijective T := by
          intro hbij
          have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hbij.surjective
          have hfin : Module.finrank 𝕜 (LinearMap.range T) = n := by
            rw [hrange, finrank_top,
              (WithLp.linearEquiv ∞ 𝕜 (Fin n → 𝕜)).finrank_eq, Module.finrank_fin_fun]
          omega
        have hreal2 : RCLike.I = (0 : 𝕜) ∧ n = 2 := by
          by_contra hnot
          exact hnot_bij (PiLp.bijective_of_preservesTEAPairs_top hT_ne hnot hT_tea)
        rcases hreal2 with ⟨hI, hn_eq⟩
        subst hn_eq
        have hu_eq : ‖u 0‖ = ‖u 1‖ :=
          rankOne_two_norm_eq_of_preservesTEAPairs hT_tea hv hmat
        exact ⟨0, 1, le_rfl, Matrix.IsGeneralizedPermutation.one,
          Or.inr (Or.inr ⟨hI, rfl, u, v, hu, hv, hu_eq, hmat⟩)⟩
  · rintro ⟨γ, Q, hγ, hQ, hform⟩
    have hQ_tea : NormedSpace.PreservesTEAPairs (PiLp.matrixToLin ∞ Q) := fun x y hxy ↦
      (NormedSpace.preservesTEAPairsBothWays_iff.mp
        (PiLp.preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation ∞ hQ) x y).mpr hxy
    rcases hform with rfl | ⟨hI, hn2, β, hβ, rfl⟩ | ⟨hI, hn2, u, v, -, -, hu_eq, hmat⟩
    · exact preservesTEAPairs_smul_nonneg hγ hQ_tea
    · subst hn2
      have hreidx :
          Matrix.reindex (finCongr rfl).symm (finCongr rfl).symm
              (Matrix.hermitianTwoMatrix β) =
            Matrix.hermitianTwoMatrix β := by
        ext i j
        rfl
      rw [hreidx]
      exact preservesTEAPairs_smul_nonneg hγ
        ((preservesTEAPairs_hermitianTwoMatrix_of_I_eq_zero hI hβ).comp hQ_tea)
    · subst hn2
      exact preservesTEAPairs_rankOne_real_two hI hu_eq hmat

/-- Specialization of **Theorem 1.2(b)** to `ℝ²` with the `ℓ_∞` norm. -/
theorem preservesTEAPairs_top_real_two_iff
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :
    NormedSpace.PreservesTEAPairs T ↔
      ∃ (γ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
        0 ≤ γ ∧ Matrix.IsGeneralizedPermutation Q ∧
        (T = γ • PiLp.matrixToLin ∞ Q ∨
          (∃ β : ℝ, |β| < 1 ∧
            T = γ • (PiLp.matrixToLin ∞ (Matrix.hermitianTwoMatrix β)).comp
              (PiLp.matrixToLin ∞ Q)) ∨
          (∃ u v : Fin 2 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ |u 0| = |u 1| ∧
            PiLp.linToMatrix ∞ T = Matrix.vecMulVec v u)) := by
  rw [preservesTEAPairs_top_iff]
  refine exists_congr fun γ ↦ exists_congr fun Q ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · rintro (h1 | ⟨_, hn2, β, hβ, h2⟩ | ⟨_, hn2, u, v, hu, hv, hu_eq, hmat⟩)
    · simpa only [RCLike.ofReal_real_eq_id, id_eq] using Or.inl h1
    · have hreidx :
          Matrix.reindex (finCongr hn2).symm (finCongr hn2).symm
              (Matrix.hermitianTwoMatrix β) =
            Matrix.hermitianTwoMatrix β := by
        ext i j; rfl
      rw [hreidx] at h2
      simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs] at hβ h2
      exact Or.inr (Or.inl ⟨β, hβ, h2⟩)
    · simp only [Real.norm_eq_abs] at hu_eq
      exact Or.inr (Or.inr ⟨u, v, hu, hv, hu_eq, hmat⟩)
  · rintro (h1 | ⟨β, hβ, h2⟩ | ⟨u, v, hu, hv, hu_eq, hmat⟩)
    · simpa only [RCLike.ofReal_real_eq_id, id_eq] using Or.inl h1
    · refine Or.inr (Or.inl ⟨rfl, rfl, β, ?_, ?_⟩)
      · simpa only [Real.norm_eq_abs] using hβ
      · have hreidx :
            Matrix.reindex (finCongr rfl).symm (finCongr rfl).symm
                (Matrix.hermitianTwoMatrix β) =
              Matrix.hermitianTwoMatrix β := by
          ext i j; rfl
        rw [hreidx]
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using h2
    · refine Or.inr (Or.inr ⟨rfl, rfl, u, v, hu, hv, ?_, hmat⟩)
      exact hu_eq

/-- Specialization of **Theorem 1.2(b)** to `ℂ²` with the `ℓ_∞` norm: every
TEA-pair preserver on `(ℂ², ‖·‖_∞)` is a nonnegative real multiple of a generalized permutation
matrix. -/
theorem preservesTEAPairs_top_complex_two_iff
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] PiLp ∞ (fun _ : Fin 2 ↦ ℂ)) :
    NormedSpace.PreservesTEAPairs T ↔
      ∃ (γ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℂ),
        0 ≤ γ ∧ Matrix.IsGeneralizedPermutation Q ∧
        T = ((γ : ℝ) : ℂ) • PiLp.matrixToLin ∞ Q := by
  rw [preservesTEAPairs_top_iff]
  refine exists_congr fun γ ↦ exists_congr fun Q ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  simp

end Classification

/-! ### Corollary 1.3: Three-Way Equivalence in Dimension `n ≥ 3` -/

section CorollaryThreeLe

/-- **Corollary 1.3**: for `3 ≤ n` and a nonzero linear map
`T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)`, the following are equivalent:
1. `T` preserves TEA pairs;
2. `T` preserves norm-parallel pairs and `1 < Module.finrank 𝕜 (LinearMap.range T)`;
3. `T = γ • Q` for some `γ > 0` and generalized permutation matrix `Q`. -/
theorem preservesTEAPairs_top_tfae {n : ℕ} (hn : 3 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)} (hT : T ≠ 0) :
    List.TFAE
      [NormedSpace.PreservesTEAPairs T,
       NormedSpace.PreservesNormParallel T ∧ 1 < Module.finrank 𝕜 (LinearMap.range T),
       ∃ (γ : ℝ) (Q : Matrix (Fin n) (Fin n) 𝕜),
         0 < γ ∧ Matrix.IsGeneralizedPermutation Q ∧
         T = ((γ : ℝ) : 𝕜) • PiLp.matrixToLin ∞ Q] := by
  tfae_have 1 → 2 := by
    intro htea
    refine ⟨htea.preservesNormParallel, ?_⟩
    have hbij : Function.Bijective T :=
      PiLp.bijective_of_preservesTEAPairs_top hT (by omega) htea
    have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hbij.surjective
    have hfin : Module.finrank 𝕜 (LinearMap.range T) = n := by
      rw [hrange, finrank_top,
        (WithLp.linearEquiv ∞ 𝕜 (Fin n → 𝕜)).finrank_eq, Module.finrank_fin_fun]
    omega
  tfae_have 2 → 3 := by
    rintro ⟨hpar, hrank⟩
    obtain ⟨γ, Q, hγ, hQ, hform⟩ := (preservesNormParallel_top_iff T).mp hpar
    rcases hform with h1 | ⟨hn2, _⟩ | ⟨u, v, -, -, hmat⟩
    · have hγ_pos : 0 < γ := by
        rcases eq_or_lt_of_le hγ with rfl | hpos
        · exfalso
          apply hT
          simp [h1]
        · exact hpos
      exact ⟨γ, Q, hγ_pos, hQ, h1⟩
    · omega
    · have hle : Module.finrank 𝕜 (LinearMap.range T) ≤ 1 :=
        (PiLp.exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one ∞ T).mp ⟨u, v, hmat⟩
      omega
  tfae_have 3 → 1 := by
    rintro ⟨γ, Q, hγ, hQ, rfl⟩
    exact (preservesTEAPairs_top_iff _).mpr ⟨γ, Q, hγ.le, hQ, Or.inl rfl⟩
  tfae_finish

/-- For `3 ≤ n`, a bijective linear map on `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` preserves norm-parallel
pairs if and only if it preserves TEA pairs (Remark after Corollary 1.3, `main.tex:300-303`). -/
theorem preservesNormParallel_top_iff_preservesTEAPairs_of_bijective {n : ℕ} (hn : 3 ≤ n)
    {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hbij : Function.Bijective T) :
    NormedSpace.PreservesNormParallel T ↔ NormedSpace.PreservesTEAPairs T := by
  have hT_ne : T ≠ 0 := by
    intro h0
    have h01 := hbij.1 (show T (PiLp.single ∞ ⟨0, by omega⟩ 1) = T 0 by simp [h0])
    have hv := congrFun (congrArg WithLp.ofLp h01) ⟨0, by omega⟩
    simp at hv
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hbij.surjective
  have hfin : Module.finrank 𝕜 (LinearMap.range T) = n := by
    rw [hrange, finrank_top,
      (WithLp.linearEquiv ∞ 𝕜 (Fin n → 𝕜)).finrank_eq, Module.finrank_fin_fun]
  have hrank : 1 < Module.finrank 𝕜 (LinearMap.range T) := by omega
  have htfae := preservesTEAPairs_top_tfae hn hT_ne
  have hequiv :
      (NormedSpace.PreservesNormParallel T ∧ 1 < Module.finrank 𝕜 (LinearMap.range T)) ↔
        NormedSpace.PreservesTEAPairs T :=
    htfae.out 2 1
  exact ⟨fun hpar ↦ hequiv.mp ⟨hpar, hrank⟩,
    NormedSpace.PreservesTEAPairs.preservesNormParallel⟩

end CorollaryThreeLe

end PiLp

end Papers.arxiv_2407_19276
