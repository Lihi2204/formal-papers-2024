module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.LinearTheory
public import Papers.arxiv_2411_07951.LyapunovSchmidtHilbert
public import Papers.arxiv_2411_07951.NemytskiiCalculus

/-!
# Nonlinear Lyapunov–Schmidt Reduction and `C¹` Dependence (Proposition `P.nonlinear`)

Instantiates the abstract Hilbert Lyapunov–Schmidt theory on `\dot{H}^1(ℝ³)` for general symmetry
subspaces `Y ≤ X_k` and proves Proposition `\ref{P.nonlinear}` for Fernández–Medina–Pistoia
(*Blowing-up solutions to competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.inner_starProjection_left`, `norm_L1StarDotH1_le`,
  `norm_L2StarDotH1_le`:
  orthogonal projection symmetry on `\dot{H}^1(ℝ³)` and uniform operator bounds on `L₁*` and
  `L₂*`.
* `lyapunov_schmidt_nonlinear_c1`:
  reusable nonlinear Lyapunov–Schmidt existence, uniqueness, multiplier representation, and
  `ContDiffAt ℝ 1` / `ContDiffOn ℝ 1` regularity on `[a, b]` for any orthoprojectable symmetry
  subspace `Y ≤ X_k`.
* `prop_nonlinear`:
  Proposition `\ref{P.nonlinear}` (`arXiv:2411.07951`, L1143–1153).

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.nonlinear}` (L1143–1155): `lyapunov_schmidt_nonlinear_c1`,
    `prop_nonlinear`.

## Formalization Notes

None in this module (uses the repaired projection `P_{X_k}(Z_{k,t})` from
`SymmetryAndProjections.lean`; see `README.md` (`## Formalization Notes`) and `Errata.lean`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Papers.arxiv_2411_07951

namespace Papers.arxiv_2411_07951

/-! ### 1. Operator Norm Bounds on `DotH1` -/

/-- Symmetry of orthogonal projection `K.starProjection : DotH1 →L[ℝ] DotH1`. -/
theorem inner_starProjection_left (K : Submodule ℝ DotH1) [K.HasOrthogonalProjection]
    (u v : DotH1) :
    ⟪K.starProjection u, v⟫_ℝ = ⟪u, K.starProjection v⟫_ℝ :=
  inner_starProjection_left_hilbert K u v

/-- Uniform operator bound `‖L1StarDotH1 φ‖ ≤ 6 * ‖φ‖`. -/
theorem norm_L1StarDotH1_le (φ : DotH1) : ‖L1StarDotH1 φ‖ ≤ 6 * ‖φ‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [L1StarDotH1_apply]
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hU_m := memLp_U
  have hU_n := eLpNorm_six_U_toReal
  have hφ_m := memLp_embVal φ
  have hφ_n := eLpNorm_six_embVal_toReal_le φ
  set fU := fun x ↦ 5 * U x ^ 4 * embVal φ x
  set hmU := memLp_five_U4_embVal φ
  have hlp := norm_toLp_dual_le_mul_five_six hmU
    hU_m hU_m hU_m hU_m hφ_m (c := 5) (by norm_num) (ae_of_all _ fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (pow_pos (U_pos x) 4), abs_of_pos (U_pos x)]
      exact le_of_eq (by ring))
  have hS_pow : S * ((S ^ (-(1 / 2 : ℝ))) ^ 4 * S) = 1 := by
    have h4 : (S ^ (-(1 / 2 : ℝ))) ^ 4 = (S ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hS.le,
        show -(1 / 2 : ℝ) * (4 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hS.le, Real.rpow_natCast]
    rw [h4]; field_simp [hS.ne']
  have h_riesz : ‖rieszInv (hmU.toLp fU)‖ ≤ 5 * ‖φ‖ := by
    calc ‖rieszInv (hmU.toLp fU)‖
        ≤ S * ‖hmU.toLp fU‖ := norm_rieszInv_le _
      _ ≤ S * (5 * S ^ (-(1 / 2 : ℝ)) * S ^ (-(1 / 2 : ℝ)) * S ^ (-(1 / 2 : ℝ)) *
            S ^ (-(1 / 2 : ℝ)) * (S * ‖φ‖)) := by
          gcongr; rw [← hU_n]; exact hlp.trans (by gcongr)
      _ = 5 * (S * ((S ^ (-(1 / 2 : ℝ))) ^ 4 * S)) * ‖φ‖ := by ring
      _ = 5 * ‖φ‖ := by rw [hS_pow, mul_one]
  calc ‖φ - rieszInv (hmU.toLp fU)‖
      ≤ ‖φ‖ + ‖rieszInv (hmU.toLp fU)‖ := norm_sub_le _ _
    _ ≤ ‖φ‖ + 5 * ‖φ‖ := add_le_add_right h_riesz _
    _ = 6 * ‖φ‖ := by ring

/-- Uniform operator bound `‖L2StarDotH1 k t β ψ‖ ≤ (1 + 5 * k ^ 4) * ‖ψ‖` for `t > 0` and
`β < -√2`. -/
theorem norm_L2StarDotH1_le (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (ψ : DotH1) : ‖L2StarDotH1 k t β ψ‖ ≤ (1 + 5 * (k : ℝ) ^ 4) * ‖ψ‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [L2StarDotH1_apply ht hβ ψ]
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hV_m := memLp_V (k := k) ht hβ
  have hV_n := eLpNorm_six_V_toReal_le (k := k) ht hβ
  have hψ_m := memLp_embVal ψ
  have hψ_n := eLpNorm_six_embVal_toReal_le ψ
  set fV := fun x ↦ 5 * V k t β x ^ 4 * embVal ψ x
  set hmV := memLp_five_V4_embVal (k := k) ht hβ ψ
  have hlp := norm_toLp_dual_le_mul_five_six hmV
    hV_m hV_m hV_m hV_m hψ_m (c := 5) (by norm_num) (ae_of_all _ fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_nonneg (pow_nonneg (V_nonneg ht.le hβ x) 4),
        abs_of_nonneg (V_nonneg ht.le hβ x)]
      exact le_of_eq (by ring))
  have hS_pow : S * ((S ^ (-(1 / 2 : ℝ))) ^ 4 * S) = 1 := by
    have h4 : (S ^ (-(1 / 2 : ℝ))) ^ 4 = (S ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hS.le,
        show -(1 / 2 : ℝ) * (4 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hS.le, Real.rpow_natCast]
    rw [h4]; field_simp [hS.ne']
  have h_riesz : ‖rieszInv (hmV.toLp fV)‖ ≤ 5 * (k : ℝ) ^ 4 * ‖ψ‖ := by
    calc ‖rieszInv (hmV.toLp fV)‖
        ≤ S * ‖hmV.toLp fV‖ := norm_rieszInv_le _
      _ ≤ S * (5 * ((k : ℝ) * S ^ (-(1 / 2 : ℝ))) * ((k : ℝ) * S ^ (-(1 / 2 : ℝ))) *
            ((k : ℝ) * S ^ (-(1 / 2 : ℝ))) * ((k : ℝ) * S ^ (-(1 / 2 : ℝ))) *
            (S * ‖ψ‖)) := by gcongr; exact hlp.trans (by gcongr)
      _ = 5 * (k : ℝ) ^ 4 * (S * ((S ^ (-(1 / 2 : ℝ))) ^ 4 * S)) * ‖ψ‖ := by ring
      _ = 5 * (k : ℝ) ^ 4 * ‖ψ‖ := by rw [hS_pow, mul_one]
  calc ‖ψ - rieszInv (hmV.toLp fV)‖
      ≤ ‖ψ‖ + ‖rieszInv (hmV.toLp fV)‖ := norm_sub_le _ _
    _ ≤ ‖ψ‖ + 5 * (k : ℝ) ^ 4 * ‖ψ‖ := add_le_add_right h_riesz _
    _ = (1 + 5 * (k : ℝ) ^ 4) * ‖ψ‖ := by ring

/-! ### 2. Abstract Hilbert `C¹` Lyapunov–Schmidt Engine (Carrier-Polymorphic over `H`) -/

section AbstractHilbertEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma starProj_perp_proj_z_eq_zero
    (K_X K_perp : Submodule ℝ H) [K_X.HasOrthogonalProjection] [K_perp.HasOrthogonalProjection]
    (z : H) (hK_le : K_perp ≤ K_X) (hK_orth : ∀ u ∈ K_perp, ⟪u, z⟫_ℝ = 0) :
    K_perp.starProjection (K_X.starProjection z) = 0 := by
  let z₀ := K_X.starProjection z
  let p := K_perp.starProjection z₀
  have hp_mem : p ∈ K_perp := Submodule.starProjection_apply_mem _ _
  have horth_Z : ⟪p, z⟫_ℝ = 0 := hK_orth p hp_mem
  have hdiff_Z := Submodule.starProjection_inner_eq_zero z p (hK_le hp_mem)
  rw [inner_sub_left] at hdiff_Z; rw [real_inner_comm] at horth_Z
  have hzp : ⟪z₀, p⟫_ℝ = 0 := by dsimp only [z₀] at hdiff_Z ⊢; linarith
  have hdiff_p := Submodule.starProjection_inner_eq_zero z₀ p hp_mem
  rw [inner_sub_left, hzp, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq] at hdiff_p
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_p)

private lemma starProj_perp_comp_X
    (K_X K_perp : Submodule ℝ H) [K_X.HasOrthogonalProjection] [K_perp.HasOrthogonalProjection]
    (hK_le : K_perp ≤ K_X) (u : H) :
    K_perp.starProjection (K_X.starProjection u) = K_perp.starProjection u := by
  let d := u - K_X.starProjection u
  let p := K_perp.starProjection d
  have hp_X : p ∈ K_X := hK_le (Submodule.starProjection_apply_mem _ d)
  have h1 := Submodule.starProjection_inner_eq_zero u p hp_X
  have h2 := Submodule.starProjection_inner_eq_zero d p (Submodule.starProjection_apply_mem _ d)
  dsimp only [d, p] at h1 h2
  rw [inner_sub_left, h1, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq] at h2
  have hp0 : K_perp.starProjection (u - K_X.starProjection u) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  rw [map_sub, sub_eq_zero] at hp0
  exact hp0.symm

private lemma starProj_perp_orth_proj_z
    (K_X K_perp : Submodule ℝ H) [K_X.HasOrthogonalProjection] [K_perp.HasOrthogonalProjection]
    (z : H) (hK_le : K_perp ≤ K_X) (hK_orth : ∀ w ∈ K_perp, ⟪w, z⟫_ℝ = 0)
    (u : H) (hu : K_perp.starProjection u = u) :
    ⟪K_X.starProjection z, u⟫_ℝ = 0 := by
  have huK : u ∈ K_perp := Submodule.starProjection_eq_self_iff.mp hu
  have horth := hK_orth u huK
  have hdiff := Submodule.starProjection_inner_eq_zero z u (hK_le huK)
  rw [inner_sub_left] at hdiff; rw [real_inner_comm] at horth
  linarith

private lemma starProj_perp_of_X_orth_z
    (K_X K_perp : Submodule ℝ H) [K_X.HasOrthogonalProjection] [K_perp.HasOrthogonalProjection]
    (z : H) (hK_iff : ∀ w, w ∈ K_perp ↔ w ∈ K_X ∧ ⟪w, z⟫_ℝ = 0)
    (u : H) (huX : K_X.starProjection u = u) (horth : ⟪K_X.starProjection z, u⟫_ℝ = 0) :
    K_perp.starProjection u = u := by
  have hu_X : u ∈ K_X := Submodule.starProjection_eq_self_iff.mp huX
  refine Submodule.starProjection_eq_self_iff.mpr ((hK_iff u).mpr ⟨hu_X, ?_⟩)
  have hdiff := Submodule.starProjection_inner_eq_zero z u hu_X
  rw [inner_sub_left] at hdiff; rw [real_inner_comm]
  linarith

private lemma eq_smul_proj_z_of_perp_eq_zero
    (K_X K_perp : Submodule ℝ H) [K_X.HasOrthogonalProjection] [K_perp.HasOrthogonalProjection]
    (z : H) (hK_iff : ∀ w, w ∈ K_perp ↔ w ∈ K_X ∧ ⟪w, z⟫_ℝ = 0)
    {v : H} (hvX : K_X.starProjection v = v) (hvK : K_perp.starProjection v = 0)
    (hnz : ‖K_X.starProjection z‖ ^ 2 ≠ 0) :
    let z₀ := K_X.starProjection z
    v = ((‖z₀‖ ^ 2)⁻¹ * ⟪z₀, v⟫_ℝ) • z₀ := by
  let z₀ := K_X.starProjection z
  let S : Submodule ℝ H := Submodule.span ℝ {z₀}
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have hS_le : S ≤ K_X := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.starProjection_apply_mem K_X z
  have hK_eq : K_perp = Sᗮ ⊓ K_X := by
    ext u; rw [hK_iff u, Submodule.mem_inf, Submodule.mem_orthogonal]
    constructor
    · rintro ⟨huX, horth⟩; refine ⟨fun w hw ↦ ?_, huX⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      have hdiff := Submodule.starProjection_inner_eq_zero z u huX
      rw [inner_sub_left] at hdiff; rw [real_inner_comm] at horth
      rw [real_inner_smul_left, show ⟪z₀, u⟫_ℝ = 0 by dsimp only [z₀]; linarith, mul_zero]
    · rintro ⟨horth, huX⟩; refine ⟨huX, ?_⟩
      have hp := horth z₀ (Submodule.subset_span rfl)
      have hdiff := Submodule.starProjection_inner_eq_zero z u huX
      rw [inner_sub_left] at hdiff; rw [real_inner_comm]; dsimp only [z₀] at hp; linarith
  have hmem_orth : v ∈ K_perpᗮ := by
    simpa only [hvK, sub_zero] using Submodule.sub_starProjection_mem_orthogonal (K := K_perp) v
  have hmem_S : v ∈ S := by
    have hEq : K_perpᗮ ⊓ K_X = S := by
      rw [hK_eq]; exact Submodule.orthogonal_inf_orthogonal_inf_of_le hS_le
    exact hEq ▸ ⟨hmem_orth, Submodule.starProjection_eq_self_iff.mp hvX⟩
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem_S
  have hv_eq : v = α • z₀ := hα.symm
  have h_in : ⟪z₀, v⟫_ℝ = α * ‖z₀‖ ^ 2 := by
    rw [hv_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hα_eq : α = (‖z₀‖ ^ 2)⁻¹ * ⟪z₀, v⟫_ℝ := by
    rw [h_in, mul_comm α, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  exact hv_eq.trans (congrArg (· • z₀) hα_eq)

variable [CompleteSpace H]

private lemma fixed_single_hilbert {t β : ℝ} (_ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (_htδ : t * deltaBeta β ≤ 1)
    (Y K_X K_perp : Submodule ℝ H) [K_X.HasOrthogonalProjection] [K_perp.HasOrthogonalProjection]
    (hK_le : K_perp ≤ K_X)
    (P_Y : H →L[ℝ] H) (hPY_mem : ∀ u, P_Y u = u ↔ u ∈ Y)
    (L1 L2_t : H →L[ℝ] H) (hL2_sym : ∀ u v : H, ⟪L2_t u, v⟫_ℝ = ⟪u, L2_t v⟫_ℝ)
    (e₁ : H ≃L[ℝ] H) (he₁_mem : ∀ u, P_Y u = u → e₁ u = L1 u)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (he₁_sub : ∀ y : H, P_Y y = y →
      P_Y (e₁.symm y) = e₁.symm y ∧ ‖e₁.symm y‖ ≤ C₁ * ‖y‖)
    (hbd₂_t : ∀ u : H, K_perp.starProjection u = u →
      ‖u‖ ≤ C₂ * ‖K_perp.starProjection (L2_t u)‖)
    {E₁ E₂ : H} (hE₁_Y : E₁ ∈ Y)
    {C_E : ℝ} (hCE : 0 < C_E)
    (hE_bd : ‖E₁‖ + ‖E₂‖ ≤ C_E * deltaBeta β * (1 + |β|))
    (N₁ N₂ : H → H → H)
    (hN₁_zero : N₁ 0 0 = 0) (hN₂_zero : N₂ 0 0 = 0)
    (hN₁_Y : ∀ {φ ψ}, φ ∈ Y → ψ ∈ K_X → N₁ φ ψ ∈ Y)
    {C_N : ℝ} (hCN : 0 < C_N)
    (hc1 : (2 * max C₁ C₂ * C_N) / |Real.log (deltaBeta β)| ≤ 1 / 2)
    (hN_bd : ∀ {φ₁ ψ₁ φ₂ ψ₂},
      ‖φ₁‖ + ‖ψ₁‖ ≤ 2 * (4 * max C₁ C₂ * C_E) * deltaBeta β * (1 + |β|) →
      ‖φ₂‖ + ‖ψ₂‖ ≤ 2 * (4 * max C₁ C₂ * C_E) * deltaBeta β * (1 + |β|) →
      ‖N₁ φ₁ ψ₁ - N₁ φ₂ ψ₂‖ + ‖N₂ φ₁ ψ₁ - N₂ φ₂ ψ₂‖ ≤
        (C_N / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖)) :
    let C := 4 * max C₁ C₂ * C_E
    ∃ p : H × H,
      P_Y p.1 = p.1 ∧ K_perp.starProjection p.2 = p.2 ∧
      ‖p.1‖ + ‖p.2‖ ≤ C * (deltaBeta β * (1 + |β|)) ∧
      L1 p.1 = E₁ + N₁ p.1 p.2 ∧
      K_perp.starProjection (L2_t p.2) = K_perp.starProjection (E₂ + N₂ p.1 p.2) ∧
      ∀ q : H × H,
        P_Y q.1 = q.1 → K_perp.starProjection q.2 = q.2 →
        ‖q.1‖ + ‖q.2‖ ≤ 2 * C * (deltaBeta β * (1 + |β|)) →
        L1 q.1 = E₁ + N₁ q.1 q.2 →
        K_perp.starProjection (L2_t q.2) = K_perp.starProjection (E₂ + N₂ q.1 q.2) →
        q = p := by
  let C_L := max C₁ C₂
  have hCL : 0 < C_L := lt_max_of_lt_left hC₁
  have hPK_idem : ∀ u : H, K_perp.starProjection (K_perp.starProjection u) =
      K_perp.starProjection u :=
    fun u ↦ Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ u)
  have hPK_sym : ∀ u v : H, ⟪K_perp.starProjection u, v⟫_ℝ = ⟪u, K_perp.starProjection v⟫_ℝ :=
    inner_starProjection_left_hilbert K_perp
  have hPK_le_PX : ∀ u : H, K_perp.starProjection u = u → K_X.starProjection u = u :=
    fun u hu ↦ Submodule.starProjection_eq_self_iff.mpr
      (hK_le (Submodule.starProjection_eq_self_iff.mp hu))
  let e₂ := hilbertSubspaceSymmEquiv hPK_sym hPK_idem hL2_sym hC₂ hbd₂_t
  obtain ⟨he₂_all, _, he₂_sub⟩ :=
    hilbertSubspaceSymmEquiv_props hPK_sym hPK_idem hL2_sym hC₂ hbd₂_t
  have he₂_mem : ∀ u : H, K_perp.starProjection u = u →
      e₂ u = K_perp.starProjection (L2_t u) := fun u hu ↦ by
    rw [he₂_all u, hu, sub_self, add_zero]
  have he₂_CL : ∀ q : H, K_perp.starProjection q = q →
      K_perp.starProjection (e₂.symm q) = e₂.symm q ∧ ‖e₂.symm q‖ ≤ C_L * ‖q‖ :=
    fun q hq ↦ ⟨(he₂_sub q hq).1,
      (he₂_sub q hq).2.2.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg q))⟩
  have he₁_CL : ∀ y : H, P_Y y = y →
      P_Y (e₁.symm y) = e₁.symm y ∧ ‖e₁.symm y‖ ≤ C_L * ‖y‖ :=
    fun y hy ↦ ⟨(he₁_sub y hy).1,
      (he₁_sub y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg y))⟩
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  have hδ_pos := deltaBeta_pos hβ
  exact hilbert_lyapunov_schmidt_fixedPoint (P_X := K_X.starProjection) hPK_idem hPK_sym hPK_le_PX
    e₁ he₁_mem hCL he₁_CL e₂ he₂_mem he₂_CL
    ((hPY_mem _).mpr hE₁_Y) (by positivity) hCE
    (by simpa only [mul_assoc] using hE_bd)
    hN₁_zero hN₂_zero
    (fun hφ hψ ↦ (hPY_mem _).mpr
      (hN₁_Y ((hPY_mem _).mp hφ) (Submodule.starProjection_eq_self_iff.mp hψ)))
    (by positivity)
    (by simpa only [C_L, mul_div_assoc] using hc1)
    (fun h₁ h₂ ↦ hN_bd (by simpa only [C_L, mul_assoc] using h₁)
      (by simpa only [C_L, mul_assoc] using h₂))

private theorem lyapunov_schmidt_nonlinear_c1_hilbert
    (k : ℕ) (_hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (Y K_X : Submodule ℝ H) [K_X.HasOrthogonalProjection]
    (K_perp : ℝ → ℝ → Submodule ℝ H) [∀ t β, (K_perp t β).HasOrthogonalProjection]
    (Z : ℝ → ℝ → H)
    (hK_iff : ∀ t β u, u ∈ K_perp t β ↔ u ∈ K_X ∧ ⟪u, Z t β⟫_ℝ = 0)
    (P_Y : H →L[ℝ] H)
    (hPY_mem : ∀ u, P_Y u = u ↔ u ∈ Y) (hPY_range : ∀ u, P_Y u ∈ Y)
    (hPY_sym : ∀ u v : H, ⟪P_Y u, v⟫_ℝ = ⟪u, P_Y v⟫_ℝ)
    (L1 : H →L[ℝ] H) (hL1_sym : ∀ u v : H, ⟪L1 u, v⟫_ℝ = ⟪u, L1 v⟫_ℝ)
    (hL1Y_mem : ∀ φ ∈ Y, L1 φ ∈ Y)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hL1Y_bd : ∀ φ ∈ Y, ‖φ‖ ≤ C₁ * ‖L1 φ‖)
    (L2 : ℝ → ℝ → (H →L[ℝ] H))
    (hL2_sym : ∀ t β (u v : H), ⟪L2 t β u, v⟫_ℝ = ⟪u, L2 t β v⟫_ℝ)
    (hL2_X : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 →
      ∀ u ∈ K_X, L2 t β u ∈ K_X)
    (hL2_norm : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → ∀ u : H,
      ‖L2 t β u‖ ≤ (1 + 5 * (k : ℝ) ^ 4) * ‖u‖)
    (hL2_coerc : ∃ β_L2 < -Real.sqrt 2, ∃ C₂ > 0,
      ∀ {β}, β ≤ β_L2 → ∀ t ∈ Icc (a / 2) (2 * b), ∀ u : H,
        (K_perp t β).starProjection u = u →
        ‖u‖ ≤ C₂ * ‖(K_perp t β).starProjection (L2 t β u)‖)
    (hZ_c1 : ∀ {β}, β < -Real.sqrt 2 →
      ContDiffOn ℝ 1 (fun s ↦ Z s β) (Ioo 0 (1 / (2 * deltaBeta β))))
    {c_Z : ℝ} (hcZ_pos : 0 < c_Z)
    (hZ_ge : ∃ β_Z1 < -Real.sqrt 2, ∀ {β}, β ≤ β_Z1 → ∀ s ∈ Icc (a / 2) (2 * b),
      c_Z ≤ ‖K_X.starProjection (Z s β)‖ ^ 2)
    (hZ_le : ∃ M_Z > 0, ∀ {β}, β < -Real.sqrt 2 → 2 * b * deltaBeta β < 1 / 4 →
      ∀ s ∈ Icc (a / 2) (2 * b), ‖K_X.starProjection (Z s β)‖ ≤ M_Z)
    (E₁ E₂ : ℝ → ℝ → H)
    (hE₁_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 → E₁ t β ∈ Y)
    (hE₂_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 → E₂ t β ∈ K_X)
    {C_E : ℝ} (hCE : 0 < C_E)
    (hE_bd : ∀ {β}, β < -Real.sqrt 2 → ∀ {t}, t ∈ Icc (a / 2) (2 * b) →
      ‖E₁ t β‖ + ‖E₂ t β‖ ≤ C_E * deltaBeta β * (1 + |β|))
    (N₁ N₂ : ℝ → ℝ → H → H → H)
    (hN₁_zero : ∀ t β, N₁ t β 0 0 = 0) (hN₂_zero : ∀ t β, N₂ t β 0 0 = 0)
    (hN₁_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 →
      ∀ {φ ψ}, φ ∈ Y → ψ ∈ K_X → N₁ t β φ ψ ∈ Y)
    (hN₂_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 →
      ∀ {φ ψ}, φ ∈ Y → ψ ∈ K_X → N₂ t β φ ψ ∈ K_X)
    (hN_lip : ∀ D > 0, ∃ C_N > 0, ∀ {β}, β < -Real.sqrt 2 →
      ∀ {t}, t ∈ Icc (a / 2) (2 * b) → ∀ {φ₁ ψ₁ φ₂ ψ₂},
        ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖N₁ t β φ₁ ψ₁ - N₁ t β φ₂ ψ₂‖ + ‖N₂ t β φ₁ ψ₁ - N₂ t β φ₂ ψ₂‖ ≤
          (C_N / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖))
    (F_full : ℝ → ℝ × (H × H) → H × H)
    (hF_smooth : ∀ {β}, β < -Real.sqrt 2 →
      ContDiffOn ℝ 1 (F_full β) (Ioo 0 (1 / (2 * deltaBeta β)) ×ˢ Set.univ))
    (hF_eq : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β < 1 / 2 →
      ∀ φ ψ : H, F_full β (t, (φ, ψ)) =
        (L1 φ - E₁ t β - N₁ t β φ ψ, L2 t β ψ - E₂ t β - N₂ t β φ ψ)) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → H) (cSol : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar →
          (∀ t ∈ Icc a b,
            φSol β t ∈ Y ∧
            ψSol β t ∈ K_perp t β ∧
            ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
            L1 (φSol β t) = E₁ t β + N₁ t β (φSol β t) (ψSol β t) ∧
            L2 t β (ψSol β t) - E₂ t β - N₂ t β (φSol β t) (ψSol β t) =
              cSol β t • K_X.starProjection (Z t β) ∧
            (K_perp t β).starProjection (L2 t β (ψSol β t)) =
              (K_perp t β).starProjection
                (E₂ t β + N₂ t β (φSol β t) (ψSol β t)) ∧
            ∀ φ' ψ' : H,
              φ' ∈ Y → ψ' ∈ K_perp t β →
              ‖φ'‖ + ‖ψ'‖ ≤ C * deltaBeta β * (1 + |β|) →
              L1 φ' = E₁ t β + N₁ t β φ' ψ' →
              (K_perp t β).starProjection (L2 t β ψ') =
                (K_perp t β).starProjection (E₂ t β + N₂ t β φ' ψ') →
              φ' = φSol β t ∧ ψ' = ψSol β t) ∧
          (∀ t ∈ Icc a b,
            ContDiffAt ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) t ∧
            ContDiffAt ℝ 1 (cSol β) t) ∧
          ContDiffOn ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) (Icc a b) ∧
          ContDiffOn ℝ 1 (cSol β) (Icc a b) := by
  classical
  have hb_pos : 0 < b := ha.trans hab
  have ha2 : 0 < a / 2 := by positivity
  have hab2 : a / 2 < 2 * b := by linarith
  have hK_le : ∀ t β, K_perp t β ≤ K_X := fun t β u hu ↦ ((hK_iff t β u).mp hu).1
  have hK_orth : ∀ t β, ∀ u ∈ K_perp t β, ⟪u, Z t β⟫_ℝ = 0 :=
    fun t β u hu ↦ ((hK_iff t β u).mp hu).2
  have hPY_idem : ∀ u : H, P_Y (P_Y u) = P_Y u := fun u ↦ (hPY_mem _).mpr (hPY_range u)
  have hPY_L1_bd : ∀ u : H, P_Y u = u → ‖u‖ ≤ C₁ * ‖P_Y (L1 u)‖ := fun u hu ↦ by
    have huY : u ∈ Y := (hPY_mem _).mp hu
    rw [(hPY_mem _).mpr (hL1Y_mem u huY)]
    exact hL1Y_bd u huY
  let e₁ : H ≃L[ℝ] H := hilbertSubspaceSymmEquiv hPY_sym hPY_idem hL1_sym hC₁ hPY_L1_bd
  obtain ⟨he₁_all, he₁_symm_all, he₁_sub⟩ :=
    hilbertSubspaceSymmEquiv_props hPY_sym hPY_idem hL1_sym hC₁ hPY_L1_bd
  have he₁_mem : ∀ u : H, P_Y u = u → e₁ u = L1 u := fun u hu ↦ by
    rw [he₁_all u, hu, sub_self, add_zero, (hPY_mem _).mpr (hL1Y_mem u ((hPY_mem _).mp hu))]
  obtain ⟨β_L2, hβ_L2, C₂, hC₂, hbd₂⟩ := hL2_coerc
  obtain ⟨β_Z1, hβ_Z1, hZ_ge_raw⟩ := hZ_ge
  obtain ⟨M_Z, hMZ_pos, hZ_le_raw⟩ := hZ_le
  let C_L : ℝ := max C₁ C₂
  have hCL : 0 < C_L := lt_max_of_lt_left hC₁
  let C : ℝ := 4 * C_L * C_E
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨C_N, hCN, hN_bd⟩ := hN_lip (2 * C) (by positivity)
  let LM : ℝ := 1 + 5 * (k : ℝ) ^ 4
  let Kψ : ℝ := C₂ * (1 + c_Z⁻¹ * LM * M_Z) + c_Z⁻¹ * M_Z + 1
  let C_T : ℝ := max C₁ 1 + Kψ + c_Z⁻¹ * M_Z * (LM * Kψ + 1)
  let L_req : ℝ := max (4 * C_L * C_N + 1) (4 * C_T * C_N + 1)
  obtain ⟨B_δ, hB_δ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (1 / (8 * b)) (by positivity))
  obtain ⟨B_log, hB_log⟩ := Filter.eventually_atBot.mp
    (tendsto_abs_log_deltaBeta_atBot.eventually_gt_atTop L_req)
  let βstar : ℝ := min (min β_L2 β_Z1) (min B_δ B_log)
  have hβstar_lt : βstar < -Real.sqrt 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hβ_L2
  have hβ_props : ∀ {β : ℝ}, β ≤ βstar →
      β < -Real.sqrt 2 ∧ β ≤ β_L2 ∧ β ≤ β_Z1 ∧ 2 * b * deltaBeta β < 1 / 4 ∧
      (2 * C_L * C_N) / |Real.log (deltaBeta β)| ≤ 1 / 2 ∧
      C_T * (2 * (C_N / |Real.log (deltaBeta β)|)) < 1 / 2 := fun {β} hβ_le ↦ by
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβstar_lt
    have hL2 : β ≤ β_L2 := hβ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hZ1 : β ≤ β_Z1 := hβ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδ_lt : deltaBeta β < 1 / (8 * b) := by
      have h0 := hB_δ β (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [Real.dist_eq, sub_zero, abs_of_pos (deltaBeta_pos hβ)] at h0
    have hbδ : 2 * b * deltaBeta β < 1 / 4 := by
      calc 2 * b * deltaBeta β < 2 * b * (1 / (8 * b)) :=
            mul_lt_mul_of_pos_left hδ_lt (by positivity)
        _ = 1 / 4 := by field_simp [hb_pos.ne']; ring
    have hlog_gt : L_req < |Real.log (deltaBeta β)| :=
      hB_log β (hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
    have hc1 : (2 * C_L * C_N) / |Real.log (deltaBeta β)| ≤ 1 / 2 := by
      rw [div_le_iff₀ hlog_pos]
      linarith [le_max_left (4 * C_L * C_N + 1) (4 * C_T * C_N + 1)]
    have hc2 : C_T * (2 * (C_N / |Real.log (deltaBeta β)|)) < 1 / 2 := by
      rw [show C_T * (2 * (C_N / |Real.log (deltaBeta β)|)) =
          (2 * C_T * C_N) / |Real.log (deltaBeta β)| by ring, div_lt_iff₀ hlog_pos]
      linarith [le_max_right (4 * C_L * C_N + 1) (4 * C_T * C_N + 1)]
    exact ⟨hβ, hL2, hZ1, hbδ, hc1, hc2⟩
  have h_fixed : ∀ {β : ℝ} (_ : β ≤ βstar) {t : ℝ} (_ : t ∈ Icc (a / 2) (2 * b)),
      ∃ p : H × H,
        P_Y p.1 = p.1 ∧ (K_perp t β).starProjection p.2 = p.2 ∧
        ‖p.1‖ + ‖p.2‖ ≤ C * (deltaBeta β * (1 + |β|)) ∧
        L1 p.1 = E₁ t β + N₁ t β p.1 p.2 ∧
        (K_perp t β).starProjection (L2 t β p.2) =
          (K_perp t β).starProjection (E₂ t β + N₂ t β p.1 p.2) ∧
        ∀ q : H × H,
          P_Y q.1 = q.1 → (K_perp t β).starProjection q.2 = q.2 →
          ‖q.1‖ + ‖q.2‖ ≤ 2 * C * (deltaBeta β * (1 + |β|)) →
          L1 q.1 = E₁ t β + N₁ t β q.1 q.2 →
          (K_perp t β).starProjection (L2 t β q.2) =
            (K_perp t β).starProjection (E₂ t β + N₂ t β q.1 q.2) →
          q = p := fun {β} hβ_le {t} ht_mem ↦ by
    obtain ⟨hβ, hL2, _, hbδ, hc1, _⟩ := hβ_props hβ_le
    have ht : 0 < t := ha2.trans_le ht_mem.1
    have htδ : t * deltaBeta β ≤ 1 :=
      ((mul_le_mul_of_nonneg_right ht_mem.2 (deltaBeta_pos hβ).le).trans hbδ.le).trans
        (by norm_num)
    exact fixed_single_hilbert ht hβ htδ Y K_X (K_perp t β) (hK_le t β) P_Y hPY_mem
      L1 (L2 t β) (hL2_sym t β) e₁ he₁_mem hC₁ hC₂
      (fun y hy ↦ ⟨(he₁_sub y hy).1, (he₁_sub y hy).2.2⟩) (hbd₂ hL2 t ht_mem)
      (hE₁_mem ht hβ htδ) hCE (hE_bd hβ ht_mem) (N₁ t β) (N₂ t β)
      (hN₁_zero t β) (hN₂_zero t β) (hN₁_mem ht hβ htδ) hCN hc1 (hN_bd hβ ht_mem)
  let φSol (β t : ℝ) : H :=
    if h : β ≤ βstar ∧ t ∈ Icc (a / 2) (2 * b) then (h_fixed h.1 h.2).choose.1 else 0
  let ψSol (β t : ℝ) : H :=
    if h : β ≤ βstar ∧ t ∈ Icc (a / 2) (2 * b) then (h_fixed h.1 h.2).choose.2 else 0
  let cSol (β t : ℝ) : ℝ :=
    if β ≤ βstar ∧ t ∈ Icc (a / 2) (2 * b) then
      (‖K_X.starProjection (Z t β)‖ ^ 2)⁻¹ *
        ⟪K_X.starProjection (Z t β),
          L2 t β (ψSol β t) - E₂ t β - N₂ t β (φSol β t) (ψSol β t)⟫_ℝ
    else 0
  refine ⟨βstar, hβstar_lt, C, hC_pos, φSol, ψSol, cSol, fun {β} hβ_le ↦ ?_⟩
  obtain ⟨hβ, hL2, hZ1, hbδ, _, hc2⟩ := hβ_props hβ_le
  have hδ_pos := deltaBeta_pos hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  have hZ_ge_β : ∀ s ∈ Icc (a / 2) (2 * b), c_Z ≤ ‖K_X.starProjection (Z s β)‖ ^ 2 :=
    hZ_ge_raw hZ1
  have hZ_le_β : ∀ s ∈ Icc (a / 2) (2 * b), ‖K_X.starProjection (Z s β)‖ ≤ M_Z :=
    hZ_le_raw hβ hbδ
  have h_sol_Icc : ∀ s ∈ Icc (a / 2) (2 * b),
      P_Y (φSol β s) = φSol β s ∧
      (K_perp s β).starProjection (ψSol β s) = ψSol β s ∧
      ‖φSol β s‖ + ‖ψSol β s‖ ≤ C * deltaBeta β * (1 + |β|) ∧
      L1 (φSol β s) = E₁ s β + N₁ s β (φSol β s) (ψSol β s) ∧
      L2 s β (ψSol β s) - E₂ s β - N₂ s β (φSol β s) (ψSol β s) =
        cSol β s • K_X.starProjection (Z s β) ∧
      (K_perp s β).starProjection (L2 s β (ψSol β s)) =
        (K_perp s β).starProjection (E₂ s β + N₂ s β (φSol β s) (ψSol β s)) ∧
      ∀ φ' ψ' : H,
        P_Y φ' = φ' → (K_perp s β).starProjection ψ' = ψ' →
        ‖φ'‖ + ‖ψ'‖ ≤ 2 * (C * deltaBeta β * (1 + |β|)) →
        L1 φ' = E₁ s β + N₁ s β φ' ψ' →
        (K_perp s β).starProjection (L2 s β ψ') =
          (K_perp s β).starProjection (E₂ s β + N₂ s β φ' ψ') →
        φ' = φSol β s ∧ ψ' = ψSol β s := fun s hs_mem ↦ by
    have hcond : β ≤ βstar ∧ s ∈ Icc (a / 2) (2 * b) := ⟨hβ_le, hs_mem⟩
    have hs : 0 < s := ha2.trans_le hs_mem.1
    have hsδ : s * deltaBeta β ≤ 1 :=
      ((mul_le_mul_of_nonneg_right hs_mem.2 hδ_pos.le).trans hbδ.le).trans (by norm_num)
    let p := (h_fixed hβ_le hs_mem).choose
    obtain ⟨hp1_eq, hp2_eq, hp_bd, hp_eq1, hp_eq2, hp_uniq⟩ :=
      (h_fixed hβ_le hs_mem).choose_spec
    have hp1_Y : p.1 ∈ Y := (hPY_mem _).mp hp1_eq
    have hp2_K : p.2 ∈ K_perp s β := Submodule.starProjection_eq_self_iff.mp hp2_eq
    have hφ_eq : φSol β s = p.1 := by simp only [φSol, hcond, and_self, ↓reduceDIte, p]
    have hψ_eq : ψSol β s = p.2 := by simp only [ψSol, hcond, and_self, ↓reduceDIte, p]
    have hc_eq : cSol β s =
        (‖K_X.starProjection (Z s β)‖ ^ 2)⁻¹ *
          ⟪K_X.starProjection (Z s β),
            L2 s β p.2 - E₂ s β - N₂ s β p.1 p.2⟫_ℝ := by
      simp only [cSol, hcond, and_self, ↓reduceIte, hφ_eq, hψ_eq]
    rw [hφ_eq, hψ_eq]
    have hrem_X : K_X.starProjection (L2 s β p.2 - E₂ s β - N₂ s β p.1 p.2) =
        L2 s β p.2 - E₂ s β - N₂ s β p.1 p.2 :=
      Submodule.starProjection_eq_self_iff.mpr (K_X.sub_mem (K_X.sub_mem
        (hL2_X hs hβ hsδ p.2 (hK_le s β hp2_K)) (hE₂_mem hs hβ hsδ))
        (hN₂_mem hs hβ hsδ hp1_Y (hK_le s β hp2_K)))
    have hv_proj : (K_perp s β).starProjection
        (L2 s β p.2 - E₂ s β - N₂ s β p.1 p.2) = 0 := by
      rw [sub_sub, map_sub, hp_eq2, sub_self]
    have hnz_pos : 0 < ‖K_X.starProjection (Z s β)‖ ^ 2 := hcZ_pos.trans_le (hZ_ge_β s hs_mem)
    have hmult : L2 s β p.2 - E₂ s β - N₂ s β p.1 p.2 =
        cSol β s • K_X.starProjection (Z s β) := by
      rw [hc_eq]; exact eq_smul_proj_z_of_perp_eq_zero K_X (K_perp s β) (Z s β)
        (hK_iff s β) hrem_X hv_proj hnz_pos.ne'
    refine ⟨hp1_eq, hp2_eq, hp_bd.trans_eq (by ring), hp_eq1, hmult, hp_eq2,
      fun φ' ψ' hφ' hψ' hbd' heq1' heq2' ↦ ?_⟩
    have hq_eq := hp_uniq (φ', ψ') hφ' hψ' (hbd'.trans_eq (by ring)) heq1' heq2'
    exact ⟨congrArg Prod.fst hq_eq, congrArg Prod.snd hq_eq⟩
  have hb_dom : 2 * b < 1 / (2 * deltaBeta β) := by
    rw [lt_div_iff₀ (by positivity)]
    calc (2 * b) * (2 * deltaBeta β) = 2 * (2 * b * deltaBeta β) := by ring
      _ < 2 * (1 / 4) := by linarith
      _ < 1 := by norm_num
  have hs_pos : ∀ s ∈ Icc (a / 2) (2 * b), 0 < s := fun _ hs ↦ ha2.trans_le hs.1
  have hs_δ1 : ∀ s ∈ Icc (a / 2) (2 * b), s * deltaBeta β ≤ 1 := fun _ hs ↦
    ((mul_le_mul_of_nonneg_right hs.2 hδ_pos.le).trans hbδ.le).trans (by norm_num)
  have hs_δ_half : ∀ s ∈ Icc (a / 2) (2 * b), s * deltaBeta β < 1 / 2 := fun _ hs ↦
    ((mul_le_mul_of_nonneg_right hs.2 hδ_pos.le).trans_lt hbδ).trans (by norm_num)
  have hPX_sym : ∀ u v : H, ⟪K_X.starProjection u, v⟫_ℝ = ⟪u, K_X.starProjection v⟫_ℝ :=
    inner_starProjection_left_hilbert K_X
  have hPX_idem : ∀ u : H, K_X.starProjection (K_X.starProjection u) = K_X.starProjection u :=
    fun u ↦ Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K_X u)
  have h_c1_Ioo : ∀ t₀ ∈ Ioo (a / 2) (2 * b),
      ContDiffAt ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) t₀ ∧
      ContDiffAt ℝ 1 (cSol β) t₀ := fun t₀ ht₀_Ioo ↦
    hilbert_lyapunov_schmidt_implicit_c1
      hPY_sym hPY_idem hPX_sym hPX_idem ha2 hb_dom ht₀_Ioo
      (fun φ hφ ↦ (hPY_mem _).mpr (hL1Y_mem φ ((hPY_mem _).mp hφ)))
      (fun s ↦ L2 s β) (fun s ↦ (K_perp s β).starProjection)
      (fun s ↦ Z s β) (hZ_c1 hβ)
      (fun s _ ↦ hL2_sym s β)
      (fun s hs u hu ↦ Submodule.starProjection_eq_self_iff.mpr
        (hL2_X (hs_pos s hs) hβ (hs_δ1 s hs) u (Submodule.starProjection_eq_self_iff.mp hu)))
      (LM := LM) (by dsimp only [LM]; positivity)
      (fun s hs u ↦ hL2_norm (hs_pos s hs) hβ u)
      (fun s _ ↦ inner_starProjection_left_hilbert (K_perp s β))
      (fun s _ u ↦ Submodule.starProjection_eq_self_iff.mpr
        (Submodule.starProjection_apply_mem (K_perp s β) u))
      (fun s _ u hu ↦ Submodule.starProjection_eq_self_iff.mpr
        (hK_le s β (Submodule.starProjection_eq_self_iff.mp hu)))
      (fun s _ ↦ starProj_perp_comp_X K_X (K_perp s β) (hK_le s β))
      (fun s _ ↦ starProj_perp_proj_z_eq_zero K_X (K_perp s β) (Z s β)
        (hK_le s β) (hK_orth s β))
      (fun s _ ↦ starProj_perp_orth_proj_z K_X (K_perp s β) (Z s β)
        (hK_le s β) (hK_orth s β))
      (fun s _ ↦ starProj_perp_of_X_orth_z K_X (K_perp s β) (Z s β) (hK_iff s β))
      (fun s hs _ hvX hvK ↦ eq_smul_proj_z_of_perp_eq_zero K_X (K_perp s β) (Z s β)
        (hK_iff s β) hvX hvK (hcZ_pos.trans_le (hZ_ge_β s hs)).ne')
      e₁ he₁_all (lt_max_of_lt_left hC₁) he₁_symm_all hC₂ (hbd₂ hL2)
      hcZ_pos hMZ_pos (R₁ := C * deltaBeta β * (1 + |β|)) (by positivity)
      (lipN := C_N / |Real.log (deltaBeta β)|) (by positivity)
      hZ_ge_β hZ_le_β hc2 (fun s ↦ E₁ s β) (fun s ↦ E₂ s β)
      (fun s hs ↦ (hPY_mem _).mpr (hE₁_mem (hs_pos s hs) hβ (hs_δ1 s hs)))
      (fun s hs ↦ Submodule.starProjection_eq_self_iff.mpr (hE₂_mem (hs_pos s hs) hβ (hs_δ1 s hs)))
      (fun s ↦ N₁ s β) (fun s ↦ N₂ s β)
      (fun s hs {_ _} hφ hψ ↦ (hPY_mem _).mpr
        (hN₁_mem (hs_pos s hs) hβ (hs_δ1 s hs) ((hPY_mem _).mp hφ)
          (Submodule.starProjection_eq_self_iff.mp hψ)))
      (fun s hs {_ _} hφ hψ ↦ Submodule.starProjection_eq_self_iff.mpr
        (hN₂_mem (hs_pos s hs) hβ (hs_δ1 s hs) ((hPY_mem _).mp hφ)
          (Submodule.starProjection_eq_self_iff.mp hψ)))
      (fun s hs {_ _ _ _} h₁ h₂ ↦ hN_bd hβ hs (by linarith) (by linarith))
      (F_full β) (hF_smooth hβ)
      (fun s hs φ ψ ↦ hF_eq (hs_pos s hs) hβ (hs_δ_half s hs) φ ψ)
      (φSol β) (ψSol β) (cSol β)
      (fun s hs ↦ by
        obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := h_sol_Icc s hs
        exact ⟨h1, h2, h3, h4, h5, h7⟩)
  have hIcc_sub : ∀ t ∈ Icc a b, t ∈ Ioo (a / 2) (2 * b) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ h_c1_Ioo t (hIcc_sub t ht),
    fun t ht ↦ (h_c1_Ioo t (hIcc_sub t ht)).1.contDiffWithinAt,
    fun t ht ↦ (h_c1_Ioo t (hIcc_sub t ht)).2.contDiffWithinAt⟩
  have ht_ext : t ∈ Icc (a / 2) (2 * b) := ⟨(hIcc_sub t ht).1.le, (hIcc_sub t ht).2.le⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h_sol_Icc t ht_ext
  refine ⟨(hPY_mem _).mp h1, Submodule.starProjection_eq_self_iff.mp h2, h3, h4, h5, h6,
    fun φ' ψ' hφ' hψ' hbd' heq1' heq2' ↦
      h7 φ' ψ' ((hPY_mem _).mpr hφ') (Submodule.starProjection_eq_self_iff.mpr hψ') ?_
        heq1' heq2'⟩
  have hR : 0 ≤ C * deltaBeta β * (1 + |β|) := by positivity
  linarith

end AbstractHilbertEngine

/-! ### 3. Specialization to `DotH1` and Proposition `\ref{P.nonlinear}` (`m = 2`) -/

private lemma coercive_KktPerp_dotH1 (k : ℕ) (hk : 2 ≤ k) {a b : ℝ}
    (ha2 : 0 < a / 2) (hab2 : a / 2 < 2 * b) :
    ∃ β_L2 < -Real.sqrt 2, ∃ C₂ > 0,
      ∀ {β}, β ≤ β_L2 → ∀ t ∈ Icc (a / 2) (2 * b), ∀ u : DotH1,
        (KktPerp k t β).starProjection u = u →
        ‖u‖ ≤ C₂ * ‖(KktPerp k t β).starProjection (L2StarDotH1 k t β u)‖ := by
  have hb_pos : 0 < b := by linarith
  obtain ⟨β_L2, hβ_L2, C₂, hC₂, hbd₂_sub⟩ := exists_beta_norm_le_mul_L2PerpStar k hk ha2 hab2
  obtain ⟨B_δ, hB_δ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (1 / (4 * b)) (by positivity))
  let β₀ : ℝ := min β_L2 B_δ
  have hβ₀_lt : β₀ < -Real.sqrt 2 := lt_of_le_of_lt (min_le_left _ _) hβ_L2
  refine ⟨β₀, hβ₀_lt, C₂, hC₂, fun {β} hβ_le t ht_mem u hu ↦ ?_⟩
  have hβ' : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ₀_lt
  have ht : 0 < t := ha2.trans_le ht_mem.1
  have htδ : t * deltaBeta β ≤ 1 := by
    have h0 := hB_δ β (hβ_le.trans (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos (deltaBeta_pos hβ')] at h0
    have h1 : t * deltaBeta β ≤ (2 * b) * deltaBeta β :=
      mul_le_mul_of_nonneg_right ht_mem.2 (deltaBeta_pos hβ').le
    have h2 : (2 * b) * deltaBeta β < (2 * b) * (1 / (4 * b)) :=
      mul_lt_mul_of_pos_left h0 (by positivity)
    have h3 : (2 * b) * (1 / (4 * b)) = 1 / 2 := by field_simp [hb_pos.ne']; ring
    linarith
  let ψ : KktPerp k t β := ⟨u, Submodule.starProjection_eq_self_iff.mp hu⟩
  have h := hbd₂_sub (hβ_le.trans (min_le_left _ _)) ht_mem ht hβ' htδ ψ
  rwa [← Submodule.norm_coe ψ, ← Submodule.norm_coe (L2PerpStar k hk ht hβ' htδ ψ),
    L2PerpStar_apply_coe] at h

private lemma exists_MZ_ZktD1p0 {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha2 : 0 < a / 2) (hab2 : a / 2 ≤ 2 * b) :
    ∃ M_Z > 0, ∀ {β}, β < -Real.sqrt 2 → 2 * b * deltaBeta β < 1 / 4 →
      ∀ s ∈ Icc (a / 2) (2 * b), ‖(Xk k).starProjection (ZktD1p0 k s β)‖ ≤ M_Z := by
  obtain ⟨C_Z0, _, hZ_sub⟩ := norm_sq_ZktD1p0_sub_le hk ha2 hab2
  let M_Z : ℝ :=
    Real.sqrt ((k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) + C_Z0 * Real.exp (-2)) + 1
  refine ⟨M_Z, by dsimp only [M_Z]; positivity, fun {β} hβ hbδ s hs_Icc ↦ ?_⟩
  refine (Submodule.norm_starProjection_apply_le (Xk k) _).trans ?_
  have hZ_sq := hZ_sub hβ (hbδ.le.trans (by norm_num)) s hs_Icc
  have h1 : ‖ZktD1p0 k s β‖ ^ 2 ≤
      (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) + C_Z0 * Real.exp (-2) := by
    nlinarith [(abs_le.mp hZ_sq).2, (deltaBeta_lt_exp_neg_two hβ).le]
  exact (Real.le_sqrt_of_sq_le h1).trans (by dsimp only [M_Z]; linarith)

/-- General nonlinear Lyapunov–Schmidt reduction with existence, uniqueness, multiplier
characterization, and `ContDiffAt ℝ 1` / `ContDiffOn ℝ 1` regularity on `[a, b]` for any
orthoprojectable symmetry subspace `Y ≤ X_k`. -/
theorem lyapunov_schmidt_nonlinear_c1 (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (Y : Submodule ℝ DotH1) (P_Y : DotH1 →L[ℝ] DotH1)
    (hPY_mem : ∀ u, P_Y u = u ↔ u ∈ Y) (hPY_range : ∀ u, P_Y u ∈ Y)
    (hPY_sym : ∀ u v : DotH1, ⟪P_Y u, v⟫_ℝ = ⟪u, P_Y v⟫_ℝ)
    (_hY_le : Y ≤ Xk k)
    (hL1Y_mem : ∀ φ ∈ Y, L1StarDotH1 φ ∈ Y)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hL1Y_bd : ∀ φ ∈ Y, ‖φ‖ ≤ C₁ * ‖L1StarDotH1 φ‖)
    (E₁ E₂ : ℝ → ℝ → DotH1)
    (hE₁_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 → E₁ t β ∈ Y)
    (hE₂_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 → E₂ t β ∈ Xk k)
    {C_E : ℝ} (hCE : 0 < C_E)
    (hE_bd : ∀ {β}, β < -Real.sqrt 2 → ∀ {t}, t ∈ Icc (a / 2) (2 * b) →
      ‖E₁ t β‖ + ‖E₂ t β‖ ≤ C_E * deltaBeta β * (1 + |β|))
    (N₁ N₂ : ℝ → ℝ → DotH1 → DotH1 → DotH1)
    (hN₁_zero : ∀ t β, N₁ t β 0 0 = 0) (hN₂_zero : ∀ t β, N₂ t β 0 0 = 0)
    (hN₁_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 →
      ∀ {φ ψ}, φ ∈ Y → ψ ∈ Xk k → N₁ t β φ ψ ∈ Y)
    (hN₂_mem : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β ≤ 1 →
      ∀ {φ ψ}, φ ∈ Y → ψ ∈ Xk k → N₂ t β φ ψ ∈ Xk k)
    (hN_lip : ∀ D > 0, ∃ C_N > 0, ∀ {β}, β < -Real.sqrt 2 →
      ∀ {t}, t ∈ Icc (a / 2) (2 * b) → ∀ {φ₁ ψ₁ φ₂ ψ₂},
        ‖φ₁‖ + ‖ψ₁‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖φ₂‖ + ‖ψ₂‖ ≤ D * deltaBeta β * (1 + |β|) →
        ‖N₁ t β φ₁ ψ₁ - N₁ t β φ₂ ψ₂‖ + ‖N₂ t β φ₁ ψ₁ - N₂ t β φ₂ ψ₂‖ ≤
          (C_N / |Real.log (deltaBeta β)|) * (‖φ₁ - φ₂‖ + ‖ψ₁ - ψ₂‖))
    (F_full : ℝ → ℝ × (DotH1 × DotH1) → DotH1 × DotH1)
    (hF_smooth : ∀ {β}, β < -Real.sqrt 2 →
      ContDiffOn ℝ 1 (F_full β) (Ioo 0 (1 / (2 * deltaBeta β)) ×ˢ Set.univ))
    (hF_eq : ∀ {t β}, 0 < t → β < -Real.sqrt 2 → t * deltaBeta β < 1 / 2 →
      ∀ φ ψ : DotH1, F_full β (t, (φ, ψ)) =
        (L1StarDotH1 φ - E₁ t β - N₁ t β φ ψ,
          L2StarDotH1 k t β ψ - E₂ t β - N₂ t β φ ψ)) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → DotH1) (cSol : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar →
          (∀ t ∈ Icc a b,
            φSol β t ∈ Y ∧
            ψSol β t ∈ KktPerp k t β ∧
            ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
            L1StarDotH1 (φSol β t) = E₁ t β + N₁ t β (φSol β t) (ψSol β t) ∧
            L2StarDotH1 k t β (ψSol β t) - E₂ t β - N₂ t β (φSol β t) (ψSol β t) =
              cSol β t • (Xk k).starProjection (ZktD1p0 k t β) ∧
            (KktPerp k t β).starProjection (L2StarDotH1 k t β (ψSol β t)) =
              (KktPerp k t β).starProjection
                (E₂ t β + N₂ t β (φSol β t) (ψSol β t)) ∧
            ∀ φ' ψ' : DotH1,
              φ' ∈ Y → ψ' ∈ KktPerp k t β →
              ‖φ'‖ + ‖ψ'‖ ≤ C * deltaBeta β * (1 + |β|) →
              L1StarDotH1 φ' = E₁ t β + N₁ t β φ' ψ' →
              (KktPerp k t β).starProjection (L2StarDotH1 k t β ψ') =
                (KktPerp k t β).starProjection (E₂ t β + N₂ t β φ' ψ') →
              φ' = φSol β t ∧ ψ' = ψSol β t) ∧
          (∀ t ∈ Icc a b,
            ContDiffAt ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) t ∧
            ContDiffAt ℝ 1 (cSol β) t) ∧
          ContDiffOn ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) (Icc a b) ∧
          ContDiffOn ℝ 1 (cSol β) (Icc a b) :=
  lyapunov_schmidt_nonlinear_c1_hilbert k hk ha hab Y (Xk k) (KktPerp k) (ZktD1p0 k)
    (fun _ _ _ ↦ mem_KktPerp_iff) P_Y hPY_mem hPY_range hPY_sym
    L1StarDotH1 L1StarDotH1_isSymmetric hL1Y_mem hC₁ hL1Y_bd
    (L2StarDotH1 k) (L2StarDotH1_isSymmetric k)
    (fun ht hβ htδ _ hu ↦ L2StarDotH1_mem_Xk hk ht hβ htδ hu)
    (fun ht hβ u ↦ norm_L2StarDotH1_le k ht hβ u)
    (coercive_KktPerp_dotH1 k hk (by positivity) (by linarith))
    (fun hβ ↦ contDiffOn_ZktD1p0 k hβ)
    (c_Z := (k : ℝ) * 15 * Real.sqrt 3 * Real.pi ^ 2 / 128) (by positivity)
    (norm_sq_starProjection_Xk_ZktD1p0_ge hk (by positivity) (by linarith))
    (exists_MZ_ZktD1p0 hk (by positivity) (by linarith))
    E₁ E₂ hE₁_mem hE₂_mem hCE hE_bd N₁ N₂ hN₁_zero hN₂_zero hN₁_mem hN₂_mem hN_lip
    F_full hF_smooth hF_eq

private def sys2FullResidual (k : ℕ) (β : ℝ) (tw : ℝ × (DotH1 × DotH1)) : DotH1 × DotH1 :=
  let u := U_D1p0 + tw.2.1
  let v := VD1p0 k tw.1 β + tw.2.2
  (u - posPartBilinRiesz u u - β • posPartBilinRiesz u v,
    v - posPartBilinRiesz v v - β • posPartBilinRiesz v u)

private lemma contDiffOn_sys2FullResidual (k : ℕ) {β : ℝ} (hβ : β < -Real.sqrt 2) :
    ContDiffOn ℝ 1 (sys2FullResidual k β)
      (Ioo 0 (1 / (2 * deltaBeta β)) ×ˢ (Set.univ : Set (DotH1 × DotH1))) := by
  let dom := Ioo (0 : ℝ) (1 / (2 * deltaBeta β)) ×ˢ (Set.univ : Set (DotH1 × DotH1))
  have hU_map : ContDiffOn ℝ 1 (fun tw : ℝ × (DotH1 × DotH1) ↦ U_D1p0 + tw.2.1) dom :=
    contDiffOn_const.add
      ((ContinuousLinearMap.fst ℝ DotH1 DotH1).comp
        (ContinuousLinearMap.snd ℝ ℝ (DotH1 × DotH1))).contDiff.contDiffOn
  have hV_base : ContDiffOn ℝ 1 (fun tw : ℝ × (DotH1 × DotH1) ↦ VD1p0 k tw.1 β) dom :=
    (contDiffOn_VD1p0 k hβ).comp contDiffOn_fst fun _ h ↦ h.1
  have hV_map : ContDiffOn ℝ 1 (fun tw : ℝ × (DotH1 × DotH1) ↦ VD1p0 k tw.1 β + tw.2.2) dom :=
    hV_base.add
      ((ContinuousLinearMap.snd ℝ DotH1 DotH1).comp
        (ContinuousLinearMap.snd ℝ ℝ (DotH1 × DotH1))).contDiff.contDiffOn
  have hPB := contDiff_posPartBilinRiesz
  have h_uu : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦ posPartBilinRiesz (U_D1p0 + tw.2.1) (U_D1p0 + tw.2.1))
      dom := hPB.comp_contDiffOn (hU_map.prodMk hU_map)
  have h_uv : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        posPartBilinRiesz (U_D1p0 + tw.2.1) (VD1p0 k tw.1 β + tw.2.2))
      dom := hPB.comp_contDiffOn (hU_map.prodMk hV_map)
  have h_vv : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        posPartBilinRiesz (VD1p0 k tw.1 β + tw.2.2) (VD1p0 k tw.1 β + tw.2.2))
      dom := hPB.comp_contDiffOn (hV_map.prodMk hV_map)
  have h_vu : ContDiffOn ℝ 1
      (fun tw : ℝ × (DotH1 × DotH1) ↦
        posPartBilinRiesz (VD1p0 k tw.1 β + tw.2.2) (U_D1p0 + tw.2.1))
      dom := hPB.comp_contDiffOn (hV_map.prodMk hU_map)
  exact ((hU_map.sub h_uu).sub ((contDiffOn_const (c := β)).smul h_uv)).prodMk
    ((hV_map.sub h_vv).sub ((contDiffOn_const (c := β)).smul h_vu))

/-- Proposition `\ref{P.nonlinear}` (`arXiv:2411.07951`, L1143–1153): for fixed `k ≥ 2` and
`0 < a < b`, there exist `βstar < -√2`, `C > 0`, and `C¹` solution maps `(φSol, ψSol, cSol)`
solving the projected nonlinear Lyapunov–Schmidt system `\eqref{E.nonlinearProjected}` uniquely
in the `C δ_β (1 + |β|)` ball on `[a, b]`. -/
theorem prop_nonlinear (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → DotH1) (cSol : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar →
          (∀ t ∈ Icc a b,
            φSol β t ∈ Xk k ∧
            ψSol β t ∈ KktPerp k t β ∧
            ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
            L1StarDotH1 (φSol β t) = E1Star k t β + N1Star k t β (φSol β t) (ψSol β t) ∧
            L2StarDotH1 k t β (ψSol β t) - E2Star k t β -
              N2Star k t β (φSol β t) (ψSol β t) =
              cSol β t • (Xk k).starProjection (ZktD1p0 k t β) ∧
            (KktPerp k t β).starProjection (L2StarDotH1 k t β (ψSol β t)) =
              (KktPerp k t β).starProjection
                (E2Star k t β + N2Star k t β (φSol β t) (ψSol β t)) ∧
            ∀ φ' ψ' : DotH1,
              φ' ∈ Xk k → ψ' ∈ KktPerp k t β →
              ‖φ'‖ + ‖ψ'‖ ≤ C * deltaBeta β * (1 + |β|) →
              L1StarDotH1 φ' = E1Star k t β + N1Star k t β φ' ψ' →
              (KktPerp k t β).starProjection (L2StarDotH1 k t β ψ') =
                (KktPerp k t β).starProjection (E2Star k t β + N2Star k t β φ' ψ') →
              φ' = φSol β t ∧ ψ' = ψSol β t) ∧
          (∀ t ∈ Icc a b,
            ContDiffAt ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) t ∧
            ContDiffAt ℝ 1 (cSol β) t) ∧
          ContDiffOn ℝ 1 (fun s ↦ (φSol β s, ψSol β s)) (Icc a b) ∧
          ContDiffOn ℝ 1 (cSol β) (Icc a b) := by
  have ha2 : 0 < a / 2 := by positivity
  have hab2 : a / 2 < 2 * b := by linarith
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_le_mul_L1Star k hk
  obtain ⟨C_E, hCE, hE_bd⟩ := prop_error_star k hk ha2 hab2
  have hbd₁' : ∀ φ ∈ Xk k, ‖φ‖ ≤ C₁ * ‖L1StarDotH1 φ‖ := fun φ hφ ↦ by
    let u : Xk k := ⟨φ, hφ⟩
    have h := hbd₁ u
    rwa [← Submodule.norm_coe u, ← Submodule.norm_coe (L1Star k u), L1Star_apply] at h
  exact lyapunov_schmidt_nonlinear_c1 k hk ha hab (Xk k) (Xk k).starProjection
    (fun _ ↦ Submodule.starProjection_eq_self_iff)
    (Submodule.starProjection_apply_mem (Xk k))
    (inner_starProjection_left (Xk k)) le_rfl
    (fun _ hφ ↦ L1StarDotH1_mem_Xk hφ) hC₁ hbd₁'
    (fun t β ↦ E1Star k t β) (fun t β ↦ E2Star k t β)
    (fun _ _ htδ ↦ E1Star_mem_Xk hk htδ) (fun _ _ htδ ↦ E2Star_mem_Xk hk htδ)
    hCE hE_bd
    (fun t β φ ψ ↦ N1Star k t β φ ψ) (fun t β φ ψ ↦ N2Star k t β φ ψ)
    (fun t β ↦ N1Star_zero k t β) (fun t β ↦ N2Star_zero k t β)
    (fun {_ _} _ _ htδ {_ _} hφ hψ ↦ N1Star_mem_Xk hk htδ hφ hψ)
    (fun {_ _} _ _ htδ {_ _} hφ hψ ↦ N2Star_mem_Xk hk htδ hφ hψ)
    (fun D hD ↦ norm_N1Star_N2Star_sub_le k hk hD ha2 hab2)
    (sys2FullResidual k)
    (fun hβ ↦ contDiffOn_sys2FullResidual k hβ)
    (fun ht hβ _ φ ψ ↦ Prod.ext (L1StarDotH1_sub_E1Star_sub_N1Star k ht hβ φ ψ).symm
      (L2StarDotH1_sub_E2Star_sub_N2Star k ht hβ φ ψ).symm)

end Papers.arxiv_2411_07951
