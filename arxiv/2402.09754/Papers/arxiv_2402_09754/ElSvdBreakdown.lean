module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09754.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Finite-Sample Breakdown of Standard SVD and Element-wise Loss SVD

This module formalizes `Proposition 1` (`\label{thm:bd_svd}`) and `Theorem 2` (`\label{thm:bd_rho}`)
from Han, Kim, and Jung, *"Robust SVD Made Easy: A fast and reliable algorithm for large-scale
data analysis"* (`arXiv:2402.09754v1`), together with the full-rank boundary phenomenon (`R = n`
or `R = p`) and `argmin`-attainment sharpness for `Equation (4)`.

## Main declarations

* `Papers.«arxiv-2402.09754».exists_unit_supported_orthogonal_of_finrank_lt`: existence of a unit
  vector orthogonal to an `R`-dimensional subspace (`R < d`) supported on at most `R + 1`
  coordinates.
* `Papers.«arxiv-2402.09754».subspaceAngle_ge_arcsin_sqrt_one_sub_of_unit_orthogonal_close`: lower
  bound on `subspaceAngle U W` whenever `W` contains a unit vector nearly aligned with a unit
  vector in `Uᗮ`.
* `Papers.«arxiv-2402.09754».elSvdSubspaces_left_breakdown_of_exists_min`,
  `Papers.«arxiv-2402.09754».elSvdSubspaces_right_breakdown_of_exists_min`,
  `Papers.«arxiv-2402.09754».elSvdSubspaces_left_breakdown`,
  `Papers.«arxiv-2402.09754».elSvdSubspaces_right_breakdown`: `Theorem 2` (`\label{thm:bd_rho}`),
  establishing `(k, 1) ∈ BP(U_R^ρ; X)` (`k ≤ R + 1`), `bp_row(U_R^ρ; X) ≤ R + 1`,
  `bp_col(U_R^ρ; X) = 1`, and the dual right-subspace breakdown bounds under coercive
  element-wise losses `ρ_{ij}` and sphere-bounded regularizers `P₁, P₂`.
* `Papers.«arxiv-2402.09754».leftSingularSubspace_breakdown`,
  `Papers.«arxiv-2402.09754».rightSingularSubspace_breakdown`: `Proposition 1`
  (`\label{thm:bd_svd}`), establishing the corresponding breakdown bounds for standard SVD
  singular subspaces `U_R` and `V_R`.
* `Papers.«arxiv-2402.09754».no_breakdown_of_rank_eq_dim`: full-rank boundary theorem showing
  that when `R = n` (resp. `R = p`), every subspace statistic in `Gr(n, n)` (resp. `Gr(p, p)`)
  has `bpRow = ⊤`, `bpCol = ⊤`, and empty `blockBreakdownPoints`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open TauCeti.finiteGrassmannian Filter

namespace Papers.arxiv_2402_09754

noncomputable section

/-! ### 1. Sparse Orthogonal Witness & Subspace-Angle Lower Bound -/

section OrthogonalWitness

/-- For any `U : TauCeti.finiteGrassmannian ℝ R d` with `R < d`, there exists a unit vector
`w ∈ U.toEuclideanᗮ` whose coordinate support `{i : Fin d | w.ofLp i ≠ 0}` has cardinality at most
`R + 1`. -/
theorem exists_unit_supported_orthogonal_of_finrank_lt {R d : ℕ} (hRd : R < d)
    (U : TauCeti.finiteGrassmannian ℝ R d) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ w ∈ U.toEuclideanᗮ ∧
      (Finset.univ.filter fun i : Fin d ↦ w.ofLp i ≠ 0).card ≤ R + 1 := by
  classical
  have hR1 : R + 1 ≤ d := Nat.succ_le_of_lt hRd
  let ι : Fin (R + 1) → Fin d := Fin.castLE hR1
  let b : Fin (R + 1) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ EuclideanSpace.single (ι m) (1 : ℝ)
  have hb_orth : Orthonormal ℝ b := by
    refine orthonormal_iff_ite.2 fun m₁ m₂ ↦ ?_
    simp only [b, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    by_cases h : m₁ = m₂
    · subst h; simp
    · have hne : ι m₁ ≠ ι m₂ := (Fin.castLE_injective hR1).ne h
      rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = ι m₁
      · subst hi; simp [Ne.symm hne]
      · simp [hi]
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range b)
  have hE_dim : Module.finrank ℝ E = R + 1 := by
    rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin]
  let f : E →ₗ[ℝ] U.toEuclidean :=
    (Submodule.orthogonalProjectionOnto U.toEuclidean).toLinearMap.comp E.subtype
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hsum := LinearMap.finrank_range_add_finrank_ker f
    rw [hbot, finrank_bot, add_zero, hE_dim] at hsum
    have hle := Submodule.finrank_le (LinearMap.range f)
    rw [finrank_toEuclidean U] at hle
    omega
  obtain ⟨y, hy_ker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hy_ker
  have hy_orth : (y : EuclideanSpace ℝ (Fin d)) ∈ U.toEuclideanᗮ :=
    (Submodule.orthogonalProjectionOnto_eq_zero_iff).1 hy_ker
  have hy_norm : 0 < ‖(y : EuclideanSpace ℝ (Fin d))‖ :=
    norm_pos_iff.2 (Submodule.coe_eq_zero.not.2 hy0)
  let w : EuclideanSpace ℝ (Fin d) :=
    (‖(y : EuclideanSpace ℝ (Fin d))‖⁻¹ : ℝ) • (y : EuclideanSpace ℝ (Fin d))
  refine ⟨w, ?_, Submodule.smul_mem _ _ hy_orth, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hy_norm.le),
      inv_mul_cancel₀ hy_norm.ne']
  · have hwE : w ∈ E := Submodule.smul_mem _ _ y.2
    have hsupp : (Finset.univ.filter fun i : Fin d ↦ w.ofLp i ≠ 0) ⊆
        Finset.image ι Finset.univ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_contra hnot
      have hzero : ∀ z ∈ E, z.ofLp i = 0 := by
        intro z hz
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hz
        rintro _ ⟨m, rfl⟩
        have hne : i ≠ ι m :=
          fun heq ↦ hnot (Finset.mem_image.2 ⟨m, Finset.mem_univ m, heq.symm⟩)
        simp [b, hne]
      exact hi.2 (hzero w hwE)
    exact (Finset.card_le_card hsupp).trans (Finset.card_image_le.trans (by simp))

/-- If `w ∈ U.toEuclideanᗮ` is a unit vector and `W` contains a unit vector `w₁` satisfying
`1 - δ ≤ |⟪w₁, w⟫_ℝ|` (`δ ≤ 1 / 2`), then
`Real.arcsin (√(1 - 2 * δ)) ≤ subspaceAngle U W`. -/
theorem subspaceAngle_ge_arcsin_sqrt_one_sub_of_unit_orthogonal_close {R d : ℕ}
    (U W : TauCeti.finiteGrassmannian ℝ R d)
    {w w₁ : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (hwU : w ∈ U.toEuclideanᗮ)
    (hw₁ : ‖w₁‖ = 1) (hw₁W : w₁ ∈ W.toEuclidean)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (hclose : 1 - δ ≤ |⟪w₁, w⟫_ℝ|) :
    Real.arcsin (√(1 - 2 * δ)) ≤ subspaceAngle U W := by
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hw₁w₁ : ⟪w₁, w₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
  let r : EuclideanSpace ℝ (Fin d) := w₁ - (⟪w, w₁⟫_ℝ) • w
  have hr_sq : ‖r‖ ^ 2 = 1 - ⟪w, w₁⟫_ℝ ^ 2 := by
    simp only [r, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hw₁w₁, hww, real_inner_comm w₁ w]
    ring
  have habs_sq : (1 - δ) ^ 2 ≤ ⟪w, w₁⟫_ℝ ^ 2 := by
    rw [real_inner_comm w₁ w, ← sq_abs ⟪w₁, w⟫_ℝ]
    exact pow_le_pow_left₀ (by linarith [hδ]) hclose 2
  have hr_le : ‖r‖ ^ 2 ≤ 2 * δ := by
    nlinarith [sq_nonneg δ]
  have hprojU : ‖U.toEuclidean.starProjection w₁‖ ≤ ‖r‖ := by
    have hself := real_inner_self_eq_norm_sq (U.toEuclidean.starProjection w₁)
    have hadj : ⟪U.toEuclidean.starProjection w₁, U.toEuclidean.starProjection w₁⟫_ℝ =
        ⟪w₁, U.toEuclidean.starProjection w₁⟫_ℝ := by
      have horth_proj :
          ⟪U.toEuclidean.starProjection w₁, w₁ - U.toEuclidean.starProjection w₁⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal U.toEuclidean (w₁ - U.toEuclidean.starProjection w₁)).1
          (Submodule.sub_starProjection_mem_orthogonal w₁) _
          (Submodule.starProjection_apply_mem U.toEuclidean w₁)
      rw [inner_sub_right, real_inner_comm w₁ _] at horth_proj
      linarith
    have horth_w : ⟪w, U.toEuclidean.starProjection w₁⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal U.toEuclidean w).1 hwU _
        (Submodule.starProjection_apply_mem U.toEuclidean w₁)
    have hinner_r : ⟪w₁, U.toEuclidean.starProjection w₁⟫_ℝ =
        ⟪r, U.toEuclidean.starProjection w₁⟫_ℝ := by
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real, horth_w, mul_zero,
        sub_zero]
    by_cases hp0 : ‖U.toEuclidean.starProjection w₁‖ = 0
    · rw [hp0]; exact norm_nonneg _
    · have hsq : ‖U.toEuclidean.starProjection w₁‖ ^ 2 ≤
          ‖r‖ * ‖U.toEuclidean.starProjection w₁‖ := by
        rw [← hself, hadj, hinner_r]
        exact real_inner_le_norm _ _
      exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0))
  have hpyth : ‖U.toEuclidean.starProjection w₁‖ ^ 2 +
      ‖U.toEuclideanᗮ.starProjection w₁‖ ^ 2 = 1 := by
    have h := U.toEuclidean.norm_sq_eq_add_norm_sq_starProjection w₁
    rw [hw₁, one_pow] at h
    exact h.symm
  have hproj_orth_sq : 1 - 2 * δ ≤ ‖U.toEuclideanᗮ.starProjection w₁‖ ^ 2 := by
    have h1 : ‖U.toEuclidean.starProjection w₁‖ ^ 2 ≤ ‖r‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hprojU 2
    linarith
  have hgap : √(1 - 2 * δ) ≤ gapDist U W := by
    rw [gapDist_comm]
    have hle := (Submodule.directedProjectionGap_le_iff W.toEuclidean U.toEuclidean
      (gapDist_nonneg W U)).1 (gapDist_eq_directedProjectionGap W U).ge w₁ hw₁W
    rw [hw₁, mul_one] at hle
    exact (Real.sqrt_le_iff.2 ⟨norm_nonneg _, hproj_orth_sq⟩).trans hle
  rw [subspaceAngle_def]
  exact Real.arcsin_le_arcsin hgap

private lemma pi_div_two_sub_lt_arcsin_sqrt_one_sub_two_mul {ε : ℝ} (hε : 0 < ε) :
    let δ : ℝ := min (1 / 2) ((Real.sin (min (Real.pi / 4) (ε / 2))) ^ 2 / 4)
    Real.pi / 2 - ε < Real.arcsin (√(1 - 2 * δ)) := by
  intro δ
  set α : ℝ := min (Real.pi / 4) (ε / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le : α ≤ Real.pi / 4 := min_le_left _ _
  have hα_lt_pi : α < Real.pi := hα_le.trans_lt (by linarith [Real.pi_pos])
  have hα_le_half_pi : α ≤ Real.pi / 2 := hα_le.trans (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  have hsin_sq : Real.sin α ^ 2 ≤ 1 / 2 := by
    have h1 : Real.sin α ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) hα_le
    rw [Real.sin_pi_div_four] at h1
    have h2 : Real.sin α ^ 2 ≤ (√2 / 2) ^ 2 := pow_le_pow_left₀ hsin_pos.le h1 2
    have hsq2 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hδ_le2 : δ ≤ Real.sin α ^ 2 / 4 := min_le_right _ _
  have hcos_nonneg : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα_le_half_pi⟩
  have h12δ : Real.cos α ≤ √(1 - 2 * δ) := by
    rw [Real.le_sqrt hcos_nonneg (by linarith)]
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  have harcsin_ge : Real.pi / 2 - α ≤ Real.arcsin (√(1 - 2 * δ)) := by
    have hle := Real.arcsin_le_arcsin h12δ
    rwa [← Real.sin_pi_div_two_sub,
      Real.arcsin_sin (by linarith) (by linarith)] at hle
  have hα_le_eps : α ≤ ε / 2 := min_le_right _ _
  linarith

private def breakdownPerturbationDelta (ε : ℝ) : ℝ :=
  min (1 / 2) ((Real.sin (min (Real.pi / 4) (ε / 2))) ^ 2 / 4)

private lemma breakdownPerturbationDelta_props {ε : ℝ} (hε : 0 < ε) :
    0 < breakdownPerturbationDelta ε ∧ breakdownPerturbationDelta ε ≤ 1 / 2 ∧
      Real.pi / 2 - ε < Real.arcsin (√(1 - 2 * breakdownPerturbationDelta ε)) := by
  dsimp only [breakdownPerturbationDelta]
  have hsin_pos : 0 < Real.sin (min (Real.pi / 4) (ε / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min (by positivity) (by positivity))
      ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))
  exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _,
    pi_div_two_sub_lt_arcsin_sqrt_one_sub_two_mul hε⟩

private lemma left_breakdown_summary_of_breaksDownAtBlock {n p R : ℕ}
    {Ustat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R n}
    {X : Matrix (Fin n) (Fin p) ℝ} {S : Finset (Fin n)}
    (hS_ne : S.Nonempty) (hsupp_le : S.card ≤ R + 1)
    (hbd_blk : BreaksDownAtBlock Ustat X S.card 1) :
    (∃ k ≤ R + 1, (k, 1) ∈ blockBreakdownPoints Ustat X) ∧
      bpRow Ustat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧ bpCol Ustat X = 1 ∧
      1 ≤ rowBreakdownPoint Ustat X ∧ rowBreakdownPoint Ustat X ≤ R + 1 ∧
      colBreakdownPoint Ustat X = 1 := by
  have hS_pos : 1 ≤ S.card := Finset.card_pos.2 hS_ne
  have hS_le_n : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero fun hp0 ↦ by
    subst hp0; rw [breaksDownAtBlock_iff_forall] at hbd_blk
    obtain ⟨Z, _, hgt⟩ := hbd_blk 1 zero_lt_one
    rw [Subsingleton.elim Z X, subspaceAngle_self] at hgt
    linarith [Real.pi_pos, Real.two_le_pi]
  obtain ⟨⟨k, l⟩, hkl_mem, hkl_le⟩ :=
    exists_isBlockBreakdownPoint_le_of_breaksDownAtBlock hS_pos hS_le_n le_rfl hp_pos hbd_blk
  have hl1 : l = 1 := Nat.le_antisymm hkl_le.2 hkl_mem.1.2.2.1
  subst hl1
  have hk_le : k ≤ R + 1 := hkl_le.1.trans hsupp_le
  have hbp_col : bpCol Ustat X = 1 :=
    bpCol_eq_one_of_mem_blockBreakdownPoints ⟨k, hkl_mem.1.1, hkl_mem.1.2.1, hkl_mem⟩
  have hbp_row_le : bpRow Ustat X ≤ ((R + 1 : ℕ) : ℕ∞) := by
    have hrow : BreaksDownAtRows Ustat X k :=
      (breaksDownAtRows_iff_block Ustat X k).2
        (breaksDownAtBlock_mono le_rfl hp_pos (hkl_mem.2.1 k 1 le_rfl le_rfl))
    have hle_k : bpRow Ustat X ≤ (k : ℕ∞) :=
      sInf_le (Set.mem_image_of_mem _ ⟨hkl_mem.1.1, hkl_mem.1.2.1, hrow⟩)
    exact hle_k.trans (Nat.cast_le.2 hk_le)
  have hrow_nat_pos : 1 ≤ rowBreakdownPoint Ustat X := by
    rw [rowBreakdownPoint_def]
    by_cases htop : bpRow Ustat X = ⊤
    · rw [htop] at hbp_row_le; exact absurd hbp_row_le (by simp)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hm, ENat.toNat_natCast]
      exact ((bpRow_eq_coe_iff_minimal Ustat X m).1 hm.symm).1.1
  have hrow_nat_le : rowBreakdownPoint Ustat X ≤ R + 1 := by
    rw [rowBreakdownPoint_def]
    by_cases htop : bpRow Ustat X = ⊤
    · rw [htop] at hbp_row_le; exact absurd hbp_row_le (by simp)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hm, ENat.toNat_natCast]; exact Nat.cast_le.1 (hm ▸ hbp_row_le)
  exact ⟨⟨k, hk_le, hkl_mem⟩, hbp_row_le, hbp_col, hrow_nat_pos, hrow_nat_le,
    by rw [colBreakdownPoint_def, hbp_col]; rfl⟩

private lemma right_breakdown_summary_of_breaksDownAtBlock {n p R : ℕ}
    {Vstat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R p}
    {X : Matrix (Fin n) (Fin p) ℝ} {S : Finset (Fin p)}
    (hS_ne : S.Nonempty) (hsupp_le : S.card ≤ R + 1)
    (hbd_blk : BreaksDownAtBlock Vstat X 1 S.card) :
    (∃ l ≤ R + 1, (1, l) ∈ blockBreakdownPoints Vstat X) ∧
      bpRow Vstat X = 1 ∧ bpCol Vstat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      rowBreakdownPoint Vstat X = 1 ∧ 1 ≤ colBreakdownPoint Vstat X ∧
      colBreakdownPoint Vstat X ≤ R + 1 := by
  have hS_pos : 1 ≤ S.card := Finset.card_pos.2 hS_ne
  have hS_le_p : S.card ≤ p := (Finset.card_le_univ S).trans (by simp)
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by
    subst hn0; rw [breaksDownAtBlock_iff_forall] at hbd_blk
    obtain ⟨Z, _, hgt⟩ := hbd_blk 1 zero_lt_one
    rw [Subsingleton.elim Z X, subspaceAngle_self] at hgt
    linarith [Real.pi_pos, Real.two_le_pi]
  obtain ⟨⟨k, l⟩, hkl_mem, hkl_le⟩ :=
    exists_isBlockBreakdownPoint_le_of_breaksDownAtBlock le_rfl hn_pos hS_pos hS_le_p hbd_blk
  have hk1 : k = 1 := Nat.le_antisymm hkl_le.1 hkl_mem.1.1
  subst hk1
  have hl_le : l ≤ R + 1 := hkl_le.2.trans hsupp_le
  have hbp_row : bpRow Vstat X = 1 :=
    bpRow_eq_one_of_mem_blockBreakdownPoints ⟨l, hkl_mem.1.2.2.1, hkl_mem.1.2.2.2, hkl_mem⟩
  have hbp_col_le : bpCol Vstat X ≤ ((R + 1 : ℕ) : ℕ∞) := by
    have hcol : BreaksDownAtCols Vstat X l :=
      (breaksDownAtCols_iff_block Vstat X l).2
        (breaksDownAtBlock_mono hn_pos le_rfl (hkl_mem.2.1 1 l le_rfl le_rfl))
    have hle_l : bpCol Vstat X ≤ (l : ℕ∞) :=
      sInf_le (Set.mem_image_of_mem _ ⟨hkl_mem.1.2.2.1, hkl_mem.1.2.2.2, hcol⟩)
    exact hle_l.trans (Nat.cast_le.2 hl_le)
  have hcol_nat_pos : 1 ≤ colBreakdownPoint Vstat X := by
    rw [colBreakdownPoint_def]
    by_cases htop : bpCol Vstat X = ⊤
    · rw [htop] at hbp_col_le; exact absurd hbp_col_le (by simp)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hm, ENat.toNat_natCast]
      exact ((bpCol_eq_coe_iff_minimal Vstat X m).1 hm.symm).1.1
  have hcol_nat_le : colBreakdownPoint Vstat X ≤ R + 1 := by
    rw [colBreakdownPoint_def]
    by_cases htop : bpCol Vstat X = ⊤
    · rw [htop] at hbp_col_le; exact absurd hbp_col_le (by simp)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hm, ENat.toNat_natCast]; exact Nat.cast_le.1 (hm ▸ hbp_col_le)
  exact ⟨⟨l, hl_le, hkl_mem⟩, hbp_row, hbp_col_le,
    by rw [rowBreakdownPoint_def, hbp_row]; rfl, hcol_nat_pos, hcol_nat_le⟩

end OrthogonalWitness

/-! ### 2. Element-wise Loss SVD (`Theorem 2`, `\label{thm:bd_rho}`) -/

section ElSvdBreakdown

/-- Coercive, nonnegative, lower-semicontinuous element-wise loss family
`ρ : Fin n → Fin p → ℝ → ℝ`. -/
structure IsCoerciveElementwiseLoss {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ) : Prop where
  /-- Lower semicontinuity of each component loss `ρ_{ij}`. -/
  lsc : ∀ i j, LowerSemicontinuous (ρ i j)
  /-- Nonnegativity of each component loss `ρ_{ij}`. -/
  nonneg : ∀ i j z, 0 ≤ ρ i j z
  /-- Divergent coercivity `ρ_{ij}(z) → ∞` as `|z| → ∞`. -/
  coercive : ∀ i j (M : ℝ), ∃ B : ℝ, ∀ z : ℝ, B ≤ |z| → M ≤ ρ i j z

/-- Regularizer hypothesis on unit spheres `S^{n-1}` and `S^{p-1}` (`Theorem 2`): lower
semicontinuity and upper boundedness on each unit sphere (sphere lower boundedness then holds
automatically by compactness). -/
structure IsBoundedSphereRegularizers {n p : ℕ}
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ) : Prop where
  /-- Lower semicontinuity of `P₁` on the unit sphere `S^{n-1}`. -/
  lsc_P1 : LowerSemicontinuousOn P1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  /-- Upper bound on `P₁` over the unit sphere. -/
  upper_P1 : ∃ B1 : ℝ, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → P1 u ≤ B1
  /-- Lower semicontinuity of `P₂` on the unit sphere `S^{p-1}`. -/
  lsc_P2 : LowerSemicontinuousOn P2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
  /-- Upper bound on `P₂` over the unit sphere. -/
  upper_P2 : ∃ B2 : ℝ, ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → P2 v ≤ B2

private lemma exists_sphere_lower_bound {d : ℕ} (hd : 0 < d)
    {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlsc : LowerSemicontinuousOn P (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∃ L : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → L ≤ P u := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [e₀]
  obtain ⟨u₀, _, hu₀_min⟩ := hlsc.exists_isMinOn ⟨e₀, he₀⟩ (isCompact_sphere _ _)
  exact ⟨P u₀, fun u hu ↦ hu₀_min (by simpa [Metric.mem_sphere, dist_zero_right] using hu)⟩

private lemma exists_coord_abs_ge_inv_sqrt {d : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    ∃ i : Fin d, 1 / √(d : ℝ) ≤ |u.ofLp i| := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  by_contra hall; push Not at hall
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd_pos
  have hsum : ∑ i : Fin d, u.ofLp i ^ 2 < 1 := by
    calc ∑ i : Fin d, u.ofLp i ^ 2
        < ∑ _i : Fin d, (1 / √(d : ℝ)) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
            rw [← sq_abs]
            exact sq_lt_sq.2 (by rw [abs_of_pos (one_div_pos.2 hsqrt_pos), abs_abs]; exact hall i)
      _ = (d : ℝ) * (1 / (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div_pow,
            Real.sq_sqrt hd_pos.le]
      _ = 1 := mul_one_div_cancel hd_pos.ne'
  have hnorm_sq : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by
    have hn := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  linarith

private lemma exists_coord_sub_gt_of_inner_lt {d : ℕ} (hd : 0 < d)
    {w u : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    {δ c₀ a Bmax : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hc₀ : 0 < c₀) (hBmax : 0 ≤ Bmax)
    (hcd : c₀ * δ = √(d : ℝ) * Bmax + 1) (hfar : |⟪u, w⟫_ℝ| < 1 - δ) :
    ∃ i : Fin d, Bmax < |c₀ * w.ofLp i - a * u.ofLp i| := by
  have hsq : ‖c₀ • w - a • u‖ ^ 2 = c₀ ^ 2 - 2 * c₀ * a * ⟪w, u⟫_ℝ + a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (c₀ • w - a • u)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw, hu, one_pow, mul_one]
    rw [real_inner_comm u w]
    ring
  have hbound_prod : 2 * c₀ * a * ⟪w, u⟫_ℝ ≤ 2 * (c₀ * (1 - δ)) * |a| := by
    calc 2 * c₀ * a * ⟪w, u⟫_ℝ
        ≤ |2 * c₀ * a * ⟪w, u⟫_ℝ| := le_abs_self _
      _ = 2 * c₀ * |a| * |⟪u, w⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos hc₀, real_inner_comm w u]
      _ ≤ 2 * c₀ * |a| * (1 - δ) := mul_le_mul_of_nonneg_left hfar.le (by positivity)
      _ = 2 * (c₀ * (1 - δ)) * |a| := by ring
  have hsq_ge : (c₀ * δ) ^ 2 < ‖c₀ • w - a • u‖ ^ 2 := by
    have h1 : (c₀ * δ) ^ 2 + (|a| - c₀ * (1 - δ)) ^ 2 =
        c₀ ^ 2 - 2 * (c₀ * (1 - δ)) * |a| + |a| ^ 2 - 2 * c₀ ^ 2 * δ * (1 - δ) := by ring
    rw [sq_abs] at h1
    have h2 : 0 ≤ (|a| - c₀ * (1 - δ)) ^ 2 := sq_nonneg _
    have h3 : 0 < 2 * c₀ ^ 2 * δ * (1 - δ) := by
      have : 0 < 1 - δ := by linarith
      positivity
    linarith
  have hpos_cd : 0 < c₀ * δ := by positivity
  have hlt : c₀ * δ < ‖c₀ • w - a • u‖ :=
    (pow_lt_pow_iff_left₀ hpos_cd.le (norm_nonneg _) two_ne_zero).1 hsq_ge
  have hfar_vec : √(d : ℝ) * Bmax < ‖c₀ • w - a • u‖ := by linarith
  have hpos_norm : 0 < ‖c₀ • w - a • u‖ :=
    (mul_nonneg (Real.sqrt_nonneg _) hBmax).trans_lt hfar_vec
  have hunit : ‖(‖c₀ • w - a • u‖⁻¹ : ℝ) • (c₀ • w - a • u)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hpos_norm.le),
      inv_mul_cancel₀ hpos_norm.ne']
  obtain ⟨i₀, hi₀⟩ := exists_coord_abs_ge_inv_sqrt hd _ hunit
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hpos_norm)] at hi₀
  refine ⟨i₀, ?_⟩
  have h1 : ‖c₀ • w - a • u‖ / √(d : ℝ) ≤ |c₀ * w.ofLp i₀ - a * u.ofLp i₀| := by
    rw [div_eq_mul_inv]
    simpa [one_div, mul_inv_cancel_left₀ hpos_norm.ne', PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] using (mul_le_mul_of_nonneg_left hi₀ hpos_norm.le)
  have h2 : Bmax < ‖c₀ • w - a • u‖ / √(d : ℝ) :=
    (lt_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hd))).2
      (by simpa [mul_comm] using hfar_vec)
  exact h2.trans_le h1

private lemma elSvdStepChoice_isMinOn {n p k : ℕ}
    {ρ : Fin n → Fin p → ℝ → ℝ} (hρ : IsCoerciveElementwiseLoss ρ)
    {P1 : EuclideanSpace ℝ (Fin n) → ℝ} {P2 : EuclideanSpace ℝ (Fin p) → ℝ}
    (hReg : IsBoundedSphereRegularizers P1 P2)
    (X : Matrix (Fin n) (Fin p) ℝ) (hkn : k < n) (hkp : k < p)
    (uPrev : Fin k → EuclideanSpace ℝ (Fin n)) (vPrev : Fin k → EuclideanSpace ℝ (Fin p)) :
    IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      elSvdObjective X ρ P1 P2 t.1 t.2.1 t.2.2) (elSvdFeasible uPrev vPrev)
      (elSvdStepChoice ρ P1 P2 X hkn hkp uPrev vPrev) := by
  classical
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le k) hkp
  have hex : ∃ t ∈ elSvdFeasible uPrev vPrev,
      IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        elSvdObjective X ρ P1 P2 t.1 t.2.1 t.2.2) (elSvdFeasible uPrev vPrev) t := by
    obtain ⟨u₀, hu₀_norm, hu₀_orth⟩ := exists_unit_orthogonal_of_finrank_lt hkn uPrev
    obtain ⟨v₀, hv₀_norm, hv₀_orth⟩ := exists_unit_orthogonal_of_finrank_lt hkp vPrev
    let t₀ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) := (0, u₀, v₀)
    have ht₀_mem : t₀ ∈ elSvdFeasible uPrev vPrev :=
      ⟨le_rfl, hu₀_norm, hv₀_norm, hu₀_orth, hv₀_orth⟩
    let J : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → ℝ :=
      fun t ↦ elSvdObjective X ρ P1 P2 t.1 t.2.1 t.2.2
    obtain ⟨L1, hL1⟩ := exists_sphere_lower_bound hn_pos hReg.lsc_P1
    obtain ⟨L2, hL2⟩ := exists_sphere_lower_bound hp_pos hReg.lsc_P2
    let M0 : ℝ := J t₀ - L1 - L2
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn_pos
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 hp_pos
    have hB_ex : ∀ i j, ∃ B : ℝ, ∀ z : ℝ, B ≤ |z| → M0 + 1 ≤ ρ i j z :=
      fun i j ↦ hρ.coercive i j (M0 + 1)
    obtain ⟨Bmax, hBmax_nonneg, hBmax_ge⟩ :
        ∃ Bmax : ℝ, 0 ≤ Bmax ∧ ∀ i j, Classical.choose (hB_ex i j) ≤ Bmax := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun q : Fin n × Fin p ↦
        max 0 (Classical.choose (hB_ex q.1 q.2)), ?_, fun i j ↦ ?_⟩
      · exact (le_max_left 0 _).trans (Finset.le_sup'
          (f := fun q : Fin n × Fin p ↦ max 0 (Classical.choose (hB_ex q.1 q.2)))
          (Finset.mem_univ (Classical.arbitrary _)))
      · exact (le_max_right 0 _).trans (Finset.le_sup'
          (f := fun q : Fin n × Fin p ↦ max 0 (Classical.choose (hB_ex q.1 q.2)))
          (Finset.mem_univ (i, j)))
    obtain ⟨Xmax, hXmax_nonneg, hXmax_ge⟩ :
        ∃ Xmax : ℝ, 0 ≤ Xmax ∧ ∀ i j, |X i j| ≤ Xmax := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun q : Fin n × Fin p ↦ |X q.1 q.2|,
        (abs_nonneg _).trans (Finset.le_sup'
          (f := fun q : Fin n × Fin p ↦ |X q.1 q.2|) (Finset.mem_univ (Classical.arbitrary _))),
        fun i j ↦ Finset.le_sup'
          (f := fun q : Fin n × Fin p ↦ |X q.1 q.2|) (Finset.mem_univ (i, j))⟩
    let D : ℝ := max 0 (√(n : ℝ) * √(p : ℝ) * (Bmax + Xmax))
    let K : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :=
      {t ∈ elSvdFeasible uPrev vPrev | t.1 ≤ D}
    have hK_eq : K =
        ((Set.Icc (0 : ℝ) D ×ˢ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)) ∩
          {t | (∀ l : Fin k, ⟪t.2.1, uPrev l⟫_ℝ = 0) ∧
            (∀ l : Fin k, ⟪t.2.2, vPrev l⟫_ℝ = 0)}) := by
      ext t
      simp only [K, elSvdFeasible_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_Icc, Metric.mem_sphere, dist_zero_right]
      tauto
    have hK_sub : K ⊆
        (Set.Icc (0 : ℝ) D ×ˢ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)) := by
      rw [hK_eq]
      exact Set.inter_subset_left
    have hclosed_orth : IsClosed
        {t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) |
          (∀ l : Fin k, ⟪t.2.1, uPrev l⟫_ℝ = 0) ∧ (∀ l : Fin k, ⟪t.2.2, vPrev l⟫_ℝ = 0)} := by
      rw [Set.ofPred_and]
      refine IsClosed.inter ?_ ?_
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun l ↦ isClosed_eq
          ((continuous_fst.comp continuous_snd).inner continuous_const) continuous_const
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun l ↦ isClosed_eq
          ((continuous_snd.comp continuous_snd).inner continuous_const) continuous_const
    have hK_compact : IsCompact K := by
      rw [hK_eq]
      exact (isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))).inter_right
        hclosed_orth
    have hJ_lsc : LowerSemicontinuousOn J K := by
      have hloss_lsc : LowerSemicontinuous (fun t : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin p) ↦
          ∑ i : Fin n, ∑ j : Fin p, ρ i j (X i j - t.1 * t.2.1.ofLp i * t.2.2.ofLp j)) := by
        refine lowerSemicontinuous_sum fun i _ ↦ ?_
        have hlsc_i : LowerSemicontinuous (fun t : ℝ × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin p) ↦
            ∑ j : Fin p, ρ i j (X i j - t.1 * t.2.1.ofLp i * t.2.2.ofLp j)) := by
          refine lowerSemicontinuous_sum fun j _ ↦ ?_
          refine (hρ.lsc i j).comp (continuous_const.sub ?_)
          exact (continuous_fst.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
            (continuous_fst.comp continuous_snd))).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp
              (continuous_snd.comp continuous_snd))
        exact hlsc_i
      have hP1_lsc : LowerSemicontinuousOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin p) ↦ P1 t.2.1) K :=
        hReg.lsc_P1.comp (continuous_fst.comp continuous_snd).continuousOn
          fun t ht ↦ (hK_sub ht).2.1
      have hP2_lsc : LowerSemicontinuousOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin p) ↦ P2 t.2.2) K :=
        hReg.lsc_P2.comp (continuous_snd.comp continuous_snd).continuousOn
          fun t ht ↦ (hK_sub ht).2.2
      exact (hloss_lsc.lowerSemicontinuousOn K |>.add hP1_lsc).add hP2_lsc
    have ht₀_K : t₀ ∈ K := ⟨ht₀_mem, le_max_left 0 _⟩
    obtain ⟨tStar, htStar_K, htStar_min⟩ :=
      hJ_lsc.exists_isMinOn ⟨t₀, ht₀_K⟩ hK_compact
    refine ⟨tStar, htStar_K.1, fun t ht ↦ ?_⟩
    by_cases htD : t.1 ≤ D
    · exact htStar_min ⟨ht, htD⟩
    · push Not at htD
      rcases ht with ⟨hd0, hu1, hv1, _, _⟩
      obtain ⟨i₀, hi₀⟩ := exists_coord_abs_ge_inv_sqrt hn_pos t.2.1 hu1
      obtain ⟨j₀, hj₀⟩ := exists_coord_abs_ge_inv_sqrt hp_pos t.2.2 hv1
      have hsqrt_n : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn_pos)
      have hsqrt_p : 0 < √(p : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hp_pos)
      have hsqrt_np : 0 < √(n : ℝ) * √(p : ℝ) := mul_pos hsqrt_n hsqrt_p
      have hprod_ge : Bmax + Xmax < t.1 * |t.2.1.ofLp i₀| * |t.2.2.ofLp j₀| := by
        have h1 : √(n : ℝ) * √(p : ℝ) * (Bmax + Xmax) < t.1 :=
          lt_of_le_of_lt (le_max_right 0 _) htD
        have h2 : (1 / √(n : ℝ)) * (1 / √(p : ℝ)) ≤ |t.2.1.ofLp i₀| * |t.2.2.ofLp j₀| :=
          mul_le_mul hi₀ hj₀ (by positivity) (abs_nonneg _)
        calc Bmax + Xmax
            = (√(n : ℝ) * √(p : ℝ) * (Bmax + Xmax)) *
                ((1 / √(n : ℝ)) * (1 / √(p : ℝ))) := by
              field_simp [hsqrt_np.ne']
          _ ≤ (√(n : ℝ) * √(p : ℝ) * (Bmax + Xmax)) *
                (|t.2.1.ofLp i₀| * |t.2.2.ofLp j₀|) :=
              mul_le_mul_of_nonneg_left h2
                (mul_nonneg hsqrt_np.le (add_nonneg hBmax_nonneg hXmax_nonneg))
          _ < t.1 * (|t.2.1.ofLp i₀| * |t.2.2.ofLp j₀|) :=
              mul_lt_mul_of_pos_right h1 (lt_of_lt_of_le (by positivity) h2)
          _ = t.1 * |t.2.1.ofLp i₀| * |t.2.2.ofLp j₀| := by ring
      have hz_ge : Classical.choose (hB_ex i₀ j₀) ≤
          |X i₀ j₀ - t.1 * t.2.1.ofLp i₀ * t.2.2.ofLp j₀| := by
        have hB_le : Classical.choose (hB_ex i₀ j₀) ≤ Bmax := hBmax_ge i₀ j₀
        have hX_le : |X i₀ j₀| ≤ Xmax := hXmax_ge i₀ j₀
        have htri := abs_sub_abs_le_abs_sub (t.1 * t.2.1.ofLp i₀ * t.2.2.ofLp j₀) (X i₀ j₀)
        rw [abs_sub_comm] at htri
        rw [abs_mul, abs_mul, abs_of_nonneg hd0] at htri
        linarith
      have hρ_i₀j₀ : M0 + 1 ≤ ρ i₀ j₀ (X i₀ j₀ - t.1 * t.2.1.ofLp i₀ * t.2.2.ofLp j₀) :=
        Classical.choose_spec (hB_ex i₀ j₀) _ hz_ge
      have hsum_ge : M0 + 1 ≤
          ∑ i : Fin n, ∑ j : Fin p, ρ i j (X i j - t.1 * t.2.1.ofLp i * t.2.2.ofLp j) :=
        hρ_i₀j₀.trans ((Finset.single_le_sum
          (f := fun j : Fin p ↦ ρ i₀ j (X i₀ j - t.1 * t.2.1.ofLp i₀ * t.2.2.ofLp j))
          (fun j _ ↦ hρ.nonneg i₀ j _) (Finset.mem_univ j₀)).trans
          (Finset.single_le_sum
            (f := fun i : Fin n ↦ ∑ j : Fin p, ρ i j (X i j - t.1 * t.2.1.ofLp i * t.2.2.ofLp j))
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hρ.nonneg i j _) (Finset.mem_univ i₀)))
      have hJt : J t₀ < J t := by
        have h1 := hL1 t.2.1 hu1
        have h2 := hL2 t.2.2 hv1
        have hJt0_eq : J t₀ = M0 + L1 + L2 := by dsimp only [M0]; ring
        have hJt_eq : J t =
            (∑ i : Fin n, ∑ j : Fin p, ρ i j (X i j - t.1 * t.2.1.ofLp i * t.2.2.ofLp j)) +
              P1 t.2.1 + P2 t.2.2 := rfl
        linarith
      exact (htStar_min ht₀_K).trans hJt.le
  exact elSvdStepChoice_of_exists_min ρ P1 P2 X hkn hkp uPrev vPrev hex

private lemma elSvdNext_of_lt {n p : ℕ} (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p)
    (k : ℕ) (hk : k < R) (st : SpsvdResult n p R) :
    ∃ c : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p),
      c = elSvdStepChoice ρ P1 P2 X (lt_of_lt_of_le hk hRn) (lt_of_lt_of_le hk hRp)
        (fun l : Fin k ↦ st.u ⟨l.1, lt_trans l.2 hk⟩)
        (fun l : Fin k ↦ st.v ⟨l.1, lt_trans l.2 hk⟩) ∧
      elSvdNext ρ P1 P2 X R hRn hRp k st =
        { d := Function.update st.d ⟨k, hk⟩ c.1
          u := Function.update st.u ⟨k, hk⟩ c.2.1
          v := Function.update st.v ⟨k, hk⟩ c.2.2 } :=
  elSvdNext_eq_of_lt ρ P1 P2 X R hRn hRp hk st

private lemma spsvdResult_proj {n p R : ℕ}
    (d : Fin R → ℝ) (u : Fin R → EuclideanSpace ℝ (Fin n))
    (v : Fin R → EuclideanSpace ℝ (Fin p)) (r : Fin R) :
    ({ d := d, u := u, v := v } : SpsvdResult n p R).d r = d r ∧
    ({ d := d, u := u, v := v } : SpsvdResult n p R).u r = u r ∧
    ({ d := d, u := u, v := v } : SpsvdResult n p R).v r = v r :=
  ⟨rfl, rfl, rfl⟩

private lemma elSvd_step0_eq_choice {n p : ℕ}
    (ρ : Fin n → Fin p → ℝ → ℝ)
    (P1 : EuclideanSpace ℝ (Fin n) → ℝ) (P2 : EuclideanSpace ℝ (Fin p) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ) (hR : 1 ≤ R) (hRn : R ≤ n) (hRp : R ≤ p) :
    ∃ (u0 : Fin 0 → EuclideanSpace ℝ (Fin n)) (v0 : Fin 0 → EuclideanSpace ℝ (Fin p)),
      let c0 := elSvdStepChoice ρ P1 P2 X
        (Nat.lt_of_lt_of_le hR hRn) (Nat.lt_of_lt_of_le hR hRp) u0 v0
      (elSvd ρ P1 P2 X R hRn hRp).d ⟨0, hR⟩ = c0.1 ∧
      (elSvd ρ P1 P2 X R hRn hRp).u ⟨0, hR⟩ = c0.2.1 ∧
      (elSvd ρ P1 P2 X R hRn hRp).v ⟨0, hR⟩ = c0.2.2 := by
  have h0lt : 0 < R := Nat.lt_of_lt_of_le Nat.zero_lt_one hR
  refine ⟨fun l : Fin 0 ↦ (elSvdRun ρ P1 P2 X R hRn hRp 0).u ⟨l.1, lt_trans l.2 h0lt⟩,
    fun l : Fin 0 ↦ (elSvdRun ρ P1 P2 X R hRn hRp 0).v ⟨l.1, lt_trans l.2 h0lt⟩, ?_⟩
  dsimp only
  have hstep0 : ∀ k : ℕ, 1 ≤ k → k ≤ R →
      (elSvdRun ρ P1 P2 X R hRn hRp k).d ⟨0, hR⟩ =
        (elSvdRun ρ P1 P2 X R hRn hRp 1).d ⟨0, hR⟩ ∧
      (elSvdRun ρ P1 P2 X R hRn hRp k).u ⟨0, hR⟩ =
        (elSvdRun ρ P1 P2 X R hRn hRp 1).u ⟨0, hR⟩ ∧
      (elSvdRun ρ P1 P2 X R hRn hRp k).v ⟨0, hR⟩ =
        (elSvdRun ρ P1 P2 X R hRn hRp 1).v ⟨0, hR⟩ := by
    intro k hk1 hkR
    induction k, hk1 using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ m hm ih =>
      have hk_lt : m < R := Nat.lt_of_succ_le hkR
      have hne : (⟨0, hR⟩ : Fin R) ≠ ⟨m, hk_lt⟩ := by simp [Fin.ext_iff]; omega
      obtain ⟨c, _, hnext_eq⟩ :=
        elSvdNext_of_lt ρ P1 P2 X R hRn hRp m hk_lt (elSvdRun ρ P1 P2 X R hRn hRp m)
      have hproj := spsvdResult_proj
        (Function.update (elSvdRun ρ P1 P2 X R hRn hRp m).d ⟨m, hk_lt⟩ c.1)
        (Function.update (elSvdRun ρ P1 P2 X R hRn hRp m).u ⟨m, hk_lt⟩ c.2.1)
        (Function.update (elSvdRun ρ P1 P2 X R hRn hRp m).v ⟨m, hk_lt⟩ c.2.2) ⟨0, hR⟩
      change (elSvdNext ρ P1 P2 X R hRn hRp m (elSvdRun ρ P1 P2 X R hRn hRp m)).d ⟨0, hR⟩ = _ ∧
        (elSvdNext ρ P1 P2 X R hRn hRp m (elSvdRun ρ P1 P2 X R hRn hRp m)).u ⟨0, hR⟩ = _ ∧
        (elSvdNext ρ P1 P2 X R hRn hRp m (elSvdRun ρ P1 P2 X R hRn hRp m)).v ⟨0, hR⟩ = _
      rw [hnext_eq, hproj.1, hproj.2.1, hproj.2.2,
        Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
      exact ih (Nat.le_of_succ_le hkR)
  obtain ⟨hd_eq, hu_eq, hv_eq⟩ := hstep0 R hR le_rfl
  change (elSvdRun ρ P1 P2 X R hRn hRp R).d ⟨0, hR⟩ = _ ∧
    (elSvdRun ρ P1 P2 X R hRn hRp R).u ⟨0, hR⟩ = _ ∧
    (elSvdRun ρ P1 P2 X R hRn hRp R).v ⟨0, hR⟩ = _
  rw [hd_eq, hu_eq, hv_eq]
  obtain ⟨c1, hc1_eq, hrun1_eq⟩ :=
    elSvdNext_of_lt ρ P1 P2 X R hRn hRp 0 h0lt (elSvdRun ρ P1 P2 X R hRn hRp 0)
  have hproj0 := spsvdResult_proj
    (Function.update (elSvdRun ρ P1 P2 X R hRn hRp 0).d ⟨0, h0lt⟩ c1.1)
    (Function.update (elSvdRun ρ P1 P2 X R hRn hRp 0).u ⟨0, h0lt⟩ c1.2.1)
    (Function.update (elSvdRun ρ P1 P2 X R hRn hRp 0).v ⟨0, h0lt⟩ c1.2.2) ⟨0, hR⟩
  have hfin_eq : (⟨0, hR⟩ : Fin R) = ⟨0, h0lt⟩ := Fin.ext rfl
  change (elSvdNext ρ P1 P2 X R hRn hRp 0 (elSvdRun ρ P1 P2 X R hRn hRp 0)).d ⟨0, hR⟩ = _ ∧
    (elSvdNext ρ P1 P2 X R hRn hRp 0 (elSvdRun ρ P1 P2 X R hRn hRp 0)).u ⟨0, hR⟩ = _ ∧
    (elSvdNext ρ P1 P2 X R hRn hRp 0 (elSvdRun ρ P1 P2 X R hRn hRp 0)).v ⟨0, hR⟩ = _
  rw [hrun1_eq, hproj0.1, hproj0.2.1, hproj0.2.2,
    hfin_eq, Function.update_self, Function.update_self, Function.update_self, hc1_eq]
  exact ⟨rfl, rfl, rfl⟩

private lemma exists_sphere_lower_bound_of_step0_min {n p : ℕ}
    (hp_pos : 0 < p) (hn_pos : 0 < n)
    {ρ : Fin n → Fin p → ℝ → ℝ}
    {P1 : EuclideanSpace ℝ (Fin n) → ℝ} {P2 : EuclideanSpace ℝ (Fin p) → ℝ}
    (hB1 : ∃ B1 : ℝ, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → P1 u ≤ B1)
    (hB2 : ∃ B2 : ℝ, ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → P2 v ≤ B2)
    (hmin : ∀ Y : Matrix (Fin n) (Fin p) ℝ,
      ∃ t ∈ elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0),
        IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
          elSvdObjective Y ρ P1 P2 t.1 t.2.1 t.2.2)
          (elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0)) t) :
    (∃ L1 : ℝ, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → L1 ≤ P1 u) ∧
    (∃ L2 : ℝ, ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → L2 ≤ P2 v) := by
  obtain ⟨tStar, _, htStar_min⟩ := hmin 0
  let s : ℝ := ∑ i : Fin n, ∑ j : Fin p, ρ i j 0
  let e_n : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
  let e_p : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp_pos⟩ (1 : ℝ)
  have he_n : ‖e_n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e_n]
  have he_p : ‖e_p‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e_p]
  obtain ⟨B1, hB1'⟩ := hB1
  obtain ⟨B2, hB2'⟩ := hB2
  let mStar : ℝ := elSvdObjective 0 ρ P1 P2 tStar.1 tStar.2.1 tStar.2.2
  have hle_zero : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → mStar ≤ s + P1 u + P2 v := fun u v hu hv ↦ by
    have hmem : (0, u, v) ∈
        elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0) :=
      ⟨le_rfl, hu, hv, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
    have h := htStar_min hmem
    simpa [mStar, s, elSvdObjective_def] using h
  refine ⟨⟨mStar - s - B2, fun u hu ↦ ?_⟩, ⟨mStar - s - B1, fun v hv ↦ ?_⟩⟩
  · have h1 := hle_zero u e_p hu he_p
    have h2 := hB2' e_p he_p
    linarith
  · have h1 := hle_zero e_n v he_n hv
    have h2 := hB1' e_n he_n
    linarith

/-- **Theorem 2 (i) (`\label{thm:bd_rho}`)** under minimal paper hypotheses:
for any nonnegative coercive element-wise loss `ρ_{ij}` and sphere-upper-bounded regularizers
`P₁, P₂`, assuming the sequential constrained optimization problem (`Equation (4)`) attains a
minimum at step `0` (hence `elSvdSubspaces` selects a true `argmin`), the ELSVD left singular
subspace `U_R^ρ(X)` satisfies:
1. `(k, 1) ∈ BP(U_R^ρ; X)` for some `k ≤ R + 1`,
2. `bp_{row}(U_R^ρ; X) ≤ R + 1` (and `1 ≤ rowBreakdownPoint ≤ R + 1`),
3. `bp_{col}(U_R^ρ; X) = 1` (and `colBreakdownPoint = 1`). -/
theorem elSvdSubspaces_left_breakdown_of_exists_min {n p : ℕ}
    {ρ : Fin n → Fin p → ℝ → ℝ}
    (hρ_nonneg : ∀ i j z, 0 ≤ ρ i j z)
    (hρ_coercive : ∀ i j (M : ℝ), ∃ B : ℝ, ∀ z : ℝ, B ≤ |z| → M ≤ ρ i j z)
    {P1 : EuclideanSpace ℝ (Fin n) → ℝ} {P2 : EuclideanSpace ℝ (Fin p) → ℝ}
    (hB1_ex : ∃ B1 : ℝ, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → P1 u ≤ B1)
    (hB2_ex : ∃ B2 : ℝ, ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → P2 v ≤ B2)
    (hstep0_min : ∀ Y : Matrix (Fin n) (Fin p) ℝ,
      ∃ t ∈ elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0),
        IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
          elSvdObjective Y ρ P1 P2 t.1 t.2.1 t.2.2)
          (elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0)) t)
    (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ} (hR : 1 ≤ R) (hRn : R < n) (hRp : R ≤ p) :
    let Ustat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R n :=
      fun Y ↦ (elSvdSubspaces ρ P1 P2 Y R (Nat.le_of_lt hRn) hRp).1
    (∃ k ≤ R + 1, (k, 1) ∈ blockBreakdownPoints Ustat X) ∧
      bpRow Ustat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      bpCol Ustat X = 1 ∧
      1 ≤ rowBreakdownPoint Ustat X ∧
      rowBreakdownPoint Ustat X ≤ R + 1 ∧
      colBreakdownPoint Ustat X = 1 := by
  intro Ustat
  have hRn' : R ≤ n := Nat.le_of_lt hRn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hR hRn'
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le hR hRp
  let j0 : Fin p := ⟨0, hp_pos⟩
  let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
  obtain ⟨w, hw_norm, hw_orth, hsupp_le⟩ :=
    exists_unit_supported_orthogonal_of_finrank_lt hRn (Ustat X)
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ w.ofLp i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw0 : w = 0 := by
      ext i
      by_contra hi
      exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    rw [hw0, norm_zero] at hw_norm
    norm_num at hw_norm
  obtain ⟨B1, hB1⟩ := hB1_ex
  obtain ⟨B2, hB2⟩ := hB2_ex
  obtain ⟨⟨L1, hL1⟩, ⟨L2, hL2⟩⟩ :=
    exists_sphere_lower_bound_of_step0_min hp_pos hn_pos ⟨B1, hB1⟩ ⟨B2, hB2⟩ hstep0_min
  let M : ℝ :=
    (∑ i : Fin n, ∑ j : Fin p, if i ∈ S ∧ j = j0 then ρ i j 0 else ρ i j (X i j)) +
      B1 + B2 + 1
  have hbd_blk : BreaksDownAtBlock Ustat X S.card 1 := by
    rw [breaksDownAtBlock_iff_forall]
    intro ε hε
    let δ : ℝ := breakdownPerturbationDelta ε
    obtain ⟨hδ_pos, hδ_le_half, hδ_arc⟩ := breakdownPerturbationDelta_props hε
    have hB_ex : ∀ i : Fin n, ∃ B : ℝ, ∀ z : ℝ, B ≤ |z| → M - L1 - L2 ≤ ρ i j0 z :=
      fun i ↦ hρ_coercive i j0 (M - L1 - L2)
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn_pos
    obtain ⟨Bmax, hBmax_nonneg, hBmax_ge⟩ :
        ∃ Bmax : ℝ, 0 ≤ Bmax ∧ ∀ i : Fin n, Classical.choose (hB_ex i) ≤ Bmax := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i ↦ max 0 (Classical.choose (hB_ex i)),
        (le_max_left 0 _).trans (Finset.le_sup'
          (f := fun i ↦ max 0 (Classical.choose (hB_ex i))) (Finset.mem_univ ⟨0, hn_pos⟩)),
        fun i ↦ (le_max_right 0 _).trans (Finset.le_sup'
          (f := fun k ↦ max 0 (Classical.choose (hB_ex k))) (Finset.mem_univ i))⟩
    obtain ⟨Xmax, hXmax_nonneg, hXmax_ge⟩ :
        ∃ Xmax : ℝ, 0 ≤ Xmax ∧ ∀ i : Fin n, |X i j0| ≤ Xmax := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i j0|,
        (abs_nonneg _).trans (Finset.le_sup'
          (f := fun i ↦ |X i j0|) (Finset.mem_univ ⟨0, hn_pos⟩)),
        fun i ↦ Finset.le_sup' (f := fun k ↦ |X k j0|) (Finset.mem_univ i)⟩
    let B_ball : ℝ := √(n : ℝ) * (Bmax + Xmax)
    have hB_ball_nonneg : 0 ≤ B_ball :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hBmax_nonneg hXmax_nonneg)
    let c₀ : ℝ := (B_ball + 1) / δ
    have hc₀_pos : 0 < c₀ := by positivity
    let Z : Matrix (Fin n) (Fin p) ℝ :=
      Matrix.of fun i j ↦ if i ∈ S ∧ j = j0 then c₀ * w.ofLp i else X i j
    have hZ_blk : BlockCorrupted X Z S.card 1 := by
      refine ⟨S, {j0}, le_rfl, by simp, fun i j hij ↦ ?_⟩
      simp only [Z, Matrix.of_apply]
      have hnot : ¬ (i ∈ S ∧ j = j0) := by
        rintro ⟨hi, rfl⟩
        rcases hij with hi' | hj'
        · exact hi' hi
        · exact hj' (Finset.mem_singleton_self j0)
      exact ite_eq_right hnot
    let resZ := elSvd ρ P1 P2 Z R hRn' hRp
    let r0 : Fin R := ⟨0, hR⟩
    let u₁ : EuclideanSpace ℝ (Fin n) := resZ.u r0
    let v₁ : EuclideanSpace ℝ (Fin p) := resZ.v r0
    let d₁ : ℝ := resZ.d r0
    have hu₁_norm : ‖u₁‖ = 1 := (elSvd_orthonormal_u ρ P1 P2 Z R hRn' hRp).1 r0
    have hv₁_norm : ‖v₁‖ = 1 := (elSvd_orthonormal_v ρ P1 P2 Z R hRn' hRp).1 r0
    have hZ_step0_isMin : elSvdObjective Z ρ P1 P2 d₁ u₁ v₁ ≤
        elSvdObjective Z ρ P1 P2 c₀ w e0 := by
      obtain ⟨u0, v0, hd_eq, hu_eq, hv_eq⟩ := elSvd_step0_eq_choice ρ P1 P2 Z R hR hRn' hRp
      dsimp only [d₁, u₁, v₁, resZ]
      rw [hd_eq, hu_eq, hv_eq]
      obtain ⟨tStar, htStar_mem, htStar_min⟩ := hstep0_min Z
      have hu0_eq : u0 = (fun l : Fin 0 ↦ l.elim0) := funext fun l ↦ l.elim0
      have hv0_eq : v0 = (fun l : Fin 0 ↦ l.elim0) := funext fun l ↦ l.elim0
      rw [hu0_eq, hv0_eq]
      have hmin := elSvdStepChoice_of_exists_min ρ P1 P2 Z
        (Nat.lt_of_lt_of_le hR hRn') (Nat.lt_of_lt_of_le hR hRp)
        (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0) ⟨tStar, htStar_mem, htStar_min⟩
      exact isMinOn_iff.1 hmin (c₀, w, e0)
        ⟨hc₀_pos.le, hw_norm, he0_norm, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
    have hmin_Z : elSvdObjective Z ρ P1 P2 d₁ u₁ v₁ < M := by
      refine hZ_step0_isMin.trans_lt ?_
      simp only [elSvdObjective_def, Z, Matrix.of_apply, e0]
      have hsum_eq : (∑ i : Fin n, ∑ j : Fin p,
          ρ i j ((if i ∈ S ∧ j = j0 then c₀ * w.ofLp i else X i j) -
            c₀ * w.ofLp i * (EuclideanSpace.single j0 (1 : ℝ)).ofLp j)) =
          ∑ i : Fin n, ∑ j : Fin p, if i ∈ S ∧ j = j0 then ρ i j 0 else ρ i j (X i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = j0
        · subst hj
          by_cases hi : i ∈ S
          · simp [hi]
          · have hw0 : w.ofLp i = 0 := by
              by_contra hne; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
            simp [hi, hw0]
        · simp [hj]
      rw [hsum_eq]
      have hP1 := hB1 w hw_norm
      have hP2 := hB2 (EuclideanSpace.single j0 (1 : ℝ)) he0_norm
      dsimp only [M]
      linarith
    have hclose : 1 - δ ≤ |⟪u₁, w⟫_ℝ| := by
      by_contra hfar; push Not at hfar
      let a : ℝ := d₁ * v₁.ofLp j0
      have hcd_eq : c₀ * δ = √(n : ℝ) * (Bmax + Xmax) + 1 := div_mul_cancel₀ _ hδ_pos.ne'
      obtain ⟨i₀, hi₀'⟩ := exists_coord_sub_gt_of_inner_lt hn_pos hw_norm hu₁_norm
        hδ_pos hδ_le_half hc₀_pos (add_nonneg hBmax_nonneg hXmax_nonneg) hcd_eq hfar
      have hz_i₀ : Bmax ≤ |Z i₀ j0 - d₁ * u₁.ofLp i₀ * v₁.ofLp j0| := by
        have hzeq : Z i₀ j0 - d₁ * u₁.ofLp i₀ * v₁.ofLp j0 =
            Z i₀ j0 - a * u₁.ofLp i₀ := by dsimp [a]; ring
        rw [hzeq]
        by_cases hi₀_S : i₀ ∈ S
        · have hZ_eq : Z i₀ j0 = c₀ * w.ofLp i₀ := by simp [Z, hi₀_S]
          rw [hZ_eq]
          linarith
        · have hw0 : w.ofLp i₀ = 0 := by
            by_contra hne; exact hi₀_S (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hne⟩)
          have hZ_eq : Z i₀ j0 = X i₀ j0 := by simp [Z, hi₀_S]
          have hsub : |a * u₁.ofLp i₀| ≤ |X i₀ j0 - a * u₁.ofLp i₀| + |X i₀ j0| := by
            simpa [sub_eq_add_neg] using abs_add_le (X i₀ j0 - a * u₁.ofLp i₀) (-X i₀ j0)
          have hX_le : |X i₀ j0| ≤ Xmax := hXmax_ge i₀
          rw [hw0, mul_zero, zero_sub, abs_neg] at hi₀'
          rw [hZ_eq]
          linarith
      have hρ_ge : M - L1 - L2 ≤ ρ i₀ j0 (Z i₀ j0 - d₁ * u₁.ofLp i₀ * v₁.ofLp j0) :=
        Classical.choose_spec (hB_ex i₀) _ ((hBmax_ge i₀).trans hz_i₀)
      have hsum_ge : M - L1 - L2 ≤
          ∑ i : Fin n, ∑ j : Fin p, ρ i j (Z i j - d₁ * u₁.ofLp i * v₁.ofLp j) :=
        hρ_ge.trans ((Finset.single_le_sum
          (f := fun j : Fin p ↦ ρ i₀ j (Z i₀ j - d₁ * u₁.ofLp i₀ * v₁.ofLp j))
          (fun j _ ↦ hρ_nonneg i₀ j _) (Finset.mem_univ j0)).trans
          (Finset.single_le_sum
            (f := fun i : Fin n ↦ ∑ j : Fin p, ρ i j (Z i j - d₁ * u₁.ofLp i * v₁.ofLp j))
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hρ_nonneg i j _) (Finset.mem_univ i₀)))
      have hJ_ge : M ≤ elSvdObjective Z ρ P1 P2 d₁ u₁ v₁ := by
        have h1 := hL1 u₁ hu₁_norm
        have h2 := hL2 v₁ hv₁_norm
        rw [elSvdObjective_def]
        linarith
      linarith
    have hu₁_mem : u₁ ∈ (Ustat Z).toEuclidean := by
      dsimp only [Ustat]
      rw [(toEuclidean_elSvdSubspaces ρ P1 P2 Z R hRn' hRp).1]
      exact Submodule.subset_span ⟨r0, rfl⟩
    have hang_ge := subspaceAngle_ge_arcsin_sqrt_one_sub_of_unit_orthogonal_close
      (Ustat X) (Ustat Z) hw_norm hw_orth hu₁_norm hu₁_mem hδ_le_half hclose
    have hang_gt : Real.pi / 2 - ε < subspaceAngle (Ustat Z) (Ustat X) := by
      rw [subspaceAngle_comm]
      exact hδ_arc.trans_le hang_ge
    exact ⟨Z, hZ_blk, hang_gt⟩
  exact left_breakdown_summary_of_breaksDownAtBlock hS_ne hsupp_le hbd_blk

/-- **Theorem 2 (ii) (`\label{thm:bd_rho}`)** under minimal paper hypotheses:
for any nonnegative coercive element-wise loss `ρ_{ij}` and sphere-upper-bounded regularizers
`P₁, P₂`, assuming step `0` of `Equation (4)` attains a minimum, the ELSVD right singular
subspace `V_R^ρ(X)` satisfies:
1. `(1, l) ∈ BP(V_R^ρ; X)` for some `l ≤ R + 1`,
2. `bp_{row}(V_R^ρ; X) = 1` (and `rowBreakdownPoint = 1`),
3. `bp_{col}(V_R^ρ; X) ≤ R + 1` (and `1 ≤ colBreakdownPoint ≤ R + 1`). -/
theorem elSvdSubspaces_right_breakdown_of_exists_min {n p : ℕ}
    {ρ : Fin n → Fin p → ℝ → ℝ}
    (hρ_nonneg : ∀ i j z, 0 ≤ ρ i j z)
    (hρ_coercive : ∀ i j (M : ℝ), ∃ B : ℝ, ∀ z : ℝ, B ≤ |z| → M ≤ ρ i j z)
    {P1 : EuclideanSpace ℝ (Fin n) → ℝ} {P2 : EuclideanSpace ℝ (Fin p) → ℝ}
    (hB1_ex : ∃ B1 : ℝ, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → P1 u ≤ B1)
    (hB2_ex : ∃ B2 : ℝ, ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → P2 v ≤ B2)
    (hstep0_min : ∀ Y : Matrix (Fin n) (Fin p) ℝ,
      ∃ t ∈ elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0),
        IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
          elSvdObjective Y ρ P1 P2 t.1 t.2.1 t.2.2)
          (elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0)) t)
    (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) (hRp : R < p) :
    let Vstat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R p :=
      fun Y ↦ (elSvdSubspaces ρ P1 P2 Y R hRn (Nat.le_of_lt hRp)).2
    (∃ l ≤ R + 1, (1, l) ∈ blockBreakdownPoints Vstat X) ∧
      bpRow Vstat X = 1 ∧
      bpCol Vstat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      rowBreakdownPoint Vstat X = 1 ∧
      1 ≤ colBreakdownPoint Vstat X ∧
      colBreakdownPoint Vstat X ≤ R + 1 := by
  intro Vstat
  have hRp' : R ≤ p := Nat.le_of_lt hRp
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hR hRn
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le hR hRp'
  let i0 : Fin n := ⟨0, hn_pos⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
  obtain ⟨w, hw_norm, hw_orth, hsupp_le⟩ :=
    exists_unit_supported_orthogonal_of_finrank_lt hRp (Vstat X)
  let S : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ w.ofLp j ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw0 : w = 0 := by
      ext j
      by_contra hj
      exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    rw [hw0, norm_zero] at hw_norm
    norm_num at hw_norm
  obtain ⟨B1, hB1⟩ := hB1_ex
  obtain ⟨B2, hB2⟩ := hB2_ex
  obtain ⟨⟨L1, hL1⟩, ⟨L2, hL2⟩⟩ :=
    exists_sphere_lower_bound_of_step0_min hp_pos hn_pos ⟨B1, hB1⟩ ⟨B2, hB2⟩ hstep0_min
  let M : ℝ :=
    (∑ i : Fin n, ∑ j : Fin p, if i = i0 ∧ j ∈ S then ρ i j 0 else ρ i j (X i j)) +
      B1 + B2 + 1
  have hbd_blk : BreaksDownAtBlock Vstat X 1 S.card := by
    rw [breaksDownAtBlock_iff_forall]
    intro ε hε
    let δ : ℝ := breakdownPerturbationDelta ε
    obtain ⟨hδ_pos, hδ_le_half, hδ_arc⟩ := breakdownPerturbationDelta_props hε
    have hB_ex : ∀ j : Fin p, ∃ B : ℝ, ∀ z : ℝ, B ≤ |z| → M - L1 - L2 ≤ ρ i0 j z :=
      fun j ↦ hρ_coercive i0 j (M - L1 - L2)
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 hp_pos
    obtain ⟨Bmax, hBmax_nonneg, hBmax_ge⟩ :
        ∃ Bmax : ℝ, 0 ≤ Bmax ∧ ∀ j : Fin p, Classical.choose (hB_ex j) ≤ Bmax := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun j ↦ max 0 (Classical.choose (hB_ex j)),
        (le_max_left 0 _).trans (Finset.le_sup'
          (f := fun j ↦ max 0 (Classical.choose (hB_ex j))) (Finset.mem_univ ⟨0, hp_pos⟩)),
        fun j ↦ (le_max_right 0 _).trans (Finset.le_sup'
          (f := fun k ↦ max 0 (Classical.choose (hB_ex k))) (Finset.mem_univ j))⟩
    obtain ⟨Xmax, hXmax_nonneg, hXmax_ge⟩ :
        ∃ Xmax : ℝ, 0 ≤ Xmax ∧ ∀ j : Fin p, |X i0 j| ≤ Xmax := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun j ↦ |X i0 j|,
        (abs_nonneg _).trans (Finset.le_sup'
          (f := fun j ↦ |X i0 j|) (Finset.mem_univ ⟨0, hp_pos⟩)),
        fun j ↦ Finset.le_sup' (f := fun k ↦ |X i0 k|) (Finset.mem_univ j)⟩
    let B_ball : ℝ := √(p : ℝ) * (Bmax + Xmax)
    have hB_ball_nonneg : 0 ≤ B_ball :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hBmax_nonneg hXmax_nonneg)
    let c₀ : ℝ := (B_ball + 1) / δ
    have hc₀_pos : 0 < c₀ := by positivity
    let Z : Matrix (Fin n) (Fin p) ℝ :=
      Matrix.of fun i j ↦ if i = i0 ∧ j ∈ S then c₀ * w.ofLp j else X i j
    have hZ_blk : BlockCorrupted X Z 1 S.card := by
      refine ⟨{i0}, S, by simp, le_rfl, fun i j hij ↦ ?_⟩
      simp only [Z, Matrix.of_apply]
      have hnot : ¬ (i = i0 ∧ j ∈ S) := by
        rintro ⟨rfl, hj⟩
        rcases hij with hi' | hj'
        · exact hi' (Finset.mem_singleton_self i0)
        · exact hj' hj
      exact ite_eq_right hnot
    let resZ := elSvd ρ P1 P2 Z R hRn hRp'
    let r0 : Fin R := ⟨0, hR⟩
    let u₁ : EuclideanSpace ℝ (Fin n) := resZ.u r0
    let v₁ : EuclideanSpace ℝ (Fin p) := resZ.v r0
    let d₁ : ℝ := resZ.d r0
    have hu₁_norm : ‖u₁‖ = 1 := (elSvd_orthonormal_u ρ P1 P2 Z R hRn hRp').1 r0
    have hv₁_norm : ‖v₁‖ = 1 := (elSvd_orthonormal_v ρ P1 P2 Z R hRn hRp').1 r0
    have hZ_step0_isMin : elSvdObjective Z ρ P1 P2 d₁ u₁ v₁ ≤
        elSvdObjective Z ρ P1 P2 c₀ e0 w := by
      obtain ⟨u0, v0, hd_eq, hu_eq, hv_eq⟩ := elSvd_step0_eq_choice ρ P1 P2 Z R hR hRn hRp'
      dsimp only [d₁, u₁, v₁, resZ]
      rw [hd_eq, hu_eq, hv_eq]
      obtain ⟨tStar, htStar_mem, htStar_min⟩ := hstep0_min Z
      have hu0_eq : u0 = (fun l : Fin 0 ↦ l.elim0) := funext fun l ↦ l.elim0
      have hv0_eq : v0 = (fun l : Fin 0 ↦ l.elim0) := funext fun l ↦ l.elim0
      rw [hu0_eq, hv0_eq]
      have hmin := elSvdStepChoice_of_exists_min ρ P1 P2 Z
        (Nat.lt_of_lt_of_le hR hRn) (Nat.lt_of_lt_of_le hR hRp')
        (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0) ⟨tStar, htStar_mem, htStar_min⟩
      exact isMinOn_iff.1 hmin (c₀, e0, w)
        ⟨hc₀_pos.le, he0_norm, hw_norm, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
    have hmin_Z : elSvdObjective Z ρ P1 P2 d₁ u₁ v₁ < M := by
      refine hZ_step0_isMin.trans_lt ?_
      simp only [elSvdObjective_def, Z, Matrix.of_apply, e0]
      have hsum_eq : (∑ i : Fin n, ∑ j : Fin p,
          ρ i j ((if i = i0 ∧ j ∈ S then c₀ * w.ofLp j else X i j) -
            c₀ * (EuclideanSpace.single i0 (1 : ℝ)).ofLp i * w.ofLp j)) =
          ∑ i : Fin n, ∑ j : Fin p, if i = i0 ∧ j ∈ S then ρ i j 0 else ρ i j (X i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : i = i0
        · subst hi
          by_cases hj : j ∈ S
          · simp [hj]
          · have hw0 : w.ofLp j = 0 := by
              by_contra hne; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
            simp [hj, hw0]
        · simp [hi]
      rw [hsum_eq]
      have hP1 := hB1 (EuclideanSpace.single i0 (1 : ℝ)) he0_norm
      have hP2 := hB2 w hw_norm
      dsimp only [M]
      linarith
    have hclose : 1 - δ ≤ |⟪v₁, w⟫_ℝ| := by
      by_contra hfar; push Not at hfar
      let a : ℝ := d₁ * u₁.ofLp i0
      have hcd_eq : c₀ * δ = √(p : ℝ) * (Bmax + Xmax) + 1 := div_mul_cancel₀ _ hδ_pos.ne'
      obtain ⟨j₀, hj₀'⟩ := exists_coord_sub_gt_of_inner_lt hp_pos hw_norm hv₁_norm
        hδ_pos hδ_le_half hc₀_pos (add_nonneg hBmax_nonneg hXmax_nonneg) hcd_eq hfar
      have hz_j₀ : Bmax ≤ |Z i0 j₀ - d₁ * u₁.ofLp i0 * v₁.ofLp j₀| := by
        have hzeq : Z i0 j₀ - d₁ * u₁.ofLp i0 * v₁.ofLp j₀ =
            Z i0 j₀ - a * v₁.ofLp j₀ := rfl
        rw [hzeq]
        by_cases hj₀_S : j₀ ∈ S
        · have hZ_eq : Z i0 j₀ = c₀ * w.ofLp j₀ := by simp [Z, hj₀_S]
          rw [hZ_eq]
          linarith
        · have hw0 : w.ofLp j₀ = 0 := by
            by_contra hne; exact hj₀_S (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hne⟩)
          have hZ_eq : Z i0 j₀ = X i0 j₀ := by simp [Z, hj₀_S]
          have hsub : |a * v₁.ofLp j₀| ≤ |X i0 j₀ - a * v₁.ofLp j₀| + |X i0 j₀| := by
            simpa [sub_eq_add_neg] using abs_add_le (X i0 j₀ - a * v₁.ofLp j₀) (-X i0 j₀)
          have hX_le : |X i0 j₀| ≤ Xmax := hXmax_ge j₀
          rw [hw0, mul_zero, zero_sub, abs_neg] at hj₀'
          rw [hZ_eq]
          linarith
      have hρ_ge : M - L1 - L2 ≤ ρ i0 j₀ (Z i0 j₀ - d₁ * u₁.ofLp i0 * v₁.ofLp j₀) :=
        Classical.choose_spec (hB_ex j₀) _ ((hBmax_ge j₀).trans hz_j₀)
      have hsum_ge : M - L1 - L2 ≤
          ∑ i : Fin n, ∑ j : Fin p, ρ i j (Z i j - d₁ * u₁.ofLp i * v₁.ofLp j) :=
        hρ_ge.trans ((Finset.single_le_sum
          (f := fun j : Fin p ↦ ρ i0 j (Z i0 j - d₁ * u₁.ofLp i0 * v₁.ofLp j))
          (fun j _ ↦ hρ_nonneg i0 j _) (Finset.mem_univ j₀)).trans
          (Finset.single_le_sum
            (f := fun i : Fin n ↦ ∑ j : Fin p, ρ i j (Z i j - d₁ * u₁.ofLp i * v₁.ofLp j))
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hρ_nonneg i j _) (Finset.mem_univ i0)))
      have hJ_ge : M ≤ elSvdObjective Z ρ P1 P2 d₁ u₁ v₁ := by
        have h1 := hL1 u₁ hu₁_norm
        have h2 := hL2 v₁ hv₁_norm
        rw [elSvdObjective_def]
        linarith
      linarith
    have hv₁_mem : v₁ ∈ (Vstat Z).toEuclidean := by
      dsimp only [Vstat]
      rw [(toEuclidean_elSvdSubspaces ρ P1 P2 Z R hRn hRp').2]
      exact Submodule.subset_span ⟨r0, rfl⟩
    have hang_ge := subspaceAngle_ge_arcsin_sqrt_one_sub_of_unit_orthogonal_close
      (Vstat X) (Vstat Z) hw_norm hw_orth hv₁_norm hv₁_mem hδ_le_half hclose
    have hang_gt : Real.pi / 2 - ε < subspaceAngle (Vstat Z) (Vstat X) := by
      rw [subspaceAngle_comm]
      exact hδ_arc.trans_le hang_ge
    exact ⟨Z, hZ_blk, hang_gt⟩
  exact right_breakdown_summary_of_breaksDownAtBlock hS_ne hsupp_le hbd_blk

/-- **Theorem 2 (i) (`\label{thm:bd_rho}`)**: for any `n × p` real matrix `X` and `1 ≤ R < n`,
`R ≤ p`, under coercive nonnegative lower-semicontinuous element-wise losses `ρ_{ij}` and
sphere-upper-bounded, sphere-lower-semicontinuous regularizers `P₁, P₂`, the ELSVD left singular
subspace `U_R^ρ(X)` satisfies:
1. `(k, 1) ∈ BP(U_R^ρ; X)` for some `k ≤ R + 1`,
2. `bp_{row}(U_R^ρ; X) ≤ R + 1` (and `1 ≤ rowBreakdownPoint ≤ R + 1`),
3. `bp_{col}(U_R^ρ; X) = 1` (and `colBreakdownPoint = 1`). -/
theorem elSvdSubspaces_left_breakdown {n p : ℕ}
    {ρ : Fin n → Fin p → ℝ → ℝ} (hρ : IsCoerciveElementwiseLoss ρ)
    {P1 : EuclideanSpace ℝ (Fin n) → ℝ} {P2 : EuclideanSpace ℝ (Fin p) → ℝ}
    (hReg : IsBoundedSphereRegularizers P1 P2)
    (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ} (hR : 1 ≤ R) (hRn : R < n) (hRp : R ≤ p) :
    let Ustat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R n :=
      fun Y ↦ (elSvdSubspaces ρ P1 P2 Y R (Nat.le_of_lt hRn) hRp).1
    (∃ k ≤ R + 1, (k, 1) ∈ blockBreakdownPoints Ustat X) ∧
      bpRow Ustat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      bpCol Ustat X = 1 ∧
      1 ≤ rowBreakdownPoint Ustat X ∧
      rowBreakdownPoint Ustat X ≤ R + 1 ∧
      colBreakdownPoint Ustat X = 1 :=
  elSvdSubspaces_left_breakdown_of_exists_min hρ.nonneg hρ.coercive hReg.upper_P1 hReg.upper_P2
    (fun Y ↦ by
      have hkn : 0 < n := Nat.lt_of_lt_of_le hR (Nat.le_of_lt hRn)
      have hkp : 0 < p := Nat.lt_of_lt_of_le hR hRp
      exact ⟨_, elSvdStepChoice_mem ρ P1 P2 Y hkn hkp _ _,
        elSvdStepChoice_isMinOn hρ hReg Y hkn hkp _ _⟩)
    X hR hRn hRp

/-- **Theorem 2 (ii) (`\label{thm:bd_rho}`)**: for any `n × p` real matrix `X` and `1 ≤ R ≤ n`,
`R < p`, under coercive nonnegative lower-semicontinuous element-wise losses `ρ_{ij}` and
sphere-upper-bounded, sphere-lower-semicontinuous regularizers `P₁, P₂`, the ELSVD right singular
subspace `V_R^ρ(X)` satisfies:
1. `(1, l) ∈ BP(V_R^ρ; X)` for some `l ≤ R + 1`,
2. `bp_{row}(V_R^ρ; X) = 1` (and `rowBreakdownPoint = 1`),
3. `bp_{col}(V_R^ρ; X) ≤ R + 1` (and `1 ≤ colBreakdownPoint ≤ R + 1`). -/
theorem elSvdSubspaces_right_breakdown {n p : ℕ}
    {ρ : Fin n → Fin p → ℝ → ℝ} (hρ : IsCoerciveElementwiseLoss ρ)
    {P1 : EuclideanSpace ℝ (Fin n) → ℝ} {P2 : EuclideanSpace ℝ (Fin p) → ℝ}
    (hReg : IsBoundedSphereRegularizers P1 P2)
    (X : Matrix (Fin n) (Fin p) ℝ) {R : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) (hRp : R < p) :
    let Vstat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R p :=
      fun Y ↦ (elSvdSubspaces ρ P1 P2 Y R hRn (Nat.le_of_lt hRp)).2
    (∃ l ≤ R + 1, (1, l) ∈ blockBreakdownPoints Vstat X) ∧
      bpRow Vstat X = 1 ∧
      bpCol Vstat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      rowBreakdownPoint Vstat X = 1 ∧
      1 ≤ colBreakdownPoint Vstat X ∧
      colBreakdownPoint Vstat X ≤ R + 1 :=
  elSvdSubspaces_right_breakdown_of_exists_min hρ.nonneg hρ.coercive hReg.upper_P1 hReg.upper_P2
    (fun Y ↦ by
      have hkn : 0 < n := Nat.lt_of_lt_of_le hR hRn
      have hkp : 0 < p := Nat.lt_of_lt_of_le hR (Nat.le_of_lt hRp)
      exact ⟨_, elSvdStepChoice_mem ρ P1 P2 Y hkn hkp _ _,
        elSvdStepChoice_isMinOn hρ hReg Y hkn hkp _ _⟩)
    X hR hRn hRp

/-- Quadratic-loss specialization (`ρ_{ij}(z) = z²`, `P₁ = 0`, `P₂ = 0`) of `Theorem 2`. -/
theorem elSvdSubspaces_quadratic_breakdown {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {R : ℕ} (hR : 1 ≤ R) (hRn : R < n) (hRp : R ≤ p) :
    let Ustat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R n :=
      fun Y ↦ (elSvdSubspaces (fun _ _ z ↦ z ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) Y
        R (Nat.le_of_lt hRn) hRp).1
    (∃ k ≤ R + 1, (k, 1) ∈ blockBreakdownPoints Ustat X) ∧
      bpRow Ustat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      bpCol Ustat X = 1 := by
  have hρ : IsCoerciveElementwiseLoss (fun (_ : Fin n) (_ : Fin p) (z : ℝ) ↦ z ^ 2) :=
    ⟨fun _ _ ↦ Continuous.lowerSemicontinuous (by fun_prop), fun _ _ z ↦ sq_nonneg z,
      fun _ _ M ↦ ⟨max 1 M, fun z hz ↦ by
        have hz1 : 1 ≤ |z| := (le_max_left 1 M).trans hz
        have hzM : M ≤ |z| := (le_max_right 1 M).trans hz
        rw [← sq_abs]
        nlinarith⟩⟩
  have hReg : IsBoundedSphereRegularizers
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin p) ↦ (0 : ℝ)) :=
    ⟨continuousOn_const.lowerSemicontinuousOn, ⟨0, fun _ _ ↦ le_rfl⟩,
      continuousOn_const.lowerSemicontinuousOn, ⟨0, fun _ _ ↦ le_rfl⟩⟩
  obtain ⟨h1, h2, h3, _⟩ := elSvdSubspaces_left_breakdown hρ hReg X hR hRn hRp
  refine ⟨h1, h2, h3⟩

end ElSvdBreakdown

/-! ### 3. Standard SVD Subspace Breakdown (`Proposition 1`, `\label{thm:bd_svd}`) -/

section StandardSvdBreakdown

/-- **Proposition 1 (i) (`\label{thm:bd_svd}`)**: for any `n × p` real matrix `X` and `1 ≤ R < n`,
`R ≤ p`, the rank-`R` left singular subspace `U_R(X) = leftSingularSubspace X R hRn` satisfies:
1. `(k, 1) ∈ BP(U_R; X)` for some `k ≤ R + 1`,
2. `bp_{row}(U_R; X) ≤ R + 1` (and `1 ≤ rowBreakdownPoint ≤ R + 1`),
3. `bp_{col}(U_R; X) = 1` (and `colBreakdownPoint = 1`). -/
theorem leftSingularSubspace_breakdown {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {R : ℕ} (hR : 1 ≤ R) (hRn : R < n) (hRp : R ≤ p) :
    let Ustat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R n :=
      fun Y ↦ leftSingularSubspace Y R (Nat.le_of_lt hRn)
    (∃ k ≤ R + 1, (k, 1) ∈ blockBreakdownPoints Ustat X) ∧
      bpRow Ustat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧ bpCol Ustat X = 1 ∧
      1 ≤ rowBreakdownPoint Ustat X ∧ rowBreakdownPoint Ustat X ≤ R + 1 ∧
      colBreakdownPoint Ustat X = 1 := by
  intro Ustat
  have hRn' : R ≤ n := Nat.le_of_lt hRn
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le hR hRp
  let j0 : Fin p := ⟨0, hp_pos⟩
  let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
  obtain ⟨w, hw_norm, hw_orth, hsupp_le⟩ :=
    exists_unit_supported_orthogonal_of_finrank_lt hRn (Ustat X)
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ w.ofLp i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw0 : w = 0 := by
      ext i; by_contra hi
      exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    rw [hw0, norm_zero] at hw_norm; norm_num at hw_norm
  let CX : ℝ := Matrix.spectralNorm X + Matrix.spectralNorm Xᵀ
  have hCX_nonneg : 0 ≤ CX :=
    add_nonneg (Matrix.spectralNorm_nonneg X) (Matrix.spectralNorm_nonneg Xᵀ)
  have hbd_blk : BreaksDownAtBlock Ustat X S.card 1 := by
    rw [breaksDownAtBlock_iff_forall]
    intro ε hε
    let δ : ℝ := breakdownPerturbationDelta ε
    obtain ⟨hδ_pos, hδ_le_half, hδ_arc⟩ := breakdownPerturbationDelta_props hε
    let c₀ : ℝ := (CX + 1) / δ
    have hc₀_pos : 0 < c₀ := by positivity
    let Z : Matrix (Fin n) (Fin p) ℝ := X + rankOneMatrix (c₀ • w) e0
    have hZ_blk : BlockCorrupted X Z S.card 1 := by
      refine ⟨S, {j0}, le_rfl, by simp, fun i j hij ↦ ?_⟩
      simp only [Z, Matrix.add_apply, rankOneMatrix_apply, PiLp.smul_apply, smul_eq_mul, e0]
      rcases hij with hi | hj
      · have hw0 : w.ofLp i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        simp [hw0]
      · have hjne : j ≠ j0 := Finset.mem_singleton.not.1 hj
        simp [hjne]
    let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le hR hRn'⟩
    let u₁ : EuclideanSpace ℝ (Fin n) := leftSingularVec Z i0
    have hu₁_norm : ‖u₁‖ = 1 := norm_leftSingularVec Z i0
    have hZ_sv0 : c₀ - Matrix.spectralNorm X ≤ Z.singularValue 0 := by
      have hle_op : ‖Z.toEuclideanLin e0‖ ≤ Matrix.spectralNorm Z := by
        rw [Matrix.spectralNorm_def]
        simpa [he0_norm] using Z.toEuclideanLin.toContinuousLinearMap.le_opNorm e0
      have hop_eq : Matrix.spectralNorm Z = Z.singularValue 0 :=
        (Matrix.singularValue_zero_eq_spectralNorm Z).symm
      have hZe0 : Z.toEuclideanLin e0 = X.toEuclideanLin e0 + c₀ • w := by
        ext i
        simp only [Z, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.add_apply, rankOneMatrix_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          e0, PiLp.single_apply, add_mul, Finset.sum_add_distrib]
        congr 1; simp
      have hnorm_Ze0 : c₀ - Matrix.spectralNorm X ≤ ‖Z.toEuclideanLin e0‖ := by
        have htri := norm_sub_norm_le (c₀ • w) (-X.toEuclideanLin e0)
        rw [sub_neg_eq_add, add_comm, ← hZe0, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hc₀_pos, hw_norm, mul_one] at htri
        have hX_le : ‖X.toEuclideanLin e0‖ ≤ Matrix.spectralNorm X := by
          rw [Matrix.spectralNorm_def]
          simpa [he0_norm] using X.toEuclideanLin.toContinuousLinearMap.le_opNorm e0
        linarith
      linarith
    have hZ_sv0_upper : Z.singularValue 0 ≤ Matrix.spectralNorm Xᵀ + c₀ * |⟪u₁, w⟫_ℝ| := by
      have hnorm_Ztu : ‖Zᵀ.toEuclideanLin u₁‖ = Z.singularValue 0 := by
        simpa [u₁, i0] using norm_toEuclideanLin_transpose_leftSingularVec Z i0
      have hZtu_eq : Zᵀ.toEuclideanLin u₁ = Xᵀ.toEuclideanLin u₁ + (c₀ * ⟪u₁, w⟫_ℝ) • e0 := by
        ext j
        simp only [Z, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.add_apply, rankOneMatrix_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, e0, PiLp.single_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, add_mul, Finset.sum_add_distrib]
        congr 1
        by_cases hj : j = j0
        · subst hj; simp only [↓reduceIte, mul_one]; simp_rw [mul_assoc]; rw [← Finset.mul_sum]
        · simp [hj]
      rw [← hnorm_Ztu, hZtu_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Matrix.spectralNorm_def]
        simpa [hu₁_norm] using Xᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm u₁
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc₀_pos, he0_norm, mul_one]
    have hclose : 1 - δ ≤ |⟪u₁, w⟫_ℝ| := by
      have hmul : c₀ * (1 - δ) ≤ c₀ * |⟪u₁, w⟫_ℝ| := by
        have h1 : c₀ * (1 - δ) = c₀ - (CX + 1) := by
          have hcd : c₀ * δ = CX + 1 := div_mul_cancel₀ _ hδ_pos.ne'; linarith
        dsimp only [CX] at h1; linarith
      exact le_of_mul_le_mul_left hmul hc₀_pos
    have hu₁_mem : u₁ ∈ (Ustat Z).toEuclidean := by
      dsimp only [Ustat]; rw [toEuclidean_leftSingularSubspace]
      exact Submodule.subset_span ⟨⟨0, hR⟩, rfl⟩
    have hang_ge := subspaceAngle_ge_arcsin_sqrt_one_sub_of_unit_orthogonal_close
      (Ustat X) (Ustat Z) hw_norm hw_orth hu₁_norm hu₁_mem hδ_le_half hclose
    have hang_gt : Real.pi / 2 - ε < subspaceAngle (Ustat Z) (Ustat X) := by
      rw [subspaceAngle_comm]; exact hδ_arc.trans_le hang_ge
    exact ⟨Z, hZ_blk, hang_gt⟩
  exact left_breakdown_summary_of_breaksDownAtBlock hS_ne hsupp_le hbd_blk

/-- **Proposition 1 (ii) (`\label{thm:bd_svd}`)**: for any `n × p` real matrix `X` and `1 ≤ R ≤ n`,
`R < p`, the rank-`R` right singular subspace `V_R(X) = rightSingularSubspace X R hRp` satisfies:
1. `(1, l) ∈ BP(V_R; X)` for some `l ≤ R + 1`,
2. `bp_{row}(V_R; X) = 1` (and `rowBreakdownPoint = 1`),
3. `bp_{col}(V_R; X) ≤ R + 1` (and `1 ≤ colBreakdownPoint ≤ R + 1`). -/
theorem rightSingularSubspace_breakdown {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {R : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) (hRp : R < p) :
    let Vstat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R p :=
      fun Y ↦ rightSingularSubspace Y R (Nat.le_of_lt hRp)
    (∃ l ≤ R + 1, (1, l) ∈ blockBreakdownPoints Vstat X) ∧
      bpRow Vstat X = 1 ∧ bpCol Vstat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      rowBreakdownPoint Vstat X = 1 ∧ 1 ≤ colBreakdownPoint Vstat X ∧
      colBreakdownPoint Vstat X ≤ R + 1 := by
  intro Vstat
  let UstatT : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R p :=
    fun Y ↦ leftSingularSubspace Y R (Nat.le_of_lt hRp)
  have hdual : ∀ Y : Matrix (Fin n) (Fin p) ℝ, UstatT Yᵀ = Vstat Y := fun Y ↦
    leftSingularSubspace_eq_rightSingularSubspace_transpose Yᵀ R (Nat.le_of_lt hRp)
  obtain ⟨⟨l, hl_le, hmem⟩, hrow_le, hcol_eq, hrow_nat_pos, hrow_nat_le, hcol_nat⟩ :=
    leftSingularSubspace_breakdown Xᵀ hR hRp hRn
  refine ⟨⟨l, hl_le, (mem_blockBreakdownPoints_transpose hdual X 1 l).1 hmem⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← bpCol_transpose hdual X]; exact hcol_eq
  · rw [← bpRow_transpose hdual X]; exact hrow_le
  · rw [colBreakdownPoint_eq_rowBreakdownPoint_transpose] at hcol_nat; exact hcol_nat
  · rw [colBreakdownPoint_def, ← bpRow_transpose hdual X]; exact hrow_nat_pos
  · rw [colBreakdownPoint_def, ← bpRow_transpose hdual X]; exact hrow_nat_le

end StandardSvdBreakdown

/-! ### 4. Full-Rank Boundary (`R = n` / `R = p`) -/

section FullRankBoundary

/-- **Full-rank boundary theorem**: when `R = d`, `TauCeti.finiteGrassmannian ℝ d d` contains only
the full ambient space, so any Grassmannian-valued statistic `f` has `subspaceAngle` identically
`0`, `bpRow f X = ⊤`, `bpCol f X = ⊤`, and `blockBreakdownPoints f X = ∅`.
This explains why `Proposition 1` and `Theorem 2` require `R < n` (for left singular subspaces)
and `R < p` (for right singular subspaces). -/
theorem no_breakdown_of_rank_eq_dim {n p d : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ d d)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (∀ Z, subspaceAngle (f Z) (f X) = 0) ∧
      bpRow f X = ⊤ ∧ bpCol f X = ⊤ ∧ blockBreakdownPoints f X = ∅ := by
  have heq : ∀ V W : TauCeti.finiteGrassmannian ℝ d d, V = W := fun V W ↦ by
    apply toEuclidean_injective
    have hV : V.toEuclidean = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_toEuclidean V).trans finrank_euclideanSpace_fin.symm)
    have hW : W.toEuclidean = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_toEuclidean W).trans finrank_euclideanSpace_fin.symm)
    rw [hV, hW]
  have hang : ∀ Z, subspaceAngle (f Z) (f X) = 0 := fun Z ↦ by
    rw [heq (f Z) (f X), subspaceAngle_self]
  have hno_blk : ∀ k l, ¬ BreaksDownAtBlock f X k l := by
    intro k l hbd
    rw [breaksDownAtBlock_iff_forall] at hbd
    obtain ⟨Z, _, hgt⟩ := hbd 1 zero_lt_one
    rw [hang Z] at hgt; linarith [Real.pi_pos, Real.two_le_pi]
  have hbp_row : bpRow f X = ⊤ := by
    rw [bpRow_def, eq_top_iff]
    refine le_sInf fun x ⟨k, ⟨_, _, hbd⟩, _⟩ ↦ False.elim ?_
    exact hno_blk k p ((breaksDownAtRows_iff_block f X k).1 hbd)
  have hbp_col : bpCol f X = ⊤ := by
    rw [bpCol_def, eq_top_iff]
    refine le_sInf fun x ⟨l, ⟨_, _, hbd⟩, _⟩ ↦ False.elim ?_
    exact hno_blk n l ((breaksDownAtCols_iff_block f X l).1 hbd)
  have hbp_empty : blockBreakdownPoints f X = ∅ := by
    ext ⟨k, l⟩
    simp only [mem_blockBreakdownPoints_iff, isBlockBreakdownPoint_def, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hup, _⟩; exact hno_blk k l (hup k l le_rfl le_rfl)
  exact ⟨hang, hbp_row, hbp_col, hbp_empty⟩

end FullRankBoundary

end

end Papers.arxiv_2402_09754
