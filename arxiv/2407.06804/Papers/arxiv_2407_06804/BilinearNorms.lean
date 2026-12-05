module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Caro-Montoya,
   Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, "The sharp constants in the real
   anisotropic Littlewood’s 4/3 inequality and applications", arXiv:2407.06804,
   https://arxiv.org/abs/2407.06804, DOI: https://doi.org/10.1090/proc/17367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Coordinate Vectors, Operator Norms, and Anisotropic Mixed Norms on `c₀(𝕜)`

This module establishes the coordinate-vector calculus, finite-matrix constructors, and anisotropic
mixed `ℓ_{a,b}`-norms for continuous bilinear forms `A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)`
(`𝕜 ∈ {ℝ, ℂ}`), formalizing the Section 1 foundations of Caro-Montoya, Núñez-Alarcón, and
Serrano-Rodríguez (*The sharp constants in the real anisotropic Littlewood's 4/3 inequality and
applications*, `arXiv:2407.06804`).

## Main declarations

- **Coordinate vectors and operator norm tools**:
  `Papers.arxiv_2407_06804.basisVec`, `opNorm_bilin_le_of_unitBall`, `opNorm_bilin_eq_sSup`,
  `bilin_apply_sum_basisVec`, `norm_bilin_basisVec_le`, `enorm_bilin_basisVec_le`,
  `hasSum_bilin_apply_basisVec_right`, `hasSum_bilin_apply_basisVec_left`, `bilin_apply_eq_tsum`,
  `mkBilinFinset`, `mkBilinFinset_apply`, `mkBilinFinset_basisVec`,
  `norm_mkBilinFinset_le_sum`, `mkBilinFinset_of_norm_bound`.
- **Anisotropic mixed `ℓ_{a,b}`-norms**:
  `seqFinsetENorm`, `seqTSumENorm`, `bilinRowENorm`, `bilinAnisoENorm`,
  `bilinAnisoENorm_eq_iSup_range`, `bilinAnisoENorm_smul`, `bilinAnisoENorm_mono`,
  `bilinAnisoENorm_mkBilinFinset`.

## Source correspondence

Corresponds to Section 1 of `arXivDDN2025.tex`:
- Canonical coordinate vectors `(e^{(n)})_{n ≥ 1}` and bilinear operator norm: `basisVec`,
  `opNorm_bilin_le_of_unitBall`, `opNorm_bilin_eq_sSup`.
- Eq. (`\maltese`) and `∞`-conventions for `‖A‖_{a, b}`: `seqFinsetENorm`, `seqTSumENorm`,
  `bilinRowENorm`, `bilinAnisoENorm`, `bilinAnisoENorm_eq_iSup_range`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2407_06804

/-! ### 1. Coordinate Vectors and Continuous Bilinear Forms on `c₀` -/

section BasisAndOperatorNorm

/-- The `n`-th canonical unit coordinate vector `e^{(n)} = ZeroAtInftyContinuousMap.single n 1`
in `C₀(ℕ, 𝕜)`. -/
noncomputable def basisVec (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) : C₀(ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.single n (1 : 𝕜)

/-- Identification of `basisVec 𝕜 n` with `ZeroAtInftyContinuousMap.single n 1`. -/
theorem basisVec_eq_single_one (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) :
    basisVec 𝕜 n = ZeroAtInftyContinuousMap.single n (1 : 𝕜) := by
  rw [basisVec]

/-- Coordinate evaluation of `basisVec 𝕜 n` at index `m`. -/
@[simp]
theorem basisVec_apply (𝕜 : Type*) [NormedField 𝕜] (n m : ℕ) :
    basisVec 𝕜 n m = if m = n then (1 : 𝕜) else 0 := by
  rw [basisVec_eq_single_one, ZeroAtInftyContinuousMap.single_apply]

/-- Every canonical coordinate vector `basisVec 𝕜 n` has norm `1`. -/
@[simp]
theorem norm_basisVec (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) : ‖basisVec 𝕜 n‖ = 1 := by
  rw [basisVec_eq_single_one, ZeroAtInftyContinuousMap.norm_single, norm_one]

/-- Every canonical coordinate vector `basisVec 𝕜 n` has `nnnorm` equal to `1`. -/
@[simp]
theorem nnnorm_basisVec (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) : ‖basisVec 𝕜 n‖₊ = 1 := by
  ext; simp

/-- Every canonical coordinate vector `basisVec 𝕜 n` has `enorm` equal to `1`. -/
theorem enorm_basisVec (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) : ‖basisVec 𝕜 n‖ₑ = 1 := by
  simp [eNorm_eq_nnNorm]

section OperatorNorm

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If a continuous bilinear form `A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)` is bounded by
`C ≥ 0` on the closed unit balls of `C₀(ℕ, 𝕜)`, then `‖A‖ ≤ C`. -/
theorem opNorm_bilin_le_of_unitBall (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x y : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖A x y‖ ≤ C) : ‖A‖ ≤ C := by
  refine A.opNorm_le_bound₂ hC0 fun x y ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  let x' : C₀(ℕ, 𝕜) := (‖x‖ : 𝕜)⁻¹ • x
  let y' : C₀(ℕ, 𝕜) := (‖y‖ : 𝕜)⁻¹ • y
  have hx' : ‖x'‖ ≤ 1 := by
    simp [x', norm_smul, norm_inv, inv_mul_cancel₀ hx_pos.ne']
  have hy' : ‖y'‖ ≤ 1 := by
    simp [y', norm_smul, norm_inv, inv_mul_cancel₀ hy_pos.ne']
  have hbound : ‖A x' y'‖ ≤ C := hC x' y' hx' hy'
  have hscale : A x' y' = (‖x‖ : 𝕜)⁻¹ * (‖y‖ : 𝕜)⁻¹ * A x y := by
    simp only [x', y', map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hscale, norm_mul, norm_mul, norm_inv, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg (norm_nonneg x) (norm_nonneg y))
  have hsimp : (‖x‖ * ‖y‖) * (‖x‖⁻¹ * ‖y‖⁻¹ * ‖A x y‖) = ‖A x y‖ := by
    field_simp [hx_pos.ne', hy_pos.ne']
  rw [hsimp] at hmul
  exact hmul.trans_eq (by ring)

/-- The operator norm of a continuous bilinear form `A` on `C₀(ℕ, 𝕜)` equals the supremum of
`‖A x y‖` over `‖x‖ ≤ 1` and `‖y‖ ≤ 1`. -/
theorem opNorm_bilin_eq_sSup (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    ‖A‖ = sSup {r : ℝ | ∃ x y : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = ‖A x y‖} := by
  have hne : {r : ℝ | ∃ x y : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = ‖A x y‖}.Nonempty :=
    ⟨0, ⟨0, 0, by simp, by simp, by simp⟩⟩
  refine (csSup_eq_of_forall_le_of_forall_lt_exists_gt hne ?_ fun ub hub ↦ ?_).symm
  · rintro r ⟨x, y, hx, hy, rfl⟩
    simpa only [mul_one] using A.le_of_opNorm₂_le_of_le le_rfl hx hy
  · obtain ⟨x, hx, hAx⟩ := A.exists_lt_apply_of_lt_opNorm hub
    obtain ⟨y, hy, hAxy⟩ := (A x).exists_lt_apply_of_lt_opNorm hAx
    exact ⟨‖A x y‖, ⟨x, y, hx.le, hy.le, rfl⟩, hAxy⟩

/-- Evaluation of a bilinear form `A` on finite linear combinations of canonical coordinate
vectors `basisVec 𝕜`. -/
theorem bilin_apply_sum_basisVec (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜))
    (s t : Finset ℕ) (c d : ℕ → 𝕜) :
    A (∑ k ∈ s, c k • basisVec 𝕜 k) (∑ j ∈ t, d j • basisVec 𝕜 j) =
      ∑ k ∈ s, ∑ j ∈ t, c k * d j * A (basisVec 𝕜 k) (basisVec 𝕜 j) := by
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every matrix entry `A (basisVec 𝕜 k) (basisVec 𝕜 j)` has norm at most `‖A‖`. -/
theorem norm_bilin_basisVec_le (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k j : ℕ) :
    ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ ≤ ‖A‖ := by
  simpa using A.le_opNorm₂ (basisVec 𝕜 k) (basisVec 𝕜 j)

/-- Every matrix entry `A (basisVec 𝕜 k) (basisVec 𝕜 j)` has `enorm` at most `‖A‖ₑ`. -/
theorem enorm_bilin_basisVec_le (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k j : ℕ) :
    ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ ≤ ‖A‖ₑ := by
  simpa [enorm_basisVec] using A.le_opENorm₂ (basisVec 𝕜 k) (basisVec 𝕜 j)

/-- Coordinate expansion in the second argument for any continuous bilinear form on `C₀(ℕ, 𝕜)`. -/
theorem hasSum_bilin_apply_basisVec_right (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜))
    (x y : C₀(ℕ, 𝕜)) : HasSum (fun j : ℕ ↦ y j * A x (basisVec 𝕜 j)) (A x y) := by
  simpa [basisVec_eq_single_one, mul_comm] using
    ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul (A x) y

/-- Coordinate expansion in the first argument for any continuous bilinear form on `C₀(ℕ, 𝕜)`. -/
theorem hasSum_bilin_apply_basisVec_left (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜))
    (x y : C₀(ℕ, 𝕜)) : HasSum (fun k : ℕ ↦ x k * A (basisVec 𝕜 k) y) (A x y) := by
  let Λ : StrongDual 𝕜 C₀(ℕ, 𝕜) := (ContinuousLinearMap.apply 𝕜 𝕜 y).comp A
  simpa [Λ, basisVec_eq_single_one, mul_comm] using
    ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul Λ x

/-- Iterated coordinate series expansion `A x y = ∑' k, x k * ∑' j, y j * A e_k e_j`. -/
theorem bilin_apply_eq_tsum (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (x y : C₀(ℕ, 𝕜)) :
    A x y = ∑' k : ℕ, x k * ∑' j : ℕ, y j * A (basisVec 𝕜 k) (basisVec 𝕜 j) := by
  rw [(hasSum_bilin_apply_basisVec_left A x y).tsum_eq.symm]
  exact tsum_congr fun k ↦ by rw [(hasSum_bilin_apply_basisVec_right A (basisVec 𝕜 k) y).tsum_eq]

end OperatorNorm

section MkBilin

/-- Construct a continuous bilinear form `C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)` from a finite
`m × n` scalar matrix `M` supported on `Finset.range m ×ˢ Finset.range n`. -/
noncomputable def mkBilinFinset (𝕜 : Type*) [RCLike 𝕜] (m n : ℕ) (M : ℕ → ℕ → 𝕜) :
    C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  let L : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun x :=
        { toFun y := ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, M k j * x k * y j
          map_add' y₁ y₂ := by
            simp only [FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' c y := by
            simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring }
      map_add' x₁ x₂ := by
        ext y
        simp only [FunLike.coe_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' c x := by
        ext y
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  L.mkContinuous₂ (∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, ‖M k j‖) fun x y ↦ by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have htri : ‖∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, M k j * x k * y j‖ ≤
        ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, ‖M k j‖ * ‖x k‖ * ‖y j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      simp only [norm_mul, le_rfl]
    refine htri.trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm k) (norm_nonneg _))
        (y.norm_coe_le_norm j) (norm_nonneg _) (by positivity)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Evaluation formula for `mkBilinFinset`. -/
@[simp]
theorem mkBilinFinset_apply (m n : ℕ) (M : ℕ → ℕ → 𝕜) (x y : C₀(ℕ, 𝕜)) :
    mkBilinFinset 𝕜 m n M x y =
      ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, M k j * x k * y j := by
  rw [mkBilinFinset]; rfl

/-- Matrix entry evaluation of `mkBilinFinset` on canonical coordinate vectors `basisVec 𝕜`. -/
theorem mkBilinFinset_basisVec (m n : ℕ) (M : ℕ → ℕ → 𝕜) (k j : ℕ) :
    mkBilinFinset 𝕜 m n M (basisVec 𝕜 k) (basisVec 𝕜 j) =
      if k < m ∧ j < n then M k j else 0 := by
  rw [mkBilinFinset_apply]
  have hinner (k' : ℕ) :
      (∑ j' ∈ Finset.range n, M k' j' * basisVec 𝕜 k k' * basisVec 𝕜 j j') =
        if j < n then M k' j * basisVec 𝕜 k k' else 0 := by
    simp only [basisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  simp_rw [hinner]
  by_cases hj : j < n
  · simp [hj, basisVec_apply, Finset.sum_ite_eq']
  · simp [hj]

/-- Entrywise `ℓ_1` upper bound on the operator norm of `mkBilinFinset`. -/
theorem norm_mkBilinFinset_le_sum (m n : ℕ) (M : ℕ → ℕ → 𝕜) :
    ‖mkBilinFinset 𝕜 m n M‖ ≤ ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, ‖M k j‖ := by
  refine opNorm_bilin_le_of_unitBall _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x y hx hy ↦ ?_
  rw [mkBilinFinset_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((y.norm_coe_le_norm j).trans hy) |>.trans
    (mul_le_of_le_one_right (norm_nonneg _) ((x.norm_coe_le_norm k).trans hx))

/-- Bounding `‖mkBilinFinset 𝕜 m n M‖` via a uniform bound on the unit balls. -/
theorem mkBilinFinset_of_norm_bound (m n : ℕ) (M : ℕ → ℕ → 𝕜) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, M k j * x k * y j‖ ≤ C) :
    ‖mkBilinFinset 𝕜 m n M‖ ≤ C :=
  opNorm_bilin_le_of_unitBall (mkBilinFinset 𝕜 m n M) hC0 fun x y hx hy ↦ by
    simpa only [mkBilinFinset_apply] using hC x y hx hy

end MkBilin

end BasisAndOperatorNorm

/-! ### 2. Anisotropic Mixed Norms on Bilinear Forms -/

section AnisotropicENorm

/-- Finite-set `ℓ_p` `enorm` of a nonnegative extended real family `f : α → ℝ≥0∞` (`s.sup f`
at `p = ∞`). -/
noncomputable def seqFinsetENorm {α : Type*} (p : ℝ≥0∞) (s : Finset α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then s.sup f else (∑ j ∈ s, f j ^ p.toReal) ^ (1 / p.toReal)

/-- Unfolding lemma for `seqFinsetENorm`. -/
theorem seqFinsetENorm_def {α : Type*} (p : ℝ≥0∞) (s : Finset α) (f : α → ℝ≥0∞) :
    seqFinsetENorm p s f =
      if p = ∞ then s.sup f else (∑ j ∈ s, f j ^ p.toReal) ^ (1 / p.toReal) := by
  rw [seqFinsetENorm]

/-- At `p = ∞`, `seqFinsetENorm ∞ s f = s.sup f`. -/
@[simp]
theorem seqFinsetENorm_top {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    seqFinsetENorm ∞ s f = s.sup f := by
  rw [seqFinsetENorm_def, ite_eq_left rfl]

/-- For `p ≠ ∞`, `seqFinsetENorm p s f` is the `p`-th power sum raised to `1 / p.toReal`. -/
theorem seqFinsetENorm_of_ne_top {α : Type*} {p : ℝ≥0∞} (hp : p ≠ ∞) (s : Finset α)
    (f : α → ℝ≥0∞) : seqFinsetENorm p s f = (∑ j ∈ s, f j ^ p.toReal) ^ (1 / p.toReal) := by
  rw [seqFinsetENorm_def, ite_eq_right hp]

/-- Monotonicity of `seqFinsetENorm` in the finite index set (`0 < p`). -/
theorem seqFinsetENorm_mono_finset {α : Type*} {p : ℝ≥0∞} (hp : 0 < p) {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ≥0∞) : seqFinsetENorm p s f ≤ seqFinsetENorm p t f := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [seqFinsetENorm_top]; exact Finset.sup_mono hst
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [seqFinsetENorm_of_ne_top hp_top, seqFinsetENorm_of_ne_top hp_top]
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset hst) (by positivity)

/-- Pointwise monotonicity of `seqFinsetENorm` (`0 < p`). -/
theorem seqFinsetENorm_mono {α : Type*} {p : ℝ≥0∞} (hp : 0 < p) (s : Finset α)
    {f g : α → ℝ≥0∞} (hfg : ∀ j ∈ s, f j ≤ g j) :
    seqFinsetENorm p s f ≤ seqFinsetENorm p s g := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [seqFinsetENorm_top]; exact Finset.sup_mono_fun hfg
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [seqFinsetENorm_of_ne_top hp_top, seqFinsetENorm_of_ne_top hp_top]
    exact ENNReal.rpow_le_rpow
      (Finset.sum_le_sum fun j hj ↦ ENNReal.rpow_le_rpow (hfg j hj) hp_pos.le) (by positivity)

/-- Monotonicity of `seqFinsetENorm` in the exponent (`0 < p ≤ q`): `‖f‖_{ℓ_q(s)} ≤ ‖f‖_{ℓ_p(s)}`.
-/
theorem seqFinsetENorm_mono_exponent {α : Type*} {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    (s : Finset α) (f : α → ℝ≥0∞) : seqFinsetENorm q s f ≤ seqFinsetENorm p s f := by
  have le_seqFinsetENorm_of_mem {r : ℝ≥0∞} (hr : 0 < r) {j : α} (hj : j ∈ s) :
      f j ≤ seqFinsetENorm r s f := by
    rcases eq_or_ne r ∞ with rfl | hr_top
    · simp only [seqFinsetENorm_top]; exact Finset.le_sup hj
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
      rw [seqFinsetENorm_of_ne_top hr_top]
      have h1 : f j ^ r.toReal ≤ ∑ i ∈ s, f i ^ r.toReal :=
        Finset.single_le_sum (f := fun i ↦ f i ^ r.toReal) (fun _ _ ↦ bot_le) hj
      have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hr_pos.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one] at h2
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [seqFinsetENorm_top]
    exact Finset.sup_le fun j hj ↦ le_seqFinsetENorm_of_mem hp hj
  · have hp_top : p ≠ ∞ := ne_top_of_le_ne_top hq_top hpq
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (hp.trans_le hpq).ne' hq_top
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    set S : ℝ≥0∞ := seqFinsetENorm p s f
    rcases eq_or_ne S 0 with hS0 | hS0
    · have hzero : ∀ j ∈ s, f j = 0 := fun j hj ↦
        le_antisymm ((le_seqFinsetENorm_of_mem hp hj).trans hS0.le) bot_le
      rw [seqFinsetENorm_of_ne_top hq_top]
      have hsum0 : ∑ j ∈ s, f j ^ q.toReal = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, ENNReal.zero_rpow_of_pos hq_pos]
      rw [hsum0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq_pos)]
      exact bot_le
    rcases eq_or_ne S ⊤ with hStop | hStop
    · simp [S, hStop]
    · have hterm (j : α) (hj : j ∈ s) : (f j / S) ^ q.toReal ≤ (f j / S) ^ p.toReal :=
        ENNReal.rpow_le_rpow_of_exponent_ge
          (ENNReal.div_le_of_le_mul ((one_mul S).symm ▸ le_seqFinsetENorm_of_mem hp hj)) hpq_real
      have hsum_one : ∑ j ∈ s, (f j / S) ^ p.toReal = 1 := by
        have hS_pow : S ^ p.toReal = ∑ j ∈ s, f j ^ p.toReal := by
          dsimp [S]
          rw [seqFinsetENorm_of_ne_top hp_top, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        calc ∑ j ∈ s, (f j / S) ^ p.toReal
            = (∑ j ∈ s, f j ^ p.toReal) / S ^ p.toReal := by
              simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp_pos.le, div_eq_mul_inv, ← Finset.sum_mul]
          _ = S ^ p.toReal / S ^ p.toReal := by rw [hS_pow]
          _ = 1 := ENNReal.div_self (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS0) hStop).ne'
              (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hStop)
      have hdiv_le : ∑ j ∈ s, (f j / S) ^ q.toReal ≤ 1 :=
        (Finset.sum_le_sum hterm).trans hsum_one.le
      have hsum_q : ∑ j ∈ s, f j ^ q.toReal ≤ S ^ q.toReal := by
        have hSq_pos : 0 < S ^ q.toReal := ENNReal.rpow_pos (pos_iff_ne_zero.2 hS0) hStop
        have hSq_top : S ^ q.toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq_pos.le hStop
        have hrew : ∑ j ∈ s, (f j / S) ^ q.toReal = (∑ j ∈ s, f j ^ q.toReal) / S ^ q.toReal := by
          simp_rw [ENNReal.div_rpow_of_nonneg _ _ hq_pos.le, div_eq_mul_inv, ← Finset.sum_mul]
        rw [hrew, ENNReal.div_le_iff hSq_pos.ne' hSq_top, one_mul] at hdiv_le
        exact hdiv_le
      rw [seqFinsetENorm_of_ne_top hq_top]
      have hr := ENNReal.rpow_le_rpow hsum_q (one_div_nonneg.2 hq_pos.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hr

/-- Infinite-series `ℓ_p` `enorm` of a sequence `f : ℕ → ℝ≥0∞` (`⨆ j, f j` at `p = ∞`). -/
noncomputable def seqTSumENorm (p : ℝ≥0∞) (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then ⨆ j : ℕ, f j else (∑' j : ℕ, f j ^ p.toReal) ^ (1 / p.toReal)

/-- Unfolding lemma for `seqTSumENorm`. -/
theorem seqTSumENorm_def (p : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    seqTSumENorm p f =
      if p = ∞ then ⨆ j : ℕ, f j else (∑' j : ℕ, f j ^ p.toReal) ^ (1 / p.toReal) := by
  rw [seqTSumENorm]

/-- At `p = ∞`, `seqTSumENorm ∞ f = ⨆ j, f j`. -/
@[simp]
theorem seqTSumENorm_top (f : ℕ → ℝ≥0∞) : seqTSumENorm ∞ f = ⨆ j : ℕ, f j := by
  rw [seqTSumENorm_def, ite_eq_left rfl]

/-- For `p ≠ ∞`, `seqTSumENorm p f` is `(∑' j, f j ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem seqTSumENorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ∞) (f : ℕ → ℝ≥0∞) :
    seqTSumENorm p f = (∑' j : ℕ, f j ^ p.toReal) ^ (1 / p.toReal) := by
  rw [seqTSumENorm_def, ite_eq_right hp]

/-- Truncation identity: for `0 < p`, `seqTSumENorm p f = ⨆ N, seqFinsetENorm p (range N) f`. -/
theorem seqTSumENorm_eq_iSup_range {p : ℝ≥0∞} (hp : 0 < p) (f : ℕ → ℝ≥0∞) :
    seqTSumENorm p f = ⨆ N : ℕ, seqFinsetENorm p (Finset.range N) f := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [seqTSumENorm_top, seqFinsetENorm_top]
    refine le_antisymm (iSup_le fun j ↦ le_iSup_of_le (j + 1) (Finset.le_sup
      (Finset.mem_range.2 (Nat.lt_succ_self j)))) ?_
    exact iSup_le fun N ↦ Finset.sup_le fun j _ ↦ le_iSup f j
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    simp only [seqTSumENorm_of_ne_top hp_top, seqFinsetENorm_of_ne_top hp_top]
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp_pos)]

/-- Zero sequence has zero `seqTSumENorm` for `0 < p`. -/
@[simp]
theorem seqTSumENorm_zero {p : ℝ≥0∞} (hp : 0 < p) : seqTSumENorm p (fun _ ↦ 0) = 0 := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [seqTSumENorm_of_ne_top hp_top]
    simp [hp_pos]

/-- Positive homogeneity of `seqTSumENorm` for `0 < p`. -/
theorem seqTSumENorm_const_mul {p : ℝ≥0∞} (hp : 0 < p) (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    seqTSumENorm p (fun j ↦ c * f j) = c * seqTSumENorm p f := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [seqTSumENorm_top, ENNReal.mul_iSup]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    simp only [seqTSumENorm_of_ne_top hp_top]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.tsum_mul_left]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp_pos.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Pointwise monotonicity of `seqTSumENorm` (`0 < p`). -/
theorem seqTSumENorm_mono {p : ℝ≥0∞} (hp : 0 < p) {f g : ℕ → ℝ≥0∞} (hfg : ∀ j, f j ≤ g j) :
    seqTSumENorm p f ≤ seqTSumENorm p g := by
  rw [seqTSumENorm_eq_iSup_range hp, seqTSumENorm_eq_iSup_range hp]
  exact iSup_mono fun N ↦ seqFinsetENorm_mono hp _ fun j _ ↦ hfg j

/-- Exponent monotonicity of `seqTSumENorm` for `0 < p ≤ q`: `‖f‖_{ℓ_q} ≤ ‖f‖_{ℓ_p}`. -/
theorem seqTSumENorm_mono_exponent {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (f : ℕ → ℝ≥0∞) :
    seqTSumENorm q f ≤ seqTSumENorm p f := by
  rw [seqTSumENorm_eq_iSup_range (hp.trans_le hpq), seqTSumENorm_eq_iSup_range hp]
  exact iSup_mono fun N ↦ seqFinsetENorm_mono_exponent hp hpq (Finset.range N) f

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `k`-th row `ℓ_a`-norm of a continuous bilinear form
`A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)`. -/
noncomputable def bilinRowENorm (a : ℝ≥0∞) (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜))
    (k : ℕ) : ℝ≥0∞ :=
  seqTSumENorm a (fun j ↦ ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ)

/-- The anisotropic `(a, b)`-mixed norm of a continuous bilinear form `A` on `C₀(ℕ, 𝕜)`. -/
noncomputable def bilinAnisoENorm (a b : ℝ≥0∞)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) : ℝ≥0∞ :=
  seqTSumENorm b (bilinRowENorm a A)

/-- Unfolding lemma for `bilinRowENorm`. -/
theorem bilinRowENorm_def (a : ℝ≥0∞) (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k : ℕ) :
    bilinRowENorm a A k =
      if a = ∞ then ⨆ j : ℕ, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ
      else (∑' j : ℕ, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ ^ a.toReal) ^ (1 / a.toReal) := by
  rw [bilinRowENorm, seqTSumENorm_def]

/-- Unfolding lemma for `bilinAnisoENorm`. -/
theorem bilinAnisoENorm_def (a b : ℝ≥0∞) (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A =
      if b = ∞ then ⨆ k : ℕ, bilinRowENorm a A k
      else (∑' k : ℕ, bilinRowENorm a A k ^ b.toReal) ^ (1 / b.toReal) := by
  rw [bilinAnisoENorm, seqTSumENorm_def]

/-- Expressing `bilinRowENorm` via `seqTSumENorm`. -/
theorem bilinRowENorm_eq_seqTSumENorm (a : ℝ≥0∞) (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜))
    (k : ℕ) :
    bilinRowENorm a A k = seqTSumENorm a (fun j ↦ ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ) := by
  rw [bilinRowENorm]

/-- Expressing `bilinAnisoENorm` via `seqTSumENorm`. -/
theorem bilinAnisoENorm_eq_seqTSumENorm (a b : ℝ≥0∞)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A = seqTSumENorm b (bilinRowENorm a A) := by
  rw [bilinAnisoENorm]

/-- Row `ℓ_∞`-norm formula. -/
@[simp]
theorem bilinRowENorm_top (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k : ℕ) :
    bilinRowENorm ∞ A k = ⨆ j : ℕ, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ := by
  rw [bilinRowENorm_eq_seqTSumENorm, seqTSumENorm_top]

/-- Row `ℓ_a`-norm formula for `a ≠ ∞`. -/
theorem bilinRowENorm_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ∞)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k : ℕ) :
    bilinRowENorm a A k =
      (∑' j : ℕ, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ ^ a.toReal) ^ (1 / a.toReal) := by
  rw [bilinRowENorm_eq_seqTSumENorm, seqTSumENorm_of_ne_top ha]

/-- Outer `ℓ_∞`-norm formula. -/
@[simp]
theorem bilinAnisoENorm_top (a : ℝ≥0∞) (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a ∞ A = ⨆ k : ℕ, bilinRowENorm a A k := by
  rw [bilinAnisoENorm_eq_seqTSumENorm, seqTSumENorm_top]

/-- Outer `ℓ_b`-norm formula for `b ≠ ∞`. -/
theorem bilinAnisoENorm_of_ne_top (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A = (∑' k : ℕ, bilinRowENorm a A k ^ b.toReal) ^ (1 / b.toReal) := by
  rw [bilinAnisoENorm_eq_seqTSumENorm, seqTSumENorm_of_ne_top hb]

/-- The `(∞, ∞)`-norm is the supremum of all matrix entry norms. -/
theorem bilinAnisoENorm_top_top (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm ∞ ∞ A = ⨆ k : ℕ, ⨆ j : ℕ, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ := by
  simp

/-- Finite-exponent anisotropic mixed norm formula (`a < ∞`, `b < ∞`). -/
theorem bilinAnisoENorm_of_ne_top_ne_top {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A =
      (∑' k : ℕ, (∑' j : ℕ, ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ ^ a.toReal) ^
        (b.toReal / a.toReal)) ^ (1 / b.toReal) := by
  rw [bilinAnisoENorm_of_ne_top a hb]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [bilinRowENorm_of_ne_top ha, ← ENNReal.rpow_mul, one_div_mul_eq_div]

/-- Row norm of the zero bilinear form vanishes (`0 < a`). -/
@[simp]
theorem bilinRowENorm_zero {a : ℝ≥0∞} (ha : 0 < a) (k : ℕ) :
    bilinRowENorm a (0 : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) k = 0 := by
  have hzero : (fun j ↦ ‖(0 : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜))
      (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ) = fun _ ↦ 0 := by
    funext j; simp
  rw [bilinRowENorm_eq_seqTSumENorm, hzero, seqTSumENorm_zero ha]

/-- Anisotropic mixed norm of the zero bilinear form vanishes (`0 < a`, `0 < b`). -/
@[simp]
theorem bilinAnisoENorm_zero {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) :
    bilinAnisoENorm a b (0 : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) = 0 := by
  have hfun : bilinRowENorm a (0 : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) = fun _ ↦ 0 :=
    funext fun k ↦ bilinRowENorm_zero ha k
  rw [bilinAnisoENorm_eq_seqTSumENorm, hfun, seqTSumENorm_zero hb]

/-- Scalar homogeneity of `bilinRowENorm` (`0 < a`). -/
theorem bilinRowENorm_smul {a : ℝ≥0∞} (ha : 0 < a) (c : 𝕜)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k : ℕ) :
    bilinRowENorm a (c • A) k = ‖c‖ₑ * bilinRowENorm a A k := by
  have hfun : (fun j ↦ ‖(c • A) (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ) =
      fun j ↦ ‖c‖ₑ * ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ := by
    funext j
    simp [eNorm_mul]
  rw [bilinRowENorm_eq_seqTSumENorm, hfun, seqTSumENorm_const_mul ha,
    ← bilinRowENorm_eq_seqTSumENorm]

/-- Scalar homogeneity of `bilinAnisoENorm` (`0 < a`, `0 < b`). -/
theorem bilinAnisoENorm_smul {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (c : 𝕜)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b (c • A) = ‖c‖ₑ * bilinAnisoENorm a b A := by
  have hfun : bilinRowENorm a (c • A) = fun k ↦ ‖c‖ₑ * bilinRowENorm a A k :=
    funext fun k ↦ bilinRowENorm_smul ha c A k
  rw [bilinAnisoENorm_eq_seqTSumENorm, hfun, seqTSumENorm_const_mul hb,
    ← bilinAnisoENorm_eq_seqTSumENorm]

/-- Truncation lemma: `bilinRowENorm` is the supremum of `Finset.range N` norms (`0 < a`). -/
theorem bilinRowENorm_eq_iSup_range {a : ℝ≥0∞} (ha : 0 < a)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k : ℕ) :
    bilinRowENorm a A k =
      ⨆ N : ℕ, seqFinsetENorm a (Finset.range N)
        (fun j ↦ ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ) :=
  seqTSumENorm_eq_iSup_range ha _

private lemma seqFinsetENorm_iSup_of_monotone {α : Type*} {p : ℝ≥0∞} (hp : 0 < p)
    (s : Finset α) (g : α → ℕ → ℝ≥0∞) (hg : ∀ a, Monotone (g a)) :
    seqFinsetENorm p s (fun a ↦ ⨆ N : ℕ, g a N) =
      ⨆ N : ℕ, seqFinsetENorm p s (fun a ↦ g a N) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [seqFinsetENorm_top]
    refine le_antisymm (Finset.sup_le fun a ha ↦ iSup_mono fun N ↦
      Finset.le_sup (f := fun x ↦ g x N) ha) ?_
    exact iSup_le fun N ↦ Finset.sup_le fun a ha ↦
      le_trans (le_iSup (g a) N) (Finset.le_sup (f := fun x ↦ ⨆ N', g x N') ha)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    simp only [seqFinsetENorm_of_ne_top hp_top]
    have hpow : ∀ a, (⨆ N : ℕ, g a N) ^ p.toReal = ⨆ N : ℕ, g a N ^ p.toReal := fun a ↦
      ENNReal.iSup_rpow_of_pos hp_pos (g a)
    have hmono : ∀ a, Monotone (fun N ↦ g a N ^ p.toReal) := fun a _ _ hmn ↦
      ENNReal.rpow_le_rpow (hg a hmn) hp_pos.le
    simp_rw [hpow]
    rw [ENNReal.finsetSum_iSup_of_monotone hmono, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp_pos)]

/-- Truncation lemma: for `0 < a` and `0 < b`, `bilinAnisoENorm a b A` is the supremum of its
`Finset.range N × Finset.range N` truncations. -/
theorem bilinAnisoENorm_eq_iSup_range {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A =
      ⨆ N : ℕ, seqFinsetENorm b (Finset.range N) (fun k ↦
        seqFinsetENorm a (Finset.range N) (fun j ↦ ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ)) := by
  let R : ℕ → ℕ → ℝ≥0∞ := fun k N ↦
    seqFinsetENorm a (Finset.range N) (fun j ↦ ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ)
  have hR_mono (k : ℕ) : Monotone (R k) := fun _ _ hMN ↦
    seqFinsetENorm_mono_finset ha (Finset.range_mono hMN) _
  have hrow : bilinRowENorm a A = fun k ↦ ⨆ N : ℕ, R k N :=
    funext fun k ↦ bilinRowENorm_eq_iSup_range ha A k
  rw [bilinAnisoENorm_eq_seqTSumENorm, hrow, seqTSumENorm_eq_iSup_range hb]
  have hswap (M : ℕ) :
      seqFinsetENorm b (Finset.range M) (fun k ↦ ⨆ N : ℕ, R k N) =
        ⨆ N : ℕ, seqFinsetENorm b (Finset.range M) (fun k ↦ R k N) :=
    seqFinsetENorm_iSup_of_monotone hb (Finset.range M) R hR_mono
  simp_rw [hswap]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun M N ↦ le_iSup_of_le (max M N) ?_
    exact (seqFinsetENorm_mono_finset hb (Finset.range_mono (le_max_left M N)) _).trans
      (seqFinsetENorm_mono hb (Finset.range (max M N)) fun k _ ↦ hR_mono k (le_max_right M N))
  · exact iSup_le fun N ↦
      le_iSup₂ (f := fun M N ↦ seqFinsetENorm b (Finset.range M) (fun k ↦ R k N)) N N

/-- Finite-exponent truncation lemma for `0 < a < ∞` and `0 < b < ∞`. -/
theorem bilinAnisoENorm_eq_iSup_range_of_ne_top {a b : ℝ≥0∞} (ha : 0 < a) (ha_top : a ≠ ∞)
    (hb : 0 < b) (hb_top : b ≠ ∞) (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A =
      ⨆ N : ℕ, (∑ k ∈ Finset.range N, (∑ j ∈ Finset.range N,
        ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ ^ a.toReal) ^ (b.toReal / a.toReal)) ^
        (1 / b.toReal) := by
  rw [bilinAnisoENorm_eq_iSup_range ha hb A]
  refine iSup_congr fun N ↦ ?_
  rw [seqFinsetENorm_of_ne_top hb_top]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [seqFinsetENorm_of_ne_top ha_top, ← ENNReal.rpow_mul, one_div_mul_eq_div]

/-- Exponent monotonicity of `bilinAnisoENorm` (`0 < a ≤ a'`, `0 < b ≤ b'`):
`‖A‖_{a',b'} ≤ ‖A‖_{a,b}`. -/
theorem bilinAnisoENorm_mono {a a' b b' : ℝ≥0∞} (ha : 0 < a) (haa' : a ≤ a') (hb : 0 < b)
    (hbb' : b ≤ b') (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a' b' A ≤ bilinAnisoENorm a b A := by
  have hrow : ∀ k, bilinRowENorm a' A k ≤ bilinRowENorm a A k := fun k ↦
    seqTSumENorm_mono_exponent ha haa' _
  rw [bilinAnisoENorm_eq_seqTSumENorm, bilinAnisoENorm_eq_seqTSumENorm]
  exact (seqTSumENorm_mono (hb.trans_le hbb') hrow).trans
    (seqTSumENorm_mono_exponent hb hbb' (bilinRowENorm a A))

/-- Each row norm `bilinRowENorm a A k` is bounded by `bilinAnisoENorm a b A` (`0 < b`). -/
theorem bilinRowENorm_le_bilinAnisoENorm {a b : ℝ≥0∞} (hb : 0 < b)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k : ℕ) :
    bilinRowENorm a A k ≤ bilinAnisoENorm a b A := by
  rcases eq_or_ne b ∞ with rfl | hb_top
  · simp only [bilinAnisoENorm_top]; exact le_iSup (bilinRowENorm a A) k
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
    rw [bilinAnisoENorm_of_ne_top a hb_top]
    have hle := ENNReal.rpow_le_rpow (le_tsum (fun k' ↦ bilinRowENorm a A k' ^ b.toReal) k)
      (one_div_nonneg.2 hb_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hb_pos.ne', ENNReal.rpow_one] at hle

/-- Every matrix entry norm is bounded by `bilinRowENorm a A k` (`0 < a`). -/
theorem enorm_bilin_basisVec_le_bilinRowENorm {a : ℝ≥0∞} (ha : 0 < a)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (k j : ℕ) :
    ‖A (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ ≤ bilinRowENorm a A k := by
  have hle := seqTSumENorm_mono_exponent ha le_top
    (fun j' ↦ ‖A (basisVec 𝕜 k) (basisVec 𝕜 j')‖ₑ)
  rw [seqTSumENorm_top] at hle
  exact (le_iSup (fun j' ↦ ‖A (basisVec 𝕜 k) (basisVec 𝕜 j')‖ₑ) j).trans hle

/-- Row norm of `mkBilinFinset` vanishes outside `k < m` and collapses to a finite
`Finset.range n` norm (`0 < a`). -/
theorem bilinRowENorm_mkBilinFinset {a : ℝ≥0∞} (ha : 0 < a) (m n : ℕ) (M : ℕ → ℕ → 𝕜) (k : ℕ) :
    bilinRowENorm a (mkBilinFinset 𝕜 m n M) k =
      if k < m then seqFinsetENorm a (Finset.range n) (fun j ↦ ‖M k j‖ₑ) else 0 := by
  by_cases hk : k < m
  · rw [ite_eq_left hk, bilinRowENorm_eq_seqTSumENorm]
    rcases eq_or_ne a ∞ with rfl | ha_top
    · simp only [seqTSumENorm_top, seqFinsetENorm_top]
      refine le_antisymm (iSup_le fun j ↦ ?_) (Finset.sup_le fun j hj ↦ ?_)
      · rw [mkBilinFinset_basisVec]
        by_cases hj : j < n
        · simp only [hk, hj, and_self, ↓reduceIte]
          exact Finset.le_sup (f := fun j ↦ ‖M k j‖ₑ) (Finset.mem_range.2 hj)
        · simp [hk, hj]
      · refine le_iSup_of_le j ?_
        rw [mkBilinFinset_basisVec, ite_eq_left ⟨hk, Finset.mem_range.1 hj⟩]
    · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
      rw [seqTSumENorm_of_ne_top ha_top, seqFinsetENorm_of_ne_top ha_top]
      congr 1
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mkBilinFinset_basisVec, ite_eq_left ⟨hk, Finset.mem_range.1 hj⟩]
      · intro j hj
        rw [mkBilinFinset_basisVec, ite_eq_right (fun h ↦ hj (Finset.mem_range.2 h.2)),
          eNorm_zero, ENNReal.zero_rpow_of_pos ha_pos]
  · rw [ite_eq_right hk, bilinRowENorm_eq_seqTSumENorm]
    have hzero : (fun j ↦ ‖mkBilinFinset 𝕜 m n M (basisVec 𝕜 k) (basisVec 𝕜 j)‖ₑ) = fun _ ↦ 0 := by
      funext j
      rw [mkBilinFinset_basisVec, ite_eq_right (fun h ↦ hk h.1), eNorm_zero]
    rw [hzero]
    exact seqTSumENorm_zero ha

/-- Anisotropic mixed norm of `mkBilinFinset` collapses to a finite `Finset.range m` by
`Finset.range n` expression (`0 < a`, `0 < b`). -/
theorem bilinAnisoENorm_mkBilinFinset {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (m n : ℕ)
    (M : ℕ → ℕ → 𝕜) :
    bilinAnisoENorm a b (mkBilinFinset 𝕜 m n M) =
      seqFinsetENorm b (Finset.range m)
        (fun k ↦ seqFinsetENorm a (Finset.range n) (fun j ↦ ‖M k j‖ₑ)) := by
  have hfun : bilinRowENorm a (mkBilinFinset 𝕜 m n M) =
      fun k ↦ if k < m then seqFinsetENorm a (Finset.range n) (fun j ↦ ‖M k j‖ₑ) else 0 :=
    funext fun k ↦ bilinRowENorm_mkBilinFinset ha m n M k
  rw [bilinAnisoENorm_eq_seqTSumENorm, hfun]
  rcases eq_or_ne b ∞ with rfl | hb_top
  · simp only [seqTSumENorm_top, seqFinsetENorm_top]
    refine le_antisymm (iSup_le fun k ↦ ?_) (Finset.sup_le fun k hk ↦ ?_)
    · by_cases hk : k < m
      · simp only [hk, ↓reduceIte]
        exact Finset.le_sup (f := fun k ↦ seqFinsetENorm a (Finset.range n) (fun j ↦ ‖M k j‖ₑ))
          (Finset.mem_range.2 hk)
      · simp [hk]
    · refine le_iSup_of_le k ?_
      rw [ite_eq_left (Finset.mem_range.1 hk)]
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
    rw [seqTSumENorm_of_ne_top hb_top, seqFinsetENorm_of_ne_top hb_top]
    congr 1
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Finset.mem_range.1 hk)]
    · intro k hk
      rw [ite_eq_right (fun h ↦ hk (Finset.mem_range.2 h)), ENNReal.zero_rpow_of_pos hb_pos]

end AnisotropicENorm

end Papers.arxiv_2407_06804

end
