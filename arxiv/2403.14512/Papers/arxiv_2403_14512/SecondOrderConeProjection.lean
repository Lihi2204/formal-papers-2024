module

/- Source paper attribution (adapted work):
   Adapted from: Le Van Hien, "Some Results on the Strict Fréchet Differentiability of the Metric
   Projection Operator in Hilbert Spaces", arXiv:2403.14512 (v1),
   https://arxiv.org/abs/2403.14512. Copyright © 2024 Le Van Hien, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Optimization.Conic.LorentzJordan
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2403_14512.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Strict Fréchet Differentiability of the Metric Projection onto the Second-Order Cone

Formalization of Section 4 of Le Van Hien, *Some Results on the Strict Fréchet Differentiability of
the Metric Projection Operator in Hilbert Spaces* (`arXiv:2403.14512v1`):

* Canonical `m`-dimensional second-order cone `secondOrderConeEuc m hm` in
  `EuclideanSpace ℝ (Fin m)` (`m ≥ 2`), splitting `socSplit`, eigenvalues `socLambda₁`/`socLambda₂`,
  spectral vectors `socSpecVec₁`/`socSpecVec₂`, and closed-form projection `P_K`.
* Explicit Jacobian matrix `socDerivMatrix` and operator `socDerivCLM` on `(-K ∪ K)ᶜ`.
* Fréchet and strict Fréchet differentiability of `P_K` on `K^o`, `-K^o`, and `(-K ∪ K)ᶜ`,
  repaired three-branch Gâteaux directional differentiability on `-bd K ∪ bd K`, and
  non-Fréchet-differentiability everywhere on `-bd K ∪ bd K`.
* Boundary separation witness for `P_K` and 3D case `m = 3` (`example43_secondOrderCone_three`).

## Main declarations

* `Papers.arxiv_2403_14512.socSplit`, `Papers.arxiv_2403_14512.socFstCLM`,
  `Papers.arxiv_2403_14512.socSndCLM`, `Papers.arxiv_2403_14512.secondOrderConeEuc`,
  `Papers.arxiv_2403_14512.socLambda₁`, `Papers.arxiv_2403_14512.socLambda₂`,
  `Papers.arxiv_2403_14512.socUnitTail`, `Papers.arxiv_2403_14512.socSpecVec₁`,
  `Papers.arxiv_2403_14512.socSpecVec₂`, `Papers.arxiv_2403_14512.socDerivMatrix`,
  `Papers.arxiv_2403_14512.socDerivCLM`.
* `Papers.arxiv_2403_14512.metricProj_secondOrderConeEuc_eq`,
  `Papers.arxiv_2403_14512.metricProj_secondOrderConeEuc_spectral`.
* `Papers.arxiv_2403_14512.hasFDerivAt_metricProj_secondOrderConeEuc_interior`,
  `Papers.arxiv_2403_14512.hasFDerivAt_metricProj_secondOrderConeEuc_neg_interior`,
  `Papers.arxiv_2403_14512.hasFDerivAt_metricProj_secondOrderConeEuc_compl`.
* `Papers.arxiv_2403_14512.hasStrictFDerivAt_metricProj_secondOrderConeEuc_interior`,
  `Papers.arxiv_2403_14512.strictDifferentiableOn_metricProj_secondOrderConeEuc_interior`,
  `Papers.arxiv_2403_14512.hasStrictFDerivAt_metricProj_secondOrderConeEuc_neg_interior`,
  `Papers.arxiv_2403_14512.strictDifferentiableOn_metricProj_secondOrderConeEuc_neg_interior`,
  `Papers.arxiv_2403_14512.hasStrictFDerivAt_metricProj_secondOrderConeEuc_compl`,
  `Papers.arxiv_2403_14512.strictDifferentiableOn_metricProj_secondOrderConeEuc_compl`.
* `Papers.arxiv_2403_14512.hasDirDerivAt_metricProj_secondOrderConeEuc_frontier`,
  `Papers.arxiv_2403_14512.hasDirDerivAt_metricProj_secondOrderConeEuc_neg_frontier`,
  `Papers.arxiv_2403_14512.hasDirDerivAt_metricProj_secondOrderConeEuc_zero`,
  `Papers.arxiv_2403_14512.dirDifferentiableOn_metricProj_secondOrderConeEuc_bdUnion`,
  `Papers.arxiv_2403_14512.not_differentiableAt_metricProj_secondOrderConeEuc_of_mem_bdUnion`.
* `Papers.arxiv_2403_14512.remark24_ii_soc_counterexample`,
  `Papers.arxiv_2403_14512.example43_secondOrderCone_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.14512v1`):

* Section 4 setup (lines 551–565): `socSplit`, `secondOrderConeEuc`, `socLambda₁`, `socLambda₂`,
  `socUnitTail`, `socSpecVec₁`, `socSpecVec₂`, `soc_spectral_decomp`,
  `metricProj_secondOrderConeEuc_spectral`.
* Section 4, Proposition `\label{Pro41}` (lines 568–587, repaired):
  `hasFDerivAt_metricProj_secondOrderConeEuc_interior`,
  `hasFDerivAt_metricProj_secondOrderConeEuc_neg_interior`,
  `hasFDerivAt_metricProj_secondOrderConeEuc_compl`, and the repaired directional derivative on
  `-bd K ∪ bd K`.
* Section 4, Theorem `\label{Thm42}` (lines 590–613):
  `strictDifferentiableOn_metricProj_secondOrderConeEuc_interior`,
  `strictDifferentiableOn_metricProj_secondOrderConeEuc_neg_interior`,
  `strictDifferentiableOn_metricProj_secondOrderConeEuc_compl`,
  `dirDifferentiableOn_metricProj_secondOrderConeEuc_bdUnion`,
  `not_differentiableAt_metricProj_secondOrderConeEuc_of_mem_bdUnion`.
* Section 2, Remark 2.4(ii) (lines 239–242): `remark24_ii_soc_counterexample`.
* Section 4, Example 4.3 (lines 718–738, repaired): `example43_secondOrderCone_three`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2403_14512

/-! ### Isometric splitting and second-order cone in `EuclideanSpace ℝ (Fin m)` -/

section ConeSetup

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-- Isometric coordinate equivalence splitting `EuclideanSpace ℝ (Fin m)` (`1 ≤ m`) into
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))`. -/
noncomputable def socSplit {m : ℕ} (hm : 1 ≤ m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))) where
  toFun z := WithLp.toLp 2 (z ⟨0, hm⟩, WithLp.toLp 2 fun i : Fin (m - 1) ↦ z ⟨i.1 + 1, by omega⟩)
  invFun w := WithLp.toLp 2 fun j : Fin m ↦
    if hj : j.1 = 0 then w.fst else w.snd ⟨j.1 - 1, by omega⟩
  left_inv z := by
    apply (WithLp.equiv 2 (Fin m → ℝ)).injective
    ext j
    simp only [WithLp.equiv_apply]
    split_ifs with hj
    · exact congrArg z (Fin.ext (by simp [hj]))
    · exact congrArg z (Fin.ext (by dsimp only; omega))
  right_inv w := by exact prodLp_ext (by simp) <| (WithLp.equiv 2 _).injective <| by ext i; simp
  map_add' z₁ z₂ := by exact prodLp_ext (by simp) <| (WithLp.equiv 2 _).injective <| by ext i; simp
  map_smul' c z := by exact prodLp_ext (by simp) <| (WithLp.equiv 2 _).injective <| by ext i; simp
  norm_map' z := by
    dsimp only
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    let eFin : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
    rw [← Equiv.sum_comp eFin fun j ↦ z j ^ 2, Fin.sum_univ_succ]
    have h0 : z (eFin 0) = z ⟨0, hm⟩ := rfl
    have htail : ∀ i : Fin (m - 1), z (eFin i.succ) = z ⟨i.1 + 1, by omega⟩ := fun i ↦
      congrArg z (Fin.ext (by simp [eFin]))
    simp only [Real.norm_eq_abs, sq_abs, h0, htail]; rfl

/-- Head coordinate projection `z ↦ z₀` on `EuclideanSpace ℝ (Fin m)` (`1 ≤ m`). -/
noncomputable def socFstCLM {m : ℕ} (hm : 1 ≤ m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ where
  toFun z := z ⟨0, hm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm⟩

/-- Definitional evaluation of `Papers.arxiv_2403_14512.socFstCLM`. -/
@[grind =]
theorem socFstCLM_apply {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socFstCLM hm z = z ⟨0, hm⟩ := rfl

/-- Spatial tail coordinate projection `z ↦ z₂ ∈ EuclideanSpace ℝ (Fin (m - 1))`. -/
noncomputable def socSndCLM {m : ℕ} (hm : 1 ≤ m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m - 1)) where
  toFun z := WithLp.toLp 2 fun i : Fin (m - 1) ↦ z ⟨i.1 + 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin (m - 1) ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨i.1 + 1, by omega⟩)

/-- Definitional evaluation of `Papers.arxiv_2403_14512.socSndCLM`. -/
@[grind =]
theorem socSndCLM_apply {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) (i : Fin (m - 1)) :
    socSndCLM hm z i = z ⟨i.1 + 1, by omega⟩ := rfl

/-- Head component of `socSplit`. -/
@[simp]
theorem socSplit_fst {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    (socSplit hm z).fst = socFstCLM hm z := rfl

/-- Tail component of `socSplit`. -/
@[simp]
theorem socSplit_snd {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    (socSplit hm z).snd = socSndCLM hm z := rfl

/-- Head norm bound `|socFstCLM hm z| ≤ ‖z‖`. -/
theorem abs_socFstCLM_le_norm {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    |socFstCLM hm z| ≤ ‖z‖ := by
  have h := WithLp.norm_fst_le ℝ (socSplit hm z)
  rw [socSplit_fst, (socSplit hm).norm_map] at h
  simpa only [Real.norm_eq_abs] using h

/-- Tail norm bound `‖socSndCLM hm z‖ ≤ ‖z‖`. -/
theorem norm_socSndCLM_le_norm {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    ‖socSndCLM hm z‖ ≤ ‖z‖ := by
  have h := WithLp.norm_snd_le ℝ (socSplit hm z)
  rwa [socSplit_snd, (socSplit hm).norm_map] at h

/-- Norm-squared splitting `‖z‖ ^ 2 = (socFstCLM hm z) ^ 2 + ‖socSndCLM hm z‖ ^ 2`. -/
theorem norm_sq_eq_socFst_sq_add_norm_socSnd_sq {m : ℕ} (hm : 1 ≤ m)
    (z : EuclideanSpace ℝ (Fin m)) :
    ‖z‖ ^ 2 = (socFstCLM hm z) ^ 2 + ‖socSndCLM hm z‖ ^ 2 := by
  rw [← (socSplit hm).norm_map z, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Inner product splitting
`⟪z, w⟫ = socFstCLM hm z * socFstCLM hm w + ⟪socSndCLM hm z, socSndCLM hm w⟫`. -/
theorem inner_eq_socFst_mul_add_socSnd {m : ℕ} (hm : 1 ≤ m)
    (z w : EuclideanSpace ℝ (Fin m)) :
    ⟪z, w⟫ = socFstCLM hm z * socFstCLM hm w + ⟪socSndCLM hm z, socSndCLM hm w⟫ := by
  rw [← (socSplit hm).inner_map_map, WithLp.prod_inner_apply]
  simp [RCLike.inner_apply, mul_comm]

/-- Head coordinate of `(socSplit hm).symm w`. -/
@[simp]
theorem socSplit_symm_fst {m : ℕ} (hm : 1 ≤ m)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) :
    socFstCLM hm ((socSplit hm).symm w) = w.fst :=
  congrArg (fun x ↦ x.fst) ((socSplit hm).apply_symm_apply w)

/-- Tail coordinates of `(socSplit hm).symm w`. -/
@[simp]
theorem socSplit_symm_snd {m : ℕ} (hm : 1 ≤ m)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) :
    socSndCLM hm ((socSplit hm).symm w) = w.snd :=
  congrArg (fun x ↦ x.snd) ((socSplit hm).apply_symm_apply w)

private lemma euc_ext_split {m : ℕ} (hm : 1 ≤ m) {x y : EuclideanSpace ℝ (Fin m)}
    (h1 : socFstCLM hm x = socFstCLM hm y) (h2 : socSndCLM hm x = socSndCLM hm y) :
    x = y :=
  (socSplit hm).injective (prodLp_ext h1 h2)

/-- Agreement with `ProperCone.socCoordEquiv n` for `m = n + 1`. -/
theorem socSplit_symm_eq_socCoordEquiv (n : ℕ)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (socSplit (Nat.succ_pos n)).symm w = ProperCone.socCoordEquiv n w := by
  apply (WithLp.equiv 2 (Fin (n + 1) → ℝ)).injective
  ext j
  simp only [WithLp.equiv_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [ProperCone.socCoordEquiv_apply_zero]; exact socSplit_symm_fst (Nat.succ_pos n) w
  · rw [ProperCone.socCoordEquiv_apply_succ]
    exact congrArg (fun u ↦ u i) (socSplit_symm_snd (Nat.succ_pos n) w)

/-- The `m`-dimensional Lorentz second-order cone in `EuclideanSpace ℝ (Fin m)` (`1 ≤ m`):
`{z | ‖z₂‖ ≤ z₁}`. -/
def secondOrderConeEuc (m : ℕ) (hm : 1 ≤ m) : ProperCone ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {z | ‖socSndCLM hm z‖ ≤ socFstCLM hm z}
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, map_add] at ha hb ⊢
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change ‖socSndCLM hm (c.1 • a)‖ ≤ socFstCLM hm (c.1 • a)
    rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg c.2, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ha c.2
  isClosed' := isClosed_le ((socSndCLM hm).continuous.norm) (socFstCLM hm).continuous

/-- Definitional carrier of `Papers.arxiv_2403_14512.secondOrderConeEuc`. -/
theorem secondOrderConeEuc_def (m : ℕ) (hm : 1 ≤ m) :
    (secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m))) =
      {z | ‖socSndCLM hm z‖ ≤ socFstCLM hm z} := rfl

/-- Membership characterization for `Papers.arxiv_2403_14512.secondOrderConeEuc`. -/
@[simp, grind =]
theorem mem_secondOrderConeEuc_iff {m : ℕ} {hm : 1 ≤ m} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ secondOrderConeEuc m hm ↔ ‖socSndCLM hm z‖ ≤ socFstCLM hm z := Iff.rfl

/-- Preimage bridge to `ProperCone.secondOrderCone`. -/
theorem mem_secondOrderConeEuc_iff_socSplit {m : ℕ} {hm : 1 ≤ m}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ secondOrderConeEuc m hm ↔
      socSplit hm z ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (m - 1))) := Iff.rfl

/-- Topological interior of `secondOrderConeEuc m hm`: `{z | ‖z₂‖ < z₁}`. -/
theorem mem_interior_secondOrderConeEuc_iff {m : ℕ} {hm : 1 ≤ m}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ interior (secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m))) ↔
      ‖socSndCLM hm z‖ < socFstCLM hm z := by
  let e := (socSplit hm).toHomeomorph
  have hpre : (secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m))) =
      e ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (m - 1))) : Set _) := by
    ext w; exact mem_secondOrderConeEuc_iff_socSplit
  rw [hpre, ← e.preimage_interior, mem_preimage, ProperCone.mem_interior_secondOrderCone_iff]
  rfl

/-- Topological boundary (frontier) of `secondOrderConeEuc m hm`: `{z | ‖z₂‖ = z₁}`. -/
theorem mem_frontier_secondOrderConeEuc_iff {m : ℕ} {hm : 1 ≤ m}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ frontier (secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m))) ↔
      ‖socSndCLM hm z‖ = socFstCLM hm z := by
  rw [(secondOrderConeEuc m hm).isClosed.frontier_eq, Set.mem_sdiff, SetLike.mem_coe,
    mem_secondOrderConeEuc_iff, mem_interior_secondOrderConeEuc_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Topological interior of `-secondOrderConeEuc m hm`: `{z | ‖z₂‖ < -z₁}`. -/
theorem mem_interior_neg_secondOrderConeEuc_iff {m : ℕ} {hm : 1 ≤ m}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ interior (-(secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m)))) ↔
      ‖socSndCLM hm z‖ < -socFstCLM hm z := by
  have hpre : -(secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m))) =
      (Homeomorph.neg _) ⁻¹' (secondOrderConeEuc m hm : Set _) := rfl
  rw [hpre, ← (Homeomorph.neg _).preimage_interior, mem_preimage]
  change -z ∈ interior (secondOrderConeEuc m hm : Set _) ↔ _
  rw [mem_interior_secondOrderConeEuc_iff, map_neg, map_neg, norm_neg]

/-- Topological boundary (frontier) of `-secondOrderConeEuc m hm`: `{z | ‖z₂‖ = -z₁}`. -/
theorem mem_frontier_neg_secondOrderConeEuc_iff {m : ℕ} {hm : 1 ≤ m}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ frontier (-(secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m)))) ↔
      ‖socSndCLM hm z‖ = -socFstCLM hm z := by
  have hcl : IsClosed (-(secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m)))) :=
    (secondOrderConeEuc m hm).isClosed.neg
  rw [hcl.frontier_eq, Set.mem_sdiff, Set.mem_neg, SetLike.mem_coe, mem_secondOrderConeEuc_iff,
    map_neg, map_neg, norm_neg, mem_interior_neg_secondOrderConeEuc_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Complement of `-(K : Set _) ∪ K` is `{z | |z₁| < ‖z₂‖}`. -/
theorem mem_compl_union_neg_secondOrderConeEuc_iff {m : ℕ} {hm : 1 ≤ m}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ ((-(secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m)))) ∪
        (secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m))))ᶜ ↔
      |socFstCLM hm z| < ‖socSndCLM hm z‖ := by
  simp only [mem_compl_iff, mem_union, Set.mem_neg, SetLike.mem_coe, mem_secondOrderConeEuc_iff,
    map_neg, norm_neg, not_or, not_le, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

end ConeSetup

/-! ### Spectral decomposition and closed-form projection -/

section SpectralAndProj

/-- Lower Jordan eigenvalue `λ₁(z) = z₁ - ‖z₂‖` in `EuclideanSpace ℝ (Fin m)` (`2 ≤ m`). -/
noncomputable def socLambda₁ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  socFstCLM (by omega) z - ‖socSndCLM (by omega) z‖

/-- Definitional unfolding of `Papers.arxiv_2403_14512.socLambda₁`. -/
theorem socLambda₁_def {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socLambda₁ hm z = socFstCLM (by omega) z - ‖socSndCLM (by omega) z‖ := rfl

/-- Upper Jordan eigenvalue `λ₂(z) = z₁ + ‖z₂‖` in `EuclideanSpace ℝ (Fin m)` (`2 ≤ m`). -/
noncomputable def socLambda₂ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  socFstCLM (by omega) z + ‖socSndCLM (by omega) z‖

/-- Definitional unfolding of `Papers.arxiv_2403_14512.socLambda₂`. -/
theorem socLambda₂_def {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socLambda₂ hm z = socFstCLM (by omega) z + ‖socSndCLM (by omega) z‖ := rfl

/-- Unit spatial tail direction `z̄₂`: `z₂ / ‖z₂‖` when `z₂ ≠ 0`, and unit basis vector `e₀` when
`z₂ = 0`. -/
noncomputable def socUnitTail {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m - 1)) := by
  classical
  exact if socSndCLM (by omega) z ≠ 0 then
    ‖socSndCLM (by omega) z‖⁻¹ • socSndCLM (by omega) z
  else
    EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

/-- When `socSndCLM _ z ≠ 0`, `socUnitTail hm z = ‖socSndCLM _ z‖⁻¹ • socSndCLM _ z`. -/
theorem socUnitTail_of_ne_zero {m : ℕ} (hm : 2 ≤ m) {z : EuclideanSpace ℝ (Fin m)}
    (hz : socSndCLM (by omega) z ≠ 0) :
    socUnitTail hm z = ‖socSndCLM (by omega) z‖⁻¹ • socSndCLM (by omega) z := by
  classical simp [socUnitTail, hz]

/-- Every `socUnitTail hm z` has unit Euclidean norm `1`. -/
@[simp]
theorem norm_socUnitTail {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    ‖socUnitTail hm z‖ = 1 := by
  classical
  dsimp only [socUnitTail]
  split_ifs with hz
  · have hp : 0 < ‖socSndCLM (by omega) z‖ := norm_pos_iff.mpr hz
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  · simp [PiLp.norm_single]

/-- `‖socSndCLM _ z‖ • socUnitTail hm z = socSndCLM _ z`. -/
theorem norm_socSndCLM_smul_socUnitTail {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    ‖socSndCLM (by omega) z‖ • socUnitTail hm z = socSndCLM (by omega) z := by
  by_cases hz : socSndCLM (by omega) z = 0
  · simp [hz]
  · rw [socUnitTail_of_ne_zero hm hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),
      one_smul]

/-- First Jordan spectral vector `c₁(z) = (1/2) (1, -z̄₂)`. -/
noncomputable def socSpecVec₁ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (1 / 2 : ℝ) • (socSplit (by omega)).symm (WithLp.toLp 2 (1, -socUnitTail hm z))

/-- Second Jordan spectral vector `c₂(z) = (1/2) (1, +z̄₂)`. -/
noncomputable def socSpecVec₂ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (1 / 2 : ℝ) • (socSplit (by omega)).symm (WithLp.toLp 2 (1, socUnitTail hm z))

@[simp]
theorem socFstCLM_socSpecVec₁ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socFstCLM (by omega) (socSpecVec₁ hm z) = 1 / 2 := by
  rw [socSpecVec₁, map_smul, socSplit_symm_fst, smul_eq_mul]; norm_num

@[simp]
theorem socSndCLM_socSpecVec₁ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socSndCLM (by omega) (socSpecVec₁ hm z) = (-(1 / 2 : ℝ)) • socUnitTail hm z := by
  rw [socSpecVec₁, map_smul, socSplit_symm_snd]; simp [smul_neg]

@[simp]
theorem socFstCLM_socSpecVec₂ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socFstCLM (by omega) (socSpecVec₂ hm z) = 1 / 2 := by
  rw [socSpecVec₂, map_smul, socSplit_symm_fst, smul_eq_mul]; norm_num

@[simp]
theorem socSndCLM_socSpecVec₂ {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socSndCLM (by omega) (socSpecVec₂ hm z) = (1 / 2 : ℝ) • socUnitTail hm z := by
  rw [socSpecVec₂, map_smul, socSplit_symm_snd]; simp

/-- Inner product with `socSpecVec₁ hm z`: `(h₁ - ⟪z̄₂, h₂⟫) / 2`. -/
theorem inner_socSpecVec₁ {m : ℕ} (hm : 2 ≤ m) (z h : EuclideanSpace ℝ (Fin m)) :
    ⟪socSpecVec₁ hm z, h⟫ =
      (socFstCLM (by omega) h - ⟪socUnitTail hm z, socSndCLM (by omega) h⟫) / 2 := by
  rw [inner_eq_socFst_mul_add_socSnd (by omega), socFstCLM_socSpecVec₁, socSndCLM_socSpecVec₁,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- Inner product with `socSpecVec₂ hm z`: `(h₁ + ⟪z̄₂, h₂⟫) / 2`. -/
theorem inner_socSpecVec₂ {m : ℕ} (hm : 2 ≤ m) (z h : EuclideanSpace ℝ (Fin m)) :
    ⟪socSpecVec₂ hm z, h⟫ =
      (socFstCLM (by omega) h + ⟪socUnitTail hm z, socSndCLM (by omega) h⟫) / 2 := by
  rw [inner_eq_socFst_mul_add_socSnd (by omega), socFstCLM_socSpecVec₂, socSndCLM_socSpecVec₂,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- Norm of `socSpecVec₁ hm z` is bounded by `1`. -/
theorem norm_socSpecVec₁_le_one {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    ‖socSpecVec₁ hm z‖ ≤ 1 := by
  have hsq : ‖socSpecVec₁ hm z‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_eq_socFst_sq_add_norm_socSnd_sq (by omega), socFstCLM_socSpecVec₁,
      socSndCLM_socSpecVec₁, norm_smul, Real.norm_eq_abs, norm_socUnitTail, mul_one]
    norm_num
  exact le_of_sq_le_sq hsq zero_le_one

/-- Spectral decomposition `z = λ₁(z) c₁(z) + λ₂(z) c₂(z)`. -/
theorem soc_spectral_decomp {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    z = socLambda₁ hm z • socSpecVec₁ hm z + socLambda₂ hm z • socSpecVec₂ hm z := by
  apply euc_ext_split (by omega)
  · simp only [map_add, map_smul, socFstCLM_socSpecVec₁, socFstCLM_socSpecVec₂, socLambda₁_def,
      socLambda₂_def, smul_eq_mul]
    ring
  · simp only [map_add, map_smul, socSndCLM_socSpecVec₁, socSndCLM_socSpecVec₂, socLambda₁_def,
      socLambda₂_def]
    conv_lhs => rw [← norm_socSndCLM_smul_socUnitTail hm z]
    module

/-- Bridge connecting `Optimization.metricProj (secondOrderConeEuc m hm)` to
`ProperCone.secondOrderCone`. -/
theorem metricProj_secondOrderConeEuc_eq {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    Optimization.metricProj (secondOrderConeEuc m hm : Set (EuclideanSpace ℝ (Fin m))) z =
      (socSplit hm).symm
        ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (m - 1)))).proj (socSplit hm z)) := by
  let S := ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (m - 1)))
  have hmem : (socSplit hm).symm (S.proj (socSplit hm z)) ∈ secondOrderConeEuc m hm := by
    rw [mem_secondOrderConeEuc_iff_socSplit, (socSplit hm).apply_symm_apply]
    exact S.proj_mem (socSplit hm z)
  symm
  rw [Optimization.eq_metricProj_iff (secondOrderConeEuc m hm).nonempty
    (secondOrderConeEuc m hm).isClosed (secondOrderConeEuc m hm).convex]
  refine ⟨hmem, fun y hy ↦ ?_⟩
  rw [← (socSplit hm).inner_map_map, map_sub, map_sub, (socSplit hm).apply_symm_apply]
  exact S.inner_sub_proj_le_zero (mem_secondOrderConeEuc_iff_socSplit.mp hy)

/-- Closed-form spectral projection `P_K(z) = (λ₁(z))₊ c₁(z) + (λ₂(z))₊ c₂(z)`. -/
theorem metricProj_secondOrderConeEuc_spectral {m : ℕ} (hm : 2 ≤ m)
    (z : EuclideanSpace ℝ (Fin m)) :
    Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))) z =
      max 0 (socLambda₁ hm z) • socSpecVec₁ hm z + max 0 (socLambda₂ hm z) • socSpecVec₂ hm z := by
  rw [metricProj_secondOrderConeEuc_eq (by omega) z]
  by_cases h₁ : ‖(socSplit (by omega) z).snd‖ ≤ (socSplit (by omega) z).fst
  · rw [ProperCone.secondOrderCone_proj_of_norm_le h₁, (socSplit (by omega)).symm_apply_apply]
    rw [socSplit_fst, socSplit_snd] at h₁
    have hlam₁ : 0 ≤ socLambda₁ hm z := sub_nonneg.mpr h₁
    have hlam₂ : 0 ≤ socLambda₂ hm z := by
      rw [socLambda₂_def]; linarith [norm_nonneg (socSndCLM (by omega) z)]
    rw [max_eq_right hlam₁, max_eq_right hlam₂, ← soc_spectral_decomp hm z]
  · by_cases h₂ : (socSplit (by omega) z).fst ≤ -‖(socSplit (by omega) z).snd‖
    · rw [ProperCone.secondOrderCone_proj_of_le_neg_norm h₂, map_zero]
      rw [socSplit_fst, socSplit_snd] at h₂
      have hlam₂ : socLambda₂ hm z ≤ 0 := by rw [socLambda₂_def]; linarith
      have hlam₁ : socLambda₁ hm z ≤ 0 := by
        rw [socLambda₁_def]; linarith [norm_nonneg (socSndCLM (by omega) z)]
      rw [max_eq_left hlam₁, max_eq_left hlam₂, zero_smul, zero_smul, add_zero]
    · rw [ProperCone.secondOrderCone_proj_of_abs_lt_norm (lt_of_not_ge h₂) (lt_of_not_ge h₁)]
      rw [socSplit_fst, socSplit_snd] at h₁ h₂
      have hlt₁ : socLambda₁ hm z < 0 := sub_neg.mpr (not_le.mp h₁)
      have hgt₂ : 0 < socLambda₂ hm z := by rw [socLambda₂_def]; linarith [not_le.mp h₂]
      have hnz : socSndCLM (by omega) z ≠ 0 := by
        intro h0
        have hfst₁ : socFstCLM (by omega) z < 0 := by simpa [h0] using not_le.mp h₁
        have hfst₂ : 0 < socFstCLM (by omega) z := by simpa [h0] using not_le.mp h₂
        linarith
      rw [max_eq_left hlt₁.le, max_eq_right hgt₂.le, zero_smul, zero_add]
      apply (socSplit (by omega)).injective
      rw [(socSplit (by omega)).apply_symm_apply, map_smul, socSpecVec₂, map_smul,
        (socSplit (by omega)).apply_symm_apply, smul_smul, socSplit_fst, socSplit_snd,
        ← socUnitTail_of_ne_zero hm hnz, socLambda₂_def]
      congr 1; ring

/-- Exterior branch `|z₁| < ‖z₂‖` of `P_K`. -/
theorem metricProj_secondOrderConeEuc_of_abs_lt {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)} (h : |socFstCLM (by omega) z| < ‖socSndCLM (by omega) z‖) :
    Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))) z =
      ((socFstCLM (by omega) z + ‖socSndCLM (by omega) z‖) / 2) •
        (socSplit (by omega)).symm
          (WithLp.toLp 2 (1, ‖socSndCLM (by omega) z‖⁻¹ • socSndCLM (by omega) z)) := by
  rw [metricProj_secondOrderConeEuc_eq (by omega) z,
    ProperCone.secondOrderCone_proj_of_abs_lt_norm
      (by simpa [socSplit_fst, socSplit_snd] using (abs_lt.mp h).1)
      (by simpa [socSplit_fst, socSplit_snd] using (abs_lt.mp h).2),
    socSplit_fst, socSplit_snd, map_smul]

end SpectralAndProj

/-! ### Derivative operator on `(-K ∪ K)ᶜ` -/

section DerivativeOperator

/-- Explicit Jacobian matrix for `Optimization.metricProj (secondOrderConeEuc m _)` on
`(-K ∪ K)ᶜ`. -/
noncomputable def socDerivMatrix {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 * (1 + socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖)) •
      (1 : Matrix (Fin m) (Fin m) ℝ) +
    (1 / 2 : ℝ) • Matrix.of fun i j : Fin m ↦
      if hi : i.1 = 0 then
        if hj : j.1 = 0 then -(socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖)
        else socUnitTail hm z ⟨j.1 - 1, by omega⟩
      else
        if hj : j.1 = 0 then socUnitTail hm z ⟨i.1 - 1, by omega⟩
        else -(socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖) *
          socUnitTail hm z ⟨i.1 - 1, by omega⟩ * socUnitTail hm z ⟨j.1 - 1, by omega⟩

/-- Continuous linear operator induced by `Papers.arxiv_2403_14512.socDerivMatrix`. -/
noncomputable def socDerivCLM {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (socDerivMatrix hm z).toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `Papers.arxiv_2403_14512.socDerivCLM`. -/
theorem socDerivCLM_def {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socDerivCLM hm z = (socDerivMatrix hm z).toEuclideanLin.toContinuousLinearMap := rfl

private lemma socDerivCLM_entry {m : ℕ} (hm : 2 ≤ m) (z h : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    socDerivCLM hm z h i = ∑ j : Fin m, socDerivMatrix hm z i j * h j := by
  classical
  change (socDerivMatrix hm z).toEuclideanLin h i = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma sum_fin_split {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℝ) :
    ∑ j : Fin m, f j = f ⟨0, by omega⟩ + ∑ j : Fin (m - 1), f ⟨j.1 + 1, by omega⟩ := by
  let eFin : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel (by omega))
  rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [eFin])))

/-- Head coordinate of `socDerivCLM hm z h`: `(h₁ + ⟪z̄₂, h₂⟫) / 2`. -/
theorem socDerivCLM_apply_fst {m : ℕ} (hm : 2 ≤ m) (z h : EuclideanSpace ℝ (Fin m)) :
    socFstCLM (by omega) (socDerivCLM hm z h) =
      1 / 2 * (socFstCLM (by omega) h + ⟪socUnitTail hm z, socSndCLM (by omega) h⟫) := by
  rw [socFstCLM_apply, socDerivCLM_entry, sum_fin_split hm]
  have hne : ∀ j : Fin (m - 1), j.1 + 1 ≠ 0 := fun j ↦ by omega
  have h0ne : ∀ j : Fin (m - 1), ¬ ((0 : ℕ) = j.1 + 1) := fun j ↦ by omega
  simp only [socDerivMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, ↓reduceDIte, hne, h0ne, ↓reduceIte, Fin.mk.injEq, mul_zero, zero_add,
    Nat.add_sub_cancel]
  have hinn : ⟪socUnitTail hm z, socSndCLM (by omega) h⟫ =
      ∑ j : Fin (m - 1), h ⟨j.1 + 1, by omega⟩ * socUnitTail hm z j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, socSndCLM_apply]
  rw [hinn]; simp only [socFstCLM_apply, Fin.eta]
  conv_rhs => rw [mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Tail coordinate of `socDerivCLM hm z h`. -/
theorem socDerivCLM_apply_snd {m : ℕ} (hm : 2 ≤ m) (z h : EuclideanSpace ℝ (Fin m)) :
    socSndCLM (by omega) (socDerivCLM hm z h) =
      (1 / 2 * (1 + socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖)) •
          socSndCLM (by omega) h +
        (1 / 2 * socFstCLM (by omega) h -
            1 / 2 * (socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖) *
              ⟪socUnitTail hm z, socSndCLM (by omega) h⟫) •
          socUnitTail hm z := by
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    socSndCLM_apply, socDerivCLM_entry, sum_fin_split hm]
  have hi0 : i.1 + 1 ≠ 0 := by omega
  have hj0 : ∀ j : Fin (m - 1), j.1 + 1 ≠ 0 := fun j ↦ by omega
  have h0ne : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h' ↦ hi0 (congrArg Fin.val h')
  simp only [socDerivMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, hi0, hj0, ↓reduceDIte, h0ne, ite_false, mul_zero, zero_add, Nat.add_sub_cancel]
  have hsum_one : ∑ j : Fin (m - 1),
      (1 / 2 * (1 + socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖) *
        if (⟨i.1 + 1, by omega⟩ : Fin m) = ⟨j.1 + 1, by omega⟩ then 1 else 0) *
        h ⟨j.1 + 1, by omega⟩ =
      (1 / 2 * (1 + socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖)) *
        h ⟨i.1 + 1, by omega⟩ := by
    have hinj : ∀ j : Fin (m - 1),
        ((⟨i.1 + 1, by omega⟩ : Fin m) = ⟨j.1 + 1, by omega⟩) ↔ i = j := fun j ↦ by
      simp [Fin.ext_iff]
    simp only [hinj, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hinn : ⟪socUnitTail hm z, socSndCLM (by omega) h⟫ =
      ∑ j : Fin (m - 1), socUnitTail hm z j * h ⟨j.1 + 1, by omega⟩ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [RCLike.inner_apply, socSndCLM_apply, mul_comm]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsum_one, hinn]
  have hsum_eq : ∑ x : Fin (m - 1), 1 / 2 * (-(socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖) *
      socUnitTail hm z i * socUnitTail hm z x) * h ⟨x.1 + 1, by omega⟩ =
      -(1 / 2 * (socFstCLM (by omega) z / ‖socSndCLM (by omega) z‖) *
        (∑ j : Fin (m - 1), socUnitTail hm z j * h ⟨j.1 + 1, by omega⟩) *
        socUnitTail hm z i) := by
    rw [← neg_mul, ← neg_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  simp only [socFstCLM_apply, socSndCLM_apply, Fin.eta]
  ring

end DerivativeOperator

/-! ### Fréchet and strict Fréchet differentiability off the boundary (Prop 4.1 & Thm 4.2) -/

section OffBoundary

private noncomputable def socHeadLift {m : ℕ} (hm : 1 ≤ m) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (socSplit hm).symm (WithLp.toLp 2 (a, 0))
      map_add' := fun a b ↦ by rw [← map_add]; exact congrArg _ (prodLp_ext rfl (by simp))
      map_smul' := fun c a ↦ by rw [← map_smul]; exact congrArg _ (prodLp_ext rfl (by simp)) }

private noncomputable def socTailLift {m : ℕ} (hm : 1 ≤ m) :
    EuclideanSpace ℝ (Fin (m - 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b ↦ (socSplit hm).symm (WithLp.toLp 2 (0, b))
      map_add' := fun b₁ b₂ ↦ by rw [← map_add]; exact congrArg _ (prodLp_ext (by simp) rfl)
      map_smul' := fun c b ↦ by rw [← map_smul]; exact congrArg _ (prodLp_ext (by simp) rfl) }

private lemma socHeadLift_apply {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    socHeadLift hm a = (socSplit hm).symm (WithLp.toLp 2 (a, 0)) := rfl

private lemma socTailLift_apply {m : ℕ} (hm : 1 ≤ m) (b : EuclideanSpace ℝ (Fin (m - 1))) :
    socTailLift hm b = (socSplit hm).symm (WithLp.toLp 2 (0, b)) := rfl

private lemma socHeadLift_add_socTailLift {m : ℕ} (hm : 1 ≤ m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin (m - 1))) :
    socHeadLift hm a + socTailLift hm b = (socSplit hm).symm (WithLp.toLp 2 (a, b)) := by
  rw [socHeadLift_apply, socTailLift_apply, ← map_add]
  exact congrArg (socSplit hm).symm (prodLp_ext (by simp) (by simp))

private lemma socSplit_symm_eq_add_lift {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    socHeadLift hm (socFstCLM hm x) + socTailLift hm (socSndCLM hm x) = x := by
  rw [socHeadLift_add_socTailLift]; exact (socSplit hm).symm_apply_apply x

private lemma hasFDerivAt_proj_soc_compl {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ ((-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
      (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) :
    HasFDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (socDerivCLM hm z) z := by
  have habs : |socFstCLM (by omega) z| < ‖socSndCLM (by omega) z‖ :=
    mem_compl_union_neg_secondOrderConeEuc_iff.mp hz
  have hz₂_pos : 0 < ‖socSndCLM (by omega) z‖ := (abs_nonneg _).trans_lt habs
  have hz₂_ne : socSndCLM (by omega) z ≠ 0 := norm_pos_iff.mp hz₂_pos
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖socSndCLM (by omega) x‖)
      ((‖socSndCLM (by omega) z‖⁻¹ • innerSL ℝ (socSndCLM (by omega) z)).comp
        (socSndCLM (by omega))) z :=
    (TauCeti.hasFDerivAt_norm_of_ne hz₂_ne).comp z (socSndCLM (by omega)).hasFDerivAt
  have hnorm' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖socSndCLM (by omega) x‖)
      ((innerSL ℝ (socUnitTail hm z)).comp (socSndCLM (by omega))) z :=
    hnorm.congr_fderiv <| by ext h; simp [socUnitTail_of_ne_zero hm hz₂_ne]
  have hcoeff : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (socFstCLM (by omega) x + ‖socSndCLM (by omega) x‖) / 2)
      ((1 / 2 : ℝ) • (socFstCLM (by omega) +
        (innerSL ℝ (socUnitTail hm z)).comp (socSndCLM (by omega)))) z :=
    (((socFstCLM (by omega)).hasFDerivAt.add hnorm').const_smul
      (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring)
  have hinv_norm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖socSndCLM (by omega) x‖⁻¹)
      (-(‖socSndCLM (by omega) z‖ ^ 2)⁻¹ •
        ((innerSL ℝ (socUnitTail hm z)).comp (socSndCLM (by omega)))) z := by
    refine ((hasDerivAt_inv hz₂_pos.ne').comp_hasFDerivAt z hnorm').congr_fderiv ?_
    ext h; simp [neg_smul]
  have hunit : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖socSndCLM (by omega) x‖⁻¹ • socSndCLM (by omega) x)
      (‖socSndCLM (by omega) z‖⁻¹ • socSndCLM (by omega) -
        ‖socSndCLM (by omega) z‖⁻¹ •
          (((innerSL ℝ (socUnitTail hm z)).comp (socSndCLM (by omega))).smulRight
            (socUnitTail hm z))) z := by
    refine (hinv_norm.smul (socSndCLM (by omega)).hasFDerivAt).congr_fderiv ?_
    ext h i
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, neg_smul, neg_apply,
      socUnitTail_of_ne_zero hm hz₂_ne, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    field_simp [hz₂_pos.ne']; ring
  have htail : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        ((socFstCLM (by omega) x + ‖socSndCLM (by omega) x‖) / 2) •
          (‖socSndCLM (by omega) x‖⁻¹ • socSndCLM (by omega) x))
      ((socSndCLM (by omega)).comp (socDerivCLM hm z)) z := by
    refine (hcoeff.smul hunit).congr_fderiv ?_
    ext h i
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, socDerivCLM_apply_snd,
      socUnitTail_of_ne_zero hm hz₂_ne, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      inner_smul_left, RCLike.conj_to_real]
    field_simp [hz₂_pos.ne']; ring
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        socHeadLift (by omega) ((socFstCLM (by omega) x + ‖socSndCLM (by omega) x‖) / 2) +
        socTailLift (by omega)
          (((socFstCLM (by omega) x + ‖socSndCLM (by omega) x‖) / 2) •
            (‖socSndCLM (by omega) x‖⁻¹ • socSndCLM (by omega) x)))
      (socDerivCLM hm z) z := by
    have h0 := ((socHeadLift (by omega)).hasFDerivAt.comp z hcoeff).add
      ((socTailLift (by omega)).hasFDerivAt.comp z htail)
    refine h0.congr_fderiv ?_
    ext h
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [← socDerivCLM_apply_fst hm z h, socSplit_symm_eq_add_lift]
  have hopen : IsOpen ((-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
      (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))ᶜ :=
    ((secondOrderConeEuc m (by omega)).isClosed.neg.union
      (secondOrderConeEuc m (by omega)).isClosed).isOpen_compl
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with x hx
  rw [metricProj_secondOrderConeEuc_of_abs_lt hm (mem_compl_union_neg_secondOrderConeEuc_iff.mp hx),
    socHeadLift_add_socTailLift, ← map_smul]
  exact congrArg (socSplit (by omega)).symm (prodLp_ext (by simp) (by ext i; simp))

private lemma proj_interior_eventuallyEq {m : ℕ} (hm : 2 ≤ m) {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ interior (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) :
    Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _) =ᶠ[𝓝 z] id := by
  filter_upwards [isOpen_interior.mem_nhds hz] with x hx
  exact Optimization.metricProj_eq_self (interior_subset hx)

private lemma proj_neg_interior_eventuallyEq {m : ℕ} (hm : 2 ≤ m) {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ interior (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))) :
    Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _) =ᶠ[𝓝 z] 0 := by
  filter_upwards [isOpen_interior.mem_nhds hz] with x hx
  have hlt := mem_interior_neg_secondOrderConeEuc_iff.mp hx
  rw [metricProj_secondOrderConeEuc_eq (by omega) x,
    ProperCone.secondOrderCone_proj_of_le_neg_norm (by rw [socSplit_fst, socSplit_snd]; linarith),
    map_zero]; rfl

/-- `P_K` is Fréchet differentiable on `interior K` with derivative `id`. -/
theorem hasFDerivAt_metricProj_secondOrderConeEuc_interior {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ interior (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) :
    HasFDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z :=
  (hasFDerivAt_id z).congr_of_eventuallyEq (proj_interior_eventuallyEq hm hz)

/-- `P_K` is Fréchet differentiable on `interior (-K)` with derivative `0`. -/
theorem hasFDerivAt_metricProj_secondOrderConeEuc_neg_interior {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ interior (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))) :
    HasFDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) z :=
  (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin m)) z).congr_of_eventuallyEq
    (proj_neg_interior_eventuallyEq hm hz)

/-- `P_K` is Fréchet differentiable on `(-K ∪ K)ᶜ` with derivative `socDerivCLM hm z`. -/
theorem hasFDerivAt_metricProj_secondOrderConeEuc_compl {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ ((-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
      (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) :
    HasFDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (socDerivCLM hm z) z :=
  hasFDerivAt_proj_soc_compl hm hz

/-- On `interior K`, `P_K` has strict Fréchet derivative `id`. -/
theorem hasStrictFDerivAt_metricProj_secondOrderConeEuc_interior {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ interior (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) :
    HasStrictFDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z :=
  (hasStrictFDerivAt_id z).congr_of_eventuallyEq (proj_interior_eventuallyEq hm hz).symm

/-- `P_K` is strictly Fréchet differentiable on `interior K`. -/
theorem strictDifferentiableOn_metricProj_secondOrderConeEuc_interior {m : ℕ} (hm : 2 ≤ m) :
    StrictDifferentiableOn
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (interior (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) :=
  fun _ hz ↦ ⟨_, hasStrictFDerivAt_metricProj_secondOrderConeEuc_interior hm hz⟩

/-- On `interior (-K)`, `P_K` has strict Fréchet derivative `0`. -/
theorem hasStrictFDerivAt_metricProj_secondOrderConeEuc_neg_interior {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ interior (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))) :
    HasStrictFDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) z :=
  (hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin m)) z).congr_of_eventuallyEq
    (proj_neg_interior_eventuallyEq hm hz).symm

/-- `P_K` is strictly Fréchet differentiable on `interior (-K)`. -/
theorem strictDifferentiableOn_metricProj_secondOrderConeEuc_neg_interior {m : ℕ} (hm : 2 ≤ m) :
    StrictDifferentiableOn
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (interior (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))) :=
  fun _ hz ↦ ⟨_, hasStrictFDerivAt_metricProj_secondOrderConeEuc_neg_interior hm hz⟩

private lemma norm_le_abs_fst_add_norm_snd {m : ℕ} (hm : 1 ≤ m)
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖w‖ ≤ |socFstCLM hm w| + ‖socSndCLM hm w‖ := by
  have hsq : ‖w‖ ^ 2 ≤ (|socFstCLM hm w| + ‖socSndCLM hm w‖) ^ 2 := by
    rw [norm_sq_eq_socFst_sq_add_norm_socSnd_sq hm, ← sq_abs (socFstCLM hm w)]
    nlinarith [abs_nonneg (socFstCLM hm w), norm_nonneg (socSndCLM hm w)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma lipschitz_socDerivCLM_ball {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)} (hz : |socFstCLM (by omega) z| < ‖socSndCLM (by omega) z‖) :
    let δ : ℝ := (‖socSndCLM (by omega) z‖ - |socFstCLM (by omega) z|) / 4
    IsLipschitzOn
      (fderiv ℝ (Optimization.metricProj
        (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))))
      (ball z δ) := by
  intro δ
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hz) (by norm_num)
  let m₀ : ℝ := ‖socSndCLM (by omega) z‖ - δ
  let M₀ : ℝ := |socFstCLM (by omega) z| + δ
  have hm₀_gt : M₀ < m₀ := by dsimp only [m₀, M₀, δ]; linarith
  have hm₀_pos : 0 < m₀ := (by positivity : 0 ≤ M₀).trans_lt hm₀_gt
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hm₀_le : ∀ u ∈ ball z δ, m₀ ≤ ‖socSndCLM (by omega) u‖ := fun u hu ↦ by
    have hud : ‖z - u‖ < δ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hu
    have h2 : ‖socSndCLM (by omega) z - socSndCLM (by omega) u‖ ≤ ‖z - u‖ := by
      rw [← map_sub]; exact norm_socSndCLM_le_norm (by omega) (z - u)
    have htri := (norm_sub_norm_le _ _).trans h2
    dsimp only [m₀]; linarith
  have hM₀_ge : ∀ u ∈ ball z δ, |socFstCLM (by omega) u| ≤ M₀ := fun u hu ↦ by
    have hud : ‖u - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hu
    have h1 : |socFstCLM (by omega) u - socFstCLM (by omega) z| ≤ ‖u - z‖ := by
      rw [← map_sub]; exact abs_socFstCLM_le_norm (by omega) _
    have htri := (abs_sub_abs_le_abs_sub _ _).trans h1
    dsimp only [M₀]; linarith
  have hcompl : ∀ u ∈ ball z δ,
      u ∈ ((-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
        (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := fun u hu ↦
    mem_compl_union_neg_secondOrderConeEuc_iff.mpr
      ((hM₀_ge u hu).trans_lt (hm₀_gt.trans_le (hm₀_le u hu)))
  have hfd : ∀ u ∈ ball z δ,
      fderiv ℝ (Optimization.metricProj
        (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) u =
        socDerivCLM hm u := fun u hu ↦
    (hasFDerivAt_proj_soc_compl hm (hcompl u hu)).fderiv
  let K_u : ℝ := 2 / m₀
  let K_r : ℝ := 1 / m₀ + M₀ / m₀ ^ 2
  let L : ℝ := 1 / 2 * K_u + (1 / 2 * K_r + 1 / 2 * K_u + 1 / 2 * (K_r + 2 * (M₀ / m₀) * K_u))
  refine ⟨L, by positivity, fun u hu v hv ↦ ?_⟩
  rw [hfd u hu, hfd v hv]
  have hu₂_ge : m₀ ≤ ‖socSndCLM (by omega) u‖ := hm₀_le u hu
  have hv₂_ge : m₀ ≤ ‖socSndCLM (by omega) v‖ := hm₀_le v hv
  have hu₂_pos : 0 < ‖socSndCLM (by omega) u‖ := hm₀_pos.trans_le hu₂_ge
  have hv₂_pos : 0 < ‖socSndCLM (by omega) v‖ := hm₀_pos.trans_le hv₂_ge
  have hu₂_ne : socSndCLM (by omega) u ≠ 0 := norm_pos_iff.mp hu₂_pos
  have hv₂_ne : socSndCLM (by omega) v ≠ 0 := norm_pos_iff.mp hv₂_pos
  have hv₁_le : |socFstCLM (by omega) v| ≤ M₀ := hM₀_ge v hv
  set u₁ := socFstCLM (by omega) u; set v₁ := socFstCLM (by omega) v
  set u₂ := socSndCLM (by omega) u; set v₂ := socSndCLM (by omega) v
  set uUnit := socUnitTail hm u; set vUnit := socUnitTail hm v
  have hd_fst : |u₁ - v₁| ≤ ‖u - v‖ := by rw [← map_sub]; exact abs_socFstCLM_le_norm (by omega) _
  have hd_snd : ‖u₂ - v₂‖ ≤ ‖u - v‖ := by rw [← map_sub]; exact norm_socSndCLM_le_norm (by omega) _
  have hnd : |‖v₂‖ - ‖u₂‖| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]; exact (abs_norm_sub_norm_le u₂ v₂).trans hd_snd
  have hunit_lip : ‖uUnit - vUnit‖ ≤ K_u * ‖u - v‖ := by
    have hsplit : uUnit - vUnit =
        ‖u₂‖⁻¹ • (u₂ - v₂) + ((‖v₂‖ - ‖u₂‖) / (‖u₂‖ * ‖v₂‖)) • v₂ := by
      rw [show uUnit = ‖u₂‖⁻¹ • u₂ from socUnitTail_of_ne_zero hm hu₂_ne,
        show vUnit = ‖v₂‖⁻¹ • v₂ from socUnitTail_of_ne_zero hm hv₂_ne,
        ← sub_add_sub_cancel (‖u₂‖⁻¹ • u₂) (‖u₂‖⁻¹ • v₂) (‖v₂‖⁻¹ • v₂), ← smul_sub, ← sub_smul]
      congr 2; field_simp [hu₂_pos.ne', hv₂_pos.ne']
    have h1 : ‖‖u₂‖⁻¹ • (u₂ - v₂)‖ ≤ (1 / m₀) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₂_pos.le), one_div]
      exact mul_le_mul (inv_anti₀ hm₀_pos hu₂_ge) hd_snd (norm_nonneg _) (inv_nonneg.mpr hm₀_pos.le)
    have h2 : ‖((‖v₂‖ - ‖u₂‖) / (‖u₂‖ * ‖v₂‖)) • v₂‖ ≤ (1 / m₀) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hu₂_pos hv₂_pos),
        show |‖v₂‖ - ‖u₂‖| / (‖u₂‖ * ‖v₂‖) * ‖v₂‖ = |‖v₂‖ - ‖u₂‖| / ‖u₂‖ by
          field_simp [hv₂_pos.ne']]
      exact (div_le_div₀ (norm_nonneg _) hnd hm₀_pos hu₂_ge).trans_eq (by ring)
    rw [hsplit]
    exact (norm_add_le _ _).trans
      ((add_le_add h1 h2).trans_eq (by rw [show K_u = 2 / m₀ from rfl]; ring))
  have hratio_lip : |u₁ / ‖u₂‖ - v₁ / ‖v₂‖| ≤ K_r * ‖u - v‖ := by
    have hsplit : u₁ / ‖u₂‖ - v₁ / ‖v₂‖ =
        (u₁ - v₁) / ‖u₂‖ + v₁ * (‖v₂‖ - ‖u₂‖) / (‖u₂‖ * ‖v₂‖) := by
      field_simp [hu₂_pos.ne', hv₂_pos.ne']; ring
    have h1 : |(u₁ - v₁) / ‖u₂‖| ≤ (1 / m₀) * ‖u - v‖ := by
      rw [abs_div, abs_of_pos hu₂_pos]
      exact (div_le_div₀ (norm_nonneg _) hd_fst hm₀_pos hu₂_ge).trans_eq (by ring)
    have h2 : |v₁ * (‖v₂‖ - ‖u₂‖) / (‖u₂‖ * ‖v₂‖)| ≤ (M₀ / m₀ ^ 2) * ‖u - v‖ := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hu₂_pos hv₂_pos)]
      have hden : m₀ ^ 2 ≤ ‖u₂‖ * ‖v₂‖ := by nlinarith
      exact (div_le_div₀ (by positivity) (mul_le_mul hv₁_le hnd (abs_nonneg _) hM₀_nn)
        (sq_pos_of_pos hm₀_pos) hden).trans_eq (by ring)
    rw [hsplit]
    exact (abs_add_le _ _).trans
      ((add_le_add h1 h2).trans_eq (by rw [show K_r = 1 / m₀ + M₀ / m₀ ^ 2 from rfl]; ring))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  set h₁ := socFstCLM (by omega) h; set h₂ := socSndCLM (by omega) h
  have hh₁ : |h₁| ≤ ‖h‖ := abs_socFstCLM_le_norm (by omega) h
  have hh₂ : ‖h₂‖ ≤ ‖h‖ := norm_socSndCLM_le_norm (by omega) h
  have hfst : |socFstCLM (by omega) ((socDerivCLM hm u - socDerivCLM hm v) h)| ≤
      (1 / 2 * K_u) * ‖u - v‖ * ‖h‖ := by
    rw [sub_apply, map_sub, socDerivCLM_apply_fst, socDerivCLM_apply_fst,
      show 1 / 2 * (h₁ + ⟪uUnit, h₂⟫) - 1 / 2 * (h₁ + ⟪vUnit, h₂⟫) = 1 / 2 * ⟪uUnit - vUnit, h₂⟫ by
        rw [inner_sub_left]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hunit_lip hh₂ (norm_nonneg _) (by positivity))) (by norm_num)).trans_eq (by ring)
  have hsnd : ‖socSndCLM (by omega) ((socDerivCLM hm u - socDerivCLM hm v) h)‖ ≤
      (1 / 2 * K_r + 1 / 2 * K_u + 1 / 2 * (K_r + 2 * (M₀ / m₀) * K_u)) * ‖u - v‖ * ‖h‖ := by
    rw [sub_apply, map_sub, socDerivCLM_apply_snd, socDerivCLM_apply_snd]
    have hsplit : ((1 / 2 * (1 + u₁ / ‖u₂‖)) • h₂ +
          (1 / 2 * h₁ - 1 / 2 * (u₁ / ‖u₂‖) * ⟪uUnit, h₂⟫) • uUnit) -
        ((1 / 2 * (1 + v₁ / ‖v₂‖)) • h₂ +
          (1 / 2 * h₁ - 1 / 2 * (v₁ / ‖v₂‖) * ⟪vUnit, h₂⟫) • vUnit) =
        (1 / 2 * (u₁ / ‖u₂‖ - v₁ / ‖v₂‖)) • h₂ + (1 / 2 * h₁) • (uUnit - vUnit) -
        (1 / 2 : ℝ) • (((u₁ / ‖u₂‖ - v₁ / ‖v₂‖) * ⟪uUnit, h₂⟫) • uUnit +
          (v₁ / ‖v₂‖ * ⟪uUnit - vUnit, h₂⟫) • uUnit +
          (v₁ / ‖v₂‖ * ⟪vUnit, h₂⟫) • (uUnit - vUnit)) := by
      simp only [sub_smul, smul_sub, inner_sub_left, smul_add, smul_smul]; module
    have ha : ‖(1 / 2 * (u₁ / ‖u₂‖ - v₁ / ‖v₂‖)) • h₂‖ ≤ (1 / 2 * K_r) * ‖u - v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hratio_lip (by norm_num)) hh₂ (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hb : ‖(1 / 2 * h₁) • (uUnit - vUnit)‖ ≤ (1 / 2 * K_u) * ‖u - v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hh₁ (by norm_num)) hunit_lip (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have huU : ‖uUnit‖ = 1 := norm_socUnitTail hm u
    have hvU : ‖vUnit‖ = 1 := norm_socUnitTail hm v
    have hvratio : |v₁ / ‖v₂‖| ≤ M₀ / m₀ := by rw [abs_div, abs_of_pos hv₂_pos]; gcongr
    have hcsU : |⟪uUnit, h₂⟫| ≤ ‖h‖ :=
      (abs_real_inner_le_norm _ _).trans ((by rw [huU, one_mul] : ‖uUnit‖ * ‖h₂‖ = ‖h₂‖).symm ▸ hh₂)
    have hcsV : |⟪vUnit, h₂⟫| ≤ ‖h‖ :=
      (abs_real_inner_le_norm _ _).trans ((by rw [hvU, one_mul] : ‖vUnit‖ * ‖h₂‖ = ‖h₂‖).symm ▸ hh₂)
    have hc1 : ‖((u₁ / ‖u₂‖ - v₁ / ‖v₂‖) * ⟪uUnit, h₂⟫) • uUnit‖ ≤ K_r * ‖u - v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, huU, mul_one]
      exact mul_le_mul hratio_lip hcsU (abs_nonneg _) (by positivity)
    have hc2 : ‖(v₁ / ‖v₂‖ * ⟪uUnit - vUnit, h₂⟫) • uUnit‖ ≤ (M₀ / m₀) * K_u * ‖u - v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, huU, mul_one]
      have hcs : |⟪uUnit - vUnit, h₂⟫| ≤ K_u * ‖u - v‖ * ‖h‖ := (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hunit_lip hh₂ (norm_nonneg _) (by positivity)).trans_eq (by ring))
      exact (mul_le_mul hvratio hcs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hc3 : ‖(v₁ / ‖v₂‖ * ⟪vUnit, h₂⟫) • (uUnit - vUnit)‖ ≤
        (M₀ / m₀) * K_u * ‖u - v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hvratio hcsV (abs_nonneg _) (by positivity)) hunit_lip
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hc : ‖(1 / 2 : ℝ) • (((u₁ / ‖u₂‖ - v₁ / ‖v₂‖) * ⟪uUnit, h₂⟫) • uUnit +
          (v₁ / ‖v₂‖ * ⟪uUnit - vUnit, h₂⟫) • uUnit +
          (v₁ / ‖v₂‖ * ⟪vUnit, h₂⟫) • (uUnit - vUnit))‖ ≤
        (1 / 2 * (K_r + 2 * (M₀ / m₀) * K_u)) * ‖u - v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h3 := (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hc1 hc2)) hc3)
      linarith
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hc).trans
      ((add_le_add (add_le_add ha hb) le_rfl).trans_eq (by ring)))
  exact (norm_le_abs_fst_add_norm_snd (by omega) _).trans
    (by rw [show L = 1 / 2 * K_u + (1 / 2 * K_r + 1 / 2 * K_u +
      1 / 2 * (K_r + 2 * (M₀ / m₀) * K_u)) from rfl]; linarith)

/-- On `(-K ∪ K)ᶜ`, `P_K` has strict Fréchet derivative `socDerivCLM hm z`. -/
theorem hasStrictFDerivAt_metricProj_secondOrderConeEuc_compl {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ ((-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
      (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) :
    HasStrictFDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (socDerivCLM hm z) z := by
  have habs : |socFstCLM (by omega) z| < ‖socSndCLM (by omega) z‖ :=
    mem_compl_union_neg_secondOrderConeEuc_iff.mp hz
  let δ : ℝ := (‖socSndCLM (by omega) z‖ - |socFstCLM (by omega) z|) / 4
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr habs) (by norm_num)
  have hball_sub : ∀ u ∈ ball z δ,
      u ∈ ((-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
        (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := fun u hu ↦ by
    have hud : ‖u - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hu
    have h1 : |socFstCLM (by omega) u - socFstCLM (by omega) z| ≤ ‖u - z‖ := by
      rw [← map_sub]; exact abs_socFstCLM_le_norm (by omega) _
    have h2 : ‖socSndCLM (by omega) z - socSndCLM (by omega) u‖ ≤ ‖z - u‖ := by
      rw [← map_sub]; exact norm_socSndCLM_le_norm (by omega) _
    have htri1 := (abs_sub_abs_le_abs_sub _ _).trans h1
    have htri2 := (norm_sub_norm_le _ _).trans (h2.trans (by rw [norm_sub_rev]))
    rw [mem_compl_union_neg_secondOrderConeEuc_iff]
    dsimp only [δ] at hud; linarith
  have hdiff : ∀ u ∈ ball z δ,
      DifferentiableAt ℝ
        (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
        u := fun u hu ↦
    HasFDerivAt.differentiableAt (hasFDerivAt_proj_soc_compl hm (hball_sub u hu))
  have hstr := hasStrictFDerivAt_of_lipschitzOn_fderiv isOpen_ball (convex_ball z δ)
    hdiff (lipschitz_socDerivCLM_ball hm habs) (mem_ball_self hδ_pos)
  rwa [(hasFDerivAt_proj_soc_compl hm hz).fderiv] at hstr

/-- `P_K` is strictly Fréchet differentiable on `(-K ∪ K)ᶜ`. -/
theorem strictDifferentiableOn_metricProj_secondOrderConeEuc_compl {m : ℕ} (hm : 2 ≤ m) :
    StrictDifferentiableOn
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      ((-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
        (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))ᶜ :=
  fun _ hz ↦ ⟨_, hasStrictFDerivAt_metricProj_secondOrderConeEuc_compl hm hz⟩

end OffBoundary

/-! ### Boundary directional & non-Fréchet differentiability (Prop 4.1(iv) & Thm 4.2(iv)) -/

section OnBoundary

private lemma tendsto_add_smul_nhdsGT {m : ℕ} (z h : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℝ ↦ z + t • h) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have h0 : Tendsto (fun t : ℝ ↦ z + t • h) (𝓝 (0 : ℝ)) (𝓝 (z + (0 : ℝ) • h)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  simpa using h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_socSndCLM_add_smul_ne {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)} (hz₂ : socSndCLM (by omega) z ≠ 0)
    (h : EuclideanSpace ℝ (Fin m)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), socSndCLM (by omega) (z + t • h) ≠ 0 :=
  ((socSndCLM (by omega)).continuous.tendsto z |>.comp
    (tendsto_add_smul_nhdsGT z h)).eventually (isOpen_ne.mem_nhds hz₂)

private lemma tendsto_socUnitTail_ray {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)} (hz₂ : socSndCLM (by omega) z ≠ 0)
    (h : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℝ ↦ socUnitTail hm (z + t • h)) (𝓝[>] (0 : ℝ))
      (𝓝 (socUnitTail hm z)) := by
  have hline : Tendsto (fun t : ℝ ↦ socSndCLM (by omega) (z + t • h)) (𝓝[>] (0 : ℝ))
      (𝓝 (socSndCLM (by omega) z)) :=
    (socSndCLM (by omega)).continuous.tendsto z |>.comp (tendsto_add_smul_nhdsGT z h)
  have hsmul := ((hline.norm).inv₀ (norm_ne_zero_iff.mpr hz₂)).smul hline
  rw [← socUnitTail_of_ne_zero hm hz₂] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [tendsto_socSndCLM_add_smul_ne hm hz₂ h] with t ht
  exact (socUnitTail_of_ne_zero hm ht).symm

private lemma tendsto_socSpec_ray {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)} (hz₂ : socSndCLM (by omega) z ≠ 0)
    (s : ℝ) (h : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℝ ↦
        (socHeadLift (by omega) (1 / 2) +
          socTailLift (by omega) (s • socUnitTail hm (z + t • h))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (socHeadLift (by omega) (1 / 2) +
        socTailLift (by omega) (s • socUnitTail hm z))) :=
  tendsto_const_nhds.add ((socTailLift (by omega)).continuous.tendsto _ |>.comp
    ((tendsto_const_nhds (x := s)).smul (tendsto_socUnitTail_ray hm hz₂ h)))

private lemma socSpecVec₁_eq_lift {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socSpecVec₁ hm z = socHeadLift (by omega) (1 / 2) +
      socTailLift (by omega) ((-(1 / 2 : ℝ)) • socUnitTail hm z) := by
  apply euc_ext_split (by omega) <;>
    simp [socSpecVec₁, socHeadLift_apply, socTailLift_apply, smul_neg]

private lemma socSpecVec₂_eq_lift {m : ℕ} (hm : 2 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    socSpecVec₂ hm z = socHeadLift (by omega) (1 / 2) +
      socTailLift (by omega) ((1 / 2 : ℝ) • socUnitTail hm z) := by
  apply euc_ext_split (by omega) <;>
    simp [socSpecVec₂, socHeadLift_apply, socTailLift_apply]

private lemma tendsto_norm_socSnd_slope {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)} (hz₂ : socSndCLM (by omega) z ≠ 0)
    (h : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ * (‖socSndCLM (by omega) (z + t • h)‖ - ‖socSndCLM (by omega) z‖))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪socUnitTail hm z, socSndCLM (by omega) h⟫) := by
  have hdir := HasFDerivAt.hasRightDirDerivAt (TauCeti.hasFDerivAt_norm_of_ne hz₂)
    (socSndCLM (by omega) h)
  simpa [socUnitTail_of_ne_zero hm hz₂, inner_smul_left, map_add, map_smul, smul_eq_mul] using hdir

private lemma soc_unit_inner_self {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)} (hz₂ : socSndCLM (by omega) z ≠ 0) :
    ⟪socUnitTail hm z, socSndCLM (by omega) z⟫ = ‖socSndCLM (by omega) z‖ := by
  rw [socUnitTail_of_ne_zero hm hz₂, inner_smul_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  field_simp [(norm_pos_iff.mpr hz₂).ne']

/-- For `z ∈ frontier K \ {0}` and any `h`, `P_K` has one-sided directional derivative
`h - 2 (c₁(z)ᵀ h)₋ c₁(z)`. -/
theorem hasDirDerivAt_metricProj_secondOrderConeEuc_frontier {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ frontier (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))) \ {0})
    (h : EuclideanSpace ℝ (Fin m)) :
    HasDirDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (h - (2 * min 0 ⟪socSpecVec₁ hm z, h⟫) • socSpecVec₁ hm z) z h := by
  have hz_norm : ‖socSndCLM (by omega) z‖ = socFstCLM (by omega) z :=
    mem_frontier_secondOrderConeEuc_iff.mp hz.1
  have hz₂_ne : socSndCLM (by omega) z ≠ 0 := fun h0 ↦ hz.2 <|
    euc_ext_split (by omega) (by simp [← hz_norm, h0]) (by simp [h0])
  have hz₁_pos : 0 < socFstCLM (by omega) z := hz_norm ▸ norm_pos_iff.mpr hz₂_ne
  have hlam₂_pos : 0 < socLambda₂ hm z := by rw [socLambda₂_def]; linarith
  have hc₁ : Tendsto (fun t : ℝ ↦ socSpecVec₁ hm (z + t • h)) (𝓝[>] (0 : ℝ))
      (𝓝 (socSpecVec₁ hm z)) := by
    simpa only [← socSpecVec₁_eq_lift hm] using tendsto_socSpec_ray hm hz₂_ne (-(1 / 2 : ℝ)) h
  have hlam₁_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * socLambda₁ hm (z + t • h)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ⟪socSpecVec₁ hm z, h⟫)) := by
    have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * socLambda₁ hm (z + t • h) = socFstCLM (by omega) h -
        t⁻¹ * (‖socSndCLM (by omega) (z + t • h)‖ - ‖socSndCLM (by omega) z‖) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      simp only [socLambda₁_def, map_add, map_smul, smul_eq_mul, hz_norm]
      field_simp [ht0.ne']; ring
    have hns := (tendsto_const_nhds (x := socFstCLM (by omega) h)).sub
      (tendsto_norm_socSnd_slope hm hz₂_ne h)
    convert hns.congr' (heq.mono fun _ h' ↦ h'.symm) using 2; rw [inner_socSpecVec₁]; ring
  have hmin_slope : Tendsto (fun t : ℝ ↦ min 0 (t⁻¹ * socLambda₁ hm (z + t • h))) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * min 0 ⟪socSpecVec₁ hm z, h⟫)) := by
    simpa [mul_min_of_nonneg, show (0 : ℝ) ≤ 2 by norm_num] using
      (tendsto_const_nhds (x := (0 : ℝ))).min hlam₁_slope
  have hlim : Tendsto (fun t : ℝ ↦
      h - (min 0 (t⁻¹ * socLambda₁ hm (z + t • h))) • socSpecVec₁ hm (z + t • h))
      (𝓝[>] (0 : ℝ)) (𝓝 (h - (2 * min 0 ⟪socSpecVec₁ hm z, h⟫) • socSpecVec₁ hm z)) :=
    tendsto_const_nhds.sub (hmin_slope.smul hc₁)
  have hlam₂_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < socLambda₂ hm (z + t • h) := by
    have hc2 : Continuous (socLambda₂ hm) :=
      (socFstCLM (by omega)).continuous.add (socSndCLM (by omega)).continuous.norm
    exact ((hc2.tendsto z).comp (tendsto_add_smul_nhdsGT z h)).eventually (Ioi_mem_nhds hlam₂_pos)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlam₂_ev] with t (ht0 : 0 < t) h2pos
  have hz_mem : z ∈ (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))) :=
    SetLike.mem_coe.mpr (mem_secondOrderConeEuc_iff.mpr hz_norm.le)
  rw [Optimization.metricProj_eq_self hz_mem, metricProj_secondOrderConeEuc_spectral hm,
    max_eq_right h2pos.le]
  have hmax_min : max 0 (socLambda₁ hm (z + t • h)) - socLambda₁ hm (z + t • h) =
      -min 0 (socLambda₁ hm (z + t • h)) := by
    rcases le_total 0 (socLambda₁ hm (z + t • h)) with h' | h' <;> simp [h']
  have hdiff : max 0 (socLambda₁ hm (z + t • h)) • socSpecVec₁ hm (z + t • h) +
      socLambda₂ hm (z + t • h) • socSpecVec₂ hm (z + t • h) - z =
      t • h - (min 0 (socLambda₁ hm (z + t • h))) • socSpecVec₁ hm (z + t • h) := by
    calc max 0 (socLambda₁ hm (z + t • h)) • socSpecVec₁ hm (z + t • h) +
          socLambda₂ hm (z + t • h) • socSpecVec₂ hm (z + t • h) - z
      _ = (max 0 (socLambda₁ hm (z + t • h)) - socLambda₁ hm (z + t • h)) •
            socSpecVec₁ hm (z + t • h) + ((socLambda₁ hm (z + t • h) • socSpecVec₁ hm (z + t • h) +
            socLambda₂ hm (z + t • h) • socSpecVec₂ hm (z + t • h)) - z) := by rw [sub_smul]; abel
      _ = t • h - (min 0 (socLambda₁ hm (z + t • h))) • socSpecVec₁ hm (z + t • h) := by
          rw [hmax_min, ← soc_spectral_decomp hm (z + t • h), add_sub_cancel_left, neg_smul,
            add_comm, sub_eq_add_neg]
  rw [hdiff, smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, smul_smul]
  congr 2
  rcases le_total 0 (socLambda₁ hm (z + t • h)) with h' | h'
  · rw [min_eq_left h', min_eq_left (mul_nonneg (inv_nonneg.mpr ht0.le) h'), mul_zero]
  · rw [min_eq_right h', min_eq_right (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) h')]

/-- For `z ∈ -frontier K \ {0}` and any `h`, `P_K` has one-sided directional derivative
`2 (c₂(z)ᵀ h)₊ c₂(z)`. -/
theorem hasDirDerivAt_metricProj_secondOrderConeEuc_neg_frontier {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ frontier (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) \ {0})
    (h : EuclideanSpace ℝ (Fin m)) :
    HasDirDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      ((2 * max 0 ⟪socSpecVec₂ hm z, h⟫) • socSpecVec₂ hm z) z h := by
  have hz_norm : ‖socSndCLM (by omega) z‖ = -socFstCLM (by omega) z :=
    mem_frontier_neg_secondOrderConeEuc_iff.mp hz.1
  have hz₂_ne : socSndCLM (by omega) z ≠ 0 := fun h0 ↦ hz.2 <| by
    have hfst : socFstCLM (by omega) z = 0 := by rw [h0, norm_zero] at hz_norm; linarith
    exact euc_ext_split (by omega) (by simp [hfst]) (by simp [h0])
  have hz₁_neg : socFstCLM (by omega) z < 0 := by have := norm_pos_iff.mpr hz₂_ne; linarith
  have hlam₁_neg : socLambda₁ hm z < 0 := by rw [socLambda₁_def]; linarith
  have hc₂ : Tendsto (fun t : ℝ ↦ socSpecVec₂ hm (z + t • h)) (𝓝[>] (0 : ℝ))
      (𝓝 (socSpecVec₂ hm z)) := by
    simpa only [← socSpecVec₂_eq_lift hm] using tendsto_socSpec_ray hm hz₂_ne (1 / 2 : ℝ) h
  have hlam₂_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * socLambda₂ hm (z + t • h)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ⟪socSpecVec₂ hm z, h⟫)) := by
    have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * socLambda₂ hm (z + t • h) = socFstCLM (by omega) h +
        t⁻¹ * (‖socSndCLM (by omega) (z + t • h)‖ - ‖socSndCLM (by omega) z‖) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      simp only [socLambda₂_def, map_add, map_smul, smul_eq_mul, hz_norm]
      field_simp [ht0.ne']; ring
    have hns := (tendsto_const_nhds (x := socFstCLM (by omega) h)).add
      (tendsto_norm_socSnd_slope hm hz₂_ne h)
    convert hns.congr' (heq.mono fun _ h' ↦ h'.symm) using 2; rw [inner_socSpecVec₂]; ring
  have hmax_slope : Tendsto (fun t : ℝ ↦ max 0 (t⁻¹ * socLambda₂ hm (z + t • h))) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * max 0 ⟪socSpecVec₂ hm z, h⟫)) := by
    simpa [mul_max_of_nonneg, show (0 : ℝ) ≤ 2 by norm_num] using
      (tendsto_const_nhds (x := (0 : ℝ))).max hlam₂_slope
  have hlim : Tendsto (fun t : ℝ ↦
      (max 0 (t⁻¹ * socLambda₂ hm (z + t • h))) • socSpecVec₂ hm (z + t • h))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 * max 0 ⟪socSpecVec₂ hm z, h⟫) • socSpecVec₂ hm z)) :=
    hmax_slope.smul hc₂
  have hlam₁_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), socLambda₁ hm (z + t • h) < 0 := by
    have hc1 : Continuous (socLambda₁ hm) :=
      (socFstCLM (by omega)).continuous.sub (socSndCLM (by omega)).continuous.norm
    exact ((hc1.tendsto z).comp (tendsto_add_smul_nhdsGT z h)).eventually (Iio_mem_nhds hlam₁_neg)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlam₁_ev] with t (ht0 : 0 < t) h1neg
  have hz_proj0 : Optimization.metricProj
      (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))) z = 0 := by
    rw [metricProj_secondOrderConeEuc_eq (by omega) z,
      ProperCone.secondOrderCone_proj_of_le_neg_norm (by rw [socSplit_fst, socSplit_snd]; linarith),
      map_zero]
  rw [hz_proj0, sub_zero, metricProj_secondOrderConeEuc_spectral hm,
    max_eq_left h1neg.le, zero_smul, zero_add, smul_smul]
  congr 1
  rcases le_total 0 (socLambda₂ hm (z + t • h)) with h' | h'
  · rw [max_eq_right h', max_eq_right (mul_nonneg (inv_nonneg.mpr ht0.le) h')]
  · rw [max_eq_left h', max_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) h'),
      mul_zero]

/-- At `z = 0`, for any `h`, `P_K` has one-sided directional derivative
`(λ₁(h))₊ c₁(h) + (λ₂(h))₊ c₂(h)`. -/
theorem hasDirDerivAt_metricProj_secondOrderConeEuc_zero {m : ℕ} (hm : 2 ≤ m)
    (h : EuclideanSpace ℝ (Fin m)) :
    HasDirDerivAt
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (max 0 (socLambda₁ hm h) • socSpecVec₁ hm h +
        max 0 (socLambda₂ hm h) • socSpecVec₂ hm h) 0 h := by
  have hz0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ (secondOrderConeEuc m (by omega) : Set _) :=
    (secondOrderConeEuc m (by omega)).zero_mem
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  rw [zero_add, Optimization.metricProj_eq_self hz0, sub_zero,
    Optimization.metricProj_eq_properCone_proj (secondOrderConeEuc m (by omega)) (t • h),
    ProperCone.proj_smul_of_nonneg ht0.le, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul,
    ← Optimization.metricProj_eq_properCone_proj (secondOrderConeEuc m (by omega)) h,
    metricProj_secondOrderConeEuc_spectral hm]

/-- `P_K` is Gâteaux directionally differentiable everywhere on `-bd K ∪ bd K`. -/
theorem dirDifferentiableOn_metricProj_secondOrderConeEuc_bdUnion {m : ℕ} (hm : 2 ≤ m) :
    DirDifferentiableOn
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      (frontier (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
        frontier (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) := by
  intro z hz h _
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨_, hasDirDerivAt_metricProj_secondOrderConeEuc_zero hm h⟩
  · rcases hz with hneg | hpos
    · exact ⟨_, hasDirDerivAt_metricProj_secondOrderConeEuc_neg_frontier hm ⟨hneg, hz0⟩ h⟩
    · exact ⟨_, hasDirDerivAt_metricProj_secondOrderConeEuc_frontier hm ⟨hpos, hz0⟩ h⟩

/-- `P_K` is not Fréchet differentiable at any point `z ∈ -bd K ∪ bd K`. -/
theorem not_differentiableAt_metricProj_secondOrderConeEuc_of_mem_bdUnion {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ frontier (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
      frontier (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) :
    ¬ DifferentiableAt ℝ
      (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))))
      z := by
  intro hdiff
  rcases eq_or_ne z 0 with rfl | hz0
  · let zhat : EuclideanSpace ℝ (Fin m) := (socSplit (by omega)).symm (WithLp.toLp 2 (1, 0))
    have hzf : socFstCLM (by omega) zhat = 1 := (socSplit_symm_fst _ _).trans rfl
    have hzs : socSndCLM (by omega) zhat = 0 := (socSplit_symm_snd _ _).trans rfl
    have hlam1_p : socLambda₁ hm zhat = 1 := by simp [socLambda₁_def, hzf, hzs]
    have hlam2_p : socLambda₂ hm zhat = 1 := by simp [socLambda₂_def, hzf, hzs]
    have hlam1_n : socLambda₁ hm (-zhat) = -1 := by simp [socLambda₁_def, hzf, hzs]
    have hlam2_n : socLambda₂ hm (-zhat) = -1 := by simp [socLambda₂_def, hzf, hzs]
    have hv1 : fderiv ℝ (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _)) 0 zhat =
        zhat := by
      have hu := (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) zhat).unique
        (hasDirDerivAt_metricProj_secondOrderConeEuc_zero hm zhat)
      rw [hlam1_p, hlam2_p, show max (0 : ℝ) 1 = 1 by norm_num] at hu
      exact hu.trans (by simpa [hlam1_p, hlam2_p] using (soc_spectral_decomp hm zhat).symm)
    have hv2 : fderiv ℝ (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _)) 0
        (-zhat) = 0 := by
      have hu := (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) (-zhat)).unique
        (hasDirDerivAt_metricProj_secondOrderConeEuc_zero hm (-zhat))
      simp only [hlam1_n, hlam2_n, show max (0 : ℝ) (-1) = 0 by norm_num, zero_smul, add_zero] at hu
      exact hu
    rw [map_neg, hv1] at hv2
    have h1 := congrArg (socFstCLM (by omega)) (neg_eq_zero.mp hv2)
    rw [hzf, map_zero] at h1; norm_num at h1
  · let ztilde : EuclideanSpace ℝ (Fin m) :=
      (socSplit (by omega)).symm (WithLp.toLp 2 (-socFstCLM (by omega) z, socSndCLM (by omega) z))
    have hzf : socFstCLM (by omega) ztilde = -socFstCLM (by omega) z :=
      (socSplit_symm_fst _ _).trans rfl
    have hzs : socSndCLM (by omega) ztilde = socSndCLM (by omega) z :=
      (socSplit_symm_snd _ _).trans rfl
    rcases hz with hneg | hpos
    · have hz_norm : ‖socSndCLM (by omega) z‖ = -socFstCLM (by omega) z :=
        mem_frontier_neg_secondOrderConeEuc_iff.mp hneg
      have hz₂_ne : socSndCLM (by omega) z ≠ 0 := fun h0 ↦ hz0 <| by
        have hfst : socFstCLM (by omega) z = 0 := by rw [h0, norm_zero] at hz_norm; linarith
        exact euc_ext_split (by omega) (by simp [hfst]) (by simp [h0])
      have hzt_eq : ztilde = (-2 * socFstCLM (by omega) z) • socSpecVec₂ hm z := by
        apply euc_ext_split (by omega)
        · simp [hzf, socFstCLM_socSpecVec₂]; ring
        · simp only [map_smul, hzs, socSndCLM_socSpecVec₂, smul_smul]
          rw [show (-2 * socFstCLM (by omega) z) * (1 / 2) = ‖socSndCLM (by omega) z‖ by linarith,
            norm_socSndCLM_smul_socUnitTail]
      have hc₂_p : ⟪socSpecVec₂ hm z, ztilde⟫ = -socFstCLM (by omega) z := by
        rw [inner_socSpecVec₂, hzf, hzs, soc_unit_inner_self hm hz₂_ne, hz_norm]; ring
      have hz₁_neg : socFstCLM (by omega) z < 0 := by linarith [norm_pos_iff.mpr hz₂_ne]
      have hv1 : fderiv ℝ (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _)) z
          ztilde = ztilde := by
        have hu := (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) ztilde).unique
          (hasDirDerivAt_metricProj_secondOrderConeEuc_neg_frontier hm ⟨hneg, hz0⟩ ztilde)
        rw [hc₂_p, max_eq_right (by linarith)] at hu
        rwa [show (2 * -socFstCLM (by omega) z) • socSpecVec₂ hm z = ztilde by
          simpa [neg_mul] using hzt_eq.symm] at hu
      have hv2 : fderiv ℝ (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _)) z
          (-ztilde) = 0 := by
        have hu := (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) (-ztilde)).unique
          (hasDirDerivAt_metricProj_secondOrderConeEuc_neg_frontier hm ⟨hneg, hz0⟩ (-ztilde))
        rwa [inner_neg_right, hc₂_p, max_eq_left (by linarith), mul_zero, zero_smul] at hu
      rw [map_neg, hv1] at hv2
      have h1 := congrArg (socFstCLM (by omega)) (neg_eq_zero.mp hv2)
      rw [hzf, map_zero] at h1; linarith
    · have hz_norm : ‖socSndCLM (by omega) z‖ = socFstCLM (by omega) z :=
        mem_frontier_secondOrderConeEuc_iff.mp hpos
      have hz₂_ne : socSndCLM (by omega) z ≠ 0 := fun h0 ↦ hz0 <|
        euc_ext_split (by omega) (by simp [← hz_norm, h0]) (by simp [h0])
      have hzt_eq : ztilde = (-2 * socFstCLM (by omega) z) • socSpecVec₁ hm z := by
        apply euc_ext_split (by omega)
        · simp [hzf, socFstCLM_socSpecVec₁]; ring
        · simp only [map_smul, hzs, socSndCLM_socSpecVec₁, smul_smul]
          rw [show (-2 * socFstCLM (by omega) z) * -(1 / 2 : ℝ) = ‖socSndCLM (by omega) z‖ by
            linarith, norm_socSndCLM_smul_socUnitTail]
      have hc₁_p : ⟪socSpecVec₁ hm z, ztilde⟫ = -socFstCLM (by omega) z := by
        rw [inner_socSpecVec₁, hzf, hzs, soc_unit_inner_self hm hz₂_ne, hz_norm]; ring
      have hz₁_pos : 0 < socFstCLM (by omega) z := hz_norm ▸ norm_pos_iff.mpr hz₂_ne
      have hv1 : fderiv ℝ (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _)) z
          ztilde = 0 := by
        have hu := (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) ztilde).unique
          (hasDirDerivAt_metricProj_secondOrderConeEuc_frontier hm ⟨hpos, hz0⟩ ztilde)
        rw [hc₁_p, min_eq_right (by linarith)] at hu
        rwa [show (2 * -socFstCLM (by omega) z) • socSpecVec₁ hm z = ztilde by
          simpa [neg_mul] using hzt_eq.symm, sub_self] at hu
      have hv2 : fderiv ℝ (Optimization.metricProj (secondOrderConeEuc m (by omega) : Set _)) z
          (-ztilde) = -ztilde := by
        have hu := (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) (-ztilde)).unique
          (hasDirDerivAt_metricProj_secondOrderConeEuc_frontier hm ⟨hpos, hz0⟩ (-ztilde))
        rwa [inner_neg_right, hc₁_p, min_eq_left (by linarith), mul_zero,
          zero_smul, sub_zero] at hu
      rw [map_neg, hv1, neg_zero] at hv2
      have h1 := congrArg (socFstCLM (by omega)) (neg_eq_zero.mp hv2.symm)
      rw [hzf, map_zero] at h1; linarith

end OnBoundary

/-! ### Boundary directional vs Fréchet separation and 3D case (`m = 3`) -/

section Examples

/-- At every `z ∈ -bd K ∪ bd K`, `P_K` is Gâteaux directionally differentiable along every nonzero
direction yet fails to be Fréchet differentiable at `z`. -/
theorem remark24_ii_soc_counterexample {m : ℕ} (hm : 2 ≤ m) {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ frontier (-(secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) ∪
      frontier (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) :
    DirDifferentiableAtPoint
        (Optimization.metricProj
          (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) z ∧
      ¬ DifferentiableAt ℝ
        (Optimization.metricProj
          (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m)))) z :=
  ⟨dirDifferentiableOn_metricProj_secondOrderConeEuc_bdUnion hm z hz,
    not_differentiableAt_metricProj_secondOrderConeEuc_of_mem_bdUnion hm hz⟩

/-- Unscaled repaired Jacobian numerator matrix for `P_K` in `ℝ³`, using
`√((z 1 ^ 2 + z 2 ^ 2) ^ 3) + z 0 * z 1 ^ 2` in the `(2, 2)` entry. -/
noncomputable def example43JacobianNumer (z : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3)
    | 0, 1 => z 1 * (z 1 ^ 2 + z 2 ^ 2)
    | 0, 2 => z 2 * (z 1 ^ 2 + z 2 ^ 2)
    | 1, 0 => z 1 * (z 1 ^ 2 + z 2 ^ 2)
    | 1, 1 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3) + z 0 * z 2 ^ 2
    | 1, 2 => -(z 0 * z 1 * z 2)
    | 2, 0 => z 2 * (z 1 ^ 2 + z 2 ^ 2)
    | 2, 1 => -(z 0 * z 1 * z 2)
    | 2, 2 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3) + z 0 * z 1 ^ 2

@[simp, grind =]
theorem example43JacobianNumer_apply (z : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    example43JacobianNumer z i j =
      match i, j with
      | 0, 0 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3)
      | 0, 1 => z 1 * (z 1 ^ 2 + z 2 ^ 2)
      | 0, 2 => z 2 * (z 1 ^ 2 + z 2 ^ 2)
      | 1, 0 => z 1 * (z 1 ^ 2 + z 2 ^ 2)
      | 1, 1 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3) + z 0 * z 2 ^ 2
      | 1, 2 => -(z 0 * z 1 * z 2)
      | 2, 0 => z 2 * (z 1 ^ 2 + z 2 ^ 2)
      | 2, 1 => -(z 0 * z 1 * z 2)
      | 2, 2 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3) + z 0 * z 1 ^ 2 := rfl

private lemma socSndCLM_three_norm_sq (z : EuclideanSpace ℝ (Fin 3)) :
    ‖socSndCLM (by omega : 1 ≤ 3) z‖ ^ 2 = z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private lemma socSndCLM_three_norm (z : EuclideanSpace ℝ (Fin 3)) :
    ‖socSndCLM (by omega : 1 ≤ 3) z‖ = √(z 1 ^ 2 + z 2 ^ 2) := by
  rw [← socSndCLM_three_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Explicit strict Fréchet differentiability and non-differentiability regions for the metric
projection onto the 3D second-order cone `K ⊆ ℝ³`. -/
theorem example43_secondOrderCone_three :
    (∀ z : EuclideanSpace ℝ (Fin 3), √(z 1 ^ 2 + z 2 ^ 2) < z 0 →
      StrictDifferentiableAt (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z ∧
      ∀ h : EuclideanSpace ℝ (Fin 3), fderiv ℝ (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z h = h) ∧
    (∀ z : EuclideanSpace ℝ (Fin 3), √(z 1 ^ 2 + z 2 ^ 2) < -z 0 →
      StrictDifferentiableAt (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z ∧
      ∀ h : EuclideanSpace ℝ (Fin 3), fderiv ℝ (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z h = 0) ∧
    (∀ z : EuclideanSpace ℝ (Fin 3), |z 0| < √(z 1 ^ 2 + z 2 ^ 2) →
      StrictDifferentiableAt (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z ∧
      ∀ h : EuclideanSpace ℝ (Fin 3), fderiv ℝ (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z h =
        ((1 / (2 * √((z 1 ^ 2 + z 2 ^ 2) ^ 3))) • example43JacobianNumer z).toEuclideanLin h) ∧
    (∀ z : EuclideanSpace ℝ (Fin 3), |z 0| = √(z 1 ^ 2 + z 2 ^ 2) →
      ¬ DifferentiableAt ℝ (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hs := hasStrictFDerivAt_metricProj_secondOrderConeEuc_interior (m := 3) (by omega)
      (by rwa [mem_interior_secondOrderConeEuc_iff, socSndCLM_three_norm, socFstCLM_apply])
    exact ⟨⟨_, hs⟩, fun h ↦ by rw [HasStrictFDerivAt.hasFDerivAt hs |>.fderiv]; rfl⟩
  · intro z hz
    have hs := hasStrictFDerivAt_metricProj_secondOrderConeEuc_neg_interior (m := 3) (by omega)
      (by rwa [mem_interior_neg_secondOrderConeEuc_iff, socSndCLM_three_norm, socFstCLM_apply])
    exact ⟨⟨_, hs⟩, fun h ↦ by rw [HasStrictFDerivAt.hasFDerivAt hs |>.fderiv]; rfl⟩
  · intro z hz
    have hs := hasStrictFDerivAt_metricProj_secondOrderConeEuc_compl (m := 3) (by omega)
      (by rwa [mem_compl_union_neg_secondOrderConeEuc_iff, socSndCLM_three_norm, socFstCLM_apply])
    refine ⟨⟨_, hs⟩, fun h ↦ ?_⟩
    rw [HasStrictFDerivAt.hasFDerivAt hs |>.fderiv]
    set r := ‖socSndCLM (by omega : 1 ≤ 3) z‖
    have hr_sq : r ^ 2 = z 1 ^ 2 + z 2 ^ 2 := socSndCLM_three_norm_sq z
    have hr_pos : 0 < r :=
      (abs_nonneg (z 0)).trans_lt (hz.trans_eq (socSndCLM_three_norm z).symm)
    have hz₂_ne : socSndCLM (by omega : 1 ≤ 3) z ≠ 0 := norm_pos_iff.mp hr_pos
    have hr23 : √((r ^ 2) ^ 3) = r ^ 3 := by
      rw [show (r ^ 2) ^ 3 = (r ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hr_pos.le 3)]
    have hz0 : ∀ h1 : 1 ≤ 3, socFstCLM h1 z = z 0 := fun _ ↦ rfl
    have hu0 : socUnitTail (m := 3) (by omega) z 0 = z 1 / r := by
      rw [socUnitTail_of_ne_zero _ hz₂_ne, PiLp.smul_apply, smul_eq_mul, socSndCLM_apply]
      change ‖socSndCLM (by omega : 1 ≤ 3) z‖⁻¹ * z 1 = z 1 / r; ring
    have hu1 : socUnitTail (m := 3) (by omega) z 1 = z 2 / r := by
      rw [socUnitTail_of_ne_zero _ hz₂_ne, PiLp.smul_apply, smul_eq_mul, socSndCLM_apply]
      change ‖socSndCLM (by omega : 1 ≤ 3) z‖⁻¹ * z 2 = z 2 / r; ring
    have hmat : socDerivMatrix (by omega : 2 ≤ 3) z =
        (1 / (2 * √((z 1 ^ 2 + z 2 ^ 2) ^ 3))) • example43JacobianNumer z := by
      rw [← hr_sq, hr23]
      ext i j
      simp only [socDerivMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, example43JacobianNumer, smul_eq_mul, ← hr_sq]
      fin_cases i <;> fin_cases j <;>
        norm_num [hz0, hu0, hu1, show ‖socSndCLM (by omega : 1 ≤ 3) z‖ = r from rfl] <;>
        (try rw [hr23]) <;>
        field_simp [hr_pos.ne'] <;>
        (try rw [show r ^ 3 = r * r ^ 2 by ring]) <;>
        (try rw [hr_sq]) <;>
        ring
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.toEuclideanLin h) hmat
  · intro z hz
    have hz_bd : z ∈
        frontier (-(secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) ∪
        frontier (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [mem_union, mem_frontier_neg_secondOrderConeEuc_iff, mem_frontier_secondOrderConeEuc_iff,
        socSndCLM_three_norm, socFstCLM_apply]
      rcases le_or_gt 0 (z 0) with h0 | h0
      · right; rw [abs_of_nonneg h0] at hz; exact hz.symm
      · left; rw [abs_of_neg h0] at hz; exact hz.symm
    exact not_differentiableAt_metricProj_secondOrderConeEuc_of_mem_bdUnion (m := 3) (by omega)
      hz_bd

end Examples

end Papers.arxiv_2403_14512
