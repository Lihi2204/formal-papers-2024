module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.PiecewisePolySpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hahn–Banach Piecewise Polynomial Interpolatory Projection on `[0, 1]`

Formalizes the Hahn–Banach interpolatory projection `P_n`, its continuous
lift for `1 ≤ r`, uniform boundedness, convergence on `C([0, 1], ℝ)`, and `C^1` and `C^{2r+1}`
remainder bounds on top of `Papers.arxiv_2406_12343.PiecewisePolySpace`.

## Main declarations

* `Papers.arxiv_2406_12343.cellRestrictCLM`, `Papers.arxiv_2406_12343.collocationFunctional`,
  `Papers.arxiv_2406_12343.piecewiseInterpProj`,
  `Papers.arxiv_2406_12343.piecewiseInterpProj_comp_self`,
  `Papers.arxiv_2406_12343.range_piecewiseInterpProj`,
  `Papers.arxiv_2406_12343.ae_eq_piecewiseInterpProj_of_continuousOn`,
  `Papers.arxiv_2406_12343.piecewiseInterpContinuous`,
  `Papers.arxiv_2406_12343.piecewiseInterpProj_continuousToLpInftyIcc`,
  `Papers.arxiv_2406_12343.norm_piecewiseInterpProj_le`,
  `Papers.arxiv_2406_12343.tendsto_piecewiseInterpProj_continuousToLpInftyIcc`.
* `Papers.arxiv_2406_12343.abs_sub_eval_cellInterpPoly_le_of_contDiffOn_one`,
  `Papers.arxiv_2406_12343.norm_sub_piecewiseInterpProj_le_of_contDiffOn_one`,
  `Papers.arxiv_2406_12343.exists_sub_eval_cellInterpPoly_eq_nodalPoly_mul`,
  `Papers.arxiv_2406_12343.abs_sub_eval_cellInterpPoly_le_of_contDiffOn`,
  `Papers.arxiv_2406_12343.norm_sub_piecewiseInterpProj_le_of_contDiffOn`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`), Subsection 2.1:
  lines 254–279.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Polynomial Topology ENNReal

namespace Papers.arxiv_2406_12343

open Lagrange

/-! ### 4. Hahn–Banach interpolatory projection `P_n`, convergence, and remainder bounds -/

section HahnBanachProjection
/-- Continuous linear restriction map from `L^∞([0, 1])` to the `j`-th subinterval
`L^∞(uniformSubinterval n j)`. -/
noncomputable def cellRestrictCLM (n : ℕ) (j : Fin n) : LpIcc →L[ℝ] Lp ℝ ⊤ (volume.restrict
        (Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)))) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by rw [one_smul]; exact Measure.restrict_mono (uniformSubinterval_subset_Icc n j) le_rfl)
/-- Operator-norm bound `‖cellRestrictCLM n j‖ ≤ 1`. -/
theorem norm_cellRestrictCLM_le (n : ℕ) (j : Fin n) : ‖cellRestrictCLM n j‖ ≤ 1 := by
  dsimp [cellRestrictCLM]
  simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := ⊤) (c := 1) ENNReal.one_ne_top
    (by rw [one_smul]; exact Measure.restrict_mono (uniformSubinterval_subset_Icc n j) le_rfl)
/-- If `u : LpIcc` agrees almost everywhere on `uniformSubinterval n j` with `g : ℝ → ℝ`
continuous on `uniformSubinterval n j`, then `cellRestrictCLM n j u` equals the continuous-to-`L^∞`
embedding of `g` on `[t_j, t_{j+1}]`. -/
theorem cellRestrictCLM_eq_continuousIccToLp_of_ae_eq {n : ℕ} (j : Fin n)
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} {g : ℝ → ℝ}
    (hg : ContinuousOn g (uniformSubinterval n j))
    (hu : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = g t) :
    cellRestrictCLM n j u =
      continuousIccToLp (uniformGridNode_lt_succ j.pos j.val)
        ⟨fun t ↦ g t.1,
          (by rwa [uniformSubinterval_def] at hg : ContinuousOn g _).domRestrict⟩ := by
  rw [uniformSubinterval_def] at hg hu
  let g_sub : C(Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)), ℝ) :=
    ⟨fun t ↦ g t.1, hg.domRestrict⟩
  rw [continuousIccToLp_def]
  dsimp [cellRestrictCLM]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u, hu,
    MemLp.coeFn_toLp (memLp_top_iccExtend (uniformGridNode_lt_succ j.pos j.val).le g_sub),
    ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 ht
  rw [h1, h2, h3, IccExtend_of_mem _ g_sub ht]
  rfl
private lemma exists_cellNodeFunctional (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) : ∃ φ : Lp ℝ ⊤
        (volume.restrict (Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)))) →L[ℝ] ℝ,
      ‖φ‖ ≤ 1 ∧ ∀ g : C(Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)), ℝ),
        φ (continuousIccToLp (uniformGridNode_lt_succ j.pos j.val) g) =
          g ⟨collocationNode n r j k, by simpa [uniformSubinterval_def] using
              collocationNode_mem_uniformSubinterval n r j k⟩ := by
  let ι := continuousIccToLp (uniformGridNode_lt_succ j.pos j.val)
  let S := LinearMap.range ι.toLinearMap
  let e := ι.equivRange
  let ev : C(Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)), ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ ⟨collocationNode n r j k,
      by simpa [uniformSubinterval_def] using collocationNode_mem_uniformSubinterval n r j k⟩
  let f₀ : S →L[ℝ] ℝ := ev.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hf₀_norm : ‖f₀‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; exact (ContinuousMap.norm_coe_le_norm (e.symm y) _).trans_eq (e.symm.norm_map y)
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq S f₀
  refine ⟨φ, hφ_norm.le.trans hf₀_norm, fun g ↦ ?_⟩
  have hmem : ι g ∈ S := ⟨g, rfl⟩
  calc φ (ι g) = f₀ ⟨ι g, hmem⟩ := hφ_ext ⟨ι g, hmem⟩
    _ = ev (e.symm ⟨ι g, hmem⟩) := rfl
    _ = ev g := congrArg ev (e.symm_apply_apply g)
/-- Hahn–Banach continuous linear functional on `L^∞[0, 1]` of norm at most `1` extending cellwise
point evaluation at `collocationNode n r j k`. -/
noncomputable def collocationFunctional (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) :
    Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ :=
  (Classical.choose (exists_cellNodeFunctional n r j k)).comp (cellRestrictCLM n j)
/-- Every `collocationFunctional n r j k` has operator norm at most `1`. -/
theorem norm_collocationFunctional_le (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) :
    ‖collocationFunctional n r j k‖ ≤ 1 := by
  have hφ := (Classical.choose_spec (exists_cellNodeFunctional n r j k)).1
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hφ (norm_cellRestrictCLM_le n j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
/-- If `u` agrees almost everywhere on `uniformSubinterval n j` with `g : ℝ → ℝ` continuous on
`uniformSubinterval n j`, then `collocationFunctional n r j k u = g (collocationNode n r j k)`. -/
theorem collocationFunctional_of_continuousOn {n r : ℕ} (j : Fin n)
    (k : Fin (2 * r + 1)) {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))}
    {g : ℝ → ℝ} (hg : ContinuousOn g (uniformSubinterval n j))
    (hu : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = g t) :
    collocationFunctional n r j k u = g (collocationNode n r j k) := by
  have hres_eq := cellRestrictCLM_eq_continuousIccToLp_of_ae_eq j hg hu
  change Classical.choose (exists_cellNodeFunctional n r j k) (cellRestrictCLM n j u) = _
  rw [hres_eq, (Classical.choose_spec (exists_cellNodeFunctional n r j k)).2 _]; rfl
private lemma interpolate_collocationFunctional_mem_degreeLE (n r : ℕ) (j : Fin n) (u : LpIcc) :
    Lagrange.interpolate Finset.univ (collocationNode n r j)
        (fun k ↦ collocationFunctional n r j k u) ∈ degreeLE ℝ (2 * r) := by
  have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ)
    (fun k ↦ collocationFunctional n r j k u) (injective_collocationNode n r j).injOn
  rw [Finset.card_univ, Fintype.card_fin] at hlt; exact mem_degreeLE_two_mul_of_lt hlt
private noncomputable def rawCellInterpPoly (n r : ℕ) (j : Fin n)
    (u : LpIcc) : degreeLE ℝ (2 * r) :=
  ⟨Lagrange.interpolate Finset.univ (collocationNode n r j)
      (fun k ↦ collocationFunctional n r j k u),
    interpolate_collocationFunctional_mem_degreeLE n r j u⟩
private noncomputable def piecewiseInterpLinearMap (n r : ℕ) : LpIcc →ₗ[ℝ] LpIcc where
  toFun u := piecewisePolyAssembleMap n r fun j ↦ rawCellInterpPoly n r j u
  map_add' u₁ u₂ := by
    rw [← map_add]; congr 1; funext j; refine Subtype.ext ?_; dsimp [rawCellInterpPoly]
    have hfun : (fun k ↦ collocationFunctional n r j k (u₁ + u₂)) =
        (fun k ↦ collocationFunctional n r j k u₁) +
          (fun k ↦ collocationFunctional n r j k u₂) := by ext k; simp
    rw [hfun, map_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; funext j
    refine Subtype.ext ?_; dsimp [rawCellInterpPoly]
    have hfun : (fun k ↦ collocationFunctional n r j k (c • u)) =
        c • (fun k ↦ collocationFunctional n r j k u) := by ext k; simp
    rw [hfun, map_smul]
private lemma norm_piecewiseInterpLinearMap_le (n r : ℕ) (u : LpIcc) :
    ‖piecewiseInterpLinearMap n r u‖ ≤ refLebesgueConst r * ‖u‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · dsimp [piecewiseInterpLinearMap]
    rw [(piecewisePolyAssembleMap_mem 0 r _).1 rfl, norm_zero]
    exact mul_nonneg (refLebesgueConst_nonneg r) (norm_nonneg u)
  · refine Lp.norm_top_le_of_ae_bound (mul_nonneg (refLebesgueConst_nonneg r) (norm_nonneg u))
      (ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_)
    let y : ℝ → ℝ := fun t ↦ (rawCellInterpPoly n r j u).1.eval t
    have hy_poly : cellInterpPoly n r j y = (rawCellInterpPoly n r j u).1 :=
      Lagrange.interpolate_eq_of_values_eq_on (r := fun k ↦ y (collocationNode n r j k))
        (r' := fun k ↦ collocationFunctional n r j k u) fun k hk ↦
        Lagrange.eval_interpolate_at_node _ (injective_collocationNode n r j).injOn hk
    have hmem : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), t ∈ uniformSubinterval n j :=
      ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
    filter_upwards [ae_eq_piecewisePolyAssembleMap n r (fun i ↦ rawCellInterpPoly n r i u) j,
      hmem] with t ht_eq ht_mem
    change ‖(piecewisePolyAssembleMap n r fun i ↦ rawCellInterpPoly n r i u) t‖ ≤
      refLebesgueConst r * ‖u‖
    rw [Real.norm_eq_abs, ht_eq, ← hy_poly]
    refine (abs_eval_cellInterpPoly_le n r j y ht_mem).trans
      (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun k _ ↦ ?_) (refLebesgueConst_nonneg r))
    have hyk : y (collocationNode n r j k) = collocationFunctional n r j k u :=
      Lagrange.eval_interpolate_at_node _ (injective_collocationNode n r j).injOn
        (Finset.mem_univ k)
    rw [hyk, ← Real.norm_eq_abs]
    exact ((collocationFunctional n r j k).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (norm_collocationFunctional_le n r j k)
        (norm_nonneg u)).trans_eq (one_mul ‖u‖))
/-- The Hahn–Banach piecewise polynomial interpolatory projection
`P_n : L^∞[0, 1] →L[ℝ] L^∞[0, 1]` onto `piecewisePolySubspace n r` (`0` at `n = 0`). -/
noncomputable def piecewiseInterpProj (n r : ℕ) : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)) :=
  (piecewiseInterpLinearMap n r).mkContinuous (refLebesgueConst r)
    (norm_piecewiseInterpLinearMap_le n r)
/-- Almost-everywhere cellwise expansion of `piecewiseInterpProj n r u`. -/
theorem ae_eq_piecewiseInterpProj (n r : ℕ) (j : Fin n)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), piecewiseInterpProj n r u t =
        (Lagrange.interpolate Finset.univ (collocationNode n r j)
          (fun k ↦ collocationFunctional n r j k u)).eval t :=
  ae_eq_piecewisePolyAssembleMap n r _ j
@[simp, grind =] theorem piecewiseInterpProj_zero_left (r : ℕ) : piecewiseInterpProj 0 r = 0 :=
  ContinuousLinearMap.ext fun u ↦ by
    change piecewisePolyAssembleMap 0 r (fun j ↦ rawCellInterpPoly 0 r j u) = 0
    exact (piecewisePolyAssembleMap_mem 0 r _).1 rfl
/-- Every image `piecewiseInterpProj n r u` belongs to `piecewisePolySubspace n r`. -/
theorem piecewiseInterpProj_mem_piecewisePolySubspace (n r : ℕ)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    piecewiseInterpProj n r u ∈ piecewisePolySubspace n r :=
  piecewisePolyAssembleMap_mem n r _
/-- Local continuous-function action of `piecewiseInterpProj`: if `u` agrees almost everywhere on
`uniformSubinterval n j` with `g : ℝ → ℝ` continuous on `uniformSubinterval n j`, then
`piecewiseInterpProj n r u` agrees almost everywhere on `uniformSubinterval n j` with
`(cellInterpPoly n r j g).eval`. -/
theorem ae_eq_piecewiseInterpProj_of_continuousOn {n r : ℕ} (j : Fin n)
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} {g : ℝ → ℝ}
    (hg : ContinuousOn g (uniformSubinterval n j))
    (hu : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = g t) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      piecewiseInterpProj n r u t = (cellInterpPoly n r j g).eval t := by
  have hpoly : Lagrange.interpolate Finset.univ (collocationNode n r j)
          (fun k ↦ collocationFunctional n r j k u) = cellInterpPoly n r j g := by
    rw [cellInterpPoly_def]
    exact Lagrange.interpolate_eq_of_values_eq_on (r := fun k ↦ collocationFunctional n r j k u)
      (r' := fun k ↦ g (collocationNode n r j k)) fun k _ ↦
      collocationFunctional_of_continuousOn j k hg hu
  filter_upwards [ae_eq_piecewiseInterpProj n r j u] with t ht
  exact ht.trans (by rw [hpoly])
/-- `piecewiseInterpProj n r` acts as the identity on `piecewisePolySubspace n r`. -/
theorem piecewiseInterpProj_eq_self_of_mem {n r : ℕ} {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))}
    (hu : u ∈ piecewisePolySubspace n r) : piecewiseInterpProj n r u = u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [piecewiseInterpProj_zero_left, zero_apply, hu.1 rfl]
  · refine Lp.ext (ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_)
    obtain ⟨p, hp_deg, hp_ae⟩ := hu.2 j
    have hproj := ae_eq_piecewiseInterpProj_of_continuousOn (r := r) j
      p.continuous.continuousOn hp_ae
    rw [cellInterpPoly_eval_eq_self n r j hp_deg] at hproj
    filter_upwards [hproj, hp_ae] with t ht₁ ht₂
    exact ht₁.trans ht₂.symm
/-- Idempotence `P_n ∘ P_n = P_n` of `piecewiseInterpProj`. -/
theorem piecewiseInterpProj_comp_self (n r : ℕ) :
    (piecewiseInterpProj n r).comp (piecewiseInterpProj n r) = piecewiseInterpProj n r :=
  ContinuousLinearMap.ext fun u ↦ by
    rw [ContinuousLinearMap.comp_apply]
    exact piecewiseInterpProj_eq_self_of_mem (piecewiseInterpProj_mem_piecewisePolySubspace n r u)
/-- Pointwise idempotence `P_n (P_n u) = P_n u`. -/
theorem piecewiseInterpProj_apply_self (n r : ℕ) (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    piecewiseInterpProj n r (piecewiseInterpProj n r u) = piecewiseInterpProj n r u :=
  piecewiseInterpProj_eq_self_of_mem (piecewiseInterpProj_mem_piecewisePolySubspace n r u)
/-- The range of `piecewiseInterpProj n r` equals `piecewisePolySubspace n r`. -/
theorem range_piecewiseInterpProj (n r : ℕ) :
    LinearMap.range (piecewiseInterpProj n r).toLinearMap = piecewisePolySubspace n r :=
  Submodule.ext fun u ↦
    ⟨by rintro ⟨v, rfl⟩; exact piecewiseInterpProj_mem_piecewisePolySubspace n r v,
      fun hu ↦ ⟨u, piecewiseInterpProj_eq_self_of_mem hu⟩⟩
/-- Uniform operator-norm bound `‖piecewiseInterpProj n r‖ ≤ refLebesgueConst r`. -/
theorem norm_piecewiseInterpProj_le (n r : ℕ) : ‖piecewiseInterpProj n r‖ ≤ refLebesgueConst r :=
  LinearMap.mkContinuous_norm_le _ (refLebesgueConst_nonneg r) _
/-- Pointwise operator-norm bound `‖P_n u‖ ≤ refLebesgueConst r * ‖u‖`. -/
theorem norm_piecewiseInterpProj_apply_le (n r : ℕ)
    (u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖piecewiseInterpProj n r u‖ ≤ refLebesgueConst r * ‖u‖ :=
  ((piecewiseInterpProj n r).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_piecewiseInterpProj_le n r) (norm_nonneg u))
private lemma norm_sub_piecewiseInterpProj_le_of_cell_bound {n r : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {u : LpIcc}
    (hu : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), u t = g t) {B : ℝ} (hB : 0 ≤ B)
    (hcell : ∀ j : Fin n, ∀ t ∈ uniformSubinterval n j,
      |g t - (cellInterpPoly n r j g).eval t| ≤ B) :
    ‖u - piecewiseInterpProj n r u‖ ≤ B := by
  refine Lp.norm_top_le_of_ae_bound hB (ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_)
  have hsub_Icc := uniformSubinterval_subset_Icc n j
  have hu_cell := ae_restrict_of_subset hsub_Icc hu
  have hproj_cell := ae_eq_piecewiseInterpProj_of_continuousOn (r := r) j (hg.mono hsub_Icc) hu_cell
  have hdiff_ae := ae_restrict_of_subset hsub_Icc (Lp.coeFn_sub u (piecewiseInterpProj n r u))
  have hmem_cell : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), t ∈ uniformSubinterval n j :=
    ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
  filter_upwards [hdiff_ae, hu_cell, hproj_cell, hmem_cell] with t hsub hu_t hp_t ht_mem
  rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hu_t, hp_t]
  exact hcell j t ht_mem
private noncomputable def cellSelector (n : ℕ) (hn : 0 < n) (t : ℝ) : Fin n :=
  ⟨min (n - 1) ⌊t * (n : ℝ)⌋₊, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)⟩
private lemma cellInterpPoly_eval_cellSelector_eq {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    (x : ℝ → ℝ) (j : Fin n) {t : ℝ} (ht : t ∈ uniformSubinterval n j) :
    (cellInterpPoly n r (cellSelector n hn t) x).eval t = (cellInterpPoly n r j x).eval t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
  · have hsel : cellSelector n hn t = j := by
      refine Fin.ext ?_; dsimp [cellSelector]
      have hlt : t * (n : ℝ) < (j.val + 1 : ℝ) := by
        have h1 := (lt_div_iff₀ hn_pos).mp ht_lt; push_cast at h1; exact h1
      have hfl : ⌊t * (n : ℝ)⌋₊ = j.val :=
        (Nat.floor_eq_iff (mul_nonneg ((uniformGridNode_nonneg n j.val).trans ht.1) hn_pos.le)).mpr
          ⟨(div_le_iff₀ hn_pos).mp ht.1, hlt⟩
      rw [hfl, min_eq_right (Nat.le_sub_one_of_lt j.isLt)]
    rw [hsel]
  · have hfl : ⌊uniformGridNode n (j.val + 1) * (n : ℝ)⌋₊ = j.val + 1 := by
      rw [uniformGridNode_def, div_mul_cancel₀ _ hn_pos.ne']
      exact_mod_cast Nat.floor_natCast (j.val + 1)
    by_cases hj_last : j.val + 1 = n
    · have hsel : cellSelector n hn (uniformGridNode n (j.val + 1)) = j := by
        refine Fin.ext ?_; dsimp [cellSelector]
        rw [hfl, hj_last, min_eq_left (Nat.sub_le n 1)]; omega
      rw [hsel]
    · have hj_lt : j.val + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt j.isLt) hj_last
      have hsel : cellSelector n hn (uniformGridNode n (j.val + 1)) = ⟨j.val + 1, hj_lt⟩ := by
        refine Fin.ext ?_; dsimp [cellSelector]
        rw [hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hj_lt)
      rw [hsel]
      have hleft : (cellInterpPoly n r ⟨j.val + 1, hj_lt⟩ x).eval (uniformGridNode n (j.val + 1)) =
            x (uniformGridNode n (j.val + 1)) := by
        simpa [collocationNode_zero (n := n) hr ⟨j.val + 1, hj_lt⟩] using
          eval_cellInterpPoly_collocationNode n r ⟨j.val + 1, hj_lt⟩ x 0
      have hright : (cellInterpPoly n r j x).eval (uniformGridNode n (j.val + 1)) =
            x (uniformGridNode n (j.val + 1)) := by
        simpa [collocationNode_last (n := n) hr j] using
          eval_cellInterpPoly_collocationNode n r j x ⟨2 * r, Nat.lt_succ_self (2 * r)⟩
      rw [hleft, hright]
private noncomputable def gluedCellVal (n r : ℕ) (hn : 0 < n) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (cellInterpPoly n r (cellSelector n hn t) x).eval t
private lemma continuousOn_gluedCellInterp {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (x : ℝ → ℝ) :
    ContinuousOn (gluedCellVal n r hn x) (Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_isClosed]; intro K hK
  refine ⟨⋃ j : Fin n, uniformSubinterval n j ∩ (fun t ↦ (cellInterpPoly n r j x).eval t) ⁻¹' K,
    isClosed_iUnion_of_finite fun j ↦
      (by rw [uniformSubinterval_def]; exact isClosed_Icc : IsClosed _).inter
        (hK.preimage (cellInterpPoly n r j x).continuous), ?_⟩
  ext t; simp only [mem_inter_iff, mem_preimage, mem_iUnion, gluedCellVal]
  refine ⟨fun ⟨hm, hI⟩ ↦ ?_, fun ⟨⟨j, hj, hKj⟩, hI⟩ ↦
    ⟨by rwa [cellInterpPoly_eval_cellSelector_eq hn hr x j hj], hI⟩⟩
  have ⟨j, hj⟩ : ∃ j : Fin n, t ∈ uniformSubinterval n j := by
    rw [← mem_iUnion, iUnion_uniformSubinterval hn]; exact hI
  exact ⟨⟨j, hj, by rwa [← cellInterpPoly_eval_cellSelector_eq hn hr x j hj]⟩, hI⟩
/-- For `0 < n` and `1 ≤ r`, the piecewise Lagrange interpolant lifts to a continuous linear
operator `C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)` by gluing the cellwise
interpolants across the shared grid endpoints. -/
noncomputable def piecewiseInterpContinuous (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun t ↦ gluedCellVal n r hn (IccExtend zero_le_one g) t.1,
        (continuousOn_gluedCellInterp hn hr (IccExtend zero_le_one g)).domRestrict⟩
      map_add' := fun g₁ g₂ ↦ ContinuousMap.ext fun t ↦ by
        have hext : IccExtend zero_le_one ⇑(g₁ + g₂) =
            IccExtend zero_le_one ⇑g₁ + IccExtend zero_le_one ⇑g₂ := funext fun _ ↦ rfl
        change gluedCellVal n r hn (IccExtend zero_le_one ⇑(g₁ + g₂)) t.1 =
          gluedCellVal n r hn (IccExtend zero_le_one ⇑g₁) t.1 +
          gluedCellVal n r hn (IccExtend zero_le_one ⇑g₂) t.1
        simp only [gluedCellVal, hext, cellInterpPoly_add, eval_add]
      map_smul' := fun c g ↦ ContinuousMap.ext fun t ↦ by
        have hext : IccExtend zero_le_one ⇑(c • g) = c • IccExtend zero_le_one ⇑g :=
          funext fun _ ↦ rfl
        change gluedCellVal n r hn (IccExtend zero_le_one ⇑(c • g)) t.1 =
          c * gluedCellVal n r hn (IccExtend zero_le_one ⇑g) t.1
        simp only [gluedCellVal, hext, cellInterpPoly_smul, eval_smul, smul_eq_mul] }
    (refLebesgueConst r) (fun g ↦ by
      refine (ContinuousMap.norm_le _
        (mul_nonneg (refLebesgueConst_nonneg r) (norm_nonneg g))).mpr fun t ↦ ?_
      have ⟨j, hj⟩ : ∃ j : Fin n, t.1 ∈ uniformSubinterval n j := by
        rw [← mem_iUnion, iUnion_uniformSubinterval hn]; exact t.2
      change |gluedCellVal n r hn (IccExtend zero_le_one g) t.1| ≤ refLebesgueConst r * ‖g‖
      rw [gluedCellVal, cellInterpPoly_eval_cellSelector_eq hn hr _ j hj]
      refine (abs_eval_cellInterpPoly_le n r j _ hj).trans
        (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun k _ ↦ ?_) (refLebesgueConst_nonneg r))
      rw [IccExtend_of_mem zero_le_one g (collocationNode_mem_Icc n r j k)]
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm g ⟨_, collocationNode_mem_Icc n r j k⟩)
/-- Operator-norm bound `‖piecewiseInterpContinuous n r hn hr‖ ≤ refLebesgueConst r`. -/
theorem norm_piecewiseInterpContinuous_le {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    ‖piecewiseInterpContinuous n r hn hr‖ ≤ refLebesgueConst r :=
  LinearMap.mkContinuous_norm_le _ (refLebesgueConst_nonneg r) _
/-- Pointwise evaluation of `piecewiseInterpContinuous` on any cell `uniformSubinterval n j`. -/
theorem piecewiseInterpContinuous_apply_of_mem {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    (g : C(Icc (0 : ℝ) 1, ℝ)) (j : Fin n) {t : Icc (0 : ℝ) 1} (ht : t.1 ∈ uniformSubinterval n j) :
    piecewiseInterpContinuous n r hn hr g t =
      (cellInterpPoly n r j (IccExtend zero_le_one g)).eval t.1 :=
  cellInterpPoly_eval_cellSelector_eq hn hr (IccExtend zero_le_one g) j ht
@[simp, grind =] theorem piecewiseInterpContinuous_collocationNode {n r : ℕ} (hn : 0 < n)
    (hr : 1 ≤ r) (g : C(Icc (0 : ℝ) 1, ℝ)) (j : Fin n) (k : Fin (2 * r + 1)) :
    piecewiseInterpContinuous n r hn hr g
        ⟨collocationNode n r j k, collocationNode_mem_Icc n r j k⟩ =
      g ⟨collocationNode n r j k, collocationNode_mem_Icc n r j k⟩ := by
  rw [piecewiseInterpContinuous_apply_of_mem hn hr g j
      (collocationNode_mem_uniformSubinterval n r j k),
    eval_cellInterpPoly_collocationNode,
    IccExtend_of_mem zero_le_one g (collocationNode_mem_Icc n r j k)]
/-- Compatibility between `piecewiseInterpProj` on $L^\infty[0, 1]$ and `piecewiseInterpContinuous`
on $C[0, 1]$ when `0 < n` and `1 ≤ r`. -/
@[simp, grind =] theorem piecewiseInterpProj_continuousToLpInftyIcc {n r : ℕ} (hn : 0 < n)
    (hr : 1 ≤ r) (g : C(Icc (0 : ℝ) 1, ℝ)) :
    piecewiseInterpProj n r (continuousToLpInftyIcc g) =
      continuousToLpInftyIcc (piecewiseInterpContinuous n r hn hr g) := by
  refine Lp.ext (ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_)
  have hg_ae :=
    ae_restrict_of_subset (uniformSubinterval_subset_Icc n j) (coeFn_continuousToLpInftyIcc g)
  have hproj := ae_eq_piecewiseInterpProj_of_continuousOn (r := r) j
    (g.continuous.comp continuous_projIcc).continuousOn hg_ae
  have hlift_ae := ae_restrict_of_subset (uniformSubinterval_subset_Icc n j)
    (coeFn_continuousToLpInftyIcc (piecewiseInterpContinuous n r hn hr g))
  have hmem : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), t ∈ uniformSubinterval n j :=
    ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
  filter_upwards [hproj, hlift_ae, hmem] with t ht₁ ht₂ ht_sub
  rw [ht₁, ht₂, IccExtend_of_mem zero_le_one _ (uniformSubinterval_subset_Icc n j ht_sub),
    piecewiseInterpContinuous_apply_of_mem hn hr g j ht_sub]; rfl
/-- If `u : L^∞[0, 1]` agrees almost everywhere on `[0, 1]` with `g : C([0, 1], ℝ)`, then for
`0 < n` and `1 ≤ r`, `piecewiseInterpProj n r u` equals the $L^\infty$ class of
`piecewiseInterpContinuous n r hn hr g`. -/
theorem piecewiseInterpProj_eq_continuousToLpInftyIcc_of_ae_eq {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} {g : C(Icc (0 : ℝ) 1, ℝ)}
    (hu : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), u t = IccExtend zero_le_one g t) :
    piecewiseInterpProj n r u =
      continuousToLpInftyIcc (piecewiseInterpContinuous n r hn hr g) := by
  have hu_eq : u = continuousToLpInftyIcc g := Lp.ext (by
    filter_upwards [hu, coeFn_continuousToLpInftyIcc g] with t ht₁ ht₂
    exact ht₁.trans ht₂.symm)
  rw [hu_eq, piecewiseInterpProj_continuousToLpInftyIcc hn hr g]
/-- Uniform convergence `piecewiseInterpProj n r (continuousToLpInftyIcc g) →
continuousToLpInftyIcc g` in `L^∞[0, 1]` as `n → ∞` for every `g ∈ C([0, 1], ℝ)` and `r : ℕ`. -/
theorem tendsto_piecewiseInterpProj_continuousToLpInftyIcc (r : ℕ) (g : C(Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun n ↦ piecewiseInterpProj n r (continuousToLpInftyIcc g))
      atTop (𝓝 (continuousToLpInftyIcc g)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ' : ℝ := ε / (refLebesgueConst r + 1)
  have hden_pos : 0 < refLebesgueConst r + 1 := by linarith [refLebesgueConst_nonneg r]
  have hδ'_pos : 0 < δ' := div_pos hε hden_pos
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous g.continuous) δ' hδ'_pos
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hη_pos
  refine ⟨N + 1, fun n hn_ge ↦ ?_⟩
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos N) hn_ge
  have hmesh_lt : meshStep n < η := by
    have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      simpa using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))
        (by exact_mod_cast hn_ge)
    simpa [meshStep_def, one_div] using hle.trans_lt hN_lt
  rw [dist_eq_norm, norm_sub_rev]
  have hbound : ‖continuousToLpInftyIcc g -
        piecewiseInterpProj n r (continuousToLpInftyIcc g)‖ ≤
      refLebesgueConst r * δ' := by
    refine norm_sub_piecewiseInterpProj_le_of_cell_bound hn
      (g.continuous.comp continuous_projIcc).continuousOn (coeFn_continuousToLpInftyIcc g)
      (mul_nonneg (refLebesgueConst_nonneg r) hδ'_pos.le) fun j t ht_mem ↦ ?_
    refine (abs_sub_eval_cellInterpPoly_le n r j (IccExtend zero_le_one g) ht_mem).trans
      (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun k _ ↦ ?_) (refLebesgueConst_nonneg r))
    have ht_Icc := uniformSubinterval_subset_Icc n j ht_mem
    have hk_sub := collocationNode_mem_uniformSubinterval n r j k
    have hk_Icc := uniformSubinterval_subset_Icc n j hk_sub
    rw [IccExtend_of_mem zero_le_one g ht_Icc, IccExtend_of_mem zero_le_one g hk_Icc]
    have hdist_lt : dist (⟨t, ht_Icc⟩ : Icc (0 : ℝ) 1) ⟨_, hk_Icc⟩ < η := by
      have hstep := uniformGridNode_succ_sub hn j.val
      change |t - collocationNode n r j k| < η
      refine (abs_le.mpr ⟨by linarith [ht_mem.1, hk_sub.2],
        by linarith [ht_mem.2, hk_sub.1]⟩).trans_lt hmesh_lt
    simpa [Real.dist_eq] using (hη hdist_lt).le
  exact hbound.trans_lt
    ((mul_lt_mul_of_pos_right (lt_add_one _) hδ'_pos).trans_eq (mul_div_cancel₀ ε hden_pos.ne'))

/-! #### Smoothness remainder bounds (`C^1` and `Eq: 5` `C^{2r+1}`) -/
private lemma contDiffOn_iteratedDerivWithin_Icc {a b : ℝ} (hab : a < b) :
    ∀ (k m : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ (k + m : ℕ) g (Icc a b) →
      ContDiffOn ℝ m (iteratedDerivWithin k g (Icc a b)) (Icc a b)
  | 0, _, _, hg => by simpa [iteratedDerivWithin_zero] using hg
  | k + 1, m, _, hg => by
      rw [iteratedDerivWithin_succ']
      exact contDiffOn_iteratedDerivWithin_Icc hab k m (hg.derivWithin (uniqueDiffOn_Icc hab)
          (by exact_mod_cast (by omega : k + m + 1 ≤ k + 1 + m)))
private lemma bddAbove_abs_iteratedDerivWithin_Icc {a b : ℝ} (hab : a < b) (k : ℕ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (Icc a b)) :
    BddAbove ((fun s ↦ |iteratedDerivWithin k g (Icc a b) s|) '' Icc a b) := by
  have hcd := contDiffOn_iteratedDerivWithin_Icc hab k 0 (by simpa using hg)
  exact (isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn hcd.continuousOn)).bddAbove
private lemma iteratedDerivWithin_mono_Icc {a₀ b₀ a b : ℝ} (hab₀ : a₀ < b₀) (hab : a < b)
    (hsub : Icc a b ⊆ Icc a₀ b₀) :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ k g (Icc a₀ b₀) → ∀ {s : ℝ}, s ∈ Icc a b →
      iteratedDerivWithin k g (Icc a b) s = iteratedDerivWithin k g (Icc a₀ b₀) s
  | 0, _, _, _, _ => by simp [iteratedDerivWithin_zero]
  | k + 1, g, hg, s, hs => by
      obtain ⟨hg_k, hgk1⟩ :=
        (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hab₀)).mp hg
      have heq : EqOn (iteratedDerivWithin k g (Icc a b))
          (iteratedDerivWithin k g (Icc a₀ b₀)) (Icc a b) :=
        fun _ ht ↦ iteratedDerivWithin_mono_Icc hab₀ hab hsub k hg_k ht
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr heq (heq hs)]
      exact ((hgk1.differentiableOn one_ne_zero s (hsub hs)).hasDerivWithinAt.mono hsub).derivWithin
        (uniqueDiffOn_Icc hab s hs)
private lemma sSup_abs_iteratedDerivWithin_subinterval_le {n : ℕ} (j : Fin n) (k : ℕ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (Icc (0 : ℝ) 1)) :
    sSup ((fun s ↦ |iteratedDerivWithin k g (uniformSubinterval n j) s|) ''
        uniformSubinterval n j) ≤
      sSup ((fun s ↦ |iteratedDerivWithin k g (Icc (0 : ℝ) 1) s|) '' Icc (0 : ℝ) 1) := by
  have hsub := uniformSubinterval_subset_Icc n j
  have hbdd := bddAbove_abs_iteratedDerivWithin_Icc zero_lt_one k hg
  refine csSup_le ⟨_, ⟨uniformMidpoint n j, uniformMidpoint_mem_uniformSubinterval n j, rfl⟩⟩ ?_
  rintro _ ⟨s, hs, rfl⟩; dsimp only
  rw [uniformSubinterval_def, iteratedDerivWithin_mono_Icc zero_lt_one
    (uniformGridNode_lt_succ j.pos j.val) hsub k hg hs]
  exact le_csSup hbdd ⟨s, hsub hs, rfl⟩
private lemma iteratedDerivWithin_sub_poly_Icc {a b : ℝ} (hab : a < b) (q : ℝ[X]) :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ k g (Icc a b) → ∀ {t : ℝ}, t ∈ Icc a b →
      iteratedDerivWithin k (fun s ↦ g s - q.eval s) (Icc a b) t =
        iteratedDerivWithin k g (Icc a b) t - ((derivative^[k]) q).eval t
  | 0, _, _, _, _ => by simp [iteratedDerivWithin_zero]
  | k + 1, g, hg, t, ht => by
      have hu := uniqueDiffOn_Icc hab
      obtain ⟨hg_k, hgk1⟩ := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp hg
      have hc : EqOn (iteratedDerivWithin k (fun s ↦ g s - q.eval s) (Icc a b))
          (fun s ↦ iteratedDerivWithin k g (Icc a b) s - ((derivative^[k]) q).eval s) (Icc a b) :=
        fun _ hs ↦ iteratedDerivWithin_sub_poly_Icc hab q k hg_k hs
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, Function.iterate_succ_apply',
        derivWithin_congr hc (hc ht), derivWithin_fun_sub (hgk1.differentiableOn one_ne_zero t ht)
          (((derivative^[k]) q).hasDerivAt t).differentiableAt.differentiableWithinAt,
        (((derivative^[k]) q).hasDerivAt t).hasDerivWithinAt.derivWithin (hu t ht)]
private lemma exists_iteratedDerivWithin_eq_zero_Ioo {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {ψ : ℝ → ℝ}, ContDiffOn ℝ (k + 1 : ℕ) ψ (Icc a b) →
      ∀ {y : Fin (k + 2) → ℝ}, StrictMono y → (∀ i, y i ∈ Icc a b) → (∀ i, ψ (y i) = 0) →
        ∃ ξ ∈ Ioo a b, iteratedDerivWithin (k + 1) ψ (Icc a b) ξ = 0
  | 0, ψ, hψ, y, hy, hy_mem, hroots => by
      have h01 : (0 : Fin 2) < Fin.last 1 := by decide
      have hsub_Icc := Icc_subset_Icc (hy_mem 0).1 (hy_mem (Fin.last 1)).2
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ψ (hy h01) (hψ.continuousOn.mono hsub_Icc)
        ((hψ.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hsub_Icc))
      rw [hroots (Fin.last 1), hroots 0, sub_self, zero_div] at hslope
      have hξ_ab : ξ ∈ Ioo a b :=
        ⟨(hy_mem 0).1.trans_lt hξ.1, hξ.2.trans_le (hy_mem (Fin.last 1)).2⟩
      exact ⟨ξ, hξ_ab, by
        rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Icc_mem_nhds hξ_ab.1 hξ_ab.2),
          hslope]⟩
  | k + 1, ψ, hψ, y, hy, hy_mem, hroots => by
      have hstep : ∀ i : Fin (k + 2), ∃ c ∈ Ioo (y i.castSucc) (y i.succ),
            derivWithin ψ (Icc a b) c = 0 := fun i ↦ by
        have hsub_Icc := Icc_subset_Icc (hy_mem i.castSucc).1 (hy_mem i.succ).2
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ψ (hy Fin.castSucc_lt_succ)
          (hψ.continuousOn.mono hsub_Icc)
          ((hψ.differentiableOn (by positivity)).mono (Ioo_subset_Icc_self.trans hsub_Icc))
        rw [hroots i.succ, hroots i.castSucc, sub_self, zero_div] at hslope
        have hc_ab : c ∈ Ioo a b :=
          ⟨(hy_mem i.castSucc).1.trans_lt hc.1, hc.2.trans_le (hy_mem i.succ).2⟩
        exact ⟨c, hc, by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hc_ab.1 hc_ab.2), hslope]⟩
      choose y' hy'_mem hy'_zero using hstep
      have hy'_mono : StrictMono y' := fun i₁ i₂ hi ↦
        ((hy'_mem i₁).2.trans_le (hy.monotone (Fin.succ_le_castSucc_iff.mpr hi))).trans
          (hy'_mem i₂).1
      have hy'_Icc : ∀ i, y' i ∈ Icc a b := fun i ↦
        ⟨(hy_mem i.castSucc).1.trans (hy'_mem i).1.le, (hy'_mem i).2.le.trans (hy_mem i.succ).2⟩
      obtain ⟨ξ, hξ, hξ_zero⟩ := exists_iteratedDerivWithin_eq_zero_Ioo hab k
        (hψ.derivWithin (uniqueDiffOn_Icc hab) (by simp)) hy'_mono hy'_Icc hy'_zero
      exact ⟨ξ, hξ, by rwa [iteratedDerivWithin_succ']⟩
/-- Cellwise `C^1` remainder bound: if `g` is $C^1$ on `uniformSubinterval n j`, then on
`uniformSubinterval n j`, `|g t - (cellInterpPoly n r j g).eval t|` is bounded by
`refLebesgueConst r * sup_{Δ_j} |g'| * meshStep n`. -/
theorem abs_sub_eval_cellInterpPoly_le_of_contDiffOn_one (n r : ℕ) (j : Fin n) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (uniformSubinterval n j)) {t : ℝ} (ht : t ∈ uniformSubinterval n j) :
    |g t - (cellInterpPoly n r j g).eval t| ≤ refLebesgueConst r *
        sSup ((fun s ↦ |derivWithin g (uniformSubinterval n j) s|) ''
          uniformSubinterval n j) * meshStep n := by
  let M₁ : ℝ :=
    sSup ((fun s ↦ |derivWithin g (uniformSubinterval n j) s|) '' uniformSubinterval n j)
  have hbdd : BddAbove ((fun s ↦ |derivWithin g (uniformSubinterval n j) s|) ''
        uniformSubinterval n j) := by
    simpa [uniformSubinterval_def, iteratedDerivWithin_one] using
      bddAbove_abs_iteratedDerivWithin_Icc (uniformGridNode_lt_succ j.pos j.val) 1 hg
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg _).trans (le_csSup hbdd ⟨t, ht, rfl⟩)
  refine (abs_sub_eval_cellInterpPoly_le n r j g ht).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun k _ ↦ ?_) (refLebesgueConst_nonneg r)
  have hk := collocationNode_mem_uniformSubinterval n r j k
  have hconv : Convex ℝ (uniformSubinterval n j) := by
    rw [uniformSubinterval_def]; exact convex_Icc _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le (hg.differentiableOn one_ne_zero)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using le_csSup hbdd ⟨s, hs, rfl⟩) hconv hk ht
  simp only [Real.norm_eq_abs] at hmvt
  have hstep := uniformGridNode_succ_sub j.pos j.val
  have hdist : |t - collocationNode n r j k| ≤ meshStep n :=
    abs_le.mpr ⟨by linarith [ht.1, hk.2], by linarith [ht.2, hk.1]⟩
  exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hM₁_nonneg)
/-- Global `L^∞` `C^1` remainder bound on `[0, 1]` for `0 < n`. -/
theorem norm_sub_piecewiseInterpProj_le_of_contDiffOn_one {n r : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))}
    (hu : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), u t = g t) : ‖u - piecewiseInterpProj n r u‖ ≤
      refLebesgueConst r * sSup ((fun s ↦ |derivWithin g (Icc (0 : ℝ) 1) s|) '' Icc (0 : ℝ) 1) *
        meshStep n := by
  let M₁ : ℝ := sSup ((fun s ↦ |derivWithin g (Icc (0 : ℝ) 1) s|) '' Icc (0 : ℝ) 1)
  have hbdd_glob : BddAbove ((fun s ↦ |derivWithin g (Icc (0 : ℝ) 1) s|) '' Icc (0 : ℝ) 1) := by
    simpa [iteratedDerivWithin_one] using bddAbove_abs_iteratedDerivWithin_Icc zero_lt_one 1 hg
  have hM₁_nonneg : 0 ≤ M₁ :=
    (abs_nonneg _).trans (le_csSup hbdd_glob ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  refine norm_sub_piecewiseInterpProj_le_of_cell_bound hn hg.continuousOn hu
    (mul_nonneg (mul_nonneg (refLebesgueConst_nonneg r) hM₁_nonneg) (meshStep_nonneg n))
    fun j t ht_mem ↦ ?_
  have hsup_le :
      sSup ((fun s ↦ |derivWithin g (uniformSubinterval n j) s|) '' uniformSubinterval n j) ≤
        M₁ := by
    simpa [iteratedDerivWithin_one] using sSup_abs_iteratedDerivWithin_subinterval_le j 1 hg
  exact (abs_sub_eval_cellInterpPoly_le_of_contDiffOn_one n r j
      (hg.mono (uniformSubinterval_subset_Icc n j)) ht_mem).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsup_le (refLebesgueConst_nonneg r)) (meshStep_nonneg n))
/-- Exact Lagrange–Cauchy remainder theorem on `uniformSubinterval n j`: for `g` of class
$C^{2r+1}$ on `uniformSubinterval n j` and any `t ∈ uniformSubinterval n j`, there exists
`ξ ∈ uniformSubinterval n j` such that
`g t - (cellInterpPoly n r j g).eval t = ((2r + 1)!)⁻¹ * g^{(2r+1)}(ξ) * Ψ_j(t)`. -/
theorem exists_sub_eval_cellInterpPoly_eq_nodalPoly_mul (n r : ℕ) (j : Fin n) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * r + 1) g (uniformSubinterval n j)) {t : ℝ}
    (ht : t ∈ uniformSubinterval n j) : ∃ ξ ∈ uniformSubinterval n j,
      g t - (cellInterpPoly n r j g).eval t = ((2 * r + 1).factorial : ℝ)⁻¹ *
          iteratedDerivWithin (2 * r + 1) g (uniformSubinterval n j) ξ * nodalPoly n r j t := by
  classical
  have hab := uniformGridNode_lt_succ j.pos j.val
  by_cases hnode : ∃ k : Fin (2 * r + 1), t = collocationNode n r j k
  · obtain ⟨k, rfl⟩ := hnode
    exact ⟨collocationNode n r j k, collocationNode_mem_uniformSubinterval n r j k,
      by simp [eval_cellInterpPoly_collocationNode, nodalPoly_collocationNode]⟩
  · push Not at hnode
    have hw_ne : nodalPoly n r j t ≠ 0 := nodalPoly_ne_zero_of_forall_ne hnode
    let P : ℝ[X] := cellInterpPoly n r j g
    let c : ℝ := (g t - P.eval t) / nodalPoly n r j t
    let Q : ℝ[X] := P + C c * Lagrange.nodal Finset.univ (collocationNode n r j)
    let S : Finset ℝ := insert t (Finset.univ.image (collocationNode n r j))
    have ht_notMem : t ∉ Finset.univ.image (collocationNode n r j) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨k, hk⟩; exact hnode k hk.symm
    have hS_card : S.card = 2 * r + 2 := by
      rw [Finset.card_insert_of_notMem ht_notMem,
        Finset.card_image_of_injOn (injective_collocationNode n r j).injOn,
        Finset.card_univ, Fintype.card_fin]
    let y : Fin (2 * r + 2) → ℝ := fun i ↦ S.orderEmbOfFin hS_card i
    have hy_prop : ∀ i : Fin (2 * r + 2),
        y i ∈ Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) ∧
          g (y i) - Q.eval (y i) = 0 := fun i ↦ by
      have hiS : y i ∈ S := S.orderEmbOfFin_mem hS_card i
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hiS
      rcases hiS with hyt | ⟨k, hyk⟩
      · rw [hyt]; refine ⟨ht, ?_⟩
        simp only [Q, eval_add, eval_mul, eval_C]
        rw [← nodalPoly_eq_eval_nodal, div_mul_cancel₀ _ hw_ne]; ring
      · rw [← hyk]; exact ⟨collocationNode_mem_uniformSubinterval n r j k, by
          simp [Q, P, eval_cellInterpPoly_collocationNode,
            Lagrange.eval_nodal_at_node (Finset.mem_univ k)]⟩
    have hg_Icc : ContDiffOn ℝ ((2 * r + 1 : ℕ) : WithTop ℕ∞) g
        (Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1))) := by
      rw [← uniformSubinterval_def]; simpa using hg
    obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ := exists_iteratedDerivWithin_eq_zero_Ioo hab (2 * r)
      (hg_Icc.sub (Lagrange.contDiff_polynomial_eval Q (2 * r + 1 : ℕ)).contDiffOn)
      (S.orderEmbOfFin hS_card).strictMono (fun i ↦ (hy_prop i).1) (fun i ↦ (hy_prop i).2)
    have hξ_Icc := Ioo_subset_Icc_self hξ_Ioo
    obtain ⟨hQ_natDeg, hQ_coeff⟩ := natDegree_and_coeff_cellInterpPoly_add_nodal n r j g c
    have hQ_iter : (derivative^[2 * r + 1]) Q = C (((2 * r + 1).factorial : ℝ) * c) := by
      have hdeg0 : ((derivative^[2 * r + 1]) Q).natDegree = 0 :=
        Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative Q (2 * r + 1)).trans
          (Nat.sub_eq_zero_of_le hQ_natDeg).le)
      rw [eq_C_of_natDegree_eq_zero hdeg0, coeff_iterate_derivative,
        zero_add, Nat.descFactorial_self, nsmul_eq_mul, hQ_coeff]
    rw [iteratedDerivWithin_sub_poly_Icc hab Q (2 * r + 1) hg_Icc hξ_Icc, hQ_iter,
      eval_C, sub_eq_zero] at hξ_zero
    have hc_eq : c = ((2 * r + 1).factorial : ℝ)⁻¹ *
        iteratedDerivWithin (2 * r + 1) g (uniformSubinterval n j) ξ := by
      rw [uniformSubinterval_def, hξ_zero,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact ⟨ξ, hξ_Icc, by rw [← hc_eq]; exact (div_mul_cancel₀ _ hw_ne).symm⟩
/-- Cellwise `(2r + 1)`-st order remainder bound (`Eq: 5` on `uniformSubinterval n j`). -/
theorem abs_sub_eval_cellInterpPoly_le_of_contDiffOn (n r : ℕ) (j : Fin n) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * r + 1) g (uniformSubinterval n j)) {t : ℝ}
    (ht : t ∈ uniformSubinterval n j) :
    |g t - (cellInterpPoly n r j g).eval t| ≤ ((2 * r + 1).factorial : ℝ)⁻¹ *
        sSup ((fun s ↦ |iteratedDerivWithin (2 * r + 1) g (uniformSubinterval n j) s|) ''
          uniformSubinterval n j) * (meshStep n) ^ (2 * r + 1) := by
  have hg_nat : ContDiffOn ℝ ((2 * r + 1 : ℕ) : WithTop ℕ∞) g
      (Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1))) := by
    rw [← uniformSubinterval_def]; simpa using hg
  have hbdd : BddAbove ((fun s ↦ |iteratedDerivWithin (2 * r + 1) g (uniformSubinterval n j) s|) ''
        uniformSubinterval n j) := by
    simpa [← uniformSubinterval_def] using
      bddAbove_abs_iteratedDerivWithin_Icc (uniformGridNode_lt_succ j.pos j.val) (2 * r + 1) hg_nat
  obtain ⟨ξ, hξ_mem, hrem⟩ := exists_sub_eval_cellInterpPoly_eq_nodalPoly_mul n r j hg ht
  have hξ_le := le_csSup hbdd ⟨ξ, hξ_mem, rfl⟩
  have hfac : (0 : ℝ) ≤ ((2 * r + 1).factorial : ℝ)⁻¹ := by positivity
  rw [hrem, abs_mul, abs_mul, abs_of_nonneg hfac]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hξ_le hfac) (abs_nodalPoly_le n r j ht)
    (abs_nonneg _) (mul_nonneg hfac ((abs_nonneg _).trans hξ_le))
/-- Global `L^∞` `(2r + 1)`-st order remainder bound on `[0, 1]` for `0 < n`. -/
theorem norm_sub_piecewiseInterpProj_le_of_contDiffOn {n r : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * r + 1) g (Icc (0 : ℝ) 1))
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))}
    (hu : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), u t = g t) : ‖u - piecewiseInterpProj n r u‖ ≤
      ((2 * r + 1).factorial : ℝ)⁻¹ *
        sSup ((fun s ↦ |iteratedDerivWithin (2 * r + 1) g (Icc (0 : ℝ) 1) s|) ''
          Icc (0 : ℝ) 1) * (meshStep n) ^ (2 * r + 1) := by
  have hg_nat : ContDiffOn ℝ ((2 * r + 1 : ℕ) : WithTop ℕ∞) g (Icc (0 : ℝ) 1) := by simpa using hg
  have hbdd_glob := bddAbove_abs_iteratedDerivWithin_Icc zero_lt_one (2 * r + 1) hg_nat
  have hM_nn := (abs_nonneg _).trans (le_csSup hbdd_glob ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hfac : (0 : ℝ) ≤ ((2 * r + 1).factorial : ℝ)⁻¹ := by positivity
  refine norm_sub_piecewiseInterpProj_le_of_cell_bound hn hg.continuousOn hu
    (mul_nonneg (mul_nonneg hfac hM_nn) (pow_nonneg (meshStep_nonneg n) _)) fun j t ht_mem ↦
    (abs_sub_eval_cellInterpPoly_le_of_contDiffOn n r j
        (hg.mono (uniformSubinterval_subset_Icc n j)) ht_mem).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sSup_abs_iteratedDerivWithin_subinterval_le j (2 * r + 1) hg_nat) hfac)
        (pow_nonneg (meshStep_nonneg n) _))

end HahnBanachProjection

end Papers.arxiv_2406_12343
