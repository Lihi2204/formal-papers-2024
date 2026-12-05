module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Thomas B. Schön, Dave
   Zachariah, Francis Bach, "Efficient Optimization Algorithms for Linear Adversarial Training",
   arXiv:2410.12677 (v1), https://arxiv.org/abs/2410.12677. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2410_12677.Defs

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification Cone Projection Formulas

Closed-form Euclidean projection formulas onto the augmented classification feasibility cone
`classifCone ν δ ρ = {(β, t) | δ * dualNorm ν β ≤ ρ * t}` for $\ell_2$-adversarial and
$\ell_\infty$-adversarial attacks.

## Main declarations

* `classifCone_nonempty`, `convexProj_classifCone_eq_self_of_mem`: general nonemptiness and
  identity-on-feasible-set properties for `Optimization.convexProj (classifCone ν δ ρ)`.
* `convexProj_classifCone_l2_of_mem`, `convexProj_classifCone_l2_polar`,
  `convexProj_classifCone_l2_boundary`, `convexProj_classifCone_l2`: complete three-branch
  closed-form projection onto the $\ell_2$ Lorentz cone `classifCone (l2Seminorm p) δ ρ`,
  including the polar-cone branch (`ρ * ‖w0.fst‖ + δ * w0.snd ≤ 0`) omitted in the source text.
* `l1ProjResidual`, `existsUnique_l1ProjMultiplier`, `softThreshold_eq_sign_mul_max_abs_sub`,
  `convexProj_classifCone_linf_of_eq`, `convexProj_classifCone_linf_of_notMem`,
  `convexProj_classifCone_linf_sign_of_notMem`, `convexProj_classifCone_linf`: existence and
  uniqueness of the piecewise-linear multiplier for `classifCone (linfSeminorm p) δ ρ` (with
  repaired RHS `(ρ / δ) * (t0 + ρ * lam)` and no `0 < t0` restriction) and the resulting
  soft-thresholding / signed projection formula.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.12677v1`), Section 3.2
(`\label{sec:projection-step}`), Proposition (`\label{thm:proj}`, `\label{eq:piecewise-linear}`),
and Appendix B.1 (`\label{proof-proj}`).

* In `\label{thm:proj}` Part 1 ($\ell_2$ attacks), the source omits the polar-cone branch
  `ρ * ‖β0‖ + δ * t0 ≤ 0`, where the projection onto the Lorentz cone is `0`; this module proves
  the complete three-branch characterization.
* In `\label{thm:proj}` Part 2 ($\ell_\infty$ attacks), Eq. `\eqref{eq:piecewise-linear}` writes
  the RHS as `t0 + ρ * λ` instead of `(ρ / δ) * (t0 + ρ * λ)` (which Appendix B.1 uses), and
  restricts existence/uniqueness to `0 < t0`, whereas the equation admits a unique solution
  `0 < λ` for every infeasible point `(β0, t0) ∉ C`.
-/

public section

noncomputable section

open Finset PaperLib Set
open scoped InnerProductSpace

namespace Papers.arxiv_2410_12677

/-! ### General Classification Cone Projection Properties -/

section GeneralCone

variable {p : ℕ}

/-- Every classification cone `classifCone ν δ ρ` is nonempty (contains `0`). -/
lemma classifCone_nonempty (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) :
    (classifCone ν δ ρ).Nonempty :=
  ⟨0, zero_mem_classifCone ν δ ρ⟩

/-- On the feasible cone `classifCone ν δ ρ`, `Optimization.convexProj` is the identity whenever
`ν` is nondegenerate and `0 ≤ δ`. -/
theorem convexProj_classifCone_eq_self_of_mem
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)} (hw : w ∈ classifCone ν δ ρ) :
    Optimization.convexProj (classifCone ν δ ρ) w = w :=
  Optimization.convexProj_eq_self_of_mem (convex_classifCone ν hν hδ ρ) hw

end GeneralCone

/-! ### $\ell_2$ Lorentz Cone Projection -/

section L2ConeProjection

variable {p : ℕ}

private lemma l2Seminorm_nondeg (z : EuclideanSpace ℝ (Fin p)) (hz : l2Seminorm p z = 0) :
    z = 0 :=
  (l2Seminorm_eq_zero_iff p).mp hz

private lemma mem_classifCone_l2_iff (δ ρ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    w ∈ classifCone (l2Seminorm p) δ ρ ↔ δ * ‖w.fst‖ ≤ ρ * w.snd := by
  rw [mem_classifCone_iff, dualNorm_l2Seminorm]

/-- Feasible branch of the $\ell_2$ Lorentz cone projection: if
`w0 ∈ classifCone (l2Seminorm p) δ ρ` and `0 ≤ δ`, the projection is `w0`. -/
theorem convexProj_classifCone_l2_of_mem {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ)
    {w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)}
    (hw0 : w0 ∈ classifCone (l2Seminorm p) δ ρ) :
    Optimization.convexProj (classifCone (l2Seminorm p) δ ρ) w0 = w0 :=
  convexProj_classifCone_eq_self_of_mem (l2Seminorm p) l2Seminorm_nondeg hδ ρ hw0

/-- Polar-cone branch of the $\ell_2$ Lorentz cone projection: when `0 < δ`, `0 < ρ`, and
`ρ * ‖w0.fst‖ + δ * w0.snd ≤ 0`, the projection onto `classifCone (l2Seminorm p) δ ρ` is `0`. -/
theorem convexProj_classifCone_l2_polar {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)}
    (hpolar : ρ * ‖w0.fst‖ + δ * w0.snd ≤ 0) :
    Optimization.convexProj (classifCone (l2Seminorm p) δ ρ) w0 = 0 := by
  symm
  refine (Optimization.eq_convexProj_iff_inner_le_zero
    (classifCone_nonempty (l2Seminorm p) δ ρ)
    (isClosed_classifCone (l2Seminorm p) l2Seminorm_nondeg δ ρ)
    (convex_classifCone (l2Seminorm p) l2Seminorm_nondeg hδ.le ρ)).mpr ?_
  refine ⟨zero_mem_classifCone (l2Seminorm p) δ ρ, fun z hz ↦ ?_⟩
  rw [mem_classifCone_l2_iff] at hz
  have hz_snd : 0 ≤ z.snd := by
    have hmul : 0 ≤ ρ * z.snd := (mul_nonneg hδ.le (norm_nonneg z.fst)).trans hz
    exact nonneg_of_mul_nonneg_right hmul hρ
  rw [sub_zero, sub_zero, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial]
  have hcs : ⟪w0.fst, z.fst⟫_ℝ ≤ ‖w0.fst‖ * ‖z.fst‖ := real_inner_le_norm w0.fst z.fst
  have hscaled : δ * (⟪w0.fst, z.fst⟫_ℝ + z.snd * w0.snd) ≤ 0 := by
    calc δ * (⟪w0.fst, z.fst⟫_ℝ + z.snd * w0.snd)
        ≤ δ * (‖w0.fst‖ * ‖z.fst‖ + z.snd * w0.snd) := by
          gcongr
      _ = ‖w0.fst‖ * (δ * ‖z.fst‖) + (δ * w0.snd) * z.snd := by ring
      _ ≤ ‖w0.fst‖ * (ρ * z.snd) + (δ * w0.snd) * z.snd := by
          gcongr
      _ = (ρ * ‖w0.fst‖ + δ * w0.snd) * z.snd := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpolar hz_snd
  exact nonpos_of_mul_nonpos_right hscaled hδ

/-- Boundary-projection branch of the $\ell_2$ Lorentz cone projection: when `0 < δ`, `0 < ρ`,
`w0 ∉ classifCone (l2Seminorm p) δ ρ`, and `0 < ρ * ‖w0.fst‖ + δ * w0.snd`, the projection onto
`classifCone (l2Seminorm p) δ ρ` lies on the cone boundary at
`tProj = δ * (ρ * ‖w0.fst‖ + δ * w0.snd) / (δ ^ 2 + ρ ^ 2)` and
`βProj = (ρ * tProj / (δ * ‖w0.fst‖)) • w0.fst`. -/
theorem convexProj_classifCone_l2_boundary {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)}
    (hw0 : w0 ∉ classifCone (l2Seminorm p) δ ρ)
    (hpos : 0 < ρ * ‖w0.fst‖ + δ * w0.snd) :
    let tProj := δ * (ρ * ‖w0.fst‖ + δ * w0.snd) / (δ ^ 2 + ρ ^ 2)
    Optimization.convexProj (classifCone (l2Seminorm p) δ ρ) w0 =
      WithLp.toLp 2 ((ρ * tProj / (δ * ‖w0.fst‖)) • w0.fst, tProj) := by
  intro tProj
  rw [mem_classifCone_l2_iff, not_le] at hw0
  have hnorm_pos : 0 < ‖w0.fst‖ := by
    refine lt_of_le_of_ne (norm_nonneg w0.fst) ?_
    intro h0
    rw [← h0, mul_zero] at hw0 hpos
    have hsnd_neg : w0.snd < 0 := neg_of_mul_neg_right hw0 hρ.le
    have hδsnd_neg : δ * w0.snd < 0 := mul_neg_of_pos_of_neg hδ hsnd_neg
    linarith
  have hdenom_pos : 0 < δ ^ 2 + ρ ^ 2 := by positivity
  have ht_pos : 0 < tProj := div_pos (mul_pos hδ hpos) hdenom_pos
  set βProj : EuclideanSpace ℝ (Fin p) := (ρ * tProj / (δ * ‖w0.fst‖)) • w0.fst
  set proj : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) := WithLp.toLp 2 (βProj, tProj)
  have hproj_fst : proj.fst = βProj := rfl
  have hproj_snd : proj.snd = tProj := rfl
  have hβ_norm : ‖βProj‖ = ρ * tProj / δ := by
    have hc_pos : 0 < ρ * tProj / (δ * ‖w0.fst‖) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    field_simp [hδ.ne', hnorm_pos.ne']
  have hproj_mem : proj ∈ classifCone (l2Seminorm p) δ ρ := by
    rw [mem_classifCone_l2_iff, hproj_fst, hproj_snd, hβ_norm]
    have hmul : δ * (ρ * tProj / δ) = ρ * tProj := by field_simp [hδ.ne']
    exact le_of_eq hmul
  symm
  refine (Optimization.eq_convexProj_iff_inner_le_zero
    (classifCone_nonempty (l2Seminorm p) δ ρ)
    (isClosed_classifCone (l2Seminorm p) l2Seminorm_nondeg δ ρ)
    (convex_classifCone (l2Seminorm p) l2Seminorm_nondeg hδ.le ρ)).mpr ?_
  refine ⟨hproj_mem, fun z hz ↦ ?_⟩
  rw [mem_classifCone_l2_iff] at hz
  set s : ℝ := (δ * ‖w0.fst‖ - ρ * w0.snd) / (δ ^ 2 + ρ ^ 2)
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hw0) hdenom_pos
  have hfst_coeff : 1 - ρ * tProj / (δ * ‖w0.fst‖) = δ * s / ‖w0.fst‖ := by
    dsimp only [tProj, s]
    field_simp [hδ.ne', hnorm_pos.ne', hdenom_pos.ne']
    ring
  have hfst_diff : w0.fst - βProj = (δ * s / ‖w0.fst‖) • w0.fst := by
    calc w0.fst - βProj
        = (1 : ℝ) • w0.fst - (ρ * tProj / (δ * ‖w0.fst‖)) • w0.fst := by rw [one_smul]
      _ = (1 - ρ * tProj / (δ * ‖w0.fst‖)) • w0.fst := (sub_smul _ _ _).symm
      _ = (δ * s / ‖w0.fst‖) • w0.fst := by rw [hfst_coeff]
  have hsnd_diff : w0.snd - tProj = -(ρ * s) := by
    dsimp only [tProj, s]
    field_simp [hdenom_pos.ne']
    ring
  have hinner_proj : ⟪w0 - proj, proj⟫_ℝ = 0 := by
    rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd, hproj_fst, hproj_snd,
      hfst_diff, hsnd_diff, RCLike.inner_apply, conj_trivial,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hδ.ne', hnorm_pos.ne']
    ring
  have hinner_z : ⟪w0 - proj, z⟫_ℝ ≤ 0 := by
    rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd, hproj_fst, hproj_snd,
      hfst_diff, hsnd_diff, RCLike.inner_apply, conj_trivial, real_inner_smul_left]
    have hcoeff_nonneg : 0 ≤ δ * s / ‖w0.fst‖ := by positivity
    have hcs : ⟪w0.fst, z.fst⟫_ℝ ≤ ‖w0.fst‖ * ‖z.fst‖ := real_inner_le_norm w0.fst z.fst
    calc (δ * s / ‖w0.fst‖) * ⟪w0.fst, z.fst⟫_ℝ + z.snd * -(ρ * s)
        ≤ (δ * s / ‖w0.fst‖) * (‖w0.fst‖ * ‖z.fst‖) + z.snd * -(ρ * s) := by
          gcongr
      _ = s * (δ * ‖z.fst‖ - ρ * z.snd) := by
          field_simp [hnorm_pos.ne']
          ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_nonpos.mpr hz)
  have hsplit : ⟪w0 - proj, z - proj⟫_ℝ = ⟪w0 - proj, z⟫_ℝ - ⟪w0 - proj, proj⟫_ℝ :=
    inner_sub_right (w0 - proj) z proj
  linarith

/-- Complete three-branch closed-form projection onto the $\ell_2$ Lorentz cone
`classifCone (l2Seminorm p) δ ρ` for `0 < δ` and `0 < ρ` (repaired Proposition `\label{thm:proj}`
Part 1). -/
theorem convexProj_classifCone_l2 {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    Optimization.convexProj (classifCone (l2Seminorm p) δ ρ) w0 =
      if δ * ‖w0.fst‖ ≤ ρ * w0.snd then w0
      else if ρ * ‖w0.fst‖ + δ * w0.snd ≤ 0 then 0
      else
        let tProj := δ * (ρ * ‖w0.fst‖ + δ * w0.snd) / (δ ^ 2 + ρ ^ 2)
        WithLp.toLp 2 ((ρ * tProj / (δ * ‖w0.fst‖)) • w0.fst, tProj) := by
  split_ifs with hmem hpolar
  · exact convexProj_classifCone_l2_of_mem hδ.le ρ ((mem_classifCone_l2_iff δ ρ w0).mpr hmem)
  · exact convexProj_classifCone_l2_polar hδ hρ hpolar
  · have hw0 : w0 ∉ classifCone (l2Seminorm p) δ ρ := by
      rw [mem_classifCone_l2_iff]
      exact hmem
    exact convexProj_classifCone_l2_boundary hδ hρ hw0 (lt_of_not_ge hpolar)

end L2ConeProjection

/-! ### $\ell_1$ Cone Projection ($\ell_\infty$ Attacks) -/

section L1ConeProjection

variable {p : ℕ}

private lemma linfSeminorm_nondeg (z : EuclideanSpace ℝ (Fin p)) (hz : linfSeminorm p z = 0) :
    z = 0 :=
  (linfSeminorm_eq_zero_iff p).mp hz

private lemma mem_classifCone_linf_iff (δ ρ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    w ∈ classifCone (linfSeminorm p) δ ρ ↔ δ * ∑ i : Fin p, |w.fst i| ≤ ρ * w.snd := by
  rw [mem_classifCone_iff, dualNorm_linfSeminorm, l1Seminorm_apply]

/-- Piecewise-linear residual function
`lam ↦ ∑ i, max (|β0 i| - δ * lam) 0 - (ρ / δ) * (t0 + ρ * lam)` whose unique root determines
the $\ell_1$-cone projection multiplier (repaired Eq. `\eqref{eq:piecewise-linear}`). -/
def l1ProjResidual (δ ρ : ℝ) (β0 : EuclideanSpace ℝ (Fin p)) (t0 lam : ℝ) : ℝ :=
  (∑ i : Fin p, max (|β0 i| - δ * lam) 0) - (ρ / δ) * (t0 + ρ * lam)

/-- Definitional formula for `l1ProjResidual`. -/
lemma l1ProjResidual_def (δ ρ : ℝ) (β0 : EuclideanSpace ℝ (Fin p)) (t0 lam : ℝ) :
    l1ProjResidual δ ρ β0 t0 lam =
      (∑ i : Fin p, max (|β0 i| - δ * lam) 0) - (ρ / δ) * (t0 + ρ * lam) := by
  rw [l1ProjResidual]

/-- `lam ↦ l1ProjResidual δ ρ β0 t0 lam` is continuous on `ℝ`. -/
lemma continuous_l1ProjResidual (δ ρ : ℝ) (β0 : EuclideanSpace ℝ (Fin p)) (t0 : ℝ) :
    Continuous (fun lam ↦ l1ProjResidual δ ρ β0 t0 lam) := by
  have hfun : (fun lam ↦ l1ProjResidual δ ρ β0 t0 lam) =
      fun lam ↦ (∑ i : Fin p, max (|β0 i| - δ * lam) 0) - (ρ / δ) * (t0 + ρ * lam) :=
    funext (l1ProjResidual_def δ ρ β0 t0)
  rw [hfun]
  fun_prop

/-- `lam ↦ l1ProjResidual δ ρ β0 t0 lam` is strictly antitone on `ℝ` whenever `0 < δ` and
`0 < ρ`. -/
lemma strictAnti_l1ProjResidual {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (β0 : EuclideanSpace ℝ (Fin p)) (t0 : ℝ) :
    StrictAnti (fun lam ↦ l1ProjResidual δ ρ β0 t0 lam) := by
  intro lam₁ lam₂ hlt
  dsimp only
  rw [l1ProjResidual_def, l1ProjResidual_def]
  have hsum : ∑ i : Fin p, max (|β0 i| - δ * lam₂) 0 ≤
      ∑ i : Fin p, max (|β0 i| - δ * lam₁) 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact max_le_max_right 0 (by gcongr)
  have hrhs : (ρ / δ) * (t0 + ρ * lam₁) < (ρ / δ) * (t0 + ρ * lam₂) := by
    have hq : 0 < ρ / δ := div_pos hρ hδ
    gcongr
  linarith

private lemma l1ProjResidual_zero_pos_of_notMem {δ ρ : ℝ} (hδ : 0 < δ)
    {w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)}
    (hw0 : w0 ∉ classifCone (linfSeminorm p) δ ρ) :
    0 < l1ProjResidual δ ρ w0.fst w0.snd 0 := by
  rw [mem_classifCone_linf_iff, not_le] at hw0
  rw [l1ProjResidual_def, mul_zero, mul_zero, add_zero]
  have hsum : ∑ i : Fin p, max (|w0.fst i| - 0) 0 = ∑ i : Fin p, |w0.fst i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_zero, max_eq_left (abs_nonneg _)]
  rw [hsum]
  have hdiv : (ρ / δ) * w0.snd < ∑ i : Fin p, |w0.fst i| := by
    rw [show (ρ / δ) * w0.snd = (ρ * w0.snd) / δ by ring]
    exact (div_lt_iff₀ hδ).mpr (by linarith)
  linarith

/-- Existence and uniqueness of the Lagrange multiplier `0 < lam` solving the repaired
piecewise-linear equation `\eqref{eq:piecewise-linear}` for every infeasible point
`w0 ∉ classifCone (linfSeminorm p) δ ρ` (without requiring `0 < w0.snd`). -/
theorem existsUnique_l1ProjMultiplier {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)}
    (hw0 : w0 ∉ classifCone (linfSeminorm p) δ ρ) :
    ∃! lam : ℝ, 0 < lam ∧
      ∑ i : Fin p, max (|w0.fst i| - δ * lam) 0 = (ρ / δ) * (w0.snd + ρ * lam) := by
  let f : ℝ → ℝ := fun lam ↦ l1ProjResidual δ ρ w0.fst w0.snd lam
  have hf_cont : Continuous f := continuous_l1ProjResidual δ ρ w0.fst w0.snd
  have hf_anti : StrictAnti f := strictAnti_l1ProjResidual hδ hρ w0.fst w0.snd
  have hf0 : 0 < f 0 := l1ProjResidual_zero_pos_of_notMem hδ hw0
  let M : ℝ := max ((∑ i : Fin p, |w0.fst i|) / δ) (max (-w0.snd / ρ + 1) 1)
  have hM_ge_one : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_nonneg : 0 ≤ M := by linarith
  have hfM_neg : f M < 0 := by
    have hM_fst : (∑ i : Fin p, |w0.fst i|) / δ ≤ M := le_max_left _ _
    have hsum_zero : ∑ i : Fin p, max (|w0.fst i| - δ * M) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ max_eq_right ?_
      have hi_le : |w0.fst i| ≤ ∑ j : Fin p, |w0.fst j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (w0.fst j)) (Finset.mem_univ i)
      have hδM : ∑ j : Fin p, |w0.fst j| ≤ δ * M := (div_le_iff₀' hδ).mp hM_fst
      linarith
    have hM_snd : -w0.snd / ρ + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hρM : -w0.snd + ρ ≤ ρ * M := by
      have h1 : (-w0.snd + ρ) / ρ ≤ M := by
        rwa [add_div, div_self hρ.ne']
      exact (div_le_iff₀' hρ).mp h1
    have ht_pos : 0 < w0.snd + ρ * M := by linarith
    have hq_pos : 0 < ρ / δ := div_pos hρ hδ
    change l1ProjResidual δ ρ w0.fst w0.snd M < 0
    rw [l1ProjResidual_def, hsum_zero, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hq_pos ht_pos)
  have hivt := intermediate_value_Icc' hM_nonneg hf_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (f M) (f 0) := ⟨hfM_neg.le, hf0.le⟩
  obtain ⟨lam, _, hflam⟩ := hivt h0_mem
  have hlam_pos : 0 < lam := by
    refine hf_anti.lt_iff_gt.mp ?_
    rw [hflam]
    exact hf0
  have heq_lam :
      ∑ i : Fin p, max (|w0.fst i| - δ * lam) 0 = (ρ / δ) * (w0.snd + ρ * lam) := by
    have hres := hflam
    change l1ProjResidual δ ρ w0.fst w0.snd lam = 0 at hres
    rw [l1ProjResidual_def, sub_eq_zero] at hres
    exact hres
  refine ⟨lam, ⟨hlam_pos, heq_lam⟩, ?_⟩
  rintro lam' ⟨_, heq_lam'⟩
  refine hf_anti.injective ?_
  change l1ProjResidual δ ρ w0.fst w0.snd lam' = l1ProjResidual δ ρ w0.fst w0.snd lam
  rw [l1ProjResidual_def, l1ProjResidual_def, heq_lam', heq_lam, sub_self, sub_self]

/-- Bridge between `Real.softThreshold` and the signed positive-part formula
`Real.sign x * max (|x| - tau) 0` for `0 ≤ tau`. -/
lemma softThreshold_eq_sign_mul_max_abs_sub {tau x : ℝ} (htau : 0 ≤ tau) :
    Real.softThreshold tau x = Real.sign x * max (|x| - tau) 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx, Real.softThreshold_def]
    have h1 : x - tau ≤ 0 := by linarith
    rw [max_eq_right h1, zero_sub]
    ring
  · rw [Real.softThreshold_zero_right_of_nonneg htau, Real.sign_zero, zero_mul]
  · rw [Real.sign_of_pos hx, abs_of_pos hx, Real.softThreshold_def]
    have h1 : -x - tau ≤ 0 := by linarith
    rw [max_eq_right h1, sub_zero, one_mul]

/-- Multiplier-based closed-form projection onto `classifCone (linfSeminorm p) δ ρ`: whenever
`0 < δ`, `0 < ρ`, `0 ≤ lam`, and `lam` solves the repaired piecewise-linear equation, the
projection of `w0` is `(Real.softThreshold (δ * lam) (w0.fst ·), w0.snd + ρ * lam)`. -/
theorem convexProj_classifCone_linf_of_eq {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (heq : ∑ i : Fin p, max (|w0.fst i| - δ * lam) 0 = (ρ / δ) * (w0.snd + ρ * lam)) :
    Optimization.convexProj (classifCone (linfSeminorm p) δ ρ) w0 =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ Real.softThreshold (δ * lam) (w0.fst i)),
        w0.snd + ρ * lam) := by
  set τ : ℝ := δ * lam
  have hτ : 0 ≤ τ := mul_nonneg hδ.le hlam
  set βProj : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i : Fin p ↦ Real.softThreshold τ (w0.fst i))
  set tProj : ℝ := w0.snd + ρ * lam
  set proj : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) := WithLp.toLp 2 (βProj, tProj)
  have hproj_fst : proj.fst = βProj := rfl
  have hproj_snd : proj.snd = tProj := rfl
  have hβ_abs_sum : δ * ∑ i : Fin p, |βProj i| = ρ * tProj := by
    have hsum : ∑ i : Fin p, |βProj i| = ∑ i : Fin p, max (|w0.fst i| - τ) 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |Real.softThreshold τ (w0.fst i)| = max (|w0.fst i| - τ) 0
      exact Real.abs_softThreshold hτ (w0.fst i)
    rw [hsum, heq]
    change δ * ((ρ / δ) * tProj) = ρ * tProj
    field_simp [hδ.ne']
  have hproj_mem : proj ∈ classifCone (linfSeminorm p) δ ρ := by
    rw [mem_classifCone_linf_iff, hproj_fst, hproj_snd]
    exact le_of_eq hβ_abs_sum
  symm
  refine (Optimization.eq_convexProj_iff_inner_le_zero
    (classifCone_nonempty (linfSeminorm p) δ ρ)
    (isClosed_classifCone (linfSeminorm p) linfSeminorm_nondeg δ ρ)
    (convex_classifCone (linfSeminorm p) linfSeminorm_nondeg hδ.le ρ)).mpr ?_
  refine ⟨hproj_mem, fun z hz ↦ ?_⟩
  rw [mem_classifCone_linf_iff] at hz
  have hcoord : ∀ i : Fin p,
      (z.fst i - βProj i) * (w0.fst i - βProj i) ≤ τ * |z.fst i| - τ * |βProj i| := by
    intro i
    have hdiff_le : |w0.fst i - βProj i| ≤ τ := by
      rw [abs_sub_comm]
      exact Real.abs_softThreshold_sub_self_le hτ (w0.fst i)
    have h1 : z.fst i * (w0.fst i - βProj i) ≤ τ * |z.fst i| := by
      calc z.fst i * (w0.fst i - βProj i)
          ≤ |z.fst i * (w0.fst i - βProj i)| := le_abs_self _
        _ = |z.fst i| * |w0.fst i - βProj i| := abs_mul _ _
        _ ≤ |z.fst i| * τ := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
        _ = τ * |z.fst i| := mul_comm _ _
    have h2 : βProj i * (w0.fst i - βProj i) = τ * |βProj i| := by
      change Real.softThreshold τ (w0.fst i) *
          (w0.fst i - Real.softThreshold τ (w0.fst i)) =
        τ * |Real.softThreshold τ (w0.fst i)|
      rcases le_or_gt |w0.fst i| τ with habs | habs
      · rw [Real.softThreshold_of_abs_le habs, zero_mul, abs_zero, mul_zero]
      · rcases lt_abs.mp habs with hgt | hlt
        · have hs : Real.softThreshold τ (w0.fst i) = w0.fst i - τ :=
            Real.softThreshold_of_ge hτ hgt.le
          rw [hs, abs_of_nonneg (by linarith)]
          ring
        · have hs : Real.softThreshold τ (w0.fst i) = w0.fst i + τ :=
            Real.softThreshold_of_le_neg hτ (by linarith)
          rw [hs, abs_of_nonpos (by linarith)]
          ring
    linarith
  have hfst_inner : ⟪w0.fst - βProj, z.fst - βProj⟫_ℝ ≤
      τ * ∑ i : Fin p, |z.fst i| - τ * ∑ i : Fin p, |βProj i| := by
    rw [PiLp.inner_apply]
    calc ∑ i : Fin p, ⟪(w0.fst - βProj) i, (z.fst - βProj) i⟫_ℝ
        = ∑ i : Fin p, (z.fst i - βProj i) * (w0.fst i - βProj i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.sub_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      _ ≤ ∑ i : Fin p, (τ * |z.fst i| - τ * |βProj i|) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = τ * ∑ i : Fin p, |z.fst i| - τ * ∑ i : Fin p, |βProj i| := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_fst, WithLp.sub_snd, WithLp.sub_snd,
    hproj_fst, hproj_snd, RCLike.inner_apply, conj_trivial]
  have hsnd_eq : (z.snd - tProj) * (w0.snd - tProj) = -(ρ * lam * (z.snd - tProj)) := by
    dsimp only [tProj]
    ring
  rw [hsnd_eq]
  have hcomb : τ * ∑ i : Fin p, |z.fst i| - τ * ∑ i : Fin p, |βProj i| +
      -(ρ * lam * (z.snd - tProj)) =
      lam * ((δ * ∑ i : Fin p, |z.fst i| - ρ * z.snd) -
        (δ * ∑ i : Fin p, |βProj i| - ρ * tProj)) := by
    dsimp only [τ]
    ring
  have hnonpos : lam * ((δ * ∑ i : Fin p, |z.fst i| - ρ * z.snd) -
      (δ * ∑ i : Fin p, |βProj i| - ρ * tProj)) ≤ 0 := by
    rw [sub_eq_zero.mpr hβ_abs_sum, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hz)
  linarith

/-- Infeasible-point projection onto `classifCone (linfSeminorm p) δ ρ` in soft-thresholding form,
deriving `0 < lam` from `w0 ∉ classifCone (linfSeminorm p) δ ρ`. -/
theorem convexProj_classifCone_linf_of_notMem {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)}
    (hw0 : w0 ∉ classifCone (linfSeminorm p) δ ρ)
    {lam : ℝ}
    (heq : ∑ i : Fin p, max (|w0.fst i| - δ * lam) 0 = (ρ / δ) * (w0.snd + ρ * lam)) :
    Optimization.convexProj (classifCone (linfSeminorm p) δ ρ) w0 =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ Real.softThreshold (δ * lam) (w0.fst i)),
        w0.snd + ρ * lam) := by
  have h0 : 0 < l1ProjResidual δ ρ w0.fst w0.snd 0 :=
    l1ProjResidual_zero_pos_of_notMem hδ hw0
  have hlam_res : l1ProjResidual δ ρ w0.fst w0.snd lam = 0 := by
    rw [l1ProjResidual_def, sub_eq_zero]
    exact heq
  have hlam_pos : 0 < lam := by
    refine (strictAnti_l1ProjResidual hδ hρ w0.fst w0.snd).lt_iff_gt.mp ?_
    rw [hlam_res]
    exact h0
  exact convexProj_classifCone_linf_of_eq hδ hρ w0 hlam_pos.le heq

/-- Infeasible-point projection onto `classifCone (linfSeminorm p) δ ρ` in the explicit signed
positive-part form matching Proposition `\label{thm:proj}` Part 2. -/
theorem convexProj_classifCone_linf_sign_of_notMem {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)}
    (hw0 : w0 ∉ classifCone (linfSeminorm p) δ ρ)
    {lam : ℝ}
    (heq : ∑ i : Fin p, max (|w0.fst i| - δ * lam) 0 = (ρ / δ) * (w0.snd + ρ * lam)) :
    Optimization.convexProj (classifCone (linfSeminorm p) δ ρ) w0 =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ Real.sign (w0.fst i) * max (|w0.fst i| - δ * lam) 0),
          w0.snd + ρ * lam) := by
  have h0 : 0 < l1ProjResidual δ ρ w0.fst w0.snd 0 :=
    l1ProjResidual_zero_pos_of_notMem hδ hw0
  have hlam_res : l1ProjResidual δ ρ w0.fst w0.snd lam = 0 := by
    rw [l1ProjResidual_def, sub_eq_zero]
    exact heq
  have hlam_pos : 0 < lam := by
    refine (strictAnti_l1ProjResidual hδ hρ w0.fst w0.snd).lt_iff_gt.mp ?_
    rw [hlam_res]
    exact h0
  rw [convexProj_classifCone_linf_of_notMem hδ hρ hw0 heq]
  congr 2
  ext i
  exact softThreshold_eq_sign_mul_max_abs_sub (mul_nonneg hδ.le hlam_pos.le)

/-- Complete characterization of the projection onto the $\ell_1$ cone
`classifCone (linfSeminorm p) δ ρ` for `0 < δ` and `0 < ρ` (repaired Proposition `\label{thm:proj}`
Part 2): either `w0 ∈ C` and the projection is `w0`, or `w0 ∉ C` and there exists a unique
`0 < lam` solving `\eqref{eq:piecewise-linear}` (with RHS `(ρ / δ) * (w0.snd + ρ * lam)`),
yielding the signed soft-thresholding projection. -/
theorem convexProj_classifCone_linf {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    (w0 ∈ classifCone (linfSeminorm p) δ ρ ∧
      Optimization.convexProj (classifCone (linfSeminorm p) δ ρ) w0 = w0) ∨
    (w0 ∉ classifCone (linfSeminorm p) δ ρ ∧
      ∃! lam : ℝ, 0 < lam ∧
        (∑ i : Fin p, max (|w0.fst i| - δ * lam) 0 = (ρ / δ) * (w0.snd + ρ * lam)) ∧
        Optimization.convexProj (classifCone (linfSeminorm p) δ ρ) w0 =
          WithLp.toLp 2
            (WithLp.toLp 2 (fun i ↦ Real.sign (w0.fst i) * max (|w0.fst i| - δ * lam) 0),
              w0.snd + ρ * lam)) := by
  by_cases hw0 : w0 ∈ classifCone (linfSeminorm p) δ ρ
  · exact Or.inl ⟨hw0,
      convexProj_classifCone_eq_self_of_mem (linfSeminorm p) linfSeminorm_nondeg hδ.le ρ hw0⟩
  · refine Or.inr ⟨hw0, ?_⟩
    obtain ⟨lam, ⟨hlam_pos, heq⟩, huniq⟩ := existsUnique_l1ProjMultiplier hδ hρ hw0
    refine ⟨lam, ⟨hlam_pos, heq, convexProj_classifCone_linf_sign_of_notMem hδ hρ hw0 heq⟩, ?_⟩
    rintro lam' ⟨hlam'_pos, heq', _⟩
    exact huniq lam' ⟨hlam'_pos, heq'⟩

end L1ConeProjection

end Papers.arxiv_2410_12677

end

end
