

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Collocation method for a
   functional equation arising in behavioral sciences", arXiv:2411.01862,
   https://arxiv.org/abs/2411.01862, DOI: https://doi.org/10.1016/j.cam.2024.116343. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2411_01862.Regularity
public import Papers.arxiv_2411_01862.SupConvergence

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Models, Uniqueness, Regularity, and Benchmarks for Nonlocal Collocation

Formalizes the analytical models and numerical benchmark examples from Section 1 and Section 4 of
the paper:

1. **Paradise Fish equation (Sections 1 & 4.1, Eqs. (2) and (13))**: `paradiseFishWeightCoeffs`,
   `paradiseFishCoeffs` via `u(x) = v(x) - x`, Lipschitz norms `(1, α, β)`,
   `contractConst = 2 * (α + β)`, `barrierRate = α + β`, diagonal `α = β` uniqueness in `C[0, 1]`
   for all `0 < α < 1`, and `C^∞` regularity and `O(n^{-2} log n)` collocation convergence for
   `α + β < 1 / 2`.
2. **Smooth exact problem (Section 4.2, Eq. (14))**: `exactSmoothSol`
   `u(x) = sin(π x) ∈ C^∞[0, 1]`, `exactSmoothCoeffs` for `0 < α < 1 / 3`, Lipschitz norms
   `(2, α / 2, α / 2)`, `contractConst = 3 * α < 1`, `barrierRate = 2 * α`,
   `u''(0) = u''(1) = 0`, and `O(n^{-2})` bound `(π^3 / (2 * (1 - 2 * α))) * n^{-2}`.
3. **Nonsmooth exact problem (Section 4.3, Eq. (15))**:
   `nonsmoothWeightCoeffs` for `0 < α < 1 / 2` with `contractConst = 2 * α < 1`, cusp solution
   `u(x) = √(1 / 2 - |x - 1 / 2|) ∈ C^{0, 1/2}[0, 1] \ H_0^1[0, 1]`, maximum-principle
   uniqueness in `C_0[0, 1]`, `O(n^{-1/2})` `P₁` interpolation error bound, and unique solvability
   of the projected collocation equation for every `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2411_01862.paradiseFishWeightCoeffs`, `Papers.arxiv_2411_01862.paradiseFishCoeffs`,
  `Papers.arxiv_2411_01862.paradiseFishCoeffs_eq_boundaryShiftCoeffs`,
  `Papers.arxiv_2411_01862.paradiseFish_boundaryShift_sol_iff`,
  `Papers.arxiv_2411_01862.contractConst_paradiseFishCoeffs`,
  `Papers.arxiv_2411_01862.barrierRate_paradiseFishCoeffs`,
  `Papers.arxiv_2411_01862.paradiseFish_eq_zero_of_eq`,
  `Papers.arxiv_2411_01862.paradiseFish_eq_linear_of_eq`,
  `Papers.arxiv_2411_01862.contractConst_paradiseFishCoeffs_lt_one`,
  `Papers.arxiv_2411_01862.paradiseFish_existsUnique_boundarySol`,
  `Papers.arxiv_2411_01862.paradiseFish_contDiffOn`,
  `Papers.arxiv_2411_01862.paradiseFish_tendsto_collocSol`,
  `Papers.arxiv_2411_01862.paradiseFish_colloc_sup_bound`.
* `Papers.arxiv_2411_01862.exactSmoothSol`, `Papers.arxiv_2411_01862.exactSmoothSol_contDiffOn`,
  `Papers.arxiv_2411_01862.exactSmoothCoeffs`,
  `Papers.arxiv_2411_01862.lipNorm_exactSmoothCoeffs_phi`,
  `Papers.arxiv_2411_01862.lipNorm_exactSmoothCoeffs_phi1`,
  `Papers.arxiv_2411_01862.lipNorm_exactSmoothCoeffs_phi2`,
  `Papers.arxiv_2411_01862.contractConst_exactSmoothCoeffs`,
  `Papers.arxiv_2411_01862.contractConst_exactSmoothCoeffs_lt_one`,
  `Papers.arxiv_2411_01862.barrierRate_exactSmoothCoeffs`,
  `Papers.arxiv_2411_01862.exactSol_exactSmoothCoeffs`,
  `Papers.arxiv_2411_01862.exactSmoothSol_iteratedDerivWithin_two_zero`,
  `Papers.arxiv_2411_01862.exactSmoothSol_iteratedDerivWithin_two_one`,
  `Papers.arxiv_2411_01862.exactSmoothSol_abs_iteratedDeriv_three_le`,
  `Papers.arxiv_2411_01862.exactSmooth_colloc_sup_bound`.
* `Papers.arxiv_2411_01862.nonsmoothWeightCoeffs`,
  `Papers.arxiv_2411_01862.contractConst_nonsmoothWeightCoeffs`,
  `Papers.arxiv_2411_01862.contractConst_nonsmoothWeightCoeffs_lt_one`,
  `Papers.arxiv_2411_01862.nonsmoothSol`, `Papers.arxiv_2411_01862.nonsmoothSol_eq_sqrt_min`,
  `Papers.arxiv_2411_01862.nonsmoothSol_pt0`, `Papers.arxiv_2411_01862.nonsmoothSol_pt1`,
  `Papers.arxiv_2411_01862.holderWith_nonsmoothSol`,
  `Papers.arxiv_2411_01862.not_lipschitz_nonsmoothSol`,
  `Papers.arxiv_2411_01862.nonsmoothForcing`,
  `Papers.arxiv_2411_01862.nonsmoothSol_unique_continuous`,
  `Papers.arxiv_2411_01862.nonsmooth_interp_error_le`,
  `Papers.arxiv_2411_01862.nonsmoothProjForcing`,
  `Papers.arxiv_2411_01862.nonsmooth_existsUnique_collocSol`.

## Source correspondence

`collocation_clean2.tex`:
* Section 1, Eq. (2) (lines 59–61).
* Section 4.1, Eq. (13) (lines 385–410).
* Section 4.2, Eq. (14) (lines 431–446).
* Section 4.3, Eq. (15) (lines 472–483).
-/

@[expose] public section

open scoped NNReal Topology ContDiff

namespace Papers.arxiv_2411_01862

/-! ### Shared helpers for norms, extensions, and maximum-principle uniqueness -/

private lemma lipNorm_eq_of_affine (v : H1Icc) {a b : ℝ}
    (hv : ∀ x : Icc01, v x = a * (x : ℝ) + b) (ha : 0 ≤ a) : lipNorm v = a := by
  apply le_antisymm
  · refine lipNorm_le_of_abs_sub_le ha fun x y ↦ ?_
    have hvx : v x = a * (x : ℝ) + b := hv x
    have hvy : v y = a * (y : ℝ) + b := hv y
    change |v x - v y| ≤ a * dist x y
    rw [hvx, hvy, Subtype.dist_eq, Real.dist_eq,
      show (a * (x : ℝ) + b) - (a * (y : ℝ) + b) = a * ((x : ℝ) - (y : ℝ)) by ring,
      abs_mul, abs_of_nonneg ha]
  · have hd := abs_sub_le_lipNorm_mul_dist v.lip pt1 pt0
    have h1 : v pt1 = a * (pt1 : ℝ) + b := hv pt1
    have h0 : v pt0 = a * (pt0 : ℝ) + b := hv pt0
    change |v pt1 - v pt0| ≤ lipNorm v * dist pt1 pt0 at hd
    rw [h1, h0, Subtype.dist_eq, Real.dist_eq, coe_pt1, coe_pt0] at hd
    simp only [mul_one, mul_zero, zero_add, add_sub_cancel_right, sub_zero, abs_one] at hd
    rwa [abs_of_nonneg ha] at hd

private lemma contDiffOn_extendIcc_of_eq {v : H1Icc} {m : ℕ∞ω} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ m g (Set.Icc 0 1)) (heq : ∀ x : Icc01, v x = g x) :
    ContDiffOn ℝ m (extendIcc v) (Set.Icc 0 1) :=
  hg.congr fun x hx ↦ (extendIcc_of_mem (v : Icc01 → ℝ) hx).trans (heq ⟨x, hx⟩)

private lemma lipNorm_eq_of_hasDerivAt {v : H1Icc} {g g' : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) (heq : ∀ x : Icc01, v x = g x)
    (hg' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    {M : ℝ} (hupper : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g' x| ≤ M)
    {x0 : ℝ} (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hx0_eq : |g' x0| = M) :
    lipNorm v = M := by
  have hv_cd : ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1) := contDiffOn_extendIcc_of_eq hg heq
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin (extendIcc v) (Set.Icc 0 1) x = g' x := by
    intro x hx
    have hEqOn : Set.EqOn (extendIcc v) g (Set.Icc 0 1) := fun y hy ↦
      (extendIcc_of_mem (v : Icc01 → ℝ) hy).trans (heq ⟨y, hy⟩)
    rw [derivWithin_congr hEqOn (hEqOn hx)]
    exact (hg' x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  rw [lipNorm_eq_sSup_derivWithin v hv_cd]
  have hmem : ∀ r ∈ (fun x : ℝ ↦ |derivWithin (extendIcc v) (Set.Icc 0 1) x|) '' Set.Icc 0 1,
      r ≤ M := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hderiv x hx]; exact hupper x hx
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) hmem) ?_
  calc M = |g' x0| := hx0_eq.symm
    _ = |derivWithin (extendIcc v) (Set.Icc 0 1) x0| := by rw [hderiv x0 hx0]
    _ ≤ sSup ((fun x : ℝ ↦ |derivWithin (extendIcc v) (Set.Icc 0 1) x|) '' Set.Icc 0 1) :=
      le_csSup ⟨M, hmem⟩ ⟨x0, hx0, rfl⟩

private lemma le_zero_of_opTMap_continuous (c : AdmissibleCoeffs) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hphi : ∀ x : Icc01, c.phi x = (x : ℝ))
    (hphi2 : ∀ x : Icc01, c.phi2 x = γ * (x : ℝ))
    {u : C(Icc01, ℝ)} (hu0 : u pt0 = 0) (hu1 : u pt1 = 0)
    (hueq : ∀ x, u x = opTMap c u x) : ∀ x : Icc01, u x ≤ 0 := by
  obtain ⟨x0, _, hx0_max⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Icc01))
    u.continuous.continuousOn
  have hmax : ∀ y : Icc01, u y ≤ u x0 := fun y ↦ hx0_max (Set.mem_univ y)
  by_contra! hnot; obtain ⟨y, hy⟩ := hnot
  have hM_pos : 0 < u x0 := lt_of_lt_of_le hy (hmax y)
  let seq : ℕ → Icc01 := fun k ↦ (c.phi2Val)^[k] x0
  have hseq : ∀ k : ℕ, u (seq k) = u x0 ∧ (seq k : ℝ) = γ ^ k * (x0 : ℝ) := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have hk_ne1 : seq k ≠ pt1 := fun heq ↦ by have h0 := ih.1; rw [heq, hu1] at h0; linarith
      have hk_lt1 : (seq k : ℝ) < 1 := lt_of_le_of_ne (seq k).2.2 fun heq ↦
        hk_ne1 (Subtype.ext (heq.trans coe_pt1.symm))
      have h1phi_pos : 0 < 1 - c.phi (seq k) := by rw [hphi (seq k)]; linarith
      have heq_k := hueq (seq k); rw [opTMap_def, ih.1] at heq_k
      have hterm1 : c.phi (seq k) * u (c.phi1Val (seq k)) ≤ c.phi (seq k) * u x0 :=
        mul_le_mul_of_nonneg_left (hmax _) (c.phi_nonneg _)
      have hge : u x0 ≤ u (c.phi2Val (seq k)) := le_of_mul_le_mul_left (by linarith) h1phi_pos
      have hseq_succ : seq (k + 1) = c.phi2Val (seq k) := Function.iterate_succ_apply' _ k x0
      refine ⟨by rw [hseq_succ]; exact le_antisymm (hmax _) hge, ?_⟩
      rw [hseq_succ, AdmissibleCoeffs.coe_phi2Val, hphi2 (seq k), ih.2, pow_succ']; ring
  have hlim_val : Filter.Tendsto (fun k ↦ (seq k : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (x0 : ℝ)
    simpa only [zero_mul] using hpow.congr fun k ↦ (hseq k).2.symm
  have hlim_u : Filter.Tendsto (fun k ↦ u (seq k)) Filter.atTop (𝓝 (u pt0)) :=
    (u.continuous.tendsto pt0).comp
      (tendsto_subtype_rng.mpr (by simpa only [coe_pt0] using hlim_val))
  rw [hu0] at hlim_u
  have hM_eq : u x0 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hlim_u.congr fun k ↦ (hseq k).1)
  linarith

private lemma eq_zero_of_opTMap_continuous (c : AdmissibleCoeffs) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hphi : ∀ x : Icc01, c.phi x = (x : ℝ))
    (hphi2 : ∀ x : Icc01, c.phi2 x = γ * (x : ℝ))
    {u : C(Icc01, ℝ)} (hu0 : u pt0 = 0) (hu1 : u pt1 = 0)
    (hueq : ∀ x, u x = opTMap c u x) : u = 0 := by
  have hle := le_zero_of_opTMap_continuous c hγ0 hγ1 hphi hphi2 hu0 hu1 hueq
  have hneg_eq : ∀ x, (-u) x = opTMap c (-u) x := fun x ↦ by
    simp only [ContinuousMap.neg_apply, hueq x, opTMap_def, Pi.neg_apply]
    ring
  have hge := le_zero_of_opTMap_continuous c hγ0 hγ1 hphi hphi2 (by simp [hu0]) (by simp [hu1])
    hneg_eq
  exact ContinuousMap.ext fun x ↦ le_antisymm (hle x) (by simpa using hge x)

/-! ### Sections 1 & 4.1: Paradise Fish equation (Eqs. (2) and (13)) -/

/-- Unshifted Paradise Fish admissible coefficients with `φ(x) = x`, `φ₁(x) = 1 - α + α x`,
`φ₂(x) = β x`, and `f = 0`, for `0 < α ≤ β < 1`. -/
noncomputable def paradiseFishWeightCoeffs (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    AdmissibleCoeffs where
  phi := H1Icc.ofContDiffOn (fun x ↦ x) (by fun_prop)
  phi1 := H1Icc.ofContDiffOn (fun x ↦ 1 - α + α * x) (by fun_prop)
  phi2 := H1Icc.ofContDiffOn (fun x ↦ β * x) (by fun_prop)
  f := 0
  phi_zero := rfl
  phi_one := rfl
  phi_nonneg := fun x ↦ x.2.1
  phi_le_one := fun x ↦ x.2.2
  phi1_one := by change 1 - α + α * (pt1 : ℝ) = 1; simp
  phi1_nonneg := fun x ↦ by
    change 0 ≤ 1 - α + α * (x : ℝ); have hα1 : α ≤ 1 := (hαβ.trans_lt hβ).le; nlinarith [x.2.1]
  phi1_le_one := fun x ↦ by change 1 - α + α * (x : ℝ) ≤ 1; nlinarith [x.2.2]
  phi2_zero := by change β * (pt0 : ℝ) = 0; simp
  phi2_nonneg := fun x ↦ mul_nonneg (hα.le.trans hαβ) x.2.1
  phi2_le_one := fun x ↦ by change β * (x : ℝ) ≤ 1; nlinarith [x.2.2, hα.le.trans hαβ]

@[simp] theorem paradiseFishWeightCoeffs_phi (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (x : Icc01) : (paradiseFishWeightCoeffs α β hα hαβ hβ).phi x = (x : ℝ) := rfl
@[simp] theorem paradiseFishWeightCoeffs_phi1 (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (x : Icc01) : (paradiseFishWeightCoeffs α β hα hαβ hβ).phi1 x = 1 - α + α * (x : ℝ) := rfl
@[simp] theorem paradiseFishWeightCoeffs_phi2 (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (x : Icc01) : (paradiseFishWeightCoeffs α β hα hαβ hβ).phi2 x = β * (x : ℝ) := rfl
@[simp] theorem paradiseFishWeightCoeffs_f (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    (paradiseFishWeightCoeffs α β hα hαβ hβ).f = 0 := rfl

/-- Pointwise evaluation formula for `opTMap` on `paradiseFishWeightCoeffs`. -/
theorem opTMap_paradiseFishWeightCoeffs_apply (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1) (v : Icc01 → ℝ) (x : Icc01) :
    opTMap (paradiseFishWeightCoeffs α β hα hαβ hβ) v x =
      (x : ℝ) * extendIcc v (1 - α + α * (x : ℝ)) +
        (1 - (x : ℝ)) * extendIcc v (β * (x : ℝ)) := by
  let c := paradiseFishWeightCoeffs α β hα hαβ hβ
  rw [opTMap_def, paradiseFishWeightCoeffs_phi]
  have h1 : extendIcc v (1 - α + α * (x : ℝ)) = v (c.phi1Val x) := by
    rw [← paradiseFishWeightCoeffs_phi1 α β hα hαβ hβ x]
    exact extendIcc_of_mem v ⟨c.phi1_nonneg x, c.phi1_le_one x⟩
  have h2 : extendIcc v (β * (x : ℝ)) = v (c.phi2Val x) := by
    rw [← paradiseFishWeightCoeffs_phi2 α β hα hαβ hβ x]
    exact extendIcc_of_mem v ⟨c.phi2_nonneg x, c.phi2_le_one x⟩
  rw [h1, h2]

/-- Boundary-shifted Paradise Fish admissible coefficients in `H_0^1[0, 1]` with `φ(x) = x`,
`φ₁(x) = 1 - α + α x`, `φ₂(x) = β x`, and `f(x) = (β - α)(1 - x)x`. -/
noncomputable def paradiseFishCoeffs (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    AdmissibleCoeffs :=
  let c0 := paradiseFishWeightCoeffs α β hα hαβ hβ
  { phi := c0.phi, phi1 := c0.phi1, phi2 := c0.phi2
    f := H01Icc.ofContDiffOn (fun x ↦ (β - α) * (1 - x) * x) (by fun_prop) (by ring) (by ring)
    phi_zero := c0.phi_zero, phi_one := c0.phi_one, phi_nonneg := c0.phi_nonneg
    phi_le_one := c0.phi_le_one, phi1_one := c0.phi1_one, phi1_nonneg := c0.phi1_nonneg
    phi1_le_one := c0.phi1_le_one, phi2_zero := c0.phi2_zero, phi2_nonneg := c0.phi2_nonneg
    phi2_le_one := c0.phi2_le_one }

@[simp] theorem paradiseFishCoeffs_phi (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    (paradiseFishCoeffs α β hα hαβ hβ).phi = (paradiseFishWeightCoeffs α β hα hαβ hβ).phi := rfl
@[simp] theorem paradiseFishCoeffs_phi1 (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    (paradiseFishCoeffs α β hα hαβ hβ).phi1 = (paradiseFishWeightCoeffs α β hα hαβ hβ).phi1 := rfl
@[simp] theorem paradiseFishCoeffs_phi2 (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    (paradiseFishCoeffs α β hα hαβ hβ).phi2 = (paradiseFishWeightCoeffs α β hα hαβ hβ).phi2 := rfl
@[simp] theorem paradiseFishCoeffs_f_apply (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (x : Icc01) :
    (paradiseFishCoeffs α β hα hαβ hβ).f x = (β - α) * (1 - (x : ℝ)) * (x : ℝ) := rfl

/-- Exact boundary-reduction identity: shifting `(0, 1)` boundary data of
`paradiseFishWeightCoeffs` via `u(x) = v(x) - x` yields `paradiseFishCoeffs`. -/
theorem paradiseFishCoeffs_eq_boundaryShiftCoeffs (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1) :
    paradiseFishCoeffs α β hα hαβ hβ =
      boundaryShiftCoeffs (paradiseFishWeightCoeffs α β hα hαβ hβ) 0 1 := by
  refine AdmissibleCoeffs.ext
    (boundaryShiftCoeffs_phi (paradiseFishWeightCoeffs α β hα hαβ hβ) 0 1).symm
    (boundaryShiftCoeffs_phi1 (paradiseFishWeightCoeffs α β hα hαβ hβ) 0 1).symm
    (boundaryShiftCoeffs_phi2 (paradiseFishWeightCoeffs α β hα hαβ hβ) 0 1).symm ?_
  rw [boundaryShiftCoeffs_f]
  refine H01Icc.ext fun x ↦ ?_
  simp only [boundaryShiftForcing_apply, paradiseFishWeightCoeffs_f, H01Icc.zero_apply, zero_add,
    opTMap_def, linearBoundaryH1_apply, AdmissibleCoeffs.coe_phi1Val,
    AdmissibleCoeffs.coe_phi2Val, paradiseFishWeightCoeffs_phi, paradiseFishWeightCoeffs_phi1,
    paradiseFishWeightCoeffs_phi2, paradiseFishCoeffs_f_apply]
  ring

/-- Equivalence between unshifted Paradise Fish boundary-value solutions (`v(0) = 0`, `v(1) = 1`,
`v = T v`) and homogeneous `H_0^1[0, 1]` solutions of `u = T u + (β - α)(1 - x)x` under the
shift `u(x) = v(x) - x`. -/
theorem paradiseFish_boundaryShift_sol_iff (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (v : H1Icc) :
    (v pt0 = 0 ∧ v pt1 = 1 ∧
      ∀ x, v x = opTMap (paradiseFishWeightCoeffs α β hα hαβ hβ) v x) ↔
    ∃ u : H01Icc, (∀ x, u x = v x - (x : ℝ)) ∧
      u = opT (paradiseFishCoeffs α β hα hαβ hβ) u +
        (paradiseFishCoeffs α β hα hαβ hβ).f := by
  have hshift := boundaryShift_sol_iff (paradiseFishWeightCoeffs α β hα hαβ hβ) 0 1 v
  have hf0 : ∀ x, opTMap (paradiseFishWeightCoeffs α β hα hαβ hβ) v x +
      (paradiseFishWeightCoeffs α β hα hαβ hβ).f x =
      opTMap (paradiseFishWeightCoeffs α β hα hαβ hβ) v x := fun x ↦ by
    rw [paradiseFishWeightCoeffs_f, H01Icc.zero_apply, add_zero]
  simp_rw [hf0] at hshift
  rw [hshift, ← paradiseFishCoeffs_eq_boundaryShiftCoeffs α β hα hαβ hβ]
  refine exists_congr fun u ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro huv x; rw [huv, H1Icc.add_apply, H01Icc.toH1_apply, linearBoundaryH1_apply]; ring
  · intro huv; refine H1Icc.ext fun x ↦ ?_
    rw [H1Icc.add_apply, H01Icc.toH1_apply, linearBoundaryH1_apply]; linarith [huv x]

/-- Exact Lipschitz norm `‖φ‖ = 1` for the Paradise Fish weight `φ(x) = x`. -/
theorem lipNorm_paradiseFishCoeffs_phi (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    lipNorm (paradiseFishCoeffs α β hα hαβ hβ).phi = 1 :=
  lipNorm_eq_of_affine _ (a := 1) (b := 0) (fun x ↦ by simp) zero_le_one

/-- Exact Lipschitz norm `‖φ₁‖ = α` for the Paradise Fish delay `φ₁(x) = 1 - α + α x`. -/
theorem lipNorm_paradiseFishCoeffs_phi1 (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    lipNorm (paradiseFishCoeffs α β hα hαβ hβ).phi1 = α :=
  lipNorm_eq_of_affine _ (a := α) (b := 1 - α) (fun x ↦ by simp; ring) hα.le

/-- Exact Lipschitz norm `‖φ₂‖ = β` for the Paradise Fish delay `φ₂(x) = β x`. -/
theorem lipNorm_paradiseFishCoeffs_phi2 (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    lipNorm (paradiseFishCoeffs α β hα hαβ hβ).phi2 = β :=
  lipNorm_eq_of_affine _ (a := β) (b := 0) (fun x ↦ by simp) (hα.le.trans hαβ)

/-- Exact contraction constant `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) = 2 * (α + β)` for
`paradiseFishCoeffs`. -/
theorem contractConst_paradiseFishCoeffs (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    contractConst (paradiseFishCoeffs α β hα hαβ hβ) = 2 * (α + β) := by
  rw [contractConst_def, lipNorm_paradiseFishCoeffs_phi, lipNorm_paradiseFishCoeffs_phi1,
    lipNorm_paradiseFishCoeffs_phi2]
  ring

/-- Exact contraction constant `2 * (α + β)` for `paradiseFishWeightCoeffs`. -/
theorem contractConst_paradiseFishWeightCoeffs (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1) :
    contractConst (paradiseFishWeightCoeffs α β hα hαβ hβ) = 2 * (α + β) := by
  rw [← contractConst_boundaryShiftCoeffs (paradiseFishWeightCoeffs α β hα hαβ hβ) 0 1,
    ← paradiseFishCoeffs_eq_boundaryShiftCoeffs, contractConst_paradiseFishCoeffs]

/-- Exact barrier decay factor `‖φ‖(‖φ₁‖ + ‖φ₂‖) = α + β` for `paradiseFishCoeffs`. -/
theorem barrierRate_paradiseFishCoeffs (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    barrierRate (paradiseFishCoeffs α β hα hαβ hβ) = α + β := by
  rw [barrierRate_def, lipNorm_paradiseFishCoeffs_phi, lipNorm_paradiseFishCoeffs_phi1,
    lipNorm_paradiseFishCoeffs_phi2, one_mul]

/-- Diagonal uniqueness for `α = β` in `C[0, 1]` across all `0 < α < 1`: any continuous function
`u` vanishing at `0` and `1` and satisfying `u = T u` vanishes identically. -/
theorem paradiseFish_eq_zero_of_eq (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {u : C(Icc01, ℝ)}
    (hu0 : u pt0 = 0) (hu1 : u pt1 = 0)
    (hueq : ∀ x, u x = opTMap (paradiseFishWeightCoeffs α α hα0 le_rfl hα1) u x) :
    u = 0 :=
  eq_zero_of_opTMap_continuous (paradiseFishWeightCoeffs α α hα0 le_rfl hα1) hα0.le hα1
    (paradiseFishWeightCoeffs_phi α α hα0 le_rfl hα1)
    (paradiseFishWeightCoeffs_phi2 α α hα0 le_rfl hα1) hu0 hu1 hueq

/-- Diagonal uniqueness for `α = β` in `C[0, 1]` across all `0 < α < 1`: any continuous function
`v` satisfying `v(0) = 0`, `v(1) = 1`, and `v = T v` is `v(x) = x`. -/
theorem paradiseFish_eq_linear_of_eq (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {v : C(Icc01, ℝ)}
    (hv0 : v pt0 = 0) (hv1 : v pt1 = 1)
    (hveq : ∀ x, v x = opTMap (paradiseFishWeightCoeffs α α hα0 le_rfl hα1) v x)
    (x : Icc01) : v x = (x : ℝ) := by
  let u : C(Icc01, ℝ) := ⟨fun y ↦ v y - (y : ℝ), v.continuous.sub continuous_subtype_val⟩
  have hu0 : u pt0 = 0 := by simp [u, hv0]
  have hu1 : u pt1 = 0 := by simp [u, hv1]
  have hueq : ∀ y, u y = opTMap (paradiseFishWeightCoeffs α α hα0 le_rfl hα1) u y := fun y ↦ by
    have hvy := hveq y
    rw [opTMap_def, paradiseFishWeightCoeffs_phi] at hvy
    rw [opTMap_def, paradiseFishWeightCoeffs_phi]
    change v y - (y : ℝ) =
      (y : ℝ) * (v ((paradiseFishWeightCoeffs α α hα0 le_rfl hα1).phi1Val y) -
        ((paradiseFishWeightCoeffs α α hα0 le_rfl hα1).phi1Val y : ℝ)) +
      (1 - (y : ℝ)) * (v ((paradiseFishWeightCoeffs α α hα0 le_rfl hα1).phi2Val y) -
        ((paradiseFishWeightCoeffs α α hα0 le_rfl hα1).phi2Val y : ℝ))
    rw [AdmissibleCoeffs.coe_phi1Val, AdmissibleCoeffs.coe_phi2Val,
      paradiseFishWeightCoeffs_phi1, paradiseFishWeightCoeffs_phi2, hvy]
    ring
  have hux := DFunLike.congr_fun (paradiseFish_eq_zero_of_eq α hα0 hα1 hu0 hu1 hueq) x
  simp only [u, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at hux
  linarith

/-- Strict contraction `contractConst < 1` for the Paradise Fish equation when `α + β < 1 / 2`. -/
theorem contractConst_paradiseFishCoeffs_lt_one (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1) (hsum : α + β < 1 / 2) :
    contractConst (paradiseFishCoeffs α β hα hαβ hβ) < 1 := by
  rw [contractConst_paradiseFishCoeffs]; linarith

/-- Existence and uniqueness of the boundary-value Paradise Fish solution `v ∈ H^1[0, 1]`
satisfying `v(0) = 0`, `v(1) = 1`, and `v = T v` under `α + β < 1 / 2`. -/
theorem paradiseFish_existsUnique_boundarySol (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1) (hsum : α + β < 1 / 2) :
    ∃! v : H1Icc, v pt0 = 0 ∧ v pt1 = 1 ∧
      ∀ x, v x = opTMap (paradiseFishWeightCoeffs α β hα hαβ hβ) v x := by
  have hc : contractConst (paradiseFishWeightCoeffs α β hα hαβ hβ) < 1 := by
    rw [contractConst_paradiseFishWeightCoeffs]; linarith
  simpa only [paradiseFishWeightCoeffs_f, H01Icc.zero_apply, add_zero] using
    existsUnique_boundarySol (paradiseFishWeightCoeffs α β hα hαβ hβ) hc 0 1

/-- Infinite differentiability (`C^m[0, 1]` for every `m : ℕ`) of the shifted Paradise Fish
solution under `α + β < 1 / 2`. -/
theorem paradiseFish_contDiffOn (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hsum : α + β < 1 / 2) :
    ∀ m : ℕ, ContDiffOn ℝ m (extendIcc (exactSol (paradiseFishCoeffs α β hα hαβ hβ)
      (contractConst_paradiseFishCoeffs_lt_one α β hα hαβ hβ hsum))) (Set.Icc 0 1) := by
  intro m
  let c := paradiseFishCoeffs α β hα hαβ hβ
  have hc := contractConst_paradiseFishCoeffs_lt_one α β hα hαβ hβ hsum
  have hphi_cd : ∀ k : ℕ, ContDiffOn ℝ k (extendIcc c.phi) (Set.Icc 0 1) := fun _ ↦
    contDiffOn_extendIcc_of_eq (g := fun x ↦ x) (by fun_prop) (by simp [c])
  have hphi1_cd : ∀ k : ℕ, ContDiffOn ℝ k (extendIcc c.phi1) (Set.Icc 0 1) := fun _ ↦
    contDiffOn_extendIcc_of_eq (g := fun x ↦ 1 - α + α * x) (by fun_prop) (by simp [c])
  have hphi2_cd : ∀ k : ℕ, ContDiffOn ℝ k (extendIcc c.phi2) (Set.Icc 0 1) := fun _ ↦
    contDiffOn_extendIcc_of_eq (g := fun x ↦ β * x) (by fun_prop) (by simp [c])
  have hf_cd : ∀ k : ℕ, ContDiffOn ℝ k (extendIcc c.f) (Set.Icc 0 1) := fun _ ↦
    contDiffOn_extendIcc_of_eq (g := fun x ↦ (β - α) * (1 - x) * x) (by fun_prop)
      (paradiseFishCoeffs_f_apply α β hα hαβ hβ)
  cases m with
  | zero =>
    exact (contDiffOn_exactSol_of_contDiffOn c hc (m := 1) le_rfl (hphi_cd 1) (hphi1_cd 1)
      (hphi2_cd 1) (hf_cd 1)).of_le (by norm_num)
  | succ m =>
    exact contDiffOn_exactSol_of_contDiffOn c hc (Nat.succ_pos m) (hphi_cd (m + 1))
      (hphi1_cd (m + 1)) (hphi2_cd (m + 1)) (hf_cd (m + 1))

/-- Convergence of piecewise-linear collocation approximations to the exact shifted Paradise Fish
solution in `H_0^1[0, 1]` when `α + β < 1 / 2`. -/
theorem paradiseFish_tendsto_collocSol (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hsum : α + β < 1 / 2) :
    Filter.Tendsto
      (fun n ↦ collocSol (paradiseFishCoeffs α β hα hαβ hβ)
        (contractConst_paradiseFishCoeffs_lt_one α β hα hαβ hβ hsum)
        (n + 1) (Nat.succ_pos n))
      Filter.atTop
      (𝓝 (exactSol (paradiseFishCoeffs α β hα hαβ hβ)
        (contractConst_paradiseFishCoeffs_lt_one α β hα hαβ hβ hsum))) :=
  tendsto_collocSol_H01_of_contDiffOn _ _ (paradiseFish_contDiffOn α β hα hαβ hβ hsum 1)

/-- Sharp `O(n^{-2} log n)` supremum-norm collocation error bound for the shifted Paradise Fish
equation under `α + β < 1 / 2`. -/
theorem paradiseFish_colloc_sup_bound (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hsum : α + β < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n),
      ‖(exactSol (paradiseFishCoeffs α β hα hαβ hβ)
          (contractConst_paradiseFishCoeffs_lt_one α β hα hαβ hβ hsum) -
        collocSol (paradiseFishCoeffs α β hα hαβ hβ)
          (contractConst_paradiseFishCoeffs_lt_one α β hα hαβ hβ hsum) n hn).toContinuousMap‖ ≤
        C * ((1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2) := by
  let c := paradiseFishCoeffs α β hα hαβ hβ
  have hc := contractConst_paradiseFishCoeffs_lt_one α β hα hαβ hβ hsum
  let u := exactSol c hc
  have hreg := paradiseFish_contDiffOn α β hα hαβ hβ hsum 2
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hreg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right M0 0
  have hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 (extendIcc u) x| ≤ M := fun x hx ↦ by
    have hweq := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hreg.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (Set.Ioo_subset_Icc_self hx)
    rw [← hweq, ← Real.norm_eq_abs]
    exact (hM0 x (Set.Ioo_subset_Icc_self hx)).trans (le_max_left M0 0)
  have hbr_pos : 0 < barrierRate c := by rw [barrierRate_paradiseFishCoeffs]; linarith
  have hbr_lt : barrierRate c < 1 := barrierRate_lt_one c hc
  let A : ℝ := 1 / 8 + 1 / (4 * (1 - barrierRate c))
  let B : ℝ := 1 / (-8 * Real.log (barrierRate c))
  have hA_pos : 0 < A := by
    have h1r : 0 < 1 - barrierRate c := sub_pos.mpr hbr_lt; positivity
  have hB_pos : 0 < B := by
    have hneg : 0 < -8 * Real.log (barrierRate c) := by linarith [Real.log_neg hbr_pos hbr_lt]
    positivity
  refine ⟨M * max A B, mul_nonneg hM_nn (le_max_of_le_left hA_pos.le), fun n hn ↦ ?_⟩
  have hsup := norm_exactSol_sub_collocSol_continuousMap_le_sq_log c hc hbr_pos n hn hreg hbdd
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h1 : A + Real.log (n : ℝ) / (-8 * Real.log (barrierRate c)) ≤
      max A B * (1 + Real.log (n : ℝ)) := by
    have hB_eq : Real.log (n : ℝ) / (-8 * Real.log (barrierRate c)) = B * Real.log (n : ℝ) := by
      dsimp only [B]; ring
    have hAB : A + B * Real.log (n : ℝ) ≤ max A B * 1 + max A B * Real.log (n : ℝ) :=
      add_le_add ((le_max_left A B).trans_eq (mul_one _).symm)
        (mul_le_mul_of_nonneg_right (le_max_right A B) hlogn_nn)
    linarith
  calc ‖(u - collocSol c hc n hn).toContinuousMap‖
      ≤ (M / (n : ℝ) ^ 2) * (A + Real.log (n : ℝ) / (-8 * Real.log (barrierRate c))) := hsup
    _ ≤ (M / (n : ℝ) ^ 2) * (max A B * (1 + Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hM_nn (sq_nonneg _))
    _ = M * max A B * ((1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2) := by ring

/-! ### Section 4.2: Smooth exact problem (Eq. (14)) -/

/-- Smooth exact solution `u(x) = sin(π x) ∈ H_0^1[0, 1]`. -/
noncomputable def exactSmoothSol : H01Icc :=
  H01Icc.ofContDiffOn (fun x ↦ Real.sin (Real.pi * x)) (by fun_prop) (by simp) (by simp)

@[simp]
theorem exactSmoothSol_apply (x : Icc01) : exactSmoothSol x = Real.sin (Real.pi * (x : ℝ)) := rfl

/-- Infinite smoothness `ContDiffOn ℝ ⊤ (extendIcc exactSmoothSol) (Set.Icc 0 1)`. -/
theorem exactSmoothSol_contDiffOn :
    ContDiffOn ℝ ⊤ (extendIcc exactSmoothSol) (Set.Icc 0 1) :=
  contDiffOn_extendIcc_of_eq
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn exactSmoothSol_apply

/-- Admissible coefficients for `0 < α < 1 / 3` with `φ(x) = x^2`,
`φ₁(x) = 1 - (α / 2)(1 - x)`, `φ₂(x) = 1 - exp(-(α / 2) x)`, and
`f = exactSmoothSol - T(exactSmoothSol)`. -/
noncomputable def exactSmoothCoeffs (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) : AdmissibleCoeffs :=
  let p0 : H1Icc := H1Icc.ofContDiffOn (fun x ↦ x ^ 2) (by fun_prop)
  let p1 : H1Icc := H1Icc.ofContDiffOn (fun x ↦ 1 - (α / 2) * (1 - x)) (by fun_prop)
  let p2 : H1Icc := H1Icc.ofContDiffOn (fun x ↦ 1 - Real.exp (-(α / 2) * x)) (by fun_prop)
  have hp0_nn : ∀ x : Icc01, 0 ≤ p0 x := fun x ↦ by change 0 ≤ (x : ℝ) ^ 2; exact sq_nonneg _
  have hp0_le : ∀ x : Icc01, p0 x ≤ 1 := fun x ↦ by
    change (x : ℝ) ^ 2 ≤ 1; nlinarith [x.2.1, x.2.2]
  have hp1_nn : ∀ x : Icc01, 0 ≤ p1 x := fun x ↦ by
    change 0 ≤ 1 - (α / 2) * (1 - (x : ℝ)); nlinarith [x.2.1, x.2.2]
  have hp1_le : ∀ x : Icc01, p1 x ≤ 1 := fun x ↦ by
    change 1 - (α / 2) * (1 - (x : ℝ)) ≤ 1; nlinarith [x.2.2]
  have hp2_nn : ∀ x : Icc01, 0 ≤ p2 x := fun x ↦ by
    change 0 ≤ 1 - Real.exp (-(α / 2) * (x : ℝ))
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [x.2.1] : -(α / 2) * (x : ℝ) ≤ 0)]
  have hp2_le : ∀ x : Icc01, p2 x ≤ 1 := fun x ↦ by
    change 1 - Real.exp (-(α / 2) * (x : ℝ)) ≤ 1; linarith [Real.exp_pos (-(α / 2) * (x : ℝ))]
  let c0 : AdmissibleCoeffs :=
    { phi := p0, phi1 := p1, phi2 := p2, f := 0, phi_zero := by simp [p0, coe_pt0]
      phi_one := by simp [p0, coe_pt1], phi_nonneg := hp0_nn, phi_le_one := hp0_le
      phi1_one := by simp [p1, coe_pt1], phi1_nonneg := hp1_nn, phi1_le_one := hp1_le
      phi2_zero := by simp [p2, coe_pt0], phi2_nonneg := hp2_nn, phi2_le_one := hp2_le }
  { phi := p0, phi1 := p1, phi2 := p2, f := exactSmoothSol - opT c0 exactSmoothSol
    phi_zero := c0.phi_zero, phi_one := c0.phi_one, phi_nonneg := c0.phi_nonneg
    phi_le_one := c0.phi_le_one, phi1_one := c0.phi1_one, phi1_nonneg := c0.phi1_nonneg
    phi1_le_one := c0.phi1_le_one, phi2_zero := c0.phi2_zero, phi2_nonneg := c0.phi2_nonneg
    phi2_le_one := c0.phi2_le_one }

@[simp] theorem exactSmoothCoeffs_phi (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) (x : Icc01) :
    (exactSmoothCoeffs α hα0 hα1).phi x = (x : ℝ) ^ 2 := rfl
@[simp] theorem exactSmoothCoeffs_phi1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) (x : Icc01) :
    (exactSmoothCoeffs α hα0 hα1).phi1 x = 1 - (α / 2) * (1 - (x : ℝ)) := rfl
@[simp] theorem exactSmoothCoeffs_phi2 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) (x : Icc01) :
    (exactSmoothCoeffs α hα0 hα1).phi2 x = 1 - Real.exp (-(α / 2) * (x : ℝ)) := rfl
@[simp] theorem exactSmoothCoeffs_f_apply (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) (x : Icc01) :
    (exactSmoothCoeffs α hα0 hα1).f x =
      exactSmoothSol x - opT (exactSmoothCoeffs α hα0 hα1) exactSmoothSol x := rfl

/-- Exact Lipschitz norm `‖φ‖ = 2` for `φ(x) = x^2`. -/
theorem lipNorm_exactSmoothCoeffs_phi (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    lipNorm (exactSmoothCoeffs α hα0 hα1).phi = 2 := by
  refine lipNorm_eq_of_hasDerivAt (g := fun x ↦ x ^ 2) (g' := fun x ↦ 2 * x) (by fun_prop)
    (exactSmoothCoeffs_phi α hα0 hα1) (fun x _ ↦ ?_) (fun x hx ↦ ?_)
    (Set.right_mem_Icc.mpr zero_le_one) (by norm_num)
  · rw [show (fun t : ℝ ↦ t ^ 2) = fun t ↦ t * t by ext t; ring]
    exact ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv (by ring)
  · rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]

/-- Exact Lipschitz norm `‖φ₁‖ = α / 2` for `φ₁(x) = 1 - (α / 2)(1 - x)`. -/
theorem lipNorm_exactSmoothCoeffs_phi1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    lipNorm (exactSmoothCoeffs α hα0 hα1).phi1 = α / 2 := by
  refine lipNorm_eq_of_hasDerivAt (g := fun x ↦ 1 - (α / 2) * (1 - x))
    (g' := fun _ ↦ α / 2) (by fun_prop) (exactSmoothCoeffs_phi1 α hα0 hα1)
    (fun x _ ↦ ?_) (fun _ _ ↦ le_of_eq (abs_of_pos (half_pos hα0)))
    (Set.left_mem_Icc.mpr zero_le_one) (abs_of_pos (half_pos hα0))
  exact ((hasDerivAt_const x 1).sub
    (((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).const_mul _)).congr_deriv (by ring)

/-- Exact Lipschitz norm `‖φ₂‖ = α / 2` for `φ₂(x) = 1 - exp(-(α / 2) x)`. -/
theorem lipNorm_exactSmoothCoeffs_phi2 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    lipNorm (exactSmoothCoeffs α hα0 hα1).phi2 = α / 2 := by
  refine lipNorm_eq_of_hasDerivAt (g := fun x ↦ 1 - Real.exp (-(α / 2) * x))
    (g' := fun x ↦ (α / 2) * Real.exp (-(α / 2) * x)) (by fun_prop)
    (exactSmoothCoeffs_phi2 α hα0 hα1) (fun x _ ↦ ?_) (fun x hx ↦ ?_)
    (Set.left_mem_Icc.mpr zero_le_one) (by simp [abs_of_pos (half_pos hα0)])
  · have harg : HasDerivAt (fun t : ℝ ↦ -(α / 2) * t) (-(α / 2)) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-(α / 2))
    exact ((hasDerivAt_const x 1).sub ((Real.hasDerivAt_exp _).comp x harg)).congr_deriv (by ring)
  · rw [abs_of_nonneg (mul_nonneg (half_pos hα0).le (Real.exp_pos _).le)]
    have hexp : Real.exp (-(α / 2) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    nlinarith [half_pos hα0]

/-- Exact contraction constant `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) = 3 * α` for `exactSmoothCoeffs`. -/
theorem contractConst_exactSmoothCoeffs (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    contractConst (exactSmoothCoeffs α hα0 hα1) = 3 * α := by
  rw [contractConst_def, lipNorm_exactSmoothCoeffs_phi, lipNorm_exactSmoothCoeffs_phi1,
    lipNorm_exactSmoothCoeffs_phi2]
  ring

/-- Strict contraction verification `contractConst (exactSmoothCoeffs α hα0 hα1) < 1` for
`0 < α < 1 / 3`. -/
theorem contractConst_exactSmoothCoeffs_lt_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    contractConst (exactSmoothCoeffs α hα0 hα1) < 1 := by
  rw [contractConst_exactSmoothCoeffs]; linarith

/-- Exact barrier decay factor `‖φ‖(‖φ₁‖ + ‖φ₂‖) = 2 * α` for `exactSmoothCoeffs`. -/
theorem barrierRate_exactSmoothCoeffs (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    barrierRate (exactSmoothCoeffs α hα0 hα1) = 2 * α := by
  rw [barrierRate_def, lipNorm_exactSmoothCoeffs_phi, lipNorm_exactSmoothCoeffs_phi1,
    lipNorm_exactSmoothCoeffs_phi2]
  ring

/-- Exact solution identity `exactSol (exactSmoothCoeffs α hα0 hα1) _ = exactSmoothSol`. -/
theorem exactSol_exactSmoothCoeffs (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    exactSol (exactSmoothCoeffs α hα0 hα1) (contractConst_exactSmoothCoeffs_lt_one α hα0 hα1) =
      exactSmoothSol := by
  refine (exactSol_unique _ _ ?_).symm
  refine H01Icc.ext fun x ↦ ?_
  rw [H01Icc.add_apply, exactSmoothCoeffs_f_apply]
  ring

private lemma iteratedDerivWithin_exactSmoothSol_eq (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (extendIcc exactSmoothSol) (Set.Icc 0 1) x =
      Real.pi ^ k * iteratedDeriv k Real.sin (Real.pi * x) := by
  have hEq : Set.EqOn (extendIcc exactSmoothSol) (fun t ↦ Real.sin (Real.pi * t)) (Set.Icc 0 1) :=
    fun t ht ↦ by rw [extendIcc_of_mem _ ht, exactSmoothSol_apply]
  rw [iteratedDerivWithin_congr hEq hx,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (by fun_prop : ContDiffAt ℝ k (fun t ↦ Real.sin (Real.pi * t)) x) hx,
    iteratedDeriv_comp_const_mul Real.contDiff_sin Real.pi]

/-- Vanishing of the second derivative of `exactSmoothSol` at the left endpoint `0`. -/
theorem exactSmoothSol_iteratedDerivWithin_two_zero :
    iteratedDerivWithin 2 (extendIcc exactSmoothSol) (Set.Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_exactSmoothSol_eq 2 (Set.left_mem_Icc.mpr zero_le_one),
    show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_sin 1]
  simp

/-- Vanishing of the second derivative of `exactSmoothSol` at the right endpoint `1`. -/
theorem exactSmoothSol_iteratedDerivWithin_two_one :
    iteratedDerivWithin 2 (extendIcc exactSmoothSol) (Set.Icc 0 1) 1 = 0 := by
  rw [iteratedDerivWithin_exactSmoothSol_eq 2 (Set.right_mem_Icc.mpr zero_le_one),
    show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_sin 1]
  simp

/-- Uniform third-derivative bound `|(sin (π x))'''| ≤ π ^ 3` on `(0, 1)`. -/
theorem exactSmoothSol_abs_iteratedDeriv_three_le :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 3 (extendIcc exactSmoothSol) x| ≤ Real.pi ^ 3 := by
  intro x hx
  have hweq : iteratedDerivWithin 3 (extendIcc exactSmoothSol) (Set.Icc 0 1) x =
      iteratedDeriv 3 (extendIcc exactSmoothSol) x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((exactSmoothSol_contDiffOn.of_le (by norm_num)).contDiffAt (Icc_mem_nhds hx.1 hx.2))
      (Set.Ioo_subset_Icc_self hx)
  rw [← hweq, iteratedDerivWithin_exactSmoothSol_eq 3 (Set.Ioo_subset_Icc_self hx),
    show (3 : ℕ) = 2 * 1 + 1 from rfl, Real.iteratedDeriv_odd_sin 1]
  simp only [pow_one, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, neg_mul, one_mul, abs_mul,
    abs_neg, abs_pow, abs_of_pos Real.pi_pos]
  exact mul_le_of_le_one_right (pow_nonneg Real.pi_pos.le 3) (Real.abs_cos_le_one _)

/-- True quadratic `O(n^{-2})` supremum-norm collocation error bound for `exactSmoothCoeffs`:
`‖u - u_h‖_∞ ≤ (π^3 / (2 * (1 - 2 * α))) * n^{-2}` for all `n ≥ 1`. -/
theorem exactSmooth_colloc_sup_bound (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (n : ℕ) (hn : 0 < n) :
    ‖(exactSol (exactSmoothCoeffs α hα0 hα1) (contractConst_exactSmoothCoeffs_lt_one α hα0 hα1) -
        collocSol (exactSmoothCoeffs α hα0 hα1) (contractConst_exactSmoothCoeffs_lt_one α hα0 hα1)
          n hn).toContinuousMap‖ ≤
      (Real.pi ^ 3 / (2 * (1 - 2 * α))) * (1 / (n : ℝ)) ^ 2 := by
  let c := exactSmoothCoeffs α hα0 hα1
  have hc := contractConst_exactSmoothCoeffs_lt_one α hα0 hα1
  have hex : exactSol c hc = exactSmoothSol := exactSol_exactSmoothCoeffs α hα0 hα1
  have hreg : ContDiffOn ℝ 3 (extendIcc (exactSol c hc)) (Set.Icc 0 1) := by
    rw [hex]; exact exactSmoothSol_contDiffOn.of_le (by norm_num)
  have h0 : iteratedDerivWithin 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1) 0 = 0 := by
    rw [hex]; exact exactSmoothSol_iteratedDerivWithin_two_zero
  have h1 : iteratedDerivWithin 2 (extendIcc (exactSol c hc)) (Set.Icc 0 1) 1 = 0 := by
    rw [hex]; exact exactSmoothSol_iteratedDerivWithin_two_one
  have hbdd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 3 (extendIcc (exactSol c hc)) x| ≤
      Real.pi ^ 3 := fun x hx ↦ by
    rw [hex]; exact exactSmoothSol_abs_iteratedDeriv_three_le x hx
  have hbound := norm_exactSol_sub_collocSol_continuousMap_le_sq_of_contDiffOn_three c hc n hn
    hreg h0 h1 hbdd
  rwa [barrierRate_exactSmoothCoeffs α hα0 hα1] at hbound

/-! ### Section 4.3: Nonsmooth exact problem (Eq. (15)) -/

/-- Homogeneous weight and delay coefficients for `0 < α < 1 / 2`: `φ(x) = x`,
`φ₁(x) = 1 - (α / 2)(1 - x)`, `φ₂(x) = (α / 2) x`, and `f = 0`. -/
noncomputable def nonsmoothWeightCoeffs (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    AdmissibleCoeffs where
  phi := H1Icc.ofContDiffOn (fun x ↦ x) (by fun_prop)
  phi1 := H1Icc.ofContDiffOn (fun x ↦ 1 - (α / 2) * (1 - x)) (by fun_prop)
  phi2 := H1Icc.ofContDiffOn (fun x ↦ (α / 2) * x) (by fun_prop)
  f := 0
  phi_zero := rfl
  phi_one := rfl
  phi_nonneg := fun x ↦ x.2.1
  phi_le_one := fun x ↦ x.2.2
  phi1_one := by change 1 - (α / 2) * (1 - (pt1 : ℝ)) = 1; simp
  phi1_nonneg := fun x ↦ by change 0 ≤ 1 - (α / 2) * (1 - (x : ℝ)); nlinarith [x.2.1, x.2.2]
  phi1_le_one := fun x ↦ by change 1 - (α / 2) * (1 - (x : ℝ)) ≤ 1; nlinarith [x.2.2]
  phi2_zero := by change (α / 2) * (pt0 : ℝ) = 0; simp
  phi2_nonneg := fun x ↦ mul_nonneg (half_pos hα0).le x.2.1
  phi2_le_one := fun x ↦ by change (α / 2) * (x : ℝ) ≤ 1; nlinarith [x.2.2]

@[simp] theorem nonsmoothWeightCoeffs_phi (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (x : Icc01) :
    (nonsmoothWeightCoeffs α hα0 hα1).phi x = (x : ℝ) := rfl
@[simp] theorem nonsmoothWeightCoeffs_phi1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (x : Icc01) :
    (nonsmoothWeightCoeffs α hα0 hα1).phi1 x = 1 - (α / 2) * (1 - (x : ℝ)) := rfl
@[simp] theorem nonsmoothWeightCoeffs_phi2 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (x : Icc01) :
    (nonsmoothWeightCoeffs α hα0 hα1).phi2 x = (α / 2) * (x : ℝ) := rfl
@[simp] theorem nonsmoothWeightCoeffs_f (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (nonsmoothWeightCoeffs α hα0 hα1).f = 0 := rfl

/-- Exact contraction constant `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) = 2 * α` for `nonsmoothWeightCoeffs`. -/
theorem contractConst_nonsmoothWeightCoeffs (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    contractConst (nonsmoothWeightCoeffs α hα0 hα1) = 2 * α := by
  have hphi : lipNorm (nonsmoothWeightCoeffs α hα0 hα1).phi = 1 :=
    lipNorm_eq_of_affine _ (a := 1) (b := 0) (fun x ↦ by simp) zero_le_one
  have hphi1 : lipNorm (nonsmoothWeightCoeffs α hα0 hα1).phi1 = α / 2 :=
    lipNorm_eq_of_affine _ (a := α / 2) (b := 1 - α / 2) (fun x ↦ by simp; ring) (half_pos hα0).le
  have hphi2 : lipNorm (nonsmoothWeightCoeffs α hα0 hα1).phi2 = α / 2 :=
    lipNorm_eq_of_affine _ (a := α / 2) (b := 0) (fun x ↦ by simp) (half_pos hα0).le
  rw [contractConst_def, hphi, hphi1, hphi2]; ring

/-- Strict contraction `contractConst (nonsmoothWeightCoeffs α hα0 hα1) < 1` for
`0 < α < 1 / 2`. -/
theorem contractConst_nonsmoothWeightCoeffs_lt_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    contractConst (nonsmoothWeightCoeffs α hα0 hα1) < 1 := by
  rw [contractConst_nonsmoothWeightCoeffs]; linarith

/-- Nonsmooth `1 / 2`-Hölder cusp solution `u(x) = √(1 / 2 - |x - 1 / 2|)` on `[0, 1]`. -/
noncomputable def nonsmoothSol (x : Icc01) : ℝ :=
  Real.sqrt (1 / 2 - |(x : ℝ) - 1 / 2|)

/-- Definitional formula for `nonsmoothSol`. -/
theorem nonsmoothSol_def (x : Icc01) :
    nonsmoothSol x = Real.sqrt (1 / 2 - |(x : ℝ) - 1 / 2|) := rfl

/-- Minimum-distance identity `nonsmoothSol x = √(min x (1 - x))` on `[0, 1]`. -/
theorem nonsmoothSol_eq_sqrt_min (x : Icc01) :
    nonsmoothSol x = Real.sqrt (min (x : ℝ) (1 - (x : ℝ))) := by
  rw [nonsmoothSol_def]
  rcases le_total (x : ℝ) (1 / 2) with hle | hge
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left (by linarith)]; ring_nf
  · rw [abs_of_nonneg (sub_nonneg.mpr hge), min_eq_right (by linarith)]; ring_nf

private lemma nonsmoothSol_radicand_nonneg (x : Icc01) :
    0 ≤ 1 / 2 - |(x : ℝ) - 1 / 2| := by
  rw [sub_nonneg, abs_le]; exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩

@[simp]
theorem nonsmoothSol_pt0 : nonsmoothSol pt0 = 0 := by
  rw [nonsmoothSol_eq_sqrt_min, coe_pt0]; norm_num

@[simp]
theorem nonsmoothSol_pt1 : nonsmoothSol pt1 = 0 := by
  rw [nonsmoothSol_eq_sqrt_min, coe_pt1]; norm_num

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  rw [← Real.sqrt_sq (abs_nonneg (Real.sqrt a - Real.sqrt b))]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs]
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hprod : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := (Real.sqrt_mul ha b).symm
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    have ha_le : a ≤ Real.sqrt (a * b) := by
      simpa [Real.sqrt_sq ha] using Real.sqrt_le_sqrt (by nlinarith : a ^ 2 ≤ a * b)
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), hsqa, hsqb, hprod]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hb_le : b ≤ Real.sqrt (a * b) := by
      simpa [Real.sqrt_sq hb] using Real.sqrt_le_sqrt (by nlinarith : b ^ 2 ≤ a * b)
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), hsqa, hsqb, hprod]

/-- Global `1 / 2`-Hölder continuity of `nonsmoothSol` with constant `1` on `[0, 1]`. -/
theorem holderWith_nonsmoothSol : HolderWith 1 (1 / 2 : ℝ≥0) nonsmoothSol := by
  intro x y
  have hdist : dist (nonsmoothSol x) (nonsmoothSol y) ≤ dist x y ^ (1 / 2 : ℝ) := by
    rw [Real.dist_eq, nonsmoothSol_def, nonsmoothSol_def]
    have h1 :=
      abs_sqrt_sub_sqrt_le (nonsmoothSol_radicand_nonneg x) (nonsmoothSol_radicand_nonneg y)
    have h2 : |(1 / 2 - |(x : ℝ) - 1 / 2|) - (1 / 2 - |(y : ℝ) - 1 / 2|)| ≤ dist x y := by
      rw [show (1 / 2 - |(x : ℝ) - 1 / 2|) - (1 / 2 - |(y : ℝ) - 1 / 2|) =
        |(y : ℝ) - 1 / 2| - |(x : ℝ) - 1 / 2| by ring, Subtype.dist_eq, Real.dist_eq]
      calc abs (|(y : ℝ) - 1 / 2| - |(x : ℝ) - 1 / 2|)
          ≤ |((y : ℝ) - 1 / 2) - ((x : ℝ) - 1 / 2)| := abs_abs_sub_abs_le _ _
        _ = |(x : ℝ) - (y : ℝ)| := by rw [abs_sub_comm]; ring_nf
    calc |Real.sqrt (1 / 2 - |(x : ℝ) - 1 / 2|) - Real.sqrt (1 / 2 - |(y : ℝ) - 1 / 2|)|
        ≤ Real.sqrt (dist x y) := h1.trans (Real.sqrt_le_sqrt h2)
      _ = dist x y ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, one_div]
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
    show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hdist

/-- Continuity of `nonsmoothSol` on `[0, 1]`. -/
theorem continuous_nonsmoothSol : Continuous nonsmoothSol :=
  holderWith_nonsmoothSol.continuous (by norm_num)

/-- Bundled continuous map representation of `nonsmoothSol` in `C(Icc01, ℝ)`. -/
noncomputable def nonsmoothSolMap : C(Icc01, ℝ) :=
  ⟨nonsmoothSol, continuous_nonsmoothSol⟩

@[simp]
theorem nonsmoothSolMap_apply (x : Icc01) : nonsmoothSolMap x = nonsmoothSol x := rfl

/-- `nonsmoothSol` is not Lipschitz continuous on `[0, 1]`, so `nonsmoothSol ∉ H_0^1[0, 1]`. -/
theorem not_lipschitz_nonsmoothSol : ¬ ∃ K : ℝ≥0, LipschitzWith K nonsmoothSol := by
  rintro ⟨K, hK⟩
  let t : ℝ := min (1 / 2) (1 / (4 * ((K : ℝ) + 1) ^ 2))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  let x : Icc01 := ⟨t, ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  have hsol_x : nonsmoothSol x = Real.sqrt t := by
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    rw [nonsmoothSol_eq_sqrt_min, min_eq_left (by change t ≤ 1 - t; linarith)]
  have hlip := hK.dist_le_mul x pt0
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, coe_pt0, sub_zero, abs_of_pos ht_pos,
    hsol_x, nonsmoothSol_pt0, sub_zero, abs_of_nonneg (Real.sqrt_nonneg t)] at hlip
  have hsqt_le : Real.sqrt t ≤ 1 / (2 * ((K : ℝ) + 1)) := by
    rw [show 1 / (2 * ((K : ℝ) + 1)) = Real.sqrt (1 / (4 * ((K : ℝ) + 1) ^ 2)) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        show 4 * ((K : ℝ) + 1) ^ 2 = (2 * ((K : ℝ) + 1)) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hK_mul : (K : ℝ) * Real.sqrt t < 1 / 2 := by
    have hK_lt : (K : ℝ) / (2 * ((K : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    calc (K : ℝ) * Real.sqrt t ≤ (K : ℝ) * (1 / (2 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsqt_le K.coe_nonneg
      _ = (K : ℝ) / (2 * ((K : ℝ) + 1)) := by ring
      _ < 1 / 2 := hK_lt
  have h1_le : 1 ≤ (K : ℝ) * Real.sqrt t := by
    have hmul : 1 * Real.sqrt t ≤ ((K : ℝ) * Real.sqrt t) * Real.sqrt t := by
      calc 1 * Real.sqrt t = Real.sqrt t := one_mul _
        _ ≤ (K : ℝ) * t := hlip
        _ = ((K : ℝ) * Real.sqrt t) * Real.sqrt t := by
            rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr ht_pos)
  linarith

/-- Engineered continuous forcing `f(x) = u(x) - T u(x)` making `nonsmoothSol` an exact
solution. -/
noncomputable def nonsmoothForcing (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (x : Icc01) : ℝ :=
  nonsmoothSol x - opTMap (nonsmoothWeightCoeffs α hα0 hα1) nonsmoothSol x

/-- Definitional formula for `nonsmoothForcing`. -/
theorem nonsmoothForcing_def (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (x : Icc01) :
    nonsmoothForcing α hα0 hα1 x =
      nonsmoothSol x - opTMap (nonsmoothWeightCoeffs α hα0 hα1) nonsmoothSol x := rfl

/-- Continuity of `nonsmoothForcing` on `[0, 1]`. -/
theorem continuous_nonsmoothForcing (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Continuous (nonsmoothForcing α hα0 hα1) := by
  let c := nonsmoothWeightCoeffs α hα0 hα1
  have h1 : Continuous (fun x : Icc01 ↦ c.phi x * nonsmoothSol (c.phi1Val x)) :=
    c.phi.continuous.mul
      (continuous_nonsmoothSol.comp
        (c.phi1.continuous.subtype_mk fun x ↦ ⟨c.phi1_nonneg x, c.phi1_le_one x⟩))
  have h2 : Continuous (fun x : Icc01 ↦ (1 - c.phi x) * nonsmoothSol (c.phi2Val x)) :=
    (continuous_const.sub c.phi.continuous).mul
      (continuous_nonsmoothSol.comp
        (c.phi2.continuous.subtype_mk fun x ↦ ⟨c.phi2_nonneg x, c.phi2_le_one x⟩))
  exact continuous_nonsmoothSol.sub (h1.add h2)

@[simp]
theorem nonsmoothForcing_pt0 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    nonsmoothForcing α hα0 hα1 pt0 = 0 := by
  rw [nonsmoothForcing_def, opTMap_def, (nonsmoothWeightCoeffs α hα0 hα1).phi_zero,
    (nonsmoothWeightCoeffs α hα0 hα1).phi2Val_pt0, nonsmoothSol_pt0]
  ring

@[simp]
theorem nonsmoothForcing_pt1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    nonsmoothForcing α hα0 hα1 pt1 = 0 := by
  rw [nonsmoothForcing_def, opTMap_def, (nonsmoothWeightCoeffs α hα0 hα1).phi_one,
    (nonsmoothWeightCoeffs α hα0 hα1).phi1Val_pt1, nonsmoothSol_pt1]
  ring

/-- `nonsmoothSol` satisfies the inhomogeneous equation `u = T u + nonsmoothForcing`. -/
theorem nonsmoothSol_eq_opTMap_add_forcing (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (x : Icc01) :
    nonsmoothSol x = opTMap (nonsmoothWeightCoeffs α hα0 hα1) nonsmoothSol x +
      nonsmoothForcing α hα0 hα1 x := by
  rw [nonsmoothForcing_def]; ring

/-- Maximum-principle uniqueness in `C_0[0, 1]`: `nonsmoothSol` is the unique continuous function
vanishing at `0` and `1` and satisfying `v = T v + nonsmoothForcing`. -/
theorem nonsmoothSol_unique_continuous (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {v : C(Icc01, ℝ)} (hv0 : v pt0 = 0) (hv1 : v pt1 = 0)
    (hveq : ∀ x, v x = opTMap (nonsmoothWeightCoeffs α hα0 hα1) v x +
      nonsmoothForcing α hα0 hα1 x)
    (x : Icc01) : v x = nonsmoothSol x := by
  let c := nonsmoothWeightCoeffs α hα0 hα1
  let w : C(Icc01, ℝ) := v - nonsmoothSolMap
  have hw0 : w pt0 = 0 := by simp [w, hv0]
  have hw1 : w pt1 = 0 := by simp [w, hv1]
  have hweq : ∀ y, w y = opTMap c w y := fun y ↦ by
    have hvy := hveq y
    have hsy := nonsmoothSol_eq_opTMap_add_forcing α hα0 hα1 y
    simp only [w, ContinuousMap.sub_apply, nonsmoothSolMap_apply, opTMap_def] at hvy hsy ⊢
    linarith
  have hwzero := eq_zero_of_opTMap_continuous c (half_pos hα0).le (by linarith)
    (nonsmoothWeightCoeffs_phi α hα0 hα1) (nonsmoothWeightCoeffs_phi2 α hα0 hα1) hw0 hw1 hweq
  have hwx := DFunLike.congr_fun hwzero x
  simp only [w, ContinuousMap.sub_apply, nonsmoothSolMap_apply, ContinuousMap.zero_apply] at hwx
  linarith

/-- `O(n^{-1/2})` `P₁` nodal interpolation error bound for `nonsmoothSol` in `C([0, 1], ℝ)`. -/
theorem nonsmooth_interp_error_le (n : ℕ) (hn : 0 < n) :
    ‖nonsmoothSolMap - FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn nonsmoothSolMap‖ ≤
      (1 : ℝ) / Real.sqrt n := by
  have hmod := FiniteElement.norm_sub_p1InterpCLM_le_uniformModulus 0 1 zero_lt_one n hn
    nonsmoothSolMap
  refine hmod.trans ?_
  rw [sub_zero, FiniteElement.uniformModulus_def]
  have hne : {r : ℝ | ∃ x y : Icc01, |(x : ℝ) - (y : ℝ)| ≤ 1 / (n : ℝ) ∧
      r = |nonsmoothSolMap x - nonsmoothSolMap y|}.Nonempty :=
    ⟨0, pt0, pt0, by simp⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, y, hxy, rfl⟩
  have hdist := holderWith_nonsmoothSol.dist_le x y
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hdist
  have hsqrt_le : Real.sqrt |(x : ℝ) - (y : ℝ)| ≤ 1 / Real.sqrt n := by
    calc Real.sqrt |(x : ℝ) - (y : ℝ)| ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hxy
      _ = 1 / Real.sqrt n := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact hdist.trans hsqrt_le

private lemma sum_H01Icc_apply {ι : Type*} (s : Finset ι) (f : ι → H01Icc) (x : Icc01) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, H01Icc.add_apply, ih]

/-- Piecewise-linear nodal interpolant of `nonsmoothForcing` in `H_0^1[0, 1]`. -/
noncomputable def nonsmoothProjForcing (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (n : ℕ) (hn : 0 < n) : H01Icc :=
  ∑ i : Fin (n + 1),
    if h : 0 < i.val ∧ i.val < n then
      nonsmoothForcing α hα0 hα1 (p1Node01 n hn i) • p1Hat01Fun n hn i h.1 h.2
    else 0

/-- Underlying `C([0, 1], ℝ)` formula identifying `nonsmoothProjForcing` with
`FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn ⟨nonsmoothForcing α hα0 hα1, ...⟩`. -/
theorem nonsmoothProjForcing_toContinuousMap (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (n : ℕ) (hn : 0 < n) :
    (nonsmoothProjForcing α hα0 hα1 n hn).toContinuousMap =
      FiniteElement.p1InterpCLM 0 1 zero_lt_one n hn
        ⟨nonsmoothForcing α hα0 hα1, continuous_nonsmoothForcing α hα0 hα1⟩ := by
  ext x
  rw [H01Icc.toContinuousMap_apply, nonsmoothProjForcing, sum_H01Icc_apply,
    FiniteElement.p1InterpCLM_apply_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 0 < i.val ∧ i.val < n
  · rw [dite_eq_left h, H01Icc.smul_apply, p1Hat01Fun_apply, p1Node01_def]; rfl
  · rw [dite_eq_right h, H01Icc.zero_apply, ContinuousMap.coe_mk, ← p1Node01_def]
    have hi_val : i.val = 0 ∨ i.val = n := by omega
    rcases hi_val with hi0 | hin
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, p1Node01_zero, nonsmoothForcing_pt0, zero_mul]
    · have hi_eq : i = Fin.last n := Fin.ext (by simpa [Fin.val_last] using hin)
      rw [hi_eq, p1Node01_last, nonsmoothForcing_pt1, zero_mul]

/-- Nodal evaluation `nonsmoothProjForcing α hα0 hα1 n hn (p1Node01 n hn i) = nonsmoothForcing ...`.
-/
@[simp]
theorem nonsmoothProjForcing_apply_node (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    nonsmoothProjForcing α hα0 hα1 n hn (p1Node01 n hn i) =
      nonsmoothForcing α hα0 hα1 (p1Node01 n hn i) := by
  have h := DFunLike.congr_fun (nonsmoothProjForcing_toContinuousMap α hα0 hα1 n hn)
    (p1Node01 n hn i)
  rw [H01Icc.toContinuousMap_apply, p1Node01_def, FiniteElement.p1InterpCLM_apply_node,
    ContinuousMap.coe_mk, ← p1Node01_def] at h
  exact h

/-- Unconditional existence and uniqueness of a collocation solution `w ∈ H_0^1[0, 1]` to the
projected equation `w = P_h(T w) + nonsmoothProjForcing` for every `n ≥ 1`. -/
theorem nonsmooth_existsUnique_collocSol (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (n : ℕ) (hn : 0 < n) :
    ∃! w : H01Icc,
      w = p1Interp01 n hn (opT (nonsmoothWeightCoeffs α hα0 hα1) w) +
        nonsmoothProjForcing α hα0 hα1 n hn := by
  let c := nonsmoothWeightCoeffs α hα0 hα1
  let A : H01Icc →L[ℝ] H01Icc := projOpT c n hn
  have hA : ‖A‖ < 1 :=
    opNorm_projOpT_lt_one c (contractConst_nonsmoothWeightCoeffs_lt_one α hα0 hα1) n hn
  let rhs := nonsmoothProjForcing α hα0 hα1 n hn
  refine ⟨invOneSubCLM A hA rhs, ?_, ?_⟩
  · have hcomp := DFunLike.congr_fun (comp_invOneSubCLM A hA) rhs
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply] at hcomp
    simpa only [A, projOpT_apply, rhs] using eq_add_of_sub_eq' hcomp
  · intro w hw
    have hwA : (ContinuousLinearMap.id ℝ H01Icc - A) w = rhs := by
      rw [_root_.sub_apply, ContinuousLinearMap.id_apply]
      exact sub_eq_iff_eq_add'.mpr (by simpa only [A, projOpT_apply, rhs] using hw)
    have hcomp := DFunLike.congr_fun (invOneSubCLM_comp A hA) w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hwA] at hcomp
    exact hcomp.symm

end Papers.arxiv_2411_01862
