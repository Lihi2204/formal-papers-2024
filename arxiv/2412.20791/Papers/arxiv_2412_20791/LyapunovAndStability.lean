module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Stańczy, Dorota Bors, "Dynamical
   system describing cloud of particles in relativistic and non-relativistic framework",
   arXiv:2412.20791 (v1), https://arxiv.org/abs/2412.20791. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Papers.arxiv_2412_20791.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lyapunov Functions and Equilibrium Stability for Cloud-of-Particles Systems

Lyapunov functional identities and monotonicity (Section 5), closed-form Lyapunov formulas for the
four astrophysical coefficient families (Section 6), linearization and local stability/instability
of `(0, 0)` and `(z, z)` with unstable-manifold slope `a(0) + 1` (Section 8), and stability
verifications for the Smoluchowski--Poisson and Tolman--Oppenheimer--Volkoff models (Section 9).

## Main declarations

* **Section 5**: `hasDerivAt_lyapunovFun_structural`, `antitoneOn_lyapunovFun`,
  `strictMonoOn_lyapunovPotential_Ici`, `lyapunovFun_eq_zero_iff`, `heteroclinicEnergy_pos`.
* **Section 6**: `two_mul_nonrel_lyapunovFun`, `two_mul_rel_lyapunovFun`,
  `sixteen_pi_mul_rescaledRel_lyapunovFun`, `two_mul_kappa_lyapunovFun`.
* **Sections 8--9**: `jacobianOrigin`, `not_isLyapunovStable_origin`,
  `tendsto_slope_atBot_of_isIntegralCurveOn_Iic`, `jacobianStationary`,
  `isLocallyAsymptoticallyStable_stationary`, `rel_stationary_eigenvalues`,
  `isLocallyAsymptoticallyStable_rel`, `isLocallyAsymptoticallyStable_kappa`.

## Source correspondence

* `pde04-arxiv.tex` (`arXiv:2412.20791v1`), Sections 5--6
  (lines 72--129) and Sections 8--9 (lines 250--263). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_20791

open Filter Matrix Polynomial Set Topology

/-! ## 1. Section 5: General Lyapunov Function and Monotonicity (Theorem 5.1) -/

/-- `lyapunovPotential A B z` vanishes at `z` when `A z = 0` and `B z = 0`. -/
theorem lyapunovPotential_at_stationary {A B : ℝ → ℝ} {z : ℝ} (hA : A z = 0) (hB : B z = 0) :
    lyapunovPotential A B z z = 0 := by simp [hA, hB]

/-- `lyapunovFun A B z` vanishes at `(z, z)` when `0 < z`, `A z = 0`, and `B z = 0`. -/
theorem lyapunovFun_at_stationary {A B : ℝ → ℝ} {z : ℝ} (hz : 0 < z) (hA : A z = 0)
    (hB : B z = 0) : lyapunovFun A B z (z, z) = 0 := by simp [hA, hB, div_self hz.ne']

/-- Derivative `(z * B - A)'(x) = z * b(x) - a(x)` of `lyapunovPotential`. -/
theorem hasDerivAt_lyapunovPotential {a b A B : ℝ → ℝ} {z x : ℝ}
    (hA : HasDerivAt A (a x) x) (hB : HasDerivAt B (b x) x) :
    HasDerivAt (lyapunovPotential A B z) (z * b x - a x) x := by
  rw [lyapunovPotential_def]; exact (hB.const_mul z).sub hA

private lemma hasDerivWithinAt_lyapunovFun_aux {a b A B x y : ℝ → ℝ} {J : Set ℝ} {z t : ℝ}
    (hz : 0 < z) (hy : 0 < y t) (hA : HasDerivAt A (a (x t)) (x t))
    (hB : HasDerivAt B (b (x t)) (x t)) (hx' : HasDerivWithinAt x (y t - x t) J t)
    (hy' : HasDerivWithinAt y (a (x t) * y t - b (x t) * (y t) ^ 2) J t) :
    HasDerivWithinAt (fun s ↦ lyapunovFun A B z (x s, y s))
      (-b (x t) * (y t - z) ^ 2 + (z * b (x t) - a (x t)) * (z - x t)) J t := by
  have hpot : HasDerivWithinAt (fun s ↦ z * B (x s) - A (x s))
      ((z * b (x t) - a (x t)) * (y t - x t)) J t := by
    simpa only [Function.comp_def, lyapunovPotential_apply] using
      (hasDerivAt_lyapunovPotential (z := z) hA hB).comp_hasDerivWithinAt t hx'
  have hlog := ((hy'.div_const z).log (div_ne_zero hy.ne' hz.ne')).const_mul z
  rw [show (fun s ↦ lyapunovFun A B z (x s, y s)) =
    fun s ↦ (z * B (x s) - A (x s)) + y s - z - z * Real.log (y s / z) from funext fun s ↦ by simp]
  exact (((hpot.fun_add hy').sub_const z).fun_sub hlog).congr_deriv
    (by field_simp [hz.ne', hy.ne']; ring)

/-- Time derivative of `s ↦ lyapunovFun A B z (x s, y s)` along `cloudField a b` (lines 90--91). -/
theorem hasDerivAt_lyapunovFun {a b A B x y : ℝ → ℝ} {z t : ℝ} (hz : 0 < z) (hy : 0 < y t)
    (hA : HasDerivAt A (a (x t)) (x t)) (hB : HasDerivAt B (b (x t)) (x t))
    (hx' : HasDerivAt x (y t - x t) t)
    (hy' : HasDerivAt y (a (x t) * y t - b (x t) * (y t) ^ 2) t) :
    HasDerivAt (fun s ↦ lyapunovFun A B z (x s, y s))
      (-b (x t) * (y t - z) ^ 2 + (z * b (x t) - a (x t)) * (z - x t)) t :=
  hasDerivWithinAt_univ.mp <|
    hasDerivWithinAt_lyapunovFun_aux hz hy hA hB hx'.hasDerivWithinAt hy'.hasDerivWithinAt

/-- Theorem 5.1 structural derivative identity under `z * b(x t) - a(x t) = -r(x t) * (z - x t)`. -/
theorem hasDerivAt_lyapunovFun_structural {a b r A B x y : ℝ → ℝ} {z t : ℝ}
    (hz : 0 < z) (hy : 0 < y t) (hA : HasDerivAt A (a (x t)) (x t))
    (hB : HasDerivAt B (b (x t)) (x t)) (hstruct : z * b (x t) - a (x t) = -r (x t) * (z - x t))
    (hx' : HasDerivAt x (y t - x t) t)
    (hy' : HasDerivAt y (a (x t) * y t - b (x t) * (y t) ^ 2) t) :
    HasDerivAt (fun s ↦ lyapunovFun A B z (x s, y s))
      (-b (x t) * (y t - z) ^ 2 - r (x t) * (z - x t) ^ 2) t :=
  (hasDerivAt_lyapunovFun hz hy hA hB hx' hy').congr_deriv (by rw [hstruct]; ring)

/-- Repaired Theorem 5.1 pointwise dissipation inequality when `0 ≤ b(x t)` and `0 ≤ r(x t)`. -/
theorem hasDerivAt_lyapunovFun_nonpos {a b r A B x y : ℝ → ℝ} {z t : ℝ}
    (hz : 0 < z) (hy : 0 < y t) (hA : HasDerivAt A (a (x t)) (x t))
    (hB : HasDerivAt B (b (x t)) (x t)) (hstruct : z * b (x t) - a (x t) = -r (x t) * (z - x t))
    (hb : 0 ≤ b (x t)) (hr : 0 ≤ r (x t)) (hx' : HasDerivAt x (y t - x t) t)
    (hy' : HasDerivAt y (a (x t) * y t - b (x t) * (y t) ^ 2) t) :
    HasDerivAt (fun s ↦ lyapunovFun A B z (x s, y s))
      (-b (x t) * (y t - z) ^ 2 - r (x t) * (z - x t) ^ 2) t ∧
      -b (x t) * (y t - z) ^ 2 - r (x t) * (z - x t) ^ 2 ≤ 0 :=
  ⟨hasDerivAt_lyapunovFun_structural hz hy hA hB hstruct hx' hy',
    by nlinarith [sq_nonneg (y t - z), sq_nonneg (z - x t)]⟩

/-- Repaired Theorem 5.1 trajectory monotonicity along any integral curve on a convex set `J`. -/
theorem antitoneOn_lyapunovFun {a b r A B : ℝ → ℝ} {I J : Set ℝ} {z : ℝ} {γ : ℝ → ℝ × ℝ}
    (hJ : Convex ℝ J) (hz : 0 < z) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hstruct : ∀ x ∈ I, z * b x - a x = -r x * (z - x))
    (hb : ∀ x ∈ I, 0 ≤ b x) (hr : ∀ x ∈ I, 0 ≤ r x)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ cloudField a b) J)
    (hmem : ∀ t ∈ J, (γ t).1 ∈ I ∧ 0 < (γ t).2) :
    AntitoneOn (fun t ↦ lyapunovFun A B z (γ t)) J := by
  have hd : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ lyapunovFun A B z (γ s))
      (-b (γ t).1 * ((γ t).2 - z) ^ 2 - r (γ t).1 * (z - (γ t).1) ^ 2) J t := fun t ht ↦ by
    obtain ⟨hxI, hy_pos⟩ := hmem t ht
    have hx' : HasDerivWithinAt (fun s ↦ (γ s).1) ((γ t).2 - (γ t).1) J t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', cloudField_fst] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    have hy' : HasDerivWithinAt (fun s ↦ (γ s).2)
        (a (γ t).1 * (γ t).2 - b (γ t).1 * (γ t).2 ^ 2) J t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', cloudField_snd] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    exact (hasDerivWithinAt_lyapunovFun_aux hz hy_pos (hAB _ hxI).1 (hAB _ hxI).2 hx' hy')
      |>.congr_deriv (by rw [hstruct _ hxI]; ring)
  have hAt := fun t (ht : t ∈ interior J) ↦ (hd t (interior_subset ht)).hasDerivAt
    (mem_nhds_iff.mpr ⟨interior J, interior_subset, isOpen_interior, ht⟩)
  refine antitoneOn_of_deriv_nonpos hJ (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hAt t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hAt t ht).deriv]
  have hxI : (γ t).1 ∈ I := (hmem t (interior_subset ht)).1
  nlinarith [hb _ hxI, hr _ hxI, sq_nonneg ((γ t).2 - z), sq_nonneg (z - (γ t).1)]

/-- Strict positivity of `u - z - z * log(u / z)` for `0 < z`, `0 < u`, and `u ≠ z`. -/
theorem sub_sub_mul_log_div_pos {z u : ℝ} (hz : 0 < z) (hu : 0 < u) (hne : u ≠ z) :
    0 < u - z - z * Real.log (u / z) := by
  have hq : 0 < u / z := div_pos hu hz
  have hlog_ne : Real.log (u / z) ≠ 0 := fun h0 ↦
    hne ((div_eq_one_iff_eq hz.ne').mp (by simpa [h0] using (Real.exp_log hq).symm))
  have hexp : Real.log (u / z) + 1 < u / z := by
    simpa only [Real.exp_log hq] using Real.add_one_lt_exp hlog_ne
  have heq : z * (u / z - 1 - Real.log (u / z)) = u - z - z * Real.log (u / z) := by
    field_simp [hz.ne']
  linarith [mul_pos hz (show 0 < u / z - 1 - Real.log (u / z) by linarith)]

/-- Nonnegativity of `u - z - z * log(u / z)` for `0 < z` and `0 < u`. -/
theorem sub_sub_mul_log_div_nonneg {z u : ℝ} (hz : 0 < z) (hu : 0 < u) :
    0 ≤ u - z - z * Real.log (u / z) := by
  rcases eq_or_ne u z with rfl | hne <;> [simp [div_self hz.ne'];
    exact (sub_sub_mul_log_div_pos hz hu hne).le]

/-- Strict positivity of `heteroclinicEnergy a₀ w z` when `0 < z < (a₀ + 1) * w`. -/
theorem heteroclinicEnergy_pos {a₀ w z : ℝ} (hz : 0 < z) (hw : z < (a₀ + 1) * w) :
    0 < heteroclinicEnergy a₀ w z :=
  heteroclinicEnergy_apply a₀ w z ▸ sub_sub_mul_log_div_pos hz (hz.trans hw) hw.ne'

private lemma hasDerivAt_lyapunovPotential_r {a b r A B : ℝ → ℝ} {I : Set ℝ} {z x : ℝ}
    (hAB : ∀ u ∈ I, HasDerivAt A (a u) u ∧ HasDerivAt B (b u) u)
    (hstruct : ∀ u ∈ I, z * b u - a u = -r u * (z - u)) (hx : x ∈ I) :
    HasDerivAt (lyapunovPotential A B z) (r x * (x - z)) x :=
  (hasDerivAt_lyapunovPotential (hAB x hx).1 (hAB x hx).2).congr_deriv (by rw [hstruct x hx]; ring)

/-- `lyapunovPotential A B z` is strictly increasing on `I ∩ [z, ∞)` when `0 < r(x)` for `z < x`. -/
theorem strictMonoOn_lyapunovPotential_Ici {a b r A B : ℝ → ℝ} {I : Set ℝ} {z : ℝ}
    (hI : Convex ℝ I) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hstruct : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hr : ∀ x ∈ I, z < x → 0 < r x) :
    StrictMonoOn (lyapunovPotential A B z) (I ∩ Ici z) := by
  refine strictMonoOn_of_deriv_pos (hI.inter (convex_Ici z))
    (fun x hx ↦ (hasDerivAt_lyapunovPotential_r hAB hstruct hx.1).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  have hxI : x ∈ I := (interior_subset hx).1; rw [interior_inter, interior_Ici] at hx
  rw [(hasDerivAt_lyapunovPotential_r hAB hstruct hxI).deriv]
  exact mul_pos (hr x hxI hx.2) (sub_pos.mpr hx.2)

/-- `lyapunovPotential A B z` is strictly decreasing on `I ∩ (-∞, z]` when `0 < r(x)` for
`x < z`. -/
theorem strictAntiOn_lyapunovPotential_Iic {a b r A B : ℝ → ℝ} {I : Set ℝ} {z : ℝ}
    (hI : Convex ℝ I) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hstruct : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hr : ∀ x ∈ I, x < z → 0 < r x) :
    StrictAntiOn (lyapunovPotential A B z) (I ∩ Iic z) := by
  refine strictAntiOn_of_deriv_neg (hI.inter (convex_Iic z))
    (fun x hx ↦ (hasDerivAt_lyapunovPotential_r hAB hstruct hx.1).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  have hxI : x ∈ I := (interior_subset hx).1; rw [interior_inter, interior_Iic] at hx
  rw [(hasDerivAt_lyapunovPotential_r hAB hstruct hxI).deriv]
  exact mul_neg_of_pos_of_neg (hr x hxI hx.2) (sub_neg.mpr hx.2)

/-- Nonnegativity of `lyapunovPotential A B z` on a convex domain `I` containing `z`. -/
theorem lyapunovPotential_nonneg {a b r A B : ℝ → ℝ} {I : Set ℝ} {z x : ℝ}
    (hI : Convex ℝ I) (hzI : z ∈ I) (hAz : A z = 0) (hBz : B z = 0)
    (hAB : ∀ u ∈ I, HasDerivAt A (a u) u ∧ HasDerivAt B (b u) u)
    (hstruct : ∀ u ∈ I, z * b u - a u = -r u * (z - u))
    (hr : ∀ u ∈ I, 0 ≤ r u) (hx : x ∈ I) :
    0 ≤ lyapunovPotential A B z x := by
  have hd := fun u (hu : u ∈ I) ↦ hasDerivAt_lyapunovPotential_r hAB hstruct hu
  rw [← lyapunovPotential_at_stationary hAz hBz]
  rcases le_total z x with hzx | hxz
  · refine monotoneOn_of_deriv_nonneg (hI.inter (convex_Ici z))
      (fun u hu ↦ (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ ?_) ⟨hzI, le_rfl⟩ ⟨hx, hzx⟩ hzx
    have huI : u ∈ I := (interior_subset hu).1; rw [interior_inter, interior_Ici] at hu
    rw [(hd u huI).deriv]; exact mul_nonneg (hr u huI) (sub_nonneg.mpr hu.2.le)
  · refine antitoneOn_of_deriv_nonpos (hI.inter (convex_Iic z))
      (fun u hu ↦ (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ ?_) ⟨hx, hxz⟩ ⟨hzI, le_rfl⟩ hxz
    have huI : u ∈ I := (interior_subset hu).1; rw [interior_inter, interior_Iic] at hu
    rw [(hd u huI).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (hr u huI) (sub_nonpos.mpr hu.2.le)

/-- Nonnegativity of `lyapunovFun A B z (x, y)` on `I × (0, ∞)`. -/
theorem lyapunovFun_nonneg {a b r A B : ℝ → ℝ} {I : Set ℝ} {z x y : ℝ}
    (hI : Convex ℝ I) (hzI : z ∈ I) (hz : 0 < z) (hAz : A z = 0) (hBz : B z = 0)
    (hAB : ∀ u ∈ I, HasDerivAt A (a u) u ∧ HasDerivAt B (b u) u)
    (hstruct : ∀ u ∈ I, z * b u - a u = -r u * (z - u))
    (hr : ∀ u ∈ I, 0 ≤ r u) (hx : x ∈ I) (hy : 0 < y) :
    0 ≤ lyapunovFun A B z (x, y) := by
  have hpot := lyapunovPotential_nonneg hI hzI hAz hBz hAB hstruct hr hx
  have hlog := sub_sub_mul_log_div_nonneg hz hy
  simp only [lyapunovFun_apply, lyapunovPotential_apply] at hpot ⊢; linarith

/-- Strict positive-definiteness `lyapunovFun A B z (x, y) = 0 ↔ (x, y) = (z, z)` on `I × (0, ∞)`
when `0 < r(u)` for all `u ∈ I \ {z}`. -/
theorem lyapunovFun_eq_zero_iff {a b r A B : ℝ → ℝ} {I : Set ℝ} {z x y : ℝ}
    (hI : Convex ℝ I) (hzI : z ∈ I) (hz : 0 < z) (hAz : A z = 0) (hBz : B z = 0)
    (hAB : ∀ u ∈ I, HasDerivAt A (a u) u ∧ HasDerivAt B (b u) u)
    (hstruct : ∀ u ∈ I, z * b u - a u = -r u * (z - u))
    (hr : ∀ u ∈ I, u ≠ z → 0 < r u) (hx : x ∈ I) (hy : 0 < y) :
    lyapunovFun A B z (x, y) = 0 ↔ (x, y) = (z, z) := by
  have hpot_pos : x ≠ z → 0 < lyapunovPotential A B z x := fun hne ↦ by
    rw [← lyapunovPotential_at_stationary hAz hBz]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact strictAntiOn_lyapunovPotential_Iic hI hAB hstruct (fun u hu h ↦ hr u hu h.ne)
        ⟨hx, hlt.le⟩ ⟨hzI, le_rfl⟩ hlt
    · exact strictMonoOn_lyapunovPotential_Ici hI hAB hstruct (fun u hu h ↦ hr u hu h.ne')
        ⟨hzI, le_rfl⟩ ⟨hx, hgt.le⟩ hgt
  refine ⟨fun h0 ↦ ?_, fun h ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp h; exact lyapunovFun_at_stationary hz hAz hBz⟩
  have hpot_ge : 0 ≤ lyapunovPotential A B z x :=
    (eq_or_ne x z).elim (fun h ↦ by simp [h, hAz, hBz]) fun h ↦ (hpot_pos h).le
  have hlog_ge := sub_sub_mul_log_div_nonneg hz hy
  have hsplit : lyapunovFun A B z (x, y) =
      lyapunovPotential A B z x + (y - z - z * Real.log (y / z)) := by simp; ring
  exact Prod.ext (by by_contra hne; linarith [hpot_pos hne])
    (by by_contra hne; linarith [sub_sub_mul_log_div_pos hz hy hne])

/-! ## 2. Section 6: Astrophysical Lyapunov Function Examples 1--4 -/

private lemma hasDerivAt_log_one_sub_mul {c x : ℝ} (h : 0 < 1 - c * x) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 - c * u)) (-c / (1 - c * x)) x :=
  (((hasDerivAt_const x 1).fun_sub ((hasDerivAt_id' x).const_mul c)).congr_deriv
    (by ring)).log h.ne'

/-- Derivative, normalization at `z = 2`, and structural identity for `nonrelPrimA`, `nonrelPrimB`
(Section 6, first bullet, line 98). -/
theorem nonrel_primitives_and_structural :
    nonrelPrimA 2 = 0 ∧ nonrelPrimB 2 = 0 ∧
      (∀ x : ℝ, HasDerivAt nonrelPrimA (nonrelA x) x ∧ HasDerivAt nonrelPrimB (nonrelB x) x) ∧
      ∀ x : ℝ, 2 * nonrelB x - nonrelA x = -(1 : ℝ) * (2 - x) := by
  refine ⟨by norm_num [nonrelPrimA_apply], by norm_num [nonrelPrimB_apply], fun x ↦ ⟨?_, ?_⟩,
    fun x ↦ by simp⟩
  · rw [nonrelPrimA_def, nonrelA_apply]
    exact ((((hasDerivAt_id' x).const_mul 2).fun_sub
      ((hasDerivAt_pow 2 x).div_const 2)).sub_const 2).congr_deriv (by ring)
  · rw [nonrelPrimB_def, nonrelB_apply]; exact hasDerivAt_const x 0

/-- Explicit Lyapunov formula `2 V(x, y) = (x - 2)² + 2 y - 4 log y - 4 + 4 log 2` (line 98). -/
theorem two_mul_nonrel_lyapunovFun {x y : ℝ} (hy : 0 < y) :
    2 * lyapunovFun nonrelPrimA nonrelPrimB 2 (x, y) =
      (x - 2) ^ 2 + 2 * y - 4 * Real.log y - 4 + 4 * Real.log 2 := by
  simp only [lyapunovFun_apply, nonrelPrimA_apply, nonrelPrimB_apply]
  rw [Real.log_div hy.ne' two_ne_zero]; ring

/-- Derivative, normalization at `z = 1/2`, and structural identity for `relPrimA`, `relPrimB` on
`(-∞, 1)` (Section 6, second bullet, lines 99--101). -/
theorem rel_primitives_and_structural :
    relPrimA (1 / 2) = 0 ∧ relPrimB (1 / 2) = 0 ∧
      (∀ x < 1, HasDerivAt relPrimA (relA x) x ∧ HasDerivAt relPrimB (relB x) x) ∧
      ∀ x < 1, 2 * (1 - x) * ((1 / 2) * relB x - relA x) = 6 * (x - 1 / 2) ∧
        (1 / 2) * relB x - relA x = -(3 / (1 - x)) * (1 / 2 - x) := by
  have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  refine ⟨by rw [relPrimA_apply, hlog_half]; ring,
    by rw [relPrimB_apply, hlog_half]; ring, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : 0 < 1 - x := sub_pos.mpr hx
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - x)) x := by
      simpa using hasDerivAt_log_one_sub_mul (c := 1) (x := x) (by simpa using hsub)
    refine ⟨?_, ?_⟩
    · rw [relPrimA_def, relA_apply]
      exact (((((hasDerivAt_id' x).const_mul 3).fun_add hlog).sub_const (3 / 2)).add_const
        (Real.log 2)).congr_deriv (by field_simp [hsub.ne']; ring)
    · rw [relPrimB_def, relB_apply]
      exact ((hasDerivAt_const x (-Real.log 2)).fun_sub hlog).congr_deriv (by ring)
  · have hne : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
    simp only [relA_apply, relB_apply]; exact ⟨by field_simp [hne]; ring, by field_simp [hne]; ring⟩

/-- Explicit Lyapunov formula `2 V(x, y)` for the stiff relativistic TOV model (line 100). -/
theorem two_mul_rel_lyapunovFun {x y : ℝ} (hy : 0 < y) :
    2 * lyapunovFun relPrimA relPrimB (1 / 2) (x, y) =
      -6 * x - 3 * Real.log (1 - x) + 2 * y - Real.log y + 2 - 4 * Real.log 2 := by
  simp only [lyapunovFun_apply, relPrimA_apply, relPrimB_apply]
  rw [show y / (1 / 2 : ℝ) = 2 * y by ring, Real.log_mul two_ne_zero hy.ne']; ring

/-- Derivative, normalization at `z = 1 / (16 π)`, and structural identity for the `8π`-rescaled
relativistic TOV primitives on `(-∞, 1 / (8 π))` (Section 6, third bullet, lines 102--110). -/
theorem rescaledRel_primitives_and_structural :
    rescaledRelPrimA (1 / (16 * Real.pi)) = 0 ∧ rescaledRelPrimB (1 / (16 * Real.pi)) = 0 ∧
      (∀ x < 1 / (8 * Real.pi), HasDerivAt rescaledRelPrimA (rescaledRelA x) x ∧
        HasDerivAt rescaledRelPrimB (rescaledRelB x) x) ∧
      ∀ x < 1 / (8 * Real.pi),
        2 * (1 - 8 * Real.pi * x) * ((1 / (16 * Real.pi)) * rescaledRelB x - rescaledRelA x) =
          3 * (16 * Real.pi * x - 1) ∧
        (1 / (16 * Real.pi)) * rescaledRelB x - rescaledRelA x =
          -(24 * Real.pi / (1 - 8 * Real.pi * x)) * (1 / (16 * Real.pi) - x) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have harg : 1 - 8 * Real.pi * (1 / (16 * Real.pi)) = 2⁻¹ := by field_simp [hpi.ne']; ring
  have hsub_of : ∀ {x : ℝ}, x < 1 / (8 * Real.pi) → 0 < 1 - 8 * Real.pi * x := fun hx ↦
    sub_pos.mpr (by rwa [lt_div_iff₀ (by positivity : 0 < 8 * Real.pi), mul_comm] at hx)
  refine ⟨by rw [rescaledRelPrimA_apply, harg, Real.log_inv]; field_simp [hpi.ne']; ring,
    by rw [rescaledRelPrimB_apply, harg, Real.log_inv]; ring, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub := hsub_of hx; have hlog := hasDerivAt_log_one_sub_mul hsub
    refine ⟨?_, ?_⟩
    · rw [rescaledRelPrimA_def, rescaledRelA_apply]
      exact (((((hasDerivAt_id' x).const_mul 3).fun_add
        (hlog.const_mul (1 / (8 * Real.pi)))).sub_const (3 / (16 * Real.pi))).add_const
        ((1 / (8 * Real.pi)) * Real.log 2)).congr_deriv (by field_simp [hsub.ne', hpi.ne']; ring)
    · rw [rescaledRelPrimB_def, rescaledRelB_apply]
      exact (hlog.fun_neg.sub_const (Real.log 2)).congr_deriv (by ring)
  · have hne := (hsub_of hx).ne'
    simp only [rescaledRelA_apply, rescaledRelB_apply]
    exact ⟨by field_simp [hne, hpi.ne']; ring, by field_simp [hne, hpi.ne']; ring⟩

/-- Explicit Lyapunov formula for the `8π`-rescaled relativistic TOV model (line 108). -/
theorem sixteen_pi_mul_rescaledRel_lyapunovFun {x y : ℝ} (hy : 0 < y) :
    16 * Real.pi * lyapunovFun rescaledRelPrimA rescaledRelPrimB (1 / (16 * Real.pi)) (x, y) =
      -48 * Real.pi * x - 3 * Real.log (1 - 8 * Real.pi * x) + 16 * Real.pi * y -
        Real.log y - Real.log (128 * Real.pi) + 2 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog128 : Real.log (128 * Real.pi) = 3 * Real.log 2 + Real.log (16 * Real.pi) := by
    rw [show 128 * Real.pi = (2 : ℝ) ^ (3 : ℕ) * (16 * Real.pi) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  simp only [lyapunovFun_apply, rescaledRelPrimA_apply, rescaledRelPrimB_apply]
  rw [show y / (1 / (16 * Real.pi)) = 16 * Real.pi * y by field_simp [hpi.ne'],
    Real.log_mul (by positivity) hy.ne', hlog128]
  field_simp [hpi.ne']; ring

/-- For `0 < κ`, the linear-EOS stationary point `kappaZ κ` lies strictly in `(0, 1)`. -/
theorem kappaZ_mem_Ioo {κ : ℝ} (hκ : 0 < κ) : kappaZ κ ∈ Ioo 0 1 := by
  simp only [kappaZ_apply, mem_Ioo]
  have hden : 0 < (κ + 1) ^ 2 + 4 * κ := by positivity
  exact ⟨div_pos (by positivity) hden,
    (div_lt_one hden).mpr (by nlinarith [sq_pos_of_pos (by positivity : 0 < κ + 1)])⟩

/-- Subtracted form and isocline polynomial identity for `kappaA κ`, `kappaB κ` (lines 116--117). -/
theorem kappa_algebraic_identities {κ x : ℝ} (hκ : κ ≠ 0) (hx : x < 1) :
    kappaA κ x = 2 - ((1 + κ) / (2 * κ)) * (x / (1 - x)) ∧
      2 * κ * (1 - x) * (kappaA κ x - x * kappaB κ x) = 4 * κ - x * (κ ^ 2 + 6 * κ + 1) := by
  have hne : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  simp only [kappaA_apply, kappaB_apply]
  exact ⟨by field_simp [hκ, hne]; ring, by field_simp [hκ, hne]; ring⟩

/-- Derivative, normalization at `kappaZ κ`, and structural identity for `kappaPrimA κ`,
`kappaPrimB κ` on `(-∞, 1)` (Section 6, fourth bullet, lines 116--120). -/
theorem kappa_primitives_and_structural {κ : ℝ} (hκ : 0 < κ) :
    kappaPrimA κ (kappaZ κ) = 0 ∧ kappaPrimB κ (kappaZ κ) = 0 ∧
      (∀ x < 1, HasDerivAt (kappaPrimA κ) (kappaA κ x) x ∧
        HasDerivAt (kappaPrimB κ) (kappaB κ x) x) ∧
      ∀ x < 1, kappaZ κ * kappaB κ x - kappaA κ x =
        -((1 + 5 * κ) / (2 * κ * (1 - x))) * (kappaZ κ - x) := by
  refine ⟨by simp [kappaPrimA_apply], by simp [kappaPrimB_apply], fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : 0 < 1 - x := sub_pos.mpr hx
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u) - Real.log (1 - kappaZ κ))
        (-1 / (1 - x)) x := by
      simpa using (hasDerivAt_log_one_sub_mul (c := 1) (x := x) (by simpa using hsub)).sub_const
        (Real.log (1 - kappaZ κ))
    refine ⟨?_, ?_⟩
    · rw [funext (kappaPrimA_apply κ), kappaA_apply]
      exact (((((hasDerivAt_id' x).sub_const (kappaZ κ)).const_mul
        ((1 + 5 * κ) / (2 * κ)))).fun_add (hlog.const_mul ((1 + κ) / (2 * κ)))).congr_deriv
        (by field_simp [hκ.ne', hsub.ne']; ring)
    · rw [funext (kappaPrimB_apply κ), kappaB_apply]
      exact (hlog.const_mul (-((1 + κ) / 2))).congr_deriv (by ring)
  · have hne : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
    have hden : (κ + 1) ^ 2 + 4 * κ ≠ 0 := by positivity
    simp only [kappaA_apply, kappaB_apply, kappaZ_apply]; field_simp [hκ.ne', hne, hden]; ring

/-- Repaired explicit Lyapunov formula `2 V_κ(x, y)` for the linear-EOS TOV system (line 121). -/
theorem two_mul_kappa_lyapunovFun {κ x y : ℝ} (hκ : 0 < κ) (hx : x < 1) (hy : 0 < y) :
    2 * lyapunovFun (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) (x, y) =
      2 * y - (5 + 1 / κ) * x -
        2 * kappaZ κ * Real.log (y * (1 - x) ^ deltaKappa κ) + constCKappa κ := by
  obtain ⟨hz_pos, hz_lt⟩ := kappaZ_mem_Ioo hκ
  have h1mx : 0 < 1 - x := sub_pos.mpr hx
  have h1mz : 0 < 1 - kappaZ κ := sub_pos.mpr hz_lt
  have hden : (κ + 1) ^ 2 + 4 * κ ≠ 0 := by positivity
  have hcoeff : kappaZ κ * (1 + κ) + (1 + κ) / κ = 2 * kappaZ κ * deltaKappa κ := by
    simp only [kappaZ_apply, deltaKappa_apply]; field_simp [hκ.ne', hden]; ring
  simp only [lyapunovFun_apply, kappaPrimA_apply, kappaPrimB_apply, constCKappa_apply]
  rw [Real.log_mul hy.ne' (Real.rpow_pos_of_pos h1mx _).ne', Real.log_rpow h1mx,
    Real.log_mul hz_pos.ne' (Real.rpow_pos_of_pos h1mz _).ne', Real.log_rpow h1mz,
    Real.log_div hy.ne' hz_pos.ne',
    show (1 + 5 * κ) / (2 * κ) = (5 + 1 / κ) / 2 by field_simp [hκ.ne']; ring]
  linear_combination -(Real.log (1 - x) - Real.log (1 - kappaZ κ)) * hcoeff

/-! ## 3. Section 8: Stability of Stationary Solutions and Unstable Slope at the Origin -/

/-- Linearization matrix `[[-1, 1], [0, a₀]]` of `cloudField a b` at `(0, 0)`. -/
def jacobianOrigin (a₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 0 else a₀)

/-- Definitional formula for `jacobianOrigin`. -/
theorem jacobianOrigin_def (a₀ : ℝ) :
    jacobianOrigin a₀ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 0 else a₀) := by rfl

@[simp]
theorem jacobianOrigin_apply (a₀ : ℝ) (i j : Fin 2) :
    jacobianOrigin a₀ i j =
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 0 else a₀) := by rfl

private lemma hasFDerivAt_snd_sub_fst (p₀ : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - p.1)
      (-1 • ContinuousLinearMap.fst ℝ ℝ ℝ + 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_sub
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by simp; ring)

/-- Fréchet derivative of `cloudField a b` at `(0, 0)` under continuity at `0` (line 251). -/
theorem hasFDerivAt_cloudField_origin {a b : ℝ → ℝ}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) :
    HasFDerivAt (cloudField a b) (ODE.prodMatrixCLM (jacobianOrigin (a 0))) (0, 0) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ a p.1 - a 0 - b p.1 * p.2
  have hg_cont : ContinuousAt g (0, 0) :=
    (((show ContinuousAt a (((0, 0) : ℝ × ℝ).1) from ha).comp continuous_fst.continuousAt).sub
      continuousAt_const).sub
      (((show ContinuousAt b (((0, 0) : ℝ × ℝ).1) from hb).comp continuous_fst.continuousAt).mul
        continuous_snd.continuousAt)
  have hrem : HasFDerivAt (fun p : ℝ × ℝ ↦ g p * p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.tendsto_nhds.mp (by simpa [g] using hg_cont.tendsto) c hc] with p hp
    have hgp : |g p| ≤ c := by simpa [Real.dist_eq] using hp.le
    have hp2 : |p.2| ≤ ‖p - (0, 0)‖ := by
      change |p.2| ≤ max |p.1 - 0| |p.2 - 0|; rw [sub_zero, sub_zero]; exact le_max_right _ _
    simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul hgp hp2 (abs_nonneg _) hc.le
  have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ a 0 * p.2)
      (a 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (a 0)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ a p.1 * p.2 - b p.1 * p.2 ^ 2)
      (0 • ContinuousLinearMap.fst ℝ ℝ ℝ + a 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    ((hlin.fun_add hrem).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by dsimp [g]; ring)
  rw [cloudField_def, ODE.prodMatrixCLM_def]
  simpa [jacobianOrigin_apply] using (hasFDerivAt_snd_sub_fst (0, 0)).prodMk h2

/-- Stable eigenvector `[1, 0]` of `jacobianOrigin a₀` with eigenvalue `-1` (line 251). -/
theorem jacobianOrigin_mulVec_stable (a₀ : ℝ) :
    jacobianOrigin a₀ *ᵥ ![1, 0] = (-1 : ℝ) • ![1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Unstable eigenvector `[1, a₀ + 1]` of `jacobianOrigin a₀` with eigenvalue `a₀` (line 251). -/
theorem jacobianOrigin_mulVec_unstable (a₀ : ℝ) :
    jacobianOrigin a₀ *ᵥ ![1, a₀ + 1] = a₀ • ![1, a₀ + 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Saddle instability at `(0, 0)` when `a, b` are `C¹` at `0` and `0 < a 0` (line 251). -/
theorem not_isLyapunovStable_origin {a b : ℝ → ℝ}
    (ha : ContDiffAt ℝ 1 a 0) (hb : ContDiffAt ℝ 1 b 0) (ha₀ : 0 < a 0) :
    ¬ ODE.IsLyapunovStable (cloudField a b) (0, 0) := by
  have hc1 : ContDiffAt ℝ 1 (cloudField a b) (0, 0) := by
    rw [cloudField_def]
    exact (contDiffAt_snd.sub contDiffAt_fst).prodMk
      (((ha.comp (0, 0) contDiffAt_fst).mul contDiffAt_snd).sub
        ((hb.comp (0, 0) contDiffAt_fst).mul (contDiffAt_snd.pow 2)))
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg (cloudField_zero a b) hc1
    (hasFDerivAt_cloudField_origin ha.continuousAt hb.continuousAt)
    (by simp [Matrix.det_fin_two, ha₀])

private lemma hasDerivAt_curve_coords {a b : ℝ → ℝ} {T s : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ cloudField a b) (Iic T)) (hs : s < T) :
    HasDerivAt (fun u ↦ (γ u).1) ((γ s).2 - (γ s).1) s ∧
      HasDerivAt (fun u ↦ (γ u).2) (a (γ s).1 * (γ s).2 - b (γ s).1 * (γ s).2 ^ 2) s := by
  have hγ_at := (hγ s hs.le).hasDerivAt (Iic_mem_nhds hs)
  exact ⟨by simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', cloudField_fst] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγ_at,
    by simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', cloudField_snd] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγ_at⟩

/-- Along any integral curve `γ` of `cloudField a b` on `(-∞, T]` converging to `(0, 0)` at `-∞`
with `0 < (γ t).2`, the first coordinate satisfies `0 < (γ t).1` on `(-∞, T]`. -/
theorem pos_fst_of_isIntegralCurveOn_Iic {a b : ℝ → ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ cloudField a b) (Iic T))
    (hlim : Tendsto γ atBot (𝓝 (0, 0))) (hy : ∀ t ≤ T, 0 < (γ t).2) :
    ∀ t ≤ T, 0 < (γ t).1 := by
  let F : ℝ → ℝ := fun s ↦ Real.exp s * (γ s).1
  have hF_mono : StrictMonoOn F (Iic T) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic T) (Real.continuous_exp.continuousOn.mul
      (continuous_fst.comp_continuousOn fun s hs ↦ (hγ s hs).continuousWithinAt)) fun s hs ↦ ?_
    rw [interior_Iic] at hs
    have hF_at : HasDerivAt F (Real.exp s * (γ s).2) s :=
      ((Real.hasDerivAt_exp s).fun_mul (hasDerivAt_curve_coords hγ hs).1).congr_deriv (by ring)
    rw [hF_at.deriv]; exact mul_pos (Real.exp_pos s) (hy s hs.le)
  have hF_lim : Tendsto F atBot (𝓝 0) := by
    simpa only [F, Function.comp_def, mul_zero] using
      Real.tendsto_exp_atBot.mul ((continuous_fst.tendsto (0, 0)).comp hlim)
  intro t ht; by_contra hnp; push Not at hnp
  have hFt : F t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hnp
  have htm1 : t - 1 ∈ Iic T := mem_Iic.mpr (by linarith)
  have hFs : F (t - 1) < F t := hF_mono htm1 (mem_Iic.mpr ht) (by linarith)
  refine not_le_of_gt (hFs.trans_le hFt) (le_of_tendsto hF_lim ?_)
  filter_upwards [eventually_le_atBot (t - 1)] with u hu
  exact hF_mono.monotoneOn (mem_Iic.mpr (hu.trans (by linarith))) htm1 hu

/-- Asymptotic unstable-manifold slope `(γ t).2 / (γ t).1 → a 0 + 1` as `t → -∞` along any
integral curve on `(-∞, T]` converging to `(0, 0)` with `0 < (γ t).2` (lines 252--256). -/
theorem tendsto_slope_atBot_of_isIntegralCurveOn_Iic {a b : ℝ → ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ cloudField a b) (Iic T))
    (hlim : Tendsto γ atBot (𝓝 (0, 0))) (hy : ∀ t ≤ T, 0 < (γ t).2) :
    Tendsto (fun t ↦ (γ t).2 / (γ t).1) atBot (𝓝 (a 0 + 1)) := by
  have hx_pos := pos_fst_of_isIntegralCurveOn_Iic hγ hlim hy
  let g : ℝ → ℝ := fun s ↦ a (γ s).1 - b (γ s).1 * (γ s).2
  have hx0 : Tendsto (fun s ↦ (γ s).1) atBot (𝓝 0) := (continuous_fst.tendsto (0, 0)).comp hlim
  have hy0 : Tendsto (fun s ↦ (γ s).2) atBot (𝓝 0) := (continuous_snd.tendsto (0, 0)).comp hlim
  have hg_lim : Tendsto g atBot (𝓝 (a 0)) := by
    simpa [g, Function.comp_def] using (ha.tendsto.comp hx0).sub ((hb.tendsto.comp hx0).mul hy0)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hg_lim (ε / 2) (half_pos hε))
  set T₁ : ℝ := min T₀ (T - 1)
  have hT₁_lt : T₁ < T := (min_le_right _ _).trans_lt (by linarith)
  let ψ : ℝ → ℝ → ℝ := fun sgn u ↦
    sgn * (Real.exp u * ((a 0 + sgn * (ε / 2) + 1) * (γ u).1 - (γ u).2))
  have hψ_mono : ∀ sgn : ℝ, sgn ^ 2 = 1 → MonotoneOn (ψ sgn) (Iic T₁) := fun sgn hsgn ↦ by
    have hd : ∀ s < T, HasDerivAt (ψ sgn)
        (Real.exp s * (sgn * (a 0 - g s) + sgn ^ 2 * (ε / 2)) * (γ s).2) s := fun s hs ↦ by
      obtain ⟨hx_at, hy_at⟩ := hasDerivAt_curve_coords hγ hs
      exact (((Real.hasDerivAt_exp s).fun_mul
        ((hx_at.const_mul (a 0 + sgn * (ε / 2) + 1)).fun_sub hy_at)).const_mul sgn).congr_deriv
        (by dsimp [g]; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Iic T₁)
      (fun s hs ↦ (hd s (hs.trans_lt hT₁_lt)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s ((interior_subset hs).trans_lt hT₁_lt)).differentiableAt
        |>.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Iic] at hs; rw [(hd s (hs.trans hT₁_lt)).deriv, hsgn]
    have hgs := abs_lt.mp (by simpa [Real.dist_eq] using hT₀ s (hs.le.trans (min_le_left _ _)))
    have hmid : 0 ≤ sgn * (a 0 - g s) + 1 * (ε / 2) := by
      rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> linarith [hgs.1, hgs.2]
    exact mul_nonneg (mul_nonneg (Real.exp_pos s).le hmid) (hy s (hs.trans hT₁_lt).le).le
  have hψ_lim : ∀ sgn : ℝ, Tendsto (ψ sgn) atBot (𝓝 0) := fun sgn ↦ by
    simpa [ψ] using (Real.tendsto_exp_atBot.mul ((hx0.const_mul _).sub hy0)).const_mul sgn
  filter_upwards [eventually_le_atBot T₁] with t ht
  have hxt : 0 < (γ t).1 := hx_pos t (ht.trans hT₁_lt.le)
  have hpos_ge : ∀ sgn : ℝ, sgn ^ 2 = 1 → 0 ≤ ψ sgn t := fun sgn hsgn ↦
    le_of_tendsto (hψ_lim sgn) <| by
      filter_upwards [eventually_le_atBot t] with u hu
      exact hψ_mono sgn hsgn (mem_Iic.mpr (hu.trans ht)) (mem_Iic.mpr ht) hu
  have hlo := nonpos_of_mul_nonpos_right (by simpa [ψ] using hpos_ge (-1) (by norm_num))
    (Real.exp_pos t)
  have hhi := nonneg_of_mul_nonneg_right (by simpa [ψ] using hpos_ge 1 (by norm_num))
    (Real.exp_pos t)
  have hdiv_lo : a 0 - ε / 2 + 1 ≤ (γ t).2 / (γ t).1 := (le_div_iff₀ hxt).mpr (by linarith)
  have hdiv_hi : (γ t).2 / (γ t).1 ≤ a 0 + ε / 2 + 1 := (div_le_iff₀ hxt).mpr (by linarith)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Linearization matrix `[[-1, 1], [-z * rz, -az]]` of `cloudField a b` at `(z, z)` (line 257). -/
def jacobianStationary (az z rz : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then -z * rz else -az)

/-- Definitional formula for `jacobianStationary`. -/
theorem jacobianStationary_def (az z rz : ℝ) :
    jacobianStationary az z rz = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then -z * rz else -az) := by rfl

@[simp]
theorem jacobianStationary_apply (az z rz : ℝ) (i j : Fin 2) :
    jacobianStationary az z rz i j =
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then -z * rz else -az) := by rfl

/-- Equilibrium, structural derivative relation `r(z) = z * b'(z) - a'(z)`, and Fréchet derivative
of `cloudField a b` at `(z, z)` (Section 8, line 257). -/
theorem hasFDerivAt_cloudField_stationary {a b r : ℝ → ℝ} {z a' b' : ℝ}
    (ha : HasDerivAt a a' z) (hb : HasDerivAt b b' z) (hr : ContinuousAt r z)
    (hstruct : ∀ᶠ x in 𝓝 z, z * b x - a x = -r x * (z - x)) :
    r z = z * b' - a' ∧ cloudField a b (z, z) = (0, 0) ∧
      HasFDerivAt (cloudField a b) (ODE.prodMatrixCLM (jacobianStationary (a z) z (r z)))
        (z, z) := by
  have haz : z * b z - a z = 0 := by
    have h0 : z * b z - a z = -r z * (z - z) := mem_of_mem_nhds hstruct; linarith
  have hrz : r z = z * b' - a' := by
    by_contra hne
    set ε : ℝ := |r z - (z * b' - a')|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hev1 := (Asymptotics.isLittleO_iff.mp ((hb.const_mul z).fun_sub ha).isLittleO)
      (by positivity : 0 < ε / 3)
    have hev2 := Metric.tendsto_nhds.mp hr.tendsto (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hstruct))
    have hdx_pos : 0 < δ / 2 := half_pos hδ
    obtain ⟨ho, hr_close, hs⟩ := hball (y := z + δ / 2)
      (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hdx_pos]; exact half_lt_self hδ)
    rw [Real.dist_eq, abs_sub_comm] at hr_close
    rw [hs, haz, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul,
      show z - (z + δ / 2) = -(δ / 2) by ring,
      show -r (z + δ / 2) * -(δ / 2) - δ / 2 * (z * b' - a') =
        (r (z + δ / 2) - (z * b' - a')) * (δ / 2) by ring, abs_mul, abs_of_pos hdx_pos] at ho
    linarith [le_of_mul_le_mul_right ho hdx_pos, abs_sub_le (r z) (r (z + δ / 2)) (z * b' - a')]
  have heq_zero : cloudField a b (z, z) = (0, 0) := by
    simp only [cloudField_apply]; ext <;> [ring; linear_combination -z * haz]
  have hfst : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' z →
      HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1) (f' • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, z) := fun hf ↦
    (hf.hasFDerivAt.comp (z, z) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [mul_comm])
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (z, z))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ a p.1 * p.2 - b p.1 * p.2 ^ 2)
      ((-z * r z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-a z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z, z) := by
    refine ((((hfst ha).fun_mul hsnd).fun_sub ((hfst hb).fun_mul (hsnd.fun_mul hsnd))).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by dsimp; ring)
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrz]
    linear_combination -2 * p.2 * haz
  refine ⟨hrz, heq_zero, ?_⟩
  rw [cloudField_def, ODE.prodMatrixCLM_def]
  simpa [jacobianStationary_apply] using (hasFDerivAt_snd_sub_fst (z, z)).prodMk h2

/-- Trace, determinant, discriminant, and complex-focus real part `-(1 + az) / 2` of
`jacobianStationary az z rz` (Section 8, line 257). -/
theorem jacobianStationary_spectral_properties (az z rz : ℝ) :
    (jacobianStationary az z rz).trace = -(1 + az) ∧
      (jacobianStationary az z rz).det = az + z * rz ∧
      (jacobianStationary az z rz).trace ^ 2 - 4 * (jacobianStationary az z rz).det =
        (1 - az) ^ 2 - 4 * z * rz ∧
      ((1 - az) ^ 2 < 4 * z * rz →
        ∀ μ : ℂ, ((jacobianStationary az z rz).map Complex.ofReal).charpoly.eval μ = 0 →
          μ.re = -(1 + az) / 2) := by
  have htr : (jacobianStationary az z rz).trace = -(1 + az) := by simp [Matrix.trace_fin_two]; ring
  have hdet : (jacobianStationary az z rz).det = az + z * rz := by simp [Matrix.det_fin_two]
  refine ⟨htr, hdet, by rw [htr, hdet]; ring, fun hlt μ hμ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two, htr, hdet] at hμ
  have him := congrArg Complex.im hμ
  simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at him
  rcases mul_eq_zero.mp (show (2 * μ.re + (1 + az)) * μ.im = 0 by linarith) with hlin | him0
  · linarith
  · exfalso
    have hre := congrArg Complex.re hμ
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, him0, mul_zero, sub_zero] at hre
    nlinarith [sq_nonneg (2 * μ.re + (1 + az))]

/-- Routh--Hurwitz characterization of negative-real-part eigenvalues for `jacobianStationary`. -/
theorem jacobianStationary_charpoly_re_neg_iff (az z rz : ℝ) :
    (∀ μ : ℂ, ((jacobianStationary az z rz).map Complex.ofReal).charpoly.eval μ = 0 →
      μ.re < 0) ↔ -1 < az ∧ 0 < az + z * rz := by
  obtain ⟨htr, hdet, _⟩ := jacobianStationary_spectral_properties az z rz
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, htr, hdet]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Repaired Section 8 local asymptotic stability theorem at `(z, z)`. -/
theorem isLocallyAsymptoticallyStable_stationary {a b r : ℝ → ℝ} {z a' b' : ℝ}
    (ha : HasDerivAt a a' z) (hb : HasDerivAt b b' z) (hr : ContinuousAt r z)
    (hstruct : ∀ᶠ x in 𝓝 z, z * b x - a x = -r x * (z - x))
    (haz : -1 < a z) (hdet : 0 < a z + z * r z) :
    ODE.IsLocallyAsymptoticallyStable (cloudField a b) (z, z) := by
  obtain ⟨_, h0, hf'⟩ := hasFDerivAt_cloudField_stationary ha hb hr hstruct
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_charpoly_re_neg h0 hf'
    ((jacobianStationary_charpoly_re_neg_iff (a z) z (r z)).mpr ⟨haz, hdet⟩)

/-- Local asymptotic stability at `(z, z)` when `0 < z`, `0 ≤ b z`, and `0 < r z`. -/
theorem isLocallyAsymptoticallyStable_stationary_of_pos {a b r : ℝ → ℝ} {z a' b' : ℝ}
    (ha : HasDerivAt a a' z) (hb : HasDerivAt b b' z) (hr : ContinuousAt r z)
    (hstruct : ∀ᶠ x in 𝓝 z, z * b x - a x = -r x * (z - x))
    (hz : 0 < z) (hbz : 0 ≤ b z) (hrz : 0 < r z) :
    ODE.IsLocallyAsymptoticallyStable (cloudField a b) (z, z) := by
  have h0 : z * b z - a z = -r z * (z - z) := mem_of_mem_nhds hstruct
  have haz_nonneg : 0 ≤ a z := by linarith [mul_nonneg hz.le hbz]
  exact isLocallyAsymptoticallyStable_stationary ha hb hr hstruct (by linarith) (by nlinarith)

/-! ## 4. Section 9: Stability Verification for Astrophysical Examples -/

/-- Section 9, first bullet (line 261): complex-focus inequality `8 > 1` and local asymptotic
stability of `(2, 2)` for the non-relativistic Smoluchowski--Poisson model. -/
theorem isLocallyAsymptoticallyStable_nonrel :
    (1 - nonrelA 2) ^ 2 < 4 * (2 : ℝ) * 1 ∧
      ODE.IsLocallyAsymptoticallyStable (cloudField nonrelA nonrelB) (2, 2) := by
  have ha : HasDerivAt nonrelA (-1) 2 := by
    rw [nonrelA_def]
    exact ((hasDerivAt_const 2 2).fun_sub (hasDerivAt_id' 2)).congr_deriv (by ring)
  have hb : HasDerivAt nonrelB 0 2 := by rw [nonrelB_def]; exact hasDerivAt_const 2 0
  exact ⟨by norm_num [nonrelA_apply], isLocallyAsymptoticallyStable_stationary_of_pos ha hb
    (r := fun _ ↦ 1) continuousAt_const
    (Eventually.of_forall nonrel_primitives_and_structural.2.2.2)
    (by norm_num) (by norm_num [nonrelB_apply]) (by norm_num)⟩

private lemma hasDerivAt_sub_div_one_sub (p q c x : ℝ) (hc : c ≠ 0) (hx : 1 - x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (p - q * u) / (c * (1 - u))) ((p - q) / (c * (1 - x) ^ 2)) x :=
  ((((hasDerivAt_const x p).fun_sub ((hasDerivAt_id' x).const_mul q)).fun_div
    ((((hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x)).const_mul c))
    (mul_ne_zero hc hx))).congr_deriv (by field_simp [hc, hx]; ring)

/-- Pointwise derivatives `(1 - x)² a'(x) = -1` and `(1 - x)² b'(x) = 1` of `relA`, `relB`
(Section 9, second bullet, line 262). -/
theorem hasDerivAt_relA_and_relB {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt relA (-1 / (1 - x) ^ 2) x ∧ HasDerivAt relB (1 / (1 - x) ^ 2) x ∧
      (1 - x) ^ 2 * deriv relA x = -1 ∧ (1 - x) ^ 2 * deriv relB x = 1 := by
  have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have ha : HasDerivAt relA (-1 / (1 - x) ^ 2) x := by
    rw [show relA = fun u ↦ (2 - 3 * u) / (1 * (1 - u)) from funext fun u ↦ by simp [relA_apply]]
    exact (hasDerivAt_sub_div_one_sub 2 3 1 x one_ne_zero hsub).congr_deriv (by ring)
  have hb : HasDerivAt relB (1 / (1 - x) ^ 2) x := by
    rw [relB_def]; simpa using hasDerivAt_sub_div_one_sub 1 0 1 x one_ne_zero hsub
  exact ⟨ha, hb, by rw [ha.deriv]; field_simp [hsub], by rw [hb.deriv]; field_simp [hsub]⟩

/-- Section 9, second bullet (line 262): stationary values and focus discriminant `12` at `1/2`. -/
theorem rel_stationary_values :
    relA (1 / 2) = 1 ∧ relB (1 / 2) = 2 ∧ deriv relA (1 / 2) = -4 ∧ deriv relB (1 / 2) = 4 ∧
      (1 / 2 : ℝ) * deriv relB (1 / 2) - deriv relA (1 / 2) = 6 ∧
      4 * (1 / 2 : ℝ) * 6 - (1 - relA (1 / 2)) ^ 2 = 12 := by
  obtain ⟨ha, hb, _, _⟩ := hasDerivAt_relA_and_relB (x := 1 / 2) (by norm_num)
  rw [ha.deriv, hb.deriv]; norm_num [relA_apply, relB_apply]

/-- Section 9, second bullet (line 262): complex eigenvalues `-1 ± i √3` at `(1/2, 1/2)`. -/
theorem rel_stationary_eigenvalues (μ : ℂ) :
    ((jacobianStationary (relA (1 / 2)) (1 / 2) 6).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = -1 + Complex.I * Real.sqrt 3 ∨ μ = -1 - Complex.I * Real.sqrt 3 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := jacobianStationary (relA (1 / 2)) (1 / 2) 6
  have htr : M.trace = -2 := by norm_num [M, Matrix.trace_fin_two, relA_apply]
  have hdet : M.det = 4 := by norm_num [M, Matrix.det_fin_two, relA_apply]
  have hfocus :=
    ODE.charpoly_finTwo_stableFocus (M := M) (by linarith) (by rw [htr, hdet]; norm_num)
  have hω : Real.sqrt (M.det - M.trace ^ 2 / 4) = Real.sqrt 3 := by rw [htr, hdet]; norm_num
  have hμ : ∀ s : ℝ, (⟨M.trace / 2, s * Real.sqrt (M.det - M.trace ^ 2 / 4)⟩ : ℂ) =
      -1 + s * (Complex.I * Real.sqrt 3) := fun s ↦ by rw [hω, htr]; apply Complex.ext <;> simp
  simpa only [M, show (⟨M.trace / 2, Real.sqrt (M.det - M.trace ^ 2 / 4)⟩ : ℂ) =
      -1 + Complex.I * Real.sqrt 3 by simpa using hμ 1,
    show (⟨M.trace / 2, -Real.sqrt (M.det - M.trace ^ 2 / 4)⟩ : ℂ) =
      -1 - Complex.I * Real.sqrt 3 by simpa [sub_eq_add_neg] using hμ (-1)]
    using hfocus.2.2.2.2.2.2 μ

/-- Section 9, second bullet (line 262): local asymptotic stability of `(1/2, 1/2)` for `relA`,
`relB`. -/
theorem isLocallyAsymptoticallyStable_rel :
    ODE.IsLocallyAsymptoticallyStable (cloudField relA relB) (1 / 2, 1 / 2) := by
  obtain ⟨ha, hb, _, _⟩ := hasDerivAt_relA_and_relB (x := 1 / 2) (by norm_num)
  exact isLocallyAsymptoticallyStable_stationary_of_pos (r := fun x : ℝ ↦ 3 / (1 - x)) ha hb
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num))
    (by filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
        exact (rel_primitives_and_structural.2.2.2 x hx).2)
    (by norm_num) (by norm_num [relB_apply]) (by norm_num)

/-- Local asymptotic stability of `(kappaZ κ, kappaZ κ)` for `cloudField (kappaA κ) (kappaB κ)`
for all `0 < κ`. -/
theorem isLocallyAsymptoticallyStable_kappa {κ : ℝ} (hκ : 0 < κ) :
    ODE.IsLocallyAsymptoticallyStable (cloudField (kappaA κ) (kappaB κ))
      (kappaZ κ, kappaZ κ) := by
  obtain ⟨hz_pos, hz_lt⟩ := kappaZ_mem_Ioo hκ
  have hsub : 1 - kappaZ κ ≠ 0 := (sub_pos.mpr hz_lt).ne'
  have ha : HasDerivAt (kappaA κ) (-((1 + κ) / (2 * κ * (1 - kappaZ κ) ^ 2))) (kappaZ κ) := by
    rw [funext (kappaA_apply κ)]
    exact (hasDerivAt_sub_div_one_sub (4 * κ) (1 + 5 * κ) (2 * κ) (kappaZ κ)
      (by positivity) hsub).congr_deriv (by field_simp [hκ.ne', hsub]; ring)
  have hb : HasDerivAt (kappaB κ) (((1 + κ) / 2) / (1 - kappaZ κ) ^ 2) (kappaZ κ) := by
    rw [show kappaB κ = fun u ↦ ((1 + κ) / 2 - 0 * u) / (1 * (1 - u)) from
      funext fun u ↦ by simp only [kappaB_apply]; ring]
    exact (hasDerivAt_sub_div_one_sub ((1 + κ) / 2) 0 1 (kappaZ κ) one_ne_zero hsub).congr_deriv
      (by ring)
  exact isLocallyAsymptoticallyStable_stationary_of_pos
    (r := fun x : ℝ ↦ (1 + 5 * κ) / (2 * κ * (1 - x))) ha hb
    (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      (mul_ne_zero (by positivity) hsub))
    (by filter_upwards [Iio_mem_nhds hz_lt] with x hx
        exact kappa_primitives_and_structural hκ |>.2.2.2 x hx)
    hz_pos (by rw [kappaB_apply]; have := sub_pos.mpr hz_lt; positivity) (by positivity)

end Papers.arxiv_2412_20791
