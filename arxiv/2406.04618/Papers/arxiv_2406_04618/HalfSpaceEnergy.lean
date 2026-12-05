module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Thompson, "Density estimates and the
   fractional Sobolev inequality for sets of zero $s$-mean curvature", arXiv:2406.04618v2,
   https://arxiv.org/abs/2406.04618, DOI: https://doi.org/10.1007/s00526-025-03137-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04618.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Exact Caffarelli–Silvestre Half-Space Energy

This module computes under standard Lean axioms the exact Caffarelli–Silvestre extension
`U_{ℝ^n_+}` of the signed indicator of a half-space, evaluates its weighted Dirichlet energy
functional `Φ_{ℝ^n_+, 0}(1)` in closed form via Beta and Gamma functions, extends the identity to
arbitrary half-spaces `{x ∈ E | 0 < ⟪x, ν⟫_ℝ}` and positive radii `R > 0` on any nontrivial
finite-dimensional real inner product space `E`, and establishes the sharp `s / (1 - s)` two-sided
asymptotics uniformly over `s ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2406_04618.stdHalfSpace`: the standard open upper half-space
  `{x : EuclideanSpace ℝ (Fin (m + 1)) | 0 < x (Fin.last m)}`.
* `Papers.arxiv_2406_04618.csHalfSpaceProfile`: the 1D extension profile
  `h(τ) = ∫ r in (0 : ℝ)..τ, (r ^ 2 + 1) ^ (-(1 + s) / 2)`.
* `Papers.arxiv_2406_04618.csHalfSpacePhiConst`: the closed-form half-space energy constant
  `2 * π ^ (n / 2 - 1) * Γ((s + 1) / 2) * Γ((1 - s) / 2) / (Γ(s / 2) * Γ((n - s) / 2 + 1))`.
* `Papers.arxiv_2406_04618.csSetExtension_stdHalfSpace_eq`: exact 1D profile formula for
  `csSetExtension s (stdHalfSpace m) x t`.
* `Papers.arxiv_2406_04618.csEnergyDensity_stdHalfSpace_eq`: exact weighted energy density
  `t ^ (1 - s) * |∇ U_{ℝ^n_+}(x, t)|²`.
* `Papers.arxiv_2406_04618.csPhi_stdHalfSpace_eq`: exact evaluation
  `csPhi s (stdHalfSpace m) 0 1 = ENNReal.ofReal (csHalfSpacePhiConst (m + 1) s)`.
* `Papers.arxiv_2406_04618.csPhi_halfSpace_eq`,
  `Papers.arxiv_2406_04618.csPhi_halfSpace_pos`: exact evaluation and strict positivity of
  `csPhi s {x : E | 0 < ⟪x, ν⟫_ℝ} 0 R` for any unit vector `ν` in a finite-dimensional real inner
  product space `E` and any `R > 0`.
* `Papers.arxiv_2406_04618.exists_csHalfSpacePhiConst_ge`,
  `Papers.arxiv_2406_04618.exists_csHalfSpacePhiConst_le`,
  `Papers.arxiv_2406_04618.exists_csPhi_halfSpace_ge`: uniform lower and upper bounds of order
  `s / (1 - s)` over `s ∈ (0, 1)` with constants depending only on the ambient dimension.

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`):
  * Section 4, Proposition 4.3, lines 429–437 (`\thlabel{GeFXLo81}`):
    `Papers.arxiv_2406_04618.csHalfSpacePhiConst`,
    `Papers.arxiv_2406_04618.csHalfSpacePhiConst_pos`,
    `Papers.arxiv_2406_04618.exists_csHalfSpacePhiConst_ge`,
    `Papers.arxiv_2406_04618.exists_csPhi_halfSpace_ge`.
  * Section 4, Lemma 4.5, lines 472–530 (`\thlabel{PFeFnfBd}`):
    `Papers.arxiv_2406_04618.stdHalfSpace`,
    `Papers.arxiv_2406_04618.csHalfSpaceProfile`,
    `Papers.arxiv_2406_04618.csSetExtension_stdHalfSpace_eq`,
    `Papers.arxiv_2406_04618.csEnergyDensity_stdHalfSpace_eq`,
    `Papers.arxiv_2406_04618.csPhi_stdHalfSpace_eq`,
    `Papers.arxiv_2406_04618.csPhi_halfSpace_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Core definitions: standard half-space, profile `h`, and exact constant -/

section Defs

/-- The standard open upper half-space
`ℝ^{m + 1}_+ = {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 < x (Fin.last m)}`. -/
def stdHalfSpace (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | 0 < x (Fin.last m)}

/-- Unfolding definition of `stdHalfSpace`. -/
theorem stdHalfSpace_def (m : ℕ) :
    stdHalfSpace m = {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 < x (Fin.last m)} := by rfl

/-- Membership characterization of `stdHalfSpace`. -/
@[simp, grind =]
theorem mem_stdHalfSpace {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ stdHalfSpace m ↔ 0 < x (Fin.last m) := by rfl

/-- `stdHalfSpace m` is an open subset of `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem isOpen_stdHalfSpace (m : ℕ) : IsOpen (stdHalfSpace m) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last m)).continuous

/-- `stdHalfSpace m` is measurable. -/
theorem measurableSet_stdHalfSpace (m : ℕ) : MeasurableSet (stdHalfSpace m) :=
  (isOpen_stdHalfSpace m).measurableSet

/-- The 1D half-space extension profile
`h(τ) = ∫ r in (0 : ℝ)..τ, (r ^ 2 + 1) ^ (-(1 + s) / 2)`. -/
def csHalfSpaceProfile (s τ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..τ, (r ^ 2 + 1) ^ (-(1 + s) / 2)

/-- Unfolding definition of `csHalfSpaceProfile`. -/
theorem csHalfSpaceProfile_def (s τ : ℝ) :
    csHalfSpaceProfile s τ = ∫ r in (0 : ℝ)..τ, (r ^ 2 + 1) ^ (-(1 + s) / 2) := by rfl

/-- The half-space profile vanishes at `0`. -/
@[simp]
theorem csHalfSpaceProfile_zero (s : ℝ) : csHalfSpaceProfile s 0 = 0 := by
  simp [csHalfSpaceProfile_def]

/-- Exact derivative of the half-space extension profile `τ ↦ csHalfSpaceProfile s τ`. -/
theorem hasDerivAt_csHalfSpaceProfile (s τ : ℝ) :
    HasDerivAt (csHalfSpaceProfile s) ((τ ^ 2 + 1) ^ (-(1 + s) / 2)) τ := by
  have hcont : Continuous (fun r : ℝ ↦ (r ^ 2 + 1) ^ (-(1 + s) / 2)) :=
    ((continuous_id.pow 2).add continuous_const).rpow_const fun r ↦
      Or.inl (by positivity : (r ^ 2 + 1 : ℝ) ≠ 0)
  have h := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 τ) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact h

/-- Closed-form value of the Caffarelli–Silvestre half-space energy `Φ_{ℝ^n_+, 0}(1)`:
`2 * π ^ (n / 2 - 1) * Γ((s + 1) / 2) * Γ((1 - s) / 2) / (Γ(s / 2) * Γ((n - s) / 2 + 1))`. -/
def csHalfSpacePhiConst (n : ℕ) (s : ℝ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) * Real.Gamma ((1 - s) / 2) /
    (Real.Gamma (s / 2) * Real.Gamma (((n : ℝ) - s) / 2 + 1))

/-- Unfolding definition of `csHalfSpacePhiConst`. -/
theorem csHalfSpacePhiConst_def (n : ℕ) (s : ℝ) :
    csHalfSpacePhiConst n s =
      2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) * Real.Gamma ((1 - s) / 2) /
        (Real.Gamma (s / 2) * Real.Gamma (((n : ℝ) - s) / 2 + 1)) := by rfl

/-- Strict positivity of `csHalfSpacePhiConst n s` for `n ≥ 1` and `s ∈ (0, 1)`. -/
theorem csHalfSpacePhiConst_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < csHalfSpacePhiConst n s := by
  rw [csHalfSpacePhiConst_def]
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2 - 1) := Real.rpow_pos_of_pos Real.pi_pos _
  have hg1 : 0 < Real.Gamma ((s + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((1 - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg3 : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg4 : 0 < Real.Gamma (((n : ℝ) - s) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

end Defs

/-! ### Private Euclidean splitting and Beta-integral helpers -/

section Helpers

/-- Linear isometry equivalence splitting `EuclideanSpace ℝ (Fin (m + 1))` into
`EuclideanSpace ℝ (Fin m) × ℝ` by separating the last coordinate. -/
private def splitLastMeasEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ EuclideanSpace ℝ (Fin m) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).trans
      MeasurableEquiv.prodComm)).trans
    ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).prodCongr (MeasurableEquiv.refl ℝ))

private theorem splitLastMeasEquiv_apply_fst {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin m) : (splitLastMeasEquiv m x).1 i = x (Fin.castSucc i) := by
  simp [splitLastMeasEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm, Fin.init]

private theorem splitLastMeasEquiv_apply_snd {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitLastMeasEquiv m x).2 = x (Fin.last m) := by
  simp [splitLastMeasEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm]

private theorem splitLastMeasEquiv_symm_apply_castSucc {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (z : ℝ) (i : Fin m) :
    ((splitLastMeasEquiv m).symm (y, z)) (Fin.castSucc i) = y i := by
  have h := splitLastMeasEquiv_apply_fst ((splitLastMeasEquiv m).symm (y, z)) i
  simpa using h.symm

private theorem splitLastMeasEquiv_symm_apply_last {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    ((splitLastMeasEquiv m).symm (y, z)) (Fin.last m) = z := by
  have h := splitLastMeasEquiv_apply_snd ((splitLastMeasEquiv m).symm (y, z))
  simpa using h.symm

private theorem splitLastMeasEquiv_norm_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖x‖ ^ 2 = ‖(splitLastMeasEquiv m x).1‖ ^ 2 + (splitLastMeasEquiv m x).2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, splitLastMeasEquiv_apply_fst, splitLastMeasEquiv_apply_snd]

private theorem splitLastMeasEquiv_symm_norm_sq {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    ‖(splitLastMeasEquiv m).symm (y, z)‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  simpa using splitLastMeasEquiv_norm_sq ((splitLastMeasEquiv m).symm (y, z))

private theorem measurePreserving_splitLastMeasEquiv (m : ℕ) :
    MeasurePreserving (splitLastMeasEquiv m) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)) volume
      (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin m → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_swap
  have h4 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).prodCongr (MeasurableEquiv.refl ℝ))
      (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_toLp (Fin m)).prod (MeasurePreserving.id volume)
  exact h4.comp ((h3.comp h2).comp h1)

/-- Volume of the open ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin m)` for every `m : ℕ`
(including `m = 0`). -/
private theorem volume_ball_euclideanSpace_fin (m : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) =
      ENNReal.ofReal (r ^ m * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r = Set.univ := by
      ext x; simp [Subsingleton.elim x 0, hr]
    rw [hball, volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (mem_univ _)]
    simp [Real.Gamma_one]
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    rw [EuclideanSpace.volume_ball (Fin m) 0 r, Fintype.card_fin,
      ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ ((1 : ℝ) / 2)) m,
      ← Real.rpow_mul Real.pi_pos.le, show (1 : ℝ) / 2 * (m : ℝ) = (m : ℝ) / 2 by ring]

/-- Real Beta integral identity: for `0 < a` and `0 < b`,
`∫⁻ u in Ioo 0 1, ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)) =
  ENNReal.ofReal (Γ a * Γ b / Γ (a + b))`. -/
private theorem lintegral_Ioo_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1))) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hconv : IntervalIntegrable
      (fun u : ℝ ↦ (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hb)
  have hint_c : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)) (Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hconv)
  have hcast : ∀ u ∈ Ioo (0 : ℝ) 1,
      ((u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) =
        (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1) := fun u hu ↦ by
    push_cast
    rw [Complex.ofReal_cpow hu.1.le, Complex.ofReal_cpow (sub_pos.mpr hu.2).le]
    push_cast; rfl
  have hint_r : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) (Ioo 0 1) volume := by
    have hre := hint_c.re
    refine hre.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have h := congrArg Complex.re (hcast u hu)
    simpa using h.symm
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hbeta
  have hre_eq : (∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
    have h1 := congrArg Complex.re hbeta
    have h2 : Complex.re (∫ u in Ioo (0 : ℝ) 1,
        (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)) =
        ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have h := congrArg Complex.re (hcast u hu)
      simpa using h.symm
    have h3 : Complex.re (Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)) =
        Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
      rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
        Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    linarith
  rw [← hre_eq, ofReal_integral_eq_lintegral_ofReal hint_r]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)

/-- Radial Beta integral on `(0, 1)`: for `0 < s < 1` and `m : ℕ`,
`∫⁻ r in Ioo 0 1, ENNReal.ofReal (r ^ (-s) * (1 - r ^ 2) ^ (m / 2)) =
  ENNReal.ofReal (Γ((m + 2) / 2) * Γ((1 - s) / 2) / (2 * Γ(((m + 1) - s) / 2 + 1)))`. -/
private theorem lintegral_Ioo_radial_halfSpace (m : ℕ) {s : ℝ} (hs₁ : s < 1) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s) * (1 - r ^ 2) ^ ((m : ℝ) / 2))) =
      ENNReal.ofReal
        (Real.Gamma (((m : ℝ) + 2) / 2) * Real.Gamma ((1 - s) / 2) /
          (2 * Real.Gamma ((((m + 1 : ℕ) : ℝ) - s) / 2 + 1))) := by
  have him : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
      rw [Real.sqrt_lt' zero_lt_one]; simpa using hu1
  have hmono : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    nlinarith [hx.1, hy.1]
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ ↦ by
      simpa [pow_one] using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hderiv hmono
    (fun u ↦ ENNReal.ofReal (u ^ ((1 - s) / 2 - 1) * (1 - u) ^ (((m : ℝ) + 2) / 2 - 1)))
  rw [him, lintegral_Ioo_beta (by linarith : 0 < (1 - s) / 2)
    (by positivity : 0 < ((m : ℝ) + 2) / 2)] at hchg
  have hrew : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * r) *
          ENNReal.ofReal ((r ^ 2) ^ ((1 - s) / 2 - 1) * (1 - r ^ 2) ^ (((m : ℝ) + 2) / 2 - 1)) =
        ENNReal.ofReal 2 * ENNReal.ofReal (r ^ (-s) * (1 - r ^ 2) ^ ((m : ℝ) / 2)) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    have hrpow : (r ^ 2) ^ ((1 - s) / 2 - 1) = r ^ (-1 - s) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; congr 1; push_cast; ring
    have hrmul : r * r ^ (-1 - s) = r ^ (-s) := by
      conv_lhs => arg 1; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr0]; congr 1; ring
    rw [hrpow, show ((m : ℝ) + 2) / 2 - 1 = (m : ℝ) / 2 by ring, mul_assoc, ← mul_assoc r, hrmul]
  rw [setLIntegral_congr_fun measurableSet_Ioo hrew,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
  have h2ne0 : ENNReal.ofReal (2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pos).ne'
  have h2top : ENNReal.ofReal (2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv :
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s) * (1 - r ^ 2) ^ ((m : ℝ) / 2))) =
        (ENNReal.ofReal 2)⁻¹ *
          ENNReal.ofReal (Real.Gamma ((1 - s) / 2) * Real.Gamma (((m : ℝ) + 2) / 2) /
            Real.Gamma ((1 - s) / 2 + ((m : ℝ) + 2) / 2)) := by
    rw [hchg, ← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2top, one_mul]
  rw [hdiv, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsum : (1 - s) / 2 + ((m : ℝ) + 2) / 2 = (((m + 1 : ℕ) : ℝ) - s) / 2 + 1 := by
    push_cast; ring
  rw [hsum]; ring

/-- Angular integral `∫⁻ θ in Ioo 0 π, ENNReal.ofReal ((sin θ) ^ (s - 1)) =
  ENNReal.ofReal (π ^ (1 / 2) * Γ(s / 2) / Γ((s + 1) / 2))` for `0 < s`. -/
private theorem lintegral_Ioo_sin_rpow {s : ℝ} (hs : 0 < s) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (s - 1))) =
      ENNReal.ofReal (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2) / Real.Gamma ((s + 1) / 2)) := by
  have hsplit : Ioo (0 : ℝ) Real.pi =ᵐ[volume]
      Ioo (0 : ℝ) (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi := by
    have hsub : Ioo (0 : ℝ) Real.pi =
        (Ioo (0 : ℝ) (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi) ∪ {Real.pi / 2} := by
      ext θ; simp only [mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro ⟨h0, h1⟩
        rcases lt_trichotomy θ (Real.pi / 2) with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨h0, hlt⟩)
        · exact Or.inr heq
        · exact Or.inl (Or.inr ⟨hgt, h1⟩)
      · rintro ((⟨h0, h1⟩ | ⟨h0, h1⟩) | rfl)
        · exact ⟨h0, by linarith [Real.pi_pos]⟩
        · exact ⟨by linarith [Real.pi_pos], h1⟩
        · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hsub]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (measure_singleton _))
  have hdisj : Disjoint (Ioo (0 : ℝ) (Real.pi / 2)) (Ioo (Real.pi / 2) Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  have hsymm :
      (∫⁻ θ in Ioo (Real.pi / 2) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (s - 1))) =
        ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sin θ) ^ (s - 1)) := by
    have hpre : (fun θ : ℝ ↦ Real.pi - θ) ⁻¹' Ioo (Real.pi / 2) Real.pi =
        Ioo (0 : ℝ) (Real.pi / 2) := by
      ext θ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        linarith
    have hmp : MeasurePreserving (fun θ : ℝ ↦ Real.pi - θ) volume volume :=
      Measure.measurePreserving_sub_left volume Real.pi
    have hemb : MeasurableEmbedding (fun θ : ℝ ↦ Real.pi - θ) :=
      (Homeomorph.subLeft Real.pi).measurableEmbedding
    rw [← hmp.setLIntegral_comp_preimage_emb hemb _ (Ioo (Real.pi / 2) Real.pi), hpre]
    exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by rw [Real.sin_pi_sub]
  have hhalf :
      (∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sin θ) ^ (s - 1))) =
        ENNReal.ofReal
          (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2) / (2 * Real.Gamma ((s + 1) / 2))) := by
    have him : (fun θ : ℝ ↦ Real.sin θ ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
      ext u; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
        have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
        have hlt1 : Real.sin θ < 1 := by
          have := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], h1.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ h1
          rwa [Real.sin_pi_div_two] at this
        exact ⟨sq_pos_of_pos hsp, by nlinarith⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨Real.arcsin (Real.sqrt u), ⟨?_, ?_⟩, ?_⟩
        · exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hu0)
        · rw [Real.arcsin_lt_pi_div_two]
          rw [Real.sqrt_lt' zero_lt_one]; simpa using hu1
        · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg u])
            ((Real.sqrt_le_one.mpr hu1.le)), Real.sq_sqrt hu0.le]
    have hmono : MonotoneOn (fun θ : ℝ ↦ Real.sin θ ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) :=
      fun x hx y hy hxy ↦ by
        have hsin : Real.sin x ≤ Real.sin y :=
          Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩
            ⟨by linarith [Real.pi_pos, hy.1], hy.2.le⟩ hxy
        have hsx : 0 ≤ Real.sin x :=
          (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])).le
        nlinarith
    have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt (fun x : ℝ ↦ Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ)
          (Ioo 0 (Real.pi / 2)) θ := fun θ _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        have h : HasDerivAt (fun x : ℝ ↦ Real.sin x * Real.sin x)
            (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) θ :=
          (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
        convert h using 1
        · ext x; ring
        · ring
      exact hd.hasDerivWithinAt
    have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hderiv
      hmono (fun u ↦ ENNReal.ofReal (u ^ (s / 2 - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1)))
    rw [him, lintegral_Ioo_beta (by linarith : 0 < s / 2) (by norm_num : (0 : ℝ) < 1 / 2)] at hchg
    have hrew : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (2 * Real.sin θ * Real.cos θ) *
            ENNReal.ofReal ((Real.sin θ ^ 2) ^ (s / 2 - 1) *
              (1 - Real.sin θ ^ 2) ^ ((1 : ℝ) / 2 - 1)) =
          ENNReal.ofReal 2 * ENNReal.ofReal ((Real.sin θ) ^ (s - 1)) := fun θ hθ ↦ by
      have hsp : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
      have hcp : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      have hs1 : (Real.sin θ ^ 2) ^ (s / 2 - 1) = Real.sin θ ^ (s - 2) := by
        rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsp.le]
        congr 1; push_cast; ring
      have hc1 : (1 - Real.sin θ ^ 2) ^ ((1 : ℝ) / 2 - 1) = (Real.cos θ)⁻¹ := by
        rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcp.le,
          show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2 - 1) = -1 by push_cast; ring, Real.rpow_neg_one]
      have hsm : Real.sin θ * Real.sin θ ^ (s - 2) = Real.sin θ ^ (s - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (Real.sin θ)]
        rw [← Real.rpow_add hsp]; congr 1; ring
      rw [hs1, hc1]
      calc 2 * Real.sin θ * Real.cos θ * (Real.sin θ ^ (s - 2) * (Real.cos θ)⁻¹)
          = 2 * (Real.sin θ * Real.sin θ ^ (s - 2)) * (Real.cos θ * (Real.cos θ)⁻¹) := by ring
        _ = 2 * Real.sin θ ^ (s - 1) := by rw [hsm, mul_inv_cancel₀ hcp.ne', mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hrew,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
    have h2ne0 : ENNReal.ofReal (2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pos).ne'
    have h2top : ENNReal.ofReal (2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv :
        (∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sin θ) ^ (s - 1))) =
          (ENNReal.ofReal 2)⁻¹ *
            ENNReal.ofReal (Real.Gamma (s / 2) * Real.Gamma (1 / 2) /
              Real.Gamma (s / 2 + 1 / 2)) := by
      rw [hchg, ← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2top, one_mul]
    rw [hdiv, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      show s / 2 + (1 : ℝ) / 2 = (s + 1) / 2 by ring]
    ring
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj, hsymm, ← two_mul, hhalf,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  congr 1; field_simp

end Helpers

/-! ### Exact half-space extension formula and energy density -/

section HalfSpaceExtension

/-- Marginal integral of `(‖y'‖² + 1) ^ (-(m + 1 + s) / 2)` over `ℝ^m`:
`∫ y' : EuclideanSpace ℝ (Fin m), (‖y'‖² + 1) ^ (-(m + 1 + s) / 2) =
  π ^ (m / 2) * Γ((s + 1) / 2) / Γ((m + 1 + s) / 2)`. -/
private theorem integral_inv_sq_add_one_rpow (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ y' : EuclideanSpace ℝ (Fin m),
        ((‖y'‖ ^ 2 + 1) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹) =
      Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((s + 1) / 2) /
        Real.Gamma ((((m + 1 : ℕ) : ℝ) + s) / 2) := by
  have hs' : 0 < (s + 1) / 2 := by linarith
  have hnorm := TauCeti.RealFracSobolev.integral_fracPoissonKernel
    (E := EuclideanSpace ℝ (Fin m)) (s := (s + 1) / 2) (y := 1) hs' zero_lt_one
  have hpt : ∀ y' : EuclideanSpace ℝ (Fin m),
      TauCeti.RealFracSobolev.fracPoissonKernel ((s + 1) / 2) 1 y' =
        TauCeti.RealFracSobolev.fracPoissonConst m ((s + 1) / 2) *
          ((‖y'‖ ^ 2 + 1) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹ := fun y' ↦ by
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, finrank_euclideanSpace_fin,
      Real.one_rpow, mul_one, one_pow, div_eq_mul_inv]
    congr 3; push_cast; ring
  simp_rw [hpt] at hnorm
  rw [integral_const_mul] at hnorm
  have hc_pos : 0 < TauCeti.RealFracSobolev.fracPoissonConst m ((s + 1) / 2) :=
    TauCeti.RealFracSobolev.fracPoissonConst_pos m hs'
  have hinv : (∫ y' : EuclideanSpace ℝ (Fin m),
        ((‖y'‖ ^ 2 + 1) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹) =
      (TauCeti.RealFracSobolev.fracPoissonConst m ((s + 1) / 2))⁻¹ := by
    have := congrArg (fun z ↦ (TauCeti.RealFracSobolev.fracPoissonConst m ((s + 1) / 2))⁻¹ * z)
      hnorm
    simpa [inv_mul_cancel_left₀ hc_pos.ne'] using this
  rw [hinv, TauCeti.RealFracSobolev.fracPoissonConst_def, inv_div]
  congr 2; push_cast; ring

/-- The 1D profile difference
`∫_0^∞ ((τ - r)² + 1)^(-(1+s)/2) dr - ∫_0^∞ ((τ + r)² + 1)^(-(1+s)/2) dr` equals
`2 * csHalfSpaceProfile s τ`. -/
private theorem sub_setIntegral_Ioi_eq_two_mul_csHalfSpaceProfile {s : ℝ} (hs : 0 < s) (τ : ℝ) :
    (∫ r in Ioi (0 : ℝ), ((τ - r) ^ 2 + 1) ^ (-(1 + s) / 2)) -
        (∫ r in Ioi (0 : ℝ), ((τ + r) ^ 2 + 1) ^ (-(1 + s) / 2)) =
      2 * csHalfSpaceProfile s τ := by
  let φ : ℝ → ℝ := fun u ↦ (u ^ 2 + 1) ^ (-(1 + s) / 2)
  have hφ_int : Integrable φ volume := by
    have h1 := TauCeti.RealFracSobolev.integrable_fracPoissonKernel (E := ℝ)
      (s := s / 2) (y := 1) (half_pos hs) zero_lt_one
    have hc_ne : TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2) ≠ 0 :=
      (TauCeti.RealFracSobolev.fracPoissonConst_pos 1 (half_pos hs)).ne'
    refine (h1.const_mul (TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2))⁻¹).congr
      (.of_forall fun u ↦ ?_)
    dsimp only [φ]
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, Module.finrank_self, Nat.cast_one,
      Real.one_rpow, mul_one, one_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc',
      inv_mul_cancel₀ hc_ne, one_div,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ u ^ 2 + 1)]
    congr 1; ring
  have hφ_even : ∀ u : ℝ, φ (-u) = φ u := fun u ↦ by simp [φ]
  have hshift (c : ℝ) : (∫ r in Ioi (0 : ℝ), φ (r + c)) = ∫ u in Ioi c, φ u := by
    have hpre : (· + c) ⁻¹' Ioi c = Ioi (0 : ℝ) := by
      ext r; simp
    have hmp := measurePreserving_add_right (volume : Measure ℝ) c
    have hemb : MeasurableEmbedding (· + c) := (MeasurableEquiv.addRight c).measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb φ (Ioi c), hpre]
  have h1 : (∫ r in Ioi (0 : ℝ), ((τ - r) ^ 2 + 1) ^ (-(1 + s) / 2)) =
      ∫ u in Ioi (-τ), φ u := by
    have heq : (fun r : ℝ ↦ ((τ - r) ^ 2 + 1) ^ (-(1 + s) / 2)) = fun r ↦ φ (r + (-τ)) := by
      ext r; simp only [φ]; congr 2; ring
    rw [heq, hshift (-τ)]
  have h2 : (∫ r in Ioi (0 : ℝ), ((τ + r) ^ 2 + 1) ^ (-(1 + s) / 2)) =
      ∫ u in Ioi τ, φ u := by
    have heq : (fun r : ℝ ↦ ((τ + r) ^ 2 + 1) ^ (-(1 + s) / 2)) = fun r ↦ φ (r + τ) := by
      ext r; simp only [φ]; congr 2; ring
    rw [heq, hshift τ]
  rw [h1, h2]
  have hdiff : (∫ u in Ioi (-τ), φ u) - (∫ u in Ioi τ, φ u) = ∫ u in (-τ)..τ, φ u := by
    have hsplit_le (a b : ℝ) (hab : a ≤ b) :
        (∫ u in Ioi a, φ u) - (∫ u in Ioi b, φ u) = ∫ u in a..b, φ u := by
      have hunion : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hab).symm
      have hdisj : Disjoint (Ioc a b) (Ioi b) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi hφ_int.integrableOn
        hφ_int.integrableOn, add_sub_cancel_right, ← intervalIntegral.integral_of_le hab]
    rcases le_total (-τ) τ with hle | hle
    · exact hsplit_le (-τ) τ hle
    · rw [intervalIntegral.integral_symm, ← hsplit_le τ (-τ) hle]; ring
  rw [hdiff, ← intervalIntegral.integral_add_adjacent_intervals
    (a := -τ) (b := 0) (c := τ) hφ_int.intervalIntegrable hφ_int.intervalIntegrable]
  have hleft : (∫ u in (-τ)..0, φ u) = ∫ u in (0 : ℝ)..τ, φ u := by
    have hneg := intervalIntegral.integral_comp_neg (a := -τ) (b := 0) φ
    simp only [neg_zero, neg_neg, hφ_even] at hneg
    exact hneg
  rw [hleft, ← two_mul, csHalfSpaceProfile_def]

/-- **Exact half-space Caffarelli–Silvestre extension formula**: for `s > 0`,
`x : EuclideanSpace ℝ (Fin (m + 1))`, and `t > 0`,
`U_{ℝ^{m+1}_+}(x, t) = -(2 * Γ((s + 1) / 2) / (π ^ (1 / 2) * Γ(s / 2))) * h(x_m / t)`. -/
theorem csSetExtension_stdHalfSpace_eq (m : ℕ) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin (m + 1))) {t : ℝ} (ht : 0 < t) :
    csSetExtension s (stdHalfSpace m) x t =
      -(2 * Real.Gamma ((s + 1) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2))) *
        csHalfSpaceProfile s (x (Fin.last m) / t) := by
  rw [csSetExtension_def, TauCeti.RealFracSobolev.csPoissonExtension_def]
  set H := stdHalfSpace m
  have hmp : MeasurePreserving (splitLastMeasEquiv m) volume (volume.prod volume) :=
    measurePreserving_splitLastMeasEquiv m
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t
            (x - (splitLastMeasEquiv m).symm p) *
          signedIndicator H ((splitLastMeasEquiv m).symm p))
      (volume.prod volume) := by
    have hmem := memWeightedLs_signedIndicator (E := EuclideanSpace ℝ (Fin (m + 1))) hs
      (measurableSet_stdHalfSpace m).nullMeasurableSet
    have hintE := TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul
      (half_pos hs) ht hmem x
    have hcomp := (hmp.symm.integrable_comp_emb (splitLastMeasEquiv m).symm.measurableEmbedding).mpr
      hintE
    simpa [Function.comp_def] using hcomp
  have hrew : (∫ y : EuclideanSpace ℝ (Fin (m + 1)),
      TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (x - y) * signedIndicator H y) =
      ∫ z : ℝ, ∫ y' : EuclideanSpace ℝ (Fin m),
        TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t
            (x - (splitLastMeasEquiv m).symm (y', z)) *
          signedIndicator H ((splitLastMeasEquiv m).symm (y', z)) := by
    rw [← hmp.symm.integral_comp (splitLastMeasEquiv m).symm.measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (x - y) * signedIndicator H y),
      integral_prod_symm _ hint_prod]
  rw [hrew]
  -- Evaluate the inner integral over `y' ∈ ℝ^m` explicitly for every `z : ℝ`.
  set c_n : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (m + 1) (s / 2)
  set I_m : ℝ := Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((s + 1) / 2) /
      Real.Gamma ((((m + 1 : ℕ) : ℝ) + s) / 2)
  have hinner : ∀ z : ℝ,
      (∫ y' : EuclideanSpace ℝ (Fin m),
          TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t
              (x - (splitLastMeasEquiv m).symm (y', z)) *
            signedIndicator H ((splitLastMeasEquiv m).symm (y', z))) =
        (c_n * I_m * t ^ s) *
          ((if 0 < z then (-1 : ℝ) else 1) *
            ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) := fun z ↦ by
    have hsign : ∀ y' : EuclideanSpace ℝ (Fin m),
        signedIndicator H ((splitLastMeasEquiv m).symm (y', z)) =
          if 0 < z then (-1 : ℝ) else 1 := fun y' ↦ by
      by_cases hz : 0 < z <;> simp [H, mem_stdHalfSpace, splitLastMeasEquiv_symm_apply_last, hz]
    have hnorm : ∀ y' : EuclideanSpace ℝ (Fin m),
        ‖x - (splitLastMeasEquiv m).symm (y', z)‖ ^ 2 =
          ‖(splitLastMeasEquiv m x).1 - y'‖ ^ 2 + (x (Fin.last m) - z) ^ 2 := fun y' ↦ by
      rw [splitLastMeasEquiv_norm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, splitLastMeasEquiv_apply_fst, splitLastMeasEquiv_apply_snd,
        splitLastMeasEquiv_symm_apply_castSucc, splitLastMeasEquiv_symm_apply_last]
    set A : ℝ := Real.sqrt ((x (Fin.last m) - z) ^ 2 + t ^ 2)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
    have hAsq : A ^ 2 = (x (Fin.last m) - z) ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hpt : ∀ y' : EuclideanSpace ℝ (Fin m),
        TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t
            (x - (splitLastMeasEquiv m).symm (y', z)) *
          signedIndicator H ((splitLastMeasEquiv m).symm (y', z)) =
          (c_n * t ^ s * (if 0 < z then (-1 : ℝ) else 1)) *
            ((‖(splitLastMeasEquiv m x).1 - y'‖ ^ 2 + A ^ 2) ^
              ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹ := fun y' ↦ by
      rw [hsign y', TauCeti.RealFracSobolev.fracPoissonKernel_def, finrank_euclideanSpace_fin,
        hnorm y', show 2 * (s / 2) = s by ring, div_eq_mul_inv, add_assoc, ← hAsq]
      dsimp only [c_n]; ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_sub_left_eq_self
        (fun w : EuclideanSpace ℝ (Fin m) ↦
          ((‖w‖ ^ 2 + A ^ 2) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹)
        volume (splitLastMeasEquiv m x).1]
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (fun w : EuclideanSpace ℝ (Fin m) ↦
        ((‖w‖ ^ 2 + A ^ 2) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹) A
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hA_pos m)), smul_eq_mul]
      at hscale
    have hI : (∫ w : EuclideanSpace ℝ (Fin m),
          ((‖w‖ ^ 2 + A ^ 2) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹) =
        A ^ (-(1 + s)) * I_m := by
      have hsc2 : (∫ w : EuclideanSpace ℝ (Fin m),
            ((‖w‖ ^ 2 + A ^ 2) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹) =
          A ^ m * ∫ u : EuclideanSpace ℝ (Fin m),
            ((‖A • u‖ ^ 2 + A ^ 2) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹ := by
        rw [hscale, mul_inv_cancel_left₀ (pow_pos hA_pos m).ne']
      rw [hsc2]
      have hfact : ∀ u : EuclideanSpace ℝ (Fin m),
          ((‖A • u‖ ^ 2 + A ^ 2) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹ =
            A ^ (-((((m + 1 : ℕ) : ℝ) + s))) *
              ((‖u‖ ^ 2 + 1) ^ ((((m + 1 : ℕ) : ℝ) + s) / 2))⁻¹ := fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg hA_pos.le, mul_pow,
          show A ^ 2 * ‖u‖ ^ 2 + A ^ 2 = A ^ 2 * (‖u‖ ^ 2 + 1) by ring,
          Real.mul_rpow (sq_nonneg A) (by positivity), mul_inv,
          ← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le,
          show ((2 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + s) / 2) = (((m + 1 : ℕ) : ℝ) + s) by
            push_cast; ring,
          ← Real.rpow_neg hA_pos.le]
      simp_rw [hfact]
      rw [integral_const_mul, integral_inv_sq_add_one_rpow m hs, ← mul_assoc,
        ← Real.rpow_natCast A m, ← Real.rpow_add hA_pos]
      congr 2; push_cast; ring
    rw [hI]
    have hArpow : A ^ (-(1 + s)) = ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2) := by
      dsimp only [A]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hArpow]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  -- Split the `z`-integral into `z > 0` (sign `-1`) and `z ≤ 0` (sign `+1`), then scale by `t`.
  have h1d_int : Integrable (fun z : ℝ ↦ ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2))
      volume := by
    have h1 := TauCeti.RealFracSobolev.integrable_fracPoissonKernel (E := ℝ)
      (s := s / 2) (y := t) (half_pos hs) ht
    have htr := h1.comp_sub_left (x (Fin.last m))
    have hc_ne : TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2) * t ^ s ≠ 0 :=
      mul_ne_zero (TauCeti.RealFracSobolev.fracPoissonConst_pos 1 (half_pos hs)).ne'
        (Real.rpow_pos_of_pos ht s).ne'
    refine (htr.const_mul (TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2) * t ^ s)⁻¹).congr
      (.of_forall fun z ↦ ?_)
    dsimp only
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, Module.finrank_self, Nat.cast_one,
      Real.norm_eq_abs, sq_abs, show 2 * (s / 2) = s by ring, mul_div_assoc',
      inv_mul_cancel₀ hc_ne, one_div,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (x (Fin.last m) - z) ^ 2 + t ^ 2)]
    congr 1; ring
  have hsplit_z :
      (∫ z : ℝ, (if 0 < z then (-1 : ℝ) else 1) *
          ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
        (∫ z in Iic (0 : ℝ), ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) -
          (∫ z in Ioi (0 : ℝ), ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) := by
    have hint_sgn : Integrable
        (fun z : ℝ ↦ (if 0 < z then (-1 : ℝ) else 1) *
          ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) volume := by
      refine h1d_int.mono' ?_ (.of_forall fun z ↦ ?_)
      · exact ((measurable_const.ite measurableSet_Ioi measurable_const).aestronglyMeasurable.mul
          h1d_int.aestronglyMeasurable)
      · have hnn : 0 ≤ ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2) :=
          Real.rpow_nonneg (by positivity) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        by_cases hz : 0 < z <;> simp [hz]
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := compl_Ioi
    rw [← integral_add_compl measurableSet_Ioi hint_sgn, hcompl]
    have hpos : (∫ z in Ioi (0 : ℝ), (if 0 < z then (-1 : ℝ) else 1) *
          ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
        -(∫ z in Ioi (0 : ℝ), ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hz' : 0 < z := hz
      simp [hz']
    have hnonpos : (∫ z in Iic (0 : ℝ), (if 0 < z then (-1 : ℝ) else 1) *
          ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
        ∫ z in Iic (0 : ℝ), ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2) := by
      refine setIntegral_congr_fun measurableSet_Iic fun z hz ↦ ?_
      have hz' : ¬ 0 < z := not_lt.mpr hz
      simp [hz']
    rw [hpos, hnonpos]; ring
  rw [hsplit_z]
  -- Reflect `Iic 0` to `Ioi 0` via `z ↦ -z`.
  have hrefl : (∫ z in Iic (0 : ℝ), ((x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
      ∫ z in Ioi (0 : ℝ), ((x (Fin.last m) + z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2) := by
    have hIic_Iio : Iic (0 : ℝ) =ᵐ[volume] Iio (0 : ℝ) := Iio_ae_eq_Iic.symm
    rw [setIntegral_congr_set hIic_Iio]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
      ext z; simp
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb _ (Iio (0 : ℝ)), hpre]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by simp [sub_neg_eq_add]
  rw [hrefl]
  -- Rescale both `Ioi 0` integrals by `z = t * r`.
  have hscale_Ioi (a : ℝ) :
      (∫ z in Ioi (0 : ℝ), ((a - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
        t ^ (-s) * ∫ r in Ioi (0 : ℝ), ((a / t - r) ^ 2 + 1) ^ (-(1 + s) / 2) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun z : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ ((a - w) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) z)
      t
    rw [abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at hcomp
    have hind_eq : ∀ r : ℝ,
        (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ ((a - w) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) (t * r) =
          (Ioi (0 : ℝ)).indicator
            (fun w : ℝ ↦ ((a - t * w) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) r := fun r ↦ by
      have hiff : t * r ∈ Ioi (0 : ℝ) ↔ r ∈ Ioi (0 : ℝ) := by
        simpa [mem_Ioi] using mul_pos_iff_of_pos_left ht
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem (hiff.mpr hr), indicator_of_mem hr]
      · rw [indicator_of_notMem (mt hiff.mp hr), indicator_of_notMem hr]
    simp_rw [hind_eq] at hcomp
    rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at hcomp
    have h1 : (∫ z in Ioi (0 : ℝ), ((a - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
        t * ∫ r in Ioi (0 : ℝ), ((a - t * r) ^ 2 + t ^ 2) ^ (-(1 + s) / 2) := by
      have := congrArg (fun v ↦ t * v) hcomp
      simpa [mul_inv_cancel_left₀ ht.ne'] using this.symm
    rw [h1]
    have hpt : ∀ r : ℝ, ((a - t * r) ^ 2 + t ^ 2) ^ (-(1 + s) / 2) =
        t ^ (-(1 + s)) * ((a / t - r) ^ 2 + 1) ^ (-(1 + s) / 2) := fun r ↦ by
      have hsq : (a - t * r) ^ 2 + t ^ 2 = t ^ 2 * ((a / t - r) ^ 2 + 1) := by
        field_simp [ht.ne']
      rw [hsq, Real.mul_rpow (sq_nonneg t) (by positivity),
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      congr 2; push_cast; ring
    simp_rw [hpt]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; congr 1; ring
  have hscale_pos : (∫ z in Ioi (0 : ℝ), ((x (Fin.last m) + z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
      t ^ (-s) * ∫ r in Ioi (0 : ℝ), ((x (Fin.last m) / t + r) ^ 2 + 1) ^ (-(1 + s) / 2) := by
    have h := hscale_Ioi (-x (Fin.last m))
    have hL : (fun z : ℝ ↦ ((-x (Fin.last m) - z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) =
        fun z ↦ ((x (Fin.last m) + z) ^ 2 + t ^ 2) ^ (-(1 + s) / 2) := by
      ext z; congr 2; ring
    have hR : (fun r : ℝ ↦ ((-x (Fin.last m) / t - r) ^ 2 + 1) ^ (-(1 + s) / 2)) =
        fun r ↦ ((x (Fin.last m) / t + r) ^ 2 + 1) ^ (-(1 + s) / 2) := by
      ext r; congr 2; ring
    rw [hL, hR] at h; exact h
  rw [hscale_pos, hscale_Ioi (x (Fin.last m)), ← mul_sub,
    show (∫ r in Ioi (0 : ℝ), ((x (Fin.last m) / t + r) ^ 2 + 1) ^ (-(1 + s) / 2)) -
          (∫ r in Ioi (0 : ℝ), ((x (Fin.last m) / t - r) ^ 2 + 1) ^ (-(1 + s) / 2)) =
        -((∫ r in Ioi (0 : ℝ), ((x (Fin.last m) / t - r) ^ 2 + 1) ^ (-(1 + s) / 2)) -
          (∫ r in Ioi (0 : ℝ), ((x (Fin.last m) / t + r) ^ 2 + 1) ^ (-(1 + s) / 2))) by ring,
    sub_setIntegral_Ioi_eq_two_mul_csHalfSpaceProfile hs (x (Fin.last m) / t)]
  -- Simplify the scalar prefactor `c_n * I_m * t^s * t^(-s) * (-2)`.
  have ht_cancel : t ^ s * t ^ (-s) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hconst : c_n * I_m =
      Real.Gamma ((s + 1) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2)) := by
    dsimp only [c_n, I_m]
    rw [TauCeti.RealFracSobolev.fracPoissonConst_def]
    have hpi : Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) =
        Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; push_cast; ring
    have hg_eq : ((m + 1 : ℕ) : ℝ) / 2 + s / 2 = (((m + 1 : ℕ) : ℝ) + s) / 2 := by ring
    have hg_ne : Real.Gamma ((((m + 1 : ℕ) : ℝ) + s) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi_m_ne : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hpi_half_ne : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hgs_ne : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hs)).ne'
    rw [hg_eq, hpi]
    field_simp [hg_ne, hpi_m_ne, hpi_half_ne, hgs_ne]
  calc c_n * I_m * t ^ s * (t ^ (-s) * -(2 * csHalfSpaceProfile s (x (Fin.last m) / t)))
      = -(2 * (c_n * I_m)) * (t ^ s * t ^ (-s)) * csHalfSpaceProfile s (x (Fin.last m) / t) := by
        ring
    _ = -(2 * Real.Gamma ((s + 1) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2))) *
          csHalfSpaceProfile s (x (Fin.last m) / t) := by
        rw [ht_cancel, mul_one, hconst]; ring

/-- **Exact weighted energy density** of `U_{ℝ^{m+1}_+}` for `s > 0` and `t > 0`:
`csEnergyDensity s (signedIndicator (stdHalfSpace m)) x t =
  (2 * Γ((s + 1) / 2) / (π ^ (1 / 2) * Γ(s / 2))) ^ 2 *
    t ^ (s - 1) / (x (Fin.last m) ^ 2 + t ^ 2) ^ s`. -/
theorem csEnergyDensity_stdHalfSpace_eq (m : ℕ) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin (m + 1))) {t : ℝ} (ht : 0 < t) :
    csEnergyDensity s (signedIndicator (stdHalfSpace m)) x t =
      (2 * Real.Gamma ((s + 1) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2))) ^ 2 *
        t ^ (s - 1) / (x (Fin.last m) ^ 2 + t ^ 2) ^ s := by
  set aTilde : ℝ := 2 * Real.Gamma ((s + 1) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2))
  set xLast : ℝ := x (Fin.last m)
  have hU_eq : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ∀ τ : ℝ, 0 < τ →
      TauCeti.RealFracSobolev.csPoissonExtension (s / 2) (signedIndicator (stdHalfSpace m)) y τ =
        -aTilde * csHalfSpaceProfile s (y (Fin.last m) / τ) := fun y τ hτ ↦ by
    simpa [csSetExtension_def, aTilde] using csSetExtension_stdHalfSpace_eq m hs y hτ
  -- Compute the spatial Fréchet derivative `fderiv ℝ (U · t) x`.
  let projLast : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)
  have hproj_norm : ‖projLast‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      simpa [projLast] using PiLp.norm_apply_le y (Fin.last m)
    · have h1 := projLast.le_opNorm (EuclideanSpace.single (Fin.last m) (1 : ℝ))
      simpa [projLast, PiLp.single_apply, PiLp.norm_single] using h1
  have hspatial_fderiv :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
            (signedIndicator (stdHalfSpace m)) y t)
        ((-aTilde * (((xLast / t) ^ 2 + 1) ^ (-(1 + s) / 2) * t⁻¹)) • projLast) x := by
    have hfun :
        (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
            TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
              (signedIndicator (stdHalfSpace m)) y t) =
          fun y ↦ -aTilde * csHalfSpaceProfile s (t⁻¹ * projLast y) := by
      ext y; rw [hU_eq y t ht, div_eq_inv_mul]; rfl
    rw [hfun]
    have h1 : HasFDerivAt (fun y ↦ t⁻¹ * projLast y) (t⁻¹ • projLast) x :=
      projLast.hasFDerivAt.const_mul t⁻¹
    have h2 := (hasDerivAt_csHalfSpaceProfile s (t⁻¹ * projLast x)).comp_hasFDerivAt x h1
    have h3 := h2.const_mul (-aTilde)
    have hclm :
        (-aTilde • ((t⁻¹ * projLast x) ^ 2 + 1) ^ (-(1 + s) / 2) • t⁻¹ • projLast) =
          (-aTilde * (((xLast / t) ^ 2 + 1) ^ (-(1 + s) / 2) * t⁻¹)) • projLast := by
      have hpx : projLast x = xLast := rfl
      ext y
      simp only [smul_apply, smul_eq_mul, hpx, div_eq_inv_mul]
      ring
    exact hclm ▸ h3
  -- Compute the vertical derivative `deriv (U x ·) t`.
  have hvertical_deriv :
      HasDerivAt
        (fun τ : ℝ ↦
          TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
            (signedIndicator (stdHalfSpace m)) x τ)
        (-aTilde * (((xLast / t) ^ 2 + 1) ^ (-(1 + s) / 2) * (-xLast / t ^ 2))) t := by
    have hev :
        (fun τ : ℝ ↦
            TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
              (signedIndicator (stdHalfSpace m)) x τ) =ᶠ[𝓝 t]
          fun τ ↦ -aTilde * csHalfSpaceProfile s (xLast / τ) := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      exact hU_eq x τ hτ
    have hdiv : HasDerivAt (fun τ : ℝ ↦ xLast / τ) (-xLast / t ^ 2) t := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht.ne').const_mul xLast
    exact (((hasDerivAt_csHalfSpaceProfile s (xLast / t)).comp t hdiv).const_mul
      (-aTilde)).congr_of_eventuallyEq hev
  rw [csEnergyDensity_def, hspatial_fderiv.fderiv, hvertical_deriv.deriv, norm_smul, hproj_norm,
    mul_one, Real.norm_eq_abs, sq_abs]
  have hden_pos : 0 < xLast ^ 2 + t ^ 2 := by positivity
  have hprof : ((xLast / t) ^ 2 + 1) ^ (-(1 + s) / 2) =
      t ^ (1 + s) * (xLast ^ 2 + t ^ 2) ^ (-(1 + s) / 2) := by
    have hsq : (xLast / t) ^ 2 + 1 = (t ^ 2)⁻¹ * (xLast ^ 2 + t ^ 2) := by field_simp [ht.ne']
    rw [hsq, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg t)) hden_pos.le,
      Real.inv_rpow (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
      show ((2 : ℕ) : ℝ) * (-(1 + s) / 2) = -(1 + s) by push_cast; ring,
      Real.rpow_neg ht.le, inv_inv]
  rw [hprof]
  have hsq_pow : ((xLast ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) ^ 2 =
      (xLast ^ 2 + t ^ 2) ^ (-(1 + s)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le]
    congr 1; push_cast; ring
  have hsum_sq :
      (-aTilde * (t ^ (1 + s) * (xLast ^ 2 + t ^ 2) ^ (-(1 + s) / 2) * t⁻¹)) ^ 2 +
          (-aTilde * (t ^ (1 + s) * (xLast ^ 2 + t ^ 2) ^ (-(1 + s) / 2) * (-xLast / t ^ 2))) ^ 2 =
        aTilde ^ 2 * (t ^ (2 * s - 2) * (xLast ^ 2 + t ^ 2) ^ (-s)) := by
    have h1 : (t ^ (1 + s)) ^ 2 * (t⁻¹ ^ 2 + (-xLast / t ^ 2) ^ 2) =
        t ^ (2 * s - 2) * (xLast ^ 2 + t ^ 2) := by
      have ht2 : (t ^ (1 + s)) ^ 2 = t ^ (2 + 2 * s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
      have ht_ratio : t ^ (2 + 2 * s) / t ^ 4 = t ^ (2 * s - 2) := by
        rw [← Real.rpow_natCast t 4, ← Real.rpow_sub ht]; congr 1; push_cast; ring
      rw [ht2, ← ht_ratio]
      field_simp [ht.ne']
      ring
    have h2 : (xLast ^ 2 + t ^ 2) ^ (-(1 + s)) * (xLast ^ 2 + t ^ 2) =
        (xLast ^ 2 + t ^ 2) ^ (-s) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (xLast ^ 2 + t ^ 2)]
      rw [← Real.rpow_add hden_pos]; congr 1; ring
    calc (-aTilde * (t ^ (1 + s) * (xLast ^ 2 + t ^ 2) ^ (-(1 + s) / 2) * t⁻¹)) ^ 2 +
            (-aTilde * (t ^ (1 + s) * (xLast ^ 2 + t ^ 2) ^ (-(1 + s) / 2) * (-xLast / t ^ 2))) ^ 2
        = aTilde ^ 2 * (((xLast ^ 2 + t ^ 2) ^ (-(1 + s) / 2)) ^ 2 *
            ((t ^ (1 + s)) ^ 2 * (t⁻¹ ^ 2 + (-xLast / t ^ 2) ^ 2))) := by ring
      _ = aTilde ^ 2 * ((xLast ^ 2 + t ^ 2) ^ (-(1 + s)) *
            (t ^ (2 * s - 2) * (xLast ^ 2 + t ^ 2))) := by rw [hsq_pow, h1]
      _ = aTilde ^ 2 * (t ^ (2 * s - 2) *
            ((xLast ^ 2 + t ^ 2) ^ (-(1 + s)) * (xLast ^ 2 + t ^ 2))) := by ring
      _ = aTilde ^ 2 * (t ^ (2 * s - 2) * (xLast ^ 2 + t ^ 2) ^ (-s)) := by rw [h2]
  rw [hsum_sq, Real.rpow_neg hden_pos.le, ← div_eq_mul_inv]
  have ht_comb : t ^ (1 - s) * t ^ (2 * s - 2) = t ^ (s - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc t ^ (1 - s) * (aTilde ^ 2 * (t ^ (2 * s - 2) / (xLast ^ 2 + t ^ 2) ^ s))
      = aTilde ^ 2 * (t ^ (1 - s) * t ^ (2 * s - 2)) / (xLast ^ 2 + t ^ 2) ^ s := by ring
    _ = aTilde ^ 2 * t ^ (s - 1) / (xLast ^ 2 + t ^ 2) ^ s := by rw [ht_comb]

end HalfSpaceExtension

/-! ### Exact evaluation of `Φ_{ℝ^n_+, 0}(1)` and arbitrary half-spaces -/

section HalfSpacePhi

/-- **Exact evaluation of `Φ_{ℝ^{m + 1}_+, 0}(1)`**: for every `m : ℕ` and `s ∈ (0, 1)`,
`csPhi s (stdHalfSpace m) 0 1 = ENNReal.ofReal (csHalfSpacePhiConst (m + 1) s)`. -/
theorem csPhi_stdHalfSpace_eq (m : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    csPhi s (stdHalfSpace m) 0 1 = ENNReal.ofReal (csHalfSpacePhiConst (m + 1) s) := by
  set aTilde : ℝ := 2 * Real.Gamma ((s + 1) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2))
  set ω_m : ℝ := Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)
  rw [csPhi_def, csExtensionEnergyBall_def, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
  -- Replace `csEnergyDensity` by its explicit formula on `upperHalfBall 0 1`.
  have hcongr :
      (∫⁻ p in upperHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ENNReal.ofReal (csEnergyDensity s (signedIndicator (stdHalfSpace m)) p.1 p.2)
        ∂(volume.prod volume)) =
        ENNReal.ofReal (aTilde ^ 2) *
          ∫⁻ p in upperHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            ENNReal.ofReal (p.2 ^ (s - 1) / (p.1 (Fin.last m) ^ 2 + p.2 ^ 2) ^ s)
          ∂(volume.prod volume) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_upperHalfBall 0 1) fun p hp ↦ ?_
    rw [csEnergyDensity_stdHalfSpace_eq m hs₀ p.1 hp.2, mul_div_assoc,
      ENNReal.ofReal_mul (sq_nonneg aTilde)]
  rw [hcongr]
  -- Split `(x, t) ∈ ℝ^{m+1} × ℝ` into `(y', (z, t)) ∈ ℝ^m × (ℝ × ℝ)` via `splitLastMeasEquiv`.
  let e : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin m) × (ℝ × ℝ)) :=
    ((splitLastMeasEquiv m).prodCongr (MeasurableEquiv.refl ℝ)).trans (MeasurableEquiv.prodAssoc)
  have hmp_e : MeasurePreserving e (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (measurePreserving_prodAssoc volume volume volume).comp
      ((measurePreserving_splitLastMeasEquiv m).prod (MeasurePreserving.id volume))
  set B2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ 0 < q.2}
  have hB2_meas : MeasurableSet B2 :=
    ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)).measurableSet
  set S : Set (EuclideanSpace ℝ (Fin m) × (ℝ × ℝ)) :=
    {p | ‖p.1‖ ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ∧ 0 < p.2.2}
  have hS_meas : MeasurableSet S :=
    ((isOpen_lt
        ((((continuous_norm.comp continuous_fst).pow 2).add
          ((continuous_fst.comp continuous_snd).pow 2)).add
          ((continuous_snd.comp continuous_snd).pow 2))
        continuous_const).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))).measurableSet
  have he_apply : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ),
      e (x, t) = ((splitLastMeasEquiv m x).1, (splitLastMeasEquiv m x).2, t) := fun _ _ ↦ rfl
  have hpre : e ⁻¹' S = upperHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    ext ⟨x, t⟩
    simp only [mem_preimage, he_apply, mem_upperHalfBall, sub_zero, one_pow, S, mem_ofPred_eq,
      splitLastMeasEquiv_norm_sq]
  have hsplit_int :
      (∫⁻ p in upperHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ENNReal.ofReal (p.2 ^ (s - 1) / (p.1 (Fin.last m) ^ 2 + p.2 ^ 2) ^ s)
        ∂(volume.prod volume)) =
        ∫⁻ q in B2,
          ENNReal.ofReal (ω_m * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ ((m : ℝ) / 2)) *
            ENNReal.ofReal (q.2 ^ (s - 1) / (q.1 ^ 2 + q.2 ^ 2) ^ s)
        ∂(volume.prod volume) := by
    have hcomp := hmp_e.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ) ↦
        ENNReal.ofReal (p.2.2 ^ (s - 1) / (p.2.1 ^ 2 + p.2.2 ^ 2) ^ s)) S
    rw [hpre] at hcomp
    have hpt_e : ∀ p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ,
        (e p).2.2 ^ (s - 1) / ((e p).2.1 ^ 2 + (e p).2.2 ^ 2) ^ s =
          p.2 ^ (s - 1) / (p.1 (Fin.last m) ^ 2 + p.2 ^ 2) ^ s := fun ⟨x, t⟩ ↦ by
      rw [he_apply, splitLastMeasEquiv_apply_snd]
    simp_rw [hpt_e] at hcomp
    rw [hcomp, ← lintegral_indicator hS_meas]
    have hmeas_ind : Measurable
        (S.indicator fun p : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ) ↦
          ENNReal.ofReal (p.2.2 ^ (s - 1) / (p.2.1 ^ 2 + p.2.2 ^ 2) ^ s)) := by
      refine Measurable.indicator ?_ hS_meas
      refine ENNReal.measurable_ofReal.comp ?_
      exact ((measurable_snd.comp measurable_snd).pow_const _).div
        ((((measurable_fst.comp measurable_snd).pow_const 2).add
          ((measurable_snd.comp measurable_snd).pow_const 2)).pow_const _)
    rw [lintegral_prod_symm _ hmeas_ind.aemeasurable, ← lintegral_indicator hB2_meas]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ B2
    · rw [indicator_of_mem hq]
      have hr_pos : 0 < Real.sqrt (1 - (q.1 ^ 2 + q.2 ^ 2)) :=
        Real.sqrt_pos.mpr (sub_pos.mpr hq.1)
      have hslice : ∀ y' : EuclideanSpace ℝ (Fin m),
          S.indicator (fun p : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ) ↦
              ENNReal.ofReal (p.2.2 ^ (s - 1) / (p.2.1 ^ 2 + p.2.2 ^ 2) ^ s)) (y', q) =
            (Metric.ball (0 : EuclideanSpace ℝ (Fin m))
              (Real.sqrt (1 - (q.1 ^ 2 + q.2 ^ 2)))).indicator
              (fun _ ↦ ENNReal.ofReal (q.2 ^ (s - 1) / (q.1 ^ 2 + q.2 ^ 2) ^ s)) y' := fun y' ↦ by
        have hmem_iff : (y', q) ∈ S ↔
            y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m))
              (Real.sqrt (1 - (q.1 ^ 2 + q.2 ^ 2))) := by
          simp only [S, mem_ofPred_eq, mem_ball_zero_iff, hq.2, and_true]
          rw [Real.lt_sqrt (norm_nonneg y')]
          constructor <;> intro h <;> linarith
        by_cases hy : (y', q) ∈ S
        · rw [indicator_of_mem hy, indicator_of_mem (hmem_iff.mp hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem_iff.mpr hy)]
      simp_rw [hslice]
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
        volume_ball_euclideanSpace_fin m hr_pos, mul_comm]
      congr 1
      have hpow : Real.sqrt (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ m =
          (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ ((m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m,
          ← Real.rpow_mul (sub_pos.mpr hq.1).le, show (1 : ℝ) / 2 * (m : ℝ) = (m : ℝ) / 2 by ring]
      rw [hpow, mul_comm]
    · rw [indicator_of_notMem hq]
      have hzero : ∀ y' : EuclideanSpace ℝ (Fin m),
          S.indicator (fun p : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ) ↦
              ENNReal.ofReal (p.2.2 ^ (s - 1) / (p.2.1 ^ 2 + p.2.2 ^ 2) ^ s)) (y', q) = 0 :=
        fun y' ↦ indicator_of_notMem (fun (hy : (y', q) ∈ S) ↦
          hq ⟨by linarith [sq_nonneg ‖y'‖, hy.1], hy.2⟩) _
      simp_rw [hzero, lintegral_zero]
  rw [hsplit_int]
  -- Evaluate the 2D upper half-disc integral in polar coordinates.
  have hpolar :
      (∫⁻ q in B2,
          ENNReal.ofReal (ω_m * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ ((m : ℝ) / 2)) *
            ENNReal.ofReal (q.2 ^ (s - 1) / (q.1 ^ 2 + q.2 ^ 2) ^ s)
        ∂(volume.prod volume)) =
        ENNReal.ofReal ω_m *
          ((∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s) * (1 - r ^ 2) ^ ((m : ℝ) / 2))) *
            (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (s - 1)))) := by
    rw [← lintegral_indicator hB2_meas,
      show (volume : Measure ℝ).prod (volume : Measure ℝ) = volume from rfl,
      ← lintegral_comp_polarCoord_symm]
    have hpt_pol : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 •
            B2.indicator (fun q : ℝ × ℝ ↦
              ENNReal.ofReal (ω_m * (1 - (q.1 ^ 2 + q.2 ^ 2)) ^ ((m : ℝ) / 2)) *
                ENNReal.ofReal (q.2 ^ (s - 1) / (q.1 ^ 2 + q.2 ^ 2) ^ s))
              (polarCoord.symm p) =
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi).indicator
            (fun p : ℝ × ℝ ↦
              ENNReal.ofReal ω_m *
                (ENNReal.ofReal (p.1 ^ (-s) * (1 - p.1 ^ 2) ^ ((m : ℝ) / 2)) *
                  ENNReal.ofReal ((Real.sin p.2) ^ (s - 1)))) p := fun ⟨r, θ⟩ hp ↦ by
      have hr0 : 0 < r := hp.1
      have hθ_range : θ ∈ Ioo (-Real.pi) Real.pi := hp.2
      have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmem_iff : polarCoord.symm (r, θ) ∈ B2 ↔
          (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi := by
        simp only [polarCoord_symm_apply, B2, mem_ofPred_eq, hcs, mem_prod, mem_Ioo, hr0, true_and,
          hθ_range.2, and_true]
        constructor
        · rintro ⟨hr2, hrsin⟩
          have hr1 : r < 1 := by nlinarith
          have hsin_pos : 0 < Real.sin θ := (mul_pos_iff_of_pos_left hr0).mp hrsin
          have hθ0 : 0 < θ := by
            by_contra hle
            push Not at hle
            have hsin_nonpos : Real.sin θ ≤ 0 := by
              have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
                (by linarith [hθ_range.1])
              rw [Real.sin_neg] at this; linarith
            linarith
          exact ⟨hr1, hθ0⟩
        · rintro ⟨hr1, hθ0⟩
          exact ⟨by nlinarith, mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ_range.2)⟩
      by_cases hmem : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi
      · rw [indicator_of_mem (hmem_iff.mpr hmem), indicator_of_mem hmem]
        simp only [polarCoord_symm_apply, hcs, smul_eq_mul]
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hmem.2.1 hmem.2.2
        have h1r : 0 < 1 - r ^ 2 := by nlinarith [hmem.1.1, hmem.1.2]
        have hω_nn : 0 ≤ ω_m := by
          dsimp only [ω_m]
          have := Real.Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) / 2 + 1)
          positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr0.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hω_nn]
        congr 1
        have hr2s : (r ^ 2) ^ s = r ^ (2 * s) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; congr 1
        rw [Real.mul_rpow hr0.le hsin_pos.le, hr2s]
        have hr_comb : r * (r ^ (s - 1) / r ^ (2 * s)) = r ^ (-s) := by
          rw [← Real.rpow_sub hr0]
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr0]; congr 1; ring
        calc r * (ω_m * (1 - r ^ 2) ^ ((m : ℝ) / 2) *
              (r ^ (s - 1) * Real.sin θ ^ (s - 1) / r ^ (2 * s)))
            = ω_m * ((r * (r ^ (s - 1) / r ^ (2 * s))) * (1 - r ^ 2) ^ ((m : ℝ) / 2) *
                Real.sin θ ^ (s - 1)) := by ring
          _ = ω_m * (r ^ (-s) * (1 - r ^ 2) ^ ((m : ℝ) / 2) * Real.sin θ ^ (s - 1)) := by
              rw [hr_comb]
      · rw [indicator_of_notMem (mt hmem_iff.mp hmem), indicator_of_notMem hmem, smul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt_pol]
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hr.1, by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_left.mpr hsub, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict]
    exact lintegral_prod_mul
      (f := fun r : ℝ ↦ ENNReal.ofReal (r ^ (-s) * (1 - r ^ 2) ^ ((m : ℝ) / 2)))
      (g := fun θ : ℝ ↦ ENNReal.ofReal ((Real.sin θ) ^ (s - 1)))
      (ENNReal.measurable_ofReal.comp
        ((measurable_id.pow_const _).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _))).aemeasurable
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_sin.pow_const _)).aemeasurable
  rw [hpolar, lintegral_Ioo_radial_halfSpace m hs₁, lintegral_Ioo_sin_rpow hs₀]
  have hω_nn : 0 ≤ ω_m := by
    dsimp only [ω_m]
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) / 2 + 1)
    positivity
  have hm_arg_pos : 0 < (((m + 1 : ℕ) : ℝ) - s) / 2 + 1 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; linarith
  have hrad_nn : 0 ≤ Real.Gamma (((m : ℝ) + 2) / 2) * Real.Gamma ((1 - s) / 2) /
      (2 * Real.Gamma ((((m + 1 : ℕ) : ℝ) - s) / 2 + 1)) := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < ((m : ℝ) + 2) / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (1 - s) / 2)
    have := Real.Gamma_pos_of_pos hm_arg_pos
    positivity
  have hang_nn : 0 ≤ Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2) / Real.Gamma ((s + 1) / 2) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < s / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (s + 1) / 2)
    positivity
  rw [← ENNReal.ofReal_mul hrad_nn, ← ENNReal.ofReal_mul hω_nn,
    ← ENNReal.ofReal_mul (sq_nonneg aTilde)]
  congr 1
  -- Final algebraic cancellation of the exact constant `csHalfSpacePhiConst (m+1) s`.
  rw [csHalfSpacePhiConst_def]
  dsimp only [aTilde, ω_m]
  have hm_eq : (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 := by ring
  have hpi_sq : (Real.pi ^ ((1 : ℝ) / 2)) ^ 2 = Real.pi := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hpi_comb : Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2) / Real.pi =
      Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2 - 1) := by
    rw [← Real.rpow_add Real.pi_pos]
    conv_lhs => arg 2; rw [← Real.rpow_one Real.pi]
    rw [← Real.rpow_sub Real.pi_pos]
    congr 1; push_cast; ring
  have hg1 : Real.Gamma ((s + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg3 : Real.Gamma (((m : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg4 : Real.Gamma ((((m + 1 : ℕ) : ℝ) - s) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos hm_arg_pos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpi_half_ne : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [hm_eq, ← hpi_comb]
  have hsq_exp :
      (2 * Real.Gamma ((s + 1) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (s / 2))) ^ 2 =
        4 * Real.Gamma ((s + 1) / 2) ^ 2 / (Real.pi * Real.Gamma (s / 2) ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, hpi_sq]; norm_num
  rw [hsq_exp]
  field_simp [hg1, hg2, hg3, hg4, hpi_ne, hpi_half_ne]
  ring

/-- **Arbitrary half-space energy on any finite-dimensional real inner product space**: for any
unit vector `ν : E` (`‖ν‖ = 1`), any `s ∈ (0, 1)`, and any radius `R > 0`,
`csPhi s {x : E | 0 < ⟪x, ν⟫_ℝ} 0 R =
  ENNReal.ofReal (csHalfSpacePhiConst (Module.finrank ℝ E) s)`. -/
theorem csPhi_halfSpace_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {R : ℝ} (hR : 0 < R) :
    csPhi s {x : E | 0 < ⟪x, ν⟫_ℝ} 0 R =
      ENNReal.ofReal (csHalfSpacePhiConst (Module.finrank ℝ E) s) := by
  have hν_ne : ν ≠ 0 := by intro h; rw [h, norm_zero] at hν; norm_num at hν
  have hdim_pos : 0 < Module.finrank ℝ E :=
    Module.finrank_pos_iff.mpr ⟨⟨ν, 0, hν_ne⟩⟩
  set m : ℕ := Module.finrank ℝ E - 1
  have hm_eq : m + 1 = Module.finrank ℝ E := Nat.sub_add_cancel hdim_pos
  -- Build an orthonormal basis of `E` indexed by `Fin (m + 1)` with last vector equal to `ν`.
  let v : Fin (m + 1) → E := fun _ ↦ ν
  have hv_ortho : Orthonormal ℝ (({Fin.last m} : Set (Fin (m + 1))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = Fin.last m := mem_singleton_iff.mp hi
    have hj' : j = Fin.last m := mem_singleton_iff.mp hj
    have heq : (⟨i, hi⟩ : ({Fin.last m} : Set (Fin (m + 1)))) = ⟨j, hj⟩ :=
      Subtype.ext (hi'.trans hj'.symm)
    simp [heq, v, hν]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, hm_eq])
  have hb_last : b (Fin.last m) = ν := hb (Fin.last m) (mem_singleton _)
  let L : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] E := b.repr.symm
  -- First reduce radius `R` to `1` by dilation invariance of the cone `{x | 0 < ⟪x, ν⟫_ℝ}`.
  have hcone : (fun y : E ↦ (0 : E) + R • y) ⁻¹' {x : E | 0 < ⟪x, ν⟫_ℝ} =
      {x : E | 0 < ⟪x, ν⟫_ℝ} := by
    ext y
    simp only [mem_preimage, zero_add, mem_ofPred_eq, real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hR
  rw [csPhi_eq_blowup s _ 0 hR, hcone]
  -- Transport via the linear isometry `L` to `stdHalfSpace m`.
  have hpre : L ⁻¹' {x : E | 0 < ⟪x, ν⟫_ℝ} = stdHalfSpace m := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_stdHalfSpace, L]
    rw [← hb_last, ← b.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply, b.repr_self,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  -- Transport `csPhi` directly between `E` and `EuclideanSpace ℝ (Fin (m + 1))` using `L`.
  have htransport : csPhi s {x : E | 0 < ⟪x, ν⟫_ℝ} 0 1 = csPhi s (stdHalfSpace m) 0 1 := by
    rw [csPhi_def, csPhi_def, csExtensionEnergyBall_def, csExtensionEnergyBall_def,
      ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.one_rpow, one_mul, one_mul]
    have hpois : ∀ (y : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ),
        TauCeti.RealFracSobolev.csPoissonExtension (s / 2) (signedIndicator (stdHalfSpace m)) y t =
          TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
            (signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ}) (L y) t := fun y t ↦ by
      rw [TauCeti.RealFracSobolev.csPoissonExtension_def,
        TauCeti.RealFracSobolev.csPoissonExtension_def, ← hpre, signedIndicator_preimage]
      have hkern (z : EuclideanSpace ℝ (Fin (m + 1))) :
          TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (y - z) =
            TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (L y - L z) := by
        rw [TauCeti.RealFracSobolev.fracPoissonKernel_def,
          TauCeti.RealFracSobolev.fracPoissonKernel_def, ← map_sub, L.norm_map,
          L.toLinearEquiv.finrank_eq]
      simp_rw [Function.comp_apply, hkern]
      exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
        (fun w : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (L y - w) *
          signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ} w)
    have hdens : ∀ (y : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ),
        csEnergyDensity s (signedIndicator (stdHalfSpace m)) y t =
          csEnergyDensity s (signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ}) (L y) t := fun y t ↦ by
      simp only [csEnergyDensity_def, hpois]
      have hfd :
          fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
              (signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ}) (L z) t) y =
            (fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
              (signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ}) z t) (L y)).comp
              (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E) := by
        change fderiv ℝ
            ((fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
              (signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ}) z t) ∘ ⇑L.toContinuousLinearEquiv) y = _
        exact L.toContinuousLinearEquiv.comp_right_fderiv
      rw [hfd, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    let eL : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) ≃ᵐ (E × ℝ) :=
      L.toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    have hmpL : MeasurePreserving eL (volume.prod volume) (volume.prod volume) :=
      L.measurePreserving.prod (MeasurePreserving.id volume)
    have hpreB : eL ⁻¹' upperHalfBall (0 : E) 1 =
        upperHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      ext ⟨y, t⟩
      change (L y, t) ∈ upperHalfBall (0 : E) 1 ↔
        (y, t) ∈ upperHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
      simp [mem_upperHalfBall, L.norm_map]
    rw [← hmpL.setLIntegral_comp_preimage_emb eL.measurableEmbedding
      (fun p : E × ℝ ↦ ENNReal.ofReal
        (csEnergyDensity s (signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ}) p.1 p.2))
      (upperHalfBall (0 : E) 1), hpreB]
    exact setLIntegral_congr_fun (measurableSet_upperHalfBall 0 1) fun ⟨y, t⟩ _ ↦ by
      change ENNReal.ofReal
          (csEnergyDensity s (signedIndicator {x : E | 0 < ⟪x, ν⟫_ℝ}) (L y) t) =
        ENNReal.ofReal (csEnergyDensity s (signedIndicator (stdHalfSpace m)) y t)
      rw [hdens]
  rw [htransport, csPhi_stdHalfSpace_eq m hs₀ hs₁, hm_eq]

/-- Strict positivity of `csPhi s {x : E | 0 < ⟪x, ν⟫_ℝ} 0 R` for any unit vector `ν`, `s ∈ (0, 1)`,
and `R > 0`. -/
theorem csPhi_halfSpace_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ‖ν‖ = 1) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {R : ℝ} (hR : 0 < R) :
    0 < csPhi s {x : E | 0 < ⟪x, ν⟫_ℝ} 0 R := by
  have hν_ne : ν ≠ 0 := by intro h; rw [h, norm_zero] at hν; norm_num at hν
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos_iff.mpr ⟨⟨ν, 0, hν_ne⟩⟩
  rw [csPhi_halfSpace_eq hν hs₀ hs₁ hR]
  exact ENNReal.ofReal_pos.mpr (csHalfSpacePhiConst_pos hn hs₀ hs₁)

end HalfSpacePhi

/-! ### Sharp uniform `s / (1 - s)` bounds for `csHalfSpacePhiConst` and `csPhi` -/

section Bounds

/-- Factored representation isolating the poles at `s = 0` and `s = 1`:
for `s ∈ (0, 1)`, `csHalfSpacePhiConst n s = (s / (1 - s)) * g_n(s)` where `g_n` is continuous
and strictly positive on `[0, 1]` whenever `n ≥ 1`. -/
private theorem csHalfSpacePhiConst_eq_ratio_mul (n : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    csHalfSpacePhiConst n s =
      (s / (1 - s)) *
        (2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) *
            Real.Gamma ((1 - s) / 2 + 1) /
          (Real.Gamma (s / 2 + 1) * Real.Gamma (((n : ℝ) - s) / 2 + 1))) := by
  rw [csHalfSpacePhiConst_def]
  have hgs : Real.Gamma (s / 2 + 1) = (s / 2) * Real.Gamma (s / 2) :=
    Real.Gamma_add_one (by linarith)
  have hg1s : Real.Gamma ((1 - s) / 2 + 1) = ((1 - s) / 2) * Real.Gamma ((1 - s) / 2) :=
    Real.Gamma_add_one (by linarith)
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs₁).ne'
  have hs_ne : s ≠ 0 := hs₀.ne'
  have hgs_ne : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hgs, hg1s]
  field_simp [h1s_ne, hs_ne, hgs_ne]

private theorem continuousOn_csHalfSpaceFactor {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn
      (fun s : ℝ ↦
        2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) *
            Real.Gamma ((1 - s) / 2 + 1) /
          (Real.Gamma (s / 2 + 1) * Real.Gamma (((n : ℝ) - s) / 2 + 1)))
      (Icc 0 1) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hGamma_cont (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < f s) :
      ContinuousOn (fun s ↦ Real.Gamma (f s)) (Icc 0 1) := fun s hs ↦ by
    have hd : DifferentiableAt ℝ Real.Gamma (f s) :=
      Real.differentiableAt_Gamma fun k ↦ by linarith [hpos s hs, Nat.cast_nonneg (α := ℝ) k]
    exact (hd.continuousAt.comp hf.continuousAt).continuousWithinAt
  have h1 := hGamma_cont (fun s ↦ (s + 1) / 2) (by fun_prop) fun s hs ↦ by linarith [hs.1]
  have h2 := hGamma_cont (fun s ↦ (1 - s) / 2 + 1) (by fun_prop) fun s hs ↦ by linarith [hs.2]
  have h3 := hGamma_cont (fun s ↦ s / 2 + 1) (by fun_prop) fun s hs ↦ by linarith [hs.1]
  have h4 := hGamma_cont (fun s ↦ ((n : ℝ) - s) / 2 + 1) (by fun_prop) fun s hs ↦ by
    linarith [hs.2, hn']
  refine (((continuousOn_const.mul h1).mul h2).div (h3.mul h4)) fun s hs ↦ ?_
  exact mul_ne_zero (Real.Gamma_pos_of_pos (by linarith [hs.1])).ne'
    (Real.Gamma_pos_of_pos (by linarith [hs.2, hn'])).ne'

/-- **Uniform lower bound**: for every `n ≥ 1`, there exists `C > 0` (depending only on `n`) such
that `C * s / (1 - s) ≤ csHalfSpacePhiConst n s` for all `s ∈ (0, 1)`. -/
theorem exists_csHalfSpacePhiConst_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ s ∈ Ioo (0 : ℝ) 1, C * s / (1 - s) ≤ csHalfSpacePhiConst n s := by
  let g : ℝ → ℝ := fun s ↦
    2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) *
        Real.Gamma ((1 - s) / 2 + 1) /
      (Real.Gamma (s / 2 + 1) * Real.Gamma (((n : ℝ) - s) / 2 + 1))
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuousOn_csHalfSpaceFactor hn)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_pos : 0 < g s₀ := by
    dsimp only [g]
    have := Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2 - 1)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.1] : 0 < (s₀ + 1) / 2)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.2] : 0 < (1 - s₀) / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.1] : 0 < s₀ / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.2, hn'] : 0 < ((n : ℝ) - s₀) / 2 + 1)
    positivity
  refine ⟨g s₀, hC_pos, fun s hs ↦ ?_⟩
  rw [csHalfSpacePhiConst_eq_ratio_mul n hs.1 hs.2]
  have hratio_nn : 0 ≤ s / (1 - s) := div_nonneg hs.1.le (sub_pos.mpr hs.2).le
  have hle : g s₀ ≤ g s := hs₀_min (Ioo_subset_Icc_self hs)
  calc g s₀ * s / (1 - s) = (s / (1 - s)) * g s₀ := by ring
    _ ≤ (s / (1 - s)) * g s := mul_le_mul_of_nonneg_left hle hratio_nn

/-- **Uniform upper bound** matching the `s / (1 - s)` asymptotics: for every `n ≥ 1`, there
exists `C > 0` (depending only on `n`) such that `csHalfSpacePhiConst n s ≤ C * s / (1 - s)` for
all `s ∈ (0, 1)`. -/
theorem exists_csHalfSpacePhiConst_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ s ∈ Ioo (0 : ℝ) 1, csHalfSpacePhiConst n s ≤ C * s / (1 - s) := by
  let g : ℝ → ℝ := fun s ↦
    2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) *
        Real.Gamma ((1 - s) / 2 + 1) /
      (Real.Gamma (s / 2 + 1) * Real.Gamma (((n : ℝ) - s) / 2 + 1))
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_csHalfSpaceFactor hn)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_pos : 0 < g s₀ := by
    dsimp only [g]
    have := Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2 - 1)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.1] : 0 < (s₀ + 1) / 2)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.2] : 0 < (1 - s₀) / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.1] : 0 < s₀ / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith [hs₀_mem.2, hn'] : 0 < ((n : ℝ) - s₀) / 2 + 1)
    positivity
  refine ⟨g s₀, hC_pos, fun s hs ↦ ?_⟩
  rw [csHalfSpacePhiConst_eq_ratio_mul n hs.1 hs.2]
  have hratio_nn : 0 ≤ s / (1 - s) := div_nonneg hs.1.le (sub_pos.mpr hs.2).le
  have hle : g s ≤ g s₀ := hs₀_max (Ioo_subset_Icc_self hs)
  calc (s / (1 - s)) * g s ≤ (s / (1 - s)) * g s₀ := mul_le_mul_of_nonneg_left hle hratio_nn
    _ = g s₀ * s / (1 - s) := by ring

/-- **Uniform half-space energy lower bound** on any nontrivial finite-dimensional inner product
space `E`: there exists `C > 0` (depending only on `E`) such that for every unit vector `ν : E`,
`s ∈ (0, 1)`, and `R > 0`, `ENNReal.ofReal (C * s / (1 - s)) ≤ csPhi s {x | 0 < ⟪x, ν⟫_ℝ} 0 R`. -/
theorem exists_csPhi_halfSpace_ge (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ C > 0, ∀ (ν : E), ‖ν‖ = 1 → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ R : ℝ, 0 < R →
      ENNReal.ofReal (C * s / (1 - s)) ≤ csPhi s {x : E | 0 < ⟪x, ν⟫_ℝ} 0 R := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  obtain ⟨C, hC_pos, hC⟩ := exists_csHalfSpacePhiConst_ge hn
  refine ⟨C, hC_pos, fun ν hν s hs R hR ↦ ?_⟩
  rw [csPhi_halfSpace_eq hν hs.1 hs.2 hR]
  exact ENNReal.ofReal_le_ofReal (hC s hs)

end Bounds

end Papers.arxiv_2406_04618

end
