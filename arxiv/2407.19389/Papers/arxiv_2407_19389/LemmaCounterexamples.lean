module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v1),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19389.ConvergenceLemmas

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Source Counterexamples for Lemmas C.3 and C.4 (`arXiv:2407.19389v1`, Appendix C.2)

Formal disproofs of the un-repaired Lemma C.3 (`\label{lemma:2}`, Eq. (28) `\label{eq:12}`) and
Lemma C.4 (`\label{lemma:3}`, Eqs. (47)–(48) `\label{eq2:47}`, `\label{eq:27}`) inequalities in
`appendix/proof.tex` (`arXiv:2407.19389v1`, Appendix C.2,
documented in `README.md#formalization-notes`), constructed on bounded-below `1`-smooth
objectives with global `thresholdMask` submodel masks, together with reusable low-dimensional
Euclidean and smooth piecewise-quadratic helpers.

## Main declarations

- **Reusable smooth scalar & Euclidean building blocks**: `Papers.«arxiv-2407.19389».vec1`,
  `Papers.«arxiv-2407.19389».vec2`, `Papers.«arxiv-2407.19389».hasLipschitzGrad_shift_quad1`,
  `Papers.«arxiv-2407.19389».hasLipschitzGrad_shift_quad2_coord1`,
  `Papers.«arxiv-2407.19389».softZone`, `Papers.«arxiv-2407.19389».softZoneDeriv`,
  `Papers.«arxiv-2407.19389».hasLipschitzGrad_softZone_lin`,
  `Papers.«arxiv-2407.19389».clampedRamp`, `Papers.«arxiv-2407.19389».clampedRampDeriv`,
  `Papers.«arxiv-2407.19389».localDip`, `Papers.«arxiv-2407.19389».localDipDeriv`,
  `Papers.«arxiv-2407.19389».hasLipschitzGrad_localDip_coord1`.
- **Erratum 1 (Lemma C.3 missing factor of `K`, Appendix C.2 `\label{lemma:2}`, Eq. (28)
  `\label{eq:12}`)**:
  `Papers.«arxiv-2407.19389».lemma2_unrepaired_false_at_K300`.
- **Erratum 2 (Lemma C.4 dropped-client block average & missing `K`, Appendix C.2
  `\label{lemma:3}`, Eqs. (47)–(48) `\label{eq2:47}`, `\label{eq:27}`)**:
  `Papers.«arxiv-2407.19389».lemma3_unrepaired_false_dropped_clients`,
  `Papers.«arxiv-2407.19389».lemma3_unrepaired_false_at_K600`.

## Source correspondence

Formalizes the concrete counterexamples for Appendix C.2, Lemma C.3 (`\label{lemma:2}`,
Eq. (28) `\label{eq:12}`) and Lemma C.4 (`\label{lemma:3}`, Eqs. (47)–(48) `\label{eq2:47}`,
`\label{eq:27}`) in `appendix/proof.tex` (`arXiv:2407.19389v1`).
See `README.md#formalization-notes` (Notes 1–2) for the detailed analysis of each
counterexample and its repaired bound in `ConvergenceLemmas`.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_19389

/-! ### Common Euclidean-space coordinate and smoothness helpers -/

section CoordHelpers

/-- One-dimensional Euclidean vector `(a)` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ a

/-- Definitional unfolding of `vec1`. -/
lemma vec1_def (a : ℝ) : vec1 a = WithLp.toLp 2 fun _ ↦ a := rfl

/-- Coordinate evaluation of `vec1`. -/
@[simp, grind =]
lemma vec1_apply (a : ℝ) (j : Fin 1) : vec1 a j = a := rfl

/-- Two-dimensional Euclidean vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- Definitional unfolding of `vec2`. -/
lemma vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := rfl

/-- Coordinate evaluation of `vec2`. -/
@[simp, grind =]
lemma vec2_apply (a b : ℝ) (j : Fin 2) : vec2 a b j = ![a, b] j := rfl

/-- Squared Euclidean norm of `vec1 a`. -/
lemma norm_sq_vec1 (a : ℝ) : ‖vec1 a‖ ^ 2 = a ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- Squared Euclidean norm of `vec2 a b`. -/
lemma norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Shifted 1D quadratic `w ↦ (1/2) * (w 0 - c)^2` has `1`-Lipschitz gradient `vec1 (w 0 - c)`. -/
lemma hasLipschitzGrad_shift_quad1 (c : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w 0 - c) ^ 2)
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ vec1 (w 0 - c)) := by
  refine ⟨zero_le_one, fun w ↦ ?_, fun w v ↦ ?_⟩
  · have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 - c)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).sub_const c
    have hm := (hproj.pow 2).const_mul (1 / 2 : ℝ)
    refine hm.congr_fderiv ?_
    ext u
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    ring
  · have hsub : vec1 (w 0 - c) - vec1 (v 0 - c) = vec1 (w 0 - v 0) := by
      refine PiLp.ext fun j ↦ ?_
      fin_cases j
      simp
    have hwv : w - v = vec1 (w 0 - v 0) := by
      refine PiLp.ext fun j ↦ ?_
      fin_cases j
      simp
    rw [hsub, hwv, one_mul]

/-- Shifted 2D coordinate-`1` quadratic `w ↦ (1/2) * (w 1 - c)^2` has `1`-Lipschitz gradient
`vec2 0 (w 1 - c)`. -/
lemma hasLipschitzGrad_shift_quad2_coord1 (c : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 1 - c) ^ 2)
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ vec2 0 (w 1 - c)) := by
  refine ⟨zero_le_one, fun w ↦ ?_, fun w v ↦ ?_⟩
  · have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - c)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).sub_const c
    have hm := (hproj.pow 2).const_mul (1 / 2 : ℝ)
    refine hm.congr_fderiv ?_
    ext u
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hsub : w 1 - c - (v 1 - c) = w 1 - v 1 := by ring
    rw [hsub]
    nlinarith [sq_nonneg (w 0 - v 0)]

/-- `C^1` flat-bottom quadratic potential vanishing on `[0, 12]` with `(1/2) u^2` growth outside
`[0, 12]`, used to construct `1`-smooth objectives with bounded gradient discrepancy. -/
@[expose] def softZone (u : ℝ) : ℝ :=
  if u ≤ 0 then (1 / 2) * u ^ 2 else if u ≤ 12 then 0 else (1 / 2) * (u - 12) ^ 2

/-- Definitional unfolding of `softZone`. -/
lemma softZone_def (u : ℝ) :
    softZone u =
      if u ≤ 0 then (1 / 2) * u ^ 2 else if u ≤ 12 then 0 else (1 / 2) * (u - 12) ^ 2 := rfl

/-- Derivative of `softZone`: `u` for `u ≤ 0`, `0` on `[0, 12]`, and `u - 12` for `u > 12`. -/
@[expose] def softZoneDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then u else if u ≤ 12 then 0 else u - 12

/-- Definitional unfolding of `softZoneDeriv`. -/
lemma softZoneDeriv_def (u : ℝ) :
    softZoneDeriv u = if u ≤ 0 then u else if u ≤ 12 then 0 else u - 12 := rfl

/-- Nonnegativity of `softZone` everywhere on `ℝ`. -/
lemma softZone_nonneg (u : ℝ) : 0 ≤ softZone u := by
  rw [softZone_def]
  split_ifs <;> positivity

/-- The difference `u - softZoneDeriv u` takes values in `[0, 12]` everywhere on `ℝ`. -/
lemma sub_softZoneDeriv_bounds (u : ℝ) :
    0 ≤ u - softZoneDeriv u ∧ u - softZoneDeriv u ≤ 12 := by
  rw [softZoneDeriv_def]
  split_ifs <;> constructor <;> linarith

/-- `softZoneDeriv` is globally `1`-Lipschitz on `ℝ`. -/
lemma abs_softZoneDeriv_sub_le (a b : ℝ) :
    |softZoneDeriv a - softZoneDeriv b| ≤ |a - b| := by
  have hord : ∀ x y : ℝ, x ≤ y →
      0 ≤ softZoneDeriv y - softZoneDeriv x ∧ softZoneDeriv y - softZoneDeriv x ≤ y - x := by
    intro x y hxy
    rw [softZoneDeriv_def, softZoneDeriv_def]
    split_ifs <;> constructor <;> linarith
  rcases le_total a b with hab | hba
  · obtain ⟨h0, h1⟩ := hord a b hab
    rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · obtain ⟨h0, h1⟩ := hord b a hba
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1

/-- `softZone` is everywhere differentiable on `ℝ` with derivative `softZoneDeriv`. -/
lemma hasDerivAt_softZone (u : ℝ) : HasDerivAt softZone (softZoneDeriv u) u := by
  have hquad0 : ∀ x : ℝ, HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) x x := fun x ↦ by
    simpa using ((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ)
  have hquad12 : ∀ x : ℝ,
      HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (v - 12) ^ 2) (x - 12) x := fun x ↦ by
    have h := (((hasDerivAt_id x).sub_const 12).pow 2).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    dsimp only [id]
    ring
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hsd : softZoneDeriv u = u := by
      rw [softZoneDeriv_def]; split_ifs <;> linarith
    rw [hsd]
    have hev : softZone =ᶠ[nhds u] fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 := by
      filter_upwards [gt_mem_nhds hu_neg] with v hv
      have hv' : v < 0 := hv
      rw [softZone_def]
      split_ifs <;> linarith
    exact (hquad0 u).congr_of_eventuallyEq hev
  · have hsd : softZoneDeriv 0 = 0 := by rw [softZoneDeriv_def]; simp
    rw [hsd]
    have hleft : HasDerivWithinAt softZone 0 (Set.Iic 0) 0 := by
      have hev : softZone =ᶠ[nhdsWithin 0 (Set.Iic 0)] fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with v hv
        have hv' : v ≤ 0 := hv
        simp only [softZone_def, hv', ↓reduceIte]
      exact (hquad0 0).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by rw [softZone_def]; simp)
    have hright : HasDerivWithinAt softZone 0 (Set.Ici 0) 0 := by
      have hev : softZone =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun _ : ℝ ↦ (0 : ℝ) := by
        have hlt12 : {v : ℝ | v < 12} ∈ nhds (0 : ℝ) := gt_mem_nhds (by norm_num)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt12] with v hv0 hv12
        have hv0' : 0 ≤ v := hv0
        have hv12' : v < 12 := hv12
        rw [softZone_def]
        split_ifs <;> nlinarith
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by rw [softZone_def]; simp)
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by ext v; simp
    exact hasDerivWithinAt_univ.mp (hunion ▸ hleft.union hright)
  · rcases lt_trichotomy u 12 with hu_lt12 | rfl | hu_gt12
    · have hsd : softZoneDeriv u = 0 := by
        rw [softZoneDeriv_def]; split_ifs <;> linarith
      rw [hsd]
      have hev : softZone =ᶠ[nhds u] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hu_pos, gt_mem_nhds hu_lt12] with v hv0 hv12
        have hv0' : 0 < v := hv0
        have hv12' : v < 12 := hv12
        rw [softZone_def]
        split_ifs <;> linarith
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · have hsd : softZoneDeriv 12 = 0 := by rw [softZoneDeriv_def]; norm_num
      rw [hsd]
      have hleft : HasDerivWithinAt softZone 0 (Set.Iic 12) 12 := by
        have hev : softZone =ᶠ[nhdsWithin 12 (Set.Iic 12)] fun _ : ℝ ↦ (0 : ℝ) := by
          have hgt0 : {v : ℝ | 0 < v} ∈ nhds (12 : ℝ) := lt_mem_nhds (by norm_num)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgt0] with v hv12 hv0
          have hv12' : v ≤ 12 := hv12
          have hv0' : 0 < v := hv0
          rw [softZone_def]
          split_ifs <;> linarith
        exact (hasDerivAt_const (12 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by rw [softZone_def]; norm_num)
      have hright : HasDerivWithinAt softZone 0 (Set.Ici 12) 12 := by
        have hev :
            softZone =ᶠ[nhdsWithin 12 (Set.Ici 12)] fun v : ℝ ↦ (1 / 2 : ℝ) * (v - 12) ^ 2 := by
          filter_upwards [self_mem_nhdsWithin] with v hv12
          have hv12' : 12 ≤ v := hv12
          rw [softZone_def]
          split_ifs <;> nlinarith
        have h12 := (hquad12 12).hasDerivWithinAt (s := Set.Ici 12)
        rw [sub_self] at h12
        exact h12.congr_of_eventuallyEq hev (by rw [softZone_def]; norm_num)
      have hunion : Set.Iic (12 : ℝ) ∪ Set.Ici 12 = Set.univ := by ext v; simp
      exact hasDerivWithinAt_univ.mp (hunion ▸ hleft.union hright)
    · have hsd : softZoneDeriv u = u - 12 := by
        rw [softZoneDeriv_def]; split_ifs <;> linarith
      rw [hsd]
      have hev : softZone =ᶠ[nhds u] fun v : ℝ ↦ (1 / 2 : ℝ) * (v - 12) ^ 2 := by
        filter_upwards [lt_mem_nhds hu_gt12] with v hv
        have hv' : 12 < v := hv
        rw [softZone_def]
        split_ifs <;> linarith
      exact (hquad12 u).congr_of_eventuallyEq hev

/-- Tilted `softZone` potential `w ↦ softZone (w 0) - c * w 0 + (1/2) * c^2` has `1`-Lipschitz
gradient `vec1 (softZoneDeriv (w 0) - c)`. -/
lemma hasLipschitzGrad_softZone_lin (c : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ softZone (w 0) - c * w 0 + (1 / 2) * c ^ 2)
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ vec1 (softZoneDeriv (w 0) - c)) := by
  refine ⟨zero_le_one, fun w ↦ ?_, fun w v ↦ ?_⟩
  · have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hsz : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ softZone (z 0))
        (softZoneDeriv (w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := softZone) w (hasDerivAt_softZone (w 0)) hproj
    have hlin := hproj.const_mul c
    have htot := (hsz.sub hlin).add_const ((1 / 2 : ℝ) * c ^ 2)
    refine htot.congr_fderiv ?_
    ext u
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    ring
  · have hdiff :
        vec1 (softZoneDeriv (w 0) - c) - vec1 (softZoneDeriv (v 0) - c) =
          vec1 (softZoneDeriv (w 0) - softZoneDeriv (v 0)) := by
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp
    have hwv : w - v = vec1 (w 0 - v 0) := by
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp
    rw [hdiff, hwv, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_vec1, norm_sq_vec1]
    have hsc := abs_softZoneDeriv_sub_le (w 0) (v 0)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsc 2
    rwa [sq_abs, sq_abs] at hsq

/-- `C^1` clamped quadratic ramp `(1/2) v^2 - softZone v`: vanishes on `(-∞, 0]`, equals
`(1/2) v^2` on `[0, 12]`, and grows linearly with slope `12` on `[12, ∞)`. -/
@[expose] def clampedRamp (v : ℝ) : ℝ :=
  (1 / 2) * v ^ 2 - softZone v

/-- Definitional unfolding of `clampedRamp`. -/
lemma clampedRamp_def (v : ℝ) :
    clampedRamp v = (1 / 2) * v ^ 2 - softZone v := rfl

/-- Derivative of `clampedRamp`: `0` on `(-∞, 0]`, `v` on `[0, 12]`, and `12` on `[12, ∞)`. -/
@[expose] def clampedRampDeriv (v : ℝ) : ℝ :=
  v - softZoneDeriv v

/-- Definitional unfolding of `clampedRampDeriv`. -/
lemma clampedRampDeriv_def (v : ℝ) :
    clampedRampDeriv v = v - softZoneDeriv v := rfl

/-- Nonnegativity of `clampedRamp` everywhere on `ℝ`. -/
lemma clampedRamp_nonneg (v : ℝ) : 0 ≤ clampedRamp v := by
  rw [clampedRamp_def, softZone_def]
  split_ifs <;> nlinarith

/-- Bounds `0 ≤ clampedRampDeriv v ≤ 12` everywhere on `ℝ`. -/
lemma clampedRampDeriv_bounds (v : ℝ) :
    0 ≤ clampedRampDeriv v ∧ clampedRampDeriv v ≤ 12 :=
  sub_softZoneDeriv_bounds v

/-- `clampedRampDeriv v = 0` whenever `v ≤ 0`. -/
lemma clampedRampDeriv_eq_zero_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    clampedRampDeriv v = 0 := by
  rw [clampedRampDeriv_def, softZoneDeriv_def]
  split_ifs; linarith

/-- `clampedRampDeriv v = 12` whenever `12 ≤ v`. -/
lemma clampedRampDeriv_eq_twelve_of_ge {v : ℝ} (hv : 12 ≤ v) :
    clampedRampDeriv v = 12 := by
  rw [clampedRampDeriv_def, softZoneDeriv_def]
  split_ifs <;> linarith

/-- `clampedRampDeriv` is globally `1`-Lipschitz on `ℝ`. -/
lemma abs_clampedRampDeriv_sub_le (a b : ℝ) :
    |clampedRampDeriv a - clampedRampDeriv b| ≤ |a - b| := by
  have hord : ∀ x y : ℝ, x ≤ y →
      0 ≤ clampedRampDeriv y - clampedRampDeriv x ∧
        clampedRampDeriv y - clampedRampDeriv x ≤ y - x := by
    intro x y hxy
    rw [clampedRampDeriv_def, clampedRampDeriv_def, softZoneDeriv_def, softZoneDeriv_def]
    split_ifs <;> constructor <;> linarith
  rcases le_total a b with hab | hba
  · obtain ⟨h0, h1⟩ := hord a b hab
    rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · obtain ⟨h0, h1⟩ := hord b a hba
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1

/-- `clampedRamp` is everywhere differentiable on `ℝ` with derivative `clampedRampDeriv`. -/
lemma hasDerivAt_clampedRamp (v : ℝ) : HasDerivAt clampedRamp (clampedRampDeriv v) v := by
  have hquad : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) v v := by
    simpa using ((hasDerivAt_id v).pow 2).const_mul (1 / 2 : ℝ)
  exact hquad.sub (hasDerivAt_softZone v)

/-- `C^1` bounded-gradient monotone plateau `(1/2) (clampedRamp (u + 7) - clampedRamp (u + 5))`:
vanishes on `(-∞, -7]`, has unit slope on `[-5, 5]`, and becomes constant `12` on `[7, ∞)`. -/
@[expose] def localDip (u : ℝ) : ℝ :=
  (1 / 2) * (clampedRamp (u + 7) - clampedRamp (u + 5))

/-- Definitional unfolding of `localDip`. -/
lemma localDip_def (u : ℝ) :
    localDip u = (1 / 2) * (clampedRamp (u + 7) - clampedRamp (u + 5)) := rfl

/-- Derivative of `localDip`: `(1/2) (clampedRampDeriv (u + 7) - clampedRampDeriv (u + 5))`. -/
@[expose] def localDipDeriv (u : ℝ) : ℝ :=
  (1 / 2) * (clampedRampDeriv (u + 7) - clampedRampDeriv (u + 5))

/-- Definitional unfolding of `localDipDeriv`. -/
lemma localDipDeriv_def (u : ℝ) :
    localDipDeriv u = (1 / 2) * (clampedRampDeriv (u + 7) - clampedRampDeriv (u + 5)) := rfl

/-- Nonnegativity of `localDip` everywhere on `ℝ`. -/
lemma localDip_nonneg (u : ℝ) : 0 ≤ localDip u := by
  have hle : clampedRamp (u + 5) ≤ clampedRamp (u + 7) := by
    rw [clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
    split_ifs <;> nlinarith
  rw [localDip_def]
  linarith

/-- Evaluation `localDip 0 = 6`. -/
lemma localDip_zero : localDip 0 = 6 := by
  rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
  norm_num

/-- Evaluation `localDip 4 = 10`. -/
lemma localDip_four : localDip 4 = 10 := by
  rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
  norm_num

/-- Evaluation `localDip 8 = 12`. -/
lemma localDip_eight : localDip 8 = 12 := by
  rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]
  norm_num

/-- Bounds `0 ≤ localDipDeriv u ≤ 1` everywhere on `ℝ`. -/
lemma localDipDeriv_bounds (u : ℝ) : 0 ≤ localDipDeriv u ∧ localDipDeriv u ≤ 1 := by
  rw [localDipDeriv_def, clampedRampDeriv_def, clampedRampDeriv_def,
    softZoneDeriv_def, softZoneDeriv_def]
  split_ifs <;> constructor <;> linarith

/-- Evaluation `localDipDeriv 0 = 1`. -/
lemma localDipDeriv_zero : localDipDeriv 0 = 1 := by
  rw [localDipDeriv_def, clampedRampDeriv_def, clampedRampDeriv_def,
    softZoneDeriv_def, softZoneDeriv_def]
  norm_num

/-- Evaluation `localDipDeriv 1 = 1`. -/
lemma localDipDeriv_one : localDipDeriv 1 = 1 := by
  rw [localDipDeriv_def, clampedRampDeriv_def, clampedRampDeriv_def,
    softZoneDeriv_def, softZoneDeriv_def]
  norm_num

/-- `localDipDeriv u = 0` whenever `8 ≤ |u|`. -/
lemma localDipDeriv_eq_zero_of_abs_ge {u : ℝ} (hu : 8 ≤ |u|) : localDipDeriv u = 0 := by
  rcases le_abs.mp hu with hu_pos | hu_neg
  · have h7 : clampedRampDeriv (u + 7) = 12 := clampedRampDeriv_eq_twelve_of_ge (by linarith)
    have h5 : clampedRampDeriv (u + 5) = 12 := clampedRampDeriv_eq_twelve_of_ge (by linarith)
    rw [localDipDeriv_def, h7, h5, sub_self, mul_zero]
  · have h7 : clampedRampDeriv (u + 7) = 0 := clampedRampDeriv_eq_zero_of_nonpos (by linarith)
    have h5 : clampedRampDeriv (u + 5) = 0 := clampedRampDeriv_eq_zero_of_nonpos (by linarith)
    rw [localDipDeriv_def, h7, h5, sub_self, mul_zero]

/-- `localDipDeriv` is globally `1`-Lipschitz on `ℝ`. -/
lemma abs_localDipDeriv_sub_le (a b : ℝ) :
    |localDipDeriv a - localDipDeriv b| ≤ |a - b| := by
  rw [localDipDeriv_def, localDipDeriv_def]
  have hid :
      (1 / 2 : ℝ) * (clampedRampDeriv (a + 7) - clampedRampDeriv (a + 5)) -
          (1 / 2 : ℝ) * (clampedRampDeriv (b + 7) - clampedRampDeriv (b + 5)) =
        (1 / 2 : ℝ) * ((clampedRampDeriv (a + 7) - clampedRampDeriv (b + 7)) -
          (clampedRampDeriv (a + 5) - clampedRampDeriv (b + 5))) := by ring
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  have h7 := abs_clampedRampDeriv_sub_le (a + 7) (b + 7)
  have h5 := abs_clampedRampDeriv_sub_le (a + 5) (b + 5)
  have h7_eq : |(a + 7) - (b + 7)| = |a - b| := by ring_nf
  have h5_eq : |(a + 5) - (b + 5)| = |a - b| := by ring_nf
  rw [h7_eq] at h7
  rw [h5_eq] at h5
  have htri := abs_sub (clampedRampDeriv (a + 7) - clampedRampDeriv (b + 7))
    (clampedRampDeriv (a + 5) - clampedRampDeriv (b + 5))
  linarith

private lemma hasDerivAt_comp_add_const {f : ℝ → ℝ} {f' : ℝ} (u c : ℝ)
    (hf : HasDerivAt f f' (u + c)) :
    HasDerivAt (fun x : ℝ ↦ f (x + c)) f' u := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have hc : Filter.Tendsto (fun x : ℝ ↦ x + c) (nhds u) (nhds (u + c)) :=
    (continuous_id.add continuous_const).continuousAt
  simpa [Function.comp_def, add_sub_add_right_eq_sub] using hf.comp hc

/-- `localDip` is everywhere differentiable on `ℝ` with derivative `localDipDeriv`. -/
lemma hasDerivAt_localDip (u : ℝ) : HasDerivAt localDip (localDipDeriv u) u := by
  have h7 := hasDerivAt_comp_add_const u 7 (hasDerivAt_clampedRamp (u + 7))
  have h5 := hasDerivAt_comp_add_const u 5 (hasDerivAt_clampedRamp (u + 5))
  exact (h7.sub h5).const_mul (1 / 2 : ℝ)

private lemma hasLipschitzGrad_localDip_coord1_shift (c : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ localDip (w 1 - c))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ vec2 0 (localDipDeriv (w 1 - c))) := by
  refine ⟨zero_le_one, fun w ↦ ?_, fun w v ↦ ?_⟩
  · have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - c)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).sub_const c
    have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ localDip (z 1 - c))
        (localDipDeriv (w 1 - c) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := localDip) w (hasDerivAt_localDip (w 1 - c)) hproj
    refine hcomp.congr_fderiv ?_
    ext u
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hsc := abs_localDipDeriv_sub_le (w 1 - c) (v 1 - c)
    have hsub_eq : |(w 1 - c) - (v 1 - c)| = |w 1 - v 1| := by ring_nf
    rw [hsub_eq] at hsc
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsc 2
    rw [sq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (w 0 - v 0)]

/-- Coordinate-`1` objective `w ↦ localDip (w 1)` has `1`-Lipschitz gradient
`vec2 0 (localDipDeriv (w 1))`. -/
lemma hasLipschitzGrad_localDip_coord1 :
    TauCeti.HasLipschitzGrad 1
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ localDip (w 1))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ vec2 0 (localDipDeriv (w 1))) := by
  simpa using hasLipschitzGrad_localDip_coord1_shift 0

private lemma one_sub_pow_le_one_sub_mul_add {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ) :
    (1 - η) ^ k ≤ 1 - (k : ℝ) * η + ((k : ℝ) ^ 2 / 2) * η ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1_sub : 0 ≤ 1 - η := by linarith
      have hm := mul_le_mul_of_nonneg_right ih h1_sub
      rw [← pow_succ] at hm
      push_cast
      have hcube : 0 ≤ ((k : ℝ) ^ 2 / 2) * η ^ 3 := by positivity
      have hlin : 0 ≤ ((k : ℝ) + 1 / 2) * η ^ 2 := by positivity
      nlinarith [sq_nonneg η]

private lemma sum_range_id_mul_two (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma sum_range_sq_mul_six (n : ℕ) :
    6 * (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

end CoordHelpers

/-! ### Erratum 1: Lemma C.3 (`appendix/proof.tex`, `\label{lemma:2}`, Eq. (28) `\label{eq:12}`) -/

section Erratum1Lemma2

/-- Concrete counterexample showing that the un-repaired `36 K^2 η_l^2` local-drift bound fails
at `K = 300` even for a single client (`N = 1`, `d = 1`, `L = 1`, `θ_0 = 0`,
`M_0 = thresholdMask 0`, `F_0(w) = (1/2) (w_0 - 1)^2 ≥ 0`, `x_t = 0`, and
`η_l = 1 / (2 √(K(K+1)))`), where all smoothness, variance (`σ^2 = 0`), masked-reduction
(`δ_t^2 = 0`), and block-mask alignment hypotheses hold, yet the average cumulative local drift
is at least `(40297725 / 8) η_l^2 > 3240000 η_l^2`. -/
theorem lemma2_unrepaired_false_at_K300 :
    ∃ (F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g M : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ : Fin 1 → ℝ) (s : Finset (Fin 1)) (B Nset : Fin 1 → Finset (Fin 1))
      (σSq : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (L ηl : ℝ),
      0 < L ∧
      (∀ w, 0 ≤ globalObjective F w) ∧
      M 0 = thresholdMask (θ 0) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧
      IsMaskedLSmooth L g M θ ∧
      IsBoundedBlockVariance s B Nset g σSq ∧
      IsMaskedReductionAt g M θ 0 x ∧
      IsBlockMaskAligned s B Nset M x ∧
      0 < ηl ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((300 : ℝ) * ((300 : ℝ) + 1))) ∧
      36 * (300 : ℝ) ^ 2 * ηl ^ 2 * (0 * ‖x‖ ^ 2 + (∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) <
        ((Fintype.card (Fin 1) : ℝ)⁻¹) *
          ∑ i : Fin 1, ∑ k ∈ Finset.range 300,
            ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 := by
  let F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ (1 / 2 : ℝ) * (w 0 - 1) ^ 2
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ w ↦ vec1 (w 0 - 1)
  let θ : Fin 1 → ℝ := fun _ ↦ 0
  let M : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ thresholdMask (θ i)
  let s : Finset (Fin 1) := Finset.univ
  let B : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  let Nset : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  let σSq : Fin 1 → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let ηl : ℝ := 1 / (2 * 1 * Real.sqrt ((300 : ℝ) * ((300 : ℝ) + 1)))
  have hηl_pos : 0 < ηl := by positivity
  have hηl_ub : ηl ≤ 1 / 600 := by
    dsimp only [ηl]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (300 : ℝ) ≤ Real.sqrt ((300 : ℝ) * ((300 : ℝ) + 1)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      norm_num
    linarith
  have hFsmooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (F i) (g i) :=
    fun _ ↦ hasLipschitzGrad_shift_quad1 1
  have htcb : ∀ (i : Fin 1) (w : EuclideanSpace ℝ (Fin 1)),
      tcbGrad (g i) (M i) (θ i) w = vec1 (w 0 - 1) := by
    intro _ w
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    simp [g, M, θ, tcbGrad_apply, thresholdMask_apply]
  have hseq : ∀ k : ℕ,
      localUpdateSeq (g 0) (M 0) (θ 0) ηl 0 k = vec1 (1 - (1 - ηl) ^ k) := by
    intro k
    induction k with
    | zero =>
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        simp
    | succ k ih =>
        rw [localUpdateSeq_succ, ih, htcb 0]
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply, pow_succ]
        ring
  have hterm_lb : ∀ k ∈ Finset.range 300,
      (9 / 16 : ℝ) * (k : ℝ) ^ 2 * ηl ^ 2 ≤
        ‖localUpdateSeq (g 0) (M 0) (θ 0) ηl 0 k - 0‖ ^ 2 := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 300 := by
      exact_mod_cast (Nat.lt_iff_le_pred (by decide)).mp (Finset.mem_range.mp hk)
        |>.trans (by decide)
    have hkη_nonneg : 0 ≤ (k : ℝ) * ηl := mul_nonneg (Nat.cast_nonneg k) hηl_pos.le
    have hkη_ub : (k : ℝ) * ηl ≤ 1 / 2 := by
      have hm := mul_le_mul hk_le hηl_ub hηl_pos.le (by norm_num)
      linarith
    have hpow := one_sub_pow_le_one_sub_mul_add hηl_pos.le (hηl_ub.trans (by norm_num)) k
    have hquad_le : ((k : ℝ) ^ 2 / 2) * ηl ^ 2 ≤ (1 / 4 : ℝ) * ((k : ℝ) * ηl) := by
      have hid : ((k : ℝ) ^ 2 / 2) * ηl ^ 2 = ((k : ℝ) * ηl) * (((k : ℝ) * ηl) / 2) := by ring
      rw [hid]
      have hm := mul_le_mul_of_nonneg_left (by linarith : ((k : ℝ) * ηl) / 2 ≤ 1 / 4) hkη_nonneg
      linarith
    have hlb : (3 / 4 : ℝ) * (k : ℝ) * ηl ≤ 1 - (1 - ηl) ^ k := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlb 2
    rw [sub_zero, hseq k, norm_sq_vec1]
    linarith [show ((3 / 4 : ℝ) * (k : ℝ) * ηl) ^ 2 = (9 / 16 : ℝ) * (k : ℝ) ^ 2 * ηl ^ 2 by ring]
  have hsum_lb :
      (40297725 / 8 : ℝ) * ηl ^ 2 ≤
        ∑ k ∈ Finset.range 300, ‖localUpdateSeq (g 0) (M 0) (θ 0) ηl 0 k - 0‖ ^ 2 := by
    have hsum1 := Finset.sum_le_sum hterm_lb
    have hsum_val : (∑ k ∈ Finset.range 300, (k : ℝ) ^ 2) = 8955050 := by
      have h6 := sum_range_sq_mul_six 300
      push_cast at h6
      linarith
    have hsum_eq :
        (∑ k ∈ Finset.range 300, (9 / 16 : ℝ) * (k : ℝ) ^ 2 * ηl ^ 2) =
          (9 / 16 : ℝ) * (∑ k ∈ Finset.range 300, (k : ℝ) ^ 2) * ηl ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum_eq, hsum_val] at hsum1
    linarith
  refine ⟨F, g, M, θ, s, B, Nset, σSq, x, 1, ηl, zero_lt_one, ?_, rfl, hFsmooth, ?_, ?_, ?_, ?_,
    hηl_pos, le_rfl, ?_⟩
  · intro w
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_one, inv_one, one_mul,
      Fin.sum_univ_one, F]
    positivity
  · refine ⟨zero_le_one, fun i w v ↦ ?_⟩
    rw [htcb i w, htcb i v]
    exact (hFsmooth i).lipschitz w v
  · refine ⟨fun _ _ ↦ le_rfl, fun b _ _ w ↦ ?_⟩
    fin_cases b
    simp [globalGrad_def, σSq, Nset]
  · refine ⟨le_rfl, zero_lt_one, fun i ↦ ?_⟩
    rw [htcb i x]
    have hhad : hadamard (g i x) (M i x) = vec1 (-1) := by
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [g, M, θ, thresholdMask_apply, x]
    simp [hhad, x]
  · refine ⟨by simp [s, B], fun a _ b _ hab ↦ False.elim (hab (Subsingleton.elim a b)), ?_⟩
    intro _ _ _ _ i
    fin_cases i
    simp [M, θ, thresholdMask_apply, Nset]
  · have hgrad : ‖globalGrad g x‖ ^ 2 = 1 := by
      simp [globalGrad_def, g, x, norm_sq_vec1]
    have hx0 : x = 0 := rfl
    rw [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hgrad, hx0]
    simp only [Fin.sum_univ_one, σSq, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    have hηl_sq_pos : 0 < ηl ^ 2 := sq_pos_of_pos hηl_pos
    nlinarith

end Erratum1Lemma2

/-! ### Erratum 2: Lemma C.4 (`appendix/proof.tex`, `\label{lemma:3}`, Eqs. (47)–(48)
`\label{eq2:47}`, `\label{eq:27}`) -/

section Erratum2Lemma3

/-- Concrete counterexample showing that the un-repaired weighted block-gradient error bound fails
when active blocks drop clients without block-gradient consistency: for `K = 1`, `N = 2`,
`A = 2`, `d = 2`, `L = 1`, `δ_t^2 = 0`, `x_t = (20, 0)`, `η_l = 1 / 24`, nonnegative
`1`-smooth objectives `F_0(w) = localDip (w_1)` and `F_1(w) = localDip (w_1 - 10)`
(`σ_0^2 = 0`, `σ_1^2 = 1/4`), and global threshold masks `M_0 = thresholdMask 10` and
`M_1 = thresholdMask 0`, all standing assumptions hold while the true block-`1` gradient at `x_t`
is `(0, 1/2)` and the active-client average over `N_1 = {1}` is `(0, 0)`, giving
`LHS = 1 / 4 > 1 / 8 = RHS`. -/
theorem lemma3_unrepaired_false_dropped_clients :
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g M : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ : Fin 2 → ℝ) (s : Finset (Fin 2)) (B Nset : Fin 2 → Finset (Fin 2))
      (σSq : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (L ηl : ℝ),
      0 < L ∧
      (∀ w, (0 : ℝ) ≤ globalObjective F w) ∧
      (∀ i, M i = thresholdMask (θ i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧
      IsMaskedLSmooth L g M θ ∧
      IsBoundedBlockVariance s B Nset g σSq ∧
      IsMaskedReductionAt g M θ 0 x ∧
      IsBlockMaskAligned s B Nset M x ∧
      (∀ b ∈ s, (Nset b).Nonempty) ∧
      0 < ηl ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * L * Real.sqrt (((1 : ℝ) + 1) * (2 : ℝ))) ∧
      4 * (2 : ℝ) * 0 * ‖x‖ ^ 2 +
          72 * (1 : ℝ) * (2 : ℝ) * ηl ^ 2 * L ^ 2 *
            ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) <
        ∑ b ∈ s,
          (((Nat.choose (Fintype.card (Fin 2)) 2 : ℝ) -
            (Nat.choose (Fintype.card (Fin 2) - (Nset b).card) 2 : ℝ)) /
            (Nat.choose (Fintype.card (Fin 2)) 2 : ℝ)) *
            ‖blockGradErrorVec (B b) (Nset b) g M θ 1 ηl x‖ ^ 2 := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦
    if i = 0 then localDip (w 1) else localDip (w 1 - 10)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i w ↦
    if i = 0 then vec2 0 (localDipDeriv (w 1)) else vec2 0 (localDipDeriv (w 1 - 10))
  let θ : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 0
  let M : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ thresholdMask (θ i)
  let s : Finset (Fin 2) := Finset.univ
  let B : Fin 2 → Finset (Fin 2) := fun b ↦ {b}
  let Nset : Fin 2 → Finset (Fin 2) := fun b ↦ if b = 0 then Finset.univ else {1}
  let σSq : Fin 2 → ℝ := fun b ↦ if b = 0 then 0 else 1 / 4
  let x : EuclideanSpace ℝ (Fin 2) := vec2 20 0
  let ηl : ℝ := 1 / 24
  have hFsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (F i) (g i) := by
    intro i
    fin_cases i
    · simpa [F, g] using hasLipschitzGrad_localDip_coord1
    · simpa [F, g] using hasLipschitzGrad_localDip_coord1_shift 10
  have htcb0 : ∀ w : EuclideanSpace ℝ (Fin 2), tcbGrad (g 0) (M 0) (θ 0) w = 0 := fun w ↦ by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · simp [g, tcbGrad_apply]
    · by_cases hw : (10 : ℝ) ≤ |w 1|
      · have hM1 : M 0 w 1 = 1 := by simp [M, θ, thresholdMask_apply, hw]
        have hderiv : localDipDeriv (w 1) = 0 :=
          localDipDeriv_eq_zero_of_abs_ge (le_trans (by norm_num) hw)
        simp [tcbGrad_apply, g, hM1, hderiv]
      · have hM0 : M 0 w 1 = 0 := by simp [M, θ, thresholdMask_apply, hw]
        simp [tcbGrad_apply, hM0]
  have htcb1 : ∀ w : EuclideanSpace ℝ (Fin 2), tcbGrad (g 1) (M 1) (θ 1) w = g 1 w := fun w ↦ by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j <;> simp [g, M, θ, tcbGrad_apply, thresholdMask_apply]
  have hld_neg10 : localDipDeriv (-10) = 0 :=
    localDipDeriv_eq_zero_of_abs_ge (by norm_num)
  have htcb_x : ∀ i : Fin 2, tcbGrad (g i) (M i) (θ i) x = 0 := by
    intro i
    fin_cases i
    · exact htcb0 x
    · change tcbGrad (g 1) (M 1) (θ 1) x = 0
      rw [htcb1 x]
      refine PiLp.ext fun j ↦ ?_
      fin_cases j
      · simp [g, x]
      · simp [g, x, hld_neg10]
  have hglobal : ∀ w : EuclideanSpace ℝ (Fin 2),
      globalGrad g w =
        vec2 0 ((1 / 2 : ℝ) * (localDipDeriv (w 1) + localDipDeriv (w 1 - 10))) := by
    intro w
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · simp [globalGrad_def, Fin.sum_univ_two, g]
    · simp [globalGrad_def, Fin.sum_univ_two, g]
      ring
  have herr0 : blockGradErrorVec (B 0) (Nset 0) g M θ 1 ηl x = 0 := by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j <;> simp [blockGradErrorVec_def, B, Nset, hglobal, htcb_x, blockRestrict_apply]
  have herr1 : blockGradErrorVec (B 1) (Nset 1) g M θ 1 ηl x = vec2 0 (1 / 2) := by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · simp [blockGradErrorVec_def, B, Nset, hglobal, htcb_x, blockRestrict_apply]
    · simp [blockGradErrorVec_def, B, Nset, hglobal, htcb_x, blockRestrict_apply, x,
        localDipDeriv_zero, hld_neg10]
  have hηl1 : ηl ≤ 1 / (2 * 1 * Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1))) := by
    dsimp only [ηl]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (2 * 1 * Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1))) ^ 2 ≤ 24 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hηl2 : ηl ≤ 1 / (6 * 1 * Real.sqrt (((1 : ℝ) + 1) * (2 : ℝ))) := by
    dsimp only [ηl]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (6 * 1 * Real.sqrt (((1 : ℝ) + 1) * (2 : ℝ))) ^ 2 ≤ 24 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  refine ⟨F, g, M, θ, s, B, Nset, σSq, x, 1, ηl, zero_lt_one, ?_, fun _ ↦ rfl, hFsmooth,
    ?_, ?_, ?_, ?_, fun b _ ↦ by fin_cases b <;> simp [Nset], by norm_num [ηl], hηl1, hηl2, ?_⟩
  · intro w
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, F]
    have h0 := localDip_nonneg (w 1)
    have h1 := localDip_nonneg (w 1 - 10)
    positivity
  · refine ⟨zero_le_one, fun i w v ↦ ?_⟩
    fin_cases i
    · change ‖tcbGrad (g 0) (M 0) (θ 0) w - tcbGrad (g 0) (M 0) (θ 0) v‖ ≤ 1 * ‖w - v‖
      rw [htcb0, htcb0]
      simp
    · change ‖tcbGrad (g 1) (M 1) (θ 1) w - tcbGrad (g 1) (M 1) (θ 1) v‖ ≤ 1 * ‖w - v‖
      rw [htcb1, htcb1]
      exact (hFsmooth 1).lipschitz w v
  · refine ⟨fun b _ ↦ by fin_cases b <;> simp [σSq], fun b _ _ w ↦ ?_⟩
    fin_cases b
    · simp only [B, Nset, σSq, g, hglobal w]
      simp [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, blockRestrict_apply,
        EuclideanSpace.real_norm_sq_eq]
    · change ((Nset 1).card : ℝ)⁻¹ *
          ∑ i ∈ Nset 1,
            ‖blockRestrict (B 1) (g i w) - blockRestrict (B 1) (globalGrad g w)‖ ^ 2 ≤
          σSq 1
      simp only [Nset, one_ne_zero, ↓reduceIte, Finset.card_singleton, Nat.cast_one, inv_one,
        Finset.sum_singleton, one_mul, B, σSq, g, hglobal w]
      rw [← blockRestrict_sub, norm_blockRestrict_sq_eq, Finset.sum_singleton, PiLp.sub_apply,
        vec2_apply, vec2_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      have hb0 := localDipDeriv_bounds (w 1)
      have hb1 := localDipDeriv_bounds (w 1 - 10)
      nlinarith
  · refine ⟨le_rfl, zero_lt_one, fun i ↦ ?_⟩
    rw [htcb_x i]
    fin_cases i
    · dsimp only
      have hhad : hadamard (g 0 x) (M 0 x) = 0 := by
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        · simp [g, M, θ, thresholdMask_apply]
        · simp [g, M, θ, thresholdMask_apply, x]
      simp [hhad]
    · dsimp only
      have hg1x : g 1 x = 0 := by
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        · simp [g, x]
        · simp [g, x, hld_neg10]
      simp [hg1x]
  · refine ⟨by ext j; fin_cases j <;> simp [s, B],
      fun a _ b _ hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [B], ?_⟩
    intro b _ j hj i
    rcases Finset.mem_singleton.mp hj with hjb
    rw [hjb]
    fin_cases b <;> fin_cases i
    · simp [M, θ, thresholdMask_apply, x, Nset]
      norm_num
    · simp [M, θ, thresholdMask_apply, Nset]
    · simp [M, θ, thresholdMask_apply, x, Nset]
    · simp [M, θ, thresholdMask_apply, Nset]
  · have h0 : blockGradErrorVec (B 0) Finset.univ g M θ 1 ηl x = 0 := by
      simpa [Nset] using herr0
    have h1 : blockGradErrorVec (B 1) {1} g M θ 1 ηl x = vec2 0 (1 / 2) := by
      simpa [Nset] using herr1
    have hlhs :
        (∑ b ∈ s,
          (((Nat.choose (Fintype.card (Fin 2)) 2 : ℝ) -
            (Nat.choose (Fintype.card (Fin 2) - (Nset b).card) 2 : ℝ)) /
            (Nat.choose (Fintype.card (Fin 2)) 2 : ℝ)) *
            ‖blockGradErrorVec (B b) (Nset b) g M θ 1 ηl x‖ ^ 2) = 1 / 4 := by
      simp only [s, Fin.sum_univ_two, Nset, ↓reduceIte, one_ne_zero, h0, h1, norm_zero,
        norm_sq_vec2, Finset.card_univ, Finset.card_singleton, Fintype.card_fin]
      norm_num
    have hsig : ∑ b ∈ s, σSq b = 1 / 4 := by simp [s, Fin.sum_univ_two, σSq]
    have hgrad : ‖globalGrad g x‖ ^ 2 = 1 / 4 := by
      rw [hglobal, norm_sq_vec2]
      simp [x, localDipDeriv_zero, hld_neg10]
      norm_num
    rw [hlhs, hsig, hgrad]
    norm_num [ηl]

/-- Concrete counterexample showing that the un-repaired `72 K A η_l^2 L^2` block-gradient error
bound fails at `K = 600` even in the homogeneous single-client setting (`N = 1`, `A = 1`, `d = 1`,
`L = 1`, `θ_0 = 0`, `M_0 = thresholdMask 0`, `F_0(w) = (1/2) (w_0 - 1)^2 ≥ 0`, `x_t = 0`,
`σ^2 = 0`, `δ_t^2 = 0`, `η_l = 1 / (2 √(K(K+1)))`), where block-gradient consistency holds
trivially, yet the weighted squared block-gradient error is at least `9 / 289 > 18 / 601`. -/
theorem lemma3_unrepaired_false_at_K600 :
    ∃ (F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g M : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ : Fin 1 → ℝ) (s : Finset (Fin 1)) (B Nset : Fin 1 → Finset (Fin 1))
      (σSq : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (L ηl : ℝ),
      0 < L ∧
      (∀ w, 0 ≤ globalObjective F w) ∧
      M 0 = thresholdMask (θ 0) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧
      IsMaskedLSmooth L g M θ ∧
      IsBoundedBlockVariance s B Nset g σSq ∧
      IsMaskedReductionAt g M θ 0 x ∧
      IsBlockMaskAligned s B Nset M x ∧
      IsBlockGradConsistent s B Nset g x ∧
      (∀ b ∈ s, (Nset b).Nonempty) ∧
      0 < ηl ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((600 : ℝ) * ((600 : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * L * Real.sqrt (((600 : ℝ) + 1) * (1 : ℝ))) ∧
      4 * (1 : ℝ) * 0 * ‖x‖ ^ 2 +
          72 * (600 : ℝ) * (1 : ℝ) * ηl ^ 2 * L ^ 2 *
            ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) <
        ∑ b ∈ s,
          (((Nat.choose (Fintype.card (Fin 1)) 1 : ℝ) -
            (Nat.choose (Fintype.card (Fin 1) - (Nset b).card) 1 : ℝ)) /
            (Nat.choose (Fintype.card (Fin 1)) 1 : ℝ)) *
            ‖blockGradErrorVec (B b) (Nset b) g M θ 600 ηl x‖ ^ 2 := by
  let F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ (1 / 2 : ℝ) * (w 0 - 1) ^ 2
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ w ↦ vec1 (w 0 - 1)
  let θ : Fin 1 → ℝ := fun _ ↦ 0
  let M : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ thresholdMask (θ i)
  let s : Finset (Fin 1) := Finset.univ
  let B : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  let Nset : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  let σSq : Fin 1 → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let ηl : ℝ := 1 / (2 * 1 * Real.sqrt ((600 : ℝ) * ((600 : ℝ) + 1)))
  have hηl_pos : 0 < ηl := by positivity
  have hηl_ub : ηl ≤ 1 / 1200 := by
    dsimp only [ηl]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (600 : ℝ) ≤ Real.sqrt ((600 : ℝ) * ((600 : ℝ) + 1)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      norm_num
    linarith
  have hηl_lb : (1 / 1202 : ℝ) ≤ ηl := by
    dsimp only [ηl]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : Real.sqrt ((600 : ℝ) * ((600 : ℝ) + 1)) ≤ 601 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  have hηl_sq : ηl ^ 2 = 1 / 1442400 := by
    dsimp only [ηl]
    rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hηl2 : ηl ≤ 1 / (6 * 1 * Real.sqrt (((600 : ℝ) + 1) * (1 : ℝ))) := by
    dsimp only [ηl]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (6 * 1 * Real.sqrt (((600 : ℝ) + 1) * (1 : ℝ))) ^ 2 ≤
        (2 * 1 * Real.sqrt ((600 : ℝ) * ((600 : ℝ) + 1))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      norm_num
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hFsmooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (F i) (g i) :=
    fun _ ↦ hasLipschitzGrad_shift_quad1 1
  have htcb : ∀ (i : Fin 1) (w : EuclideanSpace ℝ (Fin 1)),
      tcbGrad (g i) (M i) (θ i) w = vec1 (w 0 - 1) := by
    intro _ w
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    simp [g, M, θ, tcbGrad_apply, thresholdMask_apply]
  have hseq : ∀ k : ℕ,
      localUpdateSeq (g 0) (M 0) (θ 0) ηl 0 k = vec1 (1 - (1 - ηl) ^ k) := by
    intro k
    induction k with
    | zero =>
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        simp
    | succ k ih =>
        rw [localUpdateSeq_succ, ih, htcb 0]
        refine PiLp.ext fun j ↦ ?_
        fin_cases j
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply, pow_succ]
        ring
  have hgrad_step : ∀ k : ℕ,
      tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl 0 k) =
        vec1 (-((1 - ηl) ^ k)) := by
    intro k
    rw [hseq, htcb 0]
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    simp only [vec1_apply]
    ring
  have herr_vec :
      blockGradErrorVec (B 0) (Nset 0) g M θ 600 ηl x =
        vec1 (-(1 - (600 : ℝ)⁻¹ * ∑ k ∈ Finset.range 600, (1 - ηl) ^ k)) := by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    have hsum_apply :
        (∑ k ∈ Finset.range 600,
          tcbGrad (g 0) (M 0) (θ 0) (localUpdateSeq (g 0) (M 0) (θ 0) ηl 0 k)) ⟨0, by omega⟩ =
        ∑ k ∈ Finset.range 600, -((1 - ηl) ^ k) := by
      simp_rw [hgrad_step]
      induction (Finset.range 600) using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih => simp [Finset.sum_insert ha]
    have hx0 : x = 0 := rfl
    rw [blockGradErrorVec_def, hx0]
    simp only [B, Nset, Finset.card_univ, Fintype.card_fin, Nat.cast_one, one_mul,
      Fin.sum_univ_one, blockRestrict_univ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hsum_apply, Finset.sum_neg_distrib]
    simp only [globalGrad_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_one, inv_one, one_smul, g, PiLp.zero_apply, vec1_apply]
    ring
  have hpow_ub : ∀ k ∈ Finset.range 600,
      (1 - ηl) ^ k ≤ 1 - (3 / 4 : ℝ) * (k : ℝ) * ηl := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 600 := by
      exact_mod_cast (Nat.lt_iff_le_pred (by decide)).mp (Finset.mem_range.mp hk)
        |>.trans (by decide)
    have hkη_nonneg : 0 ≤ (k : ℝ) * ηl := mul_nonneg (Nat.cast_nonneg k) hηl_pos.le
    have hkη_ub : (k : ℝ) * ηl ≤ 1 / 2 := by
      have hm := mul_le_mul hk_le hηl_ub hηl_pos.le (by norm_num)
      linarith
    have hpow := one_sub_pow_le_one_sub_mul_add hηl_pos.le (hηl_ub.trans (by norm_num)) k
    have hquad_le : ((k : ℝ) ^ 2 / 2) * ηl ^ 2 ≤ (1 / 4 : ℝ) * ((k : ℝ) * ηl) := by
      have hid : ((k : ℝ) ^ 2 / 2) * ηl ^ 2 = ((k : ℝ) * ηl) * (((k : ℝ) * ηl) / 2) := by ring
      rw [hid]
      have hm := mul_le_mul_of_nonneg_left (by linarith : ((k : ℝ) * ηl) / 2 ≤ 1 / 4) hkη_nonneg
      linarith
    linarith
  have hsum_pow_ub :
      (∑ k ∈ Finset.range 600, (1 - ηl) ^ k) ≤ 600 - (269550 / 2 : ℝ) * ηl := by
    have hsum1 := Finset.sum_le_sum hpow_ub
    have hsum_k : (∑ k ∈ Finset.range 600, (k : ℝ)) = 179700 := by
      have h2 := sum_range_id_mul_two 600
      push_cast at h2
      linarith
    have hsum_rhs :
        (∑ k ∈ Finset.range 600, (1 - (3 / 4 : ℝ) * (k : ℝ) * ηl)) =
          600 - (269550 / 2 : ℝ) * ηl := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hmul :
          (∑ k ∈ Finset.range 600, (3 / 4 : ℝ) * (k : ℝ) * ηl) =
            (3 / 4 : ℝ) * (∑ k ∈ Finset.range 600, (k : ℝ)) * ηl := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hmul, hsum_k]
      norm_num
    linarith
  have hgap : (3 / 17 : ℝ) ≤ 1 - (600 : ℝ)⁻¹ * ∑ k ∈ Finset.range 600, (1 - ηl) ^ k := by
    linarith
  have hlhs_lb :
      (9 / 289 : ℝ) ≤
        ∑ b ∈ s,
          (((Nat.choose (Fintype.card (Fin 1)) 1 : ℝ) -
            (Nat.choose (Fintype.card (Fin 1) - (Nset b).card) 1 : ℝ)) /
            (Nat.choose (Fintype.card (Fin 1)) 1 : ℝ)) *
            ‖blockGradErrorVec (B b) (Nset b) g M θ 600 ηl x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hgap 2
    simp only [s, Fin.sum_univ_one, Nset, Finset.card_univ, Fintype.card_fin, Nat.sub_self,
      Nat.choose_self, Nat.cast_one, Nat.choose_zero_succ, Nat.cast_zero, sub_zero, div_one,
      one_mul, herr_vec, norm_sq_vec1]
    nlinarith
  refine ⟨F, g, M, θ, s, B, Nset, σSq, x, 1, ηl, zero_lt_one, ?_, rfl, hFsmooth, ?_, ?_, ?_, ?_,
    isBlockGradConsistent_of_eq_univ (fun _ _ ↦ rfl) g x, fun _ _ ↦ by simp [Nset],
    hηl_pos, le_rfl, hηl2, ?_⟩
  · intro w
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_one, inv_one, one_mul,
      Fin.sum_univ_one, F]
    positivity
  · refine ⟨zero_le_one, fun i w v ↦ ?_⟩
    rw [htcb i w, htcb i v]
    exact (hFsmooth i).lipschitz w v
  · refine ⟨fun _ _ ↦ le_rfl, fun b _ _ w ↦ ?_⟩
    fin_cases b
    simp [globalGrad_def, σSq, Nset]
  · refine ⟨le_rfl, zero_lt_one, fun i ↦ ?_⟩
    rw [htcb i x]
    have hhad : hadamard (g i x) (M i x) = vec1 (-1) := by
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [g, M, θ, thresholdMask_apply, x]
    simp [hhad, x]
  · refine ⟨by simp [s, B], fun a _ b _ hab ↦ False.elim (hab (Subsingleton.elim a b)), ?_⟩
    intro _ _ _ _ i
    fin_cases i
    simp [M, θ, thresholdMask_apply, Nset]
  · have hgrad : ‖globalGrad g x‖ ^ 2 = 1 := by
      simp [globalGrad_def, g, x, norm_sq_vec1]
    have hrhs_lt :
        4 * (1 : ℝ) * 0 * ‖x‖ ^ 2 +
            72 * (600 : ℝ) * (1 : ℝ) * ηl ^ 2 * (1 : ℝ) ^ 2 *
              ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) <
          9 / 289 := by
      simp only [s, Fin.sum_univ_one, σSq, x, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add]
      rw [hgrad, hηl_sq]
      norm_num
    exact lt_of_lt_of_le hrhs_lt hlhs_lb

end Erratum2Lemma3

end Papers.arxiv_2407_19389
