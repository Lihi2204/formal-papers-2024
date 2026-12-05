module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Multi-Species Tumor Growth Model: Parameters, Nonlinearities, and Observation Operators

Formalizes the scalar parameter vector `q`, Table 1 parameter bounds, smoothed Heaviside sigmoid
`smoothHeaviside`, hypoxia-mediated transition functions `alphaFn`, `betaFn`, `gammaFn`, the
piecewise-linear inhomogeneous logistic reaction factor `reacOxygenFactor` and reaction operator
`reacOp`, and the MRI observation operators `obsC`, `obsP`, `obsN`, `obsL` from Section 2 of
Ghafouri and Biros (`arXiv:2408.13903v1`).

## Main declarations

* `ModelParams`, `ModelParams.InPaperBounds`, `ModelParams.IsPhysical`, `ModelParams.midpoint`:
  the 10 scalar model parameters, Table 1 bounds, physical oxygen-threshold ordering
  `ohyp < oinv`, and an explicit physical midpoint witness.
* `smoothHeaviside`, `hasDerivAt_smoothHeaviside`, `alphaFn`, `betaFn`, `gammaFn`:
  smoothed Heaviside `Real.sigmoid (ω * x)` and species-transition functions (`ω = 32`).
* `reacOxygenFactor`, `reacOp`, `reacRate`, `diffCoeff`: piecewise-linear oxygen factor,
  inhomogeneous reaction rate `ρ * w + ρg * g`, reaction operator, and diffusion coefficient.
* `obsC`, `obsP`, `obsN`, `obsL`: MRI observation operators (`ω = 32` for `obsC, obsP, obsN` and
  `ω = 256` for `obsL`), strict `(0, 1)` range bounds including `obsP + obsN < obsC < 1`, and
  exact partial derivatives appearing in the adjoint terminal conditions.

## Source correspondence

* `methods.tex` (Table 1 `tab:notation`, Eqs. (2)–(8) `eq:reac`–`eq:gamma`,
  Eqs. (9)–(12) `eq:obs_c`–`eq:obs_l`), `results.tex` (Table 2 `tab:numerical_parameters`).

## Formalization notes

None in this module (Table 1 marginal boxes overlap when `ohyp ≥ oinv`; `ModelParams.IsPhysical`
makes the standing ordering `ohyp < oinv` explicit).
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open scoped Topology

noncomputable section

/-- The 10 scalar biophysical parameters of the multi-species tumor growth model. -/
@[ext]
structure ModelParams where
  /-- Proliferation coefficient in white matter (`ρ`). -/
  ρ : ℝ
  /-- Diffusion coefficient in white matter (`κ`). -/
  κ : ℝ
  /-- Transition coefficient from proliferative to infiltrative cells (`α₀`). -/
  α₀ : ℝ
  /-- Transition coefficient from infiltrative to proliferative cells (`β₀`). -/
  β₀ : ℝ
  /-- Necrosis transition coefficient (`γ₀`). -/
  γ₀ : ℝ
  /-- Oxygen consumption rate (`δ_c`). -/
  δc : ℝ
  /-- Oxygen supply rate (`δ_s`). -/
  δs : ℝ
  /-- Hypoxic oxygen threshold (`o_h`). -/
  ohyp : ℝ
  /-- Invasive oxygen threshold (`o_i`). -/
  oinv : ℝ
  /-- Edema threshold for infiltrative concentration (`i_e`). -/
  iₑ : ℝ

namespace ModelParams

/-- The parameter bounds listed in Table 1 (`tab:notation`). -/
def InPaperBounds (q : ModelParams) : Prop :=
  5 ≤ q.ρ ∧ q.ρ ≤ 25 ∧
  0.001 ≤ q.κ ∧ q.κ ≤ 0.1 ∧
  0.1 ≤ q.α₀ ∧ q.α₀ ≤ 10 ∧
  0.1 ≤ q.β₀ ∧ q.β₀ ≤ 15 ∧
  1 ≤ q.γ₀ ∧ q.γ₀ ≤ 20 ∧
  1 ≤ q.δc ∧ q.δc ≤ 20 ∧
  1 ≤ q.δs ∧ q.δs ≤ 8 ∧
  0.001 ≤ q.ohyp ∧ q.ohyp ≤ 0.8 ∧
  0.2 ≤ q.oinv ∧ q.oinv ≤ 1 ∧
  0.001 ≤ q.iₑ ∧ q.iₑ ≤ 0.3

theorem inPaperBounds_def (q : ModelParams) :
    q.InPaperBounds ↔
      5 ≤ q.ρ ∧ q.ρ ≤ 25 ∧
      0.001 ≤ q.κ ∧ q.κ ≤ 0.1 ∧
      0.1 ≤ q.α₀ ∧ q.α₀ ≤ 10 ∧
      0.1 ≤ q.β₀ ∧ q.β₀ ≤ 15 ∧
      1 ≤ q.γ₀ ∧ q.γ₀ ≤ 20 ∧
      1 ≤ q.δc ∧ q.δc ≤ 20 ∧
      1 ≤ q.δs ∧ q.δs ≤ 8 ∧
      0.001 ≤ q.ohyp ∧ q.ohyp ≤ 0.8 ∧
      0.2 ≤ q.oinv ∧ q.oinv ≤ 1 ∧
      0.001 ≤ q.iₑ ∧ q.iₑ ≤ 0.3 := Iff.rfl

/-- Physical parameter admissibility: Table 1 bounds together with `ohyp < oinv`. -/
def IsPhysical (q : ModelParams) : Prop :=
  q.InPaperBounds ∧ q.ohyp < q.oinv

theorem isPhysical_def (q : ModelParams) :
    q.IsPhysical ↔ q.InPaperBounds ∧ q.ohyp < q.oinv := Iff.rfl

/-- Gray-matter proliferation rate `ρ_g = 0.2 * ρ`. -/
def ρg (q : ModelParams) : ℝ := 0.2 * q.ρ

/-- Gray-matter diffusion rate `κ_g = 0.2 * κ`. -/
def κg (q : ModelParams) : ℝ := 0.2 * q.κ

/-- Mitosis oxygen threshold `o_m = (o_i + o_h) / 2`. -/
def om (q : ModelParams) : ℝ := (q.oinv + q.ohyp) / 2

theorem ρg_def (q : ModelParams) : q.ρg = 0.2 * q.ρ := rfl
theorem κg_def (q : ModelParams) : q.κg = 0.2 * q.κ := rfl
theorem om_def (q : ModelParams) : q.om = (q.oinv + q.ohyp) / 2 := rfl

lemma om_lt_oinv {q : ModelParams} (h : q.ohyp < q.oinv) : q.om < q.oinv := by
  rw [om_def]; linarith

lemma ohyp_lt_om {q : ModelParams} (h : q.ohyp < q.oinv) : q.ohyp < q.om := by
  rw [om_def]; linarith

lemma oinv_sub_om_pos {q : ModelParams} (h : q.ohyp < q.oinv) : 0 < q.oinv - q.om :=
  sub_pos.mpr (om_lt_oinv h)

lemma IsPhysical.pos_all {q : ModelParams} (hq : q.IsPhysical) :
    0 < q.ρ ∧ 0 < q.κ ∧ 0 < q.α₀ ∧ 0 < q.β₀ ∧ 0 < q.γ₀ ∧
    0 < q.δc ∧ 0 < q.δs ∧ 0 < q.ohyp ∧ 0 < q.oinv ∧ 0 < q.iₑ := by
  rcases hq.1 with ⟨h1, -, h2, -, h3, -, h4, -, h5, -, h6, -, h7, -, h8, -, h9, -, h10, -⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit midpoint witness in the interior of Table 1 bounds with `ohyp < oinv`. -/
def midpoint : ModelParams where
  ρ := 15
  κ := 0.0505
  α₀ := 5.05
  β₀ := 7.55
  γ₀ := 10.5
  δc := 10.5
  δs := 4.5
  ohyp := 0.4005
  oinv := 0.6
  iₑ := 0.1505

theorem isPhysical_midpoint : midpoint.IsPhysical := by
  refine ⟨?_, by norm_num [midpoint]⟩
  dsimp [InPaperBounds, midpoint]
  norm_num

theorem midpoint_ρ : midpoint.ρ = 15 := rfl
theorem midpoint_κ : midpoint.κ = 0.0505 := rfl
theorem midpoint_α₀ : midpoint.α₀ = 5.05 := rfl
theorem midpoint_β₀ : midpoint.β₀ = 7.55 := rfl
theorem midpoint_γ₀ : midpoint.γ₀ = 10.5 := rfl
theorem midpoint_δc : midpoint.δc = 10.5 := rfl
theorem midpoint_δs : midpoint.δs = 4.5 := rfl
theorem midpoint_ohyp : midpoint.ohyp = 0.4005 := rfl
theorem midpoint_oinv : midpoint.oinv = 0.6 := rfl
theorem midpoint_iₑ : midpoint.iₑ = 0.1505 := rfl

theorem midpoint_om : midpoint.om = 0.50025 := by
  rw [om_def, midpoint_oinv, midpoint_ohyp]
  norm_num

end ModelParams

/-! ### Smoothed Heaviside and Species Transition Functions -/

/-- Smoothed Heaviside function `H_ω(x) = (1 + exp (-ω x))⁻¹ = Real.sigmoid (ω * x)`. -/
def smoothHeaviside (ω x : ℝ) : ℝ := Real.sigmoid (ω * x)

theorem smoothHeaviside_def (ω x : ℝ) :
    smoothHeaviside ω x = Real.sigmoid (ω * x) := rfl

lemma smoothHeaviside_eq_inv (ω x : ℝ) :
    smoothHeaviside ω x = (1 + Real.exp (-(ω * x)))⁻¹ := rfl

@[bound]
lemma smoothHeaviside_pos (ω x : ℝ) : 0 < smoothHeaviside ω x :=
  Real.sigmoid_pos _

@[bound]
lemma smoothHeaviside_nonneg (ω x : ℝ) : 0 ≤ smoothHeaviside ω x :=
  (smoothHeaviside_pos ω x).le

@[bound]
lemma smoothHeaviside_lt_one (ω x : ℝ) : smoothHeaviside ω x < 1 :=
  Real.sigmoid_lt_one _

@[bound]
lemma smoothHeaviside_le_one (ω x : ℝ) : smoothHeaviside ω x ≤ 1 :=
  (smoothHeaviside_lt_one ω x).le

lemma smoothHeaviside_neg (ω x : ℝ) :
    smoothHeaviside ω (-x) = 1 - smoothHeaviside ω x := by
  simpa [smoothHeaviside_def, mul_neg] using Real.sigmoid_neg (ω * x)

lemma smoothHeaviside_strictMono {ω : ℝ} (hω : 0 < ω) :
    StrictMono (smoothHeaviside ω) := fun _ _ hab ↦
  Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hab hω)

lemma hasDerivAt_smoothHeaviside (ω x : ℝ) :
    HasDerivAt (smoothHeaviside ω)
      (ω * smoothHeaviside ω x * (1 - smoothHeaviside ω x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
    simpa using (hasDerivAt_id x).const_mul ω
  have h2 := (Real.hasDerivAt_sigmoid (ω * x)).comp x h1
  rw [show Real.sigmoid (ω * x) * (1 - Real.sigmoid (ω * x)) * ω =
      ω * smoothHeaviside ω x * (1 - smoothHeaviside ω x) by
    rw [smoothHeaviside_def]; ring] at h2
  exact h2

lemma contDiff_smoothHeaviside (ω : ℝ) : ContDiff ℝ ⊤ (smoothHeaviside ω) :=
  contDiff_sigmoid.comp (contDiff_const.mul contDiff_id)

/-- Derivative `H'_ω(x) = ω * H_ω(x) * (1 - H_ω(x))`. -/
def smoothHeavisideDeriv (ω x : ℝ) : ℝ :=
  ω * smoothHeaviside ω x * (1 - smoothHeaviside ω x)

theorem smoothHeavisideDeriv_def (ω x : ℝ) :
    smoothHeavisideDeriv ω x = ω * smoothHeaviside ω x * (1 - smoothHeaviside ω x) := rfl

lemma deriv_smoothHeaviside (ω x : ℝ) :
    deriv (smoothHeaviside ω) x = smoothHeavisideDeriv ω x :=
  (hasDerivAt_smoothHeaviside ω x).deriv

lemma smoothHeavisideDeriv_pos {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    0 < smoothHeavisideDeriv ω x := by
  rw [smoothHeavisideDeriv_def]
  have h0 := smoothHeaviside_pos ω x
  have h1 : 0 < 1 - smoothHeaviside ω x := sub_pos.mpr (smoothHeaviside_lt_one ω x)
  positivity

/-- Shape factor `ω = 32` for `α, β, γ` and `O_c, O_p, O_n` (`tab:numerical_parameters`). -/
def omegaStandard : ℝ := 32

theorem omegaStandard_def : omegaStandard = 32 := rfl

/-- Shape factor `ω = 256` for edema threshold `H(i - i_e)` (`tab:numerical_parameters`). -/
def omegaEdema : ℝ := 256

theorem omegaEdema_def : omegaEdema = 256 := rfl

/-- Proliferative-to-infiltrative transition function `α(o) = α₀ * H_{32}(o_i - o)`. -/
def alphaFn (q : ModelParams) (o : ℝ) : ℝ :=
  q.α₀ * smoothHeaviside omegaStandard (q.oinv - o)

/-- Infiltrative-to-proliferative transition function `β(o) = β₀ * H_{32}(o - o_i)`. -/
def betaFn (q : ModelParams) (o : ℝ) : ℝ :=
  q.β₀ * smoothHeaviside omegaStandard (o - q.oinv)

/-- Necrosis transition function `γ(o) = γ₀ * H_{32}(o_h - o)`. -/
def gammaFn (q : ModelParams) (o : ℝ) : ℝ :=
  q.γ₀ * smoothHeaviside omegaStandard (q.ohyp - o)

theorem alphaFn_def (q : ModelParams) (o : ℝ) :
    alphaFn q o = q.α₀ * smoothHeaviside omegaStandard (q.oinv - o) := rfl

theorem betaFn_def (q : ModelParams) (o : ℝ) :
    betaFn q o = q.β₀ * smoothHeaviside omegaStandard (o - q.oinv) := rfl

theorem gammaFn_def (q : ModelParams) (o : ℝ) :
    gammaFn q o = q.γ₀ * smoothHeaviside omegaStandard (q.ohyp - o) := rfl

lemma alphaFn_nonneg {q : ModelParams} (hα : 0 ≤ q.α₀) (o : ℝ) : 0 ≤ alphaFn q o :=
  mul_nonneg hα (smoothHeaviside_nonneg _ _)

lemma betaFn_nonneg {q : ModelParams} (hβ : 0 ≤ q.β₀) (o : ℝ) : 0 ≤ betaFn q o :=
  mul_nonneg hβ (smoothHeaviside_nonneg _ _)

lemma gammaFn_nonneg {q : ModelParams} (hγ : 0 ≤ q.γ₀) (o : ℝ) : 0 ≤ gammaFn q o :=
  mul_nonneg hγ (smoothHeaviside_nonneg _ _)

lemma alphaFn_le {q : ModelParams} (hα : 0 ≤ q.α₀) (o : ℝ) : alphaFn q o ≤ q.α₀ := by
  rw [alphaFn_def]
  exact mul_le_of_le_one_right hα (smoothHeaviside_le_one omegaStandard (q.oinv - o))

lemma betaFn_le {q : ModelParams} (hβ : 0 ≤ q.β₀) (o : ℝ) : betaFn q o ≤ q.β₀ := by
  rw [betaFn_def]
  exact mul_le_of_le_one_right hβ (smoothHeaviside_le_one omegaStandard (o - q.oinv))

lemma gammaFn_le {q : ModelParams} (hγ : 0 ≤ q.γ₀) (o : ℝ) : gammaFn q o ≤ q.γ₀ := by
  rw [gammaFn_def]
  exact mul_le_of_le_one_right hγ (smoothHeaviside_le_one omegaStandard (q.ohyp - o))

lemma hasDerivAt_alphaFn (q : ModelParams) (o : ℝ) :
    HasDerivAt (alphaFn q) (-q.α₀ * smoothHeavisideDeriv omegaStandard (q.oinv - o)) o := by
  have hlin : HasDerivAt (fun x : ℝ ↦ q.oinv - x) (-1) o :=
    (hasDerivAt_id o).const_sub q.oinv
  have hcomp := ((hasDerivAt_smoothHeaviside omegaStandard (q.oinv - o)).comp o hlin).const_mul q.α₀
  rw [show q.α₀ * (omegaStandard * smoothHeaviside omegaStandard (q.oinv - o) *
      (1 - smoothHeaviside omegaStandard (q.oinv - o)) * -1) =
      -q.α₀ * smoothHeavisideDeriv omegaStandard (q.oinv - o) by
    rw [smoothHeavisideDeriv_def]; ring] at hcomp
  exact hcomp

lemma hasDerivAt_betaFn (q : ModelParams) (o : ℝ) :
    HasDerivAt (betaFn q) (q.β₀ * smoothHeavisideDeriv omegaStandard (o - q.oinv)) o := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x - q.oinv) 1 o :=
    (hasDerivAt_id o).sub_const q.oinv
  have hcomp := ((hasDerivAt_smoothHeaviside omegaStandard (o - q.oinv)).comp o hlin).const_mul q.β₀
  rw [show q.β₀ * (omegaStandard * smoothHeaviside omegaStandard (o - q.oinv) *
      (1 - smoothHeaviside omegaStandard (o - q.oinv)) * 1) =
      q.β₀ * smoothHeavisideDeriv omegaStandard (o - q.oinv) by
    rw [smoothHeavisideDeriv_def]; ring] at hcomp
  exact hcomp

lemma hasDerivAt_gammaFn (q : ModelParams) (o : ℝ) :
    HasDerivAt (gammaFn q) (-q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - o)) o := by
  have hlin : HasDerivAt (fun x : ℝ ↦ q.ohyp - x) (-1) o :=
    (hasDerivAt_id o).const_sub q.ohyp
  have hcomp := ((hasDerivAt_smoothHeaviside omegaStandard (q.ohyp - o)).comp o hlin).const_mul q.γ₀
  rw [show q.γ₀ * (omegaStandard * smoothHeaviside omegaStandard (q.ohyp - o) *
      (1 - smoothHeaviside omegaStandard (q.ohyp - o)) * -1) =
      -q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - o) by
    rw [smoothHeavisideDeriv_def]; ring] at hcomp
  exact hcomp

lemma contDiff_alphaFn (q : ModelParams) : ContDiff ℝ ⊤ (alphaFn q) :=
  contDiff_const.mul
    ((contDiff_smoothHeaviside omegaStandard).comp (contDiff_const.sub contDiff_id))

lemma contDiff_betaFn (q : ModelParams) : ContDiff ℝ ⊤ (betaFn q) :=
  contDiff_const.mul
    ((contDiff_smoothHeaviside omegaStandard).comp (contDiff_id.sub contDiff_const))

lemma contDiff_gammaFn (q : ModelParams) : ContDiff ℝ ⊤ (gammaFn q) :=
  contDiff_const.mul
    ((contDiff_smoothHeaviside omegaStandard).comp (contDiff_const.sub contDiff_id))

/-! ### Reaction and Diffusion Coefficients and Operators -/

/-- Piecewise-linear oxygen modulation factor in the reaction operator `R` (`eq:reac`). -/
def reacOxygenFactor (q : ModelParams) (o : ℝ) : ℝ :=
  if q.oinv < o then 1
  else if q.om ≤ o then (o - q.om) / (q.oinv - q.om)
  else 0

theorem reacOxygenFactor_def (q : ModelParams) (o : ℝ) :
    reacOxygenFactor q o =
      if q.oinv < o then 1
      else if q.om ≤ o then (o - q.om) / (q.oinv - q.om)
      else 0 := rfl

lemma reacOxygenFactor_of_gt {q : ModelParams} {o : ℝ} (ho : q.oinv < o) :
    reacOxygenFactor q o = 1 := by
  rw [reacOxygenFactor_def]; split_ifs; rfl

lemma reacOxygenFactor_of_between {q : ModelParams} {o : ℝ}
    (h1 : q.om ≤ o) (h2 : o ≤ q.oinv) :
    reacOxygenFactor q o = (o - q.om) / (q.oinv - q.om) := by
  rw [reacOxygenFactor_def]
  split_ifs
  · linarith
  · rfl

lemma reacOxygenFactor_of_lt {q : ModelParams} (hq : q.ohyp < q.oinv) {o : ℝ} (ho : o < q.om) :
    reacOxygenFactor q o = 0 := by
  rw [reacOxygenFactor_def]
  split_ifs
  · linarith [q.om_lt_oinv hq]
  · linarith
  · rfl

lemma reacOxygenFactor_nonneg {q : ModelParams} (hq : q.ohyp < q.oinv) (o : ℝ) :
    0 ≤ reacOxygenFactor q o := by
  have hden := q.oinv_sub_om_pos hq
  rw [reacOxygenFactor_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · exact div_nonneg (sub_nonneg.mpr h2) hden.le
  · exact le_rfl

lemma reacOxygenFactor_le_one {q : ModelParams} (hq : q.ohyp < q.oinv) (o : ℝ) :
    reacOxygenFactor q o ≤ 1 := by
  have hden := q.oinv_sub_om_pos hq
  rw [reacOxygenFactor_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (div_le_one hden).mpr (by linarith)
  · exact zero_le_one

private lemma abs_min_sub_min_le_abs' (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp only [min_eq_left hac, min_eq_left hbc, le_rfl]
  · simp only [min_eq_left hac, min_eq_right hcb, abs_sub_le_iff]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · simp only [min_eq_right hca, min_eq_left hbc, abs_sub_le_iff]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · simp only [min_eq_right hca, min_eq_right hcb, sub_self, abs_zero, abs_nonneg]

lemma reacOxygenFactor_lipschitz {q : ModelParams} (hq : q.ohyp < q.oinv) :
    LipschitzWith (Real.toNNReal (q.oinv - q.om)⁻¹) (reacOxygenFactor q) := by
  have hden : 0 < q.oinv - q.om := q.oinv_sub_om_pos hq
  have hclamp : reacOxygenFactor q =
      fun o ↦ max 0 (min 1 ((o - q.om) / (q.oinv - q.om))) := by
    ext o
    rw [reacOxygenFactor_def]
    split_ifs with h1 h2
    · have hge : 1 ≤ (o - q.om) / (q.oinv - q.om) :=
        (one_le_div hden).mpr (by linarith)
      rw [min_eq_left hge, max_eq_right zero_le_one]
    · have hle : (o - q.om) / (q.oinv - q.om) ≤ 1 :=
        (div_le_one hden).mpr (by linarith)
      have hge : 0 ≤ (o - q.om) / (q.oinv - q.om) :=
        div_nonneg (sub_nonneg.mpr h2) hden.le
      rw [min_eq_right hle, max_eq_right hge]
    · have hle0 : (o - q.om) / (q.oinv - q.om) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      have hle1 : (o - q.om) / (q.oinv - q.om) ≤ 1 := hle0.trans zero_le_one
      rw [min_eq_right hle1, max_eq_left hle0]
  rw [hclamp]
  refine LipschitzWith.of_dist_le_mul fun o₁ o₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hden.le), Real.dist_eq, Real.dist_eq]
  have h1 : |max 0 (min 1 ((o₁ - q.om) / (q.oinv - q.om))) -
      max 0 (min 1 ((o₂ - q.om) / (q.oinv - q.om)))| ≤
      |min 1 ((o₁ - q.om) / (q.oinv - q.om)) -
        min 1 ((o₂ - q.om) / (q.oinv - q.om))| := by
    rw [max_comm 0 _, max_comm 0 _]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min 1 ((o₁ - q.om) / (q.oinv - q.om)) -
      min 1 ((o₂ - q.om) / (q.oinv - q.om))| ≤
      |(o₁ - q.om) / (q.oinv - q.om) - (o₂ - q.om) / (q.oinv - q.om)| := by
    rw [min_comm 1 _, min_comm 1 _]
    exact abs_min_sub_min_le_abs' _ _ _
  have h3 : |(o₁ - q.om) / (q.oinv - q.om) - (o₂ - q.om) / (q.oinv - q.om)| =
      (q.oinv - q.om)⁻¹ * |o₁ - o₂| := by
    rw [← sub_div, show o₁ - q.om - (o₂ - q.om) = o₁ - o₂ by ring,
      abs_div, abs_of_pos hden, div_eq_inv_mul]
  exact h1.trans (h2.trans_eq h3)

lemma continuous_reacOxygenFactor {q : ModelParams} (hq : q.ohyp < q.oinv) :
    Continuous (reacOxygenFactor q) :=
  (reacOxygenFactor_lipschitz hq).continuous

/-- Oxygen derivative of `reacOxygenFactor q` away from the two thresholds `o_m` and `o_i`. -/
def reacOxygenFactorDeriv (q : ModelParams) (o : ℝ) : ℝ :=
  if q.om < o ∧ o < q.oinv then (q.oinv - q.om)⁻¹ else 0

theorem reacOxygenFactorDeriv_def (q : ModelParams) (o : ℝ) :
    reacOxygenFactorDeriv q o =
      if q.om < o ∧ o < q.oinv then (q.oinv - q.om)⁻¹ else 0 := rfl

lemma hasDerivAt_reacOxygenFactor_of_gt {q : ModelParams} {o : ℝ} (ho : q.oinv < o) :
    HasDerivAt (reacOxygenFactor q) 0 o := by
  have hev : reacOxygenFactor q =ᶠ[𝓝 o] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ho] with x hx
    exact reacOxygenFactor_of_gt hx
  exact (hasDerivAt_const o 1).congr_of_eventuallyEq hev

lemma hasDerivAt_reacOxygenFactor_of_lt {q : ModelParams} (hq : q.ohyp < q.oinv)
    {o : ℝ} (ho : o < q.om) :
    HasDerivAt (reacOxygenFactor q) 0 o := by
  have hev : reacOxygenFactor q =ᶠ[𝓝 o] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ho] with x hx
    exact reacOxygenFactor_of_lt hq hx
  exact (hasDerivAt_const o 0).congr_of_eventuallyEq hev

lemma hasDerivAt_reacOxygenFactor_of_between {q : ModelParams}
    {o : ℝ} (h1 : q.om < o) (h2 : o < q.oinv) :
    HasDerivAt (reacOxygenFactor q) (q.oinv - q.om)⁻¹ o := by
  have hev : reacOxygenFactor q =ᶠ[𝓝 o] fun x ↦ (x - q.om) / (q.oinv - q.om) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with x hx
    exact reacOxygenFactor_of_between hx.1.le hx.2.le
  have hd : HasDerivAt (fun x ↦ (x - q.om) / (q.oinv - q.om)) (q.oinv - q.om)⁻¹ o := by
    simpa [div_eq_inv_mul, mul_comm] using
      ((hasDerivAt_id o).sub_const q.om).div_const (q.oinv - q.om)
  exact hd.congr_of_eventuallyEq hev

lemma hasDerivAt_reacOxygenFactor_of_ne {q : ModelParams} (hq : q.ohyp < q.oinv)
    {o : ℝ} (h1 : o ≠ q.om) (h2 : o ≠ q.oinv) :
    HasDerivAt (reacOxygenFactor q) (reacOxygenFactorDeriv q o) o := by
  rcases lt_or_gt_of_ne h2 with hoi | hio
  · rcases lt_or_gt_of_ne h1 with hom | hmo
    · rw [reacOxygenFactorDeriv]
      split_ifs with h
      · linarith
      · exact hasDerivAt_reacOxygenFactor_of_lt hq hom
    · rw [reacOxygenFactorDeriv]
      split_ifs with h
      · exact hasDerivAt_reacOxygenFactor_of_between hmo hoi
      · exact absurd ⟨hmo, hoi⟩ h
  · rw [reacOxygenFactorDeriv]
    split_ifs with h
    · linarith
    · exact hasDerivAt_reacOxygenFactor_of_gt hio

/-- Inhomogeneous proliferation rate `ρ_m = ρ w + ρ_g g`. -/
def reacRate (q : ModelParams) (w g : ℝ) : ℝ := q.ρ * w + q.ρg * g

theorem reacRate_def (q : ModelParams) (w g : ℝ) :
    reacRate q w g = q.ρ * w + q.ρg * g := rfl

lemma reacRate_zero_gray (q : ModelParams) (w : ℝ) :
    reacRate q w 0 = q.ρ * w := by simp [reacRate_def]

/-- Inhomogeneous diffusion rate `k = κ w + κ_g g`. -/
def diffCoeff (q : ModelParams) (w g : ℝ) : ℝ := q.κ * w + q.κg * g

theorem diffCoeff_def (q : ModelParams) (w g : ℝ) :
    diffCoeff q w g = q.κ * w + q.κg * g := rfl

lemma diffCoeff_zero_gray (q : ModelParams) (w : ℝ) :
    diffCoeff q w 0 = q.κ * w := by simp [diffCoeff_def]

/-- Nonlinear reaction operator `R s = reacOxygenFactor q o * reacRate q w g * s * (1 - c)`
(`eq:reac`). -/
def reacOp (q : ModelParams) (w g c o s : ℝ) : ℝ :=
  reacOxygenFactor q o * reacRate q w g * s * (1 - c)

theorem reacOp_def (q : ModelParams) (w g c o s : ℝ) :
    reacOp q w g c o s = reacOxygenFactor q o * reacRate q w g * s * (1 - c) := rfl

/-- Partial derivative `∂(R p)/∂p` with `c = p + i + n`. -/
def reacOpDerivSelf (q : ModelParams) (w g c o s : ℝ) : ℝ :=
  reacOxygenFactor q o * reacRate q w g * (1 - c - s)

/-- Partial derivative `∂(R s)/∂u` with respect to another species (`c = p + i + n`). -/
def reacOpDerivOther (q : ModelParams) (w g o s : ℝ) : ℝ :=
  -(reacOxygenFactor q o * reacRate q w g * s)

/-- Partial derivative `∂(R s)/∂w`. -/
def reacOpDerivW (q : ModelParams) (c o s : ℝ) : ℝ :=
  reacOxygenFactor q o * q.ρ * s * (1 - c)

/-- Partial derivative `∂(R s)/∂ρ` in 1D (`g = 0`). -/
def reacOpDerivRho1D (q : ModelParams) (w c o s : ℝ) : ℝ :=
  reacOxygenFactor q o * w * s * (1 - c)

/-- Partial derivative `∂(R s)/∂o` away from `o = o_m, o_i`. -/
def reacOpDerivO (q : ModelParams) (w g c o s : ℝ) : ℝ :=
  reacOxygenFactorDeriv q o * reacRate q w g * s * (1 - c)

theorem reacOpDerivSelf_def (q : ModelParams) (w g c o s : ℝ) :
    reacOpDerivSelf q w g c o s =
      reacOxygenFactor q o * reacRate q w g * (1 - c - s) := rfl

theorem reacOpDerivOther_def (q : ModelParams) (w g o s : ℝ) :
    reacOpDerivOther q w g o s = -(reacOxygenFactor q o * reacRate q w g * s) := rfl

theorem reacOpDerivW_def (q : ModelParams) (c o s : ℝ) :
    reacOpDerivW q c o s = reacOxygenFactor q o * q.ρ * s * (1 - c) := rfl

theorem reacOpDerivRho1D_def (q : ModelParams) (w c o s : ℝ) :
    reacOpDerivRho1D q w c o s = reacOxygenFactor q o * w * s * (1 - c) := rfl

theorem reacOpDerivO_def (q : ModelParams) (w g c o s : ℝ) :
    reacOpDerivO q w g c o s =
      reacOxygenFactorDeriv q o * reacRate q w g * s * (1 - c) := rfl

lemma hasDerivAt_reacOp_self (q : ModelParams) (w g i n o p : ℝ) :
    HasDerivAt (fun p' ↦ reacOp q w g (p' + i + n) o p')
      (reacOpDerivSelf q w g (p + i + n) o p) p := by
  have hp : HasDerivAt (fun p' : ℝ ↦ p') 1 p := hasDerivAt_id p
  have hc : HasDerivAt (fun p' : ℝ ↦ 1 - (p' + i + n)) (-1) p :=
    ((hp.add_const i).add_const n).const_sub 1
  have hm := (hp.const_mul (reacOxygenFactor q o * reacRate q w g)).fun_mul hc
  have heq : (fun p' ↦ reacOp q w g (p' + i + n) o p') =
      fun p' ↦ (reacOxygenFactor q o * reacRate q w g * p') * (1 - (p' + i + n)) := rfl
  rw [heq]
  rw [show reacOxygenFactor q o * reacRate q w g * 1 * (1 - (p + i + n)) +
      reacOxygenFactor q o * reacRate q w g * p * -1 =
      reacOpDerivSelf q w g (p + i + n) o p by
    rw [reacOpDerivSelf]; ring] at hm
  exact hm

lemma hasDerivAt_reacOp_other (q : ModelParams) (w g u_other o s u : ℝ) :
    HasDerivAt (fun u' ↦ reacOp q w g (u' + u_other) o s)
      (reacOpDerivOther q w g o s) u := by
  have hc : HasDerivAt (fun u' : ℝ ↦ 1 - (u' + u_other)) (-1) u :=
    ((hasDerivAt_id u).add_const u_other).const_sub 1
  have hm := hc.const_mul (reacOxygenFactor q o * reacRate q w g * s)
  have heq : (fun u' ↦ reacOp q w g (u' + u_other) o s) =
      fun u' ↦ reacOxygenFactor q o * reacRate q w g * s * (1 - (u' + u_other)) := rfl
  rw [heq]
  rw [show reacOxygenFactor q o * reacRate q w g * s * -1 =
      reacOpDerivOther q w g o s by
    rw [reacOpDerivOther]; ring] at hm
  exact hm

lemma hasDerivAt_reacOp_w1D (q : ModelParams) (c o s w : ℝ) :
    HasDerivAt (fun w' ↦ reacOp q w' 0 c o s) (reacOpDerivW q c o s) w := by
  have h1 : HasDerivAt (fun w' : ℝ ↦ reacOxygenFactor q o * (q.ρ * w'))
      (reacOxygenFactor q o * q.ρ) w := by
    simpa using ((hasDerivAt_id w).const_mul q.ρ).const_mul (reacOxygenFactor q o)
  have hm := (h1.mul_const s).mul_const (1 - c)
  have heq : (fun w' ↦ reacOp q w' 0 c o s) =
      fun w' ↦ reacOxygenFactor q o * (q.ρ * w') * s * (1 - c) := by
    ext w'; simp only [reacOp_def, reacRate_zero_gray]
  rw [heq]
  rw [show reacOxygenFactor q o * q.ρ * s * (1 - c) = reacOpDerivW q c o s by rfl] at hm
  exact hm

lemma hasDerivAt_reacOp_rho1D (q : ModelParams) (w c o s : ℝ) :
    HasDerivAt (fun ρ' ↦ reacOp { q with ρ := ρ' } w 0 c o s)
      (reacOpDerivRho1D q w c o s) q.ρ := by
  have h1 : HasDerivAt (fun ρ' : ℝ ↦ reacOxygenFactor q o * (ρ' * w))
      (reacOxygenFactor q o * w) q.ρ := by
    simpa using ((hasDerivAt_id q.ρ).mul_const w).const_mul (reacOxygenFactor q o)
  have hm := (h1.mul_const s).mul_const (1 - c)
  have heq : (fun ρ' ↦ reacOp { q with ρ := ρ' } w 0 c o s) =
      fun ρ' ↦ reacOxygenFactor q o * (ρ' * w) * s * (1 - c) := by
    ext ρ'
    have hof : reacOxygenFactor { q with ρ := ρ' } o = reacOxygenFactor q o := rfl
    simp only [reacOp_def, reacRate_zero_gray, hof]
  rw [heq]
  rw [show reacOxygenFactor q o * w * s * (1 - c) = reacOpDerivRho1D q w c o s by rfl] at hm
  exact hm

/-! ### MRI Observation Operators (`eq:obs_c`–`eq:obs_l`) -/

/-- Total tumor observation operator `O_c = H(c-w) H(c-g) H(c-f)` (`eq:obs_c`). -/
def obsC (c w g f : ℝ) : ℝ :=
  smoothHeaviside omegaStandard (c - w) *
    smoothHeaviside omegaStandard (c - g) *
    smoothHeaviside omegaStandard (c - f)

/-- Proliferative observation operator `O_p = H(p-n) H(p-i) O_c` (`eq:obs_p`). -/
def obsP (p i n w g f : ℝ) : ℝ :=
  smoothHeaviside omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i) *
    obsC (p + i + n) w g f

/-- Necrotic observation operator `O_n = H(n-p) H(n-i) O_c` (`eq:obs_n`). -/
def obsN (p i n w g f : ℝ) : ℝ :=
  smoothHeaviside omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i) *
    obsC (p + i + n) w g f

/-- Edema observation operator `O_l = (1 - O_p - O_n) H_{256}(i - i_e)` (`eq:obs_l`). -/
def obsL (p i n w g f iₑ : ℝ) : ℝ :=
  (1 - obsP p i n w g f - obsN p i n w g f) *
    smoothHeaviside omegaEdema (i - iₑ)

theorem obsC_def (c w g f : ℝ) :
    obsC c w g f = smoothHeaviside omegaStandard (c - w) *
      smoothHeaviside omegaStandard (c - g) *
      smoothHeaviside omegaStandard (c - f) := rfl

theorem obsP_def (p i n w g f : ℝ) :
    obsP p i n w g f = smoothHeaviside omegaStandard (p - n) *
      smoothHeaviside omegaStandard (p - i) * obsC (p + i + n) w g f := rfl

theorem obsN_def (p i n w g f : ℝ) :
    obsN p i n w g f = smoothHeaviside omegaStandard (n - p) *
      smoothHeaviside omegaStandard (n - i) * obsC (p + i + n) w g f := rfl

theorem obsL_def (p i n w g f iₑ : ℝ) :
    obsL p i n w g f iₑ = (1 - obsP p i n w g f - obsN p i n w g f) *
      smoothHeaviside omegaEdema (i - iₑ) := rfl

private lemma mul_lt_one_of_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb1 : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_right ha0 hb1.le).trans_lt ha1

lemma obsC_pos (c w g f : ℝ) : 0 < obsC c w g f := by
  rw [obsC_def]
  exact mul_pos (mul_pos (smoothHeaviside_pos _ _) (smoothHeaviside_pos _ _))
    (smoothHeaviside_pos _ _)

lemma obsC_lt_one (c w g f : ℝ) : obsC c w g f < 1 := by
  rw [obsC_def]
  have h1 := smoothHeaviside_lt_one omegaStandard (c - w)
  have h2 := smoothHeaviside_lt_one omegaStandard (c - g)
  have h3 := smoothHeaviside_lt_one omegaStandard (c - f)
  have h12 : smoothHeaviside omegaStandard (c - w) *
      smoothHeaviside omegaStandard (c - g) < 1 :=
    mul_lt_one_of_bounds (smoothHeaviside_nonneg _ _) h1 h2
  exact mul_lt_one_of_bounds
    (mul_nonneg (smoothHeaviside_nonneg _ _) (smoothHeaviside_nonneg _ _)) h12 h3

lemma obsP_pos (p i n w g f : ℝ) : 0 < obsP p i n w g f := by
  rw [obsP_def]
  exact mul_pos (mul_pos (smoothHeaviside_pos _ _) (smoothHeaviside_pos _ _)) (obsC_pos _ _ _ _)

lemma obsN_pos (p i n w g f : ℝ) : 0 < obsN p i n w g f := by
  rw [obsN_def]
  exact mul_pos (mul_pos (smoothHeaviside_pos _ _) (smoothHeaviside_pos _ _)) (obsC_pos _ _ _ _)

/-- Strict partition bound `O_p + O_n < O_c < 1` everywhere. -/
theorem obsP_add_obsN_lt_obsC (p i n w g f : ℝ) :
    obsP p i n w g f + obsN p i n w g f < obsC (p + i + n) w g f := by
  rw [obsP_def, obsN_def, ← add_mul]
  have hoc := obsC_pos (p + i + n) w g f
  have hpn := smoothHeaviside_pos omegaStandard (p - n)
  have hnp := smoothHeaviside_pos omegaStandard (n - p)
  have hpi := smoothHeaviside_lt_one omegaStandard (p - i)
  have hni := smoothHeaviside_lt_one omegaStandard (n - i)
  have hsym : smoothHeaviside omegaStandard (n - p) =
      1 - smoothHeaviside omegaStandard (p - n) := by
    rw [show n - p = -(p - n) by ring, smoothHeaviside_neg]
  have hsum_lt : smoothHeaviside omegaStandard (p - n) *
      smoothHeaviside omegaStandard (p - i) +
      smoothHeaviside omegaStandard (n - p) *
      smoothHeaviside omegaStandard (n - i) < 1 := by
    have h1 : smoothHeaviside omegaStandard (p - n) *
        smoothHeaviside omegaStandard (p - i) <
        smoothHeaviside omegaStandard (p - n) := mul_lt_of_lt_one_right hpn hpi
    have h2 : smoothHeaviside omegaStandard (n - p) *
        smoothHeaviside omegaStandard (n - i) <
        smoothHeaviside omegaStandard (n - p) := mul_lt_of_lt_one_right hnp hni
    linarith
  exact mul_lt_of_lt_one_left hoc hsum_lt

theorem obsP_add_obsN_lt_one (p i n w g f : ℝ) :
    obsP p i n w g f + obsN p i n w g f < 1 :=
  (obsP_add_obsN_lt_obsC p i n w g f).trans (obsC_lt_one _ _ _ _)

theorem obsL_pos (p i n w g f iₑ : ℝ) : 0 < obsL p i n w g f iₑ := by
  rw [obsL_def]
  have hsub : 0 < 1 - obsP p i n w g f - obsN p i n w g f := by
    linarith [obsP_add_obsN_lt_one p i n w g f]
  exact mul_pos hsub (smoothHeaviside_pos omegaEdema (i - iₑ))

theorem obsL_lt_one (p i n w g f iₑ : ℝ) : obsL p i n w g f iₑ < 1 := by
  rw [obsL_def]
  have hsub_lt : 1 - obsP p i n w g f - obsN p i n w g f < 1 := by
    linarith [obsP_pos p i n w g f, obsN_pos p i n w g f]
  have hsub_pos : 0 < 1 - obsP p i n w g f - obsN p i n w g f := by
    linarith [obsP_add_obsN_lt_one p i n w g f]
  have hh := smoothHeaviside_lt_one omegaEdema (i - iₑ)
  exact mul_lt_one_of_bounds hsub_pos.le hsub_lt hh

/-! ### Exact Partial Derivatives of `O_c, O_p, O_n, O_l` -/

/-- Partial derivative `∂O_c/∂c`. -/
def obsCDerivC (c w g f : ℝ) : ℝ :=
  smoothHeavisideDeriv omegaStandard (c - w) *
    smoothHeaviside omegaStandard (c - g) *
    smoothHeaviside omegaStandard (c - f) +
  smoothHeaviside omegaStandard (c - w) *
    smoothHeavisideDeriv omegaStandard (c - g) *
    smoothHeaviside omegaStandard (c - f) +
  smoothHeaviside omegaStandard (c - w) *
    smoothHeaviside omegaStandard (c - g) *
    smoothHeavisideDeriv omegaStandard (c - f)

/-- Partial derivative `∂O_c/∂w`. -/
def obsCDerivW (c w g f : ℝ) : ℝ :=
  -(smoothHeavisideDeriv omegaStandard (c - w) *
    smoothHeaviside omegaStandard (c - g) *
    smoothHeaviside omegaStandard (c - f))

/-- Partial derivative `∂O_p/∂p`. -/
def obsPDerivP (p i n w g f : ℝ) : ℝ :=
  smoothHeavisideDeriv omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i) * obsC (p + i + n) w g f +
  smoothHeaviside omegaStandard (p - n) *
    smoothHeavisideDeriv omegaStandard (p - i) * obsC (p + i + n) w g f +
  smoothHeaviside omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i) * obsCDerivC (p + i + n) w g f

/-- Partial derivative `∂O_p/∂i`. -/
def obsPDerivI (p i n w g f : ℝ) : ℝ :=
  -(smoothHeaviside omegaStandard (p - n) *
    smoothHeavisideDeriv omegaStandard (p - i) * obsC (p + i + n) w g f) +
  smoothHeaviside omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i) * obsCDerivC (p + i + n) w g f

/-- Partial derivative `∂O_p/∂n`. -/
def obsPDerivN (p i n w g f : ℝ) : ℝ :=
  -(smoothHeavisideDeriv omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i) * obsC (p + i + n) w g f) +
  smoothHeaviside omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i) * obsCDerivC (p + i + n) w g f

/-- Partial derivative `∂O_p/∂w`. -/
def obsPDerivW (p i n w g f : ℝ) : ℝ :=
  smoothHeaviside omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i) * obsCDerivW (p + i + n) w g f

/-- Partial derivative `∂O_n/∂p`. -/
def obsNDerivP (p i n w g f : ℝ) : ℝ :=
  -(smoothHeavisideDeriv omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i) * obsC (p + i + n) w g f) +
  smoothHeaviside omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i) * obsCDerivC (p + i + n) w g f

/-- Partial derivative `∂O_n/∂i`. -/
def obsNDerivI (p i n w g f : ℝ) : ℝ :=
  -(smoothHeaviside omegaStandard (n - p) *
    smoothHeavisideDeriv omegaStandard (n - i) * obsC (p + i + n) w g f) +
  smoothHeaviside omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i) * obsCDerivC (p + i + n) w g f

/-- Partial derivative `∂O_n/∂n`. -/
def obsNDerivN (p i n w g f : ℝ) : ℝ :=
  smoothHeavisideDeriv omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i) * obsC (p + i + n) w g f +
  smoothHeaviside omegaStandard (n - p) *
    smoothHeavisideDeriv omegaStandard (n - i) * obsC (p + i + n) w g f +
  smoothHeaviside omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i) * obsCDerivC (p + i + n) w g f

/-- Partial derivative `∂O_n/∂w`. -/
def obsNDerivW (p i n w g f : ℝ) : ℝ :=
  smoothHeaviside omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i) * obsCDerivW (p + i + n) w g f

/-- Partial derivative `∂O_l/∂p`. -/
def obsLDerivP (p i n w g f iₑ : ℝ) : ℝ :=
  -(obsPDerivP p i n w g f + obsNDerivP p i n w g f) *
    smoothHeaviside omegaEdema (i - iₑ)

/-- Partial derivative `∂O_l/∂i`. -/
def obsLDerivI (p i n w g f iₑ : ℝ) : ℝ :=
  -(obsPDerivI p i n w g f + obsNDerivI p i n w g f) *
    smoothHeaviside omegaEdema (i - iₑ) +
  (1 - obsP p i n w g f - obsN p i n w g f) *
    smoothHeavisideDeriv omegaEdema (i - iₑ)

/-- Partial derivative `∂O_l/∂n`. -/
def obsLDerivN (p i n w g f iₑ : ℝ) : ℝ :=
  -(obsPDerivN p i n w g f + obsNDerivN p i n w g f) *
    smoothHeaviside omegaEdema (i - iₑ)

/-- Partial derivative `∂O_l/∂w`. -/
def obsLDerivW (p i n w g f iₑ : ℝ) : ℝ :=
  -(obsPDerivW p i n w g f + obsNDerivW p i n w g f) *
    smoothHeaviside omegaEdema (i - iₑ)

/-- Partial derivative `∂O_l/∂i_e`. -/
def obsLDerivIe (p i n w g f iₑ : ℝ) : ℝ :=
  -((1 - obsP p i n w g f - obsN p i n w g f) *
    smoothHeavisideDeriv omegaEdema (i - iₑ))

theorem obsCDerivC_def (c w g f : ℝ) :
    obsCDerivC c w g f =
      smoothHeavisideDeriv omegaStandard (c - w) *
        smoothHeaviside omegaStandard (c - g) *
        smoothHeaviside omegaStandard (c - f) +
      smoothHeaviside omegaStandard (c - w) *
        smoothHeavisideDeriv omegaStandard (c - g) *
        smoothHeaviside omegaStandard (c - f) +
      smoothHeaviside omegaStandard (c - w) *
        smoothHeaviside omegaStandard (c - g) *
        smoothHeavisideDeriv omegaStandard (c - f) := rfl

theorem obsCDerivW_def (c w g f : ℝ) :
    obsCDerivW c w g f =
      -(smoothHeavisideDeriv omegaStandard (c - w) *
        smoothHeaviside omegaStandard (c - g) *
        smoothHeaviside omegaStandard (c - f)) := rfl

theorem obsPDerivP_def (p i n w g f : ℝ) :
    obsPDerivP p i n w g f =
      smoothHeavisideDeriv omegaStandard (p - n) *
        smoothHeaviside omegaStandard (p - i) * obsC (p + i + n) w g f +
      smoothHeaviside omegaStandard (p - n) *
        smoothHeavisideDeriv omegaStandard (p - i) * obsC (p + i + n) w g f +
      smoothHeaviside omegaStandard (p - n) *
        smoothHeaviside omegaStandard (p - i) * obsCDerivC (p + i + n) w g f := rfl

theorem obsPDerivI_def (p i n w g f : ℝ) :
    obsPDerivI p i n w g f =
      -(smoothHeaviside omegaStandard (p - n) *
        smoothHeavisideDeriv omegaStandard (p - i) * obsC (p + i + n) w g f) +
      smoothHeaviside omegaStandard (p - n) *
        smoothHeaviside omegaStandard (p - i) * obsCDerivC (p + i + n) w g f := rfl

theorem obsPDerivN_def (p i n w g f : ℝ) :
    obsPDerivN p i n w g f =
      -(smoothHeavisideDeriv omegaStandard (p - n) *
        smoothHeaviside omegaStandard (p - i) * obsC (p + i + n) w g f) +
      smoothHeaviside omegaStandard (p - n) *
        smoothHeaviside omegaStandard (p - i) * obsCDerivC (p + i + n) w g f := rfl

theorem obsPDerivW_def (p i n w g f : ℝ) :
    obsPDerivW p i n w g f =
      smoothHeaviside omegaStandard (p - n) *
        smoothHeaviside omegaStandard (p - i) * obsCDerivW (p + i + n) w g f := rfl

theorem obsNDerivP_def (p i n w g f : ℝ) :
    obsNDerivP p i n w g f =
      -(smoothHeavisideDeriv omegaStandard (n - p) *
        smoothHeaviside omegaStandard (n - i) * obsC (p + i + n) w g f) +
      smoothHeaviside omegaStandard (n - p) *
        smoothHeaviside omegaStandard (n - i) * obsCDerivC (p + i + n) w g f := rfl

theorem obsNDerivI_def (p i n w g f : ℝ) :
    obsNDerivI p i n w g f =
      -(smoothHeaviside omegaStandard (n - p) *
        smoothHeavisideDeriv omegaStandard (n - i) * obsC (p + i + n) w g f) +
      smoothHeaviside omegaStandard (n - p) *
        smoothHeaviside omegaStandard (n - i) * obsCDerivC (p + i + n) w g f := rfl

theorem obsNDerivN_def (p i n w g f : ℝ) :
    obsNDerivN p i n w g f =
      smoothHeavisideDeriv omegaStandard (n - p) *
        smoothHeaviside omegaStandard (n - i) * obsC (p + i + n) w g f +
      smoothHeaviside omegaStandard (n - p) *
        smoothHeavisideDeriv omegaStandard (n - i) * obsC (p + i + n) w g f +
      smoothHeaviside omegaStandard (n - p) *
        smoothHeaviside omegaStandard (n - i) * obsCDerivC (p + i + n) w g f := rfl

theorem obsNDerivW_def (p i n w g f : ℝ) :
    obsNDerivW p i n w g f =
      smoothHeaviside omegaStandard (n - p) *
        smoothHeaviside omegaStandard (n - i) * obsCDerivW (p + i + n) w g f := rfl

theorem obsLDerivP_def (p i n w g f iₑ : ℝ) :
    obsLDerivP p i n w g f iₑ =
      -(obsPDerivP p i n w g f + obsNDerivP p i n w g f) *
        smoothHeaviside omegaEdema (i - iₑ) := rfl

theorem obsLDerivI_def (p i n w g f iₑ : ℝ) :
    obsLDerivI p i n w g f iₑ =
      -(obsPDerivI p i n w g f + obsNDerivI p i n w g f) *
        smoothHeaviside omegaEdema (i - iₑ) +
      (1 - obsP p i n w g f - obsN p i n w g f) *
        smoothHeavisideDeriv omegaEdema (i - iₑ) := rfl

theorem obsLDerivN_def (p i n w g f iₑ : ℝ) :
    obsLDerivN p i n w g f iₑ =
      -(obsPDerivN p i n w g f + obsNDerivN p i n w g f) *
        smoothHeaviside omegaEdema (i - iₑ) := rfl

theorem obsLDerivW_def (p i n w g f iₑ : ℝ) :
    obsLDerivW p i n w g f iₑ =
      -(obsPDerivW p i n w g f + obsNDerivW p i n w g f) *
        smoothHeaviside omegaEdema (i - iₑ) := rfl

theorem obsLDerivIe_def (p i n w g f iₑ : ℝ) :
    obsLDerivIe p i n w g f iₑ =
      -((1 - obsP p i n w g f - obsN p i n w g f) *
        smoothHeavisideDeriv omegaEdema (i - iₑ)) := rfl

private lemma hasDerivAt_H_sub_right (ω a x : ℝ) :
    HasDerivAt (fun t ↦ smoothHeaviside ω (t - a)) (smoothHeavisideDeriv ω (x - a)) x := by
  have h := (hasDerivAt_smoothHeaviside ω (x - a)).comp x ((hasDerivAt_id x).sub_const a)
  rw [show ω * smoothHeaviside ω (x - a) * (1 - smoothHeaviside ω (x - a)) * 1 =
      smoothHeavisideDeriv ω (x - a) by
    rw [smoothHeavisideDeriv_def]; ring] at h
  exact h

private lemma hasDerivAt_H_sub_left (ω a x : ℝ) :
    HasDerivAt (fun t ↦ smoothHeaviside ω (a - t)) (-smoothHeavisideDeriv ω (a - x)) x := by
  have h := (hasDerivAt_smoothHeaviside ω (a - x)).comp x ((hasDerivAt_id x).const_sub a)
  rw [show ω * smoothHeaviside ω (a - x) * (1 - smoothHeaviside ω (a - x)) * -1 =
      -smoothHeavisideDeriv ω (a - x) by
    rw [smoothHeavisideDeriv_def]; ring] at h
  exact h

lemma hasDerivAt_obsC_c (c w g f : ℝ) :
    HasDerivAt (fun c' ↦ obsC c' w g f) (obsCDerivC c w g f) c := by
  have h1 := hasDerivAt_H_sub_right omegaStandard w c
  have h2 := hasDerivAt_H_sub_right omegaStandard g c
  have h3 := hasDerivAt_H_sub_right omegaStandard f c
  have h := (h1.fun_mul h2).fun_mul h3
  have heq : (fun c' ↦ obsC c' w g f) =
      fun c' ↦ smoothHeaviside omegaStandard (c' - w) * smoothHeaviside omegaStandard (c' - g) *
        smoothHeaviside omegaStandard (c' - f) := rfl
  rw [heq]
  rw [show (smoothHeavisideDeriv omegaStandard (c - w) * smoothHeaviside omegaStandard (c - g) +
        smoothHeaviside omegaStandard (c - w) * smoothHeavisideDeriv omegaStandard (c - g)) *
        smoothHeaviside omegaStandard (c - f) +
      smoothHeaviside omegaStandard (c - w) * smoothHeaviside omegaStandard (c - g) *
        smoothHeavisideDeriv omegaStandard (c - f) = obsCDerivC c w g f by
    rw [obsCDerivC]; ring] at h
  exact h

lemma hasDerivAt_obsC_w (c w g f : ℝ) :
    HasDerivAt (fun w' ↦ obsC c w' g f) (obsCDerivW c w g f) w := by
  have h1 := hasDerivAt_H_sub_left omegaStandard c w
  have h := (h1.mul_const (smoothHeaviside omegaStandard (c - g))).mul_const
    (smoothHeaviside omegaStandard (c - f))
  have heq : (fun w' ↦ obsC c w' g f) =
      fun w' ↦ smoothHeaviside omegaStandard (c - w') * smoothHeaviside omegaStandard (c - g) *
        smoothHeaviside omegaStandard (c - f) := rfl
  rw [heq]
  rw [show -smoothHeavisideDeriv omegaStandard (c - w) * smoothHeaviside omegaStandard (c - g) *
      smoothHeaviside omegaStandard (c - f) = obsCDerivW c w g f by
    rw [obsCDerivW]; ring] at h
  exact h

lemma hasDerivAt_obsP_p (p i n w g f : ℝ) :
    HasDerivAt (fun p' ↦ obsP p' i n w g f) (obsPDerivP p i n w g f) p := by
  have h1 := hasDerivAt_H_sub_right omegaStandard n p
  have h2 := hasDerivAt_H_sub_right omegaStandard i p
  have hlin : HasDerivAt (fun p' : ℝ ↦ p' + i + n) 1 p :=
    ((hasDerivAt_id p).add_const i).add_const n
  have h3 := (hasDerivAt_obsC_c (p + i + n) w g f).comp p hlin
  have h := (h1.fun_mul h2).fun_mul h3
  have heq : (fun p' ↦ obsP p' i n w g f) =
      fun p' ↦ smoothHeaviside omegaStandard (p' - n) * smoothHeaviside omegaStandard (p' - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun p' ↦ p' + i + n) p' := rfl
  rw [heq]
  rw [show (smoothHeavisideDeriv omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i) +
        smoothHeaviside omegaStandard (p - n) * smoothHeavisideDeriv omegaStandard (p - i)) *
        ((fun c' ↦ obsC c' w g f) ∘ fun p' ↦ p' + i + n) p +
      smoothHeaviside omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i) *
        (obsCDerivC (p + i + n) w g f * 1) = obsPDerivP p i n w g f by
    rw [obsPDerivP]; dsimp; ring] at h
  exact h

lemma hasDerivAt_obsP_i (p i n w g f : ℝ) :
    HasDerivAt (fun i' ↦ obsP p i' n w g f) (obsPDerivI p i n w g f) i := by
  have h2 := hasDerivAt_H_sub_left omegaStandard p i
  have hlin : HasDerivAt (fun i' : ℝ ↦ p + i' + n) 1 i :=
    ((hasDerivAt_id i).const_add p).add_const n
  have h3 := (hasDerivAt_obsC_c (p + i + n) w g f).comp i hlin
  have h := (h2.const_mul (smoothHeaviside omegaStandard (p - n))).fun_mul h3
  have heq : (fun i' ↦ obsP p i' n w g f) =
      fun i' ↦ smoothHeaviside omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i') *
        ((fun c' ↦ obsC c' w g f) ∘ fun i' ↦ p + i' + n) i' := rfl
  rw [heq]
  rw [show smoothHeaviside omegaStandard (p - n) * -smoothHeavisideDeriv omegaStandard (p - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun i' ↦ p + i' + n) i +
      smoothHeaviside omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i) *
        (obsCDerivC (p + i + n) w g f * 1) = obsPDerivI p i n w g f by
    rw [obsPDerivI]; dsimp; ring] at h
  exact h

lemma hasDerivAt_obsP_n (p i n w g f : ℝ) :
    HasDerivAt (fun n' ↦ obsP p i n' w g f) (obsPDerivN p i n w g f) n := by
  have h1 := hasDerivAt_H_sub_left omegaStandard p n
  have hlin : HasDerivAt (fun n' : ℝ ↦ p + i + n') 1 n :=
    (hasDerivAt_id n).const_add (p + i)
  have h3 := (hasDerivAt_obsC_c (p + i + n) w g f).comp n hlin
  have h := (h1.mul_const (smoothHeaviside omegaStandard (p - i))).fun_mul h3
  have heq : (fun n' ↦ obsP p i n' w g f) =
      fun n' ↦ smoothHeaviside omegaStandard (p - n') * smoothHeaviside omegaStandard (p - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun n' ↦ p + i + n') n' := rfl
  rw [heq]
  rw [show -smoothHeavisideDeriv omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun n' ↦ p + i + n') n +
      smoothHeaviside omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i) *
        (obsCDerivC (p + i + n) w g f * 1) = obsPDerivN p i n w g f by
    rw [obsPDerivN]; dsimp; ring] at h
  exact h

lemma hasDerivAt_obsP_w (p i n w g f : ℝ) :
    HasDerivAt (fun w' ↦ obsP p i n w' g f) (obsPDerivW p i n w g f) w := by
  have h3 := hasDerivAt_obsC_w (p + i + n) w g f
  have h := h3.const_mul (smoothHeaviside omegaStandard (p - n) *
    smoothHeaviside omegaStandard (p - i))
  have heq : (fun w' ↦ obsP p i n w' g f) =
      fun w' ↦ smoothHeaviside omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i) *
        obsC (p + i + n) w' g f := rfl
  rw [heq]
  rw [show smoothHeaviside omegaStandard (p - n) * smoothHeaviside omegaStandard (p - i) *
      obsCDerivW (p + i + n) w g f = obsPDerivW p i n w g f by rfl] at h
  exact h

lemma hasDerivAt_obsN_p (p i n w g f : ℝ) :
    HasDerivAt (fun p' ↦ obsN p' i n w g f) (obsNDerivP p i n w g f) p := by
  have h1 := hasDerivAt_H_sub_left omegaStandard n p
  have hlin : HasDerivAt (fun p' : ℝ ↦ p' + i + n) 1 p :=
    ((hasDerivAt_id p).add_const i).add_const n
  have h3 := (hasDerivAt_obsC_c (p + i + n) w g f).comp p hlin
  have h := (h1.mul_const (smoothHeaviside omegaStandard (n - i))).fun_mul h3
  have heq : (fun p' ↦ obsN p' i n w g f) =
      fun p' ↦ smoothHeaviside omegaStandard (n - p') * smoothHeaviside omegaStandard (n - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun p' ↦ p' + i + n) p' := rfl
  rw [heq]
  rw [show -smoothHeavisideDeriv omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun p' ↦ p' + i + n) p +
      smoothHeaviside omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) *
        (obsCDerivC (p + i + n) w g f * 1) = obsNDerivP p i n w g f by
    rw [obsNDerivP]; dsimp; ring] at h
  exact h

lemma hasDerivAt_obsN_i (p i n w g f : ℝ) :
    HasDerivAt (fun i' ↦ obsN p i' n w g f) (obsNDerivI p i n w g f) i := by
  have h2 := hasDerivAt_H_sub_left omegaStandard n i
  have hlin : HasDerivAt (fun i' : ℝ ↦ p + i' + n) 1 i :=
    ((hasDerivAt_id i).const_add p).add_const n
  have h3 := (hasDerivAt_obsC_c (p + i + n) w g f).comp i hlin
  have h := (h2.const_mul (smoothHeaviside omegaStandard (n - p))).fun_mul h3
  have heq : (fun i' ↦ obsN p i' n w g f) =
      fun i' ↦ smoothHeaviside omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i') *
        ((fun c' ↦ obsC c' w g f) ∘ fun i' ↦ p + i' + n) i' := rfl
  rw [heq]
  rw [show smoothHeaviside omegaStandard (n - p) * -smoothHeavisideDeriv omegaStandard (n - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun i' ↦ p + i' + n) i +
      smoothHeaviside omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) *
        (obsCDerivC (p + i + n) w g f * 1) = obsNDerivI p i n w g f by
    rw [obsNDerivI]; dsimp; ring] at h
  exact h

lemma hasDerivAt_obsN_n (p i n w g f : ℝ) :
    HasDerivAt (fun n' ↦ obsN p i n' w g f) (obsNDerivN p i n w g f) n := by
  have h1 := hasDerivAt_H_sub_right omegaStandard p n
  have h2 := hasDerivAt_H_sub_right omegaStandard i n
  have hlin : HasDerivAt (fun n' : ℝ ↦ p + i + n') 1 n :=
    (hasDerivAt_id n).const_add (p + i)
  have h3 := (hasDerivAt_obsC_c (p + i + n) w g f).comp n hlin
  have h := (h1.fun_mul h2).fun_mul h3
  have heq : (fun n' ↦ obsN p i n' w g f) =
      fun n' ↦ smoothHeaviside omegaStandard (n' - p) * smoothHeaviside omegaStandard (n' - i) *
        ((fun c' ↦ obsC c' w g f) ∘ fun n' ↦ p + i + n') n' := rfl
  rw [heq]
  rw [show (smoothHeavisideDeriv omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) +
        smoothHeaviside omegaStandard (n - p) * smoothHeavisideDeriv omegaStandard (n - i)) *
        ((fun c' ↦ obsC c' w g f) ∘ fun n' ↦ p + i + n') n +
      smoothHeaviside omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) *
        (obsCDerivC (p + i + n) w g f * 1) = obsNDerivN p i n w g f by
    rw [obsNDerivN]; dsimp; ring] at h
  exact h

lemma hasDerivAt_obsN_w (p i n w g f : ℝ) :
    HasDerivAt (fun w' ↦ obsN p i n w' g f) (obsNDerivW p i n w g f) w := by
  have h3 := hasDerivAt_obsC_w (p + i + n) w g f
  have h := h3.const_mul (smoothHeaviside omegaStandard (n - p) *
    smoothHeaviside omegaStandard (n - i))
  have heq : (fun w' ↦ obsN p i n w' g f) =
      fun w' ↦ smoothHeaviside omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) *
        obsC (p + i + n) w' g f := rfl
  rw [heq]
  rw [show smoothHeaviside omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) *
      obsCDerivW (p + i + n) w g f = obsNDerivW p i n w g f by rfl] at h
  exact h

lemma hasDerivAt_obsL_p (p i n w g f iₑ : ℝ) :
    HasDerivAt (fun p' ↦ obsL p' i n w g f iₑ) (obsLDerivP p i n w g f iₑ) p := by
  have h := (((hasDerivAt_obsP_p p i n w g f).const_sub 1).fun_sub
    (hasDerivAt_obsN_p p i n w g f)).mul_const (smoothHeaviside omegaEdema (i - iₑ))
  have heq : (fun p' ↦ obsL p' i n w g f iₑ) =
      fun p' ↦ (1 - obsP p' i n w g f - obsN p' i n w g f) *
        smoothHeaviside omegaEdema (i - iₑ) := rfl
  rw [heq]
  rw [show (-obsPDerivP p i n w g f - obsNDerivP p i n w g f) *
      smoothHeaviside omegaEdema (i - iₑ) = obsLDerivP p i n w g f iₑ by
    rw [obsLDerivP]; ring] at h
  exact h

lemma hasDerivAt_obsL_i (p i n w g f iₑ : ℝ) :
    HasDerivAt (fun i' ↦ obsL p i' n w g f iₑ) (obsLDerivI p i n w g f iₑ) i := by
  have h1 := ((hasDerivAt_obsP_i p i n w g f).const_sub 1).fun_sub
    (hasDerivAt_obsN_i p i n w g f)
  have h2 := hasDerivAt_H_sub_right omegaEdema iₑ i
  have h := h1.fun_mul h2
  have heq : (fun i' ↦ obsL p i' n w g f iₑ) =
      fun i' ↦ (1 - obsP p i' n w g f - obsN p i' n w g f) *
        smoothHeaviside omegaEdema (i' - iₑ) := rfl
  rw [heq]
  rw [show (-obsPDerivI p i n w g f - obsNDerivI p i n w g f) *
        smoothHeaviside omegaEdema (i - iₑ) +
      (1 - obsP p i n w g f - obsN p i n w g f) *
        smoothHeavisideDeriv omegaEdema (i - iₑ) = obsLDerivI p i n w g f iₑ by
    rw [obsLDerivI]; ring] at h
  exact h

lemma hasDerivAt_obsL_n (p i n w g f iₑ : ℝ) :
    HasDerivAt (fun n' ↦ obsL p i n' w g f iₑ) (obsLDerivN p i n w g f iₑ) n := by
  have h := (((hasDerivAt_obsP_n p i n w g f).const_sub 1).fun_sub
    (hasDerivAt_obsN_n p i n w g f)).mul_const (smoothHeaviside omegaEdema (i - iₑ))
  have heq : (fun n' ↦ obsL p i n' w g f iₑ) =
      fun n' ↦ (1 - obsP p i n' w g f - obsN p i n' w g f) *
        smoothHeaviside omegaEdema (i - iₑ) := rfl
  rw [heq]
  rw [show (-obsPDerivN p i n w g f - obsNDerivN p i n w g f) *
      smoothHeaviside omegaEdema (i - iₑ) = obsLDerivN p i n w g f iₑ by
    rw [obsLDerivN]; ring] at h
  exact h

lemma hasDerivAt_obsL_w (p i n w g f iₑ : ℝ) :
    HasDerivAt (fun w' ↦ obsL p i n w' g f iₑ) (obsLDerivW p i n w g f iₑ) w := by
  have h := (((hasDerivAt_obsP_w p i n w g f).const_sub 1).fun_sub
    (hasDerivAt_obsN_w p i n w g f)).mul_const (smoothHeaviside omegaEdema (i - iₑ))
  have heq : (fun w' ↦ obsL p i n w' g f iₑ) =
      fun w' ↦ (1 - obsP p i n w' g f - obsN p i n w' g f) *
        smoothHeaviside omegaEdema (i - iₑ) := rfl
  rw [heq]
  rw [show (-obsPDerivW p i n w g f - obsNDerivW p i n w g f) *
      smoothHeaviside omegaEdema (i - iₑ) = obsLDerivW p i n w g f iₑ by
    rw [obsLDerivW]; ring] at h
  exact h

lemma hasDerivAt_obsL_ie (p i n w g f iₑ : ℝ) :
    HasDerivAt (fun iₑ' ↦ obsL p i n w g f iₑ') (obsLDerivIe p i n w g f iₑ) iₑ := by
  have h := (hasDerivAt_H_sub_left omegaEdema i iₑ).const_mul
    (1 - obsP p i n w g f - obsN p i n w g f)
  have heq : (fun iₑ' ↦ obsL p i n w g f iₑ') =
      fun iₑ' ↦ (1 - obsP p i n w g f - obsN p i n w g f) *
        smoothHeaviside omegaEdema (i - iₑ') := rfl
  rw [heq]
  rw [show (1 - obsP p i n w g f - obsN p i n w g f) *
      -smoothHeavisideDeriv omegaEdema (i - iₑ) = obsLDerivIe p i n w g f iₑ by
    rw [obsLDerivIe]; ring] at h
  exact h

end

end Papers.arxiv_2408_13903
