module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.SlicedWasserstein
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for the Quantified Cramér–Wold Continuity Theorem

Definitions and preliminary properties for Bobkov and Götze, *Quantified Cramér–Wold Continuity
Theorem for the Kantorovich Transport Distance* (`arXiv:2412.10276`, Sections 1 and 3):

- Conjugate Hölder exponent $p^* = p / (p - 1)$ and Cramér–Wold exponent
  $\alpha = 2 / (d p^* + 2)$ (`cramerWoldConjugate`, `cramerWoldAlpha`).
- Unit-sphere max-sliced $1$-Wasserstein distance
  $\sup_{\|\theta\| = 1} W_1(\langle \cdot, \theta \rangle_\# \mu,
  \langle \cdot, \theta \rangle_\# \nu)$ (`unitSphereMaxSlicedW1`), its lower bound by
  $W_1(\mu, \nu)$ (Equation (1.3)), its identification with
  `MeasureTheory.maxSlicedWassersteinEDist 1 μ ν` in every dimension $d$, and the
  one-dimensional cumulative distribution function representation (Section 1).
- Compactly supported $1$-Lipschitz ball $U_r$ (`IsCompactLipBall`) and truncated Kantorovich
  distance $W^{(r)}(\mu, \nu)$ (`truncatedWassersteinW1`, Section 3).

## Main declarations

- `Papers.arxiv_2412_10276.cramerWoldConjugate`
- `Papers.arxiv_2412_10276.cramerWoldAlpha`
- `Papers.arxiv_2412_10276.unitSphereMaxSlicedW1`
- `Papers.arxiv_2412_10276.unitSphereMaxSlicedW1_le_wassersteinEDist_toReal`
- `Papers.arxiv_2412_10276.unitSphereMaxSlicedW1_eq_maxSlicedWassersteinEDist_toReal`
- `Papers.arxiv_2412_10276.wassersteinEDist_one_real_eq_integral_cdf_sub`
- `Papers.arxiv_2412_10276.IsCompactLipBall`
- `Papers.arxiv_2412_10276.truncatedWassersteinW1`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 1, Equations (1.1)–(1.3), 1D CDF formula, and Equation (1.5).
  - Section 3, definition of $U_r$ and $W^{(r)}(X, Y)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_10276

/-! ### 1. Conjugate Hölder and Cramér–Wold Exponents (Equation (1.5)) -/

section Exponents

/-- Conjugate Hölder exponent $p^* = p / (p - 1)$ for $p > 1$. -/
def cramerWoldConjugate (p : ℝ) : ℝ :=
  p / (p - 1)

/-- Definitional expansion of `cramerWoldConjugate`. -/
theorem cramerWoldConjugate_def (p : ℝ) :
    cramerWoldConjugate p = p / (p - 1) := rfl

/-- For $1 < p$, $1 < p^*$. -/
theorem one_lt_cramerWoldConjugate {p : ℝ} (hp : 1 < p) :
    1 < cramerWoldConjugate p := by
  rw [cramerWoldConjugate_def, one_lt_div (sub_pos.2 hp)]
  linarith

/-- For $1 < p$, $0 < p^*$. -/
theorem cramerWoldConjugate_pos {p : ℝ} (hp : 1 < p) :
    0 < cramerWoldConjugate p :=
  zero_lt_one.trans (one_lt_cramerWoldConjugate hp)

/-- Reciprocal identity $1 / p + 1 / p^* = 1$ for $p \ne 0$. -/
theorem inv_add_inv_cramerWoldConjugate {p : ℝ} (hp : p ≠ 0) :
    1 / p + 1 / cramerWoldConjugate p = 1 := by
  rw [cramerWoldConjugate_def]
  field_simp [hp]
  ring

/-- Cramér–Wold transport exponent $\alpha(d, p) = 2 / (d p^* + 2)$ from Equation (1.5). -/
def cramerWoldAlpha (d : ℕ) (p : ℝ) : ℝ :=
  2 / ((d : ℝ) * cramerWoldConjugate p + 2)

/-- Definitional expansion of `cramerWoldAlpha`. -/
theorem cramerWoldAlpha_def (d : ℕ) (p : ℝ) :
    cramerWoldAlpha d p = 2 / ((d : ℝ) * cramerWoldConjugate p + 2) := rfl

/-- At $d = 0$, $\alpha(0, p) = 1$. -/
@[simp]
theorem cramerWoldAlpha_zero (p : ℝ) :
    cramerWoldAlpha 0 p = 1 := by
  simp [cramerWoldAlpha_def]

/-- For $1 < p$, $0 < \alpha(d, p)$. -/
theorem cramerWoldAlpha_pos (d : ℕ) {p : ℝ} (hp : 1 < p) :
    0 < cramerWoldAlpha d p := by
  rw [cramerWoldAlpha_def]
  have hp' := cramerWoldConjugate_pos hp
  positivity

/-- For $1 < p$, $\alpha(d, p) \le 1$. -/
theorem cramerWoldAlpha_le_one (d : ℕ) {p : ℝ} (hp : 1 < p) :
    cramerWoldAlpha d p ≤ 1 := by
  rw [cramerWoldAlpha_def]
  have hp' := cramerWoldConjugate_pos hp
  have hden : 0 < (d : ℝ) * cramerWoldConjugate p + 2 := by positivity
  rw [div_le_one hden]
  nlinarith

/-- For $1 \le d$ and $1 < p$, $\alpha(d, p) < 1$. -/
theorem cramerWoldAlpha_lt_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p) :
    cramerWoldAlpha d p < 1 := by
  rw [cramerWoldAlpha_def]
  have hp' := cramerWoldConjugate_pos hp
  have hd' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hden : 0 < (d : ℝ) * cramerWoldConjugate p + 2 := by positivity
  rw [div_lt_one hden]
  nlinarith

/-- Complement $1 - \alpha(d, p) = (d p^*) / (d p^* + 2)$ for $1 < p$. -/
theorem one_sub_cramerWoldAlpha (d : ℕ) {p : ℝ} (hp : 1 < p) :
    1 - cramerWoldAlpha d p =
      ((d : ℝ) * cramerWoldConjugate p) / ((d : ℝ) * cramerWoldConjugate p + 2) := by
  rw [cramerWoldAlpha_def]
  have hp' := cramerWoldConjugate_pos hp
  have hden : (d : ℝ) * cramerWoldConjugate p + 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Exponent reduction identity from Section 5: with
$\beta = ((p - 1)(d / 2)) / ((p - 1) + d / 2)$,
$((p - 1) / ((p - 1) + d / 2)) \cdot (1 / (\beta + 1)) = \alpha(d, p)$. -/
theorem cramerWoldAlpha_exponent_identity (d : ℕ) {p : ℝ} (hp : 1 < p) :
    let beta : ℝ := ((p - 1) * ((d : ℝ) / 2)) / ((p - 1) + (d : ℝ) / 2)
    ((p - 1) / ((p - 1) + (d : ℝ) / 2)) * (1 / (beta + 1)) = cramerWoldAlpha d p := by
  intro beta
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hden1 : (p - 1) + (d : ℝ) / 2 ≠ 0 := by positivity
  have hbeta1 : beta + 1 ≠ 0 := by
    dsimp only [beta]
    have hnum : 0 < (p - 1) * ((d : ℝ) / 2) + ((p - 1) + (d : ℝ) / 2) := by positivity
    rw [div_add_one hden1]
    exact div_ne_zero hnum.ne' hden1
  rw [cramerWoldAlpha_def, cramerWoldConjugate_def]
  have hden2 : (d : ℝ) * (p / (p - 1)) + 2 ≠ 0 := by
    have : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) hp1
    positivity
  dsimp only [beta]
  field_simp [hp1.ne', hp0, hden1, hden2]
  ring

end Exponents

/-! ### 2. Unit-Sphere Max-Sliced $1$-Wasserstein Distance (Section 1) -/

section SlicedWasserstein

/-- Supremum of one-dimensional $1$-Wasserstein distances over unit directions
$\theta \in \mathbb{R}^d$ ($\|\theta\| = 1$):
$\sup_{\|\theta\| = 1} W_1(\langle \cdot, \theta \rangle_\# \mu,
\langle \cdot, \theta \rangle_\# \nu)$. -/
def unitSphereMaxSlicedW1 {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ (θ : EuclideanSpace ℝ (Fin d)) (_ : ‖θ‖ = 1),
    (TauCeti.wassersteinEDist 1
      (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal

/-- Definitional expansion of `unitSphereMaxSlicedW1`. -/
theorem unitSphereMaxSlicedW1_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    unitSphereMaxSlicedW1 μ ν =
      ⨆ (θ : EuclideanSpace ℝ (Fin d)) (_ : ‖θ‖ = 1),
        (TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal := rfl

/-- `unitSphereMaxSlicedW1 μ ν` is nonnegative. -/
theorem unitSphereMaxSlicedW1_nonneg {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ unitSphereMaxSlicedW1 μ ν := by
  rw [unitSphereMaxSlicedW1_def]
  refine Real.iSup_nonneg fun θ ↦ ?_
  by_cases hθ : ‖θ‖ = 1
  · simp [hθ]
  · simp [hθ]

/-- In dimension $d = 0$, `unitSphereMaxSlicedW1 μ ν = 0` because the unit sphere is empty. -/
@[simp]
theorem unitSphereMaxSlicedW1_zero_dim (μ ν : Measure (EuclideanSpace ℝ (Fin 0))) :
    unitSphereMaxSlicedW1 μ ν = 0 := by
  rw [unitSphereMaxSlicedW1_def]
  have hno : ∀ θ : EuclideanSpace ℝ (Fin 0), ¬ ‖θ‖ = 1 := fun θ ↦ by
    rw [Subsingleton.elim θ 0, norm_zero]
    exact zero_ne_one
  simp [hno]

/-- Any upper bound $c \ge 0$ valid for all unit vectors $\theta$ bounds
`unitSphereMaxSlicedW1 μ ν` from above. -/
theorem unitSphereMaxSlicedW1_le {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 →
      (TauCeti.wassersteinEDist 1
        (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal ≤ c) :
    unitSphereMaxSlicedW1 μ ν ≤ c := by
  rw [unitSphereMaxSlicedW1_def]
  refine ciSup_le fun θ ↦ ?_
  by_cases hθ : ‖θ‖ = 1
  · simpa [hθ] using h θ hθ
  · simpa [hθ] using hc

/-- Equation (1.3): for probability measures $\mu, \nu$ with finite $1$-Wasserstein distance,
the unit-sphere max-sliced $1$-Wasserstein distance is bounded above by $W_1(\mu, \nu)$. -/
theorem unitSphereMaxSlicedW1_le_wassersteinEDist_toReal {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    unitSphereMaxSlicedW1 μ ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  refine unitSphereMaxSlicedW1_le ENNReal.toReal_nonneg fun θ hθ ↦ ?_
  have h1 : TauCeti.wassersteinEDist 1
      (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫) ≤
      TauCeti.wassersteinEDist 1 μ ν := by
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, θ⟫) =
        fun x ↦ ⟪θ, x⟫ := funext fun x ↦ real_inner_comm θ x
    rw [hinner]
    refine (MeasureTheory.le_maxSlicedWassersteinEDist
      (ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ) ?_).trans
      (MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure 1 μ ν)
    rw [LinearIsometryEquiv.norm_map, hθ]
  exact ENNReal.toReal_mono hfin h1

/-- Every unit vector $\theta$ bounds `unitSphereMaxSlicedW1 μ ν` from below for probability
measures with finite $1$-Wasserstein distance. -/
theorem le_unitSphereMaxSlicedW1 {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) :
    (TauCeti.wassersteinEDist 1
      (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal ≤
      unitSphereMaxSlicedW1 μ ν := by
  have hbdd : BddAbove (range fun ψ : EuclideanSpace ℝ (Fin d) ↦
      ⨆ (_ : ‖ψ‖ = 1),
        (TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪x, ψ⟫) (ν.map fun x ↦ ⟪x, ψ⟫)).toReal) := by
    refine ⟨(TauCeti.wassersteinEDist 1 μ ν).toReal, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    by_cases hψ : ‖ψ‖ = 1
    · simp only [hψ, ciSup_pos]
      have h1 : TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪x, ψ⟫) (ν.map fun x ↦ ⟪x, ψ⟫) ≤
          TauCeti.wassersteinEDist 1 μ ν := by
        have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, ψ⟫) =
            fun x ↦ ⟪ψ, x⟫ := funext fun x ↦ real_inner_comm ψ x
        rw [hinner]
        refine (MeasureTheory.le_maxSlicedWassersteinEDist
          (ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ψ) ?_).trans
          (MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure
            1 μ ν)
        rw [LinearIsometryEquiv.norm_map, hψ]
      exact ENNReal.toReal_mono hfin h1
    · simp [hψ]
  rw [unitSphereMaxSlicedW1_def]
  have hle := le_ciSup hbdd θ
  simpa [hθ] using hle

/-- In every dimension $d$, `unitSphereMaxSlicedW1 μ ν` coincides with
`(MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal` for probability measures with finite
$1$-Wasserstein distance. -/
theorem unitSphereMaxSlicedW1_eq_maxSlicedWassersteinEDist_toReal {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    unitSphereMaxSlicedW1 μ ν = (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · rw [unitSphereMaxSlicedW1_zero_dim]
    have h0 : MeasureTheory.maxSlicedWassersteinEDist 1 μ ν = 0 := by
      refine le_antisymm ?_ bot_le
      refine MeasureTheory.maxSlicedWassersteinEDist_le fun ℓ _ ↦ ?_
      have hℓ : (ℓ : EuclideanSpace ℝ (Fin 0) → ℝ) = fun _ ↦ 0 := funext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero]
      rw [hℓ, Measure.map_const, Measure.map_const, measure_univ, measure_univ, one_smul,
        TauCeti.wassersteinEDist_self]
    simp [h0]
  refine le_antisymm ?_ ?_
  · refine unitSphereMaxSlicedW1_le ENNReal.toReal_nonneg fun θ hθ ↦ ?_
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, θ⟫) =
        fun x ↦ ⟪θ, x⟫ := funext fun x ↦ real_inner_comm θ x
    rw [hinner]
    have hle : TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪θ, x⟫) (ν.map fun x ↦ ⟪θ, x⟫) ≤
        MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
      refine MeasureTheory.le_maxSlicedWassersteinEDist
        (ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ) ?_
      rw [LinearIsometryEquiv.norm_map, hθ]
    have hms_fin : MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≠ ∞ :=
      ne_top_of_le_ne_top hfin
        (MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure 1 μ ν)
    exact ENNReal.toReal_mono hms_fin hle
  · rw [MeasureTheory.maxSlicedWassersteinEDist_eq_iSup_inner]
    refine ENNReal.toReal_le_of_le_ofReal (unitSphereMaxSlicedW1_nonneg μ ν) ?_
    refine iSup₂_le fun u hu ↦ ?_
    by_cases hu0 : u = 0
    · subst hu0
      simp [TauCeti.wassersteinEDist_self]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu0
      let θ : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
      have hθ : ‖θ‖ = 1 := by
        simp [θ, norm_smul, inv_mul_cancel₀ hunorm.ne']
      have hmap_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) =
          (fun t : ℝ ↦ ‖u‖ * t) ∘ (fun x ↦ ⟪x, θ⟫) := funext fun x ↦ by
        simp only [Function.comp_apply, θ, inner_smul_right, real_inner_comm u x]
        rw [mul_inv_cancel_left₀ hunorm.ne']
      have hLip_mul : LipschitzWith ‖u‖₊ (fun t : ℝ ↦ ‖u‖ * t) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm,
            abs_of_nonneg (norm_nonneg u)]
      have h1 : TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪u, x⟫) (ν.map fun x ↦ ⟪u, x⟫) ≤
          ENNReal.ofReal ‖u‖ *
            TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫) := by
        rw [hmap_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
          ← Measure.map_map (by fun_prop) (by fun_prop)]
        refine (TauCeti.wassersteinEDist_map_le_mul_of_exists_isCoupling measurable_edist
          (by fun_prop) hLip_mul
          ⟨(μ.map fun x ↦ ⟪x, θ⟫).prod (ν.map fun x ↦ ⟪x, θ⟫),
            TauCeti.isCoupling_prod _ _⟩).trans_eq ?_
        congr 1
        exact (ENNReal.ofReal_coe_nnreal (p := ‖u‖₊)).symm
      have h2 : TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫) ≤
          ENNReal.ofReal (unitSphereMaxSlicedW1 μ ν) := by
        have hfin_θ : TauCeti.wassersteinEDist 1
            (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫) ≠ ∞ := by
          refine ne_top_of_le_ne_top hfin ?_
          have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, θ⟫) =
              fun x ↦ ⟪θ, x⟫ := funext fun x ↦ real_inner_comm θ x
          rw [hinner]
          refine (MeasureTheory.le_maxSlicedWassersteinEDist
            (ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ) ?_).trans
            (MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure
              1 μ ν)
          rw [LinearIsometryEquiv.norm_map, hθ]
        rw [← ENNReal.ofReal_toReal hfin_θ]
        exact ENNReal.ofReal_le_ofReal (le_unitSphereMaxSlicedW1 hfin hθ)
      calc TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪u, x⟫) (ν.map fun x ↦ ⟪u, x⟫)
          ≤ ENNReal.ofReal ‖u‖ *
              TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫) := h1
        _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal (unitSphereMaxSlicedW1 μ ν) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hu) h2
        _ = ENNReal.ofReal (unitSphereMaxSlicedW1 μ ν) := by simp

/-- One-dimensional Kantorovich formula (Section 1): for probability measures $\mu, \nu$ on
$\mathbb{R}$ with finite $1$-Wasserstein distance, $W_1(\mu, \nu)$ equals the $L^1$ integral
of the difference of cumulative distribution functions $\int_{\mathbb{R}} |F(x) - G(x)| \, dx$. -/
theorem wassersteinEDist_one_real_eq_integral_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      ∫ x : ℝ, |cdf μ x - cdf ν x| := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
  have hcdf_meas : Measurable (fun x : ℝ ↦ |cdf μ x - cdf ν x|) :=
    Measurable.norm ((cdf μ).mono.measurable.sub (cdf ν).mono.measurable)
  have hcongr : (fun x : ℝ ↦ ‖cdf μ x - cdf ν x‖ₑ) =
      fun x ↦ ENNReal.ofReal |cdf μ x - cdf ν x| :=
    funext fun x ↦ Real.eNorm_eq_ofReal_abs _
  rw [hcongr]
  have hlint_lt : ∫⁻ x : ℝ, ENNReal.ofReal |cdf μ x - cdf ν x| < ∞ := by
    rw [← hcongr, ← TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
    exact hfin.lt_top
  have hint : Integrable (fun x : ℝ ↦ |cdf μ x - cdf ν x|) :=
    (lintegral_ofReal_ne_top_iff_integrable hcdf_meas.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ abs_nonneg _)).1 hlint_lt.ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
    hcdf_meas.aestronglyMeasurable]

end SlicedWasserstein

/-! ### 3. Compactly Supported $1$-Lipschitz Test Functions $U_r$ and $W^{(r)}$ (Section 3) -/

section TruncatedWasserstein

/-- Predicate defining the class $U_r$ ($r > 0$) of $1$-Lipschitz functions
$u : \mathbb{R}^d \to \mathbb{R}$ vanishing at $0$ and supported on the closed ball
$B_r = \{x \in \mathbb{R}^d : \|x\| \le r\}$. -/
def IsCompactLipBall {d : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LipschitzWith 1 u ∧ u 0 = 0 ∧ ∀ x, r < ‖x‖ → u x = 0

/-- Definitional expansion of `IsCompactLipBall`. -/
theorem isCompactLipBall_def {d : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCompactLipBall r u ↔
      LipschitzWith 1 u ∧ u 0 = 0 ∧ ∀ x, r < ‖x‖ → u x = 0 := Iff.rfl

/-- The zero function belongs to $U_r$ for every $r \in \mathbb{R}$. -/
theorem isCompactLipBall_zero {d : ℕ} (r : ℝ) :
    IsCompactLipBall r (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨(LipschitzWith.const 0).weaken zero_le_one, rfl, fun _ _ ↦ rfl⟩

/-- Every $u \in U_r$ satisfies $|u(x)| \le \|x\|$. -/
theorem IsCompactLipBall.abs_le_norm {d : ℕ} {r : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsCompactLipBall r u) (x : EuclideanSpace ℝ (Fin d)) :
    |u x| ≤ ‖x‖ := by
  obtain ⟨hLip, h0, -⟩ := hu
  have h := hLip.dist_le_mul x 0
  rw [Real.dist_eq, h0, sub_zero, NNReal.coe_one, one_mul, dist_zero_right] at h
  exact h

/-- Every $u \in U_r$ with $0 \le r$ is uniformly bounded by $r$. -/
theorem IsCompactLipBall.abs_le_radius {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u)
    (x : EuclideanSpace ℝ (Fin d)) :
    |u x| ≤ r := by
  by_cases hx : r < ‖x‖
  · rw [hu.2.2 x hx, abs_zero]
    exact hr
  · exact (hu.abs_le_norm x).trans (not_lt.1 hx)

/-- Every $u \in U_r$ with $0 \le r$ is integrable against any finite measure. -/
theorem IsCompactLipBall.integrable {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Integrable u μ :=
  .of_bound hu.1.continuous.aestronglyMeasurable r (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hu.abs_le_radius hr x)

/-- Truncated Kantorovich distance $W^{(r)}(\mu, \nu) = \sup_{u \in U_r}
|\int_{\mathbb{R}^d} u \, d\mu - \int_{\mathbb{R}^d} u \, d\nu|$ from Section 3. -/
def truncatedWassersteinW1 {d : ℕ} (r : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ) (_ : IsCompactLipBall r u),
    |∫ x, u x ∂μ - ∫ x, u x ∂ν|

/-- Definitional expansion of `truncatedWassersteinW1`. -/
theorem truncatedWassersteinW1_def {d : ℕ} (r : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    truncatedWassersteinW1 r μ ν =
      ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ) (_ : IsCompactLipBall r u),
        |∫ x, u x ∂μ - ∫ x, u x ∂ν| := rfl

/-- `truncatedWassersteinW1 r μ ν` is nonnegative. -/
theorem truncatedWassersteinW1_nonneg {d : ℕ} (r : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ truncatedWassersteinW1 r μ ν := by
  rw [truncatedWassersteinW1_def]
  refine Real.iSup_nonneg fun u ↦ ?_
  by_cases hu : IsCompactLipBall r u
  · simp [hu]
  · simp [hu]

/-- Any $u \in U_r$ bounds `truncatedWassersteinW1 r μ ν` from below for finite measures
when $0 \le r$. -/
theorem le_truncatedWassersteinW1 {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) :
    |∫ x, u x ∂μ - ∫ x, u x ∂ν| ≤ truncatedWassersteinW1 r μ ν := by
  have hbdd : BddAbove (range fun v : EuclideanSpace ℝ (Fin d) → ℝ ↦
      ⨆ (_ : IsCompactLipBall r v), |∫ x, v x ∂μ - ∫ x, v x ∂ν|) := by
    refine ⟨r * μ.real univ + r * ν.real univ, ?_⟩
    rintro _ ⟨v, rfl⟩
    by_cases hv : IsCompactLipBall r v
    · simp only [hv, ciSup_pos]
      have hi1 : |∫ x, v x ∂μ| ≤ r * μ.real univ := by
        calc |∫ x, v x ∂μ| ≤ ∫ x, |v x| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _, r ∂μ := integral_mono (hv.integrable hr μ).abs (integrable_const r)
              (hv.abs_le_radius hr)
          _ = r * μ.real univ := by simp [mul_comm]
      have hi2 : |∫ x, v x ∂ν| ≤ r * ν.real univ := by
        calc |∫ x, v x ∂ν| ≤ ∫ x, |v x| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _, r ∂ν := integral_mono (hv.integrable hr ν).abs (integrable_const r)
              (hv.abs_le_radius hr)
          _ = r * ν.real univ := by simp [mul_comm]
      exact (abs_sub _ _).trans (add_le_add hi1 hi2)
    · simp only [hv]
      exact (Real.iSup_nonpos fun h ↦ False.elim h).trans
        (add_nonneg (mul_nonneg hr measureReal_nonneg) (mul_nonneg hr measureReal_nonneg))
  rw [truncatedWassersteinW1_def]
  have hle := le_ciSup hbdd u
  simpa [hu] using hle

/-- An upper bound $c \ge 0$ valid for every $u \in U_r$ bounds `truncatedWassersteinW1 r μ ν`
from above. -/
theorem truncatedWassersteinW1_le {d : ℕ} {r c : ℝ} (hc : 0 ≤ c)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactLipBall r u →
      |∫ x, u x ∂μ - ∫ x, u x ∂ν| ≤ c) :
    truncatedWassersteinW1 r μ ν ≤ c := by
  rw [truncatedWassersteinW1_def]
  refine ciSup_le fun u ↦ ?_
  by_cases hu : IsCompactLipBall r u
  · simpa [hu] using h u hu
  · simpa [hu] using hc

/-- For probability measures with finite first moments and $0 \le r$,
$W^{(r)}(\mu, \nu) \le W_1(\mu, \nu)$. -/
theorem truncatedWassersteinW1_le_wassersteinEDist_toReal {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    truncatedWassersteinW1 r μ ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hν
  refine truncatedWassersteinW1_le ENNReal.toReal_nonneg fun u hu ↦ ?_
  rw [abs_le]
  constructor
  · have hneg : LipschitzWith 1 (-u) := hu.1.neg
    have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ) (ν := ν) hneg (hu.integrable hr μ).neg (hu.integrable hr ν).neg
    have h2 : ∫ x, (-u) x ∂μ - ∫ x, (-u) x ∂ν = -(∫ x, u x ∂μ - ∫ x, u x ∂ν) := by
      simp [integral_neg]; ring
    rw [h2] at h1
    have h3 := ENNReal.toReal_mono hfin h1
    by_cases hnonneg : 0 ≤ -(∫ x, u x ∂μ - ∫ x, u x ∂ν)
    · rw [ENNReal.toReal_ofReal hnonneg] at h3
      linarith
    · push Not at hnonneg
      linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ ν)]
  · have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := μ) (ν := ν) hu.1 (hu.integrable hr μ) (hu.integrable hr ν)
    have h3 := ENNReal.toReal_mono hfin h1
    by_cases hnonneg : 0 ≤ ∫ x, u x ∂μ - ∫ x, u x ∂ν
    · rwa [ENNReal.toReal_ofReal hnonneg] at h3
    · push Not at hnonneg
      linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ ν)]

end TruncatedWasserstein

end Papers.arxiv_2412_10276
