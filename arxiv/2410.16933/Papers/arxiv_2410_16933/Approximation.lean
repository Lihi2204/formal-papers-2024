module
/- Source paper attribution (adapted work):
   Adapted from Alessandro Fortunati et al. (https://arxiv.org/abs/2410.16933); copyright (c)
   2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2410_16933/README.md. -/
public import Papers.arxiv_2410_16933.EquatorialApprox
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# General-Colatitude MTS Approximation, , and Section 5 Errata
Formalization of general initial-colatitude (`θ₀ ∈ (0, π)`, arbitrary `φ₀`) repaired MTS formulas on
`[0, T]` (`O(μ³)` spherical/`m`, `O(μ)` on `v`), the combined  theorem,
and Section 5 errata witnesses (`main.tex`, lines 618–747).
## Main declarations
* `generalQApprox`, `generalPhiApprox`, `generalPhiDerivApprox`, `generalThetaApprox`,
  `generalThetaDerivApprox`, `generalSixDApprox`, `generalQApprox_zero`: general-colatitude MTS
  approximations on `[0, T]` in `(ξ̃, ξ̃', χ, χ')`, spherical, and 6D `(m, v)` coordinates.
* `generalQApproxBound`, `generalMuZero`, `generalMuZero_pos`, `norm_generalQApprox_le`,
  `generalThetaApprox_mem_Icc`: norm bound and strip confinement on `[dTilde / 2, π - dTilde / 2]`.
* `approximation_general_short`, `approximation_general_illgSixD_short`, `lem_approximation`:
  general short-time and combined general + equatorial long-time approximation theorems.
* `printedPhiApprox`, `printedThetaApprox`, `printedMuZero`,
  `erratum_lem_approximation_muzero_pole_witness`, `erratum_lem_approximation_thphapp_witness`,
  `erratum_lem_approximation_phi_unbounded_witness`: Section 5 formulas and errata witnesses.
## Source correspondence
* `main.tex`, Section 5 (, 618–747):
  general `θ₀ ∈ (0, π)` short-time `O(μ³)`/`O(μ)` and equatorial long-time `O(μ²)` results.
## Formalization Notes
* , ,  (`main.tex:623–638`):
  `erratum_lem_approximation_{muzero_pole,thphapp,phi_unbounded}_witness`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Dynamics.InertialLLG

/-! ### 1. General-Colatitude Repaired MTS Formulas and Strip Confinement -/

section GeneralFormulas

/-- Repaired closed-form 4D `(ξ̃, ξ̃', χ, χ')` approximation for general initial colatitude
`θBase ∈ (0, π)` and azimuth `φBase : ℝ` on `[0, T]`. -/
noncomputable def generalQApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) : Fin 4 → ℝ :=
  let s₀ := Real.sin θBase; let c₀ := Real.cos θBase
  let A₁ := sphericalRHS₁ EHat φBase 0 θBase; let A₂ := sphericalRHS₂ EHat φBase θBase 0
  let K := c₀ * s₀ * ωHat ^ 2
  ![-(ωHat * s₀ * Real.sin τ) +
      μ * (A₁ * (1 - Real.cos τ) + A₂ * (Real.sin τ - τ) +
        K * (2 * Real.sin τ - τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ)),
    -(ωHat * s₀ * Real.cos τ) +
      μ * (A₁ * Real.sin τ + A₂ * (Real.cos τ - 1) +
        K * (Real.cos (2 * τ) - 1 + 2 * τ * Real.sin τ)),
    -(ωHat * s₀ * (1 - Real.cos τ)) +
      μ * (A₁ * (τ - Real.sin τ) + A₂ * (1 - Real.cos τ) +
        K * (3 * (1 - Real.cos τ) - 2 * τ * Real.sin τ + Real.sin τ ^ 2 / 2)),
    -(ωHat * s₀ * Real.sin τ) +
      μ * (A₁ * (1 - Real.cos τ) + A₂ * Real.sin τ +
        K * (Real.sin τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ))]

/-- Definitional unfolding of `Dynamics.InertialLLG.generalQApprox`. -/
lemma generalQApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) :
    generalQApprox ωHat EHat θBase φBase μ τ =
      let s₀ := Real.sin θBase; let c₀ := Real.cos θBase
      let A₁ := sphericalRHS₁ EHat φBase 0 θBase; let A₂ := sphericalRHS₂ EHat φBase θBase 0
      let K := c₀ * s₀ * ωHat ^ 2
      ![-(ωHat * s₀ * Real.sin τ) +
          μ * (A₁ * (1 - Real.cos τ) + A₂ * (Real.sin τ - τ) +
            K * (2 * Real.sin τ - τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ)),
        -(ωHat * s₀ * Real.cos τ) +
          μ * (A₁ * Real.sin τ + A₂ * (Real.cos τ - 1) +
            K * (Real.cos (2 * τ) - 1 + 2 * τ * Real.sin τ)),
        -(ωHat * s₀ * (1 - Real.cos τ)) +
          μ * (A₁ * (τ - Real.sin τ) + A₂ * (1 - Real.cos τ) +
            K * (3 * (1 - Real.cos τ) - 2 * τ * Real.sin τ + Real.sin τ ^ 2 / 2)),
        -(ωHat * s₀ * Real.sin τ) +
          μ * (A₁ * (1 - Real.cos τ) + A₂ * Real.sin τ +
            K * (Real.sin τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ))] := rfl

/-- Initial value `generalQApprox ωHat EHat θBase φBase μ 0 = ![0, -(ωHat * sin θBase), 0, 0]`. -/
@[simp]
theorem generalQApprox_zero (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ : ℝ) :
    generalQApprox ωHat EHat θBase φBase μ 0 = ![0, -(ωHat * Real.sin θBase), 0, 0] := by
  ext i; fin_cases i <;> simp [generalQApprox_def]

/-- Repaired closed-form general-colatitude azimuth `φ(τ)` on `[0, T]`. -/
noncomputable def generalPhiApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) : ℝ :=
  φBase + μ * ωHat * τ +
    μ * (Real.sin θBase)⁻¹ * generalQApprox ωHat EHat θBase φBase μ τ 0

/-- Definitional unfolding of `Dynamics.InertialLLG.generalPhiApprox`. -/
lemma generalPhiApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) :
    generalPhiApprox ωHat EHat θBase φBase μ τ =
      φBase + μ * ωHat * τ +
        μ * (Real.sin θBase)⁻¹ * generalQApprox ωHat EHat θBase φBase μ τ 0 := rfl

/-- Repaired closed-form general-colatitude azimuthal angular rate `φ'(τ)` on `[0, T]`. -/
noncomputable def generalPhiDerivApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) : ℝ :=
  μ * (ωHat + (Real.sin θBase)⁻¹ * generalQApprox ωHat EHat θBase φBase μ τ 1)

/-- Definitional unfolding of `Dynamics.InertialLLG.generalPhiDerivApprox`. -/
lemma generalPhiDerivApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) :
    generalPhiDerivApprox ωHat EHat θBase φBase μ τ =
      μ * (ωHat + (Real.sin θBase)⁻¹ * generalQApprox ωHat EHat θBase φBase μ τ 1) := rfl

/-- Repaired closed-form general-colatitude colatitude `θ(τ)` on `[0, T]`. -/
noncomputable def generalThetaApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) : ℝ :=
  θBase + μ * generalQApprox ωHat EHat θBase φBase μ τ 2

/-- Definitional unfolding of `Dynamics.InertialLLG.generalThetaApprox`. -/
lemma generalThetaApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) :
    generalThetaApprox ωHat EHat θBase φBase μ τ =
      θBase + μ * generalQApprox ωHat EHat θBase φBase μ τ 2 := rfl

/-- Repaired closed-form general-colatitude colatitudinal rate `θ'(τ)` on `[0, T]`. -/
noncomputable def generalThetaDerivApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) : ℝ :=
  μ * generalQApprox ωHat EHat θBase φBase μ τ 3

/-- Definitional unfolding of `Dynamics.InertialLLG.generalThetaDerivApprox`. -/
lemma generalThetaDerivApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) :
    generalThetaDerivApprox ωHat EHat θBase φBase μ τ =
      μ * generalQApprox ωHat EHat θBase φBase μ τ 3 := rfl

/-- Pushed-forward 6D general-colatitude MTS approximation `(m^{[≤2]}(t), v^{[≤2]}(t))`
under the physical-time rescaling `t = ηHat * ε² * τ`. -/
noncomputable def generalSixDApprox (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε θBase φBase t : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
  let μ := muParam αHat ε; let scale := ηHat * ε ^ 2; let τ := scale⁻¹ * t
  let φ_ap := generalPhiApprox ωHat EHat θBase φBase μ τ
  let θ_ap := generalThetaApprox ωHat EHat θBase φBase μ τ
  let φ'_ap := generalPhiDerivApprox ωHat EHat θBase φBase μ τ
  let θ'_ap := generalThetaDerivApprox ωHat EHat θBase φBase μ τ
  (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ_ap φ_ap)),
   scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
     WithLp.ofLp (sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap)))

/-- Definitional unfolding of `Dynamics.InertialLLG.generalSixDApprox`. -/
lemma generalSixDApprox_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε θBase φBase t : ℝ) :
    generalSixDApprox hHat D αHat ηHat ε θBase φBase t =
      let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
      let μ := muParam αHat ε; let scale := ηHat * ε ^ 2; let τ := scale⁻¹ * t
      let φ_ap := generalPhiApprox ωHat EHat θBase φBase μ τ
      let θ_ap := generalThetaApprox ωHat EHat θBase φBase μ τ
      let φ'_ap := generalPhiDerivApprox ωHat EHat θBase φBase μ τ
      let θ'_ap := generalThetaDerivApprox ωHat EHat θBase φBase μ τ
      (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ_ap φ_ap)),
       scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
         WithLp.ofLp (sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap))) := rfl

/-- Uniform $O(1)$ norm bound constant for `generalQApprox` on `Icc 0 T` when `|μ| ≤ 1`. -/
noncomputable def generalQApproxBound (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (T : ℝ) : ℝ :=
  2 * |ωHat| + 23 * eBound EHat + 8 * eBound EHat * max T 0 +
    ωHat ^ 2 * (7 + 3 * max T 0)

/-- Definitional unfolding of `Dynamics.InertialLLG.generalQApproxBound`. -/
lemma generalQApproxBound_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) :
    generalQApproxBound ωHat EHat T =
      2 * |ωHat| + 23 * eBound EHat + 8 * eBound EHat * max T 0 +
        ωHat ^ 2 * (7 + 3 * max T 0) := rfl

/-- Nonnegativity of `generalQApproxBound` for all `ωHat`, `EHat`, and `T`. -/
theorem generalQApproxBound_nonneg (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) :
    0 ≤ generalQApproxBound ωHat EHat T := by
  have := eBound_nonneg EHat; rw [generalQApproxBound_def]; positivity

/-- Repaired smallness threshold `μ₀` guaranteeing pole-free confinement
`θ ∈ [dTilde / 2, π - dTilde / 2]` on `[0, T]` for `θBase ∈ (0, π)`. -/
noncomputable def generalMuZero (θBase ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (T : ℝ) : ℝ :=
  min 1 ((min θBase (Real.pi - θBase) / 2) / (generalQApproxBound ωHat EHat T + 1 / 2))

/-- Definitional unfolding of `Dynamics.InertialLLG.generalMuZero`. -/
lemma generalMuZero_def (θBase ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) :
    generalMuZero θBase ωHat EHat T =
      min 1 ((min θBase (Real.pi - θBase) / 2) /
        (generalQApproxBound ωHat EHat T + 1 / 2)) := rfl

/-- Positivity of `generalMuZero` when `θBase ∈ Ioo 0 π`. -/
theorem generalMuZero_pos {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi)
    (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) :
    0 < generalMuZero θBase ωHat EHat T := by
  have := generalQApproxBound_nonneg ωHat EHat T
  have hd : 0 < min θBase (Real.pi - θBase) / 2 := half_pos (lt_min hθBase.1 (sub_pos.mpr hθBase.2))
  rw [generalMuZero_def]; exact lt_min zero_lt_one (div_pos hd (by linarith))

private lemma abs_fin4_le_norm'' (v : Fin 4 → ℝ) (i : Fin 4) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma abs_one_sub_cos_le_two (x : ℝ) : |1 - Real.cos x| ≤ 2 :=
  (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one x])

private lemma abs_sin_mul_cos_le_one (x : ℝ) : |Real.sin x * Real.cos x| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one x) (Real.abs_cos_le_one x) (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

private lemma abs_sum3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a + b + c| ≤ A + B + C := by
  have h1 := abs_add_le (a + b) c; have h2 := abs_add_le a b; linarith only [h1, h2, ha, hb, hc]

private lemma abs_sum4_le {a b c d A B C D : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |a + b + c + d| ≤ A + B + C + D := by
  have h1 := abs_add_le (a + b + c) d; have h2 := abs_sum3_le ha hb hc; linarith only [h1, h2, hd]

private lemma abs_sum5_le {a b c d e A B C D E : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) (he : |e| ≤ E) :
    |a + b + c + d + e| ≤ A + B + C + D + E := by
  have h1 := abs_add_le (a + b + c + d) e; have h2 := abs_sum4_le ha hb hc hd
  linarith only [h1, h2, he]

private lemma abs_neg_add_mul_le {a b μ B A : ℝ} (hμ : |μ| ≤ 1) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |-a + μ * b| ≤ A + B := by
  calc |-a + μ * b| ≤ |-a| + |μ * b| := abs_add_le _ _
    _ = |a| + |μ| * |b| := by rw [abs_neg, abs_mul]
    _ ≤ A + 1 * B := add_le_add ha (mul_le_mul hμ hb (abs_nonneg _) zero_le_one)
    _ = A + B := by ring

private lemma abs_rhs_comb_le (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase : ℝ) {c₁ c₂ c₃ b₁ b₂ b₃ : ℝ}
    (hb₁ : |c₁| ≤ b₁) (hb₂ : |c₂| ≤ b₂) (hb₃ : |c₃| ≤ b₃) :
    |sphericalRHS₁ EHat φBase 0 θBase * c₁ + sphericalRHS₂ EHat φBase θBase 0 * c₂ +
        Real.cos θBase * Real.sin θBase * ωHat ^ 2 * c₃| ≤
      7 * eBound EHat * b₁ + 8 * eBound EHat * b₂ + ωHat ^ 2 * b₃ := by
  have hE := eBound_nonneg EHat
  have hA₁ : |sphericalRHS₁ EHat φBase 0 θBase| ≤ 7 * eBound EHat := by
    simpa using abs_sphericalRHS₁_le EHat φBase 0 θBase
  have hA₂ : |sphericalRHS₂ EHat φBase θBase 0| ≤ 8 * eBound EHat := by
    simpa using abs_sphericalRHS₂_le EHat φBase θBase 0
  have hK : |Real.cos θBase * Real.sin θBase * ωHat ^ 2| ≤ ωHat ^ 2 := by
    rw [abs_mul, abs_mul, abs_sq]
    exact (mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
      zero_le_one) le_rfl (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact abs_sum3_le
    (by rw [abs_mul]; exact mul_le_mul hA₁ hb₁ (abs_nonneg _) (by positivity))
    (by rw [abs_mul]; exact mul_le_mul hA₂ hb₂ (abs_nonneg _) (by positivity))
    (by rw [abs_mul]; exact mul_le_mul hK hb₃ (abs_nonneg _) (sq_nonneg _))

private lemma generalQApprox_corr_bounds (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase : ℝ) {T τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    let s₀ := Real.sin θBase; let c₀ := Real.cos θBase
    let A₁ := sphericalRHS₁ EHat φBase 0 θBase; let A₂ := sphericalRHS₂ EHat φBase θBase 0
    let K := c₀ * s₀ * ωHat ^ 2
    let C := 23 * eBound EHat + 8 * eBound EHat * max T 0 + ωHat ^ 2 * (7 + 3 * max T 0)
    |A₁ * (1 - Real.cos τ) + A₂ * (Real.sin τ - τ) +
        K * (2 * Real.sin τ - τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ)| ≤ C ∧
      |A₁ * Real.sin τ + A₂ * (Real.cos τ - 1) +
        K * (Real.cos (2 * τ) - 1 + 2 * τ * Real.sin τ)| ≤ C ∧
      |A₁ * (τ - Real.sin τ) + A₂ * (1 - Real.cos τ) +
        K * (3 * (1 - Real.cos τ) - 2 * τ * Real.sin τ + Real.sin τ ^ 2 / 2)| ≤ C ∧
      |A₁ * (1 - Real.cos τ) + A₂ * Real.sin τ +
        K * (Real.sin τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ)| ≤ C := by
  intro s₀ c₀ A₁ A₂ K C
  let E := eBound EHat; let T' := max T 0
  have hE := eBound_nonneg EHat; have hT' := le_max_right T 0
  have hτ0 : 0 ≤ τ := hτ.1; have hτT : τ ≤ T' := hτ.2.trans (le_max_left T 0)
  have hsτ := Real.abs_sin_le_one τ; have h1mc := abs_one_sub_cos_le_two τ
  have hcm1 : |Real.cos τ - 1| ≤ 2 := by rw [abs_sub_comm]; exact h1mc
  have hsc := abs_sin_mul_cos_le_one τ
  have hs_sub : |Real.sin τ - τ| ≤ 1 + T' :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hτ0]; linarith)
  have hτ_sub : |τ - Real.sin τ| ≤ 1 + T' := by rw [abs_sub_comm]; exact hs_sub
  have h2tc : |-(2 * τ * Real.cos τ)| ≤ 2 * T' := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hτ0]
    nlinarith [Real.abs_cos_le_one τ]
  have h2ts : |2 * τ * Real.sin τ| ≤ 2 * T' := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hτ0]; nlinarith
  have hk0 : |2 * Real.sin τ - τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ| ≤ 3 + 3 * T' := by
    rw [show 2 * Real.sin τ - τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ =
        2 * Real.sin τ + (-τ) + (-(2 * τ * Real.cos τ)) + Real.sin τ * Real.cos τ by ring]
    have h2s : |2 * Real.sin τ| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have htau : |-τ| ≤ T' := by rw [abs_neg, abs_of_nonneg hτ0]; exact hτT
    exact (abs_sum4_le h2s htau h2tc hsc).trans (by linarith only [hT'])
  have hk1 : |Real.cos (2 * τ) - 1 + 2 * τ * Real.sin τ| ≤ 2 + 2 * T' :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_sub_comm]; exact abs_one_sub_cos_le_two _) h2ts)
  have hk2 : |3 * (1 - Real.cos τ) - 2 * τ * Real.sin τ + Real.sin τ ^ 2 / 2| ≤ 7 + 2 * T' := by
    rw [show 3 * (1 - Real.cos τ) - 2 * τ * Real.sin τ + Real.sin τ ^ 2 / 2 =
        3 * (1 - Real.cos τ) + (-(2 * τ * Real.sin τ)) + Real.sin τ ^ 2 / 2 by ring]
    have h3c : |3 * (1 - Real.cos τ)| ≤ 6 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have h2ts' : |-(2 * τ * Real.sin τ)| ≤ 2 * T' := by rw [abs_neg]; exact h2ts
    have hs2 : |Real.sin τ ^ 2 / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have : |Real.sin τ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hsτ; linarith
    exact (abs_sum3_le h3c h2ts' hs2).trans (by linarith only)
  have hk3 : |Real.sin τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ| ≤ 2 + 2 * T' := by
    rw [show Real.sin τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ =
        Real.sin τ + (-(2 * τ * Real.cos τ)) + Real.sin τ * Real.cos τ by ring]
    exact (abs_sum3_le hsτ h2tc hsc).trans (by linarith only [hT'])
  refine ⟨(abs_rhs_comb_le ωHat EHat θBase φBase h1mc hs_sub hk0).trans ?_,
      (abs_rhs_comb_le ωHat EHat θBase φBase hsτ hcm1 hk1).trans ?_,
      (abs_rhs_comb_le ωHat EHat θBase φBase hτ_sub h1mc hk2).trans ?_,
      (abs_rhs_comb_le ωHat EHat θBase φBase h1mc hsτ hk3).trans ?_⟩ <;>
    dsimp [C, E, T'] <;> nlinarith [sq_nonneg ωHat]

/-- Uniform $O(1)$ norm bound `‖generalQApprox ... τ‖ ≤ generalQApproxBound ωHat EHat T`
for `|μ| ≤ 1` and `τ ∈ Icc 0 T`. -/
theorem norm_generalQApprox_le (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase : ℝ) {μ T τ : ℝ} (hμ : |μ| ≤ 1) (hτ : τ ∈ Icc 0 T) :
    ‖generalQApprox ωHat EHat θBase φBase μ τ‖ ≤ generalQApproxBound ωHat EHat T := by
  have hcorr := generalQApprox_corr_bounds ωHat EHat θBase φBase hτ
  have hB := generalQApproxBound_nonneg ωHat EHat T
  have hws : |ωHat * Real.sin θBase * Real.sin τ| ≤ |ωHat| := by
    rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
      (abs_nonneg _)) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hwc : |ωHat * Real.sin θBase * Real.cos τ| ≤ |ωHat| := by
    rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
      (abs_nonneg _)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hw1 : |ωHat * Real.sin θBase * (1 - Real.cos τ)| ≤ 2 * |ωHat| := by
    rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
      (abs_nonneg _)) (abs_one_sub_cos_le_two _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [pi_norm_le_iff_of_nonneg hB]; intro i; rw [Real.norm_eq_abs]
  fin_cases i <;>
    [change |generalQApprox ωHat EHat θBase φBase μ τ 0| ≤ _;
     change |generalQApprox ωHat EHat θBase φBase μ τ 1| ≤ _;
     change |generalQApprox ωHat EHat θBase φBase μ τ 2| ≤ _;
     change |generalQApprox ωHat EHat θBase φBase μ τ 3| ≤ _] <;>
    rw [generalQApprox_def]
  · exact (abs_neg_add_mul_le hμ hws hcorr.1).trans
      (by rw [generalQApproxBound_def]; linarith [abs_nonneg ωHat])
  · exact (abs_neg_add_mul_le hμ hwc hcorr.2.1).trans
      (by rw [generalQApproxBound_def]; linarith [abs_nonneg ωHat])
  · exact (abs_neg_add_mul_le hμ hw1 hcorr.2.2.1).trans (by rw [generalQApproxBound_def]; linarith)
  · exact (abs_neg_add_mul_le hμ hws hcorr.2.2.2).trans
      (by rw [generalQApproxBound_def]; linarith [abs_nonneg ωHat])

/-- Short-time pole-avoidance bound `generalThetaApprox ... τ ∈ Icc (dTilde / 2) (π - dTilde / 2)`
for all `τ ∈ Icc 0 T` whenever `0 < μ ≤ generalMuZero θBase ωHat EHat T`. -/
theorem generalThetaApprox_mem_Icc (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase : ℝ) {μ T : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ generalMuZero θBase ωHat EHat T)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    let dTilde := min θBase (Real.pi - θBase)
    generalThetaApprox ωHat EHat θBase φBase μ τ ∈ Icc (dTilde / 2) (Real.pi - dTilde / 2) := by
  intro dTilde
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_of_pos hμ0]; rw [generalMuZero_def] at hμ; exact hμ.trans (min_le_left _ _)
  have hq := norm_generalQApprox_le ωHat EHat θBase φBase hμ_abs hτ
  have hq2 := (abs_fin4_le_norm'' _ 2).trans hq
  have hB : 0 ≤ generalQApproxBound ωHat EHat T := (norm_nonneg _).trans hq
  have hμ_div : μ ≤ (dTilde / 2) / (generalQApproxBound ωHat EHat T + 1 / 2) := by
    rw [generalMuZero_def] at hμ; exact hμ.trans (min_le_right _ _)
  have hmul : μ * |generalQApprox ωHat EHat θBase φBase μ τ 2| ≤ dTilde / 2 := calc
    _ ≤ μ * (generalQApproxBound ωHat EHat T + 1 / 2) := by gcongr; linarith
    _ ≤ (dTilde / 2) / (generalQApproxBound ωHat EHat T + 1 / 2) *
          (generalQApproxBound ωHat EHat T + 1 / 2) := by gcongr
    _ = dTilde / 2 :=
        div_mul_cancel₀ _ (show generalQApproxBound ωHat EHat T + 1 / 2 ≠ 0 by linarith)
  have habs := abs_le.mp (show |μ * generalQApprox ωHat EHat θBase φBase μ τ 2| ≤ dTilde / 2 by
    rw [abs_mul, abs_of_pos hμ0]; exact hmul)
  have hd1 := min_le_left θBase (Real.pi - θBase); have hd2 := min_le_right θBase (Real.pi - θBase)
  rw [generalThetaApprox_def]; exact ⟨by linarith, by linarith⟩

end GeneralFormulas

/-! ### 2. Differential Identity, Taylor/Strip Bounds, and $O(\mu^2)$ Residual -/

section GeneralErrorBounds

private noncomputable def generalForcing₁ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) : ℝ :=
  μ * sphericalRHS₁ EHat φBase 0 θBase +
    3 * μ * (Real.cos θBase * Real.sin θBase * ωHat ^ 2) * Real.sin τ * (1 - Real.cos τ)

private noncomputable def generalForcing₂ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) : ℝ :=
  μ * sphericalRHS₂ EHat φBase θBase 0 +
    μ * (Real.cos θBase * Real.sin θBase * ωHat ^ 2) * (1 - Real.cos τ)

private lemma hasDerivAt_generalQApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) :
    HasDerivAt (generalQApprox ωHat EHat θBase φBase μ)
      (integrableMatrixA *ᵥ generalQApprox ωHat EHat θBase φBase μ τ +
        integrableForcingVec (generalForcing₁ ωHat EHat θBase φBase μ τ)
          (generalForcing₂ ωHat EHat θBase φBase μ τ)) τ := by
  let s₀ := Real.sin θBase; let c₀ := Real.cos θBase
  let A₁ := sphericalRHS₁ EHat φBase 0 θBase; let A₂ := sphericalRHS₂ EHat φBase θBase 0
  let K := c₀ * s₀ * ωHat ^ 2
  have hs := Real.hasDerivAt_sin τ; have hc := Real.hasDerivAt_cos τ
  have h1mc : HasDerivAt (fun t ↦ 1 - Real.cos t) (Real.sin τ) τ := by simpa using hc.const_sub 1
  have hcm1 : HasDerivAt (fun t ↦ Real.cos t - 1) (-Real.sin τ) τ := by simpa using hc.sub_const 1
  have hc2 : HasDerivAt (fun t ↦ Real.cos (2 * t)) (-Real.sin (2 * τ) * 2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).cos
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by simpa using (hasDerivAt_id τ).const_mul 2
  have htc := h2t.mul hc; have hts := h2t.mul hs; have hsc := hs.mul hc
  have hs2 : HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin τ * Real.cos τ) τ :=
    ((hs.pow 2).div_const 2).congr_deriv (by ring)
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
  · have hk : HasDerivAt
        (fun t ↦ 2 * Real.sin t - t - 2 * t * Real.cos t + Real.sin t * Real.cos t)
        (Real.cos (2 * τ) - 1 + 2 * τ * Real.sin τ) τ := by
      refine ((((hs.const_mul 2).sub (hasDerivAt_id τ)).sub htc).add hsc).congr_deriv ?_
      rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq τ]
    rw [show (fun t ↦ generalQApprox ωHat EHat θBase φBase μ t 0) = fun t ↦
        -(ωHat * s₀ * Real.sin t) + μ * (A₁ * (1 - Real.cos t) + A₂ * (Real.sin t - t) +
          K * (2 * Real.sin t - t - 2 * t * Real.cos t + Real.sin t * Real.cos t)) by
      ext t; simp [generalQApprox_def, s₀, c₀, A₁, A₂, K]]
    refine (((hs.const_mul (ωHat * s₀)).neg).add ((((h1mc.const_mul A₁).add
      ((hs.sub (hasDerivAt_id τ)).const_mul A₂)).add (hk.const_mul K)).const_mul μ)).congr_deriv ?_
    simp [generalQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, s₀, c₀, A₁, A₂, K]
  · have hk : HasDerivAt (fun t ↦ Real.cos (2 * t) - 1 + 2 * t * Real.sin t)
        (-Real.sin (2 * τ) * 2 + 2 * Real.sin τ + 2 * τ * Real.cos τ) τ :=
      ((hc2.sub_const 1).add hts).congr_deriv (by ring)
    rw [show (fun t ↦ generalQApprox ωHat EHat θBase φBase μ t 1) = fun t ↦
        -(ωHat * s₀ * Real.cos t) + μ * (A₁ * Real.sin t + A₂ * (Real.cos t - 1) +
          K * (Real.cos (2 * t) - 1 + 2 * t * Real.sin t)) by
      ext t; simp [generalQApprox_def, s₀, c₀, A₁, A₂, K]]
    refine (((hc.const_mul (ωHat * s₀)).neg).add ((((hs.const_mul A₁).add
      (hcm1.const_mul A₂)).add (hk.const_mul K)).const_mul μ)).congr_deriv ?_
    simp [generalQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, generalForcing₁, s₀, c₀, A₁, A₂, K, Real.sin_two_mul]; ring
  · have hk := (((h1mc.const_mul 3).sub hts).add hs2).congr_deriv (by ring :
      3 * Real.sin τ - (2 * Real.sin τ + 2 * τ * Real.cos τ) + Real.sin τ * Real.cos τ =
        Real.sin τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ)
    rw [show (fun t ↦ generalQApprox ωHat EHat θBase φBase μ t 2) = fun t ↦
        -(ωHat * s₀ * (1 - Real.cos t)) + μ * (A₁ * (t - Real.sin t) + A₂ * (1 - Real.cos t) +
          K * (3 * (1 - Real.cos t) - 2 * t * Real.sin t + Real.sin t ^ 2 / 2)) by
      ext t; simp [generalQApprox_def, s₀, c₀, A₁, A₂, K]]
    refine (((h1mc.const_mul (ωHat * s₀)).neg).add (((((hasDerivAt_id τ).sub hs).const_mul A₁).add
      (h1mc.const_mul A₂) |>.add (hk.const_mul K)).const_mul μ)).congr_deriv ?_
    simp [generalQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, s₀, c₀, A₁, A₂, K]
  · have hk : HasDerivAt (fun t ↦ Real.sin t - 2 * t * Real.cos t + Real.sin t * Real.cos t)
        (Real.cos (2 * τ) - Real.cos τ + 2 * τ * Real.sin τ) τ := by
      refine ((hs.sub htc).add hsc).congr_deriv ?_
      rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq τ]
    rw [show (fun t ↦ generalQApprox ωHat EHat θBase φBase μ t 3) = fun t ↦
        -(ωHat * s₀ * Real.sin t) + μ * (A₁ * (1 - Real.cos t) + A₂ * Real.sin t +
          K * (Real.sin t - 2 * t * Real.cos t + Real.sin t * Real.cos t)) by
      ext t; simp [generalQApprox_def, s₀, c₀, A₁, A₂, K]]
    refine (((hs.const_mul (ωHat * s₀)).neg).add ((((h1mc.const_mul A₁).add
      (hs.const_mul A₂)).add (hk.const_mul K)).const_mul μ)).congr_deriv ?_
    simp [generalQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, generalForcing₂, s₀, c₀, A₁, A₂, K]; ring

private lemma continuous_generalQApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ : ℝ) : Continuous (generalQApprox ωHat EHat θBase φBase μ) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_generalQApprox ωHat EHat θBase φBase μ τ).continuousAt

private lemma continuous_generalForcing (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ : ℝ) :
    Continuous (generalForcing₁ ωHat EHat θBase φBase μ) ∧
      Continuous (generalForcing₂ ωHat EHat θBase φBase μ) :=
  ⟨by change Continuous (fun τ ↦ _); unfold generalForcing₁; fun_prop,
   by change Continuous (fun τ ↦ _); unfold generalForcing₂; fun_prop⟩

private lemma mSin_pos {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi) :
    0 < Real.sin (min θBase (Real.pi - θBase) / 2) := by
  have := lt_min hθBase.1 (sub_pos.mpr hθBase.2)
  have := min_le_left θBase (Real.pi - θBase); have := min_le_right θBase (Real.pi - θBase)
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma sin_min_half_le_sin_of_mem_Icc {θBase θ : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi)
    (hθ : θ ∈ Icc (min θBase (Real.pi - θBase) / 2)
      (Real.pi - min θBase (Real.pi - θBase) / 2)) :
    Real.sin (min θBase (Real.pi - θBase) / 2) ≤ Real.sin θ := by
  have hd0 : 0 < min θBase (Real.pi - θBase) := lt_min hθBase.1 (sub_pos.mpr hθBase.2)
  rcases le_total θ (Real.pi / 2) with hle | hge
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith [hθ.2])

private lemma abs_sin_add_sub_linear_le (θBase δ : ℝ) :
    |Real.sin (θBase + δ) - (Real.sin θBase + Real.cos θBase * δ)| ≤ (3 / 2 : ℝ) * δ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.sin (θBase + t) - (Real.sin θBase + Real.cos θBase * t)
  have hd : ∀ t : ℝ, HasDerivAt g (Real.cos (θBase + t) - Real.cos θBase) t := fun t ↦
    (((by simpa using (hasDerivAt_id t).const_add θBase :
        HasDerivAt (fun s : ℝ ↦ θBase + s) 1 t).sin).sub ((hasDerivAt_const t _).add
      ((hasDerivAt_id t).const_mul _))).congr_deriv (by ring)
  refine le_trans ?_ (by nlinarith [sq_nonneg δ] : δ ^ 2 ≤ (3 / 2 : ℝ) * δ ^ 2)
  rcases le_total 0 δ with hδ | hδ
  · have hm := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]; calc _ ≤ |(θBase + t) - θBase| := Real.abs_cos_sub_cos_le _ _
          _ = t := by rw [show θBase + t - θBase = t by ring, abs_of_nonneg ht.1]
          _ ≤ δ := ht.2.le) δ ⟨hδ, le_rfl⟩
    rw [Real.norm_eq_abs, show g 0 = 0 by simp [g], sub_zero] at hm; exact hm.trans_eq (by ring)
  · have hm := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]; calc _ ≤ |(θBase + t) - θBase| := Real.abs_cos_sub_cos_le _ _
          _ = -t := by rw [show θBase + t - θBase = t by ring, abs_of_nonpos ht.2.le]
          _ ≤ -δ := by linarith [ht.1]) 0 ⟨hδ, le_rfl⟩
    rw [Real.norm_eq_abs, show g 0 = 0 by simp [g], zero_sub, abs_neg] at hm
    exact hm.trans_eq (by ring)

private noncomputable def generalLipConst (θBase ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (T : ℝ) : ℝ :=
  exactForcingLipCoef θBase (Real.sin (min θBase (Real.pi - θBase) / 2)) ωHat EHat
    (generalQApproxBound ωHat EHat T + 1 / 2)

private noncomputable def generalResConst (θBase ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (T : ℝ) : ℝ :=
  let s := (Real.sin θBase)⁻¹; let r := (Real.sin (min θBase (Real.pi - θBase) / 2))⁻¹
  let B := generalQApproxBound ωHat EHat T; let E := eBound EHat
  let W := |ωHat| + s * B; let Rφ := |ωHat| * max T 0 + s * B
  let c1 := r * B * (7 * E + W) + (10 * E * (Rφ + B) + W) +
    2 * (r * B ^ 2 * W + B ^ 2 * W + s * B ^ 2 + W * B) +
    (r * s * B ^ 3 + (3 / 2 : ℝ) * r * B ^ 3) + s * (2 * |ωHat| * B + B ^ 2)
  let c2 := (20 * E * (Rφ + B) + B) + (2 * B * W ^ 2 + (W + 2 * |ωHat|) * s * B) +
    (3 / 2 : ℝ) * s * B ^ 3 + s * (2 * |ωHat| * B + B ^ 2)
  max c1 c2

private lemma generalResConst_nonneg {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi)
    (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) :
    0 ≤ generalResConst θBase ωHat EHat T := by
  have hs₀ : 0 < Real.sin θBase := Real.sin_pos_of_pos_of_lt_pi hθBase.1 hθBase.2
  have hmSin := mSin_pos hθBase
  have hB := generalQApproxBound_nonneg ωHat EHat T; have hE := eBound_nonneg EHat
  rw [generalResConst]; exact le_trans (by positivity) (le_max_left _ _)

private lemma general_strip_tube_aux (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi) (φBase : ℝ) {μ T τ : ℝ}
    (hμ0 : 0 < μ) (hμ_mu0 : μ ≤ generalMuZero θBase ωHat EHat T) (hτ : τ ∈ Icc 0 T)
    {q : Fin 4 → ℝ} (hq : ‖q - generalQApprox ωHat EHat θBase φBase μ τ‖ ≤ 1 / 2) :
    let dTilde := min θBase (Real.pi - θBase)
    let mSin := Real.sin (dTilde / 2)
    (chiXiToState θBase φBase ωHat μ τ q) 2 ∈ Icc (dTilde / 2) (Real.pi - dTilde / 2) ∧
      mSin ≤ Real.sin (θBase + μ * q 2) ∧
      ‖q‖ ≤ generalQApproxBound ωHat EHat T + 1 / 2 := by
  intro dTilde mSin
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_of_pos hμ0]; rw [generalMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_left _ _)
  have hq_norm : ‖q‖ ≤ generalQApproxBound ωHat EHat T + 1 / 2 := by
    have htri := norm_add_le (q - generalQApprox ωHat EHat θBase φBase μ τ)
      (generalQApprox ωHat EHat θBase φBase μ τ)
    rw [sub_add_cancel] at htri; linarith [norm_generalQApprox_le ωHat EHat θBase φBase hμ_abs hτ]
  have hB : 0 ≤ generalQApproxBound ωHat EHat T := generalQApproxBound_nonneg ωHat EHat T
  have hq2 := (abs_fin4_le_norm'' q 2).trans hq_norm
  have hμ_div : μ ≤ (dTilde / 2) / (generalQApproxBound ωHat EHat T + 1 / 2) := by
    rw [generalMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_right _ _)
  have hmul : |μ * q 2| ≤ dTilde / 2 := by
    rw [abs_mul, abs_of_pos hμ0]
    calc _ ≤ μ * (generalQApproxBound ωHat EHat T + 1 / 2) := by gcongr
      _ ≤ (dTilde / 2) / (generalQApproxBound ωHat EHat T + 1 / 2) *
            (generalQApproxBound ωHat EHat T + 1 / 2) := by gcongr
      _ = dTilde / 2 :=
          div_mul_cancel₀ _ (show generalQApproxBound ωHat EHat T + 1 / 2 ≠ 0 by linarith)
  have hab := abs_le.mp hmul
  have hd1 := min_le_left θBase (Real.pi - θBase)
  have hd2 := min_le_right θBase (Real.pi - θBase)
  have hθ_mem' : θBase + μ * q 2 ∈ Icc (dTilde / 2) (Real.pi - dTilde / 2) :=
    ⟨by linarith, by linarith⟩
  have hθ_mem :
      (chiXiToState θBase φBase ωHat μ τ q) 2 ∈ Icc (dTilde / 2) (Real.pi - dTilde / 2) := by
    rw [chiXiToState_def]
    simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hθ_mem'
  exact ⟨hθ_mem, sin_min_half_le_sin_of_mem_Icc hθBase hθ_mem', hq_norm⟩

private lemma abs_cross_quad_le (ωHat τ : ℝ) {θBase μ B q r r₂ : ℝ}
    (hs₀ : 0 < Real.sin θBase) (hμ0 : 0 < μ)
    (hq : |q| ≤ B) (hr : |r| ≤ μ * B) (hr₂ : |r₂| ≤ μ * B) :
    |Real.cos θBase * (Real.sin θBase)⁻¹ * μ *
        (-(ωHat * Real.sin θBase * (1 - Real.cos τ)) * r + r₂ * q)| ≤
      (Real.sin θBase)⁻¹ * (2 * |ωHat| * B + B ^ 2) * μ ^ 2 := by
  have hs_pos : 0 < (Real.sin θBase)⁻¹ := inv_pos.mpr hs₀
  have hB : 0 ≤ B := (abs_nonneg q).trans hq
  have h1 : |-(ωHat * Real.sin θBase * (1 - Real.cos τ)) * r| ≤ 2 * |ωHat| * B * μ := by
    rw [abs_mul, abs_neg, abs_mul, abs_mul]
    calc _ ≤ |ωHat| * 1 * 2 * (μ * B) := by
          gcongr <;> [exact Real.abs_sin_le_one _; exact abs_one_sub_cos_le_two τ]
      _ = 2 * |ωHat| * B * μ := by ring
  have h2 : |r₂ * q| ≤ B ^ 2 * μ := by
    rw [abs_mul]; exact (mul_le_mul hr₂ hq (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos hμ0]
  calc _ ≤ 1 * (Real.sin θBase)⁻¹ * μ * (2 * |ωHat| * B * μ + B ^ 2 * μ) := by
        gcongr <;> [exact Real.abs_cos_le_one _; exact (abs_add_le _ _).trans (add_le_add h1 h2)]
    _ = (Real.sin θBase)⁻¹ * (2 * |ωHat| * B + B ^ 2) * μ ^ 2 := by ring

private lemma general_for_res_le (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi) (φBase : ℝ) {μ T τ : ℝ}
    (hμ0 : 0 < μ) (hμ : μ ≤ generalMuZero θBase ωHat EHat T) (hτ : τ ∈ Icc 0 T) :
    let q := generalQApprox ωHat EHat θBase φBase μ τ
    max |exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q -
          generalForcing₁ ωHat EHat θBase φBase μ τ|
        |exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q -
          generalForcing₂ ωHat EHat θBase φBase μ τ| ≤
      generalResConst θBase ωHat EHat T * μ ^ 2 := by
  intro q
  let B := generalQApproxBound ωHat EHat T; let E := eBound EHat
  let s₀ := Real.sin θBase; let c₀ := Real.cos θBase; let s := s₀⁻¹
  let mSin := Real.sin (min θBase (Real.pi - θBase) / 2); let r := mSin⁻¹
  let W := |ωHat| + s * B; let Rφ := |ωHat| * max T 0 + s * B
  let θ := θBase + μ * q 2; let φ := φBase + μ * ωHat * τ + μ * s * q 0
  let φ' := μ * (ωHat + s * q 1); let θ' := μ * q 3
  let r₁ := q 1 + ωHat * s₀ * Real.cos τ; let r₂ := q 2 + ωHat * s₀ * (1 - Real.cos τ)
  let r₃ := q 3 + ωHat * s₀ * Real.sin τ; let rem := Real.sin θ - (s₀ + c₀ * (μ * q 2))
  have hμ1 : μ ≤ 1 := by rw [generalMuZero_def] at hμ; exact hμ.trans (min_le_left _ _)
  have hμ_abs : |μ| ≤ 1 := by rwa [abs_of_pos hμ0]
  have hq_norm := norm_generalQApprox_le ωHat EHat θBase φBase hμ_abs hτ
  have hq0 := (abs_fin4_le_norm'' q 0).trans hq_norm
  have hq1 := (abs_fin4_le_norm'' q 1).trans hq_norm
  have hq2 := (abs_fin4_le_norm'' q 2).trans hq_norm
  have hq3 := (abs_fin4_le_norm'' q 3).trans hq_norm
  have hs₀ : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi hθBase.1 hθBase.2
  have hs_pos : 0 < s := inv_pos.mpr hs₀; have hmSin_pos := mSin_pos hθBase
  have hB : 0 ≤ B := generalQApproxBound_nonneg ωHat EHat T; have hE : 0 ≤ E := eBound_nonneg EHat
  have hW_nn : 0 ≤ W := by positivity
  have hcorr := generalQApprox_corr_bounds ωHat EHat θBase φBase hτ
  have hC_le_B : 23 * E + 8 * E * max T 0 + ωHat ^ 2 * (7 + 3 * max T 0) ≤ B := by
    dsimp [B]; rw [generalQApproxBound_def]; linarith [abs_nonneg ωHat]
  have hr1 : |r₁| ≤ μ * B := by
    rw [show r₁ = μ * (sphericalRHS₁ EHat φBase 0 θBase * Real.sin τ +
        sphericalRHS₂ EHat φBase θBase 0 * (Real.cos τ - 1) + c₀ * s₀ * ωHat ^ 2 *
          (Real.cos (2 * τ) - 1 + 2 * τ * Real.sin τ)) by
      simp only [r₁, q, generalQApprox_def, Fin.isValue]; dsimp [s₀, c₀]; ring,
      abs_mul, abs_of_pos hμ0]; exact mul_le_mul_of_nonneg_left (hcorr.2.1.trans hC_le_B) hμ0.le
  have hr2 : |r₂| ≤ μ * B := by
    rw [show r₂ = μ * (sphericalRHS₁ EHat φBase 0 θBase * (τ - Real.sin τ) +
        sphericalRHS₂ EHat φBase θBase 0 * (1 - Real.cos τ) + c₀ * s₀ * ωHat ^ 2 *
          (3 * (1 - Real.cos τ) - 2 * τ * Real.sin τ + Real.sin τ ^ 2 / 2)) by
      simp only [r₂, q, generalQApprox_def, Fin.isValue]; dsimp [s₀, c₀]; ring,
      abs_mul, abs_of_pos hμ0]; exact mul_le_mul_of_nonneg_left (hcorr.2.2.1.trans hC_le_B) hμ0.le
  have hr3 : |r₃| ≤ μ * B := by
    rw [show r₃ = μ * (sphericalRHS₁ EHat φBase 0 θBase * (1 - Real.cos τ) +
        sphericalRHS₂ EHat φBase θBase 0 * Real.sin τ + c₀ * s₀ * ωHat ^ 2 *
          (Real.sin τ - 2 * τ * Real.cos τ + Real.sin τ * Real.cos τ)) by
      simp only [r₃, q, generalQApprox_def, Fin.isValue]; dsimp [s₀, c₀]; ring,
      abs_mul, abs_of_pos hμ0]; exact mul_le_mul_of_nonneg_left (hcorr.2.2.2.trans hC_le_B) hμ0.le
  have hφ_sub : |φ - φBase| ≤ μ * Rφ := by
    rw [show φ - φBase = μ * (ωHat * τ + s * q 0) by dsimp [φ]; ring, abs_mul, abs_of_pos hμ0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]; dsimp [Rφ]; gcongr
      rw [abs_of_nonneg hτ.1]; exact hτ.2.trans (le_max_left T 0))) hμ0.le
  have hW : |ωHat + s * q 1| ≤ W :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hs_pos]; dsimp [W]; gcongr)
  have hω_diff : |(ωHat + s * q 1) - ωHat * (1 - Real.cos τ)| ≤ s * B * μ := by
    have hs₀_ne : Real.sin θBase ≠ 0 := hs₀.ne'
    rw [show (ωHat + s * q 1) - ωHat * (1 - Real.cos τ) = s * r₁ by
      dsimp [r₁, s, s₀]; rw [inv_eq_one_div]; field_simp [hs₀_ne]; ring, abs_mul, abs_of_pos hs_pos]
    exact (mul_le_mul_of_nonneg_left hr1 hs_pos.le).trans_eq (by ring)
  have hsin_θ :=
    (general_strip_tube_aux ωHat EHat hθBase φBase hμ0 hμ hτ (q := q) (by simp [q])).2.1
  have hsin_θ_pos : 0 < Real.sin θ := lt_of_lt_of_le hmSin_pos hsin_θ
  have hθ_sub : |θ - θBase| ≤ B * μ := by
    rw [show θ - θBase = μ * q 2 by dsimp [θ]; ring, abs_mul, abs_of_pos hμ0]
    exact (mul_le_mul_of_nonneg_left hq2 hμ0.le).trans_eq (by ring)
  have hsin_diff := (Real.abs_sin_sub_sin_le θ θBase).trans hθ_sub
  have hcos_diff := (Real.abs_cos_sub_cos_le θ θBase).trans hθ_sub
  have hs_ratio : |s₀ / Real.sin θ - 1| ≤ r * B * μ := by
    rw [show s₀ / Real.sin θ - 1 = (s₀ - Real.sin θ) / Real.sin θ by field_simp [hsin_θ_pos.ne'],
      abs_div, abs_of_pos hsin_θ_pos, abs_sub_comm, div_eq_mul_inv]
    exact (mul_le_mul hsin_diff (inv_anti₀ hmSin_pos hsin_θ) (inv_nonneg.mpr hsin_θ_pos.le)
      (by positivity)).trans_eq (by ring)
  have hinv_sub : |1 / Real.sin θ - s| ≤ r * s * B * μ := by
    have hs₀_ne : Real.sin θBase ≠ 0 := hs₀.ne'
    have hsin_ne : Real.sin (θBase + μ * q 2) ≠ 0 := hsin_θ_pos.ne'
    rw [show 1 / Real.sin θ - s = (s₀ - Real.sin θ) / (Real.sin θ * s₀) by
        dsimp [θ, s, s₀]; rw [inv_eq_one_div]; field_simp [hsin_ne, hs₀_ne],
      abs_div, abs_of_pos (mul_pos hsin_θ_pos hs₀), abs_sub_comm, div_eq_mul_inv, mul_inv]
    exact (mul_le_mul hsin_diff (mul_le_mul_of_nonneg_right (inv_anti₀ hmSin_pos hsin_θ) hs_pos.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  have htay : |rem| ≤ (3 / 2 : ℝ) * B ^ 2 * μ ^ 2 := by
    have h1 := abs_sin_add_sub_linear_le θBase (μ * q 2)
    have h2 : (μ * q 2) ^ 2 ≤ B ^ 2 * μ ^ 2 := by
      rw [mul_pow, mul_comm (μ ^ 2), ← sq_abs (q 2)]; gcongr
    nlinarith
  have hc0_bnd : |ωHat * (1 - Real.cos τ)| ≤ 2 * |ωHat| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_one_sub_cos_le_two τ) (abs_nonneg _)).trans_eq (by ring)
  refine max_le ?_ ?_
  · have hsplit : exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q -
        generalForcing₁ ωHat EHat θBase φBase μ τ =
        (s₀ / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ) +
        μ * (sphericalRHS₁ EHat φ φ' θ - sphericalRHS₁ EHat φBase 0 θBase) +
        (-2 * μ) * ((s₀ / Real.sin θ - 1) * Real.cos θ * (ωHat + s * q 1) * q 3 +
          (Real.cos θ - c₀) * (ωHat + s * q 1) * q 3 +
          c₀ * ((ωHat + s * q 1) - ωHat * (1 - Real.cos τ)) * q 3 +
          c₀ * (ωHat * (1 - Real.cos τ)) * r₃) +
        (c₀ * (μ * q 2) * (1 / Real.sin θ - s) + rem / Real.sin θ) * q 3 +
        c₀ * s * μ * (-(ωHat * s₀ * (1 - Real.cos τ)) * r₃ + r₂ * q 3) := by
      have hs₀_ne : Real.sin θBase ≠ 0 := hs₀.ne'
      have hsin_ne : Real.sin (θBase + μ * q 2) ≠ 0 := hsin_θ_pos.ne'
      have hsin_ne' : Real.sin (μ * q 2 + θBase) ≠ 0 := by rw [add_comm]; exact hsin_ne
      rw [exactChiXiForcing₁_def, generalForcing₁]
      dsimp only [θ, φ, φ', s, s₀, c₀, r₂, r₃, rem]
      simp only [inv_eq_one_div]; field_simp [hs₀_ne, hsin_ne, hsin_ne']; ring
    rw [hsplit]
    have hφ'_abs : |φ'| ≤ W := by
      dsimp [φ']; rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left hW hμ0.le).trans (mul_le_of_le_one_left hW_nn hμ1)
    have hφ'_mu : |φ'| ≤ W * μ := by
      dsimp [φ']; rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left hW hμ0.le).trans_eq (by ring)
    have ht1 : |(s₀ / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ)| ≤
        r * B * (7 * E + W) * μ ^ 2 := by
      have hrhs1 := (abs_sphericalRHS₁_le EHat φ φ' θ).trans (add_le_add le_rfl hφ'_abs)
      rw [abs_mul, abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul hs_ratio (mul_le_mul_of_nonneg_left hrhs1 hμ0.le) (by positivity)
        (by positivity)).trans_eq (by ring)
    have ht2 : |μ * (sphericalRHS₁ EHat φ φ' θ - sphericalRHS₁ EHat φBase 0 θBase)| ≤
        (10 * E * (Rφ + B) + W) * μ ^ 2 := by
      have h0 := abs_sphericalRHS₁_sub_le EHat φ φ' θ φBase 0 θBase
      rw [abs_zero, add_zero, sub_zero] at h0
      have hdiff : |sphericalRHS₁ EHat φ φ' θ - sphericalRHS₁ EHat φBase 0 θBase| ≤
          (10 * E * (Rφ + B) + W) * μ :=
        (h0.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hφ_sub hθ_sub) (by positivity))
          hφ'_mu)).trans_eq (by ring)
      rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left hdiff hμ0.le).trans_eq (by ring)
    have ht3 : |(-2 * μ) * ((s₀ / Real.sin θ - 1) * Real.cos θ * (ωHat + s * q 1) * q 3 +
          (Real.cos θ - c₀) * (ωHat + s * q 1) * q 3 +
          c₀ * ((ωHat + s * q 1) - ωHat * (1 - Real.cos τ)) * q 3 +
          c₀ * (ωHat * (1 - Real.cos τ)) * r₃)| ≤
        2 * (r * B ^ 2 * W + B ^ 2 * W + s * B ^ 2 + W * B) * μ ^ 2 := by
      have hc0_W : |ωHat * (1 - Real.cos τ)| ≤ W := by
        have hB2 : 2 * |ωHat| ≤ B := by
          dsimp [B]; rw [generalQApproxBound_def]; linarith [abs_nonneg ωHat, show 0 ≤
            23 * E + 8 * E * max T 0 + ωHat ^ 2 * (7 + 3 * max T 0) by positivity]
        have hws : |ωHat| ≤ s * B := calc |ωHat| = |ωHat| * 1 := (mul_one _).symm
          _ ≤ B * s := mul_le_mul (by linarith only [hB2, abs_nonneg ωHat])
                ((one_le_inv₀ hs₀).mpr (Real.sin_le_one θBase)) zero_le_one hB
          _ = s * B := mul_comm B s
        dsimp [W]; linarith only [hc0_bnd, hws]
      have h4 := abs_sum4_le
        (show |(s₀ / Real.sin θ - 1) * Real.cos θ * (ωHat + s * q 1) * q 3| ≤ r * B ^ 2 * W * μ by
          rw [abs_mul, abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul (mul_le_mul hs_ratio (Real.abs_cos_le_one _)
            (abs_nonneg _) (by positivity)) hW (abs_nonneg _) (by positivity)) hq3
            (abs_nonneg _) (by positivity)).trans_eq (by ring))
        (show |(Real.cos θ - c₀) * (ωHat + s * q 1) * q 3| ≤ B ^ 2 * W * μ by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul hcos_diff hW (abs_nonneg _) (by positivity)) hq3
            (abs_nonneg _) (by positivity)).trans_eq (by ring))
        (show |c₀ * ((ωHat + s * q 1) - ωHat * (1 - Real.cos τ)) * q 3| ≤ s * B ^ 2 * μ by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) hω_diff (abs_nonneg _) zero_le_one)
            hq3 (abs_nonneg _) (by positivity)).trans_eq (by ring))
        (show |c₀ * (ωHat * (1 - Real.cos τ)) * r₃| ≤ W * B * μ by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) hc0_W (abs_nonneg _) zero_le_one)
            hr3 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have h4' : |((s₀ / Real.sin θ - 1) * Real.cos θ * (ωHat + s * q 1) * q 3 +
            (Real.cos θ - c₀) * (ωHat + s * q 1) * q 3 +
            c₀ * ((ωHat + s * q 1) - ωHat * (1 - Real.cos τ)) * q 3 +
            c₀ * (ωHat * (1 - Real.cos τ)) * r₃)| ≤
          (r * B ^ 2 * W + B ^ 2 * W + s * B ^ 2 + W * B) * μ := h4.trans_eq (by ring)
      rw [abs_mul, show |(-2 : ℝ) * μ| = 2 * μ by
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hμ0]]
      exact (mul_le_mul_of_nonneg_left h4' (by positivity)).trans_eq (by ring)
    have ht4 : |(c₀ * (μ * q 2) * (1 / Real.sin θ - s) + rem / Real.sin θ) * q 3| ≤
        (r * s * B ^ 3 + (3 / 2 : ℝ) * r * B ^ 3) * μ ^ 2 := by
      have hA : |c₀ * (μ * q 2) * (1 / Real.sin θ - s)| ≤ r * s * B ^ 2 * μ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hμ0]
        exact (mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) (mul_le_mul_of_nonneg_left hq2
          hμ0.le) (by positivity) zero_le_one) hinv_sub (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have hBm : |rem / Real.sin θ| ≤ (3 / 2 : ℝ) * r * B ^ 2 * μ ^ 2 := by
        rw [abs_div, abs_of_pos hsin_θ_pos, div_eq_mul_inv]
        exact (mul_le_mul htay (inv_anti₀ hmSin_pos hsin_θ) (inv_nonneg.mpr hsin_θ_pos.le)
          (by positivity)).trans_eq (by ring)
      rw [abs_mul]
      exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hA hBm)) hq3 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hsum := abs_sum5_le ht1 ht2 ht3 ht4 (abs_cross_quad_le ωHat τ hs₀ hμ0 hq3 hr3 hr2)
    calc _ ≤ _ := hsum
      _ = (r * B * (7 * E + W) + (10 * E * (Rφ + B) + W) +
            2 * (r * B ^ 2 * W + B ^ 2 * W + s * B ^ 2 + W * B) +
            (r * s * B ^ 3 + (3 / 2 : ℝ) * r * B ^ 3) + s * (2 * |ωHat| * B + B ^ 2)) * μ ^ 2 := by
          ring
      _ ≤ generalResConst θBase ωHat EHat T * μ ^ 2 :=
          mul_le_mul_of_nonneg_right (by rw [generalResConst]; exact le_max_left _ _) (sq_nonneg μ)
  · have hsplit : exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q -
        generalForcing₂ ωHat EHat θBase φBase μ τ =
        μ * (sphericalRHS₂ EHat φ θ θ' - sphericalRHS₂ EHat φBase θBase 0) +
        μ * (Real.cos θ * Real.sin θ * (ωHat + s * q 1) ^ 2 -
          c₀ * s₀ * (ωHat * (1 - Real.cos τ)) ^ 2) +
        (rem * s) * q 1 + c₀ * s * μ * (-(ωHat * s₀ * (1 - Real.cos τ)) * r₁ + r₂ * q 1) := by
      have hs₀_ne : Real.sin θBase ≠ 0 := hs₀.ne'
      rw [exactChiXiForcing₂_def, generalForcing₂]
      dsimp only [θ, φ, θ', s, s₀, c₀, r₁, r₂, rem]
      simp only [inv_eq_one_div]; field_simp [hs₀_ne]; ring
    rw [hsplit]
    have ht1 : |μ * (sphericalRHS₂ EHat φ θ θ' - sphericalRHS₂ EHat φBase θBase 0)| ≤
        (20 * E * (Rφ + B) + B) * μ ^ 2 := by
      have h0 := abs_sphericalRHS₂_sub_le EHat φ θ θ' φBase θBase 0; rw [sub_zero] at h0
      have hθ'_abs : |θ'| ≤ B * μ := by
        dsimp [θ']; rw [abs_mul, abs_of_pos hμ0]
        exact (mul_le_mul_of_nonneg_left hq3 hμ0.le).trans_eq (by ring)
      have hdiff : |sphericalRHS₂ EHat φ θ θ' - sphericalRHS₂ EHat φBase θBase 0| ≤
          (20 * E * (Rφ + B) + B) * μ :=
        (h0.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hφ_sub hθ_sub) (by positivity))
          hθ'_abs)).trans_eq (by ring)
      rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left hdiff hμ0.le).trans_eq (by ring)
    have ht2 : |μ * (Real.cos θ * Real.sin θ * (ωHat + s * q 1) ^ 2 -
          c₀ * s₀ * (ωHat * (1 - Real.cos τ)) ^ 2)| ≤
        (2 * B * W ^ 2 + (W + 2 * |ωHat|) * s * B) * μ ^ 2 := by
      have hcs_diff : |Real.cos θ * Real.sin θ - c₀ * s₀| ≤ 2 * B * μ := by
        have hm := abs_mul_sub_mul_le (a := Real.cos θ) (b := Real.sin θ) (c := c₀) (d := s₀)
          (M := 1) (N := 1) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        rw [mul_one, one_mul] at hm; linarith only [hm, hcos_diff, hsin_diff]
      have hwsq_diff : |(ωHat + s * q 1) ^ 2 - (ωHat * (1 - Real.cos τ)) ^ 2| ≤
          (W + 2 * |ωHat|) * s * B * μ := by
        rw [sq_sub_sq, abs_mul]
        exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hW hc0_bnd)) hω_diff
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hbw : |(ωHat + s * q 1) ^ 2| ≤ W ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hW 2
      have hcs0 : |c₀ * s₀| ≤ 1 := by
        rw [show c₀ * s₀ = Real.sin θBase * Real.cos θBase by dsimp [s₀, c₀]; ring]
        exact abs_sin_mul_cos_le_one θBase
      have hm := abs_mul_sub_mul_le (a := Real.cos θ * Real.sin θ) (b := (ωHat + s * q 1) ^ 2)
        (c := c₀ * s₀) (d := (ωHat * (1 - Real.cos τ)) ^ 2) hbw hcs0
      rw [one_mul] at hm
      have hinner : |Real.cos θ * Real.sin θ * (ωHat + s * q 1) ^ 2 -
          c₀ * s₀ * (ωHat * (1 - Real.cos τ)) ^ 2| ≤
          (2 * B * W ^ 2 + (W + 2 * |ωHat|) * s * B) * μ :=
        (hm.trans (add_le_add (mul_le_mul_of_nonneg_right hcs_diff (sq_nonneg W))
          hwsq_diff)).trans_eq (by ring)
      rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left hinner hμ0.le).trans_eq (by ring)
    have ht3 : |(rem * s) * q 1| ≤ (3 / 2 : ℝ) * s * B ^ 3 * μ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right htay hs_pos.le) hq1 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hsum := abs_sum4_le ht1 ht2 ht3 (abs_cross_quad_le ωHat τ hs₀ hμ0 hq1 hr1 hr2)
    calc _ ≤ _ := hsum
      _ = ((20 * E * (Rφ + B) + B) + (2 * B * W ^ 2 + (W + 2 * |ωHat|) * s * B) +
            (3 / 2 : ℝ) * s * B ^ 3 + s * (2 * |ωHat| * B + B ^ 2)) * μ ^ 2 := by ring
      _ ≤ generalResConst θBase ωHat EHat T * μ ^ 2 :=
          mul_le_mul_of_nonneg_right (by rw [generalResConst]; exact le_max_right _ _) (sq_nonneg μ)

end GeneralErrorBounds

/-! ### 3. Short-Time General Theorems and  -/

section GeneralApproximation

private lemma general_gronwall_exists (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi) (φBase : ℝ) {μ T : ℝ}
    (hμ_pos : 0 < μ) (hμ_mu0 : μ ≤ generalMuZero θBase ωHat EHat T) (hT : 0 ≤ T)
    (hsmall : 4 * (generalResConst θBase ωHat EHat T * μ ^ 2) * T *
      Real.exp (4 * (generalLipConst θBase ωHat EHat T * μ) * T) < 1 / 2) :
    ∃ u : ℝ → Fin 4 → ℝ,
      u 0 = ![φBase, 0, θBase, 0] ∧
      ∀ τ ∈ Icc 0 T,
        u τ ∈ polesFreeStrip ∧
        HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
        ‖stateToChiXi θBase φBase ωHat μ τ (u τ) -
          generalQApprox ωHat EHat θBase φBase μ τ‖ ≤
          4 * (generalResConst θBase ωHat EHat T * μ ^ 2) * τ *
            Real.exp (4 * (generalLipConst θBase ωHat EHat T * μ) * τ) := by
  let dTilde := min θBase (Real.pi - θBase)
  have hs₀ : 0 < Real.sin θBase := Real.sin_pos_of_pos_of_lt_pi hθBase.1 hθBase.2
  have hd0 : 0 < dTilde := lt_min hθBase.1 (sub_pos.mpr hθBase.2)
  have hB : 0 ≤ generalQApproxBound ωHat EHat T := generalQApproxBound_nonneg ωHat EHat T
  have hLc : 0 ≤ generalLipConst θBase ωHat EHat T :=
    exactForcingLipCoef_nonneg hs₀ (mSin_pos hθBase) ωHat EHat (by linarith)
  have hCres : 0 ≤ generalResConst θBase ωHat EHat T := generalResConst_nonneg hθBase ωHat EHat T
  have hμ1 : μ ≤ 1 := by rw [generalMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_left _ _)
  have hμ_abs : |μ| ≤ 1 := by rwa [abs_of_pos hμ_pos]
  exact exists_sphericalVecField_gronwall_bound hθBase hμ_pos hT (by positivity) (by positivity)
    (by linarith : 0 < dTilde / 2) (generalQApprox_zero ωHat EHat θBase φBase μ)
    (continuous_generalQApprox ωHat EHat θBase φBase μ).continuousOn
    (continuous_generalForcing ωHat EHat θBase φBase μ).1.continuousOn
    (continuous_generalForcing ωHat EHat θBase φBase μ).2.continuousOn
    (fun τ _ ↦ (hasDerivAt_generalQApprox ωHat EHat θBase φBase μ τ).hasDerivWithinAt)
    (fun τ hτ ↦ norm_generalQApprox_le ωHat EHat θBase φBase hμ_abs hτ)
    (fun τ hτ q hq ↦ (general_strip_tube_aux ωHat EHat hθBase φBase hμ_pos hμ_mu0 hτ hq).1)
    (fun τ hτ q hq ↦ by
      have hst := general_strip_tube_aux ωHat EHat hθBase φBase hμ_pos hμ_mu0 hτ hq
      have hst0 := general_strip_tube_aux ωHat EHat hθBase φBase hμ_pos hμ_mu0 hτ
        (q := generalQApprox ωHat EHat θBase φBase μ τ) (by simp)
      exact abs_exactChiXiForcing_sub_le hs₀ (mSin_pos hθBase) hμ_pos hμ1 τ hst.2.2 hst0.2.2
        hst.2.1 hst0.2.1)
    (fun τ hτ ↦ general_for_res_le ωHat EHat hθBase φBase hμ_pos hμ_mu0 hτ) hsmall

private lemma general_coord_err_le (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi) (φBase : ℝ) {μ τ R : ℝ} (hμ : 0 < μ)
    {u : ℝ → Fin 4 → ℝ}
    (hq : ‖stateToChiXi θBase φBase ωHat μ τ (u τ) -
      generalQApprox ωHat EHat θBase φBase μ τ‖ ≤ R) :
    let s₀ := Real.sin θBase
    |u τ 0 - generalPhiApprox ωHat EHat θBase φBase μ τ| ≤ (μ / s₀) * R ∧
    |u τ 1 - generalPhiDerivApprox ωHat EHat θBase φBase μ τ| ≤ (μ / s₀) * R ∧
    |u τ 2 - generalThetaApprox ωHat EHat θBase φBase μ τ| ≤ μ * R ∧
    |u τ 3 - generalThetaDerivApprox ωHat EHat θBase φBase μ τ| ≤ μ * R := by
  have hs₀ : 0 < Real.sin θBase := Real.sin_pos_of_pos_of_lt_pi hθBase.1 hθBase.2
  have hchi := abs_chiXiToState_sub_le hs₀ φBase ωHat hμ τ
    (stateToChiXi θBase φBase ωHat μ τ (u τ)) (generalQApprox ωHat EHat θBase φBase μ τ)
  rw [chiXiToState_stateToChiXi hs₀.ne' φBase ωHat hμ.ne' τ (u τ)] at hchi
  have hc0 : chiXiToState θBase φBase ωHat μ τ (generalQApprox ωHat EHat θBase φBase μ τ) 0 =
      generalPhiApprox ωHat EHat θBase φBase μ τ := by
    rw [chiXiToState_def, generalPhiApprox_def]; rfl
  have hc1 : chiXiToState θBase φBase ωHat μ τ (generalQApprox ωHat EHat θBase φBase μ τ) 1 =
      generalPhiDerivApprox ωHat EHat θBase φBase μ τ := by
    rw [chiXiToState_def, generalPhiDerivApprox_def]; rfl
  have hc2 : chiXiToState θBase φBase ωHat μ τ (generalQApprox ωHat EHat θBase φBase μ τ) 2 =
      generalThetaApprox ωHat EHat θBase φBase μ τ := by
    rw [chiXiToState_def, generalThetaApprox_def]; rfl
  have hc3 : chiXiToState θBase φBase ωHat μ τ (generalQApprox ωHat EHat θBase φBase μ τ) 3 =
      generalThetaDerivApprox ωHat EHat θBase φBase μ τ := by
    rw [chiXiToState_def, generalThetaDerivApprox_def]; rfl
  rw [hc0, hc1, hc2, hc3] at hchi
  exact ⟨hchi.1.trans (mul_le_mul_of_nonneg_left hq (div_pos hμ hs₀).le),
    hchi.2.1.trans (mul_le_mul_of_nonneg_left hq (div_pos hμ hs₀).le),
    hchi.2.2.1.trans (mul_le_mul_of_nonneg_left hq hμ.le),
    hchi.2.2.2.trans (mul_le_mul_of_nonneg_left hq hμ.le)⟩

/-- Short-time `O(μ³)` general-colatitude accuracy on `[0, T]` for arbitrary `θBase ∈ Ioo 0 π`
and `φBase : ℝ`. -/
theorem approximation_general_short (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi) (φBase : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ μStar ∈ Ioc 0 (generalMuZero θBase ωHat EHat T), ∃ C ≥ 0,
      ∀ μ ∈ Ioc 0 μStar,
        ∃ u : ℝ → Fin 4 → ℝ,
          u 0 = ![φBase, 0, θBase, 0] ∧
          ∀ τ ∈ Icc 0 T,
            u τ ∈ polesFreeStrip ∧
            HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
            ‖stateToChiXi θBase φBase ωHat μ τ (u τ) -
              generalQApprox ωHat EHat θBase φBase μ τ‖ ≤ C * μ ^ 2 ∧
            |u τ 0 - generalPhiApprox ωHat EHat θBase φBase μ τ| ≤ C * μ ^ 3 ∧
            |u τ 2 - generalThetaApprox ωHat EHat θBase φBase μ τ| ≤ C * μ ^ 3 := by
  have hs₀ : 0 < Real.sin θBase := Real.sin_pos_of_pos_of_lt_pi hθBase.1 hθBase.2
  let Lc := generalLipConst θBase ωHat EHat T; let Cres := generalResConst θBase ωHat EHat T
  let Cq := 4 * Cres * T * Real.exp (4 * Lc * T); let C := Cq / Real.sin θBase
  have hB : 0 ≤ generalQApproxBound ωHat EHat T := generalQApproxBound_nonneg ωHat EHat T
  have hLc : 0 ≤ Lc := exactForcingLipCoef_nonneg hs₀ (mSin_pos hθBase) ωHat EHat (by linarith)
  have hCres : 0 ≤ Cres := generalResConst_nonneg hθBase ωHat EHat T
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let μ0 := generalMuZero θBase ωHat EHat T; let μStar := min μ0 (1 / (4 * (Cq + 1)))
  refine ⟨μStar, ⟨lt_min (generalMuZero_pos hθBase ωHat EHat T) (by positivity), min_le_left _ _⟩,
    C, hC, fun μ ⟨hμ_pos, hμ_le⟩ ↦ ?_⟩
  have hμ_mu0 := hμ_le.trans (min_le_left _ _)
  have hμ1 : μ ≤ 1 := by
    dsimp only [μ0] at hμ_mu0; rw [generalMuZero_def] at hμ_mu0
    exact hμ_mu0.trans (min_le_left _ _)
  have hsmall : 4 * (Cres * μ ^ 2) * T * Real.exp (4 * (Lc * μ) * T) < 1 / 2 := by
    have h4L : 4 * (Lc * μ) * T ≤ 4 * Lc * T := calc _ = (4 * Lc * T) * μ := by ring
      _ ≤ (4 * Lc * T) * 1 := mul_le_mul_of_nonneg_left hμ1 (by positivity)
      _ = 4 * Lc * T := mul_one _
    calc _ = (4 * Cres * T * Real.exp (4 * (Lc * μ) * T)) * μ ^ 2 := by ring
      _ ≤ (4 * Cres * T * Real.exp (4 * Lc * T)) * (1 * μ) := by
          gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hμ1 hμ_pos.le
      _ = Cq * μ := by dsimp [Cq]; ring
      _ ≤ Cq * (1 / (4 * (Cq + 1))) :=
          mul_le_mul_of_nonneg_left (hμ_le.trans (min_le_right _ _)) hCq
      _ < (Cq + 1) * (1 / (4 * (Cq + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 1 / 4 := by field_simp [show Cq + 1 ≠ 0 by linarith]
      _ < 1 / 2 := by norm_num
  obtain ⟨u, hu0, hu_prop⟩ := general_gronwall_exists ωHat EHat hθBase φBase hμ_pos hμ_mu0 hT hsmall
  refine ⟨u, hu0, fun τ hτ ↦ ?_⟩
  obtain ⟨hu_strip, hu_deriv, hq_err⟩ := hu_prop τ hτ
  have h4L : 4 * (Lc * μ) * τ ≤ 4 * Lc * T := by
    calc _ ≤ 4 * (Lc * μ) * T := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ ≤ 4 * (Lc * 1) * T := by gcongr
      _ = 4 * Lc * T := by ring
  have hq_Cq : ‖stateToChiXi θBase φBase ωHat μ τ (u τ) -
      generalQApprox ωHat EHat θBase φBase μ τ‖ ≤ Cq * μ ^ 2 :=
    (hq_err.trans (mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
      (Real.exp_le_exp.mpr h4L) (Real.exp_pos _).le (by positivity))).trans_eq (by dsimp [Cq]; ring)
  have hcoord := general_coord_err_le ωHat EHat hθBase φBase hμ_pos hq_Cq
  have hCq_le_C : Cq ≤ C := by
    dsimp [C]; rw [div_eq_mul_inv]
    exact le_mul_of_one_le_right hCq ((one_le_inv₀ hs₀).mpr (Real.sin_le_one θBase))
  exact ⟨hu_strip, hu_deriv, hq_Cq.trans (mul_le_mul_of_nonneg_right hCq_le_C (sq_nonneg μ)),
    hcoord.1.trans_eq (by dsimp [C]; ring),
    (hcoord.2.2.1.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hCq_le_C (pow_nonneg hμ_pos.le 3))⟩

private lemma sphericalMapDeriv_zero' (θ φ : ℝ) : sphericalMapDeriv θ 0 φ 0 = 0 :=
  (hasDerivAt_sphericalMap (hasDerivAt_const (0 : ℝ) θ) (hasDerivAt_const (0 : ℝ) φ)).unique
    (hasDerivAt_const (0 : ℝ) (sphericalMap 1 θ φ))

/-- Pushing `approximation_general_short` forward onto `[0, ηHat * ε² * T]` for any 6D iLLG
solution starting at `(rotC *ᵥ sphericalMap 1 θBase φBase, 0)` with `θBase ∈ Ioo 0 π`:
gives `O(μ³)` on `m` and `O(μ)` on `v`. -/
theorem approximation_general_illgSixD_short
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    {D : Fin 3 → ℝ} {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T)
    {θBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi) (φBase : ℝ) :
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    ∃ μStar ∈ Ioc 0 (generalMuZero θBase ωHat EHat T), ∃ C ≥ 0,
      ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε →
        muParam αHat ε ∈ Ioc 0 μStar →
        ∀ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          IsILLGSixDSol (fun _ ↦ ha) D α η z →
          z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θBase φBase)), 0) →
          let μ := muParam αHat ε
          let scale := ηHat * ε ^ 2
          ∀ t ∈ Icc 0 (scale * T),
            let z_ap := generalSixDApprox hHat D αHat ηHat ε θBase φBase t
            ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 ∧ ‖(z t).2 - z_ap.2‖ ≤ C * μ := by
  intro ωHat EHat
  have hs₀ : 0 < Real.sin θBase := Real.sin_pos_of_pos_of_lt_pi hθBase.1 hθBase.2
  let s := (Real.sin θBase)⁻¹; have hs_pos : 0 < s := inv_pos.mpr hs₀
  obtain ⟨μStar₀, ⟨hμStar₀_pos, hμStar₀_le⟩, Cq, hCq, happrox⟩ :=
    approximation_general_short ωHat EHat hθBase φBase hT
  let B := generalQApproxBound ωHat EHat T
  have hB : 0 ≤ B := generalQApproxBound_nonneg ωHat EHat T
  let Cm : ℝ := 2 * (1 + s) * Cq; let Cxr : ℝ := 2 * (1 + s) * (1 + |ωHat| + (1 + s) * (B + 1)) * Cq
  let Cv : ℝ := (αHat / ηHat) * Cxr; let C : ℝ := max Cm Cv
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let μStar : ℝ := min μStar₀ (1 / (Cq + 1))
  refine ⟨μStar,
    ⟨lt_min hμStar₀_pos (by positivity), (min_le_left _ _).trans hμStar₀_le⟩, C, hC, ?_⟩
  intro ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ z hz hz0 μ scale t ht z_ap
  have hμ_star0 := hμ_le.trans (min_le_left _ _)
  have hμ_mu0 : μ ≤ generalMuZero θBase ωHat EHat T := hμ_star0.trans hμStar₀_le
  have hμ1 : μ ≤ 1 := by rw [generalMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_left _ _)
  have hμ_abs : |μ| ≤ 1 := by rwa [abs_of_pos hμ_pos]
  have hR_le : Cq * μ ^ 2 ≤ 1 := by
    have hCq_μ : Cq * μ ≤ 1 := by
      calc _ ≤ Cq * (1 / (Cq + 1)) :=
            mul_le_mul_of_nonneg_left (hμ_le.trans (min_le_right _ _)) hCq
        _ ≤ (Cq + 1) * (1 / (Cq + 1)) := by gcongr; linarith
        _ = 1 := mul_one_div_cancel (show Cq + 1 ≠ 0 by linarith)
    exact (calc _ = (Cq * μ) * μ := by ring
      _ ≤ 1 * 1 := mul_le_mul hCq_μ hμ1 hμ_pos.le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨u, hu0, hu_prop⟩ := happrox μ ⟨hμ_pos, hμ_star0⟩
  have hz0_rot : z 0 =
      (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (u 0 2) (u 0 0))),
      scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
        WithLp.ofLp (sphericalMapDeriv (u 0 2) (u 0 3) (u 0 0) (u 0 1)))) := by
    rw [hz0, hu0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sphericalMapDeriv_zero']
    simp [Matrix.mulVec_zero, smul_zero]
  have hz_eq := sphericalVecField_eqOn_globalForward_illgSixD h1 h2 hαHat hηHat
    (fun τ hτ ↦ (hu_prop τ hτ).2.1.continuousAt.continuousWithinAt) (fun τ hτ ↦ (hu_prop τ hτ).1)
    (fun τ hτ ↦ (hu_prop τ (Ico_subset_Icc_self hτ)).2.1) hz hz0_rot
  have hscale_pos : 0 < scale := mul_pos hηHat (sq_pos_of_pos h1.1)
  let τ := scale⁻¹ * t
  have hτ_mem : τ ∈ Icc 0 T := ⟨mul_nonneg (inv_nonneg.mpr hscale_pos.le) ht.1, by
    calc _ ≤ scale⁻¹ * (scale * T) := mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hscale_pos.le)
      _ = T := by field_simp [hscale_pos.ne']⟩
  obtain ⟨_, _, hq_err, _, _⟩ := hu_prop τ hτ_mem
  have hcoord := general_coord_err_le ωHat EHat hθBase φBase hμ_pos hq_err
  let φ_ap := generalPhiApprox ωHat EHat θBase φBase μ τ
  let θ_ap := generalThetaApprox ωHat EHat θBase φBase μ τ
  let φ'_ap := generalPhiDerivApprox ωHat EHat θBase φBase μ τ
  let θ'_ap := generalThetaDerivApprox ωHat EHat θBase φBase μ τ
  have hz_t := hz_eq t ht
  have h0_ap : |u τ 0 - φ_ap| ≤ s * (Cq * μ ^ 3) := by
    simpa [s, φ_ap, div_eq_mul_inv] using hcoord.1.trans_eq (by ring)
  have h2_ap : |u τ 2 - θ_ap| ≤ Cq * μ ^ 3 := by simpa [θ_ap] using hcoord.2.2.1.trans_eq (by ring)
  have h1_ap : |u τ 1 - φ'_ap| ≤ s * (Cq * μ ^ 3) := by
    simpa [s, φ'_ap, div_eq_mul_inv] using hcoord.2.1.trans_eq (by ring)
  have h3_ap : |u τ 3 - θ'_ap| ≤ Cq * μ ^ 3 := by
    simpa [θ'_ap] using hcoord.2.2.2.trans_eq (by ring)
  have hm_rot : ‖sphericalMap 1 (u τ 2) (u τ 0) - sphericalMap 1 θ_ap φ_ap‖ ≤ Cm * μ ^ 3 :=
    (norm_sphericalMap_sub_le _ _ _ _).trans (by
      calc _ ≤ 2 * ((1 + s) * (Cq * μ ^ 3)) := by gcongr; linarith
        _ = Cm * μ ^ 3 := by dsimp [Cm]; ring)
  have hm_err : ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 := by
    have hm_diff : (z t).1 - z_ap.1 = WithLp.toLp 2 (rotC hHat *ᵥ
        WithLp.ofLp (sphericalMap 1 (u τ 2) (u τ 0) - sphericalMap 1 θ_ap φ_ap)) := by
      rw [hz_t]; dsimp only [z_ap]; rw [generalSixDApprox_def]; ext i
      simp only [PiLp.sub_apply, Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
    rw [hm_diff, norm_rotC_mulVec hh]
    exact hm_rot.trans (mul_le_mul_of_nonneg_right (le_max_left Cm Cv) (pow_nonneg hμ_pos.le 3))
  have hqap_norm := norm_generalQApprox_le ωHat EHat θBase φBase hμ_abs hτ_mem
  have hθ'_ap : |θ'_ap| ≤ μ * B := by
    dsimp [θ'_ap]; rw [generalThetaDerivApprox_def, abs_mul, abs_of_pos hμ_pos]
    exact mul_le_mul_of_nonneg_left ((abs_fin4_le_norm'' _ 3).trans hqap_norm) hμ_pos.le
  have hφ'_ap : |φ'_ap| ≤ μ * (|ωHat| + s * B) := by
    dsimp [φ'_ap]; rw [generalPhiDerivApprox_def, abs_mul, abs_of_pos hμ_pos]
    have := (abs_fin4_le_norm'' _ 1).trans hqap_norm
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hs_pos]; gcongr)) hμ_pos.le
  have hu3_bnd : |u τ 3| ≤ μ * (B + 1) := by
    have := abs_sub_abs_le_abs_sub (u τ 3) θ'_ap
    have := mul_le_mul_of_nonneg_left hR_le hμ_pos.le; linarith [hcoord.2.2.2]
  have hu1_bnd : |u τ 1| ≤ μ * (|ωHat| + s * (B + 1)) := by
    have := abs_sub_abs_le_abs_sub (u τ 1) φ'_ap
    have hle : (μ / Real.sin θBase) * (Cq * μ ^ 2) ≤ μ * s := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hR_le hs_pos.le).trans_eq
        (mul_one s)) hμ_pos.le
    linarith [hcoord.2.1]
  let x'_ex := sphericalMapDeriv (u τ 2) (u τ 3) (u τ 0) (u τ 1)
  let x'_ap := sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap
  have hv_rot : ‖x'_ex - x'_ap‖ ≤ Cxr * μ ^ 3 := by
    have hsum_u : |u τ 3| + |u τ 1| ≤ |ωHat| + (1 + s) * (B + 1) :=
      (by linarith : |u τ 3| + |u τ 1| ≤ μ * (|ωHat| + (1 + s) * (B + 1))).trans
        (mul_le_of_le_one_left (by positivity) hμ1)
    calc ‖x'_ex - x'_ap‖ ≤ 2 * (|u τ 3 - θ'_ap| + |u τ 1 - φ'_ap| +
            (|u τ 3| + |u τ 1|) * (|u τ 2 - θ_ap| + |u τ 0 - φ_ap|)) :=
          norm_sphericalMapDeriv_sub_le _ _ _ _ _ _ _ _
      _ ≤ 2 * ((1 + s) * (Cq * μ ^ 3) +
            (|ωHat| + (1 + s) * (B + 1)) * ((1 + s) * (Cq * μ ^ 3))) := by gcongr <;> linarith
      _ = Cxr * μ ^ 3 := by dsimp [Cxr]; ring
  have hv_err : ‖(z t).2 - z_ap.2‖ ≤ C * μ := by
    have hdiff_v : (z t).2 - z_ap.2 =
        scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x'_ex - x'_ap)) := by
      rw [hz_t]; dsimp only [z_ap]; rw [generalSixDApprox_def, ← smul_sub]; congr 1
      ext i; simp only [PiLp.sub_apply, Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
    have hscale_eq : scale = (ηHat / αHat) * μ ^ 2 := by
      dsimp only [scale, μ]; rw [muParam_sq hαHat.le]; field_simp [hαHat.ne']
    rw [hdiff_v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos),
      norm_rotC_mulVec hh]
    calc _ ≤ scale⁻¹ * (Cxr * μ ^ 3) := mul_le_mul_of_nonneg_left hv_rot (inv_pos.mpr hscale_pos).le
      _ = Cv * μ := by dsimp [Cv]; rw [hscale_eq]; field_simp [hαHat.ne', hηHat.ne', hμ_pos.ne']
      _ ≤ C * μ := mul_le_mul_of_nonneg_right (le_max_right Cm Cv) hμ_pos.le
  exact ⟨hm_err, hv_err⟩

/-- **Multiple-time-scale approximation** combining:
1. General initial-colatitude `θBase ∈ (0, π)` short-time (`[0, T]` / `[0, ηHat * ε² * T]`)
   pole-free strip confinement `θ ∈ [dTilde / 2, π - dTilde / 2]` for `0 < μ ≤ generalMuZero`,
   `O(μ³)` spherical accuracy, and `O(μ³)`/`O(μ)` 6D iLLG accuracy on `(m, v)`;
2. Equatorial (`θBase = π / 2`) long-time (`[0, T / μ]` / `[0, ηHat * ε² * T / μ]`) uniform
   pole-free strip confinement `θ ∈ [π / 4, 3π / 4]` for all `τ : ℝ` under `0 < μ ≤ repairedMuZero`,
   `O(μ²)` spherical/`m` accuracy, `O(μ²)` rescaled velocity accuracy, `O(1)` velocity accuracy,
   and `O(μ)` zero-field `freeEnergy` accuracy. -/
theorem lem_approximation
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    (D : Fin 3 → ℝ) {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T)
    (φBase : ℝ) :
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    (∀ θBase ∈ Ioo 0 Real.pi,
      let dTilde := min θBase (Real.pi - θBase)
      (∀ μ ∈ Ioc 0 (generalMuZero θBase ωHat EHat T), ∀ τ ∈ Icc 0 T,
        generalThetaApprox ωHat EHat θBase φBase μ τ ∈ Icc (dTilde / 2) (Real.pi - dTilde / 2)) ∧
      ∃ μStar ∈ Ioc 0 (generalMuZero θBase ωHat EHat T), ∃ C ≥ 0,
        (∀ μ ∈ Ioc 0 μStar,
          ∃ u : ℝ → Fin 4 → ℝ,
            u 0 = ![φBase, 0, θBase, 0] ∧
            ∀ τ ∈ Icc 0 T,
              u τ ∈ polesFreeStrip ∧
              HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
              ‖stateToChiXi θBase φBase ωHat μ τ (u τ) -
                generalQApprox ωHat EHat θBase φBase μ τ‖ ≤ C * μ ^ 2 ∧
              |u τ 0 - generalPhiApprox ωHat EHat θBase φBase μ τ| ≤ C * μ ^ 3 ∧
              |u τ 2 - generalThetaApprox ωHat EHat θBase φBase μ τ| ≤ C * μ ^ 3) ∧
        (∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
          IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε →
          muParam αHat ε ∈ Ioc 0 μStar →
          ∀ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
            IsILLGSixDSol (fun _ ↦ ha) D α η z →
            z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θBase φBase)), 0) →
            let μ := muParam αHat ε
            let scale := ηHat * ε ^ 2
            ∀ t ∈ Icc 0 (scale * T),
              let z_ap := generalSixDApprox hHat D αHat ηHat ε θBase φBase t
              ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 ∧ ‖(z t).2 - z_ap.2‖ ≤ C * μ)) ∧
    ((∀ μ ∈ Ioc 0 (repairedMuZero ωHat EHat), ∀ τ : ℝ,
        repairedThetaApprox ωHat EHat φBase μ τ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4)) ∧
      ∃ μStar ∈ Ioc 0 (repairedMuZero ωHat EHat), ∃ C ≥ 0,
        (∀ μ ∈ Ioc 0 μStar,
          ∃ u : ℝ → Fin 4 → ℝ,
            u 0 = ![φBase, 0, Real.pi / 2, 0] ∧
            ∀ τ ∈ Icc 0 (T / μ),
              u τ ∈ polesFreeStrip ∧
              HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
              ‖stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) -
                repairedQApprox ωHat EHat φBase μ τ‖ ≤ C * μ ∧
              |u τ 0 - repairedPhiApprox ωHat EHat φBase μ τ| ≤ C * μ ^ 2 ∧
              |u τ 2 - repairedThetaApprox ωHat EHat φBase μ τ| ≤ C * μ ^ 2) ∧
        (∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
          IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε →
          muParam αHat ε ∈ Ioc 0 μStar →
          ∀ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
            IsILLGSixDSol (fun _ ↦ ha) D α η z →
            z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) φBase)),
              0) →
            let μ := muParam αHat ε
            let scale := ηHat * ε ^ 2
            ∀ t ∈ Icc 0 (scale * (T / μ)),
              let z_ap := repairedSixDApprox hHat D αHat ηHat ε φBase t
              ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 2 ∧
              ‖scale • (z t).2 - scale • z_ap.2‖ ≤ C * μ ^ 2 ∧
              ‖(z t).2 - z_ap.2‖ ≤ C ∧
              |freeEnergy 0 D η (z t) - freeEnergy 0 D η z_ap| ≤ C * μ)) := by
  intro ωHat EHat
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have := rotOmega_pos hh; have := Real.sqrt_pos.mpr hαHat; positivity
  refine ⟨fun θBase hθBase ↦ ?_, ?_⟩
  · obtain ⟨μ1, ⟨hμ1_pos, hμ1_le⟩, C1, hC1, hsph⟩ :=
      approximation_general_short ωHat EHat hθBase φBase hT
    obtain ⟨μ2, ⟨hμ2_pos, hμ2_le⟩, C2, hC2, h6d⟩ :=
      approximation_general_illgSixD_short hh (D := D) hαHat hηHat hT hθBase φBase
    refine ⟨fun μ hμ τ hτ ↦ generalThetaApprox_mem_Icc ωHat EHat θBase φBase hμ.1 hμ.2 hτ,
      min μ1 μ2, ⟨lt_min hμ1_pos hμ2_pos, (min_le_left _ _).trans hμ1_le⟩, max C1 C2,
      le_trans hC1 (le_max_left _ _), fun μ ⟨hμ_pos, hμ_le⟩ ↦ ?_, ?_⟩
    · obtain ⟨u, hu0, hu⟩ := hsph μ ⟨hμ_pos, hμ_le.trans (min_le_left _ _)⟩
      exact ⟨u, hu0, fun τ hτ ↦ let ⟨h1, h2, h3, h4, h5⟩ := hu τ hτ; ⟨h1, h2,
        h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg μ)),
        h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hμ_pos.le 3)),
        h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hμ_pos.le 3))⟩⟩
    · dsimp only; intro ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ z hz hz0 t ht
      obtain ⟨hm, hv⟩ := h6d ha α η ε h1 h2 ⟨hμ_pos, hμ_le.trans (min_le_right _ _)⟩ z hz hz0 t ht
      exact ⟨hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hμ_pos.le 3)),
        hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ_pos.le)⟩
  · obtain ⟨μ1, ⟨hμ1_pos, hμ1_le⟩, C1, hC1, hsph⟩ := approximation_equat_long hω_pos EHat φBase hT
    obtain ⟨μ2, ⟨hμ2_pos, hμ2_le⟩, C2, hC2, h6d⟩ :=
      approximation_equat_illgSixD_long hh (D := D) hαHat hηHat hT φBase
    refine ⟨fun μ hμ τ ↦ repairedThetaApprox_mem_Icc hω_pos EHat φBase hμ.1 hμ.2 τ,
      min μ1 μ2, ⟨lt_min hμ1_pos hμ2_pos, (min_le_left _ _).trans hμ1_le⟩, max C1 C2,
      le_trans hC1 (le_max_left _ _), fun μ ⟨hμ_pos, hμ_le⟩ ↦ ?_, ?_⟩
    · obtain ⟨u, hu0, hu⟩ := hsph μ ⟨hμ_pos, hμ_le.trans (min_le_left _ _)⟩
      exact ⟨u, hu0, fun τ hτ ↦ let ⟨h1, h2, h3, h4, h5⟩ := hu τ hτ; ⟨h1, h2,
        h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ_pos.le),
        h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg μ)),
        h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg μ))⟩⟩
    · dsimp only; intro ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ z hz hz0 t ht
      let μ := muParam αHat ε
      obtain ⟨hm, hsc, hv, hfe⟩ :=
        h6d ha α η ε h1 h2 ⟨hμ_pos, hμ_le.trans (min_le_right _ _)⟩ z hz hz0 t ht
      exact ⟨hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg μ)),
        hsc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg μ)),
        hv.trans (le_max_right _ _),
        hfe.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ_pos.le)⟩

end GeneralApproximation

/-! ### 4. Section 5 Source Discrepancies Definitions and Counterexample Witnesses -/

section SectionFiveWitnesses

/-- Literal printed azimuthal approximation `\varphi^{[≤2]}(\tau)` from
(`main.tex:623–626`). -/
noncomputable def printedPhiApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  φBase + μ * ωHat * τ +
    μ * (ωHat⁻¹ * (EHat 0 2 * Real.sin (μ * ωHat * τ) - EHat 1 2 * Real.cos (μ * ωHat * τ) +
      EHat 1 2) - ωHat * Real.sin τ) +
    μ ^ 2 * (EHat 0 1 * (1 - Real.cos τ) - EHat 0 2 * Real.sin τ)

/-- Definitional unfolding of `Dynamics.InertialLLG.printedPhiApprox`. -/
lemma printedPhiApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    printedPhiApprox ωHat EHat φBase μ τ =
      φBase + μ * ωHat * τ +
        μ * (ωHat⁻¹ * (EHat 0 2 * Real.sin (μ * ωHat * τ) - EHat 1 2 * Real.cos (μ * ωHat * τ) +
          EHat 1 2) - ωHat * Real.sin τ) +
        μ ^ 2 * (EHat 0 1 * (1 - Real.cos τ) - EHat 0 2 * Real.sin τ) := rfl

/-- Literal printed colatitudinal approximation `\theta^{[≤2]}(\tau)` from
(`main.tex:627–629`). -/
noncomputable def printedThetaApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase μ τ : ℝ) : ℝ :=
  θBase +
    μ * (-(ωHat * (1 - Real.cos τ)) + (2 * ωHat)⁻¹ *
      ((EHat 1 1 - EHat 0 0) * Real.sin (μ * ωHat * τ) ^ 2 -
        EHat 0 1 * Real.sin (2 * (μ * ωHat * τ)))) +
    μ ^ 2 * ((EHat 1 2 - EHat 0 2) * (1 - Real.cos τ) - EHat 0 1 * Real.sin τ -
      EHat 1 2 * Real.sin (μ * ωHat * τ) * Real.cos τ)

/-- Definitional unfolding of `Dynamics.InertialLLG.printedThetaApprox`. -/
lemma printedThetaApprox_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (θBase μ τ : ℝ) :
    printedThetaApprox ωHat EHat θBase μ τ =
      θBase +
        μ * (-(ωHat * (1 - Real.cos τ)) + (2 * ωHat)⁻¹ *
          ((EHat 1 1 - EHat 0 0) * Real.sin (μ * ωHat * τ) ^ 2 -
            EHat 0 1 * Real.sin (2 * (μ * ωHat * τ)))) +
        μ ^ 2 * ((EHat 1 2 - EHat 0 2) * (1 - Real.cos τ) - EHat 0 1 * Real.sin τ -
          EHat 1 2 * Real.sin (μ * ωHat * τ) * Real.cos τ) := rfl

/-- Literal printed threshold `\mu_0` from  (`main.tex:634–636`), missing both
the factor `1 / 2` in `dTilde / 2` and the `min 1 ...` cap. -/
noncomputable def printedMuZero (θBase ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (2 * ωHat + |EHat 0 1| * (1 + 1 / (2 * ωHat)) + 2 * |EHat 0 2| + 3 * |EHat 1 2| +
    (|EHat 0 0| + |EHat 1 1|) / (2 * ωHat))⁻¹ * min θBase (Real.pi - θBase)

/-- Definitional unfolding of `Dynamics.InertialLLG.printedMuZero`. -/
lemma printedMuZero_def (θBase ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    printedMuZero θBase ωHat EHat =
      (2 * ωHat + |EHat 0 1| * (1 + 1 / (2 * ωHat)) + 2 * |EHat 0 2| + 3 * |EHat 1 2| +
        (|EHat 0 0| + |EHat 1 1|) / (2 * ωHat))⁻¹ * min θBase (Real.pi - θBase) := rfl

/-- **Erratum witness for  (`main.tex:634–636`)**:
1. At `θ₀ = π / 2, ωHat = 10, EHat = 0`, `μ := printedMuZero (π / 2) 10 0 = π / 40` satisfies
   `0 < μ < 1`, yet both `repairedThetaApprox 10 0 0 μ π` and `printedThetaApprox 10 0 (π / 2) μ π`
   equal `0 ∉ Icc (π / 4) (3 * π / 4)`.
2. At `θ₀ = π / 2, ωHat = 1 / 100`, and symmetric `EHat` with `EHat 0 2 = 1 / 10`,
   `1 < printedMuZero (π / 2) (1 / 100) EHat` and at `μ = 7 ∈ Ioc 0 (printedMuZero ...)`,
   `printedThetaApprox (1 / 100) EHat (π / 2) 7 π < 0`. -/
theorem erratum_lem_approximation_muzero_pole_witness :
    (let μ := printedMuZero (Real.pi / 2) 10 0
     0 < μ ∧ μ < 1 ∧
       repairedThetaApprox 10 0 0 μ Real.pi = 0 ∧
       repairedThetaApprox 10 0 0 μ Real.pi ∉ Icc (Real.pi / 4) (3 * Real.pi / 4) ∧
       printedThetaApprox 10 0 (Real.pi / 2) μ Real.pi = 0 ∧
       printedThetaApprox 10 0 (Real.pi / 2) μ Real.pi ∉ Icc (Real.pi / 4) (3 * Real.pi / 4)) ∧
    (let EHat : Matrix (Fin 3) (Fin 3) ℝ :=
       Matrix.of ![![0, 0, (1 / 10 : ℝ)], ![0, 0, 0], ![1 / 10, 0, 0]]
     let μ₀ := printedMuZero (Real.pi / 2) (1 / 100) EHat
     1 < μ₀ ∧ (7 : ℝ) ∈ Ioc 0 μ₀ ∧
       printedThetaApprox (1 / 100) EHat (Real.pi / 2) 7 Real.pi < 0) := by
  constructor
  · have hμ_eq : printedMuZero (Real.pi / 2) 10 0 = Real.pi / 40 := by
      rw [printedMuZero_def]; simp; ring
    have hrep : repairedThetaApprox 10 0 0 (printedMuZero (Real.pi / 2) 10 0) Real.pi = 0 := by
      rw [repairedThetaApprox_def, repairedChi_def, repairedSlowChi_def, slowForcing₁_def,
        slowForcing₂_def, hμ_eq]; simp [Real.cos_pi, Real.sin_pi]; ring
    have hpr :
        printedThetaApprox 10 0 (Real.pi / 2) (printedMuZero (Real.pi / 2) 10 0) Real.pi = 0 := by
      rw [printedThetaApprox_def, hμ_eq]; simp [Real.cos_pi, Real.sin_pi]; ring
    have hnot : (0 : ℝ) ∉ Icc (Real.pi / 4) (3 * Real.pi / 4) := fun h ↦ by
      linarith [h.1, Real.pi_pos]
    exact ⟨by rw [hμ_eq]; linarith [Real.pi_pos], by rw [hμ_eq]; linarith [Real.pi_lt_four],
      hrep, by rw [hrep]; exact hnot, hpr, by rw [hpr]; exact hnot⟩
  · let EHat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, (1 / 10 : ℝ)], ![0, 0, 0], ![1 / 10, 0, 0]]
    have hμ₀_eq : printedMuZero (Real.pi / 2) (1 / 100) EHat = 25 * Real.pi / 11 := by
      rw [printedMuZero_def, show min (Real.pi / 2) (Real.pi - Real.pi / 2) = Real.pi / 2 from
        min_eq_left (by linarith)]
      simp only [EHat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, abs_zero]; norm_num; ring
    have hneg : printedThetaApprox (1 / 100) EHat (Real.pi / 2) 7 Real.pi < 0 := by
      rw [printedThetaApprox_def]; simp only [EHat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Real.cos_pi, Real.sin_pi]; linarith [Real.pi_lt_four]
    exact ⟨by rw [hμ₀_eq]; linarith [Real.pi_gt_three],
      ⟨by norm_num, by rw [hμ₀_eq]; linarith [Real.pi_gt_d2]⟩, hneg⟩

/-- **Erratum witness for  (`main.tex:623–629`)**:
1. At `θ₀ = π / 6, φ₀ = 0, ωHat = 1, EHat = 0, τ = π`, `printedThetaApprox` fails to approximate
   the actual `sphericalVecField` solution even to `O(μ²)`.
2. Even in the equatorial case `θ₀ = π / 2, φ₀ = 0, ωHat = 1`, for symmetric `EHat` with
   `EHat 0 1 = 1` and `EHat 0 2 = 1`, `printedThetaApprox` fails to approximate the actual
   `sphericalVecField` solution to `O(μ³)` at `τ = π / 2`. -/
theorem erratum_lem_approximation_thphapp_witness :
    (¬ ∃ μStar > 0, ∃ C ≥ 0, ∀ μ ∈ Ioc 0 μStar, ∀ u : ℝ → Fin 4 → ℝ,
      u 0 = ![0, 0, Real.pi / 6, 0] →
      (∀ τ ∈ Icc 0 Real.pi, u τ ∈ polesFreeStrip ∧
        HasDerivAt u (sphericalVecField 1 0 μ (u τ)) τ) →
      |u Real.pi 2 - printedThetaApprox 1 0 (Real.pi / 6) μ Real.pi| ≤ C * μ ^ 2) ∧
    (let EHat : Matrix (Fin 3) (Fin 3) ℝ :=
       Matrix.of ![![0, 1, (1 : ℝ)], ![1, 0, 0], ![1, 0, 0]]
     ¬ ∃ μStar > 0, ∃ C ≥ 0, ∀ μ ∈ Ioc 0 μStar, ∀ u : ℝ → Fin 4 → ℝ,
       u 0 = ![0, 0, Real.pi / 2, 0] →
       (∀ τ ∈ Icc 0 (Real.pi / 2), u τ ∈ polesFreeStrip ∧
         HasDerivAt u (sphericalVecField 1 EHat μ (u τ)) τ) →
       |u (Real.pi / 2) 2 - printedThetaApprox 1 EHat (Real.pi / 2) μ (Real.pi / 2)| ≤
         C * μ ^ 3) := by
  constructor
  · rintro ⟨μStar, hμStar, C, hC, hbound⟩
    have hθ₀ : Real.pi / 6 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨μStar_g, ⟨hμStar_g, _⟩, Cg, hCg, happrox⟩ :=
      approximation_general_short 1 0 hθ₀ 0 Real.pi_pos.le
    let μ := min (min μStar μStar_g) (min 1 (1 / (2 * (C + Cg + 3 * Real.sqrt 3 / 2 + 1))))
    have hμ_pos : 0 < μ := lt_min (lt_min hμStar hμStar_g)
      (lt_min zero_lt_one (by have := Real.sqrt_nonneg 3; positivity))
    obtain ⟨u, hu0, hu_prop⟩ := happrox μ ⟨hμ_pos, (min_le_left _ _).trans (min_le_right _ _)⟩
    obtain ⟨_, _, _, _, hu_th⟩ := hu_prop Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    have hpr_bd := hbound μ ⟨hμ_pos, (min_le_left _ _).trans (min_le_left _ _)⟩ u hu0
      (fun τ hτ ↦ ⟨(hu_prop τ hτ).1, (hu_prop τ hτ).2.1⟩)
    have hsub : generalThetaApprox 1 0 (Real.pi / 6) 0 μ Real.pi -
        printedThetaApprox 1 0 (Real.pi / 6) μ Real.pi = μ + μ ^ 2 * (3 * Real.sqrt 3 / 2) := by
      rw [generalThetaApprox_def, generalQApprox_def, printedThetaApprox_def]
      simp [sphericalRHS₁_def, sphericalRHS₂_def, Real.sin_pi_div_six, Real.cos_pi_div_six,
        Real.cos_pi, Real.sin_pi]; ring
    have hdiff_ge : μ ≤ |generalThetaApprox 1 0 (Real.pi / 6) 0 μ Real.pi -
        printedThetaApprox 1 0 (Real.pi / 6) μ Real.pi| := by
      rw [hsub, abs_of_nonneg (by positivity)]
      linarith [show 0 ≤ μ ^ 2 * (3 * Real.sqrt 3 / 2) by positivity]
    have hμ1 : μ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have htri : |generalThetaApprox 1 0 (Real.pi / 6) 0 μ Real.pi -
        printedThetaApprox 1 0 (Real.pi / 6) μ Real.pi| ≤ (C + Cg) * μ ^ 2 := by
      have h1 : Cg * μ ^ 3 ≤ Cg * μ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hCg
      have h2 := abs_sub_le (generalThetaApprox 1 0 (Real.pi / 6) 0 μ Real.pi) (u Real.pi 2)
        (printedThetaApprox 1 0 (Real.pi / 6) μ Real.pi)
      rw [abs_sub_comm (generalThetaApprox 1 0 (Real.pi / 6) 0 μ Real.pi) (u Real.pi 2)] at h2
      linarith only [h1, h2, hu_th, hpr_bd]
    have hmul : (C + Cg) * μ < 1 / 2 := by
      have hne : C + Cg + 3 * Real.sqrt 3 / 2 + 1 ≠ 0 := by
        have := Real.sqrt_nonneg 3; positivity
      calc _ ≤ (C + Cg) * (1 / (2 * (C + Cg + 3 * Real.sqrt 3 / 2 + 1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ < (C + Cg + 3 * Real.sqrt 3 / 2 + 1) *
              (1 / (2 * (C + Cg + 3 * Real.sqrt 3 / 2 + 1))) :=
            mul_lt_mul_of_pos_right (by have := Real.sqrt_nonneg 3; linarith) (by positivity)
        _ = 1 / 2 := by field_simp [hne]
    have h2 : (C + Cg) * μ ^ 2 < (1 / 2 : ℝ) * μ := by
      nlinarith [mul_lt_mul_of_pos_right hmul hμ_pos]
    linarith only [hdiff_ge, htri, h2, hμ_pos]
  · dsimp only; rintro ⟨μStar, hμStar, C, hC, hbound⟩
    let EHat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, (1 : ℝ)], ![1, 0, 0], ![1, 0, 0]]
    obtain ⟨μStar_e, ⟨hμStar_e, _⟩, Ce, hCe, happrox⟩ :=
      approximation_equat_short zero_lt_one EHat 0 Real.pi_div_two_pos.le
    let μ := min (min μStar μStar_e) (1 / (C + Ce + 1))
    have hμ_pos : 0 < μ := lt_min (lt_min hμStar hμStar_e) (by positivity)
    obtain ⟨u, hu0, hu_prop⟩ := happrox μ ⟨hμ_pos, (min_le_left _ _).trans (min_le_right _ _)⟩
    obtain ⟨_, _, _, _, hu_th⟩ := hu_prop (Real.pi / 2) ⟨Real.pi_div_two_pos.le, le_rfl⟩
    have hpr_bd := hbound μ ⟨hμ_pos, (min_le_left _ _).trans (min_le_left _ _)⟩ u hu0
      (fun τ hτ ↦ ⟨(hu_prop τ hτ).1, (hu_prop τ hτ).2.1⟩)
    have hsub : repairedThetaApprox 1 EHat 0 μ (Real.pi / 2) -
        printedThetaApprox 1 EHat (Real.pi / 2) μ (Real.pi / 2) = 4 * μ ^ 2 := by
      rw [repairedThetaApprox_def, repairedChi_def, repairedSlowChi_def, slowForcing₁_def,
        slowForcing₂_def, printedThetaApprox_def]
      simp [EHat, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have htri : 4 * μ ^ 2 ≤ (C + Ce) * μ ^ 3 := by
      rw [← abs_of_nonneg (show 0 ≤ 4 * μ ^ 2 by positivity), ← hsub]
      have h2 := abs_sub_le (repairedThetaApprox 1 EHat 0 μ (Real.pi / 2))
        (u (Real.pi / 2) 2) (printedThetaApprox 1 EHat (Real.pi / 2) μ (Real.pi / 2))
      rw [abs_sub_comm (repairedThetaApprox 1 EHat 0 μ (Real.pi / 2)) (u (Real.pi / 2) 2)] at h2
      linarith only [h2, hu_th, hpr_bd]
    have hmul : (C + Ce) * μ < 1 := calc
      _ ≤ (C + Ce) * (1 / (C + Ce + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < (C + Ce + 1) * (1 / (C + Ce + 1)) :=
          mul_lt_mul_of_pos_right (by linarith only) (by positivity)
      _ = 1 := mul_one_div_cancel (show C + Ce + 1 ≠ 0 by linarith)
    nlinarith [mul_lt_mul_of_pos_right hmul (sq_pos_of_pos hμ_pos)]

/-- **Erratum witness for  (`main.tex:638`)**:
for any `ωHat > 0`, `EHat`, `φBase`, and `μ > 0`, `repairedPhiApprox` grows linearly in `τ` and
exits `[0, 2π]`, so `(repairedPhiApprox ... τ, repairedThetaApprox ... τ) ∉ polesLessSphere (π / 4)`
at some `τ > 0` (contradicting the claim that `(φ^{[≤2]}(τ), θ^{[≤2]}(τ)) ∈ S²_{dTilde / 2}`
for all `τ ∈ ℝ`). -/
theorem erratum_lem_approximation_phi_unbounded_witness {ωHat : ℝ} (hω : 0 < ωHat)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ τ > 0, (repairedPhiApprox ωHat EHat φBase μ τ,
      repairedThetaApprox ωHat EHat φBase μ τ) ∉ polesLessSphere (Real.pi / 4) := by
  let E := eBound EHat; let K := 4 * E * ωHat⁻¹ + ωHat + μ * (8 * E)
  have hE : 0 ≤ E := eBound_nonneg EHat; have hK : 0 ≤ K := by positivity
  let τ := (|φBase| + μ * K + 2 * Real.pi + 1) / (μ * ωHat)
  refine ⟨τ, div_pos (by positivity [Real.pi_pos]) (mul_pos hμ hω), fun hmem ↦ ?_⟩
  have hle_2pi := (mem_polesLessSphere_iff.mp hmem).1.2
  have hbnd : |EHat 0 0| ≤ E ∧ |EHat 0 1| ≤ E ∧ |EHat 0 2| ≤ E ∧
      |EHat 1 1| ≤ E ∧ |EHat 1 2| ≤ E := by
    rw [show E = eBound EHat from rfl, eBound_def]
    refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _), ?_, ?_⟩
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    · exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
  have hslow : |repairedSlowXi ωHat EHat φBase μ τ| ≤ 4 * E * ωHat⁻¹ := by
    rw [repairedSlowXi_def, abs_mul, abs_of_pos (inv_pos.mpr hω)]
    have h1 : |EHat 1 2 * (Real.cos (φBase + μ * ωHat * τ) - Real.cos φBase)| ≤ 2 * E := by
      rw [abs_mul]; exact (mul_le_mul hbnd.2.2.2.2 ((abs_sub _ _).trans (add_le_add
        (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))) (abs_nonneg _) hE).trans_eq (by ring)
    have h2 : |EHat 0 2 * (Real.sin (φBase + μ * ωHat * τ) - Real.sin φBase)| ≤ 2 * E := by
      rw [abs_mul]; exact (mul_le_mul hbnd.2.2.1 ((abs_sub _ _).trans (add_le_add
        (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))) (abs_nonneg _) hE).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2))
      (inv_pos.mpr hω).le).trans_eq (by ring)
  have hf10 : |slowForcing₁ EHat φBase| ≤ 3 * E := by
    rw [slowForcing₁_def]
    have hsub := abs_sub ((EHat 0 0 - EHat 1 1) * Real.cos φBase * Real.sin φBase)
      (EHat 0 1 * Real.cos (2 * φBase))
    rw [abs_mul, abs_mul, abs_mul] at hsub
    have ht1 : |EHat 0 0 - EHat 1 1| * |Real.cos φBase| * |Real.sin φBase| ≤ 2 * E :=
      (mul_le_mul (mul_le_mul (abs_sub _ _) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
        (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans
        (by linarith only [hbnd.1, hbnd.2.2.2.1])
    have ht2 : |EHat 0 1| * |Real.cos (2 * φBase)| ≤ E :=
      (mul_le_mul hbnd.2.1 (Real.abs_cos_le_one _) (abs_nonneg _) hE).trans_eq (mul_one E)
    linarith only [hsub, ht1, ht2]
  have hf20 : |slowForcing₂ EHat φBase| ≤ 2 * E := by
    rw [slowForcing₂_def]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hbnd.2.2.2.2 (Real.abs_sin_le_one _) (abs_nonneg _) hE)
      (mul_le_mul hbnd.2.2.1 (Real.abs_cos_le_one _) (abs_nonneg _) hE)).trans_eq (by ring)
  have hxi : |repairedXi ωHat EHat φBase μ τ| ≤ K := by
    rw [repairedXi_def]
    have hws : |ωHat * Real.sin τ| ≤ ωHat := by
      rw [abs_mul, abs_of_pos hω]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one τ) hω.le).trans_eq (mul_one ωHat)
    have hfast : |slowForcing₁ EHat φBase * (1 - Real.cos τ) +
        slowForcing₂ EHat φBase * Real.sin τ| ≤ 8 * E := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul hf10 (abs_one_sub_cos_le_two τ) (abs_nonneg _) (by positivity))
        (mul_le_mul hf20 (Real.abs_sin_le_one τ) (abs_nonneg _) (by positivity))).trans_eq (by ring)
    have ha1 := abs_add_le (repairedSlowXi ωHat EHat φBase μ τ - ωHat * Real.sin τ)
      (μ * (slowForcing₁ EHat φBase * (1 - Real.cos τ) + slowForcing₂ EHat φBase * Real.sin τ))
    have ha2 := abs_sub (repairedSlowXi ωHat EHat φBase μ τ) (ωHat * Real.sin τ)
    rw [abs_mul, abs_of_pos hμ] at ha1; have := mul_le_mul_of_nonneg_left hfast hμ.le
    dsimp [K]; linarith only [ha1, ha2, hslow, hws, this]
  have hxi_lb := (abs_le.mp hxi).1
  rw [repairedPhiApprox_def, show μ * ωHat * τ = |φBase| + μ * K + 2 * Real.pi + 1 by
    dsimp [τ]; field_simp [hμ.ne', hω.ne']] at hle_2pi
  have := neg_abs_le φBase; nlinarith

end SectionFiveWitnesses

end Dynamics.InertialLLG
