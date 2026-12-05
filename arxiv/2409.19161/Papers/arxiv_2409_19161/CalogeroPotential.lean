module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "Toda field theories and
   Calogero models associated to infinite Weyl groups", arXiv:2409.19161 (v1),
   https://arxiv.org/abs/2409.19161, DOI: https://doi.org/10.1088/1742-6596/2912/1/012021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CotangentSeriesExt
public import Papers.arxiv_2409_19161.CalogeroDiophantine
public import Papers.arxiv_2409_19161.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine `A₂^{(0)}` Calogero Potential, Erratum Counterexample, Weyl Symmetry, and `A₂` Limit

Formalization of the affine `A₂^{(0)}` Calogero potential evaluation from Section 4 of
Andreas Fring (2024), *Toda field theories and Calogero models associated to infinite Weyl groups*
(`arXiv:2409.19161v1`, Eqs. (537)–(584)), under standard Lean axioms.

## Main declarations

* `calogeroV2`, `summable_calogeroV2_even`, `summable_calogeroV2_odd`, `summable_calogeroV2`,
  `calogeroV2_eq`: exact evaluation of `V₂(q)` via parity splitting and
  `Real.tsum_one_div_add_mul_sq_eq`.
* `termV12`, ..., `termV235Minus`, `closedFormPotential9`: nine elementary trigonometric terms
  and closed-form potential Eq. (564).
* `termV12_sigma0`, ..., `closedFormPotential9_sigma0`, `closedFormPotential9_sigma1`,
  `closedFormPotential9_sigma2`, `closedFormPotential9_affineWeyl`: all swap relations in table
  (573)–(580) and invariance under the affine Weyl group.
* `repairedWeylOps`, `repairedPotential9`, `affineRootOrbitEquiv`,
  `affineRootTsum_eq_repairedPotential9`, `repairedPotential9_eq_closedForm`,
  `affineRootTsum_eq_closedForm`: repaired 9-orbit sum (`σ₀σ₂`, `σ₁σ₂`), bijection
  `Fin 9 × ℤ ≃ { x : ℤ × ℤ × ℤ // affineDiophantine x.1 x.2.1 x.2.2 }`, and Eq. (564).
* `literalWeylOps`, `literalPotential9`, `literalPotential9_eq`, `erratum_eq560_q0`,
  `erratum_eq560_fails`: literal Eq. (552)–(560) evaluation and Erratum 3 counterexample.
* `tendsto_closedFormPotential9_cocompact`, `tendsto_closedFormPotential9_atTop`,
  `tendsto_closedFormPotential9_atBot`, `a2CalogeroPotential_eq`: `q₅ → ±∞` limit Eq. (584).
-/

public section

namespace Papers.arxiv_2409_19161

/-! ### 1. Closed-Form Evaluation of `V₂(q)` and Trigonometric Term Definitions -/

/-- Infinite `σ_a`-orbit potential `V₂(q) = ∑' n : ℤ, g / (σ_a^n(α₂) · q)^2` (Eq. (537)). -/
noncomputable def calogeroV2 (g : ℝ) (q : Fin 7 → ℝ) : ℝ :=
  ∑' n : ℤ, g / (lorentzDot 3 2 (sigmaAffPow n (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2
@[simp] theorem calogeroV2_apply (g : ℝ) (q : Fin 7 → ℝ) : calogeroV2 g q =
    ∑' n : ℤ, g / (lorentzDot 3 2 (sigmaAffPow n (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2 :=
  by rw [calogeroV2]

/-- Elementary term `V₁₂(q) = 1 / sin²(π (q₁ - q₂) / (3 q₅))`. -/
noncomputable def termV12 (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 1)) ^ 2
/-- Elementary term `V₁₃(q) = 1 / sin²(π (q₁ - q₃) / (3 q₅))`. -/
noncomputable def termV13 (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 2)) ^ 2
/-- Elementary term `V₂₃(q) = 1 / sin²(π (q₂ - q₃) / (3 q₅))`. -/
noncomputable def termV23 (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 1 - q 2)) ^ 2
/-- Elementary term `V₁₂₅⁺(q) = 1 / sin²(π (q₁ - q₂ + q₅) / (3 q₅))`. -/
noncomputable def termV125Plus (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 1 + q 4)) ^ 2
/-- Elementary term `V₁₂₅⁻(q) = 1 / sin²(π (q₁ - q₂ - q₅) / (3 q₅))`. -/
noncomputable def termV125Minus (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 1 - q 4)) ^ 2
/-- Elementary term `V₁₃₅⁺(q) = 1 / sin²(π (q₁ - q₃ + q₅) / (3 q₅))`. -/
noncomputable def termV135Plus (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 2 + q 4)) ^ 2
/-- Elementary term `V₁₃₅⁻(q) = 1 / sin²(π (q₁ - q₃ - q₅) / (3 q₅))`. -/
noncomputable def termV135Minus (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 2 - q 4)) ^ 2
/-- Elementary term `V₂₃₅⁺(q) = 1 / sin²(π (q₂ - q₃ + q₅) / (3 q₅))`. -/
noncomputable def termV235Plus (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 1 - q 2 + q 4)) ^ 2
/-- Elementary term `V₂₃₅⁻(q) = 1 / sin²(π (q₂ - q₃ - q₅) / (3 q₅))`. -/
noncomputable def termV235Minus (q : Fin 7 → ℝ) : ℝ :=
  1 / Real.sin (Real.pi / (3 * q 4) * (q 1 - q 2 - q 4)) ^ 2

@[simp] theorem termV12_apply (q : Fin 7 → ℝ) :
    termV12 q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 1)) ^ 2 := by rw [termV12]
@[simp] theorem termV13_apply (q : Fin 7 → ℝ) :
    termV13 q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 2)) ^ 2 := by rw [termV13]
@[simp] theorem termV23_apply (q : Fin 7 → ℝ) :
    termV23 q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 1 - q 2)) ^ 2 := by rw [termV23]
@[simp] theorem termV125Plus_apply (q : Fin 7 → ℝ) :
    termV125Plus q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 1 + q 4)) ^ 2 := by
  rw [termV125Plus]
@[simp] theorem termV125Minus_apply (q : Fin 7 → ℝ) :
    termV125Minus q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 1 - q 4)) ^ 2 := by
  rw [termV125Minus]
@[simp] theorem termV135Plus_apply (q : Fin 7 → ℝ) :
    termV135Plus q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 2 + q 4)) ^ 2 := by
  rw [termV135Plus]
@[simp] theorem termV135Minus_apply (q : Fin 7 → ℝ) :
    termV135Minus q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 0 - q 2 - q 4)) ^ 2 := by
  rw [termV135Minus]
@[simp] theorem termV235Plus_apply (q : Fin 7 → ℝ) :
    termV235Plus q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 1 - q 2 + q 4)) ^ 2 := by
  rw [termV235Plus]
@[simp] theorem termV235Minus_apply (q : Fin 7 → ℝ) :
    termV235Minus q = 1 / Real.sin (Real.pi / (3 * q 4) * (q 1 - q 2 - q 4)) ^ 2 := by
  rw [termV235Minus]

/-- Explicit integrand form of `V₂(q)` matching Eq. (541). -/
theorem calogeroV2_integrand_eq (n : ℤ) (g : ℝ) (q : Fin 7 → ℝ) :
    g / (lorentzDot 3 2 (sigmaAffPow n (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2 =
      16 * g / (2 * ((-1 : ℝ) ^ n - 1) * q 0 - 2 * ((-1 : ℝ) ^ n + 1) * q 1 +
        (-6 * (n : ℝ) + (-1 : ℝ) ^ n - 1) * q 4 + 4 * q 2) ^ 2 := by
  rw [lorentzDot_sigmaAffPow_alpha2_sq, div_div_eq_mul_div, mul_comm g 16]

private lemma neg_one_zpow_two_mul (m : ℤ) : (-1 : ℝ) ^ (2 * m) = 1 := by
  rw [zpow_mul]; norm_num
private lemma neg_one_zpow_two_mul_add_one (m : ℤ) : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_one_zpow_two_mul]; ring
private lemma lorentzDot_sigmaAffPow_alpha2_even_sq (m : ℤ) (q : Fin 7 → ℝ) :
    (lorentzDot 3 2 (sigmaAffPow (2 * m) (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2 =
      ((q 1 - q 2) + (3 * q 4) * (m : ℝ)) ^ 2 := by
  rw [lorentzDot_sigmaAffPow_alpha2_sq, neg_one_zpow_two_mul]; push_cast; ring
private lemma lorentzDot_sigmaAffPow_alpha2_odd_sq (m : ℤ) (q : Fin 7 → ℝ) :
    (lorentzDot 3 2 (sigmaAffPow (2 * m + 1) (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2 =
      ((q 0 - q 2 + 2 * q 4) + (3 * q 4) * (m : ℝ)) ^ 2 := by
  rw [lorentzDot_sigmaAffPow_alpha2_sq, neg_one_zpow_two_mul_add_one]; push_cast; ring

private def intParityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun k := if Even k then Sum.inl (k / 2) else Sum.inr ((k - 1) / 2)
  left_inv := by
    rintro (m | m) <;> dsimp
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, by omega⟩ h)]; congr 1; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨m, by omega⟩))]
      congr 1; omega
  right_inv k := by
    dsimp; split_ifs with h
    · rcases h with ⟨t, ht⟩; dsimp; omega
    · rcases Int.not_even_iff_odd.mp h with ⟨t, ht⟩; dsimp; omega

/-- Summability of the even-index subseries of `V₂(q)` whenever `q₅ ≠ 0`. -/
theorem summable_calogeroV2_even (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    Summable fun m : ℤ ↦
      g / (lorentzDot 3 2 (sigmaAffPow (2 * m) (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2 := by
  refine ((Real.summable_one_div_add_mul_sq (q 1 - q 2) (b := 3 * q 4)
    (mul_ne_zero (by norm_num) hq5)).mul_left g).congr fun m ↦ ?_
  rw [lorentzDot_sigmaAffPow_alpha2_even_sq]; ring

/-- Summability of the odd-index subseries of `V₂(q)` whenever `q₅ ≠ 0`. -/
theorem summable_calogeroV2_odd (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    Summable fun m : ℤ ↦
      g / (lorentzDot 3 2
        (sigmaAffPow (2 * m + 1) (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2 := by
  refine ((Real.summable_one_div_add_mul_sq (q 0 - q 2 + 2 * q 4) (b := 3 * q 4)
    (mul_ne_zero (by norm_num) hq5)).mul_left g).congr fun m ↦ ?_
  rw [lorentzDot_sigmaAffPow_alpha2_odd_sq]; ring

private lemma intParityEquiv_inl (m : ℤ) : intParityEquiv (.inl m) = 2 * m := by
  rw [intParityEquiv]; rfl

private lemma intParityEquiv_inr (m : ℤ) : intParityEquiv (.inr m) = 2 * m + 1 := by
  rw [intParityEquiv]; rfl

/-- Unconditional summability of `V₂(q)` whenever `q₅ ≠ 0`. -/
theorem summable_calogeroV2 (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    Summable fun n : ℤ ↦
      g / (lorentzDot 3 2 (sigmaAffPow n (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2 := by
  rw [← Equiv.summable_iff intParityEquiv]
  exact Summable.sum _
    ((summable_calogeroV2_even g hq5).congr fun m ↦ by dsimp; rw [intParityEquiv_inl])
    ((summable_calogeroV2_odd g hq5).congr fun m ↦ by dsimp; rw [intParityEquiv_inr])

/-- Exact closed-form evaluation of `V₂(q)` (Eqs. (545)–(548)). -/
theorem calogeroV2_eq (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0)
    (h23 : (q 1 - q 2) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ))
    (h135 : (q 0 - q 2 - q 4) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ)) :
    calogeroV2 g q =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) * (g * termV23 q + g * termV135Minus q) := by
  have hb : 3 * q 4 ≠ 0 := mul_ne_zero (by norm_num) hq5
  have heven_nz : ∀ m : ℤ, (q 1 - q 2) + (3 * q 4) * (m : ℝ) ≠ 0 := fun m hm ↦
    h23 ⟨-m, by push_cast; field_simp [hb]; linarith⟩
  have hodd_nz : ∀ m : ℤ, (q 0 - q 2 + 2 * q 4) + (3 * q 4) * (m : ℝ) ≠ 0 := fun m hm ↦
    h135 ⟨-(m + 1), by push_cast; field_simp [hb]; linarith⟩
  have hev : Summable fun m : ℤ ↦ g * (1 / ((q 1 - q 2) + (3 * q 4) * (m : ℝ)) ^ 2) :=
    (Real.summable_one_div_add_mul_sq (q 1 - q 2) hb).mul_left g
  have hod : Summable fun m : ℤ ↦ g * (1 / ((q 0 - q 2 + 2 * q 4) + (3 * q 4) * (m : ℝ)) ^ 2) :=
    (Real.summable_one_div_add_mul_sq (q 0 - q 2 + 2 * q 4) hb).mul_left g
  have hcongr : (fun x : ℤ ⊕ ℤ ↦ g / (lorentzDot 3 2
      (sigmaAffPow (intParityEquiv x) (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2) =
      Sum.elim
        (fun m : ℤ ↦ g * (1 / ((q 1 - q 2) + (3 * q 4) * (m : ℝ)) ^ 2))
        (fun m : ℤ ↦ g * (1 / ((q 0 - q 2 + 2 * q 4) + (3 * q 4) * (m : ℝ)) ^ 2)) := by
    ext (m | m) <;> dsimp
    · rw [intParityEquiv_inl, lorentzDot_sigmaAffPow_alpha2_even_sq, mul_one_div]
    · rw [intParityEquiv_inr, lorentzDot_sigmaAffPow_alpha2_odd_sq, mul_one_div]
  have hsplit : calogeroV2 g q =
      (∑' m : ℤ, g * (1 / ((q 1 - q 2) + (3 * q 4) * (m : ℝ)) ^ 2)) +
      (∑' m : ℤ, g * (1 / ((q 0 - q 2 + 2 * q 4) + (3 * q 4) * (m : ℝ)) ^ 2)) := by
    rw [calogeroV2_apply, ← Equiv.tsum_eq intParityEquiv]
    change (∑' x : ℤ ⊕ ℤ, g / (lorentzDot 3 2
      (sigmaAffPow (intParityEquiv x) (extRoot a2RootDatum 2 (.finite 1))) q) ^ 2) = _
    rw [hcongr, Summable.tsum_sum hev hod]
    rfl
  rw [hsplit, tsum_mul_left, tsum_mul_left,
    Real.tsum_one_div_add_mul_sq_eq hb heven_nz, Real.tsum_one_div_add_mul_sq_eq hb hodd_nz,
    termV23_apply, termV135Minus_apply]
  have harg1 : Real.pi * (q 1 - q 2) / (3 * q 4) = Real.pi / (3 * q 4) * (q 1 - q 2) := by ring
  have harg2 : Real.pi * (q 0 - q 2 + 2 * q 4) / (3 * q 4) =
      Real.pi / (3 * q 4) * (q 0 - q 2 - q 4) + Real.pi := by field_simp [hb]; ring
  rw [harg1, harg2, Real.sin_add_pi, neg_sq]; ring

/-! ### 2. Weyl Reflection Coordinates, Potentials, and Non-Pole Hyperplane Locus -/

/-- Explicit coordinate formula for `σ₀` on `Fin 7 → ℝ`. -/
theorem extWeylRefl_zero_apply_vec (q : Fin 7 → ℝ) :
    extWeylRefl a2RootDatum 2 .affine q =
      ![q 2 - q 4, q 1, q 0 + q 4, q 3 + q 0 - q 2 + q 4, q 4, q 5, q 6] := by
  rw [extWeylRefl_apply, a22Root_affine, lorentzDot_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ext k; fin_cases k <;> (dsimp; ring)

/-- Explicit coordinate formula for `σ₁` on `Fin 7 → ℝ`. -/
theorem extWeylRefl_one_apply_vec (q : Fin 7 → ℝ) :
    extWeylRefl a2RootDatum 2 (.finite 0) q = ![q 1, q 0, q 2, q 3, q 4, q 5, q 6] := by
  rw [extWeylRefl_apply, a22Root_finite_zero, lorentzDot_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]
  ext k; fin_cases k <;> (dsimp; ring)

/-- Explicit coordinate formula for `σ₂` on `Fin 7 → ℝ`. -/
theorem extWeylRefl_two_apply_vec (q : Fin 7 → ℝ) :
    extWeylRefl a2RootDatum 2 (.finite 1) q = ![q 0, q 2, q 1, q 3, q 4, q 5, q 6] := by
  rw [extWeylRefl_apply, a22Root_finite_one, lorentzDot_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]
  ext k; fin_cases k <;> (dsimp; ring)

private lemma sigma0_q4 (q : Fin 7 → ℝ) : (extWeylRefl a2RootDatum 2 .affine q) 4 = q 4 := by
  rw [extWeylRefl_zero_apply_vec]; rfl
private lemma sigma1_q4 (q : Fin 7 → ℝ) :
    (extWeylRefl a2RootDatum 2 (.finite 0) q) 4 = q 4 := by
  rw [extWeylRefl_one_apply_vec]; rfl
private lemma sigma2_q4 (q : Fin 7 → ℝ) :
    (extWeylRefl a2RootDatum 2 (.finite 1) q) 4 = q 4 := by
  rw [extWeylRefl_two_apply_vec]; rfl

/-- The nine Weyl group operators appearing literally in Eq. (552)–(560). -/
noncomputable def literalWeylOps (i : Fin 9) : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
  let s₀ := extWeylRefl a2RootDatum 2 .affine
  let s₁ := extWeylRefl a2RootDatum 2 (.finite 0)
  let s₂ := extWeylRefl a2RootDatum 2 (.finite 1)
  ![LinearMap.id, s₀, s₁, s₁ ∘ₗ s₀, s₀ ∘ₗ s₁, s₀ ∘ₗ s₁ ∘ₗ s₀, s₂ ∘ₗ s₀, s₂ ∘ₗ s₁,
    s₂ ∘ₗ s₀ ∘ₗ s₂] i

/-- Definitional expansion of `literalWeylOps`. -/
theorem literalWeylOps_def (i : Fin 9) : literalWeylOps i =
    let s₀ := extWeylRefl a2RootDatum 2 .affine
    let s₁ := extWeylRefl a2RootDatum 2 (.finite 0)
    let s₂ := extWeylRefl a2RootDatum 2 (.finite 1)
    ![LinearMap.id, s₀, s₁, s₁ ∘ₗ s₀, s₀ ∘ₗ s₁, s₀ ∘ₗ s₁ ∘ₗ s₀, s₂ ∘ₗ s₀, s₂ ∘ₗ s₁,
      s₂ ∘ₗ s₀ ∘ₗ s₂] i := by
  rw [literalWeylOps]

/-- Literal 9-term sum from Eq. (552)–(560). -/
noncomputable def literalPotential9 (g : ℝ) (q : Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 9, calogeroV2 g (literalWeylOps i q)
@[simp] theorem literalPotential9_apply (g : ℝ) (q : Fin 7 → ℝ) :
    literalPotential9 g q = ∑ i : Fin 9, calogeroV2 g (literalWeylOps i q) := by
  rw [literalPotential9]

/-- The repaired nine Weyl group operators, replacing `σ₂σ₀` and `σ₂σ₁` with `σ₀σ₂` and
`σ₁σ₂`. -/
noncomputable def repairedWeylOps (i : Fin 9) : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
  let s₀ := extWeylRefl a2RootDatum 2 .affine
  let s₁ := extWeylRefl a2RootDatum 2 (.finite 0)
  let s₂ := extWeylRefl a2RootDatum 2 (.finite 1)
  ![LinearMap.id, s₀, s₁, s₁ ∘ₗ s₀, s₀ ∘ₗ s₁, s₀ ∘ₗ s₁ ∘ₗ s₀, s₀ ∘ₗ s₂, s₁ ∘ₗ s₂,
    s₂ ∘ₗ s₀ ∘ₗ s₂] i

/-- Definitional expansion of `repairedWeylOps`. -/
theorem repairedWeylOps_def (i : Fin 9) : repairedWeylOps i =
    let s₀ := extWeylRefl a2RootDatum 2 .affine
    let s₁ := extWeylRefl a2RootDatum 2 (.finite 0)
    let s₂ := extWeylRefl a2RootDatum 2 (.finite 1)
    ![LinearMap.id, s₀, s₁, s₁ ∘ₗ s₀, s₀ ∘ₗ s₁, s₀ ∘ₗ s₁ ∘ₗ s₀, s₀ ∘ₗ s₂, s₁ ∘ₗ s₂,
      s₂ ∘ₗ s₀ ∘ₗ s₂] i := by
  rw [repairedWeylOps]

/-- Inverse Weyl group words `(repairedWeylOps i)⁻¹` acting on root vectors. -/
noncomputable def repairedWeylOpsInv (i : Fin 9) : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
  let s₀ := extWeylRefl a2RootDatum 2 .affine
  let s₁ := extWeylRefl a2RootDatum 2 (.finite 0)
  let s₂ := extWeylRefl a2RootDatum 2 (.finite 1)
  ![LinearMap.id, s₀, s₁, s₀ ∘ₗ s₁, s₁ ∘ₗ s₀, s₀ ∘ₗ s₁ ∘ₗ s₀, s₂ ∘ₗ s₀, s₂ ∘ₗ s₁,
    s₂ ∘ₗ s₀ ∘ₗ s₂] i

/-- Definitional expansion of `repairedWeylOpsInv`. -/
theorem repairedWeylOpsInv_def (i : Fin 9) : repairedWeylOpsInv i =
    let s₀ := extWeylRefl a2RootDatum 2 .affine
    let s₁ := extWeylRefl a2RootDatum 2 (.finite 0)
    let s₂ := extWeylRefl a2RootDatum 2 (.finite 1)
    ![LinearMap.id, s₀, s₁, s₀ ∘ₗ s₁, s₁ ∘ₗ s₀, s₀ ∘ₗ s₁ ∘ₗ s₀, s₂ ∘ₗ s₀, s₂ ∘ₗ s₁,
      s₂ ∘ₗ s₀ ∘ₗ s₂] i := by
  rw [repairedWeylOpsInv]

private lemma literalWeylOps_vals (q : Fin 7 → ℝ) :
    literalWeylOps 0 q = q ∧
    literalWeylOps 1 q = extWeylRefl a2RootDatum 2 .affine q ∧
    literalWeylOps 2 q = extWeylRefl a2RootDatum 2 (.finite 0) q ∧
    literalWeylOps 3 q =
      extWeylRefl a2RootDatum 2 (.finite 0) (extWeylRefl a2RootDatum 2 .affine q) ∧
    literalWeylOps 4 q =
      extWeylRefl a2RootDatum 2 .affine (extWeylRefl a2RootDatum 2 (.finite 0) q) ∧
    literalWeylOps 5 q = extWeylRefl a2RootDatum 2 .affine
      (extWeylRefl a2RootDatum 2 (.finite 0) (extWeylRefl a2RootDatum 2 .affine q)) ∧
    literalWeylOps 6 q =
      extWeylRefl a2RootDatum 2 (.finite 1) (extWeylRefl a2RootDatum 2 .affine q) ∧
    literalWeylOps 7 q =
      extWeylRefl a2RootDatum 2 (.finite 1) (extWeylRefl a2RootDatum 2 (.finite 0) q) ∧
    literalWeylOps 8 q = extWeylRefl a2RootDatum 2 (.finite 1)
      (extWeylRefl a2RootDatum 2 .affine (extWeylRefl a2RootDatum 2 (.finite 1) q)) := by
  rw [literalWeylOps_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

private lemma repairedWeylOps_vals (q : Fin 7 → ℝ) :
    repairedWeylOps 0 q = q ∧
    repairedWeylOps 1 q = extWeylRefl a2RootDatum 2 .affine q ∧
    repairedWeylOps 2 q = extWeylRefl a2RootDatum 2 (.finite 0) q ∧
    repairedWeylOps 3 q =
      extWeylRefl a2RootDatum 2 (.finite 0) (extWeylRefl a2RootDatum 2 .affine q) ∧
    repairedWeylOps 4 q =
      extWeylRefl a2RootDatum 2 .affine (extWeylRefl a2RootDatum 2 (.finite 0) q) ∧
    repairedWeylOps 5 q = extWeylRefl a2RootDatum 2 .affine
      (extWeylRefl a2RootDatum 2 (.finite 0) (extWeylRefl a2RootDatum 2 .affine q)) ∧
    repairedWeylOps 6 q =
      extWeylRefl a2RootDatum 2 .affine (extWeylRefl a2RootDatum 2 (.finite 1) q) ∧
    repairedWeylOps 7 q =
      extWeylRefl a2RootDatum 2 (.finite 0) (extWeylRefl a2RootDatum 2 (.finite 1) q) ∧
    repairedWeylOps 8 q = extWeylRefl a2RootDatum 2 (.finite 1)
      (extWeylRefl a2RootDatum 2 .affine (extWeylRefl a2RootDatum 2 (.finite 1) q)) := by
  rw [repairedWeylOps_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

private lemma repairedWeylOpsInv_vals (q : Fin 7 → ℝ) :
    repairedWeylOpsInv 0 q = q ∧
    repairedWeylOpsInv 1 q = extWeylRefl a2RootDatum 2 .affine q ∧
    repairedWeylOpsInv 2 q = extWeylRefl a2RootDatum 2 (.finite 0) q ∧
    repairedWeylOpsInv 3 q =
      extWeylRefl a2RootDatum 2 .affine (extWeylRefl a2RootDatum 2 (.finite 0) q) ∧
    repairedWeylOpsInv 4 q =
      extWeylRefl a2RootDatum 2 (.finite 0) (extWeylRefl a2RootDatum 2 .affine q) ∧
    repairedWeylOpsInv 5 q = extWeylRefl a2RootDatum 2 .affine
      (extWeylRefl a2RootDatum 2 (.finite 0) (extWeylRefl a2RootDatum 2 .affine q)) ∧
    repairedWeylOpsInv 6 q =
      extWeylRefl a2RootDatum 2 (.finite 1) (extWeylRefl a2RootDatum 2 .affine q) ∧
    repairedWeylOpsInv 7 q =
      extWeylRefl a2RootDatum 2 (.finite 1) (extWeylRefl a2RootDatum 2 (.finite 0) q) ∧
    repairedWeylOpsInv 8 q = extWeylRefl a2RootDatum 2 (.finite 1)
      (extWeylRefl a2RootDatum 2 .affine (extWeylRefl a2RootDatum 2 (.finite 1) q)) := by
  rw [repairedWeylOpsInv_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Repaired 9-orbit sum yielding the full affine `A₂^{(0)}` Calogero potential. -/
noncomputable def repairedPotential9 (g : ℝ) (q : Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 9, calogeroV2 g (repairedWeylOps i q)
@[simp] theorem repairedPotential9_apply (g : ℝ) (q : Fin 7 → ℝ) :
    repairedPotential9 g q = ∑ i : Fin 9, calogeroV2 g (repairedWeylOps i q) := by
  rw [repairedPotential9]

/-- Closed-form potential Eq. (564). -/
noncomputable def closedFormPotential9 (g : ℝ) (q : Fin 7 → ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * g / (9 * q 4 ^ 2)) *
    (termV12 q + termV13 q + termV23 q + termV125Plus q + termV125Minus q +
      termV135Plus q + termV135Minus q + termV235Plus q + termV235Minus q)
@[simp] theorem closedFormPotential9_apply (g : ℝ) (q : Fin 7 → ℝ) :
    closedFormPotential9 g q = (2 * Real.pi ^ 2 * g / (9 * q 4 ^ 2)) *
      (termV12 q + termV13 q + termV23 q + termV125Plus q + termV125Minus q +
        termV135Plus q + termV135Minus q + termV235Plus q + termV235Minus q) := by
  rw [closedFormPotential9]

/-- Characterization of configurations avoiding all affine real-root hyperplanes `α · q = 0`
in terms of the nine trigonometric denominators. -/
theorem affineDiophantine_avoid_iff {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    (∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) q ≠ 0) ↔
      (q 0 - q 1) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 0 - q 2) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 1 - q 2) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 0 - q 1 + q 4) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 0 - q 1 - q 4) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 0 - q 2 + q 4) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 0 - q 2 - q 4) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 1 - q 2 + q 4) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      (q 1 - q 2 - q 4) / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have hb : 3 * q 4 ≠ 0 := mul_ne_zero (by norm_num) hq5
  constructor
  · intro hreg
    have wit : ∀ (d : ℝ) (l dm dn : ℤ),
        (dm = 1 ∧ dn = 0 ∨ dm = 0 ∧ dn = 1 ∨ dm = 1 ∧ dn = 1 ∨
          dm = -1 ∧ dn = 0 ∨ dm = 0 ∧ dn = -1 ∨ dm = -1 ∧ dn = -1) →
        (∀ k : ℤ, -(3 * (k : ℝ) + l) * q 4 + dm * (q 0 - q 1) + dn * (q 1 - q 2) =
          d - (k : ℝ) * (3 * q 4)) →
        d / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro d l dm dn hdm hdot ⟨k, hk⟩
      have hd : d = (k : ℝ) * (3 * q 4) := by field_simp [hb] at hk; linarith
      apply hreg (3 * k + l) (3 * k + l + dm) (3 * k + l + dn)
        (by rw [affineDiophantine_iff_cases]; omega)
      rw [lorentzDot_a22RootVec_zero_zero]; push_cast; linarith [hdot k]
    refine ⟨wit _ 0 1 0 (by omega) (fun _ ↦ by ring), wit _ 0 1 1 (by omega) (fun _ ↦ by ring),
      wit _ 0 0 1 (by omega) (fun _ ↦ by ring), wit _ (-1) 1 0 (by omega) (fun _ ↦ by ring),
      wit _ 1 1 0 (by omega) (fun _ ↦ by ring), wit _ (-1) 1 1 (by omega) (fun _ ↦ by ring),
      wit _ 1 1 1 (by omega) (fun _ ↦ by ring), wit _ (-1) 0 1 (by omega) (fun _ ↦ by ring),
      wit _ 1 0 1 (by omega) (fun _ ↦ by ring)⟩
  · rintro ⟨h12, h13, h23, h125p, h125m, h135p, h135m, h235p, h235m⟩ l m n haff hzero
    rw [lorentzDot_a22RootVec_zero_zero] at hzero
    rw [affineDiophantine_iff_cases] at haff
    set t : ℤ := l / 3
    have h0 : 0 ≤ l % 3 := Int.emod_nonneg l (by decide)
    have h3 : l % 3 < 3 := Int.emod_lt_of_pos l (by decide)
    have hit : ∀ d : ℝ, d / (3 * q 4) ∉ Set.range (Int.cast : ℤ → ℝ) →
        ∀ k : ℤ, d + (k : ℝ) * (3 * q 4) ≠ 0 := fun d hd k hdk ↦
      hd ⟨-k, by push_cast; field_simp [hb]; linarith⟩
    interval_cases hr : l % 3 <;>
      rcases haff with ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ <;>
      (rw [hm, hn, show l = 3 * t + l % 3 from (Int.mul_ediv_add_emod l 3).symm, hr] at hzero
       push_cast at hzero)
    · exact hit _ h12 (-t) (by push_cast; linarith)
    · exact hit _ h23 (-t) (by push_cast; linarith)
    · exact hit _ h13 (-t) (by push_cast; linarith)
    · exact hit _ h12 t (by linarith)
    · exact hit _ h23 t (by linarith)
    · exact hit _ h13 t (by linarith)
    · exact hit _ h125m (-t) (by push_cast; linarith)
    · exact hit _ h235m (-t) (by push_cast; linarith)
    · exact hit _ h135m (-t) (by push_cast; linarith)
    · exact hit _ h125p t (by linarith)
    · exact hit _ h235p t (by linarith)
    · exact hit _ h135p t (by linarith)
    · exact hit _ h125p (-(t + 1)) (by push_cast; linarith)
    · exact hit _ h235p (-(t + 1)) (by push_cast; linarith)
    · exact hit _ h135p (-(t + 1)) (by push_cast; linarith)
    · exact hit _ h125m (t + 1) (by push_cast; linarith)
    · exact hit _ h235m (t + 1) (by push_cast; linarith)
    · exact hit _ h135m (t + 1) (by push_cast; linarith)

private lemma lorentzDot_extWeylRefl_left (j : ExtRootIdx 2 2) (x y : Fin 7 → ℝ) :
    lorentzDot 3 2 x (extWeylRefl a2RootDatum 2 j y) =
      lorentzDot 3 2 (extWeylRefl a2RootDatum 2 j x) y := by
  calc lorentzDot 3 2 x (extWeylRefl a2RootDatum 2 j y)
      = lorentzDot 3 2 (extWeylRefl a2RootDatum 2 j x)
          (extWeylRefl a2RootDatum 2 j (extWeylRefl a2RootDatum 2 j y)) :=
        (lorentzDot_extWeylRefl_extWeylRefl a2RootDatum 2 j _ _).symm
    _ = lorentzDot 3 2 (extWeylRefl a2RootDatum 2 j x) y := by rw [extWeylRefl_involutive]

private lemma avoid_sigma0 {q : Fin 7 → ℝ}
    (hreg : ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) q ≠ 0) :
    ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) (extWeylRefl a2RootDatum 2 .affine q) ≠ 0 := by
  intro l m n haff; rw [lorentzDot_extWeylRefl_left, extWeylRefl_zero_a22RootVec]
  exact hreg _ m n ((a22Diophantine_zero_zero_iff _ _ _).mp
    ((a22Diophantine_refl_zero 0 0 l m n).mpr ((a22Diophantine_zero_zero_iff _ _ _).mpr haff)))

private lemma avoid_sigma1 {q : Fin 7 → ℝ}
    (hreg : ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) q ≠ 0) :
    ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n)
        (extWeylRefl a2RootDatum 2 (.finite 0) q) ≠ 0 := by
  intro l m n haff; rw [lorentzDot_extWeylRefl_left, extWeylRefl_one_a22RootVec]
  exact hreg l _ n ((a22Diophantine_zero_zero_iff _ _ _).mp
    ((a22Diophantine_refl_one 0 0 l m n).mpr ((a22Diophantine_zero_zero_iff _ _ _).mpr haff)))

private lemma avoid_sigma2 {q : Fin 7 → ℝ}
    (hreg : ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) q ≠ 0) :
    ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n)
        (extWeylRefl a2RootDatum 2 (.finite 1) q) ≠ 0 := by
  intro l m n haff; rw [lorentzDot_extWeylRefl_left, extWeylRefl_two_a22RootVec]
  exact hreg l m _ ((a22Diophantine_zero_zero_iff _ _ _).mp
    ((a22Diophantine_refl_two 0 0 l m n).mpr ((a22Diophantine_zero_zero_iff _ _ _).mpr haff)))

/-! ### 3. Affine Weyl Invariance Table Eqs. (573)–(580) -/

private lemma sin_sq_neg_eq {a b : ℝ} (h : a = -b) :
    1 / Real.sin a ^ 2 = 1 / Real.sin b ^ 2 := by rw [h, Real.sin_neg, neg_sq]

private lemma sin_sq_shift_neg_pi (d q5 x : ℝ) (hx : x = -d - 3 * q5) :
    1 / Real.sin (Real.pi / (3 * q5) * x) ^ 2 = 1 / Real.sin (Real.pi / (3 * q5) * d) ^ 2 := by
  subst hx; by_cases hq5 : q5 = 0
  · simp [hq5]
  · have hb : 3 * q5 ≠ 0 := mul_ne_zero (by norm_num) hq5
    rw [show Real.pi / (3 * q5) * (-d - 3 * q5) = -(Real.pi / (3 * q5) * d) - Real.pi by
      field_simp [hb], Real.sin_sub_pi, Real.sin_neg, neg_neg]

/-- Table (574): `σ₀` maps `V₁₂` to `V₂₃₅⁺`. -/
theorem termV12_sigma0 (q : Fin 7 → ℝ) :
    termV12 (extWeylRefl a2RootDatum 2 .affine q) = termV235Plus q := by
  rw [termV12_apply, termV235Plus_apply, extWeylRefl_zero_apply_vec]
  exact sin_sq_neg_eq (by dsimp; ring)
/-- Table (574): `σ₀` maps `V₂₃₅⁺` to `V₁₂`. -/
theorem termV235Plus_sigma0 (q : Fin 7 → ℝ) :
    termV235Plus (extWeylRefl a2RootDatum 2 .affine q) = termV12 q := by
  rw [← termV12_sigma0 _, extWeylRefl_involutive]
/-- Table (574): `σ₀` maps `V₁₃` to `V₁₃₅⁻`. -/
theorem termV13_sigma0 (q : Fin 7 → ℝ) :
    termV13 (extWeylRefl a2RootDatum 2 .affine q) = termV135Minus q := by
  rw [termV13_apply, termV135Minus_apply, extWeylRefl_zero_apply_vec]
  exact sin_sq_shift_neg_pi (q 0 - q 2 - q 4) (q 4) _ (by dsimp; ring)
/-- Table (574): `σ₀` maps `V₁₃₅⁻` to `V₁₃`. -/
theorem termV135Minus_sigma0 (q : Fin 7 → ℝ) :
    termV135Minus (extWeylRefl a2RootDatum 2 .affine q) = termV13 q := by
  rw [← termV13_sigma0 _, extWeylRefl_involutive]
/-- Table (574): `σ₀` maps `V₂₃` to `V₁₂₅⁺`. -/
theorem termV23_sigma0 (q : Fin 7 → ℝ) :
    termV23 (extWeylRefl a2RootDatum 2 .affine q) = termV125Plus q := by
  rw [termV23_apply, termV125Plus_apply, extWeylRefl_zero_apply_vec]
  exact sin_sq_neg_eq (by dsimp; ring)
/-- Table (574): `σ₀` maps `V₁₂₅⁺` to `V₂₃`. -/
theorem termV125Plus_sigma0 (q : Fin 7 → ℝ) :
    termV125Plus (extWeylRefl a2RootDatum 2 .affine q) = termV23 q := by
  rw [← termV23_sigma0 _, extWeylRefl_involutive]
/-- Table (574): `σ₀` maps `V₁₂₅⁻` to `V₂₃₅⁻`. -/
theorem termV125Minus_sigma0 (q : Fin 7 → ℝ) :
    termV125Minus (extWeylRefl a2RootDatum 2 .affine q) = termV235Minus q := by
  rw [termV125Minus_apply, termV235Minus_apply, extWeylRefl_zero_apply_vec]
  exact sin_sq_shift_neg_pi (q 1 - q 2 - q 4) (q 4) _ (by dsimp; ring)
/-- Table (574): `σ₀` maps `V₂₃₅⁻` to `V₁₂₅⁻`. -/
theorem termV235Minus_sigma0 (q : Fin 7 → ℝ) :
    termV235Minus (extWeylRefl a2RootDatum 2 .affine q) = termV125Minus q := by
  rw [← termV125Minus_sigma0 _, extWeylRefl_involutive]
/-- Table (575): `σ₀` fixes `V₁₃₅⁺`. -/
theorem termV135Plus_sigma0 (q : Fin 7 → ℝ) :
    termV135Plus (extWeylRefl a2RootDatum 2 .affine q) = termV135Plus q := by
  rw [termV135Plus_apply, termV135Plus_apply, extWeylRefl_zero_apply_vec]
  exact sin_sq_neg_eq (by dsimp; ring)

/-- Table (576): `σ₁` maps `V₁₃` to `V₂₃`. -/
theorem termV13_sigma1 (q : Fin 7 → ℝ) :
    termV13 (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV23 q := by
  rw [termV13_apply, termV23_apply, extWeylRefl_one_apply_vec]; rfl
/-- Table (576): `σ₁` maps `V₂₃` to `V₁₃`. -/
theorem termV23_sigma1 (q : Fin 7 → ℝ) :
    termV23 (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV13 q := by
  rw [termV23_apply, termV13_apply, extWeylRefl_one_apply_vec]; rfl
/-- Table (576): `σ₁` maps `V₁₂₅⁺` to `V₁₂₅⁻`. -/
theorem termV125Plus_sigma1 (q : Fin 7 → ℝ) :
    termV125Plus (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV125Minus q := by
  rw [termV125Plus_apply, termV125Minus_apply, extWeylRefl_one_apply_vec]
  exact sin_sq_neg_eq (by dsimp; ring)
/-- Table (576): `σ₁` maps `V₁₂₅⁻` to `V₁₂₅⁺`. -/
theorem termV125Minus_sigma1 (q : Fin 7 → ℝ) :
    termV125Minus (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV125Plus q := by
  rw [← termV125Plus_sigma1 _, extWeylRefl_involutive]
/-- Table (576): `σ₁` maps `V₁₃₅⁻` to `V₂₃₅⁻`. -/
theorem termV135Minus_sigma1 (q : Fin 7 → ℝ) :
    termV135Minus (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV235Minus q := by
  rw [termV135Minus_apply, termV235Minus_apply, extWeylRefl_one_apply_vec]; rfl
/-- Table (576): `σ₁` maps `V₂₃₅⁻` to `V₁₃₅⁻`. -/
theorem termV235Minus_sigma1 (q : Fin 7 → ℝ) :
    termV235Minus (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV135Minus q := by
  rw [termV235Minus_apply, termV135Minus_apply, extWeylRefl_one_apply_vec]; rfl
/-- Table (576): `σ₁` maps `V₁₃₅⁺` to `V₂₃₅⁺`. -/
theorem termV135Plus_sigma1 (q : Fin 7 → ℝ) :
    termV135Plus (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV235Plus q := by
  rw [termV135Plus_apply, termV235Plus_apply, extWeylRefl_one_apply_vec]; rfl
/-- Table (576): `σ₁` maps `V₂₃₅⁺` to `V₁₃₅⁺`. -/
theorem termV235Plus_sigma1 (q : Fin 7 → ℝ) :
    termV235Plus (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV135Plus q := by
  rw [termV235Plus_apply, termV135Plus_apply, extWeylRefl_one_apply_vec]; rfl
/-- Table (577): `σ₁` fixes `V₁₂`. -/
theorem termV12_sigma1 (q : Fin 7 → ℝ) :
    termV12 (extWeylRefl a2RootDatum 2 (.finite 0) q) = termV12 q := by
  rw [termV12_apply, termV12_apply, extWeylRefl_one_apply_vec]
  exact sin_sq_neg_eq (by dsimp; ring)

/-- Table (578): `σ₂` maps `V₁₂` to `V₁₃`. -/
theorem termV12_sigma2 (q : Fin 7 → ℝ) :
    termV12 (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV13 q := by
  rw [termV12_apply, termV13_apply, extWeylRefl_two_apply_vec]; rfl
/-- Table (578): `σ₂` maps `V₁₃` to `V₁₂`. -/
theorem termV13_sigma2 (q : Fin 7 → ℝ) :
    termV13 (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV12 q := by
  rw [termV13_apply, termV12_apply, extWeylRefl_two_apply_vec]; rfl
/-- Table (578): `σ₂` maps `V₁₂₅⁺` to `V₁₃₅⁺`. -/
theorem termV125Plus_sigma2 (q : Fin 7 → ℝ) :
    termV125Plus (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV135Plus q := by
  rw [termV125Plus_apply, termV135Plus_apply, extWeylRefl_two_apply_vec]; rfl
/-- Table (578): `σ₂` maps `V₁₃₅⁺` to `V₁₂₅⁺`. -/
theorem termV135Plus_sigma2 (q : Fin 7 → ℝ) :
    termV135Plus (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV125Plus q := by
  rw [termV135Plus_apply, termV125Plus_apply, extWeylRefl_two_apply_vec]; rfl
/-- Table (578): `σ₂` maps `V₂₃₅⁺` to `V₂₃₅⁻`. -/
theorem termV235Plus_sigma2 (q : Fin 7 → ℝ) :
    termV235Plus (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV235Minus q := by
  rw [termV235Plus_apply, termV235Minus_apply, extWeylRefl_two_apply_vec]
  exact sin_sq_neg_eq (by dsimp; ring)
/-- Table (578): `σ₂` maps `V₂₃₅⁻` to `V₂₃₅⁺`. -/
theorem termV235Minus_sigma2 (q : Fin 7 → ℝ) :
    termV235Minus (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV235Plus q := by
  rw [← termV235Plus_sigma2 _, extWeylRefl_involutive]
/-- Table (578): `σ₂` maps `V₁₂₅⁻` to `V₁₃₅⁻`. -/
theorem termV125Minus_sigma2 (q : Fin 7 → ℝ) :
    termV125Minus (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV135Minus q := by
  rw [termV125Minus_apply, termV135Minus_apply, extWeylRefl_two_apply_vec]; rfl
/-- Table (578): `σ₂` maps `V₁₃₅⁻` to `V₁₂₅⁻`. -/
theorem termV135Minus_sigma2 (q : Fin 7 → ℝ) :
    termV135Minus (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV125Minus q := by
  rw [termV135Minus_apply, termV125Minus_apply, extWeylRefl_two_apply_vec]; rfl
/-- Table (579): `σ₂` fixes `V₂₃`. -/
theorem termV23_sigma2 (q : Fin 7 → ℝ) :
    termV23 (extWeylRefl a2RootDatum 2 (.finite 1) q) = termV23 q := by
  rw [termV23_apply, termV23_apply, extWeylRefl_two_apply_vec]
  exact sin_sq_neg_eq (by dsimp; ring)

/-- Invariance of `closedFormPotential9` under `σ₀`. -/
theorem closedFormPotential9_sigma0 (g : ℝ) (q : Fin 7 → ℝ) :
    closedFormPotential9 g (extWeylRefl a2RootDatum 2 .affine q) =
      closedFormPotential9 g q := by
  rw [closedFormPotential9_apply, closedFormPotential9_apply, sigma0_q4, termV12_sigma0,
    termV13_sigma0, termV23_sigma0, termV125Plus_sigma0, termV125Minus_sigma0, termV135Plus_sigma0,
    termV135Minus_sigma0, termV235Plus_sigma0, termV235Minus_sigma0]; ring

/-- Invariance of `closedFormPotential9` under `σ₁`. -/
theorem closedFormPotential9_sigma1 (g : ℝ) (q : Fin 7 → ℝ) :
    closedFormPotential9 g (extWeylRefl a2RootDatum 2 (.finite 0) q) =
      closedFormPotential9 g q := by
  rw [closedFormPotential9_apply, closedFormPotential9_apply, sigma1_q4, termV12_sigma1,
    termV13_sigma1, termV23_sigma1, termV125Plus_sigma1, termV125Minus_sigma1, termV135Plus_sigma1,
    termV135Minus_sigma1, termV235Plus_sigma1, termV235Minus_sigma1]; ring

/-- Invariance of `closedFormPotential9` under `σ₂`. -/
theorem closedFormPotential9_sigma2 (g : ℝ) (q : Fin 7 → ℝ) :
    closedFormPotential9 g (extWeylRefl a2RootDatum 2 (.finite 1) q) =
      closedFormPotential9 g q := by
  rw [closedFormPotential9_apply, closedFormPotential9_apply, sigma2_q4, termV12_sigma2,
    termV13_sigma2, termV23_sigma2, termV125Plus_sigma2, termV125Minus_sigma2, termV135Plus_sigma2,
    termV135Minus_sigma2, termV235Plus_sigma2, termV235Minus_sigma2]; ring

/-- Overall invariance of `closedFormPotential9` under any word in the affine Weyl group
generated by `{σ₀, σ₁, σ₂}`. -/
theorem closedFormPotential9_affineWeyl (g : ℝ) (order : List (ExtRootIdx 2 2))
    (haff : ∀ i ∈ order, i = .affine ∨ i = .finite 0 ∨ i = .finite 1) (q : Fin 7 → ℝ) :
    closedFormPotential9 g (coxeterWord a2RootDatum 2 order q) = closedFormPotential9 g q := by
  induction order with
  | nil => simp
  | cons i rest ih =>
    rw [coxeterWord_cons]
    have hrest : ∀ j ∈ rest, j = .affine ∨ j = .finite 0 ∨ j = .finite 1 :=
      fun j hj ↦ haff j (List.mem_cons_of_mem i hj)
    rcases haff i List.mem_cons_self with rfl | rfl | rfl
    · rw [closedFormPotential9_sigma0, ih hrest]
    · rw [closedFormPotential9_sigma1, ih hrest]
    · rw [closedFormPotential9_sigma2, ih hrest]

/-! ### 4. Affine Root Orbit Bijection, Root-Sum Identity, and Eq. (564) -/

private lemma fin9_cases {motive : Fin 9 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) (h4 : motive 4)
    (h5 : motive 5) (h6 : motive 6) (h7 : motive 7) (h8 : motive 8) (i : Fin 9) : motive i := by
  fin_cases i <;> assumption

private lemma lorentzDot_repairedWeylOps (i : Fin 9) (x y : Fin 7 → ℝ) :
    lorentzDot 3 2 x (repairedWeylOps i y) = lorentzDot 3 2 (repairedWeylOpsInv i x) y := by
  obtain ⟨ry0, ry1, ry2, ry3, ry4, ry5, ry6, ry7, ry8⟩ := repairedWeylOps_vals y
  obtain ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8⟩ := repairedWeylOpsInv_vals x
  induction i using fin9_cases <;>
    (first | rw [ry0, rx0] | rw [ry1, rx1] | rw [ry2, rx2] | rw [ry3, rx3] | rw [ry4, rx4] |
      rw [ry5, rx5] | rw [ry6, rx6] | rw [ry7, rx7] | rw [ry8, rx8]) <;>
    repeat rw [lorentzDot_extWeylRefl_left]

private def reflInt : Fin 9 → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, (l, m, n) => (l, m, n)
  | 1, (l, m, n) => (m + n - l, m, n)
  | 2, (l, m, n) => (l, l + n - m, n)
  | 3, (l, m, n) => let m' := l + n - m; (m' + n - l, m', n)
  | 4, (l, m, n) => let l' := m + n - l; (l', l' + n - m, n)
  | 5, (l, m, n) => let l₁ := m + n - l; let m₂ := l₁ + n - m; (m₂ + n - l₁, m₂, n)
  | 6, (l, m, n) => let l' := m + n - l; (l', m, l' + m - n)
  | 7, (l, m, n) => let m' := l + n - m; (l, m', l + m' - n)
  | 8, (l, m, n) => let n₁ := l + m - n; let l₂ := m + n₁ - l; (l₂, m, l₂ + m - n₁)

private lemma a22RootVec_reflInt (i : Fin 9) (l m n : ℤ) :
    a22RootVec 0 0 (reflInt i (l, m, n)).1 (reflInt i (l, m, n)).2.1
        (reflInt i (l, m, n)).2.2 =
      repairedWeylOpsInv i (a22RootVec 0 0 l m n) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := repairedWeylOpsInv_vals (a22RootVec 0 0 l m n)
  induction i using fin9_cases <;>
    (first | rw [h0] | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] |
      rw [h8]) <;>
    dsimp [reflInt] <;>
    (repeat first | rw [extWeylRefl_zero_a22RootVec] | rw [extWeylRefl_one_a22RootVec] |
      rw [extWeylRefl_two_a22RootVec]) <;>
    congr 3 <;> omega

private def sigmaAffAlpha2Int (k : ℤ) : ℤ × ℤ × ℤ :=
  if Even k then (-3 * (k / 2), -3 * (k / 2), -3 * (k / 2) + 1)
  else (-3 * ((k - 1) / 2) - 2, -3 * ((k - 1) / 2) - 1, -3 * ((k - 1) / 2) - 1)

private lemma sigmaAffAlpha2Int_two_mul (t : ℤ) :
    sigmaAffAlpha2Int (2 * t) = (-3 * t, -3 * t, -3 * t + 1) := by
  rw [sigmaAffAlpha2Int, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨t, by omega⟩ h)]
  congr 2 <;> omega

private lemma sigmaAffAlpha2Int_two_mul_add_one (t : ℤ) :
    sigmaAffAlpha2Int (2 * t + 1) = (-3 * t - 2, -3 * t - 1, -3 * t - 1) := by
  rw [sigmaAffAlpha2Int,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨t, rfl⟩))]
  congr 2 <;> omega

private lemma a22RootVec_sigmaAffAlpha2Int (k : ℤ) :
    a22RootVec 0 0 (sigmaAffAlpha2Int k).1 (sigmaAffAlpha2Int k).2.1
        (sigmaAffAlpha2Int k).2.2 =
      sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1)) := by
  rw [sigmaAffPow_alpha2]
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [show k = 2 * t by omega, sigmaAffAlpha2Int_two_mul, a22RootVec_apply, a22Vec_def,
      neg_one_zpow_two_mul]
    push_cast; simp only [zero_smul, zero_add]
    congr 2 <;> [congr 1; skip; skip] <;> ring_nf
  · rw [ht, sigmaAffAlpha2Int_two_mul_add_one, a22RootVec_apply, a22Vec_def,
      neg_one_zpow_two_mul_add_one]
    push_cast; simp only [zero_smul, zero_add]
    congr 2 <;> [congr 1; skip; skip] <;> ring_nf

private def affineRootOrbitFwd (p : Fin 9 × ℤ) : ℤ × ℤ × ℤ :=
  reflInt p.1 (sigmaAffAlpha2Int p.2)

private lemma affineDiophantine_affineRootOrbitFwd (p : Fin 9 × ℤ) :
    affineDiophantine (affineRootOrbitFwd p).1 (affineRootOrbitFwd p).2.1
      (affineRootOrbitFwd p).2.2 := by
  rw [← a22Diophantine_zero_zero_iff, ← lorentzDot_a22RootVec_self, affineRootOrbitFwd,
    a22RootVec_reflInt, a22RootVec_sigmaAffAlpha2Int]
  have h1 : ∀ i : Fin 9, ∀ v w : Fin 7 → ℝ,
      lorentzDot 3 2 (repairedWeylOpsInv i v) (repairedWeylOpsInv i w) = lorentzDot 3 2 v w := by
    intro i v w
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := repairedWeylOpsInv_vals v
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8⟩ := repairedWeylOpsInv_vals w
    induction i using fin9_cases <;>
      (first | rw [v0, w0] | rw [v1, w1] | rw [v2, w2] | rw [v3, w3] | rw [v4, w4] |
        rw [v5, w5] | rw [v6, w6] | rw [v7, w7] | rw [v8, w8]) <;>
      repeat rw [lorentzDot_extWeylRefl_extWeylRefl]
  rw [h1, lorentzDot_sigmaAffPow, ← extCartanMatrix_apply, extCartanMatrix_diag]

private def affineRootOrbitInvTable (l dm dn r : ℤ) : Fin 9 × ℤ :=
  if dm = 0 ∧ dn = 1 then
    if r = 0 then (0, 2 * (-l / 3))
    else if r = 1 then (2, 2 * ((-2 - l) / 3) + 1)
    else (8, 2 * ((-1 - l) / 3) + 1)
  else if dm = 1 ∧ dn = 1 then
    if r = 0 then (2, 2 * (-l / 3))
    else if r = 1 then (0, 2 * ((-2 - l) / 3) + 1)
    else (8, 2 * ((-1 - l) / 3))
  else if dm = -1 ∧ dn = 0 then
    if r = 0 then (6, 2 * (-l / 3) + 1)
    else if r = 1 then (1, 2 * ((1 - l) / 3))
    else (3, 2 * ((-1 - l) / 3) + 1)
  else if dm = -1 ∧ dn = -1 then
    if r = 0 then (1, 2 * (-l / 3) + 1)
    else if r = 1 then (6, 2 * ((1 - l) / 3))
    else (3, 2 * ((2 - l) / 3))
  else if dm = 1 ∧ dn = 0 then
    if r = 0 then (7, 2 * (-l / 3))
    else if r = 1 then (4, 2 * ((1 - l) / 3))
    else (5, 2 * ((-1 - l) / 3) + 1)
  else
    if r = 0 then (4, 2 * (-l / 3) + 1)
    else if r = 1 then (7, 2 * ((-2 - l) / 3) + 1)
    else (5, 2 * ((2 - l) / 3))

private def affineRootOrbitInvAux (l m n : ℤ) : Fin 9 × ℤ :=
  affineRootOrbitInvTable l (m - l) (n - l) (l % 3)

private lemma reflInt_add_const (i : Fin 9) (c l m n : ℤ) :
    reflInt i (c + l, c + m, c + n) =
      let r := reflInt i (l, m, n); (c + r.1, c + r.2.1, c + r.2.2) := by
  fin_cases i <;> dsimp [reflInt] <;> ext <;> dsimp <;> omega

private lemma emod_three_neg_three_mul_add (t a : ℤ) : (-3 * t + a) % 3 = a % 3 := by omega

private lemma affineRootOrbit_left_inv (p : Fin 9 × ℤ) :
    affineRootOrbitInvAux (affineRootOrbitFwd p).1 (affineRootOrbitFwd p).2.1
      (affineRootOrbitFwd p).2.2 = p := by
  rcases p with ⟨i, k⟩
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [show k = 2 * t by omega, affineRootOrbitFwd, sigmaAffAlpha2Int_two_mul,
      show (-3 * t, -3 * t, -3 * t + 1) = (-3 * t + 0, -3 * t + 0, -3 * t + 1) by simp,
      reflInt_add_const]
    fin_cases i <;>
      · dsimp [reflInt, affineRootOrbitInvAux, affineRootOrbitInvTable]
        simp only [add_sub_add_left_eq_sub, emod_three_neg_three_mul_add]
        norm_num
  · rw [ht, affineRootOrbitFwd, sigmaAffAlpha2Int_two_mul_add_one,
      show (-3 * t - 2, -3 * t - 1, -3 * t - 1) =
        (-3 * t + (-2), -3 * t + (-1), -3 * t + (-1)) by simp only [sub_eq_add_neg],
      reflInt_add_const]
    fin_cases i <;>
      · dsimp [reflInt, affineRootOrbitInvAux, affineRootOrbitInvTable]
        simp only [add_sub_add_left_eq_sub, emod_three_neg_three_mul_add]
        norm_num

private lemma affineRootOrbit_right_inv {l m n : ℤ} (h : affineDiophantine l m n) :
    affineRootOrbitFwd (affineRootOrbitInvAux l m n) = (l, m, n) := by
  rw [affineDiophantine_iff_cases] at h
  have hrem0 : 0 ≤ l % 3 := Int.emod_nonneg l (by decide)
  have hrem3 : l % 3 < 3 := Int.emod_lt_of_pos l (by decide)
  rcases h with ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ | ⟨hm, hn⟩ <;>
    · interval_cases hr : l % 3 <;>
        · dsimp only [affineRootOrbitInvAux, affineRootOrbitInvTable, affineRootOrbitFwd]
          rw [hm, hn, hr]; norm_num
          first
          | rw [sigmaAffAlpha2Int_two_mul]
          | rw [sigmaAffAlpha2Int_two_mul_add_one]
          dsimp [reflInt]; ext <;> (dsimp; omega)

/-- Explicit bijection `Fin 9 × ℤ ≃ { x : ℤ × ℤ × ℤ // affineDiophantine x.1 x.2.1 x.2.2 }`
partitioning all affine `A₂^{(0)}` real roots into nine disjoint `σ_a`-orbits. -/
noncomputable def affineRootOrbitEquiv :
    Fin 9 × ℤ ≃ { x : ℤ × ℤ × ℤ // affineDiophantine x.1 x.2.1 x.2.2 } where
  toFun p := ⟨affineRootOrbitFwd p, affineDiophantine_affineRootOrbitFwd p⟩
  invFun x := affineRootOrbitInvAux x.1.1 x.1.2.1 x.1.2.2
  left_inv p := affineRootOrbit_left_inv p
  right_inv x := Subtype.ext (affineRootOrbit_right_inv x.2)

/-- Exact root vector identity for `affineRootOrbitEquiv (i, k)`. -/
theorem affineRootOrbitEquiv_vec (i : Fin 9) (k : ℤ) :
    a22RootVec 0 0 (affineRootOrbitEquiv (i, k)).1.1 (affineRootOrbitEquiv (i, k)).1.2.1
        (affineRootOrbitEquiv (i, k)).1.2.2 =
      repairedWeylOpsInv i (sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1))) := by
  dsimp only [affineRootOrbitEquiv, Equiv.coe_fn_mk]
  rw [affineRootOrbitFwd, a22RootVec_reflInt, a22RootVec_sigmaAffAlpha2Int]

/-- Exact Lorentzian pairing identity along `affineRootOrbitEquiv (i, k)`. -/
theorem affineRootOrbitEquiv_dot (i : Fin 9) (k : ℤ) (q : Fin 7 → ℝ) :
    lorentzDot 3 2
        (a22RootVec 0 0 (affineRootOrbitEquiv (i, k)).1.1 (affineRootOrbitEquiv (i, k)).1.2.1
          (affineRootOrbitEquiv (i, k)).1.2.2) q =
      lorentzDot 3 2 (sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1)))
        (repairedWeylOps i q) := by
  rw [affineRootOrbitEquiv_vec, lorentzDot_repairedWeylOps]

private lemma repairedWeylOps_q4 (i : Fin 9) (q : Fin 7 → ℝ) :
    (repairedWeylOps i q) 4 = q 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := repairedWeylOps_vals q
  induction i using fin9_cases <;>
    (first | rw [h0] | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] |
      rw [h8]) <;>
    repeat first | rw [sigma0_q4] | rw [sigma1_q4] | rw [sigma2_q4]

private lemma literalWeylOps_q4 (i : Fin 9) (q : Fin 7 → ℝ) :
    (literalWeylOps i q) 4 = q 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := literalWeylOps_vals q
  induction i using fin9_cases <;>
    (first | rw [h0] | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] |
      rw [h8]) <;>
    repeat first | rw [sigma0_q4] | rw [sigma1_q4] | rw [sigma2_q4]

private lemma summable_prod_fin9 (F : Fin 9 → ℤ → ℝ) (hF : ∀ i : Fin 9, Summable (F i)) :
    Summable fun p : Fin 9 × ℤ ↦ F p.1 p.2 := by
  have hG : ∀ i : Fin 9, Summable fun p : Fin 9 × ℤ ↦ if p.1 = i then F i p.2 else 0 := by
    intro i
    have hinj : Function.Injective (fun k : ℤ ↦ (i, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (hinj.summable_iff ?_).mp (by simpa only [Function.comp_def, ↓reduceIte] using hF i)
    rintro ⟨j, k⟩ hne
    exact ite_eq_right_iff.mpr fun hj ↦ False.elim (hne ⟨k, by subst hj; rfl⟩)
  exact (summable_sum (s := Finset.univ) fun i _ ↦ hG i).congr fun ⟨i, k⟩ ↦ by simp

/-- Unconditional summability of the full affine `A₂^{(0)}` Calogero root sum for `q₅ ≠ 0`. -/
theorem summable_affineRoot (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    Summable fun r : { x : ℤ × ℤ × ℤ // affineDiophantine x.1 x.2.1 x.2.2 } ↦
      g / (lorentzDot 3 2 (a22RootVec 0 0 r.1.1 r.1.2.1 r.1.2.2) q) ^ 2 := by
  rw [← Equiv.summable_iff affineRootOrbitEquiv]
  refine (summable_prod_fin9
    (fun i k ↦ g / (lorentzDot 3 2 (sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1)))
      (repairedWeylOps i q)) ^ 2)
    fun i ↦ summable_calogeroV2 g (by rw [repairedWeylOps_q4]; exact hq5)).congr
    fun ⟨i, k⟩ ↦ ?_
  dsimp [Function.comp_def]; rw [affineRootOrbitEquiv_dot]

/-- Equality between the affine `A₂^{(0)}` real-root sum (`\label{Diopot}` at `p = q = 0`) and
the repaired 9-orbit sum. -/
theorem affineRootTsum_eq_repairedPotential9 (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0) :
    (∑' r : { x : ℤ × ℤ × ℤ // affineDiophantine x.1 x.2.1 x.2.2 },
        g / (lorentzDot 3 2 (a22RootVec 0 0 r.1.1 r.1.2.1 r.1.2.2) q) ^ 2) =
      repairedPotential9 g q := by
  rw [← Equiv.tsum_eq affineRootOrbitEquiv]
  let F : Fin 9 → ℤ → ℝ := fun i k ↦
    g / (lorentzDot 3 2 (sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1)))
      (repairedWeylOps i q)) ^ 2
  have hpi : ∀ i : Fin 9, Summable (F i) := fun i ↦
    summable_calogeroV2 g (by rw [repairedWeylOps_q4]; exact hq5)
  have hcongr : (fun p : Fin 9 × ℤ ↦
      g / (lorentzDot 3 2 (a22RootVec 0 0 (affineRootOrbitEquiv p).1.1
        (affineRootOrbitEquiv p).1.2.1 (affineRootOrbitEquiv p).1.2.2) q) ^ 2) =
      fun p : Fin 9 × ℤ ↦ F p.1 p.2 := by
    ext ⟨i, k⟩; exact congrArg (fun x ↦ g / x ^ 2) (affineRootOrbitEquiv_dot i k q)
  rw [hcongr, (summable_prod_fin9 F hpi).tsum_prod' hpi, tsum_fintype, repairedPotential9_apply]
  rfl

private lemma calogeroV2_eq_of_avoid (g : ℝ) {x : Fin 7 → ℝ} (hx5 : x 4 ≠ 0)
    (hreg : ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) x ≠ 0) :
    calogeroV2 g x = (Real.pi ^ 2 / (9 * x 4 ^ 2)) * (g * termV23 x + g * termV135Minus x) := by
  have havoid := (affineDiophantine_avoid_iff hx5).mp hreg
  exact calogeroV2_eq g hx5 havoid.2.2.1 havoid.2.2.2.2.2.2.1

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ i : Fin 9, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]; abel

/-- Closed-form evaluation of the repaired 9-orbit sum matching Eq. (564). -/
theorem repairedPotential9_eq_closedForm (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0)
    (hreg : ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) q ≠ 0) :
    repairedPotential9 g q = closedFormPotential9 g q := by
  have h0 := avoid_sigma0 hreg; have h1 := avoid_sigma1 hreg; have h2 := avoid_sigma2 hreg
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := repairedWeylOps_vals q
  have hv : ∀ i : Fin 9, calogeroV2 g (repairedWeylOps i q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) *
        (g * termV23 (repairedWeylOps i q) + g * termV135Minus (repairedWeylOps i q)) := by
    intro i
    have hri : ∀ l m n : ℤ, affineDiophantine l m n →
        lorentzDot 3 2 (a22RootVec 0 0 l m n) (repairedWeylOps i q) ≠ 0 := by
      induction i using fin9_cases
      · rw [r0]; exact hreg
      · rw [r1]; exact h0
      · rw [r2]; exact h1
      · rw [r3]; exact avoid_sigma1 h0
      · rw [r4]; exact avoid_sigma0 h1
      · rw [r5]; exact avoid_sigma0 (avoid_sigma1 h0)
      · rw [r6]; exact avoid_sigma0 h2
      · rw [r7]; exact avoid_sigma1 h2
      · rw [r8]; exact avoid_sigma2 (avoid_sigma0 h2)
    rw [calogeroV2_eq_of_avoid g (by rw [repairedWeylOps_q4]; exact hq5) hri,
      repairedWeylOps_q4]
  rw [repairedPotential9_apply, Finset.sum_congr rfl fun i _ ↦ hv i, sum_fin_nine,
    r0, r1, r2, r3, r4, r5, r6, r7, r8]
  simp only [termV23_sigma0, termV23_sigma1, termV23_sigma2, termV135Minus_sigma0,
    termV135Minus_sigma1, termV135Minus_sigma2, termV125Plus_sigma1, termV125Plus_sigma2,
    termV13_sigma0, termV13_sigma1, termV13_sigma2, termV235Minus_sigma0, termV235Minus_sigma2,
    termV125Minus_sigma0]
  rw [closedFormPotential9_apply]; ring

/-- Equality between the affine `A₂^{(0)}` real-root sum (`\label{Diopot}` at `p = q = 0`) and
the closed-form potential Eq. (564). -/
theorem affineRootTsum_eq_closedForm (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0)
    (hreg : ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) q ≠ 0) :
    (∑' r : { x : ℤ × ℤ × ℤ // affineDiophantine x.1 x.2.1 x.2.2 },
        g / (lorentzDot 3 2 (a22RootVec 0 0 r.1.1 r.1.2.1 r.1.2.2) q) ^ 2) =
      closedFormPotential9 g q := by
  rw [affineRootTsum_eq_repairedPotential9 g hq5, repairedPotential9_eq_closedForm g hq5 hreg]

/-! ### 5. Erratum 3: Literal Eq. (552)–(560) Evaluation and Counterexample -/

/-- Closed-form evaluation of the literal Eq. (552)–(560) sum (missing `V₁₂` and multiplying
`V₁₂₅⁺` fourfold). -/
theorem literalPotential9_eq (g : ℝ) {q : Fin 7 → ℝ} (hq5 : q 4 ≠ 0)
    (hreg : ∀ l m n : ℤ, affineDiophantine l m n →
      lorentzDot 3 2 (a22RootVec 0 0 l m n) q ≠ 0) :
    literalPotential9 g q =
      (Real.pi ^ 2 * g / (9 * q 4 ^ 2)) *
        (3 * termV13 q + 2 * termV23 q + 4 * termV125Plus q + 2 * termV125Minus q +
          termV135Plus q + 2 * termV135Minus q + termV235Plus q + 3 * termV235Minus q) := by
  have h0 := avoid_sigma0 hreg; have h1 := avoid_sigma1 hreg; have h2 := avoid_sigma2 hreg
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := literalWeylOps_vals q
  have hv : ∀ i : Fin 9, calogeroV2 g (literalWeylOps i q) =
      (Real.pi ^ 2 / (9 * q 4 ^ 2)) *
        (g * termV23 (literalWeylOps i q) + g * termV135Minus (literalWeylOps i q)) := by
    intro i
    have hri : ∀ l m n : ℤ, affineDiophantine l m n →
        lorentzDot 3 2 (a22RootVec 0 0 l m n) (literalWeylOps i q) ≠ 0 := by
      induction i using fin9_cases
      · rw [l0]; exact hreg
      · rw [l1]; exact h0
      · rw [l2]; exact h1
      · rw [l3]; exact avoid_sigma1 h0
      · rw [l4]; exact avoid_sigma0 h1
      · rw [l5]; exact avoid_sigma0 (avoid_sigma1 h0)
      · rw [l6]; exact avoid_sigma2 h0
      · rw [l7]; exact avoid_sigma2 h1
      · rw [l8]; exact avoid_sigma2 (avoid_sigma0 h2)
    rw [calogeroV2_eq_of_avoid g (by rw [literalWeylOps_q4]; exact hq5) hri, literalWeylOps_q4]
  rw [literalPotential9_apply, Finset.sum_congr rfl fun i _ ↦ hv i, sum_fin_nine,
    l0, l1, l2, l3, l4, l5, l6, l7, l8]
  simp only [termV23_sigma0, termV23_sigma1, termV23_sigma2, termV135Minus_sigma0,
    termV135Minus_sigma1, termV135Minus_sigma2, termV125Plus_sigma1, termV125Plus_sigma2,
    termV13_sigma0, termV13_sigma1, termV235Minus_sigma0, termV235Minus_sigma2,
    termV125Minus_sigma0, termV125Minus_sigma1]
  ring

/-- Explicit regular rational configuration `q₀ = (1/2, 1/4, 0, 0, 1, 0, 0)` witnessing the
failure of literal Eq. (552)–(560). -/
noncomputable def erratum_eq560_q0 : Fin 7 → ℝ := ![1 / 2, 1 / 4, 0, 0, 1, 0, 0]

/-- Definitional expansion of `erratum_eq560_q0`. -/
theorem erratum_eq560_q0_def : erratum_eq560_q0 = ![1 / 2, 1 / 4, 0, 0, 1, 0, 0] := by
  rw [erratum_eq560_q0]

/-- Verification that `erratum_eq560_q0` satisfies `q₅ ≠ 0` and avoids every affine real-root
hyperplane `α · q₀ = 0`. -/
theorem erratum_eq560_q0_regular :
    erratum_eq560_q0 4 ≠ 0 ∧
      ∀ l m n : ℤ, affineDiophantine l m n →
        lorentzDot 3 2 (a22RootVec 0 0 l m n) erratum_eq560_q0 ≠ 0 := by
  constructor
  · simp [erratum_eq560_q0]
  · intro l m n haff hzero
    rw [lorentzDot_a22RootVec_zero_zero] at hzero
    have hval : erratum_eq560_q0 0 - erratum_eq560_q0 1 = 1 / 4 ∧
        erratum_eq560_q0 1 - erratum_eq560_q0 2 = 1 / 4 ∧ erratum_eq560_q0 4 = 1 := by
      simp [erratum_eq560_q0]; norm_num
    rw [hval.1, hval.2.1, hval.2.2] at hzero; push_cast at hzero
    have h4 : -4 * l + (m - l) + (n - l) = 0 := Int.cast_injective
      (by push_cast; linarith : ((-4 * l + (m - l) + (n - l) : ℤ) : ℝ) = (0 : ℤ))
    rw [affineDiophantine_iff_cases] at haff; omega

private lemma one_div_sin_sq_of_cos_two {θ c : ℝ} (hcos : Real.cos (2 * θ) = c)
    (hc : 1 - c ≠ 0) : 1 / Real.sin θ ^ 2 = 2 / (1 - c) := by
  have h := Real.cos_two_mul θ; have hs := Real.sin_sq_add_cos_sq θ
  have hsin : Real.sin θ ^ 2 ≠ 0 := fun hz ↦ hc (by linarith)
  rw [div_eq_iff hsin, div_mul_eq_mul_div, eq_div_iff hc]; linarith

private lemma erratum_q0_terms :
    termV12 erratum_eq560_q0 = 8 + 4 * Real.sqrt 3 ∧ termV13 erratum_eq560_q0 = 4 ∧
    termV23 erratum_eq560_q0 = 8 + 4 * Real.sqrt 3 ∧
    termV125Plus erratum_eq560_q0 = 8 - 4 * Real.sqrt 3 ∧ termV125Minus erratum_eq560_q0 = 2 ∧
    termV135Plus erratum_eq560_q0 = 1 ∧ termV135Minus erratum_eq560_q0 = 4 ∧
    termV235Plus erratum_eq560_q0 = 8 - 4 * Real.sqrt 3 ∧ termV235Minus erratum_eq560_q0 = 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp12 : 1 / Real.sin (Real.pi / 12) ^ 2 = 8 + 4 * Real.sqrt 3 := by
    have hm : 1 - Real.sqrt 3 / 2 ≠ 0 := fun h0 ↦ by nlinarith
    have h := one_div_sin_sq_of_cos_two
      (by rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]) hm
    rw [h, div_eq_iff hm]; nlinarith
  have h5p12 : 1 / Real.sin (5 * Real.pi / 12) ^ 2 = 8 - 4 * Real.sqrt 3 := by
    have hp : 1 - (-Real.sqrt 3 / 2) ≠ 0 := by rw [neg_div, sub_neg_eq_add]; positivity
    have h := one_div_sin_sq_of_cos_two
      (by rw [show 2 * (5 * Real.pi / 12) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]; ring) hp
    rw [h, div_eq_iff hp]; nlinarith
  have hpi4 : 1 / Real.sin (Real.pi / 4) ^ 2 = 2 := by
    rw [Real.sin_pi_div_four, div_pow, div_div_eq_mul_div, one_mul, h2]; norm_num
  have hpi6 : 1 / Real.sin (Real.pi / 6) ^ 2 = 4 := by rw [Real.sin_pi_div_six]; norm_num
  have hpi2 : 1 / Real.sin (Real.pi / 2) ^ 2 = 1 := by rw [Real.sin_pi_div_two]; norm_num
  have hq : erratum_eq560_q0 0 = 1 / 2 ∧ erratum_eq560_q0 1 = 1 / 4 ∧
      erratum_eq560_q0 2 = 0 ∧ erratum_eq560_q0 4 = 1 := by simp [erratum_eq560_q0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [termV12_apply, termV13_apply, termV23_apply, termV125Plus_apply,
      termV125Minus_apply, termV135Plus_apply, termV135Minus_apply, termV235Plus_apply,
      termV235Minus_apply, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
  · rw [show Real.pi / (3 * 1) * (1 / 2 - 1 / 4) = Real.pi / 12 by ring]; exact hp12
  · rw [show Real.pi / (3 * 1) * (1 / 2 - 0) = Real.pi / 6 by ring]; exact hpi6
  · rw [show Real.pi / (3 * 1) * (1 / 4 - 0) = Real.pi / 12 by ring]; exact hp12
  · rw [show Real.pi / (3 * 1) * (1 / 2 - 1 / 4 + 1) = 5 * Real.pi / 12 by ring]; exact h5p12
  · rw [show Real.pi / (3 * 1) * (1 / 2 - 1 / 4 - 1) = -(Real.pi / 4) by ring,
      Real.sin_neg, neg_sq]; exact hpi4
  · rw [show Real.pi / (3 * 1) * (1 / 2 - 0 + 1) = Real.pi / 2 by ring]; exact hpi2
  · rw [show Real.pi / (3 * 1) * (1 / 2 - 0 - 1) = -(Real.pi / 6) by ring,
      Real.sin_neg, neg_sq]; exact hpi6
  · rw [show Real.pi / (3 * 1) * (1 / 4 - 0 + 1) = 5 * Real.pi / 12 by ring]; exact h5p12
  · rw [show Real.pi / (3 * 1) * (1 / 4 - 0 - 1) = -(Real.pi / 4) by ring,
      Real.sin_neg, neg_sq]; exact hpi4

/-- Erratum 3 counterexample: on `erratum_eq560_q0` at `g = 1`, the literal 9-term sum
Eq. (552)–(560) fails to equal the closed form Eq. (564) AND fails to be invariant under `σ₂`. -/
theorem erratum_eq560_fails :
    literalPotential9 1 erratum_eq560_q0 ≠ closedFormPotential9 1 erratum_eq560_q0 ∧
      literalPotential9 1 (extWeylRefl a2RootDatum 2 (.finite 1) erratum_eq560_q0) ≠
        literalPotential9 1 erratum_eq560_q0 := by
  obtain ⟨hq5, hreg⟩ := erratum_eq560_q0_regular
  obtain ⟨t12, t13, t23, t125p, t125m, t135p, t135m, t235p, t235m⟩ := erratum_q0_terms
  have hq4 : erratum_eq560_q0 4 = 1 := by simp [erratum_eq560_q0]
  have hlit : literalPotential9 1 erratum_eq560_q0 =
      Real.pi ^ 2 / 9 * (87 - 12 * Real.sqrt 3) := by
    rw [literalPotential9_eq 1 hq5 hreg, hq4, t13, t23, t125p, t125m, t135p, t135m, t235p, t235m]
    ring
  have hclosed : closedFormPotential9 1 erratum_eq560_q0 = Real.pi ^ 2 / 9 * 90 := by
    rw [closedFormPotential9_apply, hq4, t12, t13, t23, t125p, t125m, t135p, t135m, t235p, t235m]
    ring
  have hlit_s2 : literalPotential9 1 (extWeylRefl a2RootDatum 2 (.finite 1) erratum_eq560_q0) =
      Real.pi ^ 2 / 9 * (90 + 4 * Real.sqrt 3) := by
    rw [literalPotential9_eq 1 (by rw [sigma2_q4]; exact hq5) (avoid_sigma2 hreg), sigma2_q4, hq4,
      termV13_sigma2, termV23_sigma2, termV125Plus_sigma2, termV125Minus_sigma2,
      termV135Plus_sigma2, termV135Minus_sigma2, termV235Plus_sigma2, termV235Minus_sigma2,
      t12, t23, t135p, t135m, t125p, t125m, t235m, t235p]
    ring
  have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hlit, hclosed] at h; nlinarith
  · rw [hlit_s2, hlit] at h; nlinarith

/-! ### 6. Recovery of the `A₂`-Calogero Potential as `q₅ → ±∞` (Eq. (584)) -/

/-- Exact evaluation of `calogeroPotential a2Roots (fun _ ↦ g) ![x₁, x₂, x₃]` showing the `2 g`
normalization over all six `A₂` roots `{±α₁, ±α₂, ±(α₁ + α₂)}`. -/
theorem a2CalogeroPotential_eq (g x1 x2 x3 : ℝ) :
    calogeroPotential a2Roots (fun _ ↦ g) ![x1, x2, x3] =
      2 * g * (1 / (x1 - x2) ^ 2 + 1 / (x1 - x3) ^ 2 + 1 / (x2 - x3) ^ 2) := by
  rw [calogeroPotential_apply, ← Finset.sum_coe_sort a2Roots, ← Equiv.sum_comp a2OrbitEquiv,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [a2OrbitEquiv_apply, a2Gamma_zero, a2Gamma_one, Fin.val_zero, Fin.val_one, Fin.val_two,
    Function.iterate_zero_apply, Function.iterate_succ_apply,
    a2Coxeter_apply, a2RootDatum_alpha, eucDot_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply,
    neg_zero, zero_mul, zero_add, add_zero, neg_neg, one_mul, neg_one_mul]
  ring

private lemma cocompact_mul_three :
    Filter.Tendsto (fun q5 : ℝ ↦ 3 * q5) (Filter.cocompact ℝ) (Filter.cocompact ℝ) :=
  Filter.tendsto_cocompact_mul_left (by norm_num : (1 / 3 : ℝ) * 3 = 1)

private lemma tendsto_unshifted_cocompact {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto
      (fun q5 : ℝ ↦
        (Real.pi ^ 2 / (9 * q5 ^ 2)) * (1 / Real.sin (Real.pi / (3 * q5) * x) ^ 2))
      (Filter.cocompact ℝ) (nhds (1 / x ^ 2)) :=
  ((Real.tendsto_pi_sq_div_mul_sq_sin_sq_zero_cocompact hx).comp cocompact_mul_three).congr
    fun q5 ↦ by dsimp [Function.comp_def]; ring

private lemma tendsto_shifted_cocompact (x s : ℝ) (hs : s = 1 ∨ s = -1) :
    Filter.Tendsto
      (fun q5 : ℝ ↦
        (Real.pi ^ 2 / (9 * q5 ^ 2)) * (1 / Real.sin (Real.pi / (3 * q5) * (x + s * q5)) ^ 2))
      (Filter.cocompact ℝ) (nhds 0) := by
  have hc : ∀ k : ℤ, (s / 3 : ℝ) ≠ k := fun k hk ↦ by
    rcases hs with rfl | rfl
    · have : (1 : ℤ) = 3 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * (k : ℝ))
      omega
    · have : (-1 : ℤ) = 3 * k := by exact_mod_cast (by linarith : (-1 : ℝ) = 3 * (k : ℝ))
      omega
  refine ((Real.tendsto_pi_sq_div_mul_sq_sin_sq_shift_cocompact (x := x) hc).comp
    cocompact_mul_three).congr fun q5 ↦ ?_
  dsimp [Function.comp_def]
  rw [show Real.pi * (x + s / 3 * (3 * q5)) / (3 * q5) =
    Real.pi / (3 * q5) * (x + s * q5) by ring]; ring

/-- Recovery of the `A₂`-Calogero potential along `Filter.cocompact ℝ` (`|q₅| → ∞`,
Eq. (584)). -/
theorem tendsto_closedFormPotential9_cocompact (g x1 x2 x3 q4 q6 q7 : ℝ)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    Filter.Tendsto (fun q5 : ℝ ↦ closedFormPotential9 g ![x1, x2, x3, q4, q5, q6, q7])
      (Filter.cocompact ℝ)
      (nhds (2 * g * (1 / (x1 - x2) ^ 2 + 1 / (x1 - x3) ^ 2 + 1 / (x2 - x3) ^ 2))) := by
  have t1 := tendsto_unshifted_cocompact (sub_ne_zero.mpr h12)
  have t2 := tendsto_unshifted_cocompact (sub_ne_zero.mpr h13)
  have t3 := tendsto_unshifted_cocompact (sub_ne_zero.mpr h23)
  have t4 := tendsto_shifted_cocompact (x1 - x2) 1 (Or.inl rfl)
  have t5 := tendsto_shifted_cocompact (x1 - x2) (-1) (Or.inr rfl)
  have t6 := tendsto_shifted_cocompact (x1 - x3) 1 (Or.inl rfl)
  have t7 := tendsto_shifted_cocompact (x1 - x3) (-1) (Or.inr rfl)
  have t8 := tendsto_shifted_cocompact (x2 - x3) 1 (Or.inl rfl)
  have t9 := tendsto_shifted_cocompact (x2 - x3) (-1) (Or.inr rfl)
  have hmul := (tendsto_const_nhds (x := 2 * g)).mul
    ((((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9)
  rw [add_zero, add_zero, add_zero, add_zero, add_zero, add_zero] at hmul
  refine hmul.congr fun q5 ↦ ?_
  have hc : (![x1, x2, x3, q4, q5, q6, q7] : Fin 7 → ℝ) 0 = x1 ∧
      (![x1, x2, x3, q4, q5, q6, q7] : Fin 7 → ℝ) 1 = x2 ∧
      (![x1, x2, x3, q4, q5, q6, q7] : Fin 7 → ℝ) 2 = x3 ∧
      (![x1, x2, x3, q4, q5, q6, q7] : Fin 7 → ℝ) 4 = q5 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [closedFormPotential9_apply, termV12_apply, termV13_apply, termV23_apply,
    termV125Plus_apply, termV125Minus_apply, termV135Plus_apply, termV135Minus_apply,
    termV235Plus_apply, termV235Minus_apply, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  ring_nf

/-- Recovery of the `A₂`-Calogero potential as `q₅ → +∞` (Eq. (584)). -/
theorem tendsto_closedFormPotential9_atTop (g x1 x2 x3 q4 q6 q7 : ℝ)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    Filter.Tendsto (fun q5 : ℝ ↦ closedFormPotential9 g ![x1, x2, x3, q4, q5, q6, q7])
      Filter.atTop
      (nhds (2 * g * (1 / (x1 - x2) ^ 2 + 1 / (x1 - x3) ^ 2 + 1 / (x2 - x3) ^ 2))) :=
  (tendsto_closedFormPotential9_cocompact g x1 x2 x3 q4 q6 q7 h12 h13 h23).mono_left
    atTop_le_cocompact

/-- Recovery of the `A₂`-Calogero potential as `q₅ → -∞` (Eq. (584)). -/
theorem tendsto_closedFormPotential9_atBot (g x1 x2 x3 q4 q6 q7 : ℝ)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    Filter.Tendsto (fun q5 : ℝ ↦ closedFormPotential9 g ![x1, x2, x3, q4, q5, q6, q7])
      Filter.atBot
      (nhds (2 * g * (1 / (x1 - x2) ^ 2 + 1 / (x1 - x3) ^ 2 + 1 / (x2 - x3) ^ 2))) :=
  (tendsto_closedFormPotential9_cocompact g x1 x2 x3 q4 q6 q7 h12 h13 h23).mono_left
    atBot_le_cocompact

end Papers.arxiv_2409_19161
