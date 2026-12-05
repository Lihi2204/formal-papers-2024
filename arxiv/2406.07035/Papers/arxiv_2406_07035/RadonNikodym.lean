module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Ducatez, "Random centers of
   localization for random operators", arXiv:2406.07035, https://arxiv.org/abs/2406.07035, DOI:
   https://doi.org/10.1214/24-ecp649. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07035.Defs
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.SecularSubstitution

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Rank-One Resolvent Inversion and the Random-Center Radon–Nikodym Theorem

Complete formalization of Section 2 (Lemma 2, Theorem 3, and Remark 2) of `arXiv:2406.07035v1`
(`random_center_for_random_operator.tex`) under standard Lean axioms:

- **Lemma 2** (`\label{lem:One-to-One}`, lines 127–151): unconditional single-site coupling
  uniqueness (`unique_coupling_of_eigenvalue`), automatic resolvent nonsingularity under simple
  perturbed spectrum and nonzero coupling (`isUnit_zeroedMatrix_sub_smul_of_simple`), sharp
  rank-one resolvent inversion (`coupling_and_eigenvector_of_eigenvalue`), and the converse
  construction for `mu2` (`eigenvalue_of_secularRegSet`).
- **Intermediate steps of Theorem 3** (lines 185–194): principal-submatrix restriction
  `restrictedMatrix`, Cauchy step-interlacing (`stepInterlaces_restrictedMatrix`,
  `symmEigenvalueInc_le_restrictedMatrix_and_le`, `symmEigenvalueInc_mem_restricted_interval`),
  and the single-site Hellmann–Feynman derivative (`hasDerivAt_eigenvalue_extendPotential`).
- **Theorem 3** (`\label{lem:Radon-Nikodym}`, lines 170–200): Lebesgue, measure-density,
  absolute-continuity, Radon–Nikodym, Bochner, and deterministic-branch identities between `mu1`
  and `mu2` (`lintegral_mu1_eq_lintegral_mu2_rnWeight`, `mu1_eq_withDensity_mu2`,
  `absolutelyContinuous_mu1_mu2`, `rnDeriv_mu1_mu2`, `integral_mu1_eq_integral_mu2_rnWeight`,
  `lintegral_mu1Det_eq_lintegral_mu2Det_rnWeight_of_even`).
- **Remark 2** (lines 216–225): uniform density domination `mu1(A) ≤ ‖ρ‖_∞ mu2(A)` for all
  subsets `A ⊆ Omega Λ` (`rnWeight_ae_le_supDensityNorm`, `mu1_apply_le_supDensityNorm_mul_mu2`,
  `mu1_compl_le_supDensityNorm_mul_mu2_compl`).

## Formalization Notes

- In Lemma 2 (`\label{lem:One-to-One}`, lines 132–134), the resolvent inversion formula for
  `v_x` and `φ_λ` requires invertibility `IsUnit (zeroedMatrix T (extendPotential w 0) x - λ • 1)`
  (which holds automatically when `randomMatrix T v` has simple spectrum and `v x ≠ 0`, whereas
  at `v x = 0` or degenerate background spectrum `H_{v_x = 0} - λ` can be singular), and any unit
  eigenvector `φ_λ` matches the normalized resolvent column up to the explicit phase
  `-Real.sign (v_x * φ_λ(x))` (`φ_λ = ±Matrix.resolventUnitVec`).
-/

public section

open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2406_07035

open Filter MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Rank-One Coupling Uniqueness and Resolvent Inversion -/

section OneToOne
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- For fixed off-site potential `w : DeletedPotential Λ x` and spectral parameter `lam : ℝ`, at
most one site value `t : ℝ` makes `lam` an eigenvalue of `randomMatrix T (extendPotential w t)`
with an eigenvector nonvanishing at `x`. -/
theorem unique_coupling_of_eigenvalue {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (lam : ℝ) (x : Λ)
    (w : DeletedPotential Λ x) {t₁ t₂ : ℝ} {φ₁ φ₂ : Λ → ℝ}
    (h₁ : randomMatrix T (extendPotential w t₁) *ᵥ φ₁ = lam • φ₁) (hφ₁ : φ₁ x ≠ 0)
    (h₂ : randomMatrix T (extendPotential w t₂) *ᵥ φ₂ = lam • φ₂) (hφ₂ : φ₂ x ≠ 0) :
    t₁ = t₂ := by
  rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single] at h₁ h₂
  exact (isSymm_zeroedMatrix hT (extendPotential w 0) x).eq_of_add_single_mulVec_eq_smul
    h₁ h₂ hφ₁ hφ₂

/-- Whenever `randomMatrix T v` has simple spectrum, `v x ≠ 0`, and `φ` is an eigenvector at
`lam` with `φ x ≠ 0`, the shifted zeroed operator `zeroedMatrix T v x - lam • 1` is invertible. -/
theorem isUnit_zeroedMatrix_sub_smul_of_simple {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) {v : Λ → ℝ}
    {x : Λ} {lam : ℝ} {φ : Λ → ℝ}
    (hsimple : StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) (hvx : v x ≠ 0)
    (hφ : randomMatrix T v *ᵥ φ = lam • φ) (hφx : φ x ≠ 0) :
    IsUnit (zeroedMatrix T v x - lam • 1) := by
  rw [randomMatrix_eq_zeroedMatrix_add_single T v x] at hsimple hφ
  have hA := (isSymm_zeroedMatrix hT v x).add (Matrix.isSymm_single_same x (v x))
  exact (isSymm_zeroedMatrix hT v x).isUnit_sub_smul_of_simple_and_ne_zero hvx
    (hA.injective_eigenvalues_iff_strictMono_symmEigenvalueInc.mpr hsimple) hφ hφx

/-- Sharp rank-one resolvent inversion: when `zeroedMatrix T (extendPotential w 0) x - lam • 1` is
invertible, any unit eigenvector `φ` of `randomMatrix T (extendPotential w t)` at `lam` has
`t ≠ 0`, `φ x ≠ 0`, `lam ∈ secularRegSet`, `t = -((H_{v_x=0} - lam)⁻¹ x x)⁻¹`, and
`φ = -Real.sign (t * φ x) • resolventUnitVec = ±resolventUnitVec`. -/
theorem coupling_and_eigenvector_of_eigenvalue {T : Matrix Λ Λ ℝ} {x : Λ}
    (w : DeletedPotential Λ x) {t lam : ℝ} {φ : UnitSphere Λ}
    (hu : IsUnit (zeroedMatrix T (extendPotential w 0) x - lam • 1))
    (hφ : randomMatrix T (extendPotential w t) *ᵥ (φ : EuclideanSpace ℝ Λ).ofLp =
      lam • (φ : EuclideanSpace ℝ Λ).ofLp) :
    (t ≠ 0 ∧ (φ : EuclideanSpace ℝ Λ) x ≠ 0) ∧
      lam ∈ Matrix.secularRegSet (zeroedMatrix T (extendPotential w 0) x) x ∧
      t = -((zeroedMatrix T (extendPotential w 0) x - lam • 1)⁻¹ x x)⁻¹ ∧
      t = Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) x) x lam ∧
      (φ : EuclideanSpace ℝ Λ) = -Real.sign (t * (φ : EuclideanSpace ℝ Λ) x) •
        (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam :
          EuclideanSpace ℝ Λ) ∧
      (φ = Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam ∨
        φ = -Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam) := by
  rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single] at hφ
  have ht := Matrix.eq_secularCoupling_of_add_single_mulVec_eq_smul hu hφ
  refine ⟨Matrix.ne_zero_of_add_single_mulVec_eq_smul hu hφ,
    Matrix.mem_secularRegSet_of_add_single_mulVec_eq_smul hu hφ, ?_, ht, ?_,
    Matrix.eq_or_eq_neg_resolventUnitVec_of_add_single_mulVec_eq_smul hu hφ⟩
  · rwa [Matrix.secularCoupling_def, Matrix.diagResolventEntry_def] at ht
  · simpa only [neg_smul] using
      Matrix.coe_eq_neg_sign_smul_resolventUnitVec_of_add_single_mulVec_eq_smul hu hφ

/-- Converse rank-one construction: for `lam ∈ Matrix.secularRegSet B x` with
`B = zeroedMatrix T (extendPotential w 0) x`, setting the site potential to
`Matrix.secularCoupling B x lam` makes `Matrix.resolventUnitVec B x lam` a unit eigenvector of
`randomMatrix T` at eigenvalue `lam` with nonzero coordinate at `x`. -/
theorem eigenvalue_of_secularRegSet (T : Matrix Λ Λ ℝ) {x : Λ} (w : DeletedPotential Λ x)
    {lam : ℝ} (hreg : lam ∈ Matrix.secularRegSet (zeroedMatrix T (extendPotential w 0) x) x) :
    randomMatrix T (extendPotential w
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) x) x lam)) *ᵥ
        (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam :
          EuclideanSpace ℝ Λ).ofLp =
      lam • (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam :
        EuclideanSpace ℝ Λ).ofLp ∧
      (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam :
        EuclideanSpace ℝ Λ) x ≠ 0 := by
  rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single]
  exact ⟨Matrix.add_single_secularCoupling_mulVec_resolventUnitVec hreg,
    Matrix.resolventUnitVec_coord_ne_zero_of_mem_secularRegSet hreg⟩

end OneToOne

/-! ### 2. Cauchy Step-Interlacing and Single-Site Hellmann–Feynman Derivative -/

section InterlacingAndHellmannFeynman
variable {Λ : Type*} [DecidableEq Λ]

/-- Principal submatrix `(randomMatrix T v)|_{Λ \ {x}}` obtained by deleting row and column `x`. -/
def restrictedMatrix (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) :
    Matrix {y : Λ // y ≠ x} {y : Λ // y ≠ x} ℝ :=
  (randomMatrix T v).submatrix Subtype.val Subtype.val

theorem restrictedMatrix_def (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) :
    restrictedMatrix T v x = (randomMatrix T v).submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem restrictedMatrix_apply (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ)
    (y z : {y : Λ // y ≠ x}) :
    restrictedMatrix T v x y z = randomMatrix T v y.1 z.1 := by rfl

theorem isSymm_restrictedMatrix {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (v : Λ → ℝ) (x : Λ) :
    (restrictedMatrix T v x).IsSymm :=
  (isSymm_randomMatrix hT v).submatrix Subtype.val

theorem isHermitian_restrictedMatrix {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (v : Λ → ℝ) (x : Λ) :
    (restrictedMatrix T v x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_restrictedMatrix hT v x)

/-- The principal submatrix `restrictedMatrix T (extendPotential w t) x` is independent of `t`. -/
@[simp, grind =] theorem restrictedMatrix_extendPotential (T : Matrix Λ Λ ℝ) {x : Λ}
    (w : DeletedPotential Λ x) (t : ℝ) :
    restrictedMatrix T (extendPotential w t) x = restrictedMatrix T (extendPotential w 0) x := by
  ext y z; simp [restrictedMatrix_apply, randomMatrix_apply, y.2]

variable [Fintype Λ]

/-- Removing one site from a finite type `Λ` decreases the cardinality by one. -/
theorem card_subtype_ne_succ (x : Λ) : Fintype.card {y : Λ // y ≠ x} + 1 = Fintype.card Λ := by
  have hpos : 0 < Fintype.card Λ := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega

/-- Cauchy step-interlacing between the deleted-site submatrix `restrictedMatrix T v x` and the
full operator `randomMatrix T v`. -/
theorem stepInterlaces_restrictedMatrix {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (v : Λ → ℝ) (x : Λ) :
    Matrix.StepInterlaces (isHermitian_restrictedMatrix hT v x)
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_randomMatrix hT v)) := by
  rw [Matrix.stepInterlaces_iff_card_succ_eq_and_interlaces]
  refine ⟨card_subtype_ne_succ x, ?_⟩
  let hA := Matrix.isHermitian_iff_isSymm.mpr (isSymm_randomMatrix hT v)
  convert Matrix.Interlaces.submatrix hA (Function.Embedding.subtype fun y : Λ ↦ y ≠ x)
  exact restrictedMatrix_def T v x

/-- Indexwise eigenvalue interlacing `λ_j(H) ≤ λ_j(H|_{Λ\{x}}) ≤ λ_{j+1}(H)` between
`randomMatrix T v` and `restrictedMatrix T v x`. -/
theorem symmEigenvalueInc_le_restrictedMatrix_and_le {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (v : Λ → ℝ) (x : Λ) (j : Fin (Fintype.card {y : Λ // y ≠ x})) :
    Matrix.symmEigenvalueInc (randomMatrix T v)
        ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le (card_subtype_ne_succ x).le)⟩ ≤
      Matrix.symmEigenvalueInc (restrictedMatrix T v x) j ∧
    Matrix.symmEigenvalueInc (restrictedMatrix T v x) j ≤
      Matrix.symmEigenvalueInc (randomMatrix T v)
        ⟨j.1 + 1, by have hc := card_subtype_ne_succ x; omega⟩ := by
  obtain ⟨_, hstep⟩ := (Matrix.stepInterlaces_iff _ _).mp (stepInterlaces_restrictedMatrix hT v x)
  have hj := hstep j
  rw [← (isSymm_randomMatrix hT v).symmEigenvalueInc_eq,
    ← (isSymm_restrictedMatrix hT v x).symmEigenvalueInc_eq,
    ← (isSymm_randomMatrix hT v).symmEigenvalueInc_eq] at hj
  exact hj

/-- Boundary-clamped interlacing endpoints `λ_0^{(x)} = 0`, `λ_k^{(x)}` (`1 ≤ k ≤ |Λ| - 1`), and
`λ_{|Λ|}^{(x)} = 1` partitioning `[0, 1]`. -/
noncomputable def restrictedEigenvalueEndpoint (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ)
    (k : Fin (Fintype.card Λ + 1)) : ℝ :=
  if hk0 : k.1 = 0 then 0
  else if hkN : k.1 < Fintype.card Λ then
    Matrix.symmEigenvalueInc (restrictedMatrix T v x)
      ⟨k.1 - 1, by have hc := card_subtype_ne_succ x; omega⟩
  else 1

theorem restrictedEigenvalueEndpoint_def (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ)
    (k : Fin (Fintype.card Λ + 1)) :
    restrictedEigenvalueEndpoint T v x k =
      if hk0 : k.1 = 0 then 0
      else if hkN : k.1 < Fintype.card Λ then
        Matrix.symmEigenvalueInc (restrictedMatrix T v x)
          ⟨k.1 - 1, by have hc := card_subtype_ne_succ x; omega⟩
      else 1 := by rfl

@[simp] theorem restrictedEigenvalueEndpoint_zero (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) :
    restrictedEigenvalueEndpoint T v x 0 = 0 := by simp [restrictedEigenvalueEndpoint_def]

@[simp] theorem restrictedEigenvalueEndpoint_last (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) :
    restrictedEigenvalueEndpoint T v x (Fin.last (Fintype.card Λ)) = 1 := by
  have hpos : Fintype.card Λ ≠ 0 := (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  simp [restrictedEigenvalueEndpoint_def, hpos]

/-- When `spectrum ℝ (randomMatrix T v) ⊆ [0, 1]`, each ordered eigenvalue `λ_i(H)` lies in the
interlacing subinterval `[λ_{i-1}^{(x)}, λ_i^{(x)}] ⊆ [0, 1]`. -/
theorem symmEigenvalueInc_mem_restricted_interval {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (v : Λ → ℝ)
    (x : Λ) (hspec : spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (i : Fin (Fintype.card Λ)) :
    Matrix.symmEigenvalueInc (randomMatrix T v) i ∈
      Set.Icc (restrictedEigenvalueEndpoint T v x i.castSucc)
        (restrictedEigenvalueEndpoint T v x i.succ) := by
  have hi_Icc := (spectrum_randomMatrix_subset_Icc_iff hT v).mp hspec i
  refine ⟨?_, ?_⟩
  · rw [restrictedEigenvalueEndpoint_def]
    by_cases hi0 : i.1 = 0
    · simp [hi0, hi_Icc.1]
    · have hi_lt : i.1 < Fintype.card Λ := i.2
      simp only [Fin.val_castSucc, hi0, ↓reduceDIte, hi_lt]
      have hint := (symmEigenvalueInc_le_restrictedMatrix_and_le hT v x
        ⟨i.1 - 1, by have hc := card_subtype_ne_succ x; omega⟩).2
      convert hint using 2; ext; dsimp only; omega
  · rw [restrictedEigenvalueEndpoint_def]
    have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero i.1
    by_cases hi_succ : i.1 + 1 < Fintype.card Λ
    · simp only [Fin.val_succ, hne0, ↓reduceDIte, hi_succ]
      have hint := (symmEigenvalueInc_le_restrictedMatrix_and_le hT v x
        ⟨i.1, by have hc := card_subtype_ne_succ x; omega⟩).1
      convert hint using 2; simp
    · simp [Fin.val_succ, hi_succ, hi_Icc.2]

/-- Single-site Hellmann–Feynman formula: if `randomMatrix T (extendPotential w t₀)` has simple
spectrum, `t ↦ symmEigenvalueInc (randomMatrix T (extendPotential w t)) i` is differentiable at
`t₀` with derivative `|φ_i(x)|²`. -/
theorem hasDerivAt_eigenvalue_extendPotential [Nonempty Λ] {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {x : Λ} (w : DeletedPotential Λ x) (t₀ : ℝ)
    (hsimple : StrictMono (Matrix.symmEigenvalueInc (randomMatrix T (extendPotential w t₀))))
    (i : Fin (Fintype.card Λ)) :
    HasDerivAt (fun t ↦ Matrix.symmEigenvalueInc (randomMatrix T (extendPotential w t)) i)
      (((Matrix.symmUnitEigenvector (randomMatrix T (extendPotential w t₀)) i :
        EuclideanSpace ℝ Λ) x) ^ 2) t₀ := by
  have heq : (fun t ↦ Matrix.symmEigenvalueInc (randomMatrix T (extendPotential w t)) i) =
      fun t ↦ Matrix.symmEigenvalueInc
        (zeroedMatrix T (extendPotential w 0) x + Matrix.single x x t) i := by
    funext t; rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single]
  rw [heq]; rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single] at hsimple ⊢
  exact (isSymm_zeroedMatrix hT (extendPotential w 0) x).hasDerivAt_symmEigenvalueInc_add_single
    x t₀ hsimple i

end InterlacingAndHellmannFeynman

/-! ### 3. The Random-Center Radon–Nikodym Theorem -/

section RadonNikodymTheorem

/-- Borel measurability of `{v : Λ → ℝ | spectrum ℝ (randomMatrix T v) ⊆ Set.Icc 0 1}`. -/
theorem measurableSet_spectrum_subset_Icc {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) :
    MeasurableSet {v : Λ → ℝ | spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1} := by
  have heq : {v : Λ → ℝ | spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1} =
      ⋂ i : Fin (Fintype.card Λ),
        {v : Λ → ℝ | Matrix.symmEigenvalueInc (randomMatrix T v) i ∈ Set.Icc (0 : ℝ) 1} := by
    ext v; simp [spectrum_randomMatrix_subset_Icc_iff hT]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage
    ((Matrix.measurable_symmEigenvalueInc i).comp (measurable_randomMatrix T))

/-- Borel measurability of `{v | StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))}`. -/
theorem measurableSet_strictMono_symmEigenvalueInc {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (T : Matrix Λ Λ ℝ) :
    MeasurableSet {v : Λ → ℝ | StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))} := by
  have heq : {v : Λ → ℝ | StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))} =
      ⋂ (i : Fin (Fintype.card Λ)) (j : Fin (Fintype.card Λ)) (_ : i < j),
        {v : Λ → ℝ | Matrix.symmEigenvalueInc (randomMatrix T v) i <
          Matrix.symmEigenvalueInc (randomMatrix T v) j} := by
    ext v; simp [StrictMono]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt ((Matrix.measurable_symmEigenvalueInc i).comp (measurable_randomMatrix T))
      ((Matrix.measurable_symmEigenvalueInc j).comp (measurable_randomMatrix T))

/-- Measurability of the phase-symmetrized eigenmode integrand in `lintegral_mu1`. -/
theorem measurable_symmPairIntegrand {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [MeasurableSpace Λ] (T : Matrix Λ Λ ℝ) {f : Omega Λ → ℝ≥0∞} (hf : Measurable f)
    (i : Fin (Fintype.card Λ)) (xStar : Λ) :
    Measurable (fun v : Λ → ℝ ↦ (2 : ℝ≥0∞)⁻¹ *
      (f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
          Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar) +
        f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
          -Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar)) * ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) := by
  have hlam : Measurable (fun v : Λ → ℝ ↦
      clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i)) :=
    measurable_clampUnit.comp
      ((Matrix.measurable_symmEigenvalueInc i).comp (measurable_randomMatrix T))
  have hu : Measurable (fun v : Λ → ℝ ↦ Matrix.symmUnitEigenvector (randomMatrix T v) i) :=
    (Matrix.measurable_symmUnitEigenvector i).comp (measurable_randomMatrix T)
  have hc : Measurable (fun _ : Λ → ℝ ↦ xStar) := measurable_const
  have hf1 := hf.comp (measurable_id.prodMk (hlam.prodMk (hu.prodMk hc)))
  have hf2 := hf.comp (measurable_id.prodMk
    (hlam.prodMk ((continuous_neg.measurable.comp hu).prodMk hc)))
  have hw := ENNReal.measurable_ofReal.comp <| (continuous_pow 2).measurable.comp <|
    (((PiLp.continuous_apply 2 _ xStar).comp continuous_subtype_val).measurable.comp hu)
  exact (measurable_const.mul (hf1.add hf2)).mul hw

/-- Single-site Stieltjes secular change of variables from site potential `μ` to uniform spectral
parameter `(volume : Measure unitInterval)`. -/
theorem lintegral_modes_eq_lintegral_unitInterval {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    [Nonempty Λ] [MeasurableSpace Λ] {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (xStar : Λ)
    (w : DeletedPotential Λ xStar) {μ : Measure ℝ} [SigmaFinite μ] (hμ : μ ≪ volume)
    (hspec_w : ∀ᵐ t ∂μ, spectrum ℝ (randomMatrix T (extendPotential w t)) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple_w : ∀ᵐ t ∂μ,
      StrictMono (Matrix.symmEigenvalueInc (randomMatrix T (extendPotential w t))))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, ∑ i : Fin (Fintype.card Λ), (2 : ℝ≥0∞)⁻¹ *
        (f (extendPotential w t,
            clampUnit (Matrix.symmEigenvalueInc (randomMatrix T (extendPotential w t)) i),
            Matrix.symmUnitEigenvector (randomMatrix T (extendPotential w t)) i, xStar) +
          f (extendPotential w t,
            clampUnit (Matrix.symmEigenvalueInc (randomMatrix T (extendPotential w t)) i),
            -Matrix.symmUnitEigenvector (randomMatrix T (extendPotential w t)) i, xStar)) *
        ENNReal.ofReal (((Matrix.symmUnitEigenvector
          (randomMatrix T (extendPotential w t)) i : EuclideanSpace ℝ Λ) xStar) ^ 2) ∂μ =
      ∫⁻ lam, (2 : ℝ≥0∞)⁻¹ *
        (f (extendPotential w (Matrix.secularCoupling
              (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
            lam,
            Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
            xStar) +
          f (extendPotential w (Matrix.secularCoupling
              (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
            lam,
            -Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
            xStar)) *
        μ.rnDeriv volume
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ))
        ∂(volume : Measure unitInterval) := by
  let B := zeroedMatrix T (extendPotential w 0) xStar
  have hB : B.IsSymm := isSymm_zeroedMatrix hT (extendPotential w 0) xStar
  let G : ℝ → ℝ → UnitSphere Λ → ℝ≥0∞ := fun t z u ↦ (2 : ℝ≥0∞)⁻¹ *
    (f (extendPotential w t, clampUnit z, u, xStar) +
      f (extendPotential w t, clampUnit z, -u, xStar))
  let F : ℝ → ℝ → UnitSphere Λ → ℝ≥0∞ := fun t z u ↦ (Set.Icc (0 : ℝ) 1).indicator (G t · u) z
  have hG_meas : Measurable fun p : ℝ × ℝ × UnitSphere Λ ↦ G p.1 p.2.1 p.2.2 := by
    let dom := ℝ × ℝ × UnitSphere Λ
    have hv : Measurable (fun p : dom ↦ extendPotential w p.1) :=
      (measurable_extendPotential xStar).comp ((measurable_const (a := w)).prodMk measurable_fst)
    have hz : Measurable (fun p : dom ↦ clampUnit p.2.1) :=
      measurable_clampUnit.comp (measurable_fst.comp measurable_snd)
    have hu : Measurable (fun p : dom ↦ p.2.2) := measurable_snd.comp measurable_snd
    have hc : Measurable (fun _ : dom ↦ xStar) := measurable_const
    exact measurable_const.mul ((hf.comp (hv.prodMk (hz.prodMk (hu.prodMk hc)))).add
      (hf.comp (hv.prodMk (hz.prodMk ((continuous_neg.measurable.comp hu).prodMk hc)))))
  have hF_meas : Measurable fun p : ℝ × ℝ × UnitSphere Λ ↦ F p.1 p.2.1 p.2.2 := by
    have heq : (fun p : ℝ × ℝ × UnitSphere Λ ↦ F p.1 p.2.1 p.2.2) =
        ((fun p : ℝ × ℝ × UnitSphere Λ ↦ p.2.1) ⁻¹' Set.Icc (0 : ℝ) 1).indicator
          (fun p ↦ G p.1 p.2.1 p.2.2) := by
      ext p; by_cases hp : p.2.1 ∈ Set.Icc (0 : ℝ) 1
      · have hp' : p ∈ (fun p : ℝ × ℝ × UnitSphere Λ ↦ p.2.1) ⁻¹' Set.Icc (0 : ℝ) 1 := hp
        simp only [F, Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ (fun p : ℝ × ℝ × UnitSphere Λ ↦ p.2.1) ⁻¹' Set.Icc (0 : ℝ) 1 := hp
        simp only [F, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [heq]
    exact hG_meas.indicator (measurableSet_Icc.preimage (measurable_fst.comp measurable_snd))
  have hF_sign : ∀ t z u, F t z (-u) = F t z u := fun t z u ↦ by
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp only [F, Set.indicator_of_mem hz, G, neg_neg]; rw [add_comm]
    · simp only [F, Set.indicator_of_notMem hz]
  have hsimple_B : ∀ᵐ t ∂μ,
      StrictMono (Matrix.symmEigenvalueInc (B + Matrix.single xStar xStar t)) := by
    filter_upwards [hsimple_w] with t ht
    rwa [← randomMatrix_extendPotential_eq_zeroedMatrix_add_single]
  have hlhs : (∫⁻ t, ∑ i : Fin (Fintype.card Λ), G t
        (Matrix.symmEigenvalueInc (randomMatrix T (extendPotential w t)) i)
        (Matrix.symmUnitEigenvector (randomMatrix T (extendPotential w t)) i) *
        ENNReal.ofReal (((Matrix.symmUnitEigenvector
          (randomMatrix T (extendPotential w t)) i : EuclideanSpace ℝ Λ) xStar) ^ 2) ∂μ) =
      ∫⁻ t, ∑ i : Fin (Fintype.card Λ), F t
        (Matrix.symmEigenvalueInc (B + Matrix.single xStar xStar t) i)
        (Matrix.symmUnitEigenvector (B + Matrix.single xStar xStar t) i) *
        ENNReal.ofReal (((Matrix.symmUnitEigenvector
          (B + Matrix.single xStar xStar t) i : EuclideanSpace ℝ Λ) xStar) ^ 2) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hspec_w] with t ht
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem := (spectrum_randomMatrix_subset_Icc_iff hT (extendPotential w t)).mp ht i
    rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single] at hmem ⊢
    have hmemB : Matrix.symmEigenvalueInc (B + Matrix.single xStar xStar t) i ∈
        Set.Icc (0 : ℝ) 1 := hmem
    simp only [F, B, Set.indicator_of_mem hmemB]
  have hcov :=
    hB.lintegral_secular_change_of_variables xStar hμ hsimple_B (F := F) hF_meas hF_sign
  have hrhs : (∫⁻ z, F (Matrix.secularCoupling B xStar z) z
        (Matrix.resolventUnitVec B xStar z) *
        μ.rnDeriv volume (Matrix.secularCoupling B xStar z) ∂volume) =
      ∫⁻ lam, (2 : ℝ≥0∞)⁻¹ *
        (f (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)),
            lam, Matrix.resolventUnitVec B xStar (lam : ℝ), xStar) +
          f (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)),
            lam, -Matrix.resolventUnitVec B xStar (lam : ℝ), xStar)) *
          μ.rnDeriv volume (Matrix.secularCoupling B xStar (lam : ℝ))
        ∂(volume : Measure unitInterval) := by
    have hind : (fun z : ℝ ↦ F (Matrix.secularCoupling B xStar z) z
          (Matrix.resolventUnitVec B xStar z) *
          μ.rnDeriv volume (Matrix.secularCoupling B xStar z)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun z ↦ G (Matrix.secularCoupling B xStar z) z
          (Matrix.resolventUnitVec B xStar z) *
          μ.rnDeriv volume (Matrix.secularCoupling B xStar z)) := by
      ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
      · simp only [F, Set.indicator_of_mem hz]
      · simp only [F, Set.indicator_of_notMem hz, zero_mul]
    rw [hind, lintegral_indicator measurableSet_Icc,
      ← unitInterval.measurePreserving_coe.map_eq,
      unitInterval.measurableEmbedding_coe.lintegral_map]
    simp only [G, clampUnit_val]
  exact hlhs.trans (hcov.trans hrhs)

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]

private lemma ae_mu2_of_ae_volume {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (ρ : Λ → Measure ℝ)
    {Q : Λ → ℝ → Prop} (hQ : ∀ x : Λ, ∀ᵐ t ∂volume, Q x t) :
    ∀ᵐ ω ∂mu2 T ρ, Q ω.2.2.2 (ω.1 ω.2.2.2) := by
  have hex : ∀ x : Λ, ∃ M : Set ℝ, {t : ℝ | ¬ Q x t} ⊆ M ∧ MeasurableSet M ∧ volume M = 0 :=
    fun x ↦ exists_measurable_superset_of_null (ae_iff.mp (hQ x))
  choose M hsub hM_meas hM0 using hex
  let S : Set (Omega Λ) :=
    ⋃ x : Λ, {ω : Omega Λ | ω.1 x ∈ M x} ∩ {ω : Omega Λ | ω.2.2.2 = x}
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun x ↦
    ((hM_meas x).preimage ((measurable_pi_apply x).comp measurable_fst)).inter
      ((MeasurableSet.singleton x).preimage
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hmem_S : ∀ {xStar : Λ} (w : DeletedPotential Λ xStar) (t : ℝ) (lam : Set.Icc (0 : ℝ) 1)
      (φ : UnitSphere Λ), (extendPotential w t, lam, φ, xStar) ∈ S ↔ t ∈ M xStar := by
    intro xStar w t lam φ
    simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hxM, hxx⟩ ↦ by subst hxx; simpa using hxM,
      fun ht ↦ ⟨xStar, by simpa using ht, rfl⟩⟩
  have hS_zero : mu2 T ρ S = 0 := by
    rw [← lintegral_indicator_one hS_meas, lintegral_mu2 T ρ (measurable_one.indicator hS_meas)]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun xStar _ ↦ ?_)
    convert lintegral_zero (μ := deletedLaw ρ xStar) with w
    let B := zeroedMatrix T (extendPotential w 0) xStar
    have hB : B.IsSymm := isSymm_zeroedMatrix hT (extendPotential w 0) xStar
    let A0 : Set ℝ := Matrix.secularCoupling B xStar ⁻¹' M xStar
    have hA0_meas : MeasurableSet A0 := (hM_meas xStar).preimage
      ((Matrix.measurable_secularCoupling xStar).comp (measurable_const.prodMk measurable_id))
    have hA0_zero : volume A0 = 0 := hB.volume_preimage_secularCoupling_eq_zero xStar (hM0 xStar)
    have hcongr : ∀ lam : Set.Icc (0 : ℝ) 1, (2 : ℝ≥0∞)⁻¹ *
        (S.indicator 1 (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)),
            lam, Matrix.resolventUnitVec B xStar (lam : ℝ), xStar) +
          S.indicator 1 (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)),
            lam, -Matrix.resolventUnitVec B xStar (lam : ℝ), xStar)) =
        A0.indicator 1 (lam : ℝ) := fun lam ↦ by
      by_cases h : (lam : ℝ) ∈ A0
      · have hs1 := (hmem_S w _ lam (Matrix.resolventUnitVec B xStar (lam : ℝ))).mpr h
        have hs2 := (hmem_S w _ lam (-Matrix.resolventUnitVec B xStar (lam : ℝ))).mpr h
        rw [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, Set.indicator_of_mem h]
        simp only [Pi.one_apply]; rw [← two_mul, mul_one]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      · have hs1 : (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)),
            lam, Matrix.resolventUnitVec B xStar (lam : ℝ), xStar) ∉ S :=
          fun hc ↦ h ((hmem_S _ _ _ _).mp hc)
        have hs2 : (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)),
            lam, -Matrix.resolventUnitVec B xStar (lam : ℝ), xStar) ∉ S :=
          fun hc ↦ h ((hmem_S _ _ _ _).mp hc)
        simp [Set.indicator_of_notMem, hs1, hs2, h]
    change (∫⁻ lam, (2 : ℝ≥0∞)⁻¹ *
      (S.indicator 1 (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)), _) +
        S.indicator 1 (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)), _))
      ∂(volume : Measure unitInterval)) = 0
    rw [lintegral_congr hcongr,
      ← unitInterval.measurableEmbedding_coe.lintegral_map (f := A0.indicator 1),
      unitInterval.measurePreserving_coe.map_eq]
    exact nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans
      (by rw [lintegral_indicator_one hA0_meas, hA0_zero]))
  refine ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_) hS_zero)
  exact Set.mem_iUnion.mpr ⟨ω.2.2.2, hsub ω.2.2.2 hω, rfl⟩

variable [Nonempty Λ]

/-- Nonnegative measurable test-function form of the random-center Radon–Nikodym theorem:
`∫⁻ ω, f ω ∂mu1 T ρ = ∫⁻ ω, f ω * rnWeight ρ ω ∂mu2 T ρ`. -/
theorem lintegral_mu1_eq_lintegral_mu2_rnWeight {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu1 T ρ = ∫⁻ ω, f ω * rnWeight ρ ω ∂mu2 T ρ := by
  have hfm : Measurable (fun ω ↦ f ω * rnWeight ρ ω) := hf.mul (measurable_rnWeight ρ)
  rw [lintegral_mu1 T ρ hf, lintegral_mu2 T ρ hfm]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) ?_
  rw [lintegral_congr fun _ ↦ Finset.sum_comm,
    lintegral_finset_sum_measurable _ _ fun xStar _ ↦ Finset.measurable_sum _ fun i _ ↦
      measurable_symmPairIntegrand T hf i xStar]
  refine Finset.sum_congr rfl fun xStar _ ↦ ?_
  rw [lintegral_pi_eq_lintegral_deletedLaw ρ xStar
    (Finset.measurable_sum _ fun i _ ↦ measurable_symmPairIntegrand T hf i xStar)]
  have hspec_x := (ae_pi_iff_ae_deletedLaw ρ xStar (measurableSet_spectrum_subset_Icc hT)).mp hspec
  have hsimp_x :=
    (ae_pi_iff_ae_deletedLaw ρ xStar (measurableSet_strictMono_symmEigenvalueInc T)).mp hsimple
  refine lintegral_congr_ae ?_
  filter_upwards [hspec_x, hsimp_x] with w hw_spec hw_simp
  rw [lintegral_modes_eq_lintegral_unitInterval hT xStar w (hac xStar) hw_spec hw_simp hf]
  refine lintegral_congr fun lam ↦ ?_
  simp only [rnWeight_mk, extendPotential_self, add_mul, mul_assoc]

/-- Measure-density identity `mu1 T ρ = (mu2 T ρ).withDensity (rnWeight ρ)`. -/
theorem mu1_eq_withDensity_mu2 {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    mu1 T ρ = (mu2 T ρ).withDensity (rnWeight ρ) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs,
    lintegral_mu1_eq_lintegral_mu2_rnWeight hT hac hspec hsimple (measurable_one.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

/-- Absolute continuity `mu1 T ρ ≪ mu2 T ρ` under absolutely continuous single-site laws. -/
theorem absolutelyContinuous_mu1_mu2 {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    mu1 T ρ ≪ mu2 T ρ := by
  rw [mu1_eq_withDensity_mu2 hT hac hspec hsimple]
  exact withDensity_absolutelyContinuous _ _

/-- Random-center Radon–Nikodym derivative `(dμ₁ / dμ₂)(V, λ, φ, x*) = (dρ_{x*} / dv_{x*})(v_{x*})`
almost everywhere with respect to `mu2 T ρ`. -/
theorem rnDeriv_mu1_mu2 {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    (mu1 T ρ).rnDeriv (mu2 T ρ) =ᵐ[mu2 T ρ] rnWeight ρ := by
  rw [mu1_eq_withDensity_mu2 hT hac hspec hsimple]
  exact Measure.rnDeriv_withDensity (mu2 T ρ) (measurable_rnWeight ρ)

/-- Bochner expectation transfer
`∫ ω, f ω ∂mu1 T ρ = ∫ ω, (rnWeight ρ ω).toReal • f ω ∂mu2 T ρ`. -/
theorem integral_mu1_eq_integral_mu2_rnWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    (f : Omega Λ → E) :
    ∫ ω, f ω ∂mu1 T ρ = ∫ ω, (rnWeight ρ ω).toReal • f ω ∂mu2 T ρ := by
  have hlt_top : ∀ᵐ ω ∂mu2 T ρ, rnWeight ρ ω < ⊤ := by
    filter_upwards [ae_mu2_of_ae_volume hT ρ
      fun x ↦ Measure.rnDeriv_lt_top (ρ x) volume] with ω hω
    simpa only [rnWeight_def] using hω
  rw [mu1_eq_withDensity_mu2 hT hac hspec hsimple,
    integral_withDensity_eq_integral_toReal_smul (measurable_rnWeight ρ) hlt_top]

/-- Deterministic-branch expectation identity between `mu1Det` and `mu2Det` for sign-invariant
observables `f (v, lam, -φ, xStar) = f (v, lam, φ, xStar)`. -/
theorem lintegral_mu1Det_eq_lintegral_mu2Det_rnWeight_of_even {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ v lam φ xStar, f (v, lam, -φ, xStar) = f (v, lam, φ, xStar)) :
    ∫⁻ ω, f ω ∂mu1Det T ρ = ∫⁻ ω, f ω * rnWeight ρ ω ∂mu2Det T ρ := by
  have hfm : Measurable (fun ω ↦ f ω * rnWeight ρ ω) := hf.mul (measurable_rnWeight ρ)
  rw [← lintegral_mu1_eq_lintegral_mu1Det_of_even T ρ hf heven,
    lintegral_mu1_eq_lintegral_mu2_rnWeight hT hac hspec hsimple hf,
    lintegral_mu2_eq_lintegral_mu2Det_of_even T ρ hfm
      fun v lam φ xStar ↦ by simp only [rnWeight_mk, heven v lam φ xStar]]

end RadonNikodymTheorem

/-! ### 4. Uniform Density Domination -/

section UniformDomination
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]

/-- Almost everywhere under `mu2 T ρ`, the Radon–Nikodym weight `rnWeight ρ` is bounded above by
`supDensityNorm ρ = ⨆ x, ‖dρ_x / dv_x‖_{L^∞}`. -/
theorem rnWeight_ae_le_supDensityNorm {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (ρ : Λ → Measure ℝ) :
    ∀ᵐ ω ∂mu2 T ρ, rnWeight ρ ω ≤ supDensityNorm ρ := by
  filter_upwards [ae_mu2_of_ae_volume hT ρ (rnDeriv_ae_le_supDensityNorm ρ)] with ω hω
  simpa only [rnWeight_def] using hω

variable [Nonempty Λ]

/-- Uniform domination `mu1 T ρ A ≤ supDensityNorm ρ * mu2 T ρ A` valid for **all** subsets
`A : Set (Omega Λ)` (measurable or not, and whether `supDensityNorm ρ` is finite or `⊤`). -/
theorem mu1_apply_le_supDensityNorm_mul_mu2 {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    (A : Set (Omega Λ)) :
    mu1 T ρ A ≤ supDensityNorm ρ * mu2 T ρ A := by
  let B := toMeasurable (mu2 T ρ) A
  have hB : MeasurableSet B := measurableSet_toMeasurable (mu2 T ρ) A
  have hle_B : mu1 T ρ B ≤ supDensityNorm ρ * mu2 T ρ B := by
    rw [mu1_eq_withDensity_mu2 hT hac hspec hsimple, withDensity_apply _ hB]
    calc ∫⁻ ω in B, rnWeight ρ ω ∂mu2 T ρ
        ≤ ∫⁻ _ in B, supDensityNorm ρ ∂mu2 T ρ :=
          lintegral_mono_ae (ae_restrict_of_ae (rnWeight_ae_le_supDensityNorm hT ρ))
      _ = supDensityNorm ρ * mu2 T ρ B := by simp
  calc mu1 T ρ A
      ≤ mu1 T ρ B := measure_mono (subset_toMeasurable (mu2 T ρ) A)
    _ ≤ supDensityNorm ρ * mu2 T ρ B := hle_B
    _ = supDensityNorm ρ * mu2 T ρ A := by rw [measure_toMeasurable]

/-- High-probability event transfer: `mu1 T ρ Aᶜ ≤ supDensityNorm ρ * mu2 T ρ Aᶜ` for any subset
`A : Set (Omega Λ)`. -/
theorem mu1_compl_le_supDensityNorm_mul_mu2_compl {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    (A : Set (Omega Λ)) :
    mu1 T ρ Aᶜ ≤ supDensityNorm ρ * mu2 T ρ Aᶜ :=
  mu1_apply_le_supDensityNorm_mul_mu2 hT hac hspec hsimple Aᶜ

end UniformDomination

end Papers.arxiv_2406_07035
