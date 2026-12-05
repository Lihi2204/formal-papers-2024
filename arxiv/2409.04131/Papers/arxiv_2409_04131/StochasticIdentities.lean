module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v1),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04131.PlanarSymmetry

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Stochastic Identities for Isotropic Random Tensors

Complete formalization of Section 4 (`[SIKZ]`, Eqs. (7)–(8), Table 1, and rotated-frame families)
of A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *Stochastic identities for random
isotropic fields* (`arXiv:2409.04131v1`, *Phys. Rev. Fluids* 10, L022602):

1. **Jacobi-coefficient stochastic identities** (`jacobiIdentity_of_isSOInvariant`,
   `jacobiIdentity_of_isIsotropic`, Eq. (7) `\label{7}`): setting `m_k = -k` in the `S_d`-invariant
   correlator yields `⟨D_1^{1 - σ(1)} ⋯ D_d^{d - σ(d)}⟩ = 1` for every `σ ∈ S_d`.
2. **Leading-principal-minor stochastic identities** (`leadingMinorIdentityProduct`,
   `leadingMinorIdentity_of_isSOInvariant`, `leadingMinorIdentity_of_isIsotropic`, Eq. (8)
   `\label{E:idents}`): telescoping `D_i = s_i / s_{i-1}` gives
   `⟨s_1^{σ(2)-σ(1)-1} ⋯ s_{d-1}^{σ(d)-σ(d-1)-1} s_d^{d-σ(d)}⟩ = 1`.
3. **3D Table 1 identities** (`table1_132_eq_one`, `table1_213_eq_one`, `table1_321_eq_one`,
   `table1_231_eq_one`, `table1_312_eq_one`): all five nontrivial 3D stochastic
   identities under `O(3)` isotropy, together with the axial-symmetry invariance of `132` and
   `213` under planar rotations in the `(2,3)` and `(1,2)` coordinate planes.
4. **Rotated-frame continuous families** (`IsSOInvariant.map_conj_orthogonal`,
   `IsIsotropicMatrixLaw.map_conj_orthogonal`, `leadingMinorIdentity_rotated_frame`): conjugating
   an `SO(d)`- or `O(d)`-invariant law by `R ∈ O(d)` preserves invariance and produces continuous
   `d(d-1)/2`-parameter families of stochastic identities.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v1`):
  - Eq. (`\label{7}`, L197–L199) -> `jacobiIdentity_of_isSOInvariant`,
    `jacobiIdentity_of_isIsotropic`
  - Eq. (`\label{E:idents}`, L202–L204) -> `leadingMinorIdentityProduct`,
    `jacobiMonomial_neg_index_eq_leadingMinorIdentityProduct`,
    `leadingMinorIdentity_of_isSOInvariant`, `leadingMinorIdentity_of_isIsotropic`
  - Table 1 (`\label{tab:1}`, L221–L242) -> `table1Integrand132`, `table1Integrand213`,
    `table1Integrand321`, `table1Integrand231`, `table1Integrand312`,
    `table1_132_eq_one_of_planeRotationInvariant`, `table1_213_eq_one_of_planeRotationInvariant`,
    `table1_132_eq_one`, `table1_213_eq_one`, `table1_321_eq_one`, `table1_231_eq_one`,
    `table1_312_eq_one`
  - L249–L269 -> `IsSOInvariant.map_conj_orthogonal`,
    `IsIsotropicMatrixLaw.map_conj_orthogonal`, `leadingMinorIdentity_rotated_frame`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### 1. Jacobi-coefficient stochastic identities (Eq. (7)) -/

section JacobiIdentities

variable {d : ℕ}

/-- The negative-index exponent tuple `m_k = -k` (`i ↦ -(i + 1)` in 0-based indexing). -/
@[expose] noncomputable def negIndexExponent (d : ℕ) : Fin d → ℝ :=
  fun i ↦ -((i.val : ℝ) + 1)

theorem negIndexExponent_def (d : ℕ) :
    negIndexExponent d = fun i : Fin d ↦ -((i.val : ℝ) + 1) := rfl

private lemma negIndexExponent_comp_add (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (negIndexExponent d ∘ σ) i + ((i.val : ℝ) + 1) =
      ((i.val : ℝ) + 1) - (((σ i).val : ℝ) + 1) := by
  simp only [Function.comp_apply, negIndexExponent_def]
  ring

private lemma jacobiCorrelator_negIndexExponent
    (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) [IsProbabilityMeasure μ] :
    jacobiCorrelator μ (negIndexExponent d) = 1 := by
  rw [jacobiCorrelator_def]
  have hconst : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ jacobiMonomial (negIndexExponent d) A) =
      fun _ ↦ (1 : ℝ) := by
    funext A
    rw [jacobiMonomial_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hexp : negIndexExponent d i + ((i.val : ℝ) + 1) = 0 := by
      simp [negIndexExponent_def]
    rw [hexp, Real.rpow_zero]
  rw [hconst, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul]

/-- **Eq. (7) (`\label{7}`, `SO(d)`-invariant form)**: substituting `m_k = -k` into the
`S_d`-symmetric correlator gives `⟨D_1^{1-σ(1)} ⋯ D_d^{d-σ(d)}⟩ = 1` for every `σ ∈ S_d`. -/
theorem jacobiIdentity_of_isSOInvariant
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hSO : IsSOInvariant μ) (σ : Equiv.Perm (Fin d)) :
    (∫ A, ∏ i : Fin d,
      jacobiCoeff (gramMatrix A) i ^ (((i.val : ℝ) + 1) - (((σ i).val : ℝ) + 1)) ∂μ) = 1 := by
  have hintegrand :
      (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ∏ i : Fin d,
        jacobiCoeff (gramMatrix A) i ^ (((i.val : ℝ) + 1) - (((σ i).val : ℝ) + 1))) =
      jacobiMonomial (negIndexExponent d ∘ σ) := by
    funext A
    rw [jacobiMonomial_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [negIndexExponent_comp_add]
  rw [hintegrand, ← jacobiCorrelator_def,
    jacobiCorrelator_perm_of_isSOInvariant hdet hSO (negIndexExponent d) σ,
    jacobiCorrelator_negIndexExponent]

/-- **Eq. (7) (`\label{7}`, `O(d)`-isotropic form)**: for any `O(d)`-isotropic probability law `μ`
and any permutation `σ ∈ S_d`, `⟨D_1^{1-σ(1)} ⋯ D_d^{d-σ(d)}⟩ = 1`. -/
theorem jacobiIdentity_of_isIsotropic
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ) (σ : Equiv.Perm (Fin d)) :
    (∫ A, ∏ i : Fin d,
      jacobiCoeff (gramMatrix A) i ^ (((i.val : ℝ) + 1) - (((σ i).val : ℝ) + 1)) ∂μ) = 1 :=
  jacobiIdentity_of_isSOInvariant hdet hiso.isSOInvariant σ

end JacobiIdentities

/-! ### 2. Leading-principal-minor stochastic identities (Eq. (8)) -/

section LeadingMinorIdentities

variable {d : ℕ}

/-- The integrand `s_1^{σ(2)-σ(1)-1} ⋯ s_{d-1}^{σ(d)-σ(d-1)-1} s_d^{d-σ(d)}` of Eq. (8) for a
permutation `σ ∈ S_d` and matrix `A : Matrix (Fin d) (Fin d) ℝ`. -/
@[expose] noncomputable def leadingMinorIdentityProduct {d : ℕ} (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  match d with
  | 0 => 1
  | n + 1 =>
    (∏ k : Fin n,
      leadingMinorSqrt (gramMatrix A) (k.val + 1) (by omega) ^
        ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
          (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)) *
      leadingMinorSqrt (gramMatrix A) (n + 1) le_rfl ^
        (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1))

@[simp]
theorem leadingMinorIdentityProduct_zero (σ : Equiv.Perm (Fin 0))
    (A : Matrix (Fin 0) (Fin 0) ℝ) :
    leadingMinorIdentityProduct σ A = 1 := rfl

theorem leadingMinorIdentityProduct_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    leadingMinorIdentityProduct σ A =
      (∏ k : Fin n,
        leadingMinorSqrt (gramMatrix A) (k.val + 1) (by omega) ^
          ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
            (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)) *
        leadingMinorSqrt (gramMatrix A) (n + 1) le_rfl ^
          (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1)) := rfl

/-- On nonsingular matrices (`det A ≠ 0`), `leadingMinorIdentityProduct σ A > 0`. -/
theorem leadingMinorIdentityProduct_pos (σ : Equiv.Perm (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    0 < leadingMinorIdentityProduct σ A := by
  cases d with
  | zero => simp
  | succ n =>
    rw [leadingMinorIdentityProduct_succ]
    have hΓ : (gramMatrix A).PosDef := gramMatrix_posDef hA
    refine mul_pos ?_ ?_
    · refine Finset.prod_pos fun k _ ↦ ?_
      exact Real.rpow_pos_of_pos (leadingMinorSqrt_pos hΓ (k.val + 1) (by omega)) _
    · exact Real.rpow_pos_of_pos (leadingMinorSqrt_pos hΓ (n + 1) le_rfl) _

/-- `leadingMinorIdentityProduct σ` is Borel measurable on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem measurable_leadingMinorIdentityProduct (σ : Equiv.Perm (Fin d)) :
    Measurable (leadingMinorIdentityProduct σ) := by
  have hgram : Measurable (gramMatrix (d := d)) := by
    rw [show gramMatrix (d := d) = fun A ↦ Aᵀ * A by funext A; exact gramMatrix_def A]
    fun_prop
  cases d with
  | zero =>
    have hfun : leadingMinorIdentityProduct σ = fun _ ↦ (1 : ℝ) := by
      funext A; exact leadingMinorIdentityProduct_zero σ A
    rw [hfun]
    exact measurable_const
  | succ n =>
    have hfun : leadingMinorIdentityProduct σ = fun A ↦
        (∏ k : Fin n,
          leadingMinorSqrt (gramMatrix A) (k.val + 1) (by omega) ^
            ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
              (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1)) *
          leadingMinorSqrt (gramMatrix A) (n + 1) le_rfl ^
            (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1)) := by
      funext A; exact leadingMinorIdentityProduct_succ σ A
    rw [hfun]
    refine Measurable.mul ?_ ?_
    · refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
      exact ((measurable_leadingMinorSqrt (k.val + 1) (by omega)).comp hgram).pow_const _
    · exact ((measurable_leadingMinorSqrt (n + 1) le_rfl).comp hgram).pow_const _

/-- Telescoping `D_i = s_i / s_{i-1}` rewrites the Jacobi monomial at `m_k = -k` as the
leading-principal-minor product of Eq. (8) whenever `det A ≠ 0`. -/
theorem jacobiMonomial_neg_index_eq_leadingMinorIdentityProduct
    (σ : Equiv.Perm (Fin d)) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    jacobiMonomial (negIndexExponent d ∘ σ) A = leadingMinorIdentityProduct σ A := by
  cases d with
  | zero =>
    simp [jacobiMonomial_def]
  | succ n =>
    let Γ := gramMatrix A
    have hΓ : Γ.PosDef := gramMatrix_posDef hA
    let α : Fin (n + 1) → ℝ := fun i ↦ ((i.val : ℝ) + 1) - (((σ i).val : ℝ) + 1)
    rw [jacobiMonomial_def, leadingMinorIdentityProduct_succ]
    have hsplit :
        (∏ i : Fin (n + 1), jacobiCoeff Γ i ^ ((negIndexExponent (n + 1) ∘ σ) i +
          ((i.val : ℝ) + 1))) =
        (∏ i : Fin (n + 1),
          leadingMinorSqrt Γ (i.val + 1) (Nat.succ_le_of_lt i.isLt) ^ α i) /
        (∏ i : Fin (n + 1),
          leadingMinorSqrt Γ i.val (Nat.le_of_lt i.isLt) ^ α i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [negIndexExponent_comp_add, jacobiCoeff_def,
        Real.div_rpow (leadingMinorSqrt_nonneg _ _ _) (leadingMinorSqrt_nonneg _ _ _)]
    rw [hsplit, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have hzero : leadingMinorSqrt Γ (0 : Fin (n + 1)).val
        (Nat.le_of_lt (0 : Fin (n + 1)).isLt) ^ α 0 = 1 := by
      have hz : ((0 : Fin (n + 1)).val) = 0 := Fin.val_zero _
      simp only [hz, leadingMinorSqrt_zero, Real.one_rpow]
    rw [hzero, one_mul]
    have hnum_div :
        (∏ k : Fin n,
          leadingMinorSqrt Γ (k.castSucc.val + 1) (Nat.succ_le_of_lt k.castSucc.isLt) ^
            α k.castSucc) /
        (∏ k : Fin n,
          leadingMinorSqrt Γ k.succ.val (Nat.le_of_lt k.succ.isLt) ^ α k.succ) =
        ∏ k : Fin n,
          leadingMinorSqrt Γ (k.val + 1) (by omega) ^
            ((((σ ⟨k.val + 1, by omega⟩).val : ℝ) + 1) -
              (((σ ⟨k.val, by omega⟩).val : ℝ) + 1) - 1) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hpos : 0 < leadingMinorSqrt Γ (k.val + 1) (by omega) :=
        leadingMinorSqrt_pos hΓ (k.val + 1) (by omega)
      have hb1 : leadingMinorSqrt Γ (k.castSucc.val + 1) (Nat.succ_le_of_lt k.castSucc.isLt) =
          leadingMinorSqrt Γ (k.val + 1) (by omega) := rfl
      have hb2 : leadingMinorSqrt Γ k.succ.val (Nat.le_of_lt k.succ.isLt) =
          leadingMinorSqrt Γ (k.val + 1) (by omega) := rfl
      rw [hb1, hb2, ← Real.rpow_sub hpos]
      congr 1
      have hk0 : k.castSucc = ⟨k.val, by omega⟩ := rfl
      have hk1 : k.succ = ⟨k.val + 1, by omega⟩ := rfl
      simp only [α, hk0, hk1]
      push_cast
      ring
    have hlast :
        leadingMinorSqrt Γ ((Fin.last n).val + 1) (Nat.succ_le_of_lt (Fin.last n).isLt) ^
          α (Fin.last n) =
        leadingMinorSqrt Γ (n + 1) le_rfl ^
          (((n : ℝ) + 1) - (((σ ⟨n, by omega⟩).val : ℝ) + 1)) := by
      have hfl : Fin.last n = ⟨n, by omega⟩ := rfl
      simp only [α, hfl]
    rw [mul_div_right_comm, hnum_div, hlast]

/-- **Eq. (8) (`\label{E:idents}`, `SO(d)`-invariant form)**: for any `SO(d)`-invariant probability
law `μ` supported on nonsingular matrices and any `σ ∈ S_d`,
`⟨s_1^{σ(2)-σ(1)-1} ⋯ s_{d-1}^{σ(d)-σ(d-1)-1} s_d^{d-σ(d)}⟩ = 1`. -/
theorem leadingMinorIdentity_of_isSOInvariant
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hSO : IsSOInvariant μ) (σ : Equiv.Perm (Fin d)) :
    (∫ A, leadingMinorIdentityProduct σ A ∂μ) = 1 := by
  have hae : leadingMinorIdentityProduct σ =ᵐ[μ] jacobiMonomial (negIndexExponent d ∘ σ) := by
    filter_upwards [hdet] with A hA
    exact (jacobiMonomial_neg_index_eq_leadingMinorIdentityProduct σ hA).symm
  rw [integral_congr_ae hae, ← jacobiCorrelator_def,
    jacobiCorrelator_perm_of_isSOInvariant hdet hSO (negIndexExponent d) σ,
    jacobiCorrelator_negIndexExponent]

/-- **Eq. (8) (`\label{E:idents}`, `O(d)`-isotropic form)**: for any `O(d)`-isotropic probability
law `μ` supported on nonsingular matrices and any `σ ∈ S_d`,
`⟨s_1^{σ(2)-σ(1)-1} ⋯ s_{d-1}^{σ(d)-σ(d-1)-1} s_d^{d-σ(d)}⟩ = 1`. -/
theorem leadingMinorIdentity_of_isIsotropic
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ) (σ : Equiv.Perm (Fin d)) :
    (∫ A, leadingMinorIdentityProduct σ A ∂μ) = 1 :=
  leadingMinorIdentity_of_isSOInvariant hdet hiso.isSOInvariant σ

end LeadingMinorIdentities

/-! ### 3. Three-dimensional Table 1 identities (Table 1) -/

section TableOne

/-- Table 1 (`132` row): `s_1 s_2^{-2} s_3` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def table1Integrand132 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  leadingMinorSqrt (gramMatrix A) 1 (by omega) *
    leadingMinorSqrt (gramMatrix A) 2 (by omega) ^ (-2 : ℝ) *
    leadingMinorSqrt (gramMatrix A) 3 le_rfl

theorem table1Integrand132_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand132 A =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  rw [table1Integrand132]

/-- Table 1 (`213` row): `s_1^{-2} s_2` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def table1Integrand213 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  leadingMinorSqrt (gramMatrix A) 1 (by omega) ^ (-2 : ℝ) *
    leadingMinorSqrt (gramMatrix A) 2 (by omega)

theorem table1Integrand213_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand213 A =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
  rw [table1Integrand213]

/-- Table 1 (`321` row): `s_1^{-2} s_2^{-2} s_3^2` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def table1Integrand321 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  leadingMinorSqrt (gramMatrix A) 1 (by omega) ^ (-2 : ℝ) *
    leadingMinorSqrt (gramMatrix A) 2 (by omega) ^ (-2 : ℝ) *
    leadingMinorSqrt (gramMatrix A) 3 le_rfl ^ (2 : ℝ)

theorem table1Integrand321_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand321 A =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl ^ (2 : ℝ) := by
  rw [table1Integrand321]

/-- Table 1 (`231` row): `s_2^{-3} s_3^2` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def table1Integrand231 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  leadingMinorSqrt (gramMatrix A) 2 (by omega) ^ (-3 : ℝ) *
    leadingMinorSqrt (gramMatrix A) 3 le_rfl ^ (2 : ℝ)

theorem table1Integrand231_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand231 A =
      leadingMinorSqrt (gramMatrix A) 2 (by omega) ^ (-3 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl ^ (2 : ℝ) := by
  rw [table1Integrand231]

/-- Table 1 (`312` row): `s_1^{-3} s_3` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def table1Integrand312 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  leadingMinorSqrt (gramMatrix A) 1 (by omega) ^ (-3 : ℝ) *
    leadingMinorSqrt (gramMatrix A) 3 le_rfl

theorem table1Integrand312_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand312 A =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) ^ (-3 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  rw [table1Integrand312]

private lemma leadingMinorIdentityProduct_finThree (σ : Equiv.Perm (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorIdentityProduct σ A =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) ^
        (((σ 1).val : ℝ) - ((σ 0).val : ℝ) - 1) *
      leadingMinorSqrt (gramMatrix A) 2 (by omega) ^
        (((σ 2).val : ℝ) - ((σ 1).val : ℝ) - 1) *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ^
        ((2 : ℝ) - ((σ 2).val : ℝ)) := by
  rw [leadingMinorIdentityProduct_succ, Fin.prod_univ_two]
  congr 1
  · congr 1
    · congr 1; simp
    · congr 1; simp
  · congr 1; simp

/-- Matching `table1Integrand132` with `leadingMinorIdentityProduct` at permutation `(1 3 2)`. -/
theorem table1Integrand132_eq_leadingMinorIdentityProduct (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand132 A = leadingMinorIdentityProduct (Equiv.swap (1 : Fin 3) 2) A := by
  rw [table1Integrand132_def, leadingMinorIdentityProduct_finThree]
  have h0 : ((Equiv.swap (1 : Fin 3) 2) 0).val = 0 := by decide
  have h1 : ((Equiv.swap (1 : Fin 3) 2) 1).val = 2 := by decide
  have h2 : ((Equiv.swap (1 : Fin 3) 2) 2).val = 1 := by decide
  simp only [h0, h1, h2]
  norm_num

/-- Matching `table1Integrand213` with `leadingMinorIdentityProduct` at permutation `(2 1 3)`. -/
theorem table1Integrand213_eq_leadingMinorIdentityProduct (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand213 A = leadingMinorIdentityProduct (Equiv.swap (0 : Fin 3) 1) A := by
  rw [table1Integrand213_def, leadingMinorIdentityProduct_finThree]
  have h0 : ((Equiv.swap (0 : Fin 3) 1) 0).val = 1 := by decide
  have h1 : ((Equiv.swap (0 : Fin 3) 1) 1).val = 0 := by decide
  have h2 : ((Equiv.swap (0 : Fin 3) 1) 2).val = 2 := by decide
  simp only [h0, h1, h2]
  norm_num

/-- Matching `table1Integrand321` with `leadingMinorIdentityProduct` at permutation `(3 2 1)`. -/
theorem table1Integrand321_eq_leadingMinorIdentityProduct (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand321 A = leadingMinorIdentityProduct (Equiv.swap (0 : Fin 3) 2) A := by
  rw [table1Integrand321_def, leadingMinorIdentityProduct_finThree]
  have h0 : ((Equiv.swap (0 : Fin 3) 2) 0).val = 2 := by decide
  have h1 : ((Equiv.swap (0 : Fin 3) 2) 1).val = 1 := by decide
  have h2 : ((Equiv.swap (0 : Fin 3) 2) 2).val = 0 := by decide
  simp only [h0, h1, h2]
  norm_num

/-- Matching `table1Integrand231` with `leadingMinorIdentityProduct` at permutation `(2 3 1)`. -/
theorem table1Integrand231_eq_leadingMinorIdentityProduct (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand231 A =
      leadingMinorIdentityProduct (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) A := by
  rw [table1Integrand231_def, leadingMinorIdentityProduct_finThree]
  have h0 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0).val = 1 := by decide
  have h1 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1).val = 2 := by decide
  have h2 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 2).val = 0 := by decide
  simp only [h0, h1, h2]
  norm_num

/-- Matching `table1Integrand312` with `leadingMinorIdentityProduct` at permutation `(3 1 2)`. -/
theorem table1Integrand312_eq_leadingMinorIdentityProduct (A : Matrix (Fin 3) (Fin 3) ℝ) :
    table1Integrand312 A =
      leadingMinorIdentityProduct (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) A := by
  rw [table1Integrand312_def, leadingMinorIdentityProduct_finThree]
  have h0 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0).val = 2 := by decide
  have h1 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 1).val = 0 := by decide
  have h2 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 2).val = 1 := by decide
  simp only [h0, h1, h2]
  norm_num

/-- **Table 1 (`132`, axial symmetry around the 1st axis)**: requires only planar rotation
invariance in the `(2,3)` plane (`p = 1`). -/
theorem table1_132_eq_one_of_planeRotationInvariant
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hinv : IsPlaneRotationInvariant μ ⟨1, by omega⟩) :
    (∫ A, table1Integrand132 A ∂μ) = 1 := by
  let p : Fin (3 - 1) := ⟨1, by omega⟩
  have hswap : Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩ =
      Equiv.swap (1 : Fin 3) 2 := rfl
  have hae : table1Integrand132 =ᵐ[μ]
      jacobiMonomial (negIndexExponent 3 ∘ Equiv.swap (1 : Fin 3) 2) := by
    filter_upwards [hdet] with A hA
    rw [table1Integrand132_eq_leadingMinorIdentityProduct,
      jacobiMonomial_neg_index_eq_leadingMinorIdentityProduct _ hA]
  rw [integral_congr_ae hae, ← jacobiCorrelator_def, ← hswap,
    jacobiCorrelator_swap_adj hdet hinv (negIndexExponent 3),
    jacobiCorrelator_negIndexExponent]

/-- **Table 1 (`213`, axial symmetry around the 3rd axis)**: requires only planar rotation
invariance in the `(1,2)` plane (`p = 0`). -/
theorem table1_213_eq_one_of_planeRotationInvariant
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hinv : IsPlaneRotationInvariant μ ⟨0, by omega⟩) :
    (∫ A, table1Integrand213 A ∂μ) = 1 := by
  let p : Fin (3 - 1) := ⟨0, by omega⟩
  have hswap : Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩ =
      Equiv.swap (0 : Fin 3) 1 := rfl
  have hae : table1Integrand213 =ᵐ[μ]
      jacobiMonomial (negIndexExponent 3 ∘ Equiv.swap (0 : Fin 3) 1) := by
    filter_upwards [hdet] with A hA
    rw [table1Integrand213_eq_leadingMinorIdentityProduct,
      jacobiMonomial_neg_index_eq_leadingMinorIdentityProduct _ hA]
  rw [integral_congr_ae hae, ← jacobiCorrelator_def, ← hswap,
    jacobiCorrelator_swap_adj hdet hinv (negIndexExponent 3),
    jacobiCorrelator_negIndexExponent]

/-- **Table 1 (`132`)**: `⟨s_1 s_2^{-2} s_3⟩ = 1` for any `O(3)`-isotropic random tensor. -/
theorem table1_132_eq_one
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ) :
    (∫ A, table1Integrand132 A ∂μ) = 1 := by
  simp_rw [table1Integrand132_eq_leadingMinorIdentityProduct]
  exact leadingMinorIdentity_of_isIsotropic hdet hiso _

/-- **Table 1 (`213`)**: `⟨s_1^{-2} s_2⟩ = 1` for any `O(3)`-isotropic random tensor. -/
theorem table1_213_eq_one
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ) :
    (∫ A, table1Integrand213 A ∂μ) = 1 := by
  simp_rw [table1Integrand213_eq_leadingMinorIdentityProduct]
  exact leadingMinorIdentity_of_isIsotropic hdet hiso _

/-- **Table 1 (`321`)**: `⟨s_1^{-2} s_2^{-2} s_3^2⟩ = 1` for any `O(3)`-isotropic random tensor. -/
theorem table1_321_eq_one
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ) :
    (∫ A, table1Integrand321 A ∂μ) = 1 := by
  simp_rw [table1Integrand321_eq_leadingMinorIdentityProduct]
  exact leadingMinorIdentity_of_isIsotropic hdet hiso _

/-- **Table 1 (`231`)**: `⟨s_2^{-3} s_3^2⟩ = 1` for any `O(3)`-isotropic random tensor. -/
theorem table1_231_eq_one
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ) :
    (∫ A, table1Integrand231 A ∂μ) = 1 := by
  simp_rw [table1Integrand231_eq_leadingMinorIdentityProduct]
  exact leadingMinorIdentity_of_isIsotropic hdet hiso _

/-- **Table 1 (`312`)**: `⟨s_1^{-3} s_3⟩ = 1` for any `O(3)`-isotropic random tensor. -/
theorem table1_312_eq_one
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hiso : IsIsotropicMatrixLaw μ) :
    (∫ A, table1Integrand312 A ∂μ) = 1 := by
  simp_rw [table1Integrand312_eq_leadingMinorIdentityProduct]
  exact leadingMinorIdentity_of_isIsotropic hdet hiso _

end TableOne

/-! ### 4. Rotated-frame continuous families (Section 4, L249–L269) -/

section RotatedFrames

variable {d : ℕ}

private lemma continuous_conj_matrix (R : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ Rᵀ * A * R :=
  (continuous_const.mul continuous_id).mul continuous_const

/-- Conjugating an `SO(d)`-invariant matrix law by any orthogonal frame `R ∈ O(d)` yields another
`SO(d)`-invariant matrix law (since `R * Q * Rᵀ ∈ SO(d)` whenever `Q ∈ SO(d)` and `R ∈ O(d)`). -/
theorem IsSOInvariant.map_conj_orthogonal
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} (hSO : IsSOInvariant μ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsSOInvariant (Measure.map (fun A ↦ Rᵀ * A * R) μ) := by
  rw [isSOInvariant_iff] at hSO ⊢
  intro Q hQ
  have hR_mul : R * Rᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hR
  have hR_tr_mul : Rᵀ * R = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hR
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ_mul : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ_orth
  have hQ_det : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
  let Q' : Matrix (Fin d) (Fin d) ℝ := R * Q * Rᵀ
  have hQ'_so : Q' ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · calc
        Q' * Q'ᵀ = (R * Q * Rᵀ) * (R * Qᵀ * Rᵀ) := by
              simp [Q', Matrix.transpose_mul, Matrix.mul_assoc]
        _ = R * Q * (Rᵀ * R) * Qᵀ * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = R * (Q * Qᵀ) * Rᵀ := by
              rw [hR_tr_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQ_mul, Matrix.mul_one, hR_mul]
    · calc
        Q'.det = R.det * Q.det * Rᵀ.det := by simp [Q', Matrix.det_mul]
        _ = (R * Rᵀ).det * Q.det := by
              rw [Matrix.det_mul, Matrix.det_transpose]; ring
        _ = 1 := by rw [hR_mul, Matrix.det_one, hQ_det, mul_one]
  let TR : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Rᵀ * A * R
  let TQ : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Qᵀ * A * Q
  let TQ' : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Q'ᵀ * A * Q'
  have hTR_meas : Measurable TR := (continuous_conj_matrix R).measurable
  have hTQ_meas : Measurable TQ := (continuous_conj_matrix Q).measurable
  have hTQ'_meas : Measurable TQ' := (continuous_conj_matrix Q').measurable
  have hcomp : TQ ∘ TR = TR ∘ TQ' := by
    funext A
    simp only [Function.comp_apply, TQ, TR, TQ', Q', Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc
      Qᵀ * (Rᵀ * A * R) * Q
        = (Qᵀ * Rᵀ) * A * (R * Q) := by simp only [Matrix.mul_assoc]
      _ = (Rᵀ * R) * (Qᵀ * Rᵀ) * A * (R * Q) * (Rᵀ * R) := by
            rw [hR_tr_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Rᵀ * (R * (Qᵀ * Rᵀ) * A * (R * Q * Rᵀ)) * R := by
            simp only [Matrix.mul_assoc]
  rw [Measure.map_map hTQ_meas hTR_meas, hcomp, ← Measure.map_map hTR_meas hTQ'_meas,
    hSO Q' hQ'_so]

/-- Conjugating an `O(d)`-isotropic matrix law by any orthogonal frame `R ∈ O(d)` yields an
`O(d)`-isotropic matrix law. -/
theorem IsIsotropicMatrixLaw.map_conj_orthogonal
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} (hiso : IsIsotropicMatrixLaw μ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsIsotropicMatrixLaw (Measure.map (fun A ↦ Rᵀ * A * R) μ) := by
  rw [isIsotropicMatrixLaw_iff] at hiso ⊢
  intro O hO
  have hR_mul : R * Rᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hR
  have hR_tr_mul : Rᵀ * R = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hR
  have hO_mul : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  let O' : Matrix (Fin d) (Fin d) ℝ := R * O * Rᵀ
  have hO'_orth : O' ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    calc
      O' * O'ᵀ = (R * O * Rᵀ) * (R * Oᵀ * Rᵀ) := by
            simp [O', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R * O * (Rᵀ * R) * Oᵀ * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * (O * Oᵀ) * Rᵀ := by
            rw [hR_tr_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hO_mul, Matrix.mul_one, hR_mul]
  let TR : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Rᵀ * A * R
  let TO : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Oᵀ * A * O
  let TO' : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ O'ᵀ * A * O'
  have hTR_meas : Measurable TR := (continuous_conj_matrix R).measurable
  have hTO_meas : Measurable TO := (continuous_conj_matrix O).measurable
  have hTO'_meas : Measurable TO' := (continuous_conj_matrix O').measurable
  have hcomp : TO ∘ TR = TR ∘ TO' := by
    funext A
    simp only [Function.comp_apply, TO, TR, TO', O', Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc
      Oᵀ * (Rᵀ * A * R) * O
        = (Oᵀ * Rᵀ) * A * (R * O) := by simp only [Matrix.mul_assoc]
      _ = (Rᵀ * R) * (Oᵀ * Rᵀ) * A * (R * O) * (Rᵀ * R) := by
            rw [hR_tr_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Rᵀ * (R * (Oᵀ * Rᵀ) * A * (R * O * Rᵀ)) * R := by
            simp only [Matrix.mul_assoc]
  rw [Measure.map_map hTO_meas hTR_meas, hcomp, ← Measure.map_map hTR_meas hTO'_meas,
    hiso O' hO'_orth]

/-- **Continuous rotated-frame families (Section 4, L249–L269)**: evaluating Eq. (8) in any
orthogonally rotated coordinate frame `A ↦ Rᵀ A R` (`R ∈ O(d)`) yields a new stochastic identity
for every `SO(d)`-invariant law `μ`. -/
theorem leadingMinorIdentity_rotated_frame
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) (hSO : IsSOInvariant μ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) :
    (∫ A, leadingMinorIdentityProduct σ (Rᵀ * A * R) ∂μ) = 1 := by
  let T : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Rᵀ * A * R
  have hT_meas : Measurable T := (continuous_conj_matrix R).measurable
  have hprob_map : IsProbabilityMeasure (Measure.map T μ) :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hR_mul : R * Rᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hR
  have hdet_map : ∀ᵐ B ∂(Measure.map T μ), B.det ≠ 0 := by
    have hmset : MeasurableSet {B : Matrix (Fin d) (Fin d) ℝ | B.det ≠ 0} :=
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).measurableSet.compl
    rw [ae_map_iff hT_meas.aemeasurable hmset]
    filter_upwards [hdet] with A hA
    change (Rᵀ * A * R).det ≠ 0
    have hdet_eq : (Rᵀ * A * R).det = A.det := by
      calc
        (Rᵀ * A * R).det = Rᵀ.det * A.det * R.det := by simp [Matrix.det_mul]
        _ = (R * Rᵀ).det * A.det := by
              rw [Matrix.det_mul, Matrix.det_transpose]; ring
        _ = A.det := by rw [hR_mul, Matrix.det_one, one_mul]
    rw [hdet_eq]
    exact hA
  rw [← integral_map hT_meas.aemeasurable
    (measurable_leadingMinorIdentityProduct σ).aestronglyMeasurable]
  exact leadingMinorIdentity_of_isSOInvariant hdet_map (hSO.map_conj_orthogonal hR) σ

end RotatedFrames

end Papers.arxiv_2409_04131
